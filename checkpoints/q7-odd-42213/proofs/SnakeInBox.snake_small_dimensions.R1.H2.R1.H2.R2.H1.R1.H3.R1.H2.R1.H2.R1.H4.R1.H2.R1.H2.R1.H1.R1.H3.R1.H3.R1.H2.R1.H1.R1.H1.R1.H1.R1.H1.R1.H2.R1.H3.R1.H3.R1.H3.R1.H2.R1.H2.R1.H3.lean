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
private def s2577171 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14228676692) (lf 57349) (lf 57349)) (lf 6641602578041397330052) (lf 7449747535) (lf 13503516619794991923246)) (node (lf 79791760605869319544422404) (lf 15906218125) (lf 52232641470487) (lf 68727731888189)) (node (lf 12147925139) (lf 136901614280873) (lf 14832853205) (lf 3260715)) (node (lf 12684845205) (lf 47834058006599) (lf 129757540286628) (lf 9664266256))) (node (node (node (lf 873787397950718084) (lf 14362001480) (lf 873787397950718084) (lf 873787397950718084)) (lf 1384489) (lf 16040714383) (lf 1153052362330144944)) (node (lf 1216014783430647814) (lf 16040452239) (lf 9076770979996205891734) (lf 8255299679)) (node (lf 47830433718291) (lf 16845889723) (lf 53332690001999) (lf 3342663)) (node (lf 14966546583) (lf 44535120453701) (lf 9076870068535266394310) (lf 117657945423896))) (node (node (node (lf 13221666949) (lf 14362173526) (lf 13221666949) (lf 13221666949)) (lf 128105521225897) (lf 15101206673) (lf 2056419)) (node (lf 114909770817673) (lf 1466419) (lf 1117015867454570648) (lf 3293443)) (node (lf 18143619768341) (lf 12685058221) (lf 53332690051105) (lf 3342685)) (node (lf 1319065) (lf 1695949) (lf 16712016103) (lf 15033720928))) (node (node (node (lf 11208417415) (lf 16913358972) (lf 11208417415) (lf 11208417415)) (lf 1925307) (lf 46734814781461) (lf 1153058410315186392)) (node (lf 14161240211) (lf 103916265447603) (lf 9224371956933029675162) (lf 3162395)) (node (lf 7969714099905612644488) (lf 1614019) (lf 141302345375905) (lf 3162479)) (node (lf 1859747) (lf 5167947789) (lf 1941613) (lf 136350717116456)))) (node (node (node (node (lf 548871) (lf 15033983072) (lf 548871) (lf 548871)) (lf 2751782919) (lf 7449862223) (lf 131407143362735)) (node (lf 84122371432581) (lf 7449485359) (lf 47834259308566) (lf 68726725247036)) (node (lf 12147957909) (lf 136351858458792) (lf 15101305045) (lf 3211569)) (node (lf 14832607387) (lf 56629748359175) (lf 61029942616103) (lf 126453501706256))) (node (node (node (lf 4630585349) (lf 1925192) (lf 4630585349) (lf 4630585349)) (lf 26940786663433) (lf 53331750412305) (lf 1153051262549885104)) (node (lf 113811198713999) (lf 3288703017) (lf 136903762043093) (lf 901214)) (node (lf 5838659603) (lf 1548349) (lf 6376054863) (lf 3260747)) (node (lf 855771900466610318) (lf 44535120453641) (lf 9076870068535266164902) (lf 15771828248))) (node (node (node (lf 1543577607) (lf 126458870415456) (lf 1543577607) (lf 1543577607)) (lf 8560081976655523119240) (lf 6107603027) (lf 1859763)) (node (lf 7674638256168252850316) (lf 483379) (lf 6241869907) (lf 3178761)) (node (lf 13745371906056) (lf 1135011022429913260) (lf 53332622934048) (lf 3318163)) (node (lf 15100813465) (lf 1695939) (lf 1908905) (lf 16644333688))) (node (node (lf 1122313) (lf 4094042157) (lf 46734747664404) (lf 1153058409375531192)) (node (lf 46730922074131) (lf 101716973625493) (lf 68725718605909) (lf 3277089)) (node (lf 7969822190145161560200) (lf 1613893) (lf 9445746397716005126304) (lf 3285391)) (node (lf 29140078338053) (lf 14832771277) (lf 1941677) (lf 12080185396)))) (node (node (node (node (lf 1204357) (lf 1925187) (lf 1204357) (lf 1204357)) (lf 6912532487) (lf 14966989007) (lf 17248936145)) (node (lf 756688309476966532) (lf 11879702695) (lf 122610110881991) (lf 141304224653501)) (node (lf 117110136316053) (lf 4094124083) (lf 139103053717709) (lf 3178821)) (node (lf 990879889287708812) (lf 98531217785703672605851654) (lf 61029808136231) (lf 10200834072))) (node (node (node (lf 4630814725) (lf 123159530176596) (lf 4630814725) (lf 4630814725)) (lf 468400752277356552) (lf 12396576851988690042896) (lf 811091)) (node (lf 927837190414786694) (lf 97318524493969) (lf 136903762043033) (lf 17249018081)) (node (lf 118207768879251) (lf 4094074925) (lf 123710025162959) (lf 3211601)) (node (lf 999903581619536014) (lf 468418346611163144) (lf 66527500754985) (lf 12080930868))) (node (node (node (lf 4764917767) (lf 138553498501216) (lf 4764917767) (lf 4764917767)) (lf 483373) (lf 14430150867) (lf 16712130775)) (node (lf 1543675923) (lf 12550824083) (lf 14967087323) (lf 3277077)) (node (lf 101715094462601) (lf 491552) (lf 141302345490641) (lf 3228003)) (node (lf 123705863905425) (lf 1925339) (lf 893035) (lf 13087604776))) (node (node (lf 13745036271621) (lf 7315365933) (lf 121510599237781) (lf 8389615675)) (node (lf 46732801155093) (lf 846776247694688404) (lf 68725718556749) (lf 3326245)) (node (lf 1794203) (lf 11953832472922519257092) (lf 13060772241828601151522) (lf 3187075)) (node (lf 95119098552453) (lf 15906480325) (lf 16980484301) (lf 126455917625396)))) (node (node (node (node (lf 1335431) (lf 16644595832) (lf 1335431) (lf 1335431)) (lf 127004935774343) (lf 16040714439) (lf 17248886993)) (node (lf 11610988677) (lf 11745419407) (lf 122609976631495) (lf 1153060609606910140)) (node (lf 117110136283269) (lf 12685107355) (lf 9298167940976811344076) (lf 3342661)) (node (lf 990895282853150860) (lf 127007486173319) (lf 495453140528185382) (lf 10201096216))) (node (node (node (lf 13221568645) (lf 136353669906516) (lf 13221568645) (lf 13221568645)) (lf 101716705222823) (lf 14027448465) (lf 2056439)) (node (lf 2951695233922430500872) (lf 11879686313) (lf 136904298930329) (lf 3195139)) (node (lf 14429642899) (lf 11658900734477227950124) (lf 14967038159) (lf 3178845)) (node (lf 53328528744465) (lf 745549) (lf 1621361843598311464) (lf 1335368))) (node (node (node (lf 11208302727) (lf 138553901154406) (lf 11208302727) (lf 11208302727)) (lf 1433773) (lf 14430134419) (lf 141303956185305)) (node (lf 10403094675) (lf 32988906012708) (lf 16846151899) (lf 3227927)) (node (lf 119309428007061) (lf 565315) (lf 123709890896033) (lf 3342697)) (node (lf 811043) (lf 6241787981) (lf 1941739) (lf 123156577386536))) (node (node (lf 22541666230281) (lf 11611185293) (lf 972894631594852500) (lf 16980598971)) (node (lf 10182981059645083369476) (lf 409622) (lf 123709890978005) (lf 3326247)) (node (lf 14698111123) (lf 13758931077) (lf 15906414757) (lf 92368640737296)) (node (lf 11342749829) (lf 8707854109071898083468) (lf 1957999) (lf 138550545711156))))) (node (node (node (node (node (lf 155653) (lf 14362001475) (lf 155653) (lf 155653)) (lf 1368103) (lf 6375989319) (lf 16040911055)) (node (lf 84122371432583) (lf 8707709976289488437388) (lf 52232641372183) (lf 68727664902236)) (node (lf 14295408787) (lf 136901614280857) (lf 16980353243) (lf 3309867)) (node (lf 14832328853) (lf 56630151028807) (lf 129757942939812) (lf 116557896908816))) (node (node (node (lf 1089541) (lf 15033172040) (lf 1089541) (lf 1089541)) (lf 26940786663461) (lf 8781650092566125265038) (lf 1071986469257216176)) (node (lf 9731956871) (lf 1450033) (lf 9076798002144061472918) (lf 8188182622)) (node (lf 1677910023) (lf 12550824091) (lf 6510338135) (lf 3162443)) (node (lf 12819062927) (lf 57729259987013) (lf 9076870068535266394278) (lf 123155503644696))) (node (node (node (lf 13221798021) (lf 15772336214) (lf 13221798021) (lf 13221798021)) (lf 128105521160329) (lf 1008921229322190992) (lf 2056403)) (node (lf 6493974569610265067656) (lf 434227) (lf 1117015867454554264) (lf 3318163)) (node (lf 13745439023113) (lf 139100905971885) (lf 53332689952801) (lf 3211615)) (node (lf 1319057) (lf 1679555) (lf 15638257833) (lf 15436374118))) (node (node (node (lf 13355901063) (lf 138555109113976) (lf 13355901063) (lf 13355901063)) (lf 1053944579064430754) (lf 51132995510293) (lf 1153058410315186360)) (node (lf 7748434236364146507923) (lf 101716973740197) (lf 1810525) (lf 3178785)) (node (lf 7969822190145161576596) (lf 1630403) (lf 9445746397716005191888) (lf 3211631)) (node (lf 1351717) (lf 7315628109) (lf 1639370194860736556) (lf 138549740404776)))) (node (node (node (node (lf 548883) (lf 15435874371) (lf 548883) (lf 548883)) (lf 6912548903) (lf 7449731087) (lf 1076488969238724782)) (node (lf 92918464454789) (lf 3154436111) (lf 51682885550102) (lf 141304224768189)) (node (lf 14295441557) (lf 136351858458776) (lf 139103322218701) (lf 3326257)) (node (lf 12684894357) (lf 56630687948871) (lf 57731273252903) (lf 15771762704))) (node (node (node (lf 1409392645) (lf 16643981384) (lf 1409392645) (lf 1409392645)) (lf 468400752277372964) (lf 53331750395977) (lf 1007715)) (node (lf 11745222791) (lf 3288702993) (lf 119311441764505) (lf 17249050873)) (node (lf 5838659591) (lf 4094124085) (lf 12913153249393756520526) (lf 3293515)) (node (lf 999887088542466190) (lf 468418346611163204) (lf 9076870067985174806694) (lf 136349643374616))) (node (node (node (lf 2617319431) (lf 15033262176) (lf 2617319431) (lf 2617319431)) (lf 8560118005452542083208) (lf 5704933395) (lf 1728691)) (node (lf 7674638256168252850312) (lf 417811) (lf 8255152219) (lf 3211535)) (node (lf 17593863946248) (lf 12819316910) (lf 53332622835744) (lf 3342687)) (node (lf 15100813457) (lf 1794255) (lf 16712016041) (lf 16912769148))) (node (node (lf 22541666164743) (lf 7315267629) (lf 50583239688212) (lf 2056315)) (node (lf 46732801122323) (lf 846777897163571364) (lf 53332555767885) (lf 3178789)) (node (lf 155037179789339) (lf 46734412161093) (lf 9445746397715736690848) (lf 3309935)) (node (lf 10773096719422698307588) (lf 15906513101) (lf 16980484301) (lf 116560312827956)))) (node (node (node (node (lf 1335429) (lf 1597547) (lf 1335429) (lf 1335429)) (lf 88859811084653856798556166) (lf 16040730831) (lf 17248919785)) (node (lf 9731940485) (lf 12819243183) (lf 135804250415303) (lf 141304224522429)) (node (lf 12147925125) (lf 8254890043) (lf 14832804045) (lf 3227973)) (node (lf 990895282853200020) (lf 98531217821735768159698950) (lf 495453140528414790) (lf 10939990040))) (node (node (node (lf 9463472261) (lf 126458065109076) (lf 9463472261) (lf 9463472261)) (lf 97318121824421) (lf 12396644407632502292496) (lf 811059)) (node (lf 1187857) (lf 11879702697) (lf 136904298930389) (lf 141304157634784)) (node (lf 10268893319) (lf 8389107765) (lf 15101321431) (lf 3260753)) (node (lf 999903581216882830) (lf 468418346611146760) (lf 57731273269289) (lf 548899))) (node (node (node (lf 4765048839) (lf 15435915366) (lf 4765048839) (lf 4765048839)) (lf 483375) (lf 14698586323) (lf 16577781975)) (node (lf 3422740499) (lf 837768498751226002) (lf 14832853203) (lf 3293461)) (node (lf 119309428007063) (lf 393248) (lf 123709890961617) (lf 3309923)) (node (lf 303139) (lf 1053962173398220994) (lf 909419) (lf 11274879016))) (node (node (lf 22541666164741) (lf 11879686309) (lf 119311307415701) (lf 1007707)) (node (lf 46732801122309) (lf 846777897163456660) (lf 12839366271999406669900) (lf 3211559)) (node (lf 14698111123) (lf 11953868503918561476612) (lf 1892579) (lf 3219847)) (node (lf 11611218085) (lf 13758931085) (lf 16980484269) (lf 12080472116)))) (node (node (node (node (lf 1597575) (lf 16912449603) (lf 1597575) (lf 1597575)) (lf 127005338427527) (lf 13893165199) (lf 17248886961)) (node (lf 13758472325) (lf 16040452263) (lf 9076798002144061571270) (lf 1153060609606779068)) (node (lf 7822230218758660702340) (lf 16845873339) (lf 1826911) (lf 3162439)) (node (lf 10805797015) (lf 127008023044231) (lf 128108608413863) (lf 13087473688))) (node (node (node (lf 11074117765) (lf 138552693194836) (lf 11074117765) (lf 11074117765)) (lf 101716705222821) (lf 15101206733) (lf 2023651)) (node (lf 114908697059469) (lf 11879686289) (lf 1117015867454570708) (lf 3227907)) (node (lf 14429642887) (lf 12685107381) (lf 1008928926708973774) (lf 3244381)) (node (lf 6509830169) (lf 647235) (lf 1908967) (lf 14228414548))) (node (node (node (lf 13355786375) (lf 16643981419) (lf 13355786375) (lf 13355786375)) (lf 1925293) (lf 14698569875) (lf 141303956185273)) (node (lf 12013707411) (lf 32988906012692) (lf 14967070875) (lf 3277079)) (node (lf 119309428072601) (lf 581699) (lf 141302345441489) (lf 3178861)) (node (lf 1351843) (lf 7315529805) (lf 1958123) (lf 126455112319016))) (node (node (lf 40133852274697) (lf 15906218149) (lf 990909030104334484) (lf 16846119099)) (node (lf 10268876947) (lf 3355754518) (lf 139103322218715) (lf 3162411)) (node (lf 12684894363) (lf 14295801989) (lf 129757943185604) (lf 98965710602256)) (node (lf 99517413499013) (lf 1695823) (lf 7449927759) (lf 589891))))) (node (node (node (node (node (lf 548869) (lf 14362894422) (lf 548869) (lf 548869)) (lf 3154452519) (lf 7449731143) (lf 16040911023)) (node (lf 92918464454791) (lf 1433647) (lf 51682885648454) (lf 68727664902204)) (node (lf 117110136283283) (lf 136901614182553) (lf 123709890928845) (lf 3326251)) (node (lf 12684845197) (lf 56630687899719) (lf 1892455) (lf 117657408552976))) (node (node (node (lf 1409359877) (lf 15435874376) (lf 1409359877) (lf 1409359877)) (lf 22542605918217) (lf 1712209) (lf 1153052362329948336)) (node (lf 11745239183) (lf 3288719401) (lf 9076798001593970114710) (lf 999534)) (node (lf 47830433718279) (lf 16845856923) (lf 6510338127) (lf 3195211)) (node (lf 14966546575) (lf 40136939708425) (lf 8781695141208057757862) (lf 126454038577176))) (node (node (node (lf 7231862348606289805445) (lf 136353804124246) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6789194545579406164104) (lf 1728595) (lf 2056371)) (node (lf 7674566190327676371080) (lf 3959857203) (lf 1794139) (lf 3326211)) (node (lf 18143619751945) (lf 16980091061) (lf 53332555735073) (lf 3277151)) (node (lf 1843361) (lf 1794253) (lf 136904835915945) (lf 1335403))) (node (node (lf 13356032135) (lf 1417261) (lf 50583239802948) (lf 1153058410315055288)) (node (lf 1220629) (lf 103915996995749) (lf 53332555817045) (lf 3211553)) (node (lf 7969822186296669536392) (lf 1728707) (lf 8302034753247350751392) (lf 3244399)) (node (lf 29140078370853) (lf 6241755149) (lf 2072813) (lf 12080144436)))) (node (node (node (node (lf 9518817198302440767492) (lf 15436636262) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56627600613383) (lf 4058707078566841466894) (lf 17248936173)) (node (lf 92919001325701) (lf 7449468967) (lf 423386199232135190) (lf 139105067180253)) (node (lf 99516071190661) (lf 136351858360472) (lf 15101305037) (lf 3277117)) (node (lf 14832607373) (lf 56630687883271) (lf 61029808365639) (lf 136349106503696))) (node (node (node (lf 2483200005) (lf 16912449608) (lf 2483200005) (lf 2483200005)) (lf 468396903785332744) (lf 53331750395921) (lf 1007699)) (node (lf 13892706439) (lf 3288670225) (lf 136904298930391) (lf 141304224751841)) (node (lf 10256777027746147745798) (lf 8389107771) (lf 123710025195735) (lf 3342667)) (node (lf 999903581619568790) (lf 360328107062231048) (lf 1908841) (lf 138548666662936))) (node (node (node (lf 4764803079) (lf 15772418144) (lf 4764803079) (lf 4764803079)) (lf 8560118009301034123400) (lf 6107619411) (lf 1126035161941164210)) (node (lf 7674638256168252833928) (lf 12550840499) (lf 6376087635) (lf 3178773)) (node (lf 17593863929864) (lf 4094042145) (lf 53332488618016) (lf 3162467)) (node (lf 10805780625) (lf 1925327) (lf 16712016041) (lf 98967321215016))) (node (node (lf 40133852209159) (lf 4094009381) (lf 117112149942421) (lf 1024123)) (node (lf 29138736029701) (lf 846777897163571348) (lf 68725987057749) (lf 3227941)) (node (lf 1269907) (lf 42336097181701) (lf 9445746396616225063072) (lf 3342703)) (node (lf 10773132750418740527108) (lf 14027432077) (lf 16980484269) (lf 117659824472116)))) (node (node (node (node (lf 1597573) (lf 1925315) (lf 1597573) (lf 1597573)) (lf 96218610196615) (lf 14027448463) (lf 17248919761)) (node (lf 11611021453) (lf 16040468655) (lf 119311441649815) (lf 139104127525053)) (node (lf 14295408773) (lf 12819341499) (lf 16980353237) (lf 3260741)) (node (lf 990895282853200012) (lf 127008023109831) (lf 495453140528414758) (lf 92369177608216))) (node (node (node (lf 10000343173) (lf 14227955796) (lf 10000343173) (lf 10000343173)) (lf 101716168335525) (lf 15101206735) (lf 679987)) (node (lf 44533509398537) (lf 11879702673) (lf 123709622493337) (lf 3162371)) (node (lf 14429659287) (lf 8389107757) (lf 15101321423) (lf 3293521)) (node (lf 1318945) (lf 647245) (lf 66527500509225) (lf 1335363))) (node (node (node (lf 9597689991) (lf 15772467302) (lf 9597689991) (lf 9597689991)) (lf 876591) (lf 14295916691) (lf 2039929)) (node (lf 3025491222364862709779) (lf 1482805) (lf 16846135515) (lf 3326229)) (node (lf 119307817394325) (lf 4026925088) (lf 123709890961569) (lf 3342691)) (node (lf 319523) (lf 1679437) (lf 876643) (lf 116559507521576))) (node (node (lf 40133852209157) (lf 12685025453) (lf 990910679573217476) (lf 1007675)) (node (lf 10182836929063844724740) (lf 3422871575) (lf 12839492374438441861196) (lf 3227943)) (node (lf 14698373275) (lf 14295867589) (lf 15906709701) (lf 83572547584016)) (node (lf 99517145063557) (lf 15906611405) (lf 15906480301) (lf 15772057652)))) (node (node (node (node (lf 1335443) (lf 16913031292) (lf 1335443) (lf 1335443)) (lf 783718705347707014) (lf 16040845519) (lf 17248690353)) (node (lf 13758734477) (lf 12819226767) (lf 8191327264458147414166) (lf 1139548160517701820)) (node (lf 1237015) (lf 12819325107) (lf 53332690034775) (lf 3227975)) (node (lf 10805764239) (lf 963883583311200390) (lf 127008828350631) (lf 10201137176))) (node (node (node (lf 13221601413) (lf 123159664394326) (lf 13221601413) (lf 13221601413)) (lf 128104984289445) (lf 123709085556881) (lf 2023635)) (node (lf 114908697059465) (lf 11879653521) (lf 1008925627905638552) (lf 3252619)) (node (lf 963853893275631750) (lf 139100906021045) (lf 1843297) (lf 3277149)) (node (lf 6509830161) (lf 745551) (lf 16712016103) (lf 14362001443))) (node (node (node (lf 11208351879) (lf 16644923512) (lf 11208351879) (lf 11208351879)) (lf 1532079) (lf 8043744303020015894674) (lf 141303956054201)) (node (lf 12013723795) (lf 29140413874196) (lf 14698569883) (lf 3293463)) (node (lf 119309428007049) (lf 680003) (lf 123709622460577) (lf 3309933)) (node (lf 1368227) (lf 6241755205) (lf 1925347) (lf 11275165736))) (node (node (lf 40134926016521) (lf 12684992653) (lf 990910679573102740) (lf 1135045110511911098)) (node (lf 99516071190675) (lf 311318) (lf 15101305051) (lf 3195179)) (node (lf 14832378011) (lf 954875284410613892) (lf 129757943185572) (lf 9664225296)) (node (lf 12148121765) (lf 5436465223) (lf 7449927727) (lf 1597512))))) (node (node (node (node (node (lf 155655) (lf 15033172035) (lf 155655) (lf 155655)) (lf 56628003282983) (lf 5302181903) (lf 16040714415)) (node (lf 92919001325703) (lf 3288719399) (lf 51682885648406) (lf 68727664771132)) (node (lf 10268876933) (lf 101716906541208) (lf 139103322218709) (lf 3178801)) (node (lf 14832328845) (lf 47833655336967) (lf 61029942616135) (lf 123154966773776))) (node (node (node (lf 2483101701) (lf 876616) (lf 2483101701) (lf 2483101701)) (lf 57727112241189) (lf 53331750412361) (lf 1153052362061512880)) (node (lf 13892722831) (lf 3288719377) (lf 123709622509781) (lf 999518)) (node (lf 5838675991) (lf 9224227824150620029082) (lf 6376087639) (lf 3244363)) (node (lf 14966841499) (lf 57729796874311) (lf 9076843046387410583718) (lf 10201423896))) (node (node (node (lf 1105927) (lf 138552827412566) (lf 1105927) (lf 1105927)) (lf 8560118009301034123428) (lf 5839167571) (lf 1859795)) (node (lf 7674638247921714299016) (lf 3557187603) (lf 6376104027) (lf 3350935)) (node (lf 17593863946260) (lf 16980091053) (lf 53332622934096) (lf 3293535)) (node (lf 10805780625) (lf 1925325) (lf 2040041) (lf 1925283))) (node (node (lf 7305658333200028598407) (lf 3288703013) (lf 50583239802900) (lf 1121531562716496056)) (node (lf 29138736029715) (lf 103916265447589) (lf 68725987057755) (lf 3244321)) (node (lf 7969822190145161576584) (lf 1859779) (lf 9445746397716005191840) (lf 3260783)) (node (lf 29139809902597) (lf 14027432133) (lf 1941709) (lf 13087703092)))) (node (node (node (node (lf 1106053) (lf 876611) (lf 1106053) (lf 1106053)) (lf 6912598055) (lf 14027448519) (lf 16040960177)) (node (lf 92919001391241) (lf 495422350444249102) (lf 119311441748167) (lf 141304224653533)) (node (lf 117108257235077) (lf 1531963) (lf 16980386013) (lf 3350935)) (node (lf 846764701211852940) (lf 98530627489893313900199942) (lf 61029808365607) (lf 138548129792016))) (node (node (node (lf 4630683653) (lf 117661971955796) (lf 4630683653) (lf 4630683653)) (lf 468400752277372936) (lf 53331750363153) (lf 1007667)) (node (lf 13892968591) (lf 11215841098488869093392) (lf 123709622509721) (lf 17249050849)) (node (lf 10268893331) (lf 68723570860085) (lf 15101321435) (lf 3178833)) (node (lf 999903581619568782) (lf 468414498119122952) (lf 66527500755017) (lf 11275624488))) (node (node (node (lf 2617434119) (lf 136354475212896) (lf 2617434119) (lf 2617434119)) (lf 8560118009301034107016) (lf 5839151123) (lf 16712130791)) (node (lf 1204243) (lf 12148170899) (lf 8255168603) (lf 3227925)) (node (lf 119307280507029) (lf 491568) (lf 141302345490649) (lf 3195235)) (node (lf 15100813465) (lf 1794243) (lf 1925227) (lf 11274838056))) (node (node (lf 40134925950983) (lf 7315234853) (lf 121510599237829) (lf 8389615707)) (node (lf 46730922074117) (lf 828761849185206420) (lf 68725987057741) (lf 3309861)) (node (lf 1532059) (lf 46734143692805) (lf 1859683) (lf 3252619)) (node (lf 99517413531813) (lf 14832738501) (lf 15906480301) (lf 123157382692916)))) (node (node (node (node (lf 1204359) (lf 16643981379) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 14966972615) (lf 17248919729)) (node (lf 13758505101) (lf 12819226791) (lf 135804250415255) (lf 1153060609606910172)) (node (lf 14295670933) (lf 12685107379) (lf 16980353229) (lf 3293509)) (node (lf 990895282450497676) (lf 118211393151111) (lf 468430992672604198) (lf 98966247473176))) (node (node (node (lf 11074084997) (lf 15772319828) (lf 11074084997) (lf 11074084997)) (lf 92919941079177) (lf 123709085573265) (lf 67076786634802)) (node (lf 2951623176328392572936) (lf 97318390276241) (lf 136903762026649) (lf 3187075)) (node (lf 118207768879239) (lf 68723570810925) (lf 14967070935) (lf 3342673)) (node (lf 2214797329) (lf 630851) (lf 1621361843598311496) (lf 1597603))) (node (node (node (lf 10134560903) (lf 136354877866086) (lf 10134560903) (lf 10134560903)) (lf 10994736881380318609442) (lf 14698602707) (lf 141303956299961)) (node (lf 10134659219) (lf 33538661720085) (lf 14832853147) (lf 3211543)) (node (lf 119307280490633) (lf 1597507) (lf 141302345474257) (lf 3211625)) (node (lf 417827) (lf 5436448837) (lf 1007723) (lf 117659019165736))) (node (node (lf 40134925950981) (lf 12684992677) (lf 990910679573217428) (lf 16980599003)) (node (lf 10182981044251920580612) (lf 409638) (lf 12839492372788973043788) (lf 3309863)) (node (lf 12550627475) (lf 117111747289221) (lf 15637979301) (lf 10939924496)) (node (lf 12148088997) (lf 14832738445) (lf 139104127393965) (lf 136351522422836)))) (node (node (node (node (lf 1597587) (lf 14227767368) (lf 1597587) (lf 1597587)) (lf 1035923583015338118) (lf 14966972559) (lf 1153052362330144976)) (node (lf 918828891648401540) (lf 16040583343) (lf 9076798002144061571222) (lf 1153060608667254972)) (node (lf 1677910035) (lf 12819325083) (lf 6510338139) (lf 3293511)) (node (lf 14966595727) (lf 1035941177349128326) (lf 131407143297191) (lf 116558433779736))) (node (node (node (lf 11074183301) (lf 126458199326806) (lf 11074183301) (lf 11074183301)) (lf 128105521160357) (lf 14027432081) (lf 2023603)) (node (lf 114910844559503) (lf 797232803100295312) (lf 1117012018962530456) (lf 3260675)) (node (lf 1253401) (lf 16980091067) (lf 53332690051153) (lf 3293533)) (node (lf 1297089471455625232) (lf 12175328519692063703106) (lf 15638257833) (lf 14362632278))) (node (node (node (lf 13355835527) (lf 16912449643) (lf 13355835527) (lf 13355835527)) (lf 1925295) (lf 1744981) (lf 136904835801273)) (node (lf 12013756563) (lf 32988905898004) (lf 16846119067) (lf 3326231)) (node (lf 6789122479188201341064) (lf 811075) (lf 141302345441441) (lf 3342701)) (node (lf 1466531) (lf 7315497029) (lf 2056427) (lf 15771959336))) (node (node (lf 40134926082057) (lf 15906349229) (lf 1761367) (lf 2072701)) (node (lf 117108257235091) (lf 101716973658265) (lf 139103053766869) (lf 3244331)) (node (lf 10403094669) (lf 1630279) (lf 127558517031076) (lf 13087408144)) (node (lf 12148056197) (lf 6376005711) (lf 7449731119) (lf 14227767363))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1212432c3850909 0x1a72433c38b0a42 0x21ae19488698a2a 0xbca436c0f1028d) (w 0x1a9a437c11303ea 0x111c24348718cda 0x1a0c316846490e7 0x21de31686a690eb)) (q (w 0xb6a43cc3f3013d 0x21f6161887b81e2 0x21fe1f983ef032d 0x220603580730019) (w 0x7ac12b820505ed 0x1adc35e86eb0dfe 0x220e00686b50d76 0x221631f86490b45))) (q (q (w 0x1a5a443c127028d 0x222e33b88898bca 0xf4a446c62f05f1 0x121a447c5350a5e) (w 0x40c01048918c6a 0x224e23a84770082 0x1a5c44ac64308ed 0x226616182f8912f)) (q (w 0x8244dc44708cd 0xe7a44ec0fd021a 0x227e24e849f0ca6 0x22860b68101031d) (w 0x228e09781330041 0x127624e863d0945 0x20ea251c5e50ff1 0x18e434b48a58bca)))) (q (q (q (w 0x22a60e48166914f 0x1e7441584b7103d 0x20ac25c88229157 0x11da457c79d115b) (w 0x1dcc39248b18222 0x22d622384849167 0x22de17f83030fc1 0x207a45cc1c902c1)) (q (w 0x15ea45dc823096a 0x18b435148bd8bca 0x1fda460c485117f 0x230e45b87cd060a) (w 0x19a462c21504c5 0x7040d448c78432 0x232e31f82ec9193 0xbda466c6d70259))) (q (q (w 0x7040d5428b8516 0x234616182dc919f 0x1b72469c5e50d3d 0x191434c46c38d86) (w 0x1c0c3a4872a8dbb 0xbb246ac257077e 0x236608288d7859e 0x230246dc1050041)) (q (w 0x1c12203c4070816 0x11da205c2570d8e 0xd1434d470588a2 0x23760e081609183) (w 0x1faa36cc76f0db1 0x11da46fc1090216 0x144c1e948e18a2a 0x1b1c36f48e38a02))))) (q (q (q (q (w 0x239613982628dbf 0x20663e488190041 0x239e28b85eb0d3d 0x2082474c44708d1) (w 0x82475c82b0962 0x13b43d648ed82da 0x23c6180866291df 0x23ce0ed81dd0495)) (q (w 0x1a9a47ac5330939 0x179430f48f78ce6 0x23ee2f2862091f3 0x11a247ec50307a5) (w 0x1c0c12b48ff8c6a 0x240628788c08e07 0xf4a481c1710355 0x1382482c4d107de))) (q (q (w 0x121a483c45b02e6 0x2014451490990ee 0x224a451c1350f7e 0x46446d489391c6) (w 0x238e2f0857c91b7 0x11da485c37b08f1 0x19f2482c479120a 0x243612f825d09b2)) (q (w 0x4e401081191215 0x1a1a487c45106c6 0xfac2bd49118cda 0xc0c3f5491387ce) (w 0xccc48849158f3e 0x24660838168922f 0x105c48dc4db0a75 0x193248ec1b10352)))) (q (q (q (w 0x18d416d491f8cf6 0x248e19986869243 0x24961df88b30ec5 0x148c24249278c02) (w 0x24ae0f1822a9253 0xe74449c4511125 0x24b603281dd06c6 0x18bc353492f8f52)) (q (w 0x148c499c2f71263 0x1e841ca892e926b 0x6c2497c203126a 0x80c49a49378386) (w 0x24ee16182f69273 0x1aea49ec07d0ee9 0x3437f893f8ede 0x250e1b4857a9283))) (q (q (w 0x1c8c35b871106e5 0x98a4a2c4e7077e 0x138c23d49478686 0x251e19e89469293) (w 0x24bc25489390f41 0x3449f8726925f 0x1784342493f877e 0x2536018822c9297)) (q (w 0x193407183250cf9 0xccc342494f859e 0x254e16182d892a3 0x24a24aac0690759) (w 0xda42324957888e 0xdfc4ab879e92b3 0x5c4270495b925e 0x5c428184e092bb)))))) (q (q (q (q (q (w 0xda42f8857a92bf 0x258e2f8857c92c3 0x259619f834704c5 0x145c47e49678332) (w 0x25a60fb857c91fb 0x6c40d5831f0695 0x1b1636386c492d7 0x93a363c2cf01c5)) (q (w 0xc040fb857d0c2e 0x25be072846a92db 0x13b44b689170f2d 0x1a0a4b8c79f0f5a) (w 0x25544b8497391c6 0x19ac341497186fe 0x8424782d10c9a 0x7e42f0866704c6))) (q (q (w 0x15fc2bd823503e6 0x7741b1897106d2 0x1eb427687a900ca 0x178434149718f3e) (w 0x188c4bbc66d12eb 0x10942178775057a 0x166c327821712e2 0x13b43d0859d0b3e)) (q (w 0x25c6497879f0f5a 0x1944bcc1dd0439 0x1aac4ad897112f7 0x119c1b780f492e3) (w 0xbdc31a82cb08ca 0x95c37d86b70d9a 0x1a0c3438271065a 0xa1448b866d09da)))) (q (q (q (w 0x1e9c3c8820312e2 0x24bc3cf87ad09da 0x250c23247918d56 0x1adc38883709287) (w 0x25f61df872312e3 0x235a4bfc2e3060d 0x235e43780210202 0x21c23c8c7910f39)) (q (w 0x19b434149818a36 0x2616101893a9307 0x98a4c3c6770c99 0x19dc33c83d30bee) (w 0x23f44b2869f0d36 0x23f625e86608bef 0x19b434185e10c41 0x6ca4c4c79f09da))) (q (q (w 0x1934170869b09ae 0x18d4232498b8cee 0x262c1e9896105ee 0x18bc17b49618f52) (w 0x19dc2f883d29317 0x138c1a288c10d3e 0x1eb43d4836312c2 0xa6414b82911312)) (q (w 0x7743cb8301043a 0x16742cf80650406 0x123c1ca892f0f3e 0x1e843308491092a) (w 0x166c327866312b6 0x17dc3d649618f22 0x24424c4c7a90666 0x17dc3d6898d89da))))) (q (q (q (q (w 0x77418382171312 0xe541b182d50f52 0x193c331895b0f42 0x1e7c4b087910b36) (w 0x6ec2a44791925e 0x256e1b1839c925f 0x19824b0c12705f9 0x6ec1a849898952)) (q (w 0xd424c8c333131f 0x70c06549938666 0xa4411c821c932b 0x26661998354932f) (w 0x874180893b0fd9 0x189a4cdc20303ba 0xe74207899b0522 0x166c2cf806506c6))) (q (q (w 0x2676093848a9337 0x26724cfc2c305f5 0x24e44cd499d8a46 0xc0449d87ea9337) (w 0x24dc22149a18406 0xa44313862107d6 0x14f410e8299052e 0x167c2cd806503ba)) (q (w 0x262424884951342 0x193c330899b072a 0x4740a5499b8b36 0x268e32786629343) (w 0x21f24cdc99b0b36 0x1aec00649a58666 0x78c4b949a78d7a 0xb6c16f862f1353)))) (q (q (q (w 0x16742cd84ed0666 0x119a4d5c79101e2 0x6e42a649ad8c6a 0x26c60dd814c935f) (w 0xdf24d9c3290d0d 0x47417e49b587ce 0x188c02189b4936f 0x115c48f49b58afa)) (q (w 0x1d8c3b986b89373 0x14942e98601001a 0x1a9c35281d70246 0x1a0a4ddc2f705fa) (w 0x1d6c2f149bd87be 0x26fe1df87230d6e 0x8724dac9b50af5 0x15f44da82910466))) (q (q (w 0x7741b186830bc2 0x16742cf859b00ca 0x8ce276845f0cda 0x21bc4dac2cf0041) (w 0x85c13149c185da 0x271607888d09387 0xec24a0c94104ad 0x7fc4da49c780fe)) (q (w 0xdf24dac2f305da 0x15f42bf803907e2 0x15324e4c1f712da 0x18bc16d49cb885e) (w 0x248c19980f1139b 0xb6a4e8c7cd139f 0x275619989d38586 0x95a4ebc4ed139d))))))) (q (q (q (q (q (q (w 0x18cc17b49d98dfe 0x119c316868293b7 0x1c9e39383be93bb 0x277e1a0833b04c5) (w 0x1a1a4e0c3011382 0x278e23289e18c5a 0x2796460864505e1 0x1a7c17382770401)) (q (w 0x15ec021837d07de 0x25fe11a897e93cf 0x8d422f81dd13cd 0x19dc4bf864c93cf) (w 0x279c2ec85f107a6 0x1984247866306c6 0xe542ce859b0c9e 0x279e47f82dc92ff))) (q (q (w 0x25fa4f4c0f10299 0xb0417b497f8d56 0x27b607882dc93d7 0x1aac331823911f5) (w 0x27be2cf859b0c9e 0xbda4f8c6ab11e1 0x37c16949f38406 0x27d64b183d281bf)) (q (w 0x6624fbc1bb0a95 0x17cc34e49f98126 0x27d622b89f493f7 0x27f603f807b0ef1) (w 0x17cc2be49ff829a 0x280e1b484689403 0xf4c33b89eb0c99 0x198a502c6210bd6)))) (q (q (q (w 0x28263278a078d56 0xa442cf865d11f5 0x282403281dd043a 0x227a504c59b13de) (w 0x2824499851b136e 0xe54032820306c6 0x27bc10e825f13ea 0x1940ee836312fe)) (q (w 0x227e1ca859d0b36 0x11640bc80d9129d 0x26ec0d980230042 0x7741428299052e) (w 0x47417b82cb0c5e 0x11920bcc20305fa 0x272410e494f89d6 0x146c3fc817912ff))) (q (q (w 0x193c2c289331276 0x218422f820303ba 0x1ad400649bb9036 0xc0446b46b78d6e) (w 0x1941b189ba91af 0x8724ddc59d0b36 0x146c3fc88f102f2 0xd8c4dd89331276)) (q (w 0x80c0ee864f0b0a 0x21842ce859b00ca 0x1e44119889f1036 0x227e09384888467) (w 0x211c223879106fe 0x25c435a49bb8466 0x111c44f46b5801a 0x272628d854892e3))))) (q (q (q (q (w 0x25c24f7c4ed0a91 0x13b44d649f586fe 0x28264dd820305ee 0x27060ee89c10439) (w 0x1a1c2f0862d1285 0x48c0a54a0b8d12 0x1aec440800d141b 0xcb412b86ff0d7a)) (q (w 0x200c2768a0b066a 0x1f5c0dd88410f7a 0x3bc4e08285042e 0x1fb450480e501d2) (w 0xd8c4fa88431356 0x1e442ce859b00ca 0x221a35dc9bb0466 0x1bfe07886bd8376))) (q (q (w 0x24a23dec9350fd9 0x15fa440c44706fe 0x1aac35d492b9256 0x265e0ee89968d77) (w 0x117c11986bb11f9 0x8ce2cd853d0c9e 0x281235dc40f0c4d 0xd8c35d895b091e)) (q (w 0x16742cf80650406 0xa442cd864f0cc2 0x20dc2fb46bb84be 0x26ae076814c8bef) (w 0x26ee313840f0739 0x26242fb49f586c6 0xd8c11c89f5072a 0x8cc2cf806503ba)))) (q (q (q (w 0x1aec2cd864f0cc6 0x188211cc6bb12f6 0x26143f545f7914a 0x138c23b46bb8466) (w 0x210a502c0e513eb 0x12a44964a09926a 0x8e63558238925b 0x12a41ce83cd1381)) (q (w 0x193c10b83010cce 0x77403288db0b36 0x7fc01049c186c6 0x282e1b1864d08aa) (w 0x49c244863505f5 0xf2c11c867c941f 0x28460328363073a 0x84509c37b0afd))) (q (q (w 0x28443268455142b 0x166c32782e105ce 0xd8c12e81dd0b3a 0x2852170c06504be) (w 0x236c1778a11859e 0xb945054a1586c6 0x166c2ce82e1142a 0xb8632781dd00ca)) (q (w 0xb82172c6350911 0xf2c12e82390cfa 0x19412f8363073a 0xe54254889285c3) (w 0x1940ee836305c2 0x243c24f42e184be 0xe542548451120a 0x77403288db0c9e)))))) (q (q (q (q (q (w 0x266a449c25f06c6 0x2842482c2330cba 0x15e4311490f85c6 0x7fc010845508f2) (w 0x26d4482890f05e2 0x236c2ce859f0b36 0x103c170829103ba 0x1941b18893073a)) (q (w 0x1940ee89c1043a 0x85c4ef88d685c3 0x146c0bc489383ba 0x20dc3ff82031266) (w 0x193c2c28935105e 0x1e4411c859d0406 0x20dc44981dd043a 0xb84119836300ca))) (q (q (w 0x256a119c6bb02f3 0x5b40c9423980ca 0x1aee20d839c85c3 0x224e16d862f0d0d) (w 0x8e2370c7710dc1 0x24c47648d7925a 0x11cc23781990326 0x23b6217854a91b7)) (q (w 0x11f2482c37b08f5 0x1fc410490f86f6 0x266e072847a925b 0x148c3eb49c185b6) (w 0x28460b680e29417 0x80c4c28a0f0fd9 0xe540bc879106fe 0x26143fa88d68f23)))) (q (q (q (w 0x5e6119879102f2 0x5e418186ab0ff1 0x1e460e380ca8467 0x12c43558939108d) (w 0x166c32782330cce 0xc0c3de423382f2 0x198433184b10f7b 0x166c32782030466)) (q (w 0x224062423382f2 0x285625b866691af 0x32a50bc4b10ccd 0x1aac3134a19811e) (w 0x8ce4c282329437 0x19a250ec1710325 0x7040b14a1f860a 0x288e0e081b09443))) (q (q (w 0x1932512c3051429 0x1932192c3250646 0x6c406f8499121a 0x126612e81350352) (w 0x1d0e1df88b30e85 0xd22459c09311ad 0x5b40d543498632 0x2436156835491af)) (q (w 0x1aea513c4ed0a99 0xc0c33346bb86c6 0xa5c0e084989453 0x774182821d0532) (w 0x28a4333867f00ca 0x16742cd864f0962 0x153224cc23302f2 0x80c3de4a2b837a))))) (q (q (q (q (w 0x1ef624c898502f2 0x1ef450a88810fd5 0x1fb4327859b02f2 0xbba440c9850932) (w 0x24e44174a2d83fe 0x166c3de8a150932 0x26d249cc1790c9e 0x178434449b583ba)) (q (w 0x13b414883290c46 0xe7420789b51272 0x5e40ee889d0932 0x166c2cf87bd1102) (w 0x8ce119836300ca 0x25fa1cec2bd1431 0x1ef450a88810466 0x1941b1864f03ba))) (q (q (w 0x8ce0bc859d0b36 0x77410e83050cc5 0x5e42cd80650c9e 0x12c44dd421d8466) (w 0xa44032866106c6 0x167c0bc8233043a 0xb7a0bcc64f0b36 0xfc42be421d83c6)) (q (w 0x11f224cc57f0467 0x103c2b2459b86d2 0x1ef603f822e8b3b 0x199a440c45108f1) (w 0xe5425e489d8952 0x25fe05280ca9273 0x17044dac6b10cc5 0x15cc2d349bb8c9e)))) (q (q (q (w 0x126a50cc64f0b7a 0x14b424d4a2f8a62 0x1e43c04a3188ae 0x16f43314a3380fe) (w 0x9e40cc4a358c9e 0x17ec2fe88d4946f 0x28ee31885969473 0xbba51ec5730b45)) (q (w 0x28fe0868169006e 0x1a8a520c3a108c9 0x1fd44474a438cda 0x14cc2b5488f8fce) (w 0x10d4298856a948b 0x29262bb8478948f 0x292e0b3803502c5 0x293632785bd0ccd))) (q (q (w 0x2932527c10905e5 0x28ec2444a518972 0x29560b7832694a7 0x295e01a803705e5) (w 0x209252cc16f0325 0x160252dc5b50b62 0x179434c4a5d8bc2 0x239614988e494bf)) (q (w 0x11e2530c05b0b4d 0x19241754a638222 0x299e32482ee94cb 0x15b2534c45114c5) (w 0x1b140064a6b87d6 0x16ec32985a68d8b 0xe142444a6d8ae6 0x29c62e3866894df)))))))) (q (q (q (q (q (q (q (w 0x32a539c3850b31 0xec0cc4a758146 0x29e6335869c94ef 0x198a53dc0a70845) (w 0x141c23b4a7d8b8e 0x2a062b985a094ff 0x1a92541c03908f1 0x19042c04a858cda)) (q (w 0x21e2544c697150f 0x77c1694879807a 0x19f62ef867c85a7 0xe7a305c5db0c15) (w 0xd9422e439f86c6 0xdf61b0837c88bb 0x80210fc1dd043d 0x19444c4420183b6))) (q (q (w 0x37e19180de9313 0x29a244ec6511139 0x76c4724a698956 0x178e2e885e291cb) (w 0xdca109c1d50425 0xd641b8437386b2 0xe3e1ad838e86e3 0xe421c9c35b0725)) (q (w 0x174c300439186b6 0x15c62ea85708c03 0x7b20f5c1d303d5 0x73445941ed83a6) (w 0x101e29484069167 0x236a51cc5d31471 0x74c44148db86c2 0x1b06360800c83a7)))) (q (q (q (w 0x3235cc6b90019 0x1bec12b400d8d7e 0x1bee37e82568d7f 0xefa12bc70104ad) (w 0x1c941df46fd8e46 0x1c8e39483be8e03 0xefa392c72b077d 0x1d442b843bf8e5a)) (q (w 0x1cae3aa85708e53 0x15c2396c74f0ae1 0x1d342b8474f8ea6 0x1c6e3b8871a8ae3) (w 0x1afa3a6c7710ec1 0x1dc437e46bf8ee2 0x15c63b885708dfb 0x1bea35cc7730d71))) (q (q (w 0x1dcc38046fb8ee6 0x1cb63b9872c8e03 0x1bb2367c76f0d9d 0x1dbc37a46ed8ede) (w 0x1c4e3b787128deb 0x1ca238ec76f0e39 0x1da43b347298ede 0x1c563b487148ea3)) (q (w 0x32399c7690e65 0x1da412b400d8ed2 0x1c8e3b4872284af 0x1c5a369c7490da5) (w 0x1d2438f47178e92 0x1cd63a487348e3f 0x1d1a39fc7490e7d 0x1d2436047478e92))))) (q (q (q (q (w 0x1c963a487248d83 0x1be2378c70f0de1 0x1c3c36a46f98e1e 0x1c2e387870a8dab) (w 0x82387c8150041 0xd9401043c98792 0xd861b0802086cb 0x823a4c8130041)) (q (w 0xd8c010435786ae 0xd9e1b3802086c7 0x821e1c3c30041 0x1f4401043cf879e) (w 0x1d563fe80208ea7 0x823b0c8010041 0x20140104767903a 0x1dbe40680208ed3))) (q (q (w 0x823b8c79b0041 0x1f9c01047739012 0x863bf80208f37 0xf4a00fc01f07a5) (w 0x541e9477f8f6e 0x6e00d83d2802b 0x1c3a1e9c7c70efd 0x77c06f470f8f8e)) (q (w 0x1d263e2874881bf 0xd9a1abc7b506ad 0x764395436783c2 0x1d3e0ec874e8e57) (w 0x1cb22b8c1d90ae1 0x764394472d83b2 0x1ca63d7875283b3 0x1d823a9c7b90ea9)))) (q (q (q (w 0x1f2c3b347558f76 0x1d9e3df87688ec3 0x1dc23b4c7c30edd 0x1f043b9476f8f26) (w 0x1dce3d8879a8ee3 0x25b2010c7770041 0x70c46d47778b96 0x1e6e52e86888eff)) (q (w 0x11f423c84e30c8e 0x6c00f88188f6f 0xbba3e8c85d002a 0x1ca23f3c1f7059e) (w 0x1fc23fec0ff021e 0xd82400c7e9070a 0x11f4458880588aa 0x203628a869e9013))) (q (q (w 0x1a92409c36908f5 0x19ac2d588158bf2 0xb0417c481d8c82 0xa4c14e80c29107) (w 0x112c224893e91b7 0x23fe47f82da927f 0x25b6103820d1281 0x23da52ec11f134d)) (q (w 0x115c4af4a8b8a3e 0x38a4afc6770a6e 0x2a3e22c8a8d8272 0x2a46080816d059e) (w 0xbe2441c88305e1 0x2a5608f8a938596 0x152254bc0e508d1 0xbe254cc4e50a3e)))))) (q (q (q (q (q (w 0x19e434d4a9b8c6a 0xce412b870c953b 0x1c3600686d08673 0x165a54fc51b0d4d) (w 0x4641ab4aa18416 0x45c23b4aa3820a 0x11da553c515154b 0x14dc3e84aa98232)) (q (w 0x24c0664aab8a72 0x2abe10482fa955b 0x1a74558c4e308cd 0x28c04a80c29567) (w 0x29760918a5c956b 0x252255bc07f0295 0x1a1442f494981ca 0x1d8255cc5d10bae))) (q (q (w 0x175c3414abb8146 0x2afe1648636957b 0x1f42560c6710d0d 0x4ec40c4ac38a26) (w 0xa243524ac58272 0xd741ac8464958f 0x2b2e14486a89593 0x2b362eb85d30d49)) (q (w 0x2b1a567c30d05e5 0x1c1a568c2871316 0x1bf43974ad38d7e 0x165a56ac4310e5f) (w 0xa1c17e4ad78c66 0x2af62e88abc95b3 0x2b0256dc2690d11 0x1c3407c4ac1865a)))) (q (q (q (w 0x2b7602885968e1b 0x2b7e03980ef0299 0x2b72570c4090b25 0x3a427b4add809e) (w 0x1c9c39189a70e7a 0x175c2e986a295c7 0x2b9e33a86a695cb 0x1a8a574c45108f5)) (q (w 0x2bae292854b0802 0x1c32576c4270761 0x10c1b04aef81a2 0x2bce03f814c95e3) (w 0x283257ac42f0765 0xb41164af780d6 0x2b6e1358ada95f3 0x11ea57dc36915d1))) (q (q (w 0x2bc257ec451022e 0x146c24e4af183b6 0x14943534aff86fe 0x2c0e33a86a49603) (w 0x322582c3ef0089 0x14e421c81ab030e 0x2c1e09d80a30036 0x2c2605384390191)) (q (w 0x10e430183950845 0x21d2585c539014e 0x26fa43ac3d707b6 0x1db43004b0d84e2) (w 0x250619a8940961f 0xd42588c66f0d0d 0xaa43814b13865a 0x6c3b34b15854a))))) (q (q (q (q (w 0x2c5e421801f002a 0x235258cc3291221 0x11242324b1b95ce 0x2c7e33c869c963b) (w 0x8b2590c93105f1 0x19dc3e84b238416 0x2c9e2228464964b 0x676066819d018d)) (q (w 0x2ca608e837f0939 0x1a62595c0930191 0x17b434c4b2d8cf2 0xeba597c263128e) (w 0x147c3924b3186d2 0x147c3934b338a4a 0x12a423b4b358a4a 0x17e43544b3788a2))) (q (q (w 0x1aac1a288e69673 0x2cf6216854c9677 0x2cfe08e837f0949 0x2d0625286470b4d) (w 0xd525a1c39b0941 0xa6c4bc4b45866a 0x19f25a3c5a70b42 0x11641b24b4989aa)) (q (w 0x2d3604b81989697 0x2d3e15a80a50191 0x2d4608b89df05d9 0x2bd25a9c2cf05e1) (w 0x100c2a54af580f6 0x1da25aac4270756 0x32c06680a30126 0xbc25abc1c31522)))) (q (q (q (w 0xe0c5704b59822e 0x2d6e56487fe95c3 0x178c1b887170eb9 0x2d762338271005e) (w 0xbda569cad3055d 0x84417d4b5f841e 0x1c0c4ec86c114ba 0x10041fe859296c3)) (q (w 0xd641d587fa96c7 0xaac1aa4b6586b6 0x1944258866496cf 0x2dae0dc88ec96d3) (w 0x1a725b6c12b0425 0x4241764b6f8bca 0x6ac14e80b096e3 0x1ab43324b73835a))) (q (q (w 0x2dde357869696eb 0x11743264b798bca 0x2df6283847c96f7 0x160a5bfc05b073d) (w 0x1645304b818bc2 0x2e0e2f3858294c3 0x1ca25c2c0150e51 0x171c3334b878106)) (q (w 0x127c20b839e9713 0x194422c8b8b8942 0x71c0998166971b 0x6c5c24b8f8106) (w 0x16bc3ed4b85803e 0x15c0b44b918fa6 0x4d40b14b9382c6 0x2e5e533857e972b))))))) (q (q (q (q (q (q (w 0xe425ccc0950199 0x18ec2bf4b9b880a 0x2e7e229847a973b 0x15f25d0ca3b10c9) (w 0x11ea5d1c5e903fa 0x192c34e8ba58af2 0x1ca25d3c2ed0c8a 0x168a5d4c0fb020e)) (q (w 0x15f25d5c5a102f2 0xe144ab4bad8ae6 0x2ec62238864975f 0x2ece083808902bd) (w 0x2ed62de85730af5 0x1ca25dbc4510941 0x4143944bb98202 0x1aac53e4bbb8232))) (q (q (w 0x16f42b98baa94fb 0x3c42334bbd8c9e 0x101e203840c977f 0x10362f288a714f9) (w 0x1a7a453c4a70e09 0x44c5dc4bc18a0e 0x139c28e85489773 0xcd456d83549787)) (q (w 0x131c2668466978b 0xeb403d877c899b 0xd641ad84250882 0xd741ad889e978f) (w 0x2f2e07884689793 0x1fea5e6c35906ba 0x15cc3264bc7978e 0x2f463368636979f)))) (q (q (q (w 0x11da5e9c5731015 0x24625eac4750082 0x13b45644919811a 0x2f660dd814697af) (w 0x1ffa5edc4250759 0x3641ab4bdd88d2 0x2f860e4856697bf 0xd745f1c2c30c6d)) (q (w 0x2f9e3368be586be 0x2fa635485f91779 0x2fae35684b917c1 0xd5a5efc10f17bd) (w 0xbb417982cf03fe 0x2fbe086835697db 0x22c25f8cbdf08ed 0x2f244014bf3896a))) (q (q (w 0x200a5fbc4a717eb 0x4541ab4bf9913e 0xca41a84bfb81b2 0x17945ffc69d17fb) (w 0x300e0e585649803 0x301635784410ad1 0x1ed404980a512cd 0x7fc17849679022)) (q (w 0x30261988354980f 0x302e1ae835b1251 0xbfc606c1f705e5 0x4b436c89d8981f) (w 0x203c3d988990656 0xce2608c00b0012 0x2b44608880f0f66 0x4fc1a8835304d2))))) (q (q (q (q (w 0xd741898abe9827 0x2bc41784c1586be 0x18dc5348a910582 0x19b43f287ff11be) (w 0x2b446098c1117ae 0x200c09f835f06ba 0x30541a982690652 0xad40614c1386a2)) (q (w 0x6644b38965182f 0x2f5c40d8b5b09c6 0x2240b084ab0ffe 0x5b41ab81070126) (w 0x1ed40da81bd0efa 0x201c60981351022 0x304e4038c0b1006 0x2fc6257845117e1))) (q (q (w 0x2f6a2cec5310b39 0x14cc0b0856500d2 0xd641ad81c9026a 0xd7454b87fb095e) (w 0x2f6e5f887ff06b2 0x2fc61ae835b0911 0x23a4072895502c1 0x5824aac35906b6)) (q (w 0x1ffc5ef847d0072 0x1fec2b2842512aa 0xebc2da87ce92ab 0xd641ad8069011a) (w 0x206c1618bd097bf 0xbfc3578c198fca 0xd742da8c1b8f9e 0xd7460d4c1d86be)))) (q (q (q (w 0x1ccc2194c1b86be 0x141dd80f50da2 0xc2416a83b70016 0xede60d822100fa) (w 0xd6c60e83af16ca 0x14f409f865506b2 0x10d400a46d18ff6 0x57c36885690876)) (q (w 0xd6440888e917be 0x3943ff851b0ff6 0x255425a87ff11d2 0xd741ad84850a36) (w 0x7245f8811d06b2 0x5c46098bdb1006 0x1b440b683568da3 0x138c25a8b5a8da3))) (q (q (w 0x7c00a83568e67 0x1b425edc43512ab 0x2b22609cc130a12 0x30863ff8c1f89c6) (w 0xeba368c6d11826 0x14243ff4c1380d2 0x16d41d74c1f983e 0x30961ac835b1847)) (q (w 0x1fea613c6530941 0x802614c7cf0b6a 0xd6c5504c2b84f6 0x10ec5ed4c2d86be) (w 0x2fbe06c8bee97b7 0x1fec617c07f1849 0x30ce0fb8c318f9e 0x36606c811306ad)))))) (q (q (q (q (q (w 0x2b3c32485c91425 0xdec574818905e2 0x17242bf4c3583fe 0x16bc5e94c378c92) (w 0x1a412183af0afe 0x28b41788185008a 0x7fc1ac835b186e 0x90e3fd8c2f0f9e)) (q (w 0x109403d80c50ef9 0xd641ad8b65075e 0xe545364a2d8ff6 0x28b42d7880b042e) (w 0x66400a89df015e 0x90c01c803d06f2 0x1ed43fd8c2f0f9e 0x201c0e284e31022))) (q (q (w 0x30d43ff8b5b17ae 0x200c32a816d06ae 0x36606c87991792 0x17843e785c90b05) (w 0x138c3fd8689185e 0xb641bd81e315d2 0x1ffc5fd816d06ae 0x1f941618333179a)) (q (w 0x1e645e4880301b2 0x36640d86d102e2 0x2fd2121cbfb1209 0x141c121890588a2) (w 0x7d4186424386ae 0x2792516c2ed05e2 0x44c3e781f50d5e 0x1fec61783450a1e)))) (q (q (q (w 0x1e643ff8bcd0fca 0x36436887990486 0xce2121c16d06ae 0x2b4460a8bd384d2) (w 0x2f3461ac35306a2 0x6ec33f880f0f66 0xb0c5e94c378f32 0x18dc1a88ad10592)) (q (w 0x1454600866b06a6 0xd7c40787b306ba 0x2a8c5164bd38cfe 0x30dc5e987fe945b) (w 0x90c4038c018376 0x366368879901b2 0x2fec28a8b3717f1 0x243a121c35d06b6))) (q (q (w 0x1e6425b810f0a2a 0x301a121c3570486 0x18da368c3450226 0x30de1af835d0cd6) (w 0x41c0cc803302c1 0x1e641ab84b10382 0x4d406c8817179a 0x1e641ad89571006)) (q (w 0xa8c1a74033979a 0x2244b38c398186 0x5ec1a881bd0efa 0x41c0198329030a) (w 0x1b443f28bcd0f32 0x1ffc1ab8ac909c6 0xce06c88170486 0x15b429a83eb0029))))) (q (q (q (q (w 0x1ab425c8beb12cf 0xf9c01b8a889877 0x14d40d0801502c2 0x12e45f58c3b0ada) (w 0x6043f2887d0f32 0xca40e2850f068a 0x159a0d0c6ad1022 0x12b45fa496792ce)) (q (w 0x30ec3cc896717d7 0x2044287869f038a 0xcc40381a10d5a 0x205c0b882430ffe) (w 0x2402019c35701b2 0xad459741a18d5a 0x20443da84250192 0x1fc47887ce8487))) (q (q (w 0x90c1d583ad0b5a 0xd6c4e5877d014e 0x90e3fd81bb06b2 0x24063cc830317d9) (w 0x61c0be80150486 0x204446084e30a2e 0x6844038113068a 0x90e0898bec8343)) (q (w 0x90c171865b0af9 0x6841a286490d1e 0x1a3e31f86450646 0x14e40cc819b093d) (w 0x17c42bf8015007a 0x90c171865d0cb6 0x19244088bc91006 0x192c19181a10226)))) (q (q (q (w 0xd14347869d0c7e 0xd1408989010c8a 0x205c0b8803301be 0x1ffa019c35701b2) (w 0x172c33441a19796 0x127c20b84a08487 0x1944254849e8647 0x1a3e18182ec8cb7)) (q (w 0x24060e3808f02bd 0x29fa4b3c64f0cc1 0x5b40194b2f8966 0x11dc1f784788067) (w 0x2fb630286229797 0x2243fd89cb0ef9 0x30ec0de877c9877 0x2f9c3f24c3b8112))) (q (q (w 0x5a461fc303187b 0xcc40d8c3b0382 0x205c25b835717f6 0x138c4874c4181b2) (w 0x12dc1ab8bfb1882 0x242a620c0d9102e 0x1e64482835717f6 0x2fe2482c8071882)) (q (w 0x31043cc89050952 0x205c403835d06b6 0x30b2482c16d01b2 0x2f5c403490b8b66) (w 0x24145fdc7ff17f3 0xd4a482c0331036 0x20445ed4c41855a 0x1fec485880a97b7))))))))) (q (q (q (q (q (q (q (q (w 0x73c0c485669887 0x12e4332863f0d1e 0x2f9c3f28bef0d62 0xcc40d8905187e) (w 0x206c4c080d9102e 0x12144014bef8066 0x193c2e08660987f 0x15ac0be8562988b)) (q (w 0x26045f5817d8d62 0x24145f7879917b6 0x205c019881b02e2 0x49c246403381b2) (w 0x200a06cc35d06b6 0x141423e448d8a66 0x2fae61687ce920b 0x16f440585ad0b96))) (q (q (w 0x126c031849e97df 0x10ec21a801a985b 0x5f6408817d188f 0x4ec624c3970939) (w 0x11a407887989897 0x198447884b10fca 0x1aac328835906ba 0x11442548c2c989b)) (q (w 0x242c3fd4c4f8ca2 0x1ffc626890b8f9e 0x12b45fc4c4d989e 0x201c2768b5a98a3) (w 0x115c62787ff02fa 0x206c6288651185a 0x5f662787ff189a 0x5f25fdc4ad17f5)))) (q (q (q (w 0xaf4124417d9302 0x12a40d04c4d80d2 0x19820d0c35906ba 0x19440d08c518d56) (w 0x314e3288c508343 0x1f3a0d0c1a10fc9 0x19443fd85b313e2 0x1aac4788bea98ab)) (q (w 0x68632881a118aa 0x6843cc84b118a1 0x1944019817d1036 0x239c1be417d97de) (w 0x179410d857b12ca 0x20443da8a6d0ae6 0x1aac4c4839b001e 0x19b440a8bbc8343))) (q (q (w 0x2fae3588807102b 0x2fac4c48bfb0cc1 0x6860d0881b0ca2 0x19825f5c13b0949) (w 0x2fee32884ad0d62 0x27c63f289f11035 0x15fa628c5e50af9 0x202a62ac96306fa)) (q (w 0xcc5f7817d0342 0x6862fa820082fb 0x1e622fac1c50acd 0x201c25c8c579792) (w 0x316e44f879898b3 0x5f462ecc0b1005 0xd741ad848498bf 0x318e0fb82ee98c3))))) (q (q (q (q (w 0x1982632c2e70af9 0x225c5be863d0aea 0xd7454b4897965e 0x6a597c7ff06b2) (w 0x15b426d84110876 0x73c0b444db8ace 0x31a660f880698cf 0x2f243cc81c909b5)) (q (w 0x201c3588c691022 0x5f4019880318b2 0x136e105893482fb 0x17e43be82bd0c4d) (w 0xeac2c98425085e 0x31661af835906b6 0x21c20becc5f02f9 0x3943db4c5f8a46))) (q (q (w 0x1ede16c82db03c6 0x1aca634c3970949 0x5f43cc853d1802 0x9a460883389803) (w 0xd4c1a88ad1182a 0x304609f880f0f66 0x1144255810b11c1 0x304633f8c10982b)) (q (w 0x1d4414685890c01 0x18bc36d82f716ca 0x2c8435386a9025a 0x1ffc56485410a8a) (w 0xeec3598c11182a 0x4fc29e800b0012 0x2a5c0b043bb9006 0x30022c4c35906ba)))) (q (q (q (w 0xeee0be8c0b0776 0x6a3a8cc151035 0x22c41cb8bcb09ae 0x146c3f2849d0222) (w 0x2044336887117ca 0x1d442558451026e 0xb0c61b86968ea3 0x179434f83450fca)) (q (w 0x2f5c40d8ac909c6 0xeec01987510ffe 0x10942a3475198ba 0x16bc2e48c58952f) (w 0xe6c617880b0f9e 0x200c22884a50ff6 0x2b265eb87ff1792 0xc3411f85af18b1))) (q (q (w 0x45c17682f10ff6 0x194c40583510652 0x200c5eb87ff0c7e 0x6ec5f387e51792) (w 0x205c1dd87510f32 0x4ec4c08ac902fa 0xcc40d8bc91006 0x205c1dd87510f32)) (q (w 0x2f4c261423f82fa 0x1e640dd853d185a 0x19ac54f86430c72 0x1f9461088c09593) (w 0x22225e9c7ff179a 0xcc5648bd30a2a 0x5f41dd87510f32 0x1d443cc8bf5047e)))))) (q (q (q (q (q (w 0xb0c61b8888847f 0x203c3d98c348777 0x18e43218c2c8ea3 0x29ae535869e9593) (w 0x2f4e1cd821914d9 0x98a600c5af1016 0x31406580950562 0x1a403d877d0146)) (q (w 0x1f3c5e38c01075e 0x1ed41ad87fb185e 0x2f2440183591022 0x30460b782b1838a) (w 0x200a610c10b0ffd 0x30be08e813717e2 0x16260b085891841 0x1a40438c250f9d))) (q (q (w 0x162661785891843 0x309660887990392 0xebc21283b70ad1 0x121428d873316ca) (w 0x7240af835d06b6 0x12d43ff88e901ca 0x3094257880306b2 0x30443cc87fb185e)) (q (w 0x5f440b823f100e 0x311c2b443b78066 0x57c1db8811183a 0x3943998c2f0392) (w 0x12d43ff835911d2 0x200c1ad84850a36 0x1e643fd8c25095e 0x5f440b81711822)))) (q (q (q (w 0xd7411f88070066 0x30443cc87fb1842 0x205c11f88070066 0x4cc0af403382fa) (w 0x1df40db835082fb 0x2a4415883570126 0x64c0c883290676 0xcc5e48803038a)) (q (w 0x39408b8bdc847f 0x1f941ac835d047e 0x307c5fb87ff179a 0x17942718696847f) (w 0xc244ef81928563 0x15a414e8c1b0442 0x7240d681ab02be 0x146c08e842500d2))) (q (q (w 0x2fc45b283af01ca 0x1ed41ad8469116a 0xcc1ac835d1022 0x1fec25788030caa) (w 0x1e6439984b50ffe 0xb0463143b7847e 0x30745f286370fca 0x23a440d80e50cda)) (q (w 0xd7c1ac835d0d5e 0x6425e4c5b50f9e 0xfc41be810d007a 0x2f760fb857f0afa) (w 0xeec5f3cbe71035 0x1fec1db8bc90e66 0x12bc40184b50ffe 0x1f921ddc23f0f32))))) (q (q (q (q (w 0x12d401983bb17ba 0x16d43e785ad0e66 0xedc2d7880b0ae6 0x72411f87990ff6) (w 0x206a11fc23f0f32 0x15b428d86af10e2 0x6c5ed43b78aca 0x1cce5e383b68777)) (q (w 0x10ec21a852f0775 0x2f1e408856d0ace 0x2bc41be81051011 0x15f42bd858903fe) (w 0xedc21d86150ff6 0x1ccc3cc8bc70f6a 0x15b25e3c23f038a 0x10945b24bc98392))) (q (q (w 0x1fec2d781c9076e 0x2f1c2b9880b047e 0x1e640e28732978f 0x202a399c23f178e) (w 0x242e2dd85c91216 0x116407147338e66 0x2f1e09880fd059e 0x1cca5edc45508ed)) (q (w 0x6c4aa4733983e 0x2cb62f28b2c92ab 0xeee21a88110775 0x31224aac81112a9) (w 0x2fde2988bdd826e 0x11da608c5730afd 0x1a40b04c1b8a12 0xd6c1d74c1f823a)))) (q (q (q (w 0x14341db4c2186b2 0x260440d4c258876 0x160c60e85e50ace 0x16b401d8bdf02d2) (w 0x1fec5b28879013e 0x64c13e84250882 0x73c0c88c25076e 0x2f343cc8b5b09c6)) (q (w 0x2cbc3ff87e50066 0x30fa597c23f0e66 0x19ac270851b0a5a 0xcc1ae835b17ca) (w 0x14241db83bb08a6 0x1ccc3f281c5184a 0x255211fcb2f047e 0x1cce29a83b78a5e))) (q (q (w 0xfac23a86430d2d 0x1ac45e4495587ce 0x3643cc4b2f8a1a 0x36628d848d165e) (w 0x123628681c50ac9 0x36611f881701b2 0x2262597c5c11885 0x7142b54b5b824e)) (q (w 0x205c35880d90e66 0x13f427040d9847e 0xd641ad83ac8e67 0x2d9606c842500fe) (w 0x159a5e4c4571859 0x205c0e78bdf8d62 0x2d943cc84fd047e 0x2d9606c83bb0ff6))))))) (q (q (q (q (q (q (w 0xeda5e7c64f179d 0x3645b283b78822 0x1ac42e6866096cb 0x199a60ec23f102e) (w 0x30743e74c258b8a 0x1ccc1dd4b6596ca 0x18f431c80d90066 0x10ec06c83b716ca)) (q (w 0x316c40140d981b2 0x205c06c84ad0972 0x3661ae835b047e 0x8fe06c8c0b100d) (w 0x58a1dbc33305b1 0x146c35443bb8212 0x302e08e82f896cb 0x2fbc3288a291879))) (q (q (w 0x201c62e86ab1036 0x2fbc3308c1d81b2 0x193c26d880a985f 0x1f3c06c8807185e) (w 0x2fbc60e8669060a 0x200c3288660985f 0x2fbe5f78c1d185e 0x36440384b118b9)) (q (w 0x11cc1774bef97de 0x10fc04b80cc983b 0x30d65f78c56985f 0x206c61fc34511a5) (w 0x206a621c4e309da 0x311e19483451222 0xdf25fcc0d917f1 0x1904322857b0da2)))) (q (q (q (w 0x206c2f28b3b14be 0x1f946218c4717f2 0x200c4c487ff179a 0x1e6406c8807186a) (w 0x22743ff46d197de 0x1e643f28307179a 0x2cee61a880317de 0x53458a86d301f1)) (q (w 0x203c3d98b1306a6 0xb545eb800b000a 0x1aac40d81bb1676 0x88406c88070da2) (w 0x2fbc3cc87fb00fe 0x2f344f84005965e 0x3062005c5cd17ae 0x262444e86ab0602))) (q (q (w 0x30d4401835f06ba 0x1b4600287cf0b9a 0x1f3c368800b0ffd 0x30d44018651000a) (w 0x3644038bef0f32 0x2f5c0dd8750800b 0x2e5e680d9100e 0x1b4631484130c41)) (q (w 0xb04369cbfd1459 0x2c3ff81bb027e 0x27c600280d9100e 0x28b61af835d17a1) (w 0x1ffc0dd813f0da5 0x1406c88070016 0x203c3d98ad28da7 0x203e5fe88688f67))))) (q (q (q (q (w 0x201c0dd800b0ffe 0x2b4e2f2864501b2 0x1b4c5698a2d1035 0xb3c54646d393e2) (w 0xcc55186d306ae 0x1b4e00587ff08a2 0x27c60028c33102d 0x80c10c85971015)) (q (w 0x1a43be82bd0492 0x242c6008c2115ea 0xd7c1ac835b0ff6 0x3644038005102e) (w 0x205c61889f10da6 0x203a369cbf5000a 0x206a485c66b0bca 0x2c3ff890b0cda))) (q (q (w 0x3644038be50376 0x274a005c6d30fca 0x146c2a546d381ca 0x27c630386209217) (w 0xd5a516c51517cd 0x205c1bd87fb0b12 0xcc5e384ab000a 0x1626005879914d2)) (q (w 0x12142a48803036a 0x364403835d06b6 0x2c0e38798951b 0x1df421787fa9547) (w 0x16240da854d1546 0x1e62569c0d9100e 0x1b1a597c00b0382 0x15461d835708aa)))) (q (q (q (w 0x47459781ab02c2 0xcc569880317e2 0x1e6408880d9100e 0x2a36546851b0016) (w 0x12ac569c9291005 0xd6c51687e5151a 0x1e6406c880706ba 0xd5a516c4e30016)) (q (w 0x1ffa546c087011a 0xd742718a2d08ca 0x1f9c5464a2d86b2 0x2cbe17f81f7049e) (w 0xb3412588c506ad 0xbbc13a8a8d1426 0x303c59787e714ce 0x2f5c3ff811103ee))) (q (q (w 0x201c40887b505fe 0x206c005879901b2 0x1440b8c290b5a 0x23164bc85a2800b) (w 0xd74551858915a5 0xd641d5842f0efa 0x36440387fb06b6 0x206c0028bf90ffe)) (q (w 0x1eca002c81b187a 0x12ac382458984ce 0x1d423d9c1110efb 0x3941a28193036a) (w 0xb543d987ff08d2 0x1e64019835906ba 0x200c33f8a2d0016 0x1622005c005047e)))))) (q (q (q (q (q (w 0x6f41a782870446 0xca416c8bff1276 0x2f9461b869d0cea 0x201c00587e50586) (w 0x142f28a2d01b2 0x115c29b849e800b 0xce22b849e8017 0x3662bf8c2b0af5)) (q (w 0x6f41aa423f8c8e 0x1d4635788d28b13 0x11d23ccc4b70cc9 0x4441774a2d8a0e) (w 0x2a8e2e08a06951b 0xbba569c4e30d39 0x802597c1f701fa 0xd141784b3b84f2))) (q (q (w 0x2f46239857e979b 0xbea5f3c0f1110d 0x7c3aa48919122 0x2fbe41b801b002a) (w 0x2fd607e810d0ea9 0x127424f839b1695 0x28c4634b4b8ca6 0x41c3aa48c78736)) (q (w 0xb341754bf981f6 0xacc3104bff83ee 0x300634f89650c0a 0x256a60cc4470911) (w 0x30862d185a50ca6 0x30a61f184c7077d 0x21ca615c4b30cc1 0x10c1004c31824e)))) (q (q (q (w 0x30d62bd82771867 0x1a5c3208c378afa 0x30ee35585e511a6 0x2c7a61ec11705dd) (w 0x1b12621c26312ca 0x278a623c0eb01e6 0x7c3b74c4989da 0x315e3d480150036)) (q (w 0x316622a81050d8d 0x98a62dc1271211 0x1b146144c5d862a 0x1a1c16d8685005a) (w 0x4cc46e4c6385b2 0x31b607f847898d7 0x58a637c3370d0d 0x118c4e94c718976))) (q (q (w 0xb64137868898e7 0x14c2444c75866e 0x242263bc12b05f6 0x148c43949098a46) (w 0x75c0ea82f698f3 0x75e25b8a6283ab 0x1d9263dc4e31221 0x1abc47c4c7d8e3a)) (q (w 0x11040e880ca91f3 0x22fe45f848683a3 0xdf263fc64b05dd 0x7f45004c8183fe) (w 0x3216194869c9907 0xeaa463c085118d 0xc0c5b44c8787be 0x32262e5866696d3))))) (q (q (q (q (w 0x1a8a645c3f106f9 0x57a646c66d0a46 0x13b444d4c8f8382 0x11540b686c69923) (w 0x32562f186849927 0x165264bc2ff1201 0x4742524c998b62 0x16942078c209937)) (q (w 0x327e20c895a993b 0x12e43344ca18b46 0x329627189589947 0x329e23284e316dd) (w 0x15b2654c46f1769 0x19cc31b4cab8822 0x32be1ec84f6995b 0x2bac1fe862d1251))) (q (q (w 0x32ce212854a9963 0x182a65ac5c71311 0x104e31086290826 0x145c65bc04306f9) (w 0x190434f857d0af6 0x10ec3144cb994be 0x142c5354cbb8bd6 0x11442538a7e94d7)) (q (w 0x5c433e864c997b 0x32fe19280df0cfb 0x7623a7c35f0e9d 0xd7c39541d986be) (w 0x15c61af85708e57 0x196a1afc35f0e59 0x4445fa465b88a2 0x2eae3278baa8e5b)))) (q (q (q (w 0x10324aac3e912a9 0x4ec463440d8d56 0x2fd62e88c28918f 0x222a597c2ff165d) (w 0x5c5c64c2989fe 0x20260888808971b 0x2072660c1b71881 0x170c600481d8c72)) (q (w 0x2c1e0e18b069803 0x16962d2863b0b51 0x30ea2d4c2cf165d 0x13c443a4b2f8b8e) (w 0xfbc1f9819490eb 0x139427583be9877 0x33162878c3e9987 0x1a7c4f286431749))) (q (q (w 0x45c1a285150d36 0x2e4652d8b9093cb 0x24f6519893d0f39 0x836106806b0459) (w 0xbea35ac1d50d69 0x140c4604a338416 0x173450348c18cee 0x1aac2f28cb8974b)) (q (w 0x331e1f8869e9973 0x5223f3c1050fcd 0x32da664c12700fe 0x33362be8ccb87de) (w 0x333e2f2840d0af6 0x334622781210911 0x12fc2b34cd3870a 0xc4618882f699ab)))))))) (q (q (q (q (q (q (q (w 0x276e14489db0b29 0x12141d584451025 0x17b41a1869e9027 0x17b617f8b708687) (w 0x2dc609482cb05f5 0x26f627889bd08c9 0x1194343802f1281 0x3d24a0c1d508ce)) (q (w 0x335e0ea86b70d9a 0x7b266cc2ff18e1 0x4bc3b84cdb84ce 0xbc1d94cdd8266) (w 0x32ae655856699bf 0x49c094812b19ad 0x338e287869c99c3 0x339621d850d0ad1))) (q (q (w 0x1a1a673c4a71459 0x6dc5b34ce9866a 0xa7413e8c5c96cf 0x6b446781910326) (w 0xbdc027812c84fb 0x16c24e4c5d85f2 0x4e45a5405780ae 0x33ae00e80110a66)) (q (w 0x33b633985270d45 0xe42677c88d0d49 0x2ac42b24cf18e42 0x149c29488d49563) (w 0xb1443d4cf383aa 0x152c1ec854899eb 0x28e60ea8a3899ef 0x1ada4b6c1d512d9)))) (q (q (q (w 0x75400646b783aa 0x1ae60ea86b8801b 0x1b1249fc1d5127d 0x7544d346c583aa) (w 0x1b060ea86c0934f 0x102a381c1d50e05 0x7544ec440b83aa 0x1afe0ea86be93b3)) (q (w 0x95a37dc1d50df5 0x75458d425783aa 0x23560ea88d49637 0xce258ac1d51629) (w 0x754571433983aa 0x1c360ea870c95c7 0x2972577c1d515dd 0x7545b04a5d83aa))) (q (q (w 0x318e0ea8c6296c3 0x1ca20eac1d5188d 0x19445c44c478206 0x1eac25588449713) (w 0x12a425b87a099f3 0x12c43cf4cf999f2 0x41c40c4cfb905e 0x1bdc1094cfd81f6)) (q (w 0x1c8c39e46f78d82 0x1c0a657ccaf19ff 0x269c3b24d018d82 0xaac46a4d038c02) (w 0x33ea683cad51a0b 0x1e3a67dc65519f2 0x1bba684c82d085e 0x1aa2685c1eb0d82))))) (q (q (q (q (w 0x12b45ba4d0d8a52 0x344629186a89a1f 0x7c00a801b0ee1 0x1b141df4d13909a) (w 0x145c2818c569a2b 0x109c1c083aa9a2f 0x346e2e486209a33 0x331a68ec20f1275)) (q (w 0x9fc0cc4cc787de 0x7744e142818502 0x4dc02b81609387 0x1bf439c84f29a3f) (w 0xb6c0168d0a9a43 0xa3449d4d0b85b2 0x13a446a8a851a47 0x349619b832f09e2))) (q (q (w 0x349e29483810909 0x194c10c839b0b4d 0x34ae0688cd69a53 0x34b6290851d0e4d) (w 0x1592697c2890c01 0x3452698c3f507d6 0x46423d4d3386d6 0x17642ef86989a6b)) (q (w 0x34e665b857c9a6f 0x17742ec83c70af6 0x34f602d895a9a77 0x168269fc5bb0b45) (w 0x176c6a0c5a300ca 0x1c741c84d438bba 0x7643934d458e4e 0x2fae1cd8bea9a8f)))) (q (q (q (w 0xbda6a4c58f05ed 0x35361618d4b8416 0x34ea6a7ca390d49 0x82c4cf4d51913a) (w 0x354e105822e933f 0x16926aac32f0e05 0x1b146784d5786fe 0x35662dd885499e3)) (q (w 0xdf26adc86910c1 0x30cc2bd4d5d8082 0x176412d8d5f8afa 0x41c0af4d618bba) (w 0x359609484869ac7 0x359e07e810d0e1d 0x35a6031805f1445 0x5926b5c06112f1))) (q (q (w 0x187a0b2c13101fe 0x35b642686b10882 0x350e2d18d4312f1 0x35be12f85db0bba) (w 0x2ac4232802f19c1 0x142441b84471832 0x6d4199856509c6 0x21c41a9834f0a36)) (q (w 0xdfc6b786531086 0x1abc43082a31022 0x176c2ec84410c3e 0x2ac612f825b057e) (w 0x146c6b7c1b512d5 0x21c4030805d06a6 0x218415185a512f2 0x1764220861f0d5e)))))) (q (q (q (q (q (w 0x97c12d82bf0bb6 0x18c02f896a9ae3 0x97c329895b1ae7 0x153c2af8d43079a) (w 0x110430f8d711562 0xafc2ee85d90bb6 0x24da2a7c25f04b6 0x25e429d806100ba)) (q (w 0x16842d286530696 0xf441e682610bb6 0x96c15f854f0bba 0x70c6b9455f84be) (w 0x148c62d493784be 0x80c49b8c209563 0x176c23f89350a76 0x21342ee83d1079a))) (q (q (w 0x157c12d82bf0a9e 0xe6c462454f84be 0x176c2a788430ca6 0x16ec2af85dd04be) (w 0x157e15183528a9f 0x6f4462c2bd0f15 0x153c49bc55f126b 0x17644b44d43909a)) (q (w 0xb0417549698bba 0x49c54d889e9ae3 0x35de4b4854e9aeb 0xca41998ce310c1) (w 0xa8c2ec85df069e 0x16fc6a18d770fea 0x1144673454f8a9e 0x1bcc13686fa99cf)))) (q (q (q (w 0x35de28d89329a87 0x1fd249ac9351099 0x338c2f688610666 0xaf43c581b70f52) (w 0xd3c1a98329126a 0x18fc15185d90bbe 0xca41998d5a8bdb 0x1a726adc5d90bbe)) (q (w 0x20dc223857b194a 0xca41998d5b10c2 0x32962ee85d90bbe 0x17642be81e312a5) (w 0x356c69d4d798bba 0x120c17e4d799af2 0x35f622684849af7 0x4246bfc13502bd))) (q (q (w 0x25a43fa4d8185fe 0x16bc4144d799af2 0x3616199834e9b07 0x361e19583310815) (w 0x21826c4c87710c9 0x4241774d8b9b0a 0x1944504884c9b1b 0x363e33486670d62)) (q (w 0x1104426852313ed 0x195c421861f084a 0x36462ec85db0ca2 0x364e42184511a75) (w 0x1934358884d1562 0xc0c3d48d910cc2 0x15f46b08d8f05c6 0x17742ec85df0416))))) (q (q (q (q (w 0xafc3ef854f10aa 0x363e6bc825f04b6 0xd4a6c8c9a71669 0x12c45044d958376) (w 0x21341058d950f52 0x176c32e861f0882 0x153c42a82a30bb2 0x97c12d82bf0fbe)) (q (w 0x2a5e2718a969413 0x20dc4218baf1051 0x153c42a84b70962 0x2ac46a888429b2f) (w 0x363c6cb87a91412 0x17642ed8d6d1af2 0x97c12d8d79057e 0x282603f8d52857f))) (q (q (w 0x2b5e1058ad705ed 0x2332504c5b11411 0x1dc16588cd8d72 0x354c17e82f700de) (w 0x204423f8a090416 0x21543ef85b11052 0xafc42e8d790a9e 0xe1456b4a098546)) (q (w 0x20a450488431aa3 0x215415f885d0b62 0xafe6bc87df0a9e 0x294a504c3851741) (w 0x2822529c38d0256 0x4bc4804ba18416 0x13a4341490181f6 0x143c34b4d6d8cde)))) (q (q (q (w 0x352e1608d4a9af3 0xccc3fa810905e2 0xd3c1948d3710c2 0x34de2a788550546) (w 0x362a6c7c5c7057d 0xbac49a87f519c6 0x192c1a9834f0652 0xa8c2ec85df094a)) (q (w 0xd4a11ec2bf047a 0xe7c49acd73036a 0x153c15183cd04be 0x24dc426423d847a) (w 0x17b411e49378a66 0x78c6b8423d926e 0x353411583290fea 0x16b4151834f05ee))) (q (q (w 0x8f43ef820b057e 0xbf211ec54f10aa 0x6dc46245ed8416 0x1ea42f687df06a6) (w 0xa8c11e811d026a 0x1f7a11ec54f10aa 0x78c69b48c58b92 0x1f7c105861b0456)) (q (w 0xa8c11e8241061a 0x153c42a82bf0b5a 0x1fc118423d9b1e 0x12845bf81608c37) (w 0x2dfe2e482be926f 0x82c56b8d7b1265 0x16b45bf87df1a6f 0x210c2a78855057e))))))) (q (q (q (q (q (q (w 0x102c3b6423d847a 0x153e032839e857f 0xb625bfc4ed122d 0x17642be4d7183c6) (w 0x8f43104d7b8bba 0x1a126c5c5d90bb6 0x194450b4d8f8cda 0xc141818d60942f)) (q (w 0x36663558d8a9b2f 0x148c6cc887110c1 0x285e6cb8a171086 0x285c6cbc6b11099) (w 0x148c6594a179b16 0x213442181bb0c46 0x17642ed84b3113a 0x34ec50b87a9047a))) (q (q (w 0x148c3534a178cce 0x19444218d971967 0x21846c5866d142e 0xccc4a94a179b32) (w 0x28e26cec7f51b37 0x32cc6c94d9f89ce 0x195c2ef82e30c9a 0x21843368d8b142e)) (q (w 0x36746bd85dd1b32 0x36644308d7b03c6 0x29ca32bcd8b1b2e 0x171c32b4a178416) (w 0x29ce29185468caf 0x11e26bdc0f111fd 0x177c6bc4d8b8216 0x292c5a54d798bb2)))) (q (q (q (w 0xd3a525c1c9026a 0x17c1cf4d938652 0x366603a8a5c9b2f 0xb6a6cec49d1085) (w 0x47c0a34da18652 0x36964b487de9b47 0x39c197833712d9 0x8b416e82d90046)) (q (w 0x173c12d81e30402 0x369e3fa87df1022 0x1a8a6d4c2c905ed 0x36b62928dab8bf6) (w 0x1aca6d7c02f15dd 0x36c632b867f0a7a 0xec41bf83851b39 0x367632b885d0b5e))) (q (q (w 0x210c69480b112d5 0x4746ce8855024e 0x1e2c03d81b70296 0x15442b0855b0882) (w 0x97c2ed8623084a 0x8f42ee85d9079a 0x14cc25385648aa3 0x13a458e45618a12)) (q (w 0x21342e485509b3b 0x1104660878a8aa3 0x36d635f875a9b67 0xf8c13585e3158e) (w 0x173c488868506aa 0xeba6dbcb130cda 0x25b40178a850b22 0x1fd456781e3045a))))) (q (q (q (q (w 0x36dc1948333066a 0x52c0a680d101ca 0x16d440885cf1626 0x1f7c03f865710ba) (w 0x21f441b4db78f52 0x271c1c288430ac2 0x36e632b885d0b6a 0x18cc163896d0b2d)) (q (w 0xb6c1d0836f03ca 0x3c46bd8cf505be 0x21742da88110b9e 0xaa44b64cf58cae) (w 0x8b41188023058a 0x16040f182011b4e 0xe1466983af06d2 0x33d441b85611086))) (q (q (w 0x96c16a83331b72 0x20442ee85d90b9e 0x1fc32b885d0b6a 0x1644116425b8fbe) (w 0xda42c08a8503c6 0x17742ec89c70766 0x1fc32b885d0b6a 0x1cc46ce870092db)) (q (w 0x173c1d083830866 0x13a44df43a19022 0x2a1448886850bf6 0x78c11882a9069a) (w 0xe841d783690b02 0x17742ec85cf10ea 0x21742da866d1022 0x348448843a18cae)))) (q (q (q (w 0x349c242834d0a4e 0x11ec0f184450462 0xebc1b483d70b02 0x14242b08843070a) (w 0x25b41d08837022e 0x6d40db825b0fea 0x20442ee85cf1b6e 0x1fc32b885d0b6a)) (q (w 0x1ea442687df1b66 0x1b0458a425b8bb2 0x1cbe39784328743 0x36cc311825b1ab1) (w 0x36c442685510fbe 0x1ea411e85d90bb6 0x11043c5425b9052 0x15460dd81b7109a))) (q (q (w 0x17642ed8db30c49 0x100c3934731847a 0x15342a584e709de 0xbc4d38731109a) (w 0x52c0a6805101a2 0x20a44e3807f0766 0x18842d688110b9e 0x176c3128551084a)) (q (w 0x1884462823d0bb2 0x8f42ec85db04b6 0x10ac6c8425b8f52 0x78c2a68549041a) (w 0xd1434e8acf09c6 0x177c56f80f10fea 0x39440885d90b9e 0x16d40a5814d01a2)))))) (q (q (q (q (q (w 0x6ec3ef882900fe 0x96c43086af109a 0x1cc632b885d0f52 0x203e2ec85df101d) (w 0x10ac1d983dd0a99 0x1cc44078836918b 0x1abc42687a90376 0x1cc66ac825b10c2)) (q (w 0x152c028802f1b21 0x188c21289c70766 0x53406888c50e62 0x20a403f85b50296) (w 0x176c357884d0376 0x8f440885d90b9e 0x218432b885d0f52 0x1e2a398c7df04b6))) (q (q (w 0x15443ef84411882 0x17642ed87310c4a 0x1532407c7a9047a 0x1544407884d0562) (w 0x177c3988625084a 0x1ea411e85d90bb6 0xd42158c25b10c2 0x25a469d87f51ab6)) (q (w 0x1ae438445518b92 0x1c26157807500da 0x1abc42681bb0aa1 0x96c1588d1b10c2) (w 0x1ea411e85d90bb6 0x177c1a28ce284b7 0x1fc1d942b18bb2 0x276410489a68aa3)))) (q (q (q (w 0x1ea610588548e63 0x203e33784c70d05 0x25a609081250d89 0x13d24b6c025134d) (w 0xf74391c7230e7a 0x34ee275854c99eb 0x35662ee85d90b01 0x1bec3794d7b86d2)) (q (w 0x36c654a870c9b4f 0x21526d9c4030755 0xffc6d94db78ca6 0x369e6d382129b67) (w 0x269a158c2b110c1 0x8ac117812b004e 0x34bc14682fd16e2 0x1c9c38087630c02))) (q (q (w 0x26f26dcc8110b9e 0x16ec3114dbb888e 0x58402a80b10882 0x97c2ed84b50222) (w 0x96c11e85d9079a 0x96c0e4825f12d6 0x8240118d0280ab 0xbf438782cb040a)) (q (w 0x474097813305f2 0x36e46dd883700aa 0x146c4088d3710aa 0x149c33686a50812) (w 0x156158887104b6 0x325c0af80870161 0x96c17f83cd04be 0x97c12d896b0212))))) (q (q (q (q (w 0x2340fa8244992f 0x4cc17e870f0406 0xbfc64b811d025e 0x8f40e480550fbe) (w 0xac4438851b04b6 0x5840448b4a80ab 0x2b5c6b380b110aa 0x12743ef837f1ae6)) (q (w 0x4d40e4896b192e 0x146c1e6825f0f8e 0x210c25782b110e2 0x96a02ac25b00aa) (w 0x1abc6bc40b18212 0x11f20fac84d10c2 0x75469042b18072 0x10242638bf5009e))) (q (q (w 0x21c44e982f90d4a 0x24441f182c31276 0x7d433683330d0a 0x7d63fa88110b9e) (w 0xefa02ac84d00aa 0x45448747c7880a 0x2342d4870e909b 0xbf25fac25b010e)) (q (w 0xf40cc4d038406 0x21742da8da49acf 0x20a46bcc5ad0cae 0x20a202ac0551b4b) (w 0x195c42e8dbd8b6a 0x370613382d89b7f 0x1e2a02ac05503e9 0x6d40e3854b085e)))) (q (q (q (w 0x28c0b6870e83eb 0x25ac0d6878b0046 0x1d8c0da81bd0d72 0x10146dc860119ee) (w 0x1aa454582051252 0x4ac094893310ee 0xd2c69b8b21023a 0x14ec408826104be)) (q (w 0x11fc1e883cd0a7a 0x36e63ef80550a46 0x33dc1a98d050f15 0x24a40da81c7080a) (w 0x1aa45458c97051a 0x2c8408e893310ee 0x96c40885cf15ce 0xf441e6853d0a76))) (q (q (w 0x36e402a852308fe 0x14ee0848cd887a3 0xb622cac62b0b29 0x1bec35c833103d2) (w 0x164464bc2130de6 0x21dc3548929051a 0x2c8449d81290256 0x2b9c40885cf0586)) (q (w 0x884682c0550a46 0xf461e887f51b72 0x2cf26b1c08d1ac5 0x8445294b3d89de) (w 0x36e6548870e94a7 0x1db41bf8aed1a5d 0x80c114840b0b56 0x194c4998ae70d52)))))))))) (q (w 0x17742e785db0b0a 0xaa402a83d11086 0x82c4994229854a 0x20a411488551b87) (w 0x88c16c4229869e 0x88e161834f1276 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(5,1108005919353659542),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(25,9076798003793396162710),(42,1925216),(43,999917878961578119),(88,15772065941),(108,8560307171481238175876),(111,12081062043),(178,65289927318509556509859976),(188,1121523314164293729),(190,6789122479188067025031),(206,7674638251220450508936),(208,8744680027829260558468),(232,8301827550826086908040),(233,2150098843603531992132915086540804),(234,15089819494550180372486),(235,9187437930889862357145),(236,26643054691),(245,1315075283132653572),(246,1315079681447600132),(250,8670694878302645764169),(256,810742502202318980),(262,3837386660635610390535),(265,10847144907794660253702),(270,90713736257556),(271,126455515504774),(273,4026966057),(276,1058403093345435689),(281,1044959372122824868),(284,117661570228391),(286,1925297),(287,8560239617486827618436),(289,1153058408301527209),(299,1806001728584532012),(301,1925272),(318,4746633559128831132590811559149716),(320,1067474069577007252),(325,3355828239),(344,8117540287059636330629),(351,1652879341253935148),(361,102266662445202),(368,990895282853150867),(370,47833453846550),(392,4094124070),(401,9076770979996205965462),(402,1108009767241474203),(412,37480611392548597437677612),(417,1153060607593193645),(420,1135011022027194523),(427,80273342496835),(431,26374619235),(432,887298196832829572),(433,896305396087570564),(434,950348591616016516),(435,124804368744580),(440,1459208065542299652),(441,1459212463857246212),(446,116561924366468),(455,12027664488512367419398),(456,12027736546106405347334),(457,12027736550504854511622),(462,7674606730971398152334),(463,126457663250566),(464,262463237744567271133242507268),(475,68723033915428),(477,7969822201690503454870),(479,15053020595190753755202),(481,923326993851793540),(484,932334193106534532),(487,986377388634980484),(488,15771435095),(489,119860593524899),(515,4058707082415199346758),(517,1842030525603495980),(518,139104932823224),(521,9445795942810135167150),(558,981902380739747986),(582,1013431976446263501),(588,127558517104804),(590,999917878962077846),(593,130304208502836),(614,52232909922324),(621,56631359103017),(669,5030592243528567699616438848528534),(679,126457663250599),(680,3837283095438514528281),(687,1450016),(688,1013428127954239648),(696,26106183779),(708,53330340872209),(714,554003234286264358),(717,990910679572709445),(718,68010194893611054185111712),(722,1071984270166769830),(724,99517144965267),(753,200118431744044),(758,6912548886),(762,1153045214564942040),(763,77380034150467026522439764),(768,1648378493358686254),(773,131407076245678),(781,3837251556495415607321),(811,2040043),(813,1121518367436087446),(830,76171403451734880096239771),(839,9187325324955051303060),(858,22972247214609227875139588),(859,1751936540138848260),(860,1769950938648330244),(861,117661100007558),(862,53332152623124),(863,1751958533056086060),(864,1823994134176776196),(865,3318039),(866,1842008532686258180),(867,7748447747163028619411),(871,3252501),(872,1153051262549876912),(873,9999712309),(874,3350805),(876,3252503),(878,1153060608666992819),(879,3350807),(880,3186971),(886,3252517),(888,3350821),(890,3252519),(891,252559716987521837668862312452),(892,3350823),(893,1769972931565568044),(894,14352044320389790793794),(895,436896998315434009),(896,14499618272979467206722),(897,1819512527466643500),(898,990910679707459732),(900,12130544221903226470881691335905116169),(901,3350833),(902,25389877416323669033009156),(903,129202415255684),(905,3252549),(906,3285317),(907,3318085),(909,3187015),(910,3252551),(911,3318087),(913,307041169819187842248950251586),(914,14942340130748496445506),(915,14610298737421724516418),(916,756685010740740136),(917,27381252195),(918,815235655193903188),(919,262472305868950137102397882384),(920,2150098843603384418182525842767876),(921,9224385468831423414426),(922,3318097),(927,3318109),(929,12950091770787864870978),(931,3318111),(932,80273342496875),(934,3187055),(935,27112816739),(936,139103322210492),(937,80273342496840),(938,954843394345042004),(944,1134987379439861884),(947,963850593599782998),(948,1035908187637710950),(951,684627416702812184),(952,1008886589873487968),(953,810728206269186100),(955,9482747974450886811784),(958,990910129816936596),(959,65592084914381524554621062),(968,7674638252319962153096),(972,9445854497300731592857),(973,8338811117012024787004),(980,129208051638311),(985,990910129817165977),(987,65289853454939626171441202),(990,3837251556495415623705),(995,123314529255307582965866562),(1000,1117012568181407864),(1011,959367887847760019),(1022,7859069664260307075112),(1024,1035926876180766772),(1026,7859263343234412232836),(1028,544758907138954726934582444164),(1030,1153060608667197628),(1031,68726725271643),(1033,4462657519994195737160312458649670),(1034,136904700829793),(1036,1116972980930379896),(1038,138004213055654),(1062,120960776315013),(1074,463922444504809545),(1075,463924093772251215),(1076,1139548160517644476),(1077,1139548160517644349),(1078,382835107532316694),(1079,846777897163497605),(1080,1024094),(1081,51682885672982),(1082,68725181653069),(1083,770131),(1084,108313439240333),(1085,382838957232504857),(1086,46733271146521),(1087,923346238124015764),(1088,972895731307806868),(1089,846776246755033110),(1090,1071984270166614182),(1091,47830903496724),(1092,140754468946140),(1093,140754468700379),(1094,1007638),(1095,1013432525396541492),(1096,51682885287958),(1097,563000534983155732),(1098,1130524467246309524),(1099,633901773859697305627943149716),(1100,434198),(1101,50583374045204),(1102,1121523864994226360),(1103,47834259308569),(1104,846776246486589580),(1105,84122774044758),(1106,130306355986516),(1107,1013430876867567764),(1108,8302007711854148894856),(1109,977347095474798616),(1110,977365239832772680),(1111,977347096280104984),(1112,8117540287063797440665),(1113,936832844864536709),(1114,51682885673030),(1115,833265447134494760),(1116,8302007694811517321352),(1117,977365238222061640),(1118,139103792021700),(1119,60479448473622),(1120,140754468692149),(1121,833250051756556328),(1122,3837359658831538552840),(1123,1040449722765156487),(1124,855768601864618126),(1125,1112492474403037332),(1126,25994340200031293565616132),(1127,999883789940473998),(1128,3557064724),(1129,140754468700348),(1130,262470492037476332793191841836),(1131,999887088274006158),(1132,959370087072440467),(1133,7047444454062500708488),(1134,972861642219094152),(1135,84122639433780),(1136,1139529467276443796),(1137,127558516768877),(1138,1053947328648847525),(1139,140754468577468),(1140,47834460618772),(1141,977365239832690760),(1142,436900845800652817),(1143,9297843613625530097688),(1144,9445854497302006636713),(1145,1044936279962443912),(1146,1013428677844189334),(1147,770139),(1148,1139541563179540688),(1149,1153060608801570992),(1150,633900564823228753952791756952),(1151,382843355748802580),(1152,828755250437578897),(1153,999919524538138766),(1154,8302007727800557535380),(1155,1126021967399051411),(1156,6510272534),(1157,122602056712224),(1158,32988100558865),(1159,990910679572709509),(1160,8389361724),(1161,127558517137613),(1162,9187433413538822389784),(1163,8389361717),(1164,7969822195093433688197),(1165,1008928926440472731),(1166,67707742001203571661652110),(1167,9076816018191502762162),(1168,45633759518740),(1169,68727664771125),(1170,13540387581146570522690),(1171,274854729019115366590001463342),(1172,53332153090118),(1173,70126036348732513641111590),(1174,963817602008948745),(1175,53332622934041),(1176,770099),(1177,770086),(1178,999908530361262128),(1179,40878426359450087458638480498427609236),(1180,69823731201487537983512728),(1181,434214),(1182,83572547723273),(1183,262468981064678267941168398340),(1184,170161456337568176345753891790966115942406),(1185,8707908162155446968402),(1186,20771337609745775837261064124471197700),(1187,9335106447525834768546),(1188,959382182504931349),(1189,130300517498940),(1190,3837233538248413872133),(1191,436895898602676292),(1192,68727664902197),(1193,4026966052),(1194,9445872495206566863053),(1195,53332153114694),(1196,108308070047826),(1197,117661570228358),(1198,1126021967399051474),(1199,16980336855),(1200,5838782489),(1201,1139538264241840292),(1202,1139539361270186146),(1203,1153058409375654104),(1204,15089828501747556081668),(1205,999894785526513806),(1206,14647012043646870560774),(1207,81919790981188),(1208,47834460635161),(1209,8560307153885360767068),(1210,130300517498972),(1211,15905824860),(1212,95668787273862),(1213,109413085282471),(1214,262470492037476336092465086468),(1215,7674638264415596716168),(1216,1826941),(1217,8389492828),(1218,1368117),(1219,9335160511064878760114),(1220,1153058409375523029),(1221,1007654),(1222,68725986992188),(1223,6510051353),(1224,68725986730009),(1225,8389042208),(1226,936845489248256136),(1227,101716705206406),(1228,68723033899040),(1229,990909030104334357),(1230,53332152991769),(1231,56628405936150),(1232,83015275585544),(1233,1153058409375654072),(1234,68725181423641),(1235,1787965337157812228),(1236,8560307132444682453029),(1237,238708374114467845),(1238,50583239548948),(1239,436899746758729745),(1240,53327991832584),(1241,103912238432348),(1242,1121531562716569784),(1243,1237030),(1244,9076816018191838306482),(1245,136904701649080),(1246,563017029335531597),(1247,32947139699609123953328172),(1248,66498779337643682792120370),(1249,8634116660276118233255),(1250,46732801245209),(1251,3837283095438648746009),(1252,122602056810528),(1253,436899746289025041),(1254,67623992074260),(1255,563000536660877337),(1256,54407860551667615931891737),(1257,4026966036),(1258,8389042196),(1259,563003285439946777),(1260,1783483730447679532),(1261,468430989384081446),(1262,563009333223923732),(1263,1053946228801650850),(1264,68725651431484),(1265,563000536661000252),(1266,140754468642997),(1267,382843355278901268),(1268,382835107532316680),(1269,1466406),(1270,382835108740366361),(1271,563003286044188704),(1272,9445795942808591663279),(1273,1368114),(1274,972894631594459229),(1275,53332622835737),(1276,8117414157133011886213),(1277,1139548159443697837),(1278,756683907134595081),(1279,6198754567247072796692),(1280,1139538264241578148),(1281,108307600261140),(1282,972894631594008597),(1283,1139547611433074872),(1284,3837386689776091471910),(1285,963862685744357416),(1286,17593863831559),(1287,47833453740057),(1288,945853788350218387),(1289,1044959372659425413),(1290,9187586561773334364313),(1291,4058752127208035786793),(1292,136904701427878),(1293,9335174028461703037104),(1294,990912327162527892),(1295,9445854489604351402137),(1296,972878684850667668),(1297,999903581149773966),(1298,9187586561773334241433),(1299,563003285440167968),(1300,9187586561773535666329),(1301,53332488618001),(1302,9335065929974743187652),(1303,74357239914028594649227462),(1304,9076811514592278274246),(1305,56628204609558),(1306,140754200355000),(1307,8117414164280978440340),(1308,33551491928950896100589612),(1309,468430991665971238),(1310,1108016365787996326),(1311,65288783476258500376731781),(1312,3394583760616297144391),(1313,8389509214),(1314,9445746394417134698656),(1315,9445746394417134690464),(1316,8597155632980245651604),(1317,571996308418526274350874902681),(1318,136904701575352),(1319,846777897163456665),(1320,1121523315909263513),(1321,57181517570055),(1322,1126004373065261234),(1323,846777897163235461),(1324,990895284665188500),(1325,126451958226985),(1326,1787965337627713540),(1327,140754468946108),(1328,9076843046387410083975),(1329,7969952822025031950489),(1330,1022420481855627428),(1331,1022418282630906004),(1332,968391031027835033),(1333,77380587521266241387331744),(1334,127008023036070),(1335,463918595878494230),(1336,140754200232120),(1337,53332488675408),(1338,7674638256168252801159),(1339,8117414159882596286597),(1340,1139540462862303355),(1341,8781650092566125265041),(1342,139104933036216),(1343,9335065929974743187604),(1344,1108016365787996358),(1345,7969952822021810364549),(1346,1024110),(1347,138004548583588),(1348,9445872506202152796324),(1349,794715),(1350,7859141737249454194841),(1351,968371786755506323),(1352,14429888659),(1353,180243),(1354,204819),(1355,121510061416542),(1356,53332421550112),(1357,679958),(1358,1153060607593251003),(1359,1826938),(1360,468430992672604201),(1361,1139547611433066680),(1362,990910679573217461),(1363,1139529467276443829),(1364,8117540287063797440645),(1365,1117015317564457080),(1366,7674638256168252801157),(1367,27490542338055),(1368,6510272537),(1369,76473782525615021933346836),(1370,6494033124651959386247),(1371,328785314934104086),(1372,16912310332),(1373,9297816618419400769660),(1374,8389484636),(1375,67076786634811),(1376,8389361723),(1377,9150580475938649784440),(1378,1117010915222388856),(1379,8187682863),(1380,1130525566757953671),(1381,6308634671),(1382,107),(1383,74960337607122626161082516),(1384,401455),(1385,1139548160517439581),(1386,262470492148165809933201719312),(1387,57181517430825),(1388,3288719382),(1389,68725651152941),(1390,468430992672219143),(1391,382828510462550021),(1392,3837386691975651647561),(1393,168797668150216573936684183442075429158916),(1394,876638),(1395,770107),(1396,990910129817288852),(1397,67076719501344),(1398,3837359659931050491912),(1399,25389877416324768745963524),(1400,108312969494662),(1401,328785314934104084),(1402,3837359656632179695633),(1403,22542136057863),(1404,3837107435808439205893),(1405,990910129816895557),(1406,990910129817288885),(1407,972895727079120967),(1408,8188076111),(1409,901179),(1410,66800715437450194964250757),(1411,579422739580840479133940195463),(1412,932341890627543180),(1413,127008023109777),(1414,32947139699609123953328189),(1415,1837529677708247086),(1416,68725651497020),(1417,8389091360),(1418,1819512527466668073),(1419,981902380337037398),(1420,12684599388),(1421,262471701406026817888745537580),(1422,50583642480708),(1423,1139540462862303419),(1424,770070),(1425,468430988847120392),(1426,9335183041156771053688),(1427,116004651442244),(1428,999917878961037335),(1429,7674638256168252850309),(1430,140754468438203),(1431,1139547609687818408),(1432,887266306096152584),(1433,14942340134597927993410),(1434,14610298741271156064322),(1435,1121517267924459668),(1436,1957982),(1437,810740302977540228),(1438,563003284902903825),(1439,9076798001593969074199),(1440,609136625549340423124380074134),(1441,74357461274957479163379847),(1442,68722698330144),(1443,74357498236005667501834374),(1444,138555311235258),(1445,69823657410009289765077124),(1446,8117490733720645304465),(1447,936844940499099788),(1448,70730019589193056174588066),(1449,846776246755033235),(1450,3837359659931050475552),(1451,569517405508739995734220275814),(1452,959370086871089316),(1453,5838905369),(1454,269898736994379865885369737277),(1455,6912622639),(1456,17614360195764927892965315670062546948),(1457,468430992672694351),(1458,1826926),(1459,32988368936977),(1460,1153058408234393753),(1461,436900845800595473),(1462,88859811269304740122779671),(1463,139104999932092),(1464,5838782483),(1465,67102983767830900373586054),(1466,9335174032859279851704),(1467,1139548160517742812),(1468,139104999973084),(1469,619044376919506660841263349906),(1470,9335065929974743072916),(1471,68725986992181),(1472,127556503502957),(1473,127557107744932),(1474,8634058124478226169896),(1475,50780529785106249844555816),(1476,136903694934200),(1477,74357424381469331744276614),(1478,9187514495383337353363),(1479,972878684850626695),(1480,126455112474729),(1481,7969822190145161560199),(1482,7969961814928219381908),(1483,8560172056895414370452),(1484,7674638263316085088392),(1485,12027777091697191215110),(1486,135805256892580),(1487,990912328840544404),(1488,3837386689776091471913),(1489,127558516908205),(1490,1139547611432681641),(1491,626464158657640977000998150292),(1492,756688860038086696),(1493,9187550532977523703905),(1494,129757943226532),(1495,463924093772275785),(1496,463922444504834121),(1497,6789122479188201316485),(1498,136905037242564),(1499,9076770979996407218326),(1500,815243901531111464),(1501,7859128219301800099880),(1502,136905171460193),(1503,414377900465627161),(1504,9445872506202488479932),(1505,563003285842878496),(1506,68725651120160),(1507,968373436022988947),(1508,9076798003793396162695),(1509,972894631594926228),(1510,1139510223473770644),(1511,1126036811544150194),(1512,8560307183028324827285),(1513,127008022798471),(1514,990910679573217413),(1515,68725986992195),(1516,53327991848980),(1517,990910679572709523),(1518,8191327264457945718919),(1519,9187491980684071469216),(1520,9445746397716005191833),(1521,67076786634805),(1522,8187830325),(1523,391859900382445593),(1524,136904700600414),(1525,9076838537839242788999),(1526,8707908164912011411631),(1527,981901280825409620),(1528,5839020054),(1529,8302025742199402438809),(1530,129204764352649),(1531,8302007728900203028615),(1532,954847243642388564),(1533,136904768757975),(1534,1548320),(1535,846779546632364201),(1536,633901773380122498155723169954),(1537,8302034753247350751377),(1538,9335065933273747423377),(1539,846776247694557317),(1540,29140279730208),(1541,1237042),(1542,846777897163497620),(1543,846776247090618516),(1544,127558852575396),(1545,617050328453922884),(1546,139102651064473),(1547,6457081081462845964424),(1548,47834460635158),(1549,1013428677710069908),(1550,65592084914379326806704292),(1551,7969714099905477402633),(1552,71939646596776409689276550),(1553,4464440867097980248072),(1554,9187586561223779877033),(1555,8523368657784919343254),(1556,140754468692181),(1557,9445854497302006997205),(1558,9076798002144061571207),(1559,923334691372802184),(1560,51682885672985),(1561,887308094182588581),(1562,71335183664430754255143077),(1563,8707908162161957306536),(1564,5903611203607747166268),(1565,923346238124064922),(1566,959367887847833764),(1567,140754468700341),(1568,2751725585),(1569,76473266007791356970631330),(1570,140754200355032),(1571,7859069662060277170216),(1572,563003285440069692),(1573,999917878962151559),(1574,8560050449808729710601),(1575,1121518367436087431),(1576,139103792021668),(1577,1139547610493419735),(1578,9335097460669625434244),(1579,981897982155882520),(1580,959366236768223379),(1581,6308945945),(1582,1252047978764632082),(1583,8389402711),(1584,6308945987),(1585,170161456337575601869779096912309474443270),(1586,8707908162161957347509),(1587,8302007711854148878472),(1588,74357129229057803783684231),(1589,972861642084778119),(1590,7969952822025031721107),(1591,563017029805056045),(1592,5030592243528567713122289458528404),(1593,418881499220639797),(1594,563000534513369133),(1595,47834259144711),(1596,53332153114646),(1597,14832083004),(1598,3006791),(1599,950360688592978068),(1600,954875284410507429),(1601,1139538264241643693),(1602,1139548160517701693),(1603,4021858626415561875526),(1604,1121531561642492073),(1605,130306356584580),(1606,68726859505751),(1607,828746454143238280),(1608,563003285574426644),(1609,959366236499771539),(1610,13429792702689284948012),(1611,144296672570206817091529700672278408347654),(1612,4464607518428148080678),(1613,9076798001593970114583),(1614,71939646596776409890603142),(1615,131406002446470),(1616,609136625549358436973200851078),(1617,9445854489604955504793),(1618,1058473461619859509),(1619,9335178504563673677892),(1620,9187541525227841986773),(1621,9445746396616225054880),(1622,53882177339442),(1623,2515281262251981731508037960171586),(1624,436896998047211552),(1625,8188076119),(1626,140754200223957),(1627,116561924366501),(1628,1139547610493386940),(1629,9445872504003465158832),(1630,1139534415213011092),(1631,9298267022916855431323),(1632,2751668241),(1633,123314344747336099095494722),(1634,140754468741301),(1635,1153060606586691772),(1636,391853302507315220),(1637,121510263562405),(1638,8707908162164105052357),(1639,9335174025162765533368),(1640,47833453633555),(1641,463918595274121235),(1642,5192910944804581875748044407046296),(1643,19949194593122984313012228),(1644,41210611658986026595257867047145750676),(1645,1315079681783144452),(1646,1008890439305035872),(1647,3837283095435360141317),(1648,3210030734989714432004),(1649,1139548160517742780),(1650,1153045214564819104),(1651,1139534415213011140),(1652,68727664771117),(1653,1040455223477985427),(1654,7382720599),(1655,901142),(1656,252563344724350999821138575364),(1657,262472003526792244406432153644),(1658,307041169819187842248950194242),(1659,53332622811168),(1660,977398225181523992),(1661,1121515609998917656),(1662,1116976830227726456),(1663,12876304794493026664514),(1664,262463237744553761983627837444),(1665,1368086),(1666,129198455169064),(1667,17614096561584327188257083268694155310),(1668,1134986279256858705),(1669,163426221028544491710826299398),(1670,7382687823),(1671,9335174032859279843512),(1672,7382769751),(1673,1008926177124515936),(1674,262470492037476332790507159556),(1675,1139532215585275928),(1676,3837359664329499680836),(1677,1153052362329686185),(1678,6912647215),(1679,67103352950413652806238343),(1680,262472305979671137239970709570),(1681,7449518127),(1682,309517049787042102961597030453),(1683,47834259382345),(1684,8560329705974398263431),(1685,19949194593124084025966596),(1686,119687567288493311217205314),(1687,1648378493358686257),(1688,8744770122914773704864),(1689,17614096571487847391846150224063021060),(1690,8117526774614708363397),(1691,57181517570089),(1692,8707908162163501007045),(1693,436895898468458528),(1694,117661570228361),(1695,1108016365720846502),(1696,9076870068535266394247),(1697,10884056418588134064165),(1698,2150187984958800258232302042628102),(1699,32040297801484556246286402),(1700,61029808365618),(1701,12013330473),(1702,6912647209),(1703,36876037932891126331031596),(1704,468430991934431273),(1705,468430989316923400),(1706,122106119944511073196294188),(1707,1071984270166507591),(1708,15772188836),(1709,129206910951477),(1710,116561924366485),(1711,8707908162161353261224),(1712,129208186994856),(1713,6789163015433339715717),(1714,51682885648403),(1715,8117454704923626340485),(1716,999908531435151495),(1717,95668787273879),(1718,68726725238869),(1719,999894784855359521),(1720,90713736257586),(1721,999908530361467015),(1722,5839044633),(1723,1826854),(1724,129204763828297),(1725,15771926597),(1726,51683154124870),(1727,7932928701997742456968),(1728,7932915196147132473480),(1729,129200737296487),(1730,8389042224),(1731,1842030525804879918),(1732,56631157776457),(1733,972894631594852505),(1734,828761849185206425),(1735,8389492796),(1736,262472608284849956897687650308),(1737,1548336),(1738,6509953049),(1739,126457663250575),(1740,14647043593583743655945),(1741,8389042212),(1742,68725584339012),(1743,2535576054278599099717986134999084),(1744,103907406004244),(1745,17593863929875),(1746,15772065897),(1747,262474118076930293647676858374),(1748,483366),(1749,67077122277455),(1750,67077122302031),(1751,25389988159855548839403526),(1752,25389877416325868257591300),(1753,468426593351049284),(1754,1643872141999194156),(1755,135805458374758),(1756,1058464122079854724),(1757,563017029469773901),(1758,129200737296425),(1759,15771443241),(1760,270245118056210477),(1761,6912983081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577171,get4 s2577171 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577171 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3662e800d0db5 0xb6402780d1005a 0xb0c4e988991276 0x1e2c0478d810fea) (w 0x20441a881b5037a 0x210c02a825b027e 0x8a43ef8d8187a2 0x371601c837c8453)) (q (w 0x215469fc6531a7d 0x17742ed82030416 0x1a1a6e3c3d11086 0x13b419c4dc989da) (w 0xd4c2a48269054a 0x372e3ef80550b9e 0x24c0cc8a970199 0x371c3ef4a978e1e))) (q (q (w 0x1bc03b88cc9b9b 0xb2c6e5834d045e 0x373417e82f70622 0x8a412d813f1022) (w 0x36e2466c3d10fbe 0x5843c580390106 0x138c2a481b5037a 0x20dc2558a690f66)) (q (w 0x210c12d8829119a 0x1fd4058805507a2 0xf44421825b026a 0xca40588c0e919b) (w 0x96c3fa88cd0452 0x177c2228ab2919b 0x2a2c51c4ab38bb2 0x10ac2dd88550d52)))) (q (q (q (w 0x358434e84e30a8e 0xca440885d90bbe 0xcac19882d500aa 0x2334114833310c2) (w 0x78c6ac4d619052 0x394083837d11a2 0xf1e6ad825b078e 0x7d602a81f504b5)) (q (w 0x3cc6acc36f08d5 0x1b5c0c986b909c6 0x4fc408812d02da 0x25aa6dcc0cf04b6) (w 0x1e2c05180670922 0x372e02a825f037a 0x1394213828711a9 0x15242a58cf706a6))) (q (q (w 0x373602a88110b9e 0x23c0b08dcb152d 0x37340de8db90f16 0x24ec44c8203009e) (w 0x8f41e3882903ea 0xca41e8884304b6 0x356c41b832b0662 0x358446680550452)) (q (w 0x8a608e889883eb 0x210a0fac8cd03ea 0x11aa11ec3d11522 0xbdc0278d2b1af6) (w 0x204416082e305f2 0x301c3fa825b027e 0x1fd434e84e30046 0xbda3c5c5df0bb2))))) (q (q (q (q (w 0x1294160839b0f52 0x210c2ee85df0c9a 0x1ea60fa851b07a2 0xdbc66b8d2b1525) (w 0x111455988cd88ca 0x138c12d813f1022 0x2a5e2ef85d90d3a 0x8b431a83a508c9)) (q (w 0x78c1058ad705ee 0x18fc32982f110aa 0x1c3c0238a970f52 0x1a74271823d0f16) (w 0x2c441485d90bbe 0x1e2e3fa83d11086 0x19341608dc705ed 0x301a2efc5dd0bbe))) (q (q (w 0x18fc6034a978c96 0x1fd40588a970bbe 0x233423340b18fbe 0x177e12d813f1022) (w 0xbdc3d4820b1b6d 0x11c2ef8635088a 0x20a411e80b10e1e 0x218427683d11086)) (q (w 0x1543ef87f50f16 0x177c02782f68163 0x1a1c4f0862f111a 0xd442a0834510c2) (w 0x1fd402a81f50652 0x1bc03b83a0847b 0x8b411582c90596 0xbcc0f18dc705ee)))) (q (q (q (w 0x42441488110b9e 0x1fd4414823d0162 0x3102058c7df04b6 0x371c49d423d837a) (w 0xe7a058c7df0162 0x98412f834b1ad2 0x7d412d851b079a 0x12ac24e849f0ca6)) (q (w 0x2c441b845104b6 0x7d41e888430a36 0xe8602f81aa8163 0xbfc0848bf5191d) (w 0x15f22efc0b104b6 0x17742ec85c903f2 0xca44148db90e1e 0x96c0e0893b009e))) (q (q (w 0x2c46c083c71132 0x1c3e1e885df0fea 0xc07581eb11a1 0x1afc36b86eb18ba) (w 0x372c1a982870df6 0x704387808718d6 0xcac1e3893b0406 0x1fd46c082c30662)) (q (w 0x96c09f85cf0bbe 0x2c411083d11086 0xf1e1e6839e8163 0x194c1e3834b1ad1) (w 0x1144255849d093e 0x98412f80b1106e 0x146c1e8884304b6 0xf44421813503ea)))))) (q (q (q (q (q (w 0x36f43ef40b184b6 0x7d632b885d0162 0x1fd41618ca505b5 0x16b412d80e50212) (w 0x34143fa425f8162 0x70412f8cd904c3 0x210c29e825b08be 0x7d4110865700aa)) (q (w 0xf1e6d280b084bf 0x30821e8c0f3134d 0x20a42d788551a52 0xf1c3fa893b0406) (w 0xf342ed81f504be 0x217405885ad0bba 0x78c46841f58cae 0xf1e6df80b084bf))) (q (q (w 0x7d408e8523090d 0x210a02ac055088e 0x7d412d8055026a 0x20a46bc826080ab) (w 0x7d642180b1078e 0x2bc411a823702c9 0x12ac610857b0afa 0xf1c3ef81f51a52)) (q (w 0x15441b8d8310aa 0x217412d80b10b5a 0xf342ec85dd0cae 0x4940a440558bb6) (w 0x14c11740b180d6 0x12140288d2a82cb 0x7d6002844710e6 0x2c7211bc38d0911)))) (q (q (q (w 0x49c2f6425b898e 0xf1e265863684c3 0x12141e6c4051485 0x14d45c245cf8a52) (w 0xd144608cd511ce 0x176602a81c50d5e 0x13d22edc10101c5 0x1ac0b245dd877a)) (q (w 0x5964b486c50912 0x14a42efcd2f1605 0x1d942ef89d88bdb 0x195e2748b108bbf) (w 0x14840a389691985 0x1c3e22384670a82 0x1ac24480530459 0x1ce427a4765824a))) (q (q (w 0x1a7433586a28f17 0x1f7e3578cc48f53 0x23543ad86711929 0x1a123fac4e90dfa) (w 0x18e42d348118ce2 0x20de2c786369053 0x1e2e37e87f50f15 0x1fc039882712f9)) (q (w 0x49c24481490806 0x11a4266835907ba 0x1fd6618844708ce 0x330c23283d70a99) (w 0x1b1466d87649087 0x33c20b2c6f102ca 0x154469b82fd0412 0x1224201846307b2))))) (q (q (q (q (w 0x3a40938bf11862 0x1d9622387f501de 0x100c3b28acd077d 0x49c5f881650912) (w 0xb543fa80ef01d2 0x1d9661884c7088e 0x8241df836b19e1 0x34dc67782fd0ba6)) (q (w 0x12242018bf10a4e 0x5946188855888e 0x3bc074812717e2 0x1d9423282d50fea) (w 0x15944254765888e 0x8b466d822e8feb 0xa41d286b490bb 0xa41d2897c90c3))) (q (q (w 0xe9624481490806 0x1c3c2a080290299 0x1c3e223846908ce 0x1334446c1270749) (w 0xf743ee87cf1862 0x2336223846708d2 0x13341d249e18eca 0x119c23483dd10e6)) (q (w 0xa144a043a5888e 0xbb41a289df0fc6 0x133c31b82c10592 0x1b04362874f077e) (w 0xc343e98385070e 0x1f743e784470caa 0x133e02a84030f5e 0x33bc4a0c59105f9)))) (q (q (q (w 0x133c1b587d29567 0x111c2448873027e 0x3a407780e508c6 0x133e3b2812713c2) (w 0xefc36283870fa5 0x122420187dd0f9e 0x17643f14b11898e 0x11942718b1109e2)) (q (w 0x117c32a87d9099e 0x3a4077813f08fe 0x111c093887313c2 0x210c1df44cf8eca) (w 0x14740a5804d0d8a 0x1f743e784cf0376 0x100c4f080e901de 0x49c43984470912))) (q (q (w 0x18bc4de44cf8eca 0x17442eb89508bb3 0xd643f9888c8ecb 0x175416386369087) (w 0x5241d288610bae 0x1fd41df42c78912 0x53421283ff036a 0x1ad403f89c7097e)) (q (w 0x11fc090848312d2 0xd64058851b027e 0x2c422f8843058e 0xf741ac84e3099a) (w 0x133c223846708d2 0xe42058cc310caa 0xbf41ec82090aa2 0x21541df8d3708ca))))))) (q (q (q (q (q (q (w 0x100c09387210a4e 0x5943f98447113e 0x111c07480f10fca 0x19b46dd83be858f) (w 0x30c23fac5270a52 0x2c605884cf058e 0x3bc234836f0fd1 0xb1e05884cf088e)) (q (w 0x8c4163834d05bd 0x1cc56f84690062 0x2c622380b101de 0xf5c163c1bb0a99) (w 0x5941df8cc308ca 0x1fcc38780ef01d2 0x147429084470fca 0x59605884cf1862))) (q (q (w 0x3c4233854117cd 0x111c0588c3102ca 0x1aa426587c68163 0x49c1d241658d4e) (w 0x1f3407888cc8e1f 0x18da267c4cf0162 0x132c67683910b1a 0x1c6c39d84f5077a)) (q (w 0xdc406987110e26 0x1441ee80050d6a 0x4a436243bd890a 0x217238dc381077e) (w 0xef239dc63705ea 0x1435384cb0e36 0x21cc242805107ba 0x2ce42d243bd888e)))) (q (q (q (w 0x34dc5cd86a88e37 0x8c45738b150e3e 0xef41b780290062 0x21cc223848500a2) (w 0x132c39d43bd90e2 0x1e2a38fc72b0dde 0x1cee27488d5065a 0x1ad23c5c32d1021)) (q (w 0x21841c2820b129a 0xdbc1c08d148f8f 0x119c1de84689023 0x1b0438f43bd888e) (w 0x111c1b788110d8a 0x14409487c710c2 0x2b941de471f87ba 0x5963628164877b))) (q (q (w 0x1f1c6a284051a19 0x139438f80510252 0x21cc223848507ba 0x2184116471f800a) (w 0x34c17882f503c6 0x18dc08483450582 0x17543d387f310be 0xef4276871f0bae)) (q (w 0x11a424283dd00a2 0x14223887308ce 0x9457c43bd899e 0x9401682308e3f) (w 0xaa415f8d2e8f8f 0x101414681f50f8e 0x121469b86a91266 0x133c5738ae5088e))))) (q (q (q (q (w 0x20c03341f5877a 0x175431b43bd8146 0xcc416f48438bae 0x24c416e486183ca) (w 0x11a41ee81650062 0x2c54198834e82cb 0x22364d386c113b2 0x1014466c673077d)) (q (w 0x20424a6c6a90d4e 0x14409486b511ee 0x11a41ee8873090a 0x2b94002844708ce) (w 0x2784001816493c3 0x1214028800508ce 0x5965728873088e 0x2b9c49d82051119))) (q (q (w 0x111c2428051000a 0x3ac0798ae510e6 0x5960fa816503ea 0x1440fac0051a55) (w 0xb0c0f281d2911b 0x2786362872a83a7 0xdc257cc0a300cd 0x1cf437e87150702)) (q (w 0x1c561ee84f50e72 0x1cf61c083851a8d 0x25f4388838b0ae1 0x1a0431b873d06e2) (w 0x1c9a2b8c3dd0e2a 0x208a388c4f109d2 0xed42ee4b118a1e 0x8ac10289d8876b)))) (q (q (q (w 0x11a41ee86b48bbb 0x79c46846b588ce 0x2c542ee4b3981e6 0xb0c16c83310656) (w 0x2e16156834e8bbb 0xccc5cdc351037e 0x8745444be78dce 0x1d44357821d8652)) (q (w 0x8744694a898bca 0xe1c408421d8bca 0xb5c5cd481186d6 0x2cee01d8b3a9737) (w 0x1ada5f8cc8505b5 0x1c5439c84890252 0x133429183dd09ea 0x210c59c846708d2))) (q (q (w 0x13d622382c318ee 0x1b044218b9b0bb9 0x3ac35b86e3134e 0x111c1618c7709ea) (w 0x133c0b28b39000a 0x166227ac1650a46 0x23540ec82071472 0x8941d842078e4e)) (q (w 0x1c6439583710b32 0x1c561ef85e28bbb 0xccc63a87198d12 0x1bc1d74b9b8ebe) (w 0x1b142ee4bf5870e 0x81c09483ff0812 0x1a042b886370912 0x13b427881e5065e)))))) (q (q (q (q (q (w 0x11a446884cd05b6 0x31dc4218b3908ce 0x2f9a103c4470586 0x81c07589a709da) (w 0x1422382c318ee 0x2e6c23245719672 0x1410381d50ae2 0x31dc27a8165099e)) (q (w 0x1bba103c4470586 0xec442e83710e2e 0xffc2448049009e 0x122227ac0010806) (w 0xe1c037885d009e 0x13d4392897d0dde 0x19042bd44f58002 0x17762dd857a8ae3))) (q (q (w 0x2c52340c1291525 0xc401482310bda 0x1c941df876b0d8a 0x1a04566852909ea) (w 0xbd424445ed9a6e 0xdbc014822d0722 0x1a0431b86c50062 0x2a4e29484470e9e)) (q (w 0x1b1401880290459 0x13342f64b9b96e2 0x111c233846907ba 0x17cc10045ed800a) (w 0x301e105839097cf 0x215417e82090d89 0x140178ce10d02 0x1f1c15486fa90ab)))) (q (q (q (w 0x174c3008cd70ec6 0x33bc1648209040a 0x1d8e00282f905fa 0xce437481bf06a1) (w 0x76431b867504ae 0xab417a88430bbe 0x1f1c11682a50552 0x1d8c6708025005a)) (q (w 0x111c29486811a6e 0x59410385ed000a 0x15cc2ee44cf899e 0x177e3f884a30bbb) (w 0x2592131c05504c5 0x1544ef45ed80aa 0x1d8e02a88e48dd3 0x52472c055128d))) (q (q (w 0x15400d401580aa 0x7e02a801e8037 0x2d424a3c055160d 0x154600496580aa) (w 0x2c1e02a8c4293bf 0x270a13ec05504f9 0x1c7c66b405580aa 0x2dc438f80f49387)) (q (w 0x30060028cd696a3 0x217a4e1c0051385 0x4bc3b04c43957a 0x1f1c69786a498d7) (w 0x8243b5868119ae 0x13c436a8b510e4a 0x1410387f50cda 0x8840b284c70162))))) (q (q (q (q (w 0x19c63388abe8163 0x2e6c38e820b1525 0x2afe00a87729527 0x1c4439284f51525) (w 0x1410384470fea 0x8840b285290a4e 0x2c227ac4f10cda 0x34dc35284650ba6)) (q (w 0x111c294866d10aa 0x2c6110820702ca 0x111c23384f508d1 0x133a058cacd0162) (w 0x8840b280b10a46 0x59600f87608163 0x5400f801b0ed1 0x133e1618c76840f))) (q (q (w 0x17245cb44f583aa 0x6c55f485583ee 0x15f255fc01f1527 0x2d462e481f30bd2) (w 0x2e5e0ef81db05dd 0x17240f985e90b05 0x1e6e194879a9737 0x31de00a801f0e51)) (q (w 0x303607283451819 0x160a27ac44709e9 0x1a1c2f0862f1ae2 0x24c0224c858d12) (w 0x32961998688992b 0x1caa662c62f05b1 0x16fc6084cd78816 0x5400d81649823)))) (q (q (q (w 0x342c133834e82cb 0xcc43814cd985b2 0x3c43f74cdb8656 0x33143434ced8f46) (w 0x17242f285829a0b 0x4ac1c384889a1b 0x30460fb8c109a57 0x1dc2122c55f0489)) (q (w 0x98a2afc0fb020e 0x98a6adc2b30572 0x64c04a8d6182de 0x11a26b8c5ed0332) (w 0xc435a4d7987ba 0x14ee0e0853a8d6b 0x19e10a80ab00cd 0x9f26bdc2770d3d))) (q (q (w 0x44c3b74d8182da 0x5b43b94d838202 0x57c13e808d010e 0x20042424da58f62) (w 0x11a435a82dc9b6f 0x342c19587028d6b 0x2e605c81be9b73 0x98a63bc01b18ed)) (q (w 0x277a6dec5ed14b2 0x1cf431b4dbf8bca 0x25a41fe83be8e7b 0x3bc2a58a9919ee) (w 0x371e1ad85230282 0x5f24a5c3291295 0x4bc6c0417d810e 0x372e33c82629b03)))))))) (q (q (q (q (q (q (q (w 0x1d8239ec73d0911 0x3736043808d0b52 0x9326e7c11d0a75 0x128c68d4dd18b92) (w 0x375614682129ba7 0x375e10986f9161d 0xbf42c8828d00a6 0x14a4223848919de)) (q (w 0x941d74dd98162 0x1f4c6edc36f08d2 0x1f3c22387f50d8a 0xdbc6994ddd8162) (w 0x377e1ec87229a67 0x1f4c69984650756 0x149c3e784471bba 0x4ac05885230a52))) (q (q (w 0x37763408dd90906 0x10142c8828d1bad 0x14405886a91266 0x375e4398447090a) (w 0x3bc3624ddd9bba 0x9ac1a74de181d2 0x19b46f1c3350d0a 0x1cee2fe873a9bcb)) (q (w 0xb0414286e905e1 0x1d3c338863719e6 0xbc23281f70e76 0x1e4c2918ddd088e) (w 0x1fd43628a85024e 0x1c946ec812b0d02 0x14a4293866d1b76 0x1e7239dcde5000a)))) (q (q (q (w 0x1cec23487f59a66 0x142948527088e 0x376409581270d02 0xf641d5879c8e77) (w 0x111c3fa84650e46 0x1429485270a46 0x1cec09584830d02 0x25f239dcdd9024e)) (q (w 0x4ac3fa497d86b2 0xd646ec870f0d02 0x111c39d80e508d2 0x1d4a39dc5290a4e) (w 0x1fd617f815f011a 0x11a26c0c01d1b01 0x111c6998ddb19c2 0x1fd2670c12b0d02))) (q (q (w 0xca41a881b502fa 0x47417f85a9181e 0x37642418ce11bba 0x149c294873b000a) (w 0x32b239dc73b0212 0x1cec6eb47f58e56 0x120c67087e88e77 0x375c29385291bb2)) (q (w 0xd3a39dc73b0fca 0x15a2656c6a51a5e 0x98a670c6af086a 0x2b1c1a74dd99736) (w 0x14a42938cf49bbb 0x1c426f3c52306b2 0x119407580f3134e 0x17942b84de988d2))))) (q (q (q (q (w 0x1d4a6f5c8890b92 0x9b40f54ded810e 0x37c616e82db1bdf 0xb0c6f9c48305f1) (w 0x37de1ec83aa9beb 0x4a43628d33077e 0x133c6fa84891bb6 0x149c39d8005088e)) (q (w 0x2e41a94ddb8a52 0x36e205ccad10516 0x2e605c8cd90662 0xf9437386c90102) (w 0x269c35b86c107b2 0x11a46f480f30e46 0x31ca1f2c2c3000a 0x141f28de71a4a))) (q (q (w 0x122409485290a4e 0xb0c2678ddb1be6 0xf96223873b0162 0x31ce49d8dd50d51) (w 0xdbc69986c50fe9 0x37cc4b883e48feb 0x375c29e873b0586 0x148c6ed882287cb)) (q (w 0x2e21f2cdd707ca 0xf841eb80050586 0x14a469983bf0102 0x2efc05885230a4e) (w 0x1b9c36084f508ca 0x3cc35b86c9134e 0x119c0758005099e 0x375c39d844707ca)))) (q (q (q (w 0x32842d34081959a 0x1fc205cc5c50163 0x12e40b143e194de 0x371c24243e5839e) (w 0x29ba364c44710e6 0x1ab425e473b888e 0x111c1f087e8977f 0x3286276846687c3)) (q (w 0x28024d1c5c51345 0x4cc40c4db983e6 0x18142d14dc7825e 0x375e27e87d09bab) (w 0x15ac2b38ce5086a 0x379e0de89ca9bb7 0x1f426f4c2b3049d 0x14d46704df38a6a))) (q (q (w 0x12241c2882a9beb 0xacc123805510ae 0x1f24374833b0682 0x91c02c88188683) (w 0x21bc6ad8101049e 0x17241a08bff05e6 0x1cf21a0c1f70f92 0x13a427884470cda)) (q (w 0x20422383408e7b 0x57c04688188683 0xf6c1d5486f82fa 0x16a4084886e9bf3) (w 0x47409387ab0392 0xd06040884f0682 0x474093853b0f55 0x117c1a0853d18f2)))))) (q (q (q (q (q (w 0x2ad21a0c08108fe 0x17242be453b810a 0xd14527486f8bca 0x2ad62f98262949f) (w 0x6c26fdc1f7149d 0x28041314dfd8526 0xa444728bff14ca 0x19a25ffc24b049e)) (q (w 0x38062e68dff8d62 0x1d826f4c5cd1bd1 0x2442701c08d010e 0xbbc19482c10e7a) (w 0x7dc2d4875305e6 0x2e4c48c811d0212 0x42425c81cf07ca 0x2343bb86628e7b))) (q (q (w 0x299c17787710c7e 0x172c0fb85a902fa 0x1cf462f81090382 0x15f239ec341000a) (w 0x1ba417949199916 0x92c1488e058212 0x7dc2d48e03049e 0xd0439e87cb0b96)) (q (w 0x2dd625c8b748e7b 0x381e35285f90b45 0xbcc53386910af9 0x7dc4798bfe9c13) (w 0x21c1b38c5491e7 0x7dc2d488f3011a 0x1cf41a0845f0b96 0x2ffe0468dec8e7b)))) (q (q (q (w 0x19a24dac5cd1369 0x309262ac5cd0d56 0x18fc4da4c258c9e 0x322a6f6c1f705de) (w 0x382e2bf857d0082 0x37b4705863b1369 0x26d622f81f70b96 0x18ec31f8e0b05dd)) (q (w 0x199c4da84bc9bdb 0x117c2e581f71bda 0xd0639e834108fe 0x98a39ec28504c5) (w 0xbb417982cd03de 0xadc29d49b58dd2 0x14ee0978772856f 0x383627e850d003d))) (q (q (w 0x1192707c4b91c01 0x384e2768e11888e 0x383c70acc5f0fdd 0xd043fb87f90f2e) (w 0x49c1f04e178102 0xd0404087f71376 0x1cee093873a87c3 0x1fe470a83e11c2d)) (q (w 0x12e412143e18682 0x227c3cb4e158d5a 0x1ab44d188011c2a 0xd043fb83e1088e) (w 0x6f43bd43e18102 0x255c5f488009c2b 0x1fbc29180810fee 0x31e21a0c34107c2))))) (q (q (q (q (w 0x18c1d043e1824e 0x1f442d2817112b6 0x71421a86110876 0x33542b2823710ae) (w 0x1c4410181c5134e 0x49c223852912c2 0x3bc074851b09c6 0x11fc25f80810f56)) (q (w 0x213c18085c908be 0x922031c0810602 0x187421d85831b8a 0x172466a85650c2a) (w 0x6d444343a1897e 0x7dc23f845f0742 0x227a308c4e30f56 0x80c308461d9022))) (q (q (w 0x49c002806305fa 0x204180884f0f56 0xa1437b40638a36 0x200661887aa8c23) (w 0x18e18080630102 0xe84408c20312c1 0xe8622f847f0f56 0x2140c68b531031)) (q (w 0x29c06580c91656 0x6dc0a54887857a 0x1e345a9c07b12c3 0x226c09380e5110e) (w 0x155c27e850d0fa2 0x7dc0e28ddb0742 0x117c23f84bf0f56 0xc04040884f0a36)))) (q (q (q (w 0x1eac093887300c6 0xc0441580810602 0x34ac69940638102 0x6ec2a4852108ca) (w 0x3284074882b088e 0x18c0dd84ed1786 0xc043d58005088e 0xd1444140638102)) (q (w 0x2043d5812701ca 0xf7447443a183ee 0x220e26385290e46 0x21ca443cd6706f9) (w 0x1eac09383a11106 0x226a441c08110c6 0x20443188830742 0x220e1f087aa8743))) (q (q (w 0xc0403183a10102 0x2041a088c3000a 0xe041d740638442 0x111c6958de1077e) (w 0xefc1c0889e8743 0x118c1d0806d1bc2 0xe8627484f1088e 0x2a54223861d11d1)) (q (w 0xe863f484e90742 0x1dea30ec1450765 0x18740a5807b180a 0x230c3cb8127038a) (w 0x1c8c1ec82210102 0x1fbc28d84c71b66 0x141d087f909c6 0xd0446180630f2e))))))) (q (q (q (q (q (q (w 0x21cc23182210102 0x2044618797024e 0xf6603182210682 0x23a430ec36b0e45) (w 0x230c3cb83a10a52 0xf6443984c70102 0xd044618797024e 0x2040318221000a)) (q (w 0x37821d0c0630fd2 0x193c23380b9008e 0x1fc42b9857f046a 0xda41b5873b077e) (w 0x172c00284471c22 0x149c29483a10fee 0x18c3cb812710e6 0x88404083411186))) (q (q (w 0x7e41be40b988fe 0x15ec2be83e7046b 0xe862e586970c82 0x1fa21ecc50f0be9) (w 0x49c63c80630172 0x8841a088c30f2e 0x1212031c08100c6 0x23c205cc38b0a52)) (q (w 0xd062e581f71bda 0x37ea34bc50d1bad 0xc041a04cd585fe 0x359e14b8dd48683) (w 0x2a4e27e8e0d1525 0x36ce13180551ba9 0x2afa6e2c6410cf2 0x21c26ebc4fb0a16)))) (q (q (q (w 0x27344a84ddb8a52 0x1b40a449cd8666 0xf9407d8e029bf7 0xf960e784b902ce) (w 0x1692635c13318d5 0x4a466c4e118bf2 0xb0c19988990256 0x18c40b8e178442)) (q (w 0x386604088630102 0x47470dc89900c5 0x387e1828a509c3b 0x385e03180051c2d) (w 0x11a21f2c30507c9 0x2d6c3d64e219a66 0x386470b8e1d07ca 0x387635983e580c6))) (q (q (w 0x388e0ea8d191985 0x87a6b1c1c11ac5 0x93c1258e258522 0x38a62fc8d109c4f) (w 0x214470e8e2b977a 0x216270ece1707ca 0x214470e8e2d975e 0x385c4168e1707ca)) (q (w 0x13c427488d49c3b 0x36d66da85e29c5f 0x5c4718c4350fa1 0x33943e4827d0ad2) (w 0x10ec2b64e33839e 0x38de194887c9c6b 0x642707c3051c1d 0x172c3314e3982e2))))) (q (q (q (q (w 0x20b44d18e2c9c77 0x386470e87ad060a 0x1bfc70b83e510a2 0x18c1f28e1710a2) (w 0x90e457824287cb 0x27b237fc86510b1 0x345270bc2c303c6 0x38421c6c38d0716)) (q (w 0x6f44764d1586fe 0x386643288569c23 0x1baa70ec6411b71 0x7ac272816b0dc2) (w 0x4a406a83310656 0xb6c16e84670006 0x35622382c30d6a 0x34cc1df8df708c9))) (q (q (w 0x386c095848303aa 0x3ac2938529088e 0x1874233416b80c6 0x19fc223816b08d2) (w 0x5ae293852907ca 0x3cc35c86f318e5 0x21cc094812b0442 0x120e223886500c6)) (q (w 0x258c2bf8691110d 0x23440f18e0b0afa 0x215c2b985bf0906 0x117c287816b10ca) (w 0x72440b8063088e 0x20442787ab1056 0x38443c6461d87ca 0x1192370c08f0d23)))) (q (q (q (w 0x14842238d331c46 0x111c69580eb0a3a 0x1a04699488780c6 0x205c2238d2b11d2) (w 0x221c28e85210102 0x582443c081102e 0x1b86439811d0dc2 0x31ce04081c101ca)) (q (w 0xdbc35b86eb1be1 0x21cc095812911d2 0x14f425d888718e6 0x205c22f882b0c3a) (w 0x1eac161847f0442 0x119a30ec0630102 0x3882443c46919ea 0x221a639c121088e))) (q (q (w 0x19fc22385290a4e 0x2041f280f1102e 0x18a70dc0630c3a 0x386c30e81bb10da) (w 0x494639882a9c47 0x386c290851d1c46 0x18740788081102e 0x187630e8c3100c6)) (q (w 0x37d45bc843b1649 0x18a433c8d5a964b 0x17242f28b2516f2 0xca40cc4b258f92) (w 0x213c0e48b2498e7 0x2041f2861d0f56 0x20442783e50a1e 0x19ac3534e1b8a46)))))) (q (q (q (q (q (w 0xf94716c8891c47 0x27c270dce1b0c3a 0xcfe19f85ed1ab6 0xcfc5968d5b0da1) (w 0x187419fc5c90bca 0x145c28187d10f92 0x1b4604083e51c36 0x117c28d84bf07b1)) (q (w 0x30c4427813f08fe 0x2041f2812717b2 0x18c36880f10c3a 0x1b4621783b08c3b) (w 0x386e1f286ab0c39 0x15aa1ecc3d919d9 0x140b54e3d8972 0x2c442b3416b8a46))) (q (q (w 0x22bc1ec81c11046 0x20428d852302d6 0x3c470d83e505aa 0x1424143d980c6) (w 0xc14121448387b2 0x187404084830f3a 0x90e03180f11c36 0x18ec28b837d0af5)) (q (w 0x38ec20685e51ac6 0xc1463c811d0b96 0x386c1f2861d08be 0x345c71642438486) (w 0x90c3c98483867e 0x18c0788e1b07ca 0x14710424387b2 0x18dc1b789e087b3)))) (q (q (q (w 0x22d21f2c67308d2 0x111c1f283d90702 0x21cc094812b0486 0x145d880630586) (w 0x88406a416b82d6 0x4ac09486b481ab 0xb0c12184471132 0x5ae0b5800500c6)) (q (w 0x2dea121c3050f39 0x21ba06fc0df02da 0x350c10943e583b6 0x74e0f381d28c3b) (w 0x2dd211bc12b046d 0x1f6c3ca87d90c9e 0x98c3048c568d6b 0x105c207856893c3))) (q (q (w 0x327e64f8b469a87 0x34ca70dc2031431 0x33243f44d3386b2 0x38b62688abe9c43) (w 0x187a71dc6770d35 0x4ac2434e3f8c06 0x15ec5f3857e9c83 0x390e03085a697cf)) (q (w 0x16b40ed81e118a1 0x138c32089429c8b 0x250e2f288d314be 0x7c00a801b0ea5) (w 0x27146f7887c9c8f 0x17545f187f29bdf 0x17ac31445d78bae 0x25fe15a897e9c93))))) (q (q (q (q (w 0x18820bac17509c1 0x181c30f44e18522 0x138614d84e09c97 0x171c2b98ccd1769) (w 0x18ec61b8a5e999b 0x171c35585e50c72 0x33346a68824986f 0x1fa422f85e5165e)) (q (w 0x357c139857c9c9b 0x19dc281869c9c9f 0x394e1018d149ca3 0x39363e98e4d1055) (w 0x1a542a98e3f1bad 0x32e62e38cb89c7f 0x6f43c480a5182d 0x17b40c685230a92))) (q (q (w 0x165a60bc4e30f86 0x25642bd8e558ade 0x179422389598416 0x16cc1c285c709c6) (w 0x12f40ae815b182e 0x198c330847f0a7a 0x117c65c86ab0b8e 0x16cc1c28958982f)) (q (w 0x305c18384b91092 0x2cbc66684e3088e 0x171c33186610bca 0x393422f86ab186e) (w 0x187c20881aa92b3 0x17b463b8607015e 0x54c0c485170a06 0x29f4330830702b6)))) (q (q (q (w 0x171c5978c371972 0x1aac4ac87af0bca 0xe04300418988be 0x188c2fc87a892b3) (w 0x10c1be83e70a2e 0x15ec2be8e4f068e 0x117c2dd85731abe 0x148c70c85230bca)) (q (w 0x6247268447109e 0x1abc28788d2982f 0x11a41b48a88999b 0x146c7194a89888e) (w 0xe145378485023a 0x2a2407280f10f56 0x19046af85bb10ae 0x111c28783471112))) (q (q (w 0x305c66686af0bca 0x62672681890fee 0x336a544c5bb1759 0xa1446a4bad8d82) (w 0x2ad633c8ab4982f 0x52a70cc2051275 0x6ec579406b80d6 0x1a6c55a869e9c67)) (q (w 0xdf45f34ab58bda 0x17cc6bd8a009c9b 0x35ee6a688489403 0x27e2727c50f1569) (w 0x137422e49f9820e 0xe642d344dd81c2 0x396604188189caf 0x343a5fcc10b17f1))))))))) (q (q (q (q (q (q (q (q (w 0x1abc65d4d0f8ca2 0x15860e285609977 0x24fa1f2c1e107c9 0x16c46a9435d86ba) (w 0x2d063298b40927f 0x33c22efc67f0bbd 0x2e5c4da4cf186b6 0x292e2998a4a936b)) (q (w 0x33d26a2c35b1a89 0xd6c1c64cf586b2 0x333e2e38cce871b 0x276a13ec1c104f9) (w 0xd6c4a649db841e 0x25360e08da486b7 0x2e9a3fac3590fe9 0xd1408b82f30a2a))) (q (q (w 0xade0e182b6974f 0x3602525c4af1495 0x2b941ad4d5381f6 0x2a8e3278aa286b7) (w 0x333e53e863b199d 0x36062f28c6514bd 0x15a41f584371c8d 0x330443987810a36)) (q (w 0xd1446081c50d3e 0x31e441186ad1622 0x117c66743eb824e 0xfac3ce83031b4b) (w 0x2a221f5c7d30312 0x2a8c2f28cb905ce 0xc0c6674e5b88be 0xe142d98e549cbb)))) (q (q (q (w 0xb9c3d2857d0416 0x171c2f28cb90606 0x332422f8e5b199e 0x396e1818aa29cab) (w 0x39543ec86bd0f2a 0x17c421b8c768d7b 0x143c460869f0ad2 0x146c3bc81cb068a)) (q (w 0x1ab4093887316a6 0x1ad2460ce550d7a 0x14f446087950606 0x1ad672a85850d7a) (w 0x1f6a35ecbaf0fb5 0x1ad672a86b50e76 0x395435a8e5d0f29 0xfae22f818907d6))) (q (q (w 0x1ad62d6882702d5 0x120a460cb5b0fd1 0x352241c7930d56 0x35663c812b000a) (w 0x90c33486ad1045 0x230435a80d5115e 0xd0206ac7e907d6 0x49c63c88230d5a)) (q (w 0x16a45ff424388be 0xc0435a879d11e6 0x3561f580d50486 0x6dc121c07b0299) (w 0xe8415986288d6b 0x259c71f89de8743 0x128c65c86ad0f62 0x1fbc39d87f10cfe))))) (q (q (q (q (w 0x172c22f8b5b07c2 0x120e29184829183 0x35446083050f46 0x32e25ffcda507d6) (w 0x117c3cb82c31b42 0x36841828ca29b43 0x172c4608bff0d5a 0x2efa06ac3eb01aa)) (q (w 0x37b4704866702ae 0xc0447981f70682 0x117c1f585cb01aa 0x5c406f40d588fe) (w 0x55e2978df281bf 0x138c1f5c6410d39 0x78c44d85e510de 0xb0c16d82dd0652))) (q (q (w 0x226e06a81890fee 0x72428786af1649 0x2c961b48dea9183 0x138c1b485710d39) (w 0x2efe579882a8ae3 0x3544004bff8376 0x31f663e86009003 0x11fc4278dcf18f1)) (q (w 0x280c2bd4c7988be 0x17942dd84470ae6 0x31e43f084db10ae 0x213c29188011136) (w 0x1f7c44d40d581aa 0x5c40d640d581aa 0x226e0f382dc9003 0x98a501c25d160d)))) (q (q (q (w 0x1e44b04c798c0e 0xd1422f8cb880f3 0x30dc33049618312 0xaa45738338986f) (w 0x6ec6ca8351054a 0x35436487aa9947 0x662364c52310b6 0x15ec1be851707e6)) (q (w 0x136c42b85bb0ae6 0xd14072845f0bca 0x4fc0fa80230382 0x21cc06a812b05aa) (w 0x213c36481890a46 0x5820fac9610fc2 0x7142b446c98112 0x6243ef81f492c3))) (q (q (w 0x7d66fe896a8313 0x33c221bc4370fa1 0x49c44f82fd00a6 0x33c6340844701de) (w 0x120a6d0c6ab1889 0x354676818907c2 0x19fc25183a08907 0x1ec4727850f08be)) (q (w 0x1fcc03185ad0d5a 0x354241818901e2 0x393c2f283a09b9f 0x1e4c3d3816b0b5a) (w 0x120c356850f1b9e 0x36921d0c18908be 0xe861d08189060a 0xc04241cc0d01a9)))))) (q (q (q (q (q (w 0x220c1d0c1890742 0x30361d0882a9107 0x3940e085230dc1 0x303425d884f0312) (w 0x3c43d5845f08fe 0x220a25dc3a101aa 0x1fdc427818919aa 0x24ea25dc3a10976)) (q (w 0x230425d46e18dee 0x35407887ab0312 0x220e1d087f70742 0x15943c683ed086d) (w 0x5c441584bf16a6 0x146c0e281930332 0xd14287812710e6 0x117c23f88b70f56))) (q (q (w 0x62411080d501ca 0x35644184bb0742 0x35444184830311 0x23a42b8846681ab) (w 0x35404085ad088e 0x1f642d888488313 0x24cc72986a88743 0xdf21f6c5231252)) (q (w 0x18e46ea443787ce 0x239427184e11112 0x15ec1b4894308ca 0x208a241c5e50ae6) (w 0xfb225dc7d90b6a 0x111c06a80810b5a 0x2e4406a80810976 0x329a25dc0d50102)))) (q (q (q (w 0x2a222b8c369068a 0x2e44441c573186a 0x2e4245bc5e50b5a 0x1abc4a188b70906) (w 0x39142d684470976 0x33c2241c0d50102 0x30c409383a50a52 0x12ee1f687ee874b)) (q (w 0x2c1c26782850dc1 0x3ac079846509c6 0x88422388e9000a 0x15ec1b48db90b0a) (w 0x120c2b983e50bca 0x12ec06a80810b5a 0x35404085ad088e 0x179428789de8977))) (q (q (w 0x120c25d86af07ca 0xb7c0f18d0c8977 0x624234832906d2 0x6262f28483088e) (w 0x208a370c5870909 0xa3437b48b78b5e 0x14449d86a90b16 0x111c29189291642)) (q (w 0x1424182210102 0x2eb466c48c181aa 0x24ec16184cf041e 0x3cc46088491096) (w 0x111c002818901d6 0x230625d84830442 0x2c863f885af0fd1 0x230406a80810976))))) (q (q (q (q (w 0xb0c2678cd89183 0x3ac4a18329181b 0x16b422380050312 0x120c11080d50102) (w 0x12ec59088c10d5e 0x15c206ac0d50102 0x7dc4378d0d0c82 0x35606a8483088e)) (q (w 0x6264728a9d04c5 0x946128832b1a15 0x2842241c1330a75 0x49424344bb88aa) (w 0x15c63568c2a8a77 0x13fe27f851118ed 0x1446081845511c1 0xd4a460ccb10a95))) (q (q (w 0x4540cc4943854a 0x142c5f74a9d8126 0x2bcc40f4c3189f6 0x6c420880ca986b) (w 0xa4c1314ca7814e 0x33c628a8dbe9963 0x336c0b780990e79 0x45436081930332)) (q (w 0x7e4509473d8046 0x21457c4da58ae6 0x373e16282da9b7f 0x33bc2fc8d571ae9) (w 0x340e0938d03024e 0x394c45f4d578b86 0x26764ce8891117f 0x1f326f9c1030ee5)))) (q (q (q (w 0x37f66ab8b5b1c42 0xd52170c10305c1 0x382619882df04ce 0x267629181271339) (w 0xa3462b83d511a9 0x1a941cc85270a52 0x19ac33b881d0d4e 0x207610187a7000a)) (q (w 0x1dbc40e86af0d35 0x24ec09581290e7a 0x140e282e11132 0xcac19487a70f26) (w 0x3543cf85150662 0x32ce3358cb2903b 0x2dba710c5c307d9 0x145440e87a31966))) (q (q (w 0x3543cf89d30652 0xfb240ecdfd0f2e 0x122a1f6c52310ee 0x14e09582fb00a6) (w 0x2db644c8b6d1275 0x381a5b7c077134d 0x32ce31c86410cd6 0x256a69ecd3d0b49)) (q (w 0x169c2d184190036 0x19dc23d805506ea 0x15cc31c86430cf2 0x72c60244198b7e) (w 0x37f61568230980b 0xf4c00d801f06c1 0xeca703c37b06ea 0x156e212855b0b36))))))) (q (q (q (q (q (q (w 0x1aa2cdc37f0845 0x114c4ae406b824a 0x340a71fc5150cee 0x1aac6784e4f8b76) (w 0x2db2678caa3060e 0x3da37ac9d90dea 0x3de00286b70d9a 0xb416c83290ea1)) (q (w 0x2264095812901ee 0x1e7c283881d0586 0x1e8c727879701aa 0xb416c4b6d9c9e) (w 0x113c6b24e5381ee 0x35c60e18d709acb 0xca472ac5e510d1 0x2384016864305b2))) (q (q (w 0x13043cf80e501ee 0x359429e80d508fe 0x2db4161852300a6 0x20767278797103a) (w 0x33c2470c0d101ed 0x3543cf881d0f26 0x28c062481d9c9e 0x24c43358bf096db)) (q (w 0x1a040e94bf18d4e 0x4ac55741d391a2 0x28b20e9c2c303a6 0x7c1e9836506c2) (w 0x30a421d801b002a 0x12d4283856d1956 0x2abe40e81c90d5e 0x3952587c40b161d)))) (q (q (q (w 0x1f1a614c5c31966 0x22ec3c385b5055a 0x57c0b180f70106 0x30a43ec830903a6) (w 0x1454170873d0ee2 0x1406a83290656 0x42c3e0884b027e 0x4ac08e8681103a)) (q (w 0x213c49d82031132 0xb0c72989d283a7 0x22ec0e081d29177 0x35444c86810256) (w 0x74e557881d027e 0x74e0e98aaf0fdd 0x3682557c3051849 0x74e40e81d3096e))) (q (q (w 0x4ac45d83291999 0x207409f88990d02 0x3540e988310fd6 0x143c6558bee9853) (w 0x3112535c32914d6 0x11da678c4b90d5a 0x16ec4414e5388a6 0x18c424248838bca)) (q (w 0x1e2421788249cab 0x6a448d81b09cbb 0x20aa48dc0a5194e 0x1e62653c78d00f6) (w 0x190452f4799860a 0x12dc1828c549cbf 0x37ac33b8e0698ab 0x381a730c33f1112))))) (q (q (q (q (w 0x2ed4301846f1116 0x222e6d085e5177a 0x87623d80e50439 0x10d4670841d0c49) (w 0x30fe2838c3e9cc7 0x36e46ad89f104c5 0x17242f286410cf2 0x39861f28e609ccb)) (q (w 0xe145074e678a0e 0xe642d54a0f8416 0x31922d5c6090436 0x10344698b2f0c82) (w 0x10362e385e51112 0x28b250fc4b7143d 0x182c3124a2d8c86 0x15c631c857098cb))) (q (q (w 0x39a628385c71112 0x225e2598507112d 0x2f0434d85751459 0xf4c1b245758a0e) (w 0x1a6c2ba8570945b 0x29ba2b8c4b30a0e 0x49c0a545758c6a 0x6261a181889cd7)) (q (w 0x37f21a1c2bd0499 0x45c3cb4dfd80fa 0x101463e83909cdb 0xbdc4948591051a) (w 0x4ac43b86a91262 0x6a21c8c5231212 0xad413143198632 0x2e1e0448b8698fb)))) (q (q (q (w 0x20c00d84390195 0xb840b88729012e 0x42c0c989f90332 0x33fe67f84f693f3) (w 0x26aa737c08302bd 0xad45f6407380e6 0x39c629188c097db 0x121424380511a89)) (q (w 0x132e26586a69ce7 0x33fa511c0a71445 0x33dc06a867f1182 0x21a2460cae518c2) (w 0x31861a28aa70c86 0x148c2a484cb1181 0x220c6c487da8997 0x1f4c15a89f9068a))) (q (q (w 0x42c6b880a5036a 0x6f43bc87af0a2a 0x1bc35b48c18996 0x12141d88029089e) (w 0x13dc1c08d190e72 0xd1418444f799fe 0x57c71185e510d2 0x42c43b8487023a)) (q (w 0x13dc1ee83b300d2 0x195406a867f0a8e 0x23042658005036a 0x180435444f795ca) (w 0x1f0c72e8d71050a 0x2c5411881e31512 0x17941c283a915ce 0x42c3b5842715ca)))))) (q (q (q (q (q (w 0x2fd45b783ae8753 0x1114227847b06d2 0x1c9c08583a9090a 0x13dc213842b0e4a) (w 0x23dc57288c1000a 0x1e921d4c3910a2a 0x114c62b88650b56 0xdd431e84450c8e)) (q (w 0x1e4c6b8847d08ee 0x144428a884d0ede 0x45c5f8879689ef 0x11fc26084f701ca) (w 0x6f43ba853d0caa 0x17943ce81bb0a2a 0xea626583a90376 0xe14537820b1475))) (q (q (w 0xea629183a88997 0x33dc65783a71af9 0x19fc73885490a96 0xe9e3ee800501aa) (w 0xad46af834513f1 0x1de46b88259014a 0x1f4c0e083a7037a 0x42c5c885731c8a)) (q (w 0xea42d685e50a2a 0xe9c2da8390874f 0x318440e43a78752 0x195423f8b910982) (w 0xe9c1d4853d0bca 0x10ac1df43a78a46 0x13de47b8cfe8753 0xcc4354828d0de9)))) (q (q (q (w 0x2b9457388bb1276 0xb0c0298d651b12 0xfb443b8db680a7 0x3542e48cd500a6) (w 0x14e09f83a70442 0xe42288c2c31b81 0x1e92029c52300a6 0x1aa424285911c42)) (q (w 0xe9c291893310ee 0x33fa029cab100a6 0x1e921c8c51d0a42 0xe146ba43a7903a) (w 0x18063ed87d30a3b 0x21243ec83a11a6d 0x87455f43a180a6 0x398c2b48e070876))) (q (q (w 0xd3c35382a30a36 0x2f041948351036a 0x190c33b866b0d5e 0xe8428385e516ee) (w 0x8761d086af187e 0x8fa1d0c1cb0ad1 0x2a6c53746f5821e 0x49c5598d748e73)) (q (w 0x10941ce809e9183 0x1dc41d580ad1b72 0xf541b68d130c82 0x38fc434873d0332) (w 0x33cc36085151aa6 0xca41988cdb0382 0x294c3408cd904a2 0x8841618b5f0216))))) (q (q (q (q (w 0x17241c287c11096 0x14c6c4851b0bca 0x87402987a31046 0x1abc733439d800a) (w 0xe7610e839d0e7b 0x23de2d7873d1045 0xe743d18cd50fdd 0x1cf4029821d11ee)) (q (w 0xb14128439d843a 0xe76460839c84a3 0x874029873d1091 0x8e42d1421d873a) (w 0xfc434e42398b42 0xfc61ba847a873b 0x74e10e805303a5 0x1a74460c57905e1))) (q (q (w 0xb8410d877091ef 0x7046de81ff1966 0x1794641857d10d2 0x8743e085730b76) (w 0x14540e98053068a 0x19541868ba693f3 0x45c0e989f91477 0x21c3b849f983a6)) (q (w 0x23ce17f85a911e6 0x74c4798d030f45 0x14c4fc85bf1b4a 0xdec2c04053843a) (w 0x2fcc3218b7891e7 0x14c0e98a3b0a0e 0x23ce0ff88f293f3 0xd9470382191cad)))) (q (q (q (w 0x2df431e845508a6 0x16fc6d2857314fe 0x12d417f8111172e 0x221414a82489477) (w 0x15602a826314c2 0xd82442c34511ed 0x18fc16782cd00aa 0x11fc20c888480ab)) (q (w 0x304402a80530a0e 0x36946dc81d303ee 0x8742b989f90b7e 0x1e4a02ac1d3022e) (w 0x28ec2df80551a06 0x87402989f903a6 0xabc35f870680a7 0xe4530880880ab))) (q (q (w 0x74e45886470c7a 0x154c10ec4d70a31 0x3340cc818f07d2 0x1c1e0de890c8833) (w 0x174c64c48098652 0x171c62945d58baa 0x22c63018a80910b 0x11d247bc5bd0b41)) (q (w 0x2484233490d9c0e 0x222e355888a9243 0x1cc24fcc0270455 0x1c4407b4731840a) (w 0x159207bc005134e 0x11d2388c52f09f2 0x395237ac47d0dea 0x98a51dcb6307fe)))))))) (q (q (q (q (q (q (q (w 0x25ec2d04a818576 0xdbc234497b8b46 0x17d627d85f49537 0x2ace0a58b3f0761) (w 0x2d8e33b84fb16f1 0x1fb214fc29f0695 0x207a5b7c7eb01aa 0x1d525cbc78300f6)) (q (w 0x1f4a5f8c05301aa 0x2fba49ec9fd127a 0xe7a5facb1701aa 0x17d261fc40f0036) (w 0x4d40b345f58a5a 0x290c68a848498c3 0x52c01281469933 0x2d161548b44995f))) (q (q (w 0x7e42bf80390491 0x193c2b988f699e7 0x381c282847491ef 0x19ac54f849e9a2b) (w 0x371268cc6390c86 0x192c5e54d658b86 0x7fc5338a129afb 0x124014835c9b6f)) (q (w 0x51c0a6846b08ce 0x2b561538ad49b7b 0xd4a453c117114d 0x12c6804ad995b2) (w 0xbf4657814b0592 0x370654a8ad905f2 0x371631f864b0935 0x38861b183650935)))) (q (q (q (w 0x38fe29385291a41 0x1d52722c6b11889 0x395627184ed15fa 0x170c72bc6b30c51) (w 0xd1463d87609cbb 0xd143b04e638652 0x398c3d987551892 0x398e1b487670652)) (q (w 0x3232733c5bd0afd 0x21925d5cbab0bf2 0x20c2432c44d0a4e 0x2dba646c0d500a6) (w 0x362738c7ed00a6 0x1c744ec40d98b8e 0x77c6c64e75871e 0x363a6c6c30303b6))) (q (q (w 0x17943e58e778666 0x76c2e3857d0bc2 0x1f246c6877303c2 0x1e4c00e80130032) (w 0x39e62f28a889b1b 0x39f63e58e7b83b6 0x2a1221ec43d0919 0x194c2d1848d8bf2)) (q (w 0x1f0c73e81dd03c2 0x77400c80b09cff 0x14242b240b183c2 0x1f040e48c9d096a) (w 0x21c41f685f90a36 0x640f081dd150a 0xf041be8b9c993b 0x2a142fc8c9d1842))))) (q (q (q (q (w 0x39f473f87bf0162 0x1f0c0f081dd03b6 0xbc2610c0190026 0xca419987b111be) (w 0x121264ec1db03be 0x37da73fc44d098e 0xf8c6904df787ba 0x3a0e1348b1a9d03)) (q (w 0x1f0a3a1c7430a55 0x15f23e1cc210b76 0x1784610c1e103b6 0x3274742c66d0d0a) (w 0x2fc43e585af0102 0x3a1e009801d0032 0x645f88d8f0f95 0x1ca2744c013003a))) (q (q (w 0x1f0c74385c90416 0x4c3c98d8d0ea6 0x1cba745c01d0032 0x121403e8e7f0a7e) (w 0x18ac31887290d0e 0x28ec74585970b92 0xda41d583af07b6 0x76c74485e10b02)) (q (w 0xe143e287b503c2 0x1f2c2d78081193a 0x1f0c3a98e8717e2 0x64009801d1b1a) (w 0x31ec23b4a3b8f26 0x114464e89d301ca 0x7400987550956 0x30543e54c9d8032)))) (q (q (q (w 0x740098755193a 0x4c00e87670032 0x14243e04c9d8032 0x1ecc53182f11cc6) (w 0x12ac64e87b10e5a 0x76c0ef875508a2 0x64009801d0ece 0x298e2d88ad68e5b)) (q (w 0xa9415482c911a9 0x2a1420484c709e2 0x21c4488834f05ee 0x1ca410583450f96) (w 0xbc4177832905fe 0x1f143da81db03be 0x1e4c51d872d0f86 0x7400c80130f62))) (q (q (w 0x298c57f8932993b 0x4243d84a638416 0x160257fc793193a 0x17942c04c9d8be2) (w 0xdc26c6c1e103b6 0x3cc0064e638e2e 0x844006c2c301d6 0x1cb43da89d31276)) (q (w 0x1e4c3e18a3b15fe 0xf4607583d09cff 0x317400680031be1 0x1b0c6a6893b0422) (w 0x1ed44ec86ed19b6 0x1f0c1618b5f0f8a 0x2bfc73f832b0662 0x1cb63c98a3b0e5a)))))) (q (q (q (q (q (w 0x3ac3dac44b08cd 0x2dcc20d81aa8f87 0x103c1cf47c5893a 0x7840ed84989477) (w 0x51c6cc814c8933 0x76c0ef8c3c95ff 0x2d665ac87b096e7 0x3940788bcd0f61)) (q (w 0x11f25e6c1db03be 0xfa42b34c3d8a12 0xca41998b589b33 0x159a5acc1db03be) (w 0x1d2c2954e7f89f2 0x229e28488a69d0f 0x14ea744c13f0619 0x13cc360844d0a4e))) (q (q (w 0x1cfc07680f101ce 0x13ce6a1895a889b 0x14ee257813511e9 0x1cfe07480ef0d81) (w 0x11e247ac4a708f1 0x13c43a14d438952 0x16f45a34e8b898e 0x28da747c3671d1b)) (q (w 0xa06140858104ee 0x30f251bc4b71b15 0x14b46164c3d896a 0x52c6d7814c9b17) (w 0x19041f7839c9b5f 0x3f40868766873b 0x22404187669d23 0x21c04687669d27)))) (q (q (q (w 0x191434582ec9d2b 0x3a5e2bb86668d17 0x22c274cc63d1491 0x9ec2094e9b872a) (w 0x15ea209c25904e6 0x350a74ec5c70bce 0x105c7034d4388a2 0x11445a584a109a2)) (q (w 0x107424d4e9f8ca6 0x2c8a750c6530b42 0x19140714b2380fe 0x2d1a0b9c90702e6) (w 0x140400a49079c86 0xe545174e438a26 0x67c0664a2f8ca6 0x141471a40c7818e))) (q (q (w 0x9c41358354833f 0x28360368a0c9d47 0x10c230dc5b50c35 0x10c62a6854907fe) (w 0x354a752c75f0bc5 0xd240cc4d538382 0xf5c1b943498322 0x29c63588a7086e7)) (q (w 0x8d673c82350bb9 0x158a753c52d0065 0x399a754c4350d62 0x12c45144e678ae6) (w 0x3ab629b8e069d57 0x11da757c0391c4d 0x1aac61b4eb18a02 0x42c61e4c378b8e))))) (q (q (q (q (w 0x246c1488af8987b 0x11da48ec0a3123a 0x2012759c455020a 0x2e4c0b484770072) (w 0x20160e78509187a 0x2e4e27688750a99 0x3ad62f385c90c51 0x2afa75bc1310941)) (q (w 0x3ae6268841107d2 0x117c27188df08ed 0x24161ba89049d77 0x159c2b6843b111d) (w 0x3afe25c8a709d7b 0x3b0621d84351525 0x3b0e25c81c91d7a 0x3b0c71e850d111d))) (q (q (w 0x223e0e484b91d7a 0x223a75eca3b0939 0x16f45fd488f8d62 0x3b1608381609d87) (w 0x3b1e09b81310ee5 0x198433184b1060d 0x3b2e2e583069d93 0x1e5a766c503157d)) (q (w 0x19544618ecf9562 0x31547674ed18442 0x3b3e3fc847f16de 0x193c40e85bd1429) (w 0x3b3c3e684db0fe2 0x28563fc847f16de 0x1aac767c5150819 0x3b443fc847f16de)))) (q (q (q (w 0x17346294a15942a 0x1fe450a87ed0952 0x1ec42f68cb89da3 0xcfc55f4ed38ff2) (w 0x32e276ac7b10a2e 0x378435a4ed78652 0x18a41f38abe9db3 0x3b54251833f1bd6)) (q (w 0x1ec44af8ed30566 0x1fe435585cd1da2 0x182a6f5ca150fda 0x10fc724460b9612) (w 0x3b462588aae9c93 0x2d2c09d81391c41 0x3b5609a83069da7 0x140c15a89f1157d))) (q (q (w 0x17b438385170ef6 0x32e459785c70652 0x37ac3e687b10952 0x128c3fc8a150fda) (w 0x1aac3fc8deb186e 0x38d455f49f18ff2 0x28562fa8a471bae 0x30de21a843b157d)) (q (w 0x2dba6ebc2ad045d 0x1fbc3fc86ad1cd2 0x3b2c3304b6f93e2 0x2dbc32884ad1a1e) (w 0x27c43f7888f0d5a 0x2a4c2b349f18ff2 0x365a549ca4719ca 0xe241d74b6f8836))))))) (q (q (q (q (w 0x365e26e83249a1f 0x3ab26f5c2c90e61 0x5c455f4e698a72 0x3b2e21f8abe9d5b) (w 0x23dc2d1806509e5 0x13ce32785bd0ae6 0x16842d18065132d 0x137626e8cbe932f)) (q (w 0x38b233ec3250cf9 0x160c61683230bce 0x3b1c1008773173a 0x11e437a810f01fe) (w 0x2afa37ac4510956 0x13643264c2d9a2a 0x36e06b80db093e 0x135474f80dd0c99))) (q (q (w 0x114406d847708f2 0x3a6a06dc5730ca6 0x179c2ee40dd8ca6 0x2afc26cce0709ab) (w 0x36943b980db01ba 0x16d42b987cd1a52 0x16b43d887e91642 0x34562808abe997f)) (q (w 0x11bc703853702e5 0x11ea0b9c45108e6 0x19b434184e30206 0x177c2bd87f90bc2) (w 0x16bc228817308e7 0x36943b9813901ba 0x16d43e685ad1a52 0x32fc59085730fd2)))) (q (q (w 0x38b600880da997f 0x11cc0b9c13902e5 0x1dcc22880dd0b0a 0x15cc2dd8d291b4a) (w 0x36c70384729d37 0x114406e85851d36 0x16ec6948da50ee6 0x11e2239c7b10ae6)) (q (w 0x12ac07f80db1c0e 0x5cc7164e9b88a2 0x179c2bf8abf02e7 0x15cc3d88d5f0402) (w 0x4423985bb01ba 0x15ec0b98e069abf 0x15cc3d88d5f0bd2 0xb9c5bb01ba)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(5,1108005919353659542),(6,25995041365473771955331078),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(25,9076798003793396162710),(41,139102516093015),(42,32038674262801896899411984),(43,999917878961578119),(49,6235476935654773530676),(51,7305698876042572267655),(53,391835709717291015),(57,238713322386694149),(60,22541666271249),(64,66527433515093),(88,1108013067185864867),(92,56630687973455),(99,8228184702363708260488),(106,16979255381),(108,9187496469987362930820),(109,571994494808431418821982707844),(110,127558852731087),(111,75566940541929766276989083),(123,2535563671855190409825249164050436),(171,1117016417612955768),(178,1135026966690889852),(181,761166618121920597),(185,8523364153083766661172),(186,9224371956933029675195),(188,1121523314164293729),(190,6789163015433339699335),(196,9445872497403442348194),(206,7674638251220450508936),(207,9445746394417000456352),(208,8744680027829260558468),(232,8301827550826086908040),(233,38552297659139910989105131537762033801),(234,15089819494550180372486),(235,9187437930889862357145),(236,26643054691),(245,1315075283132653572),(246,1315079681447600132),(250,999896434793955470),(256,810742502202318980),(259,1035947774888738918),(262,3837386660635610390535),(265,10847144907794660253702),(270,9298167940976408625307),(271,126455515504774),(273,4026966057),(276,1237045),(281,1044959372122824868),(282,9335115477816914313385),(283,56630687973383),(284,74357719601440902302318798),(286,6509895697),(287,8560239617486827618436),(289,328780366661976081),(290,6789163018732612681760),(296,2435235959247418310662),(299,1806001728584532012),(301,52232909922372),(303,11073396756),(304,56630687637529),(305,102266259734690),(318,67103500285672163697148052),(320,8338919220998489505940),(325,3355828239),(335,16040583354),(344,8117540287059636330629),(347,95119098388615),(351,1652879341253935148),(355,53332488618009),(361,102266662445202),(368,990909028627644563),(370,47833453846550),(392,4094124070),(396,7010614031154278482062),(401,9076770979996205965462),(402,1108009767241474203),(412,37480611392548597437677612),(415,1153060606720680098),(416,1153058408033067177),(417,8560118005452541927560),(420,76170444013856571874508940),(427,80273342496835),(429,224306680922183),(430,32039670540121858879045636),(431,26374619235),(432,887298196832829572),(433,896305396087570564),(434,950348591616016516),(435,124804368744580),(440,1459208065542299652),(441,1459212464192790532),(446,116561924366468),(454,262474421489161483201370275844),(455,12027664488512367419398),(456,2515281263461092059099099814264898),(457,12027736550504854511622),(462,1139535514053419196),(463,126457663250566),(464,9445746397716005126289),(466,32040297747438611536035865),(467,9334863232799689334808),(468,1010191112170163810792387452994),(474,1567320846489067599),(475,68723033915428),(477,7969822201690503454870),(478,7305658334849832984711),(479,15053020595190753755202),(481,923326993851793540),(483,441403896880578610),(484,932334193106534532),(486,68725785616455),(487,986377388634980484),(488,14647097636781151133702),(489,119860593524899),(492,2150158272886847717547753259286534),(496,53332153114649),(498,16979927203),(501,1139540463332327612),(502,127558851764311),(504,990909030104408212),(515,4058707082415199346758),(517,1842030525603495980),(518,1153060609539670184),(521,1153049063392125093),(524,41875083675052245073449614340533616776),(536,101553347930352102320373776),(539,116562259910788),(542,1013431976446238865),(550,8214613602077204696530230297436181),(558,981902380739747986),(569,8523364153083766841396),(577,810732055700734004),(582,1958013),(588,15570935971),(590,999917878962077846),(593,130304208502836),(605,959364587232329875),(613,3837386685926860988438),(614,52232909922324),(615,47834259169287),(618,15503827140),(620,1040451374985887949),(621,56631359103017),(622,76171403451737080864342171),(624,1153051262549614759),(633,633900564528076345723970044064),(634,15089828512195668254741),(635,307041169745400862655577161794),(639,9335047913926496157736),(648,32988906004525),(654,56630687899673),(669,123709488152729),(679,126457663250599),(680,3837283095438514528281),(685,5213136407654937053191846025043976),(687,1008890439170834528),(688,123709488275664),(696,9445872513349314060476),(698,463918595274334230),(708,53330340872209),(714,554003234286264358),(717,8781650092566124806215),(718,68010194893611054185111712),(722,1071984270166769830),(724,99517144965267),(725,9076838540037728886919),(743,68725315878991),(746,544994385696464934),(747,12080472146),(748,562996688169050163),(749,7748447760357436604563),(750,15839584452),(751,1139518469944688692),(753,200118431744044),(758,139100905914530),(762,9445872500154771898583),(763,77380034150467026522439764),(768,1035920279110746137),(773,72241804016977202249867404),(776,433309843793433652415088869380),(781,4464440855001540362265),(782,2150187976193350061137708989063174),(811,68725584339004),(813,1121518367436087446),(824,68726054076475),(830,9298267022916855414939),(832,712723),(837,9482766002593493065876),(839,9187325324955051303060),(840,9150233644883486949449),(843,1117016417478754424),(858,40133852299281),(859,1751936540138848260),(860,1769950938648330244),(861,117661100007558),(862,69519433170746942270545960),(863,1751958533056086060),(864,1823994134176776196),(865,3318039),(866,1842008532686258180),(867,7748447747163028619411),(868,65287897906426778783719557),(871,3252501),(872,3837359656632313847816),(873,9999712309),(874,3350805),(876,3252503),(878,1153060608666992819),(879,3350807),(880,4095650118955552137298),(884,103915996954786),(886,3252517),(888,3350821),(890,4706051406646612080772368821329972),(891,252559716987521837668862312452),(892,3350823),(893,1769972931565568044),(894,14352044320389790793794),(895,76170812696493581079822409),(896,14499618272979467206722),(897,1819512527466643500),(898,990910679707459732),(899,53330340814865),(900,12130544221903226470881691335905116169),(901,3350833),(902,25389877416323669033009156),(903,3911101603527679746068),(904,8302021240249244057760),(905,3252549),(906,200118431686700),(907,3318085),(908,13429792686196140769324),(909,1044962120431878238),(910,3252551),(911,468396903785209861),(913,307041169819187842248950251586),(914,14942340130748496445506),(915,14610298737421724516418),(916,756685010740740136),(917,27381252195),(918,1335320),(919,262472305868950137102397882384),(920,262463237744544753136515039236),(921,9224385468831423414426),(922,3318097),(924,56630687899670),(925,463918596079820825),(926,139103322153129),(927,14942245541958624911366),(929,262472306053458114634320543810),(931,3318111),(932,80273342496875),(934,3187055),(935,27112816739),(936,139103322210492),(937,80273342496840),(938,954843394345042004),(944,1134987379439861884),(945,105015844151461),(946,8389484597),(947,963850593599782998),(948,1035908187637710950),(951,684627416702812184),(952,1008886589873487968),(953,810728206269186100),(955,9482747974450886811784),(958,990910129816936596),(959,65592084914381524554621062),(965,8389492795),(968,7674638252319962153096),(972,9445854497300731469977),(973,8338811130758537650268),(980,9335115471767988977758),(985,990910129817165977),(986,50583239294995),(987,65289853454939626171441202),(990,3837251556495415623705),(993,50583239565331),(994,549710667369788644338594611334),(995,468400752277233669),(1000,1117012568181407864),(1007,16980385973),(1011,959367887847760019),(1018,17614339960404300322196309007273181190),(1022,7859069664260307075112),(1024,999919526551486614),(1026,68010047306130620176081044),(1028,103910358720529),(1030,1153060608667197628),(1031,68726725271643),(1032,11207893017),(1033,4462657519994195737160312458649670),(1034,136904700829793),(1036,1116972980930379896),(1038,1139537711398584407),(1044,9261310487124506099878),(1051,4501505510174120886311),(1057,7181320242),(1062,120960776315013),(1066,882806694182461588),(1070,88255421988844984502124548),(1072,29140078370836),(1074,56630956449865),(1075,463924093772251215),(1076,1139548160517644476),(1077,1139548160517644349),(1078,382835107532316694),(1079,139103388901540),(1080,1024094),(1081,51682885672982),(1082,68725181653069),(1083,770131),(1084,108313439240333),(1085,382838957232504857),(1086,46733271146521),(1087,923346238124015764),(1088,972895731307806868),(1089,1139537712002793640),(1090,139104932790487),(1091,2515281263158676100723159224303636),(1092,140754468946140),(1093,1139547610426286177),(1094,2619671858843062804484),(1095,1121520014354227252),(1096,51682885287958),(1097,563000534983155732),(1098,1130524467246309524),(1099,9445872513349314060436),(1100,434198),(1101,238718270792957957),(1102,1121523864994226360),(1103,47834259308569),(1104,846776246486589580),(1105,84122774044758),(1106,130306355986516),(1107,123709488275637),(1108,8302007711854148894856),(1109,977347095474798616),(1110,977365239832772680),(1111,977347096280104984),(1112,1108013067185807558),(1113,936832844864536709),(1114,51682885673030),(1115,1008872844031746144),(1116,8302007694811517321352),(1117,3099323249499515797510),(1118,139103792021700),(1119,70126220356796744439488534),(1120,8744644003431160627348),(1121,833250051756556328),(1122,3837359658831538552840),(1123,1040449722765156487),(1124,855768601864618126),(1125,1112492474403037332),(1126,15053097165180512075842),(1127,999883789940473998),(1128,3557064724),(1129,140754468700348),(1130,262470492037476332793191841836),(1131,999887088274006158),(1132,959370087072440467),(1133,7047444454062500708488),(1134,972861642219094152),(1135,84122639433780),(1136,3099161103420054618116),(1137,127558516768877),(1138,1139514621721690274),(1139,140754468577468),(1140,47834460618772),(1141,977365239832690760),(1142,436900845800652817),(1143,9297843613625530097688),(1144,9445854497302006636713),(1145,1062973771169046661),(1146,8302003224201265709204),(1147,136905171460294),(1148,1139541563179540688),(1149,1153060608801570992),(1150,633900564823228753952791756952),(1151,382843355748802580),(1152,828755250437578897),(1153,999919524538138766),(1154,1013428677710028948),(1155,74357498236005667501834391),(1156,6510272534),(1157,122602056712224),(1158,8117549295912521187534),(1159,990910679572709509),(1160,8389361724),(1161,127558517137613),(1162,9187433413538822389784),(1163,8389361717),(1164,8560307180278472016004),(1165,4543789646985258791548578461524104),(1166,4543789646985221830500938738106503),(1167,9076816018191502762162),(1168,414377898989232148),(1169,68727664771125),(1170,13540387581146570522690),(1171,274854729019115366590001463342),(1172,53332153090118),(1173,70126036348732513641111590),(1174,963817602008948745),(1175,53332622934041),(1176,770099),(1177,770086),(1178,999908530361262128),(1179,40878426359450087458638480498427609236),(1180,69823731201487537983512728),(1181,434214),(1182,756688309945835529),(1183,544992182982221832),(1184,61029808136214),(1185,3154452512),(1186,20771337609745775837261064124471197700),(1187,66801195282510481150058631),(1188,959382182504931349),(1189,130304812490874),(1190,4503239681245185692769182607900724),(1191,436895898602676292),(1192,68727664902197),(1193,4026966052),(1194,9445872495206566863053),(1195,53332153114694),(1196,110620808131337928653201454),(1197,117661570228358),(1198,1126021967399051474),(1199,16980336855),(1200,1153045214564942032),(1201,1139538264241840292),(1202,7859141737249454276770),(1203,1153058409375654104),(1204,15089828501747556081668),(1205,999894785526513806),(1206,14647012043646870560774),(1207,81919790981188),(1208,47834460635161),(1209,8560307153885360767068),(1210,130300517498972),(1211,15905824860),(1212,95668787273862),(1213,74357719601440902301991080),(1214,32039854985043498058162180),(1215,936844940499099784),(1216,1826941),(1217,8389492828),(1218,1368117),(1219,9335160511064878760114),(1220,1153058409375523029),(1221,1007654),(1222,68725986992188),(1223,6510051353),(1224,68725986730009),(1225,8389042208),(1226,936845489248256136),(1227,74357719601440902302081201),(1228,68723033899040),(1229,990909030104334357),(1230,1044962113653235737),(1231,56628405936150),(1232,83015275585544),(1233,1153058409308160169),(1234,68725181423641),(1235,1787965337157812228),(1236,8560307132444682453029),(1237,238708374114467845),(1238,50583239548948),(1239,436899746758729745),(1240,53327991832584),(1241,103912238432348),(1242,828761848916811924),(1243,1237030),(1244,9076816018191838306482),(1245,136904701649080),(1246,563017029335531597),(1247,32947139699609123953328172),(1248,66498779337643682792120370),(1249,257507245719818251383861297158),(1250,46732801245209),(1251,3837283095438648746009),(1252,122602056810528),(1253,436899746289025041),(1254,68726724927508),(1255,563000536660877337),(1256,54407860551667615931891737),(1257,4026966036),(1258,8389042196),(1259,563003285439946777),(1260,1783483730447679532),(1261,57181517258799),(1262,563009333223923732),(1263,77380587570814084632092834),(1264,4848067889464883355353859535077400),(1265,563000536661000252),(1266,140754468642997),(1267,382843355278901268),(1268,382835107532316680),(1269,1466406),(1270,382835108740366361),(1271,563003286044188704),(1272,136901278269492),(1273,1368114),(1274,972894631594459229),(1275,53332622835737),(1276,3837138962656239099909),(1277,1139548159443697837),(1278,756683907134595081),(1279,6198754567247072796692),(1280,9445872504003532390573),(1281,9335115471767922376866),(1282,972894631594008597),(1283,1139547611433074872),(1284,3837386689776091471910),(1285,963862685744357416),(1286,40134322102279),(1287,463918595274252313),(1288,945853788350218387),(1289,1044959372659425413),(1290,633901772974213054942042914868),(1291,4058752127208035786793),(1292,136904701427878),(1293,9335174028461703037104),(1294,990912327162527892),(1295,9445854489604150075545),(1296,972878684850667668),(1297,8191286718313780134033),(1298,9187586561773334241433),(1299,563003285440167968),(1300,9187586561773535666329),(1301,53332488618001),(1302,65894242622850078675615876),(1303,8523409190731657134287),(1304,9076811514592278274246),(1305,56628204609558),(1306,140754200355000),(1307,1121513419298078873),(1308,33551491928950896100589612),(1309,126457864577158),(1310,1108016365787996326),(1311,65288783476258500376731781),(1312,3394583760616297144391),(1313,8389509214),(1314,9445746394417134698656),(1315,9445746394417134690464),(1316,8597155632980245651604),(1317,8523409190179820552345),(1318,136904701575352),(1319,1139511872942538905),(1320,1121523315909263513),(1321,57181517570055),(1322,1126004373065261234),(1323,846777897163235461),(1324,990895284665188500),(1325,126451958226985),(1326,1787965337627713540),(1327,140754468946108),(1328,9076843046387410083975),(1329,7969961796233904054313),(1330,1022420481855627428),(1331,1022418282630906004),(1332,968391031027835033),(1333,5192923324204827137582702210482237),(1334,127008023036070),(1335,463918595878494230),(1336,136904298922168),(1337,53332488675408),(1338,7674638256168252801159),(1339,8117414159882596286597),(1340,1139540462862303355),(1341,8781650092566125265041),(1342,139104933036216),(1343,9335065929974743187604),(1344,837766849148240017),(1345,7969952822021810364549),(1346,1024110),(1347,138004548583588),(1348,15839584420),(1349,794715),(1350,7859141737249454194841),(1351,968371786755506323),(1352,14429888659),(1353,633893310382795288095562661940),(1354,204819),(1355,950362887616102533),(1356,53332421550112),(1357,382851053202341893),(1358,8117526762517664243845),(1359,1826938),(1360,468430992672604201),(1361,139104932913336),(1362,990910679573217461),(1363,1139529467276443829),(1364,8117540287063797440645),(1365,1117015317564457080),(1366,7674638256168252801157),(1367,1121523315305160857),(1368,6510272537),(1369,40878264097695863098152565067800059912),(1370,1153060607593136290),(1371,328785314934104086),(1372,16912310332),(1373,9297816618419400769660),(1374,8389484636),(1375,981897982156111924),(1376,8389361723),(1377,9150580475938649784440),(1378,1117010915222388856),(1379,8187682863),(1380,1130525566757953671),(1381,6308634671),(1382,107),(1383,74960337607122626161082516),(1384,401455),(1385,1139548160517439581),(1386,2150158271677774314972788484874287),(1387,57181517430825),(1388,3154378774),(1389,68725651152941),(1390,468430992672219143),(1391,382828510462550021),(1392,3837386691975651647561),(1393,168797668150216573936684183442075429158916),(1394,876638),(1395,770107),(1396,990910129817288852),(1397,67076719501344),(1398,3837359659931050491912),(1399,25389877416324768745963524),(1400,108312969494662),(1401,328785314934104084),(1402,3837359656632179695633),(1403,22542136057863),(1404,7305658333200229924999),(1405,990910129816895557),(1406,990910129817288885),(1407,14647043593584213434388),(1408,8188076111),(1409,901179),(1410,66800715437450194964250757),(1411,9335115471767049961634),(1412,932341890627543180),(1413,127008023109777),(1414,32947139699609123953328189),(1415,33551602663459632861003820),(1416,139103052759112),(1417,8389091360),(1418,1819512527466668073),(1419,981902380337037398),(1420,12684599388),(1421,262471701406026817888745537580),(1422,50583642480708),(1423,1139540462862303419),(1424,1035926878462746676),(1425,3837386678228132069401),(1426,1153060607593095237),(1427,116004651442244),(1428,999917878961037335),(1429,7674638256168252850309),(1430,140754468438203),(1431,1139547609687818408),(1432,887266306096152584),(1433,14942340134597927993410),(1434,14610298741271156064322),(1435,1121517267924459668),(1436,46732801286149),(1437,98967322140813),(1438,563003284902903825),(1439,9076798001593969074199),(1440,70126220933327874010955926),(1441,74357461274957479163379847),(1442,68722496970784),(1443,74357498236005667501834374),(1444,138555311235258),(1445,69823657410009289765077124),(1446,8117490733720645304465),(1447,936844940499099788),(1448,15168020649),(1449,40133852315665),(1450,3837359659931050475552),(1451,569517405508739995734220275814),(1452,117108928127037),(1453,5838905369),(1454,269898736994379865885369737277),(1455,6912622639),(1456,17614360195764927892965315670062546948),(1457,16980386011),(1458,1826926),(1459,32988368936977),(1460,1153058408234393753),(1461,436900845800595473),(1462,7674566190327542120583),(1463,15436669071),(1464,5838782483),(1465,117110337872035),(1466,9335174032859279589529),(1467,1139548160517742812),(1468,139104999973084),(1469,619044376919506660841263349906),(1470,9335065929974743072916),(1471,68725986992181),(1472,127556503502957),(1473,127557107744932),(1474,4026867729),(1475,6198795139783477764136),(1476,136903694934200),(1477,74357424381469331744276614),(1478,9187514495383337353363),(1479,972878684850626695),(1480,126455112474729),(1481,563003285440143392),(1482,7969961814928219381908),(1483,954842291477094409),(1484,7674638263316085088392),(1485,13154754729),(1486,135805256892580),(1487,990912328840544404),(1488,3837386689776091471913),(1489,127558516908205),(1490,1139547611432681641),(1491,139102516609205),(1492,756688860038086696),(1493,75264192600716634483335255),(1494,262463237855265752722788368388),(1495,463924093772275785),(1496,463922444504834121),(1497,6789122479188201316485),(1498,136905037242564),(1499,9076770979996407218326),(1500,815243901531111464),(1501,7859128219301800099880),(1502,136905171460193),(1503,9150125515057358118932),(1504,9445872506202488479932),(1505,563003285842878496),(1506,68725651120160),(1507,968373436022988947),(1508,9076798003793396162695),(1509,972894631594926228),(1510,1139500321626857493),(1511,1126036811544150194),(1512,8560307183028324827285),(1513,127008022798471),(1514,990910679573217413),(1515,68725986992195),(1516,53327991848980),(1517,990910679572709523),(1518,8191327264457945718919),(1519,9187491980684071469216),(1520,9445746397716005191833),(1521,67076786634805),(1522,8187830325),(1523,76473118397796776538341508),(1524,136904700600414),(1525,9076838537839242788999),(1526,8707908164912011403409),(1527,981901280825409620),(1528,9334710100518767632471),(1529,8302025742199402438809),(1530,9335034403677772824780),(1531,8302007728900203028615),(1532,84122639843412),(1533,136904768757975),(1534,1548320),(1535,9150125545844287676436),(1536,1918569481602930360324),(1537,8302034753247350751377),(1538,1139534415682830481),(1539,98530332314965985013850118),(1540,29140279730208),(1541,1237042),(1542,26297162139916837228707858),(1543,846776247090618516),(1544,127006747828393),(1545,617050328453922884),(1546,139102651064473),(1547,433311053604868139712348897324),(1548,47834460635158),(1549,1013428677710069908),(1550,65592084914379326806704292),(1551,7969714099905477402633),(1552,15839592611),(1553,4464440867097980248072),(1554,1121523315305283753),(1555,8523368657784919343254),(1556,1139537711398125655),(1557,9445854497302006997205),(1558,557138912105542943020330418228),(1559,923334691372802184),(1560,9335065932723455115348),(1561,887308094182588581),(1562,7821797812163685064724),(1563,1013429776953016372),(1564,5903611203607747166268),(1565,923346238124064922),(1566,123709353918617),(1567,1035947775090065607),(1568,2751725585),(1569,16912310364),(1570,140754200355032),(1571,7859069662060277170216),(1572,563003285440069692),(1573,999917878962151559),(1574,8560050449808729710601),(1575,1121518367436087431),(1576,139103792021668),(1577,1139547610493419735),(1578,1139547609217966233),(1579,981897982155882520),(1580,959366236768223379),(1581,6308945945),(1582,1252047978764632082),(1583,8389402711),(1584,7969961814928219381896),(1585,170161456337575601869779096912309474443270),(1586,77379960354481335419928750),(1587,8302007711854148878472),(1588,74357129229057803783684231),(1589,1134991228871409788),(1590,7969952822025031721107),(1591,563017029805056045),(1592,5030592243528567713122289458528404),(1593,990879888884990013),(1594,563000534513369133),(1595,981897982156013608),(1596,1076474122878681250),(1597,14832083004),(1598,837766849014022289),(1599,950360688592978068),(1600,954875284410507429),(1601,1139538264241643693),(1602,8560172024453847810101),(1603,4021858626415561875526),(1604,1121531561642492073),(1605,130306356584580),(1606,1139533859148005463),(1607,828746454143238280),(1608,563003285574426644),(1609,959366236499771539),(1610,7231862348606625349765),(1611,144296672570206817091529700672278408347654),(1612,70126220681076809874989138),(1613,9076798001593970114583),(1614,1139534964297597092),(1615,609138741206458775317888958598),(1616,563003285440184340),(1617,37480611554697975232274457),(1618,68726725247029),(1619,1116971880478351369),(1620,9187541525227841986773),(1621,9445746396616225054880),(1622,1648384540672639036),(1623,17593863946245),(1624,860289795288826018),(1625,138004280434854),(1626,140754200223957),(1627,116561924366501),(1628,139104932757692),(1629,1139538264174731440),(1630,1139534415213011092),(1631,7933059317379904643124),(1632,2751668241),(1633,123314344747336099095494722),(1634,67623992074276),(1635,1153060606586691772),(1636,391853302507315220),(1637,121510263562405),(1638,16980385980),(1639,139104932757688),(1640,47833453633555),(1641,463918595274121235),(1642,139100369002649),(1643,3911169165218134999084),(1644,19949489871648497254678534),(1645,1819512527668027438),(1646,1008890439305035872),(1647,3837283095435360141317),(1648,9335065933273747808416),(1649,1139548160517742780),(1650,1153045214564819104),(1651,1139534415213011140),(1652,68727664771117),(1653,1040455223477985427),(1654,8264952076524132671509),(1655,901142),(1656,1139547610426384537),(1657,8560307160485383684229),(1658,37480611550193828399530053),(1659,53332622811168),(1660,977398225181523992),(1661,1121515609998917656),(1662,1116976830227726456),(1663,307041169708493863709275947074),(1664,262463237744553761983627837444),(1665,127558851682329),(1666,563000534983155748),(1667,17614096561584327188257083268694155310),(1668,1134986279256858705),(1669,163426221028544491710826299398),(1670,139101375635620),(1671,3837386678229943779335),(1672,7382769751),(1673,1008926177124515936),(1674,8154420260563641073716),(1675,1139532215585275928),(1676,138003206561942),(1677,1153052362329686185),(1678,6912647215),(1679,67103352950413652806238343),(1680,262472305979671137239970709570),(1681,7449518127),(1682,309517049787042102961597030453),(1683,47834259382345),(1684,8560329705974398263431),(1685,47834259333127),(1686,119687567288493311217205314),(1687,1648378493358686257),(1688,8744770122914773704864),(1689,262470492295739760873408970758),(1690,8117526774614708363397),(1691,57181517570089),(1692,8707908162163501007045),(1693,436895898468458528),(1694,71939646596769812619509897),(1695,1071983720075550886),(1696,9076870068535266394247),(1697,1121514519011033236),(1698,262474119257666047147497807878),(1699,32040297801484556246286402),(1700,61029808365618),(1701,12013330473),(1702,6912647209),(1703,36876037932891126331031596),(1704,468430991934431273),(1705,122060555886739),(1706,122106119944511073196294188),(1707,127004935118873),(1708,414377899861377029),(1709,102266461036706),(1710,116561924366485),(1712,95669055668379),(1713,828755250437603461),(1714,76473819464162810965336226),(1715,9076843046387410526383),(1716,999908531435151495),(1717,95668787273879),(1718,68726725238869),(1719,999894784855359521),(1720,9335043388883439091857),(1721,999908530361467015),(1722,5839044633),(1723,1826854),(1724,418881500093194260),(1725,1035951066040410153),(1726,972894631259168916),(1727,7932928701997742456968),(1728,77380587633865029573877941),(1729,815235105438089240),(1730,8389042224),(1731,1842030525804879918),(1732,56631157776457),(1733,74357239927539943622721671),(1734,16980148387),(1735,8389492796),(1736,262472608284849956897687650308),(1737,1548336),(1738,6509953049),(1739,9076816015442857910427),(1740,77379554490087315038904480),(1741,8389042212),(1742,68725584339012),(1743,2535576054278599099717986134999084),(1744,139104932913368),(1745,17593863929875),(1746,1044962121438535813),(1747,262474118076930293647676858374),(1748,483366),(1749,67077122277455),(1750,67077122302031),(1751,207994783005536661040464461830),(1752,25389877416325868257591300),(1753,609136625549358421578226147490),(1754,4021867631414518071340),(1755,8560248618089079537797),(1756,1139538264241578153),(1757,563017029469773901),(1758,262471096758649569834780794900),(1759,7305671852795540676743),(1760,3911007005393234894870),(1761,6912983081),(1762,999917878962077875),(1763,1116976830361927800),(1764,563017030140862524),(1765,1139548706112372898),(1766,9297974257601169399932),(1767,32989308690452),(1768,828759099802173576),(1769,77380033916260054220111924),(1770,9076843046387410395302),(1771,468396903785177096),(1772,882807793224327330),(1773,8389320783),(1774,8187772975),(1775,307041169819187842249151594562),(1776,15089819494548301324294),(1777,8389607469),(1778,1024045),(1779,53332488560657),(1780,9187307307257403048072),(1781,262463237486290336104581316612),(1782,9113736524086650511524),(1783,10773281374154447331332),(1784,10773137257317103992836),(1785,7859123705255805616180),(1786,1139534415548506272),(1787,468425493705203782),(1788,4021858624766025973828),(1789,328776518169952263),(1790,468414496172703761),(1791,1121523865665339576),(1792,1121520016770400425),(1793,9297920205609078169724),(1794,6789217066326187851929),(1795,119861063303365),(1796,29140078297108),(1797,1044959372592316565),(1798,123709890871443),(1799,136904298537113),(1800,53332622778385),(1801,563003285574426692),(1802,810727104273874977),(1803,90715413979161),(1804,3557154857),(1805,136904701427751),(1806,1139548710004695209),(1807,1121523315909140633),(1808,609133602681357510002217107588),(1809,2056286),(1810,126455716831366),(1811,70126183868677649702387846),(1812,16039813207),(1813,136904700600407),(1814,69823546729544850930417811),(1815,2535563671855448907461402672087084),(1816,9150598490336890814584),(1817,436889298781020180),(1818,9445746396616225038496),(1819,103909553512473),(1820,990912325283381388),(1821,1153060607593504956),(1822,77380439947316950446899353),(1823,262472306053471625983361122370),(1824,51682885648391),(1825,121510330744965),(1826,136904701649112),(1827,119860593524808),(1828,9445872504002122743953),(1829,9445795942808659026095),(1830,626467785914823264191076696196),(1831,15502860313),(1832,139104060399804),(1833,990912329042010260),(1834,4361203391989789400602839052197981),(1835,76171477283759268386439344),(1836,74959046177398833338679416),(1837,1139547610426024089),(1838,623996741908551423022083735721),(1839,140754468757692),(1840,1153060607593455785),(1841,1823999635359309828),(1842,9445872514447617368226),(1843,136904701411492),(1844,122609976647877),(1845,47830903496712),(1846,959350293513273368),(1847,55616491349509745386070151),(1848,1139528365549494324),(1849,2150187986168168849249794175631432),(1850,2150148367250544283765036835766278),(1851,8389492789),(1852,16980435108),(1853,16980435107),(1854,15503483004),(1855,77379554490088964776173728),(1856,269902968640626434002379194434),(1857,2150168177918171692144604450529326),(1858,127554288590908),(1859,15052975561944064507982),(1860,136351858360345),(1861,2535563672762512274618840083185730),(1862,75264709109550703250309254),(1863,616568497025313243742816223364),(1864,7896021699202881994838),(1865,7895895594564756512854),(1866,7895967656007152246870),(1867,9187586552976167600293),(1868,9113741029887247163540),(1869,571993285771890779315753869444),(1870,136904365940932),(1872,574474002033400409435856822470),(1873,7315234848),(1874,224307687555116),(1875,9076811514592278274198),(1876,9187491980684071469263),(1877,9187586561773468557465),(1878,927853685505220660),(1879,574473698731890209023478251653),(1880,986407079945846932),(1881,990910679572979859),(1882,1153035867574894761),(1883,74356907868128918665109651),(1884,1004424226965717044),(1885,7969952822022145548340),(1886,69521425955105635625517190),(1887,136904298659993),(1888,1013431426220458036),(1889,136904701649111),(1890,7969714099905612546181),(1891,7932910683750807928884),(1892,77380440041898040649744552),(1893,8043721781721263382580),(1894,9335047910078071341108),(1895,1153060609539612840),(1896,1121523315238051993),(1897,74357461301979627019059332),(1898,968375636791197847),(1899,139104932757565),(1900,123615801330887422097104902)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577171 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x804271803f08f5 0x1fe42f085e91306 0x16142ef85dd0afe 0x27626afc5bb0ae6) (w 0x2c0c38e826715a2 0x17e41c9822f045a 0x29b42d083fd0406 0xe6c03f83af0aa2)) (q (w 0xdec3b987e9008e 0x11fc3f98d5f06d2 0x15cc329858508a2 0x11cc3e681730b76) (w 0x2d0c1e74173997e 0xdec7038ec71d36 0x2d0e32984510f62 0x16ec2ee85e90de9))) (q (q (w 0x1bd42558b428deb 0x37423981730f2e 0x4e43b941738b76 0x1c7c165870c88e7) (w 0x4740a4820b05f6 0xdfc1c4849d0fca 0xda465f845f075e 0x1b44d346f580fe)) (q (w 0x2043f5470d80ea 0x2d0e25784b50fda 0x20c3b9848311ad 0x3ae405e80890182) (w 0x3060dd8796817b 0x126a6afc4391c29 0x153270ac4510956 0x3a6e27184251abe)))) (q (q (q (w 0x3a6e74d850f0fdd 0x16d42f282350f99 0x3b3274fc7e91642 0x153274dc3e91d36) (w 0x3043f784e3084a 0xbc44640c18fde 0x98a763c48510e6 0x2e6c07d80e305a2)) (q (w 0x38e3d8837d0ee6 0x38c08389b30831 0x28c32987cd0066 0x2f42da80bb017e) (w 0x19b43f484431642 0x135c0d681ab053a 0x29cc3f681351d72 0x138c3fc84250382))) (q (q (w 0x14641e584d30fde 0x3b0474d80c107d2 0x138c2128a72817b 0x32fc3f68ec10fde) (w 0xb1c3cb40bd817a 0x2fe3298033026a 0x63c07d8107079d 0x12940d5839b0176)) (q (w 0x1ec44888329026a 0x130c0e684d70ca6 0x1fe43f784d3017e 0x195421284e31d72) (w 0xfa428c83cb0886 0xca05fcec11d36 0x26bc3cb40c1826a 0x103c21c8e150ef6))))) (q (q (q (q (w 0x1fbc75c84e3084a 0x345405f86531d82 0x2afa05fc3e9017e 0x1fac2a685011abe) (w 0x109405f87ed0102 0x1fbc05e83e909c6 0x28c0d540bf9d82 0x138c21282c681c7)) (q (w 0x3941b5846a8833 0x17f4674818f11aa 0x2a143368525062a 0x6b414e80bb0696) (w 0x1fac5608135119e 0x2afc26284d70a02 0x3ae43f987e50872 0x6d42a387e907d2))) (q (q (w 0x1fe405f87f10a9a 0x1e5c27184251d36 0x12ac24e40bb8832 0xf2c2078519026a) (w 0x10643cb80bb0886 0x3a6c1f48eb90a7a 0x154c2ac8a928177 0x3ae405d87ef0aae)) (q (w 0x29cc28487ee8177 0x2ec3f680810fd6 0x2ee2718425017a 0x1faa05ecec10fdd) (w 0x27c42128501144e 0x2ec05e81bb0fee 0x2dc015814c817f 0x12c4060402b80e2)))) (q (q (q (w 0x29cc3f640718ca2 0x109405f879700e2 0x1fdc05e8eb909c6 0x10e455f40b78176) (w 0x28aa05bc3e9016e 0x2ee05e84e3084a 0x2de05d80b70ef5 0x194425484510935)) (q (w 0x2f662f89f08177 0x1c60dd80710f2d 0x2afa05fcb810d11 0xd4a060c5370a72) (w 0xbc4be429d837a 0x4d4060849c8833 0x13160538abe8887 0x7b41b7802d08d1))) (q (q (w 0x6c40b7876283db 0x253a2abc1c1119e 0x16ec06e455986d6 0x1d8e0418b6c81bb) (w 0xeac1d9804d0725 0x149421385468727 0x26be0458aac929f 0x15ae2b580b70acd)) (q (w 0x26ce077835d08c9 0x36543e682a31ba1 0x153c02d830b14c6 0x1fc432a813f072e) (w 0x80c6df87cc8a9f 0x2dac4998dc30ef6 0x1fc42a7849d0a36 0x28ae1cd8c268a9f)))))) (q (q (q (q (q (w 0xac2531c10f1505 0x31b43b942b1821e 0xdfc1d78a6306d2 0x1144060844300ae) (w 0x32fc28980690956 0x242e485849e8887 0x1fa422188df0e09 0x381a221c4ab08be)) (q (w 0x3fc59b8d4309a2 0x1284191805b0ee6 0x1fdc328865b14c6 0x4d425584510886) (w 0x1286284884c8887 0x2372382c10b1171 0x4d4221845f11be 0x194c24f44438956))) (q (q (w 0x29ce08a8df29173 0x313c32d80d706c5 0x313c5394a838176 0x110c3cb892f0a36) (w 0x138c65a86b10fde 0x196c09c83629527 0x3043d880bb189e 0x2a4c5e5847906f6)) (q (w 0x39a45414a9388a2 0x2a4c5ea8b3708ea 0x302549c4510f62 0x4ec2394aad8a26) (w 0x5de0bb8a8e88e7 0x2ab62288aad08ed 0x395a5c0c5150ff1 0x178433f82bd0b92)))) (q (q (q (w 0x1f343bd8b811306 0x1fc43f486f515ea 0x110c3cb8cbf02e6 0x138c1b48a930fee) (w 0x11dc55687ef016e 0x1424228847908a2 0x153a0b9c45108ee 0x114453987e91456)) (q (w 0x1e5c54987f702e6 0x114461687ef0886 0x29ca2a7c3c50782 0x153e0b9854f0276) (w 0x2afc37ac50112b9 0x1274564839712bb 0x114453980c10276 0x2afa0b9c54f02e6))) (q (q (w 0x6aa2a7c52d0a62 0x28c15b80671ac2 0x263a033c1c30276 0x2ba43bf82b78652) (w 0x1fbc22187970f62 0x1dfe5398173094e 0xb1a033c7b100ce 0x2bd43bd806709c6)) (q (w 0xeac1bf83b300d2 0x129c3f785510f9a 0x1e5c25487f7197e 0x2a4e0b987e90886) (w 0x19a556c5011c71 0x29c06280b7081e 0x70c0348aad157e 0x1e5c3f4807b0ef6))))) (q (q (q (q (w 0xe5c03340b78886 0x6ac0b681870ee6 0x11cc0e18069014e 0x1fa403d877b0126) (w 0x2ba25c0c4430f2e 0x2dc5c08abf0a02 0x6aa05bca9306d2 0x4ec05183971d5a)) (q (w 0x2dc2388a7300ce 0x1a403d877b0386 0x5cc22187970fd2 0x1fbc22187971362) (w 0x2762033c173094e 0x99c4ed8a5d1b52 0x82c591893f0062 0x47425286530fe2))) (q (q (w 0x1fc4e3814906fe 0x1f9454980670f9a 0x110c3cb84510fe6 0x12a43fb8cbf0fd2) (w 0x5bc14f406782e6 0x2de0d581b10846 0x29c0e184970926 0x24c03480c488e3)) (q (w 0x70c08e84730292 0x125e5a78a808927 0xe5c3b980931656 0x6ac252816d02de) (w 0x1ec405384710926 0x5cc221879708a2 0x124c0d549b18386 0x25455644938386)))) (q (q (q (w 0x28c0528a7304c6 0x5c437a867b0926 0x1ec40e189b1157e 0x1094221879708a2) (w 0x1fbc033842f0ef6 0x19e0b987e9094e 0x263c249c26906a5 0x271e0dd8dc11363)) (q (w 0x1e5c3f987e5023a 0x5cc25387ef0886 0x117c3f28db094e7 0x6ec657814b00da) (w 0x5cc25387ef0fd2 0x2a0603384430f2e 0xdce1d88373075d 0x2bd41d880511b5d))) (q (q (w 0x2a2c3934a93885e 0x3e41d886cf084e 0x1fcc3f2800100a2 0x2572595c0d10286) (w 0xdfc252863908e2 0x36bc1d983af084a 0x2314549877b1656 0x29cc54081430282)) (q (w 0x114422f87e500ce 0x32fc3f484430f2e 0x12a43fb84a70fde 0x5343cb406782e6) (w 0x125c06444718886 0x28c0d5816f087e 0x70c04b87b10276 0x19e03385130efe))))))) (q (q (q (q (q (q (w 0x15342718afb15e9 0x1ec217847101ca 0x1e5c033877b0372 0x1fbc65f87e90886) (w 0x5cc25487f7094e 0x1aa41468e8280cf 0x263c4998d951516 0x146c3cb87f30fca)) (q (w 0x1fa4060842707aa 0x5cc25387ef00ce 0x19c28d89f70886 0x1e5c0b984a70fde) (w 0xdec57440678886 0x2f545418b368183 0x31a2064c4510952 0x21e461e41738276))) (q (q (w 0x125e18f8cb088e3 0x1dfe2b985bf1b71 0x257601e83f306f9 0x27de3f481090f39) (w 0x29ce3f183050f59 0x9d618a82751961 0x26ac076802711a1 0x24f649e8148862b)) (q (w 0xd0e04783050685 0x2a0641d8081108d 0x382a48fc45b123d 0x9fc1784a8385d2) (w 0x27ba13fc1fd0afa 0x16d43a94a938376 0x2cae03f8c2295f7 0x32724c3c457130d)))) (q (q (q (w 0x2e060ff801506f2 0x308e0ff83790b01 0x309e3cf80d50f41 0x30b63ea80d50fad) (w 0x15ea634c75f0e29 0x2d0c3fb4c6d9c0e 0x1fdc04087ec9687 0x3544224c9d8fd6)) (q (w 0x6847334cb19072 0x16f42b98e0718da 0x102426389268343 0xd3c35386a50512) (w 0x25441f1867f1572 0x2ae619989110cda 0x32d627c850518ed 0x7146fa88e717dd))) (q (q (w 0x14c5b1850f068a 0x4fc40e86af01aa 0x17746658e7896c7 0x85c3744cbf8bca) (w 0x382c6f68c0f0b46 0x170c17f857303ee 0x32b41f189249997 0x131c33689110d0a)) (q (w 0x21c4204866d0d0e 0x4cc7374925950a 0xe8622083a0995b 0x118c3d8879b05e1) (w 0x76c0ef80e501e2 0xbf20f0c36903c2 0x1e6e0938d750b16 0xbc268ac14106a1))))) (q (q (q (q (w 0x26cc2354d5f83fa 0x34bc56882be9367 0x1594034855a857f 0x2d0c382810b0ad6) (w 0xbf408e81270f2e 0x14240e28b0f051a 0x1fcc492832d066a 0x146c32a8c9d0fca)) (q (w 0x1fbc33686a70812 0x39c43fc87ed18be 0x260c1b68df88ab7 0x28e43818df70d82) (w 0x3524338436d8bfa 0x149c1b684810592 0x174c43886810e72 0xdb65298385000a))) (q (q (w 0x37dc4c183db190d 0x19c62838c308903 0x3aaa5a1c5bf1b49 0xb440bb4c318ca2) (w 0x30162878c0482ef 0x15c244bc6ad112d 0x4646db45718d5a 0x22c62dd88b0990f)) (q (w 0x3ada64ec4571b15 0x114447a4d4988b2 0x1c1625a870491eb 0xd0a37ac4530de9) (w 0xf9419f43438b9a 0xf961f28e64867f 0x3a826b0c6391ac9 0x194c7694d65872a)))) (q (q (q (w 0x2c3e2e98b0e9b17 0x2c8a11ac5e50469 0x95456a4b238b66 0x24f609f893c84ab) (w 0x2a6a49bc323126d 0x9546834a9b81e6 0x36002800c84ab 0x2b5641685af10b1)) (q (w 0x341e3d680f10ff1 0xccc1b484631909 0xd2413b8198990b 0x21e41a44b3b9676) (w 0x119c55e841890f3 0x17842ee441988ca 0x13f429789609b4b 0x35b45ae8b1c92c3))) (q (q (w 0x111c1dc84e90cae 0x168c148897a963b 0x174c1d242918c46 0xe9604086a50f36) (w 0xe32370c6e11485 0x3bc07482fb0bb2 0x2c7460c870f0b16 0xe3609384470102)) (q (w 0x108a2ecc33516cd 0xedc3d6470f886a 0x3940788199039e 0x6c02f8902876f) (w 0x351c31b405f92b6 0x7dc48c479b9086 0x1c92421c5731822 0x1d3c64c85cf0a4e)))))) (q (q (q (q (q (w 0x19b46dd85d70c6e 0x161404085ad088e 0x1fd44744725800a 0x1416184f50d02) (w 0x29d23a7c4471a4e 0xd2404f82bd0882 0x341c27181c9010e 0x23a42328b9b01ca)) (q (w 0xefc1ea836b06fa 0x1d3c3958be30ce6 0x3c223845f1a4e 0x20b442f8005008e) (w 0x8642c2872501aa 0x2042d6800f1086 0x17a392c2c308be 0x188c2d285e70732))) (q (q (w 0x5bc2fc8c371ab6 0x4cc13e86a502e2 0x378427181c50f2e 0x34cc474846501ca) (w 0x149c3cd83bf0596 0x36ec64c8d270a36 0x1fe43f487e50cda 0x86442187250fe6)) (q (w 0x111c06a845f08fe 0x642c280810b5a 0x24d202fc047001e 0x2c3c15f85a5050a) (w 0x1a946f185f90ba6 0x1e6c164866d0b0a 0x173c6dd851b0a4e 0x16b4223866d1932)))) (q (q (q (w 0x1c9600285850102 0x1fd641685b50fc5 0x17c04080d50e4a 0xafc6b783528e4b) (w 0xbdc28d85d30592 0x86c43886a51bc6 0x1c94101806100ba 0x111c2e7866d0b0a)) (q (w 0x20406a805f0fea 0x1f4c3ee8d3280bf 0x269c0698c1880c3 0x354a392c7271a8a) (w 0x2466232890389c6 0x24d64c18c6f0bc5 0x3ac0ea80f70ebe 0x34ca53ac66d01e6))) (q (q (w 0x13a460c879b01a6 0x111c47484670746 0x1a9a1d1c0811b76 0x34aa5aec3bf0a4e) (w 0x2f8c07a4b67888e 0x1e6c36a88e90c66 0x173c6dd8b5d12fa 0x2d9c4138b1d0cda)) (q (w 0x1c0048585088e 0x19b41d240078002 0x1c0928c19070e 0xd641d140078012) (w 0x111c2e7866d11d2 0x2042d68d028013 0xe4307824e824b 0x7dc4218ccb0afa))))) (q (q (q (q (w 0x1dca1acc5731822 0x8c017851b1232 0x1b5434080f510e2 0x175c0048b5d14ea) (w 0x111c2e7800505fe 0x25321d1c66d1b76 0x146c241846509c6 0x3d44388023005e)) (q (w 0x39453a86d50d02 0xd642eb800916ba 0x16142d6845f0746 0x111c2e78081000a) (w 0xe8e396866d1b76 0x1e5c36280231085 0x1e9c5ae8ab90d02 0x2042d6845f0746))) (q (q (w 0x111c2e780050b0a 0x1ca21d1c66d1b76 0x18401184651206 0x1a0428d852701ea) (w 0x2d744388a750daa 0xe8c3ca87dd0012 0x2042da80050b0a 0x19b46dd84470b9e)) (q (w 0x186092800700be 0x1c940118d530ea5 0x39cc3cd84e30a36 0x19b42e78dbb0832) (w 0x1844138b1d0f3a 0x111c0038125000a 0xd62003c05f0b0a 0x23345ae405f85fe)))) (q (q (q (w 0x25740b78dd880c3 0xb5c14283b70326 0x24ec60682130652 0x138c07282c30392) (w 0x3cc35c86f308ca 0x1841b588e901d6 0x217c69585b50e9e 0x20b42c284471a4e)) (q (w 0x1f2c3fa805f0ff2 0x206c22f80810b5a 0x1eb2092c0d5000e 0x2042d681251a06) (w 0x1da2003c0d5000e 0xbfc2d481cf02fa 0x378459080230f4a 0x243a786c501ca))) (q (q (w 0x1845c88d2b0d02 0x214c3368dbb1016 0x35456a84470b9e 0x2604085af000e) (w 0x20943fd88270719 0x1c06a8ad50012 0x349416d40618102 0x111c2e782c309ea)) (q (w 0x5f47578360824b 0x27dc17f81f710aa 0x1e746a981251642 0x138c28d81c500c2) (w 0x2c7420c86e1077e 0x209c3dc87fb104a 0x19b46dd85cf0012 0x16b40038b9115aa)))))))) (q (q (q (q (q (q (q (w 0x1e04080d5088e 0xcdc6c7826f12a5 0x19bc26386868013 0x52c0918de080c3) (w 0xefc3868125829a 0x34ea0bec525166a 0x2b8c5ec43598856 0x49403a806d14ba)) (q (w 0x13b40dd8727077e 0x368a1c6c4eb09ca 0x1d403686c51bc2 0x283c41143a3824a) (w 0x20f41dbc849074b 0xdec08c8d431cce 0xe64458441983fe 0x193c2b98e9d0036))) (q (q (w 0x13d627e8be08907 0x15922ebc6af1781 0x40c5ed46d5886a 0xa4621b82908dc3) (w 0x15cc32981ff03ee 0x10de2dd85dd1512 0x3092379c5c717f5 0x162c44f47258602)) (q (w 0x18bc6f187308e9f 0x29123dcc2cb0592 0x20ca466c5331b32 0x1d0a474c0d500a6) (w 0x1c344ec4903899a 0x159c29782069233 0x1ab4259850f1956 0x35441988e910ae)))) (q (q (q (w 0x62c2b8494d907e 0x25544a688970ae3 0x23a442b84b30d5a 0x253641f80d51066) (w 0x1ab44a685710ad9 0x23a442b84b30a1e 0x225c41f80d51066 0x354474883310ae)) (q (w 0x3384103456d907e 0x15b44af850f0876 0x14cc357850f0ad2 0xf322b6c56d038a) (w 0x1ee417e43cd8806 0x290a2b8c00505f2 0x1f52200c40107fe 0x20023dcc7e300a6))) (q (q (w 0x127442348018382 0x1d8441d8d690102 0x5b40b081070216 0xde40224897835a) (w 0x7c6131809903e2 0x15341a884e318e5 0x29c3c78d09037a 0x98c04c81f102ca)) (q (w 0x12bc54040998f96 0x6c404c8851096a 0x218c0b0816f1002 0x5b4701815f060a) (w 0x17a43114099835a 0x105404c85ad1ab6 0x6c40f881650842 0x98c0b68e031002))))) (q (q (q (q (w 0x2660d6816f0f96 0xd241f781f90089 0x96405781650136 0xbfc40081b10132) (w 0x6b40b68e0302be 0x1acc72e8c648133 0x20ec00388468137 0x26a0f8c4b5095e)) (q (w 0x1f2c13185ef1ab6 0xfa463983508137 0x2b400d809d0136 0x1f2c05582631002) (w 0x7c442881bd02de 0x57c0b0830510c6 0x1d84051878f1c06 0x6c40d6816d0132))) (q (q (w 0x356c12f82488133 0x91204dc7cb0b5a 0x56416e81bd03c6 0x394701809b112e) (w 0x6c4051878f00ba 0x41c3b082c302de 0x4243fc81ad02da 0x9cc126409b8132)) (q (w 0x211c0b585ad0496 0x218c53981670962 0x88409f885f0136 0x174085883b1c06) (w 0x41c3b080ab04c6 0x1f2c0d8816d0132 0x22a204dc1ad02de 0x1c4318a730972)))) (q (q (q (w 0x26c428853b108e 0x42c3b0883b1ad2 0x8847018099020e 0x2660d6816d027e) (w 0x39fa04dc3030cc9 0x14340b2409d8a5e 0x56670787e28157 0x211c0ac81270f59)) (q (w 0x26ec537885882b3 0x211c41d8447105a 0x12cc700415982b2 0x32220acc7e302b2) (w 0x1f8c0ac8651095a 0x91628480c882b3 0x1f8c126c5cd17f5 0xc045ad87f884e7))) (q (q (w 0x564139884714e6 0xc0c53841598fc6 0x1212139c4b913e2 0x14d40b283d506b6) (w 0x390409486c50a5e 0x9cc54d881b0a36 0x9ce28d8873088e 0x9cc41d83751879)) (q (w 0x9ce297853502ca 0x146c1398c5b0f59 0xd261818ebe84e7 0x9cc0e7850917bd) (w 0x1056722885886b7 0xd6c3d68421941e 0x5621adc1591076 0x1aec5a344218842)))))) (q (q (q (q (q (w 0x16f426e8a61119e 0x216226ec64f0ae6 0x3940b084dd1a9a 0x1fe422f847f0442) (w 0x149c1ec44dd823a 0x10542238bb10172 0x34ac42f812909ba 0x22640e48159088e)) (q (w 0x1eb41a487f904e6 0x25aa05cc35b0842 0x241c50c80a30436 0x6dc1bf878f168e) (w 0x49c0a5889f036a 0x21642de85730c9e 0x20ec507807f088e 0x2e425c84b30f5a))) (q (q (w 0x2e613981590442 0x211a0acc52f09e9 0x2e641680b90de6 0x9ce29385291a65) (w 0x319a1a4c1710e65 0x7fc3fc435b83e2 0x4d44848846882b 0x1e3c0e3815f023a)) (q (w 0x105417983290e0e 0x105608682d50fc6 0x22452b88090f1d 0x2aea20ac7e3082a) (w 0x1b1a210c0c31142 0x1d840b7845b025e 0x29c051826302ca 0x25408487cb014a)))) (q (q (q (w 0x204451445b812e 0x1404268883b119e 0x10e40b281710326 0x108404b845b0196) (w 0x349c15f44218212 0x59429b88471a6e 0xaa442f8439105a 0x1aa44bf851b15ce)) (q (w 0x9f428d834f10ee 0x1f2c0c2818d012e 0x29461c8329038e 0x31ac3e583290dd2) (w 0x1120c2c1c70212 0xf9c0cc818505ce 0x7d213ec1c707d2 0x71c0b283e78822))) (q (q (w 0x63c13a88c889bb 0xc2413e84dd02e2 0x1f8c32a87cb02be 0x9f60e380c50186) (w 0x6540d584d10a31 0x6540b88164832b 0x274c19483e7087e 0x394084810b0ff2)) (q (w 0x71c06280c30a7a 0x7ec58240c384fa 0x5bc0b8826302ca 0x22840c781990ec2) (w 0x262062c7cb0dd2 0x160a04cc1a3034a 0xfd41f780cd0482 0x57c32a830907d2))))) (q (q (q (q (w 0x342a0c8c1c70322 0x226449d8267009e 0x2ab441d80eb069e 0x254c0f1819102ca) (w 0x2640c7832913a6 0x1fe418482c30442 0x71c40d815f018a 0x195405180a7014a)) (q (w 0x1ba411187f88133 0x1f8c0b6818f0652 0x264044808f0ec2 0x28c05281c70f96) (w 0x191c31e8e8c8133 0x2e40038862814b 0x21642c588b4818b 0x2042d683ed1266))) (q (q (w 0x31442888630a46 0x43407e87608323 0x21642d9882c821b 0x34444ac85b6832b) (w 0x1d646a68e1912ae 0x111c72081d50eda 0x314428881b0a46 0x68e3fc81910caa)) (q (w 0x36473381071675 0x119c23484e306d2 0x7046a688590ae6 0x1fe40d183e10f5a) (w 0x21443f18191088e 0x5bc61d41a3818a 0x10c1be81c10dd2 0x18341318bb51512)))) (q (q (q (w 0x15cc51a86051746 0xc0c22f87cb177a 0x31442883e10f5a 0x16b40ca81a58322) (w 0x2d1a0cac7e30346 0x35343f141a392b6 0x148c42841d58ff2 0x38a42d241fb818a)) (q (w 0x31442888b506fe 0x80c0fd81910b82 0x1fe40ea893b10b2 0x6442e081a503ab) (w 0x282441641a590b2 0x1f8c0d2820b032a 0x65606288510a46 0x6540d2c9850685))) (q (q (w 0x152a0fdc1910f5a 0x7ec06288511a12 0x7ee06288510a46 0x8643b082291ac5) (w 0x6441108a731202 0x6f43c787ad032a 0x1bfc0fd80c510a2 0x214441684470a46)) (q (w 0x6f43c78343018a 0x21440c881950f5a 0x7ee5ad81fb018a 0x27c41f08dcd0f59) (w 0x21440c881fb032a 0x4243d64229818a 0x6440fd89f107c2 0x37a2062c0c510a2))))))) (q (q (q (q (q (q (w 0x3144da830103ee 0x7ec4f883010452 0x28fa062c191032a 0x6466358a630c96) (w 0xe420cac16302d2 0x6f42a5854d118a 0x206c42f878f1a12 0x1d820fdc7f5105a)) (q (w 0x117c0fd80831926 0x1d820fdcdcd00d2 0x1292114c0890106 0x115c3298537120e) (w 0x4dc09887608483 0x8a42848eb284fb 0xc0c43181f102c2 0x11c21c8c1110392))) (q (q (w 0x11dc0cc864b1abe 0xab41a783290a12 0xbfc3f183910f1e 0xc0c43181f10222) (w 0x7c425043918392 0xe44635830310c6 0x114c27c8bf283e3 0x7c60f888508723)) (q (w 0x7241ad819102c5 0x2e443184b50222 0x380a0c8c1f110a2 0x44417f81690fce) (w 0x656088819483e3 0x11e21adc37b18d5 0x31ac088835b152e 0x11f40c6804486b7)))) (q (q (q (w 0x31ac1ad82e706f6 0x1160ca811102a2 0x231420184c719fd 0x6f42a583b10a9a) (w 0x324c114878f1a12 0x20b4022816100d2 0x44422f881b10be 0xc0c43187f50322)) (q (w 0x1160e081f1032a 0x2663fa80990185 0x1e4414b840f15f1 0x125c13181650ec2) (w 0x6c418f817102da 0x24c04a845b0356 0x8f43c78099012e 0x5740a981110f96))) (q (q (w 0xbfc3f1819102b6 0x30e02284b710c6 0x594101841715f1 0x64c3b085011266) (w 0x54628d81a718b2 0x5bc3b0891d04c5 0x6140a888c902da 0x25c049809508b6)) (q (w 0x1f2c11e878f0132 0x5740a9853d0222 0x64425587f502b6 0x12dc43182ff0fc6) (w 0x57a061c0c3008a 0x704635815183f6 0x12ac4238111082a 0x12dc43181910186))))) (q (q (q (q (w 0x358c0a84153808a 0x12dc43181910222 0x30c02284ab108e 0x47448440c38382) (w 0x12ac42381910186 0x32b2022c153008a 0x37346bf40c3838e 0x11441d80c5108e)) (q (w 0x34ca0a8c1c105fe 0x5420a9c4490896 0x54c23341518212 0x10141d8415388d6) (w 0x12bc2998d8a82b7 0x8f449f885110b2 0x6363e5807d055a 0x82c42c839b15f1))) (q (q (w 0x31442389330406 0x7d40c284208323 0x4dc0c8851b0146 0x20b40c6878f0452) (w 0x5443f187f5001e 0x11441d80c5108e 0x179c6114185802e 0x127c019864702ca)) (q (w 0x21643298b4b072a 0x1f2c24e837f15ae 0x1fd43f180c5108e 0x636022883b02a2) (w 0x17e40c8c5bb1479 0x216406288470ca6 0x24cc35482030416 0x5443f1818d0a36)))) (q (q (q (w 0x2620c6c0451076 0x2a443b082290126 0x12bc428823d0f1e 0x4340628847031a) (w 0x20ec0a887e3030a 0x3144238135008a 0xeea04cc0451076 0x26443184b10606)) (q (w 0x11441d80c5108e 0x20ec0628847026a 0x2eb2022c1c1008a 0x34ba04cc005062a) (w 0x2c0410986f90eda 0xce418983111606 0xcb458082be821b 0x434134866d150a))) (q (q (w 0x271c091809904d2 0x2a541a98ad1000a 0x2bf2086c1bb131e 0x13c439741518a2a) (w 0x1b7c62e418589d2 0x18d4224844b077e 0x6561cf8a30831b 0x1faa0d3c1bb144d)) (q (w 0x2bb20f8c4ed00ce 0x26ec3f741fb8702 0x283c3f888710a46 0x4fc110830713e2) (w 0xb9417c42298fd2 0xc7e1bb847c85cb 0x1f3444782290f2d 0x146c0e2856a8453)))))) (q (q (q (q (q (w 0x1ac44f884b310e2 0x111c3a782fc86b7 0x386c17e4377824e 0xddc3f8812706fe) (w 0x111c24487f300c6 0x1e5c093835b0fd6 0xaec63e4063911e 0x18e031822886b7)) (q (w 0x1fb2114c4fd0035 0x1c0a031c0630de6 0x14dc03843778e7e 0xaf40e189ae80e3) (w 0x1534212842f0ef6 0x27c403387eb09da 0x18c3f780710fd2 0xcc27689c8873f))) (q (q (w 0x27c403384730fd6 0x18c3f780710ca2 0x66c1914071873e 0x35743238199032e) (w 0x25d42c1857d12ba 0x1c433f8abf0a32 0x19b4488832903f2 0x1fac27686510b9a)) (q (w 0x18c3f7806713e2 0x179c1bc8582832f 0x65e2e681f9032e 0x18c3f781f113e1) (w 0x7c63288c888337 0xf541df8de108cd 0xd941cb80470036 0x2e3424e8525088a)))) (q (q (q (w 0x15245458b4b093e 0x1ec403387eb08e6 0x66c32887e50fe6 0x1e5c0dd8071032e) (w 0x18c3f781f1060a 0xc143cb81bb1392 0x18c3f7819b03e2 0x65e4c089f080e3)) (q (w 0x127c222819b08c9 0x110c3f581970ca2 0xdc01f88dc83e3 0x7c41b4857f047e) (w 0x1c4328849f0c8e 0xde3cb85c7032e 0x15ec59d83f50a31 0xfe32384570afe))) (q (q (w 0x7c61e083cb0a31 0xde3cb8135006d 0xfc0e189cb0ef5 0x119c23280e506d2) (w 0x199c76a849f088a 0xdc0dd80670fd6 0x1c40cb87e90b8e 0x1fbc33f86510336)) (q (w 0x1fba01bc9f100c6 0x1fb401fc063017a 0x1c201bc03700e3 0x27c201bc0370962) (w 0x2ef42fc8071950a 0x152a05ec0630fde 0xcd451c4197884e 0x147c0388911065a))))) (q (q (q (q (w 0x1f942a6842b0a92 0xdc3cb81bb0fd2 0x2f43f880630fde 0x27c401f87ed0336) (w 0xefc2f18d6c806f 0x317c3f6403f8ebe 0x1c658188d480c7 0x1c205ec4410ac9)) (q (w 0x30cc5aa8265124e 0x2a642ef8e7906d2 0x1f943f9894306b2 0x1fa43f582210b0a) (w 0x66e4ae828280e3 0x1fa211fc1070d91 0x9960de854b085e 0x1662141c53f0755))) (q (q (w 0xe7e1a982870512 0x15421ddc40b007d 0x300423543e186d6 0x112c1d9804d00ee) (w 0x1564215836b0902 0x2a2c3f285b5137e 0x1a0c13887f31602 0x19b43f584ed0d0e)) (q (w 0xf9e3f480370fee 0x26fc1f0c42b07c1 0x16d44a7892f0a3e 0x1a0c13887e50fe6) (w 0xdc3fb866d0d0e 0x1f343f487eb09da 0x39c462f81d487eb 0xdc3fb87eb0fda)))) (q (q (q (w 0xbec59f859683ab 0xbee31a84450c62 0xf9e3e683f507cd 0x17e43f886530321) (w 0xbdc35282030416 0xbda0c8c6350c5a 0x177c07a820b0596 0x1bf41b4836f0d9a)) (q (w 0x6442ac846708ca 0x2a2c3f987e50fd6 0x5f207ac7e9129e 0x328c1f08191952a) (w 0x16d43f287f30376 0xdc3fb8a8b0fd2 0xce4105831087c3 0xd4403882a90fe2))) (q (q (w 0x1fa42da894306a6 0x1fcc01b87f70ff2 0x1fc4441869c80e3 0x15043538dc30cd6) (w 0x3d42f284e300e2 0x1fe40ea87eb07c2 0x1c63f783e70f9a 0x3d631a844b18b9)) (q (w 0x1c43f7806700c5 0x1fdc0338e7080c7 0x18c3fc41d5806e 0x346a031c07103aa) (w 0x379c359877b057a 0x19fc3f487ef00c6 0x17e401b89830bc2 0x2b746994071950a))))))))) (q (q (q (q (q (q (q (q (w 0xb2c69941d581a2 0x75417e82f90422 0x177c2bd85af0ade 0x119425183690b92) (w 0x1fac03187f308ce 0x7563fc80370fee 0xebc215802506b9 0x29b43f843e18756)) (q (w 0xf9e101837f0b22 0x3a7c2d783d5124d 0xdc3fb87e50fe6 0xf9c1f043f58fd2) (w 0x13c699815307ea 0xbdc17c86a5051a 0x75431a862d0896 0x1fa44a787eb0fe6))) (q (q (w 0x1fe43f780671516 0xb044c3407180e2 0x280c6d941d585ee 0xf8632985730efe) (w 0x6cc34e817b0361 0x33bc28d866b023a 0xa7c15086a90d4a 0x3b2a0bdc25d0bf2)) (q (w 0x63441b42a18872 0x19d458182c90622 0x14945998703071a 0x99414e82ab06a2) (w 0x257c150877b037a 0xa14159817b0c46 0x11fc3f487e50fe6 0x1fe41f087f109d6)))) (q (q (q (w 0x19c3f587ef09da 0x1ec4031807109c6 0x2c1c70e869c82f7 0x18c3d8817b0bda) (w 0x1c427687f909c6 0x5ee3f780670fd6 0x5ea132c4ed0945 0x1c43f582650b92)) (q (w 0x18e03387ef00c6 0x1fb47388c5f0ff1 0xdc3fb87ef00c6 0x32c04b84c480c7) (w 0x70415e808f019a 0x2e6413140718542 0x5ee0e48062819b 0x39c435784af1429))) (q (q (w 0x99603180370fee 0x60c3b9808d02c1 0x4d403887c502da 0x153c27e8abf17ba) (w 0xd22038c0630a1a 0x30dc22b81351a32 0x1c403185330aca 0x15947298c3680e3)) (q (w 0x237c28488710a36 0x1c43f680070fd6 0x1fe401b87f700c6 0x1fb2038c17b04ca) (w 0x12d425787eb000e 0x5ee03180370fee 0x292c1bf8ad70fe1 0x16d403187b10a76))))) (q (q (q (q (w 0x1fdc3f580070fda 0x1f343f48063006e 0x16d41b6855a8307 0x19b46f186a50fd2) (w 0x19c3f68e710ff2 0x1f34184818304cb 0xdc3fb817b00e2 0xdc13287f680e3)) (q (w 0x2c3c142897a82f7 0xcb42dd85730307 0x21c449285f90812 0x9963368a851bc6) (w 0x1fc432987e50fe6 0x5ec3f580070fda 0x18c01b87f70f9a 0xa8644188d2853b))) (q (q (w 0xa743fc86af0a1e 0x7b214ec0630fe2 0x18d416486bf0dd6 0x24fc17b8267054a) (w 0x1fc14e820b1646 0x1f340bd87eb0fe6 0xdc3fb80710f2e 0x2b5c59482fc82f7)) (q (w 0x1fa20f6c20b0b62 0x1e2c717417b82f6 0x378c2fe85fb1306 0x18843368a850bc2) (w 0x1f943f985c91ba6 0xa763f587f102f6 0xaf41a981b70ef5 0x5ec03887970546)))) (q (q (q (w 0x2c4c506837687c3 0x19b46f181b70d6a 0x14ac1dc803e86ef 0xcb41a743e78e96) (w 0xf9c385840b055e 0x378c2fe85fb06ee 0x1fe43368a8510e2 0x1fcc3f4829d0d5e)) (q (w 0x884031853d0fca 0xf8423f87f102f6 0x19c03887970fd6 0xabe4a08d74853b) (w 0x39c409387f9150a 0xdde01b87f70fda 0x18b41a8814108d1 0x333467786a50652))) (q (q (w 0x1fe4357850f164a 0xa743f585f9150a 0x18c3f8837700ce 0xa760bd80710f2e) (w 0x19c1f08cbb0469 0xa742e180631ce2 0xde01b87f702f6 0x18d409184cd07b1)) (q (w 0xd4c17b82fd0282 0x2a5458782bf051a 0x13a449340638812 0x8d61298ac109e2) (w 0x102411a80630fd1 0x1fac5428de310e2 0x19b468187ed00ce 0x1f943f980370ff2)))))) (q (q (q (q (q (w 0x170c2c280710f2e 0x37ea01bc17b053a 0x23476240638246 0x292c09a8d8b0612) (w 0x1c648c814c80cf 0x14ac4438de10e95 0xd74234417b95c2 0x94e33d8326846b)) (q (w 0xa7627d850b162d 0xafe105898b0d49 0x2e8a193c11f16c1 0xbca1bbc5730b76) (w 0xc221ecca6517a2 0xf860b08163011e 0x26fa1f3c5011439 0xfd643886a50812))) (q (q (w 0xfe621f85eb07f1 0x28aa18fc505063d 0xb2c6f54415826e 0x148c2e78e72882f) (w 0x211c062883a8843 0xd262978348887f 0x17f410789db051d 0x107c0d4420f8516)) (q (w 0x38bc23341ad835a 0x2c5c0038bee8517 0x20fc0038832851f 0x363c13782de883f) (w 0x1143d64443866e 0x11c6474883e88b7 0x367a239cc8d1079 0x4fc183449789de)))) (q (q (q (w 0x128e4ae81988943 0x13161cd89071455 0x1dfc6b08cbf1111 0x137665f840c899b) (w 0x157427ac9970c4d 0x16f42b98baa89f3 0x1fc0dd89e88a0b 0x250c66d83508a9f)) (q (w 0x38ca2aec6c10ab7 0x247c00f456b81ca 0x162e64289e28adf 0x21422dbc3790029) (w 0x35441e40b98172 0x19ec2698bce8b87 0x177e287869e89a7 0x102a2f7c13b1455))) (q (q (w 0x47455b4631866a 0x13f400a46659216 0x145c5f746758a1a 0x207441046bb8a06) (w 0x390c5ea46c7905a 0x180c1ca85a48d93 0x365c43f8c808d9b 0x98c374857b0afa)) (q (w 0x193c5d186050c1a 0x7140d746fd8ae6 0x35464880c4835f 0x63e10e818e8dff) (w 0x15f210ec6ab09b9 0x85c6ea470b9c2e 0x304401c87768e67 0x15cc32788f11086))))) (q (q (q (q (w 0x414178474f8b7a 0x20c1b2476d859e 0x15f23b9c161047e 0x12a423a477b8c1a) (w 0x7dc1ec477f88a2 0x2ef40fb877a8f23 0x268c2e287978ae6 0x1e7c61284b30f46)) (q (w 0x227428287a08f63 0x309425987a30b8a 0x1ec440e87ad0f3e 0x1e7c2e2889d0f42) (w 0x1b842898c568f63 0x1b246c5876f0a6e 0x24ec10185ef0d9a 0x14143d08cfb08a2))) (q (q (w 0xdc3cf87930b8a 0x207467c45ef8602 0x19542f78a731b42 0xc14180879f0442) (w 0x1e4e2598e448bdf 0xc143cf85ef0f46 0x1f1667d8a4d0bdf 0x1f143588c5f1061)) (q (w 0x193c2f787b1144a 0x1f162f78a350b8a 0x17143278a250f61 0x38ac67d47b18bde) (w 0x20ec5ba8aaf1062 0x193c3e287b10f3e 0xc044dd45ef8bde 0x1f1670f87a08f63)))) (q (q (q (w 0xdfc6b9851b1169 0x2f8a3e6c5a71baa 0xd7e2dc875706be 0x387c3d3816b0cda) (w 0xdc11085850caa 0x1f142f784470f62 0x19541af816a8eaf 0x111c42582210b0a)) (q (w 0x17c01b416b8cda 0x1d5c3d1883d02d6 0x1cb42f7845f0b8a 0x309c70f883c82d7) (w 0x117c0b580b901aa 0x162c449416b8bde 0x5aa1afc4ed0666 0x6943c2458b98be))) (q (q (w 0x17c27680371bce 0x171432a858b11d6 0x5ac39685ef08be 0x13c006405f955e) (w 0x226449d82dd001b 0x162e0f181a58586 0x17c21f83051545 0x1eb202fc5ef08be)) (q (w 0x17bc22f8c270a0a 0x17e02f87a102d6 0x5ae2f7845f0e9d 0x85c366895f18ad) (w 0x1aac4ef8ab50bd6 0x141602f872d0b8a 0x138c2f784ed0f5a 0x1e8c126805e8bd7))))))) (q (q (q (q (q (q (w 0x245c01b424d8bd6 0xbda126c24d02d6 0x3616182f9001a 0x24ec08e82031681) (w 0x261436645eb9132 0x171402f816b006e 0x5ac68b850482d7 0x17c768824d0f5a)) (q (w 0x13d42a984f280bf 0x28d42de85730c9e 0x170c418416b988a 0x14bc1908b7a849b) (w 0x35ac02e81ab0352 0x5c3e682cd1b2e 0x5ac3028c9f04c6 0x1e841838377038a))) (q (q (w 0x16f43588bfb1376 0x17c396864f0ae6 0x5e3d187930f3e 0x1417c841705f9) (w 0x12e46cc8e3c8353 0x1b9c1e882da882f 0x141618d2b037e 0xfec69744f3888e)) (q (w 0x1bec3a681a31606 0x42437286e3195a 0x15cc4258585037e 0xdc1818787036a) (w 0xab415482a509e6 0x1f64327834f06a2 0x195445785c100be 0x12dc41884b1107a)))) (q (q (q (w 0x88c01b44f3802e 0x5c32784f31452 0x13ce2e0805f0fb2 0x1a942c285f90305) (w 0x20f43478ddb0c92 0xcb401b8c310212 0x13cc1948333066a 0x5c327866d0b82)) (q (w 0x30a441e418380be 0x368450384b10606 0x60c05c864f0b82 0xccc1114183802e) (w 0x5c528818289e7 0x15f40e78b3a89eb 0x178427185730b7a 0xccc33689510d0e))) (q (q (w 0x39405c8303006e 0xc0c01b833313a6 0x60c67880b909ea 0x2ea00bc05f002e) (w 0x393205dc3950a72 0x10e450d4183802a 0x14162298eb089eb 0x399a297c1c70ec5)) (q (w 0x1a3c01b42338466 0x17be40a80168b87 0x28d418385731b01 0x17c2de85ef0f5a) (w 0x19dc33c89e08d1f 0x5c5de872d0d1e 0x17c51a83071906 0x15cc2de85ef0f5a))))) (q (q (q (q (w 0x2ed41738cc68d1f 0xc1c34785f112c6 0x17bc3d6805f146a 0x1eb435585bd0ae6) (w 0x180c5de468f8bde 0x114451b46e3802e 0x368441d46e59c0e 0x1a3c2f784b10dca)) (q (w 0x8f43c146e58dc6 0x17e4688882e8e9b 0x6823abc017177a 0x6c3ab84b71452) (w 0x193c37281a3001e 0x15cc371868f00be 0x396c59741a18b7a 0x2fd42f88bb507de))) (q (q (w 0x1a3c2f7805f087e 0x1b960d0845f0dc6 0xde413e8b651695 0x17bc3968da109aa) (w 0x12c400b8bbd0bf2 0x60c0b2427d8d1e 0x117c3728c3104fa 0x1b8c2b985bd0342)) (q (w 0x60e34785ef00be 0x17bc6d08d11108d 0x68600b8bbd0bf2 0x10fc1be85e51769) (w 0x68c00781a1096e 0x1a3c2f7805f0c9e 0x15cc0c183c50796 0x36c1be41a18b7a)))) (q (q (q (w 0x15f45da804315e2 0x115c62284c50c1a 0x16f45de81a10962 0x1a3c0c183c50ae6) (w 0x1cb400b805f0c9e 0x17e00a8a2c802f 0x31142d1860d1841 0xd9c1b181790b82)) (q (w 0x243a0bcc64f0ee2 0x46675981790232 0x46439280a51551 0x1c9432781191d1e) (w 0xba43bd40a59d66 0x193c333896708ee 0x381c24141198ae6 0x11b446041798c06))) (q (q (w 0xba473341838c96 0x114c0bc41a188fa 0x2942de88f70232 0x293470381a084fb) (w 0x29413e839908a6 0x16f408c85a28343 0x9f403281a10ae6 0xdc722864f014a)) (q (w 0x98c17184d280cb 0x18346108a8918da 0xddc2b985c10c0a 0x11545a48bce814b) (w 0x25ec3b8825d059e 0x106468986031a82 0x170400b864f0fb2 0x180c05241198ae6)))))) (q (q (q (q (q (w 0x31143338119177a 0x3914392864f0b82 0x19428a85010a26 0x1b2c0504065806e) (w 0x7fc2db8e668143 0x140be86a8814b 0x2adc08f81199516 0x5b4547417d8376)) (q (w 0x76c0ff8d8a8343 0x31145de860d1512 0x1e43c3427d8a36 0x257401c811d033a) (w 0x399c01986150c2e 0x362c0ff80a50afa 0x1f0428d80dd0ae6 0x5c722827d0fb2))) (q (q (w 0x3114392864f0b82 0x368443880b88067 0xce0198be90066 0x183454482e90df9) (w 0x2c46228667177a 0xdc01985c10c9e 0x2a0c37e419d80ca 0x20c44b8837f11ee)) (q (w 0xcc058819d107a 0x391462286670ae6 0x5c32780650b82 0x14341144033806e) (w 0x98c6cb81c50326 0x2c43018605193e 0x2a0c18083770c9e 0x5c09f84bd1376)))) (q (q (q (w 0xdc2b985bd0066 0x193c27c816a80cb 0x2c635885bd0ae6 0xb9c2be8c8b1ccd) (w 0x2c464f8065001e 0xdc32789bb0602 0x4fc25e85bd0ae6 0x8ca032c033002e)) (q (w 0x344a058c5bd0ae6 0x6cc21b85e702e2 0x125424882970532 0x23dc2d1897b1272) (w 0x16f42b9813f0c9e 0xcc25680370e9e 0x87405c848d002e 0x19601b80650e9e))) (q (q (w 0x34020b5cc9b05f9 0x250c54a8af715be 0x2c3a0cec0051626 0x103c4bf41b3840a) (w 0x35044bd81a30122 0x6d42b9841911ee 0x1e1c54285f91cd6 0x193c3ec807f00f2)) (q (w 0x49c4118037027e 0x170400b84a9107a 0x68e01980650966 0x7dc6d983171839) (w 0x15cc1bb87911822 0xdc32781a30602 0x19425985c10f82 0x32a420641a38066))))) (q (q (q (q (w 0x2a8c35583010bca 0x19401b81a30172 0x19744f240658066 0x28d432f899c8347) (w 0x8760328033002e 0x5c10e86591339 0x2e9a10ec0650066 0xc9412941a38346)) (q (w 0x1ba41318453059a 0x2ef464f860502f2 0x12a43df857306ee 0x19401980370c9e) (w 0x70c4ff41798b82 0x30ec43f81b501ca 0x6c24186e9064a 0x98c16689b901ba))) (q (q (w 0x2ef4302803706ee 0xcc00b813f097a 0x15cc32780650a7a 0x8a43218a548453) (w 0x8740bc82cd0dd2 0x181401b837704c6 0x176a114c065177a 0x123c24a8363064a)) (q (w 0x26e40528229168e 0x17043278263059a 0x37401b83770ae6 0x4fc10e8179097a) (w 0x181429e8033002e 0x399a052c065177a 0x4c0ed849906fa 0x8740bc85c1014a)))) (q (q (q (w 0x5e631a82f6814b 0xdc478879700c9 0x29410ec5c50c9e 0x114c22b84bc814b) (w 0x17e00d805e8453 0x205403242338ade 0xf541198bce84a7 0x5f416683211372)) (q (w 0x2ef441d85f9053e 0x211c25480dd0ae6 0xdc32787e310be 0x5c10e80a50066) (w 0x1372052c25300ca 0xdc05286ab0346 0x5c558821d0066 0x18146e5403380ca))) (q (q (w 0x2ef473e83771b02 0x170455186ab0ae6 0x29603280370cfe 0x19405288151059) (w 0x12a441040338066 0x2de2052c81f00cb 0x4fc25e8bf50cee 0x38dc34d417d802e)) (q (w 0x5c0198e4f105e 0x168c10b83068347 0x68c33c82630c12 0x280451a87bf02fa) (w 0x12f42de85730d5a 0x4fc01982d51c9e 0x23fa0bec64f002e 0x2ed434f83690652)))))))) (q (q (q (q (q (w 0x20bc078817d0be2 0x12f435680331c9e 0x2ed20bec017027e 0x68e2de85731a72) (w 0xcc7278e17105d 0xc740d6421d802e 0x117409e8bcf05a6 0x399c1be8011001e)) (q (w 0x68c34680df043a 0x13ec2858555053a 0x393c32784bd02fa 0x5c09f803305aa) (w 0x222c41e40118ae6 0x5c72780110966 0x1aac26684dc8023 0x4673d80110952))) (q (q (w 0x26aa06fc5ff0d51 0x446d0413d8e1a 0x5f66d3893a8023 0x31b20d1c2d10add) (w 0x2f4c3b0860d01b6 0x15cc5a18bbd01ba 0xc1c62280110f96 0x1704333803305aa)) (q (w 0x5c09f864f0952 0x12a405d86c881b7 0x128400b40bb88a2 0x4620d6c03305aa) (w 0x15cc32781a307aa 0x5c0dd8bbd0bf2 0x2d441314119819e 0x34a43b087330232)))) (q (q (q (w 0x1f2c3278d65035a 0x4441d885f105a 0x46652685bd0ae6 0x11641b28bd30359) (w 0x293400887cb0232 0x68e0d68a4c8233 0x4640d181f90ef5 0x15cc2de8bbd188a)) (q (w 0x33cc2cf84a48233 0x59430782290a6e 0x399c058857d06fa 0x4743f189c503c6) (w 0x193c301886d0a9e 0x20ec416853d027e 0x15cc08c80330022 0x5c0dd8bbd0b7a))) (q (q (w 0xd82058c81501b6 0x1dfc370830717a6 0x20c425480bb113a 0xccc48884e3134a) (w 0x5c16a813f0f82 0x16f401980110172 0x211a058c0b11d86 0x20bc0198011134a)) (q (w 0x350205dc0b1002e 0x21343b380db891a 0x12cc37085730b7a 0x211c32780bb0a12) (w 0x211a05dc0110162 0x2ec41e8011102a 0x226401940118162 0x460088017024e))))) (q (q (q (q (w 0x1b8200bc301006d 0x4e424f40338a12 0x10d463b40b188b2 0x22d428d84171c7a) (w 0x1f6c1c284b902b2 0x2ee35881cf0022 0x4663bc89fd0da1 0x56622b853702e9)) (q (w 0x37ba0baccb51219 0x39a406441a38dde 0x8761bd8880835b 0x8a608584ab02c5) (w 0x8ce03a80ed0291 0x2cd2129c5f518ed 0x9f63ee87cf15fe 0xda168c0dd1721))) (q (q (w 0x2e9c56881230132 0xd4c54a898f138e 0x4fc3ee87cf061a 0x260a04cc1bb0caa) (w 0x13b42408dc9161a 0xb4e292851f0cda 0x1ca2171c53f0d4d 0x70c15b8a9d05c2)) (q (w 0xe6c1bf84e30232 0x2a445c087288603 0x2d5411a431792be 0x1d403684d506d2) (w 0xc5c01b80f1029a 0x1f8c4af857318ee 0xe6c18087d509da 0x37dc0dd87dd072a)))) (q (q (q (w 0xa0c242406d86fe 0x2a9423e844506d2 0x1f544c88037022e 0x1f5c26080810f72) (w 0x4fc29e84e300da 0x1b61bf80110fc2 0xebc0a6802f01f1 0x334469686cf0e1a)) (q (w 0x8d672180c081f3 0xe541cd8a910e52 0x1f5408b80f90fae 0x10ac2a487dd0f9e) (w 0xdfc0dd806d0a9a 0x1ba456740f9806e 0x24c0ff8113169e 0x20426187d71b16))) (q (q (w 0x1ebc01b80f908be 0x1534212813f0a7a 0x6ec03685490a36 0x443f081190386) (w 0x3c46de409386fe 0x25fc1ad80cc81f3 0x1ebc394809102ee 0xe541cd82350386)) (q (w 0x26443dc40cd884a 0x45462341778fae 0x1f540bb839b019a 0x4fc3ee809301f2) (w 0x10ac213837f0232 0x1f840dd806d0a9a 0x6d8022 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,67),(3,123703179010133),(4,8389042221),(5,1108005919353659542),(6,387356300755009557),(8,2040039),(10,119860593524869),(11,136901614182452),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(21,2951623180726640427013),(25,123709555384467),(27,1474612),(31,1010196854899825853960200667180),(34,138550613057660),(41,139102516093015),(42,32038674262801896899411984),(43,999917878961578119),(47,981900731069595794),(48,68725852823612),(49,40133852299271),(50,1121515618521759816),(51,41210753663090956627257499036870246553),(53,391835709717291015),(54,571988448407945951263706120217),(56,17613751723476818195269630866523062290),(57,238713322386694149),(60,22541666271249),(64,66527433515093),(76,76472417160271959930765337),(77,9445854497300932894873),(78,9445746396066469290144),(80,1765453937969848326),(82,1121515609998917704),(85,9298172444576438665340),(88,1108007568621101203),(91,67103057766500567625154702),(92,138555176222816),(93,616562147840267807134698774568),(94,8302034753247350358161),(95,8560172045896539406396),(96,990910129816895621),(97,828746454008995975),(98,138546787311701),(99,8228184702363708260488),(100,9187478468785342161058),(106,16979255381),(108,9187496469987362930820),(109,9076843046387410067581),(110,15503909071),(111,6308880431),(113,8191075029339883053191),(122,1252047981113925656),(123,2535563671855190409825249164050436),(124,262471096758649569836190138393),(134,477437642104176665),(140,415991378366753555648709197849),(146,15089819494548771119112),(158,982946456524008831356118384645),(168,1139528917520515253),(169,32039928803546089866297350),(171,1117016417612955768),(172,1126020867820282043),(173,4095645602710534299656),(178,1135026966690889852),(181,9076798001593970114598),(185,9076798001593970188423),(186,557138912105542943020330319912),(188,679974),(189,760197116387251360944150667274599252473006454566304292870),(190,262474118076961819944848523270),(193,8744716073670656098485),(194,2535563672762438451610998977085456),(196,9445872497403442348194),(198,262469283369942666991620341784),(199,5111721884058794669231065699352716),(200,17614238573117500959458954058261594137),(202,609136020865056176677292982406),(203,436900846203641888),(205,71334445664062866655125668),(206,37782842955530948468539417),(207,9445746394417000456352),(208,118209446576275),(209,14905352046665386893316),(210,387356300755107864),(211,563003285440167961),(212,477405752508727300),(214,9187469458837174001826),(215,1013431974700990606),(217,33551454981409656071856167),(232,8301827550826086908040),(233,38552297659139910989105131537762033801),(234,9335160511064878800934),(235,9187437930889862357145),(236,26643054691),(240,6014201564716610035733),(245,1315075283132653572),(246,8191327264452173946921),(248,1135030266232471759),(250,999896434793955470),(253,3837359664329499680776),(256,810742502202318980),(259,1035947774888738918),(262,3837386660635610390535),(263,57181517266991),(265,10847144907794660253702),(270,972895731307413637),(271,126455515504774),(273,4026966057),(276,7933059319581545537686),(281,328791911534084101),(282,968391031698653317),(283,56630687973383),(284,74357719601440902302318798),(286,6509895697),(287,7969714099905612619909),(288,70126220951344472684806312),(289,328780366661976081),(290,9187491980683735900322),(294,1139533865390080096),(296,2435235959247418310662),(297,5192923324204753346099512163500072),(298,2150158271677774314972788484948017),(299,1806001728584532012),(301,52232909922372),(303,11073396756),(304,56630687637529),(305,102266259734690),(306,74357461058735212046630978),(313,262472003526832780652107153414),(314,105016045478050),(318,3407685002495894444727880575557652),(319,8560307163234766790804),(320,8338919220998489505940),(325,20771337580031890126993015319470374932),(327,68010121097625910757654649),(328,40878588668249656953003796924999204996),(334,9335065932723589333078),(335,16040583354),(336,9445872503453373595816),(343,499956189325631510),(344,8117540287059971874949),(347,12684369945),(351,7382818857),(355,53332488618009),(360,968387730613411945),(361,2535563675180437709831041964359746),(368,990909028627644563),(369,67076719616081),(370,5839044630),(381,74357129228999522687541286),(392,4094124070),(394,29139205824517),(396,7010614031154278482062),(399,8302007727800557142149),(401,9076770979996205965462),(403,17614360195764927892965315670062587908),(412,37480611392548597437677612),(415,140754468593833),(416,1153058408033067177),(417,1121489227089125521),(420,137454054760658),(427,80273342496835),(428,436895898267099168),(429,102266460979345),(430,32039670540121858879045636),(431,1044903839536947253),(432,887298196832829572),(433,896305396087570564),(434,950348591616016516),(435,124804368744580),(438,37783027508572517164458028),(440,1459208065542299652),(441,97926828689894800309157892),(443,15503630509),(446,116561924366468),(454,262472608211103519600257024025),(455,12027664488512367419398),(456,1013430326977274009),(457,807168341448901064183173947460),(462,1139535514053419196),(463,468430990793367584),(464,1153045214564941969),(465,15089819498399343575065),(466,8264605268565895225369),(467,9334863232799689334808),(468,1010191112170163810792387452994),(474,1567320846489067599),(475,8486511133005321674777),(477,2535563669437339004807913134211116),(478,7305658334849832984711),(479,15053020595190753755202),(481,923326993851793540),(483,441403896880578610),(484,932334193106534532),(486,8389255239),(487,986377388634980484),(488,14647097636781151133702),(489,119860593524899),(492,70125704383946569150800036),(496,614083548121356332923924676753),(498,1153060609673781417),(499,986405429000274068),(501,1139540463332327612),(502,127558851764311),(504,990909030104408212),(506,309521886080710954026917183532),(508,9335043405928150999180),(512,8389271631),(515,4058707082415199346758),(517,1842030525603495980),(518,1153060609539670184),(521,1153049063392125093),(522,8523368657784918974599),(527,8486515701484524347494),(528,2535563674575974777506829355810888),(536,101553347930352102320373776),(539,8781713155605829157045),(542,1013431976446238865),(543,138552828133500),(545,68723033874452),(550,8214613602077204696530230297436181),(557,138550612819992),(568,1139537163924217958),(569,1139533865389334624),(576,563007133193936966),(582,1958013),(585,4094009376),(587,309518561313305554164122075180),(588,15570935971),(590,999917878962077846),(593,8117522263867718369428),(605,959364587232329875),(613,3837386685926860988438),(614,9445872503452836634786),(615,47834259169287),(618,15503827140),(620,1040451374985887949),(621,56631359103017),(624,1153051262549614759),(633,8389042217),(634,76473745641158271212847249),(635,307041169745400862655577161794),(639,9335047913926496157736),(642,120411020501140),(648,32988906004525),(654,56630687899673),(663,936832844864520327),(669,123709488152729),(679,3579051196403711025177),(680,3837283095438514528281),(683,8191151596581063671950),(684,436895898602676297),(685,1819512527131058208),(686,262463237560063796651325702148),(687,1008890439170834528),(688,123709488275664),(693,671089675691434009),(694,139103657795686),(696,563008230289227780),(698,463918595274334230),(708,53330340872209),(709,743141223220813848),(714,554003234286264358),(717,8781650092566124806215),(718,68010194893611054185111712),(722,1071984270166769830),(724,99517144965267),(725,9076838540037728886919),(731,119860593467525),(737,9187325323304106098740),(743,68725315878991),(746,544994385696464934),(747,1139540463198052540),(748,68722496839697),(750,15839584452),(751,1153060608667295932),(753,200118431744044),(757,8560329703775375245365),(758,139100905914530),(762,9445872500154771898583),(763,77380034150467026522439764),(768,1035920279110746137),(773,72241804016977202249867404),(776,433309843793433652415088869380),(781,4464440855001540362265),(782,2150187976193350061137708989063174),(792,15089999660526044921902),(811,68725584339004),(813,1121518367436087446),(818,40878142403238240929875604352962658329),(824,1139534415615606868),(826,123709890871429),(830,9298267022916855414939),(832,712723),(837,9482766002593493065876),(840,9150233644883486949449),(843,1117016417478754424),(858,40133852299281),(859,1751936540138848260),(860,1769950938648330244),(861,1139532215988371540),(862,69519433170746942270545960),(863,1751958533056086060),(864,1823994134176776196),(865,3318039),(866,1842008532686258180),(867,8523359631340318195784),(870,1044962121573064870),(873,9999712309),(874,8302034753247350743200),(876,3252503),(878,1153060608666992819),(879,3350807),(884,103915996954786),(886,3252517),(888,3350821),(889,16711950551),(890,137453853434069),(891,252559716987521837668862312452),(892,3350823),(893,1769972931565568044),(895,53332153114644),(896,14499618272979467206722),(897,1819512527466643500),(898,1013427024415604872),(899,53330340814865),(900,12130544221903226470881691335905116169),(901,8707908162154976944153),(902,14647043593583743614985),(903,8781663611061588770958),(904,8302021240249244057760),(905,3252549),(906,200118431686700),(907,3318085),(908,13429792686196140769324),(909,1044962120431878238),(910,3252551),(911,468396903785209861),(913,307041169819187842248950251586),(915,14610298737421724516418),(916,756685010740740136),(917,27381252195),(918,1335320),(919,262472305868950137102397882384),(920,262463237744544753136515039236),(922,3318097),(924,56630687899670),(925,463918596079820825),(926,139103322153129),(927,14942245541958624911366),(929,262472306053458114634320543810),(931,3318111),(932,80273342496875),(934,954842292349993001),(936,139103322210492),(937,80273342496840),(938,954843394345042004),(944,1134987379439861884),(946,8389484597),(947,963850593599782998),(948,1035908187637710950),(950,959370086870974611),(951,684627416702812184),(952,1008886589873487968),(953,4381522934052738583677898633396369),(955,9482747974450886811784),(958,990910129816936596),(959,1121517267924459716),(965,8389492795),(972,9445854497300731469977),(973,302088200514816231442559287346),(980,9335115471767988977758),(985,990910129817165977),(986,50583239294995),(987,65289853454939626171441202),(988,6198664521646495924264),(990,3837251556495415623705),(993,50583239565331),(995,468400752277233669),(1000,1117012568181407864),(1007,16980385973),(1022,7859069664260307075112),(1024,999919526551429270),(1026,68010047306130620176081044),(1030,1153060608667197628),(1031,68726725271643),(1032,11207893017),(1033,4462657519994195737160312458649670),(1036,1116972980930379896),(1044,9261310487124506099878),(1051,4501505510174120886311),(1062,120960776315013),(1066,882806694182461588),(1070,88255421988844984502124548),(1072,29140078370836),(1074,56630956449865),(1075,463924093772251215),(1076,1139548160517644476),(1077,1139548160517644349),(1078,382835107532316694),(1079,139103388901540),(1080,1024094),(1082,68725181653069),(1083,770131),(1084,623988277988738370696996094096),(1085,382838957232504857),(1086,46733271146521),(1088,972895731307806868),(1090,139104932790487),(1092,140754468946140),(1094,2619671858843062804484),(1096,51682885287958),(1097,563000534983155732),(1098,1130524467246309524),(1100,434198),(1101,238718270792957957),(1102,1121523864994226360),(1105,84122774044758),(1106,130306355986516),(1107,123709488275637),(1108,8302007711854148894856),(1109,977347095474798616),(1110,977365239832772680),(1112,135255434059974),(1113,936832844864536709),(1115,1008872844031746144),(1116,8523395679932775022742),(1117,3099323249499515797510),(1118,139103792021700),(1119,70126220356796744439488534),(1121,833250051756556328),(1122,3837359658831538552840),(1123,1040449722765156487),(1125,1112492474403037332),(1126,9445746394417134674080),(1127,999883789940473998),(1128,3557064724),(1129,140754468700348),(1130,262470492037476332793191841836),(1131,999887088274006158),(1132,959370087072440467),(1133,7047444454062500708488),(1135,84122639433780),(1136,3099161103420054618116),(1137,127558516768877),(1138,1139514621721690274),(1139,140754468577468),(1140,1139537157682937943),(1142,436900845800652817),(1143,9297843613625530097688),(1145,1062973771169046661),(1146,1013428127954141332),(1148,1139541563179540688),(1149,1153060608801570992),(1150,633900564823228753952791756952),(1153,2150173131189781296628164591108116),(1154,1013428677710028948),(1158,8117549295912521187534),(1160,8389361724),(1161,127558517137613),(1162,9187433413538822389784),(1163,8389361717),(1165,4543789646985258791548578461524104),(1168,414377898989232148),(1169,68727664771125),(1170,563008234383228988),(1171,274854729019115366590001463342),(1172,53332153090118),(1173,70126036348732513641111590),(1174,963817602008948745),(1176,770099),(1177,770086),(1178,13429792702690358820917),(1179,4990042280206309504203040901742740),(1181,434214),(1182,756683903913345044),(1183,544992182982221832),(1185,3154452512),(1186,20771337609745775837261064124471197700),(1187,66801195282510481150058631),(1188,959382182504931349),(1189,130304812490874),(1191,53332488609865),(1192,68727664902197),(1193,4026966052),(1198,14228693133),(1199,16980336855),(1200,140752589643984),(1202,7859141737249454276770),(1204,15089828501747556081668),(1205,999894785526513806),(1206,14647012043646870560774),(1207,81919790981188),(1208,47834460635161),(1209,8560307153885360767068),(1210,130300517498972),(1211,15905824860),(1212,95668787273862),(1215,936844940499099784),(1216,1826941),(1217,8389492828),(1220,1153058409375523029),(1222,68725986992188),(1223,6510051353),(1224,68725986730009),(1225,8389042208),(1226,936845489248256136),(1228,68723033899040),(1229,990909030104334357),(1231,56628405936150),(1232,83015275585544),(1234,68725181423641),(1235,1787965337157812228),(1236,8560307132444682453029),(1237,238708374114467845),(1238,50583239548948),(1239,7674638261117061832837),(1240,53329334108185),(1241,262471096758649569837196713990),(1243,1237030),(1244,9076816018191838306482),(1246,563017029335531597),(1247,32947139699609123953328172),(1248,66498779337643682792120370),(1249,257507245719818251383861297158),(1250,46732801245209),(1252,122602056810528),(1253,436899746289025041),(1254,68726724927508),(1255,563000536660877337),(1256,54407860551667615931891737),(1257,4026966036),(1258,8389042196),(1259,563003285439946777),(1260,1783483730447679532),(1261,57181517258799),(1262,563009333223923732),(1265,563000536661000252),(1266,140754468642997),(1267,382843355278901268),(1269,1466406),(1270,382835108740366361),(1271,563003286044188704),(1273,1368114),(1274,972894631594459229),(1276,3837138962656239099909),(1277,1139548159443697837),(1278,756683907134595081),(1280,9445872504003532390573),(1282,972894631594008597),(1285,963862685744357416),(1286,40134322102279),(1287,463918595274252313),(1288,945853788350218387),(1289,1044959372659425413),(1291,4058752127208035786793),(1295,9445854489604150075545),(1296,972878684850667668),(1297,8191286718313780134033),(1300,9187586561773535666329),(1303,8523409190731657134287),(1305,56628204609558),(1307,1121513419298078873),(1308,33551491928950896100589612),(1309,126457864577158),(1312,3394583760616297144391),(1314,9445746394417134698656),(1315,9445746394417134690464),(1316,8597155632980245651604),(1319,1139511872942538905),(1321,57181517570055),(1324,990895284665188500),(1325,126451958226985),(1326,1787965337627713540),(1327,140754468946108),(1330,1022420481855627428),(1331,1022418282630906004),(1332,968391031027835033),(1333,5192923324204827137582702210482237),(1334,127008023036070),(1335,463918595878494230),(1336,136904298922168),(1337,9298280511169976664088),(1339,8117414159882596286597),(1340,1139540462862303355),(1341,8781650092566125265041),(1342,139104933036216),(1343,9335065929974743187604),(1346,1024110),(1347,138004548583588),(1348,15839584420),(1349,794715),(1350,7859141737249454194841),(1352,14429888659),(1353,563003286044188697),(1354,204819),(1356,53332421550112),(1359,1826938),(1360,468430992672604201),(1362,990910679573217461),(1363,1139529467276443829),(1365,1117015317564457080),(1366,986405427121127564),(1368,6510272537),(1369,40878264097695863098152565067800059912),(1370,1153060607593136290),(1371,328785314934104086),(1372,68726322380853),(1374,8389484636),(1376,8389361723),(1377,9150580475938649784440),(1378,1117010915222388856),(1379,8187682863),(1380,1130525566757953671),(1381,6308634671),(1382,107),(1383,74960337607122626161082516),(1384,401455),(1385,1139548160517439581),(1386,1135033558257049705),(1387,57181517430825),(1388,3154378774),(1389,68725651152941),(1390,468430992672219143),(1391,382828510462550021),(1392,3837386691975651647561),(1394,876638),(1395,770107),(1396,990910129817288852),(1397,67076719501344),(1399,25389877416324768745963524),(1400,108312969494662),(1401,328785314934104084),(1402,3837359656632179695633),(1403,22542136057863),(1405,5387052824449145184297),(1406,990910129817288885),(1408,8188076111),(1409,901179),(1411,9335115471767049961634),(1412,932341890627543180),(1413,127008023109777),(1415,4095636594410358423596),(1416,139103052759112),(1417,8389091360),(1418,1819512527466668073),(1419,981902380337037398),(1420,12684599388),(1421,262471701406026817888745537580),(1422,562999987039543368),(1423,1139540462862303419),(1425,463910896545333273),(1427,116004651442244),(1429,4464440867097980248089),(1430,140754468438203),(1431,1139547609687818408),(1432,887266306096152584),(1433,14942340134597927993410),(1434,14610298741271156064322),(1435,1121517267924459668),(1436,46732801286149),(1438,563003284902903825),(1442,68722496970784),(1446,8117490733720645304465),(1447,936844940499099788),(1449,40133852315665),(1451,569517405508739995734220275814),(1452,117108928127037),(1453,5838905369),(1455,6912622639),(1456,17614360195764927892965315670062546948),(1457,9335092956514134712345),(1460,1153058408234393753),(1461,436900845800595473),(1462,7674566190327542120583),(1463,15436669071),(1464,5838782483),(1465,117110337872035),(1467,1139548160517742812),(1468,139104999973084),(1470,9335065929974743072916),(1471,68725986992181),(1473,127557107744932),(1474,4026867729),(1475,6198795139783477764136),(1476,136903694934200),(1477,74357424381469331744276614),(1478,9187514495383337353363),(1479,972878684850626695),(1480,126455112474729),(1481,563003285440143392),(1482,7969961814928219381908),(1483,954842291477094409),(1486,135805256892580),(1487,990912328840544404),(1488,3837386689776091471913),(1489,127558516908205),(1490,1139547611432681641),(1491,139102516609205),(1492,756688860038086696),(1494,262463237855265752722788368388),(1495,463924093772275785),(1497,6789122479188201316485),(1499,9076770979996407218326),(1500,815243901531111464),(1501,7859128219301800099880),(1503,9150125515057358118932),(1505,563003285842878496),(1506,68725651120160),(1507,968373436022988947),(1508,9076798003793396162695),(1509,972894631594926228),(1510,1139500321626857493),(1514,990910679573217413),(1515,68725986992195),(1516,53327991848980),(1521,67076786634805),(1522,8187830325),(1523,76473118397796776538341508),(1525,9076838537839242788999),(1526,8707908164912011403409),(1527,981901280825409620),(1528,9334710100518767632471),(1529,8302025742199402438809),(1531,8302007728900203028615),(1532,84122639843412),(1534,1548320),(1535,9150125545844287676436),(1536,1918569481602930360324),(1537,8302034753247350751377),(1538,139103322226833),(1539,98530332314965985013850118),(1540,29140279730208),(1541,1237042),(1543,846776247090618516),(1545,617050328453922884),(1546,139102651064473),(1547,433311053604868139712348897324),(1549,1013428677710069908),(1551,7969714099905477402633),(1552,15839592611),(1553,1062973770632175749),(1555,1139528367697231896),(1556,1139537711398125655),(1557,9445854497302006997205),(1558,1139528367697362984),(1559,923334691372802184),(1560,1121523864993964185),(1562,7821797812163685064724),(1566,123709353918617),(1567,1035947775090065607),(1568,2751725585),(1569,16912310364),(1572,563003285440069692),(1573,999917878962151559),(1574,8560050449808729710601),(1575,1121518367436087431),(1576,139103792021668),(1577,1139547610493419735),(1578,1139547609217966233),(1582,1252047978764632082),(1583,8389402711),(1584,7969961814928219381896),(1585,170161456337575601869779096912309474443270),(1588,224307687497772),(1590,8707908162163903733966),(1592,5030592243528567713122289458528404),(1594,563000534513369133),(1595,981897982156013608),(1596,1076474122878681250),(1597,14832083004),(1599,950360688592978068),(1603,1044952223887827077),(1604,1121531561642492073),(1607,828746454143238280),(1610,7231862348606625349765),(1611,144296672570206817091529700672278408347654),(1614,9076811514592278274183),(1616,563003285440184340),(1618,68726725247029),(1619,1116971880478351369),(1622,6789122479188067098759),(1623,17593863946245),(1624,1139547059529613432),(1625,138004280434854),(1626,8302030245798761267240),(1627,116561924366501),(1628,139104932757692),(1629,1139538264174731440),(1630,1139534415213011092),(1631,139103724871892),(1632,2751668241),(1633,123314344747336099095494722),(1634,67623992074276),(1636,391853302507315220),(1639,139104932757688),(1640,47833453633555),(1641,463918595274121235),(1642,139100369002649),(1643,3911169165218134999084),(1644,19949489871648497254678534),(1645,1819512527668027438),(1646,1008890439305035872),(1647,3837283095435360141317),(1648,9335065933273747808416),(1649,1139548160517742780),(1650,1153045214564819104),(1651,1139534415213011140),(1652,68727664771117),(1653,1040455223477985427),(1654,8264952076524132671509),(1655,901142),(1658,37480611550193828399530053),(1659,53332622811168),(1660,977398225181523992),(1661,1121515609998917656),(1662,1116976830227726456),(1663,307041169708493863709275947074),(1665,127558851682329),(1666,563000534983155748),(1668,1134986279256858705),(1670,139101375635620),(1671,3837386678229943779335),(1672,7382769751),(1673,1008926177124515936),(1674,32987026743317),(1675,1139532215585275928),(1678,6912647215),(1679,67103352950413652806238343),(1680,262472305979671137239970709570),(1681,7449518127),(1686,119687567288493311217205314),(1687,1648378493358686257),(1688,8744770122914773704864),(1689,262470492295739760873408970758),(1690,8117526774614708363397),(1691,57181517570089),(1694,71939646596769812619509897),(1695,1071983720075550886),(1696,9076870068535266394247),(1697,1121514519011033236),(1700,9076770979995400216723),(1701,12013330473),(1702,6912647209),(1703,36876037932891126331031596),(1704,468430991934431273),(1705,122060555886739),(1706,122106119944511073196294188),(1707,127004935118873),(1708,414377899861377029),(1709,102266461036706),(1710,116561924366485),(1715,9076843046387410526383),(1718,68726725238869),(1720,9335043388883439091857),(1722,5839044633),(1723,1826854),(1724,418881500093194260),(1725,1035951066040410153),(1726,972894631259168916),(1729,815235105438089240),(1730,8389042224),(1731,1842030525804879918),(1732,56631157776457),(1733,8523395679932774629508),(1734,16980148387),(1735,8389492796),(1736,262472608284849956897687650308),(1737,1548336),(1738,6509953049),(1739,9076816015442857910427),(1741,8389042212),(1742,68725584339012),(1746,15503753325),(1747,262474118076930293647676858374),(1748,483366),(1749,67077122277455),(1750,67077122302031),(1754,4021867631414518071340),(1757,563017029469773901),(1758,262471096758649569834780794900),(1762,999917878962077875),(1763,1116976830361927800),(1764,563017030140862524),(1767,32989308690452),(1770,9076843046387410395302),(1771,468396903785177096),(1773,8389320783),(1774,8187772975),(1775,307041169819187842249151594562),(1776,15089819494548301324294),(1777,8389607469),(1778,1024045),(1779,53332488560657),(1782,9113736524086650511524),(1783,10773281374154447331332),(1784,10773137257317103992836),(1786,1139534415548506272),(1787,468425493705203782),(1790,468414496172703761),(1791,1121523865665339576),(1794,6789217066326187851929),(1795,119861063303365),(1796,29140078297108),(1797,1044959372592316565),(1798,123709890871443),(1799,136904298537113),(1800,53332622778385),(1801,563003285574426692),(1804,3557154857),(1808,609133602681357510002217107588),(1809,2056286),(1810,126455716831366),(1811,70126183868677649702387846),(1814,69823546729544850930417811),(1815,2535563671855448907461402672087084),(1816,9150598490336890814584),(1817,436889298781020180),(1818,9445746396616225038496),(1819,103909553512473),(1821,1153060607593504956),(1823,262472306053471625983361122370),(1827,119860593524808),(1828,9445872504002122743953),(1829,9445795942808659026095),(1831,15502860313),(1832,139104060399804),(1834,4361203391989789400602839052197981),(1836,74959046177398833338679416),(1839,140754468757692),(1840,1153060607593455785),(1841,1823999635359309828),(1844,122609976647877),(1846,959350293513273368),(1850,2150148367250544283765036835766278),(1851,8389492789),(1852,16980435108),(1854,15503483004),(1856,269902968640626434002379194434),(1858,127554288590908),(1859,15052975561944064507982),(1860,136351858360345),(1861,2535563672762512274618840083185730),(1864,7896021699202881994838),(1865,7895895594564756512854),(1866,7895967656007152246870),(1867,9187586552976167600293),(1868,9113741029887247163540),(1873,7315234848),(1874,224307687555116),(1875,9076811514592278274198),(1876,9187491980684071469263),(1882,1153035867574894761),(1885,7969952822022145548340),(1886,69521425955105635625517190),(1887,136904298659993),(1891,232759024658543935502294384661),(1892,77380440041898040649744552),(1895,1153060609539612840),(1899,139104932757565),(1900,123615801330887422097104902)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577171 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f8a049c0810f71 0xd6413e40cd8132 0x5de06687d50376 0x5dc07780e91b21) (w 0x3343ea81bb06b2 0x6ec50687cf0fba 0x32c1518d94819b 0x2dbc03480e98386)) (q (w 0x10941bf811900da 0x5de0dd80cd0a96 0x3942318ae90fa9 0x5dc1d7814d06d2) (w 0x1f5c066854909c6 0x24e0dd837f0126 0x3362a489ef1289 0x23542058c69101d))) (q (q (w 0x33429f8ac1178a 0x5344628427005e 0x6ec1cf83af0762 0x102c752880e819b) (w 0x109c21588d502ef 0xa0e2a68ac1178a 0x264401b43018376 0xda423e84c115fa)) (q (w 0x14fc27683ab0faa 0x14f4072830109c6 0x6ec1cf8655027e 0xdfc03687db0126) (w 0x9f2180c7cf0fba 0x6ec180837f1bee 0x24c0dd839f0506 0x1f741bf806d0fb6)))) (q (q (q (w 0x1094074427d8f9e 0x334034827d0a96 0x1f743e781190126 0x2dbc3ed81bb06fe) (w 0x33144a8406d80da 0x14243be40938666 0xdec39440cd8ffa 0xda08cc13101d3)) (q (w 0x45c01b427d914e 0x31dc2858e348507 0x2c2463b4301948e 0x179470385dc862f) (w 0x3944ea87e2863b 0xc8625484511796 0xccc190898d0fa9 0x171c61843218fc6))) (q (q (w 0x152428f8190864b 0x1f743e787d509da 0x2f2a0c8c7d30376 0xf540c88451022e) (w 0x45e01b83250f2a 0x244419a832d1a9d 0x147c0c8c4ed0cda 0x12a43ea84ed0a92)) (q (w 0xc943ca81bb022e 0x1f8c3e78321006e 0x45e1ea80110fb6 0xc8608b8ab10fad) (w 0x28a42bb851308f9 0x35f45e58a8d0c7a 0xc843ca84b71186 0xc8614180370caa))))) (q (q (q (q (w 0x29bc192c44507e1 0x1c9c09e896886f3 0xf543ee87cf077e 0x4f41928866827b) (w 0x334c28981bb06f2 0x2f0c00887db0fa6 0x1c343e9413d8376 0x70c5b643258f9e)) (q (w 0x109405a8779012e 0x1f3c1928d2d0a96 0x1a409083d50fba 0x53419981bb06aa) (w 0x4540818729028e 0x2d60dd813d01ca 0x42c289837508f9 0x1f5c05a8795096e))) (q (q (w 0x2d608b87e30642 0x1f5c3e980110d79 0x2d605a87d5022e 0xda081c6ff0fad) (w 0xccc44941178212 0x13b408480370243 0x1f52084c0e50fc6 0x31da084c1090216)) (q (w 0x2ee209ec3230a6e 0xe5c5dc43218276 0x2c63b8539093a 0x1f8c4eb80370642) (w 0x19440848795016a 0x194409e865a8643 0x264c01b413d88a2 0x6ec09e813b1776)))) (q (q (q (w 0xc843ea80b50f2a 0xa0a09ec7e30212 0x39408187d51322 0x5c40bf83168207) (w 0x2ee40e180a30356 0x5fc05181f482ff 0x4744e88bb90386 0x1f5427686b50ef2)) (q (w 0x4f425487d301ca 0x2d408487950206 0x13b40dd89c90fc6 0x40c09e84a90faa) (w 0x51c3f181090f2a 0x4243ca81bb01ca 0x4261ac87d28207 0x12c45c68773126d))) (q (q (w 0x6ec3bc8795026a 0x443d781b5037a 0x2a2c0c8413d8ca2 0x1f8c00887db0f9e) (w 0x1f54081813d0212 0x134429c8c768213 0x313c09c80e8827b 0x350c05a813d0cb6)) (q (w 0x2d60818109166e 0x31fa074c2cf006d 0x11dc31e847d1d2e 0x42627385488207) (w 0x1f8c05a8a0b10e1 0x19d4706811a8273 0x43c18f411b8a12 0x14c41a417f896a)))))) (q (q (q (q (q (w 0x99c662419190be 0xcc4751835512a2 0x25c5a785ec859f 0x37d44b08bef11ce) (w 0x72c3dd84410d5e 0x142436a43178a1e 0x7be0f78036863f 0xda181c303006d)) (q (w 0xbbc01b42eb85d6 0xbb6176803685df 0xda088c111006d 0xbcc01b42f185e2) (w 0x44e089803685e7 0xda080c101006d 0x41401b40fd81fa 0xba61748036820b))) (q (q (w 0xda17fc2ff006d 0xcec01b42cd859a 0xc9619e80368643 0xda0fbc1f7006d) (w 0x7fc01b41fd83fa 0xc1e16a830683ff 0xc22185c2d50615 0xb54100430985aa)) (q (w 0xb9e17380368403 0x274219dc345006d 0x1ddc01b433d85aa 0xde63748036868b) (w 0xda1cfca69006d 0x299401b43c591ca 0x103e533803687e3 0xda20bcaa7006d)))) (q (q (q (w 0x2bf401b44199522 0x11b6567803688bb 0xda241c965006d 0x2ee401b448f96ae) (w 0x125660780368923 0xda24fcbf3006d 0x2da401b44a1978e 0x130616a8b2e895b)) (q (w 0xda262c7b3006d 0x1f7c01b44d38b52 0x13e64f2803689bb 0x33b22b7cd35006d) (w 0x360c01b457785aa 0x16a642a80368b3f 0xda2dec8cb006d 0x37b401b45c19c0a))) (q (q (w 0x176e52780368b8b 0xda1a0c341006d 0x2e9c01b45ef99aa 0x182616a8be68bff) (w 0xe9a307c2d51851 0x23cc01b43a785aa 0x6260c480368c2b 0xda30bcc87006d)) (q (w 0xb5406c464b9caa 0x193e5b9803681b3 0xda0e9c1d3006d 0x75c01b46599862) (w 0x197616a8ec883af 0xda32fc68b006d 0x308c01b467591b2 0x1a3616a88788d17))))) (q (q (q (q (w 0xda13fc27f006d 0xe4401b468f9746 0xa8616a82a08723 0xda21bc437006d) (w 0x54401b4045808a 0x1a6e63f803682a3 0xda22dc45b006d 0xb5403346ad9d22)) (q (w 0xf8616a83e080cf 0xda1ecc3d9006d 0xb5436346bd8eda 0xdde1bb80368d8f) (w 0xda04dc09b006d 0x2a9401b41838306 0xde08180368d93 0x27b2081c2d50235))) (q (q (w 0xa401384690c6a 0x20e40088832804f 0x21c420487428053 0xec208dc66d0d4a) (w 0x226a16ac401079a 0x35441f46cb81da 0xc8417846cf8052 0x103c2bf46d1859a)) (q (w 0x1b8e25a88048dc3 0x28e2318c32d0c61 0x1644164848102ee 0x2a142fe82fd05f2) (w 0x3a920bbc5af10e2 0x1d0c030880f0c62 0x178c40746e58902 0x1d14374c52b0772)))) (q (q (q (w 0xb2435f82570eb6 0x16bc372859105ee 0x2a142fe85fb0a3a 0x207c438866d1bc6) (w 0x1b9629e87ff106a 0x24446c780611d01 0x1d2c3af86e88ddf 0x17f46f186ef0c62)) (q (w 0x19b454288710bf6 0x11fc29e87ff106a 0x1bf60e28ce48dd3 0x122a37fcab1105d) (w 0x260a245c891117e 0x159439784e307b6 0x1c96212851b0a4e 0x15c2245c5bb0915))) (q (q (w 0x20d43928551005e 0x16d40a581b50ffe 0x122c2948cc900fe 0x283c4198b631076) (w 0x52c0db81271062 0x49c09f807f097e 0x207c37f8655105e 0x14746ab88328917)) (q (w 0x20bc24587d5103e 0x13bc27389be8917 0x19b434386851b5a 0x20d437288311bc6) (w 0x20c22b8c66d0ffe 0x1a943c58335092e 0x19b434287ff0dca 0xf6c16346ff9306))))))) (q (q (q (q (q (q (w 0x20c428f8a39092e 0x1a9419a832d0dfe 0x1ffc372857110e2 0x130c0f644978cda) (w 0x195437488710a36 0x9922b8c48b027e 0x20cc32987ff106a 0x99624587d50ae2)) (q (w 0xaf446389af0ea9 0xd4c0db87830882 0x378c4198b0f15a2 0x106441881c50cda) (w 0x1bbc1968ab90916 0x8840868a850812 0x99441a87ff10e2 0x17942eb4265892e))) (q (q (w 0x31606a80c4892f 0x12bc008853300cd 0x12b635884ac80cf 0xbba2b8c63f05dd) (w 0x4744cf814901ca 0x6320a4c49d1b8a 0x636233846b07be 0x1b02128c251192d)) (q (w 0x39c2ad85b3041a 0xf7e03f814d01da 0x1a1c4a883e30bc5 0x102c3af855b8666) (w 0xf7c0f289431626 0xf7e410866d0376 0x175e0088d4d107d 0x26a372caeb11a9)))) (q (q (q (w 0x211a374c3030ae2 0x177e19483330bbe 0x82c75f893b0605 0x21143eb8011107e) (w 0x134c74a83448ddf 0x211470786ee868b 0x6f41a187848ddf 0x20f449d89930406)) (q (w 0x21141a288450dde 0x53c02e83188687 0x92c13a8d5b02aa 0x93c17782eb1c4e) (w 0x1efc26981f71d2a 0x199c67d84ed122e 0x4fc1a1863b0c92 0x1bbc41e83050022))) (q (q (w 0x287a02ec8450b9a 0x21145bf882f0b9a 0x1ba20a7c6ef107a 0x1e6450f81559d32) (w 0xd0409f8cf90222 0x176422805d029e 0x117c4228305199d 0x211a0a7c05d108e)) (q (w 0x53c417884518aa 0x33e4334405d80ba 0x53e35585c7199e 0x1743eb85d71089) (w 0x4fc0a7884684eb 0x53e42282750606 0x237c4178cfb006d 0x20f409f84e309da))))) (q (q (q (q (w 0xde42283030dde 0xdc08b8b190b85 0x53c6a5884504ea 0x4441f805d0fae) (w 0x78c1774037908a 0xcec08b82ec80bb 0x228c07484ba829f 0x37f213ac1110ece)) (q (w 0x30c41087850b6a 0x19d40f181ff0ece 0xc6601b811105e6 0x9d21a1c1111441) (w 0x1c1c3c281c7195a 0x228c1a184b5107a 0xc64194811103fe 0x12d42c4883c84eb))) (q (q (w 0x138c4e5883c8687 0x58c23b81b50392 0x30c3c282ad0686 0xd0e41088a30ece) (w 0x1a542718911108d 0xd0c1bd86150ade 0x103c34d82ef01d2 0x44418c832904ea)) (q (w 0xc661bd85a884eb 0x3a5418c88a3191d 0x44413a87d709a6 0xc6608b849484eb) (w 0x1e121a1c1ff1145 0x3a43b380c31bfa 0xbcc17681e303fe 0xdc41085b50652)))) (q (q (q (w 0xc643eb4345822e 0x93a18cc329068a 0x134c74a82a30b92 0xc641a7434583ee) (w 0x3c4514345868a 0xbbc1608c0a892b 0xd0e1a184950d5a 0x3a4c11680e900b9)) (q (w 0xd4202ec15f00d2 0x45c06144958632 0x211c65f8b788977 0x20fc2dd89251966) (w 0x16d402e82030416 0x200c4208c711042 0x6d418c83450fae 0xdc32a82750686))) (q (q (w 0x17425d86ac80bb 0x2e143c2405d892a 0xd143eb831900ba 0x144165812c80bb) (w 0x16c456b82f705fa 0x276458786d90416 0xccc284885080a3 0x1154229805e84eb)) (q (w 0x1a4c72583c480bf 0xd0e06287b88633 0x19b409382af0d49 0x393c3ed42af8686) (w 0x136463b4345855e 0x44222acb9105a2 0x15c68f88a90612 0x7242998135019a)))))) (q (q (q (q (q (w 0x388202bc4a70caa 0x14b45ea847701ae 0x194c65a8ea7193a 0x1ebc5c882d108aa) (w 0x2f2066c4a708a2 0x2f60a3893d036a 0x114405e80e508ed 0x158205ec11d094e)) (q (w 0x32d405e40d7886a 0x15c3ca853301ae 0x27f42128c02817b 0x11d41b483af0756) (w 0x12741bf85090fa6 0x1e5406684a708a2 0x15e29980bd00ae 0x2f622884a71835))) (q (q (w 0x142429a81c50da9 0x35e0858904819b 0x1e5415784d90fb5 0x1f5c0668c7701ae) (w 0x1ad43ca40cd80ae 0x1f4c3bc80e50216 0x33438884410a0a 0xd143ca40cd838a)) (q (w 0x15c3eb80cd096a 0x33602686c480af 0x15c3ec8c5f0685 0x9ac58986e481af) (w 0x37741aa84ef09ce 0xccc48889510376 0x147c08442af8cda 0xd0e69186a48213)))) (q (q (q (w 0x1f643e787dd055d 0x11444fa434580ae 0xd143ca84ab0216 0x19b449180d70fae) (w 0x347c20c8af0868b 0xca417886a70a36 0x125631f866d1222 0x1f5c1cf81370231)) (q (w 0x70424a411981ae 0x141463b81190646 0x12ac5e58ebb073e 0x35c3eb84510222) (w 0x144c5a64119868a 0x98c1428630892b 0xefc0b7827906a2 0x138c27781930332))) (q (q (w 0x2b1c6ca416f8212 0x153467483db11aa 0x2c4c084816f1306 0x1f3c3d787dd0cda) (w 0x1f6432a846d0376 0xa0c08c879500ae 0x2ff463b83fb068a 0x1f6408c87950376)) (q (w 0xdd422e416f80ae 0x1f5c1a2816f0a26 0x115457a416f81ae 0x1f6422e87d306d2) (w 0x9e606b87d700ae 0x138c2a6842f0fa5 0x5bc0e1877904f2 0x4643ca81bb068a))))) (q (q (q (q (w 0x9020b7c0570fb2 0xeb42d68b9106fe 0x1de44fe8af5085e 0x15c3ec80d70fae) (w 0x4ec07142418fa6 0x9040e182350e52 0x2e7c37a83690c82 0xf2c280853702e2)) (q (w 0x35c3eb841902de 0xd1414181190f2a 0x15c04c87d881c7 0x38c3f18c150f2a) (w 0x243202bc0d70fae 0x114429b853909fe 0x26602b87e10952 0x1ebc04c85150191))) (q (q (w 0x91204cc0570fc2 0x1f8405a87d90f5e 0x5d206bc09900ae 0x114406b85310a5a) (w 0x26405a87d90952 0xeb204cc0570fc2 0x17c1c2847506d2 0x10ec3e9879513fa)) (q (w 0x158c0e481cb084a 0x443ed8ea90ace 0x1ac425980990fae 0x17e28480570fc2) (w 0x4e204cc6ab0819 0x1f8402f87d91d9e 0x1f6409c86ab00ae 0x17e02b87e100be)))) (q (q (q (w 0x13fc208841d0c3d 0x17c2e385e5081a 0x15e02b87e10d56 0x15c3f1898100bd) (w 0x17e1958dce80af 0xb6a06bc8710fc5 0x1a74194833b001a 0x1f8c35389310cd6)) (q (w 0x179402b87d5018a 0x1f62071c8710fc6 0xcea05ac6f3016a 0x1ea4317832910f6) (w 0x26c451c41198d46 0x6ec54c8cf70232 0x35c57385e50f9e 0x38e02b87d501c6))) (q (q (w 0x38c3ec8e2316ed 0x1ad2071c0d70bca 0x2ec3f0411981e2 0x5be02b87d5000e) (w 0x29e20bac6af0ad1 0x152c5a782e30bda 0x2dac0dd87790a92 0x622120c7af0fb2)) (q (w 0x32ec47c82a1052a 0x15cc2dd89130d5e 0x1de40e182408313 0x244c0c487d916d6) (w 0x17744ae804306fa 0x15cc3d785e51cf2 0x16ec3ca80570fa6 0x1f52120c0e30fb6)))))))) (q (q (q (q (q (q (q (w 0x35a122c0571526 0x62412940d78482 0x12bc43887e30d5e 0x1ebc00387d701ba) (w 0x443f080570faa 0x62606b80e30fb6 0x14bc5a78ba91ae1 0x2574021837d1226)) (q (w 0x38442ee87790382 0x21c43f185e51cf2 0x15cc3d781890fb2 0x16ec06b80570fa6) (w 0x328206bc0e30fb6 0x9141af8e131d8e 0x31422380070fb2 0x1f5400887e10fae))) (q (q (w 0xffc01f40e380ae 0x69c1ac8bc50746 0x1f8a0c4c4ed0376 0x10da120c5f9150a) (w 0x9041af89830bc2 0x15c3ea87e309da 0x11c6a98af0848b 0x4b2129c0d70a36)) (q (w 0x1114677846901a2 0x354c394839b094a 0xda4329847f04a6 0xf5438086d7027e) (w 0x362c261813506fa 0x15ec73c80430a7a 0x1f743e7851f0bca 0x15cc00880570faa)))) (q (q (q (w 0x35c28d8525048a 0x130a129c5f90f5e 0x10c5788d8b1aa6 0x146c3d7857b0afa) (w 0x94c06b85731a82 0x15c00886530a7a 0x17c40ea8c7684f3 0x168c1ca820304f2)) (q (w 0x15cc12282530b42 0x19141a441d58ca6 0x193426f81ae848b 0x25e414b8299048a) (w 0x146c2f38c7708ae 0x35040ea87d901ae 0x15cc2d185a1072a 0x10c14841af8ca6))) (q (q (w 0x15c0d7857b0afa 0x12340d7c6530ae6 0x19ac5bc42458fc6 0x17e40ea87d90d4a) (w 0x6be2dd8245035e 0x364a0eac0f10019 0x16542f2869d050e 0x2a1435287e30cd6)) (q (w 0x9160d787db0bfa 0xcea05ac0990169 0x23541a7826705b2 0x18b434e85590652) (w 0x1f74352862f0cd6 0x2c0c02b87d50f9e 0xdac21583aa84a7 0x6f4155835284f3))))) (q (q (q (q (w 0xa5624983508523 0xa4c6178c3f12fd 0xec403481b10696 0xa443bc82950a86) (w 0x2dbc13c88d50382 0x1f7409a84a506fe 0x1f6c2d7851b0f9e 0x149428f80570faa)) (q (w 0x130c036849a8523 0x14f43f080570f2a 0xa42149c6430c72 0x16bc14986430c72) (w 0xa4628d87db0fc2 0xb2407a883705ed 0x9e459a86d90522 0x4fc09a84a506fe))) (q (q (w 0x190c33b86790526 0x146c3e787dd0c72 0x1f6c3f085af08fe 0x3d635080570faa) (w 0x150419d800d1241 0x1a74194898f06a2 0x1f5423f825301ea 0x35c292851f00ae)) (q (w 0x2d43f085af048a 0x3d62f281af0fb6 0x1e5425781cf0601 0x1f5460287790232) (w 0x19dc19d86af00ae 0x3d43ec875116f2 0x300207ac0d70a36 0x940a286c11aaa)))) (q (q (q (w 0x26f41ac83b30896 0x54c4df836b0856 0xb4c4c1838904e2 0x147c29284ed1b92) (w 0x25b20a2c66d0b5e 0x120422583b30712 0x178c235846510ea 0x94e2d789830e2a)) (q (w 0x94c27884c71a9d 0xcd431889d90ebe 0x2c0a129c66d065a 0x37944df8db50812) (w 0x363c030891109e2 0x91407a87e304a6 0x1f7405a87e10b5e 0x35c02b87d50f9e))) (q (q (w 0x1863e981af0fb6 0x69c1c480251801 0x9e41d9846b0896 0x13b41b585590856) (w 0x1c50587d8816b 0x1f5403087d701ae 0x4430040d780ae 0x1e5405d87d281eb)) (q (w 0x4e43ec87d501ea 0x15c61680d70fc2 0x94a030c0610fae 0x106c4b587db050a) (w 0x21c429d8135072a 0x1f543e787dd1222 0x14c403084e300ae 0x2ec37987e08177)))))) (q (q (q (q (q (w 0x31dc28787e30fa6 0x73c030850d09fa 0x2ee3e9816f0fae 0x14c409d80ad016d) (w 0x11b205bc5530aaa 0x124439481ff1632 0x13f463b8419016e 0x143c3f1833d0a1a)) (q (w 0x1c3eb806109c6 0x15c3ea87e10f2a 0x12440238152816f 0x15c3ea87dd01ca) (w 0x3d62fe8a8481af 0x11b40ff84190e51 0x2dc1cb813b9632 0x1f8406b80070fae))) (q (q (w 0xfec05d8795067a 0x1f8c28684fd18ee 0x1f4c02b87d50a1e 0x4ea05bc06109c6) (w 0x1842718795067a 0x2dc62580570faa 0x1c3eb853101ae 0x13f463b83fb0fc2)) (q (w 0x143c3f1833d0a1a 0x2ec3ca806109c6 0x2de02b87d50fa6 0x443ed873b0fad) (w 0x1f4c05d8795016e 0x2dc37980570faa 0x24ec0278898816f 0x7ac3788ea48177)))) (q (q (q (w 0x18b46828559194a 0x48407983331b92 0x4ec3178c748277 0x15c3ea83331b92) (w 0x1f643e9806109c6 0x31ec030413b816e 0x135c250872882df 0x14640ff82391a82)) (q (w 0x16ec26a857f0482 0x15c030867f03e2 0x15cc09d8795016e 0x25741f7818e834f) (w 0x194c50580e2831f 0xca40c781a70b76 0x1de40e6811702de 0x138c3e9813b1bce))) (q (q (w 0x2dc030867f0fb2 0x26fa071c79500ae 0x1a9c28f8de3016a 0x2d63368983129e) (w 0x1f7407187db1722 0x4ec03084e30f9e 0x1f8402b87d50fa6 0x2dc3ec867f0272)) (q (w 0x6ec0c489ee81c7 0x1f643e787dd01c6 0x15c3ea87d3016e 0x4e61e8815281c7) (w 0x1f3c3ee8b350176 0x140c28b8c7707f6 0x138c2a380e30fc6 0x15c3ea87d300c2))))) (q (q (q (q (w 0x24ea09dc0b70fb2 0xb4409d82790b22 0x1f4c05b87d90fc2 0x145c63b80dd0fb6) (w 0x1f5c3f180610a06 0x15c3ea80e3018a 0x1ca40b688ce8277 0x11c0b7c8b3026a)) (q (w 0x3e409c80a70f2a 0x1f7428d8543166a 0xfec02b87d50f9e 0x10bc3bc842b084a) (w 0xe5c0b78794808f 0x14e4053842300da 0x4ec212842f0ef2 0x3143eb82d10bf2))) (q (q (w 0x184281851718ee 0x1f643f080e30fc6 0x15c3ea87d3016e 0x18b4520859281f3) (w 0x1f5402386a30c56 0xc240af404780ae 0x34cc09a83b300d2 0x39407880eb0f2a)) (q (w 0xfec3ee838902a6 0x6d4281851718ee 0x138c2a3851f0a9a 0x4e209dc0570faa) (w 0xec42cc8b350096 0x11c2a3813b04f2 0x1f743f082d101f2 0x2dc3ec84e30f9e)))) (q (q (q (w 0x3743ed83fb0fa6 0x184281851718ee 0x38c06287d70fc6 0x1972023c0570faa) (w 0x11c32885c70d56 0x15c3ea80c50fae 0x236a023c0e30fc6 0x233c4b58187170e)) (q (w 0x4f409a80a70362 0x379c0e087790832 0x11c06287d709c6 0x15c3ea80b70fb2) (w 0x140c28b8c770fa6 0x12e07187e300c2 0x371403683951721 0x312c39481ff05e2))) (q (q (w 0x1e542618419027a 0x35c19d80c50fae 0x1f643f0894f008e 0x1f4c02b87d5016e) (w 0x140c28b8c7709c6 0x12c07187e300c2 0x18619d8cb88097 0x38c3f180470096)) (q (w 0xf5c6de404780ae 0x317c062404b88d6 0x1b64b782f080af 0x81a05bca0f103d) (w 0xdf206bc7d10022 0xc5c3c140e383fe 0x14c0938b5301f3 0x226426e413981aa))))))) (q (q (q (q (q (q (w 0x14c06a83168277 0x79c1958730827b 0x8c411788bb03ca 0x4f43c182ad09ba) (w 0x1409d81290256 0x16d433f819100a6 0x11c209dc13901aa 0x18a42fc85bb142e)) (q (w 0x1e0c35784410c4a 0x19fc15182ad114a 0x4f606a85b500a6 0x1bc4d386e7037d) (w 0xd4c09d807d00ee 0x1409c813d0d02 0xf94338406f8a7a 0xca4357875114be))) (q (q (w 0x1bc023834f00ef 0x1abc266413981aa 0x14c3dd85af08e2 0x1eec266413b81aa) (w 0x336209ec0d500a6 0x309c2f780050586 0x11c41c28a531aea 0x1a041a68053027a)) (q (w 0x1bc023813b0272 0x1dc1a841398d5e 0x35403780470272 0x1ce039855c80df) (w 0x11c04580851031 0x4e608a823480ef 0x10042fd8529080d 0x4f613e87a28277)))) (q (q (q (w 0x3320b7ca050d0d 0x961d983ab004a 0x1ada066c4ed13b9 0xbe40c3c11f0246) (w 0x6620c4cdef0dd6 0x16dc5c1418f831e 0xb0c0c441a7802a 0x3dc11b81d88313)) (q (w 0x2f8c48886570e4e 0x111c199866d1b76 0x274c6ed80eb01e6 0x190434c40f38666) (w 0x17942e386ab0afa 0x333a0dfc33b035f 0xc620ecc221060e 0x171c04c829d086a))) (q (q (w 0x7643df85e5035e 0x7961108655006e 0x104c47c8b2d18f1 0x7640f284350632) (w 0x179404c8507053a 0x1aac32a80370f7e 0x76600882210b8e 0x20bc1a085df10f9)) (q (w 0x76402385e50e7a 0x1aac32a80370f42 0x796106807283b3 0x3c441785150981) (w 0x195401b82210f42 0x6ec496814c83cf 0xdc3d081d9107a 0x6fc0f3c1e70caa))))) (q (q (q (q (w 0x32e41738cce837f 0x79c04c81bf0a2a 0x7dc02340998442 0x11c3558e60837f) (w 0x23f20f3c5150132 0x7c62e686ab0c72 0x3ad431d823b1749 0xfbc1f48d0d0af6)) (q (w 0x7de2f285cd0d56 0x7dc19f8503162d 0x195401b81f11112 0x26402381d90d56) (w 0x2a7c0ba409983ce 0x19dc6fa8b170876 0x1abc28788890cd6 0x2b1c1a94175838a))) (q (q (w 0x4241df83510c62 0x42633681bd167a 0xeea0ecc24f008d 0x192417641e7937a) (w 0x3f407482ee83e3 0x4c409b881883ef 0x83621c87d0840f 0x204a118cc89008d)) (q (w 0x11a11ac5290802 0x4c45c64087810e 0x2e82098c4b10022 0x5bc4e9423b8b66) (w 0x90608586e282df 0x11a122c5cb008d 0x14dc689424b8496 0x361c1a8424f8a72)))) (q (q (q (w 0x102458742539286 0x24c413cc6a504e3 0xb447042918c5e 0xa4e44c80bb005b) (w 0x46e27484f10235 0xa663ba81bb0f0d 0xa760db81bd0f45 0x64a150c3b90a55)) (q (w 0x8d2080c16d0202 0x2a1c34e416d8702 0x3405d8152846b 0xaae0518bf8801b) (w 0x22f2168c5150d75 0x14c41e942e38b92 0xc340a443018a5a 0x11c25383750602))) (q (q (w 0x363a0a4c13f15e2 0xc5e2f0830196b2 0x12641b0837d1842 0xd9c628876106c2) (w 0xdfc0a4433d95e2 0x1fc3b483691656 0x16ec39685c9008e 0x1bcc40c8361067a)) (q (w 0x3b641df41498ea6 0x6164d98d9d030a 0x1ad423484490e5d 0xe240c287cb179a) (w 0xf542a883af07fa 0x1fc0a4875506fa 0x16ec023872d0ed2 0x1d2419e85ad0b92)))))) (q (q (q (q (q (w 0x14f41b0836906ae 0xe1459541498ea6 0x2064023872d0ed2 0xda42e385c90b76) (w 0xc5c3b0418586c2 0xd9c2e38c511842 0x3a1218bc36115e2 0x2fc43b08b59030a)) (q (w 0x1f220c2c3610ea6 0x5243b38185062e 0x12641be433d86c2 0x1d5400387c90b8e) (w 0xd840a48767067a 0x11c62683ae8293 0x2bd41bf80211656 0x2bc41b483670b4e))) (q (q (w 0x5243b8836103ba 0xcfe3698476867b 0x2bc462883010ec1 0xd8461085e106ce) (w 0x238c4c143018b5a 0x1dc4180875509da 0x16b462887610292 0xdf2180c36715e2)) (q (w 0xd842e38499062e 0x3124194806c862f 0x3c4396434189da 0x77c276834108d6) (w 0x11c5e68e328683 0x1f2c437872d0ea6 0x5243b88af106ce 0x1d541a0875506c2)))) (q (q (q (w 0x5243b88af106d2 0x317c3b3434586c2 0xc042dd833d0ca6 0x20640a487710ea6) (w 0x343c362433d862e 0xbc407380ed0e1a 0x139c19483bf0e4e 0x36b44c18d8f09de)) (q (w 0xd821a5c0e50cda 0xd2a1c0c34516b2 0xcf43b481df0bc2 0x1dc418087530e5a) (w 0xda457883610292 0x3a221a5c74906ae 0x77c57882ef062e 0x19bc49a439786c2))) (q (q (w 0x1b143af83bf09ce 0x10ac1cb80e701da 0x2cac2a883830712 0xd2c61085c9008e) (w 0x394396833d0ed2 0x1d4c1b483570e92 0xc5c40c81490ee2 0x224a19ec30106c2)) (q (w 0x1514579434b8702 0x15141d943818aa2 0xaf41248069029a 0xe061c080470b92) (w 0x840ee8af10696 0xc041b0875315ea 0xd2e0a4877106d2 0x1a220eec1dd0701))))) (q (q (q (q (w 0x17242be85e116b2 0xe0414183968703 0x2bd4010834b03ba 0xc04578836906ce) (w 0x1dc41b083450ea6 0xd8419e872d0292 0x5240dd877083bb 0xbba0a4c3610e5a)) (q (w 0x3940688073061a 0xe240a48af3156e 0x1da4023813f1656 0x1f2c73e886f0e5a) (w 0xd5c1b3874903ba 0x1d4c0ef8af106d2 0x1ce18b881906c2 0x16020a4c7611b1a))) (q (q (w 0x1cc1b385e504be 0x1cc255888101ca 0x315406c41dd8ec2 0x7743b380530fa2) (w 0xf3c1e4807306ce 0x7763b081490786 0x75c3b380531031 0x1d8403981dd073e)) (q (w 0x13e20ebc14906ca 0x14c3e881dd8d56 0x5241e183c9079e 0xb8c06c41df8ec2) (w 0xd9c02987d103be 0xf0c1e783c900e6 0x1d9a06cc7610292 0x1cc3b080d902a2)))) (q (q (q (w 0x1da407381e483bf 0x17740f185ad15e6 0x17942c08609008e 0xd5c1b3874905c6) (w 0x339c3b881bb00e6 0x1dbc0ef80d90ece 0x391c039876103ae 0x5241e183cf0792)) (q (w 0x75e5af8cda81b3 0x5220c8c0c50321 0x19ec0ac4149803a 0x77e29c8c4a82b3) (w 0x93a0f2c4710d9d 0xa7414c424f8a66 0x8fe0e6823e84bf 0x136214cc1cd1765))) (q (q (w 0x36ec062429d8782 0xc062e88db485c7 0x31218bc0730c95 0x174c493433d963a) (w 0xd2e2e889be868b 0x37721b0cddb0189 0x7343b943818cda 0xc6634a8318872f)) (q (w 0xdb209dc38b0275 0x3bc013436d8b5e 0x3be1828046804f 0x11a15cc2b9008d) (w 0x172402341ef83de 0xe2e2df8046860b 0x11a15ec2bd008d 0x23c02342b38566))))))))) (q (q (q (q (q (q (q (q (w 0x2360468046811f 0x11a045c08b008d 0x8540234085810a 0x85e10b8046842b) (w 0x11a10cc219008d 0x7e402341f383e6 0xbfe17f804683f3 0x11a00bc017008d)) (q (w 0x9240234247848e 0x9261108978808f 0xc32100c2210401 0x884048430d8442) (w 0xc1e11083068123 0xfd2110c2210611 0xb2402843098ba2 0xbdc4998403075b))) (q (q (w 0xaa44ed8ad7057e 0x1d241058b230456 0x16040f1875301aa 0x1d542ee8769060a) (w 0x16b42e3881901b2 0xd9c03985e50af6 0x26040f640d98ec2 0xeee3b480d90773)) (q (w 0x14ec68984ed0169 0xf0c1b183570e92 0x2d606c83c9079e 0x15a41e0c4e31305) (w 0x11040e585e10c26 0xab40f180210b02 0x130c3de8b230a66 0x1cc1b380b50ede)))) (q (q (q (w 0x1d542d680d90776 0x82c3a985c71032 0x24ec18285bb0ed2 0xc142dd87690416) (w 0x21c470c81448043 0xd5c3a4853b1a26 0xf3c1e1836301b2 0x40c23a41458792)) (q (w 0x1da2081c8f5094e 0xeee18285bb1a9a 0xc5c23a84a70ee1 0x16042f0898309c6) (w 0xe7c3b78b2303c6 0x1d4c3b480210776 0x1cc1b383050b76 0x1d52010c36501b2))) (q (q (w 0x78c2bf43bb934a 0x1dbc03983671646 0x51405a43cb8042 0x1d546a6839e816b) (w 0x2d603983cb016a 0x169c2d0829b0491 0x841b183670ca6 0x1da405a8752828b)) (q (w 0x6fc2bf40b5828a 0xd9c039835f028b 0x78c049429b81b2 0x31b42bf80938bc2) (w 0xf241e7829b0eaa 0x1cc010814501b2 0x40c1dd43cb86ce 0xf2c3b8853b0ede))))) (q (q (q (q (w 0x1cc1b380b5028a 0xf241b2836301b2 0x8cc0c440b58042 0x40c2528755023a) (w 0x16d43b481450ca6 0x14ec3b787530b5e 0xd9c1ab8771049e 0xf0c1b2836300e6)) (q (w 0xa6a081c0210792 0x266c46842338042 0x17840f1898309c6 0x8cc3aa8c6d0afe) (w 0x40c1e483cf06ca 0x1cc010814501b2 0x2d605a8afb06ce 0x17840a28e7701b1))) (q (q (w 0x8403983670af6 0xc5c4c180d88207 0x178413d81030402 0x1bcc2bd857f1a26) (w 0x1cc1b380b51032 0xf241e783c301b2 0x9ec10040218042 0x199a05ac57b0afe)) (q (w 0x40e32884b101de 0x362119c3050afd 0xccc631424f8666 0x8ec3158b710a42) (w 0x294c1c28aa10416 0xb7a11dc2c30b5e 0x15ea13dcd051292 0x1cc18282330126)))) (q (q (q (w 0x1cb2049c0d906ce 0x1cb40104233827e 0x270214dc767027e 0x1a2434284e30c5e) (w 0x9ec0f185810bc2 0x1d241ab823a84f7 0x1cc05a85bb0ed2 0x364049875306ce)) (q (w 0x30f43b840938536 0x1dc2049c0730126 0xe7c3b384b518be 0x4fc396836508f2) (w 0x36404980730222 0x8ee18281448127 0x1d9a14dc36700e6 0x1d54010831780ae))) (q (q (w 0xa3a1b1c2330126 0xf241b187710042 0x24c11983c3079e 0x91425c8dfe8127) (w 0x196418b423381de 0x1d541228b7f051f 0x1cb40398365146e 0x20641198771027e)) (q (w 0x1d5218bc0d90126 0x1d9c3b88753175e 0x1da425884b9096e 0xd8e04988190022) (w 0xd9c03980b50605 0xf0e18b80931032 0x1cc18b83670169 0x1dc451b8755051e)))))) (q (q (q (q (q (w 0x1cc1e186690d62 0x24c40c872d06ca 0x20642e38363027e 0x93c4e940938126) (w 0x24c3b780f1016b 0xd9c039827a849f 0xccc127875508a2 0xe04180424f81b2)) (q (w 0xb7c13783e3058a 0x39409089cd05b6 0x1cc199850908fa 0x19b42ad427b81b2) (w 0xc142bd428f8eba 0xa3c137826b0c36 0x363c2f083e3089a 0xd5c05a83331222))) (q (q (w 0x14f406c836700e6 0x2064049876f0ea6 0x93c3b3827b0966 0x24c4c7876e816b) (w 0x36405a87710666 0x364049876f0776 0x24c507876e816b 0x8ec00887690ea6)) (q (w 0x93e05a836700e6 0x2062135c0b50535 0x76c2bf424f849e 0xd9c03980210b8e) (w 0x93e12787671032 0x1d5439f8b150475 0xd440a6832d04fa 0x1cc3a4835706a6)))) (q (q (q (w 0x48c06c80b506ce 0x9be049876f05fa 0x8ea13dc3671a7d 0x17e413d87690416) (w 0x2d41b38073150a 0x9be137820301b2 0x8ea02acac700a9 0x1dbc1b3807300fe)) (q (w 0x1d4c13780b50126 0x240c278815284df 0xa4213dc1230282 0xbe417e82c9051a) (w 0x378c204827b02ee 0x1d4c3368871150a 0x24c3b7874906ae 0x14f423f80d9049e))) (q (q (w 0x9f43aa417784de 0x820bbc0b502ee 0x2d4049830d0c9e 0x1d54135824f0caa) (w 0x17840f080cc84d7 0x840ed83410b02 0x1dc406c836700e6 0x9ac049876f02ee)) (q (w 0x1cc4bb857a8043 0x13b404085ad06ce 0x1d9c12780070ee2 0x11ea066c0d90042) (w 0x15fc0ed83650782 0x3942ee85bb0bc2 0x1d4c5078cc90ed2 0x1d9c06687550476))))) (q (q (q (q (w 0x24c3b780b50042 0x8606c807306ce 0x1ce23f806f08e5 0x214a066c3050c45) (w 0x330a06cc85b0022 0x76e2a6854b0a4a 0x78615c82b304c5 0x4b4375800303d5)) (q (w 0xcac19886c30d7e 0x84416d82dd19b6 0xb0c17b81d505f2 0x179c1ba858284d7) (w 0xee01d820084df 0x1e7a13dcd8f108d 0x207a147c7ad00a6 0x3ec010429180a6))) (q (q (w 0x4cc09780208537 0xc5e0fc8046858b 0xe7a081c2450205 0x7e4509434186f6) (w 0x21420fcc38b0ae6 0xa346d343579cf2 0x4440aa866886c7 0xbba04dc3030136)) (q (w 0xc1c1224155837e 0x2eda1b2cc531712 0x442288b8b00b6 0x3a40aa43678ca2) (w 0x21c2af415585fe 0x5a21bac16302ce 0x4cc66e855f011a 0x4ce07781c106ea)))) (q (q (q (w 0xdd60ec8e250495 0x21c12282b903b1 0x964008821f01de 0x91415c8246843f) (w 0x92e122824a8777 0x87e077821f0775 0x93a1ddc2450cc5 0xb340748263042a)) (q (w 0x19543e0811705de 0x3cc06243c181de 0x212c40383c101e7 0x4cc25b8831027e) (w 0x21c125421f843e 0x3bc32a81f7049e 0xa8c6c2424b843e 0x3140778245048e))) (q (q (w 0x87c09984b71062 0x366c062421f8496 0x4cc25b8831037e 0x87e10f813383c6) (w 0x234099824506e9 0x3bc008821f001e 0x4ce0168952801f 0x4a469989c308d1)) (q (w 0x111c1b08a6f046e 0x87e10585b310ca 0x6d40e38c410f0d 0x15d4519424b82c6) (w 0x12dc088824b023a 0x212c181821f1062 0x2124411800f027e 0x78c0d7421f8022))))))) (q (q (q (q (q (q (w 0xb6c16e88510652 0x35ea0d7c2c313aa 0x3c10f824b8022 0x260c674834a801f) (w 0xe1443284811a42 0x4ec040866d1046 0x11cc428884b100e 0x22dc23f800f109e)) (q (w 0x318a09dc00f109e 0x19b4573832f0d02 0x201c55c421f8586 0x213c23f847310a2) (w 0x612127c13b001e 0x5140fb85711a82 0xe2c0fc82ff037e 0x8ba0a2c1110ae6))) (q (q (w 0x16d403e82ad0366 0x22cc66e896a80fb 0x29c5878439050a 0x1f43c384951a26) (w 0xca419681c107ce 0x14a42fc8145124a 0x1a9c3528de30a36 0x20c4411824f0222)) (q (w 0x2124336884b100e 0x11fc23988510276 0x296203ec00f109e 0x98c19484e30382) (w 0xc2414283810d06 0xb04164840b04fe 0x45c293879b077e 0x1f0440386a71bc6)))) (q (q (q (w 0x4ec42485731096 0x2042d6866d05c6 0x214403e84470b9e 0x11fc007884f08e6) (w 0x2f8c10f8cd6828b 0x5140048343099e 0x201c03e84470b9e 0x214409d866d1096)) (q (w 0x3c427847f08e6 0xc401788d08013 0x12242018486801f 0xc66d48b14805f) (w 0x52203ec3e30601 0x76209dc0130032 0x85402c826303de 0x5263208c50828b))) (q (q (w 0x6161c582171ba9 0x5400d801f02ed 0x32da0bbc50b09f6 0x7842bd8c511976) (w 0x234c444831b0c82 0xc142f2867f0276 0xc6472f8c508367 0x19fc09d8305037e)) (q (w 0x7be02182008277 0x179421b421f9402 0x1ec0db8ab2849f 0x11040b2878f08ae) (w 0x160a13fc4250876 0x216216ec305037e 0x6c05a4309941e 0x91a18cc015003e))))) (q (q (q (q (w 0x540104145828a 0x65200ac01f0036 0x291c00a401f993a 0x65625388cd013a) (w 0x27604e85350029 0xc6e0f985e91511 0xdd62f981f30af9 0x21e043808d0169)) (q (w 0x2d617f81bf0bb5 0x9aa1c0c0091079 0x921e0c2c316be 0xc9a012c0eb08c6) (w 0x3940c740eb9c12 0x2574624846b0652 0xf1a0c7c4ed06d2 0x23401043c38992))) (q (q (w 0x1b44159814503b2 0x7dc18281170b82 0x2162046c1bf05fe 0xbfc02e43c78ada) (w 0xf3e05380148797 0x15f41b4864900d9 0xf4e2f0806d8b06 0x2fe4f18369017d)) (q (w 0x1e8a1e9c32907a5 0x21c0b343d78702 0x5a4097808682cf 0xb34175412f82c6) (w 0xf6e4d283c685d7 0xbc21f2c1cd1699 0x26e21f4c11314ee 0x1f1c6ac43f5859a)))) (q (q (q (w 0x50c375885c87fb 0x8ba0a1c71f030e 0xdc4234418793f2 0x13b438c8c4886e3) (w 0x10c4213803e87ff 0xffc1a68b930a9a 0x1afc20587350eb6 0x2f5c2768ac10e06)) (q (w 0x1cfc08f8bd8807f 0xfa1ffc0050d82 0x19fc62182ad054a 0x366a01fc4ed15b6) (w 0x3ac5ec42938526 0x3ae0dd82c316be 0x2752156c07b0e11 0xa0c17842938526))) (q (q (w 0x274c19580ea8803 0x11a075c1bb062a 0x82023c1bf060a 0x4e00e80130032) (w 0x5200cc1b90485 0x47c2ae401d87f6 0x1b2c0dd8ab715ee 0xc342ff42438586)) (q (w 0x24a205c655080f 0x381c5744093821e 0x10360e68c2e821f 0x114425581111795) (w 0xccc60a88508823 0xd4c4ed8d868827 0x18bc02a441d86a2 0xdbc1a982a71be2)))))) (q (q (q (q (q (w 0xd441c9832b19b6 0xefc012841d1c12 0x1c742a683591532 0x11fc59a8b330dda) (w 0x2b342928359000a 0x149423f800c86df 0xdbe566836f0a7e 0xe4e58d8acb06a5)) (q (w 0xd54133893105b1 0x152c21383930662 0x2b941aac3591532 0x1521acc00506de) (w 0xb3c1b7cb130212 0x37c2167c66d1332 0x4b2068c9a701a2 0x1b6c068c0d10006))) (q (q (w 0x1afc12b89d90dd6 0xd44568832b04af 0xb0c17c8353052a 0x33fc6fb88c5009a) (w 0x149441a800508fe 0xf3c065404d8a3e 0x23c15e840d079f 0x15346f384250f06)) (q (w 0xb3c41d895f009a 0x7042928835000a 0x25fc6b8404d8f3e 0x20d416782ab1076) (w 0xaf404781cd0196 0x109c27187830026 0x152c2a48425085e 0x141ac879f009a)))) (q (q (q (w 0x1d40028188809b 0x2652155c0f1029a 0x2e5c0538439057a 0xf54462801500d2) (w 0x20d441d8cff12be 0x20d415742cf8ffe 0x107615583598ffe 0xf3e0e18c2f079d)) (q (w 0x1a40a589ab14b9 0x1e0c59a82bd079e 0x1534212842f0856 0x107441d82cf12be) (w 0x1ffc41a85250a3e 0x13da167c04d0556 0x33dc3ff8835055e 0xb3c2a584270a92))) (q (q (w 0x336a026c04d0556 0x2ccc1a9835115a2 0x209c3fd854d09d6 0x1b641618c5c8557) (w 0x209c3fd847f166a 0x107615e83ce859f 0x10b43c08431811e 0x264c416895f059e)) (q (w 0xaac29f87c3084a 0x95460442ab8f3a 0x2b9c2a58cf70726 0x23c15e840c84ab) (w 0xfec21480150f02 0x13b4416895f04aa 0x1e74155854b0a92 0xaae54c88270ff6))))) (q (q (q (q (w 0x2cd41ae871306e1 0x209c3fd854d09d6 0x12a167c52501e2 0x209c29282cf0a7e) (w 0x10743c0404b81e2 0x1fec12a842912be 0x20b42a58425104e 0x9c024804b13de)) (q (w 0x3c4436814d00d2 0x13440f8a990556 0x12621c8014804f 0x12e15e8c2f079e) (w 0xf04691861d13a5 0x24ec02786a903aa 0x2b9c16182f9034a 0x13623f8acd0a82))) (q (q (w 0x2b34026894f0019 0x12a006c02708fe 0x13e047804d92be 0x6f45bf8781105a) (w 0x1ae212ac79d036a 0x75436b846b001e 0xb0c00280bb18ba 0x3412a42ab8f86)) (q (w 0x3601381bb004e 0xa4c047804d1075 0x1e7c0da81bd0f06 0x9c0dd800d004e) (w 0x9e1ba8b06801b 0x1794026c3eb18a1 0x1aa212ac5ad15aa 0x2b4414683530a82)))) (q (q (q (w 0xcac12a85851b4e 0x274c0f1826d0652 0xaac0ea81a509c6 0x2b345bf893b0176) (w 0x68a12ac00d08fe 0x2f6418a812307fe 0x68e12a80f10376 0x20ec4528cbf004d)) (q (w 0x1ffc55c80130ae6 0x20cc3298573030a 0x16b40d1881f0b5e 0x94430400d801a) (w 0x15041298cc2804b 0x9466141a38a4a 0x13ac27285fb1472 0xd5457385450d52))) (q (q (w 0x94c1df40258346 0x94e28f842b0a86 0x2574140803b0469 0xee34e81990c82) (w 0xe242528d33164d 0x15140ad423586fe 0x1aa41128355068a 0x24ec0d181a5004a)) (q (w 0x11fc2a78e19159a 0x13ac272800d000a 0x153c23f82aa804b 0x11a2012c00d004a) (w 0x75443b8cdb1cc6 0x386459c81a30446 0x209c002847f09d6 0x88c05d8bac82b7)))))))) (q (q (q (q (q (q (w 0x2ce43e181a39c32 0x94002882702b6 0x2b340d14025801a 0x3bc098816682b7) (w 0x59e0e081350962 0x21c112c1c118c1 0x95607781318262 0x2352140c3a31985)) (q (w 0xca419888e7003a 0x12e0e1804a803b 0x3b5c43d42ab80d2 0x38ec00e42cf88be) (w 0x2ad414283290656 0x13d200ec3510026 0x97c72480150c0e 0xb3c3d3895f003a))) (q (q (w 0x2ad462984b10a7a 0x1400982c30d56 0x9143558ab50566 0x6ec038401d8026) (w 0x149406f40718662 0xb0c43d80710502 0x21b408f80f100be 0x205c42d882b0376)) (q (w 0x138c27284eb003a 0x235421381da80e3 0x274c198805f1b0e 0x17942b9802681bf) (w 0x347442b80130716 0x205c42d80df050a 0x138c27284eb003a 0xd4416b81a4804f)))) (q (q (q (w 0x9e038847f004e 0x6d40de804f0f19 0x13c013882a809f 0x13ac00e80710f56) (w 0x1e3200ec4e309ca 0x9e35a814d0556 0x17ec354407192be 0x191434e40df8a4a)) (q (w 0x6ec02787aa83b7 0x10bc218878c809f 0x19041ba42ab884a 0x17b42f2869d160e) (w 0x244c00a42cf8026 0x18a431086410c0e 0x10e457a878c85af 0x257c3e88607019a))) (q (q (w 0xc142f282cf0566 0x2a2c67f83d507ba 0x216c33f885701be 0x30543d5882b102e) (w 0xd16271801d1072 0x65e67f8525032d 0xe5465389a10949 0x257c55587d11616)) (q (w 0x2a2c0cb83d50ca6 0x205c42d867f068a 0x1eac41581bb08a2 0xd1600e8839182a) (w 0xd5640b885b032d 0xd7641588ed0f19 0x2b12144c289161d 0x1294628857b0086))))) (q (q (q (q (w 0xd4443586390c82 0xacc3038623187e 0x16b422882cf0bca 0xb3e4af87d11556) (w 0x1b34329820302d5 0x2aac3e882cf072a 0x1eac0dd845112be 0xd141ea85ad182a)) (q (w 0x5ae271801d1072 0xd52167c29d0fa1 0x19fc415816b1516 0x20e460a87ab0376) (w 0x181c2fb416b803a 0x65c1ea895f002a 0x1441a81bb1516 0x26240528cfb0566))) (q (q (w 0x1aac1228661156a 0x7433f84e308fe 0x76009816b0ca2 0x11da052c24518a5) (w 0x11fc3d58cf90216 0x138c4c8816b88a2 0x7443184ed1072 0xd161c5857c832f)) (q (w 0x6b600981ad0efd 0x29cc3d684b10261 0xd5627683588263 0xd543cf8cfb04a9) (w 0x65c271847f035a 0x66c2c1425589da 0x66e15c85e903e6 0x14e429b83d50029)))) (q (q (q (w 0x32406f8a8b19fe 0x217c40d84e308be 0x326009801110b2 0x32441d80df0501) (w 0x216442f881b0376 0x954098882d0022 0xb3a00ec01d032e 0x42c3d240c981ba)) (q (w 0x65e279801c8263 0x218c42b895f0191 0x39a41fc41f3832e 0x146c1ae8aab012e) (w 0x65c43181bb09c6 0x108c02d8090812f 0x2bc21c8607079e 0x35c408780c1056a))) (q (q (w 0xd742b5801312be 0x218c0dd813f09c6 0x740cb882b012e 0x33fc1ee855080b7) (w 0x16c28f853f0a4a 0x216c00e882b0b66 0x7cc22f8197102e 0x16ec2f2870a80b7)) (q (w 0x3c45ff40978ae6 0x16e00e805b1072 0x65c4318c151071 0x82087c05b0f56) (w 0x8020f9c0c30532 0x177401d8043068e 0x218c0e08e790bca 0x7427180e508be)))))) (q (q (q (q (w 0x43c02d87ab032e 0x78c1b489e68077 0x218c73c85e50bba 0x215c01d810f032e) (w 0x15ea01dc01d1a9a 0x22243208c5103de 0x96402dc5c70bca 0x138c42c86ab156a)) (q (w 0xec0088197003a 0x353400e403b8026 0x12a4667401d8076 0x221201dc365060e) (w 0x1aac02d410f8962 0x6b4379883080b7 0x239a0cbc01d09c6 0x181c47d41ad9c6e))) (q (q (w 0xacc4af81ad002a 0x2ad412c805b048a 0x2920d6c0130d56 0x6b43d184b100b6) (w 0x4c3558ab504b2 0x740cb84e30de6 0x2e44d287a2835b 0x65e00e8197035a)) (q (w 0x740cb824b0205 0x62c0ca41038de6 0x62e65e84970d5e 0x1f4400f86390de9) (w 0x14cc2b0843b086a 0x213c41c84a70b0a 0x362a00fc103003a 0x7c42b853317aa)))) (q (q (q (w 0x20e4253845109c6 0x4c081801d109e 0x1bf46708014803f 0x19dc3578533038a) (w 0x138c0cac6af1112 0x65e081801d109e 0x218c00f89a50f55 0xd2200fc103032e)) (q (w 0x65e22b8ea70c72 0x60467189d510c5 0x347c56481ab01ca 0x34c40338a3b16de) (w 0x15942ce8197002a 0x12bc299853b026a 0x7c0c0c013039e 0x74081884f09c6))) (q (w 0x7e35781b2803b 0xb5a081c1e31cf1 0x1e7a0d6c8890bca 0x7e401041ef91de) (w 0x92e228865317d6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,67),(3,123703179010133),(4,123155570753623),(5,1108005919353659542),(6,7933054781343073214504),(7,4630945797),(8,2040039),(9,163),(10,14631420108),(11,136901613223976),(12,436889297707237393),(13,119860593524871),(14,118205553811509),(15,1139534415548547112),(16,9798992004),(18,64987584768766307017072693),(19,614084150370264976095457779732),(20,116556286443604),(21,2951623180726640427013),(22,3099219650765100589062),(23,47834259382294),(24,1819512526862622758),(25,123709555384467),(27,117658012811350),(29,9335174015811949338665),(31,563003285439914025),(34,138548733771828),(35,792724803009544232),(36,119860794851473),(37,119856499327016),(38,9335115478367206867108),(39,76473708644025752329977889),(40,20106825046182141024662782306301583384),(41,139102516093015),(42,36876148469225535628967952),(43,6510272597),(45,9335174018562070585385),(46,963871485595402292),(47,3959857172),(48,139104932757556),(49,40133852299271),(50,1121515618521759816),(51,69823768085940995202687029),(53,391835709717291015),(54,71335183493280218613456948),(55,9335065928869056536649),(56,5132063712967548517523778152112148),(57,1139477232621379657),(59,9150242665829321605160),(60,22541666271249),(62,490943490566766636),(64,66527433515093),(66,79723788034088),(67,689131016530862120),(69,79723788017704),(70,89070709932072),(71,84122371432488),(72,684622468900487209),(73,959350843269857414),(75,1139537705022431257),(76,139104932773974),(77,9445854480808056922164),(78,77379554494590914934702240),(80,1765453937969848326),(82,1139547609419669544),(85,9298172444576438665340),(88,1108007568621101203),(90,139098488995880),(91,7821883405848862335001),(92,138555176222816),(93,434183),(94,123709488275604),(95,8560027909265772159036),(96,990910129816895621),(97,828746454008995975),(98,8322211925),(99,8228184702363708260488),(100,9150625511935057764472),(102,1071986467646341160),(104,540416921131019244860352932539134466252806),(106,16979255381),(107,981897982155620454),(108,8053940326),(109,9076843046387410067581),(110,15503909071),(111,6913007695),(113,954875284410376244),(116,12013690932),(117,32040334685952308592975892),(119,136901614051368),(121,3911101603527679975448),(122,8389451823),(123,2535563671855190409825249164050436),(124,1139534415010627600),(126,84122639949876),(128,990895282853142580),(129,16980434981),(130,117107988783156),(132,4612163453319438155793),(134,477437642104176665),(135,139104932782233),(136,117108257234996),(137,10000310324),(139,10268876852),(140,382846104057880593),(141,37782843005097485424828482),(144,68725651185684),(146,15089819494548771119112),(151,65288783381669163500478504),(152,1035945022283628568),(153,25389656059900033748869126),(156,118211795861637),(157,77380587503247444964442152),(158,7933059301985063698456),(161,257511477366028790703314886677),(162,4705979597358883394684320961953832),(164,139105067139236),(167,1139511872741122100),(168,1139528917520515124),(169,32039928803546089866297350),(170,689132116713570344),(171,1117016417612955768),(172,120960977658043),(173,297266715216199684),(178,1135026966690889852),(179,1121514514983329832),(181,9150575970689754267672),(182,544757998046261052911060115529),(183,65289853517990025115435061),(185,9076798001593970188423),(186,139103322161238),(187,1139534415615680718),(188,679974),(189,760197116387251360944150667274599252473006454566304292870),(190,262474118076961819944848523270),(191,1013427027905290373),(192,74961702841850303920144437),(193,8744716073670656098356),(194,1108012517094187048),(195,468400752277372933),(196,3136243759245772922884),(197,139103322169557),(198,2211045117894827650794531774988308),(199,623989487468036862131703652437),(200,68177841971287),(202,139103322210519),(203,1013430327178879126),(205,1044951674400383016),(206,37782842955530948468539417),(207,9445746394417000456352),(208,118209446576275),(209,3911007010341641142276),(210,387356300755107864),(211,1044954974143152261),(212,477405752508727300),(214,77380587552793638674497711),(215,1121519458960449556),(217,9445872500154838974504),(223,11073388584),(232,8301827550826086908040),(233,38552297659139910989105121091797458996),(234,47284704682005),(235,14905446649746761883698),(236,8560118009300698333224),(237,1139540462862303411),(238,139104932765748),(239,118761685901447),(240,102266460979240),(242,1139537163924963430),(243,20771662150579937045698481177191890988),(245,1315075283132653572),(246,8191327264452173946921),(247,9298113859840010592280),(248,1022420481855356980),(249,6789090952341408071825),(250,999896434793955470),(251,828752501658509364),(252,127007888285736),(253,3837359664329499680776),(254,11611185204),(255,11074052148),(256,774709854475821097),(259,9150553418602596302968),(262,9150566960191360868472),(263,57181517266991),(265,10847144907794660253702),(266,96218475716648),(267,127005338427432),(268,127004801294376),(270,972895731307413637),(271,5192923326320742487819635126607913),(272,136351857418281),(273,4026966057),(274,972895729361297544),(276,7933059319581545537686),(280,1121531561642491944),(281,136904298405928),(282,22473063349347429993668871962644725362668817932306),(283,56630687973383),(284,74357719601440902302318798),(285,124257967702056),(286,6509895697),(287,972861642219069573),(288,1013427026496077977),(289,32040113216937033021595673),(290,16712015912),(291,8560118009300832780328),(292,95668719894569),(293,8523395679382884466728),(294,1139533865390080096),(295,9335124485016370446388),(296,17614339913353813084020371238259146758),(297,2150175607069675368420030451982377),(299,1182056563623651305552149651950444036686536710),(301,52232909922372),(303,123155504037921),(304,56630687637529),(305,102266259734690),(306,954831848600141849),(309,262474421341578510766377861144),(311,127557644689572),(312,4095636603756207259692),(313,262472003526832780652107153414),(314,9298154425771694202933),(316,4501464973377817395244),(317,1135024761089998908),(318,123709488275508),(319,343045504181268228520716421707341400449049),(321,14295408692),(324,4095636594410358448172),(325,20771337580031890126993015319470374932),(327,5608368711287790272536),(328,1139477232017375304),(329,68725114314776),(330,368672),(332,828746454143213701),(333,84122639843460),(334,127008224485581),(335,16040583354),(336,12913153249393488019533),(341,614084151587961785482144718888),(342,1480779323962796200058800211902473),(343,4612163453318632742937),(344,8117540287059971874949),(345,11879702568),(347,12684369945),(350,11879456808),(351,7382818857),(354,10268893316),(355,53332488618009),(358,12550823988),(360,139103053660244),(361,2535563675180437709831041964359746),(362,563007133328154632),(366,129755525840936),(368,990909028627644563),(369,67076048461901),(370,5839044630),(371,103916265316404),(372,101715899752500),(373,846779546632224820),(374,846777896961998900),(375,828760198978109492),(376,846774597487591476),(377,846777896022474804),(381,74357129228999522687541286),(383,101715093651496),(384,490934144717930540),(385,136901614051380),(386,1908776),(387,101715026550825),(388,76170812696489731849265177),(389,136351858229301),(390,136351858229289),(392,4094124070),(394,29139205824517),(395,8560081975004242157608),(396,119860593524789),(397,15503564840),(398,1139537713949221070),(399,8302034751048126161056),(400,12685107252),(401,9076770979996205965462),(402,139100906020916),(403,17614360195764927892965315670062587908),(412,37480611392548597437677612),(413,16980090932),(414,50033618231368),(415,8117540287063796449333),(416,968391028141760564),(417,8187715631),(418,1062976520820391976),(420,137454054760658),(421,4021795574921199894572),(427,1040454670231765088),(429,102266460979345),(431,1044903839536947253),(432,5839167567),(433,274854729018971232707811794950),(435,9187451444438664134793),(438,37783396474979188747083820),(439,20771662150583563675529319932722741280),(441,97926828689894800309157892),(442,1139538264241578024),(443,15503564852),(444,103915527094324),(446,116561924366468),(448,123159664861280),(453,15638257704),(454,262472608211103519600257024025),(455,12027664488512367419398),(456,1013430326977044532),(459,534853873785703163543575216273),(462,1139535514053419196),(463,968391031027605556),(464,1153045214564941969),(465,15089819498399343575065),(466,8264605268565895225369),(467,9334737104521325355032),(468,1010191112170163810792387452994),(470,20106825046182141024631257108909989912),(474,1567320846489067599),(475,8486511133005321674777),(476,7969961782490008707113),(477,1153058410314793000),(478,7305658334849832984711),(479,15053020595190753755202),(481,53882311630898),(482,1139514621251829812),(483,126458937704550),(484,932334193106534532),(485,963854438668599336),(486,8389255239),(488,14647097636781151133702),(489,70123748560647611488903220),(491,123159664394264),(492,70125704383946569150660660),(493,8486515639903349809177),(495,35559384450921377806391223403820687385),(496,614083547383455043128749334581),(498,8117490733720175542417),(499,986405429000274068),(500,8117414167029421744180),(502,127558851764311),(504,1022420481855488052),(506,9076816018191838306356),(510,31435465893736024822325253),(511,14942299595599513698308),(512,959370086669647924),(515,9335169511112810332201),(517,9335011851588667342889),(518,923334690903040136),(519,1022418281489924148),(520,968391031631585332),(521,67707778957721768603131957),(522,8523368657784918974599),(523,1139529467276443700),(524,14429610036),(527,8486515701484524347494),(528,2535563674575974777506829355810888),(539,8781713155605829156916),(542,1013431976446238865),(543,138552828133500),(545,68723033874452),(557,138546787024920),(568,1139537163924217958),(569,1139533865389334624),(577,7859141735599918301236),(581,963886876610691097),(583,569517405508717460693048934452),(586,7859236316688711581841),(587,139103322153148),(591,8302025742199402209332),(593,8117522263867718369428),(598,1121520016703037492),(610,990910129816936500),(613,3837386685926860988438),(618,15503827140),(621,56631359103017),(622,16980385844),(624,1153051262549614759),(633,8389042217),(642,120411020501140),(648,32988906004525),(654,56630687899673),(669,123709488152729),(679,3579051196403711025177),(683,8191151596581063671950),(688,123709488275664),(694,139103657795686),(696,1112490274037334068),(699,8264825944947502260245),(709,743141223220813848),(717,8781650092566124806215),(718,68010194893611054185111712),(719,684629065969598488),(722,1071984270166769830),(725,9076838540037728886919),(734,1112492474402766900),(738,9113736524086650372148),(746,544994385696464934),(748,68722496839697),(749,1139511871801598004),(750,15839584452),(757,8560329703775375245365),(758,139100905914530),(762,9445872500154771898583),(773,72241804016977202249867404),(775,1139537705760907317),(776,433309843793433652415088869380),(778,1062973771168653364),(779,1044952223887433780),(792,1842040974185308206),(812,1121523864993734708),(813,1121518367436087446),(815,9482766002593492795444),(818,40878142403238240929875604352962658329),(824,1139534415615606868),(830,9298267022916855414939),(832,712723),(837,1062973770631782452),(838,623988277988702335302102024245),(839,127558516842548),(840,9150233644883486949449),(843,1117016417478754424),(858,40133852299281),(860,1769950938648330244),(862,959370085729984564),(864,1823994134176776196),(865,3318039),(867,8523359615945275932725),(868,990910679573217332),(869,238718270792998917),(872,102815344263220),(876,3252503),(878,1153060608666992819),(879,3350807),(880,8560172056894273388596),(886,3252517),(889,16711950551),(891,252559716987521837668862312452),(892,3350823),(893,1769972931565568044),(897,1819512527466643500),(898,1013427024415604872),(902,14647043593583743614985),(903,8781663611061588770958),(907,3318085),(909,1044962120431878238),(910,3252551),(911,468396903785209861),(913,307041169819187842248950251586),(917,27381252195),(922,3318097),(924,56630687899670),(925,463918596079820825),(931,3318111),(934,954842292349993001),(946,8389484597),(951,684627416702812184),(959,1121517267924459716),(965,8389492795),(986,50583239294995),(987,65289853454939626171441202),(990,3837251556495415623705),(1000,1117012568181407864),(1024,999919526551429270),(1030,1153060608667197628),(1031,68726725271643),(1032,11207893017),(1036,1116972980930379896),(1044,9261310487124506099878),(1062,120960776315013),(1074,56630956449865),(1076,1139548160517644476),(1080,1024094),(1083,770131),(1086,46733271146521),(1092,140754468946140),(1094,2619671858843062804484),(1098,1130524467246309524),(1100,434198),(1102,1121523864994226360),(1105,84122774044758),(1106,130306355986516),(1109,977347095474798616),(1110,977365239832772680),(1112,135255434059974),(1113,936832844864536709),(1116,8523395679932775022742),(1117,3099323249499515797510),(1126,9445746394417134674080),(1127,999883789940473998),(1128,3557064724),(1130,262470492037476332793191841836),(1131,999887088274006158),(1140,1139537157682937943),(1153,2150173131189781296628164591108116),(1154,1013428677710028948),(1160,8389361724),(1162,9187433413538822389784),(1163,8389361717),(1165,4543789646985258791548578461524104),(1168,414377898989232148),(1170,563008234383228988),(1172,53332153090118),(1173,70126036348732513641111590),(1177,770086),(1179,4990042280206309504203040901742740),(1181,434214),(1183,544992182982221832),(1185,3154452512),(1187,66801195282510481150058631),(1189,130304812490874),(1191,53332488609865),(1193,4026966052),(1198,14228693133),(1199,16980336855),(1205,999894785526513806),(1208,47834460635161),(1209,8560307153885360767068),(1210,130300517498972),(1211,15905824860),(1215,936844940499099784),(1217,8389492828),(1223,6510051353),(1224,68725986730009),(1234,68725181423641),(1235,1787965337157812228),(1236,8560307132444682453029),(1238,50583239548948),(1243,1237030),(1246,563017029335531597),(1250,46732801245209),(1255,563000536660877337),(1257,4026966036),(1258,8389042196),(1259,563003285439946777),(1260,1783483730447679532),(1261,57181517258799),(1269,1466406),(1273,1368114),(1277,1139548159443697837),(1286,40134322102279),(1287,463918595274252313),(1288,945853788350218387),(1289,1044959372659425413),(1296,972878684850667668),(1297,8191286718313780134033),(1303,8523409190731657134287),(1314,9445746394417134698656),(1316,8597155632980245651604),(1321,57181517570055),(1325,126451958226985),(1333,5192923324204827137582702210482237),(1334,127008023036070),(1335,463918595878494230),(1336,136904298922168),(1337,9298280511169976664088),(1340,1139540462862303355),(1341,8781650092566125265041),(1342,139104933036216),(1343,9335065929974743187604),(1346,1024110),(1348,15839584420),(1349,794715),(1354,204819),(1365,1117015317564457080),(1366,986405427121127564),(1368,6510272537),(1371,328785314934104086),(1372,68726322380853),(1374,8389484636),(1376,8389361723),(1377,9150580475938649784440),(1382,107),(1384,401455),(1385,1139548160517439581),(1386,1135033558257049705),(1387,57181517430825),(1388,3154378774),(1390,468430992672219143),(1391,382828510462550021),(1392,3837386691975651647561),(1395,770107),(1397,67076719501344),(1399,25389877416324768745963524),(1400,108312969494662),(1401,328785314934104084),(1403,22542136057863),(1405,5387052824449145184297),(1408,8188076111),(1409,901179),(1411,9335115471767049961634),(1413,127008023109777),(1415,4095636594410358423596),(1416,139103052759112),(1417,8389091360),(1418,1819512527466668073),(1420,12684599388),(1423,1139540462862303419),(1425,463910896545333273),(1429,4464440867097980248089),(1430,140754468438203),(1432,887266306096152584),(1436,46732801286149),(1442,68722496970784),(1449,40133852315665),(1453,5838905369),(1455,6912622639),(1456,17614360195764927892965315670062546948),(1463,15436669071),(1464,5838782483),(1470,9335065929974743072916),(1471,68725986992181),(1479,972878684850626695),(1482,7969961814928219381908),(1486,135805256892580),(1487,990912328840544404),(1494,262463237855265752722788368388),(1503,9150125515057358118932),(1508,9076798003793396162695),(1522,8187830325),(1525,9076838537839242788999),(1526,8707908164912011403409),(1531,8302007728900203028615),(1532,84122639843412),(1534,1548320),(1537,8302034753247350751377),(1539,98530332314965985013850118),(1545,617050328453922884),(1546,139102651064473),(1547,433311053604868139712348897324),(1551,7969714099905477402633),(1555,1139528367697231896),(1557,9445854497302006997205),(1562,7821797812163685064724),(1566,123709353918617),(1567,1035947775090065607),(1568,2751725585),(1575,1121518367436087431),(1576,139103792021668),(1577,1139547610493419735),(1582,1252047978764632082),(1583,8389402711),(1590,8707908162163903733966),(1610,7231862348606625349765),(1619,1116971880478351369),(1623,17593863946245),(1624,1139547059529613432),(1625,138004280434854),(1628,139104932757692),(1631,139103724871892),(1632,2751668241),(1633,123314344747336099095494722),(1636,391853302507315220),(1640,47833453633555),(1644,19949489871648497254678534),(1645,1819512527668027438),(1647,3837283095435360141317),(1652,68727664771117),(1653,1040455223477985427),(1655,901142),(1658,37480611550193828399530053),(1661,1121515609998917656),(1662,1116976830227726456),(1665,127558851682329),(1668,1134986279256858705),(1672,7382769751),(1674,32987026743317),(1675,1139532215585275928),(1679,67103352950413652806238343),(1687,1648378493358686257),(1689,262470492295739760873408970758),(1691,57181517570089),(1694,71939646596769812619509897),(1696,9076870068535266394247),(1697,1121514519011033236),(1700,9076770979995400216723),(1702,6912647209),(1704,468430991934431273),(1710,116561924366485),(1715,9076843046387410526383),(1718,68726725238869),(1720,9335043388883439091857),(1722,5839044633),(1723,1826854),(1724,418881500093194260),(1731,1842030525804879918),(1732,56631157776457),(1733,8523395679932774629508),(1735,8389492796),(1738,6509953049),(1739,9076816015442857910427),(1746,15503753325),(1747,262474118076930293647676858374),(1749,67077122277455),(1750,67077122302031),(1763,1116976830361927800),(1770,9076843046387410395302),(1771,468396903785177096),(1775,307041169819187842249151594562),(1776,15089819494548301324294),(1777,8389607469),(1779,53332488560657),(1787,468425493705203782),(1795,119861063303365),(1797,1044959372592316565),(1800,53332622778385),(1804,3557154857),(1814,69823546729544850930417811),(1815,2535563671855448907461402672087084),(1816,9150598490336890814584),(1823,262472306053471625983361122370),(1831,15502860313),(1832,139104060399804),(1836,74959046177398833338679416),(1844,122609976647877),(1846,959350293513273368),(1850,2150148367250544283765036835766278),(1852,16980435108),(1859,15052975561944064507982),(1861,2535563672762512274618840083185730),(1865,7895895594564756512854),(1885,7969952822022145548340),(1886,69521425955105635625517190),(1887,136904298659993),(1899,139104932757565)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577171 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129212ac65317d5 0x5c431c81ab16de 0x520d5c4570692 0x2762140c5130a02) (w 0x35c215cc32f066e 0x1e3428f842b182e 0x379c2a4854d129e 0xcac009881710b6)) (q (w 0x9c072898f0662 0x245c431851512be 0x9e42781bb003a 0x218c07881bb00e1) (w 0x213c013883913ae 0x245c43140279056 0x9e01387aa80e3 0x15242a6894f04a5))) (q (q (w 0x6ec40b885b003a 0x9c42787ab1056 0x94e0098262804f 0xde2131c0130bd9) (w 0x4c1e242cf8026 0xcbe00983c885af 0x2c1a19bc0130905 0x4c6b843558026)) (q (w 0x74e00981d286b3 0x38b21aec0131b15 0x4c1ad43658026 0xdc6009839686b7) (w 0x19a120c0130481 0x4c04640678026 0x78600981e0811b 0x20e2009c0130289)))) (q (q (q (w 0xccc19f4145939e 0x9c28484a708a2 0x62c00f4145828a 0x143c0ca401f8a1e) (w 0x512013c027067f 0x9c43187ab003a 0x2aac40087d0804f 0x24dc22c8370828b)) (q (w 0x257c155854c86e3 0x9c415801d009e 0x215c6a6801d00e2 0x30c14c8818809f) (w 0x13e027884e80e3 0x33f2061c5e51ca1 0x4d434b816103be 0x9c0e784af0302))) (q (q (w 0x2dbc46b80868557 0x4d4299853b0556 0x13e013804f039e 0x13a155c4af17ed) (w 0x512027c8571a9a 0xc8c5614145826a 0x194c005845102d6 0xde62c58e7882d7)) (q (w 0x20e4027813f08fe 0x5aa1c9c027182a 0x5ae09a813f0956 0x5ac41c835f109d) (w 0x13c2dd8863004e 0xe5434b416b8726 0x13c01381810a76 0x2a2c1df402782d6))))) (q (q (q (q (w 0x10ac21381bb0746 0x45410e404f858e 0x5ae0ef832e822b 0x1e920c0ce690162) (w 0x4dc19141df9a9a 0x233461f432f865e 0xe4e0e4853b148a 0x2482058c0b10edd)) (q (w 0x245c42c43978652 0x263c36081d68783 0x51c0a6811f00ea 0xb0c0dd8a0d10be) (w 0x60470340758242 0x3946a1821d0a0a 0x14254865100ea 0x20b203ac0110782))) (q (q (w 0x245c05c4121922e 0x12a4052812100ea 0xd4476b885880eb 0xea2090c011122e) (w 0xb1c54580df0746 0x140dd883b10be 0x263c1948cb90666 0x48603a81bb0242)) (q (w 0x275c4168bfd1971 0x1d40dd8121103e 0x51e37981ae8243 0x51a0c0c9cf0171) (w 0x1d409088310aee 0x245c53940758de6 0x171c254889d014a 0x18a421c8d16814b)))) (q (q (q (w 0xd4415981ad04be 0x32e42f2832904c6 0x2dfc3d6895f0d56 0x1e7c37987a30b8e) (w 0x227203ac075014a 0x29603a85c7060e 0x1d2090c30714f9 0x153c41d403b8076)) (q (w 0x29403a803b122e 0x275c090882c8077 0x1d4328803b103e 0xe5c65c403b814a) (w 0x15dc0c086f31062 0x1bcc052803b1062 0x74008807503be 0x13cc42c401d804e))) (q (q (w 0x171c6298d4d0077 0x740b384b10022 0x55c601401d804e 0x1d62b98344804f) (w 0x211203bc0770095 0x2963d5801d16b6 0xeaa090c91b06b1 0x84c37c87590b72)) (q (w 0x215c2d2837f1276 0x11ec1b483051b12 0xa7c14b842508a6 0x974142897f0096) (w 0xaf41ac808f0242 0x4742918e110f1a 0x42c28a88990256 0x20ac0e088631962)))))) (q (q (q (q (q (w 0x29400e88450a7a 0x9641008e788243 0x42c28a83590532 0x136c11088570d22) (w 0x20ac44c811d0242 0x32c44228523014a 0x211462f801d10c6 0x3fc0494121803a)) (q (w 0x396207fc0a30127 0x14541ac40898112 0x59e1828316828f 0xf820c0c0f31071) (w 0xaf404781d101fe 0x1592047c1c9096a 0xf40ab8aad1c62 0x14240e784b502fe))) (q (q (w 0x21a01ec10b187a 0x371c38280ff8066 0x48442784b5007a 0x216c40b8181014a) (w 0x74052813f108a 0xf41108240807b 0xf60528121109e 0x111c23288651a65)) (q (w 0x216c40b80f28243 0xf441c80a5027e 0x1e8201ec01d108a 0x26442340a5806e) (w 0x3bc0e0812e8133 0x3ba097c10b01df 0x443d28131096e 0x4be097879c81df)))) (q (q (q (w 0x262079c00501e5 0x4c600e803d1322 0x12cc615863d02dd 0x19b4098883d0d62) (w 0xf404c8333048a 0xf7a098c01d105e 0x4441f88411006 0x7401e80990262)) (q (w 0xf41838a7082df 0x2760cf809c82ff 0x20f409f84b302fd 0x7401e882f02de) (w 0x269404c41318262 0x4c601e801d0262 0x276284809d0acd 0x4c20b7c4b3038a))) (q (q (w 0x524444413196b6 0x1ec025878e8293 0x44412404b80d2 0x276259809c82ff) (w 0x16a0bfc17f0079 0x1aac28a880d068e 0x188202dc5e5007a 0xaec2f480950c16)) (q (w 0x1ac4615409584b2 0x36aa0c0c5c71046 0x1ac40b7419f8a52 0x44077883282df) (w 0x3622077c03d0262 0x4c405281ad8a46 0x292077c0ef003a 0x6be00e813109b6))))) (q (q (q (q (w 0x4401d805b01dd 0x3bc0d7803d01de 0x4426d883280b7 0x3bc01e805b03a3) (w 0x16e00e8131014a 0x16c01e88ab025d 0x6bc02d881f0262 0xea02dc05b02fe)) (q (w 0xf5a01dc03d0022 0xf400e813102de 0x353441940ef80b6 0x4c43cf82330022) (w 0x16c1eb80ef007a 0xd7a02dc01d0262 0x294062803d0b8e 0x3be02d801d0262))) (q (q (w 0xf5c11987a701e5 0x29402d803d01de 0x353401ec01d0262 0xf405280d50076) (w 0x7600e813100b6 0xb6a01dc0bb1b4d 0x336c4c7403d9a2a 0x3b40738a0d0d82)) (q (w 0x1455c405b8376 0x74012879e81ab 0x3ce238885881df 0x4be67585330495) (w 0x47e44c811f0345 0xdca07cc0f91075 0x4b417c41318712 0x1eb2000c0030002)))) (q (q (q (w 0x2122001c3a701aa 0x6e41ab417f821a 0x23440f1807b029a 0x6be08687868347) (w 0x6bc15e89f3048d 0xb0c46881e30346 0x2b4437b41a38716 0x97c17b8a0d06a6)) (q (w 0x51a0dcc2c30166 0xbdc42880bb0c22 0x39c0dc81af021a 0xc2c0d180e501da) (w 0xb0c002865502fe 0x3441f417f803a 0x20ba0d1c01d1092 0x6be00e8831001a))) (q (q (w 0x740068e79108d 0x27140f181a306ae 0x9fa0bfc17f035e 0x125c51785610a66) (w 0x68e25384510ca6 0xf20dcc175108d 0xf1c0d188990652 0x68e0bf81b90586)) (q (w 0x23420ebc3db1065 0xaf412341df8206 0x46417b878f0406 0x23440f181df1076) (w 0x20ea08cc38b0586 0xc2c08c80f1067e 0x19540dc81a303ae 0x466566817f003a))))))) (q (q (q (q (q (q (w 0x2a5405d828704a1 0x6ec161893b06a6 0x2b542b6880b1092 0xa7400a41a3803a) (w 0x614140825302b2 0x194c06e85730636 0x75e0c5817482b3 0x75c42384a7025d)) (q (w 0x1abc65f81b2825f 0xd0c187817c8367 0x11a40cd862d04a6 0x18c00781e90652) (w 0x16b40c4887d138a 0x15cc0c280f1000a 0x6cc423883b0ca6 0x4640d1817f025e))) (q (q (w 0x90a031cb5b159a 0x4664298063000a 0x4be00e80251065 0x4640bec3c71091) (w 0x80c1bf8a6c8233 0x78c1b4822d1656 0x16d42f28e790bba 0x46400e806300fe)) (q (w 0x27ec1bf882882ff 0x1454595820304ee 0x20bc1b4822d0402 0x16ec2ee81e30086) (w 0x15cc2f28e79012e 0x5fc00e807f0b6a 0x47a021c11900c6 0x217c04bc2c30d96)))) (q (q (q (w 0x2d6c0318043000a 0xa84354404381aa 0xebc1c185910866 0x1d1c386800f0766) (w 0x3ac4ec8b610e6a 0x2a54136832b19b6 0x23444e9893b000a 0x2b342d782c3041e)) (q (w 0x3652007c01d0d6a 0x3c021406393b6 0x16bc031805a801f 0x1c34098405b803a) (w 0x18e4ec87170d82 0x16e0028acd00b5 0xbe405d8bad0079 0x39c07682c3041e))) (q (q (w 0x16bc0318702807b 0x2b342d7803c80c7 0xf6021800f003a 0x200c40d818b0ffd) (w 0x3c402d803d100e 0x18a007c043001e 0xf202dc0f51626 0x3e007866d17ca)) (q (w 0xf61618b5f064d 0x3e021851d001d 0x1b64376800103d5 0x1eb433683430572) (w 0x23440f18e7913a6 0x3c16187a50f4e 0x78c73c87ac8003 0xcc400782df0886))))) (q (q (q (q (w 0x600787a50002 0x3c3d081590f49 0x340d985768087 0xd3a021c0430f3e) (w 0x1e92031c3310a22 0x3c00087a10086 0x2ae43d64001803a 0x600780050002)) (q (w 0x6000800f0005 0x22641618b5f04ad 0x400287a70176 0x4cc02f4003801e) (w 0x2ec44c80030656 0x1e8a001c45f001e 0x1e84001800d003e 0x3c3d6801d001e))) (q (q (w 0x2ec0ea802c8007 0xccc44c89d512a6 0x18c00780030087 0x294c34088ba8007) (w 0xccc00e85af0102 0xc0078081051e 0x600e80010b5e 0x3bc4af80dd0639)) (q (w 0x7400085b5001e 0x17740bb821e8007 0x15cc2dd8e790bca 0x17e00086af01ba) (w 0x1eb402f80030f45 0x13cc0004003801e 0x353400787a50006 0xe00787a10002)))) (q (q (q (w 0x3c04084f3051d 0x7400085b50006 0xe01d893a8003 0x20b44118b110329) (w 0x209c000810d1042 0x7c411400f8002 0x1c6a02fc82d0077 0x24ec2f582030a36)) (q (w 0x11fc36380f281cf 0x3e00e8001001e 0x3c4138005012d 0xcac01e400f8002) (w 0x2b3444c806306a2 0x3c0dd8315000a 0x39a40b98020807b 0x25e2288e070182))) (q (q (w 0x30641080c5103d 0xea075c1911081 0x30201dc001007a 0xec239817500a6) (w 0xee000803d003a 0xea01ec2911041 0x4416800f1a9a 0x1d943fd82ae801f)) (q (w 0x207a01dc00f0002 0x3c40728821017a 0x4411800116b6 0x3e00789d50076) (w 0x600780010f39 0xe02007c0c5051d 0x1455c803b8372 0x73c03340bd8002)))))) (q (q (q (q (q (w 0x32fc34e40678002 0x19e44a983290826 0xdd473c825303c6 0x3b642881850bca) (w 0x1abc077c5f50725 0x20fc25780d510b2 0x2078c0011092 0x19c05e4119826a)) (q (w 0x10c076406781e2 0x194c2b9838b027e 0x19c00083811092 0x2f6085800080cf) (w 0x9d461e810b0d19 0x23c05d868119b2 0xc6c16181c9058a 0x14c00480050caa))) (q (q (w 0x740fc800100ce 0x3b607f8160811f 0x143078ab9087d 0x23e033847f011e) (w 0xdec0e482c501d9 0xb0c4ea87b701ca 0x107c25a80f30666 0x2423f801d011e)) (q (w 0xb6a047c00100ce 0x409f82d9005a 0x1e14085814681db 0x114445c40f18002) (w 0x3c442340ff8956 0x1aa40de851b01fe 0xa14143828d06a6 0x2b34076832b0006)))) (q (q (q (w 0x47403182f70176 0x161404780011132 0x1455c82c308be 0xe2c1f640038b0a) (w 0xe2c2808f0006 0x3c6161812b01d9 0x6ba08fc58501a9 0x47c21f83ed06f2)) (q (w 0x14f4000813f0716 0x340018585011e 0x740018585011e 0x4fc01682f88007) (w 0x254c16182db0002 0x17441f18e3e805b 0x146c7891110e2 0xb140b0408f8666))) (q (q (w 0x1424019884d010e 0x40e484b50216 0x47e0008c5f0702 0xca413a82e1010d) (w 0x12d40e4802d02c2 0x148c108811d0702 0xe146c4893b05ca 0x47c079882d017a)) (q (w 0x14c22f80030002 0x14068402d803a 0x2ec44c82c3027e 0x1b0c376802d0002) (w 0x3b41958cdb13b2 0x117c03188990176 0x20fc1618b5f1082 0x3c2016c003005a))))) (q (q (q (q (w 0xe0400388990666 0x34600e800118be 0x3cc06081ad00e5 0xb4068801d087e) (w 0x4fc13540738006 0x2d7c420882f0002 0xb4039883f0586 0x4fc021402d8006)) (q (w 0x682068c00100e7 0x58449b80870c7e 0x425580bd0382 0xb444c811d08a2) (w 0x11fc06840878006 0x3401640f1805a 0x29aa08fc087003a 0x73c07686af0bea))) (q (q (w 0xb0c0008831095e 0x4fc135883a8263 0x4ce016847f0002 0x2ec099826b0261) (w 0x4fc1618899041e 0x47c03380870002 0x3c4016847f159a 0x3460a882c810f)) (q (w 0x16bc0168001003a 0x305400640bb803a 0xc00080bb10b2 0xe043801d005a) (w 0x11fc03385af00bd 0xc00e8087005a 0x894000400381e2 0xc6a6812e801b)))) (q (q (q (w 0x40e08228805b 0xc08c86550442 0x288202fc02d003a 0x422884150126) (w 0x19541108001026a 0x17e02f801d0006 0x7340b18b8f17f1 0x17c012874d026a)) (q (w 0xc32a82210002 0xf0c67a405f803a 0x1ed43958469076a 0x2ce41e8815b0896) (w 0x361c4ec88310e82 0x824111832b0826 0x24ec70c8d4d0086 0x1442582c300c6))) (q (q (w 0xc23f8001027e 0x841cd83bc8087 0x336c3618c5d019e 0x4d414c82030446) (w 0x1d34161893b1c32 0x12ac012802d106a 0x1954110804300be 0x11fc0018001027e)) (q (w 0x8845ca4025803a 0x12bc00e80030caa 0xb60008025039e 0x16742b2843b0631) (w 0x14cc000853b095e 0x4dc0cb801b0a1a 0x3ec08380210556 0x9425781cf005a)))))))) (q (q (q (q (q (q (q (w 0xe6c073401b8002 0x7400185ad14b6 0x409a8a20804b 0xc00e86550442) (w 0x3401a829a805b 0x6c01680250002 0xc00e86550442 0x694113893a801b)) (q (w 0x4fc00684ab103e 0x6c2da847f0002 0x2c3a006c01d0006 0x211c4168d1103f6) (w 0xb84749401b801a 0x7402985150f0a 0x1a400d800d0002 0x42c194832b02be))) (q (q (w 0x82408e80ed0382 0x18c49d8899047a 0xc0008e191a9a 0x195411082c308be) (w 0xac200dc01d0006 0x58c0b482c50a12 0xe040e484b5017a 0x88400d8001001a)) (q (w 0x6e00e80030caa 0x117c000813f0525 0x40c0f2401b8036 0x409f8d4d034a) (w 0x10fc006882f0006 0x24a2012c01b001a 0x1aa443b8b0f080a 0x148c0318d4d15ce)))) (q (q (q (w 0xe040018e19004a 0x1cc012c00d0002 0xe040128c5f0002 0x2012c00d0002) (w 0x794307800d0076 0x14f4001843f1a9a 0x6e006801b004a 0x204047402d81a2)) (q (w 0x9429e801b005a 0x125400a401b803a 0x20c010402587ce 0x16d4006803c805b) (w 0x117c001801d0036 0x20b42d880d4806b 0xc00d85b5006a 0x10841c04035803a))) (q (q (w 0x1c19e866d137a 0x208440f8827088e 0x16c42da80010182 0x7401a80030036) (w 0x30540224001801a 0x15c419740038002 0x4440df82ff02aa 0x41a084510956)) (q (w 0xe546a48020801b 0x1ae200dc653082a 0x14436b82a9030e 0xe2416480d3025a) (w 0x2b5c2fe82f705fa 0x1415f85fb0416 0x14540e9401d8b6a 0x40e3811102c2))))) (q (q (q (q (w 0x146c14b8a22806b 0x32cc3538c6d04a6 0x1a7433586770cf2 0xb9c451803508de) (w 0xddc73c85dd0c2a 0x7407985bb0ae6 0x3ac09f823d0f0a 0xf402e85e50076)) (q (w 0x11402983cb08be 0x21a201ac0010006 0x60a01ec0010676 0x10e000803d0676) (w 0x2bc2029c0010169 0x40431c86051a82 0x145419d83550382 0x39e42ee8001007a))) (q (q (w 0x215c2dd857306ee 0x402984db0bca 0x1aac25b809a80bf 0x17e01b805f0002) (w 0x2df453f88950085 0x17c1c084b50a0e 0xc01a80010222 0x2cc2001c001008a)) (q (w 0x8ec1568b030b22 0x1924568833905ee 0xd4c14a8a950582 0x16bc1a8832905e2) (w 0x1eb40dd885f1036 0x40df882d0006 0x10e00083f4806b 0x56442c82830069)))) (q (q (q (w 0x216201ac001108e 0x94c0e180250b56 0xb343c78b230042 0x8f40f181fd03fe) (w 0xbcc17685bd03e2 0x3941a883290832 0x195401a8af3061a 0x211c00187ad0376)) (q (w 0x1eb201ac001105a 0xd601a80031562 0xd4428827d108d 0x340c07940358002) (w 0x11fc182882d0a3a 0x11600187ad006a 0xd44168e4f0611 0xd602280030f5a))) (q (q (w 0xc1462886410079 0xd400081bf0bca 0x8540428046807b 0x102a022c0010566) (w 0x18fc04b405f8002 0x1454141815105e2 0x18e00086bd12be 0xf401a800300bd)) (q (w 0x2bcc0a18ab6806b 0xf600085b5000a 0x17e00080170461 0x31c00a83f70efd) (w 0x196c1b383231cd2 0x3424151811d0016 0x19946ca82fd084a 0x17c1058451105a)))))) (q (q (q (q (q (w 0x4442c84a90ca2 0x2e400187ad0376 0x18a033c03510c6 0xcec0338001037e) (w 0x213a031c00100ce 0xc203407384fa 0x18e000806300ce 0x114403184a9082d)) (q (w 0x522031c00100ce 0x40df86af060a 0x2ac4427850700cf 0x18c42280030f56) (w 0x218a042c03510c6 0xd40428003080e 0x2ac405c40358002 0xc3d680630132))) (q (q (w 0x136c1eb4003806a 0x216558882280c7 0x21e00083251659 0xc01a800103b9) (w 0x400b83ba8007 0x363c1948024806b 0x189c0e185e10872 0x4240f087750c42)) (q (w 0x17e42fd82830da2 0x43d387a5150a 0x842688bc8811f 0xd042b881f7002a) (w 0xbfc00684ab098a 0x9bc047800d8222 0x6fc0018159060a 0x1e82047c0050002)))) (q (q (q (w 0x23a049c0010796 0xc33f853d0d66 0x40df800c811f 0x4f2006c0010822) (w 0x4049800d011e 0x23e000808c801b 0x3404bcc5f0005 0x417f82408133)) (q (w 0xa0c3688252816b 0x17843c58b0f050a 0x14a43d280750636 0x2a146f1887106da) (w 0xc0df866d0f3a 0xf5c05a87ab0002 0x36006847f0132 0xca42f083f10af9))) (q (q (w 0x347c35e80208133 0x244428d83290382 0x12ac75d811110e2 0x3af205ac00108a2) (w 0x347c09a861f01fe 0x17e42f081c11492 0x2a144c180b50a36 0x3aec1a0811110e2)) (q (w 0x400184510956 0x22cc451896a816b 0x1440538439050a 0x2494194832d004a) (w 0x7040888005003a 0x1e14000866d1bc6 0x21c411e851b0a4a 0xdc4208821150a))))) (q (q (q (q (w 0x14f4359800d016a 0x212201bc0030cfe 0x146c0f680a784fa 0x381a05ac00110e2) (w 0x105401083650036 0xd041cf84ab08a2 0x2d4039401b8002 0x400184ab0036)) (q (w 0x146c0e7831e8037 0xe44482801510e2 0xc00d883d096a 0x401b8111001a) (w 0x25fc206820c8037 0x233c4b581f502e2 0x78c1784037838e 0x81417b822b0582))) (q (q (w 0xca41968289161e 0x174c69b89251bc6 0x43368005150a 0x127c31e8d4080e7) (w 0xcc284884d15f6 0x296c2b985ad096a 0x1cc52d86030002 0x24141c8801507f6)) (q (w 0x400184b50222 0x1592019c0970012 0x12d40e7850902ae 0x41c88015086a) (w 0x12d408889050066 0x6c00080970012 0x4e4010401b801a 0x1dd420c8b0b04aa)))) (q (q (q (w 0x1e9c00e823d0f4a 0x21c428d87a108a2 0xc3ce813d0002 0x1ca019c0010f42) (w 0x16d443885291cda 0x401980030f3a 0x36006801b0f56 0x6e00081ff1425)) (q (w 0x36540dd8de306dd 0x2d633680050067 0x19b44128dad0065 0x2084413882302b2) (w 0x3252019c003000a 0x114010837b0116 0x1b440e1809504a6 0xc140df82830832))) (q (q (w 0x2d400140458002 0xbba045c00d159a 0x22a04ac0e9020a 0x22e001866d1b5a) (w 0x1ad402d842519bd 0x1e1c12f862700f6 0xa0c368804503c2 0x1a946f18a950bf2)) (q (w 0x1433f845f0d66 0x19b400681bf027e 0xc1442585850006 0x34019808b0002) (w 0x20f46d680b480f7 0x19b4006807b1082 0x214c086407b8006 0x1ec006808b82b2))))))) (q (q (q (q (q (q (w 0x2e60ac8848816b 0x20f205ac07b016a 0x1ec05a8841021a 0xdbc6ca407b801a) (w 0x140dd8de31602 0x16bc04540b58cda 0x20f2045c5af0172 0x1ec0458841016a)) (q (w 0xce00680330006 0x208c28e8d031091 0x340018c5f060a 0x9f441040338066) (w 0x1924347407b8002 0x2cc0cc82f1013e 0x16c02a83290046 0x117c589835306a2))) (q (q (w 0x6fc182826f000a 0xc54a866d1bc6 0x3a1a011c0010506 0x178413d880f0c62) (w 0x6dc3c28441019a 0x1b440f081c50046 0x19fc13e82830a12 0x21c4566853d037e)) (q (w 0x1a942fd85f901ea 0x4001807b0cda 0xbdc16084008047 0xca41968b0f051a) (w 0x2b340df8023124a 0x1a942048de3000a 0x400188710cda 0x2092011c00d0066)))) (q (q (q (w 0x340c17282fd0b22 0xce093866d0d4a 0xd8a02ac003060a 0xbf42e982c9070e) (w 0x1a9417c82e51bc6 0x154093866d0a3a 0x8e00680230006 0x28202ac045194d)) (q (w 0x176401582a70df6 0x6457783531626 0x48c022878d085e 0x36b442d800508be) (w 0x56442b866d0376 0x8c00680031056 0x15400640198002 0x52a015c1590046))) (q (q (w 0xac00681bb0032 0x213c001867f0d66 0x8c422827d0046 0x213c04b80198002) (w 0x404a402b8046 0x1af41f38076808b 0x20aa02ac0010506 0x3400c81270e72)) (q (w 0x18fc2d3405b8046 0x2064141821905e2 0xd441bf83290d7a 0xb9203bc0011aea) (w 0xb3c10b85a506fe 0x14241d080550c1a 0x1dc0da81b70f1a 0x1d40fc88710a36))))) (q (q (q (q (w 0xc1402d88570ae6 0x6409381bf0006 0x4015800d0046 0x2c4c1e68e748033) (w 0x209c4128ad71286 0xb54587402394b6 0x82c1028a851626 0x1fc579814b0286)) (q (w 0x296c57b8b450046 0x21c2011c001000a 0x19b44a18b1304f2 0x8c2c28b450057) (w 0x11042b040238006 0x6dc41087811046 0x1f434240558376 0xbdc31782c90d0e))) (q (q (w 0x24fc13382a5069a 0x16e03f820b1646 0x15402d80a7107d 0x1ef202dc0010376) (w 0xd345878075840a 0x1a9416a8de3065a 0x1fc3368acd124a 0x16c2c280550b6a)) (q (w 0x640118003000a 0xbc6034023801a 0x269c2278b7119a2 0xbe09380050e3a) (w 0x1fc017882713b1 0x2c4c657806b168a 0xc093814b15b2 0xcc2dd8824805f)))) (q (q (q (w 0x1ca019c00304c2 0x16d4424850902da 0x393c66480e5141e 0xc019802f0376) (w 0x8e00c800d0046 0x16cc17e81430299 0x6ec03f80050416 0x15e4022402f8002)) (q (w 0x37546a084e11032 0x10c5cf82530c0a 0x16ec06482810c2e 0x15cc06e865306ee) (w 0x19fc359802f10ae 0x213c141882b0006 0x64186802304fa 0xce000800d027e))) (q (q (w 0x211202acdd70f19 0x1692019c0230066 0x16604880590732 0x2fb202dc0970065) (w 0x15c423d83370af2 0x16ec141863d0c7e 0x25fc124406b8002 0x8e46a080590b46)) (q (w 0x180c167802480b3 0x110403580590c0a 0xc3403c81c50f1a 0x14241418127027e) (w 0x11fc2b985bb0036 0x283c42b805b109e 0x20ac00c800d0066 0x2c2006c0010046)))))) (q (q (q (q (q (w 0x1944438851b189e 0xc2e380010cb2 0x33ec052800d022a 0x66006865508be) (w 0x1b2420c816b0501 0x12a408a800108a2 0xa0c2b8401b801a 0x340df801700be)) (q (w 0x18f436440238002 0x20f435885090cc2 0x20fc2e38821005e 0x8c000800d0022) (w 0xf62012c0190036 0x6fc00b8245056e 0x3401284b3107a 0xbc00080190036))) (q (q (w 0x9403284b3107a 0x34008801b107e 0xacc00940198032 0xf6400082cf0642) (w 0x6fc02280210046 0x3400b82450c2e 0x1424364401b8002 0x31043ba40238002)) (q (w 0x26c04e81b50396 0x11fc62f83d70d62 0x18f401140258002 0x8e00680850302) (w 0x8c507816f1091 0x6c0128c5f0022 0x8e00c8003001a 0x9623f80630f49)))) (q (q (q (w 0x12cc0128c5f076d 0x440018023096e 0xe00d8019001a 0xcec0008ad300d9) (w 0x362f28c510c82 0xf4c4c140198002 0x116c0f7801b817e 0xc17f879f0032)) (q (w 0x8e0008305037e 0x4c01080fd0b3d 0xb5c19280410566 0x314416e83f1081e) (w 0x418281bf0bca 0x260c04c80be804b 0xc047879f03de 0x9422d8305037e))) (q (q (w 0x6a011c0010046 0x74419401b8002 0x142012c835103e 0xafc07a8ce91b5a) (w 0x13b45608abd0cda 0x4001845b004a 0x63444681a88067 0x253c1fe833505a6)) (q (w 0x209449288711306 0x13b401f8abd0066 0xc22d8a5b004a 0x15044bb40338002) (w 0x378c2fc802b086e 0xc33688710d4a 0x1401980010b0a 0xbc2015c00108b6))))) (q (q (q (q (w 0x5e44de403393d6 0x33a434183010cda 0x82c35285fd1582 0x422d866d09da) (w 0x94c6b38144807f 0x45c54486d10bce 0xddc06e86530ae6 0x82020c0010b76)) (q (w 0x16ec02081ff01b6 0xfc42b85730ca6 0x116c01588390832 0x10600080230006) (w 0x1161058d7703d9 0x17e41738a790d49 0x14665f824f1cf2 0x400185e5004a))) (q (q (w 0x4b436f8720804b 0x16341658add071e 0x2b5c17b82fd0bf6 0x2b3410582bf003a) (w 0xcec0ed82f080b3 0x16e00084e3022e 0xdc430c815d091d 0xbc41ad863f0dba)) (q (w 0x45c19d86d100da 0x40e381350bca 0x25fa02dc5e500b6 0x71c1ac83e50092) (w 0x126000833b022e 0x544a385390aad 0x28c04180490a2e 0x106402d81ff0042)))) (q (q (q (w 0x1e2409a833b1ca2 0x8f42f28a5b00b2 0xc2f280510002 0x2c7c12940498002) (w 0x1794001805080b3 0x12401240518002 0x45c19d8032804b 0x32a019c20b0002)) (q (w 0x18e421c837102ba 0x1a7400a82b50152 0x1260e683e506aa 0x28c28b8aab006d) (w 0x106401080490112 0xba40fe85e50186 0xcc0ff820705ce 0x14442b823d0f1a))) (q (q (w 0x8c02080250002 0xce00085da804b 0x82c00089eb029d 0x106408b81f2806f) (w 0xdc11e88a30f12 0xb5c02c40378002 0x32fc020c24f0c0a 0xcc0fe81ff006e)) (q (w 0x4001802b0bca 0x1c411e878c8057 0x408b8419026a 0x9601180250056) (w 0x63c2768da51305 0x429e800308b6 0xcec25185dc8057 0x45c01585e5197e))))))))) (q (q (q (q (q (q (q (w 0x71c410801d107e 0x20bc420823d0f0a 0x8c0018025108a 0x179402040258002) (w 0x3741bb802b1a2e 0x70c26180450f4a 0x1e7c3d0823d0eea 0x14f400180250f56)) (q (w 0x23a2011c0010046 0x23a42dd8d3707da 0x10fc06084db0b6a 0x23c23f800318be) (w 0x317c00740258046 0x20e2007c023004a 0x8c001800f00ae 0xbc41ce8d5c801f))) (q (q (w 0xb7432482b70047 0x99441d88a518a2 0x418281bf0006 0x15340928cc2804b) (w 0x189c023842500d2 0xc4457585f90406 0x1acc19c83131606 0xa8c5688269016a)) (q (w 0xd4c56683510032 0xc140df81bb0a7a 0x3200cc001004a 0x360008305037e) (w 0x6600780050031 0x1a7432f80e51869 0x4001833b0d3e 0x994452883b0376)))) (q (q (q (w 0xf440f40258006 0x20bc06e88330416 0xc0dd8ab10032 0x20ec01282d1001e) (w 0xc00c830d04ca 0x34ba012c00f027e 0xc4c581820b15d6 0xd4c1a88b150062)) (q (w 0xffc3b581bb159a 0x6ec0128af715be 0x13200cc00f0032 0x13b443185e50676) (w 0x6fc001883909c6 0x1b2012c001060a 0x2444194800112ea 0xae000866d037e))) (q (q (w 0x20e2018c3f112e5 0x9418280030056 0xb743248022804b 0x218c2f2833b18a2) (w 0xc0df8305004a 0x3945df40238002 0xcec34f869d0cbe 0x138c27688630bca)) (q (w 0x40dd80031072 0x244419a819c804b 0xc2019c1bb0057 0x13c41540318002) (w 0xc41c830d004a 0x4fc002802310b6 0x54a007c019001e 0xc03040199bc2))))) (q (q (q (q (w 0x3c22d80238002 0x74404640258002 0x171c32c805d0006 0x17402b80010606) (w 0x3c18185c70cb2 0x2c6401840378002 0x171c33681bf002e 0x19fc00181ef001e)) (q (w 0x443d2803f0002 0xdc3cf867f001e 0x20ea012c0250006 0xc6000800300c2) (w 0xde000832105d5 0x8408980390dc1 0xdc0f0801303b2 0x4e00081bf0832))) (q (q (w 0x400180611059 0x37c1c6804e807b 0x44030885910be 0xc4000803d0006) (w 0xc60078025000a 0xce2768abd0065 0x171402f80130979 0x4fc29e81bf002e)) (q (w 0xf600080030b8e 0x1954014881f005e 0xcc01e402f8006 0x3c0128031005e) (w 0x960008418801f 0x34dc41784af0771 0x1374046845b0b62 0x20c400080030f3e)))) (q (q (q (w 0x3afa017c003001e 0x4001879f122a 0xc046879e8063 0x1bc06040338002) (w 0x94c302824f02ea 0xc22d86af010e 0x207a01ec00106ee 0x2574495403f8006)) (q (w 0xa245878199040a 0x1024194832d066a 0x16d4542892510e2 0x15cc41a8005007e) (w 0x20c40e788330b76 0x408b8003001e 0x2a2407185dc807f 0x138c28689830bc2))) (q (q (w 0x20cc0078831007e 0xcc01e80010006 0xc441c802f1066 0x3c001879f1062) (w 0x5dc21a813a805f 0x14c3d186af00ce 0xbba018c001001e 0x417840338002)) (q (w 0x10600082cc807f 0x7fa024c0010649 0x4173404d8002 0x14600082ce809f) (w 0x1712029c00109b9 0x432c40578002 0x16e000868a80b3 0x10da02ec0010d1d)))))) (q (q (q (q (q (w 0x422d405f8002 0x18e000837680c3 0x45a032c0010605 0x4089406b8002) (w 0x1c600086d080db 0x5a039c0010959 0x40df40178002 0x1ee000824e80ef)) (q (w 0x4ea03ec0010475 0x41f440838002 0x2260008142810b 0x24a000c001008d) (w 0xbc06280610062 0x213c00e88228063 0x12bc07740479096 0x43c2c280470d5e))) (q (q (w 0x3c01780c50076 0x1e7201dc03100c2 0x309c37987ab003a 0xc01d87a70f46) (w 0xbc0628061001e 0xd2c3c540318062 0x6c27884e91c5e 0x2a142fe85fb1bc6)) (q (w 0x1dc002866d0f4e 0xbc018808f060a 0x5c02b80348077 0x212c00e40358d62) (w 0x171c02c401d9046 0xf5c004801d109e 0xb2004c03b001e 0x760358161047e)))) (q (q (q (w 0x152016c4af0089 0x940b0801d00d2 0x12bc0e7806b026a 0x20ac2d9820b00e6) (w 0xeb200ec073005a 0x17f42fd82f71bc6 0x1754003866d057e 0x194538402d8416)) (q (w 0x5841398c12808b 0x121411b811d0252 0x20ac2d983850996 0x73c223804510b6) (w 0x1c7c07b404580d6 0x1214139812108d2 0x16cc1c2812b0252 0x22b40cf8a6f10b6))) (q (q (w 0x19b4223820b0972 0xb400780a5008a 0xc401d8009003a 0x19475f4009805e) (w 0x18d416481e6803b 0xbdc07a83cd1bc6 0x16c4336820b15ae 0x1437987ab005b)) (q (w 0x1e8c3d3802f0062 0xc601d800f0012 0x1e843ce85b31aa1 0x2601d80090062) (w 0x1814352826314f1 0x179403d8cbf0bf2 0xa1412940318006 0x54587803b8086))))) (q (q (q (q (w 0x17c2f085e70f16 0x21c46f185f90812 0xc4030866d150a 0x15cc03180dd0ca6) (w 0x3c001884907ae 0xf41c940458012 0x18435784af0bea 0x17c3028252807b)) (q (w 0x1e92023c00300c6 0x1bcc0238857007a 0x17943578175010e 0x9c201ec061018a) (w 0x21c4542832d066a 0x307c17e4055924a 0x8140e7806b045e 0x214c52d8055054a))) (q (q (w 0x154142824880af 0x17e42e985a31a82 0x69a02cc005150a 0x14cc005835d009a) (w 0x3742dd84af026a 0x1402b800b8ca6 0x11401e808f095e 0xfa02bc02f0012)) (q (w 0x814194822b03c6 0x1ac02a8925054a 0x20842da80590c7e 0x20fc42085730b76) (w 0x1400380570126 0xbc0048045007a 0x84070867c80af 0x14402080850326)))) (q (q (q (w 0x29b46ea839b04a6 0x194c2dd80630ae6 0x1bcc00588568083 0x371c50880208017) (w 0x16631f863d00d6 0x180c05683990e1d 0x86c69e40618a6a 0x144027815f0c0a)) (q (w 0x2a240cc8dc700b2 0x179c26a83f300b6 0x16ec2b9869701ae 0x1ac0e7801d10ae) (w 0x13e31c863d0692 0x134544894b007d 0x18fc027806100b2 0x1ac00e88570cda))) (q (q (w 0x1446cb8192807f 0x1a5c11c860504a6 0x16ec03185730006 0xa5c4db81b0809b) (w 0x168c20d82030492 0x180c29a88b100c2 0x73c035803f009a 0x215c04785bb0ae6)) (q (w 0xbc01e800b003a 0x2e02b80450012 0x54278803b11a9 0x10244c18d6d0f16) (w 0x378c43885e10bce 0xc54285f900be 0x19b40318573000a 0x1e8400ec65301ba))))))) (q (q (q (q (q (q (w 0x1e9400887ab000e 0xbc01e800b0f4e 0x20c2004c0450012 0x119a005c003001a) (w 0x224006c9031af2 0x24cc17e84030c6a 0x82c2d88ad705ee 0x20c442580050016)) (q (w 0x6a005c003001e 0x1dc18284091d16 0x1401688710d4a 0x214433688311096) (w 0xc004847f0016 0x224145400b801e 0xbdc17e86350592 0x19b42c386a4805f))) (q (q (w 0x20f421f808112e2 0x20c4004800b049a 0x52005c003001e 0x19e4021869d07de) (w 0x194c2ee80470092 0x214441e85e501ba 0xc0078831018a 0x212c00e403b8ae6)) (q (w 0x3c00188310076 0xee007800b1092 0x16ec01d8d031079 0x3c004800b1092) (w 0x171c00b80128017 0x191c4d48b228027 0x2b5c28d837f094a 0x46c17e811d1266)))) (q (q (q (w 0xc41880050b66 0x4c105847f1096 0x214433680111092 0x213c2e386510046) (w 0x208c00780090016 0x20441234013801e 0x1dc00b803703c2 0x4442483a50b8e)) (q (w 0x213c009883d001e 0x2e004800f0016 0x19c33884350105 0x4e001883b0d5e) (w 0x10d430380af0b35 0x12c00a83af04a6 0xd241b485e700e2 0x2e7402e857d1c16))) (q (q (w 0xc31c863b0c7a 0x14c416830500ee 0x19cc26386a6802b 0x16446fb8722802f) (w 0x18b40bd40238bf6 0x8c35286a90c56 0x2d4a00bcacd002e 0x10cc339863705ea)) (q (w 0xec41b58d3308c2 0x7840008069075e 0x64072873700e2 0x17ec2c8858f02a6) (w 0x1dc004800f000a 0x164a000c2110406 0x18ac3398ae1046a 0x33bc35286a9023a))))) (q (q (q (q (w 0x3c10880170002 0x544168005152a 0x2b5423f8acd0a66 0x2c009858500a6) (w 0x96c6ef40018012 0x1f41b483b308ca 0x12c1bf84a50c8e 0x18cc0d5859715c2)) (q (w 0x24cc17b82fb023a 0x71400a800105fa 0x14c56a882d0a66 0x2b342c2800f000a) (w 0x218c00580130012 0x600586f3003e 0x94c2f3804302c9 0x37432981851512))) (q (q (w 0x442c857300c6 0x6005801f00ee 0x2a142e9811b0035 0x3c002800304ca) (w 0x3c002811a8027 0xc41c885b002b 0x1dc18280010026 0x2c379800908fe)) (q (w 0x400988390036 0x2423f8077060a 0x600586f30006 0x18d4660800d01f1) (w 0x24cc17e82f70112 0xafc2d885d30bf6 0x11fc00780050006 0x14c431400d8416)))) (q (q (q (w 0x82006c6f3001a 0x29b4020839b00da 0x78c7058032802f 0x6617b822d0582) (w 0x940e280170406 0x15cc2dd807f0b6a 0xc029817d105a 0x6c27e80aa8037)) (q (w 0x3c0be80dd0062 0x4fc379830d001a 0x1abc04380468037 0x6c42b88630bca) (w 0x1d2006c6f3001a 0x209452d8055054a 0x2a142e9801d005a 0x34002800304ca))) (q (q (w 0x6e004800b0002 0x761a982a90339 0x19b4343834d0f79 0x762d9811b003a) (w 0x3c002820b1056 0xc41c885b08fe 0x1bcc000800d0036 0x5200fc0090016)) (q (w 0xc41c885b08fe 0x26b200ac6f3001a 0x80c17e82f70282 0xac0da8025002e) (w 0x215c06e8697002a 0x6c41c885b003e 0x3433f86f30006 0x6004800b0002)))))) (q (q (q (q (w 0x3603f80030031 0x5d40378007103d 0x3d401740158006 0x378c2e9820b0b62) (w 0x2a1443884090cda 0x1dc1828012802f 0x16ec102800c8027 0x16d420f80550ae6)) (q (w 0x2084009830d002e 0x122c54280070ba6 0xc32a8015087e 0x24005813f000a) (w 0x14c21f40078002 0xc01a400d8006 0x59a009c30500ee 0x7841298039042e))) (q (q (w 0x382c2f3807106fa 0x15cc0318a8900fa 0x2114415873b10ae 0x1dc18280131072) (w 0x2c00080070006 0x180c53d40138012 0x110421e80270d2e 0xdfc42b878d0a36)) (q (w 0x49c507807910e2 0x211425f882b12e2 0x20ba00ac13f1072 0x744104017816e) (w 0x82c00780051082 0x9840018009002e 0xb8c1df400f8012 0x21c42938cc91bc2)))) (q (w 0x20944b88361070e 0x3c06c883f0052 0x19b400980150022 0x1c00680050006) (w 0x4800b0002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h27 h28 h32 h44 h58 h59 h63 h64 h78 h79 h91 h96 h100 h114 h120 h122 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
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
  have good : Claims4 f s2577171 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4082,(R u1 Z3 1),(R u1 Z3 1)⟩,Z930,(R u37 Z1961 37),(R Z2829 u56 56)⟩,⟨Z165,(R u85 Z1112 85),Z2183,Z3168⟩,⟨(R u78 Z491 78),Z1435,(R u78 Z2362 78),Z3522⟩,⟨(R u78 Z703 78),Z1770,(R (R u114 Z2592 114) u122 122),(R Z3906 u100 100)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4104 u100 100),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z989,(R u101 Z2000 101),(R u120 Z2907 120)⟩,⟨(R (R Z326 u5 5) u15 15),(R u85 Z1171 85),Z2220,(R u63 Z3225 63)⟩,⟨Z516,(R u85 Z1488 85),Z2387,Z3651⟩,⟨(R u79 Z763 79),Z1819,Z2641,Z3930⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4127,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1033,(R u120 Z2057 120),(R u121 Z2939 121)⟩,⟨Z397,Z1235,(R Z2274 u100 100),Z3325⟩,⟨Z566,(R u78 Z1543 78),Z2439,Z3749⟩,⟨(R u79 (R u78 Z804 78) 79),(R u101 Z1889 101),(R u120 Z2678 120),Z4000⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4159,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1073 85),Z2126,(R Z3099 u122 122)⟩,⟨(R u65 Z450 65),Z1315,Z2325,Z3441⟩,⟨Z613,(R u101 (R u65 Z1692 65) 101),Z2481,Z3818⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1912 37),Z2753,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4086,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u27 Z944 27),(R u37 Z1972 37),Z2851⟩,⟨Z178,(R u21 Z1133 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z497 78),(R (R Z1442 u91 91) u96 96),(R u78 Z2368 78),Z3546⟩,⟨(R u78 Z707 78),Z1775,Z2601,Z3911⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4109 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,Z995,Z2020,(R u120 Z2911 120)⟩,⟨Z336,(R u32 Z1193 32),Z2252,(R (R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨(R u27 Z528 27),Z1500,(R u63 Z2399 63),Z3666⟩,⟨(R u79 Z771 79),Z1825,Z2645,Z3935⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4134,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1038,(R u57 Z2070 57),(R u121 Z2943 121)⟩,⟨Z403,(R u57 (R u27 Z1248 27) 57),(R u37 Z2281 37),Z3351⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1548 u96 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3756⟩,⟨(R u79 Z810 79),(R u101 Z1894 101),(R u120 (R u114 Z2686 114) 120),Z4012⟩⟩,⟨⟨Z141,(R u21 Z1078 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3104 u122 122)⟩,⟨Z463,Z1328,Z2335,Z3472⟩,⟨Z617,Z1712,Z2485,Z3823⟩,⟨Z900,(R u101 Z1933 101),(R u120 (R u114 Z2792 114) 120),(R Z4038 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4092,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z956 27),(R u101 Z1986 101),(R u120 Z2893 120)⟩,⟨(R Z191 u100 100),(R u85 Z1156 85),Z2201,Z3199⟩,⟨Z501,(R u21 Z1452 21),Z2372,Z3632⟩,⟨(R u78 Z719 78),Z1788,Z2613,Z3920⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4115,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1015 u28 28) u148 148),(R Z2034 u56 56),(R u57 Z2926 57)⟩,⟨(R Z349 u69 69),Z1214,Z2259,(R u120 Z3307 120)⟩,⟨Z542,(R u32 Z1511 32),Z2413,Z3690⟩,⟨(R u79 Z775 79),(R (R Z1843 u44 44) u164 164),Z2656,Z3984⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4139,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1046 21),(R u121 Z2093 121),(R u121 Z3028 121)⟩,⟨(R u1 Z408 1),(R u121 Z1280 121),(R u101 Z2304 101),Z3417⟩,⟨Z599,(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160),Z2469,Z3769⟩,⟨Z821,(R u101 Z1901 101),(R u37 (R u21 Z2710 21) 37),Z4021⟩⟩,⟨⟨Z152,(R u21 Z1085 21),Z2156,(R u57 Z3112 57)⟩,⟨Z475,(R Z1339 u122 122),Z2346,Z3496⟩,⟨(R u79 (R u78 Z648 78) 79),(R Z1735 u50 50),(R Z2511 u50 50),Z3866⟩,⟨Z921,(R u101 Z1937 101),(R u114 Z2796 114),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4098,(R u65 Z26 65),(R u65 Z26 65)⟩,Z972,(R u101 Z1996 101),(R u120 Z2902 120)⟩,⟨(R u78 Z290 78),(R u85 Z1167 85),Z2207,(R Z3206 u122 122)⟩,⟨Z505,(R u85 Z1481 85),Z2376,Z3641⟩,⟨(R u78 Z723 78),Z1810,(R (R Z2619 u59 59) u179 179),Z3926⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4121,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1020,(R u120 Z2047 120),(R u121 Z2935 121)⟩,⟨(R Z376 u136 136),(R u120 Z1221 120),Z2268,Z3319⟩,⟨(R u79 Z551 79),(R Z1525 u14 14),(R u79 Z2426 79),Z3742⟩,⟨Z795,(R u37 Z1875 37),(R (R Z2669 u50 50) u56 56),(R Z3994 u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4152,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1060 85),(R u121 Z2106 121),Z3095⟩,⟨(R u65 Z437 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2316 101),Z3425⟩,⟨Z607,(R u37 (R u1 Z1666 1) 37),Z2476,Z3800⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1907 37),(R u101 (R u85 Z2736 85) 101),Z4025⟩⟩,⟨⟨Z158,(R u85 Z1108 85),(R Z2167 u122 122),(R u121 Z3138 121)⟩,⟨(R Z484 u14 14),(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),Z2356,Z3506⟩,⟨(R u79 Z657 79),(R u114 Z1757 114),(R u114 Z2586 114),Z3900⟩,⟨(R u114 Z925 114),Z1957,Z2806,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4083,(R u1 Z5 1),(R u1 Z5 1)⟩,Z936,(R u37 Z1969 37),(R u120 Z2838 120)⟩,⟨Z172,Z1128,Z2188,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z492 78),Z1436,(R u78 Z2365 78),Z3524⟩,⟨(R u78 Z704 78),Z1771,(R (R u114 Z2593 114) u122 122),Z3907⟩⟩,⟨⟨⟨Z35,(R Z4105 u100 100),Z35,Z35⟩,Z990,Z2009,(R u120 Z2908 120)⟩,⟨(R u79 Z331 79),Z1182,Z2221,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u27 Z520 27),(R u85 Z1490 85),(R u63 Z2388 63),Z3661⟩,⟨(R u79 Z764 79),Z1821,Z2642,Z3931⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4128,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1035,(R Z2059 u100 100),(R u121 Z2940 121)⟩,⟨Z400,(R u57 (R u27 Z1239 27) 57),(R Z2275 u100 100),Z3326⟩,⟨Z567,Z1544,Z2444,Z3752⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1890 101),(R u120 Z2680 120),Z4004⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4165,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2135,(R Z3100 u122 122)⟩,⟨Z455,Z1316,Z2329,Z3469⟩,⟨Z614,(R u101 (R u65 Z1698 65) 101),Z2482,Z3820⟩,⟨Z883,(R u37 Z1913 37),(R (R Z2776 u50 50) u56 56),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4089,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u27 Z945 27),(R u37 Z1974 37),(R Z2858 u127 127)⟩,⟨Z179,(R u21 Z1141 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3188⟩,⟨(R u78 Z498 78),(R (R Z1443 u91 91) u96 96),Z2369,Z3551⟩,⟨(R u78 Z709 78),Z1782,Z2604,Z3913⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4111 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1011 u28 28) u148 148),Z2022,(R u57 Z2923 57)⟩,⟨(R u79 Z343 79),(R u32 Z1196 32),Z2253,(R u120 Z3301 120)⟩,⟨(R u27 Z532 27),(R u32 Z1501 32),(R Z2404 u15 15),Z3668⟩,⟨(R u79 Z772 79),(R (R Z1839 u44 44) u164 164),Z2646,Z3937⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4135,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1039,(R u57 Z2074 57),(R u121 Z2944 121)⟩,⟨Z404,(R u57 (R u27 Z1251 27) 57),(R u37 Z2284 37),Z3384⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3757⟩,⟨(R u79 Z812 79),(R u101 Z1895 101),(R u114 Z2688 114),Z4014⟩⟩,⟨⟨Z149,(R u21 Z1080 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3105⟩,⟨Z469,(R Z1336 u122 122),Z2340,Z3488⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1723,Z2486,Z3824⟩,⟨(R Z906 u50 50),(R u101 Z1934 101),(R u120 Z2793 120),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4093,(R u65 Z22 65),(R u65 Z22 65)⟩,Z959,(R u101 Z1987 101),(R u120 Z2896 120)⟩,⟨(R u78 Z284 78),(R u85 Z1157 85),Z2204,Z3200⟩,⟨(R u78 Z502 78),(R u21 Z1456 21),(R u78 Z2373 78),Z3635⟩,⟨(R u78 Z720 78),Z1791,(R (R Z2615 u59 59) u179 179),Z3921⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4117,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1016,(R Z2035 u56 56),(R u57 Z2927 57)⟩,⟨Z353,(R u120 Z1215 120),Z2261,(R (R Z3313 u96 96) u127 127)⟩,⟨(R u79 Z543 79),(R u32 Z1513 32),(R u79 Z2415 79),Z3692⟩,⟨(R u79 Z776 79),(R (R Z1844 u44 44) u164 164),Z2657,Z3989⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4148,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1050 21),(R u121 Z2096 121),(R u121 Z3039 121)⟩,⟨(R u1 Z420 1),(R Z1282 u91 91),(R u101 Z2307 101),Z3418⟩,⟨Z601,(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160),Z2472,Z3773⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2716 21) 37),(R Z4022 u100 100)⟩⟩,⟨⟨Z155,(R u85 Z1103 85),Z2158,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z479,(R Z1340 u122 122),(R Z2351 u14 14),Z3500⟩,⟨(R u78 Z651 78),(R Z1737 u50 50),(R u121 (R u114 Z2516 114) 121),Z3868⟩,⟨(R u114 Z922 114),(R u101 Z1938 101),(R u114 Z2797 114),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4099,(R u65 Z27 65),(R u65 Z27 65)⟩,Z981,(R u101 Z1997 101),(R u120 Z2903 120)⟩,⟨(R u78 Z291 78),(R u85 Z1168 85),Z2217,(R Z3207 u122 122)⟩,⟨Z509,(R u85 Z1482 85),Z2382,Z3642⟩,⟨(R u79 Z751 79),Z1811,Z2630,Z3927⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4122,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1026,(R u120 Z2051 120),(R u121 Z2936 121)⟩,⟨Z383,(R u120 Z1224 120),(R Z2270 u100 100),Z3321⟩,⟨(R u79 Z556 79),(R u78 Z1532 78),(R Z2429 u127 127),Z3745⟩,⟨(R u32 Z796 32),(R u37 Z1878 37),(R u120 (R u114 Z2674 114) 120),Z3996⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4156,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1064 85),(R u121 Z2109 121),Z3096⟩,⟨(R u65 Z440 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3427⟩,⟨Z610,(R u37 (R u1 Z1672 1) 37),Z2478,Z3810⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1908 37),(R u101 (R u85 Z2742 85) 101),Z4027⟩⟩,⟨⟨Z159,(R u85 Z1109 85),(R Z2168 u122 122),(R u121 Z3150 121)⟩,⟨(R u78 Z486 78),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2358,Z3517⟩,⟨(R u78 Z700 78),(R u114 Z1758 114),(R (R u114 Z2588 114) u122 122),Z3901⟩,⟨Z926,Z1958,(R u63 Z2823 63),(R Z4079 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4084,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u27 Z941 27),(R u37 Z1970 37),(R u120 Z2839 120)⟩,⟨Z173,Z1129,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z495,Z1440,Z2366,Z3525⟩,⟨(R u78 Z705 78),Z1773,Z2594,Z3908⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4107 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,Z992,Z2011,(R u120 Z2909 120)⟩,⟨(R u79 Z334 79),(R u32 Z1187 32),Z2222,(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨Z521,(R u85 Z1493 85),(R u63 Z2390 63),Z3663⟩,⟨(R u79 Z765 79),Z1822,Z2643,Z3933⟩⟩,⟨⟨⟨Z87,Z4130,Z87,Z87⟩,Z1036,Z2064,(R u121 Z2941 121)⟩,⟨Z401,(R u57 Z1242 57),Z2276,Z3327⟩,⟨Z576,(R u78 Z1545 78),Z2450,Z3754⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1891 101),Z2682,Z4007⟩⟩,⟨⟨(R u65 Z130 65),Z1076,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3101 u122 122)⟩,⟨Z459,Z1319,Z2330,Z3470⟩,⟨Z615,(R u101 (R u65 Z1703 65) 101),Z2483,Z3821⟩,⟨Z894,(R u37 Z1914 37),(R u120 (R u114 Z2790 114) 120),Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4090,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z946,(R Z1983 u167 167),(R u120 Z2887 120)⟩,⟨Z181,(R u21 Z1142 21),(R (R Z2196 u59 59) u171 171),Z3192⟩,⟨Z499,(R (R Z1445 u91 91) u96 96),(R u78 Z2370 78),Z3602⟩,⟨(R u78 Z717 78),Z1785,Z2606,Z3915⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4112 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1013 u28 28) u148 148),Z2026,(R u57 Z2924 57)⟩,⟨(R u79 Z344 79),(R u32 Z1199 32),Z2255,Z3302⟩,⟨(R Z534 u15 15),(R u32 Z1504 32),Z2409,Z3670⟩,⟨(R u79 Z773 79),(R (R Z1840 u44 44) u164 164),Z2647,Z3938⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4136,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1040,(R u57 Z2076 57),(R (R u121 Z2945 121) u122 122)⟩,⟨Z405,(R u121 Z1268 121),(R u37 Z2287 37),Z3412⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u32 Z1620 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3765⟩,⟨(R u78 Z814 78),(R u101 Z1896 101),(R u120 Z2691 120),Z4017⟩⟩,⟨⟨Z150,(R u21 Z1081 21),Z2152,(R u63 (R u57 Z3106 57) 63)⟩,⟨Z473,(R Z1337 u122 122),Z2341,Z3491⟩,⟨(R u79 (R u78 Z645 78) 79),Z1725,Z2487,Z3825⟩,⟨(R Z908 u50 50),(R u101 Z1935 101),(R u120 Z2794 120),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4094,(R u65 Z23 65),(R u65 Z23 65)⟩,Z968,(R u101 Z1988 101),(R u120 Z2899 120)⟩,⟨(R u78 Z287 78),(R u85 Z1159 85),Z2205,Z3204⟩,⟨(R u78 Z503 78),(R u85 Z1475 85),(R u78 Z2374 78),Z3637⟩,⟨(R u78 Z721 78),Z1808,(R (R Z2616 u59 59) u179 179),Z3922⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4118,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1017,(R u120 Z2045 120),(R u57 Z2928 57)⟩,⟨Z372,(R u120 Z1218 120),Z2262,Z3317⟩,⟨(R u79 Z545 79),(R u32 Z1515 32),(R u79 Z2417 79),Z3694⟩,⟨Z777,(R u37 Z1873 37),Z2667,Z3991⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4149,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1052 21),(R u121 Z2100 121),Z3052⟩,⟨(R Z429 u137 137),Z1288,(R u101 Z2310 101),Z3420⟩,⟨Z604,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2474,Z3774⟩,⟨(R u21 (R u1 Z842 1) 21),Z1905,(R u37 (R u21 Z2719 21) 37),Z4023⟩⟩,⟨⟨Z156,(R u85 Z1104 85),(R Z2164 u122 122),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R Z480 u14 14),(R u27 Z1355 27),(R Z2353 u14 14),Z3501⟩,⟨(R u78 Z654 78),(R u114 Z1755 114),(R u114 Z2579 114),Z3895⟩,⟨Z923,(R u101 Z1939 101),(R u114 Z2798 114),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4100,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z983 u91 91),(R u101 Z1998 101),(R u120 Z2905 120)⟩,⟨(R u78 Z293 78),(R u85 Z1169 85),Z2218,(R Z3209 u122 122)⟩,⟨Z512,(R u85 Z1484 85),Z2383,Z3645⟩,⟨(R u79 Z755 79),(R Z1813 u100 100),Z2636,(R Z3928 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4124,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1028,Z2052,(R u121 Z2937 121)⟩,⟨Z386,(R u120 Z1227 120),(R Z2271 u100 100),Z3322⟩,⟨(R Z562 u91 91),Z1533,Z2435,Z3746⟩,⟨(R u32 Z797 32),(R u37 Z1879 37),(R u114 Z2675 114),Z3997⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4157,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1066 85),Z2112,Z3097⟩,⟨(R u65 Z446 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3428⟩,⟨Z611,(R u37 (R u1 Z1677 1) 37),Z2479,Z3816⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1910 37),(R u101 (R u85 Z2745 85) 101),Z4028⟩⟩,⟨⟨Z160,(R u85 Z1110 85),(R Z2169 u122 122),(R Z3155 u127 127)⟩,⟨Z488,(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),(R u78 Z2359 78),Z3519⟩,⟨(R u78 Z701 78),(R Z1760 u100 100),(R (R u114 Z2589 114) u122 122),Z3904⟩,⟨(R u114 Z927 114),(R u37 Z1959 37),(R u63 Z2824 63),(R Z4080 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4085,(R u1 Z9 1),(R u1 Z9 1)⟩,Z943,(R u37 Z1971 37),(R u120 Z2842 120)⟩,⟨Z175,(R u21 Z1130 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z496 78),(R (R Z1441 u91 91) u96 96),Z2367,Z3545⟩,⟨(R u78 Z706 78),Z1774,Z2600,Z3909⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4108 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,Z993,Z2016,(R u120 Z2910 120)⟩,⟨(R u79 Z335 79),(R u32 Z1190 32),Z2250,(R (R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨(R u27 Z522 27),Z1496,(R u63 Z2394 63),Z3665⟩,⟨(R u79 Z766 79),Z1824,Z2644,Z3934⟩⟩,⟨⟨⟨Z88,Z4131,Z88,Z88⟩,Z1037,(R u57 Z2067 57),(R u121 Z2942 121)⟩,⟨Z402,(R u57 Z1245 57),(R u37 Z2278 37),Z3328⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u78 Z1546 78),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3755⟩,⟨(R u79 Z808 79),(R u101 Z1892 101),(R u120 (R u114 Z2684 114) 120),Z4008⟩⟩,⟨⟨Z139,(R u21 Z1077 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3102 u122 122)⟩,⟨Z462,Z1325,Z2332,Z3471⟩,⟨Z616,(R u101 (R u65 Z1704 65) 101),Z2484,Z3822⟩,⟨Z897,(R u101 Z1932 101),(R u120 (R u114 Z2791 114) 120),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4091,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z954 27),(R u101 Z1985 101),(R u120 Z2889 120)⟩,⟨Z184,(R (R Z1154 u31 31) u151 151),Z2198,Z3198⟩,⟨Z500,Z1447,(R u78 Z2371 78),Z3613⟩,⟨(R u78 Z718 78),Z1787,Z2607,Z3916⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4114,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1014 u28 28) u148 148),Z2029,(R u57 Z2925 57)⟩,⟨(R u79 Z346 79),(R Z1205 u56 56),Z2256,(R u120 Z3304 120)⟩,⟨(R u79 Z539 79),Z1507,(R u79 Z2412 79),Z3689⟩,⟨(R u79 Z774 79),(R (R Z1842 u44 44) u164 164),Z2655,Z3982⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4138,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1041,(R u57 Z2080 57),(R u121 Z3027 121)⟩,⟨Z406,(R u121 Z1271 121),(R u37 Z2290 37),Z3415⟩,⟨Z595,(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),Z2467,Z3767⟩,⟨(R u78 Z816 78),(R u101 Z1898 101),Z2700,Z4020⟩⟩,⟨⟨Z151,(R u21 Z1083 21),Z2154,(R u57 Z3111 57)⟩,⟨Z474,(R Z1338 u122 122),Z2343,Z3495⟩,⟨(R u79 (R u78 Z647 78) 79),Z1727,Z2488,Z3854⟩,⟨Z920,(R u101 Z1936 101),(R u120 Z2795 120),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4097,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,(R u101 Z1995 101),(R u120 Z2900 120)⟩,⟨(R u78 Z288 78),(R u85 Z1166 85),Z2206,(R Z3205 u122 122)⟩,⟨(R u78 Z504 78),(R u85 Z1478 85),(R u78 Z2375 78),Z3639⟩,⟨(R u78 Z722 78),Z1809,(R (R Z2618 u59 59) u179 179),Z3923⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4119,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1018,Z2046,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z375 u136 136),Z1220,Z2265,Z3318⟩,⟨Z547,Z1518,(R u79 Z2421 79),Z3696⟩,⟨(R u32 Z794 32),(R u37 Z1874 37),(R (R Z2668 u50 50) u56 56),Z3992⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4151,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u121 Z2102 121),Z3085⟩,⟨(R u65 Z434 65),Z1305,(R u101 Z2311 101),Z3424⟩,⟨Z606,Z1659,Z2475,Z3794⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1906 37),(R u37 (R u21 Z2720 21) 37),Z4024⟩⟩,⟨⟨Z157,(R u85 Z1107 85),(R Z2166 u122 122),(R u121 Z3137 121)⟩,⟨(R Z481 u14 14),(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),(R Z2354 u14 14),Z3505⟩,⟨(R u79 Z656 79),Z1756,(R u114 Z2583 114),Z3899⟩,⟨(R u114 Z924 114),(R u101 Z1940 101),Z2799,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4103 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z988 u91 91),(R u101 Z1999 101),(R u120 Z2906 120)⟩,⟨(R Z296 u69 69),(R u85 Z1170 85),Z2219,(R Z3210 u122 122)⟩,⟨(R u27 Z515 27),(R u85 Z1487 85),(R u63 Z2385 63),Z3649⟩,⟨(R u79 Z759 79),(R Z1814 u100 100),Z2639,Z3929⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4126,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1030,(R u120 Z2053 120),(R u121 Z2938 121)⟩,⟨Z389,(R Z1229 u96 96),(R Z2273 u100 100),Z3323⟩,⟨Z565,(R u78 Z1536 78),Z2437,Z3747⟩,⟨(R (R Z799 u14 14) u15 15),(R u37 (R Z1888 u5 5) 37),(R u114 Z2677 114),Z3998⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4158,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1068 85),Z2117,Z3098⟩,⟨(R u65 Z449 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3430⟩,⟨Z612,(R u37 (R u1 Z1678 1) 37),Z2480,Z3817⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1911 37),(R u101 (R u85 Z2746 85) 101),Z4029⟩⟩,⟨⟨Z161,(R u85 Z1111 85),Z2170,Z3158⟩,⟨Z489,Z1434,Z2361,Z3521⟩,⟨(R u78 Z702 78),Z1765,(R (R u114 Z2591 114) u122 122),Z3905⟩,⟨(R u114 Z929 114),(R u37 Z1960 37),(R u63 Z2826 63),Z4081⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
