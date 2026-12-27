import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s2601304 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100067638165556) (lf 57349) (lf 57349)) (lf 8560081976655523119240) (lf 876635) (lf 8523735143)) (node (node (lf 110510650499205) (lf 15772336214) (lf 110510650499205) (lf 110510650499205)) (lf 401453) (lf 123709085573265) (lf 114248139091603012690067514)) (node (lf 117110136283283) (lf 16845856923) (lf 68725987057755) (lf 3178761)) (node (lf 794657) (lf 11953832472922519257092) (lf 1099008067021586628) (lf 3309923))) (node (node (node (lf 1089541) (lf 116560447045686) (lf 1089541) (lf 1089541)) (lf 1053944579064430754) (lf 6241755205) (lf 7449976881)) (node (node (lf 1216014781417381894) (lf 16644923512) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 12282405043) (lf 14295916691) (lf 141304224768221)) (node (lf 1761431) (lf 8389107765) (lf 123709890978005) (lf 3227941)) (node (lf 29139809902597) (lf 43435608825863) (lf 128108608413863) (lf 10939924496))) (node (node (node (lf 7231862348606289805445) (lf 15033983072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12684992653) (lf 5436465223) (lf 2056437)) (node (lf 7674566190327676371080) (lf 34638307680295) (lf 990909030104334484) (lf 69827176546398)) (node (lf 87970997764232) (lf 11732696719070832541742) (lf 69825498701903) (lf 3309875)) (node (lf 56628003282983) (lf 127007486173319) (lf 8121032745) (lf 11275624488))) (node (node (node (lf 13356032135) (lf 13422649416) (lf 13356032135) (lf 13356032135)) (lf 11879702671) (lf 1712209) (lf 16980549845)) (node (lf 12013723795) (lf 2039991) (lf 14430027926) (lf 141304224751841)) (node (lf 414348759649124364) (lf 4161142816) (lf 123709890896033) (lf 3244363)) (node (lf 6715398561535624495238) (lf 468418346611146760) (lf 1007723) (lf 16912769148)))) (node (node (node (node (lf 548883) (lf 116560312827956) (lf 548883) (lf 548883)) (lf 483375) (lf 1794253) (lf 8523735087)) (node (node (lf 11342585993) (lf 126458870415456) (lf 11342585993) (lf 11342585993)) (lf 401425) (lf 123709085524113) (lf 17114816731)) (node (lf 117110136283269) (lf 499771) (lf 8389369947) (lf 3293453)) (node (lf 15100813457) (lf 112713432342661) (lf 1099008066618687652) (lf 3309933))) (node (node (node (lf 2483200005) (lf 12214689846) (lf 2483200005) (lf 2483200005)) (lf 7315267629) (lf 14027432133) (lf 60480388137040)) (node (node (lf 13892722831) (lf 17047576702) (lf 13892722831) (lf 13892722831)) (lf 12282388627) (lf 8043744303020015894674) (lf 141304224522429)) (node (lf 12282159251) (lf 103916332548268) (lf 139103322218709) (lf 3211559)) (node (lf 95119098552453) (lf 56630687883271) (lf 1071984270166999206) (lf 9664225296))) (node (node (node (lf 4764803079) (lf 1925187) (lf 4764803079) (lf 4764803079)) (lf 1433647) (lf 7449731143) (lf 2056419)) (node (lf 7674638256168252833928) (lf 34088551858214) (lf 1098999269653250196) (lf 141304358985967)) (node (lf 14698111123) (lf 12819292335) (lf 12913153249393756520526) (lf 3178821)) (node (lf 56628540203047) (lf 8486430125394151096454) (lf 15638257865) (lf 548899))) (node (node (node (lf 40134925950981) (lf 139651399532616) (lf 40134925950981) (lf 40134925950981)) (lf 16040452263) (lf 53331750412305) (lf 16443416757)) (node (lf 7748434236364146507923) (lf 2039977) (lf 8255152219) (lf 141304157634784)) (node (lf 12819112091) (lf 581699) (lf 123709823778976) (lf 3178833)) (node (lf 26940786663461) (lf 128106595147913) (lf 2056427) (lf 11274838056)))) (node (node (node (node (lf 1335429) (lf 12080472116) (lf 1335429) (lf 1335429)) (lf 1417379) (lf 1925327) (lf 140203773452495)) (node (node (lf 7379454313395251101828) (lf 138553498501216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 97318457409680) (lf 1728595) (lf 2072701)) (node (lf 47832446984199) (lf 4094074925) (lf 68725987057741) (lf 3293461)) (node (lf 417827) (lf 14295867589) (lf 61029808136231) (lf 3309935))) (node (node (node (lf 11074084997) (lf 139650191573046) (lf 11074084997) (lf 11074084997)) (lf 7315234829) (lf 14832738501) (lf 59380607877168)) (node (lf 927837190414786694) (lf 32988906012708) (lf 50583239802900) (lf 9445872513900345000124)) (node (lf 14429642887) (lf 1564735) (lf 1135030266232520916) (lf 3326247)) (node (lf 11342749829) (lf 118211393167559) (lf 1908841) (lf 117657408552976))) (node (node (node (lf 9597689991) (lf 16912449603) (lf 9597689991) (lf 9597689991)) (lf 4228243495) (lf 4058707078566841466894) (lf 1859763)) (node (lf 1812127763) (lf 12819292339) (lf 51682885648454) (lf 140754603163886)) (node (lf 4093861909) (lf 1144019321196298414) (lf 53332690051153) (lf 3162439)) (node (lf 88859811120685952352403462) (lf 44535120453701) (lf 16712016073) (lf 14228414548))) (node (node (node (lf 9731907719) (lf 14227955796) (lf 9731907719) (lf 9731907719)) (lf 1450033) (lf 53331750395921) (lf 17249018089)) (node (lf 46732801122323) (lf 4094124083) (lf 14832853203) (lf 3219847)) (node (lf 87971266216078) (lf 1630403) (lf 1153045214430625952) (lf 3244383)) (node (lf 468396903785332744) (lf 1044949476249747592) (lf 7315497005) (lf 117659019165736)))) (node (node (node (node (lf 1597575) (lf 139650057355316) (lf 1597575) (lf 1597575)) (lf 1532079) (lf 1679437) (lf 1144045712696983758)) (node (node (lf 112709673787525) (lf 136354877866086) (lf 112709673787525) (lf 112709673787525)) (lf 3557187603) (lf 6107619411) (lf 68727664902204)) (node (lf 12282159251) (lf 8389107757) (lf 6241820749) (lf 3326231)) (node (lf 1466531) (lf 7822338331541218279556) (lf 495453140528185382) (lf 3195259))) (node (node (node (lf 13221601413) (lf 14228676692) (lf 13221601413) (lf 13221601413)) (lf 15906250925) (lf 14832738445) (lf 811091)) (node (lf 2951695242168969052168) (lf 12685058213) (lf 121510330785989) (lf 2089087)) (node (lf 1319063) (lf 8523341879) (lf 53332690034775) (lf 3260715)) (node (lf 6641602578041397330052) (lf 118210990497927) (lf 66527500755017) (lf 136349106503696))) (node (node (node (lf 11208351879) (lf 116561655005256) (lf 11208351879) (lf 11208351879)) (lf 7449600047) (lf 16040714439) (lf 2040053)) (node (lf 10134659219) (lf 855784546461073558) (lf 118211661586583) (lf 140204511707326)) (node (lf 6241624097) (lf 4094042145) (lf 53332622934048) (lf 3293511)) (node (lf 127004935774343) (lf 468418346611163204) (lf 1925227) (lf 1335403))) (node (node (node (lf 13490004103) (lf 139652204838996) (lf 13490004103) (lf 13490004103)) (lf 401455) (lf 6510223377) (lf 8389615707)) (node (lf 46732801122309) (lf 12819341499) (lf 16846119067) (lf 3293443)) (node (lf 104463940632718) (lf 46734412161093) (lf 15906709731) (lf 3342687)) (node (lf 11342766217) (lf 745549) (lf 15906480301) (lf 15771959336))))) (node (node (node (node (node (lf 155653) (lf 12080144436) (lf 155653) (lf 155653)) (lf 385069) (lf 12175328519692063703106) (lf 7449927759)) (node (node (lf 11342520453) (lf 136353804124246) (lf 11342520453) (lf 11342520453)) (lf 3288670225) (lf 123709085556937) (lf 17114833147)) (node (lf 12147925125) (lf 9224227824150620029082) (lf 6510321755) (lf 3211529)) (node (lf 6509830161) (lf 11953868503918561476612) (lf 1099008067021586596) (lf 3342691))) (node (node (node (lf 1409359877) (lf 117659958689846) (lf 1409359877) (lf 1409359877)) (lf 1417261) (lf 7315497029) (lf 7449747505)) (node (node (lf 9731956871) (lf 16912449643) (lf 9731956871) (lf 9731956871)) (lf 12550840499) (lf 14698602707) (lf 141304224719037)) (node (lf 12282159239) (lf 8389107757) (lf 139103322218715) (lf 3309861)) (node (lf 29140078338053) (lf 56630687899719) (lf 127008828350631) (lf 92368640737296))) (node (node (node (lf 1105927) (lf 15435874371) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 6376005711) (lf 2007267)) (node (lf 7674638247921714299016) (lf 34638307680279) (lf 1098999269653364884) (lf 69827176546366)) (node (lf 1269787) (lf 12819325111) (lf 69825364451415) (lf 3162431)) (node (lf 30239321546759) (lf 127008023044231) (lf 7047028777) (lf 12080021539))) (node (node (node (lf 7305658333200028598407) (lf 15772221512) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040468655) (lf 53331750412361) (lf 16980549813)) (node (lf 14161207443) (lf 1482921) (lf 118211594469526) (lf 141304291885304)) (node (lf 414364153214615564) (lf 4026925088) (lf 141302345474209) (lf 3260747)) (node (lf 8486322024707362447522) (lf 114912455614661) (lf 1941739) (lf 17046986878)))) (node (node (node (node (lf 9518817198302440767492) (lf 117659824472116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 876591) (lf 1925325) (lf 69826438291535)) (node (node (lf 13490069641) (lf 15033262176) (lf 13490069641) (lf 13490069641)) (lf 97318524493969) (lf 1008921229322191048) (lf 17114816699)) (node (lf 954862087049461892) (lf 8389107771) (lf 53332555767885) (lf 3326221)) (node (lf 15100813457) (lf 14295834821) (lf 1099008067021340836) (lf 3342701))) (node (node (node (lf 4630683653) (lf 15772074038) (lf 4630683653) (lf 4630683653)) (lf 4094009381) (lf 14832771277) (lf 60480388137008)) (node (node (lf 11745222791) (lf 138555109113976) (lf 11745222791) (lf 11745222791)) (lf 12550824083) (lf 1744981) (lf 139104127525053)) (node (lf 14429642899) (lf 138551150198964) (lf 139103322218701) (lf 3227943)) (node (lf 11611218085) (lf 98530627489893313900199942) (lf 1044962122311188646) (lf 13087408144))) (node (node (node (lf 2617434119) (lf 1925315) (lf 2617434119) (lf 2617434119)) (lf 3288719399) (lf 5302181903) (lf 2056403)) (node (lf 1204243) (lf 34088551858198) (lf 1761367) (lf 141304358985919)) (node (lf 14698373275) (lf 140200551833775) (lf 12913288357932669026382) (lf 3227973)) (node (lf 56628540137479) (lf 8486466154191170060422) (lf 15638257833) (lf 1335363))) (node (node (node (lf 40134926016521) (lf 117661971955796) (lf 40134926016521) (lf 40134926016521)) (lf 12819226767) (lf 53331750395977) (lf 2039929)) (node (lf 1220629) (lf 136351657132200) (lf 6376087635) (lf 3162371)) (node (lf 12819112087) (lf 680003) (lf 140752589652128) (lf 3211601)) (node (lf 22542605918217) (lf 1044949476249747652) (lf 1941613) (lf 13087604776)))) (node (node (node (node (lf 1597573) (lf 15772057652) (lf 1597573) (lf 1597573)) (lf 1532077) (lf 1794243) (lf 140203773452463)) (node (node (lf 3020038157) (lf 139653010145376) (lf 3020038157) (lf 3020038157)) (lf 1466419) (lf 5839167571) (lf 68727732019261)) (node (lf 1252030384766599174) (lf 499765) (lf 6510321741) (lf 3211543)) (node (lf 811043) (lf 117111747289221) (lf 495453140528414790) (lf 3252619))) (node (node (node (lf 13221568645) (lf 13422362691) (lf 13221568645) (lf 13221568645)) (lf 11879686309) (lf 15906480325) (lf 1007715)) (node (lf 44533509398541) (lf 32988906012692) (lf 46734747664404) (lf 9445872513899808129212)) (node (lf 14429905047) (lf 4228341815) (lf 1135030266232520908) (lf 3162411)) (node (lf 12148121765) (lf 127007486189767) (lf 8121032807) (lf 123154966773776))) (node (node (node (lf 10134560903) (lf 16913031292) (lf 10134560903) (lf 10134560903)) (lf 3154436111) (lf 14027448519) (lf 1728691)) (node (lf 3422740499) (lf 12819292327) (lf 51682885648406) (lf 1153061709118554302)) (node (lf 6241624091) (lf 4228358193) (lf 53332690051105) (lf 3211591)) (node (lf 96218610196615) (lf 40136939708425) (lf 16712016041) (lf 14362632278))) (node (node (node (lf 92918464454791) (lf 15772319828) (lf 92918464454791) (lf 92918464454791)) (lf 3288719401) (lf 6510223433) (lf 140754200461544)) (node (lf 3556941829) (lf 8254890043) (lf 16846135515) (lf 3227907)) (node (lf 104464343318678) (lf 1728707) (lf 1859683) (lf 3277151)) (node (lf 468400752277372936) (lf 1044949476249731208) (lf 13429788191944845393964) (lf 123156577386536)))) (node (node (node (node (lf 1335443) (lf 12214362166) (lf 1335443) (lf 1335443)) (lf 1925295) (lf 5436448837) (lf 1076488969238724782)) (node (node (lf 112161729937549) (lf 138553901154406) (lf 112161729937549) (lf 112161729937549)) (lf 3959873587) (lf 5839151123) (lf 68727664771132)) (node (lf 14429642899) (lf 1024061) (lf 8389369941) (lf 3244315)) (node (lf 1859747) (lf 1630279) (lf 495452590436827174) (lf 3219847))) (node (node (node (lf 11074183301) (lf 14362001475) (lf 11074183301) (lf 11074183301)) (lf 12684992677) (lf 15906480269) (lf 811059)) (node (lf 2951695242168969035784) (lf 12148056213) (lf 121510330785941) (lf 69827243663455)) (node (lf 1237129) (lf 8523341871) (lf 69825498701915) (lf 3309867)) (node (lf 1368103) (lf 127007083520135) (lf 66527500754985) (lf 138548129792016))) (node (node (node (lf 13355835527) (lf 117661166649416) (lf 13355835527) (lf 13355835527)) (lf 4058562945784431820814) (lf 13893165199) (lf 16712114389)) (node (lf 10403094675) (lf 12282405033) (lf 14430126278) (lf 141304359002361)) (node (lf 6241624085) (lf 34088887386144) (lf 53332622835744) (lf 3342663)) (node (lf 127005875364007) (lf 360328107062231048) (lf 893035) (lf 1925283))) (node (node (node (lf 110512261111943) (lf 123159664394326) (lf 110512261111943) (lf 110512261111943)) (lf 3288703017) (lf 101553310987325458780586000) (lf 8389615675)) (node (lf 10182981059645083369476) (lf 12685107355) (lf 1126020867820241050) (lf 3318163)) (node (lf 1318945) (lf 42336097181701) (lf 15638225093) (lf 3162467)) (node (lf 15637749927) (lf 647235) (lf 139104127393965) (lf 136350717116456))))) (node (node (node (node (node (lf 548869) (lf 13087703092) (lf 548869) (lf 548869)) (lf 483373) (lf 1695949) (lf 7449927727)) (node (node (lf 13490004101) (lf 138552827412566) (lf 13490004101) (lf 13490004101)) (lf 401449) (lf 114912724066449) (lf 16980599003)) (node (lf 14295408773) (lf 1548349) (lf 68725718605909) (lf 3326217)) (node (lf 1319057) (lf 117111747322053) (lf 1062977070576468132) (lf 3178861))) (node (node (node (lf 2483101701) (lf 123157516910646) (lf 2483101701) (lf 2483101701)) (lf 3288703013) (lf 5167947789) (lf 7315726385)) (node (node (lf 113809185431687) (lf 16913358972) (lf 113809185431687) (lf 113809185431687)) (lf 12148170899) (lf 14430134419) (lf 141304224653533)) (node (lf 14429642887) (lf 139100906021045) (lf 139103053766869) (lf 3326245)) (node (lf 10773096719422698307588) (lf 47833655336967) (lf 131407143297191) (lf 98965710602256))) (node (node (node (lf 1543577607) (lf 15436636262) (lf 1543577607) (lf 1543577607)) (lf 15906218125) (lf 7449747535) (lf 2007251)) (node (lf 7674638256168252850316) (lf 30239992635415) (lf 1098995421161226388) (lf 69827176415294)) (node (lf 1270064576834265106) (lf 140200551866551) (lf 69825364418639) (lf 3277119)) (node (lf 56628540153895) (lf 8486466157489772093634) (lf 66527500509225) (lf 12080930868))) (node (node (node (lf 1122313) (lf 136352864600136) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 5436465225) (lf 2007253)) (node (lf 12013756563) (lf 16711590057) (lf 1794139) (lf 141304291885280)) (node (lf 414364152811913228) (lf 1597507) (lf 141302345375905) (lf 3293515)) (node (lf 8486285992611741450374) (lf 110514274869385) (lf 1958123) (lf 98967321215016)))) (node (node (node (node (lf 1106053) (lf 123157382692916) (lf 1106053) (lf 1106053)) (lf 10994736881380318609442) (lf 1695939) (lf 69826438291503)) (node (node (lf 110512261177481) (lf 15772418144) (lf 110512261177481) (lf 110512261177481)) (lf 97318390276241) (lf 941365585509941392) (lf 16846119099)) (node (lf 1237015) (lf 68723570860085) (lf 68725987057749) (lf 3211535)) (node (lf 303139) (lf 117111478853765) (lf 1892455) (lf 3211631))) (node (node (node (lf 4630814725) (lf 136351656640566) (lf 4630814725) (lf 4630814725)) (lf 7315234853) (lf 15906513101) (lf 60480387940400)) (node (node (lf 13892706439) (lf 139654620758136) (lf 13892706439) (lf 13892706439)) (lf 6863008549520194945170) (lf 51132995510293) (lf 9445872513900345131228)) (node (lf 118209782145171) (lf 138551150198956) (lf 139103053717709) (lf 3260711)) (node (lf 99517145063557) (lf 98531217785703672605851654) (lf 1071984270166769830) (lf 109960827043856))) (node (node (node (lf 4764917767) (lf 16643981379) (lf 4764917767) (lf 4764917767)) (lf 4228259887) (lf 7449862223) (lf 2056371)) (node (lf 1543675923) (lf 30239925518358) (lf 52232641470487) (lf 141304358887615)) (node (lf 119859250946194) (lf 17114325175) (lf 12913288357382577635406) (lf 3293509)) (node (lf 88858040197222780681601030) (lf 8486466157489704943750) (lf 136904835915977) (lf 1597603))) (node (node (node (lf 9740061023700435124228) (lf 123159530176596) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16040583343) (lf 5436448841) (lf 17249018101)) (node (lf 3556941843) (lf 1531963) (lf 8255168603) (lf 3187075)) (node (lf 10403111055) (lf 811075) (lf 1153045214430625952) (lf 3277149)) (node (lf 26940786647049) (lf 936859236700815496) (lf 8389501005) (lf 109962437656616)))) (node (node (node (node (lf 1204359) (lf 136351522422836) (lf 1204359) (lf 1204359)) (lf 1925293) (lf 1925339) (lf 131407143362735)) (node (node (lf 9887797121270329483268) (lf 15435915366) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3691421747) (lf 6107603027) (lf 68727731888189)) (node (lf 1252047976952643590) (lf 8389107765) (lf 8389402717) (lf 3277079)) (node (lf 1351843) (lf 13758931077) (lf 495453140528414758) (lf 3162491))) (node (node (node (lf 10000375941) (lf 13423370312) (lf 10000375941) (lf 10000375941)) (lf 12685025453) (lf 13758931085) (lf 1007699)) (node (lf 44532435656713) (lf 29140413874196) (lf 414377900465750036) (lf 9335178535360133824700)) (node (lf 118209782145159) (lf 8523341883) (lf 1135028616763703500) (lf 3195179)) (node (lf 11611185285) (lf 113812943986823) (lf 7047274569) (lf 126453501706256))) (node (node (node (lf 11208302727) (lf 17046683715) (lf 11208302727) (lf 11208302727)) (lf 7449468967) (lf 16040730831) (lf 1126034062429536434)) (node (lf 5570224147) (lf 100617327796375) (lf 47834259308566) (lf 140754603163838)) (node (lf 4093911061) (lf 4228358177) (lf 53332689952801) (lf 3227975)) (node (lf 127005338443943) (lf 44535120453641) (lf 15638012073) (lf 15033720928))) (node (node (node (lf 110510650499207) (lf 136353669906516) (lf 110510650499207) (lf 110510650499207)) (lf 3288719401) (lf 53331750363153) (lf 2056315)) (node (lf 5704425477) (lf 4228341811) (lf 14832853147) (lf 3252619)) (node (lf 104464343318670) (lf 1859779) (lf 13060772241828601151522) (lf 3293535)) (node (lf 468400752277356552) (lf 647245) (lf 16980484301) (lf 126455112319016)))) (node (node (node (node (lf 1597587) (lf 13087719478) (lf 1597587) (lf 1597587)) (lf 1532067) (lf 6241787981) (lf 1144045712696787118)) (node (node (lf 112161729912964) (lf 139653412798566) (lf 112161729912964) (lf 112161729912964)) (lf 3691405331) (lf 14430150867) (lf 563017030879117372)) (node (lf 1237127) (lf 4094074925) (lf 8389369933) (lf 3178789)) (node (lf 1351717) (lf 47834058006599) (lf 131407277777095) (lf 3277179))) (node (node (node (lf 13221666949) (lf 14362894422) (lf 13221666949) (lf 13221666949)) (lf 11611185293) (lf 8707854109071898083468) (lf 679987)) (node (lf 114908697059465) (lf 9002857884217955877012) (lf 121510330671253) (lf 69827243532351)) (node (lf 1319061) (lf 69823216705591) (lf 53332690001999) (lf 3326251)) (node (lf 30239724216359) (lf 127008023109831) (lf 57731273269289) (lf 139647641436176))) (node (node (node (lf 11208417415) (lf 123158724870216) (lf 11208417415) (lf 11208417415)) (lf 11879702695) (lf 16040714383) (lf 16712114357)) (node (lf 14161191059) (lf 1499317) (lf 14430126230) (lf 141304359002337)) (node (lf 6241624077) (lf 4161241136) (lf 53332488618016) (lf 3162443)) (node (lf 127005338427527) (lf 468414498119122952) (lf 909419) (lf 16643981347))) (node (node (node (lf 9731907717) (lf 126458199326806) (lf 9731907717) (lf 9731907717)) (lf 3288703017) (lf 123709085573321) (lf 8523833435)) (node (lf 12147925139) (lf 12819325083) (lf 1810525) (lf 3326211)) (node (lf 270353) (lf 46734143692805) (lf 15906709701) (lf 3195235)) (node (lf 11342749833) (lf 745551) (lf 1135037413930401964) (lf 138549740404776))))) (node (node (node (node (node (lf 155655) (lf 109963242962996) (lf 155655) (lf 155655)) (lf 876589) (lf 1679555) (lf 8523735119)) (node (node (lf 110512261111941) (lf 139652339056726) (lf 110512261111941) (lf 110512261111941)) (lf 3288670225) (lf 123709085556881) (lf 16980598971)) (node (lf 14295670933) (lf 4094124085) (lf 6241869909) (lf 3178765)) (node (lf 1843361) (lf 13758963909) (lf 1099005867595432100) (lf 3244397))) (node (node (node (lf 4630585349) (lf 126456051843126) (lf 4630585349) (lf 4630585349)) (lf 4094042157) (lf 7315628109) (lf 7315529777)) (node (node (lf 11745239183) (lf 17046683755) (lf 11745239183) (lf 11745239183)) (lf 12550856883) (lf 14698569875) (lf 141304224653501)) (node (lf 14429905047) (lf 139100905971885) (lf 123709890928845) (lf 3162407)) (node (lf 10773132750418740527108) (lf 56630687948871) (lf 1071984270166999238) (lf 100065222246416))) (node (node (node (lf 2617319431) (lf 876611) (lf 2617319431) (lf 2617319431)) (lf 8707709976289488437388) (lf 6375989319) (lf 2007219)) (node (lf 7674638256168252850312) (lf 34638307581975) (lf 9003002017000365523092) (lf 69826371108926)) (node (lf 12550627475) (lf 17114325179) (lf 105785658228184424664186958) (lf 3350935)) (node (lf 56627600613383) (lf 7896134315035445444742) (lf 16712016103) (lf 12215148598))) (node (node (node (lf 40134925950983) (lf 138551887888456) (lf 40134925950983) (lf 40134925950983)) (lf 11745419407) (lf 6510223439) (lf 2007221)) (node (lf 14161240211) (lf 2039989) (lf 6376104027) (lf 141304291852512)) (node (lf 10805797015) (lf 565315) (lf 140752589652176) (lf 3342667)) (node (lf 1384489) (lf 128107132035271) (lf 1925347) (lf 100066832859176)))) (node (node (node (node (lf 1204357) (lf 126455917625396) (lf 1204357) (lf 1204357)) (lf 1433773) (lf 1794255) (lf 110621361574202983892762670)) (node (node (lf 13490266249) (lf 136354475212896) (lf 13490266249) (lf 13490266249)) (lf 97318457409704) (lf 1008921229322190992) (lf 9372081034554964132026)) (node (lf 47832446984211) (lf 8389107771) (lf 6510321749) (lf 3178773)) (node (lf 319523) (lf 13490495621) (lf 61029808365639) (lf 3285391))) (node (node (node (lf 10000343173) (lf 138550679928886) (lf 10000343173) (lf 10000343173)) (lf 7315365933) (lf 14027432077) (lf 60480119504944)) (node (node (lf 13892968591) (lf 139654889193596) (lf 13892968591) (lf 13892968591)) (lf 1482805) (lf 50583239802948) (lf 9445872513900345131196)) (node (lf 12282159239) (lf 138551150149804) (lf 1008927827197329612) (lf 3309863)) (node (lf 12148088997) (lf 98531217821735768159698950) (lf 1071983720075411622) (lf 116557896908816))) (node (node (node (lf 4765048839) (lf 16644595832) (lf 4765048839) (lf 4765048839)) (lf 7449485359) (lf 7449731087) (lf 1859795)) (node (lf 3422724115) (lf 34088551759894) (lf 52232641372183) (lf 140204578824383)) (node (lf 4093911067) (lf 17114325167) (lf 1843297) (lf 3342661)) (node (lf 88859811084653856798556166) (lf 1646665) (lf 128108608430249) (lf 13423108168))) (node (node (node (lf 9740205138888510980100) (lf 126458065109076) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16040452239) (lf 6510223437) (lf 16712114409)) (node (lf 5704425491) (lf 4228358203) (lf 4501428942933745877018) (lf 3195139)) (node (lf 855771900466610318) (lf 1614019) (lf 140752589553824) (lf 3211615)) (node (lf 468400752277372964) (lf 1044945627757707400) (lf 8389500973) (lf 116559507521576)))) (node (node (node (node (lf 1335431) (lf 138550545711156) (lf 1335431) (lf 1335431)) (lf 1433763) (lf 1053962173398220994) (lf 140203773255855)) (node (node (lf 95117487743109) (lf 15772467302) (lf 95117487743109) (lf 95117487743109)) (lf 3959857203) (lf 5704933395) (lf 68727664902236)) (node (lf 1237139) (lf 499757) (lf 68725718556749) (lf 3293463)) (node (lf 1368227) (lf 14295801989) (lf 468430992672604198) (lf 3187075))) (node (node (node (lf 11074117765) (lf 14227767363) (lf 11074117765) (lf 11074117765)) (lf 11879686285) (lf 15906611405) (lf 1007667)) (node (lf 44533509398537) (lf 32988905898004) (lf 50583239688212) (lf 9445872510601273245884)) (node (lf 1237141) (lf 4228309039) (lf 1135030266232471756) (lf 3244331)) (node (lf 12148056197) (lf 127008023060679) (lf 7047274537) (lf 15771762704))) (node (node (node (lf 13355786375) (lf 17047249022) (lf 13355786375) (lf 13355786375)) (lf 4228243471) (lf 14027448463) (lf 16980582645)) (node (lf 3025491222364862709779) (lf 105015642742935) (lf 51682885550102) (lf 140754603065534)) (node (lf 6241394709) (lf 4228259873) (lf 53332622934096) (lf 3260743)) (node (lf 127005875314855) (lf 44535120437257) (lf 1117020816129196200) (lf 15436374118))) (node (node (node (lf 11342520455) (lf 138552693194836) (lf 11342520455) (lf 11342520455)) (lf 3288719377) (lf 5436416017) (lf 8523849851)) (node (lf 5704687637) (lf 4228341787) (lf 14698569883) (lf 3260675)) (node (lf 104464343285902) (lf 1613893) (lf 1892579) (lf 3318163)) (node (lf 11879653543) (lf 630851) (lf 16980484269) (lf 11275165736)))) (node (node (node (node (lf 873787397950718084) (lf 109963377180726) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925307) (lf 7315529805) (lf 7449976913)) (node (node (lf 1171471) (lf 16643981419) (lf 1171471) (lf 1171471)) (lf 92484965266054652776169490) (lf 14698586323) (lf 68726725247036)) (node (lf 1499287) (lf 68723570810925) (lf 105181121531399715726983244) (lf 3195173)) (node (lf 29140078370853) (lf 56630151028807) (lf 131407277777063) (lf 3309947))) (node (node (node (lf 13221798021) (lf 15033172035) (lf 13221798021) (lf 13221798021)) (lf 15906218149) (lf 1695823) (lf 67076786634802)) (node (lf 6493974569610265067656) (lf 1499191) (lf 1098999269653364932) (lf 69826438225983)) (node (lf 1220745) (lf 69823216672815) (lf 69825498701911) (lf 3227955)) (node (lf 25841275035655) (lf 118211393151111) (lf 8121032777) (lf 11274616867))) (node (node (node (lf 13355901063) (lf 126457259802696) (lf 13355901063) (lf 13355901063)) (lf 12819243183) (lf 1071971074416623758) (lf 2072821)) (node (lf 10403111059) (lf 1499305) (lf 118211594469526) (lf 141304358969569)) (node (lf 270233571573268492) (lf 4161241120) (lf 141302345474257) (lf 3195211)) (node (lf 127005875298439) (lf 468418346611163144) (lf 876643) (lf 16644333688))) (node (node (node (lf 92918464454789) (lf 14362173526) (lf 92918464454789) (lf 92918464454789)) (lf 3288702993) (lf 114912858284177) (lf 8523833403)) (node (lf 14295408787) (lf 12550824091) (lf 53332555817045) (lf 3350935)) (node (lf 6509830161) (lf 46734412128261) (lf 15906414757) (lf 3228003)) (node (lf 15637749897) (lf 745539) (lf 1957999) (lf 139649252048936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1342340c5e10d01 0x14f426848b18746 0x16cc41348b3874e 0x22de33b86c4916b) (w 0x12ba45cc49309a5 0x1b1245dc6970c6a 0x17c22f48bd8c6a 0x22fe12f826302ee)) (q (w 0x230603c8085003d 0x1ace35b86410d65 0x1ade2cb863b0599 0x162a461c3a309ad) (w 0xb222c2c5850c86 0x694106833f037a 0x1bb437a871d0e6e 0x162e00586eb0de6))) (q (q (w 0x1b0a462c26f0161 0x192c36848c78c02 0x232e31b82ca9193 0x1302466c63d09a5) (w 0x130a260c4c90c8a 0x198435684c98c96 0x234614a82ca919f 0x1984469c6830d59)) (q (w 0x235e24984b091ab 0x7a46cc12109b9 0x138246dc117023a 0xe3426248dd8762) (w 0xa9c0a648df8212 0x1e3c39648e18552 0x195c36d88d28e5b 0x234e40a88171032)))) (q (q (q (w 0x1342471c1070985 0x1e6c3af48e58926 0x23a634186b091cf 0x1fea475c65b0ce5) (w 0x502476c2e305ce 0xc9c35848ef830e 0x882478c6dd0d06 0x1b6c33948f3869e)) (q (w 0x23de2d9862e91eb 0x5ba47cc3b900c5 0x17542c048fb869a 0x23fe0eb85aa91fb) (w 0xedc2d54901876e 0x24161db84de9207 0x241e26886350d81 0x2052484c385097d))) (q (q (w 0x242e47687e505d2 0x238a486c6830d5d 0xee427048e38cd2 0x244619c86c4921f) (w 0x44a474c6dd11d1 0x1c4c08a49138e26 0x95c12982c8922b 0x95e1c284c084a7)) (q (w 0x1ad248bc2950569 0x1f9248cc4fd0bd6 0x205a48dc7ef020e 0x21d232ec65d0cae) (w 0x1c5a48ec815020e 0x198443a46fb8df6 0x198440447178cae 0x24860838878923f))))) (q (q (q (q (w 0x198c48f49239032 0x249630088f6923f 0x100c39d87770ec9 0x113c4834927841a) (w 0x1bfc39e444b8896 0x1274261444f841a 0x241e19883608e7b 0x24a63f282df1001)) (q (w 0x24a417182dd0fcd 0x1c6637f87189253 0x213e3ef884f003d 0x24ae3fb82df1051) (w 0x24b616f82e91059 0x882497c3b909bd 0x124c2594931868a 0x24d633e86c49267))) (q (q (w 0x12ca49bc68509f5 0x1cec10649398c7a 0x198429488e88e77 0x24f60c3856e9277) (w 0x24fe3f982e9111d 0x236a4a0c8bd09a5 0x250e09087d3107a 0x236e41c87d111b5)) (q (w 0x1a6a4a2c03b0b0d 0x252628a89478642 0xe141f9842b0981 0x127c25084171182) (w 0x252e1c584c49183 0x7a460c3711182 0xdc4460810501fe 0x253604581409183)))) (q (q (q (w 0xd824a7c28506c5 0x221c4a8c339050a 0xc544a749538db6 0xd8a4aac953110a) (w 0x4ec0bb495782f6 0x5ec0c187b1018e 0x256e27e869a92b3 0x13724aec3970989)) (q (w 0x192c36c495f893a 0x1a6a4b1c8d912c3 0x10b42c049658cee 0x122c4b4c42912cf) (w 0xb84173880092d7 0x25be170882092db 0x130c15686a10ca9 0x12744af81370236))) (q (q (w 0x25ce19c836092e3 0x25924bac3390591 0xa541584977862a 0x65c1d988c092f3) (w 0x1cca460c5a100c2 0xe2c2c3497b8f2e 0x8344bd870692fb 0xc841584707812a)) (q (w 0x25fe31b869a92f7 0x13424c0c63d0565 0x11cc2ad49838a7e 0x261e0ce81ee930b) (w 0x24424c4c19d0b05 0x14fc4ba898b8c6e 0x263e1898362931b 0x1b424c8c2950591)))))) (q (q (q (q (q (w 0x1e4c37949938d06 0x16024cac00b0e6e 0x26662f5899786ee 0x16042c3823f0bf9) (w 0xc9e19382209337 0xc9a4cec5eb0c61 0x17ac34c4325864a 0x267e01681f0864f)) (q (w 0x244a4d0c09d0185 0x1bc600586ef0de2 0xb224d1c64d0db1 0x14542ae49a58662) (w 0x26a60a68178934f 0xf6a4d5c3971335 0x124c4c149ad80ca 0x26c61bb84ae935f))) (q (q (w 0x160a4d9c5f50b01 0x1a1c32a49b58bea 0x6bc2c149b78556 0x26ee0c0855c9373) (w 0x5dc0b882fd06a1 0x1bf637f86fc937b 0x12da37fc2a501d1 0xa9c32a49bf81d6)) (q (w 0x1a36251868d1383 0x14344e1c31b0d35 0x265c25749c58cee 0x1bb43a48380938f) (w 0x272e201875d1393 0x1a5a4e6c4f70ca9 0xce44c849cf8cee 0x274e342865493a3)))) (q (q (q (w 0x143c4eac0f70961 0x276631b82c893af 0x19ca4edc4750ab9 0x11cc2ae49dd8cb2) (w 0x278618a836293bf 0x278e12e81f703c1 0x7ca4f2c68b0441 0x27a62e189e7850a)) (q (w 0x27ae2e1847307bd 0x1a624f6c2950599 0x188434c49ef8bde 0x27ce23c855a93e3) (w 0x1bce37a86f30015 0x6e237ac6590b01 0x108c34b49f5807e 0x27e60ea822093ef))) (q (q (w 0xaca4cac9950419 0xa5415949fb8c6e 0xf624ffc31513fb 0x1cdc1064a0188e6) (w 0x280e31d82c88e6f 0x1a6a3b0c7610805 0x281e2578a058c6a 0x1572504c4a5136d)) (q (w 0x3941564a0b8a1e 0x283e2fb86b4941b 0x1b12508c5f70b05 0x1bac0054a138c6e) (w 0x143c25846ed8dda 0x2c4e486ea942b 0x272628785588dd7 0x279250bc9b10de9))))) (q (q (q (q (w 0x1a2436c49e58bd2 0x286e25386549433 0x1a6c2f58635142d 0x124c26a4a178d3e) (w 0x287e34186d2943b 0x275a4f1c19713c5 0x90c1944a218926 0x3ac27e84c29447)) (q (w 0x135431e82cc944b 0x28a629984c2944f 0x1352515c3970b0d 0x14fc2ac4a2d8c7a) (w 0x28c61a686d8945f 0xaca193c315064d 0x19dc4a4497f92fe 0x28ce1cb84c09293))) (q (q (w 0x1ffa51ac38b097d 0x195251bc7f10a7e 0x1b6251cc4a10552 0x6041b04a3b868e) (w 0xa1451fc339147b 0x205c36d88191483 0x19ac4b682e71216 0x26344d788209487)) (q (w 0x291e0c280c6948b 0x27a4032806b0f7a 0x168452186729493 0x143c46b465d8cba) (w 0x292e03e80c09487 0x1602526c06b13d1 0x293e2fa89b513ea 0x3c0dc83990b0d)))) (q (q (q (w 0x105c3428655055a 0x128c20b4a51949e 0x86c4b88a4f14a2 0xba40f0820f0432) (w 0xdc40cb83bd0ce6 0xabc2d185a100c2 0x1fc24b8c2e10cba 0x1e9a527c7e7131a)) (q (w 0x27a4032806b148e 0x254a528c98d103e 0x2944411867312b2 0x974132845b08a6) (w 0x6ec17481e1149e 0xf1c17085a1032e 0x254e030837112e2 0x31c062807d0139))) (q (q (w 0x21e2529c18514a3 0x9745244a559442 0x21a417481e10ffe 0xb840cb81bb0db6) (w 0xdc41e3845b08a6 0x25c44a9867300c2 0x295444349538b42 0x208c0c0895492e3)) (q (w 0x19cc17083b70cba 0xe6c5278a450b42 0x78410d88c112e2 0xba436d8061032e) (w 0x254c1db85a10ce6 0x254e0dd865d05c2 0xc4c174894f0ff9 0x197632e89530302))))))) (q (q (q (q (q (q (w 0x254e0a680e70ca9 0xaca32ec6590cb9 0x25c6190895581ee 0x27324a9c68f12a5) (w 0x28344a9c95309f2 0x86c133826502f2 0x65c17481e10432 0x7824e6c2af00c2)) (q (w 0xb844e64a4585d2 0x197432c86910b46 0x5d41568952939b 0x8641338265022e) (w 0xb84174813903c2 0x254e1578691032e 0x292618082ff0ca9 0x19742d1806112a5))) (q (q (w 0x29124a9c9cd0cb2 0x27344a9821b023e 0x1a624a9c061032e 0xd8a4e6c5ef063e) (w 0x43426a4a458506 0x29560908176949f 0x239e20188e70edd 0xc5450b4a578a9a)) (q (w 0xd1436c4a178a1a 0x65c10c868b03c2 0x28ee3458a3a868b 0x105a52cc2670161) (w 0x99406384851432 0x22c10d825d04ce 0x16842d18a1694b7 0xa243d34a178cba)))) (q (q (q (w 0x289e0868a2694bb 0x5dc514c13d1451 0x2986144836294bf 0x298e0ba81170299) (w 0x2996142818113c1 0x101452f4a678fde 0x299c4608a27078e 0x99436c864b0d12)) (q (w 0x19b40f0821b04ce 0xe6c0cb81bb05d2 0x153c2d2806106e2 0x197450b89530d22) (w 0x28a40634a27857e 0x29344f487a700ca 0xf1c40f840508a6 0x1b64460864b0d12))) (q (q (w 0x7843f3826704ca 0x278c336896f1056 0x6ec51382e105d2 0x16940308371032e) (w 0x254c32e86910a9e 0x25641b1496f942e 0x99446083c708a6 0x1fc40f0828504ce)) (q (w 0x196c17082e913c6 0x65c4b7886b1102 0xc5450b806106e2 0x9944b149598cba) (w 0x65c17082e903c2 0x254c4ac806112df 0x271440c49538b4a 0x2566030896f05ce))))) (q (q (q (q (w 0x20244b7c12112bd 0x19742d282e712b2 0xe4262495992a6 0x31c061813d013a) (w 0x1b643d280650c96 0x10142298a4d13d2 0x6ec46083c7100e 0x204c2d2806106e2)) (q (w 0x1e940328a469183 0x201c2298a4d13d2 0xd8a50bc371078e 0x1572513c17b0636) (w 0x1434514c4790306 0x291c52d87a4948f 0x202450b83b3144e 0x263440c82851182))) (q (q (w 0x784107826704ca 0x242c4f1866d1016 0xb844b682e705d2 0xdc433581970376) (w 0x254c32e85a500c2 0x864196465d92b2 0x84c19748c1841e 0x1824360432b8656)) (q (w 0x168432e89dc865f 0x254e0ce82b68cbb 0x16844ee49598b0e 0xc42fc81b8931b) (w 0xe1c1f986f50b0e 0x29524f1c6590906 0x160a50bc36302f6 0x285c1e34a278866)))) (q (q (q (w 0xabc1b8840513c6 0xa1437088af062a 0x160a4f1c2e90ffe 0x27d62fe899b13ea) (w 0x83c133826513c6 0x65c17082e903c2 0xabc37088a900c2 0x224c2d185a10cb2)) (q (w 0x18aa4f1c98d0cba 0xb9c40c4a178bd6 0xfca4f1c9e3148f 0x1bd40dc842d010a) (w 0x293632c83870b0e 0x10145268963078d 0xdc40cb865913ea 0xb9c0f3888d00c2))) (q (q (w 0xb840f0820f04ca 0x168c2d08061032e 0x19740f386db0b4a 0x168e4c689e30dbe) (w 0x1b7c32e866b127d 0x168e2d1898d13c6 0x24fe190851b0d35 0x3dc4c6c51b11ad)) (q (w 0x27d631c859293c7 0x146c2584a4d89aa 0x296e30086c094ab 0x171c52fc5770b55) (w 0x29a6309822094cf 0x137a535c4a309b5 0x1622536c12d094a 0x116430e4a6f86ee)))))) (q (q (q (q (q (w 0x182c306892694e3 0x29d631c859694e7 0x166253bc5770b51 0x18cc2c94a79838a) (w 0x14ac241857094f7 0x29fe33b86c094fb 0x1302540c1050985 0x11dc1f04a8389fa)) (q (w 0x1352543c06b150b 0x146c4b24a8994ea 0x2a361cd85969517 0x2a3e2e285bb10bd) (w 0x782548c5eb0b11 0xb5e13282d700ba 0x21ba549c6af1149 0x15c2d54a958c02))) (q (q (w 0x2a6608384c4952f 0x2a6254dc60114fd 0x2a54ec669093a 0x15dc2d746fd8dfa) (w 0x2a8603583e0953f 0x1662551c3a309a9 0xd2c4984aa58746 0x24c6300862e8697)) (q (w 0xe6c2684aa788ee 0x2aae1dd83f09553 0x1b62556c6010c55 0xa3a557c3310bfe) (w 0x2a422f4ab18466 0x2ad606e86549567 0x295255bc5290985 0xcc2624ab981ee)))) (q (q (q (w 0x2af633b86c29577 0x226a55fc31b105d 0xc6c4334ac18636 0x2b1632485889587) (w 0x279411083470da9 0x231622e88c4958f 0xb5a52cc05914b1 0x65c0f142d7832e)) (q (w 0xab60cc82ac83c7 0x1862347c5e90d1d 0xdc41e646198bca 0x186e2f2861a879b) (w 0xf221e2c3710789 0xdc41e343c986e2 0x12a61b984a8878f 0x7821ccc36f0731))) (q (q (w 0x65c0f241e1832e 0xf2e1b883ca83cb 0x17f230ec5e50c39 0x6540dc45fd8bc6) (w 0xbfe17f8a0c8373 0x17ca506c5e514e1 0x63c0e645f38bb6 0x7460c781d0839b)) (q (w 0xa7a0e7c18f039d 0xd9c1c1429f8322 0xe061b383808707 0xeba1d5c3690755) (w 0xda41d643af86d2 0x183e2ee860e875b 0x6922bac5df0ae9 0x6340d341a5831a))))) (q (q (q (q (w 0x23c633188f0834f 0x25f24dac65f1369 0x197c508497d8cca 0x28ae3328a2a9423) (w 0x112a538c6691531 0x19944d5444b8a8a 0x29ce2ee8a729357 0x2a9a45fc261117d)) (q (w 0x6342c54a998b6a 0x1be637c800a8b17 0x2a377c6ef0015 0x1ccc106400b8dee) (w 0x1cce39a820c8def 0xa7a106c7390419 0x1d0414f47358e7e 0x1ce63ae8402853f))) (q (q (w 0x100a39fc75f0805 0x1d9420147418ec6 0x100e3b384028ebb 0x15d23afc77f0ae9) (w 0x1df42ba47638f06 0x1d9e3c085748ecb 0x1a022bac77b0ae9 0x1e64340477b8f3a)) (q (w 0x1dfe3cf86808efb 0x1d0a340c7950d01 0x1e5c39347438f2e 0x1d463cb87508e4f) (w 0x1ce237bc7970ded 0x1e5c2ba47398f2e 0x1a063cb86808aeb 0x1bba38fc79b0e3d)))) (q (q (q (w 0x1e6c39946ef8f36 0x1cfe3cd873e8e67 0x1df23b2c79b0ec9 0x1e4c390477d8f36) (w 0x1cae3c9872a8e43 0x1d523a5c7930e95 0x1e4c39a47558f26 0x1d7e3c9875e8e6b)) (q (w 0x2a3abc78f0ead 0x1e3c106400b8f1e 0x1d063c78740841b 0x1c42384c7770e11) (w 0x1ddc3a647118eee 0x1d663bb87588e9b 0x1be23bac7770ee9 0x1ddc3ae46f98eee))) (q (q (w 0x1c963a387248ebb 0x1c12398c7470e61 0x1d1c38547058e8e 0x1d1e425801e8e17) (w 0x7a206c40d003d 0xdbc00f437386e6 0xd961b2801e86df 0x7a1b8c371003d)) (q (w 0x101c00f437586ea 0x104e209801e880f 0x7a3bbc7eb003d 0x20e400f4781906a) (w 0x1e3e429801e8f07 0x7a3c9c857003d 0x207400f4795907a 0x1e66422801e8f2f)))))))) (q (q (q (q (q (q (q (w 0x7a3cdc841003d 0x1eac00f479d900a 0x7600e8416803f 0x105a3cfc7cd082d) (w 0x6420b40138026 0x105e3ed879e8033 0xbfa3a3c7db0e8d 0x1f2c1b242ff8332)) (q (w 0xdd60cd837486cb 0x1d9a3b1c1930ec5 0x64c2ba47678326 0x1d960c987648aeb) (w 0x1dda0c9c1930ebd 0x1f3c3c0475f8f82 0x1e063e887828eef 0x1e4a3c1c7e10f1d))) (q (q (w 0x1f4c3ca478f8fc6 0x1e563e387968f27 0x1e6a3cbc7d70f31 0x1f143ce47998faa) (w 0x7e3d0801e8f37 0x1a7a3cec5c3150d 0x131427e864f1522 0xdca3cfc6650982)) (q (w 0x130c26084a1071a 0x26523d0c6610a52 0xacc0d08299052e 0x7442747ab856e) (w 0x1f3645080130032 0x1fae091811906dd 0x20160918119109d 0x12ca40ec2430d61)))) (q (q (q (w 0x4143af483581ee 0xe8c407483981fe 0xe94379483d900e 0x210626984d70936) (w 0xd82422c601101d 0x12841b7484b8512 0x1d7a429c4c111c6 0x1e6a42bc1230232)) (q (w 0x16a2543c1230232 0x17fc3614aa783ae 0x2b2632486750b5e 0x2fa565c30506c5) (w 0xf82566c25f04d6 0x24e41594acf88e6 0x2b4e34186d495a3 0x24d256ac61d0b5d))) (q (q (w 0x11bc20149358a76 0x24643184ad788ce 0x177431549198aba 0x6340f74ad98bb6) (w 0x1e242f9418f831e 0xa7416547898eba 0x2b7607584b295b7 0x156256fc4ff095d)) (q (w 0x7440f74ae18a76 0x2b9631e82ca95c7 0x5da573c6870d61 0x28c1b74ae98146) (w 0x2b862818ae095d7 0x165a576c4350139 0xed41f64aef838a 0x2bce1d884da95e3))))) (q (q (q (q (w 0xb32484c52d1211 0x643c74af58386 0x12c257bc8a90026 0x18042c94af989fa) (w 0x2bf6237855c95f7 0x2bfe2ed85dd0c51 0x228a580c131121d 0x2c0e2ed85e10d32)) (q (w 0x1a5a582c0eb0985 0xa6c31f4b078bc2 0x2c2e33d869a9613 0x19a446f430f861e) (w 0x4ac098884e91bf 0x93412786c2961b 0xdac1b384ae849f 0x17842ee86c2961f))) (q (q (w 0x92c4ec824e9623 0xedc26d49d9849a 0x2c561a68ad29627 0xb3a58bc63b0b2d) (w 0x2c1a58cc24d0496 0x89c34f4b078bb6 0x2c7602685969637 0x2c7e223844d0b25)) (q (w 0x1ac258ec04b1639 0x1b02590c2bd0c9a 0x1b12591c5e10bba 0x2c82592c3350cfe) (w 0x19a443b4b218cc6 0x2ca61db85a6964f 0x1b02595c5eb0d59 0x2cb62a0855b088a)))) (q (q (q (w 0x7c2597c03f06dd 0x8a458d4b318052 0x2cce37486d49637 0x2c9a59ac49d1209) (w 0x77c16c4b278cc6 0x2cbe0ca8b2e966f 0x138259cc13305b1 0x194c26e4b3b821a)) (q (w 0x2cfe1cd84e0967b 0x1b0a5a0c6750db1 0x257c41b4b438cfe 0x13142188532968b) (w 0x2d260dd82d8968f 0x22ea5a5c01d06e1 0x1a6a5a6c41b083e 0x9ec39d4b4f8cf2))) (q (q (w 0xcec1b04b5184e6 0x4c00c879296a7 0xd025aac881003a 0x192436c47458e8a) (w 0x5460a884ee96af 0xb2a5acc495095d 0x43459f498b9316 0x2d76207853296b7)) (q (w 0x7ca5afc37707b9 0x14542ac41bf837e 0x2d8e28a89c296c3 0x2d962a0853b0eb9) (w 0x2d9e2a0853b0ec1 0x2bda56fc49515bd 0x243257bc8a9003a 0x116436c4b698db6)))))) (q (q (q (q (q (w 0xec41dc8b4a96d7 0x12141c483f29697 0x2dbe18c836296db 0xfc25b8c3b709c1) (w 0x274c20b4b7380ea 0x2dd61ba83710332 0x7824c5c3391315 0x2dde2d585a704d2)) (q (w 0xfaa5b6c08116d9 0x13125bcc3f10066 0x10ac35a4b7b8202 0x9b430d4b7d885a) (w 0x2e06569899316ff 0x2e0e1dc813509c1 0x2fa5c2c4a506e5 0x28c05f4b878466))) (q (q (w 0x12f625e82bc9713 0x20da5c5c4550c39 0x2c7c2ad4b8d961e 0xeae02783aa963f) (w 0x2e3e19b81c90591 0x164a5c8c1cb0599 0x2c7c5c9c4450882 0xd9c1ec8832963f)) (q (w 0x17fc2ca4b9586d2 0x1a6c33a86330db2 0x169c2d185a8972f 0x1a625ccc6b90b47) (w 0x11641e44b9b862a 0x14c25cfc59d173b 0x156a298c5370812 0x4440e7453788ea)))) (q (q (q (w 0x2e8e0c089c89743 0x2c25d2c47d0add 0x9ae0b9817104d6 0x103c1354ba788fa) (w 0xd421c809c9753 0x2eae06080c7046e 0x1d7a5d6c65b0989 0x13025d7c117023a)) (q (w 0xbec0a64bb18a52 0x2ed62f585849767 0x1aba54bc055152d 0x1e41b94bb78bee) (w 0x2eee25284dc9773 0xe7e301839f0b25 0x1fd25dec6010d8d 0xeb25dfc7ed0b72))) (q (q (w 0x2c40bb4bc18892 0x29d653a88b09787 0x16a25e2c57f098d 0x1b5232ec5a70cba) (w 0x15dc37a4bc7869e 0xe2c2604bc98b8e 0x171c2bb865c9797 0x2f3e30386c0979b)) (q (w 0xe74225c44b08a1 0x127425f44518c0e 0x24fe33b893e97a3 0x2f4e28085390ab1) (w 0x2c6e18c8b1b06c5 0x13ae27384eb0961 0x19645eac5770ca9 0x2f6619c885497af))))) (q (q (q (q (w 0x2a2a5edc65b1501 0x13dc46c4bdd8636 0x2f862868b0e97bf 0xf6a5f1c39706c9) (w 0x12cc41b43db88c2 0x2f9e06d836497cb 0x21525f4c5d10ce5 0xbec1108983178e)) (q (w 0x195c35686b10486 0xdac42487cb06d2 0x20da5f5c4f509f2 0x5241b289711502) (w 0x13dc1738803052a 0x20ec5f5885109ea 0x20da5f6c81b17be 0x21445f6865b17c2))) (q (q (w 0x2fae5ef883b17d6 0x196c2618bdb17cd 0x15aa5f6c4f509ee 0x2fac41f8bef830e) (w 0x27c43614beb89ea 0x2fc614a863e93e3 0x19dc5f9c36d06d6 0x2fde173880297eb)) (q (w 0x2fe64288bf597ea 0x2fee36f86e110aa 0x1b6c5fec98310a9 0x2fec41f8be110a2) (w 0x20ec1b5836917d6 0x206c5ef8bed106e 0x2fae18d896497bf 0x2c3a5f6c53f1745)))) (q (q (q (w 0x9bc0bb4bff8a36 0x2f9a601c6d71803 0x260c41d4be7820a 0x301e5f384c2980b) (w 0x130a604c6671005 0x30365f38c0b8cca 0x20da607c0f71265 0x16fc5004c1197fe)) (q (w 0x2142609c36706d2 0x143c5c64c158cbe 0x20ca60cc837182f 0x301c60c4c1b8716) (w 0x305660a84f509ee 0xa5460ec3130565 0x1dea610c803183f 0xce41998225041a))) (q (q (w 0xd7c1588363066e 0x211c3e483130302 0xd7a611c29507fe 0x1ab418286dd17b2) (w 0x2b4c42a4bd98d6a 0x1a9c1af83310672 0x16fc5ca4c25860a 0x309e23084891066)) (q (w 0x309c614c1890ad1 0xce41b082890f52 0x2f6461288e910aa 0x305441f84f509f2) (w 0x309c2b44bd990a2 0x5ec27a817d0f52 0x13d427b8c06984b 0x20fc6128bd8980f))))))) (q (q (q (q (q (q (w 0x206c428865f182a 0x20da5eccbdf109a 0x206c14a866512e2 0x30424b8cc0917b2) (w 0x25c64b88bd9180e 0x2c6c1b180b30e0d 0x60418d855d02c6 0x1442387c90a2a)) (q (w 0xccc19b814307ee 0x1c1e34186d88167 0x293a5ecc1b70579 0x57a527c36b06d2) (w 0x83407d8093062e 0x308c340877b0e1e 0xda426a82c30c7e 0x1442387c906d6))) (q (q (w 0x24e1ff836d0012 0xccc19c83370286 0xce419b809282bf 0x198426140938666) (w 0x18441d985a68e1f 0x57e059815e8ef7 0x39c00e852d0e1d 0x1f40a04bdf9092)) (q (w 0x2a45ef8365180f 0x57c3d4818502ee 0x2cc4288a4f0662 0x2ce0c0883717ce) (w 0x2cc0afc4ab182d 0x128451983728167 0x582387c7cb0e1e 0x1c24388809501f6)))) (q (q (q (w 0x211c3e48b510506 0x161fb8009000a 0x14004c2e30fd1 0x13f418983091006) (w 0xd7c1b082270e1e 0x165f384ab0286 0x3ee1b583691305 0x60405980051831)) (q (w 0xd7a002c81b12e2 0xfde18a81618302 0x1c260c0831b06bd 0x25c4059800510a2) (w 0xa1400440059036 0x2ce1798b088013 0xbce5f0896f106d 0x1c3e090815f1689))) (q (q (w 0x20fc002883b107e 0x1c4624e8c0c800b 0xf6a3e4c4610ad1 0x4840a0856900ca) (w 0x20cc1b38369030e 0x20dc1b3836b15ba 0x120c00943db8e22 0x1c4609088dd0ad2)) (q (w 0xd92423c47d0ad1 0x15a2388c8490e22 0x211c388801d0906 0xf6e0c383db1092) (w 0x1c461b5836909a9 0x3ac0828933106d 0x211e1b380850282 0x24cc07589ad0281))))) (q (q (q (q (w 0x5024d6c36706d2 0x20dc5f384c10066 0x20cc2b48461135a 0x17143f44847908e) (w 0x1c440868846935b 0x141ed883b030e 0x1dd43bf484792e2 0xccc161854b0c7e)) (q (w 0x56c0ab835f0672 0xfec4998b8d17fe 0xffc1b6836706d6 0xda41fdc4d1106e) (w 0x39c605854f06d6 0x1c44423836501b6 0x25c400283db1076 0x4c1b243db9036))) (q (q (w 0x3dc60e43ff803a 0x2c3a584c295108f 0xe3c1f64b4589fa 0x6c40db82ea97bf) (w 0x13142fe864f0b12 0xd940a683970426 0xf725ffc66512e2 0x16fc0c3814100ca)) (q (w 0x37c262838b1066 0x149c3328bff01ce 0xda45a288370a52 0x141ed866b06ce) (w 0x2d16584880287b7 0x2f9c1b288370206 0xf6e40d83db01b6 0x15bc5f3c45702ed)))) (q (q (q (w 0xda42e283dc97ff 0x8fc0dc4c0986ce 0x30461c5879e981b 0x20ea60ac6110b5d) (w 0x4340908c1789aa 0x20d260cc36b06d2 0x2bba612c36706d6 0x200a615c36d06d2)) (q (w 0x17245bb4c2d984a 0x30c639081a4985f 0x2b1a619c661156d 0x1f2c0a682130432) (w 0x2ec261ac6db1092 0x2ecc3584c37872e 0x1b842948bdb0c96 0x301261cc3650cae))) (q (q (w 0x21545f18bad093a 0x30e441f8105186a 0x2f8e1b2836b06d2 0xfbc2298b7d0025) (w 0x3dc25a4b7d87e6 0x2fdc25ac36706d6 0x21345f188370a1e 0x2f1a602c97107b6)) (q (w 0x1fa25e3c6e10d06 0x12d440182e50f3a 0x15bc41984810f52 0x61c27e8367174a) (w 0xc04358852b0026 0x20fc3708bb3029a 0x21245f18837180a 0xf6c426865712e2)))))) (q (q (q (q (q (w 0x39c26e44b586ca 0x6144a6497181be 0x19542bc86729767 0x260c42a86db16d2) (w 0x39c32b836b06d2 0xb9c5a2457981ca 0x15e441f8529106e 0x20fc4d788548af3)) (q (w 0x130c37086db106e 0x39c1b485790d62 0x25c441d865701b6 0x19d45f98bf68af3) (w 0x174c3f445798af2 0x26be36d8ad292e3 0x19ca5a2c0fb10a9 0x3ec41f4b698b9a))) (q (q (w 0x36c32b8ab717c7 0x255441b4bf781ce 0x200c14a830517ee 0x15ec2624bf785ce) (w 0x19544aa883711d6 0x2fdc42a86db0d06 0x195c1738803052a 0xc1407280e701b6)) (q (w 0x39426e883a81cb 0x37e2bc80df01ce 0x12d2072c33906bd 0xf6c426881b01be) (w 0x130c21884c481bf 0x15e65a384c2896b 0x1f441989db0f51 0x60c3d4457b810a)))) (q (q (q (w 0x30aa2bdc07d0af6 0x2f8441f49558b7a 0x2fde1418360968f 0x1b52602c5ff0b25) (w 0x2442180c30105fa 0xbec1964c358cee 0x30ee36f89dc9873 0x171c41989551085)) (q (w 0x1b7c32c86730ba2 0xba43f48bf510aa 0x30f627e8bee97eb 0x37c4288bf50009) (w 0x1640d83db109a 0x210c06fcc2b0fd1 0x2fd62e3867287b7 0x30fe23084fd0ad1))) (q (q (w 0x1302620c339118d 0x171c4214c438a4e 0x16c42e980de988b 0x37e2e388431036) (w 0x174e26d805f09b9 0x1382622cc2b1889 0x641dfc131077e 0x12742e94c478a56)) (q (w 0x166e300859a9893 0x1fa41dc89551065 0x255609282e909c2 0x206a625cafb10a9) (w 0x13824aac00512aa 0xf0c2d58c4d80ba 0x37c4aa88430aee 0x540a64955800a))))) (q (q (q (q (w 0x15aa180c6df0602 0x13e427a86d502d2 0x5a600286df0602 0x6e2180c65917e9) (w 0x16042c38c4f8bf2 0x13dc25480190722 0xba417382ff0caa 0x15dc5e686110d92)) (q (w 0x1400680151092 0x171c0b4883f12aa 0xfc20b4c3010cb2 0x1b845fc4c519716) (w 0xc0442a80fb107e 0x255441d881b02d2 0xdac1b484d082d3 0x2fe633b8c4092ab))) (q (q (w 0x233c5d8857d0ce5 0x1b445bf86d48afb 0xdb41b4859a919f 0xba43f4459b838a) (w 0x14fc61a459b8b36 0x31561c5858098a7 0xacc0ce80eb0f3d 0x3ac1594c578562)) (q (w 0x1fa42db8c2a98b3 0x5a44218c2b85d2 0xbf447941699036 0x3040bb80c7046e) (w 0x1943d481850146 0x2e541ee846108ea 0xd9c42487cb06d2 0xc6c04948f39066)))) (q (q (q (w 0x1ea4144836306c2 0x3ac0838c208127 0x252e332894a9843 0x532484c6611211) (w 0x50227cc68709f2 0x2b761b3836b15ba 0x23ca62dc07705d5 0x1e403b8833135a)) (q (w 0x30840a048f3823a 0x61404949ad823a 0x20dc0a189ad02f6 0xda44c1885511e6) (w 0x13d4261409386d6 0x57c049414389ee 0x2134002870f1076 0x238a049c81b02d2))) (q (q (w 0x90c0a6832909ee 0x13e435886ad05f6 0xd82387c6610a52 0x26b614488f382fa) (w 0x30862b48c270f52 0x3082613c3bb07dd 0x1b7442a8339030e 0x213400280150e1e)) (q (w 0x20fc294881b02d2 0xfec388470f8126 0x206c387836b06d2 0x7642d543fb8126) (w 0x174a387c3bb0aee 0x1b746254c218c96 0xda40c38c470ad6 0x210c2dc836d1092))))))))) (q (q (q (q (q (q (q (q (w 0x13841dc88330786 0x3ac60f4c47824a 0x311c27b85d29897 0x213400283fb1076) (w 0xfee049883f02d2 0x20dc08389ff1005 0xd9c0758933188f 0x50262ecb011076)) (q (w 0x61c03c8c5d023a 0x24c41f83fb10a2 0x20ea62ec81b000a 0x317e08681250e22) (w 0x50456e80eb188d 0x318660487e8988f 0x317c623806500ee 0x3174419818718c7))) (q (q (w 0xfec4288093107e 0x206c0028169109a 0x24e3008abc800b 0x3a20b4c1071795) (w 0x46c07e82a5094a 0xffe00c83fe87f7 0xffa62ec17d06c5 0x17541ed43ff9092)) (q (w 0x5021edc5b10b92 0x12cc0c38c5f01d6 0x317e03c836706d6 0xe2c1ff847d15e1) (w 0x20dc0b485210a4e 0x17f262fc07918be 0xf6c2c24c65848a 0xf6c1f94c6798ca)))) (q (q (q (w 0x206a635c47d18d3 0x148c27d4c6d87b6 0x1042c38c670c92 0x128c1b28103036e) (w 0xffc333800507f6 0x31b440d8c5f18d6 0xd9425384fa98cf 0x266c0db85230d0a)) (q (w 0x319c1e685770b0e 0x21241ff8c6d07de 0x317c6358667000a 0x120c63444a79036) (w 0x502253c81b094e 0xfec41d8187149e 0x129c1c7836501fa 0x252a253cc5f000a))) (q (q (w 0x2e9c2b44c678942 0x61c38884fd021a 0xfec41d8c67171a 0x22c042836501fa) (w 0x129e0028c5f094e 0x1ea25d3c5770b0d 0x13f423084771852 0x20cc2df8b8d172a)) (q (w 0x1940a04b8d894e 0x1c441ee810d18bf 0x2adc24e883b030e 0x19a42df836706d2) (w 0x19460c8c46956f 0xd9c1b483dd030e 0x2e3455b88510b7e 0x129e40d84a71066))))) (q (q (q (q (w 0x2ade1b3836907b9 0x129c075810717c9 0x20da253c36706d6 0xd725c6c4a7185a) (w 0x1a2427d4be58672 0x31a622a86d6988f 0x14422b80bd04d5 0x15a460c81710282)) (q (w 0xc4c15980eb030e 0x129c4018295000a 0x317c55b4c199036 0x20cc38885bf021a) (w 0x1e7c4b7838b1076 0xac4075819d030e 0x14a442883210566 0x206c14a8b8d1832))) (q (q (w 0x2f7a253c4a71006 0x192c3564b8d810a 0x1984214842d097e 0x317e04283ec9833) (w 0x27ba635c1870ad1 0x311440d49ef8632 0x25c42d884a7109a 0xb2a4b8c4a7109a)) (q (w 0x2772622c2950672 0x25c6253884d12e2 0x277614484770c5d 0x21344b88bfb1035) (w 0x128c2e944a7894e 0x2fee07f836492e3 0x2e5206fc0df0ce5 0xa143174c6d8b86)))) (q (q (q (w 0x37e32c80de98df 0xd925f1c4a717c5 0xfcc01d80dd152e 0x10dc2168bcb097e) (w 0xe2c4be8bc91336 0x21444248be1106e 0x129c41f86590aee 0x37c5f188550db6)) (q (w 0x2f8e615881a81bb 0x17445f180dd1085 0x2f8e198817281bb 0x20cc1748c6d0fd1) (w 0x129c41f883308e6 0x20fa06ec0dd1857 0x129c06e883b05e6 0x2d1e2538b4685e7))) (q (q (w 0x2dda636c4fd0ab9 0x2412626ca67189a 0xedc6264905894a 0x31c62bb8c4d8b9a) (w 0x37606e883b05d2 0x215406e859b1085 0xbcc42880df0db6 0x2fea06ecc2b1036)) (q (w 0xc141af40df820a 0xc5407589fc85e7 0x1e41ed83ee8b37 0x252c08280ff081a) (w 0x304c41983b10716 0x129c41f881b0f96 0x30ae24e80dd109a 0xffa639c181131d)))))) (q (q (q (q (q (w 0x30ae29685251856 0xc463acbfb1295 0xfac1f9864f076a 0x31de1c585810b0a) (w 0x252c018807917f5 0x1614229864f07de 0x2fee1c58c770b02 0x1e404288c918e9)) (q (w 0xe2c1f583ef08aa 0x31de22c86d098eb 0x1a945fe868318ea 0x19841b5836917f6) (w 0x30ac41d8c131066 0x20fc296852507fe 0xf6c06e884d094e 0x129c41f8c131066))) (q (q (w 0xf6e40d80dd109a 0xd925fdc0790819 0xd925fec1250236 0x2ff426f80e90772) (w 0x4144ae4c2b800a 0x199424e84dd17fa 0x20fc19883f698eb 0x11e43d443f7894e)) (q (w 0x5cc0bd81850aba 0x20ec388810d07ee 0x129c41f800518ea 0x31e61ed885109fa) (w 0xe5c4198c6306c9 0x374426881b1296 0x141fd849d020e 0x1e40a04c63953a)))) (q (q (q (w 0x2ff4487836498f7 0x1ea423a883311be 0x318c0bd855d030a 0x20fc002849d07f6) (w 0xc6c53043fb894e 0x318e0bd81850f52 0x15ec1b284a10dfd 0x318c0b8814100a2)) (q (w 0xfec41d8711021a 0x41c253883f000a 0x214427e8c791006 0xf2426d405187b6) (w 0x144257883687b7 0x1461b3836b09fa 0x3741fdcc131099 0x20fc02881691066))) (q (q (w 0x1434257457b894e 0x2d1c2bd883698f3 0x191c615457b90a2 0x14426084c3071a) (w 0x304c41f4b47893a 0x30ae06e884d094e 0x3fc5fe892f06c9 0x30ac4198b47020a)) (q (w 0x21445f08837093a 0x5ca497c4a7107e 0x1c4408683f718c6 0x15ec401892f1076) (w 0x2fca1fbc00510a2 0xfdc348881b1846 0x18b22bdc4a7107e 0x1ad400485eb08f2))))) (q (q (q (q (w 0x1c1c2ff826f064a 0x129c41f88490f96 0x1441fb86830cc6 0x5e40b981850f52) (w 0x283c1104005800a 0x141a78347064a 0x198c02888490f96 0xfdc341857b1006)) (q (w 0x129c41f8b45149e 0x129c0af883e800b 0x57e083873c8013 0x2f42004c009106d) (w 0x20cc004857b8716 0x2134253883f1826 0x20ec1fb865f01ba 0xfba002c051000a))) (q (q (w 0x2d2c1ff8a6d17f6 0x2600288490f96 0x24028c4a309b9 0xb62004c005024e) (w 0x212c0f280dd8662 0xb7c0dc8183041e 0x16141b282a905ba 0xee41db87a9107e)) (q (w 0xfbc2428483085a 0x24002812707e6 0xfde25288d88013 0x26004807906ca) (w 0x129e241805107fd 0x1ea4316c1831095 0x2df4428470796da 0xc1418a864d0c8e)))) (q (q (q (w 0xcc40c1836305b2 0x2db438387a9050a 0x165c0dd805107fe 0xb7c40187e90b76) (w 0xdb4424836905ba 0x129c41f83b71086 0x2141f983ef08a6 0x21340048005024e)) (q (w 0x12fa004c00505c2 0x49c4af44a78cca 0x1417083fa8e0f 0x24a21fdc0091066) (w 0x62c3d4806b106a 0xfec41f8ab715ba 0x20dc15f836706d6 0x213409385bf18ea))) (q (q (w 0x24419800505c2 0x1c4616f8c6087f7 0x194388481b800a 0x2134004883307f6) (w 0x1602004c00505c2 0x19143278587181a 0x7a4639883e87f7 0x21442dd85970a52)) (q (w 0x17ac2bb869d1086 0x18dc0ce85850b0e 0xdb41b482b3056e 0x3ac18984fd0cca) (w 0x20dc33284c5097e 0x213416f87e9184a 0x1416e880305c2 0x1c46189869e8d3b))))))) (q (q (q (q (q (q (w 0x24be27e852910a2 0xd2c36a86a50a65 0x24bc41f898310aa 0x6d42f584c1086e) (w 0xfec2c38581020a 0x1a74325864f093e 0x200c61288370cca 0x1f2c1b482dd05be)) (q (w 0x20ec002836b1092 0xc4c1af40098012 0x24be07f8c668d3b 0xda40868127182d) (w 0x191446c4a4f86d6 0x1416e8c2c956f 0x26764ce86b495bb 0x5ec5a2c9070db1))) (q (q (w 0x41426281410c96 0xd3416c4b4786ca 0x2df6002865316db 0x2eac3d4817d131d) (w 0x2df426284bf027a 0xfa41f38b4700b6 0x164c2ff85970376 0x16c400282dd1006)) (q (w 0xf9e1b6884306d2 0x263c2908181107d 0x2df425f842b07fe 0x1e403183ed08ae) (w 0x5ec48382d887ff 0x41426281410ca6 0xf9c1ff8365010a 0x164c0dd860110aa)))) (q (q (q (w 0x24bc42182850b2e 0x16c41b683690b92 0x200c16f87e90012 0xf9e332800505ba) (w 0xb641ffc33106b9 0x165c421890783be 0xadc14981eb03da 0xd9418981eb8566)) (q (w 0x50407580ff020a 0x19403587a9030a 0xda41f388331812 0x1fa400485b106da) (w 0x213416e880305be 0x20da004c00505c2 0xd9c1b58009106a 0x293c00282dd1006))) (q (q (w 0xb844264009800a 0x14a433084be83db 0x14a436e88d486cb 0xf9e1cb87ea86d7) (w 0xda407581eb01bd 0xb74401831506da 0xb7c3f485c51036 0x2134004838b1066)) (q (w 0x1940a0800505c2 0x206c03587a9030a 0xe2c41982df0fd2 0x14170884d0012) (w 0x11841c58b9481bf 0x14a400481870ad2 0x306a06fc0df10a2 0x37c41f80091826))))) (q (q (q (q (w 0x306a06fc00503da 0xb7c42687e90b8a 0x2400280df05c2 0x2400287cb07ce) (w 0x2456e88368013 0x37e11e81b88013 0x17fc0f5c9a316d9 0x7b62cb85930376)) (q (w 0x1e021b4c8cd0599 0x21cc00c8013003a 0x3f4081878087cf 0x13741e18b848f53) (w 0x3344ca47eb89c2 0xb245c782cd0666 0x109c27384029037 0xcf419f8926906b))) (q (q (w 0x268e01f81b8932b 0xf62527c57711fd 0x17b423686970842 0x2ace23f8ab295bb) (w 0x1bf21cfc5b5073d 0x281a5a3c0f101f2 0x128c49b4b7d8a1a 0xbf40a64b858a46)) (q (w 0x11f42418018972b 0x90c17c822097e7 0x15ea5fdc6b10d5a 0x2e540b8457b8cca) (w 0x302618f869a97fb 0xa5414c802d0de1 0x1bc625682b3056e 0x1fc0d4828d0401)))) (q (q (q (w 0x304e09384e0981b 0x293a60bc5f90b11 0x2bd40d24a4f8b96 0x1cdc37c87210222) (w 0x8b434f4c1b8e76 0x9bc22e861a9847 0xc7c61182b09857 0xb3402784d49847)) (q (w 0x14fc4a04c2d8222 0x14fc45c4c618672 0x319e1cd84d698c7 0x137a63ac0eb11ad) (w 0x13f44b24c7d824e 0x63e142818e98ff 0x63a53bc1db14ed 0x14a40af418f8b82))) (q (q (w 0x6cc5084c818cc6 0x321624e894a9907 0x1f74171818f0f7d 0xc1435a418f85ce) (w 0xd8c27e85eb0f7f 0x11e40c1855d0c62 0x15dc59447dd8512 0x321e21183d89653)) (q (w 0xe62644c5ff0dad 0x192c2714c8b8866 0x14fc3604c8d8db2 0x11641e34c8f8cee) (w 0x18a2649c5a91923 0x19942634c958bfe 0x23fe64988fe992f 0x160464cc42d07e5)))))) (q (q (q (q (q (w 0x327618982b09937 0x327257ec50b15f9 0x6440c787c3031a 0x63e0478140831b) (w 0x2cb422086351305 0x1f0e1cd83ee8323 0x2412480c5771201 0xfc1cc49058236)) (q (w 0x327e24e8c32965b 0x64a3b3c36d0ecd 0xdb43b1419386da 0x15d61b685748ec7) (w 0x31921b6c36d0ec9 0x196c39e47658876 0x1ea608387a88e7b 0x28d20afc66902bd))) (q (q (w 0x10ac60c4c658cca 0x20d62ed88349833 0x214a480c5cb1201 0x176c3c44853820e) (w 0x2d762028b5c8f13 0x11425b7c28116dd 0x145c5a644518a8a 0x328629f88b0969b)) (q (w 0x100a228c46508a1 0x2f12651c4ff0a16 0x1ac43598b210c96 0x2efe5478bbe9643) (w 0x1baa5e2c7630c7d 0x1b744c946eb831a 0xbbc17882c8994b 0x32a65018594994f)))) (q (q (q (w 0x1952655c3a30b25 0xb744174cad8d06 0x1e3a658c817195f 0x42a659c1250236) (w 0x152a65ac015001a 0x138a65bc73f0ede 0xa741664cb98946 0x27dc2574cbb821e)) (q (w 0x9543074cbd8a2e 0x239422183de997f 0x8940d348e5873a 0x330e38e81a69983) (w 0x1b62662c6c90ca9 0x45c3cc4cc78c26 0x17945344cc9823a 0x1b6c4c94a698b5e))) (q (q (w 0x333628685569997 0x333e12582550c5d 0x1e225e7c635179d 0x3346314862f0452) (w 0xb2c164804b0229 0x17403084e099a7 0x14c02b84e099ab 0x3c09587ea99af)) (q (w 0xedc5354cd98036 0x19f42a186c099b7 0x337e0c4817099bb 0xeb2465c8cb0d85) (w 0x2be42b44ce18eb6 0x150c2a2892699c7 0x12040094ce5831a 0x1b7458a4ce7890e))))) (q (q (q (q (w 0x33ae2fb86ac99d3 0x33b6321864f098d 0x33be2ad841d0ab1 0x1eaa539c18d14e5) (w 0x63437647ab831a 0x2e0c6800a8ddb 0x1bf2377c18d0ddd 0x63437946fd831a)) (q (w 0x1be60c686f88de7 0x113a39dc18d0e75 0x63439b444f831a 0x1bde0c686f68e6f) (w 0x832399c18d0e65 0x634420420d831a 0x249e0c689269083 0x206a5a8c18d16a1))) (q (q (w 0x6344ca481b831a 0x1bc60c686f0932b 0x306a5a3c18d168d 0x1d2c1c0418d831a) (w 0x33c608684d29837 0x33ce37c872f039d 0x2ca267ac2df105d 0x1be439d4b298b92)) (q (w 0x75c2e585a899ef 0x11d43dd4cf98aee 0x1bb4380447590ce 0x33f637c872299f7) (w 0x1cac0e64cff834a 0x11cc3174d018e6e 0x341629f86c69a07 0x7400980190f31)))) (q (q (q (w 0x1bf42014d07911a 0xd8c1998b509a13 0x6045b04d0b86be 0x343623989ca96c3) (w 0x343e252812d09b9 0x5324fcc19713f1 0x502688c0e709ee 0x23e2689c12519ae)) (q (w 0x23e60928cd519ae 0x33563f583c909c1 0xac4159802919fd 0x1b0422186289a2b) (w 0xe742684d178c0e 0x244e37789129a33 0x346e10782190651 0x16aa106c20d0e89))) (q (q (w 0x1d823a2c1d90786 0x25fa68ec53d0a72 0x1b6268fc51b01ee 0x10b42b44d218696) (w 0xde46844d23886e 0x12bc07a80ef1a4b 0xe941ce8493131a 0xe3408284c09a4f)) (q (w 0x160459685829a53 0x2cb62f385e30816 0x178c33285c918a9 0x15c1e34c558bce) (w 0x16a403085a69a57 0x124c0758a549a5b 0x34c60c987609a5f 0x21ca699c6630d5d)))))))) (q (q (q (q (q (q (q (w 0xb22697c1071a5e 0x7140f94d35838a 0x34d614a8d349a6f 0x178c1c586650b01) (w 0x6745374d398bce 0x312424e83da94df 0x34f62f789269a77 0x21ca69fc1c513d9)) (q (w 0x175469c4d418a52 0x230c43988631a73 0x11e43174d439172 0x34e669c88729a8b) (w 0xf72670c6fd19c1 0x268c2c04a6f94de 0x178c10a89a38b06 0x64c31f4d478bce))) (q (q (w 0x352e1cb80409a93 0x1d1a6a6c10f09a5 0x26a26a7c0fd0206 0x354600a805f00b6) (w 0x5402e80591351 0x355602e81e09aa7 0x355e331852f0d69 0x26f26acc31b06b9)) (q (w 0xdc26adc05f00b6 0x1ab26aec03d01b6 0x357e2f185e90cc2 0x26e62f385e31371) (w 0x2a9e2f385e5154d 0xd726b0ca130591 0x1b644544d638626 0x17942f483310672)))) (q (q (q (w 0x359e16f882a9acb 0x35a62f285e90db1 0xb3a4dcc6671371 0x17a43684d6b899e) (w 0xc541ae4d6d8bca 0xc1c188844e9adf 0x35ce45e88b09ae3 0x25d26a3c2e71a8d)) (q (w 0x24526bac1c5162e 0xe8c53a49158dde 0x33ee67d806e94eb 0x2a261d481111511) (w 0x1cda6bbc1e7051d 0x141434b4d798e42 0xcc436c4d7b8cf2 0x71458b82c89afb))) (q (q (w 0x35fe09084e0962f 0xb3a6c0c17b06c1 0xc545494d83838a 0x2a4e2f185e9060a) (w 0x1ad26c2c0f11225 0x361e29486610652 0xce46ba8d6b1ac1 0xe2c1f64d6b838a)) (q (w 0x362e0ce82b09b13 0x351a6c6c605124d 0x19dc34c4d4785d2 0x351e32c8d469b1f) (w 0x12fa6c8c0890f6d 0x2a4c1ae4d938a66 0x1fe44098a93850a 0x1b4c19882e905ce))))) (q (q (q (q (w 0x19c42f285e91152 0xf22369cd470cde 0xa141ae4d9580b6 0x204c19c8a929b2f) (w 0xba4173882b0ff2 0x19bc33886d305c2 0x6742c4466f9a8e 0x2a4e01d81b88da7)) (q (w 0xac24dcc9b90ff1 0x14145ac4d47852e 0x111422186c09b33 0xf84210855c9b37) (w 0xcd45a14d9d88d6 0x11045e784d09b3f 0x36862448568979f 0x368e39b81c30de5))) (q (q (w 0x225a6d2c3311b2d 0x139c34b4da7838a 0xc3434c4da98cf2 0x249a6d5c9270cf6) (w 0x14a46af4dad8a22 0x36be20f85f29abf 0x1aca6d8c6090e6d 0xacc6d9c4fd060a)) (q (w 0x1b746b64db58962 0x89e11389269adb 0x36de2f285e91461 0xd726a1cd43112d) (w 0x36ee18c8db98502 0x18bc6dec2290c51 0x3706285855c9b7f 0x105420585e91aad)))) (q (q (q (w 0x1622205c54f0bc6 0x355e2f385e30cbe 0x11bc6e1c5130ab9 0x371e39987289b8b) (w 0xd7a6e4c41d0c61 0x10743144dcb8662 0xf626e6c5ed0d2e 0x73a6e7c443088e)) (q (w 0xcd439d4dc79b8e 0x29ec4634dd18676 0x235c6a04dd38c02 0xc140aa81590d6a) (w 0x178c2f4836106ba 0x375617187f89a83 0x22943318d41050a 0x350616e882b0672))) (q (q (w 0x3f4058894d19a9 0x13840a68d5b001e 0x4840c389bd02e6 0xd4420a84110fb6) (w 0x3504440821b043e 0x1a5a1a8c6b905ba 0xc2c67285ed1b92 0x27bc42485d906ba)) (q (w 0x350633b86c30c12 0x188434b84fd0ad5 0x1a4435c86e31a82 0x350633786770d86) (w 0x7cc08880250de5 0x32f26e4ccbb03de 0x61c6a04cbd8926 0xb744158339186a)))))) (q (q (q (q (q (w 0x1f43f5435186a2 0x353c05888970282 0x1fe41cd8d5b1aea 0x61c4de82e309c2) (w 0x104410d87db0242 0x220416e882b0d72 0x197c55a435186a2 0x6ec0f980650282)) (q (w 0xa142f385e905b2 0xf46ab4ab58552 0xcc6ab403d8076 0x1d1c01e81410062) (w 0xf616f87f9156a 0x16bc02d814d02dd 0x105410f85e503be 0x42a20ac0150bce))) (q (q (w 0x8546c3888d06a2 0xd442f1821f0bd2 0x218a3a3c8a5111a 0x1c403c87b708ee) (w 0x180431787470282 0x540068415112e 0x22941428331007a 0xa146b182df0ff2)) (q (w 0xd4440982df0ff2 0x50201ec11f111a 0x2f9407582891b22 0xce4165810d13fa) (w 0x204c0c38313052a 0x20ac175888d06a2 0x22341a88187007a 0x1424201403d8cde)))) (q (q (q (w 0x339422786c10c0e 0x17641ae833b066a 0x339220ac6771092 0x188436086c3066a) (w 0x17644f7841504f2 0x1a644b284271092 0x347c43944158cee 0x204c18a84148e8f)) (q (w 0x10564468351007a 0x105444087070e8d 0x22341a88813062a 0x55c1af4415807a) (w 0x20ac19c89fd0e8f 0xf418a8965082a 0xf644683511026 0x36d21a8c4490805))) (q (q (w 0x105614a85e30926 0x279a55ac1bb0b31 0x279e3fc81bb00ca 0x19bc2eb86671659) (w 0x29a41f485a8965b 0x1edc1418d37112e 0x1f6c2f282150116 0xfa603285e7043e)) (q (w 0x8545968d2b14d1 0x179c208821f0fb6 0xfa44f384ab0996 0x23bc3fc882b13ce) (w 0xb746b688a51a5e 0xe8c53781f08f6f 0x34ac2d78897038a 0x10442f283e910c6))))) (q (q (q (q (w 0x19426585e70bc6 0x1fe416e882b13ce 0x1edc0a088730cd2 0x35b445281871a5e) (w 0xb3c2d78da687d3 0x17a436c833105ae 0x4343fc85e70bca 0xf44548a1d0736)) (q (w 0x31541e347b7821a 0x10442f285af00be 0x35f416744118bce 0x17a42088897038a) (w 0x355408684cb0bca 0x1fe41f487b710e6 0x22a416e882b0436 0x86e171888d007a))) (q (q (w 0x357c43980f70829 0x19bc17543e98dba 0x89461f86308823 0x345420ac22d1846) (w 0xb2c02582b11092 0xc5414a81871322 0xccc19b818c8f6f 0x21242ec84150f6e)) (q (w 0x27f41588029030e 0xa541f488a5062a 0x27f420881e701da 0x20ac1f488a5062a) (w 0xf4454888d1b6e 0x356210dc21b1026 0xb8c3fc83e9850a 0x35b44528d690662)))) (q (q (q (w 0x105618a8d968823 0x204c20a82df0ff1 0x22946b483310822 0x3c43db49e79ada) (w 0x10544f3882b13fa 0x22942088813062a 0x21cc6b483311ada 0x22a410d888112de)) (q (w 0x26e201ec88d007a 0x16c433788a10b82 0x1704450421b807a 0x2282208c03d0cde) (w 0x1ede01e866f0b66 0x86c4098d651321 0x10443fc8aa71056 0x225c2f385a90376))) (q (q (w 0xf42d885e50f6e 0x22941828d32807b 0x178c2f48c3517ca 0x86c16e882a8437) (w 0x22a42a782850dce 0x22a429f866f007a 0x86e17187f9007a 0x178c2ac8db306c5)) (q (w 0x104601e8181007a 0x14044e686071b59 0x19dc18a8c8f12ca 0x358c19d8411114a) (w 0x21242ec82850dce 0x2c9410d88130a9e 0xf4454853f0cde 0xa0c4c744118ff2))))))) (q (q (q (q (q (q (w 0x178e31985948a03 0xac22f2c60114b6 0x1ccc37783110346 0x9542c881cf0e52) (w 0x44445e86c71306 0x262c4e88339021e 0x2c9442485d9052a 0x79c6b3803d0a7e)) (q (w 0x86c40988a90822 0x1046639803c8437 0x204c2f4c7f9050a 0x20aa3dbc2df05ba) (w 0xa1451e87b71aca 0x319c534488d807a 0x1f6c10a81bb058e 0x375210ac5e7043e))) (q (q (w 0x249a10fc813111a 0x17a410f45e78666 0x1f6e08886f28bd3 0x350a1b4ccbb06d2) (w 0x17a410d82c7042a 0x104210ac7b71056 0x8541b487370502 0x21242ec8333066e)) (q (w 0xa5415982b10052 0x85610f87b71056 0x86e088810f1a29 0xda61ae82cb0502) (w 0x17a40f38849042a 0x87c3db882b052a 0x1cda10ac21f0626 0x17662ec84119862)))) (q (q (q (w 0x8b41b185550c61 0x72c54448978502 0xccc19b85d89153 0xacc01485e903ce) (w 0x85414a82b1112e 0xf43db882b043e 0x176410d82ca8bb3 0x17a40f38849112e)) (q (w 0xa5401e82b1042a 0xc4c10f87b71056 0x9642ca4215843e 0x7a4158421b84a2) (w 0x1c5210fc35d1322 0x2d7a2ecccd30016 0xdf425b45e980ca 0xf4255840a8f6f))) (q (q (w 0x194c5ec440b9026 0x102c38488a49093 0xb744158d65007a 0xc140b0440b9026) (w 0x20ac2058d65007a 0x2fda205c81305ba 0x18f44eb48138306 0xf4205882b908e)) (q (w 0xf44af8872807b 0x220409082151102 0xf469c4215842a 0x218a01ec88d0ff2) (w 0x228410a803d0b7e 0x13c0f9403d8cde 0x7ba10ac3ad0092 0x110c317440b9692))))) (q (q (q (q (w 0xc5c6e8466f889a 0xb40fa47f986c6 0xd840aa835c90c7 0x220608886fc90e7) (w 0x1352446c6dd15a5 0x139c5ac48978752 0x22863a784030702 0x2d3a452c4e90c7d)) (q (w 0xbd414f49b98a0a 0x7d412581d085eb 0x13c0f849d783e2 0x69c102829e93cf) (w 0x1ad433a86c094df 0x2a9e33d86988d83 0x69c0f9820303a1 0xd6a596c9d71982))) (q (q (w 0x814101822b0682 0x1572102ccc1034e 0x164436143418836 0xce43614b498cfe) (w 0x2d663bf863e969f 0x1be439487231659 0x33040f84b5f8dde 0x338439181c51a6e)) (q (w 0x33040f94bd98df2 0x325436b4c3f83e2 0x9c1e986ea98ab 0x1fd42bb8c2e98cf) (w 0x1fb437580430752 0x18c21d4c39b0fd2 0x17845cd4c2f8512 0x1fe41b04c958bb6)))) (q (q (q (w 0x20623fccb2516a2 0x200440b880d19d2 0x338618982b69983 0xd42672c3a7124d) (w 0x374436286c709d2 0xd3c50f43518df2 0xb744124d2b8c26 0x34ce16e881e9a5f)) (q (w 0x1e0a69cc29b0e75 0x163c31f4d4180f2 0xff42748cdd075a 0x2cb40be806e8b1f) (w 0x163c4e583a70ff2 0x1c9c3a887250e0a 0x34c3a4874f0e9a 0x108400486eb0702))) (q (q (w 0x2cb23fcc4d1009a 0x1ce43b0871d0e56 0x1bf40878b2c9a87 0xe8c20187250e62) (w 0x30fa6a7c39d07a6 0x2cb26aac63f058a 0x15d43b1871d0e62 0xf4c1d1863f0aeb)) (q (w 0x244448987f901a6 0x355e268804d0012 0x24375810f0ff1 0x353c268804d0842) (w 0x10840048d5709d2 0x124c45c84d1009a 0x7442c78ce48ff3 0x1ccc39487370e6a)))))) (q (q (q (q (q (w 0x35ac5e086c683a3 0x2d443ac81d10672 0x7c41258b2504f6 0xdf4013802d03ea) (w 0x108400487f90006 0x22e424984d1009a 0xe9c28389ca83a3 0x824571458f8842)) (q (w 0xa0c0be8681040a 0x1d9c1fe806f0c7e 0x124c2c783ad165a 0x1bac087874d01a6) (w 0x1c9c3a18009009a 0x1c1439287490ea2 0x1be21083810e9e 0x15d431f84e91a85))) (q (q (w 0x3552102cb5f01a6 0x100c3b1872309d2 0x81408786fd0df2 0x1bc1ce83d30746) (w 0x13421080090926 0x81637d811280df 0xb4104c28503e9 0x22e403783fd804e)) (q (w 0x1be0e8849309a2 0x1baa0e8c1a703dd 0x319c1d181c5133e 0xdf41ce8d0889d3) (w 0x12cc4c6806e8aeb 0x2b62037c4930962 0x1be037858f850a 0x218a1a8c6fd06a1)))) (q (q (q (w 0x14646844681804e 0x2cc2382c0f50a0e 0x3d448947278046 0x7d239ac0cd0012) (w 0x1cd23a1c0230052 0x22e424984d1009a 0x1c123fcc06f0e6b 0x2419c86c70892)) (q (w 0x124c268804d019a 0x1bc3fc8b231172 0x8161028b508ff3 0x244c02680cd0e86) (w 0x17842ef863e90c7 0x1c141d38762933f 0xb0c3bf899f0c7e 0x55c249835b0666))) (q (q (w 0x1bf428d850702b6 0x13406680f50df2 0x1fe439a828506b7 0x134445c806f0012) (w 0x244a3fcc2af0926 0x2b8e00484d1009a 0x2c9419c8b5110e5 0xde42014b319646)) (q (w 0x1be45988ae29783 0x1fe4257802b019a 0x124c268804d0012 0x1fe6157806f1172) (w 0x2b8e0cf8311056d 0xadc0fa83531425 0x2cc6013802d056a 0x319e00480f91b09))))) (q (q (q (q (w 0x2b8c2108b3106a1 0xc445f243518966 0x1bcc37c873716a2 0x13400488629663) (w 0xbaa431cb25019a 0x1bc4088863057e 0x124c26887f90cd6 0x2448947f99172)) (q (w 0x211a672c04d10c7 0x241a88d438532 0x2c8c45c84d1009a 0x2cc21a8c4930962) (w 0x2459289d1037a 0x22e424984d1009a 0x1fe407880f91646 0x1343fc835118ce))) (q (q (w 0xd4645c849309a2 0x1b1a3fcc02b16bd 0x3e44894b318c12 0x67c2c54b5f809a) (w 0x17dc2c4458b852a 0x353e051806298cf 0x355633f82ef0d89 0x13400481a11225)) (q (w 0x9c10281f49aaf 0x355c15a829719ca 0x124c26884b3009a 0xe8c69842059172) (w 0x1d745ac4ce5873a 0x18fa5acc39d19ca 0x350c1024ce58ece 0x2c0c18a88a2840b)))) (q (q (q (w 0x1bc2c782049a87 0x9f413a8736840b 0x351e1868d469aaf 0x1fe61d183d30ff1) (w 0x134400480cd16bd 0x357e184835e96bf 0x8126b1c0cd10c5 0x1d9c45242058e6a)) (q (w 0x12c425984210aea 0xe8c2498295133e 0x12cc21086ea8e6b 0x71440d48a58962) (w 0x197c35585889acb 0x3e40d089169acf 0x124c39a88a49ad3 0x1cd607b8d690df2))) (q (q (w 0x1cd25e0cbc1095d 0x1cd6088810f0012 0xb14257899f0e09 0xb160fa81ef07a6) (w 0x51467d817d02c5 0x1bac1fa83f917b2 0x1c6c249835b095e 0x24088810f0de6)) (q (w 0x30fc163835c828b 0x81c38284af07a6 0x1c8c16281a70456 0xe7414280090df2) (w 0x444268873500de 0x124c10288b9021e 0x10941158144840f 0x1bac0f7899f0e6e)))))))))) (q (q (q (q (w 0xb1c16183370666 0x124c1ad8873095e 0x24088810f0de6 0xa1445c849309a2) (w 0x134439a806f040e 0xd4410288b90926 0x26e433c8150828b 0x5120a8c51b0926)) (q (w 0x134439a806f01ea 0x1be24982051172 0x15d20a2c29716a1 0x1b62102c379074a) (w 0x279a103c17708ba 0x1140f842c58092 0xb1616284d50096 0xc4c423814506b9))) (q (q (w 0x15442a5875d1ba2 0x1e2439f86310ede 0x12cc2758ae30842 0xa14337858f0962) (w 0x106c2118630828b 0xdc06f43519396 0x5121adc58901bf 0x1bc004849301ee)) (q (w 0x109603383de828b 0x135206bc10f01ad 0x197c2c34575821e 0x71435e8bc48e37) (w 0x6fa35ec2cd0596 0x1d74493806716a2 0x113463741bf9396 0x108c0df87358886)))) (q (q (q (w 0x6fe18789b90d3e 0x1c54223811309a9 0x124c5a3800b0806 0x2e07880f90012) (w 0x279e1d2806707b9 0x5162498ab90289 0x135455183d31659 0xe0437e80d3165b)) (q (w 0x152c5a484d497b3 0x1cfc3b787130226 0x243ae872f13ae 0x154c1af4b4983e2) (w 0xa7c17a82f11692 0x2f64001802d004e 0x100c391872f0e92 0x13ac004875d0e72))) (w 0x124c25884b30842 0x53f 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,67),(5,17614197995917986568899581996653780998),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(30,235),(40,14698602646),(55,50779349004306307181355049),(73,69827377815614),(89,441397847553171511),(107,26297162090371741957390355),(110,824256599484973119),(111,98967322140813),(114,69823015346208),(125,69825498636355),(161,1098998719897100436),(162,50779349004302458756177961),(168,4612109406825978961941),(175,120960709206197),(176,6510067772),(180,120960574890165),(198,144294180267714720978730915843553859092484),(199,905316444572663956),(200,4685909891720273322016),(201,26643054691),(210,1315075283132653572),(211,1315079681447600132),(220,810742502202318980),(223,11419163622716452259245290024456803314810738499588),(230,10846928735012546469894),(231,10847144907794660253702),(232,722988416932649641539545645060),(240,819750800968704134),(241,1035927981531660455),(242,1035923583082487942),(245,9408911438769072423062),(246,631406850764159563187671023686),(258,2150158273491421285300415744196626),(259,9408965491310919418006),(260,57177356402696),(262,38085074311363111413989420),(266,807168341448865030987638505513),(269,468430992672546863),(271,2287666511357753573417),(275,2150158270771006118243477641109550),(295,69827176046639),(297,30239925592079),(299,990909029768831124),(309,7600779218981177393286),(335,1182081068773109366956970242826354210394767366),(342,837769598330101906),(354,3837314625581896466439),(363,105014636109975),(377,12684083232),(383,100067639189659),(384,17181909223),(391,8389361723),(402,9335106447525834768546),(403,130300517498933),(405,16912982196),(407,69827176415279),(416,436899746557763616),(418,9408911437118798356614),(421,9408893424920318804130),(424,2150192936718957381737353526509572),(429,73753182877616450571665549),(434,1139534415078768836),(436,215421516399346320571583840296),(437,1148557009039925461),(438,26374619235),(439,887298196832829572),(440,896305396087570564),(441,950348591616016516),(442,124804368744580),(448,1459208065542299652),(449,1459212463857246212),(460,954875284611965060),(463,56631426146377),(468,30243344564344788672072619669915320324),(469,12027664488512367419431),(470,12027736546106405347334),(471,12027736550504854511622),(479,14430101639),(482,1035945575865450695),(483,963883583378350214),(484,1035941177416278150),(485,1035945575462789254),(486,1035945575865442438),(493,8486470663288825380998),(499,981901280825409620),(500,8389115945),(507,1761427),(509,8560239617486827618436),(510,57179235491845),(511,12818284592),(513,15053020595190753755202),(515,923326993851793540),(517,470472529852408361108942168100),(518,932334193106534532),(520,32038674249289998237212676),(521,986377388634980484),(522,68723637919785),(523,119860593524899),(530,3837283095438648745991),(549,38387453479846891496267846),(551,1842030525603495980),(552,69824827482185),(570,9298059812248247607377),(595,120960574963908),(596,981902380739747986),(602,1098995421161300116),(606,604181540181999570305777287332),(608,120960574849172),(612,1130537661654278292),(628,141574580214313955457273424002366711152646),(629,52232909922324),(636,139105066508434),(640,29139809861649),(664,138553499295956),(667,436900845800652817),(698,391858252256043027),(700,76171329655755785862004884),(701,120960709206217),(702,633901773859782876769910694036),(706,129757942939812),(709,172881056005563541084963187352185109266436),(711,7181500457),(717,81922005327925),(721,9187550532977523703934),(745,14430126215),(748,212945636320753039272520499204),(753,554003234286264358),(754,572014334193680422),(755,2150158270771006118244576951386156),(756,887284450118410310),(761,1639378441399271468),(766,138554371571884),(775,13503584176538181550126),(780,139654017630414),(781,131407076245678),(782,139654017433774),(790,6510067729),(814,9187550532977523703905),(823,57180980633648),(832,468412297619251205),(838,9003029041897000100023),(839,1144052860663316666),(846,4161183776),(857,1153060608667254972),(859,3837386676579804168214),(862,1010197458956893768208167018518),(864,626471413061253009550160543838),(873,1099008066618687525),(885,22972247214609227875139588),(886,1751936540138848260),(887,1769950938648330244),(888,230282539526695494737429979142),(889,1787965337157812228),(890,1121526065158439108),(891,1751958533056086060),(892,1823994134176776196),(893,3318039),(894,1842008532686258180),(895,7748447747163028619411),(898,262471398990104467993778077702),(899,14430150839),(900,8389402686),(901,3350797),(903,1044962120633229447),(904,68726725247029),(907,139104663568468),(908,3350807),(909,1139538264241766564),(911,3219749),(912,3252517),(914,3350821),(915,468396903785209861),(917,3252519),(918,3285287),(920,3350823),(921,1769972931565568044),(922,57180980633641),(923,1783483730447679532),(924,14352044320389790793794),(925,1819512527466643500),(926,1121517267924459668),(927,14499618272979467206722),(928,14794766178158820032578),(929,468400752277233669),(930,8560329705974398263431),(931,51131451932693),(933,3252549),(934,3318085),(936,3187015),(938,3252551),(939,3285319),(940,3318087),(942,14942340130748496445506),(943,756685010740740136),(944,14610298737421724516418),(945,27381252195),(946,16913375373),(947,27112816739),(954,3318111),(955,900800198816596040),(957,9408884439714182586569),(958,14499708363666732302394),(959,14905536733288342437946),(960,954843394345042004),(961,1134987379439861884),(964,37480722203628425615786028),(967,1143994578694602878),(969,963850593599782998),(970,819735405523927094),(971,1035908187637710950),(972,1008886589873487968),(973,810728206269186100),(974,40136738152465),(975,7859195771097120219196),(976,76472860084835697019748486),(980,99515802632276),(981,2150098844208105591415721020260358),(987,414377899861377029),(991,9335178535360133824573),(993,1044945627622998087),(996,123709823385681),(998,1117012568181407864),(1005,119989097627488584571437060),(1006,9335178535351274446865),(1013,1040449722295435396),(1020,1159757180717926573420033903277129733662457862),(1026,1116993323036344440),(1033,53330475032593),(1037,17614360195764021198591594200123359236),(1038,77380587633871627382128813),(1045,6510256181),(1050,15053034108739421585474),(1052,959359089606967336),(1054,8486403092793753395252),(1056,119989355976491107170304004),(1058,1035926878865449012),(1059,5704687666),(1060,9002961470857877291141),(1061,4161011729),(1063,1116972980930379896),(1065,8117526758669507674244),(1067,824251100920053800),(1073,243207025469734916),(1081,4161142805),(1088,123615875086332472095555588),(1094,140204712927422),(1099,463918595878076423),(1104,8275485590293334547251287871209476),(1106,210474592314445141816838766596),(1108,468430991934283783),(1112,463922444504809545),(1113,463924093772251215),(1114,1035927977974374454),(1115,69827377741886),(1116,51682885672982),(1117,563009333223923780),(1118,69825297276990),(1119,7674777877104563585159),(1120,16912982191),(1121,463922444504735766),(1122,131401304367238),(1123,69827176489022),(1124,140754603065555),(1125,572017629976780822),(1126,51682885394454),(1127,1153061709118488782),(1128,34088551882774),(1129,71334740735372763992096820),(1130,9445881522748330311893),(1131,50583374045204),(1132,1761490),(1133,116558367064148),(1134,118211393167510),(1135,959382182841196677),(1136,119859049816219),(1137,120960574963893),(1138,3837314627233714348040),(1139,12950091770787864870978),(1140,9408979022453115945148),(1141,140754200363221),(1142,12147687464),(1143,123705125666952),(1144,9408979012007419617453),(1145,4161142801),(1146,1148557009912496360),(1147,544996034964226096),(1148,118210990030983),(1149,9408663724294946341006),(1150,9003074081740625051817),(1151,4706091024657542299553403883536518),(1152,1040449724912951465),(1153,8560329705974398525606),(1154,127008023060627),(1155,69822218392799018639392816),(1156,1139527817807634633),(1157,8053489704),(1158,9445881522748867313852),(1159,118210990096519),(1160,69827176415287),(1161,2435213424755130548228),(1162,3173137230899041058820),(1163,30240126828564),(1164,5132068673494926748087891515539488),(1165,756686656652083240),(1166,1116974629257904180),(1167,139104663273524),(1168,1144013821154672724),(1169,1143996227424780340),(1170,572023680042401840),(1171,262470492037476332793191841836),(1172,3624304680),(1173,7181090856),(1174,11342381110),(1175,14295834771),(1176,572014334193565744),(1177,47834460618772),(1178,69825498669118),(1179,1139531666702352538),(1180,46733808001044),(1181,1148557008301629628),(1182,17181712592),(1183,69827377668149),(1184,572008835561537558),(1185,10134519894),(1186,9003056067341779640453),(1187,68727664771125),(1188,69827377766453),(1189,117112082866324),(1190,905311496099233937),(1191,4026867744),(1192,69822679687200),(1193,90713736257556),(1194,6308945987),(1195,10805018672),(1196,73753035303663852841246740),(1197,121504424476732),(1198,1098995421160833157),(1199,14430150806),(1200,140203706179774),(1201,140203706212542),(1202,69827377725500),(1203,9003056067342652514500),(1204,1099005867595538637),(1205,73753035303679256004509896),(1206,16710549556),(1207,1761493),(1208,14698602631),(1209,69822679744544),(1210,69822679760934),(1211,69827377725493),(1212,32989040255012),(1213,68723033915428),(1214,1044959372659728548),(1215,563000534983155732),(1216,45633759518740),(1217,572010484829143110),(1218,53332622778400),(1219,743151116342337574),(1220,1099008067021586469),(1221,69825297047574),(1222,68725315903508),(1223,3557163040),(1224,34088551882790),(1225,140754603188462),(1226,2576128490155799620174094440783916),(1227,1099008067021586501),(1228,1099005867594719301),(1229,76171329700799479589470404),(1230,626473226745130336671731679280),(1231,7181320242),(1232,515044718053547153251739172996),(1233,73753182904654541010337960),(1234,105007051849766),(1235,68725986951200),(1236,8043636202331213807758),(1237,76170960756907506736398469),(1238,507921),(1239,140204713124030),(1240,108308070047826),(1241,9335151507164628623556),(1242,1139538264241840292),(1243,9335151503865019850899),(1244,68725584339004),(1245,6510313552),(1246,9371765740244883914894),(1247,81919790981188),(1248,9224471039422762541239),(1249,8389607516),(1250,69827377766485),(1251,73753182904654535104045138),(1252,53332622876704),(1253,262470492037476336092465086468),(1254,68727664451629),(1255,69827377856604),(1256,69822679785510),(1257,9335151503865624019122),(1258,50583239802933),(1259,727940178934492589958258294790),(1260,69822679752751),(1261,436899746289025041),(1262,60480119447569),(1263,53332488560672),(1264,68723033899040),(1265,68725315903541),(1266,1148555905367113890),(1267,3837314620635906121735),(1268,40134926188552),(1269,436889300727308296),(1270,30240126844950),(1271,8389607469),(1272,4686036011750017957937),(1273,53332622442513),(1274,495453140528291910),(1275,563017029805252677),(1276,8634116660276118233255),(1277,67623992074260),(1278,32989040254996),(1279,68723168157716),(1280,468427692459999300),(1281,54429986775078),(1282,68725651431484),(1283,563000536661000252),(1284,9335151503865355395219),(1285,53332018855968),(1286,139654017376430),(1287,9335178535359059820717),(1288,1139538264241578148),(1289,69825297104947),(1290,53332018872340),(1291,130299510718512),(1292,140203706245310),(1293,9224471039423366447251),(1294,47834460635158),(1295,1153061709319880894),(1296,53332153114677),(1297,130304812990644),(1298,1098995421160382485),(1299,9003056067342384013476),(1300,6510313489),(1301,1044959372659425413),(1302,47833453846550),(1303,572010485164728352),(1304,140204511707319),(1305,120960574455941),(1306,1098999269653364937),(1307,9371909852130196578344),(1308,9224471039422963835027),(1309,17114710203),(1310,6510067760),(1311,69825498374192),(1312,69825498374185),(1313,53332153114644),(1314,32988100558865),(1315,139654687866932),(1316,1099002567986733211),(1317,7674566190327676371077),(1318,4058752127208035762198),(1319,127006882062505),(1320,62871669684270893737582734),(1321,7674764365755724210318),(1322,68725181661204),(1323,311992929939422362203222278210),(1324,113260906021007),(1325,69827176489054),(1326,100065222246449),(1327,127558852591782),(1328,4026794001),(1329,8043636202331884937358),(1330,68725986730025),(1331,136904701427878),(1332,631419243840446821342454792354),(1333,14698602694),(1334,118210789040275),(1335,1000343805319901705229530447876),(1336,117112082825397),(1337,314470321470415540720478142508),(1338,3837386689776091471910),(1339,1071984270166646959),(1340,4058752127206894788649),(1341,554003234286264390),(1342,9445872500153832251552),(1343,69827377872990),(1344,1098999269653364869),(1345,117111142907997),(1346,468414497984487432),(1347,824257697989820468),(1348,3837386685925653004295),(1349,69827377668156),(1350,896273507364388902),(1351,1035937873579024425),(1352,1099002567047020653),(1353,810742502202318997),(1354,1035944471051493460),(1355,1044962122310688903),(1356,572013782424223761),(1357,69827377815646),(1358,118211795779765),(1359,130857387475110),(1360,3837283095438514528273),(1361,463918595878494230),(1362,4058752127208035786790),(1363,68726724984891),(1364,109407715909714),(1365,8560329696077853819015),(1366,572016533284118576),(1367,140204510666815),(1368,97318457376933),(1369,1071970524258156689),(1370,752161617890566214),(1371,2007255),(1372,68725181661237),(1373,9002970490149545255045),(1374,69827377872958),(1375,138550679412790),(1376,138553900974141),(1377,138551887462461),(1378,1130537662727880868),(1379,9445881512298808705186),(1380,9261305965378909757502),(1381,12683968544),(1382,7047444454062500708488),(1383,468427692459982856),(1384,382843355748802580),(1385,140754603188414),(1386,76775312959217785179062438),(1387,15053020599039849799746),(1388,7181500464),(1389,34088551628819),(1390,4612235514761699729478),(1391,53332421550148),(1392,69825498669088),(1393,29140078370836),(1394,45633893752854),(1395,9445872510600199241915),(1396,855771900198133895),(1397,7268746828455278141572),(1398,108313439215748),(1399,3837386691973973729321),(1400,7674777890300112208007),(1401,118211594543305),(1402,247725470047715335),(1403,1144034165945630846),(1404,121501739794452),(1405,572014334193713222),(1406,53332018831392),(1407,7181500496),(1408,14430052487),(1409,16912310332),(1410,1098999269653364757),(1411,8389484636),(1412,5704704053),(1413,68725651243067),(1414,1117010915222388856),(1415,6174711875),(1416,8523702334),(1417,127008023134409),(1418,140754603188407),(1419,3837386676580274069545),(1420,30239858483222),(1421,68725651120160),(1422,468430992672219143),(1423,3837386691975785865248),(1424,633901773675207343042540773524),(1425,8523702366),(1426,8523595835),(1427,134702322122836),(1428,130857387614409),(1429,9445872513900345000045),(1430,26858348636326248249874282378046683946199619256324),(1431,108312969494662),(1432,69825297104943),(1433,9408974522153566994622),(1434,1040449725718405270),(1435,8523251546600273789063),(1436,968378385771675814),(1437,14430027799),(1438,14429872278),(1439,14429634631),(1440,140203706007675),(1441,69826370846779),(1442,1148555359905251360),(1443,15089819494550180372486),(1445,579421832775745762476176982148),(1446,68725181653069),(1447,69827176546359),(1448,1819512527466668073),(1449,69822209974304),(1450,981902380337037398),(1451,140203706310846),(1452,1405115745175518619835444670487900477511385138),(1453,14428987415),(1454,138553499295951),(1455,232759024658543927256024277013),(1456,8389402718),(1457,8389607521),(1458,122408425186410819356295234),(1459,119688342092277903713206338),(1460,1153058410180960457),(1461,1148555357826113726),(1462,1148518522240155798),(1463,8388976672),(1464,127008023060630),(1465,8560226109437932347527),(1466,5132053807939250390002940544860292),(1467,70126220951332925597876358),(1468,1044949476249747589),(1469,9002970490152766840979),(1470,563003285440069692),(1471,131407076245695),(1472,1153061709319815374),(1473,118210990366855),(1474,1139534415481462938),(1475,52292129844532700460974216),(1476,6493974569610130817159),(1477,139654017458350),(1478,114362699792517),(1479,56628540227631),(1480,463901001544548359),(1481,468430992672694351),(1482,119859586490514),(1483,631406848624130084504009670694),(1484,9408961004756541432034),(1485,68727664902197),(1486,1076486768202145926),(1487,1076488417469587590),(1488,727939573918184966781059522583),(1489,6510329941),(1490,1153045213558153376),(1491,1099005867930976420),(1492,8080394564897625735302),(1493,66800826099900788803485832),(1494,1121513419298078868),(1495,92369111253032),(1496,1139534415078654100),(1497,110510986133649),(1498,127556503502957),(1499,9445872513900344737965),(1500,7785431311700773118084),(1501,14429634707),(1502,69825901346878),(1503,1035937876733272169),(1504,8275485589386824681509549414883394),(1505,62266690256615718287179910),(1506,1837535725022232626),(1507,1148557009912340655),(1508,136905037242564),(1509,120960574890132),(1510,136905171460193),(1511,572008835561693263),(1512,1098999269787607236),(1513,563003285842878496),(1514,1126034062765080754),(1515,1126036811544150194),(1517,1121517267790217349),(1518,8523849813),(1519,936859236700323973),(1520,68725986992195),(1521,87971266215999),(1522,69823015346224),(1523,941366134325903510),(1524,140754200461513),(1525,8523849820),(1526,69825498636373),(1527,17181712604),(1528,549493036112338997),(1529,8634089656273023344775),(1530,140754200461543),(1531,34087612186641),(1532,69827377815607),(1533,5192923331761572821935160869372066),(1534,8043640691637190017166),(1535,9445746389467654258838),(1536,1076464776291549334),(1537,9445881488109619904662),(1538,1076417492459208774),(1539,720658413684662405),(1540,563017029805056045),(1541,120960574963860),(1542,8560068465856640852101),(1543,47834460618805),(1544,7859218289095257071676),(1545,14430027959),(1546,9408879933364501004454),(1547,9003029034199143522468),(1548,1153060607123661005),(1549,1787970838340345860),(1550,3557179412),(1551,3691421716),(1552,16846086279),(1553,563000534513369133),(1554,5704802357),(1555,8560329692229227577479),(1556,123709823778961),(1557,16040902799),(1558,391858251249369095),(1559,59380607877137),(1560,1787953244006555652),(1561,1139534415078768788),(1562,69827377741879),(1563,1139534415078260869),(1564,138551150084251),(1565,140204444549345),(1566,17181712477),(1567,88255421988844984502124548),(1568,69827176489015),(1569,1013427027905642644),(1570,69822679785494),(1571,1148538865957093530),(1572,14430150791),(1573,9999671349),(1574,75264155684704446714396840),(1575,8744680027829260558468),(1576,76775608134141813517041800),(1577,572025878663061559),(1578,9445881488105123151952),(1579,7859195749650737307698),(1580,81917643235378),(1581,1116992775226728583),(1582,4026925073),(1583,936859236700815493),(1584,572010484828921878),(1585,572010484829167638),(1586,120960574963913),(1587,9335151503864080212132),(1588,1153061706366836926),(1589,15101296848),(1590,121502545084448),(1591,60480119504937),(1592,9187518998432269648040),(1593,6509994032),(1594,81919790997589),(1595,1153061709118300359),(1596,563003285440184388),(1597,905311496099233927),(1598,118211594469559),(1599,121504558719036),(1600,1139534415213011125),(1601,1139538264241643693),(1602,118211795820692),(1603,4021858626415561875526),(1604,140754602672239),(1605,1067469673342738564),(1606,9408911452513974599830),(1607,572025879535558743),(1608,1076477972109123718),(1609,574474002033391393989526339718),(1610,8389484597),(1611,990909030104334484),(1612,8744801638765309755528),(1613,73753035303668810107093128),(1614,3557179428),(1615,1139534415213011092),(1616,4685936918815998361673),(1617,123314344747336099095494722),(1618,140204713033953),(1619,33539064520742),(1620,4058752127206357917734),(1621,4058752127208774099017),(1622,9408979022453182972082),(1623,138550612820022),(1624,138546787041332),(1625,1144032512986611838),(1626,116560313360519),(1627,311992929976338370547801489474),(1628,120410953269398),(1629,47832447107091),(1630,563017029469773901),(1631,13503584176538181550119),(1632,6641395388264651079732),(1633,1747425245675167748),(1634,77682892848727232232439986),(1635,1148555359436652719),(1636,123155436830816),(1637,140204713124078),(1638,563003286044188752),(1639,57179973738535),(1640,307042379040141845761037533250),(1641,10256777048639016419346),(1642,64987363763653682459099268),(1643,14429528199),(1644,15503909011),(1645,127008291610825),(1646,69826371084375),(1647,1013394588621217934),(1648,3557064724),(1649,8301971669858426437652),(1650,1819521326512750642),(1651,8634089656273022886021),(1652,140204712927415),(1653,9445872513900345000109),(1654,1022438075987951764),(1655,53332622811168),(1656,83019436843090),(1657,252559716987521837668862312452),(1658,138549807513654),(1659,262463237744553761983627837444),(1660,130857387352233),(1661,21763099804354644795244548),(1662,1319590975911280644),(1663,19948899517284195091136516),(1664,262460819745340580137078677510),(1665,495453140125556784),(1666,572017632325853246),(1667,1008926177124515936),(1668,262470492037476332790507159556),(1669,14905446626106859135008),(1670,2150175605558518093903393452474372),(1671,14429905043),(1672,14161494171),(1673,118208238616711),(1674,163426221028544491710826299398),(1675,572024230133956687),(1676,423386199232208969),(1677,12685050031),(1678,119687567288493311217205314),(1679,68725181481013),(1680,77078245444454831120285858),(1681,130307229065376),(1682,17614096571487847391846150224063021060),(1683,2535563671553401960541325487562818),(1684,120960574890117),(1685,1153061709319823535),(1686,1071984270166999175),(1687,123157449801782),(1688,32040297801484556246286402),(1689,109963310071862),(1690,463904850171043881),(1691,3837386668332997222408),(1692,14905446623357811671084),(1693,1035946126091075784),(1694,2535571103424878000936832075251758),(1695,463901001746030614),(1696,9298064316948259307644),(1697,16912310325),(1698,495453140125351953),(1699,68723436593188),(1700,1787996129121157170),(1701,7859051647112414560389),(1702,423386199232012307),(1703,7305658333200229924999),(1704,981894132925939847),(1705,981889184855023751),(1706,69825297096763),(1707,1783483730447704105),(1708,8389115952),(1709,9371842305837535330439),(1710,7342691439533838475398),(1711,4161232928),(1712,572008833883758630),(1713,243207025671061508),(1714,17614360195764021198591595849390800900),(1715,9335070436322008604836),(1717,4685941425714160394281),(1719,68723637919792),(1720,1842030525804879918),(1721,4685936917166730846270),(1722,4685941425713019543593),(1723,97318457409577),(1724,1319612968828518444),(1725,68726725238869),(1726,140204511707199),(1727,1761478),(1728,10805035056),(1729,463904850170945558),(1732,959381083329708168),(1733,90713736257586),(1734,2251609940426824538008949281472556),(1735,69827377856572),(1737,623995532539951397781544468676),(1738,1035941177416278159),(1739,4161241129),(1740,68725584339012),(1741,69827176308815),(1742,3837359658831538552840),(1743,8523726907),(1744,1013430875927609489),(1745,17613609726801645310645872814238875652),(1746,12818284585),(1748,68726725271643),(1749,20771378196846996932004104412875571244),(1751,1639378441399312428),(1752,14610393324560650289196),(1756,4161241133),(1757,8389115949),(1758,495453138984509485),(1759,60480119504941),(1760,436895898468458528),(1761,53331683287072),(1762,6510190624),(1763,262474118076930293647676858374),(1764,8052374130474456311964522525278231),(1765,12818284576),(1766,563017031013433421),(1767,468426593351049284),(1768,1819524075560099884),(1769,572014334193483838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601304,get4 s2601304 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601304 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4013872d13ad 0x34c08989130e2a 0x111c22684d50b26 0x12cc31d8009053e) (w 0x1c8c537429f8926 0x111c221842485eb 0xbd43a6875d0702 0xa7c0038001058a)) (q (w 0x12c425984eb0842 0x1e6214fc0090926 0xa7c03742f58246 0xb74414429f828a) (w 0xa7c0a284259022 0x1c562108cb6853f 0x1c52396c2dd1061 0x2d0a38ac0090e6a))) (q (q (w 0x9ec5a885911ba2 0x275c0fa81f109aa 0xc01680270226 0x18046724a6f8e5e) (w 0x8b40fa46bb8d76 0x31bc31583d70f12 0x267c3ae82850d76 0x1cfc3898a6f1396)) (q (w 0x2438a85450eba 0x1bc275829f133e 0x124c25884b30842 0xe043a687228e2b) (w 0x11402583df187e 0x4223844309aa 0x30fc02584d494df 0x272c39183a500ce)))) (q (q (q (w 0x60008a6f0eba 0x12cc27584210e2a 0x24249899f0962 0x290c14f814500de) (w 0x56c0ab8362853f 0x1c8c3978b2c8e2b 0x1fe426a4a6f819a 0xac00484931226)) (q (w 0x1b52489c6eb0ff3 0x1b744398b2d8662 0xa1439686831a5e 0x1fe2396ccb11982) (w 0xde4000875d14de 0x1fe600484930056 0xd463a1800906a2 0xa141a88715095d))) (q (q (w 0x243fc89ca8e2b 0x3bc38247f98056 0x124c2c787148e0b 0x1bc39685450a86) (w 0x12ba38ac29f028a 0x31bc142855106a2 0x1a0c1a686d90bfe 0x124c40c88111002)) (q (w 0xd4629c853f0a7a 0x1fe4396c41b1375 0x14f425682dd1052 0x143c25747f98a72) (w 0xd4424987f914df 0x1bc14f87151962 0x5641b0429f828a 0x163c65b435197ca))))) (q (q (q (q (w 0x43c56d47158e6a 0x100c1fe86fc8ff3 0x1fe458885450002 0x7c21fec7150672) (w 0x32ec37e802d004e 0x108427583fc8e2b 0x2424984b10966 0x2b6e142887287fb)) (q (w 0x30fa588c02307c1 0x2f660e18b498092 0x4440e18b4909a9 0x6e238fc71f0dde) (w 0xa143184b498bee 0x1d440e283ac9963 0x1c943a48bd90e2a 0xfe420088a10702))) (q (q (w 0x30fc1608ada8ea3 0x1bb43b1871d0c7e 0x3bc01580090dfa 0xf4c2498aa3074a) (w 0xac00484cf0ea2 0xb0c56d43d389da 0x175a161c7630c7e 0x1d462c485850aee)) (q (w 0x3594318822d03dd 0x30fc31d83d7050a 0xb0c01581c50b2e 0x1bb438e81450dfa) (w 0x124c26a8111019a 0x444375802b0012 0x13b41e984d5019a 0x24249840107f2)))) (q (q (q (w 0xb0e015814500de 0x71465b83790759 0x33c65d84d5133e 0x1c7c3ab8007021e) (w 0xb0c2a5876f0ee6 0x51403780090926 0xa7c1fe87350056 0x32da161c06f028a)) (q (w 0x111c273858f0a32 0x1dbc07a871e87a7 0x135406684e70a96 0x124c00484af07a6) (w 0xa7c161873507fa 0x2b6a161c06f028a 0x56c3a343d38672 0xb0c1e983fc82b7))) (q (q (w 0xb0e0378145053e 0x26aa110c03d0441 0xf44cd43fd807a 0xd2e01e834a8e6b) (w 0x2b1a192c03d0649 0xf40094747807a 0x6601e80188027 0x2d2a00ec03d0039)) (q (w 0xf45fd4757807a 0x1dce01e8bf28ec7 0x3482450c03d19cd 0xf44fc499b807a) (w 0x79c34882c2807b 0x17742748a789357 0x6041a0840289d3 0xd0601580090dfa)))))) (q (q (q (q (q (w 0xde42ae83570429 0x426a82cf0836 0x1d4c1a081110386 0x240a284930e3e) (w 0x14e429e8691053e 0x12b44d581e700de 0x1df431f42158056 0xde45ac436d86da)) (q (w 0xccc1b68753075a 0x43c06787f909aa 0x242498215000e 0x14fc29e8691053e) (w 0x79c03789ab0a72 0xd84160863e819f 0x2ce0598b510efe 0x163c24980cf14dd))) (q (q (w 0x2cc38a40cf9356 0x1d7400087671a16 0x12cc2a9850b1946 0x124c2c780cf0962) (w 0x1a4414f8009028a 0x1bc29c853f0a7a 0x1baa059c9ab03ce 0x157461f841b07ae)) (q (w 0x143c0c0871d095e 0x33e00487270dda 0x142c38a84e90805 0x2a2406784b10966) (w 0x14e405981c51976 0x1a4414f89ab0a7a 0x240a2806f0926 0x2c1c45140b383ce)))) (q (q (q (w 0x85611681a6819f 0x18c208cc11905e9 0xa7e314860f04ea 0x203217ac1170f05) (w 0x4c3cd436d9a5e 0xd0458d81be89d3 0x2407781810636 0x33c03785390a7a)) (q (w 0xac05981e70a1a 0x244a0dfc49318f2 0x26e434f84230002 0x146c18d8425095e) (w 0x1bc24980ef01ea 0x10960f38009028a 0x1c5626a8447196d 0x85443982c703dd))) (q (q (w 0x1be426a871d16a2 0x152c61684470dda 0x1a6c34f876f0c6e 0xc3c18d871f1372) (w 0x124c07780f50a36 0x79c004814500de 0x2c1a0dfc425037e 0x12ba0dfc1bf0a36)) (q (w 0xf4c212471f8a36 0xcdc39d41bf837e 0x6fe0df898c87a7 0x106c07780010681) (w 0x143c2ae84b1095e 0x240a284930302 0x1bc29c853d1146 0x2cc0f381bf0586))))) (q (q (q (q (w 0x1be4ca8cb68003 0x1e52059c7050965 0x1e0a0a2c013003a 0x643cb41bf803a) (w 0x30b2161c013003a 0x44426a4425852a 0x1d9e2128b468e4f 0xd9c2ae8afd1a19)) (q (w 0x7400c84e88efb 0x1dfe6118d1489d3 0x152a489c0f71031 0x1d7a1fac3f507f2) (w 0x8821fcc013003a 0x2ff40bb4995869e 0x27e608e80ad1357 0x1d9a537c5f71219))) (q (q (w 0x44458c47678926 0xcdc3fc83610de6 0x2b1e58d873a9513 0x109407882950efd) (w 0xc3c563477f862a 0x18dc6c58584958f 0x2b1a56dc69b0bd6 0x2c663fe87e71512)) (q (w 0x34741588c231861 0x1a7c34d84230c6e 0x2d1e3fe87e5062a 0x2b1c1b1824d06bd) (w 0x200441783151697 0x2a24563881696b3 0xac5878b590ece 0x1d9e46b8493095e)))) (q (q (q (w 0x2a264008711105d 0x34743ae81811631 0x1cb401585390a7a 0x12bc58782e305ba) (w 0x12426a4ac78926 0x2d6631b82b09633 0x2b1e46b8001158d 0x100c3ae81810ecd)) (q (w 0x2c3c29c853d1a3a 0x124c257872d158e 0x2b1c16f8b468e5b 0x12bc587802b0e5a) (w 0x1cb6000849311ae 0x1d9e65b831b1371 0x12bc211831b0d3d 0x2ecc3f64ac78926))) (q (q (w 0x5f43d1806d11ca 0x1bb437c87011696 0x43406681110636 0x3ac000844709aa) (w 0x235c24984af0056 0x449482e30ece 0x2b1c15780050e5a 0x2e9e2e58ba6968f)) (q (w 0x45a382e30ff9 0x4c00c81be968f 0x164c2e58826837f 0x32dc223844d0b0a) (w 0x18dc31982b1033a 0xc542f5869b1372 0x43f388011512 0x12bc1bb80050e5a))))))) (q (q (q (q (q (q (w 0x12c2544c493168e 0x5023bfc4930efe 0x2d2c0be87a50112 0x4440c3831b0df2) (w 0x111c26a810d019a 0x43f280eb0926 0x2a243bf880d0ece 0xac002872d0002)) (q (w 0x2d1c24984b1095e 0x8941ae4767958e 0x1cea3bfc2b11a2a 0x205a544c3070622) (w 0x2d1c258876701ee 0x2b1e16e87678926 0x1a6a3bcc77907e9 0xf7c3f64b4796b2))) (q (q (w 0x161402287f50b92 0x11340ce84d50b26 0x32dc15884470886 0x26e400586370c66) (w 0xc542f584230d36 0x2c3c15f87e50e22 0x124c2578ac706ee 0x4396876711ae)) (q (w 0x205a005c76705be 0x124c0058ac713aa 0x1cb61d284d48017 0xd0420d81111396) (w 0x1f9c0c080ef0aba 0x14e429e80090002 0x235c24984af0056 0x4494434185c6)))) (q (q (q (w 0x1baa563c2af0ecf 0x15ba1d4c3a90e4e 0xa243d1818b0912 0xea420d84230c62) (w 0xea636e80090fda 0x18a431782810be5 0x1bcc3c38ca50bfe 0x1c9e34883d1074a)) (q (w 0x300a3c3cc2b02ed 0x2edc3a34b0f869e 0x198c0c38b0f064a 0x4345a5c6dd0d06) (w 0x24249872709aa 0x1c9e1bc80010f82 0xea25dbc34f0dad 0x1ffc3f980ef0e4e))) (q (q (w 0xb8c01580010926 0xd0456384b1095e 0xd0616e800b0926 0xea608687c309a9) (w 0x2652393c34f198d 0x1df2563c6d91476 0x14f429c802b0302 0x1df624984b1095e)) (q (w 0xd0425880f71001 0x61c4064bd98926 0x63a5f9c3410efa 0x2fee04785d50752) (w 0x19bc472828900d9 0x1d8c62a48e58002 0x1ab468d84610bd6 0x1b7434188e90ada))))) (q (q (q (q (w 0x18a413c860e9807 0x135455183d10c62 0x30fe58787469863 0x17ac2fb8c31021a) (w 0x17cc111874698ab 0x30c640387c51862 0x15cc4078c051949 0x8ec2c28d670b96)) (q (w 0x346c61884cf0e8e 0x1e444728c55121a 0x1bb437c87010f0a 0x1f941bb86910926) (w 0x300c40386dd0002 0x1cb2380c65f0f8a 0xde4380472d8222 0x2fcc5fd88070e5a))) (q (q (w 0x43f2880d01de 0xddc07580050016 0xd0425884af0056 0x3dc5ec877d0926) (w 0x12c448984930962 0x24a2005c3410926 0x235c07b8341857e 0x143c005c00b0002)) (q (w 0x417187f28e03 0x1b744788c3e8efb 0x43417187c10ffa 0x111c3be818709aa) (w 0x124c28d8519196e 0x2c27384fd0002 0x2e9a3c8c0050e02 0x1e42472c667035e)))) (q (q (q (w 0x146c005479185ba 0x2c287880c91e3 0x1b745f74bd98f22 0x23c45fdc81717e7) (w 0x1e445ec800b09fa 0x23c616f88248f23 0x1c040008bd98fe6 0x692380c7911612)) (q (w 0x36843f64c058e3a 0x61c3804c318f46 0x1ff467487e698ab 0x197c6014c798002) (w 0x31e416f87c7105e 0x2c27e851b18aa 0x1c063808791055e 0x54c18e80d719fd))) (q (q (w 0x245c15984b3005a 0x109414a800501ee 0x124c3c88701057e 0x882005c00b0002) (w 0x227206bc3490686 0xb7c4184153949e 0xd0e00087ff063b 0xb8c3ff44258016)) (q (w 0x1e4600587018002 0x10943c88b091031 0x17541f7400b8016 0x1e4601688a4884b) (w 0xac20d83d10dd5 0x235c2ab84af019a 0x124c268804d0012 0x2ac03143d19172)))))) (q (q (q (q (q (w 0x73c4c841d383a6 0x27ce0c189f28aaf 0xf46005850f07a1 0x1a7c69384230dd5) (w 0x33407a831b02a2 0x13400484b1095e 0x146c45c849309a2 0x1f045a587fc82a3)) (q (w 0x1df445c810d05c6 0x2c1e881510002 0x15dc41e84d08efb 0x6ac32f85f70b12) (w 0x1f9424984af06ee 0x63c3a388170002 0x12c40c380eb161e 0x205c36e88b9021a))) (q (q (w 0x1df43f287c5101a 0xf440a880010926 0x23c2124b0f8016 0xe7410280b2884b) (w 0x2032059c5070926 0x2c3c27e877d17f6 0x5461e8800b02a2 0x81601682051149)) (q (w 0xf4625987910569 0xada3bec0f702a1 0xc4c2838299040a 0x12c40268009108e) (w 0xfe2102c4930966 0x1e4653e83f98032 0x207a0a2c0190289 0x81426848a585be)))) (q (q (q (w 0x124c3be800b1172 0xe8c0a9415182a2 0x54438041538736 0xcdc13c8360840b) (w 0x54410289128e03 0xd0e0a883428efb 0xa541e8c10f07a1 0x134402688550686)) (q (w 0x81440c88b90926 0xd0e3be800b02a2 0x278c0ce871b115d 0x20c42e58577122e) (w 0xd0c1d18153113a 0x13443be84b306ee 0x5443ff82051032 0x2e00084930016))) (q (q (w 0x2f020a8c251039d 0x3d407787050dfa 0xeb405984ae82a7 0x1cfc377875906fe) (w 0x13c0e787290e5e 0x232c167859104aa 0x1fa4059c49309aa 0xce43fc85450a86)) (q (w 0x1e8a102c0010016 0x34921a1cbb3135a 0x54c259470586fa 0xd0c3f681538e0a) (w 0x15142a187e90926 0x30c21a1c0010016 0x13f4382871b935a 0xd0c07588d70966))))) (q (q (q (q (w 0x1fe4102810d0222 0x1fcc0c389290672 0x124c29f85430a8a 0x81600087e90016) (w 0xeb4259846d1621 0x1cfc377875906fe 0x9540e787290e5e 0x358433e84490b22)) (q (w 0xce4488810f0d8e 0x124c268804d0002 0x24a41a1c00b1172 0x81600087e9040a) (w 0x15142a180010165 0x2c19c87f90012 0xdfe1b389ca8167 0x54a1d6c6090d85))) (q (q (w 0x2c19c87f90926 0xb8c10241538222 0x11264d687a4840b 0x63c0758ce30912) (w 0x4340a98807030e 0x150c2a280b3101a 0x1d9c19c83430a7e 0x124c10288030fca)) (q (w 0x303c059c00b0002 0x81611682b082a7 0x8941ae86bf0c55 0xc4c15b81a5045a) (w 0x1c9425680b30002 0x15142a184210806 0xd0e1be83670016 0x18aa392c24f06b9)))) (q (q (q (w 0xb41c0472f8c12 0x2cc1a18313056e 0x108439c8749095a 0xd9c00585430a8a) (w 0x2cc249815313aa 0xd9c18986f08017 0x22e424984d1009a 0x1360a980b30016)) (q (w 0x12c40058b5f1171 0x2e059804d0926 0x2ca026c41d07b1 0x2042005c00b1612) (w 0x43fb80b385c6 0x449541538016 0x124c2f0863f052a 0x600581530bbe))) (q (q (w 0x16a2005cc930b55 0x1d940204153941a 0x2842378c5850687 0x47442747598356) (w 0x121c3e64767822e 0x60c4ed477d8902 0x244e0a48ba890ab 0x281a4d6c5fd0b09)) (q (w 0x180453d49d586ee 0x29ee27e88d693b7 0x1bf2587c1170f29 0x22ce45984031152) (w 0x161c2c184330bf9 0x2d2e64585829623 0x32aa5afc9b50731 0x17b469e4ba98c02)))))))) (q (q (q (q (q (q (q (w 0x2fee2878c749783 0x1e6a601c18b0f49 0xce45de4c0f822e 0x31566678cf29863) (w 0x31d631884450c55 0x242a63cc6170db1 0x19ca645c1e70002 0xe6439a4c938dbe)) (q (w 0xe9c2a284d09983 0x338e3088ca4998f 0x3396291852b09d1 0x1c9261ac5451869) (w 0x27ec5cd47258676 0x9e439749fb862a 0xbd608e82f499cf 0xfbc1f984530799))) (q (q (w 0x34362ff85ac99ff 0x1b625dac3771769 0x1612690c1771856 0x34962ea81b1071e) (w 0x12ca693c02d15a1 0x18cc6554d3d8e0a 0x2c3e08e8b0e9acb 0x359e08e81170f1d)) (q (w 0x25da6b4ca3b0441 0x14144934d6d8a1a 0xd2416c45058a2e 0x361622a88ce8693) (w 0x34326c3c1cb19ed 0x19f452d4d0d8736 0x1c146d3c5431b23 0x2a8c088810f0966)))) (q (q (q (w 0x20b26d6c493198e 0x17543874db3988a 0x36d605480c68e1f 0x8821e8c11107a1) (w 0x1f32145c28d0516 0xf626dbc5230a56 0x148c3e64dd588c2 0x219453e856b174a)) (q (w 0xccc19b8cf69baf 0x37661e385ae99ef 0x2f321e9c33307a5 0x2469e4ddb941a) (w 0x3776088810f1a7b 0x31124a9c31312a5 0x1d8c36a43d187a2 0x6842c54bc7978e))) (q (q (w 0x225e08888968b17 0x26f630a845d1379 0x300630e826d1801 0x20326efca211125) (w 0x3002650c80f1942 0x32445bb4c01937a 0x7d43958d569923 0xd9c38249d793ae)) (q (w 0x378657187aa8e0b 0xd3c1928a6f0e8d 0x8ec0dc4a6f95a6 0x16045a485869bc7) (w 0x1e44274b498cbe 0xe3c0db85869bcb 0x37a602e85aa9bcf 0x25626f5c5c10fd9))))) (q (q (q (q (w 0x37b6499895986ee 0x1f026f7c5c10ffd 0x184c2d44df18b82 0x37d62e087e49be7) (w 0x2e9a6fbc5c10fe9 0x20b25d3c38f0362 0x54c2d54df993fa 0x37f651088149bf7)) (q (w 0x271e27e86a5138d 0x7400980190eed 0x88401e8df29bff 0x26ce1c389b29be7) (w 0x160a6f2c0851bc9 0x6e2700c9a30476 0x2fb44564e03801a 0x268c11985829c0b))) (q (q (w 0x3826584882c9c0f 0x2652686c1bb1a19 0x6041b14995868e 0x304130828e9c17) (w 0x2b2c35842618192 0x383e32b8be89c1b 0x1a0c46b84fd178d 0x383c3e7885d10d2)) (q (w 0x377a3e7c6571486 0x1f3c5e3c6e10db6 0xce469a47cf81ee 0x38462db8aac9bbf) (w 0x1eaa709c2e1103d 0xa541e84e158676 0x383c170881f07a3 0x3dc3e784930012)))) (q (q (q (w 0x30066008bcc9c2f 0x209270cc41f0f11 0x2fb441f82e107a2 0x209a1e8c6e10926) (w 0x386e2ff8601179a 0x1f3c70b80f707a1 0xf44707880687a3 0x203c61888008f9f)) (q (w 0x6146004c3185c2 0x318c316810d0f4a 0x2034170896d0672 0x203429f8c311032) (w 0x1f3c36d88190dc2 0x17fc63743d187a2 0x11cc2e18bcd0f9f 0x30c61988d349803))) (q (q (w 0x249a3e7c7cf1995 0x195c5fa4c63852e 0x30f661e88d69c1f 0x385e07b8a211126) (w 0x1014207852f0ec5 0x332c4d788cf04da 0x1a0c32b84ab0faa 0xbe617c83289c3b)) (q (w 0x29ec34188e919d6 0x29ee32b8e1d135e 0x33ae49e8d851995 0x383c70b80f714f5) (w 0x17ac6584a7b9442 0x385e70c8c6e9b0b 0x36b470ec2e11049 0x222c5fa8dad9112)))))) (q (q (q (q (q (w 0x29ec32b8bed107e 0xd260ed834894f7 0x440ca8b5f1691 0x387e1cc8b4896bf) (w 0x3c70f4e21801a 0x29ee61e8a7a9c47 0x29ea61ec6bf0c5d 0x37441ae4a7b81ee)) (q (w 0x389e2e18d029c4b 0x1d747124e29850a 0x181c3ae8a8915c6 0x13fc71485dd0c12) (w 0xa1461288d70a16 0x15dc2e38958984b 0xc4c24986570966 0x309441f888b1b5a))) (q (q (w 0x31ba5e3cbc70dc2 0x3dc5e34c2587aa 0x9e45444bc794f6 0x1b845f687f29b5b) (w 0x2f1c53d86db0ffe 0x20642e187ce94f7 0x1a0c67547cf88e6 0x2fd440688190db6)) (q (w 0x1b6c3f286570f9e 0x1f3e1e88a7b1032 0xa145e685ff1a05 0x124c2e1854f1942) (w 0x2fd63708e0e978f 0x29ec3f28bc7101a 0xb8453c8800978f 0x2f1c422880f107a)))) (q (q (q (w 0x29ec3f285c30f9e 0x29da1e8c3d1079e 0xf446fe47cf8c26 0x2f1e3018d8c94f7) (w 0xd3408f87871461 0x223c6748e088f0f 0xf44456881514f6 0x32860cf82b094f7)) (q (w 0x16ac0ed8b8b0ad1 0xc4c40a4ceb8b4e 0x25140a04d8d87a2 0x15a24a2c085071e) (w 0x33ac4a28b4907c6 0x17242bb865f023e 0x124c57c8e09030e 0x29ec5f6888f0d72))) (q (q (w 0x25161e88865102a 0x331c15b81a11395 0x12cc25884210a0e 0x272e426889f0926) (w 0x272a663c7c918dd 0x1fec4a288990626 0x3dc1e88a7b102a 0x12a24a2c3d1102a)) (q (w 0x5cc073c0e709ee 0x12ac42382930caa 0xcc42bb865f0996 0xa141ae8187023e) (w 0x29ec6c68bed111e 0x13de1e888150ff6 0x1d724e5c06703e5 0x374446b85070a32))))) (q (q (q (q (w 0x1a1c1a482210446 0xd7408f84f70c9a 0x11443ef884d113e 0x1fec53d8d8d050a) (w 0x1b4a27bc3d1128a 0x197c06b82b70bee 0x365c5718dd08a33 0x150c25983790eba)) (q (w 0x20b427b88991162 0x29ec2288d8d13fa 0x2054426889f0926 0x13de1e887fb128a) (w 0x235e1e8881501ee 0x2bc055826f1bb1 0x9be01c8aec8157 0x163a4a2c11f161d))) (q (q (w 0x62c6d0458f8b82 0x2bb632c8be894f7 0x2ab2587c6671bcd 0xd9c3754aad8b66) (w 0x1bae2dd8d3686cf 0x244a5f4c00919f5 0x544fc4913802a 0x26f630889bc93f3)) (q (w 0x2f1a5e0c5db1781 0x99c0554bc78bba 0x2f3e2218bce8157 0x347a1d4c13b0751) (w 0x103c4fc4bed8642 0xf4617383d093f3 0x25b2675c18113bd 0x61c5d24cfb855e)))) (q (q (q (w 0x11b40348d089b1b 0x1c1433e89109b43 0x37f670c862e9bcf 0xf42704c2e11061) (w 0x2e943c84e0f85d2 0x193416c4791830e 0x13de16f84f69c33 0xfc42d684570c39)) (q (w 0xeec0ec806303a6 0x20b460f881483a7 0x381227bce0f09ee 0x383c702c88f1c1e) (w 0x13dc16e882c9c4b 0x2eac53d4e2b9c1e 0x40c4278e2d8146 0x22c5d9848901fa))) (q (q (w 0x11f40094e2f830e 0x23cc3dc4e318906 0xa140868e2f9c5e 0x1d9c7174e338ff6) (w 0x22642bb85c9161e 0x38cc6c187fb050a 0xb8c71287fb0672 0x383c4568e2b09ee)) (q (w 0x4440878de69b07 0x227c24984b31172 0x38ac6c1886508a2 0x377245cce0f115a) (w 0x70c69e4ddd8926 0x150c6ee87f9059e 0xce444f84931172 0x360c43284511c56))))))) (q (q (q (q (q (q (w 0xf7245cce0f115a 0x34f62e183d91b42 0x22e627b88b911d9 0xc0a6c1c34f1351) (w 0x1f341a382a30296 0x320c4d983250442 0x17242bb87270ef6 0xc0e34186630fbe)) (q (w 0x29ba6d0c1811309 0x377636e86630fbe 0x13dc7078a43111e 0x1b746eb44f79172) (w 0x60407248b9911e 0xe3c2e883ee9487 0x379e1428d029baf 0x29ba702c3d11c09))) (q (q (w 0x31e2712c6db0cc6 0x34742ac4c79869e 0x2192715c1810de6 0x143c0c0830313be) (w 0x3d457e8e2a8607 0x225c287818101de 0xb7441683031132 0x235c1e8889f109a)) (q (w 0xc0e70284f70926 0x15dc2e386111731 0xc0c1e8888e9c0b 0x38ae14281ee8607) (w 0xc0e1e88ddd0605 0xb74416833910e5 0xa1446b8303115a 0xc0e1e887fb09ee)))) (q (q (q (w 0x205212fc25f0dad 0x23d21e8c4f701ee 0x60c29b44f78cae 0xf4670783d08a6f) (w 0xf4418181e711d9 0xf462e087f28607 0x1b1a46bc5bf1bd5 0x14fc4c18d611a1a)) (q (w 0xf8c214839891db 0x3dc1898dec91eb 0x37d4686c0010b62 0x37dc2bb865f05ba) (w 0x377618180010b66 0xdfa6f5c5c10fed 0xac221841b0a72 0x12bc258855d1392))) (q (q (w 0xf3c249850f0302 0xc0c0008deb11ae 0x37ae2e087e68837 0x106c1e886dd14dd) (w 0xbac32f8df11bde 0xc0c0008ddd0cd6 0x29be291856a8837 0x61c53785c10f21)) (q (w 0x197c4e3479191ae 0x271c2e0871a938f 0x23b41e881870f22 0x37746f5841b0672) (w 0x235c6fb83cf0aee 0x42d884930b66 0xce4476441b8606 0x1e461dd83708e37))))) (q (q (q (q (w 0x20320a5c14b09f5 0x106a38dc8010e36 0xb8c20d49c785be 0xc9457382209bbb) (w 0x190c3584ae78cc6 0xddc3e146438c92 0x42d88933143a 0x19441538df28f87)) (q (w 0x383e06b82d89bdb 0x2222717c5b3101d 0x286c00e4e338b66 0x1dec387879b0556) (w 0x1a0c6f98ba71366 0x1c6c2df8819100e 0x271c32f84930f8a 0x16c420d85770eb2))) (q (q (w 0x15dc68683030002 0x38ca155c3030cbe 0x41558e2f1442 0x197c68642ab8606) (w 0x244a38dc3030aee 0x12243cd801d030e 0xfcc1dd83b3021a 0xddc04784250f86)) (q (w 0x2e9c00085b11266 0x63c08e8c0e8f87 0x1f0c0758807030e 0x16fc4038ba71366) (w 0x42d885770e36 0xc0c155865f0836 0x38bc58488b48557 0xc0c4e380010556)))) (q (q (q (w 0x16cc42f42ab9bba 0x1c6e6e883608837 0x2f2a3e1c6e111d5 0x1bd45a486a50076) (w 0x244e1c5897d0ce6 0x25f45a4803b1761 0x24ce2bb85c90716 0xfe24e3c4810ad1)) (q (w 0x353a50dc5250a5a 0xb144eb407580ea 0x275e01d84c0858b 0x2352510c3971456) (w 0x20763308683103a 0x1d20c8c1910ab5 0x2d4a03ac1df0776 0x36b41b04b5384e6))) (q (q (w 0xeb2607cdd106be 0x2a40bb4d0d8676 0x148c29583e69b5b 0x15dc2e4897c9bbb) (w 0x17d41c885889c67 0x8943184e358cc2 0x14b43e64e37845a 0x372c16c4e398a4a)) (q (w 0x23fe0eb88fe9c77 0x28aa71ec2811ba1 0x201a71fc5770362 0xc5c39d4e4198ca) (w 0x38f41b14e438612 0x19f42774e3d86be 0x2a22277c5430932 0x303e6078e3d0406)))))) (q (q (q (q (q (w 0xb62039c0731a9d 0x2672722c34b054e 0xaca4cec30506b2 0x12241f94e47852e) (w 0x12041f34e498716 0xadc11283629c97 0x22f44764e4d8622 0x13c26b48ed8a7e)) (q (w 0x2742727c111059a 0x18a25d0cc451742 0x741b74e518b7e 0xe5c1c884170032) (w 0x39560cf818c9ca7 0x38f414283170e35 0x38f619882f28e37 0x395272bc49f1ca5))) (q (q (w 0x395615f8005052a 0x13a250bc259142d 0x193c4d94e598a5a 0x39662928e589cb7) (w 0x30272ec2fb0651 0xf7272fc0390066 0x9e46794e618706 0x2f944e88111050a)) (q (w 0x7ec2d34e63988a 0x126426941fb8b5e 0x1cac5d04e658a86 0x7a40e7472b8e6e) (w 0xc4c43982b113b2 0xa5400486ef0e52 0x36c20f4c9d10672 0x11b4318862f0be2)))) (q (q (q (w 0x35325d0c7611aae 0xa146394d4d8936 0x355e289892698e7 0x14f429c824d0666) (w 0xd8c1af855d044a 0xc4c0c082b1130a 0x32c26d8c473052a 0x1ab42b885eb08c2)) (q (w 0x2b8c70a835c8ae3 0xf641bb83649c2b 0x18c00c839b093e 0x28c243848103be) (w 0x1e8c3af885700e2 0x399e230810501fe 0x1afc6f080430f1d 0xa14637835d04b2))) (q (q (w 0x15a42308e670b1e 0x41407f80eb0012 0x5ec2df83130a52 0xcbc3994e6782fa) (w 0x68c38987f70ffe 0xe9443181130342 0xafc73388cd09a2 0xa5c31e8637056e)) (q (w 0xc4c07582b30532 0x1d7c42b8b368347 0x263c1af82850662 0x3ac15982930346) (w 0x68e189810501fe 0x13e4168849f17a9 0x15a466f81770efa 0x213c05185290cc2))))) (q (q (q (q (w 0x20140bd817d0f72 0xa141b1810501fe 0xc4c16f81a30ff6 0x378431b8d0c8347) (w 0xb7c3f9832f8566 0x224c3cc83130086 0x1dda27cc0091116 0x1d43d148579266)) (q (w 0x1d614282890fda 0x77c16c833106ba 0xacc14988570246 0x68c16f88578626) (w 0x3ac07f810509f2 0x1943e483e08347 0x13041bb81230282 0xd7408f80dc89f3))) (q (q (w 0x1d7c1b98285032e 0x1e8a06ec3130ca6 0x263c59bc2850512 0x372733c17b0316) (w 0x235c73384f9072e 0xf3c25082df0982 0x2014483884e9cd3 0x39a41cb87fb050a)) (q (w 0x194c250831305be 0x198429484c30982 0x68403386f8920f 0x88c0f781f31ba2) (w 0xb640a382210376 0x128415480e90692 0x288a734c3310196 0xb6435886ad054e)))) (q (q (q (w 0x3b437c4a239c32 0x19c6e88de11cd7 0xc4c0f781f3033e 0x2a40b74e6d8676) (w 0x149429688e11a0e 0x39b40dd82d91446 0x39a457487990042 0x5ec0be83310f66)) (q (w 0x1fcc142898f06ba 0x16fc08f831305be 0x222c3ea88930dce 0x19840048907111e) (w 0x1d4439416f8346 0x215c0ef82d90662 0x1d6250865301ba 0x1d40198e670281))) (q (q (w 0x30cc5d8811f05be 0x37622e806280eb 0x1d60b781a300e9 0x263c0be8bb30f65) (w 0xb7c3f98857850a 0x5bc03a885d023e 0xf0472940758346 0xcc45ea86851592)) (q (w 0x5be0ef866105b2 0x3761e080dd0b5d 0x1e741688ae90f49 0x5be1b2837702de) (w 0x35c2fd87bf06b9 0xb6406e84e90662 0x192c329864f093e 0x4fc09e828502de))))))))) (q (q (q (q (q (q (q (q (w 0x1f1415f86611252 0x4143cd81df0a52 0xb7c499416f81fe 0x5be40c816f100e) (w 0x30cc25083970f35 0x13e440341a39762 0xa141b0817b18f6 0xb6449483310b82)) (q (w 0x30cc32981a303be 0x14a440a82bf02de 0x5be08f8075101a 0x1e520d1c105186d) (w 0xe6c03942d1983e 0x118421483d9091a 0xddc1e789f90ad2 0x13e605180c080e7))) (q (q (w 0x2b522fdc52900e5 0x348c35a8d1b1ab6 0x193c24f80dd0032 0x19842fd84bf0c96) (w 0x17ee2df81d90a52 0x74a3dfcc1f103d 0x17ec3df81d38b9e 0xc4c6fc45fb85a2)) (q (w 0x41409f813d0bf6 0x17ee17580eb01fe 0x5040c781ff0015 0x132c1b98197030e) (w 0x37472941ff8c9e 0xe5c0ff81d900ee 0x127c250864f1762 0x5bc17585fb1866)))) (q (q (q (w 0xbf468884be81bb 0x28c66f817700e6 0x74c40385bf0892 0x1e6c09f82eb03b2) (w 0x200419c80ff020a 0x14a43308819102a 0x1ce0b780dd030e 0x5040198c5b0f35)) (q (w 0x30cc5d884a1030e 0x1ce0b780dd00e6 0x3fc082811d05a1 0x31143c740dd81d6) (w 0x7ec17541d38f2a 0x10a40e9801308aa 0x61c26a839b0ad2 0x12445d8810d0a52))) (q (q (w 0x30cc24f84a10c9e 0x115400c40dd81ba 0x47406e41d38852 0x1e6a06ec07302de) (w 0x37408b811d0346 0x3cc731407380e6 0x43c18980dd93fa 0x43c06e41a3988a)) (q (w 0x16340d140dd988a 0x113a0d1c8930012 0x1fe46a686bd04a2 0x162c24d810f1976) (w 0x245c4fe822b052a 0xb460888af483ff 0x1aea0ffc29503fe 0x1fe40e184cd0df2))))) (q (q (q (q (w 0x329c5a18d550596 0x245c0d081ff067a 0x68c41241ff852a 0x1ce0b78073101a) (w 0x105c1b9836f06c9 0xac401481e882df 0x1be20d1c29513fa 0x209217ec0ed01e6)) (q (w 0xa1418982e117ca 0x224c17487f30893 0x1cc5fa880d0b17 0x7cc0228b1880e7) (w 0xa4c31e82d90376 0xb622fdc2b31bc2 0x1e040dd86bb8552 0x19403e807103e6))) (q (q (w 0x1ebc2fd80eb0282 0xcec2e0836302fa 0x1fbc142835d0662 0x21c4004831305be) (w 0x21e443a8809023e 0x68a35ec2ab00e6 0x1fe462281110626 0xaac2c688790672)) (q (w 0x7a63a181e88f7f 0x202435e87bf1041 0x21b40c382ab00e6 0x21b45fa82ab00e6) (w 0xfba35ec2ab00e6 0x70c0f447bf8b92 0x240ff89d11a9a 0x7a614285c11646)))) (q (q (q (w 0x14940ffc49f097d 0x124458249078cc2 0x288e46684d30566 0x1622564c63909a1) (w 0x127c32a44bd897a 0x6640cd841715ab 0xd1c1a682ac95eb 0x2c6632584be960b)) (q (w 0x30de292852d1a0d 0x127c62388e31cb9 0x311e330852911d2 0x31a446488e305f1) (w 0x16ba62dc56708aa 0x77630a81dd0782 0x1e8a20dc5bf0835 0x19842be4c7b8186))) (q (q (w 0x105c1b9457d8a52 0x170c2db885e99bf 0x1fb42da87f49aab 0x17d41f34d5b9aaa) (w 0xb1c45e4df98d5a 0x29d653a88c31162 0x370a685ce431a15 0x9cc1b04dc388d6)) (q (w 0x357a685cd0b066e 0x12845dc4d5f866a 0x397669484c30282 0x130408e811706dd) (w 0x2942731cd291cba 0xb62062c0c50482 0x2aa41f64a51928a 0x2aa6484808b0922)))))) (q (q (q (q (q (w 0x249c734c2590c55 0x2b843ae4e6d8f12 0xa3a38dccef0e36 0x22c1f64235846a) (w 0x11e0238be89cdf 0x33c2595c6751655 0x18d44584be98922 0x2c643584cf194b6)) (q (w 0x19842ac84fd1633 0x14fc4c287ed0716 0x2c663308b189ce3 0x185e1928617176d) (w 0x1d7c1f683b507f1 0x34a40458aa9120e 0x13f4230838b125e 0x26142ac855b0fda))) (q (q (w 0x1a0c596835e9553 0x2cda5dbc3050ffe 0x14fc4a783631552 0xc144a78bb7060a) (w 0x98c12f4aa98302 0x15742308a53051e 0x286c3d181810152 0x1f742fb85f509fa)) (q (w 0x1ffc341890d0d62 0x3224315425f8cc2 0x2c82529c90d0bd6 0x11bc7364b218cc2) (w 0x15642ae853d0a72 0x20644918b2109fa 0xaac3488c73062e 0xcc452982ef0b1e)))) (q (q (q (w 0x2ede0048661050a 0x253a736c2590419 0x6041428361176e 0x286a12fcaa904be) (w 0x37dc35885770ef6 0x37bc2d988d70d06 0x198412f85b10b82 0x604738425f9552)) (q (w 0x156c233871a9437 0x60429f8b2301f6 0x3ee554825f1436 0x395212fc107098d) (w 0xd74158871b866e 0x27f417680ed01e6 0x222c4068329052a 0x9bc2c34a1b860a))) (q (q (w 0x6742b984610182 0x7bc2cb8cb100ca 0x175c1d181c50dd6 0x29c695885d1112) (w 0x209450d832502d2 0x19840be87b3162a 0x2b2c0bd87d50cd6 0x20741e887f3050a)) (q (w 0x3ec44988d50bd6 0x3141ff8c68903b 0xa141828d1b046a 0x1ecc05486170fe6) (w 0x20742968c3702fa 0x224c1428acb02f6 0x31607d87f30faa 0xffe52d8b2b1559))))) (q (q (q (q (w 0x3b407981c70df9 0x1e240cf8ae303de 0x3374317841f0806 0x15140cfc601155a) (w 0x22221ffc69107fe 0x2f9441283ff00ea 0x20fc3358661101a 0x1fcc14286b91116)) (q (w 0x3ec1e88305018a 0xffe5f28d2e80eb 0xa14062830500ea 0x222203ac0fb0fe6) (w 0x20340cf861780e6 0xf44445883f0d22 0x10fc3f982850d72 0x3ec0628075186e))) (q (q (w 0xc14062828507fe 0x264a03ac0fb0fe6 0x1fcc142862b0bfe 0x224c48685eb07a2) (w 0x31607d80750cc2 0x31435c80fb00e5 0x774556888887ff 0x4245738d070f32)) (q (w 0x17dc2fa86850202 0x1ac43218b210bd6 0x4263ea86610d66 0x1ae42f58aad0c2d) (w 0xabc3f98285018a 0x67c444461781f6 0x1acc61b843f07fe 0x20fc34882af0c2e)))) (q (q (q (w 0x31403a83d11116 0x67e07d87f3050a 0x21741c583b31cdd 0x1ecc277892708da) (w 0xc5c184817d029e 0x222c41f835d06c2 0x2ab44448461087e 0xce41428ce71962)) (q (w 0x5da1ffcd2f0bd6 0x1ecc56680af022e 0x5ec0be8065081a 0x22241b081f503ba) (w 0x2be19c87d51ad6 0x209406b81190815 0x6dc110809d015e 0x1a1c25e819d0366))) (q (q (w 0xffc35786490c9a 0x42427e852d186e 0x1f54330819f101a 0xa14062807507a2) (w 0xf4a03ac0fb0fe6 0x2be1b1835f0502 0xc1472182791231 0x14e4062c75d015e)) (q (w 0x11cc4c28dc30a7a 0x1fa40c28e630fda 0x1e8c0c087f70f82 0x1ad207dc6610fba) (w 0x2fa472e4109942e 0x55c15b41198986 0x3534440419f82b2 0x233472743d192aa))))))) (q (q (q (q (q (q (w 0x35344aa86fd07a2 0x64629f819087a3 0x9ee18b827b06c5 0xe2c0b48d291691) (w 0x15dc2c086a507ff 0xf6403483828817 0x1e2230bc47313d6 0xe8c14f860f0406)) (q (w 0x1cfc3a4878d0c2e 0x11cc66885dd0e72 0x185e2e483f2853f 0x102a14fc009053d) (w 0x198446b8df70716 0x6743a8440b8b62 0x18c40fa83770bd6 0xf3c143806b1542))) (q (q (w 0x121423f83f88c87 0x102e2d9840a8d0f 0x1f9c6d8891b01f5 0x11cc66885ff1462) (w 0x2415586910fee 0xaac348829f0d06 0x14e429e853f1b86 0x1d433586e7130a)) (q (w 0x13f44ef40fb8a9e 0x140c2ac40fb81f6 0x1e24734429f8a72 0xc5c184844f0d5f) (w 0x253c56b846706c2 0x1a44677855b050a 0x34ca3a8c861053e 0x31cc3ae88071a16)))) (q (q (q (w 0x21843a8853d1b8a 0xa7c00480fb0fda 0x1e423c801e81f7 0x13441cd83ed0116) (w 0x11846948a350922 0xe2c2ac855b09fa 0x72412d4751925e 0x390c1e98bc704f2)) (q (w 0x2bc05083170612 0x1e1c3fa87e71152 0x1a1c38683f30b92 0x1d7439f808b030a) (w 0x28600487f70f46 0xd8418b86af1c85 0x163c142894f0eba 0x1a0c6e287dd0142))) (q (q (w 0x241c3a8853d0dce 0x1a4414f80fb0716 0x153c03a866b0cc2 0x77c03140a18012) (w 0x1abe3c382ea81f7 0x282386c49f0295 0x34cc40340a18302 0x153c20580748ea3)) (q (w 0x55c4fe40a18142 0x140c56b440b82b2 0x1caa40ec55b0ab2 0xce418886c704aa) (w 0x2c8c59281a313a2 0x220617188188347 0x1f1246ac2e3100d 0x198446a811905c6))))) (q (q (q (q (w 0x2bc3808e428233 0x41c40889eb8eba 0x46600484670232 0x61423c82e30f49) (w 0x156c050829f0232 0x4662ac84fd19de 0x285e18980f313f9 0xe2c04785d507e5)) (q (w 0x207450b83d09437 0x118450d88610232 0x368400480a10ab6 0x22921e8c1810233) (w 0x156c1e884611436 0xf460c080a11b42 0x2ba3edc10f0fb5 0x370c062481d9c86))) (q (q (w 0x9c1c140c588e6 0xb32550c3df07b2 0x2a8426783a3197e 0x1cfc3a5878d19a2) (w 0x14e429e853f1a3a 0xccc3994aa988e6 0x183c468878d1597 0x9e414084cf0746)) (q (w 0x1084314863107b2 0x14f429f8aa9084e 0x11cc2ae8aff052a 0xf4400482ab0d22) (w 0x1a0c00480c48c1f 0x14f429c866115fe 0x183c239888107a2 0x3161e8853f0142)))) (q (q (q (w 0x183e550874b1a39 0x33423c6c3d90842 0x169c554c5ff1b86 0x1a4441385770b96) (w 0x28c256bc4730012 0xe6c1d18ad71552 0x1a442ae8aff0f1a 0x14e429e80090556)) (q (w 0x3141e884730d06 0x14fc18e478d8142 0xf4405080c50f1a 0x1bbc24d8574818b) (w 0x3122bac06d0e06 0x9c2ba40c58302 0xe8c45483d907be 0x89422745758012))) (q (q (w 0xac420183370666 0x263c189851306be 0x242ae8aff052a 0x1e361e885390a7a) (w 0x2aa63ae8a89015d 0xccc11288610319 0xac450d80ed066e 0x285c18989fd06be)) (q (w 0x2843c68461131e 0x60414a80c50012 0x2b5e6e289ea8f1b 0x14f400480a10166) (w 0x6043c683d10a72 0x1e3601481a48167 0x28406280b31149 0x25427e8162818b)))))) (q (q (q (q (q (w 0xac407580291cc6 0x1c2c14b82f70566 0x1e9c2018927030a 0x1f1c3ee8dc50502) (w 0xd7c12682df1052 0x24330898f0626 0x14e429e80c50d06 0x24a405083d10166)) (q (w 0x2cc05081e70302 0xf4429f80b3063a 0x11fc6da40958142 0x1414f8ad68167) (w 0x318c15940c5857e 0xbde2ea897c82c7 0x24bc1c5879107dd 0x2521e8ce3f011e))) (q (q (w 0x1064554470b8b66 0x156c161853d0a72 0x11841f7890708a6 0x23c50d838b0e02) (w 0x209c40788950836 0x1404a85b10142 0x31643080c48f23 0x464554c5bf103d)) (q (w 0x2842ad84611436 0x16fc0624119812a 0x6541e840c5812a 0x31440f43d19c66) (w 0x46429e83d10b7e 0x25604a85b10142 0x1e42062c5bf100d 0x28204ac70b012a)))) (q (q (q (w 0x242204ac09505c6 0x114c1e680191cb6 0x23c50d890707de 0x106c08cc38b0cc2) (w 0x60404a470b8b62 0x25416f80a0812b 0x2860098372812b 0x1e4644e85b910d1)) (q (w 0xcdc19980691ca9 0x34d43758cbb03de 0x5ec3c34909838a 0x1a0c189836315cf) (w 0x22241428909104a 0x217440680951116 0x25403a86e70fe6 0x394a484c8d70cd6))) (q (q (w 0xcc40bb84e50152 0x161c0c2854b021a 0x1dc416682c91162 0x18e42b9819d0f66) (w 0x1ac03486f30c76 0x32ec2cb81ef0c06 0x71453c86eb1152 0xdb414283a3107e)) (q (w 0x242415780950cc2 0x1fcc42e86e70d72 0x235c04a888900ea 0x2fba3b8c66b0bae) (w 0x14a42b549098a52 0x24264848770962b 0x2ab4317841f0e7d 0x34040e682810e52))))) (q (q (q (q (w 0x231c19a833b0672 0x166466e86330096 0x11443008cab149a 0xe8c3f487f70ffe) (w 0x2c8e2308c289643 0xddc2c0864f06c9 0x198465883d90bd6 0x11dc61487bc9657)) (q (w 0xe8c2948b2b08c2 0x2fa608283fa976f 0x147c06680d102c9 0x1db411782310226) (w 0x100c3a087890e32 0x3374637841f038e 0x18045568a4d0b32 0x2edc6b5828508a2))) (q (q (w 0xe8c590858f0012 0x235c04a82ab0d22 0x2d40fa40d18dba 0x8bc116847b06c6) (w 0x2f3c39f87890ed6 0x33745568c6f083e 0x21844348601050a 0x1b7406887ed1066)) (q (w 0x235c04a86911212 0x2d63b8866b0bae 0xd8c230817b0ad9 0x23a42f583051962) (w 0x14a4330836b0dba 0x133c0f440d1850a 0x358a089cc4501ba 0x1afc5118e150e86)))) (q (q (q (w 0xe94089831306ba 0x14a41428c6f1656 0x34444e8661112a 0x61c3e4884310be) (w 0x14a433585d7101e 0x1dc405a88d70fea 0x31c45f828e81a3 0x294038818b0902)) (q (w 0x394c3ce88530f6a 0x127c1bb83971906 0x41c4718bb10c9e 0x14a433585d701a2) (w 0x2d442f87d70fea 0x399c2b440b58ee2 0x241c3f283730ee6 0xe2c0b48c65125e))) (q (q (w 0x1fcc29487c11a52 0x86a068c0b5012a 0xd746f081138c76 0x59614283130566) (w 0x1e6440680eb0086 0x20fc69481691796 0x71e49780951116 0x20344c7817b0d5d)) (q (w 0x261c25e41e98cd6 0x29c40e286530c9e 0xa1437381e91a5e 0x71c35286a90d42) (w 0x2d433586610716 0x25403a80d10b66 0xfcc02b83ea838f 0xa144ab857080af)))))))) (q (q (q (q (q (q (w 0x16cc3308b19060a 0x14a4632864b0716 0x7a605a80d1038e 0xd7415981130f55) (w 0x34a43c783130086 0x2a4a10dcae30012 0x17ac2c486b50476 0xabc2c7821b155a)) (q (w 0x3ac1c585b30cc2 0x378c35a421b850a 0xed400c85f51c6a 0x1e6c03c877307da) (w 0x241c3308d2902d2 0x1284327864b0716 0x86c118c52918ca 0x1284327864b1796))) (q (q (w 0xb6210dc52918ca 0x1b7410d43a5825e 0x2d406881c703d2 0x209c28c82d881a3) (w 0xfb44fe805f00c2 0xdcc03c87730626 0x241c3eb8d290462 0x128432786530716)) (q (w 0x14a45e580eb18ca 0x34404a8889016a 0x3465728aa2816b 0x1cdc37c87db1721) (w 0x164a0e3c33307a6 0x2ab20f4c633099e 0x11b4730421b8502 0x1b450d885d0746)))) (q (q (q (w 0x2bc318817d08c2 0xa0411687030e92 0x71c37786ed0df2 0x285c4fe82b101da) (w 0x222c00481e70626 0xaac4548295066e 0x175408c406d812a 0x14661cb8798815f)) (q (w 0x1b604a806d11e1 0x1fe445483130efd 0x1b447881e7052a 0x1b605a80950012) (w 0x316c6238e531761 0x14a433088e90dba 0x394a28fc36b0bee 0x127c1cb878f13f2))) (q (q (w 0x3ac6198bb10942 0x5ba2b6c31313fa 0x311c07f81050032 0x23a436e851f18b6) (w 0x17dc2fa85290cc2 0x61c2b6416f86d6 0x2d4036816f063a 0x147e05a84cb0e16)) (q (w 0x15b652682c70b31 0x15c63008d650d85 0x180446381e91779 0x30720f4c339188a) (w 0x1bb643186af81a6 0x3ac2488aa3008a 0xddc01384c106ca 0x15a423083df07b2))))) (q (q (q (q (w 0x61c45285290746 0x147c26580af03d2 0x2ab2013c0b500da 0x1ca4140873f0be2) (w 0x166402581cd1a02 0x33741d18451149a 0x1b619d83350c02 0x1c2c01382e31019)) (q (w 0x7362658095016a 0x1b20f4c3390ae1 0x15c43008cab0bbe 0x5bc44088d503d2) (w 0x9c00481e7015e 0x2d40e684cb0e16 0x319432782f6804f 0xc441028aac80db))) (q (q (w 0x37f467341cd8502 0xfca0f4c20304f2 0xb7c41342038ee6 0x150c30481e8840b) (w 0xc1c18881a30e56 0x311406e804b021e 0x1a44228820513a2 0x227444a884303ce)) (q (w 0x217c04a888902de 0x9c26580b5015e 0x2bc171880e815f 0x80a057c027016a) (w 0x12840d8879700f6 0xe2c632806d120e 0x14a405785b10836 0x25405a80271112)))) (q (q (q (w 0x1b63288b76804f 0xe9203dc33b06b9 0xccc38d40af83be 0xc4c43980ed0562) (w 0x307c4458743052a 0x1a9c70040b5812a 0x68e17d817281bb 0xe5c1b780711711)) (q (w 0xca411d82410b12 0x346c35382350346 0x1a0c33085771472 0x9c08f809500e6) (w 0x18ac2ff8a308347 0x1ecc0d186b50bd6 0x21cc0bd817d0662 0x1a0c3ea8661131e))) (q (q (w 0x1cc14280b5104a 0x1fcc4068075004e 0x2543f985c5012a 0x68c08485fa83d3) (w 0x5f419887b3023e 0xc4c4c7835d02f6 0x1f54445883f0cc2 0x9c03982850d06)) (q (w 0x20943f9880d00ea 0xa1405a81e9012a 0x2543f985c5101a 0x4266be835c816b) (w 0x1a0c61b86110626 0x20340398285016a 0x2d604a87f3004e 0x68e35a857f0579)))))) (q (q (q (q (q (w 0x2d43ea87270649 0x9c341809510ba 0x17fc3938d6883d3 0x1ad42f585f70c56) (w 0x1b9c142868303d2 0x1f54013866b0cc2 0x21743f985c500ea 0xa9428c41e9812a)) (q (w 0x5ec25e858913f2 0xcc411083610366 0x184463c86d91476 0x1aa435086e7050a) (w 0x19840f48c370d4a 0x1f5401385770cd6 0x21743f980b500ea 0x1c3468340b5812a))) (q (q (w 0x1d1c36c86a50c22 0x15dc3308e350b06 0xd1c10c86830faa 0x7a40ce8c9c83d3) (w 0x23c404a8027052a 0x1f5440680731be6 0x15dc2e58759012a 0x2d605a82e3004e)) (q (w 0x1ca0f4c3970b11 0x1ce013809502de 0x2561b781dd0649 0xa1416e8be50f8d) (w 0xc1404a87c10fc6 0x127c1cb8e530346 0x2ec432586530942 0x198408388e302de)))) (q (q (q (w 0x2f9204ac5290aee 0x6dc0f4416f850a 0x9c04a80728347 0x1cc05a4095816a) (w 0x1d2039c09505c6 0x24cc03ac3ff0d4a 0x15dc330838b0b02 0x1cc01385c907a2)) (q (w 0x16041188074812b 0xf442bb86610716 0xabc03980270b92 0x1a40fa4027812a) (w 0x1ffc19c87e680e7 0x169422c861a80eb 0x192c70c84e304d2 0x16aa04ac6d50dae))) (q (q (w 0x2bfa05ac3b70b9e 0x7a643081dd88e6 0x227a101c49d09b5 0x20a4170892b0b1e) (w 0x8c632284da840b 0x382a11ac9810961 0x2f0434c423b850a 0xca618d823a85ef)) (q (w 0xe9617382e90fca 0x203436f816f1031 0x1f944b6831b074a 0xe9617382e9102e) (w 0xb241ffc1bd1b45 0x14661898d96897b 0x14243b0451f874a 0x26222bfc0090de6))))) (q (q (q (q (w 0x2e6c2f582b10aee 0x1ffc5fc87f50cee 0x147c3fe87f30dbe 0xc4c338866d05d2) (w 0x1fca28fc3a5052a 0xac22efc0751926 0x3cc2fdc2951caa 0x1a8619b833301da)) (q (w 0x21b44b785fb10f5 0xcdc07b80ed01e6 0x324c159888b0666 0x177c1d282950626) (w 0x19b433882e10a3e 0x14842b445fb85d2 0x1a844b788868d4f 0xa5442382b310f2))) (q (q (w 0x12fa350c339114e 0x1a82354c4c117d2 0xba428f85df0bf6 0xc4c17086710cda) (w 0x2f9c2b4451f874a 0x123406d8aea8bbf 0x15a40b981770986 0xe2c2ef8e53093e)) (q (w 0x1f9a06dc3970722 0x36c35445fb9b4a 0xe5c4a240db830e 0x208463f86a901b6) (w 0x20bc3e3831317da 0x209436f88310bf6 0x19c433682e90a3e 0xe9418982e705c2)))) (w 0x2e4c2218ac881b7 0x169c03081e08a3f 0x5fb8b52 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(2,1491011),(4,67),(5,70126220951341722898841734),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(19,139102516093015),(30,1040433780048076967),(35,2656506796896321347588),(38,3837341644433029382212),(40,14698602646),(43,1044949476249731207),(54,70126220825223339737153670),(55,17614218290707897049534109230584750124),(57,3837251556495415607301),(58,1144014372185038888),(61,69823015288879),(73,69827377815614),(74,9445881501854522073238),(80,65894242622850079749456006),(85,8523413693230765957263),(87,1040435979809603719),(89,7637857366808617689224),(90,8523413693780588830886),(98,900818889641631796),(103,16912310364),(104,3800421132488084480022),(107,105015642783906),(109,141304157642848),(110,636377653753832153934760149160),(111,98967322140813),(114,69823015346208),(115,117661972979867),(125,69822771817639228533178503),(132,1148555359905349680),(137,468430990323638319),(140,76473118415821072867336361),(161,1098998719897100436),(162,981897982156128310),(165,1126020867820241083),(168,10847144917140509089798),(169,76775349875234925918404774),(173,6241632277),(175,120960709206197),(176,6510067772),(177,17614096554156082120646062487361650708),(178,262474724200137144536540545030),(180,120960574890165),(183,69823015346217),(198,144294180267714720978730915843553859092484),(199,905316444572663956),(200,572010484829118496),(201,26643054691),(207,51130847756321),(209,9003074081741430235269),(210,1315075283132653572),(211,1315079681447600132),(220,810742502202318980),(223,1135026966690889852),(227,144296839149656701945826493130459018575876),(230,4686017986905543950381),(231,10847144907794660253702),(232,722988416932649641539545645060),(233,1076480171736342663),(238,58830852202569),(240,819750800968704134),(241,1035927981531660455),(242,1035923583082487942),(244,109958344278113),(245,9408911438769072423062),(246,631406850764159563187671023686),(253,1071983720075411625),(255,1098999270056042692),(257,14430150854),(258,876598),(259,9408965491310919418006),(260,57177356402696),(262,38085074311363111413989420),(266,1315111018065862660),(269,572023680378134573),(271,2287666511357753573417),(272,102266259734690),(275,2150158270771006118243477641109550),(280,16443433158),(282,414377898989232148),(285,6510051369),(295,69827176046639),(297,30239925592079),(299,990909029768831124),(303,9003002017000365523125),(304,62870489056614781230874760),(309,7600779218981177393286),(311,13221855373),(317,3020234784),(325,837766848812695697),(335,53332421566496),(341,16979255381),(342,837769598330101906),(353,1035947774888738918),(354,17614380567314980266020994883139174408),(360,391843407506776071),(363,105014636109975),(377,12684083232),(378,138548599619708),(379,309521885379608565241174507566),(380,105016045502636),(382,1823994136525709318),(383,100067639189659),(384,17181909223),(385,139096274690133),(391,8389361723),(398,139649319157814),(402,1139514621721690274),(403,130300517498933),(404,8389402665),(405,16912982196),(407,314468808947946840344620072966),(416,12281348136),(417,76171071275208273185276037),(418,9408911437118798356614),(420,1040432131183337622),(421,1148522920622260386),(424,572008284127944752),(429,73753182877616450571665549),(434,1139534415078768836),(435,2804229396311381688324),(436,215421516399346320571583840296),(437,1148557009039925461),(438,123151745204276),(439,887298196832829572),(440,896305396087570564),(441,950348591616016516),(442,124804368744580),(447,32039854985043498058162180),(448,1459208065542299652),(449,1459212463857246212),(460,954875284611965060),(463,56631426146377),(466,141304157642804),(468,8560194581488607092818),(469,12027664488512367419431),(470,69827176153135),(471,12027736550504854511622),(479,14430101639),(482,1035945575865450695),(483,963883583378350214),(484,1035941177416278150),(485,1035945575462789254),(486,1035945575865442438),(488,1044962121438797993),(489,1819512527802261548),(493,8486470663288825380998),(499,981901280825409620),(500,8389115945),(506,1576329145255452749),(507,1761427),(508,981897982156013608),(509,8560239617486827618436),(510,9298203972522273767557),(511,2150098843603716459575852614696964),(513,15053020595190753755202),(515,923326993851793540),(517,51130982113313),(518,932334193106534532),(520,32038674249289998237212676),(521,986377388634980484),(522,68723637919785),(523,119860593524899),(525,126457259958377),(530,110514207752361),(548,9187487424849318944809),(549,38387453479846891496267846),(551,1842030525603495980),(552,69824827482185),(570,9298059812248247607377),(595,120960574963908),(596,981902380739747986),(602,1098995421161300116),(606,17613609736706072651362042559250710532),(608,120960574849172),(612,1130537661654278292),(628,981897982156111924),(629,52232909922324),(631,572007736318550042),(635,140204713124072),(636,7674566190327542120583),(640,29139809861649),(642,2535563671855448907461402672087084),(652,4161183785),(655,3837386685927398170694),(664,138553499295956),(667,53332622778385),(683,727939572995847766944275300358),(694,33249297426088228964261943),(696,4685941425714160541758),(698,257522661221307970811783872528),(700,76171329655755785862004884),(701,120960709206217),(702,9445872513349314060436),(703,309517049787010576661472133124),(706,129757942939812),(709,1144051209582936117),(711,8121049129),(717,81922005327925),(721,9187550532977523703934),(745,14430126215),(748,212945636320753039272520499204),(751,8302025738899525206166),(753,554003234286264358),(754,572014334193680422),(755,2150158270771006118244576951386156),(756,887284450118410310),(761,1639378441399271468),(765,71939646596776408078729384),(766,138554371571884),(775,144297005506052078873730826370291860029506),(779,1040445876622360712),(780,139654017630414),(781,131407076245678),(782,139654017433774),(790,6510067729),(801,614092010159119535842642960401),(814,9187550532977523703905),(823,57180980633648),(832,468412297619251205),(835,8043721778971679006760),(838,9003029041897000100023),(839,1144052860663316666),(846,4161183776),(851,1013430326977495200),(852,73753035276651610053705896),(855,29138601803795),(857,1153060608667254972),(859,3837386676579804168214),(861,855784545655636115),(862,9372085527155850346583),(864,626471413061253009550160543838),(873,1099008066618687525),(885,4464575966839121977352),(886,1992487063386608156676),(887,1769950938648330244),(888,76170886807767536089759877),(889,1787965337157812228),(890,1121526065158439108),(891,1751958533056086060),(892,1823994134176776196),(893,3318039),(894,1842008532686258180),(895,7748447747163028619411),(896,3691372576),(898,262470492295739760873408970758),(899,14430150839),(900,8389402686),(903,127007083274375),(904,68726725247029),(906,20937491106743614927114551351960944662),(907,139104663568468),(911,68725181661252),(912,3252517),(914,69827176136751),(915,140204511649967),(918,391858252457369607),(919,572016533283668015),(920,3350823),(921,1769972931565568044),(922,9298258019017209512132),(923,1783483730447679532),(924,14352044320389790793794),(925,1819512527466643500),(926,1121517267924459668),(927,14499618272979467206722),(929,468400752277233669),(930,8560329705974398263431),(933,3252549),(934,3318085),(936,109955995058228),(938,3252551),(939,65894390187793823386845316),(940,1139538264241578153),(942,14942340130748496445506),(943,756685010740740136),(944,14610298737421724516418),(945,633901773896676362166604251298),(946,16913375373),(947,136349576364152),(953,1013429776953188487),(954,3318111),(955,900800198816596040),(956,1837537923642941517),(957,9408884439714182586569),(958,9150598490336890331256),(959,163426825749722230154764369926),(960,954843394345042004),(961,1134987379439861884),(963,1148555359369486496),(964,37480722203628425615786028),(966,1315075283132653589),(967,1143994578694602878),(968,9371981927318366920809),(969,963850593599782998),(970,819735405523927094),(971,1035908187637710950),(973,810728206269186100),(974,40136738152465),(975,7859195771097120219196),(976,76472860084835697019748486),(980,99515802632276),(981,2150098844208105591415721020260358),(987,414377899861377029),(991,1040442028130336904),(993,1139547610493493461),(996,123709823385681),(998,1117012568181407864),(999,1148545463831945391),(1005,14647106643980540108804),(1006,9335178535351274446865),(1013,1040449722295435396),(1020,47832917008403),(1026,1116993323036344440),(1033,53330475032593),(1037,17614360195764021198591594200123359236),(1038,1819512527265316896),(1045,6510256181),(1050,15053034108739421585474),(1052,959359089606967336),(1054,8486403092793753395252),(1056,119989355976491107170304004),(1058,1035926878865449012),(1059,5704687666),(1060,9002961470857877291141),(1061,4161011729),(1063,1116972980930379896),(1065,8117526758669507674244),(1066,53332488560657),(1067,67707262165158179432210473),(1073,243207025469734916),(1081,4161142805),(1094,140204712927422),(1099,463918595878346759),(1104,1013429776952729733),(1108,468430991934283783),(1112,463922444504809545),(1113,1182081070102540199220044141508099173890801668),(1114,1035927977974374454),(1115,69827377741886),(1116,77078356169914583492591688),(1117,563009333223923780),(1118,69825297276990),(1120,16912982191),(1121,463922444504735766),(1122,131401304367238),(1124,140754603065555),(1125,572017629976780822),(1126,51682885394454),(1127,1153061709118488782),(1128,34088551882774),(1129,71334740735372763992096820),(1131,109962438058089),(1132,1761490),(1133,116558367064148),(1134,118211393167510),(1135,959382182841196677),(1136,119859049816219),(1137,120960574963893),(1138,127006747828393),(1139,12950091770787864870978),(1140,9408979022453115945148),(1141,140754200363221),(1142,70126220505421030774784055),(1143,123705125666952),(1145,4161142801),(1146,954878033323925636),(1147,544996034964226096),(1148,118210990030983),(1149,9408663724294946341006),(1150,9003074081740625051817),(1151,574474002033391393988452622470),(1152,1040449724912951465),(1153,8560329705974398525606),(1154,127008023060627),(1155,139102919499972),(1157,8053489704),(1158,9445881522748867313852),(1159,118210990096519),(1160,69827176415287),(1161,5132066197616472040308762492698792),(1162,3173137230899041058820),(1163,30240126828564),(1164,5132068673494926748087891515539488),(1165,756686656652083240),(1166,1116974629257904180),(1167,139104663273524),(1168,1144013821154672724),(1169,1143996227424780340),(1170,572023680042401840),(1171,262470492037476332793191841836),(1172,3624304680),(1174,11342381110),(1175,14295834771),(1176,572014334193565744),(1178,69825498669118),(1179,1139531666702352538),(1180,46733808001044),(1181,1148557008301629628),(1182,17181712592),(1183,69827377668149),(1184,572008835561537558),(1185,10134519894),(1186,10134519862),(1187,68727664771125),(1188,69827377766453),(1189,117112082866324),(1190,905311496099233937),(1191,4026867744),(1192,69822679687200),(1193,11073396756),(1194,6308945987),(1195,10805018672),(1196,73753035303594033852882964),(1197,121504424476732),(1198,1098995421160833157),(1199,14430150806),(1200,140203706179774),(1201,140203706212542),(1202,69827377725500),(1203,9003056067342652514500),(1204,1099005867595538637),(1205,73753035303679256004509896),(1206,16710549556),(1207,1761493),(1208,14698602631),(1209,69822679744544),(1210,69822679760934),(1211,69827377725493),(1212,32989040255012),(1213,68723033915428),(1214,1044959372659728548),(1215,563000534983155732),(1217,572010484829143110),(1218,53332622778400),(1219,743151116342337574),(1221,69825297047574),(1222,68725315903508),(1223,3557163040),(1224,34088551882790),(1225,140754603188462),(1226,140200551743650),(1227,1099008067021586501),(1228,1099005867594719301),(1229,9408965508352879984802),(1230,626473226745130290490632544289),(1231,7181320242),(1232,515044718053547153251739172996),(1233,73753182904654541010337960),(1234,105007051849766),(1235,68725986951200),(1236,8043636202331213807758),(1237,981872689764515982),(1238,9298203960426504749220),(1239,140204713124030),(1240,108308070047826),(1241,9335151507164628623561),(1242,1139538264241840292),(1243,9335151503865019850899),(1244,68725584339004),(1245,6510313552),(1246,8818584112558756855958),(1247,81919790981188),(1248,9224471039422762541239),(1249,8389607516),(1250,69827377766485),(1251,1013430876330262673),(1252,53332622876704),(1253,3837251556495415623687),(1254,68727664451629),(1255,69827377856604),(1256,69822679785510),(1257,9335151503865624019122),(1258,887277852243435580),(1259,990909029164556421),(1260,69822679752751),(1261,572024779621326918),(1262,60480119447569),(1263,53332488560672),(1264,68723033899040),(1265,68725315903541),(1266,1148555905367113890),(1267,3837314620635906121735),(1268,40134926188552),(1269,32039854985043497655394336),(1270,30240126844950),(1271,8389607469),(1272,4686036011750017957937),(1273,6510329873),(1274,495453140528291910),(1275,563017029805252677),(1276,13892845703),(1277,68726724927508),(1278,32989040254996),(1279,68723168157716),(1280,468427692459999300),(1281,54429986775078),(1282,68725651431484),(1283,563000536661000252),(1284,9335151503865355395219),(1285,53332018855968),(1286,139654017376430),(1287,9335178535359059820717),(1288,1139538264241578148),(1289,69825297104947),(1290,53332018872340),(1292,140203706245310),(1293,117111948648617),(1294,47834460635158),(1295,1153061709319880894),(1296,1044959373129588869),(1298,1098995421160382485),(1299,9003056067342384013476),(1300,6510313489),(1301,1044959372659425413),(1302,47833453846550),(1303,572010485164728352),(1304,140204511707319),(1305,120960574455941),(1306,1098999269653364937),(1307,9371909852130196578344),(1308,9224471039422963835027),(1309,17114710203),(1310,6510067760),(1311,69825498374192),(1312,69825498374185),(1313,69825498415159),(1314,32988100558865),(1315,139654687866932),(1316,1099002567986733211),(1317,7674566190327676371077),(1319,127006882062505),(1320,7010587004609114439734),(1321,633902378470266617430572597296),(1322,68725181661204),(1323,311992929939422362203222278210),(1324,113260906021007),(1325,69827176489054),(1326,100065222246449),(1327,127558852591782),(1328,4026794001),(1329,8043636202331884937358),(1330,68725986730025),(1331,136904701427878),(1332,631419243840446821342454792354),(1333,14698602694),(1334,118210789040275),(1335,1153060607929049248),(1336,117112082825397),(1337,314470321470415540720478142508),(1338,38387232159454252388393015),(1339,1071984270166646959),(1340,4058752127206894788649),(1341,123709823721617),(1342,9445872500153832251552),(1343,69827377872990),(1344,1098999269653364869),(1345,117111142907997),(1346,468414497984487432),(1347,824257697989820468),(1348,1819512527668027438),(1349,69827377668156),(1350,896273507364388902),(1351,1035937873579024425),(1352,1099002567047020653),(1354,1035944471051493460),(1355,1044962122310688903),(1356,572013782424223761),(1357,69827377815646),(1358,118211795779765),(1359,130857387475110),(1360,97926828689898649003040838),(1361,463918595878494230),(1362,4058752127208035786790),(1363,68726724984891),(1364,900819989153259574),(1365,8560329696077853819015),(1366,572023680378134576),(1367,140204510666815),(1368,97318457376933),(1369,1071970524258156689),(1370,752161617890566214),(1371,2007255),(1372,68725181661237),(1373,9002970490149545255045),(1374,69827377872958),(1375,138550679412790),(1376,138553900974141),(1377,138551887462461),(1378,1130537662727880868),(1379,1148555359906267298),(1381,14499618258134516482092),(1382,7047444454062500708488),(1383,468427692459982856),(1384,382843355748802580),(1385,140754603188414),(1386,9224471039423366734002),(1387,32040113293504824629190688),(1388,7181500464),(1389,70124929224335269256724533),(1390,4612235514761699729478),(1391,53332421550148),(1392,69825498669088),(1393,29140078370836),(1395,1148555359369486369),(1396,855771900198133895),(1398,17181909193),(1399,3837386691973973729321),(1400,7674777890300112208007),(1401,118211594543305),(1402,9224471032275668664483),(1403,1144034165945630846),(1404,121501739794452),(1405,572014334193713222),(1406,53332018831392),(1407,7181500496),(1408,14430052487),(1409,16912310332),(1410,1148522920420991122),(1411,8389484636),(1412,5704704053),(1413,68725651243067),(1414,1117010915222388856),(1415,1044959371854258309),(1416,9298258019017209249956),(1417,127008023134409),(1418,1153060607929000096),(1419,3837386676580274069545),(1421,68725651120160),(1422,468430992672219143),(1423,3837386691975785865248),(1425,123709823262801),(1426,8523595835),(1427,134702322122836),(1428,130857387614409),(1430,140754603163711),(1431,108312969494662),(1432,69825297104943),(1433,9408974522153566994622),(1434,1040449725718405270),(1435,11275468849),(1436,968378385771675814),(1437,14430027799),(1438,14429872278),(1439,14429634631),(1440,140203706007675),(1441,69826370846779),(1442,1148555359905251360),(1443,563000534983155748),(1444,76473118397796776538341508),(1445,604184865207686417045010022532),(1446,68725181653069),(1447,69827176546359),(1448,1819512527466668073),(1449,69822142816288),(1450,981902380337037398),(1451,140203706310846),(1452,67623992074276),(1453,14428987415),(1454,138553499295951),(1455,626467785914823261992053440675),(1456,8389402718),(1457,8389607521),(1458,122408425186410819356295234),(1459,119688342092277903713206338),(1460,1153058410180960457),(1461,1148555357826113726),(1462,1148518522240155798),(1463,8388976672),(1464,127008023060630),(1465,8560226109437932347527),(1466,5132053807939250390002940544860292),(1467,70126220951332925597876358),(1468,1044949476249747589),(1469,9002970490152766840979),(1470,563003285440069692),(1471,131407076245695),(1472,1153061709319815374),(1473,118210990366855),(1474,1139534415481462938),(1475,52292129844532700460974216),(1477,139654017458350),(1478,114362699792517),(1479,56628540227631),(1480,463901001544548359),(1482,119859586490514),(1483,631406848624130084504009670694),(1484,9408961004756541432034),(1485,68727664902197),(1486,1076486768202145926),(1487,1076488417469587590),(1488,65799361919847723191458143597205340201),(1489,6510329941),(1490,1153045213558153376),(1491,1099005316161675397),(1492,4685941425714898853961),(1493,66800826099900788803485832),(1494,1121513419298078868),(1495,92369111253032),(1496,1139534415078654100),(1497,110510986133649),(1498,127554355568709),(1500,7785431311700773118084),(1501,14429634707),(1502,69825901346878),(1503,1035937876733272169),(1504,37782953658532082238308398),(1505,62266690256615718287179910),(1506,1837535725022232626),(1507,33551491928950896100589612),(1508,136905037242564),(1509,120960574890132),(1510,136905171460193),(1512,1098999269787607236),(1513,563003285842878496),(1514,1126034062765080754),(1515,1126036811544150194),(1516,123151745204264),(1517,1121517267790217349),(1518,8523849813),(1519,936859236700323973),(1520,68725986992195),(1521,87971266215999),(1522,69823015346224),(1525,8523849820),(1526,8389304373),(1528,549493036112338997),(1529,140204712927452),(1530,139104932913377),(1531,34087612186641),(1532,69827377815607),(1533,81920126541909),(1534,8043640691637190017166),(1535,9445746389467654258838),(1536,1121523307318419497),(1537,1013408883009814544),(1538,1747420847360221188),(1539,720658413684662405),(1540,563017029805056045),(1541,120960574963860),(1542,8560068465856640852101),(1543,1819524075560017952),(1544,7859218289095257071676),(1545,14430027959),(1546,9408879933364501004454),(1547,9003029034199143522468),(1548,1153060607123661005),(1549,1787970838340345860),(1550,3557179412),(1552,16846086279),(1553,563000534513369133),(1554,4058752110714287366153),(1555,8560329692229227577479),(1556,123709823778961),(1557,16040902799),(1558,391858251249369095),(1559,59380607877137),(1560,860244157368016937),(1561,1139534415078768788),(1562,572025877991907383),(1564,138551150084251),(1565,140204444549345),(1566,4685941421315644186672),(1567,9445881478213142839446),(1568,69827176489015),(1569,1013427027905642644),(1570,69822679785494),(1572,14430150791),(1573,9999671349),(1574,75264155684704446714396840),(1575,8744680027829260558468),(1576,76775608134141813517041800),(1577,572025878663061559),(1578,2109623162728739484342333489594372),(1579,7859195749650737307698),(1580,81917643235378),(1582,4026925073),(1583,936859236700815493),(1584,572010484828921878),(1586,120960574963913),(1587,9335151503864080212132),(1588,1153061706366836926),(1589,15101296848),(1590,121502545084448),(1591,60480119504937),(1592,9187518998432269648040),(1593,6509994025),(1594,59380607868976),(1595,1153061709118300359),(1597,515036255277526834930159779856),(1598,118211594469559),(1599,121504558719036),(1600,1139534415213011125),(1602,118211795820692),(1603,4021858626415561875526),(1604,140754602672239),(1605,761165517469425716),(1606,9408911452513974599830),(1607,572025879535558743),(1608,4848070369274782622717381442863238),(1609,1148554810553598177),(1610,8389484597),(1611,990909030104334484),(1612,8744801638765309755528),(1613,73753035303668810107093128),(1614,3557179428),(1615,1139534415213011092),(1616,270245118056177705),(1617,123314344747336099095494722),(1618,140204713033953),(1619,33539064520742),(1620,4058752127206357917734),(1621,4058752127208774099017),(1622,9408979022453182972082),(1623,138550612820022),(1624,59380607877161),(1625,1144032512986611838),(1626,116560313360519),(1627,311992929976338370547801489474),(1628,120410953269398),(1629,47832447107091),(1630,563017029469773901),(1632,623995532835135331207757758596),(1633,1747425245675167748),(1634,77682892848727232232439986),(1635,8302025713055632785449),(1636,123155436830816),(1637,140204713124078),(1638,563003286044188752),(1639,57179973738535),(1640,307042379040141845761037533250),(1641,10256777048639016419346),(1642,64987363763653682459099268),(1643,14429528199),(1644,15503909011),(1645,127008291610825),(1646,69826371084375),(1647,65894242622850078675615876),(1648,3557064724),(1649,1148557008704381135),(1650,9335065932723052249140),(1651,69826236973103),(1652,140204712927415),(1653,6510313545),(1654,1022438075987951764),(1656,572013783833829449),(1657,252559716987521837668862312452),(1658,138549807513654),(1659,262463237929061735117369688068),(1660,130857387352233),(1661,16711589942),(1662,1319590975911280644),(1663,70126184003803232857030790),(1664,262460819745340580137078677510),(1665,495453140125556784),(1666,572017632325853246),(1667,1008926177124515936),(1668,262470492037476332790507159556),(1669,1819512527265275936),(1670,8523825199),(1671,14429905043),(1672,14161494171),(1673,118208238616711),(1674,163426221028544491710826299398),(1675,572024230133956687),(1676,423386199232208969),(1677,12685050031),(1678,119687567288493311217205314),(1679,68725181481013),(1680,9408965503955303137430),(1681,130307229065376),(1682,129755862343813),(1683,3136216737647807332357),(1684,120960574890117),(1686,1071984270166999175),(1688,32040297801484556246286402),(1690,463904850171043881),(1691,3837386668332997222408),(1692,14905446623357811671084),(1693,1035946126091075784),(1694,17614096554155175573891340048665821190),(1695,463901001746030614),(1696,9298064316948259307644),(1697,16912310325),(1698,495453140125351953),(1699,68723436593188),(1700,1787996129121157170),(1701,7859051647112414560389),(1702,51682885427219),(1703,7305658333200229924999),(1704,981894132925939847),(1705,981889184855023751),(1706,126457259827241),(1707,2150175606465544500002193808932908),(1708,8389115952),(1709,126457260343401),(1710,7342691439533838475398),(1711,8523309088),(1712,572008833883758630),(1713,243207025671061508),(1715,139648111247486),(1718,572025878663045173),(1719,68723637919792),(1720,1842030525804879918),(1721,4685936917166730846270),(1722,4685941425713019543593),(1723,97318457409577),(1724,1319612968828518444),(1725,68726725238869),(1727,1761478),(1728,10805035056),(1729,77077064618614495277891726),(1730,130299107868713),(1731,17614360195764928077432756408097587204),(1732,959381083329708168),(1733,90713736257586),(1734,140752589545673),(1735,69827377856572),(1736,69825901346907),(1737,623995532539951397781544468676),(1738,1035941177416278159),(1739,4161241129),(1740,68725584339012),(1741,69827176308815),(1742,3837359658831538552840),(1743,8523726907),(1744,6510329929),(1747,69825901322327),(1748,68726725271643),(1749,20771378196846996932004104412875571244),(1750,932349587208978577),(1751,1639378441399312428),(1753,9150404785519160893462),(1755,9335169517714511872120),(1756,4161241133),(1757,8389115949),(1758,495453138984509485),(1759,60480119504941),(1760,436895898468458528),(1761,53331481927712),(1762,6510190624),(1763,262474118076930293647676858374),(1764,8052374130474456311964522525278231),(1765,12818284576),(1766,563017031013433421),(1767,468426593351049284),(1768,1819524075560099884),(1769,572014334193483838),(1770,941309501624598596),(1771,1121506821422514309),(1772,589329282504815960586917822598),(1773,9372067512758616572001),(1774,9335065932723455115348),(1775,572013781216305193),(1776,262463237818372264576912883718),(1777,851279296895164548),(1778,1117003218305491064),(1779,495453140125556777),(1780,8560329705973257265287),(1781,819747499279196214),(1782,631419546256301607894142754978),(1784,92369916469353),(1785,631419546256495266526410383522),(1786,810740300024455220),(1787,1035920281392980070),(1788,5192923331761572758883667984105556),(1789,9371990951566763212966),(1791,981897982156275784),(1793,810742502202318983),(1794,140204444541135),(1795,73753182904654541010378920),(1796,139654687866934),(1797,6510051376),(1798,77380587633871626239868960),(1799,6752310066280509227158),(1800,572016533216559145),(1801,136902620020790),(1803,2515291170608515828862765410648105),(1804,1130507972356915350),(1805,9187298273665976377398),(1806,136904230830134),(1807,5132024102214232180264296217116804),(1808,5132024102214232180264296217116807),(1809,5132024102214232180264296217116819),(1810,1148557009911980194),(1811,495449290224042025),(1812,60479649685545),(1813,57177356419108),(1814,557135889237352859916657819783),(1815,1035926878462746676),(1816,1013429776953188485),(1817,127007888842916),(1819,57179973722149),(1820,9335169515514951745656),(1821,6752310062980899766304),(1822,12819341344),(1823,1044962121438535813),(1824,8117526774613633728564),(1825,222108462850094),(1826,77075920906969478210011286),(1827,32989308690452),(1828,8560302677228868739208),(1829,68010121088617062100770900),(1830,29140078297108),(1832,544996035299770441),(1833,119861063303365),(1834,17614035657403322253988199937570127876),(1835,117112150016197),(1836,9335047913926496256052),(1839,7674732831760427630725),(1841,73752592523262044281241748),(1842,69825095983126),(1845,14942159966418610733060),(1846,38085258972461381534007340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2601304 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e02336c37d0965 0x103c24646a18dba 0x148c63287038812 0x2e140b380508e17) (w 0x1c2a386c5230ad6 0x220a385c875093e 0x159c38582ab0e1a 0x1c2e291856b0312)) (q (w 0x159c3858aed0e05 0x1c2e291856b0312 0xa24706898f123d 0x1a1415580270f5e) (w 0x29843d8470d8a46 0x1c2c38680510e33 0x59c182818902f6 0x1a1429186b10ad6))) (q (q (w 0x59c5c2871882cf 0x1c3434286b1060a 0x15ac0c4817b0e16 0xf220b3c65f0a46) (w 0x16fc42c45d38ba6 0x1c2e0be85008d63 0x1c360cc819b0ca9 0x202a38cc06105b1)) (q (w 0x1c5a38dc8090556 0x1e02181c8830606 0x1b0a395c0270556 0x8f44d147418bc6) (w 0xaac1f3423d8b06 0x193c26d474796aa 0xc432f85870ed7 0x114c00c83c88edb)))) (q (q (q (w 0x1e662298d7e8ee3 0x210e2a086070d8d 0x220630883bd0b4d 0x229658d830f0e6d) (w 0xd8c18d8313102d 0x4cc0fb82d8917f 0x1a0c37340d781ae 0x201a0fbc6b30d6a)) (q (w 0x12fa359c7a50116 0x3282463ce530a4e 0x192c26e48d5863e 0xdc41b984da91e3) (w 0x24ae4b787809213 0x24ce41182ab1041 0x17ca321c4770c85 0x33c22f9c44f0f16))) (q (q (w 0x171c2c3478b8a7e 0x19ec33c8bc09303 0x285e0c287ae9313 0x288e24c85431161) (w 0x67431b83270b09 0xc9e18a82b70566 0x2936155802710d9 0x3ac32786d3056d)) (q (w 0x13f42f58bcb146a 0xe2c332869b0d32 0x65c0cd85aa8da7 0x1c6a51ac7d3076e) (w 0x16ba549c80b004e 0x17f2564c19b032e 0x19642c38583070e 0x66c0ca821109ee))))) (q (q (q (q (w 0x377c3cb4ae58ba2 0x1d7c626879b0f2a 0x66c17482e705c2 0x2bae00b80110036) (w 0x1f8a58ccd350f2d 0x2c42575cae515d6 0x84434886590b8e 0x1382590c19b032a)) (q (w 0x4846658b2b973e 0x2e0600b8aeb09ee 0x23643258b2b0da1 0x4426586711286) (w 0x19645884671802e 0x6541088b810ce2 0x1e52338caeb0336 0x4400d8aeb85c2))) (q (q (w 0xba43e04b11802e 0x2fe459087d69657 0x2e0658886710fc6 0x85c0cb8ddb14cd) (w 0x5c008801b1632 0x2c625c4c7e30672 0x2e243ea86e10602 0xb9c3cd87e30672)) (q (w 0x44174875f1622 0x2e043f0801b002e 0xba43ef46718ce2 0x2c6469a875e9633) (w 0xb9c3cd8b110672 0x1f7c00d8011002e 0xb9c69a879a9623 0x5c008801b0fbe)))) (q (q (q (w 0xe8c64485989633 0x22cc28886969703 0x27a429c80691782 0x18cc31c87d51162) (w 0x16642cb86df0c06 0x1ddc1d18b811976 0xccc4d787e115ca 0x16dc58c8331066e)) (q (w 0x1f4c3ec87cb038a 0x1f7c588878f0ce2 0x2cac00b80110036 0x5c3ef8aeb0fbe) (w 0x54a338c01b0022 0x1f842e38a6709ee 0x1f7c33887d71642 0x54e10b819b032e))) (q (q (w 0x19c624e86610e19 0x16a42d582171419 0x1e6a459c1970336 0xb7c3ca82e31612) (w 0x27a600b80110036 0x5ec3ea86dd0add 0x31bc1b08e2708c2 0x444f4875f050a)) (q (w 0x27a62df80170036 0xf6414083790be5 0xccc2398d030c52 0x22343ca87d5066e) (w 0x1f444f483311672 0x22cc34186710b7e 0x16ac2d4839b0bfe 0x6643f0872b0f26)))))) (q (q (q (q (q (w 0x1ddc3ec819b032e 0x19c600d80170022 0x6140b98d1111b1 0x250c2df89dd003e) (w 0x5c008801b0662 0x16a42ff84cb043a 0x1f02459c1970336 0x1f14142837711ca)) (q (w 0xc6c5f6835d140e 0x23d44d649e989fa 0x62c4f48569090e 0x22cc34881950422) (w 0x1f444ee801f0b56 0x65c0cd85a90bfe 0x7e00b80110036 0x11cc3148bb507b1))) (q (q (w 0x7c3ea89ad832a 0x16a42ff85ab0736 0x7e2df81970336 0x5c00885bf0eed) (w 0x14847294ae58036 0xa543e288e314e2 0x1c1c08687950596 0x5c008801b12be)) (q (w 0x1ddc4d687d5093a 0x2b9400d80170022 0xef42ff88b3003e 0x65c2d585a90736) (w 0x5c00887770336 0x7e3eb86710036 0x66c0cb80170015 0x2faa005c7d7003e)))) (q (q (q (w 0x16bc229856909fa 0x22dc29f87d5030e 0x1cac3f0819b032e 0x7e00b80110036) (w 0x1e54164824b1781 0x1b64198835d1462 0x1a7c31b86750cf2 0x1f843e5830f0d36)) (q (w 0x5c00d878f0e56 0x139c26846718022 0x108402648b38932 0x2d442e587c0809b) (w 0x26b63ec87cb0eba 0x2a9c572c6271541 0x418d835d135a 0x1f2c02687610e96))) (q (q (w 0x1f5c2d7839b1166 0x1f842d881970336 0x4400d80170e56 0x47c5b64aa78fb2) (w 0x66400d83330f2a 0x2bae0cb80170022 0x43426b8553196d 0x1f2c10e801b1352)) (q (w 0xd8c21f840f0fb2 0x2a9c1988aeb135a 0x116c33888b3009a 0x65c3c785af0736) (w 0x1f8418d87d70336 0x4400d80170e56 0x1e52338c43f0b62 0x26b6198833914a2))))) (q (q (q (q (w 0x65c0cc8671003e 0x6c00587770fae 0x1f4c6ec80170022 0x5c3eb819b032e) (w 0x6c008892a803f 0x192c46c4671802e 0xce44b1878e9257 0x6641988b390f2a)) (q (w 0x5c008801f032e 0x1ba436849638036 0x1e3c335854f11e2 0x6c00b8011003e) (w 0x23d42c44a518d22 0x348c4f48aa78ad2 0x61c0288645082e 0x65452887d511b2))) (q (q (w 0x250c4b184ab0336 0x2b241de86710996 0x258e008801f0fae 0x197c2c48d850ebd) (w 0x11cc1ec83770b96 0x1f8465287d513d3 0x66c0ca878f12c6 0x16c43eb8ac90736)) (q (w 0x6c00b87770016 0x6c4f449638022 0x66c0ca80170022 0x2a9a4f4c7e10b62) (w 0x191420b852b1a46 0x1f5446c818700a2 0x65400887e113d2 0x12ac1de839b0336)))) (q (q (q (w 0x1b8c47a856e93d3 0x66c0ca80110b12 0x239e473854894a3 0x191420b8d2314a1) (w 0x1f5446c818700a2 0x444a184ab077a 0x19dc5b186910996 0x250c4b186b913d2)) (q (w 0x2b2433884cb0cd6 0x1ddc005801f0fae 0x7e00d80170022 0x13824b1c4870ad1) (w 0x132c00889e99286 0x2a9e19c88ca94a3 0x15bc2b5842b082d 0x2b2636e818b02ce))) (q (q (w 0x7c00b8b9f14a1 0x1a2457a4a518016 0x17ac2c48e530722 0x19943af82850c56) (w 0x5c008801b0b96 0x18442d8819b032a 0x26b455e4aeb8bfe 0x1f843c08aeb0fc6)) (q (w 0x29443e9872b0002 0x2c2d8801f0bfe 0x4400d81970332 0x1e02005c7d7002e) (w 0x28d4000801f9c66 0x5c008801b0b92 0x6c00f47e3832a 0x7e0ca80170022))))))) (q (q (q (q (q (q (w 0xacc08680eb1765 0x1e6c26a8315052a 0xb8c1cd82910f2a 0x23c2d5820105be) (w 0x28d400f84931be2 0x65410887e30b62 0x6c10b819b032e 0x2c3eb80170022)) (q (w 0x444f48792803f 0x28d210bc0170036 0x7c3f0872b0b92 0x1f5c00b80110036) (w 0x18dc369400b8016 0x41c3cd801f8566 0x5c008801b01d6 0x43c0831b1822))) (q (q (w 0x1cac3f081950b62 0xa4600b80110036 0xa440cd819512f9 0xb8c55c879a8523) (w 0x124c00085bb0f82 0x1f8400582910fa2 0x5c008801b0e56 0x1b4e1c885fc8523)) (q (w 0x1d245508473196d 0x32ac268844d0e72 0x18d433b8679009a 0x1f2c34c869f0c66) (w 0x16e400083a30fb2 0x6c00b872b0fc2 0x31ac3ea47498022 0x1a6c26884fd0aa2)))) (q (q (q (w 0x11842c986330c72 0x17ac2c4837707b2 0x66c0ca831b0e92 0x16e400087810cca) (w 0x6c00b872b0fc2 0xf6430f83a30022 0x1d242f5858906ee 0xe8c0cd81950cca)) (q (w 0x16e400087810636 0xa443bb872b0fc2 0x4400d81530016 0xec45ba4291802e) (w 0x187e00b80110036 0x4400d86710f25 0x16ec6ba4671802e 0x3444564826a8e93))) (q (q (w 0x1e3c65288d908b2 0x61c270839b0e92 0x2c3ca821d0242 0x1dde008801b002e) (w 0xcb43bb823b0fa9 0x1d7c182821d0422 0x6540cc82bd05c6 0x1f140a982910f26)) (q (w 0x84600d80170022 0x1a6c3198a8d042d 0x280a3bbc51b0636 0xe6c0b985970662) (w 0x6c0058795042e 0x1c3468880170022 0x1ddc3f0821d0d06 0x1d2210bc00b0ce2))))) (q (q (q (q (w 0x85c3c7421d967e 0x71409b813d043a 0x443ca87930016 0x1f0210bc01b002e) (w 0x1f1410b821d85c6 0x8762dd821c842f 0x1f1410e8667042d 0x199c10842178016)) (q (w 0x54c3e28291042e 0x1052108c7c505ba 0x6640cb8b390662 0x5c00882df0ebe) (w 0x17d42c441978036 0x66c0ca83870333 0x128c20b41958cbe 0x65432f83b10c3e))) (q (q (w 0x49c0cb87e109c2 0x5c00d80110f26 0x66c2eb8b5e832b 0xb7c0ca8bed0fc2) (w 0x12ac005858d0cd6 0x1762005c2af0ce2 0x65614a80f101f2 0x1e5414a88470ce1)) (q (w 0x54c14882110016 0x2e00b80110036 0x5dc22d845d1919 0x5e0c782ea8023) (w 0x3c400dc4970961 0x9ac22d817082a7 0x114c1e4419789c2 0x84650284b08337)))) (q (q (q (w 0x85e2f58e530b11 0x22ea10ec33d1685 0x164a148c3790bda 0x1a5a19ec5950756) (w 0x10ac2b5461f9522 0x1c3634488ce8ce3 0x8423a4c5210ad5 0x27c45f247778a36)) (q (w 0x1cd23e5c6770672 0x198c65647d18b62 0x13f425347d78542 0x180459d88ca8fb3) (w 0xa4628b82908fc7 0x187228bc00b1211 0x22ee2d585a704d2 0x232e3b087550679))) (q (q (w 0x16224bec5c71175 0x199c3e849ad8bfa 0x27a62e68b768fa3 0x252c0758321003d) (w 0x3ac541401f8f02 0x1704000801e93e3 0x103428b8b5506e6 0x7e0058413080e)) (q (w 0x280e2e886590e69 0x1a445014a358f9a 0x2c1b7840706ea 0x1e0c2e88b4894a3) (w 0xabc1b7837514a2 0x1e0a528c00b03ce 0x2944427872b003e 0x101c206851716aa)))))) (q (q (q (q (q (w 0x104c6ff800b0826 0x7e0058407081a 0x37fc1b8836f0849 0x101c206801f0ebe) (w 0x1e6a00fc00b0826 0x1cd2172c01f05ca 0x1f4464587810cd2 0xdd41b7801f0f36)) (q (w 0x213c28b8b550e56 0x101c206841305ca 0x10346ff85d50016 0xb960058413080e) (w 0x1e041b9836f14e1 0x2d5400f879b0002 0x104c203840d0a2e 0xdbc1ba8a350016))) (q (q (w 0x101c20684131bfe 0x1d1a212c6910016 0xdbc212878314e2 0x1034209851706e6) (w 0x7c3cd800b080e 0x2ddc3eb88ba884b 0x16dc3e687971406 0x1d7c21285b10b82)) (q (w 0x37fc00f879b05ca 0xdc41b7841306ea 0x2c1b98407081a 0xb960dc89ac803f) (w 0x1e0c17389e30f35 0x103428b8b550556 0x10960058413080e 0x4dc09e8be31b2d)))) (q (q (q (w 0xb94109814d175a 0x1e6c3af87830642 0xb9c174865b06ca 0x1e042098375080e) (w 0x2c1b78373084a 0x1e2c4be879685cb 0x2d541b883750f1e 0x10341728d070a2e)) (q (w 0x7c0058413080e 0x1e2e32d8d9286cb 0xb941b9836f0d22 0x104c20384250f02) (w 0x2c144d742e58016 0xb943c186830caa 0x10943c0865b06ca 0x2c1b9837505ce))) (q (q (w 0x1e041b984a685cb 0x213c00f85bf0002 0x103428b8b5505ca 0x2c1b78413080e) (w 0xd9427e894686cb 0xdcc1b78a710f36 0x1e0c2df80010f02 0x103428b8b550e56)) (q (w 0x213c0058413080e 0x16221b2c01f05ca 0x1a7c2f586651b16 0x1e041b783750642) (w 0x1cac3c185bf0002 0x101c206851716aa 0xb94427800b0826 0xdd61b28637003e))))) (q (q (q (q (w 0xdbc1ba8a710f35 0x16fc000878106e6 0x2d54172884f003e 0x104c203840d0a2e) (w 0x19a412f43758016 0xdd427e8c9684bf 0x7c2df80010f02 0x145c5aa82e5109e)) (q (w 0xdcc2098407081a 0x1e6c62c800b06de 0xdd427e869504be 0x43c083650c6e) (w 0x213c39585bf0f06 0x145c5aa801f05ca 0xdbc206840706e6 0x27e200fc00b0826))) (q (q (w 0x1a2456a425f830e 0xd9636e816685cb 0xdd61f589670e69 0x101e337860714fd) (w 0x104e6e88b310e75 0x113c5e083230d31 0x1a5608284c4884b 0x1cae07e81030f25)) (q (w 0x1e0603e80710f25 0x1e4e42380f71271 0x2bda3cbc1831489 0x22ba3e8c481090e) (w 0x1f5e15584931572 0x1d7249cc1af1031 0x16dc71549478a7a 0x291c4564967838a)))) (q (q (q (w 0x275e01f89d692fb 0x2fa501c38b07f5 0x252a51ac0c908ae 0xc544bc4a039406) (w 0xc4c0ce8978948b 0x291e45682e11062 0x2eb2528c53d09ad 0xec5d64a83893a)) (q (w 0x25f2546c49d007e 0x3384491497d948e 0x1372491c19d01d6 0x248c262803f1966) (w 0x248e43c849d0cca 0x2dda523c45909c1 0x19a45bd4a919bd2 0x8bc11483629593))) (q (q (w 0x2b262508ac8845f 0xc8e19185ef0d3d 0x83249cca451271 0x2b561b1835f049a) (w 0x1a6216dc2db1031 0xa5c31b820d045e 0x67445382db12f6 0xd7c4188363049a)) (q (w 0x248c4438027115e 0x22bc18d897d10f2 0x248c4438879004e 0x67449c42db92fa) (w 0x248c4438027115e 0xb6e16d897d10f2 0x206249cc94f0ffd 0xb6c49c4aeb948a)))))))) (q (q (q (q (q (q (q (w 0x221c01388af0636 0xb6e4be88791246 0x82249cc2e315d5 0x19404588690b8a) (w 0x272104c7ff033a 0x31c0608233006e 0x148457b87d10152 0x28c5c342338a4e)) (q (w 0x41c3c780df0372 0x275c6b3814101fe 0x1ef444982090466 0x25f443c817d0302) (w 0xc7206fc2db02f6 0x9c457819d1272 0x221c4be887901be 0xc6c62e40df9246))) (q (q (w 0x8ce1bb83268413 0xb6e32c85771301 0x130a18ec38d0d29 0x40633484a10202) (w 0xf32193c5770b45 0x168e00680850c2e 0x1572072c31b01c9 0x137a30bc50d169a)) (q (w 0xec400946958236 0x282401e47578eae 0x1d143ac80b50f36 0x38bc32f8577174e) (w 0x321201ec5b11bea 0xe4462140b581b2 0xcc447987a48eb3 0x14842748c690902)))) (q (q (q (w 0x206449e856b0a4e 0x203c0c3828517f2 0x242c34883a50602 0x1b8458a48f38cd6) (w 0x23cc4b64923830e 0x13a2479c923102e 0x1c3249cc4870902 0x10ac29a870d881e)) (q (w 0x61c479893d0ad6 0x2062479c6910602 0xb8440088f317f2 0x1c6a479c301101e) (w 0x1c6e47988171246 0xefc2b7819b09c1 0x234c33a8c4092fb 0x339427485f50d5a))) (q (q (w 0x114c27048d3902e 0x26062b585670272 0x32940bd89731031 0x4841428a4712fa) (w 0x205c38d816711a6 0x1f9433585d111e6 0x1964170880105d2 0x19643398301101e)) (q (w 0x1c6c37083a48e37 0x234e30385048e37 0x8220ffc65b03fd 0x17fc66548f3966e) (w 0x242c40382851c4e 0x1c6c27b880d0ba2 0x15ba4b9c8170cd6 0x2d9c6c8416b82d6))))) (q (q (q (q (w 0x1d563a987550e7e 0x25f619c86330d85 0x232e57e8b1f1195 0x1c6c4068a3f12d9) (w 0x1f9414289731032 0x19ac485497385d2 0x4c4095890893af 0x154c1b041318fd6)) (q (w 0x4b43cd45538d8e 0x2e7c26d4135826a 0x2002484c64b1842 0x335c1b94a098266) (w 0x29260738a4895d7 0x205257ac29b07fd 0x323a582c80d0e36 0x1d5419e4b11908a))) (q (q (w 0x170c13e8630867b 0x1d561cd8cb884fb 0x231e33288c709d1 0x195258cc0d909b9) (w 0x130c27987eb01c2 0x15dc332849d1632 0xf2258cc00f09e7 0x31258fca6b12e2)) (q (w 0x1e645494b218912 0x2cae23089ba8f33 0x33944068b3b89fa 0x2d4629887998f32) (w 0x1e945afc2890411 0x205c5a88b2116eb 0x336c2744b218f32 0x11f40624b7b88fa)))) (q (q (q (w 0x2c84215852109d2 0x2e1e21585329703 0x122a5c4cb810f32 0x2e042158b89081e) (w 0x19942bb87349703 0x1e6421585b10716 0x2c867178b211702 0x10ac274847d0a65)) (q (w 0x26ec4064b818f32 0x13f42308b810a42 0x202c5bd8b509703 0x2c845c088090002) (w 0x2d742454b518856 0x446c880a9703 0x13a429084f11012 0x2a7a5c4cb210856))) (q (q (w 0x1ac0f98b938376 0x7ea5cfc7e5050e 0x2e7c22984550aee 0x115422984810f4a) (w 0x2d444038b211712 0x1e642158b511702 0x2d46090805083f7 0x35fc21587c50eae)) (q (w 0x2e7e05181709713 0x66c5daccb51a25 0x7ec5c4852114d6 0x232426d419b8ac2) (w 0x206442289dc8ac3 0x1dc422a87a50ac2 0x157c0cd84e91272 0x2e244038b210856)))))) (q (q (q (q (q (w 0x2e242158b8103f6 0x24e45ba419b8f32 0x2cec406852103f7 0x44048799102e) (w 0x66e590819b1016 0x114c2b0455f960a 0xc04467456188aa 0x157e59d855e8f33)) (q (w 0x34ea582c99502e9 0x29ac4054b21881e 0x319259dc39b107a 0x20f41ec4b818abe) (w 0x2e044038b211016 0xddc24f858d08c2 0x39020ffc55f03fe 0x127c2af81ff0b6a))) (q (q (w 0x118459d83d883ff 0x127c5c08377100e 0x16340ff88150b66 0x157c33284bf1012) (w 0xfb20ffc809093e 0x157423084790d66 0x60450284af06ee 0x2c861e7851b0636)) (q (w 0x2cee0008d7f1015 0xd401d828b048d 0x348c175826b0442 0xd3c5ca8347002e) (w 0xdcc69087870eae 0x48432584a50946 0x19ac3e2818711b2 0xee41d886910656)))) (q (q (q (w 0x206200bc0011016 0x146c18d801712ca 0x5e000880b1afe 0xec434d8675119d) (w 0x1ba44b288191642 0x1a443358017101a 0xc6c28d80011016 0x5c1db8d7e802f)) (q (w 0x301a00bc0011016 0xa1410487a50316 0xafc0938cd51252 0xd61e183bd0f8a) (w 0x4c40a0808305d5 0x1f1401a81870242 0x281452a80eb0cd6 0xc6c28d80171676))) (q (q (w 0x164a01ac0011016 0x1a6c3198679178e 0xd44078323061e 0xde44018b3b0736) (w 0x146c18d8a05095e 0x203201ac017100e 0x5c403803519d6 0x189c1b140178a36)) (q (w 0x145418d869f0aba 0x2c745c840358302 0x205401e8a928077 0x203201ec69112e6) (w 0xac1bf42478302 0x17fc594884484d7 0x12bc13584b08657 0x232c66886390aa2))))) (q (q (q (q (w 0x4845d9426b95fa 0xdfe5d3801e868f 0x17407082d500da 0x13a42518cb90caa) (w 0x17242d586111366 0x197c1db8b290aee 0x1a444b988151526 0x13fc52b406d8d06)) (q (w 0x20242ad855d15fa 0x1a941b0857b0c46 0x200c36c89930662 0x203430184cb1022) (w 0xcac40c8683194a 0x2a4c2ff8b29101e 0x3863488973102a 0x13f436c8e3d0d69))) (q (q (w 0x2d1216ac6830aba 0x197c07082d50c46 0x2064652880d0d06 0x205454985ff0656) (w 0x20340c0869112e6 0x17fc1958819194a 0x1a444b988151526 0x15ec5798e5881c3)) (q (w 0x25cc40a8a93093a 0x119c135432b8d22 0x13940c089c90aba 0x2a4c26588111006) (w 0xcac40480e1079e 0x25cc40a806d101e 0x9ae27e803d0d22 0x25cc40a88d91525)))) (q (q (q (w 0xbe436c43b98d22 0x121435a843d0482 0x1a0c32f85f5070e 0x13a43ab8ab285f3) (w 0x197c3ee87a50f8a 0xee4251803d0d06 0x1a444b988151526 0xac0778046890b)) (q (w 0x12bc14281f503de 0x13f43f2819d142a 0xe1c17c88fd0b12 0x124432784850bea) (w 0x1e9440483cf0772 0xcac341865f0fba 0x1acc0614047807a 0x101421c861b04c6))) (q (q (w 0x1b461587a5079e 0x1a444b988150336 0xfb40408aea85f3 0x12bc1bb82f90eae) (w 0x9ac1dc8491094a 0x2a4c3e284fd0336 0x197c3ee87a51012 0x25cc40a832b0d06)) (q (w 0x206023803d0d22 0x197c3ee83cf0d65 0x1e220cdc03d0d06 0x11bc233817b045e) (w 0xa1463780c70c56 0x186c27287e504c6 0xfcc1d887570baa 0x3843e2880307da))))))) (q (q (q (q (q (q (w 0x1a0c32f87dd0f4a 0x1b40238c2b007a 0x25cc40a8a930336 0x12bc1bb8b2b0d22) (w 0x164a0cdc32b1012 0x124431c84db0736 0x98c287819a84c7 0xcac4048a9301c2)) (q (w 0x25cc40a806d101e 0x1ad20cdc03d0d22 0x10142fa861b1a36 0x197c02380810336) (w 0x300a023c06d0d06 0x2dfc5d2817b1096 0x329444686dd0662 0x11e0368047101a))) (q (q (w 0x15dc2e482690b55 0x1b630c861d076e 0x25cc40a8d7f1525 0x66e59e8b388103) (w 0x6ec400826b8266 0x374c2cc83310672 0xbe61cd83b7101e 0x13840868aa71411)) (q (w 0x384023881905f2 0x1a444b988151526 0x2145dc403d807a 0xdf401484b2808f) (w 0x1c427c40e1834e 0xf8402483ae85f3 0x172c3a2432b87b2 0x157c2b543af8aee)))) (q (q (q (w 0xf0c26f43b98ade 0x12160828aba88df 0xdc226fc1870771 0x80c624895f01b2) (w 0x13e629384e881b3 0x1b543b1826d1325 0x36439e426d8d06 0x13e206cc49d17b6)) (q (w 0x10e42b444f98a42 0x18043a04623885e 0xeec07d46278672 0x10d41cc40fb80f2) (w 0xba43fe40398072 0x16ac1f282da8d67 0x15dc2e881f903fa 0x7f6220851e83f3))) (q (q (w 0xf9624c849b1a79 0x11064f7863711a9 0x2ce21adc35b0879 0x1384329839b156a) (w 0xf1a21ec13309ba 0x90c15e451f96d6 0x16ae33381b30b06 0x6623a2c4a313a5)) (q (w 0x199c0db8013072a 0x6dc1ca85888333 0x1a2c53447638cce 0x232e29686b49097) (w 0x274e33381b3182d 0xb9630882e50031 0x1fc2108c31b0421 0x319a504c7ef0556))))) (q (q (q (q (w 0x30a559c6670366 0x253a061c0a90902 0x205c3f28ab58636 0x2fb44554abb993a) (w 0x219c6f3889095d7 0x394c2c04af38ffa 0x2c867228220963b 0x235c3fd85c310c9)) (q (w 0x2054000880a9657 0xd344d44b3b9012 0x2c763328b1c9353 0x238447d817b1575) (w 0x77c02d8b6d0526 0x17c16f82dd033a 0x10c435a48fb803e 0x23ec32f86831692))) (q (q (w 0xb7c16e85771bc6 0x23ee00f80190bf2 0x23ec2c1864716d9 0x77c02f80190bf2) (w 0x1f3c5908577003e 0x7c02f81df0016 0x2c1a581ea8c8f 0x167400f81df00be)) (q (w 0xaac44146478c8e 0x16c4d448fb90ea 0x7c323821300be 0x10d4217835a8c8f) (w 0x305221ac4390876 0xb6a1e0c1df0782 0x15dc7298b1d189e 0x188436144398b8e)))) (q (q (q (w 0xc5433b8b9b06ba 0x3fc0a480e88877 0xe141b783f90942 0x23cc3d140e9871a) (w 0x23ce3fe8bb3070b 0x26a607f81050819 0x2cd43f8802711e6 0xfe2479c2e10ff6)) (q (w 0x83255dc5210a4e 0x1fcc517869b0cf6 0xd7c13b827f1576 0x13f43d1817d0412) (w 0x1fdc15f84c11766 0x9de01387fd0636 0xe341b782a901d1 0x3ea074c83904ee))) (q (q (w 0x1efa056c8f3015a 0x3a41dd80790716 0xb843f887fb015a 0x2b600587ef166a) (w 0x6e2074c2830411 0x61c35340fb8b46 0x160421b873484ef 0x172413fc38b0d52)) (q (w 0x1a440f386650aee 0xb7c05646a785ba 0x2b608f84ab0d4e 0x1a7c126841f124d) (w 0x2c6c187836306be 0x357c6e189268d4f 0x23ce31b89748f7f 0x28be324868b1be5)))))) (q (q (q (q (q (w 0x2f52193c5c7064d 0x6cc15e4b218cca 0xb2c0a882cc966b 0x2cf636e826c82a3) (w 0x33945a2c3bd1afd 0x1444504b498ad2 0x1f143f58b4916d7 0x273c20f8c869693)) (q (w 0x96453f4b7f809a 0x149c3e64b81916e 0x195c1814b898a42 0x2e462d98df68607) (w 0x38fa5d3c5291bb9 0x197c4d94bb78b96 0x2ee60c48dac9367 0xf422bec6e10af9))) (q (q (w 0x199c0d143d18baa 0x1a5625286948347 0x17ca330c6611195 0xef426d45f38bb6) (w 0x2ea62da8ba89197 0x212a5bdc48316f5 0x2c61f484b8c92 0x4661e88118979f)) (q (w 0x3721e8c5b50ae1 0x16ec53c40dd8d46 0x1a8e1ce8a508ae3 0x2ba2420c9551081) (w 0x1994354412f825e 0x244e32c89128d53 0x2292336c0f90cd9 0x189457248a5960e)))) (q (q (q (w 0x29462e18ba092ab 0x2b5a0cac0090329 0x2c1c3534ad78302 0x190e0f386428d4f) (w 0x2b9643385b91135 0x1ff21bfc70f06fd 0xddc38f4ba18b82 0xaac50e839b06ea)) (q (w 0x1c7e00085b10926 0x12bc34f842306cd 0x44418d80f50a36 0xf3c249871f021e) (w 0x15dc33382ab1742 0x2e446fa82dd1bd6 0x2e842498a550002 0x1c421b3c0010556))) (q (q (w 0xc541bb84ad15b6 0x2e8455c83668847 0xd9e15580010926 0x12bc0c783770751) (w 0x124c4c6851b01d6 0x63e1b380010b62 0xaac0c782e3102d 0x27f467a418f86ce)) (q (w 0x63c5f6831301ee 0x63e0c383670556 0xd2a1b3ccf50ff9 0x2c4ca43a98016) (w 0x540068646895b 0x10142bb8a4f11fe 0x16fc43346478812 0x3144d888e48e3f))))) (q (q (q (q (w 0x106c3358b2b17da 0xaac249871f0a36 0x7a0c7c001031e 0x34c431f4a558026) (w 0x6bc5a5463f933e 0x267e2bb866711ca 0x17143f382dd0fc9 0x19dc21247518ea2)) (q (w 0x31f43ca44258806 0x2f0256dc37106e6 0x15142a18d8f1a1a 0x139c34d4b4b8cee) (w 0x2e2c1f54bd58cf2 0x173432e83b30c2a 0x2f8e2358dc09717 0x2f9e2e4838f0b0d))) (q (q (w 0xbc617882ef0595 0x240e2bb85c91205 0x2fa629085271bfd 0x15ba5f5c17d17ed) (w 0x9c43746718ce2 0x30841ed4bef8556 0x136c24183c887b7 0x192c20285671842)) (q (w 0x5540ab896497ef 0x11142218a7e9823 0x84c10c828e888b 0x1ff401387ee982b) (w 0x94412c8598983f 0x47c69f882e986f 0x10ac0df4c3f821a 0x24f436a856b0d12)))) (q (q (q (w 0xcc419c8bff115e 0x16bc44d4bff830e 0x1acc22a84531a6a 0x31063248689037e) (w 0x1b44621c4550f31 0x24f42b5842b1882 0x2ffc4c881bb030e 0x3106173897297ff)) (q (w 0xf6a623c5610add 0x174c11843db8c96 0x313621b8bc88ba7 0x36c1808d351135) (w 0x205c19c86b30a9e 0x30fc5ff4c4f85ce 0x226c36f8c410d66 0x313c45786df0602))) (q (q (w 0x205a5ffc2e1105e 0x31061738c3f9612 0x189a627c1211109 0x31662db8627838a) (w 0x1c1262dc8f30d85 0x1ada631c5430a8a 0x31a62dd8c67838a 0x31e624f852118c9)) (q (w 0x320e08180fd0f05 0x2e8467a82e3187d 0x310461fc8ab0002 0x30fe61f82e1105e) (w 0x2ddc202800d1981 0x2dda45dc5771176 0x2e3c0e34c41878e 0x321e1ff8974838f))))))))) (q (q (q (q (q (q (q (q (w 0x350250ac0eb1429 0x1a2436a4c89810a 0x1f403887829917 0x138c63e8a908f07) (w 0x3222646c5770946 0x2e423b8867125e 0x2fac1988177013e 0x504032828502fa)) (q (w 0xb8c3fe8107030e 0x26541828b34813f 0x15bc19886e306ba 0x52472984811772) (w 0x12841528ac90dfe 0xa1404f87bb0f06 0x19a417187fd0fc2 0x41c17381870282))) (q (q (w 0x6dc1a181a2813f 0x41c1c688df0c9e 0x2e604f813b05ea 0x25c2628d111609) (w 0x292c72f86e3182a 0x2284054856f018e 0x28cc2938521037e 0x2e443386430f76)) (q (w 0x61c04f82f50276 0xb8c5d087fd0fc2 0xb9c4558669020e 0x127c29088e2813f) (w 0x27e04f88908173 0x13121a1c39705e9 0x19a408383431092 0x264299434385ea)))) (q (q (q (w 0x13142608041093e 0xae43cb87bb072e 0x4ec17a8343060a 0x1ff42a78669020e) (w 0x15e204cc09f05c6 0x19a425086ff0292 0x15740ae80ba8573 0x11d40c182830f2e)) (q (w 0x19415c87830f76 0x153c08380990282 0x2ee171809f0ffa 0x41c0a082b91911) (w 0x57605d809f0a9e 0x1ba40df84551191 0x22bc1cd83ed0856 0x124424f8c6109aa))) (q (q (w 0x4841c688df110a 0x574086813b05ea 0x19a408387e11cc6 0x32bc173809f0a9e) (w 0x144c4a340bb8176 0x5762ae855b09ce 0x11c4234829f124d 0x204c685833702ba)) (q (w 0x228c1b183170612 0xa0c0bd809f10a2 0x6143dd82e30ffa 0x15e205dccaf0176) (w 0x2ec442849d00a2 0x153c33481070132 0x30fc6274099813e 0x1c1204fc09910ee))))) (q (q (q (q (w 0x12dc2588495092e 0xedc6ba889a8177 0x221404f84e10736 0xb8c3fe8ba1187e) (w 0x1eea0aec09910ee 0x19403e83df08ee 0x226c3f581030282 0x1f84270839b1aea)) (q (w 0x2e843fe8c3f110a 0x219c04c887705c6 0x1efa0aec8af02ba 0x6042a08b5304f6) (w 0x4840ae42b99746 0x26443b8c3f110a 0xbd6287887682bb 0x13720aec15d195d))) (q (q (w 0x30fc4428a150922 0x7c21a1c09910ee 0x3bc07a83d707fe 0x12542758adf01c2) (w 0x9cc39b875d0e42 0x9ec685830908c6 0x5842ae8be306c2 0x228c5d1850f0302)) (q (w 0x32bc3fe82af10a2 0x26443b82e31742 0x6fc3aa83d881c3 0x221420c846b06f2) (w 0x11345794469987e 0x11c61718ba1079e 0x11c452b84ff19d5 0x228c090801108d2)))) (q (q (q (w 0x30fc44286b910a2 0x21dc1718ba102ba 0x224407083310132 0x2645d1887681c3) (w 0x226a070c89101c2 0x322414189050dd6 0x25340a087bb00ca 0x384433809f0686)) (q (w 0x30fc4428891195e 0xb8c04c88770ffa 0x243c641814081c3 0x30fc44283f71912) (w 0x57604f809910ee 0x19465782850dd5 0xef4641889b0282 0x138417187fd077e))) (q (q (w 0x21dc61f8885013e 0x1d8c04843438132 0xb8c0a08d130f06 0x1374327815d07ee) (w 0x1441a181bf1a46 0x21dc61f8885013e 0x16220aec0e10132 0x3ac25983770576)) (q (w 0x193c248864502ba 0xd0c0df8d2309ba 0x30fc442809f00a2 0x27e070809910ee) (w 0x27e04f82e71155 0x1eec28784790ab9 0x5ec0c381851122 0x27e04c8877013e)))))) (q (q (q (q (q (w 0x38627483c914d5 0x19e42f68bc71955 0x57634d869f0c66 0x203c13c86110211) (w 0x1a7c0ae86751312 0x200c191830f0d36 0x9641ae4109887e 0x1da4104847b0c5e)) (q (w 0x17b44c4873904f2 0x204434d869f0cf2 0x10fc084815d9006 0x25bc40584fd09f2) (w 0x1c6c40a80171012 0xa2445f42bb901a 0x159c0bd84890f4a 0x29ec3d243438772))) (q (q (w 0x11a640383c996be 0x1652238c3bb16e5 0xb2a23ac6050382 0x19142e9447b945a) (w 0x12044b880e0892f 0xfca070c939090e 0x1612259c38f010e 0xe943394579885a)) (q (w 0x25cc34886590ba2 0x174e0c089a6874b 0x1c6c406847312e6 0x2bba1d2c3a5100e) (w 0x10b407d46ff8c76 0x2f2439a8375047e 0x147c5bb40fb85b6 0x39c17f8654847f)))) (q (q (q (w 0x1c6e231855a8e0b 0x304a39cc9011015 0x62c5a44755877a 0x201c2e286430f4a) (w 0xe9440a8a93007a 0x205454981270cbe 0x1b8c1dc4769874a 0xee61d28769030e)) (q (w 0x20323b4c1df0f35 0x3a43d243b98772 0x1e0e082814100fa 0xee440c89c51011) (w 0xae40c08ae08f2f 0x1e5c40b803d100e 0x206440488031022 0x197c50742b98772))) (q (q (w 0x1efe5b088168f2f 0x25bc4058a930a7e 0xe9440a83b90572 0xae615f89291032) (w 0x2db21dcc1ab0401 0x75c15c82a90252 0x80411c8d248253 0x1c3c3cd81a9010e)) (q (w 0x21e2e781d70252 0xe6c4058a1d1011 0x4345278901176e 0x75c2e78ded05b2) (w 0xae43e280870696 0x38c59088088253 0x4a41cd879b143a 0x4345178a4f0e1e))))) (q (q (q (q (w 0x75c2e78ded05b2 0xae43e280870696 0x1aec3cd40878e72 0x37b406b40e3826a) (w 0x6c4606807f0402 0xebc2e587c501c6 0x33e42ff89dd0f4a 0x21c40381d70572)) (q (w 0x205206bc2b9069a 0xee2071c3a5018a 0xa9c6f687a50516 0x17fc54b82e513ba) (w 0x172c323866511fe 0x2cec3e2857719f2 0xae40eb80e301ae 0x21e1d28087100e))) (q (q (w 0x19947298c1709d1 0xbb424882c481af 0x6ec4258a691382 0xafc0ce81b503e2) (w 0x2702071c5770b1a 0x9fa094c22113ca 0x2a4c6fa8b3b0cca 0x21c2e483a5102a)) (q (w 0x1a443141358aee 0x279c1f283dd09aa 0x1cd43cd83770196 0xf1c202843f07fa) (w 0x169c2d4839b03be 0x15dc3f288031022 0xafc3a88b3b0cca 0x202c4038a93010e)))) (q (q (q (w 0x2a1a0f8c3a5102a 0x26a428f8e1912ba 0x7c42d085770782 0x1d4459d866512c2) (w 0x4d43e28087057e 0x9fe15c83a5102a 0x9fc1e3812303d5 0x4d415c81f10b42)) (q (w 0x35c14289868247 0x128451c81290d12 0x2cec33287e50f36 0xae404382bf0ea2) (w 0xe9440a81350f8a 0x16bc0ef81db0376 0x35a0f5c5770246 0x1f1434489e5036a))) (q (q (w 0x2cec15c81eb0db2 0xafc40a81350ea2 0x16bc0ed83a5010e 0x187a06bc5770246) (w 0x279426381b509fa 0xe5c36c864b0cea 0x69a0f5c6650f8a 0x7cc034806719fa)) (q (w 0x4a4111828503de 0x7ac3cd80cb0942 0x76c0ef80d71352 0x1f1409185af0376) (w 0x205c3f282b91006 0x199440385771526 0x205409a87511676 0x35e1d28087057e))))))) (q (q (q (q (q (q (w 0x13a4091c5f91639 0x167c3cd8a390d12 0x1844332857703be 0x62c09741a78572) (w 0x389c3d2880d025f 0x28e414289dd0f36 0x1f1409481a71c32 0x2cec33285770fca)) (q (w 0x17fc04382bf0ea2 0x201c15c80d70c26 0x2a1c1d28815026a 0x12843b482d8834f) (w 0x2cec54381a70ca6 0xafc40a81350ea2 0x28820d3c3a5010e 0x19942c081db886e))) (q (q (w 0x309407141df872e 0x43409d84d50082 0x10d40ef859f05b2 0x194c248849f09d2) (w 0x15dc3f288110f8a 0x202c40385ff0cca 0x1d4459d8397020a 0xe9404382bf102a)) (q (w 0x18440d3800d078e 0x131409a82b901ae 0x19940d38105072e 0x205409a87511676) (w 0x21e04382bf074a 0x2ce206bc6830dd1 0x192c32986d90b4a 0xae40938c1309ba)))) (q (q (q (w 0x21e15c834d010e 0x10f2071c65f04d9 0x20644228dd30662 0x35fc325839b0f0e) (w 0x20542d988d9030e 0x4d6043880f074a 0x47c2cc81bb0335 0x203c1d288150b66)) (q (w 0x2cea0cdc087108a 0x203c25585b31826 0x69e1d28815010e 0xe6c6e983310335) (w 0x20542d98b3b034e 0xe942558087101e 0x17fc4ee87a48337 0x201c3c38a31030a))) (q (q (w 0x254374803d0d06 0x4d40cd8819069a 0xe9440a85b31676 0x47c2558087101e) (w 0x2d2c19a83d0812b 0x31fc1a1413599e2 0x200c18d8135100e 0x25bc54988171016)) (q (w 0x203c1d288151012 0x20244b78a930dc6 0x203435c83a5102a 0x2a4c40b880b1622) (w 0xe9440a880912de 0x205a09ac087012a 0x20244b78a93006a 0x66e1d28815012a))))) (q (q (q (q (w 0x145418d86a70ab9 0x66e0cd880c834f 0x62c1b180b70f49 0xf7423085690636) (w 0x66c3ec837707b2 0xe8c549881709fa 0x254404896f1016 0x203c1d288150b72)) (q (w 0xddc25340b7810e 0x16e42b4846107b2 0x5ec0efc3a5102a 0x25bc40583a3016e) (w 0x66c04a880909fa 0x77a05bc087101e 0x20244b7880b0746 0x21c407819b012a))) (q (q (w 0xc6c15d41df82f6 0x153c09a881903be 0xe9440a85b90336 0x2cf20efc087101e) (w 0x26220f5c91f0a52 0x1a7c13c8633073e 0x1de20f8c3630d36 0x9fe13c8927089e)) (q (w 0x18c4315846d178d 0x19e4349839f04fe 0x2044106427f8c66 0x20f4383880a854f) (w 0xf3c15f82a7186e 0x205c0ef8b1b061e 0x4d440c819b03d6 0x16e43e280951012)))) (q (q (q (w 0xe9440a8087101e 0x80c40542a7816e 0x2292101c39b107a 0xd8413c89550e96) (w 0x9fc34b85ed054e 0x153c401881103e2 0x205c0ef8b1b061e 0x203c2dc87c503d6)) (q (w 0x80c05b83a5102a 0x4d440c819b079e 0x2de04380951012 0x2b9c1878b1b15a9) (w 0x13f418d869b0cea 0x7ac40b82bf1022 0x202409a88190336 0x319404387c5012a))) (q (q (w 0x25440480b7100e 0x10fc18d815c816f 0x153c0aec4fd09f2 0x254632880883bf) (w 0x21c717815d100e 0x2a4c40b819b0a9e 0x205404a880912de 0xd340f6415d874a)) (q (w 0x22c44618639021a 0x2064717815d0746 0x203c40580b7026a 0x254404896f010e) (w 0xfea05bc3a5102a 0x24e42b487830972 0x175c32187a50316 0x38bc24f8645079e)))))) (q (q (q (q (q (w 0x79c24e8a93102e 0xf2209ac3a5102a 0xd0409a880703be 0x202c24884d5021a) (w 0x2dc24e8a93102e 0x21c71780951012 0xfb209ac3a5102a 0x576694838d0abe)) (q (w 0x5743cd87731b11 0x4d41cd883d008e 0x127c25080870f8a 0x202405b849d1016) (w 0x2a4c3df4087812a 0x21e043819a812b 0x2a4a05bc5510c1d 0x6c42eb413592de))) (q (q (w 0x1bda0aec5810b12 0x60416a419b866e 0x340c65885ff0bd6 0xf432f880708e6) (w 0xac1c041df850a 0x205a0f6c4eb03d7 0x20640ef81f1802e 0x77e1d28815101a)) (q (w 0xce4421893515ad 0x2004401881103be 0x1f944068df51012 0x77e1d28815010e) (w 0x2032101c5ef04f9 0x4d440a427d806a 0x9f440b4135874a 0x25209ac1df026a)))) (q (q (q (w 0x14f41d288150996 0x14e40d34095901a 0x205c401818116c2 0xe9440a84cb1526) (w 0x69a04ac095101a 0x8c41bf41df8302 0x31471783b7120a 0x202c09a83a5102a)) (q (w 0xf40f84135812a 0x4d42ae8473100e 0x25bc404880d0a1e 0xe9440a80951016) (w 0x4d60c38095848e 0xb3a0f8c49f1815 0x7142dd8d7516b6 0x329404a42478672))) (q (q (w 0x20242af81f084fb 0xe9440a880b031e 0x205c04a81fb012a 0x7c61d288151526) (w 0x2c820fdc25f0129 0x127c27d880f05fe 0x7ec274868903fe 0x3fc3cd855f010e)) (q (w 0x63c40481f1020a 0x2541d288151016 0x7c42438b7483e3 0x20545498817012a) (w 0x42427c41f1874a 0xc6c0c4856909fa 0x63c4048a93102e 0x201c0f880951016))))) (q (q (q (q (w 0x4261d28815018a 0x16c46fa808d1c91 0x23604a83a5102a 0xc6c04682bb08d1) (w 0x20242a78109079e 0x205c04a880b031e 0x2361d288151526 0x20545498b5f102d)) (q (w 0x206404687a5074a 0x42626f8094811b 0x3144b780171011 0x2054046809516f6) (w 0x122407041f1874a 0x1622070c08d012a 0x10a44ca87e50356 0x1adc2748d21038a))) (q (q (w 0x14432586450c9e 0x48446c839b08a6 0xa2431885eb1afe 0x4242b280e10f4a) (w 0x206404680950f8a 0x7c4717880f08c2 0xe9440a80871002 0x37d425980c481c3)) (q (w 0x2ed400b879b0b62 0x20241fb83a5102a 0x2540c3808d12de 0x1b7426f40e181c2) (w 0x206404a80e1102e 0x116467280e281c3 0x20643e286dd04fa 0xedc71740e3812a)))) (q (q (q (w 0x38c40b8017018a 0x257c40483a5102a 0x138404680e1021a 0x5e04680e1021a) (w 0x1f2a040c081102d 0x2004040808d8636 0x2002040c017010e 0x38600b8087011a)) (q (w 0x61c071c1210281 0x231c250879a8213 0x63c4048bb718f2 0xedc1d983bb1016) (w 0xe9440a8df5018a 0x15a2062c081012a 0x339423084771806 0xf44038081077a))) (q (q (w 0x205c1d288151526 0x16020f8c09501c2 0x190c21687e50b96 0x197c1bb87a5091a) (w 0xe6c0f883d90aee 0xf440381350ad2 0x2a4c1de8ce5018a 0x205c04083a5102a)) (q (w 0x1d1201ec09501c2 0xf449c8b8505fe 0x197c2bb81350ad2 0x205c54983bd19ca) (w 0x205404a808701c2 0x164a01ec081074a 0x203c4228e2f12fa 0x5c040839b007a)))))))) (q (q (q (q (q (q (w 0xe9440a80871002 0xf622d8d94802f 0x116c01e84170ead 0x10bc4fc848a8103) (w 0x28c03880c7017e 0x29f45378b54810f 0x148c2958b54812b 0x38621089f6818b)) (q (w 0x4d619c81c518b5 0x7c60a0808905d5 0x5a0fdc279124d 0x276c52d41ff85ba) (w 0x9fe092846e84fb 0x21da153c29d15e9 0x96a154c885187e 0x18340e4825b93b2))) (q (q (w 0x2c2a0e4c33f04a6 0x9446c342b9861a 0xaee14a88d1059a 0x95e083852704ad) (w 0xfb2162c4430ab9 0x363a030c06100aa 0x2fb443542d58642 0x221c0c7887885ff)) (q (w 0x29b402887568683 0x63c437412d825a 0x8b415b434390fa 0x103218fc31f1b1e) (w 0x2fbc43e437f805e 0xe96526887a871b 0x196416d86d30b05 0xebe0dc85c70aee)))) (q (q (q (w 0x5c1dccbed1041 0x48c0a243c1905e 0xab400a823e8247 0x127c39a8cc50716) (w 0x15dc10981230812 0x17f2091c6cd0d92 0x48c4d183af03b6 0x19643728e050782)) (q (w 0x15dc32e82e90602 0x36a091c8250b8e 0x48e18081230a9e 0x48a0edcabf129d) (w 0x2a44237412399f6 0x2b2421c423f8786 0x1e5427981451ca6 0x127411f88cb0f8e))) (q (q (w 0x8fe2bb85c705d2 0x15dc11f8a8d1455 0x2fb44b6423f8b8e 0x20bc091823f1042) (w 0x31c4713881e8247 0x1f9c14284ab1266 0x1b844128e1b05d2 0x48c27b88310602)) (q (w 0x241c0a2423f8b8e 0x15dc1c589b31716 0x1b8441285c709ee 0x8fc41083010246) (w 0x8fc600881e847f 0x1f9c09186e1104a 0x1d12091c30105d2 0x83c4d1423f855a))))) (q (q (q (q (w 0xe5c62643c18c3a 0x171c2bb8a2107fa 0xf262118a068787 0x59a091c2e10245) (w 0xe5400943fd8dc2 0x105e1078a0c881b 0x2242211c6371735 0x2d94607442f97fe)) (q (w 0x11a65b58568886b 0x121c1fc446f8266 0x12ce54b878e894f 0x27a4134805518a1) (w 0x15dc09182bf14ce 0x12e65a6892680ab 0xb9c00b87d7110d 0x22ec20b85fc89bf))) (q (q (w 0x67416d85830866 0x12ac15f83150562 0x1a4409181e7052a 0xc9c2e385770cb2) (w 0x2bdc007823e882f 0x18544d185f51c3e 0x8fe2bb820f0432 0x18745bb84051c41)) (q (w 0xc9c11f8577141a 0x12ac09182bf0b8e 0x105c457865709be 0x1ffa11fc2af03ce) (w 0x8fe11f841785d2 0x8fc219c2e7002d 0x69e5ea81a6847f 0x240c0fc81d518a1)))) (q (q (q (w 0x17341db832718e2 0x48c15f84df047e 0x21e406f8e3283f3 0x7e4490423f83f2) (w 0x137c639801689bf 0x12ca26fc4171126 0x299445744b38066 0x13a64498417002e)) (q (w 0x1e7414789a10f79 0x32440e9861508ba 0xe445088e530966 0x13a42e383271456) (w 0x130c32784a1093e 0x196c06f8123057e 0x21e426f873d06ee 0x79c11f886903f2))) (q (q (w 0x36a11fc2e7082e 0x153c2e383010f86 0x8fe0fc8879047e 0x22ba147c0db0601) (w 0x22bc27e869f0636 0x171c2c185eb0d4a 0x21e432d80df0aee 0x8fe180823f03f2)) (q (w 0xb6a193c65b17a1 0x7e60fc80df047e 0x1a7c18785ed03f5 0x17b434f41fb8502) (w 0xfc220bc511047f 0x12ce1f785ad03a6 0x36aa26fc70502f1 0xb8c00b44e9939a)))))) (q (q (q (q (w 0xc541e4897e85c7 0x12c0ca43c98a1a 0x31144e882b5032b 0xb22279c2950672) (w 0x65614a82cb032a 0x1416582a7059d 0xce40fc42a7857e 0x354c53344f98246)) (q (w 0x1b6c06d44fb9aa2 0x87a27cc4f90602 0xc4c00b421f852a 0xba43f98d9705ce) (w 0x145c3a344f989f2 0x14a40098019003a 0xc5410f45118a56 0x13e45fa828e8a2f))) (q (q (w 0x3fc13f836e851f 0x127439e832717b6 0x173417380fa864f 0xe2c07dc5770cb2) (w 0x84c15644f99c0a 0xb9c2fc8e028a3f 0x2f2416d87351882 0x19642bb85c71c0a)) (q (w 0x387a2afc123057e 0x61417c45658026 0x98411c8e0685f3 0x324404582e70192) (w 0x19642bb85c7179a 0xa3c1748123057e 0x145a11cc2f9030a 0x1d9411e42618672)))) (q (q (q (w 0x171c2bb865905ce 0x11cc2e9423d85d2 0x1a4411e823885f3 0x8f628f82e48473) (w 0xb9c47586e5075e 0x48c15f82db0732 0x15dc32c854f05d2 0x541478bcd0b8e)) (q (w 0x6cc522801685cb 0x6e228bc19d0246 0xb9428b851f85ce 0x147a172c69105d2) (w 0x1b3c27d451785d2 0x2c742548bd70d1e 0x84c2fc81b3055a 0x15dc09182bf0a2e))) (w 0x541478bcd0b8e 0x109c409080a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(2,1491011),(4,67),(5,163),(8,9408807865323961450646),(9,119860593524869),(11,1474612),(12,119860593524871),(13,50583239294995),(14,119860593524883),(15,9798992004),(19,139102516093015),(26,1024097),(28,116561655931021),(29,3837386691972967055367),(30,126457260597391),(35,950370033166598281),(38,468425493705203782),(40,14698602646),(42,628948804407832819668679704744),(43,1044949476249731207),(48,936859236566360199),(54,1144045711421718729),(55,17614218290707897049534109230584750124),(57,3837251556495415607301),(58,1144014372185038888),(61,69823015288879),(64,8486484176836352336015),(67,8265042161715115073671),(70,8523849783),(73,69827377815614),(74,633901772974204042796395135062),(76,138552760770684),(79,16912916604),(80,65894242622850079749456006),(85,8523413693230765957263),(86,1040448625401323645),(87,1040435979809603719),(89,7637857366808617689224),(90,968391031363133587),(91,144297005506052080687230254271076388880450),(92,123709756711093),(93,32039928803546089866297350),(97,8301967175058919096456),(98,9335065932723589333078),(103,16912310364),(104,3800421132488084480022),(107,1157565308813115616),(108,1121517267924459682),(109,141304157642848),(110,77682819007700592556933288),(111,139649050722388),(112,68727664648261),(113,118208238616712),(114,69827377422368),(115,117661972979867),(116,8388943889),(125,623997043955462314852542349480),(128,120960574726291),(132,123709487743112),(137,468430990323638319),(140,9335097454072623079593),(145,16711999542),(148,631423172849414610433667858594),(150,7933018796532291616915),(151,1013414382045110407),(152,127008022741124),(154,572017632728244265),(161,1098998719897100436),(162,981897982156128310),(165,1126020867820241083),(168,88859811125191751070040070),(169,50583239565331),(173,6241632277),(174,614092012668444263693063585925),(175,120960709206197),(176,6510067772),(177,17614096554156082120646062487361650708),(178,262474724200137144536540545030),(179,140754468741339),(180,120960574890165),(181,1153045213625180311),(183,69823015346217),(198,144294180267714720978730915843553859092484),(199,123703179010133),(200,572010484829118496),(201,26643054691),(202,3173222820734921252885),(203,7932820612307949322374),(204,9335070434673412186245),(205,14352044305545041469484),(207,51130847756321),(209,1062973771169046661),(210,1315075283132653572),(211,37782510959192311345938464),(220,810742502202318980),(223,1135026966690889852),(227,17614360247760827874246398087079804932),(228,572013781216280623),(230,4686017986905543950381),(231,10847144907794660253702),(232,722988416932649641539545645060),(233,1076480171736342663),(237,1135007165279707168),(238,58830852202569),(239,563003285775695938),(240,819750800968704134),(241,1035927981531660455),(242,1035923583082487942),(244,109958344278113),(245,1459208065542299669),(246,97926496680033268401766469),(248,74960116241685743033024657),(251,76473708774693921722433724),(252,139654688727166),(253,309517049750171132812314771505),(254,468430991934496847),(255,1499188),(257,562993938785738793),(258,876598),(259,9408965491310919418006),(260,8389001233),(262,38085074311363111413989420),(264,68725651447828),(265,623997043955462314300370116740),(266,1315111018065862660),(267,73752813906715526955303021),(269,572023680378134573),(270,69826370822199),(271,279256165937225769),(272,102266259734690),(275,2150158270771006118243477641109550),(279,7315234848),(280,16443433158),(281,1044903837657636884),(282,414377898989232148),(284,9187518997882983293053),(285,6510051369),(286,2843677168118141456792230156226386670002520199),(287,68725651382332),(291,7932671975375149391913),(295,69827176046639),(297,30239925592079),(299,1013427027905683637),(301,38387453335714109019439118),(303,15101190279),(304,572025875844210729),(305,968334400004350035),(309,118210252169382),(310,9445881522748867182754),(311,13221855373),(315,123709756711120),(317,3020234784),(318,572014334193680454),(319,127008023134343),(325,837766848812695697),(327,16711999584),(328,68725181620297),(335,53332421566496),(339,32038821863774984626946052),(340,138552828133500),(341,16979255381),(342,837769598330101906),(348,68725651234869),(349,17614360195764928077464281604348329988),(353,1035947774888738918),(354,436901396831920160),(360,391843407506776071),(362,69827377856565),(363,105014636109975),(365,136904701411492),(369,1384500),(370,75264155585617004145442941),(376,33539064520726),(377,12684083232),(378,1135023662652203101),(379,309521885379608565241174507566),(380,8389402697),(382,1823994136525709318),(383,963886876879142965),(384,17181909223),(385,139104664338552),(391,8389361723),(398,1098995421161267333),(399,572025875709927444),(401,8389361709),(402,1139514621721690274),(403,9187519001181988495522),(404,8389402665),(405,807168341448901064183173947460),(407,314468808947946840344620072966),(414,1416247061962520352205627439264572794152222786),(416,9371959417022582866041),(417,8486515701484524347494),(418,9408911437118798356614),(419,118210990080145),(420,1040432131183337622),(421,1148522920622260386),(424,572008284127944752),(429,4949492319301976595413297863753896),(434,140204712927451),(435,138546787041320),(436,215421516399346320571583840296),(437,1148557009039925461),(438,123151745204276),(439,887298196832829572),(440,896305396087570564),(441,950348591616016516),(442,76171329691788980122075332),(447,7637681711578803675270),(448,1459208065542299652),(449,1459212463857246212),(450,92368641433640),(454,1139537163924217958),(460,954875284611965060),(463,56631426146377),(466,1139533865389334624),(468,140200551833772),(469,12027664488512367419431),(470,69827176153135),(471,623997043955457796957317431428),(476,954863184949723189),(479,14430101639),(480,5152336226308721183393008886120616),(481,1135044010798915717),(482,1035945575865450695),(483,963883583378350214),(484,1044903839536947253),(485,1035945575462789254),(486,1035945575865442438),(488,572013783363952702),(489,1819512527802261548),(493,1130529964737282248),(498,17614035719307276279697861985073176582),(499,981901280825409620),(500,8389115945),(506,1576329145255452749),(507,1761427),(508,981897982156013608),(509,8560239617486827618436),(510,139104932864219),(511,2150098843603716459575852614696964),(513,15053020595190753755202),(515,572025879132758064),(517,51130982113313),(518,119860593467525),(520,32038674249289998237212676),(521,14905541226990418739244),(522,68723637919785),(523,68725986926652),(525,126457259958377),(529,68726724927539),(530,2576175536713438473953523349798958),(535,138555176222816),(537,2039860),(538,314468810091802611547631951904),(540,5050891985501732191076794517225604),(541,69827377479733),(542,7932955736237004357735),(544,68723033874473),(546,69827377635407),(548,9187487424849318944809),(549,38387453479846891496267846),(551,1842030525603495980),(552,69824827482185),(564,68010194889077214162329733),(567,68010194889089859217137797),(568,8560329696077853892743),(570,468430992672415785),(573,391851654649405462),(578,1098995421160743045),(587,1103508366973059272),(595,68010121075104611535298600),(596,981902380739747986),(598,17114325164),(601,574474001738184940913291231367),(602,1098995421161300116),(604,20771337592412197324946041076980236332),(606,17613609736706072651362042559250710532),(608,120960574849172),(612,1130537661654278292),(623,41543324335835495146443951928014717070),(628,20771662155538044358540889757403488302),(629,52232909922324),(631,572007736318550042),(633,4685860351023115575332),(635,140204713124072),(636,631425591549698659719879139496),(640,29139809861649),(642,2535563671855448907461402672087084),(648,1139534415615705294),(652,4161183785),(664,138553499295956),(667,53332622778385),(681,4685968444013792444464),(683,727939572995847766944275300358),(687,631425591549698659719006683304),(688,1153061706769506511),(690,42041541445340803704629476527787376808),(694,33249297426088228964261943),(696,4464607518426269147177),(698,257522661221307970811783872528),(700,1044950026273980580),(701,120960709206217),(702,1139547610023633044),(703,309517049787010576661472133124),(706,129757942939812),(709,1144051209582936117),(711,8121049129),(717,81922005327925),(721,64685206122769361533436037),(725,8560307163234766790804),(745,8389402704),(748,212945636320753039272520499204),(751,8302025738899525206166),(753,554003234286264358),(754,572014334193680422),(755,2150158270771006118244576951386156),(756,887284450118410310),(761,4575283464424686731308),(765,71939646596776408078729384),(766,138554371571884),(779,563003285440143392),(780,139654017630414),(781,131407076245678),(782,139654017433774),(785,123708816752781),(787,572014334193360937),(790,6510067729),(799,302088200514816231442559287346),(801,9150683996048519929873),(816,9335178530960543686844),(822,382851053202612229),(823,57180980633648),(824,140752589529248),(832,468412297619251205),(835,8043721778971679006760),(838,9003029041897000100023),(842,14430027923),(846,4161183776),(848,1148557008637272270),(849,436896997912944662),(852,8560280159230396629160),(855,29138601803795),(856,954873080286355540),(857,138555176222760),(862,9372085527155850346583),(864,626471413061253009550160543838),(885,4464575966839121977352),(886,1992487063386608156676),(887,1769950938648330244),(888,76170886807767536089759877),(889,1787965337157812228),(890,1121526065158439108),(891,1751958533056086060),(892,1823994134176776196),(893,3318039),(894,1842008532686258180),(895,3837386676579804274729),(896,3691372576),(897,120410550632592),(898,619043772456578838026641637531),(899,14430150839),(900,8389402686),(901,3557105681),(902,140754603000027),(904,68726725247029),(906,20937491106743614927114551351960944662),(907,139104663568468),(908,7342659925882862485639),(909,436900846203641888),(911,1135017065582633065),(912,3252517),(914,69827176136751),(915,140204511649967),(917,963869836059918422),(918,391858252457369607),(919,572016533283668015),(920,3350823),(921,1769972931565568044),(922,9298258019017209512132),(923,1783483730447679532),(925,1819512527466643500),(927,14499618272979467206722),(928,4685968447862754230310),(929,468400752277233669),(930,9335151503865624060082),(931,9335034403677772824780),(932,1153045214363558048),(933,3252549),(934,3318085),(938,127008023109815),(939,8043748802220925706402),(940,123709353992340),(942,14942340130748496445506),(943,756685010740740136),(944,14610298737421724516418),(945,1062973770632175749),(946,16913375373),(947,136349576364152),(949,15235473606),(950,76473118348258281222381701),(952,8486484173537817460935),(953,1013429776953188487),(954,3318111),(955,68725181480980),(957,9408884439714182586569),(958,9150598490336890331256),(959,163426825749722230154764369926),(960,963850594338021462),(963,1148555359369486496),(964,37480722203628425615786028),(965,623997043697225916068012851396),(966,1315075283132653589),(968,9371981927318366920809),(969,5704810549),(971,1139548159443697837),(972,1153061709118644430),(975,7859195771097120219196),(976,76472860084835697019748486),(980,99515802632276),(981,2150098844208105591415721020260358),(987,414377899861377029),(996,123709823385681),(997,69827377463351),(998,1117012568181407864),(999,1148545463831945391),(1000,9371959419221404950654),(1005,14647106643980540108804),(1006,9335178535351274446865),(1009,7932991734247227637815),(1013,1040449722295435396),(1020,47832917008403),(1026,1116993323036344440),(1033,53330475032593),(1037,17614360195764021198591594200123359236),(1038,1819512527265316896),(1045,6510256181),(1050,15053034108739421585474),(1052,959359089606967336),(1056,14647138180724011745284),(1057,69825498570814),(1059,5704687666),(1063,1116972980930379896),(1065,8117526758669507674244),(1066,53332488560657),(1067,67707262165158179432210473),(1081,4161142805),(1088,9408884439714182652111),(1094,140204712927422),(1099,463918595878346759),(1104,1013429776952729733),(1106,1783494178089844768),(1108,468430991934283783),(1112,463922444504809545),(1113,51133398310982),(1114,1035927977974374454),(1115,69827377741886),(1116,77078356169914583492591688),(1118,69825297276990),(1120,16912982191),(1122,131401304367238),(1125,127008023134415),(1126,51682885394454),(1127,1153061709118488782),(1128,34088551882774),(1129,21104030009140724628202379155176013868),(1130,562979093835259945),(1131,109962438058089),(1132,1761490),(1133,116558367064148),(1134,118211393167510),(1136,119859049816219),(1137,120960574963893),(1138,127006747828393),(1139,262472306053458114634320543810),(1140,9408979022453115945148),(1142,70126220505421030774784055),(1143,123705125666952),(1144,16846086294),(1145,69827243204646),(1146,954878033323925636),(1147,544996034964226096),(1148,118210990030983),(1149,1139547059529613432),(1150,9003074081740625051817),(1153,127008023060646),(1154,127008023060627),(1156,1130534913747640520),(1157,8053489704),(1158,9445881522748867313852),(1159,118210990096519),(1160,69827176415287),(1161,626472924070980610593578713256),(1162,3173137230899041058820),(1163,30240126828564),(1164,5132068673494926748087891515539488),(1165,756686656652083240),(1166,1116974629257904180),(1169,139104932864213),(1170,572023680042401840),(1171,262470492037476332793191841836),(1173,2056407),(1174,11342381110),(1175,14295834771),(1176,572014334193565744),(1177,1139528367697477686),(1178,69825498669118),(1179,1139531666702352538),(1181,1148557008301629628),(1182,17181712592),(1183,69827377668149),(1184,572008835561537558),(1185,10134519894),(1186,10134519862),(1188,69827377766453),(1189,117112082866324),(1190,905311496099233937),(1191,4026867744),(1192,69822679687200),(1193,11073396756),(1194,97927013157337186873950257),(1195,10805018672),(1196,73753035303594033852882964),(1197,121504424476732),(1199,14430150806),(1200,140203706179774),(1201,1013430876196044945),(1202,69827377725500),(1203,56628540153892),(1204,1099005867595538637),(1205,73753035303679256004509896),(1207,1761493),(1210,69822679760934),(1211,69827377725493),(1212,32989040255012),(1213,68723033915428),(1215,563000534983155732),(1216,1153045214430683343),(1217,572010484829143110),(1218,53332622778400),(1220,4612240021110173220910),(1221,69825297047574),(1222,68725315903508),(1223,3557163040),(1224,34088551882790),(1225,140754603188462),(1226,140200551743650),(1227,1099008067021586501),(1228,1099005867594719301),(1229,9408965508352879984802),(1230,626473226745130290490632544289),(1231,70126220888283630259216516),(1233,73753182904654541010337960),(1234,105007051849766),(1236,959380530956247174),(1237,981872689764515982),(1238,76171329664755287394189476),(1239,140204713124030),(1240,108308070047826),(1241,1139538264241840329),(1242,1139538264241840292),(1243,9335151503865019850899),(1244,68725584339004),(1245,6510313552),(1246,8818584112558756855958),(1247,81919790981188),(1249,8389607516),(1251,1013430876330262673),(1252,53332622876704),(1253,3837251556495415623687),(1255,69827377856604),(1256,69822679785510),(1257,1017926228882399405),(1258,887277852243435580),(1259,16710533160),(1262,60480119447569),(1263,53332488560672),(1264,68723033899040),(1265,68725315903541),(1267,3837314620635906121735),(1268,616563963369035775440288284806),(1269,32039854985043497655394336),(1270,30240126844950),(1271,8389607469),(1272,117111142457365),(1273,6510329873),(1274,495453140528291910),(1277,68726724927508),(1278,32989040254996),(1279,68723168157716),(1280,468427692459999300),(1281,70125556755946384825417860),(1282,68725651431484),(1283,563000536661000252),(1284,1139528367697362984),(1285,53332018855968),(1289,69825297104947),(1291,116559037759504),(1292,140203706245310),(1293,117111948648617),(1295,1153061709319880894),(1297,572013783632502857),(1298,1098995421160382485),(1299,9003056067342384013476),(1300,6510313489),(1301,1044959372659425413),(1304,140204511707319),(1305,120960574455941),(1306,7637744768020833730696),(1307,9371909852130196578344),(1309,17114710203),(1310,6510067760),(1311,69825498374192),(1312,69825498374185),(1313,69825498415159),(1314,68723168157732),(1315,131406069620886),(1316,9003029039148019703963),(1317,7674566190327676371077),(1320,8032148671855894959514784274792489),(1321,633902378470266617430572597296),(1322,981897982155833478),(1323,311992929939422362203222278210),(1324,113260906021007),(1325,69827176489054),(1326,100065222246449),(1327,127558852591782),(1328,4026794001),(1329,8043636202331884937358),(1330,68725986730025),(1331,136904701427878),(1333,14698602694),(1334,118210789040275),(1336,117112082825397),(1337,314470321470415540720478142508),(1338,38387232159454252388393015),(1339,1071984270166646959),(1340,4058752127206894788649),(1341,123709823721617),(1343,69827377872990),(1344,1098999269653364869),(1345,1121514519011033236),(1346,468414497984487432),(1348,1819512527668027438),(1349,69827377668156),(1351,1035937873579024425),(1352,70126220951332925597876375),(1354,1035944471051493460),(1355,1044962122310688903),(1356,572013782424223761),(1357,69827377815646),(1358,118211795779765),(1359,130857387475110),(1360,97926828689898649003040838),(1361,463918595878494230),(1362,4058752127208035786790),(1363,69826370789398),(1364,900819989153259574),(1365,8560329696077853819015),(1366,572023680378134576),(1367,140204510666815),(1368,97318457376933),(1369,1139534963693494445),(1370,8388943904),(1371,2007255),(1372,68725181661237),(1373,8302030245798761267240),(1374,69827377872958),(1375,138550679412790),(1376,138553900974141),(1377,138551887462461),(1378,1130537662727880868),(1379,1148555359906267298),(1380,117111143178387),(1381,14499618258134516482092),(1382,7047444454062500708488),(1383,468427692459982856),(1384,382843355748802580),(1385,140754603188414),(1387,3911146642273538162743),(1388,7181500464),(1389,7932829615108083712054),(1390,4612235514761699729478),(1391,53332421550148),(1392,69825498669088),(1393,29140078370836),(1394,9298194951023394496617),(1395,1148555359369486369),(1396,855771900198133895),(1397,1135043453592969269),(1398,17181909193),(1399,3837386691973973729321),(1400,7674777890300112208007),(1404,121501739794452),(1405,572014334193713222),(1406,53332018831392),(1407,7181500496),(1408,14430052487),(1409,16912310332),(1411,8389484636),(1412,5704704053),(1414,1117010915222388856),(1415,1044959371854258309),(1417,127008023134409),(1418,1153060607929000096),(1419,3837386676580274069545),(1420,8523382168584002486419),(1421,68725651120160),(1422,8707908162163903733966),(1423,1035948325248549064),(1424,1126026914731540658),(1425,123709823262801),(1426,8523595835),(1427,134702322122836),(1428,130857387614409),(1429,136352864993385),(1430,140754603163711),(1431,108312969494662),(1432,69825297104943),(1433,9408974522153566994622),(1435,11275468849),(1436,968378385771675814),(1438,9408979022453115945122),(1439,14429634631),(1440,140203706007675),(1441,69826370846779),(1442,15503909071),(1443,563000534983155748),(1447,69827176546359),(1448,1794263),(1449,69822142816288),(1450,981902380337037398),(1451,140203706310846),(1452,67623992074276),(1454,138553499295951),(1455,1024017),(1456,8389402718),(1457,8389607521),(1458,122408425186410819356295234),(1459,119688342092277903713206338),(1460,1153058410180960457),(1463,8388976672),(1464,127008023060630),(1467,70126220951332925597876358),(1468,1044949476249747589),(1470,563003285440069692),(1471,4686036001855420047430),(1472,69827377741871),(1473,118210990366855),(1475,1135030266232520913),(1476,9150598491986426708088),(1478,114362699792517),(1479,56628540227631),(1480,126455112474729),(1481,130857387474983),(1482,119859586490514),(1483,631406848624130084504009670694),(1484,9408961004756541432034),(1485,68727664902197),(1486,1076486768202145926),(1487,720660612842135687),(1489,6510329941),(1490,1153045213558153376),(1491,1139534415615606868),(1492,572013784102264905),(1493,66800826099900788803485832),(1494,1121513419298078868),(1495,92369111253032),(1496,1139534415078654100),(1497,110510986133649),(1500,1013423728363749521),(1501,14429634707),(1502,69825901346878),(1503,1035937876733272169),(1504,37782953658532082238308398),(1505,62266690256615718287179910),(1506,1837535725022232626),(1507,33551491928950896100589612),(1509,120960574890132),(1510,136905171460193),(1511,1153061703883423894),(1513,563003285842878496),(1514,68725852823612),(1515,1126036811544150194),(1516,123151745204264),(1518,8523849813),(1519,936859236700323973),(1520,68725986992195),(1521,436895898267099168),(1522,69823015346224),(1523,9003051563742487937157),(1524,8302030245798761529416),(1525,4161085457),(1526,8389304373),(1528,549493036112338997),(1529,140204712927452),(1531,77380513756812893495156941),(1532,69827377815607),(1533,81920126541909),(1534,8043640691637190017166),(1535,138555177050236),(1538,1747420847360221188),(1539,720658413684662405),(1540,563017029805056045),(1541,120960574963860),(1544,69827377242133),(1545,14430027959),(1548,1153060607123661005),(1549,1787970838340345860),(1550,3557179412),(1551,6198664521646495924264),(1552,16846086279),(1553,563000534513369133),(1555,8560329692229227577479),(1556,123709823778961),(1557,16040902799),(1558,391858251249369095),(1559,59380607877137),(1560,860244157368016937),(1561,1139534415078768788),(1562,572025877991907383),(1563,468430990793498671),(1564,138551150084251),(1565,140204444549345),(1566,4685941421315644186672),(1567,138546787311701),(1568,4706091024657542326584348369027206),(1569,9445881521099935441105),(1570,69822679785494),(1571,9445881507353758130336),(1572,14430150791),(1573,9999671349),(1577,572025878663061559),(1578,2109623162728739484342333489594372),(1579,7859195749650737307698),(1580,69825901027369),(1582,4026925073),(1583,936859236700815493),(1585,2576128491667288976621953020477446),(1586,120960574963913),(1587,3837386676579804192790),(1588,4464575975085928947734),(1589,15101296848),(1590,121502545084448),(1591,60480119504937),(1592,9187518998432269648040),(1593,6509994025),(1594,59380607868976),(1595,1153061709118300359),(1596,123709756711113),(1597,515036255277526834930159779856),(1598,118211594469559),(1599,121504558719036),(1600,1139534415213011125),(1602,118211795820692),(1603,21103644531929143198834536181731049476),(1605,140754602909886),(1606,8560329702126107803816),(1608,4848070369274782622717381442863238),(1609,1148554810553598177),(1610,8389484597),(1612,8744801638765309755528),(1613,73753035303668810107093128),(1615,1139534415213011092),(1617,123314344747336099095494722),(1618,140204713033953),(1619,33539064520742),(1620,4058752127206357917734),(1621,4058752127208774099017),(1624,59380607877161),(1626,116560313360519),(1627,311992929976338370547801489474),(1630,563017029469773901),(1633,1747425245675167748),(1634,77682892848727232232439986),(1635,8302025713055632785449),(1636,123155436830816),(1637,140204713124078),(1638,563003286044188752),(1639,57179973738535),(1641,10256777048639016419346),(1643,14429528199),(1644,15503909011),(1645,127008291610825),(1646,69826371084375),(1647,65894242622850078675615876),(1649,1148557008704381135),(1651,69826236973103),(1652,140204712927415),(1653,6510313545),(1654,1022438075987951764),(1656,572013783833829449),(1657,252559716987521837668862312452),(1659,262463237929061735117369688068),(1663,70126184003803232857030790),(1664,262460819745340580137078677510),(1665,495453140125556784),(1666,572017632325853246),(1668,262470492037476332790507159556),(1669,1819512527265275936),(1670,8523825199),(1671,14429905043),(1672,14161494171),(1673,118208238616711),(1674,163426221028544491710826299398),(1675,572024230133956687),(1676,423386199232208969),(1678,119687567288493311217205314),(1679,68725181481013),(1680,9408965503955303137430),(1683,3136216737647807332357),(1684,120960574890117),(1686,1071984270166999175),(1690,463904850171043881),(1691,3837386668332997222408),(1692,14905446623357811671084),(1695,463901001746030614),(1697,16912310325),(1698,495453140125351953),(1699,68723436593188),(1700,1787996129121157170),(1701,7859051647112414560389),(1702,51682885427219),(1703,7305658333200229924999),(1706,126457259827241),(1707,2150175606465544500002193808932908),(1708,8389115952),(1709,126457260343401),(1710,7342691439533838475398),(1712,572008833883758630),(1713,243207025671061508),(1718,572025878663045173),(1719,68723637919792),(1720,1842030525804879918),(1721,4685936917166730846270),(1722,4685941425713019543593),(1723,97318457409577),(1724,1319612968828518444),(1725,68726725238869),(1727,1761478),(1728,10805035056),(1729,77077064618614495277891726),(1733,90713736257586),(1734,140752589545673),(1735,69827377856572),(1739,4161241129),(1740,68725584339012),(1741,69827176308815),(1742,3837359658831538552840),(1743,8523726907),(1744,6510329929),(1747,69825901322327),(1748,68726725271643),(1750,932349587208978577),(1751,1639378441399312428),(1753,9150404785519160893462),(1755,9335169517714511872120),(1756,4161241133),(1757,8389115949),(1758,495453138984509485),(1759,60480119504941),(1761,53331481927712),(1762,6510190624),(1763,262474118076930293647676858374),(1764,8052374130474456311964522525278231),(1765,12818284576),(1766,563017031013433421),(1767,468426593351049284),(1768,1819524075560099884),(1769,572014334193483838),(1770,941309501624598596),(1771,1121506821422514309),(1775,572013781216305193),(1776,262463237818372264576912883718),(1777,851279296895164548),(1778,1117003218305491064),(1788,5192923331761572758883667984105556),(1789,9371990951566763212966),(1796,139654687866934),(1797,6510051376),(1799,6752310066280509227158),(1800,572016533216559145),(1801,136902620020790),(1803,2515291170608515828862765410648105),(1804,1130507972356915350),(1806,136904230830134),(1807,5132024102214232180264296217116804),(1809,5132024102214232180264296217116819),(1810,1148557009911980194),(1811,495449290224042025),(1812,60479649685545),(1814,557135889237352859916657819783),(1816,1013429776953188485),(1817,127007888842916),(1819,57179973722149),(1820,9335169515514951745656),(1821,6752310062980899766304),(1825,222108462850094),(1827,32989308690452),(1829,68010121088617062100770900),(1830,29140078297108),(1832,544996035299770441),(1833,119861063303365),(1834,17614035657403322253988199937570127876),(1835,117112150016197),(1839,7674732831760427630725),(1842,69825095983126),(1845,14942159966418610733060),(1846,38085258972461381534007340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2601304 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb941098a2705b5 0xba409182bf1922 0x171c2bb86590d22 0x2aaa109c28f179a) (w 0x45c0bc42e5952e 0x1b24366870506de 0xafc16d8e330dca 0x15dc005854f0246)) (q (w 0x19645b4828f179a 0xb944628d8b05ce 0xb9c00b8295062a 0x15dc34881230426) (w 0x5e61478bcd0b8e 0x32441d9838f0b45 0x2f340bc800d16ee 0x48c15f85770b8e))) (q (q (w 0x2e620bcc28f05d2 0x84e09182bf1922 0x33da0bcc23902f1 0xafc002821f05a2) (w 0x16426f4239852a 0x27a454886c90d9a 0xe2c1f186e514ce 0x25ac07d8b6905ce)) (q (w 0x15dc2e38bcd08aa 0x48c15f81790cb2 0x1a44147854f05d2 0x5e6005813081f7) (w 0x362c16d42d181f6 0x2d4427083bd081a 0x48c14a80fb0242 0xb9c1688017062a)))) (q (q (q (w 0x219c71486b281f7 0x2f3463884f70bfe 0xba409182bf0b8e 0x8f2168c0fb051e) (w 0x84c1d78391002a 0xaa427c83c30abe 0x48c15f82e709ee 0x15dc32c80fb05d2)) (q (w 0xb441478bcd0b8e 0x61459b83608427 0x7e419c89bd02f6 0xafc2bb8a910426) (w 0xba42e384590246 0x1e2a11ec28f179a 0x2c7424e86a5086e 0xa3c2a783271ca6))) (q (q (w 0xc042e385770016 0x21dc2fa83c085a3 0xba417382d107ce 0x196411e821301f6) (w 0xa3c5e685c70aee 0xce4682886a85a3 0x2f342ff821303f2 0x10e216dc123051e)) (q (w 0x3400c82db05ce 0x48c15f82d11882 0x171c2bb823d05d2 0x196417383c085a3) (w 0x17d416dc5c70aee 0x84c2a782e90dca 0xdbe180828f179a 0xb9c1b78565037d))))) (q (q (q (q (w 0x15dc2e382d10956 0x8f607d82e9047a 0xb460df89130e8d 0x116416889b30dc9) (w 0x2f34638830100aa 0xba409182bf0aee 0x173407d828f0a9e 0x156109823d05ce)) (q (w 0x10241c589130e69 0x29040fc423d8cb2 0x8f415481231412 0x1542bb85c705ce) (w 0xa3c174821301f6 0x8641568bd6847b 0x1a1470f861d093e 0x10242078123057e))) (q (q (w 0x2212168c5c70aee 0x3ec17382d11a0a 0x17fc10981f90672 0x3400a828f179a) (w 0x15dc2e3823d1882 0xafc1748055081e 0x388c15640fb8246 0x18743528219064e)) (q (w 0x84c00582db0e8a 0x196402a8409081e 0x31c41478bcd0aee 0xb9c1748123057e) (w 0x1b9407d83010b8e 0xa3c2a782130602 0x3ee36d826c80ab 0x48e053834f02e9)))) (q (q (q (w 0x2820fcce3116f1 0x286241847d0ee6 0x84e1dd8a9707dd 0x1ff211ec01319bd) (w 0x174259428f8636 0x8dc04e405380a6 0x295202ec0c70182 0x138204ec01d0032)) (q (w 0x264a063c76b1522 0x6411e42378c22 0x1f4c32b826c8033 0x14b404e423d8dc2) (w 0x9246fd42ad8a4a 0x9262c681bb1b8e 0x1b5a168c4830139 0xb6e36f86d51212))) (q (q (w 0x32942b0816b148d 0x31dc24b416b8d42 0xaca118c6410462 0xa54072896502ae) (w 0x10745e343018636 0x2b42193c62b0c62 0x25dc5ff42338466 0x195c370867286df)) (q (w 0x1fcc64987fe875f 0x66e199819a8767 0xb9c67f800d1405 0x174402a8bad008e) (w 0x246a1ddc92f0716 0x1f9c1dd80eb13fe 0x132c3f787c105c2 0xaac4c68c3e8783)))))) (q (q (q (q (q (w 0xb9c55c80168787 0x153c155842f0926 0x52e251814a87c7 0x18ba1f3c0550e19) (w 0x2fb400b4439849e 0x136c22c8992892f 0x3b46168d148967 0x308c34d89fd0c6a)) (q (w 0x137e28a82950642 0xfe227cc5150ff9 0x2cac241847d18f2 0x145e1d88d7e89f7) (w 0x109228fc41907f1 0x8746e68545067e 0x19dc66e8a7f157a 0x1d7c08081b88a4b))) (q (q (w 0x1cd401885f90a4e 0x38cc2bb83f30b02 0x2e4427d86650716 0x1fc2080c7fb0b62) (w 0x307a0dcc7ef0002 0x2f542a5455f8002 0x4060808b2a8acb 0x2a2a2ccc38b0d51)) (q (w 0x1d7a2d1c691051e 0xf043f645ad872e 0x1fbc17384968783 0x312441c42e78ffa) (w 0x196c24e84b5092f 0x14f438d45c785ce 0xc5428a897e8b9b 0xb8444b87e68c1f)))) (q (q (q (w 0x1fa42ac8d1d0de6 0x3cc02a87f50fee 0x12d4248851501da 0x183c32d841901d6) (w 0x1ff44eb81810fe2 0x25fa173c2e70b8e 0x183c48d4491862a 0x171e07587fd17f6)) (q (w 0xfe224bc4970fdd 0xfe230acb510a2e 0x1d7c0928051077e 0x124400b810301fa) (w 0x171c3f884970a1a 0x124607582e70ffa 0x1e8a24bc185180d 0xefc3af849710aa))) (q (q (w 0x2d4409083f91776 0xb9c24887fd0a1a 0xb9c30a87ef0fda 0xefe2078b1e85cf) (w 0x257c624812b0b59 0x4ae24882e71506 0x58a152c2a5002d 0xd7c1b1824d1c9a)) (q (w 0x18d445883c082c7 0x1543fa8bed0d36 0x4ac27c828f0fe2 0x1c8468e424d8ffa) (w 0x1c4407985ed034a 0x2dbc126897f168e 0xa3c3f887f70fd2 0x1ff409584f90302))))) (q (q (q (q (w 0x14e429e89ea849b 0xb743f3823f0ab2 0x5c3f887f70fd2 0x13e40c0828f049a) (w 0x2b12095c7fd0256 0xd34645423f8c82 0xb763048438849b 0x21c2173cc3d06c1)) (q (w 0x260a1e0c8a3004e 0x10e668288bd0b22 0xd8c5cd822516b1 0x392a248c311045e) (w 0x11b41f044f9890e 0x34c26a40e181c2 0x1bcc61b83e50c7e 0x29446e683d507ae))) (q (q (w 0x82c30483ad05ba 0x19c22886770b8a 0x32c2105c00900d2 0x2f042c7842508da) (w 0x2422885c50416 0x1be40698d488417 0xf54101873b0e6e 0x13446788b8109a6)) (q (w 0x82c20084990a86 0x2403480670cee 0x41e083801681a7 0x5a101c2bd002d) (w 0xabc085420b8cce 0x3f607e80168217 0x5a081c103002d 0x19a400b42bd8cc6)))) (q (q (q (w 0x6b60d6801687af 0x5a150c2a1002d 0x6bc00b42a38546 0x6ce0d98016835f) (w 0xbaa0dbc1b7002d 0x238c00b42eb855e 0x1006538801687cb 0x5a2c8ca9d002d)) (q (w 0x214c00b4325864a 0x171e59380168b5b 0x5a0b4c169002d 0x1ea400b46159902) (w 0xfee15783fa8c3f 0x32d20afc15f002d 0x239400b4647855e 0x197615789a28cb7))) (q (q (w 0x5a331ce25002d 0xabc35e4667961e 0x37615780dc8cd3 0x378a0d1c1a3002d) (w 0x2b2400b468f855e 0x1a963b180168d27 0x5a353c9d3002d 0x16ac00b41998332)) (q (w 0x1aa64cf80168b57 0x5a1adc2af06b5 0x2e400b46b39566 0x27e04f80168173) (w 0x5a04cc099002d 0xabc0f846b78e56 0x5e12b801683e3 0x21ba12bc2af0b31))))))) (q (q (q (q (q (q (w 0x2f9a157c87500aa 0x113447345998aee 0x3e469382b68d77 0x1b265f682a88d7b) (w 0x19dc6bd8d1709d1 0x1b3e6b8883489d3 0x36a4177824f044d 0x2af46c78d170c56)) (q (w 0x89e33b8dcd14fe 0x1b5a177c2e11105 0x137a06bc6d901ae 0x21f226fc2bf000a) (w 0x1fea369c2af0556 0xa8c32a46e5929e 0x11f416842a38d16 0xb4466d870c85a3))) (q (q (w 0xb5c36c46558ade 0x1dec30885cf153e 0x136c327864b09c2 0x30e40ba42d7876e) (w 0x9044ca86d91856 0x8fc2c486510406 0x6dc2cc80410eca 0x1be211fc38f0416)) (q (w 0x8521ffc3ff1396 0x33aa10ac5ef1af2 0x1c3e447870589fa 0x193c082868f0b11) (w 0x28ca347c4bf0982 0x9ec6e8472b820a 0x1ce60c0875d02c2 0x148400e80b511b9)))) (q (q (q (w 0xdfa00ec57b0a4e 0xe2c4a583ed19ae 0x2741688757093a 0x15ec29385210016) (w 0x14ac3ab401d803a 0x1bfc16440b58a46 0x7142dd88590746 0xce4446887886ff)) (q (w 0xaac61f45218662 0x1cfc3b785468af7 0x103c29a856a8a8f 0x253c3f846ff880a) (w 0x208a39ec18105d2 0x34dc411475185c2 0x15443e828305c2 0x1ec42de87f100ca))) (q (q (w 0x2143c087f110b6 0x3c02a887d0106 0xb3408688ee801f 0xba43f881c5052a) (w 0x10cc411805510fa 0x27f43a8428385c2 0xa0c35b80eb0626 0x21aa007c00f001a)) (q (w 0x221c11e85291612 0x21f43f881c513a2 0xbfc442423d80aa 0xb844118433047a) (w 0x26a40488140847b 0x19c45aa825f0902 0x8f44a18187127a 0x1f4c44383e715da))))) (q (q (q (q (w 0x10cc14a8975001e 0x21f41708823038a 0x1d42007c7f100aa 0x221c33b8601169e) (w 0x3c37086df110a 0xba4441805510fa 0x66c602400f9106 0xa0e1748882847b)) (q (w 0x389c4418aed10b5 0x221c36d800f10f6 0xa0c3f882851106 0x17fc6188a1e859b) (w 0x1fc402a887d059a 0x1b6c17788230506 0x7144e88883110e 0x15443e82ef1046))) (q (q (w 0xa0e14187f11106 0xc54007873d10f5 0x10cc4418283110a 0x9644c8400f9106) (w 0x19ec208428384aa 0x17f2166c69b1846 0x120402e42ef8d56 0x9140204411880a)) (q (w 0xbaa0dac1b50b12 0x2ec437142459336 0x25dc2af46ab8dce 0x2bea2afc7f10ffe) (w 0x2d1c158889b0c76 0x9c2fe8589033a 0x7342f946db8cca 0x18ec556833b083e)))) (q (q (q (w 0x365c4b28c6f1b3e 0x21f43008593050a 0x1b6e27e83130db6 0x221c06f80271359) (w 0x1994255855f0db6 0x363429940df89fa 0x31cc4474533880a 0x37c3fd85330f42)) (q (w 0xe6c2d8849f0d56 0x6d41228bcb080a 0x26a41b886650c9e 0x17442e48459076a) (w 0x286c1c583ed07e6 0x192c24e892f008e 0xbbc10140df8016 0x6d406f81b70346))) (q (q (w 0xed44d483711796 0x193c3298665080a 0x24bc005804707da 0x259c0ed40df8716) (w 0x156429e81a683b7 0x69e3f887f3051e 0x69c0ed8ac1129d 0x2642c4817b033a)) (q (w 0x13f429684370282 0x7fc0b48107002e 0x286c32780090cca 0xf3402f849f0032) (w 0xfcc2e4849d01be 0x2c023838b07da 0x38ec1754017925e 0x12ec0a0817b0626)))))) (q (q (q (q (q (w 0x17c03085d10ca6 0xfcc2e4849d079a 0x2c023838b07da 0x286c49780df002e) (w 0x194c70782ea8133 0x5c04c835b0bf2 0x641e6806100be 0xfb42e885c901be)) (q (w 0xe2c3328a1b07e6 0x11c24e849f0c9e 0x4a00bc92f0016 0x2845c3406188a6) (w 0x24bc24f800b002e 0x1eac31d84748133 0x222c1908ae30566 0x183c06fc7f31112))) (q (q (w 0x9162818d5683b7 0x228c3fe81651135 0x16c42e4804303b6 0x2f2c12b837301d6) (w 0x28400480991a52 0x24bc24f800b002e 0x10b422980188133 0x19942ea88fd07de)) (q (w 0x11c24f864f0716 0x76e00b892f0016 0xfbc1fd89b300c1 0x1a3c33040618c9e) (w 0x199400c82ad085a 0x140212bc49f0c96 0x1fc43d8817f82fe 0x1ee2177c027074a)))) (q (q (q (w 0xbbc3fd888f02fe 0xa1c498417f893a 0xa1e3fd88990f72 0x174412b847f02fd) (w 0x11c1c5809900c2 0x127c00580170142 0x22b2030c1db125e 0x2e1c3598287158e)) (q (w 0x9c5c3409988c2 0x180409a882282ff 0x1fc443e888703fe 0x204c3d8417f82fe) (w 0x1ba401383a50fe2 0x5fc36886d90662 0xfbc2d885c90132 0x6422a847f08a6))) (q (q (w 0x5a4083842b0776 0x5c05081db00c2 0x193c24f849d008e 0x24bc1c5800b0c96) (w 0xe340b287f0802f 0x2bfc2478b5d004e 0x1eea030c4610856 0x224204cc60f1452)) (q (w 0xed4156809901be 0x10c27e806107da 0x1dcc578809c80c3 0x31941c58c790a4e) (w 0xc74497801f00f2 0x2bc204cc665002e 0x16c5d540a188fe 0x4745cf40df87da))))) (q (q (q (q (w 0x61406f8b8709ea 0x2403080a1055a 0x309a030c07901d6 0x2e4403040a18b92) (w 0x4f40b840619602 0x17c02d80df89ea 0x46450d83ef170e 0x252c20080610baa)) (q (w 0x26458080790142 0x199418e892f003e 0x1861c5801718ca 0x22ac3868bf91159) (w 0xba4374892d1132 0x175408c8a1b170e 0x26458080790142 0x199418e892f003e))) (q (q (w 0x1841c5801718ca 0x16c06f809c8233 0x7c4a5845300be 0x10ac332831d125e) (w 0x22aa02dc01718ca 0x1fec44782ad14ca 0x78c10c8d8281bf 0x1a0c3b380631462)) (q (w 0x115422b8287115a 0x37c207847f16ba 0x16c1f785b10ba2 0x1e4050840108c2) (w 0x24bc00f809900c2 0x5c6328665063a 0x183a02dc1190716 0x223c15688ab01d6)))) (q (q (q (w 0xfcc1f685d1076a 0x1e404c806100b6 0xe2c200892f003e 0x31944a58665063a) (w 0x14a41d24017802e 0x128424f801880b7 0x17e02f87188033 0x1342030c5151155)) (q (w 0x14f430183a713ea 0x1fa40d387fc80f3 0x198a050c7f30302 0x26bc198835f0626) (w 0x9c3fd81810f82 0xd7c189890a81bf 0x9c0c080df00ea 0x307c4d787fa81bf))) (q (q (w 0x1fc41a686910556 0x1ff428a80a08233 0x15ec60f40a18a9e 0x5a659187a282cb) (w 0x41403880a500b9 0x10143e089a90316 0xa3c3cf405d8902 0x25bc3f88165004e)) (q (w 0x30472f803700ba 0xde0c584810822 0xd7434d867903f5 0x2ee427e8331051e) (w 0xdc03e8baf138e 0x10fc01387e90fee 0x62c4b787f102ca 0x2d7c0b240378152)))))))) (q (q (q (q (q (q (q (w 0xdc3d1896f0fe2 0x13ec1c58056806f 0x9c335810111ae 0x15e2d8896f0fe2) (w 0xdc55d8a7b0709 0x1764b787f102ca 0xf841ce80251a11 0x6425f837707b2)) (q (w 0xa643d184870cca 0xacc5af851d0a12 0x41c021897f056e 0x1fdc075831b1072) (w 0x2962308abb0fd2 0x130421480191815 0x15c01b8abb014a 0x1fc402e87ed02ca))) (q (q (w 0x2aec614405792de 0x2d7c3d18057006e 0xde4b787f102ca 0x1fcc01384cb0141) (w 0x25bc3f84037806e 0x110c5b04037806e 0x1a6c33c855d03be 0x151419d82f680af)) (q (w 0x296c6cf86c31b4e 0x19dc4b787f10fd2 0x1fec02a87f50c02 0x176348828f006e) (w 0x15ac052c1890709 0x1fec02e87ff0dbe 0x12041c240c1806e 0x30455d80a50ade)))) (q (q (q (w 0x1fec02e87ff0dbe 0x332c3ff405d806e 0xfe43f68a9908aa 0x30641688b370f46) (w 0xff42b585670312 0x1745ff86e10a52 0xdc3fd80550fea 0x296168856680bb)) (q (w 0x1fec095811901bd 0x1fcc4b787f1006e 0xb843fd40c180ba 0x2ef43fa40df806e) (w 0x25bc51b87ff00aa 0x37c03a805d0fe6 0xde01b87fb0182 0x2ce468081cd0541))) (q (q (w 0xcc403a8339009e 0x9f40dd82510c6e 0x17945928a5b0d8e 0x180435c87f70b66) (w 0xac4116862a80bb 0x3402060c3110502 0xc1c723404f809e 0xb8403a8bbc81bf)) (q (w 0x15ec3f8805d0ff6 0x1ae401b87ef1536 0xdc5d187ee80bb 0x1f0432f8b3c8203) (w 0x59628d89c28233 0x62c1df89c707f1 0x1e8c0c5896314f6 0x16340bfc7fd16be))))) (q (q (q (q (w 0x1fcc02e87ff0232 0x2fb43f741a78202 0xf8c3fd41cd806e 0x76e01b87ef031e) (w 0x1b7c57688b10fd9 0x1fc4249818f0ff6 0x1ffc08087f3034e 0x17601b87ef00ba)) (q (w 0x1fca0d3c33b1661 0x11cc66641df9746 0x15a45a888a083c7 0x2cac0dc87c10262) (w 0x1fec0f187f30316 0x1fb402e87f500aa 0x7fa0f1c0370fde 0x78c1c241fb97da))) (q (q (w 0x19d4303863e83c7 0x25e212bc6b50d82 0x147c39f427d844a 0x1442d78729077a) (w 0x17fc30381bb039e 0x3584086804b0cfa 0x262c0d389110d8e 0x1fcc08c87ff00ea)) (q (w 0x1fa43fb82bf0202 0xdc59581b90aee 0x1743fa80550ff6 0x36e2080c1e30ffa) (w 0x181c12b8927060a 0x69c3638a13117a 0x15a42d0896884af 0x15dc198818704d6)))) (q (q (q (w 0x49c028875507f2 0x1b1433e825684d7 0x95c1358d7e84af 0xfe459284190bea) (w 0x4643aa87ff00a2 0x1ff432f87e90fee 0x4043f3812703c6 0x1543fd8b2b0372)) (q (w 0x77c01b805d0fea 0x1fca080c0370fde 0x1fc4504818f0142 0x1fbc02a87fb0143) (w 0x77c3f741b9806e 0xe1c09641df806e 0xb941f5875f16ee 0x1f0466d82d103f2))) (q (q (w 0x4b61db85c90aee 0x5600a8a6d16ed 0x11540188579091d 0xe3c5bc83ef0d0e) (w 0x84c0e982e483c7 0x15dc00a81e30ebe 0x4b41db8b290b92 0x6e409681de802b)) (q (w 0x17602e87f50202 0x541db85c91919 0x17ac4cb8b7c802b 0x340c2ae862906b2) (w 0xf241058b2b08e6 0x143402a87ed0aee 0x17fc01b87ef0ffa 0x1ff41e481fe8203)))))) (q (q (q (q (q (w 0x1ffa096c0370fde 0x6e64e786971682 0x16041bb8b2b1401 0x82c0dc85eb03a7) (w 0x4b42fd82650792 0x4042d385a90736 0x15400a87ed0aee 0xdc3f787fd0a1a)) (q (w 0x8a42df8d028203 0xfc1cc84190f12 0x4b62f585810b06 0x4b40dcc4731ca1) (w 0x1743f4853b0a82 0x1a4401b87fb0fda 0x5408085ff0cbe 0xc92096c0550aee))) (q (q (w 0x18a42f581f701ba 0x184c1368b2b08e6 0x1f042ff812d0ffe 0x15400a87ed0aee) (w 0x4b6080865f0a9e 0x7fc2fb80dd03ed 0x35c13285fb0442 0x1f043ff826d068a)) (q (w 0x16a4696865f00aa 0x197c0e940dd8aee 0x4b42bb85a70736 0x15400a87ed0202) (w 0x29dc16487e683a7 0x6e414982210d7e 0xfe43a286850296 0x74c2f585f70bea)))) (q (q (q (w 0x16a41de81bb01ba 0x40432f812d0b4e 0x15dc02e87c10a9e 0x1543fd80150fda) (w 0x1d14149897481bb 0x4062bb85f507f2 0x2dfc1138d7b0d75 0x1fa43fb81010ffa)) (q (w 0x2cac2f584cb00ba 0xdc3f780150fda 0x24ac393410180aa 0x1f9c0f081010ffe) (w 0x182427441018376 0xfe2096cb7f044e 0x17dc2fa82210d1a 0x18a20a5c5770f82))) (q (q (w 0x4b42a3844d08ca 0x52c3fe8d7b0522 0x2cac08081ff14ee 0x132c02e87e90fee) (w 0x1fbc02a80150fda 0x16a469680dd006e 0x15dc2d383bd0736 0x19463d41018bd6)) (q (w 0x2cac1ec83dd08ee 0x1fb40f0825d04ce 0xe6c2d48d2d00aa 0x2cbc47a8d0f0b4e) (w 0x160c1bb8039007e 0xdc00a81010b02 0xfe2bb8d2d0b4e 0x82c32f8bed0ff9))))) (q (q (q (q (w 0xdc3f7803f0203 0xdc08087ee807f 0x18a42f5865c8203 0x15a430e8461041e) (w 0x27743d1818b138e 0x7343fe81191656 0x15400a87ed0aee 0xfc2ff80dd0fe6)) (q (w 0xddc6ea412d8202 0x6dc0c585870ad2 0x31c09887a30736 0x4b40ff8b2b13ba) (w 0x1fcc01f85ff0202 0x1fb42bb87c101ba 0x15a201fc055002a 0x62c0988a6b1142))) (q (q (w 0x4946a740c78f82 0xa8c252875f00e2 0x10a435286a70442 0x17ac3ff87c10916) (w 0x4063e0813081bb 0x1f42c480390191 0x17ac1388101036e 0x11cc3148d0301ba)) (q (w 0x27743d180c70fe6 0x184401b87ed0bfe 0x16742cf87ff0c26 0x15dc00a803f0b62) (w 0x3740bd8a0a81bb 0x1e8c06387f308e6 0x16c42ff859d13ba 0x1fbc00a87ed007e)))) (q (q (q (w 0x1f407140c7806e 0x1f040c281310206 0x18b419880d681bb 0x1232071c0550a9e) (w 0x4c42b483bd0d4a 0x38c3f98d7f030e 0x2cdc23b86310bd6 0x1f0406380dd0f46)) (q (w 0x1fb401f85b10aee 0x1fbc58487ff002a 0x82a063c7e7006e 0x1fbc3f380c71612) (w 0x4643f940c7806e 0x1fbc5f6882b0ffa 0x1ffc06381ff006e 0x19144ce87fc818f))) (q (q (w 0x236421d835d11e2 0x277417386bf024e 0x3763d18b3708ee 0x49c0c584690261) (w 0x1fb402e87c101ba 0x31c01f85b1002a 0x20ac3f9401583fe 0x7fc01b87ef002a)) (q (w 0x1441de8198802b 0x15dc3e084e10fd6 0x1fbc3fe8b090242 0xfe00a87e7006e) (w 0xfc348828f0f95 0x5600a87e7018e 0x1fdc2278ca319d5 0xfe01b87ef0fd2))))))) (q (q (q (q (q (q (w 0x16d401f82811a05 0xfe2a087f50c02 0x118423b8c290f45 0xcc421e8074818f) (w 0x180435c8dd301bb 0x1fd42da844701c7 0x15a44e384a68203 0x132c2a4818909ca)) (q (w 0x8a4399876f0fe6 0x277431786290f46 0x4044ee81690fee 0x16d402e803f0fe6) (w 0xfe00a87f50c02 0x4063fa86011b3d 0x49616e8ccf0bc5 0x1fd430085b508e6))) (q (q (w 0x4963008124825b 0x1fcc3fa85b5018e 0x54080803f025a 0x31e07b8234807f) (w 0x136c2b38bf70ee1 0x37404941018c96 0x1e8a049c6b90c02 0x1fd2096c0eb068e)) (q (w 0x38a049c0150126 0x1ad432584db0736 0x1d4c1d585e281c7 0x4c639986c31ba6) (w 0x339c10d83530886 0x38c2f58aad0c52 0xc1426587f71b3e 0x2d0c09840e38c02)))) (q (q (q (w 0x93c12585e28263 0xfc071805c8297 0x1ff432f80150fea 0x37409840e38126) (w 0x180435c84cb0fee 0x1fcc53d8b3681bb 0x1fb406e85410cde 0x110c6de866e81bb)) (q (w 0x12bc0f584b08263 0x2d9c19e874b0c72 0x15a20b4c6010aa2 0x11840b487f312ae) (w 0x1fdc2f8822911ee 0x180409884cb0fd2 0x5a610d80370fde 0x1e24276833b0d85))) (q (q (w 0x52c2218aad083e 0x18040b480dd024a 0x1fd402e80e30fd2 0x2e44049803f002a) (w 0x193c46c4093802a 0x375c3b6837481bb 0x38e1c785d10cb2 0x161c3ab80311931)) (q (w 0xdcc1c786f501c6 0x236425284a31602 0x1fec32c85d101ba 0x1f0401f87ed0126) (w 0x174409583b28063 0xfe3ff87c101f6 0x60c47b8aaf06c1 0xb443d18b370fe6))))) (q (q (q (q (w 0x662049c4610d0e 0x1ba2071c5f506b6 0x1d5c46780e302fe 0x24c1c7864f0762) (w 0x191401f87fb0f82 0xc43ff864b0946 0x24c62f80150fea 0x128c32587ff071e)) (q (w 0xc4322803f0ff6 0xdca01fc0150fea 0x1f04252803f1602 0x142c52b403f91b2) (w 0x33ac3f6409389fe 0x1fa43fb8093007e 0x1fbc01884cb00ba 0x15cc4cc4093806e))) (q (q (w 0x175c1cf8dcf0c52 0x1f0432f80fb1ab6 0xc43ff80150fea 0x24c231805d089a) (w 0x26ea02ec03f0fda 0x118c02e87fd0a1a 0x1fb401b87ef0126 0x4640bf403f807e)) (q (w 0xc43ff803f0fe6 0x1fbc0508015802a 0x76c3f84031806e 0xc43fd812b0fe6) (w 0x5601b80151412 0xdc3f78bdd0af5 0x129401e89aa8063 0x2d4446c81211afe)))) (q (q (q (w 0xc602a80310fe2 0x1fc201fc9e30af5 0x1c340ed83f9188e 0xc43ff86df0ce2) (w 0x1541df403180aa 0x24e02a83da80bb 0x24c46789650ffd 0x1a4418d8535080a)) (q (w 0x17402a84fd006e 0x6244ee87a28127 0x28602a87f50c02 0x2843ff816b05b5) (w 0x1fb433980930ffa 0x24e02a8d5b0ac6 0x1fbc04983e30fe1 0x5432c8031006e))) (q (q (w 0xdc10887ee8063 0xdca049c01509fa 0x344c2f58589036e 0x61c34f83770c9e) (w 0xc6c1fb8a0711b2 0x2fb4105809301d6 0x1fc400a84fd0f82 0x1fbc01887fb031e)) (q (w 0x5ec6234093806e 0x223436e833106be 0xdc3f7818f0fe2 0x35fc1cd8dd28143) (w 0xdc3f7818f0fe2 0x304c040817681c7 0x38c1988075023e 0x63c3f887f5177e)))))) (q (q (q (q (q (w 0x1fbc1fc80a10ffe 0x2d143f84081806e 0x1fbc01887fb031e 0x14ac29183f9006e) (w 0x28600a80930ffa 0x148c05081870101 0x24c3fe80150a56 0x311a040c0310ff6)) (q (w 0x329436e8a470272 0x1fd42ff8b928143 0x4343f18aa7059e 0x304c27087e700ea) (w 0x1fbc3ff818f0fe2 0x7fc03a40e3806e 0xe6c1de87f51ba6 0x2843ff8b2b01c6))) (q (q (w 0x148c1fc80810626 0x1fc404987fd0a56 0x1fbc01887fb031e 0x2342018c015006e) (w 0x308a025c9910096 0x1c1400a40758c6e 0xc63f680310fe6 0x1a942c480f712a5)) (q (w 0x14bc3af84370862 0x1445c18d0f0c9e 0xc43f7812711b2 0x54298865f1412) (w 0x13aa040c54f006e 0x1f9c56b8479025a 0x27242ae80810886 0x1fdc29881811412)))) (q (q (q (w 0xc400a84fd0fd2 0x20601b87ef0a9e 0xeca049c9bf0405 0x1fec32c85d10b46) (w 0xdc3f7857b031e 0x28604087f30062 0x2bb2071c5d1075d 0x1fcc01880e301b6)) (q (w 0x31fc00a41198102 0x214081823e824b 0x4943ff83f70ebe 0x1fc458087c105d6) (w 0x1ff408c80310142 0x2043f98563051e 0xdc3f781fb002a 0x61c32a40378ffa))) (q (q (w 0x2043f981250ffe 0x1ff401880a10fe2 0x1d7a01bc037051e 0x11f446e811b171a) (w 0x14ac29180b507f2 0x1fcc58080150f82 0xc405087f10102 0x3ac1014015806e)) (q (w 0x1b741b280a48063 0x2062918510806f 0x272a050c4871851 0x15416140a58b8a) (w 0xffc39d41198f9a 0x2b2a08dc2bf000a 0x5444688729066e 0x1e14a8007019a))))) (q (q (q (q (w 0x71c163849b1545 0x23a2066c2bf000a 0x353a092cce3174e 0x80c30f8137027e) (w 0x11ec18282930736 0x6ec290835d0596 0xa140fa81f3033a 0x2342095c2ab004e)) (q (w 0x4b615580270a42 0x4b40be812b0f5d 0x9c15585c50cbe 0xf8423689268257) (w 0x21e4016845109de 0xc5c18481250df2 0xc147218159029e 0xe340de82c706ba))) (q (q (w 0x140fa86eb03e6 0xf04013865f057e 0x43c15585c50d22 0x4ae142812b0222) (w 0x4b615580270a41 0x390c18b81bd03a1 0x49437c86690e46 0xc141c6806900ce)) (q (w 0xd841ae837f0256 0x1714142812d0ff2 0xf3c2a782bf000a 0x1a441e080270cbe) (w 0x19a4171412b8556 0xd741828125025b 0x9c32f854f0a42 0x17dc5e741258556)))) (q (q (q (w 0x4de1a086dd121a 0x344182810d1ba6 0xe341d1865f06ba 0x9c0958015024a) (w 0x17fc36e86d68297 0xcc419c856d0682 0xe341d1814b029f 0x4ac00a8027024a)) (q (w 0x338c5d38df88297 0x54632f868302ce 0xcc0b380c30e8d 0x196c35489b50072) (w 0x1ebc0a88669035e 0x153c2bb85cb0512 0xce13882ab004e 0xafc00282950efd))) (q (q (w 0xcc1c688a905c6 0xd5c3fc8359079e 0x542df817b0296 0x4b41c640398256) (w 0xe436e887907a2 0x153c0bd814b06ae 0x4ac00a85bf004e 0x1b7409640398556)) (q (w 0xce2a781250066 0x4da061c027029d 0xc14086818707a2 0xe8c061835f01a2) (w 0x16fc01c8033071a 0xf3c013812b002a 0x312c48e40338cbe 0x61404340398556))))))))) (q (q (q (q (q (q (q (q (w 0x30e49686e4810f 0xe4155891d0626 0x18c169817681a3 0x1c40518669078a) (w 0x223c3dc8ce904be 0x3440bd818102fa 0x213c01c882d100a 0xaac48e810501fe)) (q (w 0xe626588fb079e 0x1cac729825f06e5 0x128429484c10fbe 0x23ec01c8c33093e) (w 0x60444740638996 0x122c72f40d180c6 0x534263840f0812 0x1302092c2191a22))) (q (q (w 0x5d4566812b84de 0x83c3b3807d030a 0xc0c1e78125014e 0x132c08b803911f6) (w 0x29c0c280630ece 0x1c3a092c0630e1e 0x25c095412d80c6 0x3114456412b8ece)) (q (w 0x2ac414581ad1476 0x132c47d8d4b0fbe 0x2a452580bf08aa 0x24da05fc07d030a) (w 0x4c2458a4b02da 0x4e0c284c70726 0x227c426841913d5 0x6444786a3053e)))) (q (q (q (w 0x4b409580bf0026 0xc0c1e78063024a 0x434068803911f6 0x47c41684cb0ece) (w 0xe61a58ad28027 0x4e09080131105 0x111430585450895 0x2fe512869a80c7)) (q (w 0xbd2068c4d905b1 0x143c41041258a2a 0x21e415588868257 0x4de1e48878825b) (w 0x2094410818f1045 0x53e5af87ae8297 0x1d842bf88970325 0x32f45f889651372))) (q (q (w 0x3e424983150cee 0xc544fe8c3501e2 0x1ebc15587b081e3 0x546335800e81f3) (w 0x208a0b3c477185d 0x6146d6416983fe 0x5b62dc8b1682d7 0x1be418783230e75)) (q (w 0x1704000417f81de 0x21b400b885c8327 0x6be00b8874835b 0x1344284851d196d) (w 0x180c31986390d36 0x7141d185710b2e 0x7362d98000838f 0x74645687910001))))) (q (q (q (q (w 0x219a03bc0770029 0x2fc4fe41d3802e 0x76e00b881e817f 0x1e7a0efc905003d) (w 0x63c3d741e3872e 0x24ca0fac7b10f72 0xf020fdc823004e 0x1b7c1f3420f8af6)) (q (w 0x86e1c686d28423 0x3ea0c4c189138d 0x15459940fb8cae 0x8a661a857a844f) (w 0x85206bc05501ad 0x2e9404a42158bb6 0x8fe33b8724812b 0x3952031c3a700c5))) (q (q (w 0x17b44aa424b8342 0x95e0048914849f 0x15ea12ec2e90029 0xa3400a4265927e) (w 0x6a60d4801484d7 0x52137c5cb0029 0x173c00a42818baa 0x2260448014850f)) (q (w 0x52047c08f0029 0x1fc00a40838106 0xa2e16f801480ff 0x520eac1d50029) (w 0x75c00a41d983b2 0x6ae0d5801483af 0x520d8c1b10029 0x80400a428d85c6)))) (q (q (q (w 0x7860f381e0802b 0x175a0f2c1e703c9 0x79c048420183ce 0x79e0f382ea8123) (w 0xfba018c19d0061 0x108c4bd428f811e 0xa4e33285888523 0xa8626580330749)) (q (w 0x25c135807f0191 0x3261eb820280ff 0xb0e36c85a51825 0xb4e1a7861301ad) (w 0x45438e80030349 0xc1c18886fb0dee 0x72c15982b51512 0xa5416481950596))) (q (q (w 0x5040f3808e8007 0x2b8c60d8736822b 0xad605181e48397 0x221a164c28913c1) (w 0x2f0216dc8851b1e 0xb544b282dd8a12 0xa4e676829285bf 0x216216fc32105bd)) (q (w 0x2de400f42e3804e 0x15dc036845505ca 0x1b61db8b290b92 0xb9e08e8117003d) (w 0x2f3a174c6530801 0xa141b1817b0242 0xbbe70e888e85d7 0x235407980ed0471)))))) (q (q (q (q (q (w 0x25bc43d823993fa 0xbbc14a83131116 0x222461889ae85df 0xcc411342f580aa) (w 0xc0e189894e85ef 0x2fb4448868315ce 0x36a183c82506da 0xc762e88aed09ee)) (q (w 0x17fc31d89a50db1 0xcf60e28a7915de 0x28aa1a2c3970b21 0xd1e13785770362) (w 0x242036c90500d9 0x5da048c48502d6 0x374a1a5c4e1007a 0x1b4444434f967e))) (q (q (w 0x5040f3810286a7 0xd660758c1c86af 0x32da078c0f10af5 0x2744219435b883a) (w 0x9741708825038a 0x224a1b6c0551112 0x224218ec36d063a 0x19ac21982ef05ea)) (q (w 0x235440d42ef84ba 0x15ec14a81c513fe 0x222c41f866d0e5a 0x10cc24980551112) (w 0xc7442e82ef10da 0x10ca177ce1d04ba 0x97417788930892 0x170420382de85df)))) (q (q (q (w 0x10ec19a823f050a 0x20fc14581ff062a 0xbbc44783a51122 0x23441242df8996) (w 0x132c1d2889105be 0xa3216fc2ef111e 0xcdc18d835d04e6 0xe9444881ff104a)) (q (w 0xbd626582ef111e 0x3ac08383c310d9 0xa5410f8368863b 0x17040f9421f866e) (w 0x5dc1138c2a86db 0x161c72986891432 0x165444443718cca 0x36b41b885730aee))) (q (q (w 0x5c42e806b0f66 0xe942e0800110da 0x224c177888f0996 0x67c5a3437185be) (w 0x27840bd8371033a 0xc541ae833106da 0x223c26583a51122 0x93410b437185de)) (q (w 0x22242bb86e90c56 0x1ac3d98dad154a 0x67400b866510ba 0x16c400081ef10da) (w 0x96408f836d06e2 0xd740bd833104a2 0x2094145827313c2 0x20fc17a8315043e))))) (q (q (q (q (w 0x223c26583a51122 0x85e16f889305de 0xae016802b122d 0x134a016c30d1c8d) (w 0x33217ac4d5088e 0x55c3d540cd8582 0x113c3a7838313ce 0x110410b888b107e)) (q (w 0x64c0d68315129e 0xe9444885ed0b82 0xb0626582ef111e 0x47c6d68e530525) (w 0xa5c4128359049a 0x224c2f582c10666 0x253c0bd86e905be 0x1ecc20a8331062a))) (q (q (w 0x6b443686650c86 0x132c1d288910326 0x674177888f0b82 0x27ea126c4fd0342) (w 0xc544a7824d02ae 0xbbc44783a51122 0x19bc68c424d8996 0x2814388869b1312)) (q (w 0x1d0c1604293862a 0x9341488d47056e 0x64c2e081ad0526 0xc5410b883f050a) (w 0x223c26583a51122 0x8346b741ad85de 0xa442f78d47148a 0x75c1378a5e849b)))) (q (q (q (w 0x93c655839b1112 0x4436801710ba 0xbbc44783a51122 0x93431286210996) (w 0x18ec2f7844f0e9e 0x25ec1488d47104a 0x85c16f888b148a 0x223c26583a51122)) (q (w 0x66c1b4424d85de 0x27fc01481a50e3a 0x20fc1128bd9052a 0xe9444883151116) (w 0x934177888f0996 0x55c16641a5835a 0x222c14a89ff0052 0x6b41268315042e))) (q (q (w 0xe9444881a513c2 0x2f6426582ef111e 0x6b614681a5835a 0xc6c0e382271111) (w 0x2174445883f0d16 0x22440c9886d002e 0x6b42e084cb074a 0x1f544ca82ef111e)) (q (w 0x32210bc2df1126 0x2f3a113c1b7065a 0xb7c44981850dd2 0x5c42e86430f66) (w 0x694105819310da 0x6b42e084cb074a 0x89a126c2ef111e 0x934664839705d2))))))) (q (q (q (q (q (q (w 0x64c436831d042e 0x6b426583a5034a 0xd7210bc2ef111e 0xa14326831b165a) (w 0xb7c44986e9035a 0x223c26583a51122 0x33246d6422785de 0x322c2c481a31ca6)) (q (w 0xcc40e388890aee 0x324182824306ba 0x6cc55a817b044e 0x1ecc0ff8825042e) (w 0x21b400b885d0c86 0x6b414281930b82 0x20fc0d2831d0416 0x224416f88931116))) (q (q (w 0x132c44783a50dd2 0x5c43440c985de 0x6b60e28ca8834b 0x23e40238bdf003d) (w 0x2adc13641c7894a 0x85e00582370102 0x11742598561038d 0xdc05a8ca50102)) (q (w 0xc4c06340378016 0x89e05382b4838f 0x33aa11bc82b1041 0x936412881f0256) (w 0x197c2fb81ab0b05 0x1dc041801e8357 0x20e1a68d2080ef 0x21ea126c28b0499)))) (q (q (q (w 0x4411424f8192 0x285c69042919042 0xd7c1b183310512 0x60409086830626) (w 0x49416642939056 0xc544ff8b8f0052 0x20ac43b886f148a 0xa4c20d81e9052a)) (q (w 0x2c244364293849a 0xd8a149c24d0526 0x14dc0b388550d9e 0x11cc2ba81830512) (w 0x21bc4358079171e 0x140f4882b10b2 0x93c20d8295057e 0xbca03cc24d0526))) (q (q (w 0x17ac2f981f70666 0x295c22681310c52 0x1c042ae84e709fa 0x143358be3130a) (w 0x4c62398001057e 0x136a03cc0790519 0x1b5c3258c21173a 0x124411e41838daa)) (q (w 0x145418d8056849b 0xa4e0c0883700af 0x311c198817b0d39 0xd9c36e86a1111a) (w 0x52c67482a8856b 0x2c2403c854f056a 0x179a15ac28d17da 0xd742f782590c06))))) (q (q (q (q (w 0x966144816713ba 0x18cc5c7803b02fd 0xc9a01dc0f50c6e 0x3ac084417f9af6) (w 0x1dc145882113fa 0xa34189810987ee 0x2082160c079056a 0xb7e435803319d2)) (q (w 0x7f465b8d4d0afd 0x22cc02682590aea 0x25e410f8029059a 0x208414a88a913fa) (w 0x1ae416f88770516 0xe8c41b88710a9e 0x216420d886f10d6 0xb0403c828d0626))) (q (q (w 0x2041364079856a 0x94011891683fb 0x2092011c02b159e 0x966584828b1056) (w 0x48415ac0510139 0xa246a242c18a2e 0xde36e803685bf 0x2c2401b8bed06cd)) (q (w 0x1eba12cc07904b2 0x307414480eb1766 0xba614a8181131e 0xba2177c31510ed) (w 0x21b414588210242 0x422174c25900f2 0x1e4174803705de 0x20ac43d425984b2)))) (q (q (q (w 0x226a177c00105d3 0x16cc444821b0792 0xbbe12c82ef0b62 0xb441f983770f25) (w 0xa0404786c906ca 0xbbe12c82ef00f2 0x60440e82fd1839 0x208414a8b8f1152)) (q (w 0x21bc41b88710516 0xbbc12c886b10da 0xd94168893c85e7 0x2f02186c6dd05fb) (w 0xa2431786310c06 0x118416881f509ca 0x13f4199856914f6 0x45408682cd11a2))) (q (q (w 0x2e3c01480eb030e 0x208414a8a4513fe 0xc3443b83150516 0x20dc43880790cd6) (w 0xbcc12c82ef10de 0xacc089820c80f3 0xbd42a54113805a 0x1e212cc67909a6)) (q (w 0x1e6177886f0b66 0x1d2c49381ed1b31 0x2dbc2ae88a50886 0x143808afd0ab2) (w 0xc3c34880cf057e 0xec3bb40cf8a1a 0xee28d81650636 0x35ec63a84b90c61)))))) (q (q (q (q (q (w 0xddc328809283db 0x24e10585850b06 0xa7a03cc0790519 0x22d4148429f8302) (w 0x2c24554829085df 0x4a432980d08523 0x15dc32f81ab0752 0x75c1378a5f0f9e)) (q (w 0x1914206858681a3 0x85a094c4dd00a2 0x48409441d78dba 0x3452094c1790362) (w 0x220409442178096 0x4a603c857704de 0xa4210bc23d042d 0x77a148c28b0252))) (q (q (w 0xedc143828f071e 0x16620efc90303b2 0x128c4db801f0362 0x197c0d5809d0442) (w 0x7642bb82871366 0x93a0eac90303aa 0x4a609481d99056 0x7e4252805306e5)) (q (w 0x336c1db8b1309c2 0xa2c584814a80a7 0xa1c09480530a9e 0x14e00580790522) (w 0x14011847318a9 0x1dec0ea4129857e 0x27aa0eac2870aee 0x142878ba3058a)))) (q (q (q (w 0xa320fccafd057e 0x1b740fe405380a6 0xaf467181fc851f 0x6c41cc41fd8dba) (w 0x17cc2c185810832 0x340c31482790bd6 0x35c17685ff0182 0x16fc16989950442)) (q (w 0x208442c829508e6 0x34432f81d50356 0x1e4005857704de 0xa4c029887710da) (w 0x156a068c05310da 0x37144f584670a7a 0x20840d5c181053e 0x20dc438828b03ab))) (q (q (w 0x14c43680d110d6 0xcc17e885881a3 0x1e40eb886b0067 0x34436e828b1042) (w 0xc5408441d780a6 0x932068c0d100a6 0xa4166815b0816 0x21c418a821f13fe)) (q (w 0x21dc4bd883710d6 0xa2c41080d1052a 0xa3402981d710ee 0x14c415830680a7) (w 0x34415f81e681a3 0x2962068c0530cd6 0x440bb8e19044e 0xcf2041c1330106))))) (q (q (q (q (w 0x1374270864b0736 0x98c07b8af88213 0xdc11885ff04da 0x20a099c6dd194a) (w 0x4cc4178187069a 0x2c06880530b76 0xb6413481e48107 0x20a02fc05f0db2)) (q (w 0x434084408397da 0x14c2dd80831a7e 0x4ce19885188107 0x49c325865300be) (w 0x209a0ebcc1311b2 0x14c04181d71612 0x1b740998ad28107 0x75e13381e48267))) (q (q (w 0x20c0688ce90d91 0x20e584808305de 0x34636e8c470d41 0x18aa0f2c65300bd) (w 0x17fc3c28c6f1b5e 0x19c1d083de844f 0xb0c59c424d88ca 0x192c329834d04c7)) (q (w 0x20c33581e711b2 0x17244d9408380a6 0x20c17442678aee 0x14a134c0530326) (w 0x20c13486c90266 0x4ce2d883c88107 0x61469083311479 0x20943ee87a70242)))) (q (q (q (w 0x20c04f82bd0d06 0x9a602985c1050a 0x365c0bd83311a41 0x6143d6426d929e) (w 0xcc41aa8d210262 0x24a148c6830d72 0x6cc2fb879709fa 0xd840bd8d21132a)) (q (w 0x48413683050522 0x9a4005866b0402 0x1f742c7828503fe 0x1a0c15e80530b82) (w 0xdca049c083013e 0x14432784a50332 0x48428b88d91602 0x20c04f800b0126))) (q (q (w 0x6ce09081088127 0x7fc13480931112 0x24e04180530b82 0x207c23981811231) (w 0x4841698b71064a 0xaf4341800b104a 0x14c2e0828503fe 0x60409842698106)) (q (w 0x17042c782bd0d72 0x27c029809304d2 0x1d340f541318106 0x342c6e28adf09d6) (w 0x14c0c08ba303f2 0x9a4029858f0262 0x4c6041809f0126 0xcc40cd82270db1)))))))) (q (q (q (q (q (q (w 0x7ae142836104f6 0x8840cc8147003d 0x17cc35a822309ea 0x31bc315841f0bd6) (w 0x5dc0b985ff0146 0xcc419983370db2 0xc9414282bd0d06 0x18f41be84bc844f)) (q (w 0x56425884b70036 0x365c4398309062e 0x441134291850a 0x6140f582910662) (w 0x242bb86430f66 0x17042c782bd0d06 0x2dc442e82d304d2 0x27c04981310242))) (q (q (w 0x19ac00580530106 0x7bc01884ea8023 0x33c52b820d04a2 0x11cc36a86410c9a) (w 0x157418283310886 0x185c4a783610ab2 0xa1426586b916de 0x17041878b0717c2)) (q (w 0x8540f640318a1a 0x1bac30280250127 0x36ec14281ad12ce 0x60401840cf8b82) (w 0x44348866b0dd2 0x24a018c0530106 0x253c38083190616 0x33a049c2850b82)))) (q (q (q (w 0x2e5a067cd970616 0xbac10a822302fe 0xcc41aa8333066e 0x1bac0128093019e) (w 0x7fc41281c512ce 0x1a4433586e9050a 0x22242e0888b107e 0xc400880530106)) (q (w 0x33e04181fe8127 0xbda098cab500a5 0x21740b282910cea 0x1a44098812116e2) (w 0x24c445883f0022 0x14c01880cf104a 0x3441988d808023 0xc604f81fd111a))) (q (q (w 0x3a400f807d0f4d 0x1ddc0758d130282 0x1a440c38121157e 0x14c00582850062) (w 0x20c00881ff07ee 0x24e0fe80d08063 0x1374560864b04d9 0x33e2e081210212)) (q (w 0x128c5ca87271785 0x125c0cb83bd0c96 0x40c6bf88d90242 0x14c0678179001a) (w 0x44049803107ee 0x440c380830016 0x3bc07a811a8023 0xc6c6cb8777066e))))) (q (q (q (q (w 0x146c191830f050a 0x192c02f40318b82 0x125a02fc4dd09c2 0x64c0b440938242) (w 0x33e008808300a6 0x172433389431765 0xe02077c1930aee 0x2b7c3a684730d02)) (q (w 0x37140fc8d0b0aba 0x21ec43f850f0302 0x4414285c10326 0x1eda07ac053019e) (w 0xcc452941318e86 0x1b741b18361060a 0x1b741988ad282cb 0x25442d417f8552))) (q (q (w 0xaf40b2817f0522 0x20ec04182a90dba 0x1704067818710fe 0x440c980f5050a) (w 0x3ac077409580a6 0x216c3bb887d03ea 0xc418d803b16be 0x20ec041866b012a)) (q (w 0x3d42e080cf10fe 0x4602981930022 0x14c008823b10d9 0x2084018c1ff0626) (w 0x794270403b8022 0xa3a041c12711b2 0x17a04acca5148e 0x21dc20a833104c6)))) (q (q (q (w 0x192c3228653012a 0x2c0ff812711b2 0x4402988210076 0x60418180528077) (w 0x11cc5b8885880bf 0xc1419889191a42 0x614090894f06c2 0x170434187dd0f5e)) (q (w 0x6040088053050a 0x21b402f85c710ee 0x21b402983290022 0x184c0f0405f8022) (w 0x240c2e485770426 0x79a067c3871652 0x14c15f80ef8cd6 0x6b443740f58076))) (q (q (w 0x22340fe85ff0662 0x17040058877194a 0x17c029803b0022 0x24c0a7405f81ea) (w 0x42443781790206 0x17c07a85c10242 0xee02980110076 0x20dc438803103a9)) (q (w 0x4401d886d10d6 0x208202fcce90063 0xec435805f0066 0x21dc00880310dba) (w 0x1640eb40338022 0x5dc3c38e1900b3 0x1abc379405f823e 0x21041c189e71ac6)))))) (q (q (w 0x11943b08cb70e96 0x17fc637862b083e 0x170435c84e51432 0x4266b186ec81eb) (w 0x18f446685090e29 0x53e18a8c1d12fe 0x281434d876f04b1 0x53c07681570dde)) (w 0x10640dd80a50212 0x3d4470809d05b2 0xcc418a89e10d72 0xf5882a)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,2150190459630211200735512759746600),(2,1491011),(3,262474117966281354402810994707),(4,67),(5,163),(7,14362280022),(8,140201960611925),(9,9335169477027480666185),(10,8560081975006121230376),(11,1745097),(12,117112150016204),(13,50583239294995),(14,123709488275657),(15,9798992004),(17,3837359656631307509765),(19,139102516093015),(21,37936842579973),(22,68723436593172),(24,140202766663801),(25,140201960636537),(26,1024097),(27,1148557008301646025),(28,9445881522744773148834),(29,140202162684025),(30,126457260597391),(31,5839167541),(35,950370033166598281),(37,34088551882759),(38,468425493705203782),(39,262464748901864310168371920935),(40,14698602646),(41,140201960611880),(42,2040039),(43,68725986836512),(44,126455045546025),(45,9335047914476721348704),(46,136903896260808),(47,9408875409972053409833),(48,1135043453593067613),(49,572025879065714767),(54,139653480636617),(55,17614218290707897049534109230584750124),(57,3837251556495415607301),(58,563017579560869933),(59,9799016488),(60,1148544363044741160),(61,69823015288879),(63,7674624745369370665000),(64,139103322218702),(65,77078245408415589210710057),(67,1008916279506116743),(68,9731907624),(70,8523849783),(71,13490004008),(72,40545774544682897719944584506085785641),(73,118207433285765),(74,77078356151935925486895254),(76,15101239497),(78,14631420108),(79,16912449588),(80,123709823754385),(82,4464440855001540378631),(85,8523413693230765957263),(86,1040448625401323645),(87,1040435979809603719),(89,7637857366808617689224),(90,76472860120872193237770402),(91,144297005506052080687230254271076388880450),(92,123709756710964),(93,32039928803546089866297350),(95,604179122219355581139994992693),(96,495453137172578349),(97,1116958682312523808),(98,9335065932723589333078),(99,50583239622709),(100,15033172055),(102,2150190459931999938285000047517700),(103,77077544364581297017241641),(104,9408979014756534509728),(105,314474553374853466127446908937),(107,1148548762367164606),(108,1121517267924459682),(109,141304157642848),(110,1859799),(111,3959857172),(112,4612235514761699729416),(113,139104932864201),(114,69827377422368),(115,117661972979867),(116,8388943889),(119,100063678734377),(120,38387305874368003976912949),(122,859433052690755885662364654053802306275413876518912603455412033101828),(124,1139528367697166352),(125,1148557009912299682),(126,10000425012),(128,633901168695811223512527069384),(129,10000310324),(131,14295408692),(133,954845044417790005),(137,171523084265780065543467763242172378611732),(138,74960817226967743250726965),(140,981897982155620454),(141,144297005019182631150448742424893144055812),(145,1148514122985586833),(146,138552692973661),(148,17282032991165911365085035597295403014),(149,954863183070994486),(150,1144053407936053374),(151,1013414382045110407),(152,31435465893736024822325253),(153,563007684292026421),(154,572017632728244265),(155,76775349789611552450289717),(161,1098998719897100436),(162,981897982156128310),(165,7896161326732369723446),(168,16711860310),(169,50583239565331),(173,6241632277),(174,614092012668444263693063585925),(175,120960709206068),(176,6510067772),(177,2150158270771006118242927549612052),(179,59380607819793),(180,117653515976756),(181,113812205387921),(182,36573806401422976568713257),(183,69823015346217),(188,15503908996),(193,9445881510102537142462),(196,123709823770769),(198,144294180267714720978730915843553859092484),(199,123703179010133),(200,572010484829118496),(201,66526292647977),(202,3173222820734921252885),(203,7932820612307949322374),(204,9335070434673411792948),(205,1751958533391704108),(207,51130847756321),(209,1062973771168653364),(210,139652271947848),(211,8523595823),(212,95118829854760),(213,477434892654231607),(215,136352931709012),(216,11074052136),(217,9408807808693273288745),(218,73752813807614341028053125),(219,11074052148),(220,544996035299909705),(223,1135026966690889852),(227,6174711861),(228,572013781216280623),(229,17613812585564234610471804100627562500),(230,66527366406229),(231,10847144907794660253702),(232,76775940166527386445865045),(233,138552760303688),(236,123159664304181),(237,117110202761270),(238,58830852202569),(239,127008023060520),(240,819750800901324841),(241,7859051647111944708156),(243,136351656091689),(244,109958344278113),(245,631424982474539823540738531360),(248,74960116151608252793233461),(250,9150598488138068394000),(251,76473708774693921722433724),(252,3911146642274007834656),(253,1139528365683712054),(255,1499188),(256,1117020816129196073),(257,9002857882567748780084),(258,876598),(259,9408965491310919418006),(260,8389001233),(261,2007092),(262,38085074311363111413989420),(263,68177841971287),(264,140204444491995),(267,144290690922523899707955889707974855376900),(269,1139537163924963430),(270,69826370822199),(271,3210030739389908688943),(272,102266259734690),(276,572004987136761911),(279,7315234848),(280,9445881518349881106632),(281,8559852246887924408340),(282,414377898989232148),(283,954863183070674997),(284,309517049565568571441141923881),(286,32038858757263131979063300),(287,69827377463343),(290,262472608211071987804788867116),(291,7932671975375149391913),(292,42207694957195732521859120074718502918),(293,2150150837085366486082543937691666),(294,468417796855111687),(295,15034138720),(297,30239925592079),(299,387322213545590788),(301,38387453335714109019439118),(302,2039848),(303,15101190279),(304,572025875844210729),(306,69824827531317),(307,139103724740809),(309,97318390079528),(311,15638257704),(315,123709756711120),(317,3020234784),(318,270246217769164845),(319,127008023134343),(320,15638011944),(321,61026586763311),(323,128108608430120),(325,1499176),(326,426024),(335,6510305367),(336,9334597489634342150199),(337,9408938480159858057268),(338,12013690932),(339,32038821863774984626946052),(340,138552828133500),(341,16979255381),(342,139103053717710),(343,116556286443604),(346,118211326083222),(348,68725651234869),(349,17614360195764928077464281604348329988),(352,14430077129),(356,68723033767953),(360,123709689569481),(361,140203236524207),(362,69827377856565),(363,1148544913002586313),(365,9372081014205542219836),(366,37782953672042881120419886),(367,60480119644177),(369,9334953287748799856712),(370,8560329705973928763527),(371,1237124),(376,33539064520726),(380,8389402697),(383,963886876879142965),(384,69827377422389),(391,8389361723),(399,572025875709927444),(402,1139514621251829812),(405,807168341448901064183173947460),(407,314468808947946840344620072966),(416,9371959417022582866041),(417,8486515701484524347494),(418,118211795263540),(419,127007888285736),(420,1040432131183337622),(421,8486470657790193172630),(423,7932775561465181298750),(424,572008284127944752),(425,9371954913971972915296),(427,74960116151608251987828777),(428,9999654962),(429,2555846082366163945044986089291842),(434,140204712927451),(437,1148557009039925461),(439,9298280533160410972213),(441,950348591616016516),(449,1459212463857246212),(454,1139537163924217958),(466,1139533865389334624),(470,69827176153135),(476,954863184949723189),(479,126458535796936),(483,963883583378350214),(485,1035945575462789254),(488,572013783363952702),(489,1819512527802261548),(498,120960574963764),(500,8389115945),(506,1576329145255452749),(507,1761427),(510,139104932864219),(513,15053020595190753755202),(515,572025879132758064),(517,51130982113313),(520,68009715026025071334457476),(521,14905541226990418739244),(522,68723637919785),(523,68725986926652),(525,126457259958377),(530,2576175536713438473953523349798958),(535,138555176222816),(537,2039860),(538,314468810091802611547631951904),(540,38387195238944507204976679),(541,69827377479733),(544,68723033874473),(552,69824827482185),(567,68010194889089859217137797),(568,8560329696077853892743),(587,82473305383045),(596,981902380739747986),(598,17114325164),(602,1098995421161300116),(612,1130537661654278292),(623,4612122915423690072104),(633,4685860351023115575332),(636,8302016734450324480084),(642,2535563671855448907461402672087084),(651,14430101705),(658,314474552969110681943133405239),(667,53332622778385),(681,4685968444013792444464),(683,727939572995847766944275300358),(688,1153061706769506511),(690,105785658358789363949223996),(694,33249297426088228964261943),(698,257522661221307970811783872528),(701,8322211925),(702,1139547610023633044),(709,1144051209582936117),(711,8121049129),(717,81922005327925),(725,8560307161585163599924),(726,8117526748222268145716),(742,436896997912944672),(745,8389402704),(748,212945636320753039272520499204),(751,8302025738899525206166),(756,887284450118410310),(766,138554371571884),(778,1139534415213010996),(780,139654017630414),(781,131407076245678),(783,81922609545268),(785,123708816752781),(787,572014334193360937),(799,302088200514816231442559287346),(801,9150683996048519929873),(803,116558232870965),(819,1044959371853865012),(820,9372085527150213128245),(823,57180980633648),(824,140752589529248),(841,117111142899764),(842,14430027923),(856,954873080286355540),(859,963852242866847796),(862,46733271146501),(885,4464575966839121977352),(887,1769950938648330244),(888,76170886807767536089759877),(889,1787965337157812228),(894,1842008532686258180),(895,9445867996554674692256),(897,120410550632592),(899,14430150839),(900,8389402686),(901,3557105681),(907,139104663568468),(909,436900846203641888),(911,1135017065582633065),(912,3252517),(915,140204511649967),(917,14765695109),(919,572016533283668015),(920,3350823),(922,9298258019017209512132),(923,1783483730447679532),(924,2576128492271862535370161540005929),(925,1819512527466643500),(928,4685968447862754230310),(929,468400752277233669),(932,1153045214363558048),(933,3252549),(938,127008023109815),(940,123709353992340),(942,14942340130748496445506),(944,14610298737421724516418),(946,16913375373),(947,136349576364152),(952,8486484173537817460935),(954,3318111),(958,9150598490336890331256),(964,37480722203628425615786028),(966,1315075283132653589),(968,9371981927318366920809),(969,5704810549),(971,1139548159443697837),(972,1153061709118644430),(996,123709823385681),(998,1117012568181407864),(1000,9371959419221404950654),(1005,14647106643980540108804),(1020,47832917008403),(1033,53330475032593),(1037,17614360195764021198591594200123359236),(1045,6510256181),(1057,69825498570814),(1059,5704687666),(1063,1116972980930379896),(1066,53332488560657),(1067,67707262165158179432210473),(1081,4161142805),(1108,468430991934283783),(1114,1035927977974374454),(1115,69827377741886),(1116,77078356169914583492591688),(1120,16912982191),(1125,127008023134415),(1128,34088551882774),(1129,21104030009140724628202379155176013868),(1130,562979093835259945),(1132,1761490),(1133,116558367064148),(1134,118211393167510),(1136,119859049816219),(1139,262472306053458114634320543810),(1142,70126220505421030774784055),(1145,69827243204646),(1149,1139547059529613432),(1159,118210990096519),(1160,69827176415287),(1169,139104932864213),(1170,572023680042401840),(1171,262470492037476332793191841836),(1173,2056407),(1177,1139528367697477686),(1178,69825498669118),(1181,1148557008301629628),(1182,17181712592),(1183,69827377668149),(1184,572008835561537558),(1185,10134519894),(1186,10134519862),(1188,69827377766453),(1190,905311496099233937),(1191,4026867744),(1192,69822679687200),(1196,73753035303594033852882964),(1197,121504424476732),(1199,14430150806),(1200,140203706179774),(1202,69827377725500),(1203,56628540153892),(1207,1761493),(1210,69822679760934),(1212,32989040255012),(1215,563000534983155732),(1216,1153045214430683343),(1218,53332622778400),(1220,4612240021110173220910),(1224,34088551882790),(1240,108308070047826),(1252,53332622876704),(1256,69822679785510),(1258,887277852243435580),(1263,53332488560672),(1264,68723033899040),(1267,3837314620635906121735),(1269,32039854985043497655394336),(1270,30240126844950),(1271,8389607469),(1272,117111142457365),(1273,6510329873),(1277,68726724927508),(1278,32989040254996),(1279,68723168157716),(1280,468427692459999300),(1282,68725651431484),(1292,140203706245310),(1297,572013783632502857),(1306,7637744768020833730696),(1309,17114710203),(1311,69825498374192),(1312,69825498374185),(1313,69825498415159),(1314,68723168157732),(1316,9003029039148019703963),(1317,7674566190327676371077),(1324,113260906021007),(1326,100065222246449),(1328,4026794001),(1329,8043636202331884937358),(1333,14698602694),(1337,314470321470415540720478142508),(1338,38387232159454252388393015),(1341,123709823721617),(1344,1098999269653364869),(1346,468414497984487432),(1351,1035937873579024425),(1354,1035944471051493460),(1360,97926828689898649003040838),(1364,900819989153259574),(1374,69827377872958),(1375,138550679412790),(1376,138553900974141),(1377,138551887462461),(1383,468427692459982856),(1388,7181500464),(1389,7932829615108083712054),(1390,4612235514761699729478),(1392,69825498669088),(1393,29140078370836),(1394,9298194951023394496617),(1396,855771900198133895),(1397,1135043453592969269),(1399,3837386691973973729321),(1406,53332018831392),(1408,14430052487),(1409,16912310332),(1412,5704704053),(1414,1117010915222388856),(1418,1153060607929000096),(1420,8523382168584002486419),(1421,68725651120160),(1424,1126026914731540658),(1426,8523595835),(1428,130857387614409),(1436,968378385771675814),(1442,15503909071),(1447,69827176546359),(1449,69822142816288),(1450,981902380337037398),(1451,140203706310846),(1455,1024017),(1457,8389607521),(1458,122408425186410819356295234),(1459,119688342092277903713206338),(1463,8388976672),(1471,4686036001855420047430),(1476,9150598491986426708088),(1479,56628540227631),(1482,119859586490514),(1492,572013784102264905),(1493,66800826099900788803485832),(1496,1139534415078654100),(1497,110510986133649),(1500,1013423728363749521),(1504,37782953658532082238308398),(1505,62266690256615718287179910),(1506,1837535725022232626),(1513,563003285842878496),(1514,68725852823612),(1521,436895898267099168),(1522,69823015346224),(1524,8302030245798761529416),(1525,4161085457),(1526,8389304373),(1529,140204712927452),(1532,69827377815607),(1534,8043640691637190017166),(1535,138555177050236),(1540,563017029805056045),(1541,120960574963860),(1544,69827377242133),(1545,14430027959),(1550,3557179412),(1553,563000534513369133),(1557,16040902799),(1561,1139534415078768788),(1563,468430990793498671),(1565,140204444549345),(1569,9445881521099935441105),(1570,69822679785494),(1573,9999671349),(1577,572025878663061559),(1579,7859195749650737307698),(1580,69825901027369),(1582,4026925073),(1585,2576128491667288976621953020477446),(1587,3837386676579804192790),(1588,4464575975085928947734),(1589,15101296848),(1590,121502545084448),(1591,60480119504937),(1593,6509994025),(1594,59380607868976),(1598,118211594469559),(1599,121504558719036),(1602,118211795820692),(1603,21103644531929143198834536181731049476),(1610,8389484597),(1613,73753035303668810107093128),(1615,1139534415213011092),(1619,33539064520742),(1624,59380607877161),(1627,311992929976338370547801489474),(1633,1747425245675167748),(1634,77682892848727232232439986),(1635,8302025713055632785449),(1637,140204713124078),(1639,57179973738535),(1641,10256777048639016419346),(1644,15503909011),(1649,1148557008704381135),(1653,6510313545),(1657,252559716987521837668862312452),(1669,1819512527265275936),(1670,8523825199),(1671,14429905043),(1672,14161494171),(1673,118208238616711),(1674,163426221028544491710826299398),(1678,119687567288493311217205314),(1679,68725181481013),(1680,9408965503955303137430),(1690,463904850171043881),(1691,3837386668332997222408),(1692,14905446623357811671084),(1697,16912310325),(1702,51682885427219),(1706,126457259827241),(1708,8389115952),(1710,7342691439533838475398),(1712,572008833883758630),(1713,243207025671061508),(1718,572025878663045173),(1719,68723637919792),(1720,1842030525804879918),(1721,4685936917166730846270),(1722,4685941425713019543593),(1723,97318457409577),(1727,1761478),(1735,69827377856572),(1739,4161241129),(1741,69827176308815),(1742,3837359658831538552840),(1744,6510329929),(1747,69825901322327),(1750,932349587208978577),(1753,9150404785519160893462),(1755,9335169517714511872120),(1757,8389115949),(1759,60480119504941),(1761,53331481927712),(1763,262474118076930293647676858374),(1764,8052374130474456311964522525278231),(1765,12818284576),(1768,1819524075560099884),(1775,572013781216305193),(1776,262463237818372264576912883718),(1778,1117003218305491064),(1796,139654687866934),(1797,6510051376),(1800,572016533216559145),(1801,136902620020790),(1803,2515291170608515828862765410648105),(1806,136904230830134),(1811,495449290224042025),(1814,557135889237352859916657819783),(1819,57179973722149),(1820,9335169515514951745656),(1825,222108462850094),(1833,119861063303365),(1835,117112150016197),(1842,69825095983126),(1845,14942159966418610733060),(1846,38085258972461381534007340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2601304 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x170407a81a100e5 0xfcc6ae83f080e7 0x12242e48bb30116 0x2ee4051807310b2) (w 0x47c02f817302ee 0x5ec1988b5f0f5e 0x21c400589e1082a 0xc4019854f106e)) (q (w 0x2084029803b10d6 0x19bc03740738022 0x1dd46a683f517aa 0x87c19983d30496) (w 0x170418a8415148a 0x1ae4039829511aa 0xcc2a7883710e2 0x4401d886b0062))) (q (q (w 0x7fc029828500a6 0x1a7c1ad84d280e7 0x18d433c8cb118ea 0xa1418c89ef0bde) (w 0x14c074803281eb 0x53e1638dc88213 0x21620b2c66f0ac9 0x13f45e08a7b073a)) (q (w 0x18d424c8a050d32 0xc6c0b284d309ae 0xf4c39b8775029e 0xa142a785c110e2) (w 0x20dc01d886b0066 0x1ebc01886b900a6 0x208419b83330212 0x1d82084c01100e6)))) (q (q (q (w 0x31d434f814f083a 0x17bc07a86791962 0x21c4084831913de 0x2084142854f0b82) (w 0x21ac018803300e6 0x14c00888370076 0xcc1428d590d72 0x11040ff401180a6)) (q (w 0xce0cd8cc28063 0x4201dc04504ad 0x60402b404592de 0x7a02bc00500a7) (w 0x2f8c21a4073820a 0x416287887881eb 0x6e46df85130f11 0x4142a0850f152a))) (q (q (w 0x42623989850aba 0x53e02281050ab9 0x1d2c55080f51309 0x138c1cd804d16ce) (w 0x26142ae81dd0242 0x242518473029e 0x1afc398855681eb 0x1240dc875b0c12)) (q (w 0x1346ce84270656 0x277a026c4730842 0x27aa0a7c045020a 0x132c145812b009a) (w 0x15744c284e7087e 0x1454084858d08e6 0x11cc4c2855d09ce 0x53c0ee8009008a))))) (q (q (q (q (w 0x2722026c0f5013a 0x21a457e80f5886a 0x24026885910c2 0x10d44c2404d808a) (w 0x10640a781e90012 0x3d44344109809a 0x42442c883310c2 0x136022804d0832)) (q (w 0x17842ee8b4f0409 0x12dc01586ee81eb 0x12c66981950e26 0xae0a982950012) (w 0x73c06a87311789 0x19fc10e86010252 0x13206acccf052a 0x20ac358404d8302))) (q (q (w 0x39b420a404d809a 0x1afc16f410998de 0x1372095c9f31026 0x1274540814f961a) (w 0x13f428788750e2e 0x3ee00580fa82a7 0x160a0a9c25d02a5 0x54c030416584de)) (q (w 0x13f400580d880c3 0x31cc0a98061024a 0x1584080879880c3 0x1b7c108856705a2) (w 0x4962fa809c8203 0x54e24084870139 0x21b2080c0550201 0x20820bfc00b01b2)))) (q (q (q (w 0x66e6ef82e112de 0x1540cd80d910dd 0x36443c419b8016 0x2c0bf81010336) (w 0x377c70e40d984ba 0x162a080c8891126 0x13f428d842f01f6 0x17d449586ac81f7)) (q (w 0x1b841fe8981013a 0x3ec28d842f0cae 0x18427e80d909fa 0x4340938db281b3) (w 0x3dc64f887481f7 0x27f4061417f81d6 0x1443be40c38626 0x5ec0be85690f72))) (q (q (w 0x13f40bf80fb0186 0x30e03080d9111e 0x15ac416817b01c9 0x146c43a86e30e0e) (w 0x13f435c80c31156 0x30e03080d9111e 0x21d44af872b1619 0x22b45f988ab0a36)) (q (w 0x18406c888f0186 0x1824469406189fa 0x94c667825a8187 0x2c2443a40d9867e) (w 0x194c02c82d881f7 0xad202cc03d18fa 0x2c110417f91ba 0x6b600583248337)))))) (q (q (q (q (q (w 0x2c620dcc00b06e5 0x2c02341c58016 0x73e0058ada808f 0x2d20eac00b0b59) (w 0x2c01c40b58016 0x2e00580948073 0x5da04acbed10e9 0x28640a6405980b2)) (q (w 0x604030855c829b 0x75e432888f08e6 0x3ea0eec3131485 0xa2c41641e5802e) (w 0x75e0eb81e503d3 0xd3446c864b0105 0x6044a781d68107 0x3ea0ebc88f0626))) (q (q (w 0x7960f480fb92de 0x1620f6c0fb1059 0x49c028818717fa 0x166609803d1a1e) (w 0x7f60f681d703ca 0x36dc0508c5d0f71 0x1d5404e82850626 0x21d4575812700a2)) (q (w 0x7b40fe80a18e0e 0x31aa0f2c1d703ca 0x24fc45541ed9b6e 0xa041f941ed83da) (w 0xe2424184dd008e 0x5fc48783f7003e 0x7b44568083024e 0x120c46e801d10ea)))) (q (q (q (w 0xa2a00ec12702fe 0x3ec416801d0142 0x176200ec1d703ca 0x20e14a80ed01e6) (w 0x15ba050c1dd1159 0x54c2b740fb8dc6 0x75e12e801c82ff 0x40602a8ceb0201)) (q (w 0x79609081870695 0x7f669a81ed8662 0x35fc2b786710ee1 0x25bc584886e8427) (w 0x61c109421580aa 0x852109c0550dc2 0x740eb805503fa 0xdbc02e821283fb))) (q (q (w 0x75c08081fd1c12 0x2222080c061003a 0x35540d941fd99d6 0x7f602a81fd0427) (w 0x7f60fe8ceb1c39 0x2e06881390015 0xcc4005841517fd 0x7f436f82310306)) (q (w 0x74030810100aa 0x377c709400b83ae 0x18602a885f10d2 0x207c02a821310bd) (w 0x75c005806105c2 0xe1c64d400b803a 0xb0432784a5008e 0x2c2e8865911b2))))) (q (q (q (q (w 0x1904264400b803a 0x15dc3328164803b 0x1c9c32480aa80c3 0x1c403e81b881a3) (w 0x4e60a48e528203 0x7a2039c0ff00e5 0x173439c40a18142 0xc4c0c08dc315c2)) (q (w 0x4e609c84c681ff 0x22b444f884d01fd 0x284005888310ca 0x3fe13281ae8143) (w 0x2840058883115a 0xc4c0c08a608143 0x5dc13584ac8293 0x21e0c280a3010e))) (q (q (w 0xfc43a83471131 0x34820b2c00b1106 0xe4c2454183830a 0x25c0d48a350082) (w 0x60a03fc26b00fe 0x5942c6807f095a 0x1cc3418089030a 0x5243dc8013010e)) (q (w 0xfc43a854f0142 0x1fe005888310ca 0x5ac0b98e390271 0x213c6e584a1030a) (w 0x284043807300fe 0x1c5c18981810a9e 0x21d40a487b90026 0x2c4418865007e)))) (q (q (q (w 0x4c17c88aa8027 0x4e00b8c7310ca 0x1fe493867b16c5 0x220c009803f10e9) (w 0x5fc3dc40138016 0x2c5445580e502fa 0x4c44781870e92 0x19a41e88898810f)) (q (w 0x3c443a80870dc6 0x220c44f884d10ca 0x22b419c80130016 0x2c44188ad01fe) (w 0x5f41644087905a 0x2c543be88ab0f72 0x21d40c38749127a 0x223c0058883007e))) (q (q (w 0x166c0a040978026 0x61c36e88ab105a 0x4c447872b0ece 0x4fc2508c0a8143) (w 0x572050c0a100ee 0x10426287650c9e 0x1d9c1a383970362 0x1ee2072c6650282)) (q (w 0x1cc072808916be 0x61c0508b8904be 0x22ac441803f10ea 0x21c00580970dba) (w 0x26404bc013111e 0x21d2050c013111e 0xf3c45c80a115d6 0x223c0c38087012e))))))) (q (q (q (q (q (q (w 0x1f32043c28b0026 0x5cc0a18d110122 0x79c04340918282 0x4c0c3888e812f) (w 0x3962de8d368143 0x19a444c8601198d 0x223c04385c31106 0x22b400580a10026)) (q (w 0x1b8c2b540f190ca 0x4c44780f101ff 0x259445540a18142 0x223c05084fd0a52) (w 0x21d445683130026 0x2bc38188e08143 0x50c3be40af8146 0x177c05780730162))) (q (q (w 0x61c0b981770ad2 0x1a2c04840af823e 0x149c12f820700e6 0x34433280af1712) (w 0x47c1a6805f02ee 0x284043800b030e 0x21d404b8013111e 0x21e0058883007e)) (q (w 0x23ea048c0190985 0x223c043800b0132 0x26404a40978026 0x4c44780971156) (w 0x31cc12e4013810e 0x2c00780c90026 0x25612e8012810f 0x25e3c482750e5d)))) (q (q (q (w 0x384204cc2e10025 0xa143008da71c2e 0x15f409e856a8143 0x2c02a821b0a52) (w 0x332a057c0130dc2 0x4b4341893d1886 0x2bc49189331bbe 0x4c21786e104ba)) (q (w 0x2082057c00b0a9e 0x1232058cbf9007e 0x24f437f867109f2 0x21e40c386df0422) (w 0x1ed2058c0b1007e 0x84449e815301d2 0x209c130889d0dbe 0x1d240bf40d180aa))) (q (q (w 0x5f43d380db030e 0xc4c2a78bf9129e 0xa5411c40db8d22 0x62c0bf40f18626) (w 0x3a43d341398dbe 0x3c441882110272 0xa1456c80d101b6 0x344058886e81a3)) (q (w 0x1a4412e8d55007e 0x21c0098055015e 0x2e04c800b001e 0x4c2a780e3085d) (w 0x30ea01fc00b010e 0x5c00540998ba2 0x2c65848878815f 0x98444e40d197f2))))) (q (q (q (q (w 0x3441dc40db904e 0x4c02a809901b6 0xfc043800b015e 0x2e00982e1012a) (w 0x27b2009c3150465 0x280402481290076 0x36201dc0ed159e 0x371a01fc2950506)) (q (w 0xe3444d40498096 0xb44f882b8810f 0x26624c8cb6812b 0x17741028b4f114d) (w 0x25c49340af8bc2 0x164c0278594812f 0x44c6b782790c42 0x13e15985ef0c76))) (q (q (w 0x17ac0ce8061104d 0x34618a89fb056e 0x29cc4938c371579 0x18c5118b7f063e) (w 0x2c01683a30b72 0x135404c84d681b3 0x7cc05283d51ac6 0x834232846d04a2)) (q (w 0x105422080090212 0x26600582850e86 0x2c436804d10d5 0x2274022887c81b7) (w 0x208c022883081e3 0x22bc02288848227 0x21ec02288928253 0x4f60fd882e8273)))) (q (q (q (w 0x2b845b2871b0eb9 0x2f920a4c1811b86 0x56a0aec31104fa 0x259406c875d1ba2) (w 0xe8c0318b7f1446 0x18e18a800b0b72 0x27f206ccc1101b1 0x1ed20adc9790f1a)) (q (w 0x5963d687b11652 0x5ae4c8804b19e5 0x217c0438c8510dd 0xce402489d08307) (w 0x216c2bd88588093 0x6be107887e8353 0x1d020dcc0110259 0x16ec30681c10676))) (q (q (w 0x75e171885a8383 0x79e42d804510d1 0x30220f4c01110f1 0x37c027407580ea) (w 0x16cc64a831513f6 0x256c00e404f8016 0x50200ec6d90cea 0x4840c38cd900ee)) (q (w 0x7f61a3817883f7 0x9242d485ff0439 0x5744e8804b0376 0x20c60e42078672) (w 0xce402582950012 0x3c414588270107 0x18d4686420f8016 0x7ee07581fa8423)))))) (q (q (q (q (q (w 0xc04109c28b1045 0xa2c0418822842b 0x88c0038216843b 0x67401480610bfa) (w 0x27f4075875912f2 0xa540048691062a 0x338c1b28124800f 0x208c003888506d6)) (q (w 0x87444380110516 0x186005887f10fa 0x4e13781fb0025 0xc4c07b89590f25) (w 0x2084009882f0cbe 0x7f42bb828b04de 0x2c02280f5040e 0x83c030857704de))) (q (q (w 0x49658481128027 0x7f443c800b0516 0x184022801301e2 0x20c09c40138016) (w 0x2c009828b104a 0x1eec1bb8a848027 0x5040f8873500ca 0x312c0c382e70eb2)) (q (w 0xd8a030c71f10ce 0x7ee0bd818b14ba 0x7c40328a850f4d 0x2514005866b0282) (w 0x1d6439a837703f6 0x2aa418a80d101d6 0x15dc137813d03b6 0x2c1a38665004e)))) (q (q (q (w 0x132c00b80c90516 0x350c00340d18026 0x324068800b004e 0xa2c06880610026) (w 0x9c2bb826f0cd6 0xd1c33280170016 0x52a003c0130192 0xaa2030c00b0516)) (q (w 0x21e419c86690876 0x63c00380610022 0x4c26580c90016 0x5f458d818c800f) (w 0x130c05f84fd0cf6 0x1dc3da80cb0942 0x61c173814103e2 0x315c01480eb072e))) (q (q (w 0xa54522821f13fe 0xc54332828b104e 0x21c44a80090cd6 0x132c00580070686) (w 0x512003c0130192 0x73c03981c5096a 0x1274465827f0516 0x18633283470426)) (q (w 0x1c00480530279 0x132c145800b0b1a 0x240d5406180c2 0x163400380611a86) (w 0xea03bc00b004e 0xa42c383770b7e 0xa5415882b3033a 0x15dc005858d000e))))) (q (q (q (q (w 0x79c030831304de 0xee00580770cca 0x1842c681dd000d 0x4da01dc0170076) (w 0x186005801118a6 0x440308215110d 0x2c01d858d000e 0x69c0b5406184de)) (q (w 0x14fc3fc85bf0046 0xce400580070012 0x142c01f89268047 0x16fc239884301aa) (w 0x24d401180db0056 0x57462289750096 0x6a40d7812d0672 0x4400480610552))) (q (q (w 0x1634003854f052a 0x4da011c00b0076 0xfe180800b0022 0x12413882550aa5) (w 0xac0ce80df002a 0x6ec43584f3032a 0xce40ae897511da 0xfc15481af025a)) (q (w 0x1c011808f050e 0xa5401d80110b1a 0x77c02640158016 0x163400380150047) (w 0xaa200ac00b0076 0x4b444380010266 0xae005801110f2 0xa2c01fcd6d1041)))) (q (q (q (w 0x1634003803b002a 0x1634003803b0056 0x126145813c8057 0x8c00580150056) (w 0x2c2c680070076 0xd8c112815a802b 0x100c3908d7112f2 0x242aa846b1a3a)) (q (w 0x14e429e8295171e 0x215421080b68047 0x24011857507b2 0x11cc2ba40238746) (w 0x21c43380230a6e 0x546a184df15ca 0x8e00580270956 0x118471b80ed1a29))) (q (q (w 0xc5414a80090ad2 0x1cea015c18713fe 0x13f403a830f1cd6 0x2e3c00488a90056) (w 0x29144ff8029052a 0x350c00380150836 0x1eea015c00b004e 0xd7c086817d03e2)) (q (w 0xa5415f866b0596 0x33440d403b8016 0x2a41cb84108097 0x9dc26281bf0112) (w 0x118433287590f76 0x12c1168e3702ce 0xcc42b685ff12c2 0xacc4bc80290076)))))))) (q (q (q (q (q (q (q (w 0x22a41d181870626 0x2b9445788671896 0x540048d430056 0x1c0058027052a) (w 0x582011c023049e 0xacc4bc8029047a 0x8c43f82950626 0x25e41128e0a8057)) (q (w 0x1ec2015c02b0622 0x17ac0b3856b0316 0x221402d86dd06d6 0x12e43d88870016) (w 0x19ac0f88b5f0f61 0x1360c3800b057e 0x308c112840b06c5 0x43446883330576))) (q (q (w 0x25e401480ed009a 0x12c2cd831513fe 0xa54004802b10f6 0x3c40f385b910fe) (w 0x5c00580150046 0xa60d881e28047 0xae0048053000d 0x3ac0f880291289)) (q (w 0x19ac5af804f0f4e 0xa2c0c383150016 0x8c0158035049e 0x8e00580230092) (w 0x36411740299292 0x20a440f8d8f00c6 0xa400383150602 0xea003c0230012)))) (q (q (q (w 0x14fc12781870626 0x219c62583391ae6 0x540038087027a 0x1e00580270046) (w 0x1a014c53f14e9 0x8a003c28b002e 0x8a015c007042a 0xac02480070106)) (q (w 0x74443c40078016 0xae629803e8047 0xac01dc3010295 0x1c33580790046) (w 0xa2015c00b002a 0x6a409e82a10b72 0xac00582a9010e 0x1c03c866b0046))) (q (q (w 0x2272011c00b002a 0x1c03c8879039a 0x2524014c00b002a 0x2c01480070076) (w 0x14fc21c8d608057 0xd6408a403b8672 0xa543358c45021a 0x2c01d83a5030e)) (q (w 0xac1548087027a 0x8c003800b002a 0xbfa011c28b0052 0x21aa014c023000e) (w 0xa540e4887f0006 0x8c443833910fa 0x2c00a800700f2 0xe00580290092))))) (q (q (q (q (w 0x132c041400792de 0x1c11b80238006 0xae09288788053 0xc02284cb0052) (w 0x2492014c00b000e 0x15a43d384610512 0x35fc0c380b514f6 0x209426580130016)) (q (w 0xcc41a7403b8006 0x4840c3803f8696 0x8c41788250076 0x132c0148013002a) (w 0x2c022802b0006 0x8e00184cb000e 0x8c00383010771 0x11426580070056))) (q (q (w 0x4a003c00b0006 0x2c00184cb0b66 0x2c45a800703ba 0x2c2009c007002a) (w 0x4c0898791002e 0x1142658015000e 0x4a2001c00b0006 0xa2c001400797da)) (q (w 0xc077800a8007 0x5663980028027 0x8e09388570005 0x72c13381c11111) (w 0xc4c3c988910d7a 0x8c07580df17da 0xb0420c801710da 0x4c15f8205079e)))) (q (q (q (w 0x8e00a800b0006 0xa6001827300f5 0x19c1d08d9b07bd 0x141c0148de1124e) (w 0x37c57183790c6e 0x3dc3c98847046a 0x24189870710da 0xc00982bf040a)) (q (w 0x8e00a802310ba 0x1c1c43c8105018d 0x2c02288930626 0x3fa011c0130046) (w 0xae00580450cd6 0x21da01dc70b0005 0xac27e8965038e 0x61c18980130e0e))) (q (q (w 0xd245e1402b8046 0x65c02c8b950eaa 0x5046898101008e 0x14468781870006) (w 0x11e46c86530242 0x5dc59c845b14b1 0x1266878197172a 0x54c5d580a90101)) (q (w 0x42c017804908de 0x14432980470c8e 0x4c3838d0f11b2 0x61c0908d7f0056) (w 0x204003402b8046 0x11bc3e88bab0152 0x191c0858049005e 0x11c02888790ca6)))))) (q (q (q (q (q (w 0x4c3838d0f11b2 0x35fc09081870056 0x8c00580450996 0x1e00580030b82) (w 0x13f41c881890121 0xb415c809501d6 0x5412740238cca 0x395c6194015800e)) (q (w 0x10c197402b9762 0x62401580eb00e6 0xc004803b0f62 0x21ac442852910fe) (w 0xb600380150626 0x1b741b582430071 0x5401688871276 0x1c442801310d6))) (q (q (w 0xb600381d9002b 0xbe0038a7b01f1 0x9342108507012d 0xbc0d48793046a) (w 0xcc408f8bb9018a 0x2b8c6cb832f01f2 0x3dc189803b052e 0x12ac0dc802d108e)) (q (w 0xc0048885002a 0x1c43f80130016 0x2d52016c035002b 0x37c20940358eb2) (w 0x55c28488e70eba 0x259420385ed0bde 0x2444382db06c6 0xc84348800710fe)))) (q (q (q (w 0xe60018285002a 0x118403982770069 0x8c5dc8109025e 0xafc018811f069a) (w 0xec3d8887f0026 0x1c12780150006 0xb601680390d72 0xc840168d1f10d5)) (q (w 0x74a00ac007002a 0x54013800900a6 0x9c0e9402d8016 0x93a018c00b002a) (w 0x279a016c007005a 0x3cc07686fd0706 0x100c3b081630e96 0x6046a18dc30b9a))) (q (q (w 0x4004829f0626 0x1c12780270006 0xb6016800b002a 0x8fc203833505b9) (w 0xc8400482d512ca 0xd60018285082a 0x2ee40848be90f91 0x17c05687ad0046)) (q (w 0x5ec08f8035034a 0xec20a894f0662 0x11040168013057e 0xc01883211606) (w 0x8e0058015004e 0x19943ac81430139 0x2ee40b9812f00e6 0x1eec0bd8331023e))))) (q (q (q (q (w 0xec189894f1b2e 0x5401380030026 0x262018c02d0016 0x4c15f897f0572) (w 0xc84581802d0a9e 0x2c00a80270006 0xb601880350046 0x9443b080a50de5)) (q (w 0x424106829908ca 0x55c0d080df183a 0xb4284851d033e 0x1054142894f006a) (w 0x8c00982bf0012 0xc41908b030882 0x2c00a80270006 0x64412285588047))) (q (q (w 0xc4c0c0802904f6 0x14fc59288710012 0x21e40018007049e 0x5400080230022) (w 0x20401740298016 0x365c198811f1772 0x75c01d831301f2 0x8c43b8013000e)) (q (w 0xc00580150002 0x18ec06040138052 0xd0c54a8ba90142 0x24009866908a2) (w 0x4443c8003000e 0x54000802310ee 0xd4014854f0016 0x4011801110f2)))) (q (q (q (w 0x2c2e0800b002a 0x1e14680038006 0x60c6ba839b1afd 0xc08384ab03b6) (w 0x4e72187388017 0x2d4c07a8ae10292 0x604005855d08d6 0xab421f84fd0012)) (q (w 0xc547809f02be 0xef434a801e8017 0x33ac0d2401584fe 0x1140af84fd0016) (w 0x3164444400b8006 0x5c00588251126 0xab400a80070c2a 0x12741a2809f02be))) (q (q (w 0xc0ff8003008a 0x5600184328017 0x8e0c089511059 0xd140058015029d) (w 0x1532005c003093a 0x15743ba84e70cde 0x28fc0c08d0b130a 0xa140eb85c508e6)) (q (w 0xaa013c4ab004e 0xa639581d504be 0x4f4013824f00b6 0x41c0d7828d03fe) (w 0xc0058017013e 0xc2198864804f 0xb600181fe8057 0x2192017c1ff1059))))))) (q (q (q (q (q (q (w 0x10cc29f80171b42 0xc2412240318006 0x6041b1855d062e 0x2471386030c0a) (w 0x1c2398285113e 0x6201ac01710ca 0x66c06b82a30c22 0x7dc3cb85f5095a)) (q (w 0x153c10582d3035a 0x31b400185770d06 0x11cc01a88990302 0xc400b8865115a) (w 0x660018433001e 0x6412785290051 0x2c0138003020e 0x234005c003013e))) (q (q (w 0x1430085248033 0x18fa013c5c1057e 0x109414d82cb099a 0x150c33b82bf000a) (w 0x133c17880d28053 0x17b456e80e11b1e 0x9c33b88b70052 0x1704292860908a2)) (q (w 0x15a013c2bf000a 0x2a014c00b057e 0xcdc4c4403196be 0xd66cb869b0d3e) (w 0x54c2b4831b09fa 0x25bc0c380310f62 0x2e43ac809d087e 0xafc00280290272)))) (q (q (q (w 0xc6001800b020e 0xb9c01cc3970de1 0x67403281870282 0x16344b386eb0402) (w 0x5c14281070d22 0x2ee201dc0030016 0x1eb419880a914c6 0x28ec56180e91b2e)) (q (w 0xec42f8611030e 0x2c00b8691034a 0x2e40838759013a 0x17a40a0403b8006) (w 0x31a42b9810d0e6a 0xe8c100818715de 0xc2e2820b0b1a 0x13f456080348087))) (q (q (w 0x82c32187b50312 0x10fc15f80050d22 0xd6001800b0b8a 0x190c0c3817f0f79) (w 0x2c348820b0dc6 0x72022c0030172 0x184418d8d970662 0x1a440218035008a)) (q (w 0x41c3ac809d002e 0xec00585c50172 0x1c01880290192 0x2c8200ec0030032) (w 0x7c3658d11054a 0x41c24b8dad02e2 0xc3088a3b0152 0x12741a2814e8053))))) (q (q (q (q (w 0x93a007c003001e 0x5c432800b05f2 0x6dc01c40318996 0x1b345dc87670276) (w 0x1df4054893d08be 0x8041e58b5f0f72 0x5c00586910b1a 0x41c3ac87cd04be)) (q (w 0x292a00bc0030172 0xa43b381a30eca 0x1ee43be80a9127a 0x5c44c857716be) (w 0x1d640c387cd04be 0x3c26580310172 0x41c003801d115a 0xc00c800b0d22))) (q (q (w 0xb2c0de8d38801f 0x316442f4017859e 0x1bc00b401983ce 0xdec15f80050eba) (w 0x5e7328941054e 0x44c1f28abf18fd 0x5a200ec0030d22 0x7400540298006)) (q (w 0x3c0168029093a 0x24029824e803b 0x26005801d0996 0xf741d18b21104d) (w 0x1a4c34d83770cea 0x7c27e84a1054a 0x194038807d03aa 0x78a018c0030016)))) (q (q (q (w 0xc40a08945036e 0x2afc07487a70316 0x76c08385c50012 0x3c003800b0d22) (w 0x260168003003a 0xc004800f005d 0xe8c6334009802a 0x3e0c081f88017)) (q (w 0x760f3810519d5 0xbe0c081491a15 0x370c5708b530025 0xd82009c1810292) (w 0x940c0827b0066 0x3c414289670dd6 0x44036858f1482 0x9600380030012))) (q (q (w 0x1c0128a41110d 0x2162012c0090022 0x3c004858f005e 0xce449a858f000a) (w 0x4400e8007004a 0x7a007c0250012 0x22c1ab80fd1602 0xc0c28121129a)) (q (w 0x389c3038012803b 0x4ac3d3801d103e 0x44c01485c1050a 0x1c002800f1052) (w 0xedc5358118801f 0x4e44c82d7019e 0x1ae40368c591131 0x4c2db81b2803b)))))) (q (q (q (q (q (w 0x20b4003801d115a 0x27a009c00f1106 0xc43284730ba6 0x227c0c081ea804b) (w 0x1a0c34888650b86 0x4c01188ad004a 0x3e003800f105a 0x21e2009c1931041)) (q (w 0x1c0098a410326 0x4e0048011001e 0x2dbc19b846700fd 0x2f4c0c087090ba6) (w 0x15ec0c0831b082e 0x4c43a889f105a 0x10cc00780050012 0x15ec0a8400f8006))) (q (q (w 0x8e00182028027 0x40a012c00301f9 0xc15240298006 0xc6001820a805f) (w 0x199a019c003036d 0xc0cc40358006 0xee00185aa8073 0x1ada021c003013d)) (q (w 0xc30f40458006 0xe00182a2808f 0x223a024c33906a1 0x544478139048e) (w 0x14401c81788097 0xe65a285770242 0x52c026c0151059 0x136008804c809f)))) (q (q (q (w 0x3c42e804b06a5 0x170c313404b8996 0x6c31e8c8680a3 0xc5c18481310962) (w 0x170c6cb804910e6 0x1400382850096 0x222c004886d0d72 0x93a025c00f0672)) (q (w 0x4d2025c04b001e 0x592029c86f152a 0x2d430c8beb14f6 0xce41238d7f0a2e) (w 0x10c00384cb0d72 0x46a02bc04b079e 0x4c400d84b10422 0xc2418b815502b2))) (q (q (w 0x646cb8361015e 0x2419c828500a6 0x1c2e084cb0d72 0x38c00e401980ae) (w 0x7600a88988037 0x12c028801b0055 0x6400e8043000e 0x31ba00cc0430072)) (q (w 0x6e2e184650c0e 0xce40de88f30759 0xae19c83e8803b 0x23ea00cc08d0031) (w 0x11a009c2a90026 0xe62448bb308e2 0x236c01c8beb03e9 0x14c2bb85c9006a))))) (q (q (q (q (w 0x1c335804b0672 0xe600488590032 0x122423880451765 0xce44a18beb01f2) (w 0x172400482a9006a 0x189c43e857710b6 0xe40c780070b82 0x26c2021c0190096)) (q (w 0x17ac5e08581092a 0x36ec18580c30d2e 0x10c33b8abd080e 0x365c43e85770b92) (w 0xce41428627003a 0xe40c7887f10b6 0x12c00280310b82 0xaba01cc0070032))) (q (q (w 0x4a021c00918b2 0x2400380430056 0x2ea009c0190072 0xa140e188730092) (w 0x46a00dc01b0672 0x329c034829d0456 0x6c0f9897503de 0xa1400e83391b2e)) (q (w 0x21fc00380130b86 0x6e004801910d6 0x149401386bf1221 0xa8443882a90cee) (w 0x3c00280090002 0x4c00385c30032 0x141463184ae8003 0x19dc249801d1222)))) (q (q (q (w 0xc2c08781110452 0x4c44f80050632 0x6447d82a9000e 0x6c004800110ea) (w 0x5c28284ae804f 0xc2c18c8027003a 0x124c19c822902de 0x23ec43a889f0552)) (q (w 0x14004801b0002 0x4c0038019001e 0xaa4028821a8003 0x4c003800100aa) (w 0x604680090032 0x223a009c1e910e9 0x63c44940178272 0xf45fe40198022))) (q (q (w 0x79409081870037 0xfdc1e783bf1afe 0x5e0648016803b 0x504013c025003d) (w 0x484032818706ae 0x1b458080f10dd6 0x24000801103ce 0x1622015c007050a)) (q (w 0xe3c020876501ba 0x379400f80290066 0x21941fb80371602 0x4018802b115a) (w 0x16340f6816c8057 0xde6bf839b079e 0xe60bc80290125 0x190c3de8037113a))))))))) (q (q (q (q (q (w 0x2400080310022 0xde003802b0b86 0x3c00b858d0039 0xbec688401d8002) (w 0x24c32981970046 0xcc46c8121030e 0x22640bc800d0052 0xc40158037003a)) (q (w 0x360078001002e 0x3444180110681 0x24000800f002e 0x2ecc5af81f4801b) (w 0xae5af857a803b 0xac0fa84891c59 0x74012813f003e 0x24265857b05ce))) (q (q (w 0x2cc30d401d830e 0x12b404d8d7716ae 0x194401182411182 0x1043b286230b12) (w 0xa40198085071e 0xc42c68187003a 0x7d200ec8650556 0x9a011c0090412)) (q (w 0x8c2448bb305ca 0x15dc2e4803505ce 0x15ec432801d1132 0xa140098019115a) (w 0x400b800d0996 0x760038009001e 0x190a011c06b01c9 0x15ea013c5c30062)))) (q (q (q (w 0xec0cd402b87d2 0x17f201ac02f028e 0x160c39b83950446 0x8401987db0b0e) (w 0xd2002c0050062 0x2d5c002801f004a 0x5dc61580a3014e 0x80408681f502e6)) (q (w 0xaac2c6800b0046 0x22b42e183cf050a 0xccc19b8331030e 0x6444f801d0056) (w 0x3426580070026 0x240078001002e 0xbc662893c800b 0x125c0a0801f017a))) (q (q (w 0x6d2005c0a3030e 0x2c2d7402193aa 0x2ac05183c703c2 0x5cc0bb8bb901ce) (w 0x15dc19883cf0062 0x22642bd8b5f03ea 0x22b40c3802b000a 0x3400c84cb003a)) (q (w 0x4009800f002e 0x66a005c0070012 0xc40ba8a490042 0x13c466340238012) (w 0xc40cd80030952 0x16bc2ff80210012 0x78401180a9078e 0xf3c2bd84cb0062))))) (q (q (q (w 0x15dc19880070b86 0x184c0a681228007 0x45c03e80030432 0x146c00582e7023a) (w 0x2d7c0fa83310636 0xac00288990af6 0x132c00e88ad030e 0x3c00b800d0032)) (q (w 0x1c00480010026 0xb9c574801e8007 0x7d40018029004a 0x61c015833116be) (w 0x5c00684cb0af6 0x40098007001e 0x3ea000c0150012 0x35fc0c38569016a))) (q (q (w 0x209c3008c6f08c2 0x4408985c100da 0x132c0048015105a 0x3c0008825000e) (w 0x162c6803e8007 0x1e9c0028039104d 0x61c0908831004e 0x1c001881f0b86)) (q (w 0x160078001104a 0x1741fb801b0695 0x4840c3800500aa 0xc00788251afe) (w 0x4004804d0002 0x3c0008009009e 0x5a 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h14 h15 h28 h32 h44 h56 h58 h59 h64 h76 h78 h79 h92 h108 h111 h114 h120 h123 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2601304 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4034,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1038,(R u37 Z1885 37),(R u56 Z2811 56)⟩,⟨⟨Z180,Z4128,Z180,Z180⟩,(R u56 (R u32 Z1197 32) 56),Z2046,Z3129⟩,⟨Z495,(R u85 Z1493 85),Z2332,Z3351⟩,⟨(R u32 (R u14 Z793 14) 32),(R Z1735 u50 50),(R u114 Z2588 114),Z3773⟩⟩,⟨⟨⟨Z35,Z4054,Z35,Z35⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1910 37),(R u56 Z2863 56)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4157,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u121 Z1265 121),(R u121 Z2100 121),Z3187⟩,⟨(R u79 (R u76 Z545 76) 79),(R u14 Z1519 14),Z2356,Z3491⟩,⟨Z897,Z1772,Z2630,Z3899⟩⟩,⟨⟨⟨Z87,Z4086,Z87,Z87⟩,(R u85 Z1110 85),(R u37 Z1959 37),(R u121 Z2931 121)⟩,⟨Z401,Z1352,(R Z2165 u108 108),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R u76 Z613 76) u108 108),(R Z1579 u15 15),Z2390,Z3560⟩,⟨Z943,Z1810,(R u56 Z2665 56),Z3982⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4108,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1158 85),Z2011,(R u121 Z2978 121)⟩,⟨(R u65 Z446 65),(R u92 (R u76 Z1430 76) 92),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3302⟩,⟨(R (R u14 Z693 14) u142 142),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2476,Z3665⟩,⟨Z983,(R (R Z1844 u44 44) u164 164),(R u37 (R u21 Z2720 21) 37),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4039,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1050 21),(R u101 Z1891 101),(R u56 Z2815 56)⟩,⟨⟨(R u76 Z184 76),Z4134,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u56 (R u32 Z1202 32) 56),Z2055,(R u121 Z3143 121)⟩,⟨Z505,(R u32 (R u14 Z1503 14) 32),(R u14 Z2339 14),Z3378⟩,⟨(R u79 Z812 79),Z1751,(R u114 Z2592 114),Z3816⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4059,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1080 21),(R u101 Z1932 101),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨(R u79 Z335 79),Z4161,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u121 Z1277 121),Z2112,Z3200⟩,⟨(R u79 Z550 79),(R (R Z1547 u78 78) u96 96),Z2367,Z3500⟩,⟨Z921,Z1785,(R Z2642 u123 123),Z3904⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4092,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1129,(R u37 Z1970 37),(R u121 Z2939 121)⟩,⟨Z405,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2169 u108 108),Z3239⟩,⟨(R u79 Z657 79),(R u79 Z1596 79),(R Z2404 u15 15),Z3632⟩,⟨Z954,Z1814,(R u114 Z2676 114),Z3989⟩⟩,⟨⟨⟨Z157,Z4113,Z157,Z157⟩,(R u85 Z1168 85),Z2020,(R u121 Z2982 121)⟩,⟨Z455,(R u92 (R u76 Z1440 76) 92),(R u37 Z2284 37),(R (R Z3316 u96 96) u120 120)⟩,⟨(R u79 Z753 79),(R u37 (R u1 Z1672 1) 37),(R (R Z2483 u108 108) u111 111),Z3689⟩,⟨Z990,Z1854,(R u101 (R u85 Z2746 85) 101),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4044,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1061 85),(R u101 Z1896 101),Z2849⟩,⟨⟨Z190,Z4139,Z190,Z190⟩,(R (R Z1232 u96 96) u120 120),Z2064,Z3158⟩,⟨Z532,(R u32 Z1511 32),Z2343,Z3418⟩,⟨(R u21 (R u1 Z847 1) 21),(R u114 Z1755 114),Z2613,Z3824⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4064,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1086 21),(R u101 Z1936 101),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨(R Z349 u69 69),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3207⟩,⟨(R u79 Z556 79),Z1553,(R Z2378 u78 78),Z3506⟩,⟨(R u114 Z925 114),Z1796,Z2647,Z3908⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4099,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1140 21),(R Z1983 u167 167),(R u121 Z2943 121)⟩,⟨(R u1 Z417 1),(R u92 Z1368 92),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3258 u111 111) u123 123)⟩,⟨(R u14 Z677 14),(R Z1601 u96 96),Z2437,Z3642⟩,⟨Z962,Z1819,(R u114 Z2687 114),Z3996⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4118,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1182,Z2026,(R u92 Z3096 92)⟩,⟨Z469,(R u21 Z1452 21),(R u101 Z2307 101),Z3320⟩,⟨(R (R u79 Z772 79) u111 111),(R u101 (R u65 Z1698 65) 101),(R Z2487 u108 108),Z3753⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z1869 u108 108),(R u56 Z2769 56),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4049,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1066 85),Z1905,(R Z2853 u120 120)⟩,⟨⟨Z286,Z4151,Z286,Z286⟩,(R u57 Z1245 57),(R u57 Z2076 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z541 76),(R u32 Z1515 32),(R u14 Z2347 14),Z3430⟩,⟨(R u85 (R u65 Z873 65) 85),Z1760,(R (R Z2619 u59 59) u179 179),Z3867⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4082,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1106 85),(R u101 Z1940 101),(R u57 Z2926 57)⟩,⟨(R Z378 u136 136),(R u92 Z1325 92),Z2148,Z3211⟩,⟨(R u92 (R u76 Z597 76) 92),(R u32 Z1560 32),Z2383,Z3522⟩,⟨Z930,Z1800,Z2655,Z3915⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4103,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1144 21),(R u101 Z1996 101),(R u121 (R u114 Z2974 114) 121)⟩,⟨(R u65 Z434 65),(R Z1393 u123 123),Z2211,(R (R Z3263 u111 111) u123 123)⟩,⟨(R u14 Z687 14),(R u32 Z1620 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3649⟩,⟨Z972,(R (R Z1839 u44 44) u164 164),Z2700,Z4007⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4123,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u56 (R u32 Z1191 32) 56),(R u56 Z2031 56),(R u57 Z3111 57)⟩,⟨Z479,(R u85 Z1475 85),(R u101 Z2322 101),Z3325⟩,⟨(R (R u79 Z776 79) u111 111),Z1723,(R u114 Z2568 114),Z3757⟩,⟨(R u92 Z1023 92),(R u37 Z1875 37),(R u114 Z2798 114),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4036,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1044 21),(R u37 (R Z1888 u5 5) 37),(R u56 Z2812 56)⟩,⟨⟨(R u76 Z181 76),Z4130,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u32 Z1199 32),Z2048,(R u121 Z3132 121)⟩,⟨(R u76 Z499 76),Z1496,(R u14 Z2333 14),Z3352⟩,⟨(R u32 Z797 32),(R Z1737 u50 50),(R u114 Z2589 114),Z3774⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4055,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1076,(R u37 Z1911 37),(R u56 Z2869 56)⟩,⟨⟨(R u79 Z331 79),Z4158,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u121 Z1268 121),(R u121 Z2102 121),Z3197⟩,⟨(R u76 Z546 76),(R u14 Z1520 14),Z2358,Z3495⟩,⟨Z900,Z1773,Z2636,Z3900⟩⟩,⟨⟨⟨Z88,Z4089,Z88,Z88⟩,(R u85 Z1111 85),(R u37 Z1960 37),(R u121 Z2932 121)⟩,⟨Z402,Z1353,(R Z2166 u108 108),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z618,(R u79 Z1591 79),Z2394,Z3606⟩,⟨Z944,Z1811,(R u56 Z2666 56),Z3983⟩⟩,⟨⟨⟨Z139,Z4109,Z139,Z139⟩,(R u85 Z1159 85),Z2016,(R u121 Z2979 121)⟩,⟨(R u65 Z447 65),(R u92 (R u76 Z1434 76) 92),(R (R Z2222 u111 111) u123 123),(R (R Z3312 u96 96) u120 120)⟩,⟨(R (R u14 Z695 14) u142 142),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2477,Z3666⟩,⟨Z984,Z1845,(R u101 (R u85 Z2736 85) 101),Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4040,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1052 21),(R u101 Z1892 101),Z2823⟩,⟨⟨(R u76 Z185 76),Z4135,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1214,(R Z2058 u120 120),(R u121 Z3144 121)⟩,⟨(R Z510 u78 78),(R u32 Z1504 32),Z2340,Z3380⟩,⟨(R u76 Z821 76),(R u114 Z1752 114),(R u114 Z2593 114),Z3817⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4060,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1081 21),(R u101 Z1933 101),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨(R u79 Z343 79),Z4165,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u121 Z1280 121),Z2117,Z3204⟩,⟨(R u79 Z551 79),(R (R Z1549 u78 78) u96 96),Z2369,Z3501⟩,⟨(R u114 Z922 114),Z1787,(R Z2644 u123 123),Z3905⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4094,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1130 21),(R u37 Z1971 37),(R u121 Z2940 121)⟩,⟨Z406,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2170,Z3241⟩,⟨(R u79 Z660 79),Z1597,(R Z2406 u15 15),Z3635⟩,⟨Z956,Z1815,(R u114 Z2677 114),Z3991⟩⟩,⟨⟨⟨Z160,Z4114,Z160,Z160⟩,(R u85 Z1169 85),Z2022,Z3052⟩,⟨Z459,(R (R u92 Z1442 92) u96 96),(R u37 Z2287 37),Z3317⟩,⟨(R u79 Z756 79),(R u37 (R u1 Z1677 1) 37),(R (R Z2484 u108 108) u111 111),Z3690⟩,⟨Z992,(R Z1865 u108 108),Z2753,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4045,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1062 85),(R u101 Z1898 101),Z2850⟩,⟨⟨(R u14 Z261 14),Z4140,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1235,(R u57 Z2067 57),Z3167⟩,⟨(R (R Z533 u12 12) u15 15),(R u32 (R u14 Z1512 14) 32),(R u14 Z2344 14),Z3424⟩,⟨(R u21 (R u1 Z849 1) 21),Z1756,(R (R Z2615 u59 59) u179 179),Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4079,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1103 85),(R u101 Z1937 101),(R u57 Z2923 57)⟩,⟨Z369,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3208⟩,⟨(R u79 Z557 79),(R u32 Z1554 32),(R Z2379 u78 78),Z3517⟩,⟨(R u114 Z927 114),Z1797,(R u56 Z2652 56),Z3909⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4100,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1141 21),(R u101 Z1985 101),(R u121 Z2944 121)⟩,⟨(R u1 Z420 1),(R u92 Z1372 92),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3259 u123 123)⟩,⟨(R u14 Z681 14),(R u32 Z1608 32),Z2439,Z3644⟩,⟨Z968,Z1822,(R u114 Z2688 114),Z3998⟩⟩,⟨⟨⟨Z173,Z4119,Z173,Z173⟩,(R u32 Z1187 32),(R u56 Z2028 56),(R (R Z3099 u108 108) u123 123)⟩,⟨(R u14 Z476 14),(R u21 Z1456 21),(R u101 Z2310 101),Z3321⟩,⟨(R (R u79 Z773 79) u111 111),(R u101 (R u65 Z1703 65) 101),Z2488,Z3754⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z1870 u108 108),(R Z2778 u50 50),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4051,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1068 85),(R u37 Z1906 37),(R Z2855 u120 120)⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4152,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u57 Z1248 57),(R u57 Z2080 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z542 76),(R u32 (R u14 Z1516 14) 32),(R u14 Z2348 14),Z3445⟩,⟨(R u85 (R u65 Z875 65) 85),Z1765,(R (R Z2620 u59 59) u179 179),Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4083,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1107 85),(R u101 Z1941 101),(R u57 Z2927 57)⟩,⟨(R Z379 u136 136),(R u92 Z1328 92),Z2150,Z3225⟩,⟨(R u92 (R u76 Z599 76) 92),(R u32 Z1562 32),Z2385,Z3524⟩,⟨Z936,Z1801,Z2656,Z3916⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4104,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1154 u151 151),(R u101 Z1997 101),(R u121 Z2975 121)⟩,⟨(R u65 Z437 65),(R u92 Z1422 92),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3291⟩,⟨(R u14 Z690 14),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3651⟩,⟨Z980,(R (R Z1840 u44 44) u164 164),(R u37 (R u21 Z2710 21) 37),Z4008⟩⟩,⟨⟨⟨Z177,Z4124,Z177,Z177⟩,(R u32 Z1193 32),Z2033,(R u57 Z3112 57)⟩,⟨(R Z483 u12 12),(R u85 Z1481 85),(R Z2325 u111 111),Z3326⟩,⟨Z777,Z1725,(R u114 Z2570 114),Z3765⟩,⟨(R u92 Z1024 92),(R u37 Z1878 37),Z2799,Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4037,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1046 21),(R u101 Z1889 101),(R u56 Z2813 56)⟩,⟨⟨(R u76 Z182 76),Z4131,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u56 (R u32 Z1200 32) 56),Z2050,(R u121 Z3137 121)⟩,⟨(R u76 Z500 76),Z1500,Z2335,Z3359⟩,⟨(R u79 (R u76 Z808 76) 79),Z1749,(R u114 Z2590 114),Z3810⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4056,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1077 21),(R u37 Z1912 37),(R u56 Z2872 56)⟩,⟨⟨Z333,Z4159,Z333,Z333⟩,(R u121 Z1271 121),(R u121 Z2106 121),Z3198⟩,⟨(R u76 Z547 76),Z1533,Z2361,Z3496⟩,⟨(R Z906 u50 50),Z1774,Z2639,Z3901⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4090,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1112 85),(R u37 Z1961 37),(R u121 Z2933 121)⟩,⟨Z403,Z1355,(R Z2167 u108 108),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z644 u5 5) u15 15),Z1592,Z2399,Z3610⟩,⟨Z945,Z1812,Z2667,Z3984⟩⟩,⟨⟨⟨Z141,Z4111,Z141,Z141⟩,(R u85 Z1166 85),(R u56 Z2017 56),(R u121 (R u114 Z2980 114) 121)⟩,⟨(R u65 Z449 65),(R u92 Z1435 92),Z2276,(R (R Z3314 u96 96) u120 120)⟩,⟨(R (R u14 Z696 14) u142 142),Z1659,Z2481,Z3668⟩,⟨Z985,Z1848,(R u101 (R u85 Z2742 85) 101),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4041,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1894 101),Z2824⟩,⟨⟨Z186,Z4136,Z186,Z186⟩,Z1220,(R Z2060 u120 120),(R u121 Z3150 121)⟩,⟨Z512,Z1507,Z2341,Z3384⟩,⟨(R u21 (R u1 Z836 1) 21),Z1753,Z2594,Z3820⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4062,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1083 21),(R u101 Z1934 101),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨⟨(R u79 Z344 79),Z4166,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1282,Z2135,Z3205⟩,⟨Z554,(R (R Z1550 u78 78) u96 96),Z2372,Z3503⟩,⟨Z923,Z1788,(R Z2645 u123 123),Z3906⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4097,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1131 21),(R u37 Z1972 37),(R u121 Z2941 121)⟩,⟨(R u1 Z408 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2183,Z3246⟩,⟨(R (R Z669 u69 69) u78 78),(R u79 Z1598 79),(R Z2408 u15 15),Z3639⟩,⟨Z957,Z1817,Z2681,Z3992⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4115,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1170 85),(R u56 Z2023 56),(R u92 Z3091 92)⟩,⟨(R u14 Z465 14),Z1447,(R u37 Z2290 37),Z3318⟩,⟨(R u79 Z761 79),(R u37 (R u1 Z1678 1) 37),(R Z2485 u111 111),Z3746⟩,⟨Z1001,(R Z1866 u108 108),(R u56 Z2767 56),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4047,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1064 85),(R u101 Z1901 101),Z2851⟩,⟨⟨(R Z270 u5 5),Z4148,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 Z1239 57),(R u57 Z2070 57),Z3168⟩,⟨(R (R Z534 u12 12) u15 15),(R u32 Z1513 32),(R u14 Z2345 14),Z3427⟩,⟨(R u85 (R u65 Z862 65) 85),(R u114 Z1757 114),(R (R Z2616 u59 59) u179 179),Z3865⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4080,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1104 85),(R u101 Z1938 101),(R u57 Z2924 57)⟩,⟨Z371,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2142 u58 58) u170 170),Z3209⟩,⟨Z558,(R u32 Z1557 32),(R Z2380 u78 78),Z3519⟩,⟨(R u114 Z928 114),Z1798,(R u56 Z2653 56),Z3911⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4101,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1142 21),(R u101 Z1987 101),(R (R u121 Z2945 121) u123 123)⟩,⟨(R u1 Z421 1),Z1381,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3260 u111 111) u123 123)⟩,⟨(R u14 Z683 14),(R u32 Z1609 32),Z2444,Z3645⟩,⟨Z969,Z1825,(R u114 Z2689 114),Z4000⟩⟩,⟨⟨⟨Z174,Z4121,Z174,Z174⟩,(R u56 Z1189 56),Z2029,Z3105⟩,⟨(R u14 Z477 14),(R u21 Z1458 21),(R u101 Z2311 101),Z3322⟩,⟨(R (R u79 Z774 79) u111 111),(R u101 (R u65 Z1704 65) 101),(R Z2511 u50 50),Z3755⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1873 37),(R u114 Z2796 114),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4052,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1069 85),(R u37 Z1907 37),(R Z2856 u120 120)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4153,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u57 Z1251 57),(R u121 Z2093 121),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u14 Z1517 14),(R u14 Z2349 14),Z3488⟩,⟨Z883,Z1770,Z2626,Z3870⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4084,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1108 85),Z1957,(R u57 Z2928 57)⟩,⟨Z386,Z1339,Z2161,Z3227⟩,⟨(R u92 (R u76 Z603 76) 92),Z1566,Z2387,Z3525⟩,⟨Z941,Z1808,Z2657,Z3917⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4105,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1156 85),(R u101 Z2000 101),(R u121 Z2976 121)⟩,⟨(R u65 Z441 65),(R u92 (R u76 Z1423 76) 92),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3293⟩,⟨(R u14 Z691 14),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3661⟩,⟨Z981,(R (R Z1842 u44 44) u164 164),(R u37 (R u21 Z2716 21) 37),Z4011⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4126,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u56 Z1195 56),Z2042,(R u57 Z3117 57)⟩,⟨(R u76 Z488 76),(R u85 Z1487 85),Z2329,Z3327⟩,⟨(R u32 (R u14 Z791 14) 32),Z1727,(R u114 Z2579 114),Z3767⟩,⟨(R u92 Z1029 92),(R u37 Z1879 37),(R Z2803 u120 120),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4038,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1048 21),(R u101 Z1890 101),(R u56 Z2814 56)⟩,⟨⟨Z183,Z4132,Z183,Z183⟩,(R u56 Z1201 56),Z2052,(R u121 Z3138 121)⟩,⟨(R u76 Z501 76),(R u32 Z1501 32),(R u14 Z2336 14),Z3372⟩,⟨(R u79 (R u76 Z810 76) 79),(R u114 Z1750 114),(R u114 Z2591 114),Z3813⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4058,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1078 21),(R u37 Z1913 37),(R u56 Z2875 56)⟩,⟨⟨(R u79 Z334 79),Z4160,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u121 Z1274 121),(R u121 Z2109 121),Z3199⟩,⟨(R u76 Z548 76),Z1544,Z2366,Z3498⟩,⟨(R Z908 u50 50),Z1782,(R Z2641 u123 123),Z3902⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4091,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1128,(R u37 Z1969 37),(R u121 Z2934 121)⟩,⟨Z404,Z1358,Z2168,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z656 79),(R u79 Z1595 79),Z2403,Z3613⟩,⟨Z946,Z1813,(R u114 Z2675 114),Z3986⟩⟩,⟨⟨⟨Z151,Z4112,Z151,Z151⟩,(R u85 Z1167 85),(R u56 Z2019 56),(R u121 (R u114 Z2981 114) 121)⟩,⟨(R u65 Z450 65),(R u92 (R u76 Z1436 76) 92),(R u37 Z2278 37),(R (R Z3315 u96 96) u120 120)⟩,⟨(R u79 Z751 79),(R u37 (R u1 Z1666 1) 37),(R (R Z2482 u108 108) u111 111),Z3670⟩,⟨Z989,Z1850,(R u101 (R u85 Z2745 85) 101),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4043,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1060 85),(R u101 Z1895 101),Z2832⟩,⟨⟨(R u76 Z187 76),Z4138,(R u76 Z187 76),(R u76 Z187 76)⟩,(R (R Z1230 u96 96) u120 120),(R Z2061 u120 120),Z3155⟩,⟨Z528,(R u14 Z1510 14),(R u14 Z2342 14),Z3412⟩,⟨(R u21 (R u1 Z842 1) 21),(R u114 Z1754 114),Z2606,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4063,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1085 21),(R u101 Z1935 101),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨(R u79 Z346 79),Z4167,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1288,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3206⟩,⟨(R u79 Z555 79),(R (R Z1552 u78 78) u96 96),(R Z2377 u78 78),Z3505⟩,⟨(R u114 Z924 114),Z1791,(R Z2646 u123 123),Z3907⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4098,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1133 21),(R u37 Z1974 37),(R u121 Z2942 121)⟩,⟨(R u1 Z414 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2188,Z3252⟩,⟨(R u14 Z674 14),(R u79 Z1599 79),Z2435,Z3641⟩,⟨Z959,Z1818,Z2683,Z3994⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4117,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1171 85),(R u56 Z2025 56),(R u92 Z3093 92)⟩,⟨(R u14 Z466 14),(R u21 Z1449 21),(R Z2299 u173 173),Z3319⟩,⟨(R u79 Z771 79),(R u101 (R u65 Z1692 65) 101),(R (R Z2486 u108 108) u111 111),Z3752⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z1868 u108 108),(R u56 Z2768 56),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4048,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1065 85),(R u101 (R Z1904 u69 69) 101),Z2852⟩,⟨⟨Z285,Z4149,Z285,Z285⟩,(R u57 Z1242 57),(R u57 Z2074 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u32 (R u14 Z1514 14) 32),Z2346,Z3428⟩,⟨(R u85 (R u65 Z868 65) 85),(R u114 Z1758 114),(R (R Z2618 u59 59) u179 179),Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4081,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1105 85),(R u101 Z1939 101),(R u57 Z2925 57)⟩,⟨Z372,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3210⟩,⟨(R u92 (R u76 Z594 76) 92),(R u32 Z1558 32),(R Z2381 u78 78),Z3521⟩,⟨(R u114 Z929 114),Z1799,(R u56 Z2654 56),Z3913⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4102,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1143 21),(R u101 Z1988 101),(R u121 Z2973 121)⟩,⟨(R Z429 u137 137),Z1384,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3262 u111 111) u123 123)⟩,⟨(R u14 Z684 14),(R u32 Z1614 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3647⟩,⟨Z971,Z1831,(R Z2698 u120 120),Z4004⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4122,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u32 Z1190 32),(R u56 Z2030 56),(R u57 Z3106 57)⟩,⟨(R u14 Z478 14),(R u21 Z1461 21),(R u101 Z2320 101),Z3323⟩,⟨(R (R u79 Z775 79) u111 111),Z1712,(R u121 (R u114 Z2516 114) 121),Z3756⟩,⟨(R u92 Z1020 92),(R u37 Z1874 37),(R u114 Z2797 114),Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4053,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1073 85),(R u37 Z1908 37),(R u56 Z2862 56)⟩,⟨⟨Z300,Z4156,Z300,Z300⟩,Z1256,(R u121 Z2096 121),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 (R u76 Z544 76) 79),Z1518,Z2350,Z3489⟩,⟨Z894,Z1771,Z2627,Z3871⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4085,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1109 85),Z1958,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z400,Z1341,(R Z2164 u108 108),Z3231⟩,⟨(R u92 (R u76 Z605 76) 92),Z1571,Z2388,Z3557⟩,⟨Z942,Z1809,(R u56 Z2664 56),Z3981⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4107,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1157 85),(R Z2009 u111 111),(R u121 (R u114 Z2977 114) 121)⟩,⟨(R u65 Z443 65),(R u92 (R u76 Z1428 76) 92),(R (R Z2220 u108 108) u123 123),Z3296⟩,⟨(R (R u14 Z692 14) u142 142),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2475,Z3663⟩,⟨Z982,(R (R Z1843 u44 44) u164 164),(R u37 (R u21 Z2719 21) 37),Z4012⟩⟩,⟨⟨⟨Z179,Z4127,Z179,Z179⟩,(R u32 Z1196 32),Z2044,(R u57 Z3118 57)⟩,⟨(R u76 Z489 76),(R u85 Z1490 85),Z2330,Z3328⟩,⟨(R u14 Z792 14),Z1730,(R u114 Z2586 114),Z3769⟩,⟨(R u92 Z1035 92),(R u37 Z1882 37),Z2806,Z4033⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
