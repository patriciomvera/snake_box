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
private def s2601304 : Store4 := (node (node (node (node (node (lf 57349) (lf 1450033) (lf 51682885648454) (lf 3178833)) (node (lf 3020038157) (lf 8389107757) (lf 140752589553824) (lf 116559507521576)) (node (lf 14429642887) (lf 98530627489893313900199942) (lf 7449976881) (lf 123159530176596)) (node (lf 56628003282983) (lf 15906480325) (lf 3187075) (lf 56628003282983))) (node (node (lf 1089541) (lf 3557187603) (lf 6510321755) (lf 3211631)) (node (lf 2951695242168969035784) (lf 69823216705591) (lf 1071984270166769830) (lf 126455917625396)) (node (lf 4093911067) (lf 1646665) (lf 2040023) (lf 15772418144)) (node (lf 468396903785332744) (lf 14027448463) (lf 3211535) (lf 468396903785332744))) (node (node (lf 1105927) (lf 34088551858198) (lf 139103322218715) (lf 116557896908816)) (node (lf 10403094675) (lf 1597507) (lf 16712016073) (lf 138550679928886)) (node (lf 104464343318670) (lf 1044949476249731208) (lf 114248139091603012690067514) (lf 139654620758136)) (node (lf 1925295) (lf 6510223377) (lf 3211559) (lf 1925295))) (node (node (lf 9740061023700435124228) (lf 4228341811) (lf 69825364418639) (lf 13423108168)) (node (lf 14295408773) (lf 14295834821) (lf 16980484269) (lf 16643981379)) (node (lf 1368227) (lf 1794243) (lf 69827243532351) (lf 1368227)) (node (lf 12684992653) (lf 5839151123) (lf 3178821) (lf 12684992653)))) (node (node (node (lf 548871) (lf 3288703017) (lf 14430027926) (lf 3244383)) (node (lf 1171471) (lf 8389107765) (lf 15839592612) (lf 11275165736)) (node (lf 14429905047) (lf 127007486189767) (lf 60480388137008) (lf 136353669906516)) (node (lf 56628540203047) (lf 1695823) (lf 3252619) (lf 56628540203047))) (node (node (lf 2483200005) (lf 1482805) (lf 53332555767885) (lf 3162491)) (node (lf 7674638247921714299016) (lf 17114325175) (lf 7047274537) (lf 138550545711156)) (node (lf 4093911061) (lf 44535120437257) (lf 2089143) (lf 15435915366)) (node (lf 385069) (lf 1712209) (lf 3211543) (lf 385069))) (node (node (lf 4764917767) (lf 1499317) (lf 139103322218701) (lf 15771762704)) (node (lf 3556941843) (lf 811075) (lf 893035) (lf 14227767363)) (node (lf 270353) (lf 647235) (lf 68727664902204) (lf 270353)) (node (lf 1417261) (lf 123709085573265) (lf 3326247) (lf 1417261))) (node (node (lf 110510650499207) (lf 12685107355) (lf 1843297) (lf 15436374118)) (node (lf 1237015) (lf 117111747289221) (lf 8523735143) (lf 17046683715)) (node (lf 29140078338053) (lf 5436448837) (lf 69827176415294) (lf 29140078338053)) (node (lf 4228259887) (lf 50583239802900) (lf 3162439) (lf 4228259887)))) (node (node (node (lf 1335429) (lf 3288670225) (lf 6376087635) (lf 3342687)) (node (lf 11745239183) (lf 103916332548268) (lf 1892455) (lf 139649252048936)) (node (lf 1220745) (lf 127007083520135) (lf 1007699) (lf 126458199326806)) (node (lf 88859811120685952352403462) (lf 6375989319) (lf 3326211) (lf 88859811120685952352403462))) (node (node (lf 11074084997) (lf 32988905898004) (lf 6510321741) (lf 3277179)) (node (lf 1204243) (lf 4228259873) (lf 8121032777) (lf 109963377180726)) (node (lf 6241624077) (lf 468418346611163144) (lf 2039929) (lf 139653412798566)) (node (lf 876591) (lf 53331750412305) (lf 3326231) (lf 876591))) (node (node (lf 13355786375) (lf 16711590057) (lf 1135030266232520908) (lf 11274616867)) (node (lf 5704425477) (lf 46734412161093) (lf 1941739) (lf 15033172035)) (node (lf 1843361) (lf 12175328519692063703106) (lf 139104127525053) (lf 1843361)) (node (lf 4094009381) (lf 123709085524113) (lf 3260715) (lf 4094009381))) (node (node (lf 92918464454789) (lf 499771) (lf 53332622934096) (lf 16644333688)) (node (lf 1252047976952643590) (lf 1630279) (lf 8523735087) (lf 123158724870216)) (node (lf 12148088997) (lf 7315497029) (lf 141304359002361) (lf 12148088997)) (node (lf 7449468967) (lf 14765695172) (lf 3293511) (lf 7449468967)))) (node (node (node (lf 1597575) (lf 97318390276241) (lf 14765744282) (lf 3309923)) (node (lf 927837190414786694) (lf 8523341883) (lf 495453140528414790) (lf 109963242962996)) (node (lf 12550627475) (lf 7896134315035445444742) (lf 679987) (lf 138552827412566)) (node (lf 1384489) (lf 7449731087) (lf 3326217) (lf 1384489))) (node (node (lf 11074183301) (lf 34638307680279) (lf 8389369941) (lf 98965710602256)) (node (lf 3422740499) (lf 4161241120) (lf 16712016103) (lf 126456051843126)) (node (lf 414364152811913228) (lf 1044949476249747652) (lf 8389615707) (lf 16913358972)) (node (lf 1532077) (lf 53331750395921) (lf 3227941) (lf 1532077))) (node (node (lf 1122313) (lf 1531963) (lf 53332690001999) (lf 12215148598)) (node (lf 12147925139) (lf 11953832472922519257092) (lf 8389500973) (lf 876611)) (node (lf 319523) (lf 1925325) (lf 139104060407996) (lf 319523)) (node (lf 12685025453) (lf 5839167571) (lf 3309875) (lf 12685025453))) (node (node (lf 11342585993) (lf 4094074925) (lf 140752589652176) (lf 100066832859176)) (node (lf 1237127) (lf 56630687899719) (lf 140203773255855) (lf 136352864600136)) (node (lf 6641602578041397330052) (lf 14832771277) (lf 141304291885304) (lf 6641602578041397330052)) (node (lf 12819243183) (lf 120960574849172) (lf 3244363) (lf 12819243183))))) (node (node (node (node (lf 155653) (lf 3288719401) (lf 51682885648406) (lf 3211601)) (node (lf 9887797121270329483268) (lf 1024061) (lf 1153045214430625952) (lf 117659019165736)) (node (lf 14429905047) (lf 98531217785703672605851654) (lf 7315726385) (lf 126458065109076)) (node (lf 30239321546759) (lf 13758931085) (lf 3195139) (lf 30239321546759))) (node (node (lf 1409359877) (lf 3959873587) (lf 68725718605909) (lf 3285391)) (node (lf 114908697059465) (lf 69823216672815) (lf 1908841) (lf 12080472116)) (node (lf 6241394715) (lf 44535120453701) (lf 2039991) (lf 136354475212896)) (node (lf 468400752277372936) (lf 13893165199) (lf 3178773) (lf 468400752277372936))) (node (node (lf 1543577607) (lf 30239925518358) (lf 139103053766869) (lf 117657408552976)) (node (lf 10403111059) (lf 565315) (lf 15638012073) (lf 139650191573046)) (node (lf 104464343285902) (lf 647245) (lf 2072701) (lf 139654889193596)) (node (lf 1532067) (lf 101553310987325458780586000) (lf 3227943) (lf 1532067))) (node (node (lf 9740205138888510980100) (lf 4228341787) (lf 12913153249393756520526) (lf 14228414548)) (node (lf 14295670933) (lf 117111478853765) (lf 15906480301) (lf 16644595832)) (node (lf 1351717) (lf 1925339) (lf 69826438225983) (lf 1351717)) (node (lf 15906349229) (lf 1744981) (lf 3227973) (lf 15906349229)))) (node (node (node (lf 548883) (lf 3288703017) (lf 1794139) (lf 3277151)) (node (lf 1216014781417381894) (lf 8389107757) (lf 129757942939812) (lf 15771959336)) (node (lf 1237141) (lf 113812943986823) (lf 60480119504944) (lf 138552693194836)) (node (lf 56628540137479) (lf 5436465223) (lf 3260675) (lf 56628540137479))) (node (node (lf 4630683653) (lf 32988906012708) (lf 68725987057749) (lf 3187075)) (node (lf 7674638256168252850316) (lf 17114325167) (lf 66527500755017) (lf 139650057355316)) (node (lf 6241394709) (lf 468418346611163204) (lf 1892567) (lf 15772467302)) (node (lf 483373) (lf 53331750412361) (lf 3227927) (lf 483373))) (node (node (lf 4765048839) (lf 1499305) (lf 139103053717709) (lf 136349106503696)) (node (lf 5704425491) (lf 1614019) (lf 909419) (lf 14228676692)) (node (lf 794657) (lf 745551) (lf 68727664771132) (lf 794657)) (node (lf 3288703013) (lf 123709085556937) (lf 3162411) (lf 3288703013))) (node (node (lf 11342520455) (lf 12819325083) (lf 53332690051153) (lf 1335403)) (node (lf 47832446984211) (lf 13758931077) (lf 7449927759) (lf 17047249022)) (node (lf 10773096719422698307588) (lf 6241787981) (lf 69826371108926) (lf 10773096719422698307588)) (node (lf 7449485359) (lf 46734747664404) (lf 3211591) (lf 7449485359)))) (node (node (node (lf 1597573) (lf 401449) (lf 8255168603) (lf 3162467)) (node (lf 13892722831) (lf 138551150198956) (lf 61029942616135) (lf 100067638165556)) (node (lf 87970997764232) (lf 127008023109831) (lf 1007667) (lf 14362173526)) (node (lf 96218610196615) (lf 7449731143) (lf 3350935) (lf 96218610196615))) (node (node (lf 13221568645) (lf 103366241058964) (lf 8389402717) (lf 3309947)) (node (lf 1543675923) (lf 4094042145) (lf 8121032745) (lf 116560447045686)) (node (lf 270233571573268492) (lf 468418346611146760) (lf 2040041) (lf 16643981419)) (node (lf 10994736881380318609442) (lf 53331750395977) (lf 3244315) (lf 10994736881380318609442))) (node (node (lf 13355835527) (lf 2039989) (lf 1135030266232471756) (lf 11275624488)) (node (lf 5704687637) (lf 42336097181701) (lf 1958123) (lf 15033983072)) (node (lf 15100813457) (lf 1695949) (lf 140754468831452) (lf 15100813457)) (node (lf 7315234853) (lf 1008921229322191048) (lf 3309867) (lf 7315234853))) (node (node (lf 110510650499205) (lf 8389107771) (lf 53332622934048) (lf 16912769148)) (node (lf 1237139) (lf 47834058006599) (lf 69826438291535) (lf 126457259802696)) (node (lf 11342749829) (lf 5167947789) (lf 141304359002337) (lf 11342749829)) (node (lf 4228243471) (lf 14765695124) (lf 3342663) (lf 4228243471)))) (node (node (node (lf 1335443) (lf 97318457409704) (lf 1810525) (lf 3342691)) (node (lf 44533509398541) (lf 4228309039) (lf 495453140528414758) (lf 116560312827956)) (node (lf 14698111123) (lf 8486430125394151096454) (lf 67076786634802) (lf 139652339056726)) (node (lf 26940786663461) (lf 4058707078566841466894) (lf 3178765) (lf 26940786663461))) (node (node (lf 13221666949) (lf 30239992635415) (lf 8389369933) (lf 100065222246416)) (node (lf 5570224147) (lf 34088887386144) (lf 15638257865) (lf 12214689846)) (node (lf 10805797015) (lf 936859236700815496) (lf 8389615675) (lf 17046683755)) (node (lf 1925293) (lf 6510223433) (lf 3309861) (lf 1925293))) (node (node (lf 40134925950983) (lf 4228358203) (lf 69825498701911) (lf 548899)) (node (lf 14295408787) (lf 11953868503918561476612) (lf 7315497005) (lf 1925187)) (node (lf 417827) (lf 1695939) (lf 1153060608667254972) (lf 417827)) (node (lf 11879686285) (lf 6107603027) (lf 3162431) (lf 11879686285))) (node (node (lf 13490069641) (lf 499765) (lf 123709823778976) (lf 11274838056)) (node (lf 1499287) (lf 47833655336967) (lf 1076488969238724782) (lf 138551887888456)) (node (lf 1368103) (lf 15906513101) (lf 141304291852512) (lf 1368103)) (node (lf 16040468655) (lf 1761367) (lf 3260747) (lf 16040468655))))) (node (node (node (node (lf 548869) (lf 3288719401) (lf 47834259308566) (lf 3277149)) (node (lf 95117487743109) (lf 4094074925) (lf 13060772241828601151522) (lf 123156577386536)) (node (lf 12282159239) (lf 98531217821735768159698950) (lf 7315529777) (lf 14227955796)) (node (lf 56628540153895) (lf 14832738445) (lf 3219847) (lf 56628540153895))) (node (node (lf 2483101701) (lf 3691405331) (lf 6241869909) (lf 3309935)) (node (lf 6493974569610265067656) (lf 11732696719070832541742) (lf 8121032807) (lf 15772057652)) (node (lf 4093861909) (lf 40136939708425) (lf 2089191) (lf 138553498501216)) (node (lf 468400752277356552) (lf 16040714383) (lf 3277077) (lf 468400752277356552))) (node (node (lf 4764803079) (lf 34088551759894) (lf 123709890928845) (lf 123154966773776)) (node (lf 84672462880915) (lf 581699) (lf 1117020816129196200) (lf 13422362691)) (node (lf 104463940632718) (lf 630851) (lf 68727731888189) (lf 104463940632718)) (node (lf 1925307) (lf 123709085573321) (lf 3260711) (lf 1925307))) (node (node (lf 9731907719) (lf 4501284810151336230938) (lf 12913288357932669026382) (lf 14362632278)) (node (lf 117110136283269) (lf 13490495621) (lf 1135037413930401964) (lf 16912449603)) (node (lf 29140078370853) (lf 1053962173398220994) (lf 69827176546398) (lf 29140078370853)) (node (lf 15906218125) (lf 51132995510293) (lf 3293509) (lf 15906218125)))) (node (node (node (lf 9518817198302440767492) (lf 3288702993) (lf 6376104027) (lf 3293535)) (node (lf 9731956871) (lf 139100906021045) (lf 15570862244) (lf 136350717116456)) (node (lf 1237129) (lf 127008023060679) (lf 59380607877168) (lf 139652204838996)) (node (lf 88858040197222780681601030) (lf 6376005711) (lf 3293443) (lf 88858040197222780681601030))) (node (node (lf 4630814725) (lf 32988906012692) (lf 6510321749) (lf 3195259)) (node (lf 7674638256168252850312) (lf 1144019321196298414) (lf 66527500754985) (lf 12214362166)) (node (lf 6241624097) (lf 360328107062231048) (lf 1892535) (lf 136354877866086)) (node (lf 876589) (lf 5436465225) (lf 3277079) (lf 876589))) (node (node (lf 9597689991) (lf 2039991) (lf 1008927827197329612) (lf 138548129792016)) (node (lf 46732801122323) (lf 1630403) (lf 876643) (lf 14362001475)) (node (lf 6509830161) (lf 745539) (lf 68726725247036) (lf 6509830161)) (node (lf 4094042157) (lf 114912724066449) (lf 3195179) (lf 4094042157))) (node (node (lf 13490004103) (lf 1548349) (lf 53332690051105) (lf 1925283)) (node (lf 47832446984199) (lf 14295801989) (lf 7449927727) (lf 116561655005256)) (node (lf 10773132750418740527108) (lf 7315529805) (lf 141304358887615) (lf 10773132750418740527108)) (node (lf 4228243495) (lf 414377900465750036) (lf 3227975) (lf 4228243495)))) (node (node (node (lf 1204359) (lf 3288670225) (lf 4501428942933745877018) (lf 3195235)) (node (lf 11745222791) (lf 1564735) (lf 61029808365639) (lf 12080144436)) (node (lf 1269787) (lf 118211393151111) (lf 811091) (lf 15772336214)) (node (lf 127004935774343) (lf 5302181903) (lf 3178761) (lf 127004935774343))) (node (node (lf 10000375941) (lf 1499191) (lf 68725718556749) (lf 10939924496)) (node (lf 3422724115) (lf 34088887386144) (lf 7047028777) (lf 117659958689846)) (node (lf 414348759649124364) (lf 114912455614661) (lf 17249018089) (lf 16644923512)) (node (lf 1433773) (lf 5436448841) (lf 3178789) (lf 1433773))) (node (node (lf 13355901063) (lf 2039977) (lf 53332690034775) (lf 12080021539)) (node (lf 46732801122309) (lf 46734143692805) (lf 1941613) (lf 15435874371)) (node (lf 15100813457) (lf 1679555) (lf 140754468831420) (lf 15100813457)) (node (lf 7315365933) (lf 941365585509941392) (lf 3326251) (lf 7315365933))) (node (node (lf 11342520453) (lf 68723570860085) (lf 53332622835744) (lf 17046986878)) (node (lf 12282159251) (lf 56630151028807) (lf 69826438291503) (lf 13422649416)) (node (lf 12148121765) (lf 7315628109) (lf 141304358969569) (lf 12148121765)) (node (lf 7449600047) (lf 14295793812) (lf 3162443) (lf 7449600047)))) (node (node (node (lf 1597587) (lf 3691421747) (lf 53332555817045) (lf 3309933)) (node (lf 44532435656713) (lf 8523341879) (lf 468430992672604198) (lf 117659824472116)) (node (lf 14698373275) (lf 8486466154191170060422) (lf 2089209) (lf 126458870415456)) (node (lf 22542605918217) (lf 14027448519) (lf 3293453) (lf 22542605918217))) (node (node (lf 13221798021) (lf 34638307581975) (lf 105181121531399715726983244) (lf 9664225296)) (node (lf 3025491222364862709779) (lf 4161142816) (lf 15638257833) (lf 15772074038)) (node (lf 87971266216078) (lf 1044945627757707400) (lf 8523833435) (lf 17047576702)) (node (lf 1433763) (lf 53331750363153) (lf 3326245) (lf 1433763))) (node (node (lf 40134925950981) (lf 4094124083) (lf 69825498701903) (lf 1335363)) (node (lf 117110136283283) (lf 117111747322053) (lf 13429788191944845393964) (lf 1597547)) (node (lf 811043) (lf 1794255) (lf 2089087) (lf 811043)) (node (lf 12684992677) (lf 5704933395) (lf 3277119) (lf 12684992677))) (node (node (lf 110512261177481) (lf 8389107765) (lf 140752589652128) (lf 13087604776)) (node (lf 1761431) (lf 56630687948871) (lf 1144045712696787118) (lf 139651399532616)) (node (lf 30239724216359) (lf 14027432077) (lf 141304157634784) (lf 30239724216359)) (node (lf 12819226767) (lf 52232641470487) (lf 3293515) (lf 12819226767))))) (node (node (node (node (lf 155655) (lf 401455) (lf 51682885550102) (lf 3211615)) (node (lf 112161729912964) (lf 68723570810925) (lf 15839592644) (lf 126455112319016)) (node (lf 14429642887) (lf 118211393167559) (lf 60480388137040) (lf 15772319828)) (node (lf 56627600613383) (lf 15906480269) (lf 3227907) (lf 56627600613383))) (node (node (lf 4630585349) (lf 92484965266054652776169490) (lf 8389369947) (lf 3252619)) (node (lf 7674566190327676371080) (lf 17114325179) (lf 7047274569) (lf 136351522422836)) (node (lf 6241624091) (lf 44535120453641) (lf 2089175) (lf 139653010145376)) (node (lf 8560081976655523119240) (lf 1071971074416623758) (lf 3293461) (lf 8560081976655523119240))) (node (node (lf 2617434119) (lf 12819292327) (lf 139103322218709) (lf 126453501706256)) (node (lf 1220629) (lf 680003) (lf 1925227) (lf 13423370312)) (node (lf 1318945) (lf 745549) (lf 68727664902236) (lf 1318945)) (node (lf 1053944579064430754) (lf 114912858284177) (lf 3309863) (lf 1053944579064430754))) (node (node (lf 92918464454791) (lf 12819341499) (lf 12913288357382577635406) (lf 15033720928)) (node (lf 954862087049461892) (lf 14295867589) (lf 1957999) (lf 16913031292)) (node (lf 29139809902597) (lf 1679437) (lf 69827176546366) (lf 29139809902597)) (node (lf 3288719399) (lf 50583239802948) (lf 3342661) (lf 3288719399)))) (node (node (node (lf 1106053) (lf 401453) (lf 8255152219) (lf 3318163)) (node (lf 113809185431687) (lf 139100905971885) (lf 15839297700) (lf 138549740404776)) (node (lf 1319061) (lf 118210990497927) (lf 1007715) (lf 123159664394326)) (node (lf 88859811084653856798556166) (lf 7449747535) (lf 3318163) (lf 88859811084653856798556166))) (node (node (lf 10000343173) (lf 29140413874196) (lf 68725987057741) (lf 3219847)) (node (lf 7674638256168252833928) (lf 4228358193) (lf 57731273269289) (lf 13087719478)) (node (lf 6241624085) (lf 468414498119122952) (lf 1761463) (lf 138553901154406)) (node (lf 483375) (lf 6510223439) (lf 3293463) (lf 483375))) (node (node (lf 10134560903) (lf 1482921) (lf 1135030266232520916) (lf 139647641436176)) (node (lf 3556941829) (lf 1613893) (lf 1007723) (lf 14362894422)) (node (lf 1319057) (lf 876635) (lf 141304224653533) (lf 1319057)) (node (lf 7315267629) (lf 123709085556881) (lf 3244331) (lf 7315267629))) (node (node (lf 9731907717) (lf 4094124085) (lf 53332689952801) (lf 16643981347)) (node (lf 1252030384766599174) (lf 7822338331541218279556) (lf 8523735119) (lf 117661166649416)) (node (lf 95119098552453) (lf 6241755205) (lf 140754603065534) (lf 95119098552453)) (node (lf 3154436111) (lf 50583239688212) (lf 3260743) (lf 3154436111)))) (node (node (node (lf 1335431) (lf 401425) (lf 14832853147) (lf 3228003)) (node (lf 13892706439) (lf 4228341815) (lf 61029808136231) (lf 13087703092)) (node (lf 1270064576834265106) (lf 8486466157489772093634) (lf 811059) (lf 136353804124246)) (node (lf 8486322024707362447522) (lf 7449862223) (lf 3211529) (lf 8486322024707362447522))) (node (node (lf 13221601413) (lf 34638307680295) (lf 6241820749) (lf 92368640737296)) (node (lf 1812127763) (lf 4161241136) (lf 66527500509225) (lf 123157516910646)) (node (lf 414364153214615564) (lf 128107132035271) (lf 8523849851) (lf 16912449643)) (node (lf 1417379) (lf 6510223437) (lf 3195173) (lf 1417379))) (node (node (lf 7305658333200028598407) (lf 136351657132200) (lf 69825498701915) (lf 12080930868)) (node (lf 10182981059645083369476) (lf 46734412128261) (lf 8389501005) (lf 15436636262)) (node (lf 303139) (lf 1794253) (lf 140754468700348) (lf 303139)) (node (lf 7315234829) (lf 1008921229322190992) (lf 3227955) (lf 7315234829))) (node (node (lf 13490004101) (lf 8389107771) (lf 53332488618016) (lf 98967321215016)) (node (lf 14429642899) (lf 43435608825863) (lf 110621361574202983892762670) (lf 15772221512)) (node (lf 12148056197) (lf 14027432133) (lf 141304224751841) (lf 12148056197)) (node (lf 4058562945784431820814) (lf 120960574849172) (lf 3195211) (lf 4058562945784431820814)))) (node (node (node (lf 873787397950718084) (lf 3959857203) (lf 68725987057755) (lf 3342701)) (node (lf 2951695242168969052168) (lf 8523341871) (lf 495453140528185382) (lf 123157382692916)) (node (lf 119859250946194) (lf 8486466157489704943750) (lf 2040039) (lf 15033262176)) (node (lf 468400752277372964) (lf 16040730831) (lf 3326221) (lf 468400752277372964))) (node (node (lf 7231862348606289805445) (lf 34088551858214) (lf 123709890978005) (lf 13087408144)) (node (lf 10134659219) (lf 4026925088) (lf 128108608430249) (lf 136351656640566)) (node (lf 104464343318678) (lf 1044949476249747592) (lf 8523833403) (lf 138555109113976)) (node (lf 1532079) (lf 5436416017) (lf 3162407) (lf 1532079))) (node (node (lf 40134926016521) (lf 8254890043) (lf 69825364451415) (lf 1597603)) (node (lf 12147925125) (lf 13758963909) (lf 16980484301) (lf 1925315)) (node (lf 1351843) (lf 1925327) (lf 69827243663455) (lf 1351843)) (node (lf 15906218149) (lf 6107619411) (lf 3350935) (lf 15906218149))) (node (node (lf 13490266249) (lf 499757) (lf 1153045214430625952) (lf 109962437656616)) (node (lf 12282159239) (lf 56630687883271) (lf 7449976913) (lf 117661971955796)) (node (lf 25841275035655) (lf 14832738501) (lf 3162371) (lf 25841275035655)) (node (lf 16040452239) (lf 52232641372183) (lf 3342667) (lf 16040452239))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10022a0c4cf0a81 0x129435c474585f2 0x1d2629b85688e8f 0x15a23a5c3d90805) (w 0x145c121474d8a22 0xbe4203474f893a 0xa8c0be823e8ea3 0x16d42e7816b0366)) (q (w 0x15fc2c385810b12 0x13a42b34753801a 0x1d5e28982408eab 0x9023acc5190805) (w 0xf641f4475b843a 0x3cc07c801e8ebb 0x1d8618384088ebf 0x39607282e307e9))) (q (q (w 0xfca2e2c6230b89 0xf64200476381c6 0x1d9e31785f68ecb 0x1da612782530d19) (w 0x1dae2b9828f0aad 0x142a3b6c2ab038d 0x14442b2476f894a 0xb741f847718802)) (q (w 0x19dc12a86a685bb 0xc3c20447738ed2 0x1dde14e85688eeb 0x3ba3bcc5730aad) (w 0x16a4078477b8b52 0x7cc0f7823e8efb 0x7ce10e822e83df 0x1dfe20d84d50ab1)))) (q (q (q (w 0x14743c0c5210e35 0x1a0407186768f07 0x1a9c07187088f0b 0x163e2c785ae8f0f) (w 0x17f22d7c4e90edd 0x6cc1a885d30c1e 0xe541cc87708f13 0x106c1368556872b)) (q (w 0x6cc2c985d48733 0x16ae31385aa8bab 0x1dc633b824b0d25 0x1dc412782490cf1) (w 0x16c62c985b08ee3 0x1b8e33886e3003d 0x1e2e344824b0d75 0x1e3612582550d7d))) (q (q (w 0x15a23c7c3d907d5 0x14641f547918a7a 0x174e2e981b28f27 0x11f23cac1510901) (w 0x1d342014797882e 0x1994367875e8f33 0x198c3af479b81fa 0xa242a5475f8d96)) (q (w 0xfd23cfc4330f3b 0x1ec08947a185c2 0x1e9610982be8f47 0x1e9e14e82130579) (w 0x152a3d4c147057d 0xdec24347ab8a6e 0x934129869286f7 0x1ebe14e823e8f5b))))) (q (q (q (q (w 0x8aa3d8c27d0f55 0x18ac2e547b3843a 0x1ede170848c8f6b 0x20c0d987b50b35) (w 0x1ed6144822a8b37 0x8b23dcc5130a95 0x116c20047bb8a32 0x1efe1dd84748f7b)) (q (w 0x12223e0c2cf0655 0x144c3bb47c382c6 0x1f1e13d82be8f8b 0x161a3e4c21d047d) (w 0x1f2e00685cf0c4e 0x13543e6c2cf090d 0x12340ef84e48f9f 0xa3c0e341df890e))) (q (q (w 0xb40d0428d851a 0x160c2c2877a851f 0xa5411f4585801a 0x1f4e21984768fa3) (w 0xcb20a2c11f0289 0x135424347d580b2 0x1f661ec87bc8faf 0x121a3edc2cf07cd)) (q (w 0x137c24447dd89be 0x1f860b884888fbf 0xab23f1c14b08ed 0x1f960a1813d04d6) (w 0x152a2c8c5930b21 0x1f341f345938506 0x16042f082d88f9b 0x1fa61a885f50fcf)))) (q (q (q (w 0x1f223f5c5370a8d 0x34c1f447ed853a 0x8fa3f8c42d0fdf 0xef423b47f38a26) (w 0x1fde1dd84768feb 0xcc23fcc27d057d 0x90a3fdc4b50776 0x13642a447fd843a)) (q (w 0x200628085488fff 0x32401c3c108e9 0x151a2c3c5890b0e 0x1f2c0d9458986e2) (w 0x2016289822c8f97 0x9f4403c21d0459 0x202e1dd832a9013 0xd422e7c5cf0365))) (q (q (w 0x14442a545f98bf2 0x15a2407c3e7101b 0x10a41f348118a26 0x16042bf800c9027) (w 0x343f3857e8b03 0x1f9e21684728aff 0x1fc240ac3d90809 0x106c1f9481787b2)) (q (w 0xbb42464819818e 0x207628c84049037 0x90a40fc7b90459 0x14dc3cf482181d2) (w 0x208e17683f68f3f 0x1a42412c2e107e1 0xaf2413c68308b6 0x20ae14e88298296)))))) (q (q (q (q (q (w 0x10b43ae482d8426 0x2ac0378086905f 0x20ce0a78831815a 0x152241ac0d30459) (w 0xafa41bc4d9050e 0x3a420248398422 0xd443b386069077 0xaee10b82ba8ecf)) (q (w 0xafa41ec2170c75 0x52c3fc483f842e 0x53423b48418426 0x58c11848438782) (w 0x10e42a54845891a 0x10e43ae48478512 0x1262425c0d31093 0x213e202884d8a2a))) (q (q (w 0x1592428c43907d1 0x13d43c4485389d2 0x145424e485589e6 0x21660c2849e90af) (w 0x120a42dc50f0931 0x1592241c4490796 0x3841f9485d8a6e 0x218620d83f890bf)) (q (w 0x17c431c3bf0665 0x219e42b840490cb 0x1bca434c4390f55 0x1c0a435c4b7095a) (w 0x38c1fa486d89d2 0x21c6274885c90df 0xcca2c8c5910019 0xbe4202487380be)))) (q (q (q (w 0x21de274850a90eb 0x13a42844879877e 0x21f622383f290f7 0x159a43fc0d310a1) (w 0xa0c36048818a6e 0x2216141872e9107 0xc7a0cbc161032d 0x134c27d431f859a)) (q (w 0xc5e166831689f7 0xc6218dc2cd0635 0xb2c1774319859a 0xc76166831c85df) (w 0x139227ec4d309f9 0x57c0bc44e589a2 0x137626484dc82f3 0x6420c6c1590319))) (q (q (w 0x5640c7419182b2 0x89e0ad8226831f 0xb6216dc2c305b5 0xb1418042d98586) (w 0xc1616283048603 0x13da181c2c50605 0x133424244f78996 0x5ae0ab816a890b)) (q (w 0xe520b6c15702d9 0x132c42a439588c2 0x21e6253887890ab 0x323a9c1570ea5) (w 0x160c006458d8b1a 0x362c5800c8b07 0x6ca2c5c5cb0365 0x17440d945cb8b9a))))) (q (q (q (q (w 0x17362eb82268367 0xd42113c5d9044d 0x17dc1a845d18bea 0x17662fd83508baf) (w 0xd422fac5fd06a1 0x185c24243518bfe 0x17ee30d84848bef 0x12122fec6150909)) (q (w 0x184c24245ff8c32 0x184e3188540890b 0x150230ac62d0a81 0x18a42a046178c66) (w 0x176e31585da8a83 0x17a22dfc62b0b7d 0x18ac2c545e98c56 0x174631585d08b17))) (q (q (w 0x1502242c62b0909 0x18bc2db45418c56 0x160e31785828b6f 0x175a2e5c62f0b95) (w 0x18bc2fe45d78c5e 0x185631786148bfb 0x170a2dcc6270b71 0x189c2f145c38c4e)) (q (w 0x17b631385ec8bc7 0x17da2e6c6270b99 0x188c2f745f78c4e 0x36311800c8bdf) (w 0x17620d9c6230365 0x183c2ce45d98c46 0x169e30785a68b3b 0x17c22f2c60f0bc9)))) (q (q (q (w 0x183c30645f18c1e 0x1636307858c8c1b 0x16f22fac60f0be9 0x177c2e445bd8bbe) (w 0x16662ef85988b93 0x7a2cfc5df0b3d 0xd6c00f45df8dbe 0xb2e165801e86b7)) (q (w 0x7a307c6dd003d 0xb3400f42c18582 0xd561aa801e859b 0x7a1b0c361003d) (w 0x1b1c00f46198cfa 0x188e365801e8c37 0x7a313c6e7003d 0x1b3c00f46298dd6))) (q (q (w 0x18b6357801e8c57 0x7a317c6d7003d 0x1a5c00f46318da6 0x7e31f801e8c67) (w 0xd9200ec01d06c9 0x4c1b2463f8cbe 0x6600c83648027 0x177a1b2c66d0c7d)) (q (w 0x19ac30745df8cda 0xb0632e82c08c1f 0x17fa2fdc15d0bf5 0x57424245ff82ba) (w 0x17f60ae85fc890b 0x18620aec15d0bed 0x198430d45f78ca6 0x186e33186228c33))))))) (q (q (q (q (q (q (w 0x18a2311c6730c4d 0x199431546278cea 0x18ae32c862c8c53 0x18c2316c6690c5d) (w 0x195c319462f8cce 0x7e31a801e8c63 0x1f2a319c4b510c9 0x8b40b38221043e)) (q (w 0x7437146358462 0x18fe39a80130032 0x3d607f80f50dc5 0x17da07fc0d307d5) (w 0x1a8232fc0db01c2 0x1a82330c69905f2 0x85c15e466d89d2 0x1a5e13682be8cfb))) (q (q (w 0x8b2357c3bb0665 0x61c3e546c78f26 0x115c3c846cb8302 0xebc1db83508d9f) (w 0x11dc3bf850c8da7 0x132426585088daf 0x5640ab819e8dbb 0x17d430e84dc82b3)) (q (w 0x1b7e11282408c3b 0xf9a373c0c707d5 0x115c23946eb883a 0x1e460c8819e8eff) (w 0x8ca432c5190481 0x2340a1488782c6 0x222e04682ca9113 0x21a3bfc4210efd)))) (q (q (q (w 0x61424e488d8706 0x2246185833a911f 0x90a16ec44b05b9 0x106c1f448938306) (w 0x225e26a8506912b 0x11da44cc4e90931 0x132c283489b876e 0x41c3ba489d8992)) (q (w 0x133c2a48736913f 0x31c1f948a18992 0x229626785469147 0x152a453c2230a35) (w 0x9de13b88a98a76 0x22ae0f481eb0acd 0x22b616382c307cd 0x22be26784cb0acd))) (q (q (w 0x7a40f387f31155 0x22c628b849c8fe7 0x22ce0f481e70489 0x1532452c4c91149) (w 0x12424e48b5839a 0x132c2b248b7808e 0x14fc2b448b9899e 0x13542a948bb8532)) (q (w 0x11d41c78564917b 0xa40d048bf88ba 0x22d60e788b49183 0x1022461c0e90811) (w 0x14fc2b348c585e2 0xfd41bf8450918f 0x232e00e82cc9193 0x152a466c2810f95))))) (q (q (q (q (w 0x8242e948cf8a72 0xa7c15e48d18406 0x4c00c862891a7 0xa9246ac715003a) (w 0x49420a45dd8bba 0x235e1ed83e6824b 0x23123e2c7c50481 0xd7422848d981d2)) (q (w 0x2376167832e91b7 0x11ca0bfc17f0345 0x10cc2c948df8866 0x117422b85f491c3) (w 0x117422b85f891c7 0x1bae1ed86ea88af 0x232e183830f1195 0xcfa472c281057d))) (q (q (w 0xa743e2406980d2 0x239e06e83f48f8b 0x11d2474c185033d 0x23ae1d5832b0722) (w 0xc02476c8ad0d91 0x62411f43018096 0x62c12148ef8536 0xe3c1c5849891e3)) (q (w 0xb0c19586c491e7 0x9f42a448f5858a 0x114c1ab844e91ef 0x114e1de8474889f) (w 0x1f9a47cc0ed031d 0xf1424048fb8296 0x4f40fe809891fb 0x23fe1e281fd827e)))) (q (q (q (w 0x21a480c35d03f9 0x2b40ed8035070a 0x3e42fb4035814e 0x111c1fc438581e6) (w 0x2416134811e9207 0x15aa483c4e10aa9 0x12ac343490989d2 0xe4c181490b8cfe)) (q (w 0x215e42b8744921b 0x1592487c2e107f1 0xe541cd491189de 0xe6e27782f3072b) (w 0x11ca423c537108d 0xafa489c41f08aa 0xfa245ac281116a 0x90a208c40d0822))) (q (q (w 0xa0c4344915830a 0x245e21588ac90d3 0x1b22196c3a90659 0xa7433e491987d6) (w 0x247606082c09237 0x105c48fc3f310be 0x248e0a8847c9243 0x146a400c8010acd)) (q (w 0xb241638925843a 0x1a52494c537124f 0x24a6494892b84a6 0x248a496c2830f55) (w 0xb143ec86d10aee 0x24c622d88fa925f 0x21a43728417125d 0x24bc49086c8925f)))))) (q (q (q (q (q (w 0x24ce21c88ac925f 0x1b3428e892f0dd1 0x7fc0a1492f8a42 0x38448e49358ade) (w 0x24de069878e923b 0x202a49cc9330d91 0x24ee16182c50962 0x1b2449ec42d11d9)) (q (w 0x250617086c4927f 0x250e20b891f127d 0x8744a2c27b0459 0x184a4a4c695128f) (w 0xa7414b81cb0366 0xae411582bf0536 0x1b6432d827b0296 0x10024a5c21d069a))) (q (q (w 0x149c30886cd08ca 0xa5c10786e90baa 0xae415f829b053a 0xb1c1a482c504da) (w 0x18461a686d90cb6 0xf4436284b111e9 0x54c23d494d8752 0x85c31e894d129f)) (q (w 0x1de4374829d057a 0x250c36884170c22 0x253423d46118dca 0x51c20b81490c7a) (w 0x1ab44a186d10c22 0x24e2308c92f0dc2 0x166a308c6111242 0x4dc45a82bf0136)))) (q (q (q (w 0x10cc0a5828308ee 0xd1400286d90cb6 0x26e14b829b022a 0x166e16382c51075) (w 0x35c040827f0265 0x150430985a30366 0x101411c851b1296 0x1b6432d82c7058a)) (q (w 0xd34164800b000a 0xa7414d81150103 0xa6c0404133852e 0x4ca040c297053a) (w 0x112c1f941338136 0x44a2d1c6db003a 0x24c2d182c100de 0x4cc31e814f0286))) (q (q (w 0x26c372859b052a 0x26e0a586c9123a 0x26c099c3e31279 0x20c06b81348137) (w 0x2344108859d0b4e 0x2c00286d90cb6 0x93c33d45a3868a 0x9c434a85a38b46)) (q (w 0x7341f9841b04f6 0xf8c08a82b9057a 0xb143de45a7923a 0x169c49f4613858e) (w 0x1ab4308814b0136 0x169e0a582b88137 0xa0c15c483b84fa 0x16ac2e749218296))))) (q (q (q (q (w 0x196c3ad826f01e2 0x2600580090db2 0x106c216891f0d91 0x16ac1f385a28b57) (w 0x1a5408a82c3058e 0xaf40e687f30012 0x97c45340098572 0x168e16482c704bf)) (q (w 0x1ba2004c2b90012 0x1b3400485ab8a4e 0x2414e85aa8013 0x26c36686d10296) (w 0x2262004c6ad0da2 0x14ac37486d50956 0x26e16482c50a4e 0x1b1244cc3a908f5))) (q (q (w 0x164196409b8136 0x54407e811308f6 0x1b9c36282c3058a 0x247c36482c3058e) (w 0x11ec1e58012865b 0x11ea453c0fd0ec2 0x229c160491f878a 0xf2c23d48a78db6)) (q (w 0x1b6c48f88a7003a 0x1012196c151065a 0x1b22453c2c7058a 0x44c06380e10f1e) (w 0x44a48fc2c300ee 0xb143c780c70faa 0xcc08947d58586 0x1f54364891d07f2)))) (q (q (q (w 0x247c362847b0752 0x247e25b867a8fab 0x54445380e90fa9 0x1844004832d0d9a) (w 0x146c30686168fab 0xa7414b823908ca 0x24cc097812b0572 0xb1c1a4878f11da)) (q (w 0x1b241a682c90586 0xb1c16283498802 0xb0406083f308d2 0xcb436688a70faa) (w 0xcb635686110012 0xd3600e80130581 0x8743eac0d31289 0x24ce20d88ac925f))) (q (q (w 0xfd249cc2e50675 0x250e160893d85da 0x5440898059065d 0xfd417086c50962) (w 0x24cc36489430186 0x2419682c3058a 0x30e49786948013 0x247416086c901be)) (q (w 0x2635680090182 0xcba196c3a10285 0x247616182c5096e 0x3f4499c4050d99) (w 0x254616382c501d2 0x3fe16182c701fd 0x254e16482c5111d 0x5aa4aac0ff0d29)))))))) (q (q (q (q (q (q (q (w 0x111c42f49578b72 0xb04070894292b3 0xb1c06983ec9287 0x10b449583ed8586) (w 0x2437089430d92 0x944319867a9257 0xf2431e83ed0d2a 0xb0c47e84810d8a)) (q (w 0x112400981510836 0x1b442bb89050aae 0x1b6c4a186c91256 0xb0400486e10c22) (w 0x18460a787a287db 0x1ef4319c51d0dd1 0x30a482c2c7058a 0x1b4422386c904a6))) (q (q (w 0x1f6437440c3920a 0x15dc2b886c90da2 0xb14061855707e6 0x30e29086cd0182) (w 0x30443e86130da1 0x184c41a86c88c27 0x94c34a821d04da 0x148436646138c66)) (q (w 0xae2061c0c30c26 0x30c1f64613853a 0x30e00486e10d5a 0x18f21f6c8c907e5) (w 0x1dc03786c50fea 0x20d40a6863c906b 0x84415e483580de 0x241629b87769193)))) (q (q (q (w 0x248a319c9290c65 0x18cc37249298836 0x1ab400486e10186 0x1b544a9867a8013) (w 0xea420d847a8187 0x24ae14e87548c67 0x10224a1c44507f1 0x1002083c107062a)) (q (w 0x24aa18ac2c7058a 0x116c482492b8a6e 0x8b406383f492b7 0x257e063822c92bb) (w 0x95433d84a912a5 0x254e356851f0daa 0x2b40ed826b0ed9 0x53c04680a70286))) (q (q (w 0xea41de80590c7a 0x197416288f5065e 0x1db636282c30db6 0xafc15e82830101) (w 0x2522040c63d042e 0x20a4a4c0c701c6 0x1b1423b8135077a 0x35c3b1889f0836)) (q (w 0x16942ce827b0d2a 0x168c0e681b30ba6 0x196c15e82b90fe6 0xd1400580050db2) (w 0x4cc364829d022a 0x44a002c14b0d9a 0x2e16182c70dce 0x242d583fb0009))))) (q (q (q (q (w 0x247c3b640058d5a 0x3e4036806b0d8a 0x3e44a4811281af 0x51c0a78080826b) (w 0x35c3648115026a 0xb1c16287bd0dd2 0x35e20b83f28103 0x1436681330101)) (q (w 0x1ab44a986e10012 0x78c3b18290800b 0x111c2ab855304d2 0x4560a482bc8103) (w 0x253431e8133842e 0xc4419e413588f6 0xa740a88134839b 0x1b8404085730dd2))) (q (q (w 0x1b4422386ad12a6 0xd244534081800a 0x1ab404082c7058a 0x31c4a34081800a) (w 0x1024187809a826b 0x2404086cd0202 0x1a52040c9530dc2 0x26e36480e31012)) (q (w 0x1b3416180c70f1e 0x3e4089430f913e 0x1b940a8806d061e 0x2400286d10102) (w 0x229c366430f8d5a 0x26a1a2c0e90202 0x2e089800b018e 0x164035891d0cf5)))) (q (q (q (w 0x54404dc3450016 0x14368830f0d8a 0x254c37080810dca 0x2202002c6ad0012) (w 0x38c487400989d2 0x3dc06c80c48103 0xd2600c834c861f 0xd221a6c149057d)) (q (w 0x130c06143498db6 0x44a061c4a30976 0xfac0a88345018e 0xd1603682c3058e) (w 0xb841a483c51121 0x1b24040843f088a 0x13921a2c06d068a 0x30c1a041e583ca))) (q (q (w 0x1ab22d1c3c50b3b 0x110420c45a58186 0x196e0bb848c8b57 0xd242d285ab03bd) (w 0x1ab42d180050db6 0x168c1e5859c8b47 0x166c089459d8d5a 0x36418786cd02a2)) (q (w 0x142ce82e50582 0x23fc23d459b868a 0x544453841b01d2 0xc3c36687a111da) (w 0x1ec03b82c101b2 0xd1600283450b36 0xea41df894f0c79 0x12c447688f50836)))))) (q (q (q (q (q (w 0x44a2cdc3450d8a 0x2544005459d80b2 0xb14197815100b2 0x21f437284b10586) (w 0x1ab41a286c50b36 0xb0c162832e8017 0x31c0718918868b 0x2e16182c70016)) (q (w 0x166e00589550d91 0x15ba2d1c29d056d 0x28c0fe439f873e 0x4f4089804d0742) (w 0x31c0a8847b12a2 0x874002827b045a 0x28e356800b0d2a 0x12c4074859d0689))) (q (q (w 0xb8436686c5114e 0x31c0a883f50a4e 0xa2429b822d0dd2 0x249c05184470dca) (w 0x1a54356821d0b36 0x1dc49c400b8016 0x7f60a8847a8147 0x9021a2c2810ffd)) (q (w 0x1b822cdc21d053a 0x142a005c00b12a6 0xb022cec217077e 0x84c28545a581b6) (w 0x1b9e14a813e8db3 0x1db613e80c7100d 0x1e823ffc14b0f8d 0xb8424345a58b4a)))) (q (q (q (w 0x1b403b85a491db 0x1eda2d2c2e1067a 0x21bc03f807702f2 0xb842d2839d0682) (w 0x24ec36288ed09c2 0x1b4422584430692 0x30c4a986e10016 0x2c368893b0d8a)) (q (w 0x30e35689530dc2 0xd2608080f70581 0x2c36882951075 0x11dc1e0863c8b4b) (w 0x169409f8147029e 0x149c36688a701d2 0x1ba400586d1000a 0x106c35689270a6e))) (q (q (w 0xb022d2c0c30dca 0x1e8417686c50136 0x38c4a986e10d5a 0x26e4378005061e) (w 0x3941a487750581 0x53c31e83bd0d8a 0xc3c04d814708ee 0x26e00586d1000a)) (q (w 0x53c31e8283107d 0x314160430f828e 0x4f4089804d106a 0x1b3445380e9061e) (w 0x2c36880050136 0x106c2d2869501c6 0x1b22002c0c30dca 0xb1c20d800507ce))))) (q (q (q (q (w 0x24ec37040058586 0x1404086c512a6 0xf9a026c00b0da2 0x24ec368409b8856) (w 0x30e4a986e10016 0x245c36480051049 0x1b1400586d10dca 0x252c49340058186)) (q (w 0x1b4400285430d5a 0x13449f40058016 0x1434a800b0da2 0x2e0a6867c800b) (w 0x2112026c1630919 0x1b241fa80c704f6 0x14124869501fe 0xb0613d854c8187))) (q (q (w 0x24ca187c0db0f41 0xb1c16280e90206 0x1412489548693 0x13a429486e88b4b) (w 0xb1425d86d50932 0x1406184a30592 0x1ab614a82b68cfb 0x67424e852d0da9)) (q (w 0x44c063827b0462 0x16402f863d029e 0xb1433e86c5123a 0x19ec06184a30592) (w 0x1b8412486950496 0x141a48005049a 0xd2612686e08187 0x154a31ec44707e1)))) (q (q (q (w 0x1b4233ec4470ae6 0xb1c16287bd02a2 0x106c23d86d08eeb 0x1b343d587bd0eea) (w 0xb14294852f0dd2 0xea413e8005058e 0x92c33d84b711ea 0x1b8406182e10d8a)) (q (w 0x141248695049a 0xea417088f4858b 0x111c061815108f6 0x2502162c2c50dca) (w 0xb1436880c31276 0x2502162c0050692 0x92c370867b096e 0x30c00282c5049a))) (q (q (w 0xb1620d85588187 0x30e06185a50d91 0x90a039c0730675 0x7430d42c78eb2) (w 0xd2638380190026 0x169606c80df0c35 0x90c14b80b30f95 0xc623bac23f11de)) (q (w 0xd4218cc4a10a56 0x1e223e5c375081a 0x5e241ac2a10546 0xdbc195403d807a) (w 0x20ee26b83b50a8e 0x229e06680d50b21 0x62135c26b023d 0x71a47ac3c50796))))))) (q (q (q (q (q (q (w 0x155c2a981e304ce 0x9ae135813c91ff 0x1612487c2870a95 0x8c410e8221005a) (w 0x10222c2c3e5045a 0x224c0b549178206 0x173c2c685b901da 0x74c2a649198ba6)) (q (w 0x7fc1d284fa923b 0xa1c48e822a83ff 0x90c0258404874b 0x106c3d544fb81da) (w 0x12cc1098158923b 0x247e223876282b3 0x19bc12781590ca1 0x9b42ac415984a6))) (q (q (w 0x143415f841b09aa 0x85c1e0814d08ee 0x19be1b8832a8ca3 0xbba493c4e70add) (w 0x116c2b243818702 0x139c28349338a6e 0x24ee13d822a9273 0x24ea44dc4291135)) (q (w 0x56c0ac865502ae 0x56603f811282af 0x22fc1c585110f79 0x1956178833c82b7) (w 0x5722ffc2c90bfd 0xb242fd415d8592 0x121616484848bf7 0x792164c2c90bf9)))) (q (q (q (w 0x38c2d241e5870e 0x169626487ca870f 0x236a2fec4c90c39 0x83c472461d86a6) (w 0xeb4230839a8f97 0x107421483508737 0x236e435890a917f 0x15fa472c5fb0a35)) (q (w 0x22542a9457f82ae 0x96c12e823e9217 0x24fe17c84989277 0x39a4a0c2490d81) (w 0x11924a4c015001e 0x90a4a5c5d70c0e 0xf9a4a6c0eb044a 0x23324a8c4350b12))) (q (q (w 0xfa41f3854b0056 0xe3419848cd82ae 0x5b23b2c2f30eca 0x16d40b649538396) (w 0x79c0f8850a92ab 0x2446288891092c3 0x141c28581cf0bf9 0x8fc02380f092c7)) (q (w 0x14420449658482 0xb8c039404f809e 0x14f422f856480e7 0x1d5e3ab856692cf) (w 0x11ea4b4c5f30605 0x11843c4496b912a 0x4a4b6c15708be 0x154a4b7c3cf0792))))) (q (q (q (q (w 0xdac239497189c2 0x55c42a497388ea 0x18d60ab863490ab 0x1602365c1570d95) (w 0x55c006458182ae 0x160e0ab8582801b 0x161a2c8c1570b21 0x55c2c6458782ae)) (q (w 0x174e0ab85d28b1b 0x173a2eac1570ba9 0x55c2c545cf82ae 0x172e0ab85ca8b17) (w 0x1e220d9c1570365 0x55c468478982ae 0x1dd60ab877491a3 0x161241ac1571069))) (q (q (w 0x55c453458582ae 0x55e0ab8918914f 0x24662c685c7031d 0x174a4bac24b0d81) (w 0xef432649778b1a 0x16042ca43bd8df6 0x5ac2c685ba92f3 0x173c2e1818c92f7)) (q (w 0x25fe1dd850a92fb 0x18ba4c0c45b0ad5 0x1c8400e80130032 0x260e2c883508c5f) (w 0xae415f829711a1 0x237e0a588de930b 0x44a4c3c3bb0fd1 0x10224c4c101009e)))) (q (q (q (w 0x25ea4c5c52b0636 0x2636115822d0052 0x1dea4c7c2f30801 0x6fc148477b8b06) (w 0x6cc2ee41b5836a 0x116422a85f88367 0x10e4069881e8bbb 0x264e16889829323)) (q (w 0x21241f380d10196 0x265617d82f307b2 0xfe617180e107f1 0x265e1ec80c710a1) (w 0x1c1a4ccc15d0bf1 0x8fa4cbc0e3132e 0x6140d1499b830a 0x266e10e899a933b))) (q (q (w 0x1e22476c4d111d9 0x36c2ef499f89b2 0x268e22387069343 0x1bdc476c4c311d9) (w 0x26963a587510e0e 0x1c1a4d3c3c10a15 0x16444b449a991da 0x122401e848692d3)) (q (w 0x146a01ec4d10376 0x3ac20149ab82ba 0x1540298144935b 0x11342ac49af802a) (w 0x26c614182b6889b 0x26ce02a80530fc9 0x1f824dac4d10aa5 0x204411f47e189a2)))))) (q (q (q (q (q (w 0x26e614a89b0936f 0x1cf24ddc27b056d 0x26fe14e89bd8a4a 0x1af24d0c0e11341) (w 0xffc12249c18496 0xa74293873c9387 0x271e13e82b6938b 0x272613782790ba9)) (q (w 0xf24e5c74d0e89 0x22c43d7403d84a6 0x160c3be49cd830a 0x215e17c88568efb) (w 0x219a4bcc97900c5 0x15ba433c2ff01da 0x274626989cf852a 0x22c60c288b1047d))) (q (q (w 0x9124e9c0fd0811 0x3343bd49d5830a 0x111c148855893af 0x27344e189b693b3) (w 0x8aa4e1c185053a 0x13b43c449db82c6 0xf612a803c93bb 0x19224efc5370a91)) (q (w 0x14cc01e49e180f2 0x14ce029831a807b 0x1a2a4f1c213056d 0x87c11549e58fc2) (w 0xccc1b7847693cf 0xa6446349e98766 0xe2c488840093d7 0x27b61e8847a9223)))) (q (q (q (w 0x27be2e781830b0d 0x1e224f8c29513c5 0x15cc4e849f3885e 0x26d622389b493eb) (w 0x156a4fbc4f10b9d 0x8b44fcc41b04da 0x269439549fb87d2 0xa0410782b6934b)) (q (w 0x27fe0e7850693fb 0xd642264a018a16 0xd6623484d106c6 0x11da226c4d1091d) (w 0x28161db8a038862 0x281e36d84c71295 0x1432504c5cb0b81 0xa5415c4a0b86d6))) (q (q (w 0xe441cb884e941b 0x281e4df8a070e56 0x135c2a3836b0a0d 0xe341c8832a941f) (w 0x2826504818e9423 0x284e14f82990ba5 0x216e274885b0ea9 0x4b42ac875d1345)) (q (w 0xaf415b826d0252 0x93c34549a389a2 0x1ce44d18213142b 0x268e12486bd053a) (w 0x36404c87a31315 0x4fc204811f1366 0xd7c07e81510fca 0x7040e282ad06c6))))) (q (q (q (q (w 0x157412489a30e2a 0x135c50585468133 0x131c15b827312da 0x159c27883450db6) (w 0x106c23e47e58a6e 0x15e43f285010a8e 0x14dc2b385430aba 0x942c347e5807a)) (q (w 0x25340cf81a301da 0x25461ec89509317 0xa7448281510fc9 0x26604c82490d7a) (w 0xbc44e6852b0e55 0x3f412784090d16 0x26438a82490d7a 0x1d7414882c48133))) (q (q (w 0x13440e281bb018e 0x59c0b286ca858b 0x1b6c26381a50346 0x36c16287068d97) (w 0x1cac36580590226 0x84c35280b10a5a 0xe401d844c858b 0xc4019844c8073)) (q (w 0xb142ef80390226 0x39a01cc24b0d16 0x6ec4ec87210132 0x1c8404c84d1038a) (w 0xefc37b403b8e72 0x44c032806d0c92 0x1cac274850b0076 0xe400a800f0a5a)))) (q (q (q (w 0x26439c82130532 0x26ec125868b0e42 0x1a94125868b0426 0x3e07d87210132) (w 0x31c10b89e10225 0x90407488070b46 0x54413d821d053a 0x1c8401cc0990d4a)) (q (w 0x54400786bd04ae 0x3e01e87210132 0x1a2c109827b0b45 0x1a9429786bd0072) (w 0x1c8400787150132 0x13bc2138350801f 0xa644b685d50aca 0x1b6c26382b7053e))) (q (q (w 0xa644b640398a6e 0x81c28085650ace 0x1b6c26383450072 0x14dc2a487ab06ea) (w 0x26400786a504fa 0x14bc38a40398e42 0x4ac15c40398072 0x1af414e88070077)) (q (w 0x3c13e87ab0072 0x3e39080990d4a 0x27ea01cc39306a1 0x26610e84d107b2) (w 0x149439582f91161 0x1922073c6bd13a2 0x2852162c3d10266 0x1e5416286f701ce))))))))) (q (q (q (q (q (q (q (q (w 0x39e2b989f50492 0x61414988870341 0x6ec02c85250e56 0x39c39c8997038a) (w 0x44c34582490d7a 0x39c39c8151132e 0x25442118a068377 0xa5c14d8513119a)) (q (w 0xbfc4a682450486 0x2054292872b030a 0x1b6c26383d90e96 0x3a4345800f0e7a) (w 0x90c14187b8858b 0xfcc395841b030a 0x3a416287070a4a 0x1ce44cb868b0376))) (q (q (w 0x1cf412486bd01ce 0x39e1278721001e 0x26d438380d30131 0xf412b40998ae6) (w 0x72c319850c8377 0x2634162c1d3074a 0x904023822b0db6 0x9f410e81510f92)) (q (w 0xa5c14d8156889b 0x1b6c26382c5089a 0x201c115802902a2 0x87404c873904fa) (w 0x201c0dd81990192 0x1af404c873904fa 0x3c39e87210a52 0x26c204cc0e70d4a)))) (q (q (q (w 0x9f44f140e78426 0x26429387148377 0x2792007c00f0e7a 0x128c01e87350966) (w 0x12cc39a4099801e 0x113600782c5807a 0x3c01e84a50e69 0x26340e5822a8acb)) (q (w 0x90413d80eb0b46 0x23b438383d909f6 0x87436d84b10dee 0xf439a80990d4a) (w 0x1cac29686bd053a 0x3c226868b0aca 0x3c2958714801f 0x1cac4de85650e56))) (q (q (w 0x9b42aa400f8aca 0x134448285a30e72 0x26412486bc8133 0x1cf423482130af6) (w 0x1cf422d803d001e 0x266127868b001e 0x134423989f9057d 0x1136007814b001e)) (q (w 0x107c41b84ef13e5 0x14dc13e89330f56 0x26ec14f844d0e72 0x1b6c26382130af6) (w 0x22ec04c86a508d2 0x3c39e845b007a 0x52c007441f8d16 0x159610887c6889b))))) (q (q (q (q (w 0x8aa2efc50f0935 0x172c2c1827902d2 0x7c424b818f0b82 0x3b43a6856b0f7a) (w 0x1f143f6829d01d6 0x22ec36d84c7043a 0x6644e0800f08b6 0x264352873d083e)) (q (w 0x5a63ff800e8133 0x1a9420fc68b0426 0x23a2319c24b0492 0x26fc3c4872b03a2) (w 0x106c1d7847308aa 0x281413685590dae 0xa5c14d844d057e 0x1af436d84d1098e))) (q (q (w 0x20a4109800f0c66 0x15ba226c00f0426 0x84c4dc809909a6 0xf439c84690afa) (w 0x113450a44d1801e 0x134450a444d8d4a 0x1e22226c6a5089a 0x107c22644d1852e)) (q (w 0x134e0768586883f 0x2692163c94d058e 0x107c04c823d0a4a 0x5a204cc6330d7a) (w 0x26416385cf041e 0x1b6c26382970536 0x874116822b0052 0x26622686330d7a)))) (q (q (q (w 0x5a607680eb1319 0xb1e15b8241041e 0x107c0cc86db0132 0x113431986bd043a) (w 0x173a04cc44d04f6 0x131e263857d92ae 0x74c15f846f0a19 0x62c4334649841e)) (q (w 0xa5c14d84c68d97 0x8b4014841f0332 0x26410e822b0c92 0x3c31986bd089a) (w 0x131c0b48240898f 0x107c0cc86db0c92 0x874007822b0132 0x9ec22686330d7a))) (q (q (w 0x7d424d4099889a 0x66c115416983da 0x16b220fc2b70f92 0x2372226c965001a) (w 0xb541f744c780b2 0x3c1f183588c67 0xd64490873886b3 0x92435e89c5001e)) (q (w 0xd6604c87150d4a 0x2714007826d0b4d 0x1af41ac80990e2a 0x23221acc6a50492) (w 0x14643f84649829a 0x3c1ac86bd8faa 0x26843d0831a86b3 0x7140e082ad135e)))))) (q (q (q (q (q (w 0x1c54297836306be 0x1024293852b0132 0x26438a83590e0e 0x26604c871501fa) (w 0x1cd404c84b30d15 0x1af435241c1807a 0x3c04c84a30fc2 0xb1404c400f8382)) (q (w 0x1a2c00789a88383 0x12c437b400f8382 0xf439a8099001e 0x11402581a2801f) (w 0xe34285403d8606 0x9fc5094099872e 0xb40d241c1857e 0xaf409482b6838b))) (q (q (w 0xd660768590858b 0x235a1afc2ff0809 0x179c1a882d9081a 0x68c021881486c7) (w 0x146a345c18705fe 0xe4c42e46a5881e 0x233a36dc4610802 0x98411346f78846)) (q (w 0x6940f3819084c3 0x12c0d047078342 0x5b40d582268e2b 0x68c0d481908e43) (w 0x1cae383895302da 0x6a40e882a50569 0x6ae4a9816d0356 0x159a152c36908ed)))) (q (q (q (w 0x159a39ac53f092e 0x185c28d4739853a 0x17042dd872a8e7b 0x6823dcc5830b1a) (w 0x16ec0c2899d12a6 0x68a3e2c58d12d2 0x15ba3f0c1a112a6 0xc942bf47e59272)) (q (w 0x149434847f1804e 0x1fa417f845f0d0e 0xe44344867b0afe 0x20a610b850c85ff) (w 0x20de26484cf11ed 0x22ec46881c10579 0x221e29486aa8383 0xbf43c448cd8d26))) (q (q (w 0x15ac207803891af 0xe62c68a130ad2 0x1ac246ec2490d6d 0x88c2e948e98492) (w 0x24e6036862291db 0x259c18184950a35 0x18a24ac34b081e 0xbf40e0872b0292)) (q (w 0x16f42cc84950fd2 0x179c2f285bf0bd2 0x15fc16c80b90bc2 0x1004024836f0186) (w 0x16d42e1872a8383 0x1caa4a9c5d10bf2 0x16f42e4859101d6 0xbcc19282f906a2))))) (q (q (q (q (w 0x146c11d87e092d3 0x16d42e4872a932f 0x146c242c4850bf6 0x70405c832505f2) (w 0x12406187770ef6 0x3ac0e049a18802 0x1241b780c30afe 0x268420789690802)) (q (w 0x1004024836f0186 0x235a0e0c3d90e96 0x173c2e68191092a 0x15aa0c8c5cb0b82) (w 0x64414e89c3121a 0x22ec10488d10be2 0xb40d281a103ce 0x70400182d5004e))) (q (q (w 0x1004024836f0186 0x1fa20c8c74b07b2 0x7061b782fd084a 0x15040d581af0f21) (w 0x18c28d82110292 0xc0c39585ff0696 0x179405c83d90382 0x30c024857f01d6)) (q (w 0x17842f485bf0bb6 0xb642f385990b7a 0x103c4a9406386de 0x1ee405c84850a36) (w 0x16ec20789968357 0x16442c683510bf6 0xc9417c81ab01d6 0x30c1ec806305e6)))) (q (q (q (w 0x3ba031c04906de 0x17c42ff41ab8b1e 0x6920d7c3030a36 0x706013802d0426) (w 0xf64200874b00c6 0x5b40cf40638322 0x614147857e8323 0x260a147c7f105f2)) (q (w 0x18a1a5c2d505e6 0xf641f483eb1092 0x103e10986dc80c7 0x164401c406380c6) (w 0x71601381c48073 0x34421284371305 0x125601188c0890b 0x2cc06180d10ef5))) (q (q (w 0x8c01481a48a83 0x100402485408b33 0x18c2a0c74b07b2 0x15ac1c984848b7f) (w 0x12405980c3053a 0x22e43a583d90802 0x23422dfc0630b7e 0x2cc2cc81ab8356)) (q (w 0x146a2e6c77b0092 0x17ea2edc4cf099a 0x176c28d848505fa 0xad414b82390c2e) (w 0x1094097812b07b2 0x3442c685910872 0x84c15ac0490166 0x18c06185bf0a82))))))) (q (q (q (q (q (q (w 0x8a41ec84010e96 0x1004024877a8b7f 0x234416247918186 0x1fc645c88bb053a) (w 0x1e42460c2d106a1 0xac059858d0fe2 0x12406185bf07ce 0x18c3a583d90802)) (q (w 0x9e411845bf8452 0xabc408479182ca 0xb41178231034a 0x3544eb47f1804e) (w 0x1fc401c48118186 0xe61f5879106de 0x173c46882790b45 0x17323f8c5870b1a))) (q (q (w 0x22ec05980490186 0x173411a82568b9b 0x16fc29880630d46 0x16fe3a583d90802) (w 0x1242e6c0c30ef5 0x243611087d491af 0x100402480c30072 0xf641f488b90e96)) (q (w 0x1fb40be87f08073 0x100402480c31176 0x35445c874b07b2 0xe440885bf019a) (w 0xf6420080490b7e 0xac3dc40398e96 0x1ee6278856a8b7f 0x1fc602480d50ef5)))) (q (q (q (w 0x1d4e10e81650ea5 0x15a2408c08d00ad 0x1dea2b4c53f04b6 0x254e02480c302ce) (w 0x235c01381ab0349 0x1244a9822f043e 0x1d2c1ec840107d6 0xbcc17c89988357)) (q (w 0x235c2fa873c91af 0x17fc28d473d85e6 0x6ae48681aa91af 0x2436450827d0e6d) (w 0x6ae031840f0355 0x254e10582050b9d 0x16fa4b4c27513cd 0x1fc22dfc2f9064a))) (q (q (w 0x1fc620080c30166 0x6aa2e6c0b30b99 0x17fc35241ab8a82 0xfa41f5836f0696) (w 0xbe41ec821d0bb6 0xfac1b7857e8a83 0x6143ba46a587d2 0x26862a8848e932f)) (q (w 0x268e06a816703e5 0x16341ec85410d49 0xf9a2a0c0d31346 0x30c2a048c19182) (w 0x12122a0c0ed01d6 0xc9411d83e70bb6 0x4da11dc1a5033e 0x1f1408b89790292))))) (q (q (q (q (w 0xf9c2bf8343068e 0x161c2d983d9056a 0x45e06180ed01d6 0xc943f0823d056d) (w 0x7440d6848507ce 0x16342dd823b02da 0x18c17982130186 0x3ac07684010a82)) (q (w 0x6b61ec81ab0e96 0x173c1b981d1022d 0xa5c2bf819f0bb6 0xf9c11e82390536) (w 0x161c1ec82b5058a 0x100406180ed01d6 0x6b4109874b07b2 0xf64200854100c6))) (q (q (w 0xe601c81ab0e96 0xf6437b85390249 0x34401c41178872 0x1d2c200854100c6) (w 0x234201cc3d90356 0xbec1a54063843e 0x11438a412585a2 0x11c02181a08357)) (q (w 0xada0d5c1ab080a 0x284c13d87d500c6 0x181c23584650bea 0xdbc2fe85d70a1a) (w 0xfa41f584110f22 0x18e1098099081e 0x6b61b483710a19 0x34c031423b8fd2)))) (q (q (q (w 0x18e01c80c307b2 0x2f215ac05b0661 0x3ac20240bd81d6 0x6142b088e48697) (w 0x5fa1b9c2430482 0x17d43c4805b11a2 0xe5c36c417f8fd2 0xdc40bf8541871a)) (q (w 0x5fe13b86f70a9a 0x16b41c880ef0809 0xf64453800d06a2 0x3606680d50186) (w 0x158617d805b065d 0x18e1ec887f00c5 0x101443a83250e55 0xb642c880b90b67))) (q (q (w 0x119439a84048e2b 0x175c30385a901de 0x30c2fa85c70e0e 0x11b415c472b8342) (w 0x89c130825d0e56 0x1c54001802d004e 0xd442dd85c70bc2 0x104406185f50ba2)) (q (w 0xf641f483eb06de 0x9c2e28706844f 0x3bc3bd85ad005a 0xe5c20284990172) (w 0x145c06182270722 0x1c82113c3d907d6 0xe3415a42618b76 0x17942fa82d90722)))))) (q (q (q (q (q (w 0x1c00081ab04c2 0xfac208836f044e 0xe406183d907d2 0x92435d41ab80c6) (w 0x6ac03182278d46 0x9861b7894a8357 0x98215ac2490d85 0x231a130c0c30a82)) (q (w 0x82446884971426 0x1c1c0d281a1080a 0xc016802701de 0x13a446b45ad8b8e) (w 0x74c0d2455f8abe 0x1b6428483290bfa 0x176c2fa82130abe 0x175c2d485ad0fd2))) (q (q (w 0x30c13084610bea 0xe420881ab0bb6 0xf641f483eb06de 0xb642f285ba84c3) (w 0x10c02383310fc2 0x41c8838d080a 0x1f8402384048b5b 0x1fa42dd82fb00b6)) (q (w 0x600085ad0bea 0xfac208836f04c2 0x30c1ec85db07d2 0x20bc0d580630072) (w 0x4bc09582be8357 0x16ca2d6c21304c3 0x16ce05985bb0b8e 0xf643bd85bf0809)))) (q (q (q (w 0x15fc2dfc02b0186 0x149435c868b0b8b 0xac06185290196 0x233410982b5035a) (w 0x6b61ec85ad07ce 0x42fa85b30b7d 0x30c1ec802b05a2 0x8ee2cc80c30476)) (q (w 0x84c11d826107cd 0x98606584848477 0x117c1ec840f0475 0x18c01c81ad08c2) (w 0xda43f141ab8356 0x8ee21683e6835b 0xad62d1812d0579 0x12162a0840f1295))) (q (q (w 0x16422d6c0eb0dbd 0x118400083510382 0x121414e85ad115e 0xb401381a08383) (w 0x7020d0c94d0b22 0xfa41f5836f0822 0xb120e0c0c307b2 0x8c19944858426)) (q (w 0x16fe02287e08b67 0x16fc202468b8306 0x16dc2c180ed0306 0x16fe27081788b6f) (w 0xc0a36fc2130a19 0x1a2c0d085e9030a 0xd8c16c85bd0bc2 0x12121b1c347069e))))) (q (q (q (q (w 0x16d428d87e1046e 0x30c2c885810bf6 0x21d417d80cb0056 0xffc1b1832507b2) (w 0xc96209802b0186 0x17ec28d82390909 0x145c3e8856e86c7 0x61442c849d09ce)) (q (w 0x14340e9819e8bd3 0x145c1948213132e 0xac0c2849d0fc2 0x16d4031859106c6) (w 0x101407680b30b02 0x15fc01580c307b2 0xc9420280b301da 0xf641a783470826))) (q (q (w 0xac03180390186 0x252c1688302864b 0x253420285db030a 0x17bc00380eb016a) (w 0x1194303860b0b6e 0xe406183d9064a 0x7042a0802b00c6 0xc9601c80630356)) (q (w 0x103420784371295 0x3442db43638722 0x2cc20684650c0e 0x30c1f38363080a) (w 0xc942a081c107b2 0xc9601c80630356 0xea1b1c29d0909 0xd8c0e0403b825e)))) (q (q (q (w 0xe403181ab064a 0x70600781c6825f 0xa320e3c00f03bd 0x3c00941df801e) (w 0x6600780188027 0x232a00ec00f0039 0x3c47f428d801e 0x121600788f4864b)) (q (w 0x4ba007c00f12dd 0x21622a0c1990a86 0xd42147c4cb051e 0x30c2c8814b054a) (w 0xac401e42a58056 0x9141b482d108ee 0x3b40c18001080a 0xf642db85eb054a))) (q (q (w 0x150c0d580c300c6 0x66401c845508b2 0xf601583e50a82 0xb2616486150a35) (w 0x17ac18182d10e79 0x16b420282970592 0xf400380eb016a 0x150c0d580c307b2)) (q (w 0x150422a845b08b2 0x146a01ec1990072 0x234430b82bd046e 0xf411d40b584be) (w 0xf62a0840f07b2 0x17fc4c280b50341 0x10a445f85f50002 0xf41f483eb08da)))))))) (q (q (q (q (q (q (q (w 0x30c03183d9081e 0x116c22c85430356 0x15040cc803908aa 0xda4194857e807b) (w 0x16d41f384770fc2 0x12542c0842d0296 0xa3c1a840b58186 0xfa41f584290342)) (q (w 0x6144a68867016a 0x150422c8455007a 0xe41ec85430356 0xf60cc80c300c6) (w 0x5b205ac8a50e6d 0x81428641a183a6 0x188a0d5c50709ee 0x237434f423b81e6))) (q (q (w 0xa3e009863084bf 0xa0c15288b502fd 0x116406180cb0296 0x10ac05a803908aa) (w 0x26c015803d0332 0x42e2409b87b2 0xf9c37b854d06e2 0x34421c8283044e)) (q (w 0x18c01c83d90196 0x67a05ac1990186 0x23440d082c5047a 0x16042c684050b6a) (w 0x144c23284fb0722 0x1bdc2a5854d0c0e 0x10e413b82830b6e 0xe41ec80cb01a2)))) (q (q (q (w 0x26c0cc80c300c6 0x10e4452409b816a 0x10e41f3409b8136 0x26c1b180b482ff) (w 0x2d614d85d28137 0xa9204dc09b1091 0xf9c1b480cb0002 0x52c216847707d2)) (q (w 0x1cdc061806307b2 0x4bc01c845508b2 0x601e81990136 0xfaa01cc8351295) (w 0x74315403d84c2 0x188a031c4850026 0x64316409b803a 0x13ea097c013003a))) (q (q (w 0x3b420241a1843a 0xb260d088a6844f 0xb0c23b889b130d 0x7400c828e86c7) (w 0x12561d2898c851f 0x11922a0c0d30d55 0x17da1a1c343068e 0x7022dbc013003a)) (q (w 0x9ac0a145c58556 0xb2204bc0f9012e 0x3b4459426b87b2 0xa6c2d682bd0b0e) (w 0x17be45a85d28593 0x684066821d0929 0x9dc2f7449584fa 0x144c4ed848a8bdf))))) (q (q (q (q (w 0x17ba2fdc54b09aa 0x17fe34786790592 0x177411583a512ad 0x15342a583710a26) (w 0x182e347867704fa 0x17bc15f81e90571 0x1a4c360827d0c2b 0xb242f786a88c2f)) (q (w 0xac456861704d6 0x9ae3ae83d907ce 0xb2634982c10d81 0x17742fa814b0bfd) (w 0x6b4015845508b2 0xf9c456824f0492 0x144c11545ef87b2 0x1d7400085ee8bff))) (q (q (w 0x17d40a5826a8bdf 0x115422c85dd06a2 0xf9c0d685ef115a 0x92c30541ad87b2) (w 0x22b401581ad0bde 0x41ec875d07ce 0x252c14186f6835b 0x17be141854c84d7)) (q (w 0x182e1ec83e706e2 0x1843b286110cfd 0x165430a81490c6e 0x3b414185810b1a) (w 0xe4420280e90166 0xf9c01580c70002 0x93c135875d07b2 0x140d680010ee2)))) (q (q (q (w 0x123230bc60b0452 0x93c347468b897a 0x26a30bc0010c2e 0x1ae204dc0130032) (w 0xe5c2458499097a 0x8ac0b1894b0722 0x152c37b85130a1e 0x1a4c164827d09aa)) (q (w 0x140d680010cf2 0xf6430b83e7059e 0xf6424a83e88593 0x18e403c8112892b) (w 0xa0c2c686150292 0x3a405980ed02a2 0x31c1ec8391080a 0x1a7c13580010cee))) (q (q (w 0x6b400082c9092a 0xfa41f3802b000a 0x9ae305861707b2 0x8ac4c681cb056d) (w 0x9bc13c85d28593 0x9ac06986a8892b 0x9ae1ec861707d2 0x17fc2a5460b8492)) (q (w 0x12ec198867e8bff 0x126424580430d0e 0xe341cb8163080a 0x143c4a5822b0722) (w 0x152c37b800d0a26 0xb0413e84d506e2 0xb3c45682350cee 0x1d741ec83e70c16)))))) (q (q (q (q (q (w 0x92c00081ad04d6 0x1fbc354400d84d6 0x361ec800d0c16 0x1fa40d6c2fb0809) (w 0x11dc152836901da 0x433c814b0196 0xac22a84590186 0x93c3ae83d907ce)) (q (w 0xa96000877084d7 0x89c2bf460b8452 0xf44240422785fe 0x143410b863702aa) (w 0x19fc113836906e2 0x1a1a113c5730186 0x50a17fc2f90a4a 0x1494153856f03fe))) (q (q (w 0xaac49a41ff8382 0x77c48381fe8c2b 0x185e2b981510c2a 0xf6417f840501d2) (w 0x15ba17fc0010ca6 0xbfc11347078556 0xf6434886850196 0xf9c127802b0002)) (q (w 0xf64135860b07d2 0x1012113c249001a 0xd8a135c0e90caa 0x116422a802b0296) (w 0xbfe1ec83e907ce 0x89c1f480d30d25 0x54434f436387b2 0x562305c22705fe)))) (q (q (q (w 0x1c5603f84c304d6 0x2643b2821700c1 0xc943f247218002 0x154c0da83a909aa) (w 0xc962b9877908fe 0x1434283820709ed 0x1cae20288750646 0x3a430ac61503fd)) (q (w 0x1cae26a84e10e56 0x101439ac5250cc1 0x7fc0ee89a08e7b 0x15540da873d01d2) (w 0x165431287210e56 0xb3c1ec85810b1a 0x195c19286990ae6 0x77407681ac83bb))) (q (q (w 0x32c30587150d32 0x3400086770d3e 0xac16780c7000a 0xf6411383e907ce) (w 0xfa4069836305fe 0xf641f4854107b2 0x8d43b8400d844e 0x34000875d01a6)) (q (w 0x1a120d6c42d001b 0x18520eec001049e 0x194c34785730ed6 0x54420280e9049e) (w 0x10dc4a5839103ba 0x106c00083d90872 0x140d6800d081a 0x89e0b8868a83ff))))) (q (q (q (q (w 0x320ffc24903fd 0x10b434f42ff8872 0x248a1b1c1ff001a 0xbfc1c8c6a90ae6) (w 0x7fc1b1800d0836 0xbfe12586b683ff 0x6b400083638d0a 0x5aa0d6c1ff125e)) (q (w 0x27b433f44378b6a 0x5440d645958c6e 0x429486788c17 0x196419286c08c4b) (w 0x10e430586250496 0x7fc114800d0836 0x2f44bd41ad835a 0xfac0168127050a))) (q (q (w 0x1406981f3045a 0x6b411a81a1043a 0x3400083d903fe 0x2f62968730801b) (w 0x1a44093c24b0d85 0x6b600681a18002 0x7fe000824f0d21 0x24bc3554285801a)) (q (w 0x3600681ad050a 0x1a920d6c4c30679 0xc8c2bf4285805a 0xf9c059802b06d2) (w 0x124061875d08e2 0xc8e3a583d90802 0x2560c9809500ad 0x200a0c9c18f0f91)))) (q (q (q (w 0x10b41914325829a 0xdc42bf4323801a 0xa0c08b854d132a 0xfa41f380b301a2) (w 0xf6420080490186 0x1a3a08bc4390e96 0x3a412786530c2e 0x45c00081dd0e96)) (q (w 0x1cd20eec00d0646 0x10040a880c702b2 0x1a7c3a580e907d2 0x41ec81dd0cee) (w 0x6b21b4c00d0646 0x49401e41ad80fe 0xf621283d905e6 0x106c0ee83910d3d))) (q (q (w 0xc8c006811706d2 0xb409286a4822f 0xfac142822e824b 0xc8e069811683bb) (w 0x8c2142c2850461 0x9ec2128221024a 0xfa402480c30faa 0x16da092c3d907d6)) (q (w 0xe4624183698032 0x10022dbc24b0d61 0xc8c006874b024a 0x2f208bc11707b2) (w 0x45c0ff40bd85f2 0xa6c10382bc824b 0x45c092854083ff 0x68608b81a08647))))))) (q (q (q (q (q (q (w 0x8740eec0eb03b9 0x100402486e90342 0x494355874b07b2 0x686191800d022e) (w 0x1b0c25e804d03e5 0x68417c80bd0e62 0x100419183eb059e 0x45c34881250d56)) (q (w 0x3600083d9001a 0x2302026c1ed031d 0x34406582610b22 0xc0c01e83e6817b) (w 0x175c2c185f105ae 0x12c0c785c10b8e 0x1d5c122849703e2 0x19ec01ec3d9080a))) (q (q (w 0xa742d6846108be 0x18da08bc001001a 0x264a092c6110266 0x2f41f541a185aa) (w 0x49433f80bd8342 0x118422f867b07b2 0x1652092c001001a 0x106c0d082618266)) (q (w 0x494063875d07d6 0x16b408b80e901da 0x1a140a88771053a 0xf6422d845f08c2) (w 0x45e000867b001a 0xc0c1f583b50b65 0x175c2c185f105ae 0x7c40c785c10b8e)))) (q (q (q (w 0x26dc29e8393092e 0xa743bb80eb0ad6 0xf6420080490002 0x1dc4092c00d0e96) (w 0x45e000867b022e 0x118422f80010079 0x3414e85ad0186 0xb5e2788566807b)) (q (w 0xa742d683d90179 0x45a05ec0ed001a 0x4cc31c4117849e 0x564063896b07a2) (w 0x3a405e869902a2 0x117c230803d0d3e 0xa9414e812508b6 0xf6408b86950cee))) (q (q (w 0x24dc01ec00d0002 0x45e5098880817b 0x72c15b85630a11 0x9ec118816b03a6) (w 0x16f41f2803d0002 0x118422f836f06a2 0x49616a82c3001a 0x1422099c8ab056d)) (q (w 0xb416c42a589e2 0xf4092827b0462 0xdbc2e885e107ca 0xb0c006845f08c2) (w 0xf41ec80bd0fde 0xb0c13d8584801b 0x1d2c1ec84010092 0x2f605e803d001a))))) (q (q (q (q (w 0xfa400687f10e95 0x3601e80bd07b2 0xf205ec36b0655 0x1a8a006c00d125e) (w 0x4344803d849e 0x43c54125801a 0xf64267851b043a 0x60068125099a)) (q (w 0x3624581e5007d 0x49607980f90dc5 0xc0e1e483cf0c7d 0x2402191c14d0fe9) (w 0x3cc31543938236 0xe061c084888917 0x267a2a0c4e9127d 0x3cc318458589ae))) (q (q (w 0x16ce14e89088b2b 0x14222dec9611231 0x1dca2e3c50d071e 0x10022f8c1990002) (w 0xa3a305c2fd08c2 0x2412312c4410892 0xa7c09946a588c2 0x9f440288f68267)) (q (w 0x1c5610382a48dd3 0x128211dc0f90475 0x6841f5472189ce 0x1cd6287893e8e57) (w 0x1ec2245c0f90915 0x108c3c4473d8856 0x62c4bb4423886a 0x1c861788720886b)))) (q (q (q (w 0x117c3b2c53d10a5 0x3ac1f581a10ed7 0xf64305887501da 0x1dee2cd86be8ee7) (w 0x42f8892f0f19 0x77607681dc8be3 0x11f447e84410c7d 0x25da3d8c6f90906)) (q (w 0x2d23e2c2970536 0x5443d840b5852e 0xa1436347b18e46 0x1b1e061872a850b) (w 0x166a395c0ed01d6 0xe6411641dd83ba 0x1d4e0b387528733 0x1d721afc0ed06bd))) (q (q (w 0x205c39343998732 0x1f8644a85568fa3 0x120447e844100c5 0xb0c0d0406388fa) (w 0x1f9610e83988343 0x242a3f7c7910c69 0x1e5c2d547f189be 0x121c2df848c8f2f)) (q (w 0x196e172865a8b7f 0x21123fac4b30cfd 0x20163c78803859e 0x194a41ac4b30d21) (w 0x12cc33b48458966 0x2256259868690cf 0x1a2e17281730d15 0x201a453c8070d7d)))))) (q (q (q (q (q (w 0x153c3e648ad81a6 0x6430c47cd8836 0x1f72457c01d0026 0x24c43a042df85be) (w 0x22ce49786be8fbb 0x1712390c17b0e41 0x52c15f42a7854e 0x230634b85568b8b)) (q (w 0x14743f285230d85 0x15dc2b887d08fcb 0x1f9606987e50fa3 0x1ef2465c29d1335) (w 0x3fc1ec82850092 0xf6413687e08093 0x1f86254887a850b 0xf6414280490805))) (q (q (w 0x8841cc404988b6 0xa7c31a40498092 0x1adc0a880628733 0x1fc414282130b46) (w 0x18e02483d90a46 0x1ac40eec21d03b9 0xf640618063049a 0x1e5c1b440638fca)) (q (w 0x1a143f8815111fa 0xf6402480630cfe 0x17f2024c0d30fca 0x77435b406386da) (w 0xf6449886d1049a 0x1f9402480d30aee 0x77628e86aa8093 0x16cc34942858092)))) (q (q (q (w 0x116c28f824d0d42 0x23f4312847c8b67 0xa142d9869f02a2 0x1a7a142c0490d32) (w 0x15c435585770b66 0x1e22024c049050a 0x24a43ae4285843e 0x34c40b87270b67)) (q (w 0x99e13382908fcb 0x1b623f2c51d0fc9 0x93435b47f180c6 0x147c3b9c71d0ee6) (w 0x1f9449886d10e3e 0xada2d9c0d30b66 0x12d44bf47e59426 0x1f9246bc213119b))) (q (q (w 0x17d424a87910bea 0x235c26584f109de 0x3fc3ae8429083a 0x12e440140ff8426) (w 0x1dcc13d83d907d6 0x15dc07f86d10e3e 0x3fe2d980d30fa2 0x1a1220ec2070929)) (q (w 0x15c434885771262 0x77407fc0ff0b66 0x216434941dd8092 0x19b43508661049a) (w 0x19dc25a81dd0a3e 0x126024832101fe 0x22ca07fc4eb13b9 0x1243a086a70a52))))) (q (q (q (q (w 0x12e60b2822a83bb 0x15c6024827b0d4d 0x124353852d1165 0x8c40b387e88b67) (w 0xfa41b784250c16 0x1b8439983d907d6 0x1d7644c86d88c17 0x16cc396827b0c15)) (q (w 0x1240ee86a70d1a 0x16ce02486a701a6 0x284a305c05b0345 0xb442fa89e30f22) (w 0x1cb43a2845f07d6 0x15c440386bf0a5a 0x1ccc1ec81dd0736 0x1a342d986a70dc2))) (q (q (w 0x1a9c06981dd8092 0xdc44645718092 0x122e07d848a8b67 0x27b2207c4b3081d) (w 0x129443d477382aa 0xb0e161857e8fa3 0xe4a2bfc4ad1339 0x5404b4393802a)) (q (w 0x25e2648584802b 0x244207fc4cb01fd 0x4341354585871a 0x1f96144899084d7) (w 0x12200ac35d0029 0x52c3fb404984a6 0xed402e89828fd3 0x68429e87769007)))) (q (q (w 0x18e031850a90f7 0xe42446c2550091 0x7721c8c15111fa 0xe8427e41dd8496) (w 0x15c04a833f0942 0x1a9a04ac311032a 0x22340ee86bf128e 0x1c8c44687dc83bb)) (w 0x1afa27ec88d067f 0x1f7644681dd0492 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(2,1491011),(4,69827377815614),(5,6510067729),(6,76170886807767536089759877),(7,1013429776952729733),(9,119860593524869),(10,13892845703),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(26,66800826099900788803485832),(28,17614218290707897049534109230584750124),(29,6241632277),(30,11342274612),(36,1139547606197395541),(38,10847144917140509089798),(39,14429528199),(49,2515291170608515828862765410680876),(52,8560226109437932347527),(57,7859249834636969386117),(64,120960574890165),(74,628943666177811906638602371207),(75,37782953658532082238308398),(76,57180980633648),(77,1135026966690889852),(81,114362699792517),(90,1819512527802261548),(94,3837341644433029382212),(97,67),(107,120410818699412),(114,117111478722693),(115,8389115945),(122,1116993323036344440),(127,33551491928950896100589612),(131,14430101639),(138,4161142801),(139,14905541237436853338156),(146,136349576364152),(147,139649319157814),(151,1035947774888738918),(153,69827176136751),(154,9999671349),(162,8043636202331213807758),(171,144294180267714720978730915843553859092484),(172,905316444572663956),(173,4685909891720273322016),(174,26643054691),(180,468430992672546863),(181,1315075283132653572),(182,1315079681447600132),(188,810742502202318980),(191,68725181661252),(198,10846928735012546469894),(199,10847144907794660253702),(200,722988416932649641539545645060),(201,727939572995847766944275300358),(203,1035927981531660455),(208,262470492295739760873408970758),(213,906210193905181372408134221865),(214,110514207752361),(215,302088200219650308565826420742),(217,38085074311363111413989420),(218,12685050031),(221,68723637919785),(224,102266259734690),(226,468412297619251205),(227,138554036027588),(230,8560329692229227577479),(238,9334863215206496641044),(239,1139514621721690274),(242,16913375373),(247,30239925592079),(249,30240126828564),(254,15101296848),(255,3691372576),(275,127006747828393),(285,138548599619708),(303,123151745204276),(304,68010194677408026440745000),(307,105016045502636),(309,8560194581488607092818),(315,8389361723),(322,2150158270771006118239079124811820),(326,65894390187793823386845316),(327,981897982156111924),(338,572016533283668015),(339,140200551743650),(346,572008284127944752),(349,34088887255057),(352,68726725247029),(353,2804229396311381688324),(354,4161142805),(355,215421516399346320571583840296),(356,163426825749722230154764369926),(357,887298196832829572),(358,896305396087570564),(363,69827176153135),(364,1459208065542299652),(365,1459212463857246212),(366,139102516781257),(367,139103791849673),(375,954875284611965060),(383,123156644495414),(384,12027664488512367419431),(385,9150598490336890331256),(386,12027736550504854511622),(391,14295834771),(394,6308945987),(395,1035945575865450695),(396,71939646596765414170345606),(397,1035941177416278150),(398,1035945575462789254),(399,1035945575865442438),(401,53332488560657),(402,6510329873),(406,941366134325903510),(415,76776124715046110570930261),(417,1576329145255452749),(418,8389607469),(420,981901280825409620),(421,391858252256043027),(422,4026925073),(424,15053020595190753755202),(426,923326993851793540),(428,123615875086332472095555588),(429,932334193106534532),(431,463918595878346759),(432,986377388634980484),(433,123151745204264),(434,119860593524899),(436,981897982156013608),(441,1010197458956893768208167018518),(445,127557376254148),(448,8560244123286619062404),(450,92369111253032),(451,99515802632276),(456,77380587521267340630360104),(457,986376289391894672),(458,38387453479846891496267846),(460,21103644531930654540590006004177076230),(461,69824827482185),(463,1153061706366836926),(466,563000534513369133),(478,9298059812248247607377),(502,1135030266031153300),(508,120960574890117),(519,8121049129),(520,52232909922324),(526,1819512527668027441),(527,2287666511357753573417),(529,2535563671855448907461402672087084),(538,17614360195764928077432756408097587204),(539,1747420847360221188),(550,212945636320753039272520499204),(551,138553499295956),(553,436900845800652817),(555,119688342092277903713206338),(577,9445872500153832251552),(578,1013429776953188487),(581,10134519862),(586,1819512527668027438),(604,270245118056177705),(611,887284450118410310),(616,2150158270771006118244576951386156),(617,119989097627488584571437060),(622,1639378441399271468),(626,138554371571884),(635,13503584176538181550126),(637,391858251249369095),(638,9372085523303533043797),(665,1035941177416278159),(672,4685941425714898853961),(687,14905541229739265114162),(688,3837314620635906121735),(690,29139809861649),(692,69825297096763),(696,9334863241596990316629),(702,32038674249289998237212676),(703,4464575966839121977352),(704,1751936540138848260),(705,1769950938648330244),(706,69824827498575),(707,1787965337157812228),(708,563017029805252677),(709,1751958533056086060),(710,1823994134176776196),(711,3318039),(712,1842008532686258180),(713,8389607516),(714,810730955048255540),(716,468400752277233669),(717,69822679785494),(718,60480119447569),(719,3350797),(721,69823015346224),(722,15053034108739421585474),(723,6510067772),(725,139103322202266),(726,47832917008403),(727,572023680042401840),(728,3350807),(729,13221855373),(731,109962504765494),(732,3252517),(734,2109623162728739484342333489594372),(735,9335097444174803566724),(737,3252519),(738,6510051376),(739,59380607868976),(740,3350823),(741,1769972931565568044),(742,243207025671061508),(743,1783483730447679532),(744,14352044320389790793794),(745,1819512527466643500),(746,1842030525603495980),(747,14499618272979467206722),(748,14794766178158820032578),(749,7181320242),(750,119687567288493311217205314),(751,554003234286264358),(753,3252549),(754,3318085),(756,77380660763244849845952553),(758,3252551),(759,8389492828),(760,92915712581717),(762,14942340130748496445506),(763,756685010740740136),(764,14610298737421724516418),(765,70124929224335269256724533),(766,37480722203628425615786028),(767,563000534983155748),(773,3837251556495415623687),(774,3318111),(775,80273342496875),(776,110510986133649),(777,69823015346208),(778,9445881478213142839446),(779,9408979012004802216086),(780,900800198816596040),(781,954843394345042004),(782,138553499295951),(785,1134987379439861884),(786,9335065932723052249140),(787,1143994578694602878),(788,963850593599782998),(789,819735405523927094),(790,1035908187637710950),(791,1008926177124515936),(792,810728206269186100),(793,414377899861377029),(794,2150098844208105591415721020260358),(798,139103322153156),(799,1117012568181407864),(804,53330475032593),(808,139095201030161),(810,1044945627622998087),(813,127556839186565),(815,959359089606967336),(816,8486403092793753395252),(822,1035926878865449012),(823,4021858626415561875526),(830,1148557009039925461),(837,127007083274373),(843,12683968544),(850,572025877991907383),(854,12818284592),(855,468427692459982856),(862,6510256181),(867,2150158272886847717547753259286534),(869,468430991934283783),(871,69825498669118),(873,15053020599039849799746),(875,76471494534824703021154336),(876,60480119504937),(877,572025877991931983),(878,7181500464),(879,59380607877161),(881,1116972980930379896),(883,87971266215999),(884,68726724927508),(885,53332421550148),(891,68725584339004),(899,140754603065519),(906,69826236973103),(912,1044962114592628775),(917,17614096576441723501253926498907381780),(922,4538394495273078022217),(924,69827176546359),(926,572025878663045173),(930,463922444504809545),(931,1035927977974374454),(932,69827377741886),(933,51682885672982),(934,69825297276990),(935,3837386676579804168214),(936,463922444504735766),(937,21103644531929143198848045331077283846),(938,69827176489022),(939,572017629976780822),(940,51682885394454),(941,34088551882774),(942,8302025713055632785449),(943,116558367064148),(944,118211393167510),(945,14765695157),(946,69825901346907),(947,12950091770787864870978),(948,12147687464),(949,69825901322327),(950,81922005327925),(951,544996034964226096),(952,3624304680),(953,123709823721617),(954,17614360195764021198591594200123359236),(955,69827176415287),(956,1148557008301686972),(957,9150404785519160893462),(958,3173137230899041058820),(959,69825498669088),(960,139654687866966),(961,16711139414),(962,756686656652083240),(963,1116974629257904180),(964,262470492037476332793191841836),(965,7181090856),(966,11342381110),(967,47834460618772),(968,29140078370836),(969,46733808001044),(970,17181712592),(971,1153060607929049248),(972,572008835561537558),(973,10134519894),(974,68727664771125),(975,69827377766453),(976,14295834772),(977,905311496099233937),(978,4026867744),(979,69822679687200),(980,10805018672),(981,69827377725500),(982,16710549556),(983,69822679760934),(984,9445872512792510857288),(985,32989040255012),(986,68723033915428),(987,127557644656804),(988,69825297104943),(989,45633759518740),(990,572010484829143110),(991,53332622778400),(992,887266306565939270),(993,15839592485),(994,262463237929061735117369688068),(995,3557163040),(996,34088551882790),(997,8388976672),(998,9482765992150614843474),(999,15570149445),(1000,572023680378134576),(1001,68725986951200),(1002,5704687666),(1003,15570862189),(1004,572010484829167686),(1005,108308070047826),(1006,9334592981086778081300),(1007,139103791849636),(1008,572016533216559145),(1009,6510313552),(1010,8389304373),(1011,53332622876704),(1012,6510313545),(1013,69827377856604),(1014,69822679785510),(1015,262463237818372264576912883718),(1016,2515291170608515828862765410648105),(1017,69822679752751),(1018,900812292571865160),(1019,53332488560672),(1020,68723033899040),(1021,436889300727308296),(1022,30240126844950),(1023,6509994032),(1024,4686036011750017957937),(1025,17614096561584327077549583482092593158),(1026,8559681110102084329492),(1027,32989040254996),(1028,68723168157716),(1029,468427692459999300),(1030,68725651431484),(1031,563000536661000252),(1032,7305658333200229924999),(1033,436895898602676292),(1034,47834460635158),(1035,53332153114677),(1036,14294949909),(1037,127557644353669),(1038,47833453846550),(1039,563000534983155732),(1040,83016819294246),(1041,120960574455941),(1042,14765695177),(1043,9371909852130196578344),(1044,59380607877137),(1045,69825498374192),(1046,69825498374185),(1047,53332153114644),(1048,62871669684270893737582734),(1049,7674764365755724210318),(1050,1144006672785547369),(1051,8389484597),(1052,32988100558865),(1053,4612235514761699729478),(1054,100065222246449),(1055,4026794001),(1056,68725986730025),(1057,6510313489),(1058,92369916469353),(1059,69827377668149),(1060,68725315903508),(1061,68725315903541),(1062,495453140528291910),(1063,4058752127208035762198),(1064,68725181661204),(1065,69827176489054),(1066,314470321470415540720478142508),(1067,3837386689776091471910),(1068,4058752127206894788649),(1069,572014334193483838),(1070,69827377872990),(1071,14765695109),(1072,117111142907997),(1073,468414497984487432),(1074,45633893752854),(1075,810740300024455220),(1076,8523849813),(1077,1035937873579024425),(1078,1035944471051493460),(1079,14295793845),(1080,69827377815646),(1081,3837283095438514528273),(1082,463918595878494230),(1083,572014334193565744),(1084,572013782424223761),(1085,21103644601261946496752054249915039750),(1086,139103322153108),(1087,68725181661237),(1088,69827377872958),(1089,138550679412790),(1090,138553900974141),(1091,100617394569268),(1092,855771900198133895),(1093,7268746828455278141572),(1094,139104931733589),(1095,3837386691973973729321),(1096,7674777890300112208007),(1097,247725470047715335),(1098,1035920281392980070),(1099,130299510718544),(1100,123709823385681),(1101,53332018831392),(1102,7181500496),(1103,14430052487),(1104,16912310332),(1105,14765694997),(1106,8389484636),(1107,9150404781666843664404),(1108,68725651243067),(1109,69827176046639),(1110,46733271162933),(1111,981897982156275784),(1112,3837386676580274069545),(1114,68725651120160),(1115,468430992672219143),(1116,8523702366),(1117,8523595835),(1118,140754468700269),(1119,123314344747336099095494722),(1120,1153060607592103968),(1121,14430027799),(1122,14429634631),(1123,69826370846779),(1124,34087612186641),(1125,572013781216305193),(1126,495449290224042025),(1127,68725651497020),(1128,1819512527466668073),(1129,69822209974304),(1130,981902380337037398),(1132,14428987415),(1133,1035937876733272169),(1134,123157449801782),(1135,8389402718),(1136,8389607521),(1137,122408425186410819356295234),(1138,1837535725022232626),(1139,117111143178387),(1140,109963310071862),(1141,3837359659931050475552),(1142,14905446623357811671084),(1143,56628540227631),(1144,463901001544548359),(1145,468430992672694351),(1147,68727664902197),(1148,727939573918184966781059522583),(1149,6510329941),(1150,1153045213558153376),(1153,1139534415078654100),(1156,69825901346878),(1158,16912310325),(1159,563017029805056045),(1161,563003285842878496),(1162,463901001544704022),(1163,14430027959),(1164,252559716987521837668862312452),(1165,69822679613457),(1166,121504558719036),(1167,139103322153141),(1168,8389402686),(1169,17181712604),(1170,549493036112338997),(1171,140754602672239),(1173,69827377815607),(1174,8523849820),(1175,5704704053),(1177,572025879535558743),(1180,9298064316948259307644),(1181,33539064520742),(1182,14295400581),(1183,4058752127208774099017),(1184,138550612820022),(1185,1013427027905642644),(1186,3557179412),(1187,3691421716),(1188,116560313360519),(1189,311992929976338370547801489474),(1190,47832447107091),(1191,123709823778961),(1192,563017029469773901),(1193,1783483730447704105),(1194,1747425245675167748),(1196,139103322153093),(1197,572025878663061559),(1198,959374476796403762),(1199,81917643235378),(1200,57179973738535),(1201,307042379040141845761037533250),(1202,10256777048639016419346),(1203,69826371084375),(1204,68723436593188),(1206,2576128491667288936085707345477676),(1208,140754468700333),(1209,53332622811168),(1210,138549807513654),(1214,262460819745340580137078677510),(1215,495453140125556784),(1216,572017632325853246),(1217,262470492037476332790507159556),(1218,14905446626106859135008),(1220,118208238616711),(1221,8052374130474456311964522525278231),(1222,163426221028544491710826299398),(1223,423386199232208969),(1224,68725181481013),(1228,32040297801484556246286402),(1229,463904850171043881),(1230,3837386668332997222408),(1235,495453140125351953),(1237,1787996129121157170),(1238,423386199232012307),(1240,8389115952),(1243,572008833883758630),(1249,4685941425714160394281),(1251,68723637919792),(1252,1842030525804879918),(1253,4685936917166730846270),(1254,4685941425713019543593),(1255,140754603065407),(1257,1761478),(1258,463904850170945558),(1261,90713736257586),(1263,69827377856572),(1265,4161241129),(1268,3837359658831538552840),(1269,8523726907),(1271,17613609726801645310645872814238875652),(1272,12818284585),(1275,14610393324560650289196),(1278,8389115949),(1279,495453138984509485),(1280,60480119504941),(1281,53331683287072),(1282,6510190624),(1284,262474118076930293647676858374),(1286,12818284576),(1287,563017031013433421),(1288,468426593351049284),(1289,1819524075560099884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601304,get4 s2601304 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601304 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ce04680350ee5 0xf4406c80df0dc6 0x235e0a8807b0c22 0x45646b81150c95) (w 0x235e346821301d2 0x12ec32d81250229 0x275434682130e5a 0x13f4346829d11ae)) (q (w 0x1d043ee81dd049e 0x3ac43d4115911a 0xf641f5874b01da 0x45437c839b0e66) (w 0xfae44687410fba 0x1b1a27ec3d90e55 0x13f42d682450306 0x1ccc1ec83eb08be))) (q (q (w 0x1be41cd87dd053a 0x4564468741022a 0x12d41958803065d 0x77408a876887d7) (w 0x1c8c2b987b0822b 0x516155814489fb 0x223408a882f09f9 0x13f60a587be8557)) (q (w 0x8cc244855108f9 0x49426280df02ee 0x19c40a886170a4a 0x1c8c2a8c5730642) (w 0x4540ee888d105e 0x149439641dd8556 0x7742f884a70c2f 0x45608a888d0556)))) (q (q (q (w 0xcfa0eec14b0c25 0x177423942ab8092 0x34444d814b0b0e 0xd7c216814b0196) (w 0x92435f85250e5a 0x15c402487330dc2 0xaae155811507b2 0xaae15580490e45)) (q (w 0xaaa19fc213033d 0xb122a8c0490aa2 0x1d0412486bf053a 0x84c2b885510be3) (w 0xaac23481150f62 0x15ba2a8c0490d1a 0x34c35341f983f2 0x15cc2f846c7822a))) (q (q (w 0xaac2a8868d0426 0x12608a80490ae2 0x1b1a08ac14d08a5 0x6643b442ab911a) (w 0x1a12024c2ab0092 0x12c43fa42ab8966 0x26dc390856a88a7 0x20122a8c45b0f7a)) (q (w 0x425180d304f6 0x412488670ae3 0x12cc33c45f18092 0x225429288348d8f) (w 0x1240008721894a 0x1e5c25983908e57 0x9821c8c45302a2 0x5441c887cd0966))))) (q (q (q (q (w 0x1cac14e85510556 0x225419085f10d8e 0x128c1ec84a508a6 0x1542130c0490002) (w 0xc441664391853a 0x1a4c1c8869e8be3 0x1cae12582608723 0x982249c4930801)) (q (w 0xb3c32a474b849e 0x4251878f102a 0x1da625286a08cab 0x1aaa3d8c4a50e39) (w 0x1cac1ec83910a4a 0x15c402480010946 0x205c3d843918092 0x12400083910ed2))) (q (q (w 0x15c62b880488723 0x18c400e81510725 0xc4418480e907a2 0x1fc0d686550682) (w 0x4251878f059e 0x3e42ca43938d16 0x31c34c815102b2 0x1a6434582df0726)) (q (w 0x425185710962 0x986024839104c2 0x1d1a16fc0e90b35 0x41308769125e) (w 0x9863a580490e56 0x11ea1c8c4a50de5 0x112c1b443938792 0x56c23a45718886)))) (q (q (q (w 0x165610188d282b7 0x284c15c841d0579 0x195614f82d6883b 0x1eda345c0930285) (w 0x72c286472b8976 0x112c31f474b83a6 0x83c509478f8886 0x1f360b9881a8f63)) (q (w 0x174a3eec8250d31 0xafa3fac27104fe 0x10523d8c2b90f62 0x105622f83df0a7a) (w 0x10743d881a90929 0x19e0338810883b 0xd0229ec21f0459 0xafa3d8c2e107a2))) (q (q (w 0x200e13c82310396 0x154622d874d0aa1 0x3b4121804b080d 0x166c47c87ec900b) (w 0x20be2588506902f 0xd9400c801d0595 0x55a41ac2ed05ce 0x8d4002821d02ca)) (q (w 0x9a6134829090f7 0x223601b8033014d 0x2462469c2db065d 0x1fb40768213040e) (w 0x100a46bc59b0b46 0x205a47ac45f07be 0x63a2e1c5cf0b86 0xb1411587f30336)))))) (q (q (q (q (q (w 0x30c2c185c104f6 0x66e3f6829d043a 0x143428584db13ed 0x205e2fc8953076a) (w 0x1ffa47cc3e11359 0x10c43c447ff8426 0x11540f4829711ff 0xae423b81cb08b2)) (q (w 0x52c11587bf057e 0x24061dd821d04f6 0xe663c88399056d 0x8b43f785130ca9) (w 0x84c10b8636920b 0x242e064858c920f 0x19a488c9470c55 0xddc19583d505e2))) (q (q (w 0xc8400a847b0752 0xfc42238067859e 0x24a62588195088e 0x252498c9470d61) (w 0x24a44988095897e 0x9ec45349299222 0x384088810f1252 0x21f412b80c701b6)) (q (w 0x19c1f848a78a5a 0x65404a86990962 0x384318811104ae 0x54422386a701b6) (w 0x19e43e852d114e 0x36c07080f91221 0x19c296887d018e 0x3e44ac8630812b)))) (q (q (q (w 0x19e033809501e6 0x25640380cf11ad 0x6562cd80eb04f6 0x2562cd80eb0129) (w 0x1c9c06184910329 0xdcc0f685d4832b 0x3ac4a685ad11f2 0x74410e875307c2)) (q (w 0x224a1b9c1f3100e 0x8741b9875381da 0xff42c6855e86e7 0x15a412085ad0306) (w 0xdcc150893b118e 0xdce10e81f302ce 0x19c34f81950d6d 0xb2c31e40678a5a))) (q (q (w 0xa40cd419586ca 0x157e10e88070456 0x15a606480cf0b19 0x157a033c51f00cd) (w 0x16b42cd80ed04f6 0x984248870d053a 0x66e2cc819a9127 0x1a6c29688930d65)) (q (w 0x66a449c26100ce 0xdcc3f688f90306 0x84c25988b90186 0xdce22183f08337) (w 0x228e3ac88a30459 0x18ba453c5150801 0x9a246bc4430896 0x111c3bc84190ec6))))) (q (q (q (q (w 0xe7c3b1826684d3 0x12c41c8426788f2 0x12d425486f28723 0x1d1411e874c8833) (w 0x26123a8c8570ea2 0xecc50148578fea 0xa6c10182bc9253 0x784418485790ae)) (q (w 0xa5c33c40ab8156 0x83c1db85290f12 0x7a433d86890d22 0x20c60fa850883c3) (w 0x86a498c5fd0f12 0x1ec19d41d983b2 0x214c2888744926b 0x11cc20d8556926f))) (q (q (w 0x13e4383494788b6 0xc2c1b444f983be 0xb741b985f70676 0xb8418783f900f6) (w 0x11d433f841b0752 0x154a383c7bf08e6 0x1a1c20d84a5112e 0x78429284e708ee)) (q (w 0x1c1c22c84550ade 0xafc48382b9052a 0x241a0f0c26d0d22 0x116c3d282bf0e0e) (w 0x9b43d281e104da 0x7ec0fc41e18296 0x11dc1d488330436 0x15c431b814b0126)))) (q (q (q (w 0x194427084df0836 0x7e634885550aae 0x155426a89270a11 0x11541db893083f7) (w 0x106c239847708b2 0x103c2a1827f0aae 0x86e061821304b6 0x1e921dbc1f50365)) (q (w 0x52c10982bd0436 0x7e639081e103f2 0x7840fc814b128d 0x7e607183f683c3) (w 0xadc115829b10f5 0x201c12c80c9019e 0x1c7c34f8291043a 0x16cc246421b84da))) (q (q (w 0x1640b183a9014e 0x6142bf819f0dbe 0x244292871d098a 0x1adc10d81df0102) (w 0x14c40a486450a52 0x84c34b81470cce 0x13544b882ab0d0a 0x77e0f087270aa6)) (q (w 0x76405586ad073d 0x1a14109826d036a 0x524322809309f2 0x51c0ef844b11ae) (w 0x199c39382130d2e 0x1f42055c1e10d0a 0x61c2c841b5917a 0x1e440cf80c9019e))))))) (q (q (q (q (q (q (w 0xdb41a885fd02ca 0x13a43e889670a16 0x766296871c82cb 0x84c2d186b7036a) (w 0x78413680ab0d0a 0x77e2d188dc836b 0x59410dc0670e39 0x1c7c36885430d3e)) (q (w 0x1a14109855d0556 0x2ac0da88d70712 0x2ac10981df03c2 0x2ae0f0868504da) (w 0x142415b84e7139d 0xaac342821304f6 0x2ac393855509aa 0x273c15b41b583c2))) (q (q (w 0x16e4012816c83bf 0x6142bf85cf033e 0x149438e416d89da 0x9fc138816d04b3) (w 0x139c29486b703be 0x6d4109871f0a12 0x155426a82ab0d0a 0x5b60f080ab0e4e)) (q (w 0x5b42ae81e100cd 0x13543e8821a836b 0x1a14109816d0aba 0x1c720efc1e10452) (w 0x235c1c481b502ca 0x150c11481df0ab6 0x2ac155871f0da2 0x784342821302da)))) (q (q (q (w 0xb84184893482cb 0x10543c483b50de2 0x9c40a481210c8a 0x1b4415b82bd04fe) (w 0x1c741d483890e3e 0x84c38a86df0fa2 0x155446e84d5053a 0x1a7c2ab841b11ae)) (q (w 0x5b405582ab02ca 0x2d2055c1e10d0a 0x59615f82b9041e 0x9b43fa82070dad) (w 0x8c20b6c5f502ca 0xd620dac12d0256 0x20120efc31511f2 0xc542c881df0eb2))) (q (q (w 0x116c0ad41df91f2 0x9fc10482be82b7 0x2041fc85be83c3 0x206243854f05c2) (w 0x1fec195805d05b5 0x6a42fe42098776 0x82417c81ab09ee 0x17442eb85e10c42)) (q (w 0x30c1dd89630996 0x114c17080808357 0x58c24740818946 0x14340d282cf09aa) (w 0x82610a805f10e6 0x86e1e683c706d1 0x19e4480878507e5 0x30c13086890a52))))) (q (q (q (q (w 0x24a413085430356 0x1efc22a845908b6 0x11a405585310af6 0x6ac20d87f68357) (w 0x115421084728357 0xc262fe88308557 0xaf413f82710baa 0x84c3d286d3075e)) (q (w 0xaac2a1897308ea 0x215c47443158dea 0x28143ff85f50d32 0x19fc37a831508b2) (w 0x6ae15580c30356 0x11cc18ac41b1049 0x81c0c481f686b3 0x9c43fa80b501fe))) (q (q (w 0x1b2c0b2808b04fe 0x12ec29486870cf2 0x1ec10d85a10682 0x1a2431b85f50bae) (w 0xc243fa408b8186 0x1e942fa82bd04fe 0x1944045840f0426 0xd6422c857b140a)) (q (w 0xaac0d582e106e6 0x11a405585310a86 0x14a412b408b8186 0x22e0a5808a8357) (w 0x22c23480810155 0x4b409588068103 0x11cc21086d28117 0x7c42e1430988ea)))) (q (q (q (w 0x1fb414e82790ad6 0xd6645c88bb0abe 0x1a621cfc24f0d55 0x7fc3fa43cd849e) (w 0x1a8c1fcc5f502ca 0x30c1d783f301c6 0x106c4b984750556 0x33c40344f788e6)) (q (w 0x130c1a044f984f6 0x77a2a7c2e100fe 0x1bd427b830909f2 0x20423a83a90a9e) (w 0x52c0efc4fd0186 0xea42a785b68613 0x20427e84750612 0x3ac26943098296))) (q (q (w 0x13de3fa816489a7 0x5b61dd892902d9 0xcc4195802705b5 0x157e14b85ca8ab7) (w 0x115444e80c302d9 0x5b61dd830908b2 0x16862ad85e30bb9 0x1ae22d9c32b06de)) (q (w 0xbe429486218a4a 0x98423b889d0b66 0x5b418483bb0186 0x16cc22d81268b67) (w 0x5b6184808102da 0x165c2c183e10695 0x52c0b6434b80c2 0xcc4013834a82db)))))) (q (q (q (q (q (w 0x30c17c86cb0656 0xa5c0e585d4804f 0xae411583510536 0x8743e3827b0862) (w 0x11640618477113a 0x5921a5c30908aa 0x55a2d9c5f5092a 0xa6c14b81cb0dea)) (q (w 0xae4115854f0192 0x1f1c27c827b100e 0x30c040834b0752 0x5b60a5821d02da) (w 0xf41a5ca0507f1 0x115422c80c30102 0xf60a5816d0612 0x4da0b6c02902d5))) (q (q (w 0xa41f980830836 0x98c116822b018e 0xd443c4859f043e 0x1aec3288a05041e) (w 0x9ec15c81e90496 0x115422c80c30f8e 0x1dc40408309007a 0xf404081990296)) (q (w 0x14155834a807b 0xa141164083846a 0xb842f8833c826f 0x98e3e6807f061e) (w 0x16ca142c4a50079 0x4bc22c845506ce 0xcf41b9839d08ea 0x153c17081ff0752)))) (q (q (q (w 0x1a84394839100fe 0xf425180810d72 0x1bd4041412f800a 0x7fe25886b08107) (w 0x11d41d4854f03be 0x20a0efc03d0102 0x98a041c03d0962 0x1ac2131c72b02be)) (q (w 0x116413184b10106 0xf4251808103be 0x20e2588698807b 0xf6142803d025d) (w 0xf601e824f0101 0xe7418f82dd0031 0x1fc2a78373067a 0x128c1c8812f85c2))) (q (q (w 0xf60a5803c83bf 0xf601e824b0101 0x20639884ab0df9 0xa6c14b805d10f5) (w 0x266c2bf894d033e 0x14a435b4285830a 0x1c74109828505bb 0x1bc434f803d0e3e)) (q (w 0xf4055857b0d0a 0x20d2142c4530a62 0xa540a1840b0126 0x12340a7846501d2) (w 0x1824121823f0e8a 0x145c28a81630c8a 0x13ac02f805d0b0e 0x1b2c4a6849d033e))))) (q (q (q (q (w 0x1b440c288590afe 0xf412f821305f2 0x15ec2ae82850452 0x1c7405586850de2) (w 0x14c42628453007a 0xa16223892284bf 0x97a184c44708f9 0xdb42eb431f850a)) (q (w 0x83c2e087d10a16 0xa7c14e897d031a 0x143c02387550532 0x24fc427849f12ce) (w 0x1a24348839b09d2 0xcaa1b9c2f90cf6 0x193a2cfc6df0f9e 0x167c1d483bf129e))) (q (q (w 0x4e22d9c2f9088e 0x3bc21e80b3016e 0x16c430281d503ae 0x61c1a885d90bfa) (w 0x127c4b386d906da 0xe6c27487d1109e 0x30c2d989c30426 0x150c17c8373081e)) (q (w 0x15cc229803d04c2 0xafc04e81a4816f 0x180c0ea81d30786 0xdb42c285d70bfa) (w 0x84c4b387d10db2 0x1b1437a86fd09d2 0xc7c2b980b70cfe 0x1314229803d0a86)))) (q (q (q (w 0x11fa04ec25f0a62 0x1b7c15f83a9028e 0x15cc3bc84d504da 0x2de10984470cfa) (w 0x166c04a83ff0335 0xe642cc85cc81df 0x9ec15b85631146 0x1b642cf82fb01de)) (q (w 0x1cc439484470426 0x226436a86f3016e 0x14c426286a102a2 0x2742298687088e) (w 0x97c223876304be 0x2de2238824813b 0x1fbc077c51702d1 0x84c13d822d056e))) (q (q (w 0x21bc29881aa8273 0x27429882e10af6 0x14419c41698156 0x2dc0b440518682) (w 0x219443a409d813a 0x163426988f082d3 0x61e14b80b50b9e 0x66e28783ff0931)) (q (w 0x234a0d5c20f0fa1 0x153c37882f9076a 0x14340a483a900c2 0x74c2cb85e102ca) (w 0x160c2c0858d041e 0x201c11580c9030e 0x30c0cc827b09f2 0x1b2c10e829b0e3e)))))))) (q (q (q (q (q (q (q (w 0x4ba030c03d04c2 0x18417f41658986 0x9ec1644061807a 0x66410e85ad0d96) (w 0xf4061806105fe 0x20d44814061813a 0x1de42b9826704d2 0x75e33e84e1088e)) (q (w 0x9ec40380c710f9 0x38400c819484bf 0x75c133826901b6 0x137c22387790ae6) (w 0x49a0cac67d09c2 0x274030819504be 0x49e04e83fb03be 0x75e427823d093d))) (q (q (w 0x97e27487350acd 0x13a43aa819b1211 0x18f20cdc29d0b36 0x11ec1d4832b059e) (w 0x5442db844705f2 0x49c1fd81650336 0x1f42030c09d00c2 0x170410785d709b6)) (q (w 0x127c023818d12fa 0x259c17c839b109e 0x49e14f829909d2 0x77c030824f0d3d) (w 0x6361fd803d013a 0x49a0cdc29d04bd 0x97c274893f099a 0x6541cf83cd0336)))) (q (q (q (w 0x184061819902ca 0x2740c683fb03be 0x81c031871480c3 0x92c35c40638352) (w 0x117c2788062824f 0x9bc13c83590b86 0x166c04a804701d6 0x150c1cd81270fda)) (q (w 0x1cc439486d50332 0x1bcc01e871d032a 0x1841fd809d02ca 0x18c12786a080c7) (w 0xe42031c061013a 0x1c742238063104a 0xada030c03d00c2 0x14940334063853e))) (q (q (w 0x15ea04ac061007a 0x2ac03085310a4a 0x2741278094813b 0xf40ca8066812b) (w 0x84c2d1403d80c2 0x25448f803c80c3 0x1a4414e8678807b 0x2561dd889c80cf)) (q (w 0x103c399409d8dea 0x2ae35d824d0f16 0x1712093c7bb07d1 0x25c2a441658426) (w 0x19dc1418164831b 0x1aaa0cac25304aa 0x65434f857500c2 0x1aa433b87ad0506))))) (q (q (q (q (w 0x27ba0cac25304aa 0x6a611f819b82fa 0x77e0ca827b13c5 0x30c2c384270bf1) (w 0x13543e1822a84cf 0x15d4348853711ee 0x9540ef868f0d0a 0x65410e827b0a6a)) (q (w 0x9a628e806683bf 0x33c10e887b0455 0xbee14d82970192 0x1e0217fc43f08f5) (w 0x1cec10e822d05f6 0x77c134851d053a 0x65413d824d04aa 0x9a6196847a83bf))) (q (q (w 0xfcc1ea80c11115 0x9a423d813f0286 0x30617682e705c2 0xfc2134c9f10cf1) (w 0x122a060c1510182 0x3061f880c105da 0x9ec3f286b3123a 0x1b0c13486c10cb2)) (q (w 0x9540ef86b70aea 0x6560ca827b049a 0x77e479838d114d 0x227c19b865b0dc5) (w 0xd5c1ae83d484d3 0xa4217dc441104a 0x10242ab897104d2 0x16ac09d811b023a)))) (q (q (q (w 0x9a6220847908fa 0xf5218fc2fb0e11 0xc7c130871704d2 0x54c23c835706ba) (w 0x1ad2134c44108fa 0x148c3c186431236 0xa7415d431f8a42 0xbec35986410e1a)) (q (w 0xc7c024851d0a46 0x51c134855704da 0x110423e815308f2 0x190410b88c08093) (w 0x9a62208261007a 0x12340af817706c1 0x227c2048335066e 0xaec41f86428577))) (q (q (w 0x54c0a3804904d2 0x4ec08d826d08f2 0x78c23e811d0522 0xf5422085570aa6) (w 0x11f40a9835706ba 0x1262d5844108f2 0x159209dc4b10dd9 0x98434e42698292)) (q (w 0x98430d42918d36 0x177c2b342bb807a 0x2354130834885f7 0xe7400c831a863f) (w 0xcd61ce89d2865b 0xcde22e84ef0ad5 0xafc141827b0d51 0xd6614384b88693)))))) (q (q (q (q (q (w 0x1d244b6812304c9 0x1e8c108801e8247 0x9961f182ef057e 0x110c156811f027d) (w 0x52c132861b0a4e 0x6f40db826d0526 0x3f41bf82cb0386 0x53c41c801e84cb)) (q (w 0x7e1368265028e 0xe3414e860d08cd 0x1f9c15c885708ee 0x186c375814b085a) (w 0x183c136801f0ec6 0x18ac2fb82cf0c52 0x1ad413086b2803f 0x8261df820884cb))) (q (q (w 0xdce2ea861f09b9 0x25a1bfc45b126d 0x1d121ccc53b0a72 0x1c021cfc3df08be) (w 0x152a1e6c261007a 0x14ac3324315862a 0x1a7401e829087ab 0x6c126862a887b)) (q (w 0x19c223fc0170022 0x266c2fb44b984aa 0x18c423f829d0972 0x6c008801704a6) (w 0x1474313447f8ce2 0x4400d867108fe 0x147c334447f802e 0x18a223fc67108fe)))) (q (q (q (w 0x12e633982bb0a56 0x133600d80170022 0x50226ec52b0cd1 0x12841ae83a3023e) (w 0x139c33381510632 0x70c0b088810aa2 0xab414e801b002e 0x149429686750c56)) (q (w 0x6f426684dd0cca 0x5c00886690386 0x103420041418036 0xdbc05e41bd87be) (w 0x234425e8652817b 0xab6335865d0bea 0x18aa18cc5250c4d 0x48a250c29d0a5a))) (q (q (w 0x73c1ba82ad0446 0x118422f82b90fe6 0x1ddc14e85a30a92 0x19d431585370f56) (w 0x19cc14185250a5a 0x19ac32e86650576 0x6c00b80110cd2 0x1d9c23141238282)) (q (w 0x48e26e81228283 0x186a156c29d0ead 0x6c1ea80010e56 0xf560af80170022) (w 0x5c008801b0941 0x8044e386308943 0x211403f81a7049e 0x57c00b80110036))))) (q (q (q (q (w 0x19a41ea84a302c2 0x584250831882c3 0x19a400b80110036 0x4400d84b90246) (w 0xc52091c669002e 0x18c40b0c22d0a26 0x4400d80c701c6 0x186c14187a1002e)) (q (w 0xaec33984a30002 0xc5600b80110036 0xc5618a815f0f6d 0x194c127887f0c61) (w 0x198c1ec8001095a 0xaec3398123062a 0xc5600b80110036 0x17842ad83bb1295))) (q (q (w 0x24fc20083970ba2 0x144429b8539017a 0x19742a4854d0a1e 0x12ac00082f90cd6) (w 0x6c00b82bb0ce6 0x7f433343198022 0x152c200841b08d6 0xea424c850f0a2a)) (q (w 0x135424782cf0656 0x12ac0af82830632 0x6c00b82bb0ce6 0xcac27f82f90022) (w 0xc6426a848f059e 0x12ac14182f902be 0xc5430c82bb0ce6 0x4400d847f0246)))) (q (q (q (w 0x149c31341fd802e 0xfcc20d87ab062b 0x186c1418807018e 0xc6600b801b0022) (w 0x149c33381dd0ce9 0x244413d80c710fa 0x14bc31583190ce6 0x5c00d80110c36)) (q (w 0x5c008801b0c52 0x199c22382928633 0x93c1198249003e 0x195c1c3876310de) (w 0x57c0db861b0632 0x5c008801b0386 0xc5425689cc803f 0x18ac07e840905e2))) (q (q (w 0x4400d80170246 0x7f4314824f0bee 0x5c008865708fe 0x48e32b82490036) (w 0x6c008852f0c51 0x354226415f802e 0x7a0dbc21d019a 0x57c315821d0faa)) (q (w 0x4400d81fd0246 0xf741f44011802e 0xc6a00dc0cd002f 0x20341f4401f873a) (w 0x57e15088c68247 0x70e24d83010931 0x48a0fec43f08f9 0x20042d141238872))))))) (q (q (q (q (q (q (w 0x189a149c537053a 0x14bc293862b053a 0x13a446187568543 0x149c3138011059a) (w 0x14bc295862b0c5a 0x139424742a18542 0x31c1448160862b 0x12cc000861b0f42)) (q (w 0xd541ad82a111aa 0x71a0b0c01106c2 0xc6e31f83198982 0xb2c1aa85430631) (w 0x13042df43198022 0x8a416583190c46 0x188a18cc0110332 0xc6437182bb02c2))) (q (q (w 0xd541ad82a111aa 0xd84457801106c2 0x586008835506b6 0x22bc16682cb0359) (w 0xd541ad81610bee 0x18c20b0c01106c2 0x71a0d6c16104a2 0xa8446a82bb0596)) (q (w 0xd6c1b081ad0dc6 0x22bc261801106aa 0x441b0835506b6 0x186c165886e835b) (w 0x23540b086310002 0xd841aa835b0542 0x22bc165831b0022 0x441aa835b06c2)))) (q (q (q (w 0x21bc18f42518a86 0xa8416582510c46 0x441aa835b06c2 0x18b20b0c1610c62) (w 0x12a431f82518a3e 0x6b42fb81610966 0x441aa835b06c2 0x6b60bc831482c3)) (q (w 0x188c129884b0c61 0xd6c15088d504c2 0xb36008836106aa 0x42c08786e713c5) (w 0x6b40dc811f07ea 0x18c42fb86230512 0xd5412982550c7a 0xb2c166861b06c2))) (q (q (w 0xdfc128411f8022 0x18bc15088d50c4e 0xd841aa835b023e 0x47e28e81610022) (w 0x12c400083f10c35 0x235408f86e302c2 0xd841aa835b0542 0x1e720d6c0110596)) (q (w 0x21bc31881ad0836 0x12c4000861b0596 0xa8446a82bb0c46 0x441b0835506b6) (w 0x6b60b0811f0dc6 0x153426a89db091d 0xaec31182cb0512 0xd541ad82a111aa))))) (q (q (q (q (w 0x47c371801106c2 0x18c20dcc1ad0a26 0x186c16581b910de 0x1b8c0b084b10002) (w 0xd6c15088d5023e 0x6e6008836106aa 0x12c4000861b10c2 0x235408f86e302c2)) (q (w 0xd841aa835b0542 0x18c44af80110596 0x6e420d854503f2 0x430d81ad0a26) (w 0x1b8c15d84b10c46 0xa8446a8161023e 0xd84165835b06aa 0x54400a411f8022))) (q (q (w 0x6b62b9804882c3 0x6e619c837b038d 0x7e604c84ef10b9 0x94650987b90ba5) (w 0x175404b828b0a91 0xb2e07083f48577 0xb3606c80df0c51 0xc563ea80d30f25)) (q (w 0x17d218cc14d1071 0x12a419f431b88b2 0xe840524339830a 0x9f43d9433f815e) (w 0x7540e782be86ab 0xa2c26c854c83ab 0x67441081128517 0xa0c1a6419d80b2)))) (q (q (q (w 0xb2e17182ca869b 0x184a06ec0dd07e5 0xc1c00942e38506 0x14ac3b4428d851a) (w 0x2fe05f87a086c3 0xc22173c2e71285 0xa3a1bdc1510aee 0x1aaa1bfc3cf0792)) (q (w 0x934349851d1256 0xa421cbc51f0d42 0x14841cb86a906f6 0xe5e27784228523) (w 0x40608080f70c61 0x1d921eac9070699 0x17ac2f685d708ae 0xa74287856688ff))) (q (q (w 0x1a7c41587ac8943 0x84c28e86ab0522 0xaf225cc2550cee 0x1a4a236c56b08da) (w 0x88c0cd41098212 0x1a7c14886a6899b 0x137e336893289bb 0x14320e1c47f0385)) (q (w 0x20a105c4b50416 0xcd421e447f87a2 0x106c1d487e2866b 0xcd4312869f09f3) (w 0xd3227fc44f066b 0x151631c8535842e 0xcd435484ff08fe 0x13fe49686aa88ff)))))) (q (q (q (q (q (w 0x10fc14783c50105 0x11422a9c47f06f2 0x154c19a845186f2 0x155c1ae83d28aaf) (w 0x71a2a9c55306f2 0xcd41bc84a305c2 0x4f223fc47f0aa6 0x149c27f4553811a)) (q (w 0x13fe19a86a90836 0x1a7c21f837f0a89 0x1a6c19a86a909f2 0x11fc27f869d0002) (w 0xfc219ac4f909ba 0x11fe1d4837f8f82 0xcd44128699094e 0x13a408b44dd8d36))) (q (q (w 0x1a742fa85270d56 0x1a6426e866105ea 0x1a5426c84d7104a 0x1a6c20583350d46) (w 0x149c34e41178922 0x17ba26ec66105eb 0xcd44124117822e 0x1a74330832a89f3)) (q (w 0xea427c86990a42 0xcd41f882cf0922 0x13fc25387dc89ff 0xa5406044ff866a) (w 0x8d43b88213056e 0xcaa060c2830cae 0x1a4c14986ab09ba 0xcd41d482830182)))) (q (q (q (w 0x13e434d82cf0d32 0x124427f86a7094a 0x1a6c19a83f10d36 0x304219869e8183) (w 0xa7442d40c1822e 0x14bc204869305e2 0x129429386ab0202 0x20941e94101887a)) (q (w 0x40208bc35706ba 0x1a9c19a811712b2 0x30435484b90203 0x417a40c18d36) (w 0x45c3d586aa822f 0x1aaa08bc4390506 0x141415f42f58a4e 0x10cc141854d08ee))) (q (q (w 0x22dc47843578296 0x1a9c1b0843c89bb 0x52c34f44f98972 0x1416295866c89ff) (w 0x10f22abc0fd0c21 0x156e25c86a70a4e 0x1a9c21e850505e9 0x274c21e42f58972)) (q (w 0x1a4a2b2c4b90d4e 0x1a8442d829d0a5e 0x422186c2f1061a 0xc3420480e9055a) (w 0x10f417a855b0d56 0x42627c84b90d4e 0xc12156c2d11025 0xb461958333008a))))) (q (q (q (q (w 0xbd622e83ab08e1 0xc16240833508f9 0x15e41ab869f02a2 0xc362a185270a62) (w 0x274c20d82f106fd 0xd840a583bb08ee 0xc3435481090d32 0xddc080832c86c3)) (q (w 0x544295847b0d42 0x18f4223810913a6 0xc3435483610d3e 0x148435341018a62) (w 0x111414741018202 0x13a417d430d887e 0xe0c17742fb853a 0x9543474037806e))) (q (q (w 0x77e1c581de85df 0xcb61ef83e107d5 0xd861a2851306b1 0x5d424481e30465) (w 0x1a04130868283c7 0x24c1e480a886ef 0x1a3425a86f88153 0x434e437f88a6)) (q (w 0x1c5a1c1c69b0d4e 0x159a1c5c70904c2 0x14dc47b82b70a02 0xf5431b43eb84fa) (w 0x36c070835a87ab 0x10fc222836888e3 0x156e108834c89f3 0x1e2217fc15105fd)))) (q (q (q (w 0xae42a681e906da 0x15ee45a8277057e 0x8ca2c0c5130f5d 0x134121417582ea) (w 0xc4c4e9404d8482 0x1fac1b6866e8627 0x7d442e4585817a 0x111431f45978e92)) (q (w 0x129444a459f887e 0x16c60a9868a8b57 0xdca131c4c304c5 0x129c2a043738992) (w 0x150600886148993 0x97a097c263025d 0x12b442c425f894e 0x416082888884c7))) (q (q (w 0x6da2d9c4b5102d 0x52c1a541b78186 0x15ee452857a8697 0x16de37d84ab0e5d) (w 0x5fa2dfc4b30d1d 0x205417881b9059e 0x425183d904c2 0x15341b882c282ff)) (q (w 0xa0c068843907ce 0xf640bf80eb01da 0x1b1c13085bf0642 0x214400088670492) (w 0x413085bf07b2 0xf942fd82c082ff 0x5fa0dcc27d059e 0x41ec85bf10fe))))))))) (q (q (q (q (q (q (q (q (w 0xb3c135417f84c2 0x10e406383e702b2 0x425183d91092 0x93c354415982fe) (w 0x5660bf826102b2 0x9ec069880712e9 0x5fc13081590fca 0x124c42e415982a2)) (q (w 0x9ae00882a682ff 0x89a161c4b10df5 0xdfc3f280830fb6 0xb0c21c83910a62) (w 0x40ac826107b2 0xdc6009811e82b3 0xf962ed89990a35 0xe0611381710701))) (q (q (w 0xaee1a885370575 0x117c4ef8655012d 0x152a249c53708c2 0x90228dc539081a) (w 0x232212dc25d04b6 0xf4381425d8292 0x4ac3d545c384c2 0xe3442e45d78252)) (q (w 0xf4340438f871e 0x7d424f45d98d1e 0x14743a145db83da 0x17b612984b88bc3) (w 0xbbc28f899b0e5d 0x178412986a9053a 0x1aa2177c24d0d82 0x17be12985e1925e)))) (q (q (q (w 0x12a417dc18505f5 0x17ee2c085668be3 0x180e22f84610341 0x12b4302c1850e9d) (w 0x183e21f88248c13 0x16fc4ba824f0bc1 0x17bc2f0c73f0002 0x17862f0824d0d82)) (q (w 0x24e20c3c8ef030d 0x19431145ef80ee 0xc3c2f7461380de 0x22404f83bf0df6) (w 0x52412e82950286 0x54408980590426 0x226127868f01c6 0xadc153826d02e9))) (q (q (w 0x16c424082950af2 0x31408d88350792 0x224326861311ce 0x93c34786730426) (w 0x38c12981510226 0x27e072823a8113 0x22341fa40e58112 0x10fc04d800f0126)) (q (w 0x8243268823088a 0x22411d80e50df6 0x93c2df868f02a2 0x3e129873f01c6) (w 0x1c92044c43f0ec5 0xbb411d400f801e 0xfb2072c0e307ea 0x282062c0c50236))))) (q (q (q (q (w 0x84418c84770262 0x184c32683bd029a 0x3940898059018a 0x3c347846901c6) (w 0x3142f740a1849e 0x3c23480e30226 0x27e050809f0142 0x11d420684310635)) (q (w 0xaac3c440a188ee 0xa6c05083b90762 0x9fc138864910ae 0x3c3728737057e) (w 0x93c3478211028e 0x250404f814f0c9a 0x1a3c2df89cc801f 0x1b04178872f049e))) (q (q (w 0x1cfc29784090a56 0x1c6429387430a42 0x682007c0e5001e 0xfbc1f483db07ba) (w 0x2734295872e813f 0x178438c840905e2 0x1c2c12785bf0d1e 0x1c6407e8743001e)) (q (w 0x2504007870b0bc2 0x178429387188143 0x3e007870b0142 0x3e00782530e7d) (w 0x14e426b80ff127d 0x2862a5854d0a1e 0x284062c5250d41 0x28634a828b04ee)))) (q (q (q (w 0xf0c28581f5056d 0x17441038601069a 0x153429c84d70732 0x28434a86a30a96) (w 0x1a7420d830d0712 0x1a9c08b869b0202 0xd22072c69f0522 0x51c1e88639042e)) (q (w 0x18e207fc30508f2 0x4c634c85350ee6 0x126a034c31100d1 0x9020bac4ed0302) (w 0x52c3e94181903a 0x84628b888e8343 0x1a7211dc3ab08e9 0x237c354429192b6))) (q (q (w 0x1a7421e845b054f 0x4160aa8104860b 0x1a9c252852f0705 0x12e41f1852d0d42) (w 0x124c14c825e861b 0x247407f4311926e 0x1a5414183110d32 0x40421e86a90d3a)) (q (w 0x1a8425c86a70d36 0x1a6c080843d0af2 0x1a7c2ae84b90d4e 0x10f4354869d09be) (w 0x12e4353869b0202 0x11da07fc52d061a 0xc3621982830af6 0x127a07fc0ff110d)))))) (q (q (q (q (q (w 0xa9a0f5c1e703d6 0x11ac2d042a7887a 0xc6614d858a8623 0x1aa218dc02b05b1) (w 0x13641054117822e 0x1aa408082908417 0x3fc349869f0212 0x3b411c81ae8523)) (q (w 0x5fc20186db0e92 0x41ec845b0fb2 0x1a9c19080ff0d26 0xa4434d85370972) (w 0x5fe08486a90d3e 0x6be07f829d0d25 0x6bc11cc5051101 0x424354817f0d3a))) (q (q (w 0x159c28882ac82ff 0x1a6c34a850512c6 0x20c1dd86cf0202 0x1a9c0bf869905ea) (w 0x6bc11c869f0972 0x1a7c080869b085a 0x12e4353869f060a 0x1a9c1fd82a682ff)) (q (w 0x6be34f84590972 0x52c46f84550619 0xfec21e86a90d2a 0x6bc34f84b90d4e) (w 0x8e60a5830c835f 0x12e435385250ed1 0x45a0bfc17f0d56 0x11dc1dd86990212)))) (q (q (q (w 0x1a6c34f842d02fe 0x1a9c0d7869d0202 0x912080c4ff0972 0x61425689cd11b2) (w 0xcd41f94109853a 0x1a9c34e81590d36 0x40208bc1010972 0x304062417f82c2)) (q (w 0x36c318817f051e 0x56434d811701c2 0x40425c86a70d3a 0x3041e785448183) (w 0x1a9c21e86a90202 0x106c05040c18972 0x1aa4141815308f6 0x304080869d087a))) (q (q (w 0x12e435380830d32 0x219c03e87b08107 0x40425c86a70946 0x1f4072813080fb) (w 0x11a404183210506 0x40434e81590d36 0x12e4353843d0d52 0x10f429a86a880fb)) (q (w 0x1f431c84b90d4e 0x1f635585270d56 0xa4a041c5650d51 0x1a4c04180a18506) (w 0x1a4a041c07d01fe 0x30603e80ff0142 0x304354852b0879 0x1262060c4b90d4e))))) (q (q (q (q (w 0x1a8433687690942 0x1f404182f10182 0x12e435380ff0d26 0x20e1d1853280fb) (w 0xe8c04183650519 0xdf400a83d28183 0x23403280ad014a 0x120c3cb88d4802b)) (q (w 0x110422488d4814b 0x3961b78588818b 0x3fe14e81850bf5 0x406089807904ad) (w 0x1f208bc2070f11 0x89426641318492 0x1c642f0870a82ff 0x7de3f981f6835f))) (q (q (w 0xa8c0f784f50312 0xa3e13a88a88313 0x1d6c12181ed0869 0xe3423b4243843a) (w 0xa4e14489de8523 0x1c32153c7e50dfd 0x1c0a156c71b02b2 0x8c217ac71102b2)) (q (w 0xa1e14389df03a6 0x1c42017c02f06b5 0xf3438743058b86 0xd263f286b2866b) (w 0x1220dcc1b9101d 0x144c47b434d8aee 0xd96471841c86b7 0x45a186c51b0619)))) (q (q (q (w 0x83c2a6827709ae 0xdf626b854c822f 0x93c03e4383885e 0x9f40dc881e849f) (w 0x11c0db41b98856 0x166c3f6822f036f 0x8fa1d1c21d053a 0x6de10e8241036e)) (q (w 0x14120817f0489 0x87420f417f846a 0x74150831e8757 0x112422380130032) (w 0xa7413e83aa8027 0xec61dd81a08543 0x141d587530f89 0x1a3a1dcc21d046a))) (q (q (w 0x76c04343bd8506 0xdc2043c0ad014e 0x112c00cc01d0032 0xf2c00c40a78886) (w 0x1eac095822c815b 0x76e141821d05c6 0xc621b8c51d0d21 0x20243c24319852e)) (q (w 0x93433c87a1018e 0x21fc03e43c38d02 0x98417783d904a6 0xf36455850a84a7) (w 0x144406484fb1319 0xa241d2854b100e 0x1a3a1eec433043a 0x183c1b443ed8866))))))) (q (q (q (q (q (q (w 0xf2e1bf83cb078a 0x283c23082a30575 0x259c42e888102be 0x3740bc441d8a6e) (w 0xc427184450bee 0x1cac1a08487038e 0x128c2d583cb05c2 0x7ac3fa40318d1a)) (q (w 0x119206ec5a7057a 0xc41bf41798a36 0x86c03985f68063 0x2c31b80f7020e) (w 0x15c422384430d0a 0x13a4440868f104a 0x19c29586910d0e 0xc1c29384090a5e))) (q (q (w 0x1a441de87aa8017 0xfcc20d80738a4e 0x41e32f887d0d1e 0x8ea0f5c3c30cfd) (w 0x10cc40f421b88b2 0x1484341430784fa 0x7a4401813686ff 0x7aa09bc2b9057e)) (q (w 0x1f942a585110e8a 0xef4341851f0d0e 0x7a6347852107da 0x135c0b585b90bb9) (w 0x207c2ff82c1019e 0x1a2433d87cb03d2 0xfb40a583bd0d06 0xfe20f4c68f0a42)))) (q (q (q (w 0xdf4239845508b2 0x1a2433d82490cf2 0xef40f4807d0d06 0x1a3c29083ed0296) (w 0x7ae27883cc83d3 0x92639b803d0e09 0x26043a684970f79 0x3941da833286fb)) (q (w 0xf9405c840481cb 0xca42c385db065a 0x7ac2d98a0f064e 0x12dc0d884f105ae) (w 0x17402d839b0a6e 0xed436f41b18186 0x6c404b840f0576 0x6c6061839b096e))) (q (q (w 0x173c2c680b91355 0x100c193820b0ba6 0x117c20089370b2e 0x14dc0d8834f07be) (w 0x2e6061805d00b6 0x1f2071c0e300f9 0x36403e41b18466 0x37e06f807c81b3)) (q (w 0x1f20b8c17100f9 0x8a412b417782ee 0x8ce3b1807c8417 0x1f212bc86f00f9) (w 0xe1c03e4329923e 0xd3e1148948865b 0x1f2113c22700f9 0x8a444943878cb6))))) (q (q (q (q (w 0xf36473807c8787 0x1f20f1c1e300f9 0x22403e43818702 0x3e007807c8113) (w 0x40203ec2cd00f9 0x147c38141018452 0x1f940d742298e12 0xfb64e485a4859b)) (q (w 0xf7611a800507b9 0x107e11482610e21 0x2b2215c7a50d19 0x79424740ad878a) (w 0x182c2c641e5807e 0x106c3f4419b8336 0x284a21ac723085f 0x52c2fa85a703c2))) (q (q (w 0x7405f8760887b 0x764128445087e 0x1e8419d804f005d 0x64056828d05c2) (w 0x2094222843f0022 0x1124146401d803a 0x84411f402f8882 0x61425686ed05f2)) (q (w 0xa74292870c809f 0x84613085e0817f 0x17b410e87af0f05 0x1c4412686b5030a) (w 0x95438b86830a3e 0xc6421b428d8e2e 0x7c40fa87c8886f 0xe9429d857c887f)))) (q (q (q (w 0xf2404344438a96 0x1164186444b86a6 0x1a0c34283bd08e6 0x18d428b8174861b) (w 0x1c7c1448791045a 0x23fa232c6850e3a 0x85443b44218842 0x856346872d0c96)) (q (w 0xf418281390d05 0xde444e83d70c3a 0x210c32641398752 0x119439243d7860e) (w 0xcec18580a707ae 0x4e6020841b0272 0x111424288910031 0x1b441282e10c1e))) (q (q (w 0xf5e165830f023e 0xd2222c3c71121 0x154a01ac33b00a6 0xd4228841701f2) (w 0x4e422280a7029e 0xd603680c70186 0xd209cc4bb0399 0x4f201ac89f0b56)) (q (w 0x14c087c417021e 0x153c19e845100aa 0x95c01a84c3025e 0x227c03681390f42) (w 0xb2c187811f07ae 0x71a01ac2e1104a 0x130c097854f06f2 0xb2c187811f113e)))))) (q (q (q (q (q (w 0x62097c2e1104a 0xe7402a8053021e 0xb2c187811f0f42 0x1cfa029c82506f2) (w 0x1a3439180a71082 0x65c0df814480ab 0x1d0409280570a52 0xd741e383a1042a)) (q (w 0xcf425184c100aa 0x4e412b83a900a6 0x47c1eb803500da 0xb8441282cb061e) (w 0x31c1834053825e 0xc2c39180a70e7e 0x14c1a0833b0982 0x47c03683d7006a))) (q (q (w 0xb2c1708257061e 0xcd201ac8250f42 0x21342004053888e 0x15622c84eb05fa) (w 0x52c33d830d0d1d 0x1474346406d8d0a 0x150c13085d9021f 0x10cc036412f8d06)) (q (w 0x1762036c4690d1e 0x82c07141398422 0x54429781071312 0x23c04341078a62) (w 0x11c40aa80e100ca 0xfd41e483530ca6 0x5541e4844b111a 0x152c29c8116810f)))) (q (q (q (w 0x106c14a83bd056e 0x1bc1c283930b62 0xf433d8689010e 0x41c34181390712) (w 0x4e2043c09302aa 0x18dc08386830a6a 0xb840284087810e 0x14c401884530796)) (q (w 0x128c0838683007a 0x13e43b983d48063 0x41c3418139010e 0xbcc012898280a3) (w 0xfc4167832b0666 0x8b421d84270442 0x38c020881f0462 0x1a2406382830cbe))) (q (q (w 0xfcc1d484f90cf6 0x4e4018808709f2 0x41c34180510cfe 0x21c27c894e8063) (w 0x4e429a86370062 0x1b2018c1070d06 0xc4342803d07f6 0xcbc16783f480a3)) (q (w 0x21e08982f100b2 0x1ca047c5270d21 0x1a1421980738a86 0x41e02886830062) (w 0x11dc11c838d11bd 0x1a1a08bc54b0a72 0x14ac178806701ba 0x23ac4e985f50a5e))))) (q (q (q (q (w 0x15744948257059e 0x19fc344814b0efe 0x1a0c33d80310d0a 0x14bc03340dd80a2) (w 0x37413d82b90273 0x52c02886830aba 0x1a0c04780310d0a 0x15c2018c45300a2)) (q (w 0x1a3c02886830016 0xc44128031020e 0xc6290868c8017 0xa7c0c640518016) (w 0x27ac2b3876b08c2 0x144341867b10a6 0x147c34384e90a6e 0x150c1de800b0d1a))) (q (q (w 0x41e0a983d481bb 0x374348857508fa 0xf5209ec00b0d1a 0x13e408384810792) (w 0x3743488575027a 0xdc206ec00b0d1a 0x241c31b867f10f2 0x11f423c8153015a)) (q (w 0xbbc2bb8447069a 0x1a3428f868701ba 0x4bc0f440dd8016 0x1a14028800b0d1a) (w 0x934346410781ba 0x2424343412f8016 0x14441386910a3e 0x4bc03380dd0d0a)))) (q (q (q (w 0x2e005868d020e 0x13a42ae81390ad5 0x8ac0e9850880a3 0x25f206ec279041e) (w 0x9bc29e404b8096 0x8440288682820f 0x146005868110e2 0x4be00588fb0d01)) (q (w 0x233a09ec4390b25 0x23a0a2c7890846 0x94c346418d80a2 0x65e005868102b2) (w 0x6343418159021d 0x144348812f0d0a 0x1ee2028c00b0d02 0x72c3d9410f853e))) (q (q (w 0x5640368684825f 0x1a34036c68306ee 0x14ac00586810a3e 0x20ba028c0510d0e) (w 0x22fc3f4418d8776 0x1a0433d86890baa 0x83c4bf41bf8016 0x1a1c27484a7037e)) (q (w 0x73c2e541bf88ba 0xed4303850b0a0e 0x19ec344814108c6 0x73627484a707f6) (w 0xea41df894f0c6d 0xdcc1578144841f 0x83c2858507039e 0x7341a384130ace)))))))) (q (q (q (q (q (q (w 0x13a4253867b0d12 0x1a1c02881bf0d0a 0x51600586810a56 0xeb416787d70a0d) (w 0x14426281451422 0x1a1c27484a70642 0x27aa0a2c5210a56 0x177a0dfc68709d2)) (q (w 0xeec0e6c1eb12c2 0x7ae34384e9094e 0x83c0e6c4e90399 0x7ac3428687094e) (w 0x51629581bf028a 0x262ae81390011 0x6fe06385570c6d 0x2629580090d0d))) (q (q (w 0x216c2f583010bbd 0xe340f5c5cb0ace 0x141c38a81ab055e 0x27ac2ac84d50fa2) (w 0x13a413683fb0d12 0x7ae46381ea841f 0x79e45581e70bbd 0x1a1c0a2820f00a1)) (q (w 0x83e004868f0a56 0xfec344813903d5 0x241a09cc4e90aba 0x117404c86850ee6) (w 0x26209cc67f0272 0xfa20f5c38d13fe 0x178c28a83e70636 0x13a423584570386)))) (q (q (q (w 0x1a143d4847a8387 0x73c3b783a90386 0xfec33d868909b6 0x2c34084e903d6) (w 0xa7c2b341ab8356 0x1f441b685fd0826 0x4e40e681e7071a 0x83c33d84e90356)) (q (w 0x514295868700a2 0xc429585ab0012 0x1a040368009811e 0x65c34140318016) (w 0xc434681e90d0a 0x26005800906ee 0x2c34088690421 0x212c108403186fe))) (q (q (w 0xc6018837080a3 0x1a0c004841b00e5 0x1a04018868d02b2 0x149c341406d8016) (w 0x1ce005868102b2 0x1a0c4e982f110b5 0x4e6005868102b2 0x3ec48b80c10285)) (q (w 0x236c09c829500ce 0x1a440ac86830d0e 0x19e005868100e6 0x1a340ac83130d05) (w 0xda400586810062 0x1b434784490882 0x54403340738012 0x24224844100e6))))) (q (q (q (q (w 0xc4346806d0d1e 0x1f24023875a8063 0x19e28983a4808f 0xc4342842f0011) (w 0x284c2d340318cfe 0x113c297837680db 0x1ce234800b0012 0xd2c1e081bf0821)) (q (w 0x11dc039838d0cf2 0x113c0a583770fce 0x2420d867b0d12 0x2c34084690062) (w 0x2c0cb86848017 0x23c48e800880e7 0xef434780730d06 0x3dc05185f6811f))) (q (q (w 0xbc1b483c50ec2 0x2432984490882 0x1a0c0058685113e 0x26047803100e6) (w 0x182a005c4410025 0x66c2e94013896e 0x157a018c235000a 0x1343ad85c10536)) (q (w 0x1e10e80070166 0x61c11e83e110e9 0x2042026c235000a 0x6c4196810b0222) (w 0xadc0c0826d05e2 0x58c182817b017e 0x84c0d2857f0346 0xc12039c261007a)))) (q (q (q (w 0x8743ad8915017e 0x1902047c261007a 0x12dc047814900e6 0x1e22039c03d04c2) (w 0xe6c20a8333076a 0x14942c6870d005a 0x4b4090827f04e2 0x5f411e82b70fea)) (q (w 0x6942bf81a3060a 0x92401e8235000a 0x3ac13084b70a86 0x1ce109807301da) (w 0xc142b982f90bd1 0xf414e80bf055a 0x642047c261096e 0x16ec3fa827f02fa))) (q (q (w 0x16c292858d0786 0x13c039830500ba 0x23c2d682bd056e 0x8d400284b70426) (w 0x92401e832108d2 0x93a027c2610a86 0x11a429280738786 0x15542708540811f)) (q (w 0x216c051c2ad0ae6 0xadc0b4826d01d2 0x24047830505f2 0x15ba059c03d009e) (w 0x75c15684e70ae6 0x2cc05fc295053a 0xf4047830505f2 0xc7a059c04f0012)))))) (q (q (q (q (q (w 0xdc01980490152 0x5c411383810fbe 0x85c32085250786 0x98401e8469097a) (w 0x87416440338402 0x1b2c1278235000a 0xacc1908033060a 0x51c05982b10b5a)) (q (w 0xce02780090962 0x1c3412f80730609 0x2cc15880330ae6 0x12c401e8469028e) (w 0xce130804f0012 0x28a01bc03d017d 0x9b4074815104be 0xbe401b82b902d2))) (q (q (w 0x12c4019808f060a 0xce01e804f0012 0xde13081350f0d 0x10aa00ac14f0029) (w 0x1e1c13d80498f1a 0x50a027c03704c2 0xf0c18b8057048e 0x14a40b08065011a)) (q (w 0x52c0a487230c96 0x1afc07a804f028e 0x38406d86e3006e 0xe2c19082610f0e) (w 0xe2c43e803787f6 0xe2a027c43507f6 0xdc02783fb1046 0xde07e8717024a)))) (q (q (q (w 0xe3c27984610729 0x15e40c854a809f 0x1c6a039c42d0d65 0x1c32047c70d04c2) (w 0x56435a40a38372 0x572054c6b70d66 0x1bdc2fc826706be 0x14dc4a889250f56)) (q (w 0x33406a83d904fa 0x2ce13e88070d4a 0x2fe32082610c85 0x20a2060c5310519) (w 0x4c435a40cd877e 0x3d60a7868a81ab 0x174a07bc4ab1161 0x32c2c682770516))) (q (q (w 0x48625980008217 0x4e638080350de1 0x252a0a2c0350e11 0x152c20084270876) (w 0x1274275850f0a2a 0x5760c282f904c6 0x20b4c4a50001 0x22040c7410102)) (q (w 0xd437d406b80d6 0x15e02b880682e3 0x1cb20c0c0350d61 0x19020c3c4a70962) (w 0x646321864b02b2 0x65e35a803d04c9 0x107a0cdc2110491 0x54c1c941a5860a))))) (q (q (q (q (w 0x5d6254817482a7 0x2920d5c6a50421 0x14dc09940a591fa 0x13e17e804e8267) (w 0x1df20d8c16710f5 0x95400441bf8186 0x73642382108387 0x220e7c2190011)) (q (w 0x12f4004416f82de 0x79e261800883af 0x220f4c4bf0011 0x1fc004407980f2) (w 0x1d603a800880ff 0x22038c0710011 0x5cc00441eb8496 0x83e127800882e7))) (q (q (w 0x1312004c1a70011 0x66410541a78332 0x82e1ad87b48333 0x8561fd80330669) (w 0x2140e78071015d 0x16d4001816a80e3 0x9e42c7858b01e2 0x8b4117849504de)) (q (w 0x8fc0db82410316 0x66403f4003843a 0x85c3fc40af8226 0x1c644ef871a81e3) (w 0x86621380968317 0x89e14482930f56 0x47a117c03d0dd9 0xee2079c0f901e6)))) (q (q (q (w 0x201c1ac80cf0192 0x75c0b9881a81f3 0x1024041814282e7 0x8e6462885a8107) (w 0x37a11fc52b0e39 0x2512123c1130332 0x2cc1084249818e 0x92e1b5894a8167)) (q (w 0x1adc0c287ed0bd9 0x147c38e81c3049a 0x61428e8726830b 0x12cc0fc8226830b) (w 0xfac14c81330426 0x1b440f5813104fa 0x61439183350e4a 0x28435b422787f6))) (w 0xfec19a8725044e 0x113c1850e46 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,2150190459630211200735512759746600),(2,1491011),(3,262474117966281354402810994707),(4,8560081975006121230376),(5,139103322218702),(6,76170886807767536089759877),(7,16912449588),(8,163),(9,4464440855001540378631),(10,1008916279506116743),(11,50583239294995),(12,14631420108),(13,50583239565331),(14,123709488275657),(15,1035942826683719814),(19,257522661221307970811783872528),(23,76472860120872193237770402),(24,144297005019182631150448742424893144055812),(25,76472860089295311148228663),(26,1745097),(27,1139547055301001289),(28,17614218290707897049534109230584750124),(29,6241632277),(30,139102516093015),(35,34088551882759),(36,1116958682312523808),(37,262464748901864310168371920935),(38,17614360247762943494430723688135712772),(39,572025879065714767),(40,5839167541),(41,9335047914476721348704),(42,468430992605634639),(43,7858875992427926577205),(48,69823015346217),(49,69823015288879),(51,563017579560869933),(52,8560329696077853892743),(53,9195020328),(54,14905541226990620082220),(56,7674624745369370665000),(57,954863183070994486),(58,9195003944),(60,9731907624),(62,963852242866847796),(63,13490004008),(64,76775940166527386445865045),(65,8486470657790193172630),(67,64382642419278753638973513),(68,123709756710964),(69,51130982113313),(71,1144053407936053374),(74,58830852202569),(75,37782953658532082238308398),(76,57180980633648),(77,1135026966690889852),(78,109958344278113),(79,32039928803546089866297350),(80,8523849783),(81,76775349789611552450289717),(82,77380587521265141607039062),(83,139103053717710),(84,7896161326732369723446),(85,876598),(86,123709689569481),(87,74960817226967743250726965),(89,38387305874368003976912949),(90,1819512527802261548),(91,139103322153161),(92,314474553374853466127446908937),(94,468425493705203782),(95,1139528367697166352),(96,16711860310),(97,67),(98,9335065932723589333078),(102,59380607819793),(106,117653515976756),(107,120410818699412),(108,10000425012),(110,495453137172578349),(111,10000310324),(113,14295408692),(114,4612235514761699729416),(115,8389115945),(119,468430990323638319),(120,68723033767953),(121,1237124),(122,113812205387921),(123,36573806401422976568713257),(124,309517049565568571441141923881),(127,572017632728244265),(128,74960116151608252793233461),(130,1013414382045110407),(131,3959857172),(132,7932671975375149391913),(133,2535563671553217398503552250331140),(135,8523595823),(138,53332622778385),(139,4612122918173207396384),(143,9798992004),(144,66526292647977),(145,68725181480980),(146,136349576364152),(147,414377898989232148),(151,270246217769164845),(152,1499188),(153,69827377463343),(154,9999671349),(155,2150158270771006118242927549612052),(156,123151745450056),(157,954873080286355540),(158,8389607509),(160,262472306053458114634320543810),(162,136352931709012),(169,123709823770769),(171,144294180267714720978730915843553859092484),(172,123703179010133),(173,572010484829118496),(174,11510719355270048615104373936918300189038838472745),(175,69826370822199),(176,15101190279),(178,6510051369),(180,66527366406229),(181,1315075283132653572),(182,1315075283132653589),(183,95118829854760),(184,138552760303688),(185,127007888285736),(186,56631425884201),(187,11074052148),(188,105785658358789363949223996),(191,32038821863774984626946052),(192,117110202761270),(194,16711942240),(195,136354877743177),(196,572013781216280623),(197,9372081014205542219836),(198,544996035299909705),(199,10847144907794660253702),(200,9150598488138068394000),(201,727939572995847766944275300358),(202,141304157642848),(203,1139528365683712054),(204,136351656091689),(205,68177841971287),(206,48362493268556455063363593),(208,8389402704),(210,1139537163924963430),(211,1117020816129196073),(212,17613609736706072651362042559250710532),(213,572004987136761911),(214,140204712927451),(215,138552828133500),(216,2150150837085366486082543937691666),(217,38085074311363111413989420),(218,51130847756321),(219,3173222820734921252885),(220,1044903839536947253),(221,68723637919785),(222,51133398310982),(223,387322213545590788),(224,102266259734690),(225,2039848),(226,468412297619251205),(227,138554036027588),(230,69824827531317),(231,97318390079528),(234,7315234848),(235,15638257704),(236,123157584068704),(237,69827377422389),(238,69825498415159),(239,468430991934496847),(240,3020234784),(241,127554959867956),(242,9298041808846465335429),(243,15638011944),(244,128108608430120),(245,1499176),(247,30239925592079),(249,30240126828564),(251,38387453335714109019439118),(252,572025879132758064),(253,77380661434329030999212080),(254,1153045214363558048),(255,900819989153259574),(260,57179503927313),(261,68726724927524),(263,426024),(264,8322211925),(266,9334597489634342150199),(268,37782953672042881120419886),(269,436896997912944672),(275,123153825923159),(276,116556286443604),(279,9334953287748799856712),(281,14765695028),(284,7932775561465181298750),(285,436900846203641888),(287,123159731552352),(289,17614360195764928077464281604348329988),(291,74960116151608251987828777),(292,9999654962),(293,2555846082366163945044986089291842),(296,14905541226990418739244),(300,140202765762656),(301,33539064520726),(302,4161085457),(303,572013783363952702),(304,16979255381),(306,1139528367697477686),(307,309517049787010576661472133124),(308,3557105681),(309,17114325164),(315,8389361723),(322,140754468741333),(323,572025875709927444),(325,8389361709),(326,14362280022),(327,68725651234869),(328,436901396831920160),(329,69827377856565),(336,572025875844210729),(338,572016533283668015),(339,963886876879142965),(341,53332421566496),(342,9371959417022582866041),(346,572008284127944752),(349,2576175536713438473953523349798958),(352,68726725247029),(353,1135017065582633065),(354,4161142805),(355,215421516399346320571583840296),(358,1135024768069312565),(360,807168341448901064183173947460),(363,69827176153135),(364,1459208065542299652),(365,1459212463857246212),(366,140202765713462),(367,83021651173429),(369,69827377422368),(371,123709353992340),(375,16913473660),(378,8486515701484524347494),(381,572014334193360937),(383,123709756711120),(385,9150598490336890331256),(386,1139537163924217958),(388,1153060607929000096),(392,144297005506052080687230254271076388880450),(394,5704810549),(396,1751958533391704108),(398,1035945575462789254),(401,53332488560657),(402,6510329873),(404,139103322153012),(406,81922609545268),(410,1139533865389334624),(411,69825498570814),(412,56628540153892),(415,7637744768020833730696),(417,1576329145255452749),(418,8389607469),(420,954863184949723189),(423,116558232870965),(424,15053020595190753755202),(426,68723168157732),(427,1024097),(428,562979093835259945),(432,68723033874473),(433,123151745204264),(434,314468810091802611547631951904),(441,4575283464424686731308),(445,139104932864213),(446,38387195238944507204976679),(449,68725986926652),(451,127556838793268),(453,1139547059529613432),(456,126457259958377),(459,21104030009140724628202379155176013868),(460,4612240021110173220910),(461,69824827482185),(463,572013783632502857),(465,4685860351023115575332),(466,563000534513369133),(469,279256165937225769),(472,8389402697),(475,38085258972461381534007340),(481,9372085527150213128245),(486,117111142899764),(491,15101239497),(494,4612122915423690072104),(498,302088200514816231442559287346),(501,69827377479733),(502,2211045118801780238390740793073710),(508,32039854985043497655394336),(519,8121049129),(524,126457259827241),(526,314474552969110681943133405239),(528,262472608211071987804788867116),(529,2535563671855448907461402672087084),(539,32038858757263131979063300),(542,2576128492271862535370161540005929),(543,61026586763311),(545,20771337597356400662571190830609244164),(549,68009715026025071334457476),(550,212945636320753039272520499204),(566,4685968444013792444464),(575,8117526774058777649222),(581,10134519862),(611,887284450118410310),(612,572013784102264905),(616,2150158270771006118244576951386156),(617,14647106643980540108804),(622,3837386691972967055367),(626,138554371571884),(635,1819512527265316896),(638,6510329929),(653,68725852823612),(666,1024017),(670,32989308690452),(680,70126220505421030774784055),(685,8388943889),(688,3837314620635906121735),(692,1823994136525709318),(703,4464575966839121977352),(704,69827243204646),(705,1769950938648330244),(706,4686036001855420047430),(707,1787965337157812228),(712,1842008532686258180),(714,69822142816288),(716,468400752277233669),(717,69822679785494),(718,60480119447569),(719,9150598491986426708088),(721,69823015346224),(723,6510067772),(726,47832917008403),(727,572023680042401840),(728,1013423728363749521),(731,9298194951023394496617),(732,3252517),(734,2109623162728739484342333489594372),(738,6510051376),(739,59380607868976),(740,3350823),(742,243207025671061508),(743,1783483730447679532),(745,1819512527466643500),(746,1842030525603495980),(747,69827377242133),(749,468430990793498671),(750,119687567288493311217205314),(753,3252549),(754,3318085),(758,2039860),(760,69825901027369),(762,14942340130748496445506),(764,14610298737421724516418),(766,37480722203628425615786028),(769,2576128491667288976621953020477446),(770,3837386676579804192790),(772,4464575975085928947734),(774,3318111),(776,110510986133649),(779,140204376522854),(784,140199947190326),(793,414377899861377029),(794,2150098844208105591415721020260358),(799,1117012568181407864),(804,53330475032593),(810,8523825199),(830,1148557009039925461),(855,468427692459982856),(862,6510256181),(869,468430991934283783),(871,69825498669118),(876,60480119504937),(878,7181500464),(879,59380607877161),(881,1116972980930379896),(884,68726724927508),(885,53332421550148),(924,69827176546359),(926,572025878663045173),(931,1035927977974374454),(932,69827377741886),(933,57179973722149),(936,38387232159454252388393015),(941,34088551882774),(942,8302025713055632785449),(943,116558367064148),(949,69825901322327),(950,81922005327925),(953,123709823721617),(954,17614360195764021198591594200123359236),(955,69827176415287),(957,9150404785519160893462),(959,69825498669088),(964,262470492037476332793191841836),(967,9335169515514951745656),(968,29140078370836),(970,17181712592),(972,572008835561537558),(973,10134519894),(975,69827377766453),(976,14295834772),(977,905311496099233937),(978,4026867744),(979,69822679687200),(981,69827377725500),(983,69822679760934),(985,32989040255012),(986,68723033915428),(991,53332622778400),(996,34088551882790),(997,8388976672),(1001,68725986951200),(1002,5704687666),(1005,108308070047826),(1008,572016533216559145),(1010,8389304373),(1011,53332622876704),(1012,6510313545),(1014,69822679785510),(1016,2515291170608515828862765410648105),(1018,222108462850094),(1019,53332488560672),(1020,68723033899040),(1022,30240126844950),(1023,6509994025),(1025,29140078297108),(1027,32989040254996),(1028,68723168157716),(1029,468427692459999300),(1030,68725651431484),(1036,14294949909),(1039,563000534983155732),(1045,69825498374192),(1046,69825498374185),(1050,119861063303365),(1051,8389484597),(1053,4612235514761699729478),(1054,100065222246449),(1055,4026794001),(1066,314470321470415540720478142508),(1067,1819512527265275936),(1071,14765695109),(1073,468414497984487432),(1077,1035937873579024425),(1078,1035944471051493460),(1086,139103322153108),(1088,69827377872958),(1089,138550679412790),(1090,138553900974141),(1101,53332018831392),(1103,14430052487),(1104,16912310332),(1110,46733271162933),(1113,557135889237352859916657819783),(1114,68725651120160),(1117,8523595835),(1125,572013781216305193),(1126,495449290224042025),(1130,981902380337037398),(1136,8389607521),(1137,122408425186410819356295234),(1138,1837535725022232626),(1142,14905446623357811671084),(1143,56628540227631),(1146,69825095983126),(1148,51682885427219),(1149,6510329941),(1154,314468808947946840344620072966),(1157,14942159966418610733060),(1158,16912310325),(1159,563017029805056045),(1161,563003285842878496),(1164,252559716987521837668862312452),(1166,121504558719036),(1168,8389402686),(1172,53331481927712),(1173,69827377815607),(1175,5704704053),(1181,33539064520742),(1182,14295400581),(1183,4058752127208774099017),(1186,3557179412),(1189,311992929976338370547801489474),(1194,1747425245675167748),(1197,572025878663061559),(1198,959374476796403762),(1200,57179973738535),(1202,10256777048639016419346),(1204,68723436593188),(1221,8052374130474456311964522525278231),(1222,163426221028544491710826299398),(1223,423386199232208969),(1224,68725181481013),(1230,3837386668332997222408),(1235,495453140125351953),(1240,8389115952),(1243,572008833883758630),(1251,68723637919792),(1252,1842030525804879918),(1253,4685936917166730846270),(1254,4685941425713019543593),(1257,1761478),(1263,69827377856572),(1265,4161241129),(1268,3837359658831538552840),(1278,8389115949),(1280,60480119504941),(1282,6510190624),(1284,262474118076930293647676858374),(1286,12818284576),(1289,1819524075560099884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2601304 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xa0c15b8203041d 0x1c9409886b70536 0xfec0c28723066a 0x8741d582c6849f) (w 0x9f416e82538536 0xcd439286d1049e 0x1c9c0c2872307f6 0xac0f9424f844e)) (q (w 0x9d429e402b805a 0x13611b804c805b 0xb6c2b0812b0c69 0x1c7c36885d50bce) (w 0x9f43d28361049e 0x135c25981210272 0x61439183350e4a 0xa5c16e423787f6))) (q (q (w 0x6ec1138727046e 0x1c8c1fd83350e4a 0x1ba212ac167030a 0x9f43d282550256) (w 0x61439183350e4a 0x2644c7425587f6 0x2034160854b0732 0x166411b425784fa)) (q (w 0x95410589690462 0x484259813904ae 0x9f412786d10426 0x1c8c1fd83350e4a) (w 0x6cc4e34139830a 0x82c26c896906aa 0x1bc449f81d8846f 0x1c8c0008701006a)))) (q (q (q (w 0x8dc2818501030a 0x1ed410586b70a2e 0x93c113871f06aa 0x1c8c1fd83350e4a) (w 0xc6416341d9830a 0x2024014816b0b6a 0x1b440e58363043a 0xcd4392827d0e3e)) (q (w 0x7640c2872307f6 0x4ac221416b8272 0x1c7c10e88090052 0x4e40ec827d049e) (w 0xcd4392816b0ff2 0xd8c1fd81850e46 0x5ae10781398272 0x1b44141815d04b1))) (q (q (w 0x1c0401a86f10e3e 0xfec19a87250242 0x614391816b0966 0x4c435b82270e4e) (w 0xd437e41398272 0x5ae35e86b282bb 0x1adc35880730fd1 0x1ac03a811e830b)) (q (w 0x1d60f5818480d7 0x1ad20c2c1390e1d 0xafa0ecc6b30002 0x454066832307da) (w 0xeec013814d042e 0x1c0c37f805511de 0x1404e86bd0dda 0x6141c8821d046a))))) (q (q (q (q (w 0x15610780750a4e 0x1d62198283022d 0x11a429385290151 0x45e107892f00aa) (w 0x13640fa84eb09a1 0x85c066859d056e 0x23bc26e810a829b 0x42e06885130a1e)) (q (w 0xcc0fac5290d65 0x23e4133420b8dfe 0x53401381df1296 0xa422181bd017a) (w 0x1b2c40387b304a6 0x1c2c0f586b3043a 0x1c14234855d0416 0x1c0c37f82f90d92))) (q (q (w 0x83c13d86ed0722 0x15608b852700aa 0x1abc012802303e5 0x85c4d340238056) (w 0x5360e58436822f 0x6f600086bd0e1d 0x1c740d281b90e5d 0x149c0de84a3094a)) (q (w 0xd041678314837b 0x1fc16681ad015a 0x149c0de805503ce 0x13dc2b48944837b) (w 0x87447786cb0296 0x1b2438281eb0d66 0x149c37f87010e06 0x2b43ca41df837a)))) (q (q (q (w 0x79e2b981ad835a 0x142c28684eb012d 0x2b40c8840b042e 0xa5c23d87730752) (w 0x3a4221875b0836 0xa40638151015e 0x8741aa880911de 0x1c2c13e81eb0d66)) (q (w 0x1c1402a853103ce 0x149c0de87030d92 0x3bc0d9405583be 0x152056c02d045a) (w 0x1560de8703094a 0x4f4141810b0245 0x15410740ef8872 0x42e0a582aa80ab))) (q (q (w 0x263209ec74703b1 0x6120dec437008e 0xeec2de41d98d7a 0x77e11a80050046) (w 0x10b447d829107f1 0x79e44d8235000a 0x11d20f9c52500a9 0x28141fc83af08b2)) (q (w 0x1acc105c14b0216 0xcc0d686ec844f 0x149c294813c8067 0xbdc198413d925e) (w 0x4f202dc3ad00b6 0x128c0dc413d8a4a 0x146416a81a8835b 0x4b41f483ef002e)))))) (q (q (q (q (q (w 0x278c162827104fe 0x34401841a98426 0x278c091829b0196 0xa2c13b82130506) (w 0x352065c4b30872 0x149c09e81f30242 0xe1c3cd861081a3 0xb620dcc1210976)) (q (w 0x1bac2f283bb038a 0x28140f3885708ee 0x1c3c389842d0296 0x149c10984b30242) (w 0x18ca0e2c1f301a2 0xa540fd41e78b32 0x15cc15f82bd04da 0xdb40e9837283f7))) (q (q (w 0xbd428585090672 0xa6c2b7852509ce 0x84c2598295052e 0x8de0d7857303e6) (w 0x8dc0d480a50ddd 0x1b340d7857303f6 0x12cc06881510e26 0x149c09081c50426)) (q (w 0x31c0dc40a583e6 0x1bbc09187110322 0x32c14180ef0a6a 0x1b3409e8531014a) (w 0x71425980d10e26 0x2960f981210a4e 0x7cc05281650e01 0x662065c13104f6)))) (q (q (q (w 0x32c11340d18a62 0x1c0437f86c90e0a 0x1aca065c0a50a4e 0x149c37f85290066) (w 0x1c2c05280cb0ae6 0x2940fa4033814a 0x146c04c803881df 0x6c430688f90686)) (q (w 0xd541298297016a 0xd64259827d0376 0x1c142ae80ef043a 0x32c01984690d92) (w 0x7cc05285270dfe 0x3be09881f30426 0x171c2a6824b0805 0x136428885390dbe))) (q (q (w 0x48e1098281068a 0x4f60f9855b0065 0x5e20b2c23d1315 0xbcc37641798132) (w 0x152420d80970ee6 0x101c28883df101a 0x59414181790806 0x1c1405a85cf0c1a)) (q (w 0xcc10984690966 0x7cc36485270dfe 0x4f432080cb0aba 0x3bc359829b052e) (w 0xdac2fc40b5814a 0x1b7c2e3854d02ca 0xd1426c81230a72 0x12cc38280b50502))))) (q (q (q (q (w 0x3bc359821308d2 0x149c37f80cb0066 0x15740f980a50d92 0x7cc01982131362) (w 0x2961b081308067 0x6fa05ac31912a9 0x52c03a40438086 0x47a065c00500eb)) (q (w 0x10b438640e181c2 0x280421885fc81df 0x1174216886d031a 0xeec3df847701de) (w 0x149c1dd87d30247 0x4f6061852b0816 0x13c42b185c90325 0xb44022818d0be6))) (q (q (w 0xdbc05e89e906ea 0x3bc3fb40bd8776 0x2f41fc40ef8a4e 0xe241fd81eb00e6) (w 0xeec23b87bf081a 0x103421981230922 0x149c1dd87bf08ee 0x6407780950186)) (q (w 0xd943f34073827a 0x1bd437e889b012b 0x149c06180730dda 0x30c1b287be80e7) (w 0x1cc1b380ef013a 0x1bd404a86fc813b 0xd9c04e86ed0d8a 0x2aa039c52700e6)))) (q (q (q (w 0x25626784cb0e72 0x16a41f7802b0b05 0x30c0238965036e 0x239200dc01b043a) (w 0x77c0c780bb0b92 0x87429f815f09d2 0x52c039402b92c2 0x1cc35e813a80e7)) (q (w 0x1b641db81ba80e7 0x19242b18116813b 0x149c3a040bb864a 0x3be29786be817b) (w 0x45e05e827b03ba 0x48e0c380350df1 0x122208bc1c3022d 0x1ffc08b413b83ae))) (q (q (w 0xa7416f8238822f 0xf241e78018827b 0x3a4081877a82bf 0x34c43e87088207) (w 0x48c09e4165818e 0x14bc29586bf0e5a 0x201c02441238e12 0xd3c00f404984f6)) (q (w 0xf44297852b0202 0x51c0a4847b0c96 0xf8c08184090092 0x1c8c20d81650246) (w 0xb8a00fc1170a42 0x14bc23e86bf028e 0x157400f873f0af2 0x45c29087230836))))))) (q (q (q (q (q (q (w 0xe5a00fc521017a 0x25840fb404989e2 0x1c22081c2a303de 0x440e04117925e) (w 0x46008802e8247 0x11da017c7e50e11 0x1c8c1dd814b003e 0x9ec0ee401f8df2)) (q (w 0x45e01a811682cb 0x45c0bcc1eb0d7d 0x9ec0a587a5003e 0x4f405e401f8e46) (w 0x5e437c81870e5a 0x4f64568708822f 0x14bc0cc852b022d 0x9ec00e813c822f))) (q (q (w 0x7e077801f022e 0x87406480cf0899 0x45e0b2874081df 0x120209ec5790901) (w 0x544041418782be 0x7a0c6c29501fa 0x46c41a401f8a42 0x36e06d80e08237)) (q (w 0x10f2070c11702f1 0x52c494877f0436 0x46c1fb411784f6 0x1ccc37081168237) (w 0x7c38b86f90e82 0x7340a240e181c2 0x7c38b8741022f 0x52c41f40e181c2)))) (q (q (q (w 0x73c135414584f6 0x53c04680150286 0x4740388122802b 0xfdc174863f07a6) (w 0x3d40a1813f0122 0xba41e9411d829e 0x2140b7833f007e 0x47201fc1cf00e2)) (q (w 0xfc13580f50f1e 0x5406d8079029e 0x3840a2864b006e 0x1be4028870908d2) (w 0x46a01fc01f0e2e 0x53c07a813f0f1e 0x36c01f86e3141a 0x52c23480e1002a))) (q (q (w 0x514325803704f6 0x1c5c37c80510e12 0xec439f4015803e 0xd43ff86f9002a) (w 0x1e2429d88e0802b 0x540288708806f 0x192a00ac01f0e2e 0x1cfc1718149030e)) (q (w 0x1c8c0a881fd0612 0x97c396403f802a 0x1c2401f85790786 0x1ccc37086f90166) (w 0xa7400a801f0e2e 0x1c5c3a081170e82 0x3c201fc6bf003e 0xc0c39f864b0292))))) (q (q (q (q (w 0x5440fe87950612 0x7c38b80510e12 0x44a038c0150e46 0x15cc39f86bf0eda) (w 0x1c8c42f812502a2 0x4441f94085802a 0x24f40924085810a 0x14d432540b38226)) (q (w 0x58406d80b300f2 0x1c240a880850b3e 0x15cc39f871700a2 0x1c8c01f801f00e2) (w 0x66401fc1eb002a 0x540a8872280e3 0x2ce257899c810b 0xf0c39684e90eb9))) (q (q (w 0x1c8c01f84b50e2e 0x1d0400f8085002a 0x15e423e403f8df2 0x21400a8723007e) (w 0x111c3d5873e807f 0x54391803f0836 0x14a4384874104f6 0x7c38b805100e2)) (q (w 0x7c1eb838a807f 0x1c600a8723007e 0x1c439f83d7005d 0x5601f80150e46) (w 0x4e400a87ff0385 0x52017c01f051a 0x814152403f8386 0x93400a40718bfa)))) (q (q (q (w 0x1dac3f887e0810b 0x692070c21309d2 0x15dc00f851f050a 0x147404740f1802a) (w 0xdec13280f59196 0x5417781c301e2 0x14435940f1803e 0x147438641179256)) (q (w 0x1cc208bc11700a2 0x147c35c82a10a3a 0x5440fe81868237 0x1e940a4863b032a) (w 0x150c13d84691256 0x9ec10e80f8823b 0x3e428e86c281f3 0x84c36e811b023a))) (q (q (w 0x3e408b870281f3 0x3c40e1841900a2 0xa3401780150a3e 0x692028c085003e) (w 0xfc05b826501ea 0xbc177851f003e 0x542918051002a 0xbe01a8050803f)) (q (w 0x146495892f0e19 0x21635c82a10e61 0x147404280510691 0x7c01780150a3e) (w 0x5600a824d007e 0x1140ef80430ff9 0x7e06486af1016 0xbe10e843f0205)))))) (q (q (q (q (q (w 0x1cba01fc0471411 0xf7c4a54043860a 0x2ac39c873a808b 0x1e22028c4cf0996) (w 0x12c24d407180e2 0x271c10385010932 0x8b426c8517015a 0x58c09d86b88097)) (q (w 0x9f4374823109aa 0x1e242ed8880810b 0xe7c2c2828710aa 0xb417c84ab009e) (w 0x11420340ab802a 0x4c19385cd080a 0xeb41da81ed0346 0xd84061809d0366))) (q (q (w 0x5410985990376 0x1c0403986fe808b 0x149c3884073802a 0x149c36140ad8e62) (w 0x149c39340b78d6a 0x149c39d40f18e1e 0x65c36040f58e26 0x238c11d85f481f3)) (q (w 0x40e0a589290efe 0x168a036c27b00da 0xea08bc279025e 0x1eac05585f51426) (w 0xbe40278585073e 0xee13e80150956 0x201a027c5d70155 0x191a055c7b302da)))) (q (q (q (w 0x246208dc6430a56 0x1c0a08ec7c9008e 0x1fb2097c6f30f42 0x1bb201fc29d007e) (w 0x1c4a0a2c6ef0422 0xcc047416d8336 0x5e611786ee82df 0x1bf4393801d0e19)) (q (w 0x149c37e418f8a4e 0xcc38641938dde 0x19e033890e832b 0x7635a801d0d65) (w 0x9f437481070095 0x12e00a84a5106e 0x87406180ef1289 0x1ae4077c29d008e))) (q (q (w 0x19520cbc0ad03d6 0x7ac35a41998a22 0x1ad20d4c1db0337 0x6f20d8c1eb01de) (w 0x4ec27281c9000e 0xb9c3d981630052 0x150c13e8807018e 0x1c6a003c21d0186)) (q (w 0x14ac38881b10a4a 0x24bc05b413b832e 0x19341678862832f 0x44c08081c700b2) (w 0x4d40a880f305ce 0xafa0d8c2c30df6 0x6e60a38155107a 0x40402c88630c75))))) (q (q (q (q (w 0x122c00a85310226 0xb9c0e382cf0372 0x7fc13e8085018e 0xf40eb80f90302) (w 0x4e40f5801502e6 0x21609d83fb006a 0x5401e890d000d 0x6c409d8139010a)) (q (w 0x75c29881eb010a 0x5cc01a8015007a 0x2a2003c13b0272 0x6ba042c01503d6) (w 0x1c3414e83c307d6 0x56400380850066 0x4ec1fd8139002a 0x52445a8156800f))) (q (q (w 0xfcc02b841b0a76 0x40403586470162 0xbb40a880f30226 0x20244ae8029018e) (w 0x1ae410e835504a6 0x30c298827d03d6 0x1c17a80430e52 0x4ec09c83fb002a)) (q (w 0x18ec0a78100800f 0x1ae295819a80af 0x1c061807501f1 0xfec0f580150922) (w 0x30c105406b80d6 0x1244003806b121a 0x7a042c015007a 0xa424682cf0962)))) (q (q (q (w 0x874115822d02c6 0x75c00a8491000e 0x2140c9806b04f6 0x12440b28006803f) (w 0x7e01a801f00d6 0x54019895b0145 0x1ac0d4871a80d7 0x7c24880070066)) (q (w 0x472035c1d7002a 0x16b42588023021e 0x5400380c308b6 0xbc3c44023853a) (w 0xeec19b802b0852 0x8c039801b0962 0x166c3d780470d9e 0x5b4047829d022e))) (q (q (w 0x30c03581af028a 0x1c234821d0066 0x8e00a801f0922 0x76c00a80330145) (w 0x8040f8846c8057 0x58c0838009007e 0x1bfc1d181b70036 0x45c3d7855102f6)) (q (w 0x6bc0b6808f053a 0x8c03f81e90056 0x7c0198491000e 0x262958015043a) (w 0x1c6c00081ad035d 0x54019870d011e 0x8e39e86b28037 0x1c00f800903d6)))))))) (q (q (q (q (q (q (q (w 0x1c00f801b0922 0x7ac07c401b8922 0x54004801b003f 0x72c05540098a56) (w 0x16e44e487b3057e 0x11bc1d985dd06a2 0x116410e88ef0186 0xdbc188401b88aa)) (q (w 0x6c013832b0646 0x9a00dc2f90186 0x1bec00d81150776 0x24341ee85b70086) (w 0x5401e83e30012 0x1d2c064898c8037 0x874061847b0752 0x9e0a8880904fa))) (q (q (w 0x19c13b890b0ba5 0x30c36580270836 0x2024014821d11de 0x1c004839106aa) (w 0x9e00a803d121a 0x3a40a481010c99 0x8d429882410572 0x1dd2015c015043a)) (q (w 0xbb4225402f809a 0xfd404d80790126 0xea4173864d05fe 0xbc0e9874b019a) (w 0x8b43d980290056 0x4d4365815104f6 0x243401385b70df6 0xf410e80090186)))) (q (q (q (w 0x6c0c28007002a 0xa421b85a68037 0x87413d822d0f66 0x1712013c01b0e26) (w 0x9c13c87b30396 0x11f40aa8642804f 0x15cc33e84d5019a 0x1c6c00a871900a6)) (q (w 0x14d4321402f8e1e 0x5411a85310202 0x22c15f403f82a2 0xa5c12183a50396) (w 0x32401f80e90eb6 0x9f440487b30052 0x9c387802f0eda 0x12ac389821d0186))) (q (q (w 0x2400d80ad0326 0x1a00dc035002a 0x122a013c0c300ea 0x31c080802f927a) (w 0x14c429a804b0c76 0x6140f58151002a 0x7c00d802706ae 0x1e7c00dc0150036)) (q (w 0xec02781d4804f 0x76c35d86b113be 0x30c013800704fa 0x9ec01540078036) (w 0x272c22d818502a2 0x3e437d8135053a 0x6c00480070086 0x1d42003c015007a))))) (q (q (q (q (w 0xd4003402788b6 0x6a400d400783d6 0x3bc00d402b800e 0x54015801f000e) (w 0x6e040870c800f 0x2a2011c95b0045 0x6c011802b83b6 0x24003853100aa)) (q (w 0x12ac0134023802a 0x10c0a280f9042a 0x6c0118015035e 0x2400380550a62) (w 0x5a4398401b802a 0x2400380550e1a 0xac3cf8023802a 0x9e00a8023000e))) (q (q (w 0xa7422d837d136d 0x3a412480ae8057 0x54410e85310b36 0x3e400a802b066a) (w 0x2401381af0086 0x8c00d8007002a 0x1c153401b83d6 0xc37f40238036)) (q (w 0x1c4410e81890e26 0x15400d871b053a 0x7c00a8009000e 0xafa001c0150046) (w 0x1cec0a585a7029a 0x9ec3d988070052 0xc1fd80b70a4e 0x3f40a88086800f)))) (q (q (q (w 0x1c078818f13a6 0x9ec40380c707c6 0x1e00183fb016e 0x6e00183fb01de) (w 0x200c10680c700ad 0x60200fc0150a62 0x52c15f801f00da 0x25400d80fd04f6)) (q (w 0x6e00380030186 0x54423d82f108fd 0x106c00fc6b113a6 0x9f435b87ab003a) (w 0xc1fd83e303b6 0xc1fd80ee8047 0x111c00e801e804f 0x8c01386c10d6e))) (q (q (w 0xf8c00183fb0036 0x9c0b54007800e 0x65c386401b800e 0x149c1fd801b003b) (w 0x16ba00dc0070006 0x11ec31d83a9042e 0x274c0a880110ee6 0x1adc1fd813b002a)) (q (w 0xa5411c401f8006 0x3f40a880238106 0x9c36086b7003e 0xfec00d813b0012) (w 0x1c293801d0006 0xd22004c00307f6 0x74004800703b6 0xc29383fb000e)))))) (q (q (q (q (q (w 0xfec252813a800f 0x7ac00380150006 0xc06880148007 0x263ff8002800f) (w 0x18a00dc52f000d 0xa00ec0030406 0x2064147401f84d2 0x240c24027805a)) (q (w 0x10448240098036 0x30c43e80c701b6 0x1bfc38c87130006 0x2600d800904f6) (w 0x1c00485290e35 0x6c0ec80098036 0x6c3b980be8053 0xdbc21280708057))) (q (q (w 0x51418a812700b6 0x3ec2d880c50056 0x278c48280bf052a 0x9ec00f821f0f22) (w 0x5bc01487d501a6 0x30c38c800907c6 0x1c4c00380150006 0xa61ab80098036)) (q (w 0x942016c2e711a9 0x109c0a085f5020e 0x7e426b84d90256 0x1c6c0c582bf0f56) (w 0x150c00d87130186 0xc10980090512 0x36c17f802c8077 0x16c404e81050752)))) (q (q (q (w 0x29407d82a9004e 0x190c3898007046a 0x6140048003003e 0xa401d855d0036) (w 0x9c4c886fe804f 0x2600d80090512 0xf4061807502e1 0x5c2013c0150012)) (q (w 0xa600a8009007a 0x9e00d80270309 0x3242c882db0ac1 0x17e409b85e3019e) (w 0x2434494821b06a2 0x30c085827b0296 0x61401e80030002 0x9c00a80090036))) (q (q (w 0x7e414c8218804f 0x30c14987ab0266 0xc10981bb0512 0xb4294815c805b) (w 0x62014c029000e 0x41406d82e701ae 0xa5407d85b1027e 0x1e944f1864d028e)) (q (w 0xc003801f04f6 0x9c00a8009007a 0x207c14780448077 0x9c2348007046a) (w 0xf400182891142 0xb401480150012 0x4c2c340278076 0x8841d681ed0bf2))))) (q (q (q (q (w 0x41c4a2809d0366 0x10ec0da812b02ce 0x1e940168027084e 0x8d406181bb0426) (w 0x22841b08029000e 0xf4001803b0512 0x11ca009c0150012 0x740f0815b0842)) (q (w 0x1c14061827b0296 0x6c0c2845b1176 0x4c019870d0006 0x7600a80090002) (w 0x3ec2d8800b0055 0x9ec05f89e3052a 0x1c00d8179003e 0x2400080130e16))) (q (q (w 0x1e00e8003002a 0x1324070851701b9 0xf0c1cd82f510da 0xc00d80c3000e) (w 0x4c38580330e1a 0x11a400a80090002 0xcc386802d003a 0x5400480010026)) (q (w 0xe00180150966 0xbc44e94007841e 0xf8c0c0812f139a 0x10f2004c00301c6) (w 0x1dfc081800b8fea 0x11dc1d98595012a 0x106c061814b0012 0x3c11980a70712)))) (q (q (q (w 0x572004c00310d6 0x8cc20d80090fd2 0x1c72004c0030a4e 0x2435b87270be2) (w 0x14ac0038329006a 0x4c40018527001e 0xc2f640098006 0x52c3d386be8027)) (q (w 0x1d0400383290e46 0x14bc00180130a4e 0x26001800f0012 0x1834206809908cd) (w 0x52c42b87bf08ee 0x5e425b83bb1056 0x561f1803d0426 0x3e400a80530465))) (q (q (w 0x3c0b6820f0262 0x560018009006a 0x1afa00dc0030261 0x13f437c401d8262) (w 0xc2f6845b006a 0x9fc1388420803f 0x13b40a582bf08ee 0x1ccc06188cd09d6)) (q (w 0x1be400383bb0426 0x7c3a08617006a 0x7e00185ed051a 0xc00f83290309) (w 0xc0078009002a 0x107200ac0a10013 0x12cc11a800509d2 0x9041fe83e4803f))))))) (q (q (q (q (q (q (w 0x8d400282bb0446 0x2e2013c45f0a6e 0x3944ef83ff04b6 0x1d2401384d71076) (w 0x13c41cd801f0a6e 0x8d400284b3083a 0x2411a80ca803f 0xd140ba8030804f)) (q (w 0x144c28b8223044a 0x15fc0128151033a 0x84c25b80f50672 0xae29a80088053) (w 0x152c2a6829b0731 0xa0c20d802d93c6 0xac321815f08f6 0xa4056852b02a2))) (q (q (w 0x22417380190712 0x140c9802701e2 0x2401a80e3046a 0xbb400640298006) (w 0x54408980f3001b 0x15fc0d3816300b2 0x38c2a184910672 0xc00480350426)) (q (w 0xac29286f28057 0x44a015c03502ba 0x182407481c7098e 0x124417c81a702a2) (w 0x2214016403b896e 0x82432381530836 0xe2411a80050a86 0x193a016c009096e)))) (q (q (q (w 0x15e41048151030e 0xc04480090a86 0x150c01d802d0a4a 0x38c1738019006a) (w 0xac00484b70112 0x1c01480270272 0xa3200cc003002a 0xec40c240278a4e)) (q (w 0xfec01a86f90012 0x4340bb800c8053 0xe9c2b685b1024a 0x192c18180930f2a) (w 0x12440d3831d0a6a 0x58401a80090a86 0x22407182e70c7e 0xfec01486170006))) (q (q (w 0x1c00c8741004e 0x5f4476400d802a 0x1bca00ac2450482 0x5200cc1930be2) (w 0x8d400285f50072 0x23d43cc817f05a6 0x8cc441891c802b 0x9e0018543016e)) (q (w 0x22014c00301a9 0x9e006801b004e 0xfec06180750309 0x1882015c009004e) (w 0xb3c361832f05f2 0x47c20d83cd0f56 0x164032806f0466 0x44a016c0030012))))) (q (q (q (q (w 0x18ec0aa802d005e 0x12dc01588830ab6 0x242a1818101c6 0xc013800d000e) (w 0x3400e40098036 0x2600980030012 0x2a006c2f90c09 0x40c494877f0b2a)) (q (w 0x2d415e400b8296 0x15fc012814b03c2 0x20b405682130672 0x1c001852b081e) (w 0x74416871a803b 0x760048033000e 0x91c06c889f023d 0x53c07e87a300f6))) (q (q (w 0x13bc00540258006 0x18ec01286b1119a 0xa425982130176 0x1400e86bb016e) (w 0x17c4396400b800e 0x1c05e801d8a56 0x2e00587170d7e 0x1c32012c1210d65)) (q (w 0x1c012882d0242 0x9600480330016 0x1f2c14d83af006d 0x244c0a589210342) (w 0x8440a582830706 0x9438487330d7e 0x17b400580050012 0x844060400b8006)))) (q (q (q (w 0x9e00180d8804b 0x5da014c00301bd 0xc1c3402b8006 0xbe00181e2805b) (w 0x1f2007c003001d 0xc19640358006 0xde14e82b48007 0x4c07881090e45)) (q (w 0xee00986be8073 0xcc01d403d8152 0x2c01c823e8077 0x12d417d403987f6) (w 0xe601c8006807f 0xe601c800b0309 0x106381886d01fd 0x4412e87730235))) (q (q (w 0xfec14e810913a6 0x3e01c800f000e 0x5c1f481990061 0x9fc094812d03ce) (w 0x278c15e805104e2 0xa7410980410032 0x12cc1fd855d0012 0x72007c00f000e)) (q (w 0x14ac00780070a42 0xeb427786d8801f 0x160416b4017896a 0x39a00cc29d02fa) (w 0x284007401d853a 0x6bc012838a801f 0x18440348002804b 0x9740c8400387a2)))))) (q (q (q (q (q (w 0x12ec016875f0006 0x14c401c829d0082 0x24376800f000e 0x1a401a86108007) (w 0x1e6c12e80bf07a2 0x240d7802d053a 0xbec38886ef0976 0xc0ac80070966)) (q (w 0x1f6a016c00f0072 0x135404b848707b6 0x27f413980490a8e 0xb429b888103f2) (w 0x644f187110976 0x1bbc14e821305f6 0x12cc00181590e26 0x1c0078039000a))) (q (q (w 0x242f882288007 0xb400e8024805b 0x3c0018009000e 0xb1401b809e8007) (w 0x5c14e82130306 0x8940e88030802f 0x1ebc0cf893b00ba 0xa744f180170346)) (q (w 0xc25a82130032 0x3c37f8713000e 0x158c3bb40178012 0x6bc29b841d003e) (w 0x2400082150e0a 0x12d4007800b000a 0xf9a000c003000e 0x643bb84230c06)))) (q (q (q (w 0x3b40d5853707b2 0x14140827301d6 0x6bc00380030e66 0x4384800f0716) (w 0xf9a00ec0170012 0x7400c80150846 0x6ac03082730502 0x1ccc0d783d9053a)) (q (w 0x5c000838b0e12 0x3c00580050012 0x692000c003000e 0x428f81af007e) (w 0x240078003000e 0x65438440018142 0xcc0ac87268007 0x5609c80f0801f))) (q (q (w 0x91c0898027023d 0x15fc07e805902a2 0x64c295889f015a 0x5e00382130002) (w 0x2f200cc2e503c9 0x3da00bc001002e 0xbc41908491031a 0x14ac398401d93a6)) (q (w 0x240008033003a 0x2f200bc007002e 0x400a80170002 0xcc15640178016) (w 0x2c00a80170e2e 0x64200bc0090002 0x84200ec6110a6a 0xf44459401f8a6a))))) (q (q (q (q (w 0x44408f801f0322 0x844079801d004e 0x760a8800907f6 0xa401580770031) (w 0x3c37c8261003a 0x400a80170006 0x2ca00cc0090016 0x39c108401d80be)) (q (w 0x4640178122803f 0xbac0e484e4804b 0x134c24684890b9e 0x1600280210056) (w 0x1408f80270049 0x4fc0a1808d0122 0x740d380e90322 0x84c1308491001a))) (q (q (w 0xa540a884b50642 0x6400f82970536 0x1c001800f0e66 0x400a801707f6) (w 0x1d0430b80090016 0xc0058017001e 0x600980090002 0x54423d80110279)) (q (w 0x13a436c83a913a6 0x2dc259852b0d72 0x2400986bf0066 0x435b800707f6) (w 0x124401140038016 0x1429586b8800b 0x12d40a880fd0d86 0x1adc00380030d62)))) (q (w 0x2401d800b0002 0x4004803d0002 0x1b0016 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2601304 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1182,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3689⟩,⟨(R u14 Z261 14),(R u32 Z1515 32),(R (R Z2486 u108 108) u111 111),Z4023⟩,⟨(R u76 Z547 76),Z1787,(R u56 Z2863 56),Z4115⟩,⟨Z943,(R u101 Z1937 101),Z3318,Z943⟩⟩,⟨⟨Z35,(R u57 Z1245 57),(R u14 Z2333 14),Z3820⟩,⟨(R Z379 u136 136),Z1566,(R Z2643 u113 113),Z4043⟩,⟨(R u14 Z674 14),Z1818,(R u123 (R u121 Z3028 121) 123),Z4136⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1988 101),Z3384,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z88,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2358,Z3907⟩,⟨(R u65 Z437 65),Z1659,(R u114 Z2687 114),Z4063⟩,⟨(R (R u79 Z774 79) u111 111),(R Z1870 u108 108),Z3129,Z4166⟩,⟨(R u85 Z1068 85),(R u56 Z2031 56),Z3500,(R u85 Z1068 85)⟩⟩,⟨⟨(R Z162 u12 12),(R u21 Z1458 21),Z2399,Z3994⟩,⟨(R u76 Z500 76),(R u114 Z1752 114),(R u114 Z2797 114),Z4097⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1898 101),Z3227,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1110 85),(R u57 Z2080 57),Z3632,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u32 Z1193 32),(R (R (R Z2218 u105 105) u108 108) u111 111),Z3753⟩,⟨Z300,(R u14 Z1519 14),(R (R u114 (R Z2589 u113 113) 114) u122 122),Z4028⟩,⟨(R u79 Z557 79),Z1797,(R (R (R u56 Z2881 56) u64 64) u184 184),Z4121⟩,⟨Z954,Z1958,Z3322,Z954⟩⟩,⟨⟨(R u1 Z43 1),Z1288,Z2340,Z3865⟩,⟨Z402,(R u79 Z1598 79),(R u56 Z2654 56),Z4048⟩,⟨(R u14 Z683 14),Z1831,(R u123 (R u121 Z3038 121) 123),Z4148⟩,⟨(R u21 Z1044 21),Z2011,Z3424,(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u92 (R u76 Z1423 76) 92),Z2369,Z3913⟩,⟨(R u14 Z465 14),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2710 21) 37),Z4081⟩,⟨(R u32 (R u14 Z791 14) 32),(R u37 Z1878 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u32 (R u14 Z791 14) 32)⟩,⟨Z1076,Z2046,Z3506,Z1076⟩⟩,⟨⟨Z174,(R u85 Z1481 85),Z2435,Z4004⟩,⟨Z512,Z1756,(R u56 Z2811 56),Z4101⟩,⟨Z900,(R u37 Z1906 37),(R (R (R Z3234 u59 59) u64 64) u191 191),Z900⟩,⟨(R u21 Z1131 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3642,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 Z1199 32),(R u37 Z2287 37),Z3757⟩,⟨(R u79 Z334 79),(R (R Z1547 u78 78) u96 96),Z2594,Z4033⟩,⟨(R u92 (R u76 Z605 76) 92),Z1801,(R u57 Z2924 57),Z4126⟩,⟨Z962,(R u37 Z1969 37),Z3327,Z962⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u14 Z2344 14),Z3870⟩,⟨Z406,(R u32 Z1614 32),(R u56 Z2664 56),Z4053⟩,⟨(R u14 Z691 14),(R (R Z1843 u44 44) u164 164),Z3052,Z4153⟩,⟨(R u21 Z1052 21),Z2020,Z3430,(R u21 Z1052 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u92 Z1435 92),(R Z2379 u78 78),Z3981⟩,⟨(R u14 Z477 14),Z1723,(R u101 (R u85 Z2736 85) 101),Z4085⟩,⟨(R u79 (R u76 Z810 76) 79),(R u37 (R Z1888 u5 5) 37),Z3204,(R u79 (R u76 Z810 76) 79)⟩,⟨(R u21 Z1081 21),Z2055,Z3522,(R u21 Z1081 21)⟩⟩,⟨⟨Z179,(R u32 (R u14 Z1503 14) 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4012⟩,⟨(R (R Z534 u12 12) u15 15),Z1765,(R u56 Z2815 56),Z4105⟩,⟨(R u114 Z924 114),(R u37 Z1911 37),Z3291,(R u114 Z924 114)⟩,⟨(R u21 Z1142 21),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3649,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1220,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3773⟩,⟨(R Z349 u69 69),(R u32 Z1557 32),(R (R Z2615 u59 59) u179 179),Z4038⟩,⟨(R u79 Z656 79),Z1813,(R u57 Z2928 57),Z4131⟩,⟨Z989,(R u37 Z1974 37),Z3359,Z989⟩⟩,⟨⟨(R u65 Z69 65),Z1353,(R u14 Z2348 14),Z3901⟩,⟨(R u1 Z420 1),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u114 Z2675 114),Z4058⟩,⟨(R (R u14 Z696 14) u142 142),(R Z1865 u108 108),(R u57 Z3111 57),Z4159⟩,⟨(R u85 Z1062 85),Z2026,Z3491,(R u85 Z1062 85)⟩⟩,⟨⟨Z141,Z1447,Z2387,Z3986⟩,⟨(R u76 Z488 76),(R Z1735 u50 50),(R u56 Z2768 56),Z4091⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1892 101),(R (R Z3209 u122 122) u125 125),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1104 85),(R u57 Z2067 57),Z3560,(R u85 Z1104 85)⟩⟩,⟨⟨(R u76 Z184 76),(R u32 Z1511 32),(R (R Z2482 u108 108) u111 111),Z4018⟩,⟨(R u79 (R u76 Z543 76) 79),Z1773,Z2852,Z4111⟩,⟨Z930,(R u101 Z1933 101),(R (R Z3312 u96 96) u120 120),Z930⟩,⟨(R u85 Z1157 85),(R (R Z2169 u108 108) u122 122),Z3665,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u32 Z1187 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3690⟩,⟨(R Z270 u5 5),(R u32 (R u14 Z1516 14) 32),(R Z2487 u108 108),Z4024⟩,⟨(R u76 Z548 76),Z1788,(R u56 Z2872 56),Z4117⟩,⟨Z944,(R u101 Z1938 101),Z3319,Z944⟩⟩,⟨⟨(R u1 Z37 1),(R u57 Z1248 57),Z2335,Z3823⟩,⟨Z386,Z1571,Z2647,Z4044⟩,⟨(R u14 Z675 14),Z1819,(R u123 (R u121 Z3029 121) 123),Z4138⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1997 101),Z3412,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2361,Z3908⟩,⟨(R u65 Z443 65),(R u37 (R u1 Z1666 1) 37),(R u114 Z2689 114),Z4064⟩,⟨(R (R u79 Z775 79) u111 111),(R u37 Z1873 37),Z3158,Z4167⟩,⟨(R u85 Z1069 85),Z2033,Z3501,(R u85 Z1069 85)⟩⟩,⟨⟨(R Z163 u12 12),(R u21 Z1461 21),(R Z2404 u15 15),Z3996⟩,⟨(R u76 Z501 76),Z1753,(R u114 Z2798 114),Z4098⟩,⟨Z883,(R u101 Z1901 101),Z3231,Z883⟩,⟨(R u85 Z1111 85),Z2117,Z3635,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u56 Z1195 56),Z2276,Z3754⟩,⟨(R (R Z322 u5 5) u15 15),(R u14 Z1520 14),(R u114 (R Z2590 u113 113) 114),Z4029⟩,⟨(R u92 (R u76 Z594 76) 92),Z1798,(R (R (R u56 Z2884 56) u64 64) u184 184),Z4122⟩,⟨Z956,(R u37 Z1959 37),Z3323,Z956⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2341,Z3866⟩,⟨Z403,(R u79 Z1599 79),Z2655,Z4049⟩,⟨(R u14 Z684 14),(R (R Z1839 u44 44) u164 164),(R u123 (R u121 Z3039 121) 123),Z4149⟩,⟨(R u21 Z1046 21),Z2016,Z3425,(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u92 (R u76 Z1428 76) 92),Z2372,Z3915⟩,⟨(R u14 Z466 14),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2716 21) 37),Z4082⟩,⟨(R u32 (R u14 Z793 14) 32),(R u37 Z1879 37),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u32 (R u14 Z793 14) 32)⟩,⟨(R u21 Z1077 21),Z2048,Z3517,(R u21 Z1077 21)⟩⟩,⟨⟨(R u76 Z175 76),(R u85 Z1487 85),Z2437,Z4007⟩,⟨Z528,(R u114 Z1757 114),(R u56 Z2812 56),Z4102⟩,⟨(R Z906 u50 50),(R u37 Z1907 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z906 u50 50)⟩,⟨(R u21 Z1133 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3644,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u56 (R u32 Z1200 32) 56),(R u37 Z2290 37),Z3765⟩,⟨(R u79 Z335 79),(R (R Z1550 u78 78) u96 96),Z2600,Z4034⟩,⟨(R (R u76 Z613 76) u108 108),Z1808,(R u57 Z2925 57),Z4127⟩,⟨Z968,(R u37 Z1970 37),Z3328,Z968⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1339 u89 89) u122 122),(R u14 Z2345 14),Z3871⟩,⟨(R u1 Z408 1),(R u32 Z1620 32),(R u56 Z2665 56),Z4054⟩,⟨(R (R u14 Z692 14) u142 142),(R (R Z1844 u44 44) u164 164),(R u123 (R u92 Z3087 92) 123),Z4156⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2022,Z3445,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u92 (R u76 Z1436 76) 92),(R Z2381 u78 78),Z3982⟩,⟨(R u14 Z478 14),Z1725,(R u101 (R u85 Z2742 85) 101),Z4086⟩,⟨(R u79 Z812 79),(R u101 Z1889 101),(R (R Z3205 u122 122) u125 125),(R u79 Z812 79)⟩,⟨(R u21 Z1083 21),(R Z2058 u120 120),Z3524,(R u21 Z1083 21)⟩⟩,⟨⟨Z180,(R u32 Z1504 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4014⟩,⟨(R u79 (R u76 Z539 76) 79),Z1770,Z2823,Z4107⟩,⟨(R u114 Z925 114),(R u37 Z1912 37),Z3293,(R u114 Z925 114)⟩,⟨(R u21 Z1143 21),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3651,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1230 u96 96) u120 120),Z2329,Z3774⟩,⟨Z369,(R u32 Z1558 32),(R (R Z2616 u59 59) u179 179),Z4039⟩,⟨(R u79 Z657 79),Z1814,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4132⟩,⟨Z990,(R Z1983 u167 167),Z3372,Z990⟩⟩,⟨⟨(R u65 Z70 65),Z1355,(R u14 Z2349 14),Z3902⟩,⟨(R u1 Z421 1),(R (R (R u32 Z1630 32) u64 64) u160 160),(R u114 Z2676 114),Z4059⟩,⟨(R u79 Z751 79),(R Z1866 u108 108),(R u57 Z3112 57),Z4160⟩,⟨(R u85 Z1064 85),(R u56 Z2028 56),Z3495,(R u85 Z1064 85)⟩⟩,⟨⟨Z151,(R u21 Z1449 21),Z2388,Z3989⟩,⟨(R u76 Z489 76),(R Z1737 u50 50),(R u56 Z2769 56),Z4092⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1894 101),(R Z3210 u122 122),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1105 85),(R u57 Z2070 57),Z3606,(R u85 Z1105 85)⟩⟩,⟨⟨(R u76 Z185 76),(R u32 (R u14 Z1512 14) 32),(R (R Z2483 u108 108) u111 111),Z4020⟩,⟨(R u79 (R u76 Z544 76) 79),Z1774,(R Z2855 u120 120),Z4112⟩,⟨Z936,(R u101 Z1934 101),(R (R Z3315 u96 96) u120 120),Z936⟩,⟨(R u85 Z1159 85),Z2170,Z3666,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u56 Z1189 56),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3746⟩,⟨Z285,(R u14 Z1517 14),(R Z2511 u50 50),Z4025⟩,⟨(R u79 Z555 79),Z1791,(R u56 Z2875 56),Z4118⟩,⟨Z945,(R u101 Z1940 101),Z3320,Z945⟩⟩,⟨⟨(R u1 Z38 1),(R u57 Z1251 57),(R u14 Z2336 14),Z3824⟩,⟨Z400,(R Z1579 u15 15),(R u56 Z2652 56),Z4045⟩,⟨(R u14 Z677 14),Z1822,(R u123 (R u121 Z3036 121) 123),Z4139⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z2000 101),Z3417,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2366,Z3909⟩,⟨(R (R Z455 u89 89) u105 105),(R u37 (R u1 Z1672 1) 37),(R Z2698 u120 120),Z4079⟩,⟨(R (R u79 Z776 79) u111 111),(R u37 Z1874 37),Z3168,(R (R u79 Z776 79) u111 111)⟩,⟨(R u85 Z1073 85),Z2042,Z3503,(R u85 Z1073 85)⟩⟩,⟨⟨(R u76 Z172 76),(R Z1470 u157 157),(R Z2406 u15 15),Z3998⟩,⟨Z505,(R u114 Z1754 114),(R Z2803 u120 120),Z4099⟩,⟨Z894,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z894⟩,⟨(R u85 Z1112 85),Z2135,Z3639,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 Z1196 32),(R u37 Z2278 37),Z3755⟩,⟨(R u79 Z331 79),Z1533,(R (R u114 (R Z2591 u113 113) 114) u122 122),Z4031⟩,⟨(R u92 (R u76 Z599 76) 92),Z1799,(R (R (R u56 Z2885 56) u64 64) u184 184),Z4123⟩,⟨Z957,(R u37 Z1960 37),Z3325,Z957⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u14 Z2342 14),Z3867⟩,⟨Z404,(R Z1601 u96 96),Z2656,Z4051⟩,⟨(R u14 Z687 14),(R (R Z1840 u44 44) u164 164),(R u123 (R u121 Z3040 121) 123),Z4151⟩,⟨(R u21 Z1048 21),(R u56 Z2017 56),Z3427,(R u21 Z1048 21)⟩⟩,⟨⟨(R u65 Z115 65),(R u92 (R u76 Z1430 76) 92),(R Z2377 u78 78),Z3916⟩,⟨Z469,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2719 21) 37),Z4083⟩,⟨(R u32 Z797 32),(R u37 Z1882 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u32 Z797 32)⟩,⟨(R u21 Z1078 21),Z2050,Z3519,(R u21 Z1078 21)⟩⟩,⟨⟨(R u76 Z176 76),Z1500,Z2439,Z4008⟩,⟨Z532,(R u114 Z1758 114),(R u56 Z2813 56),Z4103⟩,⟨(R Z908 u50 50),(R u37 Z1908 37),Z3246,(R Z908 u50 50)⟩,⟨(R u21 Z1140 21),(R (R Z2142 u58 58) u170 170),Z3645,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u56 Z1201 56),(R Z2299 u173 173),Z3767⟩,⟨(R u79 Z343 79),Z1553,Z2606,Z4036⟩,⟨Z618,Z1809,(R u57 Z2926 57),Z4128⟩,⟨Z972,(R u37 Z1971 37),Z3351,Z972⟩⟩,⟨⟨(R u65 Z66 65),Z1341,Z2346,Z3899⟩,⟨(R u1 Z414 1),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R u56 Z2666 56),Z4055⟩,⟨(R (R u14 Z693 14) u142 142),Z1845,(R u92 Z3096 92),Z4157⟩,⟨(R u85 Z1060 85),(R u56 Z2023 56),Z3488,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u92 (R u76 Z1440 76) 92),Z2383,Z3983⟩,⟨Z479,Z1727,Z2753,Z4089⟩,⟨(R u76 Z821 76),(R u101 Z1890 101),(R (R Z3206 u122 122) u125 125),(R u76 Z821 76)⟩,⟨(R u21 Z1085 21),(R Z2060 u120 120),Z3525,(R u21 Z1085 21)⟩⟩,⟨⟨(R u76 Z181 76),Z1507,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4016⟩,⟨(R u76 Z541 76),Z1771,Z2824,Z4108⟩,⟨(R u114 Z927 114),(R u37 Z1913 37),Z3296,(R u114 Z927 114)⟩,⟨(R u21 Z1144 21),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3661,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1239 57),Z2330,Z3816⟩,⟨Z371,(R u32 Z1560 32),(R (R Z2618 u59 59) u179 179),Z4040⟩,⟨(R u79 Z660 79),Z1815,(R u123 (R u121 Z3026 121) 123),Z4134⟩,⟨Z992,(R u101 Z1985 101),Z3378,Z992⟩⟩,⟨⟨(R u65 Z71 65),Z1358,Z2350,Z3904⟩,⟨(R Z429 u137 137),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u114 Z2677 114),Z4060⟩,⟨(R (R u79 Z772 79) u111 111),(R Z1868 u108 108),(R u57 Z3117 57),Z4161⟩,⟨(R u85 Z1065 85),Z2029,Z3496,(R u85 Z1065 85)⟩⟩,⟨⟨Z157,(R u21 Z1452 21),Z2390,Z3991⟩,⟨Z495,Z1749,(R Z2778 u50 50),Z4093⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1895 101),Z3211,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1107 85),(R u57 Z2074 57),Z3610,(R u85 Z1107 85)⟩⟩,⟨⟨Z186,(R u32 Z1513 32),(R (R Z2484 u108 108) u111 111),Z4021⟩,⟨(R u79 (R u76 Z545 76) 79),Z1782,(R Z2856 u120 120),Z4113⟩,⟨Z941,(R u101 Z1935 101),(R (R Z3316 u96 96) u120 120),Z941⟩,⟨(R u85 Z1169 85),Z2183,Z3668,(R u85 Z1169 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u56 (R u32 Z1191 32) 56),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3752⟩,⟨(R (R Z298 u69 69) u78 78),Z1518,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z4027⟩,⟨(R u79 Z556 79),Z1796,(R (R (R u56 Z2880 56) u64 64) u184 184),Z4119⟩,⟨Z946,(R u101 Z1941 101),Z3321,Z946⟩⟩,⟨⟨(R u1 Z39 1),Z1256,(R u14 Z2339 14),Z3854⟩,⟨Z401,(R u79 Z1595 79),(R u56 Z2653 56),Z4047⟩,⟨(R u14 Z681 14),Z1825,(R u123 (R u121 Z3037 121) 123),Z4140⟩,⟨Z1038,(R Z2009 u111 111),Z3418,Z1038⟩⟩,⟨⟨(R u1 Z102 1),(R u92 Z1372 92),Z2367,Z3911⟩,⟨Z459,(R u37 (R u1 Z1677 1) 37),Z2700,Z4080⟩,⟨Z777,(R u37 Z1875 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z777⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2044,Z3505,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z173,(R u85 Z1475 85),(R Z2408 u15 15),Z4000⟩,⟨(R Z510 u78 78),(R u114 Z1755 114),Z2806,Z4100⟩,⟨Z897,Z1905,(R (R (R Z3233 u59 59) u64 64) u191 191),Z897⟩,⟨(R u21 Z1130 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3641,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u56 (R u32 Z1197 32) 56),(R u37 Z2284 37),Z3756⟩,⟨Z333,Z1544,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z4032⟩,⟨(R u92 (R u76 Z603 76) 92),Z1800,(R u57 Z2923 57),Z4124⟩,⟨Z959,(R u37 Z1961 37),Z3326,Z959⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2343,Z3868⟩,⟨Z405,(R u32 Z1608 32),Z2657,Z4052⟩,⟨(R u14 Z690 14),(R (R Z1842 u44 44) u164 164),(R u123 (R u121 Z3041 121) 123),Z4152⟩,⟨(R u21 Z1050 21),(R u56 Z2019 56),Z3428,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u92 (R u76 Z1434 76) 92),(R Z2378 u78 78),Z3917⟩,⟨(R u14 Z476 14),Z1712,(R u37 (R u21 Z2720 21) 37),Z4084⟩,⟨(R u79 (R u76 Z808 76) 79),(R u37 Z1885 37),Z3198,(R u79 (R u76 Z808 76) 79)⟩,⟨(R u21 Z1080 21),Z2052,Z3521,(R u21 Z1080 21)⟩⟩,⟨⟨(R u76 Z178 76),(R u32 Z1501 32),Z2444,Z4011⟩,⟨(R (R Z533 u12 12) u15 15),Z1760,(R u56 Z2814 56),Z4104⟩,⟨Z921,(R u37 Z1910 37),(R (R Z3261 u111 111) u125 125),Z921⟩,⟨(R u21 Z1141 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3647,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u56 (R u32 Z1202 32) 56),(R u101 Z2311 101),Z3769⟩,⟨(R u79 Z344 79),(R u32 Z1554 32),Z2613,Z4037⟩,⟨(R (R Z644 u5 5) u15 15),Z1812,(R u57 Z2927 57),Z4130⟩,⟨Z984,(R u37 Z1972 37),Z3352,Z984⟩⟩,⟨⟨(R u65 Z68 65),Z1352,(R u14 Z2347 14),Z3900⟩,⟨(R u1 Z417 1),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2667,Z4056⟩,⟨(R (R u14 Z695 14) u142 142),Z1850,(R u57 Z3106 57),Z4158⟩,⟨(R u85 Z1061 85),(R u56 Z2025 56),Z3489,(R u85 Z1061 85)⟩⟩,⟨⟨Z139,(R (R u92 Z1442 92) u96 96),Z2385,Z3984⟩,⟨(R Z483 u12 12),Z1730,(R u56 Z2767 56),Z4090⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1891 101),(R (R Z3207 u122 122) u125 125),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1086 21),(R Z2061 u120 120),Z3557,(R u21 Z1086 21)⟩⟩,⟨⟨(R u76 Z182 76),(R u14 Z1510 14),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4017⟩,⟨(R u76 Z542 76),Z1772,Z2832,Z4109⟩,⟨(R u114 Z929 114),(R u101 Z1932 101),Z3302,(R u114 Z929 114)⟩,⟨(R Z1154 u151 151),(R (R Z2168 u105 105) u122 122),Z3663,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1242 57),Z2332,Z3817⟩,⟨(R Z378 u136 136),(R u32 Z1562 32),(R (R Z2619 u59 59) u179 179),Z4041⟩,⟨(R (R Z669 u69 69) u78 78),Z1817,(R u123 (R u121 Z3027 121) 123),Z4135⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1987 101),Z3380,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z87,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2356,Z3905⟩,⟨(R u65 Z434 65),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2683,Z4062⟩,⟨(R (R u79 Z773 79) u111 111),(R Z1869 u108 108),(R u57 Z3118 57),Z4165⟩,⟨(R u85 Z1066 85),(R u56 Z2030 56),Z3498,(R u85 Z1066 85)⟩⟩,⟨⟨Z160,(R u21 Z1456 21),Z2394,Z3992⟩,⟨(R u76 Z499 76),(R u114 Z1750 114),(R u114 Z2796 114),Z4094⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1896 101),Z3225,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1109 85),(R u57 Z2076 57),Z3613,(R u85 Z1109 85)⟩⟩,⟨⟨(R u76 Z187 76),(R u32 (R u14 Z1514 14) 32),(R Z2485 u111 111),Z4022⟩,⟨(R u76 Z546 76),Z1785,(R u56 Z2862 56),Z4114⟩,⟨Z942,(R u101 Z1936 101),Z3317,Z942⟩,⟨(R u85 Z1171 85),Z2188,Z3670,(R u85 Z1171 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
