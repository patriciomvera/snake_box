import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2613087 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925283) (lf 57349) (lf 57349)) (lf 88859811120685952352403462) (lf 43985163288584) (lf 1080995317913796814)) (node (node (lf 2751668233) (lf 15033262176) (lf 2751668233) (lf 2751668233)) (lf 3984766962290204639244) (lf 5436448785) (lf 16980598971)) (node (lf 46730922074131) (lf 3691405331) (lf 4501428942933745877018) (lf 3178789)) (node (lf 155037179789339) (lf 1423205656064114740) (lf 1099005867595432100) (lf 3195235))) (node (node (node (lf 1409359877) (lf 136350717116456) (lf 1409359877) (lf 1409359877)) (lf 22542605918217) (lf 1794243) (lf 1007715)) (node (node (lf 11611021453) (lf 136355548954736) (lf 11611021453) (lf 11611021453)) (lf 4228243495) (lf 6107619411) (lf 8188182622)) (node (lf 12147957909) (lf 29140413874196) (lf 12839492374438441812044) (lf 3309867)) (node (lf 10403111055) (lf 16980091061) (lf 9076870068535266394278) (lf 83572547584016))) (node (node (node (lf 7231862348606289805445) (lf 123157516910646) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 792726454291169416) (lf 13758931085) (lf 2056419)) (node (lf 1187857) (lf 8781505959783715618958) (lf 121510599237829) (lf 3195139)) (node (lf 47832446984211) (lf 34088551858198) (lf 53332690001999) (lf 3350935)) (node (lf 811043) (lf 12752224432) (lf 909419) (lf 10939990040))) (node (node (node (lf 13355901063) (lf 14227783764) (lf 13355901063) (lf 13355901063)) (lf 1417379) (lf 16040730831) (lf 16443416757)) (node (lf 3422724115) (lf 11879686313) (lf 136904298930389) (lf 3162391)) (node (lf 18143619751945) (lf 8254890043) (lf 53332622835744) (lf 3178833)) (node (lf 11611185285) (lf 5839118407) (lf 16980484301) (lf 12080021539)))) (node (node (node (node (lf 286739) (lf 16912449571) (lf 286739) (lf 286739)) (lf 100616656707719) (lf 745549) (lf 62129856946225)) (node (node (lf 92919001325703) (lf 138553498501216) (lf 92919001325703) (lf 92919001325703)) (lf 15906250925) (lf 7583965201) (lf 68727731888189)) (node (lf 46732801155093) (lf 12148170899) (lf 1810525) (lf 3309861)) (node (lf 12550627475) (lf 1548475) (lf 61029808365639) (lf 3178861))) (node (node (node (lf 4630683653) (lf 116560312827956) (lf 4630683653) (lf 4630683653)) (lf 26391030841380) (lf 5436448837) (lf 811059)) (node (lf 13758734477) (lf 7449600047) (lf 14295916691) (lf 16980582625)) (node (lf 117110136316053) (lf 846776247694688404) (lf 16980353243) (lf 3277107)) (node (lf 122058542629014) (lf 4228309039) (lf 9076870067985174806694) (lf 100065222246416))) (node (node (node (lf 4764803079) (lf 131953610063926) (lf 4764803079) (lf 4764803079)) (lf 1044931881915957384) (lf 1695823) (lf 1859763)) (node (lf 2951695233922430500872) (lf 26941055115281) (lf 9003002018649834406036) (lf 3293443)) (node (lf 10256777044238822162438) (lf 100617327796375) (lf 6376054863) (lf 3293509)) (node (lf 1859747) (lf 1859779) (lf 1958123) (lf 13087473688))) (node (node (node (lf 13745036271623) (lf 15772319828) (lf 13745036271623) (lf 13745036271623)) (lf 1532079) (lf 13893165199) (lf 2039929)) (node (lf 5570224147) (lf 16174686381) (lf 136354476007636) (lf 3293463)) (node (lf 17593863929864) (lf 12819341499) (lf 15101272273) (lf 3277139)) (node (lf 30239724216359) (lf 6912794631) (lf 1957999) (lf 1597475)))) (node (node (node (node (lf 1335429) (lf 13087604776) (lf 1335429) (lf 1335429)) (lf 127005875364007) (lf 1486246157188972620) (lf 62129789829168)) (node (node (lf 92919001391241) (lf 136354877866086) (lf 92919001391241) (lf 92919001391241)) (lf 12684992653) (lf 132505178595473) (lf 68727664771132)) (node (lf 10182981059645083369476) (lf 6863008549520194945170) (lf 53332555767885) (lf 3227943)) (node (lf 12684845197) (lf 12685058221) (lf 60480052543558) (lf 3244399))) (node (node (node (lf 11074084997) (lf 12080472116) (lf 11074084997) (lf 11074084997)) (lf 97318121824421) (lf 7315497029) (lf 2056437)) (node (lf 96216999387271) (lf 11879702671) (lf 51132995510293) (lf 2072801)) (node (lf 117110136283269) (lf 9002857884217955877012) (lf 16980386013) (lf 3309885)) (node (lf 53328528744465) (lf 12819292335) (lf 132506789404841) (lf 123154966773776))) (node (node (node (lf 9597689991) (lf 1597526) (lf 9597689991) (lf 9597689991)) (lf 483373) (lf 6375989319) (lf 2040053)) (node (lf 792713258540826760) (lf 11215841098488869093392) (lf 52232641470535) (lf 3178761)) (node (lf 12282175639) (lf 1107989974220161190) (lf 123160269373646) (lf 3227975)) (node (lf 10773096719422698307588) (lf 5704818693) (lf 68727060930637) (lf 126454038577176))) (node (node (node (lf 2751537159) (lf 15033172054) (lf 2751537159) (lf 2751537159)) (lf 1053944579064430754) (lf 8781650092566125265038) (lf 16712016089)) (node (lf 14161191059) (lf 132503030800529) (lf 1794139) (lf 3293467)) (node (lf 84122707067016) (lf 16845889723) (lf 1892579) (lf 3244381)) (node (lf 56628540153895) (lf 127007486173319) (lf 7584211023) (lf 704547)))) (node (node (node (node (lf 1335443) (lf 126455112319016) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 1925325) (lf 16175177961)) (node (node (lf 756688309946753156) (lf 16643981419) (lf 756688309946753156) (lf 756688309946753156)) (lf 1433647) (lf 1728595) (lf 9335178535360133824700)) (node (lf 12147925139) (lf 29140480991253) (lf 12839366271999406669900) (lf 3162411)) (node (lf 120956615032972) (lf 16980091053) (lf 135805324288167) (lf 3342703))) (node (node (node (lf 13221601413) (lf 138550545711156) (lf 13221601413) (lf 13221601413)) (lf 128104447402121) (lf 15906513101) (lf 2056439)) (node (lf 11745222791) (lf 16040452263) (lf 50583239688212) (lf 1974497)) (node (lf 47830433718291) (lf 34638307680279) (lf 9298167940976811344076) (lf 3244351)) (node (lf 1335331) (lf 12819292335) (lf 16712016041) (lf 131951059927056))) (node (node (node (lf 10134610055) (lf 1925315) (lf 10134610055) (lf 10134610055)) (lf 483363) (lf 7449731087) (lf 16980549845)) (node (lf 936845489248239752) (lf 132503030849705) (lf 51682885648454) (lf 3178773)) (node (lf 1253401) (lf 9076653868811560468630) (lf 53332689952801) (lf 3244363)) (node (lf 99517145063557) (lf 13758931077) (lf 13429788191944845393964) (lf 136349643374616))) (node (node (node (lf 2751537157) (lf 16107044950) (lf 2751537157) (lf 2751537157)) (lf 7315267629) (lf 62128917192783) (lf 8389615707)) (node (lf 14161240211) (lf 3691421747) (lf 6241869851) (lf 3244321)) (node (lf 118757524668552) (lf 1548349) (lf 15906414757) (lf 3211615)) (node (lf 56628003266567) (lf 4765294601) (lf 110620845065368920025317422) (lf 15435874339))))) (node (node (node (node (node (lf 155653) (lf 16107044899) (lf 155653) (lf 155653)) (lf 100617059377319) (lf 4698177544) (lf 1080995317913600174)) (node (node (lf 79790579942186610048679940) (lf 15772418144) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879686309) (lf 62128917192781) (lf 16846119099)) (node (lf 46732801122323) (lf 92484965266054652776169490) (lf 14832853147) (lf 3195173)) (node (lf 1269907) (lf 1423205656064114732) (lf 1099008066618687652) (lf 3228003))) (node (node (node (lf 2483101701) (lf 138549740404776) (lf 2483101701) (lf 2483101701)) (lf 26940786663433) (lf 1925339) (lf 1007699)) (node (node (lf 13758505101) (lf 138554572243056) (lf 13758505101) (lf 13758505101)) (lf 3154436111) (lf 5839151123) (lf 8188182590)) (node (lf 14295441557) (lf 270245118056103956) (lf 123709890978005) (lf 3326251)) (node (lf 12819062935) (lf 16980091053) (lf 8781695141208057757862) (lf 10939924496))) (node (node (node (lf 1105927) (lf 126456051843126) (lf 1105927) (lf 1105927)) (lf 1044931881915957412) (lf 14832738445) (lf 2056403)) (node (lf 26940249612297) (lf 1450033) (lf 119311307415701) (lf 3227907)) (node (lf 47832446984199) (lf 30239925518358) (lf 6510338135) (lf 3178821)) (node (lf 1351843) (lf 1614019) (lf 876643) (lf 92369177608216))) (node (node (node (lf 13356032135) (lf 123159530176596) (lf 13356032135) (lf 13356032135)) (lf 1532077) (lf 14027448463) (lf 16712130791)) (node (lf 5570207763) (lf 97318390276241) (lf 123709622493337) (lf 3211543)) (node (lf 17593863946260) (lf 4228341811) (lf 53332488618016) (lf 3211601)) (node (lf 12148056197) (lf 6912860231) (lf 16980484269) (lf 12080930868)))) (node (node (node (node (lf 1161947396767268868) (lf 16912769148) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 127005875314855) (lf 876621) (lf 62129856716849)) (node (node (lf 84122371432581) (lf 15435915366) (lf 84122371432581) (lf 84122371432581)) (lf 12684992677) (lf 62128917192721) (lf 68726792364093)) (node (lf 46732801122309) (lf 12550856883) (lf 53332555817045) (lf 3326245)) (node (lf 14698373275) (lf 16980091067) (lf 61029808365607) (lf 3309933))) (node (node (node (lf 4630814725) (lf 12080300084) (lf 4630814725) (lf 4630814725)) (lf 22542538801160) (lf 6241787981) (lf 679987)) (node (lf 918828891648401540) (lf 4058562945784431820814) (lf 981901281160872082) (lf 2072825)) (node (lf 12147925125) (lf 1098981675319574692) (lf 123709890928845) (lf 3309875)) (node (lf 122058542629006) (lf 1432179320012849198) (lf 16175145191) (lf 13087408144))) (node (node (node (lf 2617434119) (lf 136351656640566) (lf 2617434119) (lf 2617434119)) (lf 1044931881915941000) (lf 5436465223) (lf 1728691)) (node (lf 2951695242168969052172) (lf 62125695672361) (lf 9002984002601856041108) (lf 3318163)) (node (lf 10268893331) (lf 105015642742935) (lf 12913153249393756520526) (lf 3342661)) (node (lf 1351717) (lf 1613893) (lf 1925347) (lf 116558433779736))) (node (node (node (lf 1140924423) (lf 131955623329876) (lf 1140924423) (lf 1140924423)) (lf 1925295) (lf 16040845519) (lf 16712130793)) (node (lf 3025491222364862709779) (lf 132503030833297) (lf 123159866671256) (lf 3326231)) (node (lf 119307280507029) (lf 16845873339) (lf 1013431976714764496) (lf 3342675)) (node (lf 25841275035655) (lf 56630687948871) (lf 7584211047) (lf 1597603)))) (node (node (node (node (lf 1597573) (lf 116559507521576) (lf 1597573) (lf 1597573)) (lf 127005338427527) (lf 1695949) (lf 62129789599792)) (node (node (lf 756683911430455428) (lf 138553901154406) (lf 756683911430455428) (lf 756683911430455428)) (lf 15906349229) (lf 123709085556881) (lf 68726725247036)) (node (lf 10268876947) (lf 1482805) (lf 68725987057749) (lf 3260711)) (node (lf 14832328845) (lf 1548469) (lf 60480052543526) (lf 3260783))) (node (node (node (lf 13221568645) (lf 15772057652) (lf 13221568645) (lf 13221568645)) (lf 92919941079177) (lf 7315628109) (lf 2007267)) (node (lf 113809185431687) (lf 16040468655) (lf 50583239802948) (lf 16712081633)) (node (lf 7822230218758660702340) (lf 1098981675319459988) (lf 14832804045) (lf 3326269)) (node (lf 158331889188880) (lf 1564855) (lf 136904835915945) (lf 126453501706256))) (node (node (node (lf 10134560903) (lf 15033983072) (lf 10134560903) (lf 10134560903)) (lf 876589) (lf 7449731143) (lf 16712114389)) (node (lf 936828446616682632) (lf 11216124826914795126800) (lf 52232641470487) (lf 3178765)) (node (lf 100615582834823) (lf 1107989974220161174) (lf 1843297) (lf 3342663)) (node (lf 10773132750418740527108) (lf 1459212463857246212) (lf 68727060930605) (lf 10201423896))) (node (node (node (lf 1140924421) (lf 15435874390) (lf 1140924421) (lf 1140924421)) (lf 1417261) (lf 1712209) (lf 1121531563521933528)) (node (lf 10403111059) (lf 16174686353) (lf 6376104027) (lf 3326235)) (node (lf 972861642219094152) (lf 12550824091) (lf 15906709701) (lf 3277149)) (node (lf 56627600613383) (lf 113263053914246) (lf 7584210991) (lf 1335382)))) (node (node (node (node (lf 1597587) (lf 11275165736) (lf 1597587) (lf 1597587)) (lf 8486322024707295297670) (lf 1695939) (lf 16175177905)) (node (node (lf 1155085) (lf 16644923512) (lf 1155085) (lf 1155085)) (lf 3288719399) (lf 5839167571) (lf 8255299679)) (node (lf 14295408787) (lf 33538661720085) (lf 12839492374438441861204) (lf 3195179)) (node (lf 120958896783508) (lf 2072765) (lf 128108608413863) (lf 3252619))) (node (node (node (lf 11074183301) (lf 13087719478) (lf 11074183301) (lf 11074183301)) (lf 97318121808009) (lf 14027432077) (lf 2023651)) (node (lf 13892706439) (lf 12819226767) (lf 119311307530437) (lf 138555110064352)) (node (lf 30238247673863) (lf 30239992635415) (lf 1826911) (lf 3277119)) (node (lf 303139) (lf 1564861) (lf 1117024664621465768) (lf 136349106503696))) (node (node (node (lf 11208351879) (lf 16107724912) (lf 11208351879) (lf 11208351879)) (lf 876603) (lf 4058707078566841466894) (lf 16980549813)) (node (lf 1204243) (lf 11879702673) (lf 51682885648406) (lf 3227925)) (node (lf 18143619768341) (lf 4228358203) (lf 53332555735073) (lf 3260747)) (node (lf 12148088997) (lf 14295801989) (lf 16980517101) (lf 138548666662936))) (node (node (node (lf 22541666230281) (lf 16643981398) (lf 22541666230281) (lf 22541666230281)) (lf 4094009381) (lf 53331750412305) (lf 8389615675)) (node (lf 7748434236364146507923) (lf 3959857203) (lf 6376087635) (lf 3277089)) (node (lf 1269787) (lf 68723570860085) (lf 1099008067021586628) (lf 3293535)) (node (lf 56628540137479) (lf 5436399625) (lf 132507192058063) (lf 15436374118))))) (node (node (node (node (node (lf 286725) (lf 16107462768) (lf 286725) (lf 286725)) (lf 96218610196615) (lf 5369282568) (lf 1974385)) (node (node (lf 84122371432583) (lf 131956428636256) (lf 84122371432583) (lf 84122371432583)) (lf 12685025453) (lf 7584096337) (lf 1135045110511911098)) (node (lf 29138736029701) (lf 12282405043) (lf 14967070875) (lf 3227941)) (node (lf 1532059) (lf 1423205656064065580) (lf 1099008067021340836) (lf 3309923))) (node (node (node (lf 4630585349) (lf 100067638165556) (lf 4630585349) (lf 4630585349)) (lf 26940786647049) (lf 1053962173398220994) (lf 1007667)) (node (node (lf 11610988677) (lf 138555109113976) (lf 11610988677) (lf 11610988677)) (lf 7449468967) (lf 12470404365078758055954) (lf 8188051518)) (node (lf 99516071190661) (lf 32988905898004) (lf 15101305051) (lf 3178801)) (node (lf 104463940632718) (lf 1564735) (lf 9076843046387410583718) (lf 92368640737296))) (node (node (node (lf 1543577607) (lf 12214689846) (lf 1543577607) (lf 1543577607)) (lf 8560081976655523119240) (lf 15906480269) (lf 2056371)) (node (lf 44532435656713) (lf 26941189333009) (lf 9003002018649834406084) (lf 3252619)) (node (lf 10256632912558071889926) (lf 34088551759894) (lf 6510338127) (lf 3195205)) (node (lf 1368227) (lf 1630403) (lf 1007723) (lf 98966247473176))) (node (node (node (lf 7305658333200028598407) (lf 126458065109076) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925293) (lf 14966972615) (lf 16712130743)) (node (lf 1812127763) (lf 132503030833321) (lf 136903762026649) (lf 3227927)) (node (lf 13745371906056) (lf 4228341787) (lf 15101321433) (lf 3162451)) (node (lf 6641602578041397330052) (lf 6912925767) (lf 15906480301) (lf 12214255651)))) (node (node (node (node (lf 1106053) (lf 98967321215016) (lf 1106053) (lf 1106053)) (lf 127004935774343) (lf 745551) (lf 62129722499121)) (node (node (lf 92918464454789) (lf 15772467302) (lf 92918464454789) (lf 92918464454789)) (lf 11611185293) (lf 101553901350691461298487312) (lf 68727664902236)) (node (lf 10182836929063844724740) (lf 12282388627) (lf 68725987057755) (lf 3162407)) (node (lf 12550627475) (lf 139100906021045) (lf 56631493189671) (lf 3342701))) (node (node (node (lf 9463472261) (lf 123157382692916) (lf 9463472261) (lf 9463472261)) (lf 26391030841352) (lf 7315529805) (lf 67076786634802)) (node (lf 1216014783430647814) (lf 11879702695) (lf 1744981) (lf 16980517089)) (node (lf 14295408773) (lf 1098981675319574676) (lf 15101305045) (lf 3178813)) (node (lf 122058542596238) (lf 12819325111) (lf 16712016103) (lf 116557896908816))) (node (node (node (lf 4764917767) (lf 138550679928886) (lf 4764917767) (lf 4764917767)) (lf 385069) (lf 6376005711) (lf 9224480056518695862450)) (node (lf 97316511015053) (lf 62125695672337) (lf 9003002017000365523092) (lf 3326211)) (node (lf 100615582834835) (lf 135801968320663) (lf 15101321435) (lf 3162439)) (node (lf 29140078370853) (lf 5704884293) (lf 2056427) (lf 10201251864))) (node (node (node (lf 22541666164743) (lf 136353669906516) (lf 22541666164743) (lf 22541666164743)) (lf 1532067) (lf 14966972559) (lf 16712130777)) (node (lf 10134659219) (lf 11879653521) (lf 136354006204568) (lf 3195163)) (node (lf 119307280507017) (lf 12819325107) (lf 1859683) (lf 3178845)) (node (lf 56628003282983) (lf 56630687883271) (lf 62129856897103) (lf 14227767331)))) (node (node (node (node (lf 1335431) (lf 11274993704) (lf 1335431) (lf 1335431)) (lf 127005875298439) (lf 1679555) (lf 62129655382064)) (node (node (lf 756688309476966532) (lf 16107044971) (lf 756688309476966532) (lf 756688309476966532)) (lf 15906218125) (lf 132505178579089) (lf 16980549821)) (node (lf 99516071190675) (lf 33538661834789) (lf 68725987057741) (lf 3309863)) (node (lf 12684796045) (lf 16980091061) (lf 56631426072614) (lf 3285391))) (node (node (node (lf 10000375941) (lf 131953475846196) (lf 10000375941) (lf 10000375941)) (lf 97318121824393) (lf 6241755149) (lf 2007251)) (node (lf 11745239183) (lf 12819226791) (lf 50583239802900) (lf 2040049)) (node (lf 1237015) (lf 1499191) (lf 16980353237) (lf 3162431)) (node (lf 158336117121048) (lf 1564847) (lf 16712081641) (lf 9664552976))) (node (node (node (lf 11208302727) (lf 15436636262) (lf 11208302727) (lf 11208302727)) (lf 385059) (lf 5302181903) (lf 16712114357)) (node (lf 936845489248256140) (lf 11879702697) (lf 47834326425623) (lf 3211535)) (node (lf 12282159251) (lf 1107986125593821334) (lf 53332690051153) (lf 3162443)) (node (lf 99517413531813) (lf 14295867589) (lf 62129722466349) (lf 15771828248))) (node (node (node (lf 22541666164741) (lf 876630) (lf 22541666164741) (lf 22541666164741)) (lf 3288703013) (lf 6510223439) (lf 2056315)) (node (lf 14161207443) (lf 8855234388183685070992) (lf 6241869907) (lf 3178785)) (node (lf 118757524684948) (lf 16845856923) (lf 15906709669) (lf 3293533)) (node (lf 30239724199943) (lf 126457193447558) (lf 7449927759) (lf 15033172003)))) (node (node (node (node (lf 873787397950718084) (lf 15771959336) (lf 873787397950718084) (lf 873787397950718084)) (lf 1384489) (lf 1794255) (lf 16175145137)) (node (node (lf 1207006484530044932) (lf 16912449643) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 4228259887) (lf 6107603027) (lf 8255168575)) (node (lf 117110136283283) (lf 32988906012708) (lf 12839492374438441861196) (lf 3244331)) (node (lf 120958896783500) (lf 12685058221) (lf 127008828350631) (lf 3187075))) (node (node (node (lf 13221666949) (lf 116560447045686) (lf 13221666949) (lf 13221666949)) (lf 128104984289445) (lf 14832738501) (lf 2023635)) (node (lf 13892968591) (lf 16040583343) (lf 119311307530389) (lf 3162371)) (node (lf 47830433718279) (lf 34638307581975) (lf 53332690034775) (lf 3309887)) (node (lf 319523) (lf 1564849) (lf 1925227) (lf 138548129792016))) (node (node (node (lf 13355835527) (lf 16644595832) (lf 13355835527) (lf 13355835527)) (lf 10994736881380318609442) (lf 14027448519) (lf 2007253)) (node (lf 1543675923) (lf 16174686383) (lf 47834259308566) (lf 3277077)) (node (lf 13745439023113) (lf 4094124083) (lf 53332622934096) (lf 3293515)) (node (lf 11342749829) (lf 954875284410613892) (lf 16175177933) (lf 11274616867))) (node (node (node (lf 1677860873) (lf 16912449622) (lf 1677860873) (lf 1677860873)) (lf 7315234853) (lf 6510223437) (lf 1007707)) (node (lf 1220629) (lf 3557187603) (lf 8255168603) (lf 3293473)) (node (lf 155035032051730) (lf 68723570810925) (lf 1099008067021586596) (lf 3318163)) (node (lf 88858040197222780681601030) (lf 5436383241) (lf 132507192058031) (lf 1925155))))) (node (node (node (node (node (lf 155655) (lf 16644333688) (lf 155655) (lf 155655)) (lf 127005338443943) (lf 5369266184) (lf 62129856946257)) (node (node (lf 92918464454791) (lf 136354475212896) (lf 92918464454791) (lf 92918464454791)) (lf 11879686285) (lf 6510223377) (lf 2072701)) (node (lf 46730922074117) (lf 12550840499) (lf 9224371956933029675162) (lf 3260709)) (node (lf 1794203) (lf 12685107381) (lf 1892455) (lf 3342691))) (node (node (node (lf 2483200005) (lf 13087703092) (lf 2483200005) (lf 2483200005)) (lf 216195324652584968) (lf 1679437) (lf 811091)) (node (lf 13758472325) (lf 4228243471) (lf 14698586323) (lf 7382745150)) (node (lf 117108257235077) (lf 103915996995749) (lf 14832853205) (lf 3227955)) (node (lf 122056126677134) (lf 4228341815) (lf 9076870068535266164902) (lf 98965710602256))) (node (node (node (lf 2617319431) (lf 15772074038) (lf 2617319431) (lf 2617319431)) (lf 1044928033423917192) (lf 8707854109071898083468) (lf 1859795)) (node (lf 44533509529617) (lf 62125695688745) (lf 8117540287063797563540) (lf 3260675)) (node (lf 10256777027746147745798) (lf 105015642841255) (lf 6376087639) (lf 3227973)) (node (lf 1466531) (lf 1728707) (lf 1941739) (lf 100065759117336))) (node (node (node (lf 1122313) (lf 14227955796) (lf 1122313) (lf 1122313)) (lf 1433763) (lf 16040714439) (lf 16577781943)) (node (lf 3422740499) (lf 11879686289) (lf 136904298930329) (lf 3277079)) (node (lf 17593863946248) (lf 4501284810151336230938) (lf 15101305049) (lf 3227987)) (node (lf 1368103) (lf 5839052807) (lf 9298240007368015970476) (lf 12215148598)))) (node (node (node (node (lf 1204357) (lf 100066832859176) (lf 1204357) (lf 1204357)) (lf 100617059360903) (lf 876635) (lf 62129789829200)) (node (node (lf 92919001325701) (lf 131956831289446) (lf 92919001325701) (lf 92919001325701)) (lf 15906218149) (lf 123709085573265) (lf 68727664902204)) (node (lf 10182981044251920580612) (lf 12550824083) (lf 68725718605909) (lf 3211559)) (node (lf 10403094669) (lf 16980091067) (lf 61029808136231) (lf 3211631))) (node (node (node (lf 10000343173) (lf 126455917625396) (lf 10000343173) (lf 10000343173)) (lf 26391030824968) (lf 6241755205) (lf 2023669)) (node (lf 9731956871) (lf 12819243183) (lf 51132995624981) (lf 2072817)) (node (lf 14295670933) (lf 1098977826827436180) (lf 15101305037) (lf 3244349)) (node (lf 999903581216882830) (lf 1564859) (lf 15638257833) (lf 9664380944))) (node (node (node (lf 4765048839) (lf 14228676692) (lf 4765048839) (lf 4765048839)) (lf 368675) (lf 7449747535) (lf 16980582645)) (node (lf 97316510998665) (lf 62125695639569) (lf 9003002018649834291348) (lf 3350935)) (node (lf 10268893319) (lf 855784546461073558) (lf 15101321423) (lf 3211591)) (node (lf 29139809902597) (lf 5167947781) (lf 1941613) (lf 123155503644696))) (node (node (node (lf 1677795335) (lf 138552693194836) (lf 1677795335) (lf 1677795335)) (lf 1925307) (lf 16040714383) (lf 16712114393)) (node (lf 10403094675) (lf 16174686377) (lf 136354476007576) (lf 3244315)) (node (lf 119307280490633) (lf 12819325083) (lf 1594332549051342882) (lf 3195229)) (node (lf 30239321546759) (lf 12027736550504854511622) (lf 62129856897071) (lf 14228414548)))) (node (node (node (node (lf 1597575) (lf 123156577386536) (lf 1597575) (lf 1597575)) (lf 6715398561535624495238) (lf 1794253) (lf 16175194349)) (node (node (lf 756688309946753158) (lf 16108052592) (lf 756688309946753158) (lf 756688309946753158)) (lf 8707709976289488437388) (lf 1080978823360118928) (lf 16980484285)) (node (lf 117108257235091) (lf 33538661834773) (lf 68725718556749) (lf 3326247)) (node (lf 103364428988556) (lf 1548461) (lf 60480052314150) (lf 3309935))) (node (node (node (lf 11074117765) (lf 136351522422836) (lf 11074117765) (lf 11074117765)) (lf 128104984289447) (lf 14027432133) (lf 2007219)) (node (lf 13892722831) (lf 11745419407) (lf 46734747664404) (lf 2040033)) (node (lf 30238247673875) (lf 34638307680295) (lf 16980353229) (lf 3211583)) (node (lf 158336117121040) (lf 12819325111) (lf 16175145129) (lf 15771762704))) (node (node (node (lf 13355786375) (lf 1597547) (lf 13355786375) (lf 13355786375)) (lf 876591) (lf 7449862223) (lf 2072821)) (node (lf 936845489248256136) (lf 97318524493969) (lf 52232641372183) (lf 3244303)) (node (lf 12282159239) (lf 1107989974220062870) (lf 53332690051105) (lf 3195211)) (node (lf 11611218085) (lf 117111747289221) (lf 13429734148749316948012) (lf 131951596797976))) (node (node (node (lf 1677795333) (lf 1925206) (lf 1677795333) (lf 1677795333)) (lf 4094042157) (lf 7583965263) (lf 1024123)) (node (lf 12013756563) (lf 1466419) (lf 8255152219) (lf 3211553)) (node (lf 118757524684936) (lf 9224227824150620029082) (lf 15637979301) (lf 3342685)) (node (lf 56628540203047) (lf 5436399685) (lf 7449927727) (lf 15033720928)))) (node (node (node (node (lf 1089541) (lf 131952670539816) (lf 1089541) (lf 1089541)) (lf 26940786663461) (lf 1925327) (lf 8892402629997261095088)) (node (node (lf 9731940485) (lf 16913358972) (lf 9731940485) (lf 9731940485)) (lf 7449485359) (lf 5704933395) (lf 7449862207)) (node (lf 10268876933) (lf 32988906012692) (lf 12839492372788973043788) (lf 3260715)) (node (lf 120958896734348) (lf 139100905971885) (lf 9076870068535266394310) (lf 3219847))) (node (node (node (lf 13221798021) (lf 12214517814) (lf 13221798021) (lf 13221798021)) (lf 128104984289417) (lf 15906480325) (lf 2023603)) (node (lf 927837190414786694) (lf 16040452239) (lf 117112149942421) (lf 3187075)) (node (lf 47832447000599) (lf 34088551858214) (lf 6510338139) (lf 3326271)) (node (lf 417827) (lf 1548465) (lf 893035) (lf 10200834072))) (node (node (node (lf 11208417415) (lf 16913031292) (lf 11208417415) (lf 11208417415)) (lf 1433773) (lf 14966989007) (lf 2007221)) (node (lf 1812111379) (lf 132503030849681) (lf 51682885550102) (lf 3326229)) (node (lf 18143619768329) (lf 4094124059) (lf 53332622934048) (lf 3342667)) (node (lf 12148121765) (lf 1630279) (lf 16175177901) (lf 11275624488))) (node (node (node (lf 2751602697) (lf 126458870415456) (lf 2751602697) (lf 2751602697)) (lf 7315365933) (lf 7583965261) (lf 1007675)) (node (lf 29138736029715) (lf 3959873587) (lf 6376087579) (lf 3326241)) (node (lf 155037179535378) (lf 1423171021246464044) (lf 1062977070576468132) (lf 3162467)) (node (lf 88859811084653856798556166) (lf 5369282628) (lf 131407143362735) (lf 1335403))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1362453c3e509b1 0x1a62454c3eb0a82 0x18fc1ab48ab8a6a 0x18dc199434f869e) (w 0xc141a943298652 0x4ac0ec83288667 0x22b633b86a486af 0x65a457c49b09b5)) (q (w 0x12ca458c28b051a 0x1a92459c68d0c46 0x110405548b58c46 0x22e6084831e916f) (w 0xe4c19648bb85f2 0x22fe1f284de917b 0x15fe2bf86330b09 0x9741d481e9067d))) (q (q (w 0x1b14380871d03a2 0x2c35e86c30d7e 0x230611a83c08b0b 0x230e31f86490b41) (w 0x59a462c5eb0d45 0x18941a048c780fa 0x153c2a684249193 0x233631584da9197)) (q (w 0x131e2678635098d 0xd02267c6430991 0x126c25a48cf85f2 0x454092801c91a3) (w 0x52c0a7801c91a7 0x235e317832c91ab 0x2222389c7950e25 0x236e35588d98d6e)))) (q (q (q (w 0x23761d783b504e1 0x1d5a46fc1db048d 0x138c40b48e18f3e 0x126c26c48e39026) (w 0x239e31186a091cb 0x1a041bb48e989b2 0x1bb63cf86ec91d7 0x9c2476c6e30289)) (q (w 0xa8c19f48ef85c2 0xbe419048f1854e 0x23d62e7869891e7 0x1b2c37448f78a12) (w 0x193c32c886c8d97 0x23e62f586128dd3 0x1044390877d0eb9 0x193c41b48fb84ba))) (q (q (w 0xc24196464f8cb6 0x7247fc11d11fb 0x11644744901823a 0x754194445588aa) (w 0x974367872288b3 0xecc104834e8e47 0x241608981709207 0x1b92483c30d06a5)) (q (w 0x48c41446e58f36 0x196426449098242 0x1b3c375490b8a6a 0x243614182708dd7) (w 0x2176403885d0039 0xcb2487c49b096d 0x80c1a749118742 0x70c0e282469227))))) (q (q (q (q (w 0x245e33e86a4922b 0x97248cc62b096d 0x17ac35347218e42 0x247645a84da9237) (w 0x247e3f9885111a9 0x235642787ef11a9 0x2446182865b1221 0x15f2480c1311201)) (q (w 0x19dc34849218b9e 0x249621c857a9247 0x19443394927886e 0xad415683c09253) (w 0x24b608f81789257 0x1542497c43f0bcd 0x69423289318a0a 0x23843c74933835a))) (q (q (w 0x136249ac5f90822 0x14242ae49378a86 0x166c33186729273 0xbe419f493b8ca6) (w 0x24fe3cd86c2927b 0xf4a4a0c00b0e3a 0x1d5435f89438e86 0xa3c2f349458822)) (q (w 0x92a4a3c57b0b02 0x25262f38289051e 0x6344a5c6850c99 0x4d41d281af01ee) (w 0xf6c00e84df0d4a 0x1f6c33b89470976 0x104c3ea81c50d56 0xfcc2348465083a)))) (q (q (q (w 0xf7c031859d078a 0x150c329859b0cc6 0x12ee302893b0f9a 0xe7e1c6839f04e1) (w 0x1044005893f0eb1 0x24fe28a855c9277 0x12ee25d86b50fad 0x251a4a6c1e70685)) (q (w 0xbe418e494f87b6 0x254e182832e92a3 0x1f2c4aac49b126d 0x141a25dc4bb07be) (w 0x17842be4957830e 0x12ee25d87cc92b3 0xe3e1c783a304e1 0x1b321d1c1db0af9))) (q (q (w 0x186c49746cd8d9e 0x15f412585810512 0x2484346461b83b6 0x24be2e7868c8d9f) (w 0xcb41db828b04e1 0x256e1828333065e 0xd4a4aec30b0c99 0x46447e495f8766)) (q (w 0x2586185827091fb 0x37e25a80df02f9 0x15724b1c6770d19 0xf2c2c04965890a) (w 0x25a6312833e92cf 0x1a324b5c4850ac1 0xf141f9496d8a26 0x25c6242856292df)))))) (q (q (q (q (q (w 0x10124b9c46507e5 0x25de0408975890a 0xd0a4bcc13f09bd 0x25f609f897b85f2) (w 0x21244bfc54312f1 0x260e2e9868e9303 0x2a245c48b0ac1 0x15ea361c6c50d86)) (q (w 0x6140d446c58ca2 0x261e03d8166930b 0x1a324c4c5cf0c3d 0x1e242eb498b8862) (w 0x263620887550d7e 0x714108896106a5 0x2646182832a931f 0xc2c4c9c3710c99))) (q (q (w 0x8440e28271131e 0xd5c184801c932b 0x81c1384997865a 0x266e1d286a29333) (w 0x23ca4cec1850339 0xbb406c499f8212 0x268e17683c09343 0x10124a0c94104b9)) (q (w 0x77c4c849a58102 0x26a617c831e934f 0xcfa38ec71d04b9 0x188c34649ab8c52) (w 0x20420149ad896a 0x1d663ac8410935f 0x26c61ce838704e1 0x188c3484997932e)))) (q (q (q (w 0xec19649b38966 0x26de145832c936b 0xc424dcc1090641 0x27c0cf40f781ee) (w 0x26f62f186989377 0x26fe040807d0f49 0x1a924e0c5e30af9 0x1af400549c38c4a)) (q (w 0xecc1e046bd8d7e 0x271609f84dc8d7f 0xf024e3c4eb0ce5 0x4d426f49c986f2) (w 0x273608488d09397 0x6fc4dc49cf8a26 0x265c10b49d18376 0x4ec0b34997838a))) (q (q (w 0x275639b83aa93a7 0x275e20887570f3e 0x21224ecc30b06ed 0x4140b449db827e) (w 0x277e28484c893bb 0x4fc1a149e181fa 0xfcc20f899693c7 0x240432a820b040e)) (q (w 0x27961e281c500c6 0x193425481e30039 0x27a632a83c513cf 0x27ae26e862b0685) (w 0xf6c2c049ed827e 0xcbc184801d13df 0x27c632a83c51202 0x16744f8832713d1))))) (q (q (q (q (w 0x198c0e280630b36 0x27a631584dc864f 0x9a43558685064d 0x9ac1e283f3083a) (w 0xad415683c100c6 0x9c41b589e6864f 0xcb414583f3083e 0xc9c10b830512a6)) (q (w 0x198c1e2890113ca 0x19542ce8063038a 0xc9e167822c8517 0x198c32a828b138d) (w 0x271a145c59b0aa6 0x166c2a986630ca2 0x254e31b83529203 0x271e43e897f1099))) (q (q (w 0x24ca4f2c06312dd 0xcfc1a183a5026a 0x27c60c1819a93cf 0xbe44f2846913cd) (w 0x19324f3c1e70aa6 0x6bc0c2868501ee 0x279420e846908ca 0x22b424c8135074a)) (q (w 0x20fc2a1893709be 0xf7c4e389e7108e 0x12ec2ce81c50cc6 0x2404329828b0d56) (w 0x271e4a7801c835f 0x1a424f3c0a101a9 0xd0a4f9c31f0c4a 0xecc49949f5826a)))) (q (q (q (w 0x27dc07989c693ef 0x7142a983b30356 0x107c209859d0b36 0xf141f9846508d2) (w 0x194c35586b500c6 0x352079c1af1202 0x121c2b0490185d6 0x27de1ed84c6938f)) (q (w 0x17344ca82630d09 0x150c40a49958c86 0x12a4186864c93f3 0x27f6250893693f7) (w 0x46c4ffc18301f5 0x280e254830d1403 0x203435a89771069 0xa2c25d83df01e6))) (q (q (w 0x20ac4f6882481e7 0x79c079820b035e 0x3ce14584bb07be 0x5c207cc0f90955) (w 0x22c06941af82a2 0x12ee255864c8517 0x19ca502c13502e1 0xc9a503c4e50ca6)) (q (w 0x61c0cd432780fe 0x21bc4aa887c9413 0x166c07983df140e 0x12ea505c6ab0cc6) (w 0x69c4998183068e 0x12ee2348995078a 0xf1433183f3083a 0x1a1c2a9859d00c6))))))) (q (q (q (q (q (q (w 0x265650584ad0ca2 0x3dc34280f90c99 0xf1449981a706de 0x3e61f9841d08d2) (w 0x18c1e281c510ee 0x12b418986870aa6 0xdbe03183c512e6 0x25541b789731329)) (q (w 0x18c1e283df0cc6 0xdbe50586510b3a 0xfcc20e84650975 0x18c1e28663140e) (w 0x3cc2a9859d0b36 0x12ee3288a0b0d0e 0x714503886901f1 0xc4c2a98063078a))) (q (q (w 0x119623289e481f3 0x166c33184bb01f2 0x194434380f30b3a 0x252a07cc36f1416) (w 0x198c503436f8622 0x193225dc0f30b36 0x264a4a5c37506e6 0xdbc4a581ab06da)) (q (w 0x11a40a8814b0956 0x71425d83f3083a 0x167403183c50cc6 0xc4c505868701e6) (w 0xfca07cc0f90ca2 0xf1423280f9083e 0xdf434740f980c6 0x19c0b8436d8ba6)))) (q (q (q (w 0x23843bc436f826a 0x27c14544658822 0x12ee15b80be8517 0xf7c41589551051) (w 0x166c0798a0701f2 0x24ac4cb40f98cc6 0x18c0e288d30726 0xcb22cec655078a)) (q (w 0xc1410888e19362 0x19540e288d30b3a 0x3cc07c83f3083e 0xcba079c063078a) (w 0x173c34940f983c6 0x1676040822c87e7 0x234e2c0843f0af9 0x18524b9c3cb098d))) (q (q (w 0x2040b249938912 0x13743138590932b 0x282e0ef88dc932f 0x1a82506c4890809) (w 0x15c42d24a0f8bd6 0x2642508c6630b5a 0x21724dac305136a 0x227c4d84a1383c6)) (q (w 0xe5c1384a15872a 0xf2c2c14a178712 0x1d163cf87449433 0x286e030806306a9) (w 0x23ea50ec4670c05 0x165250fc5f50bee 0x15c42d04a218c4e 0x28960f885969447))))) (q (q (q (q (w 0x1540bb4a278bd6 0x5e4018832e9453 0x19dc3504a2b824a 0x209c41988ca945b) (w 0x28be1ef85a89197 0x4d41aa4a318bd2 0x5dc01781749467 0x28de28484c6946b)) (q (w 0x28e633185ad1251 0x101a51dc1210651 0x28fe03f8a3d8912 0xd42520c0b50581) (w 0x288426e4a438422 0x291e0c28376948b 0x21e2524c1850335 0xabc4864a4b87ca))) (q (q (w 0x293602b85a4921b 0x6b2527c0b90359 0x17ac5164a518a76 0x29562b885a894a7) (w 0xcaa52bc5a90b75 0x101a52cc6330c92 0x19241974a5b8796 0x1b340054a5d8c66)) (q (w 0x297e14485828d9b 0xd52530c07f080d 0x197c07c4a63842a 0x29961f284dc81f3) (w 0xd42533c3e50b2d 0xad41aa4a698572 0x23e215ac3050666 0x199c1994a6b8912)))) (q (q (q (w 0x26de4db832e94db 0x29be0f383a5069d 0x1932538c5eb0c21 0x49407c4a7386d6) (w 0xd3c15b81ac94eb 0x67a53cc3b914ef 0x19d434c4a7b806e 0xad44ad4a7d8b9e)) (q (w 0x29fe1f2840292b7 0x299a540c0b708e1 0xb3c4514a838bd6 0x17a42d44a858f7a) (w 0x2a2601984ca950f 0x5d2545c3b3069d 0x19dc3514a8d82a2 0x22de01c88b6951f))) (q (q (w 0xc4225dc05b0975 0x17343424311838e 0x18062e486008d0b 0xf72255c3c70955) (w 0x71410b43dd8786 0x86e0e2821a842f 0xfd210cc1c50431 0x172430143f5878a)) (q (w 0x179e2e385e68c07 0xcca0f2c1c303c9 0xdcc07b4a918cca 0xdce0e1890c81ef) (w 0x22f2486c5c91439 0x16fc2ec4a1d8242 0x175e2df85d68bb3 0x7f246bc63f11ad)))))) (q (q (q (q (q (w 0x6f410041fd837a 0x7fe0de81fe8403 0x17e2181c1bf0605 0x170c2b745f98b82) (w 0x7460dd81d08adf 0x240a0e9c1bb03a5 0x195c4ac490382ae 0x270632b89c092b3)) (q (w 0x263a4f7c65d13dd 0x171c4a4498f8cce 0x11562a484549293 0x287a4a7c65d129d) (w 0x195430d4a1f8b82 0x2a4e42388dc8c37 0x2a2c2c1bb0b09 0x1b0400546c98d92))) (q (q (w 0x2e363800a8d83 0x972363c71904b9 0x1c7c12e47198e36 0x1c6e393830284bb) (w 0xc0a38fc7290605 0x1d5420843038e56 0x1ca63ab84108e4f 0x1042395c75b0821)) (q (w 0x1d7c20847558eba 0x1d5e3b384a48823 0x12923adc7690949 0x1d94252475d8ed6) (w 0x1d7e3c1856e894b 0x15ba3b2c7870add 0x1e142b747678f02 0x15be3bf856e8ed3)))) (q (q (q (w 0x1b8239ac79d0e69 0x1e7438646e18f3a 0x1d363ce874c8e1b 0x1c9a363c79d0d8d) (w 0x1e7425247278f3a 0x15be3ce856e894b 0x1dba381c79f0e05 0x1e7c360476b8f3e)) (q (w 0x1c663cf87188d83 0x1d9a394c79f0e51 0x1e6c36d47678f3e 0x1c163cd87048db7) (w 0x1d1a388c79b0e21 0x1e6c3a847478f36 0x1c6e3cd871a8ea3 0x1d7a3abc79b0ead))) (q (q (w 0x1e54383475f8f36 0x1dbe3ca87928e0f 0x972005c7950015 0x1e54395425d8f2a) (w 0x1bc63be86f08e57 0x1d2237ec77d0df9 0x1df43ba47498efa 0x1dee3be877a8eeb)) (q (w 0x1d52364c77d0d91 0x1d0439f47558efa 0x1c2e3a0870a8e7f 0x1c5a379c7410de5) (w 0x1d0436f47178e82 0x1cce3a087328dbf 0x7237fc7410dfd 0x106c00e474190b2))))) (q (q (q (q (w 0xf1e1e3801c8837 0x721e1c3c30039 0x215c00e477d8fd2 0xf161e2801c8eff) (w 0x721e4c3c90039 0x108400e4415882a 0x1e06408801c8843 0x723c1c84f0039)) (q (w 0x216c00e478590be 0x1e4e428801c8f0f 0x723cac83b0039 0x1f2400e479b90aa) (w 0x1e7e429801c8f3b 0x723e4c8270039 0x6c212401d8f56 0x1eae3f584248037))) (q (q (w 0x1092009c0130849 0x20043d54017802e 0x1d064008740884b 0x1df207bc1c701ed) (w 0x1ffc3bf477d8372 0xf260e483c88eff 0x1d923d5c6551369 0x7043b447658382)) (q (w 0x15be0e0856e8ed3 0x1d7a3b3c1c10ecd 0x1f7c3c0475f8382 0x1e0e3f787828f03) (w 0x1e1a3c2c80b0f09 0x1fcc3c94787900a 0x1e563f387948f27 0x1e723cdc7fb0f35)))) (q (q (q (w 0x1fdc3cf479d8f82 0x1f263f187c88f3f 0xd3a00ec7a30039 0x16e430d47a3931e) (w 0x1fa63f38a928c37 0x1fae17e82fb1281 0x2006192831f039e 0x4c00b801b10b9)) (q (w 0x5341e148119136 0x53442e482782a6 0x199c2d2483b82a6 0x20ba428c20b109f) (w 0xf9c361485387ca 0x215626d84df0946 0x215e41a85eb105d 0xf0a42cc1d9065d))) (q (q (w 0x5343e4485b8952 0x82c2d0485f82a6 0xb3c03d822e9283 0x26d61e584cc931f) (w 0x19d42d485e90d45 0xbdc1a04a938c82 0x2a5e01d832a952b 0x24ee24f849d1275)) (q (w 0xc7a54cc485080d 0xb6c13849199232 0x4dc3614a9b85ce 0x2a7e1d283c0953b) (w 0x1042550c53f122d 0x1e0a551c4790906 0x3940bf4aa58232 0x158c47b861481cb)))))))) (q (q (q (q (q (q (q (w 0x59c19e822c91ef 0x16fc2e08610954f 0x226c54d87ba9553 0x2c3734aab900e) (w 0x56c1a04aad8292 0x1d543c585d8955f 0x2ac618083408bb3 0x142c2594ab3826e)) (q (w 0x142c29f855e956b 0x2ae63158340956f 0x6b255dc0b701a9 0x2c36e4abd815e) (w 0x14d409784c8957f 0x29f43504ac18cb6 0x362561c60f14fb 0x144447d4ac5813e))) (q (q (w 0x1a942ae85f10cfe 0xd0a563caa10d4e 0x2840684ac983de 0x183a566c0af1597) (w 0x2a72567c5bf0b82 0x2040b34a9d8276 0x2b4e2f5860e95a3 0x227256ac1ef07dd)) (q (w 0x2b5e2df85c50d1e 0x1a3256cc72d06fd 0xbfc3164adb8b8a 0x2b7e33d869095bb) (w 0x2b8614e829f0d45 0x2b8e14e829f0d4d 0x2b82572c3df0809 0x25a614e829b12d2)))) (q (q (q (w 0xb4e16986c70e49 0xcfa573c7270ec1 0xcb2574c2ff074e 0xee45204aeb860a) (w 0x2bb631485949483 0x2b6a577c29d067d 0x6ec1154adb8b7e 0x2afc0884af1837a)) (q (w 0x2afe02685948223 0x2bce03a810702d1 0x8aa55fc04b157d 0xe544c84af58102) (w 0x1abc4244af78cb6 0x1a8a57dc84d15f3 0x17043504afd8756 0x19fc3524aff8b8a))) (q (q (w 0x158422786a09603 0x11d42024b038a8a 0x44606e8110960b 0x5a2583c03f0785) (w 0x121c2034b098102 0x2c3603689d29617 0x1a32587c0270455 0x8841a14b118bae)) (q (w 0xe544058a149627 0x2c561d286a4942b 0x17e2583c1c3160d 0x15143524b178f22) (w 0x2c6e33f86a29633 0x2c76214842d1165 0x1a4258fc7990bf1 0x8442d04b218cf2))))) (q (q (q (q (w 0x5c3c94b238bfa 0x2c9643b801b0026 0x2baa593c49d0965 0x2ca63308393025e) (w 0x1a82595c7970bf1 0x27c06a4b2d8bd2 0x151429f8754965f 0x151429f87589663)) (q (w 0x2ad624e8ab49667 0x2cd617482dd04e1 0x2cde0e381c30655 0x213259cc74f07dd) (w 0xce43164b3b8a26 0x2cfe1c98328967b 0x85a5a0c393166d 0x2d0e2d2859f0572))) (q (q (w 0x67a54bca970659 0x2d406a4b458146 0x290a5a4c2df168f 0x4bc4704a438772) (w 0x2d2e05780d091c3 0x2c2a5a6c4610c05 0x7ec1a14b0b80fa 0x1c8438e86c9153a)) (q (w 0x113c2258590969f 0x2d4e17b862c96a3 0x175a5aac0f50955 0x271a5abc6c70f12) (w 0x4d41a74b598362 0x2d7632984ca96b7 0x2932531c66714c5 0x1542d44a4d80aa)))) (q (q (q (w 0x2a1e54386a696bf 0x6925b0c5730989 0x47c0cf4b63816a 0x28725b3c0a516cb) (w 0x53c0bb4b698cbe 0x16425b6c08516d7 0x5e22f6c5ed07c6 0x8625b7c17500a6)) (q (w 0x229a5b8c2b70cce 0xd3c0f38b739442 0x2dd645f83a5026a 0xca25bbc3e5115a) (w 0x77c2be4b7983be 0x15e42664b7b8bbe 0x2df6322864b0d32 0x2140554b7f865a))) (q (q (w 0x167c07985a09703 0x2e162b8857c9707 0x229a5c3c3e512a9 0x22c0b84b898936) (w 0x15c43624b8b823e 0xaf453446c58b5a 0x5540ab878094d3 0x2e3e0f18780971b)) (q (w 0x1e025c8c13101f1 0x8545084b938232 0x16b42b88b82972b 0x4fc26d4b978cc6) (w 0x2e6e08484b49733 0x1b325cec5f10d41 0x104442a8139027a 0x115422d4b9f8eb2)))))) (q (q (q (q (q (w 0x116e2f883e108ab 0x3e25d0c3cb0989 0x2a6c1e04ba38256 0x2e9e03e8a3c974b) (w 0x269a5d4c07d1419 0x4ac5c9439d873a 0x143429e855e9727 0x2eb628a89709757)) (q (w 0x2ebe27984fb0969 0x2ec60de81bf067d 0x24b25d9c6770c59 0xbe43164bb5811e) (w 0x1a9c2f48b96976f 0x2eee32e84c89773 0x16825dec1db0651 0xa3c0f24bbf8462))) (q (q (w 0x2f0e09a81749783 0x22aa5e2c65f152d 0x1c140e848ab8cb2 0x67c0168172978f) (w 0x139c0ba4bc9823e 0x2f3604881709797 0x9125e7c52b098d 0x180a5e8c06705e2)) (q (w 0x16942cf821308d6 0x25641ee858097a7 0x2f560ed832e92b3 0xcb25ebc14f0359) (w 0x2241244bd98caa 0x122e0d8848a97b7 0x5c25eec8dd0781 0x17ac5474bdf829e)))) (q (q (q (w 0x2f8e1c98bbc97c3 0xe4c0cd4be581fa 0x2fa609a81a897cf 0x179a5f5c4a90991) (w 0x15c42c04bed852a 0x2fc629684c897df 0x15aa5f9c1d3045d 0xa4c2f34bf58a5e)) (q (w 0x141e292850697ef 0x3625fcc5b30ce5 0x1cba5fdc4950146 0x4845de4bfd8db6) (w 0x66a600c39317ff 0x79c1164c038242 0x301e32e84c4980b 0x191c2c08bc10af5))) (q (q (w 0x185c2bd46358c6a 0x302632583529783 0xcba605c20b06a9 0x281a606c1290cc2) (w 0x48c0ba4c0f8cca 0x304e17b831e9823 0x3056182865f065d 0x197c0ed8115065d)) (q (w 0x30663888200982f 0x30520c6c18d06ed 0x130c2c04c1b83b6 0x307e4668342983b) (w 0x5c009801b0f05 0x47c3c14c2190d2 0x28c0cc4c238226 0x180a613c52f184b))))) (q (q (q (q (w 0xc1c19542b38566 0xb544774c2983b6 0x30ae333835091df 0x1042616c49b09b9) (w 0x2572617c43309e6 0xea447d495d8cce 0x4fc4574c31874e 0x30d601f81e49867)) (q (w 0x7f25eac0fd17a9 0x7f62c88595054a 0xffa61bc57110a1 0x174423f868d085e) (w 0x10140af85609873 0x40c08586cc9877 0x26ce28989b2987b 0x4c00b801b0f39))) (q (q (w 0x23341a04c3f8faa 0xda41384c41827e 0x9c3668c2e9887 0xc74348831f0d1e) (w 0x311e0a8834e988b 0xbc1204c498976 0x1fac18f4c4b8076 0x31360a781728fd7)) (q (w 0xe9c2278723163d 0x313e35286a10752 0x5d2628c37d0d21 0x16bc61b4c5389d2) (w 0x10cc13e8b56986f 0x7425abc6910d1e 0x1b2438281431592 0x137262ac7210e3a)))) (q (q (q (w 0x315e0a18343009e 0x1f7262cc3e50b29 0x126c3164c5b844e 0x13943f887ed18bb) (w 0x317e33b81c1037e 0x1f92630c543115d 0x6fc0de81510686 0x202462f8175026a)) (q (w 0x1df262fc0fd0d56 0xc140a9814d14ea 0x3196095877c98c7 0x2bc2633c1570ef9) (w 0xf2c2bf4c698102 0x1ff40dc89b098d7 0x7040de8c5898db 0x1fe42f5859298b3))) (q (q (w 0x126c3f848039006 0x6fc0e086770c5a 0x1334284892298df 0x3034196857706f2) (w 0x197c63787ed0252 0x19dc3168499060a 0x200a637c1bf0382 0x31a43ee85af0b6e)) (q (w 0x31bc3df81c1037a 0x198409888589007 0x31c663487be98df 0x2024639c1db15ed) (w 0xc1450e4c759006 0x200c404865b18ef 0x31a43ee48038f7e 0x2f12401c80318ea))))))) (q (q (q (q (q (q (w 0x92c1db8271050a 0x4643be81d9005e 0xd5415a83330412 0x200c18287fd0372) (w 0x7640178246856b 0x200c1a58c67178b 0x17c632434b81da 0xad4076834b06a2)) (q (w 0x14c46f42b5860a 0x3b41a68bc50efa 0xcaa1a5c2b51006 0xc1415a862f18da) (w 0xd3c1578242856b 0xd2c40182b50406 0x288a15acc1b03b6 0x1424497434b8422))) (q (q (w 0x200e0908170869b 0x6ec0de822b00ce 0x237e63182b50fba 0x31c2473c8e709b5) (w 0xad615a87dd11be 0x237e0df81bd0685 0x4c00b801b0ef9 0x6fc0de89e2925f)) (q (w 0x2f161d28bb09447 0x1a62631c43107fd 0xb0c1e04c659272 0x31b621f83dc98cf) (w 0x31760e081bf18b9 0x31c633b8543141d 0xad43f28a230fe1 0x19dc2a186a098eb)))) (q (q (q (w 0x31ee28988d098f3 0x2bc263ec5d70d1d 0x6fc0de834306de 0xdbe09082b50fca) (w 0x2522578c12917c5 0x31fe2be8581087e 0x320632f83871851 0x2f14641c3930781)) (q (w 0x320447782b50fca 0x1f720dcc7fd0372 0x1efa0dcc1b906de 0x25ba0dcc1b918ea) (w 0xdbe2d082b588ce 0x2f160a9808902e1 0xd54047830d0ef9 0x199c1058bc502e2))) (q (q (w 0x2f141fa81510efb 0x31d661b87f887eb 0x6f427289f502e9 0xbbc62d4c85837e) (w 0xe941e086bb0586 0x5c427180671762 0x321446f813502ea 0x237e34381bb037a)) (q (w 0x1df4033822b0fb9 0x5440dd81bd02e2 0x237c3f28c590ff2 0x6ec091831d06f2) (w 0x6fc0dc87e10fda 0x14cc293892e8efb 0x197426647fd8ffa 0x9241de834e91bf))))) (q (q (q (q (w 0x100c4b7806700c2 0x16841ef83cb08ce 0x19742b88c37099a 0xdbc428492f8416) (w 0x30dc23385a098b7 0x16bc49787fd0ae2 0x31643ee87f90416 0x704316849918d2)) (q (w 0x6fc3f6832101fa 0x1f843be87bf0376 0x31643fc47ed8372 0x1f923f6c7ed0cce) (w 0x1df43df87ed13c6 0x1df633b81bf037a 0x31723f6c20d12dd 0xd423bec77d0cee))) (q (q (w 0x199433947f98616 0x6e44e887e08ffb 0x15c42d7836e925f 0x278e1058667186e) (w 0x20263be86b11011 0xfd662c83f518e9 0x1f941a1813518a5 0x12b40df81bd07ea)) (q (w 0x19c633822687eb 0xd0c1d2813502e2 0x6ec0df81bd1762 0x19c115422786f2) (w 0x1f940d781bb037a 0xfd43ee831d044e 0x6e43f081bb037e 0x89e2748172837b)))) (q (q (q (w 0x202449781bd0f7d 0x6ec0df8320837b 0x3f41fac1b90fc2 0x317c3df41bd837a) (w 0x6ec0df89d10642 0x6f60de81b90fc2 0x13323dfc3e512ed 0x3f44b947dd8c86)) (q (w 0xe0c5fe810e8fcb 0x9641278009000a 0xc74190877d037a 0x6e43f081bb037e) (w 0x2633e862c800b 0x7060e081bf0942 0x22d2497c42b0a3d 0x1cb426d87350756))) (q (q (w 0xc742af838302b6 0x1fd42a183f51446 0x93c0dd81bf1012 0x1f843be825904aa) (w 0x24724e8c0050372 0x24bc2b0815b0756 0x1cb439887350eea 0x96412a824f0706)) (q (w 0x6f62a181bd0efa 0x2c0c2258623126d 0x288c0de831c849f 0x6ec0df83f50382) (w 0x274400281b90fc2 0x6e6333834a800b 0x1600288090fe9 0x239a0ddc30b148d)))))) (q (q (q (q (q (w 0x4d432484df1462 0x150c333834f06a2 0x1600287f0837b 0x19320dfc08f02f1) (w 0x252c07b81870d0a 0x7062228bec81ef 0x290a12ac6631705 0x197c1ce42598cce)) (q (w 0xe761c98c028697 0x30a21fac5bf185d 0x16fc2ec477d8cbe 0x1f8633088e08bb3) (w 0x116a3f8c6391525 0x3404c445b8a92 0x18ec2d34097812e 0xc2460b40998b46))) (q (q (w 0x169e28b8b1c8b47 0x116a3fac543114d 0x1444208445b88ee 0x1d9431648098a16) (w 0x50419c86cd11c3 0x136c45683e707ca 0xf4448ec00509b2 0x252e24d84b30936)) (q (w 0x27460f9806d0455 0x1012511c1f10685 0x4fc4ca4a3188e6 0x128c09c84dc9487) (w 0x2d3a549c3e5148f 0xd0c1a081f706b6 0xd7419f4b1d800a 0x26ac2c94b8386b6)))) (q (q (q (w 0x16424d5c29f053a 0x12644da4bb187ca 0x5924dac4d907fe 0x189c25a4bed827e) (w 0x300e09c84da97fb 0x305e0a083010685 0x30a628b898b0965 0x1435e86d90219)) (q (w 0x316613a81d2985f 0x317616582c90919 0x1e7a62fc4e302f1 0x72634c14f0296) (w 0x1edc00b80130036 0x3216289855c98eb 0x4fc0a08143185d 0x12e41e8893a990f))) (q (q (w 0x1434585d1096a 0x322e29886989913 0x323627a84fb0ab9 0x323e14d82a50c25) (w 0x17625cec6231739 0x3246307861304f2 0x310a3adc4fb0eb5 0x6640cd82bb0522)) (q (w 0x51a148c1a9034e 0xaee1a0833f0096 0x310e33e85470d41 0x23ea649c8c90d45) (w 0x325600285470a92 0x4a45cc2fb1171 0x133264bc493091e 0x157a64cc6330c8e))))) (q (q (q (q (w 0x287a64dc5610856 0x145634a1f800a 0x20060028800958f 0x2a35ec0050d79) (w 0x14360400b800a 0x24ee002893a8d83 0x1b0a366c0050d99 0x1436446c3800a)) (q (w 0x1c8600287208d93 0x1c72391c0050e45 0x14363471d800a 0x1c6600287188d8f) (w 0x215212ec00504b9 0x145564855800a 0x23ee00288fa955b 0x442169c00505a5))) (q (q (w 0x1454e4111800a 0x2d3e0028b4e953b 0x313a5cfc005173d 0x146184c4f800a) (w 0x1fae00287ea9863 0x2d5a622c0051889 0x1461e4b57800a 0x160028c54987b)) (q (w 0x1ff262ac47511f5 0x13943e647fd8b72 0x44c42e4c9d90f6 0x17c42fa888e993f) (w 0x1f5c272886a9943 0x44c08f885c9947 0x1b2438a81fe994b 0x32a63958772994f)))) (q (q (q (w 0x1b24390492f925e 0x19a464e88609957 0x32b64618354993b 0x15c410585af0b41) (w 0xd541018270995f 0x32c631c86450d02 0x32ce0e886c90e11 0x1a9a65ac4850c25)) (q (w 0x2240bb4cb78a86 0x4c00b879e9973 0x104265dc8830036 0x18a42c94cbd8d9a) (w 0x33060f88cbf8686 0x330e0fb83a91279 0x331612480310485 0x331e14a8293033d))) (q (q (w 0x14624ccc1c51331 0x13e4664c7270eda 0xc7c0138cb289f3 0xa9449e4ccb863a) (w 0x143c61888fb151e 0x33361be837b0a2e 0x17c4350844d0c1d 0x7e42fb8596999f)) (q (w 0x1d6461e875f07ce 0x13620fcc8fb0822 0x1d92668c54907c2 0x334e1f283e7187a) (w 0x30ba476c6c111d9 0x14f43ac4cd581ba 0xa7c2fc4cd78a82 0xd4c101896099b3))))))))) (q (q (q (q (q (q (q (q (w 0x32f24b0c665069e 0xf40bc4cdb879a 0x302a66ec3dd0066 0x19241bb4c0b8cce) (w 0x79c51743778c82 0x338609f834099bf 0x82c2d44ce385f2 0x339e030896e99cb)) (q (w 0x22b2674c667195d 0x33b61d28ceb8a86 0x12143db82f3112d 0x15c4b74cef890e) (w 0x2506333894099e3 0x2efa670cce1108d 0x2efe2e585c9047a 0x17242d080630b3d))) (q (q (w 0x1d7c3ac4cf38b96 0x33de4b785a899eb 0xcfa67cc63f1439 0x7c419f4cfb8b16) (w 0x19dc2a1894a99fb 0x33f617c8cfc99ff 0x34060bb80ed02f1 0x340e0a681530e81)) (q (w 0x101c50cc1cb1431 0x34162e585c7045e 0xf2c20183e51649 0x106411781cb0b06) (w 0x172c2e38423083e 0x31d440e82c300fe 0x1064211841f05e6 0x342608481649a0f)))) (q (q (q (w 0x79c0f88351108d 0x18dc03f822d1a17 0xbcc63a8d070c5e 0x108c20f84190586) (w 0x165a683c81d077a 0x225c2f5861307f6 0x18bc31b8d0b045a 0x341c40e83bd0586)) (q (w 0x161c33485ba9a17 0x340c188864c9a1b 0x33740948127097e 0x1f540bc8d0102ee) (w 0x226c2ce86710cd6 0x19c2be85831a1a 0x1734114822d0396 0x172c2e3841904de))) (q (q (w 0x49c681426f903a 0x19c43ea817919ba 0x207420c85bb0102 0x20461f431180ce) (w 0xc442be803f1a06 0x171c211841f0832 0x211c1a785870b96 0xfe0f3881d03e2)) (q (w 0x1f540bc803b1a05 0x160c2dd80810ce2 0x171c033803f0af6 0x211c1a785870b96) (w 0xfe0f3881d03e2 0x17ac51685431649 0x1aac35b889f1976 0x108c20f84190b76))))) (q (q (q (q (w 0x72c2be88970b0e 0x342c137803f045e 0xef42e585c70586 0x15f201fc81d1a0e) (w 0x19742e585c70b76 0xc462e988fa84df 0x8b244dc1f112f5 0x1a7c1a24cdd83e2)) (q (w 0x341e0938c5e9a03 0x26a2685c62f0af9 0xb0c5354d0d86f6 0x108c20f82ed18ea) (w 0xfc17788970832 0xfc2d6888c807f 0x34461ef80989a1f 0x150c689c13f183d))) (q (q (w 0x172404c81e710ee 0x1f417687b69a2b 0x345e4d28405103a 0x8b2635c1cb18d5) (w 0xe9c0024d1980f6 0x20452d4d1b81fe 0x34762d5888c94b7 0x2046824d1f807e)) (q (w 0xd641ef89ca9a0b 0x348633385a91397 0xbb463a84891a2d 0x348e211841f0832) (w 0x2041178a190805 0x286640e85cb0b8e 0x30ac1ef86371a46 0x172c2e482c30b52)))) (q (q (q (w 0x30fc1de861d112e 0x199c20c841f0846 0x207230ec03f111a 0x18740f382370b3a) (w 0x107c2118c3f0586 0xf41ee461d8832 0x197c19485831a47 0x34962e585c70832)) (q (w 0x20cc0848bed1649 0x211c1df88691a4a 0x20411781cb0c3a 0x106420f8423187e) (w 0x346a692c81d0586 0x2fb417c81cd039e 0xcac43b883319c6 0x28641ef85a90c7e))) (q (q (w 0x8bc0e58d250cba 0x167404081e703d2 0x16f42e482c3103a 0xfc44683bf0b96) (w 0x108c61f861d108e 0x22342d78419083e 0x25f4419461d807e 0x18fc423832b10ee)) (q (w 0x21440f382310c5e 0x345c1ef80990b3e 0xbbc63a88970912 0xefc2e585c905da) (w 0x30fc01f888d0c3a 0x25f620c841f0846 0x79c0e58d0b0b41 0x20468bc22d045e)))))) (q (q (q (q (q (w 0x1724161897d103a 0x108c61f85cb0b8e 0xfc4468419083e 0x18ac4e2461d8c3a) (w 0x18bc5df497d8686 0x172c2e3857f0af6 0xb0c03f8d16977f 0x20741798c750b8e)) (q (w 0x172c01f888d05de 0x172420c841f0846 0x15f461a857a987f 0x172c2e38265186b) (w 0x342a68bc5a10c5e 0xf7c04c859f0462 0x2efc1e5848907fe 0x22342e585c70b92))) (q (q (w 0x107c1768c75007e 0x30fc44b84190846 0x4d46168876977f 0x21a41ef821706a6) (w 0x18dc32e859f19e6 0x8a40e5857d0c5e 0x20742e3826b03ce 0x2efc68b85c90b96)) (q (w 0xef42e585c90586 0x2efe189803f111a 0x1b2461fc4a30c59 0xdec39187210eca) (w 0x88403c831d06fa 0x33ce3af862c98eb 0x2c92685c5ab112d 0x1141d38585182e)))) (q (q (q (w 0xd0c19f81cd039e 0x107c20c8229045a 0x345e17c85bd0846 0x1aec2a18cef18c9) (w 0x107c20c85cd1976 0x31961df85c70846 0x1ac444f867718e9 0x25bc2d4862f18ca)) (q (w 0x172c2de841f0b92 0x7bc0f482f9111a 0x3f40b88877029e 0xfc68b822111e6) (w 0x207468f80670586 0x21da63ac61d177e 0x21a432e8c5f18ca 0x319630e80fd0206))) (q (q (w 0x136c677c69d0c59 0x1c743af88770946 0x16f409a8341074e 0x14ec0bd81a89a37) (w 0x50425184db01d6 0x107c20c8c65164a 0x73468d83bd0846 0x347c68b81e9045e)) (q (w 0xfc17c82c3177e 0x1d641e6840282f7 0x134c27d875b07de 0xd0435285f10c5a) (w 0x1d4c1d38b1b0cfe 0x1b3400585850ed2 0x1d023a9c6c30d92 0x36c0bd80850116))))) (q (q (q (q (w 0x8bc0e681cf0ea6 0xb0c68b81ef18ea 0x225c17c803f0b7a 0x2efc40e8d1f05ea) (w 0x343c30e826b04ca 0x311c423417b977e 0x5ee30e83bd02f6 0x5443a9c11f02e1)) (q (w 0x1d04681890698cb 0x19c632861c920f 0xb0c0f3881d045a 0x5ec2cc8215120e) (w 0x18745df803f111a 0x345c4234c75877a 0x20740bd81e718ea 0x50426d417b8586))) (q (q (w 0x2efc2d7817a98eb 0x25ba0bdc03f111a 0x29d46814bbf82a6 0xc14333833314eb) (w 0xef430e817b1066 0x6b2681c03f111a 0x25ba687c06100ba 0x14ec6874d17883e)) (q (w 0x21dc1ef83bd11ca 0x4a40b84d0f9a2e 0x15c30e817b1066 0x343c4348d1700c2) (w 0x33e63178cf89a1f 0x18740bd81211065 0x85c02f805502e2 0x33e42d4859f046e)))) (q (q (q (w 0x17240bd8d031066 0x223430e85cb04d6 0x28a201fcd0f007e 0x171c1d1405f80be) (w 0x17244a0417b8b96 0x270c19f42378b96 0x4fc55c89c48747 0x17243338ce48c3b)) (q (w 0x197c0bd49418b96 0x28a625084d882f7 0x66a672c8b5114d 0xd42681c19d006a) (w 0x19742be4d0f8c6e 0x346e0e7822e9a2f 0x347e1d2813506b1 0x29125b9c3e516e5))) (q (q (w 0x2dca522c3ed0286 0x143c3464d2583e2 0x2bb419f4d278cf2 0x18fc1954aed83e2) (w 0x2041174d298c5e 0x34b608188ec9a57 0x8625adc3a516b5 0x18b211ac055046a)) (q (w 0x19dc3474d2f89a2 0x34ce63888769a63 0x12141f28c3b09bd 0x1aac638889e9a6b) (w 0x172c2e48255111a 0x1adc44186b5112e 0x150c4b54d3790ee 0x34ee1f289a49a73))))))) (q (q (q (q (q (q (w 0x1eda69ec6c90e29 0x7c454147b7859e 0x35060f88a669a7f 0x350e45386271761) (w 0x223435b8d331105 0x227c2da85ad112e 0x23ea2dacd370d56 0x150c2ae4d3386b6)) (q (w 0x24626a2c4851a6f 0x72c11749198212 0x41407f8b4e9a8f 0x352e0e585829a93) (w 0x21a26a6c379063d 0x15fc32e81cb133e 0x353e2e585c70af6 0x23cc18f827b0e39))) (q (q (w 0x16f403b815d153a 0x25fc43b4d5185f2 0x157268acd1507be 0x34346a84d538a1a) (w 0xdf458e4d0d82ba 0x72c479831d01fe 0x34341a181e7048a 0xf2c203806700ee)) (q (w 0x20cc17c8cc31a9e 0x187c23985bd02f6 0x22342e385c9007e 0x31ac115417b9a2a) (w 0x20740f88081080e 0x11cc68a888d02f6 0x171c2e4803f0c3e 0x167c0408ae482f7)))) (q (q (q (w 0x172411b8667103a 0x150c5bb42378b96 0x223458ec87715cb 0x11cc0bd8847046e) (w 0xfc2e385c90c3e 0x1abc44f86b91106 0x3fc65e417b912e 0x187e49d84b4846f)) (q (w 0x220c3578b1d113d 0x16125bbc8970d72 0x7340e7813b026e 0x7c41d3822b0686) (w 0x2ddc42382f919fa 0x16dc40e80810b7a 0xc725bbc833112e 0x1d441f74c6b85f6))) (q (q (w 0x5ec5bb8d1c9a1b 0x2ba41694b77912e 0x160c1e58b0b15d3 0x26ac11581cb04ea) (w 0x2c7442381f119ba 0x172c2e385bd0cbe 0x2ddc68e881d0102 0x1abc44f817b0b6e)) (q (w 0x5ee44b86b91106 0x2c762a285f50d41 0xf4a0bdc17b0fa9 0x34563668b778e96) (w 0x136268ec5471979 0x1e226a7c4a10a8e 0x2b9c2464d518d8e 0xc340aa8a0095cf))))) (q (q (q (q (w 0x10bc2b14a018952 0x58a6aac47d080e 0x2e7426c4d57953a 0xe846454d598896) (w 0x322e2e385cd0cb6 0x20cc6adc3930d7d 0x23ec61888b9108e 0x357601f85bd0a1e)) (q (w 0x1a426afc65d1a09 0x17cc33b87d51aba 0x5f26b0c17b0be2 0x127425a85010202) (w 0x1a2c39088fb0de2 0x357c4348d6106b6 0x16f430a85d30ba2 0x1a842f885f3115a))) (q (q (w 0x358e0bd87d50cee 0x143c47d827b1a55 0x6da6b2c42b0b7a 0x35a63908d678dfa) (w 0x2044c9822f04f6 0x358c303868f06b6 0x16f445686a10be6 0x220c358889f0cee)) (q (w 0x358e3ea881d02f6 0x2ebc47d837b1171 0x341432f88330212 0x17442f985f110d2) (w 0x18543098d5f0ba6 0x35ae0bd87d50b7a 0x35740db82a11a31 0x174c30386ff151e)))) (q (q (q (w 0x19dc491868f07ea 0x1ac444f85a7089a 0x34660bd87d51106 0xa40b0810917e5) (w 0x1b1c5938baf0e02 0x187a5f9c5bd11f6 0x8b403a806d02c2 0x174c3458bf30542)) (q (w 0x16f434f835b0c22 0x152a30fc17b0faa 0x1da43bc862d0936 0x1d54394835d17e7) (w 0x181c34684f31aca 0x346430f8a8f0be6 0x113433b85bd0b4e 0x220c358889f1ad6))) (q (q (w 0x18b22d3c7d502f6 0x104436687690602 0x151c26880270eaa 0x199c423887717da) (w 0x28641ef804f0b52 0x20423f81e7045e 0x169c434865d0b3a 0x22346b18d6b089a)) (q (w 0x19dc2e585bd0b92 0x5ec44186b1113e 0x34622d3c7d5103a 0x220c358889f0c3e) (w 0x72c695461f889a 0x187c434826f1433 0x283c3098be10ba2 0x169c2c385eb14e2)))))) (q (q (q (q (q (w 0x1ac444f86770c0a 0x20740bd85b51106 0x145c69945a78faa 0x1824346868f0a1e) (w 0x16f445686a10be2 0x1bfc0db461f8cee 0x248c34783f51a33 0x35a2699c61f0cee)) (q (w 0x10426b1c5bd06b6 0x1a342798d199a32 0x34cc6b18a8f0c12 0x187c16786770b7a) (w 0x1ac444f82c70596 0x26926b5c17b1106 0x145c3464d6d88a2 0x35b46b58d6f8ba2))) (q (q (w 0x1ac444f86770c3e 0xb2c16387d51106 0x14b42664d6b82f6 0x211c43b8bed01fa) (w 0x79c2d4863d0cce 0xf2c2c181cb0456 0x2044d2840707be 0x22346b588690cba)) (q (w 0x220c2e585c70b92 0x358c6994d6b8faa 0xb3c44186b1113e 0x34ce0bd82cb058e) (w 0x2f84699854910ed 0x1ac444f8677141e 0x3322699c17b1106 0x16f44918d7189e6)))) (q (q (q (w 0x2bd60f88af49ae7 0xd6c38c87370756 0x20740e585bd1ae6 0x34cc434826f1ada) (w 0x283c5f0860f0ba2 0x18146b585870bd6 0x220c358889f0cee 0xb2c16387d50b6a)) (q (w 0x9be0bd881d0b4e 0x18345478d630d1d 0xb1c165826f0c16 0x227c33b85a7059e) (w 0x20740bd88830d62 0x1a846b088ac84df 0x169e358889f0cee 0x127437880df0a01))) (q (q (w 0x1a2c1ad88fb0e42 0x22b42de85d30b4e 0x19dc35085f10be6 0x37e0bd86b1113e) (w 0x1a3c30a835b1ac9 0x169e0bd87d50d1a 0x17c42d385d101bd 0x19dc45686a10be6)) (q (w 0x37e0bd86b1113e 0x1afc31682ff108d 0x152c419849b0726 0x23ec3b487791172) (w 0x248c27987550e52 0x227c33b803f0b7a 0xdfa2d3c8830d62 0x1b1c5d7872d0212))))) (q (q (q (q (w 0x211a699c5bd11f6 0x1afc3b486c9161a 0x13ec5d7862d0202 0x2fca6b0caf3007e) (w 0xd746b087550e52 0xde433b85bd1a66 0x17ac2f985a717e7 0x227c30a86130ba6)) (q (w 0x37c3ea817b0d62 0xa842ce45a79106 0x174c4918d5d1ac3 0x1ac444f8607151e) (w 0x358e3ea817b1106 0x34cc1d486bf108d 0x2a3c6b1837906b6 0x227c01f85d30c0e))) (q (q (w 0x1f540bd88830d62 0x152c35f8ce09ac7 0x1ca46b2877906ba 0x13cc1bc85f30d3e) (w 0x358c346868f0c22 0x19dc01f85bd0b4e 0x1f540bd86b1113e 0x184a2d3c88301be)) (q (w 0x169a670c44d0be2 0x19dc06f8ce11ade 0x5ec44186b1113e 0x1f543038d5e81bf) (w 0xc6c08845a782f6 0x5a4117804b004e 0x1a3c2ce808102ce 0x227c33b86a10b4e)))) (q (q (q (w 0x21a43ea881d0d62 0x357e2de8d708223 0x1cdc1d58081154d 0xd6c6b085bd0e32) (w 0x169c5478d5f1246 0x1ac444f85d30ba2 0x37c0888ce110d2 0x20743ea888304de)) (q (w 0x10ac66445a782f6 0x169c346861509e6 0x16f406f811119c2 0x220c358889f0cee) (w 0x37e137881d02f6 0x34ca088cd5d1245 0x35b4088c11106b6 0x182430685d1151e))) (q (q (w 0x227c16582c70c3e 0x169e0bd87d50d62 0x145c0888be117e5 0x169c667868d0d1e) (w 0x1ac444f86770c3e 0x5ec16582c70faa 0x13444d241119106 0x152c69d87690c5a)) (q (w 0x1ca447d877906c6 0x16f449184f30eaa 0x174430682cb058e 0x37c30486a1151e) (w 0x220c358889f0cee 0x27240bd881d0faa 0x182454783a5007e 0x220c358889f01be)))))))) (q (q (q (q (q (q (q (w 0x18343508d6d02f6 0x1ac444f86770c12 0x37c3ea817b1106 0x20420345a7903a) (w 0x1de654f88ac8c3f 0x19dc3478379007e 0x3322553c6b1113e 0x10ac30f4bf38b7a)) (q (w 0x13cc5f98d33885e 0x169c667868d154e 0x19dc13780df0222 0x1f5440e86b1113e) (w 0x5ea06fc88302f6 0x1564682411192ca 0x195c34c85090222 0x1f542e385cd0736))) (q (q (w 0x9be150822c8223 0x169e284839b0d31 0x12142e6839b11ed 0x227c0bd81110cae) (w 0x16f454f8ac68223 0x37c1cd817b007e 0x1c740f786c291ef 0x211c1d38343154f)) (q (w 0x188c41986a31222 0x40408481070c56 0x12e425980fd02b6 0x158a563c5bd0aae) (w 0x32442188ac70866 0x183447b853f0a8a 0x44416382cb0c12 0x5ec40e87d501be)))) (q (q (q (w 0xe6c4554111913e 0x227c2e385cd0c1b 0x1852088c11110d2 0x23ea47bc17b090a) (w 0x182c350867d0cfe 0x11e62de848308f2 0x14241cd86570d31 0x171c2e684790aba)) (q (w 0x23dc16582c7113e 0x150c43b447982f6 0x207406f811108f2 0x11e634386ba8223) (w 0x23de30284838aa6 0x37c08885b502f6 0x4460f88c1e81bf 0x2b1e33c84f30d19))) (q (q (w 0x2fce09c813d0d99 0x341633d837b0d1d 0x1ac44414d3b91f6 0x17cc38e4d5d913e) (w 0x358613b88fa9abf 0x82c4a08ce7069d 0x294c4464ce7883e 0x5ec6ae80df19ce)) (q (w 0x22342d780989ac7 0x37c0bd85c9141e 0x136c1ef862303ce 0x359609f8c1f09be) (w 0x1f541d28d63108e 0x358c4568d5c9ac7 0x197c2c14d6390ee 0x121461d4d6b83b6))))) (q (q (q (q (w 0x37c4a083df09be 0x25060bd8d630faa 0x164c09a81e71515 0x283c2f5862111ce) (w 0x184c13c860e9adb 0x250469a888c9adf 0x5ec6b187d510ee 0x211c6b287d49283)) (q (w 0xde44c149419282 0x25064a088769307 0x1dce39587730a39 0xf9c3614d638a92) (w 0x35c621787729acb 0x357443b85431281 0x124023897c9abb 0x13bc485497d827e))) (q (q (w 0x35d607e8c1a9ae7 0x35aa6bbc03f1ab5 0x171c2798b270796 0x2c9e4a080df0b96) (w 0x6026b5cbe501bd 0xc04075836586ca 0x104437986cd1566 0x2fb428b897d004a)) (q (w 0x11446b5890f11a2 0x35dc423813f138a 0x2c9c24d89410b7a 0x20cc3ea88771aba) (w 0x25f660d80de921f 0xf02593c7190e1d 0x16f41d28c311306 0x357433b817b007e)))) (q (q (q (w 0x17cc02781fe9307 0x18745f08a8f068a 0x16f420887171306 0x5ec6ae80df043a) (w 0x25042a385490faa 0xcb41d28a949307 0x4bc4be4a958782 0x35ae2a3894092fb)) (q (w 0x1a3c1bc812f1529 0xfc33b89830ba2 0x4fc330817b1aba 0x21a44be88470faa) (w 0x243e43b8833121e 0x7424bec5d11991 0xc94347802b0ba6 0x1c2c1d983c106f2))) (q (q (w 0x16f433b85490822 0x35744a0821d007e 0x42448c80df02f6 0x1a3c49185d11992) (w 0x15241d983c106f2 0xfc2de8d6b0cee 0x35743ea88771282 0x183a06fc90f02f6)) (q (w 0x260e2e8868d0856 0x1a7c4c1836d1861 0x16f433b85490a8e 0x338c0bd8d5d1282) (w 0x21dc06f88470faa 0x11441ff40df921e 0x2c9c0ff47d5889a 0x25061bc8c12921f)))))) (q (q (q (q (q (w 0x37a54ac6050d75 0x16d40bd8d5d11ee 0x5ee541888c81bf 0x5ea47bcc8b113d) (w 0xccc1a7866703ce 0x189c34f84d8964f 0x322e24d8c289827 0x29d459386b9112d)) (q (w 0x21dc18280df0766 0x2c9e1d28c8294eb 0x33e42d44c83807e 0x9ac2e4821712de) (w 0x357606f85cb083e 0x33e40b8805716bd 0x37c2e585c90242 0x35ae09080de96bf))) (q (q (w 0x25bc2d482390b3d 0x17245af8cf91aba 0x35ac0b885cb083e 0xf443664b5f81be) (w 0x100c0a1814119f3 0x2d7c44683e514ca 0x21a424d8c8b0822 0x5d40b884e300ce)) (q (w 0x35ac42380df0b7a 0x1d0417b80f896bf 0x4d40a5814f0682 0x115c2a38d6b16be) (w 0x19dc64188ad0d46 0x23dc53a884701be 0x44c06f48f790ee 0x12246474a758e82)))) (q (q (q (w 0x320e01984c696bf 0x160c2dd859912a5 0x9941ee81e50afe 0x16d42e585c70832) (w 0x1edc1164419869e 0x106463280670116 0x23dc35c8897103a 0x138c0a8834f03ce)) (q (w 0x339c0bd441981be 0x5441a781e70832 0x37c1d986b9112e 0x5d402f8a7482f7) (w 0x106606f834f146a 0x10622ccc12d13ed 0x37c1d9817b02a2 0x315c65e417b90ee))) (q (q (w 0x126c287810319a2 0x37c2de84e310d2 0xe9c67e441985f2 0x315c36485850ed2) (w 0x16f424d81030c5a 0x1d7a3dbc02705f2 0x13cc618875919fa 0x1264316891d19a2)) (q (w 0x1edc434865d0992 0x142417c86770b7a 0x1d023dbc02701fa 0x2dbc0bc814b011e) (w 0x10643db881d02ea 0x3f413e8433004e 0x1a444d4868f063a 0x227c17c867701be))))) (q (q (q (q (w 0x211c47b88330d62 0x151c0fc441982f6 0x334466688d11296 0x21a424d8c8b0c5a) (w 0x19dc06f85bd09c6 0x20cc1bd837d05f2 0x21462647b791ee 0xe445b8741123b)) (q (w 0x131c0cd819f0306 0x37c132852d0246 0x1a8c1528c9484cb 0xf041d288ad127a) (w 0x1edc13288691916 0x10641bc837d06f6 0x227c33b803f0b7a 0x211c47b88330d62))) (q (q (w 0x5ee441887702f6 0x67a132c1e70689 0x9d418e44198072 0x154c2da86ba8e83) (w 0x14246a247b782f6 0x196c1ca86991107 0x171c2e686050f6e 0x2c9c45647b782f6)) (q (w 0x1abc44f48f7807e 0x1edc44b88f712a7 0x164a3dbc17b0a86 0x17ac50788f78c42) (w 0x79c5b9888c93ef 0x29d606f8c4719ce 0x8643338b8b120d 0x6b41a78c4900b6)))) (q (q (q (w 0x107c13583b302a2 0x1cb41c1426b81be 0xcf445749078d8e 0x22ac43482cb0452) (w 0xde42e385cd039a 0x16f435d8687120e 0x16d40bd85430aa6 0xea41d387b71066)) (q (w 0x50442a48698c0a 0x9c0e680050e3a 0x150c2de89a9063a 0xea41d382f902f6) (w 0x6cc03f8404964f 0x313c2fc856107c2 0x150c06f81590b7a 0x1bf43cc8d2502f6))) (q (q (w 0x31e41be87210e46 0x225c357889f0cee 0xe9c1d48b2710d2 0x20cc0bd85430b7a) (w 0x169c6a240df8f6e 0x169e0bd85c70b9a 0x2642d4862f1a16 0x79c49b888d07be)) (q (w 0x24f445a8cfd113e 0x9ac42380df115a 0x154c2a885cb0b92 0x5ec2a18423083e) (w 0x37e40e87b71066 0x5ec2a183b314e9 0x1aec34a85a684d7 0x5ec2a9803f0782))))))) (q (q (q (q (q (q (w 0x16a220fc6050b6a 0x22342d383df0c5e 0x246c44f81e7126e 0xe94676893d116a) (w 0x211c2e585c9083e 0x1edc41980df04d6 0x2d5a20fc17b0a86 0x1abc18e889f0cee)) (q (w 0xe9c1d483c106f2 0xbe401f85bd074a 0x22b44a9403f912e 0x211c20f8897007e) (w 0x20cc0bd854304d6 0x1d4a01fc0df0f6e 0x50c36140df811e 0x9ae274817682f7))) (q (q (w 0x291220fcbc70e39 0xaa42c9442383f6 0x2c37345a78542 0x144c34845b58576) (w 0x171e13f86148b7b 0x1b0a01fc03f10ed 0x4f40b245c98216 0x13c11645cb80da)) (q (w 0x1a560268cd48b9b 0x1d4e24d88af09b2 0x13723dbc02b045d 0x9ec390481d88a2) (w 0x96c38f862c9067 0x13dc31648478b8a 0x21de2298a2c90d3 0x1732446c54909b2)))) (q (q (q (w 0x2fcc36684dd00da 0x211e2e188468b9b 0x301244bc50f1641 0x1afc1d9834f0586) (w 0xc0a44fc84d0726 0xecc199495386c6 0x224c42683338cce 0x8bc14d820094eb)) (q (w 0x1ac44204b218456 0x196c1d08aeb164f 0x58c5f9880896af 0x126c25a85570a82) (w 0x30160368164978f 0x1374624c04f0455 0x2102036c13d00da 0x313648886b10a86))) (q (q (w 0xc0a627c76d0a39 0x2c8431681d304a2 0x2e7c387870909ee 0x1b243b2808107c2) (w 0x4e409f8bf30d82 0x211c21784d9027a 0x4f409c813f0016 0x1e2433d8c7c98cb)) (q (w 0x31f6287872711f6 0x80266ac67b0d1d 0x31640e9822d049a 0xe5435f4ce79642) (w 0x2e241e88c6499db 0x12d425b88af0626 0xf946324d0b8936 0x2a2c4264c6589b2))))) (q (q (q (q (w 0x1c241f28ce69abb 0x57436086c90e1e 0x4f46858d6b820e 0x22bc26c813f0272) (w 0x1042685c3130936 0x2c42389a5089a 0x135c09c813f17e6 0x35de2c5862c908f)) (q (w 0x313e3938c7d189d 0x21143b685490e4d 0x31f63438ced0a3a 0xd6c1ae8d77151d) (w 0xb2433b88fb189e 0x1bfc59081b7059e 0x155c24d84110e2e 0xb26117822b0536))) (q (q (w 0x15241648d5b1089 0x79c2ab8c7d1aba 0x2bcc11782c30456 0x4fc42380250056) (w 0x342c5d78313026a 0x12d425b842f0b96 0x183c44a42c98936 0xb261648994989f)) (q (w 0x211a63ec5490821 0x4f4189849b0a8e 0x227e626889e908f 0x145c4b184310965) (w 0x342c423849b113e 0x4fc09a810701fa 0x1b2423c2c902ba 0x1c2c2e686cd18b2)))) (q (q (q (w 0x1c3c3848ce680db 0x18522e6c6c10d92 0xdfc347489f84ee 0x14742e2825b04a6) (w 0x10ac39887770822 0xfd41f3861f0d92 0x137422884b109e6 0xc4c083810100da)) (q (w 0x1ab444a42538936 0x22044b18c91113a 0x151c20885bf0b82 0x12cc1e683f706ff) (w 0x1b426e845104a6 0x126c18981070202 0xfd62b5888084a7 0x31361158c590459))) (q (q (w 0xb24423854304a5 0xfe40b242539a16 0x940b442c989ba 0x12dc25a8bc70aae) (w 0x6140d248478936 0xab402d8271178f 0x1afc1a7834b1726 0x4fc4078aeb0766)) (q (w 0xe4c32f87df026a 0xb2425b434b807e 0x94c1a582c98936 0xd2e129834a9727) (w 0xfdc1f386cd06fd 0x114408081070962 0xd2c457849b09ba 0x60c5c7437f9726)))))) (q (q (q (q (q (w 0x10c62b82f70662 0x13cc5f384110d9a 0x206c1bf84b30a12 0x13742288101020e) (w 0x203c1a588af0936 0x2e4c07e839315d6 0xf341bfc2530cbe 0x2e4e3588822971f)) (q (w 0xdfc5c784b30a2e 0x27e4129849b102e 0x94e129834b115e 0x3221a5c277120d) (w 0x1c84162822d0546 0x103c27b862d05f6 0x73428e809d036e 0xf941fb87691642))) (q (q (w 0x4fc63283f902d2 0x1bdc5f987770d92 0x1af436986c10e1e 0x22bc09e84d90272) (w 0x126c25a84b7085e 0x2e7c2e08a2c813b 0x10bc04e850f07c2 0x126c26c84b5096e)) (q (w 0xa8e3588838813b 0xf84208437f905a 0x1b4e418850f07ef 0x22b41ad82a90755) (w 0x31664918b8f945a 0x3134673858f1459 0x274084815d06fe 0x1b04364870f0e12)))) (q (q (q (w 0x22bc09e8139027e 0x2c8204ec49b09b2 0x114c47d4d0b8b1e 0x12da6adca2d15fe) (w 0x2746bbc10707a2 0x104204ec2530936 0x13b4239844d07ea 0x56426b8bf3134a)) (q (w 0x2ebc25682c90a76 0x12d425b842f0a12 0xfd604e86690936 0x1042181c6c90605) (w 0x151c2a486771916 0x1b435888391af3 0x4240808831105a 0x274129849b07ea))) (q (q (w 0x1b424d8d7680db 0x1c3c2c88b2080db 0xa6c47d871908ae 0x22ba04ec22b045e) (w 0x126c25a84b718ca 0x324438b8d0a87eb 0x2b0a632c22b0822 0x1abc41a8c6508a6)) (q (w 0xac2ad86570736 0x20e41fa807515e6 0x142428585110a26 0x126c26c84b5096e) (w 0x22bc09f8831027a 0x4f409c813f1ad6 0xfd624d84d9115e 0x241a1fbcbf307ed))))) (q (q (q (q (w 0x8bc17d82770536 0xac4dc83250456 0x144c1fc8aff07ee 0x12d425b850b0a22) (w 0x22bc26c83f50212 0x94c03685430936 0xfd62878b9280db 0x205c217881b07ee)) (q (w 0x22b41548d5a98cb 0xf446324c91945a 0x12d425b88af09b2 0x94c24d880d0212) (w 0x16c1ac4c6580da 0x20640c186670f02 0x26e417b862903fa 0x1c5c5f9801f0056))) (q (q (w 0x4fc407813d026a 0xecc0d481ad18fa 0x4d409f84d7101e 0x319429d8baf0592) (w 0x12d425b842f1036 0x126c036880d0212 0xaa44eb4c6584a6 0x1a844e189d788a6)) (q (w 0xac4dc862505f6 0x22bc26c813f07ee 0x10bc63288470a16 0x206c08484b5096e) (w 0x126c129806d101a 0x211e35887da84a7 0x1c446734c658f9e 0x31f639387590e02)))) (w 0x342e316833b1899 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,17614035657403322143307737144580259844),(4,53882177339442),(5,220453289377796),(9,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(31,235),(47,118758464233607),(54,6198650992155781570585),(75,92369178460297),(76,1071984270166769830),(78,9683541213154214620179002701036989839921068965894),(111,92919001432197),(114,155037179535383),(121,1121523314164293729),(123,623996137740766995190386163867),(124,99517748904069),(136,3800452665381587591190),(189,14647106637931078631428),(198,9224227824150620029075),(215,100615582810248),(220,1071984270166646959),(221,1126004373065261239),(222,8523251546599468048471),(223,972870438513442949),(224,138554573168781),(232,1315075283132653572),(233,1315079681447600132),(242,810742502202318980),(252,144296174596558038430435713678355481329685),(254,88859848212345678522023942),(255,10847144907794660253702),(256,10847144912193109417990),(267,819750800968704134),(268,1035923583082487942),(269,1035927981531652230),(275,74961665912299274420519048),(282,1035925232752582793),(283,2150158270771006059676888792612868),(295,436896998047211552),(297,756671263690891289),(298,9187550532977523703905),(300,127005875388591),(302,1806001728584532012),(306,91813382119446),(309,9150593983434970022024),(311,283753167957860360),(325,936832844864536709),(328,70730351792705522560581780),(337,123707138736180),(345,131957436039345),(346,16040648838),(349,84023517582450822507331602),(356,391859898503315476),(361,33853833920188962826453008),(385,17531416866987303042596868),(392,2535581007852476998544657566089262),(403,62125158744081),(404,103366241058964),(409,127005875413142),(421,4575269945379467436078),(422,130306959974522),(423,104465886920854),(427,103366241099909),(434,155037179830299),(438,563017031214342189),(439,74357498236005667568926854),(441,1053947328648847525),(443,1022421581635739802),(447,98964368785460),(455,1139539361270186146),(462,120958427021465),(463,9335106447525834768546),(465,51681207705638),(481,887298196832829572),(482,896305396087570564),(483,950348591616016516),(484,124804368744580),(494,116561924366468),(505,130300517253180),(506,8301791489040094765096),(507,262470492369517728866528059396),(520,1837526928123871308),(522,923326993851793540),(524,990900232534524037),(525,932334193106534532),(527,32038674249289998237212676),(528,986377388634980484),(529,56630687752199),(530,119860593524899),(554,4058707082415199346758),(556,846776247359185044),(557,7584014415),(562,1580821749363753036),(572,136355549806717),(577,136355548995681),(581,508960090515251217),(594,14351972260597132320786),(597,119860996235410),(605,113260906021007),(611,990910679573102740),(615,9261364524272049627284),(636,32040076413530775432560667),(643,9224385468831423414426),(695,26106183779),(703,129757942939812),(706,2150079035656209061337544819523588),(716,120960776315013),(718,26391030841369),(721,99517144965267),(723,56631426015279),(730,212944427136656475319624056836),(734,563017030140862524),(739,508950742452011053),(740,14647097629632178044934),(741,391835709247488007),(742,252556090431428414719937003524),(747,1639371844329504812),(748,4575283472122610548780),(755,1135039063399170220),(758,62129319985231),(764,13503521126143398363182),(768,131957436235982),(769,131957436039342),(774,139105000063189),(781,76171514168236915129917576),(782,391851654649405465),(783,43985028849689),(794,8560239617486827618436),(807,139104663568436),(834,138555311210682),(842,2619671858843062804484),(862,213856219611140),(863,12617965744),(864,216055242866692),(865,218254266122244),(866,136905037242564),(867,1751958533056086060),(868,222652312633348),(869,3318039),(870,224851335888900),(871,73753035303646265017843804),(873,8275668814486387619084215821852724),(877,3252501),(879,3350805),(880,3186967),(882,3252503),(884,139104663568468),(885,3350807),(886,3219739),(888,3318043),(889,3350811),(894,3318049),(895,3350817),(897,3219749),(898,3252517),(899,3285285),(901,3350821),(902,3186983),(904,3252519),(905,3285287),(907,3350823),(908,1769972931565568044),(909,14646976032994075500562),(910,1783483730447679532),(911,14757656497436332810258),(912,1819512527466643500),(913,1842030525603495980),(915,1751958535203831884),(916,1769972933713313868),(917,1806001730732277836),(921,3350845),(922,3187007),(927,3350847),(928,270245118056210477),(930,3219781),(931,3252549),(932,3318085),(934,3187015),(936,3252551),(937,28412966877247168307175428),(938,1824016129241759820),(939,14647120165776485146642),(940,1783483732595425356),(941,14757823148216879308818),(942,15052948535398095282194),(943,26643054691),(946,27381252195),(947,26374619235),(948,27112816739),(949,3219805),(951,3285359),(953,37480611550193828399530060),(954,3318109),(956,103365905195102),(957,3318111),(958,103366643851433),(959,80273342496875),(960,756685010740740136),(961,954843394345042004),(962,1134987379439861884),(963,1080944183911415920),(969,80273342496854),(970,819735405523927094),(973,1035908187637710950),(974,684627416702812184),(975,1008886589873487968),(977,8634116662475879710870),(981,1121499673590669445),(987,310774765319159813),(991,4169428084752130580505),(996,810728206269186100),(1002,6375989316),(1006,9261364524271848161428),(1008,8634035592734449189026),(1010,990910679572062229),(1012,105015575674934),(1013,262461424171356899302904479748),(1014,1040444776976294055),(1016,1130530513351917630),(1018,56631359103058),(1020,1107989974488637606),(1022,1121530462130856105),(1024,262461424171356899304313880582),(1025,99516071198856),(1028,15053020599040051159118),(1032,1117012568181407864),(1038,427889798859579414),(1043,7268841412844082880644),(1049,14905446626656816316453),(1053,9150409303414520447096),(1059,123705259687960),(1063,8560329705973257527462),(1064,8560329705973257527465),(1065,1035926876180766772),(1066,1787980734951243780),(1067,1080990366486618164),(1068,9002826357370692731013),(1069,7859263343234412232836),(1070,1116972980930379896),(1071,6752319063033396625460),(1076,441403896880578610),(1083,68725785616455),(1089,121503618965591),(1094,68725315878991),(1099,68725584339004),(1101,463901001746030614),(1103,508966136889974829),(1107,56631157776466),(1108,463924093772251215),(1109,1139548160517644476),(1110,8389378110),(1111,51682885672982),(1112,95118830026900),(1113,563009333223923780),(1114,6308913214),(1115,108313439240333),(1116,382838957635182617),(1117,382838957366747161),(1118,134152566751380),(1119,56631157776406),(1120,855787294636171401),(1121,1071984270166614182),(1122,67077793439806),(1123,17593863946257),(1124,67624126308374),(1125,1013432525396541492),(1126,51682885394454),(1127,34088551882774),(1128,50583374045204),(1129,1099005867595505828),(1130,954847243776589908),(1131,135802303979668),(1132,138555176222816),(1133,16711123040),(1134,128655679652002),(1135,990909030104334484),(1136,1837535725022232626),(1137,8006643616846426308648),(1138,51682885673030),(1139,60479448473622),(1140,60479448473670),(1141,9334908288592877338778),(1142,1992356458997280194564),(1143,1053944579265732770),(1144,30239925592079),(1145,30240126828564),(1146,9335178535359059820653),(1147,67627347927078),(1148,62129319837744),(1149,32039854985043497118449708),(1150,134153036538003),(1151,1098995419684708499),(1152,8892267487367984693388),(1153,12282306695),(1154,84122707058824),(1155,4575269945379467411500),(1156,84122639433780),(1157,1139529467276443796),(1158,131957435981998),(1159,262474118076930293647676858374),(1160,139100503318676),(1161,855784546259771542),(1162,127554691555464),(1163,6308978750),(1164,382843355748802585),(1165,62129319952446),(1166,972861642084851847),(1167,84122774044758),(1168,1099005867595169901),(1169,8389361724),(1170,9003056067342652514500),(1171,1099005867595538637),(1172,136905708339416),(1173,12617900199),(1174,118757524570245),(1175,307041169708493863709477290060),(1176,123160269275291),(1177,1008915730689867918),(1178,277332120402588647808677019694),(1179,53332153090118),(1180,121502545199184),(1181,32039670540121858879045636),(1182,34088551882790),(1183,563003286044147789),(1184,103915861745684),(1185,1747442840008957956),(1186,32039855012066195602448388),(1187,623995533130319276180722254020),(1188,76171182140357687318487176),(1189,37783433291900095187034167),(1190,91812912316438),(1191,623994323983129722168370888837),(1192,32989040255012),(1193,14905252968024146075666),(1194,53332153114694),(1195,1126021967399051474),(1196,76473561146692638153670788),(1197,609140252437304072374580330644),(1198,75566866777478066511241399),(1199,135252212596886),(1200,616564868735153834017265303702),(1201,8389492828),(1202,62128917299292),(1203,1099005867595169861),(1204,3691388975),(1205,62128917299232),(1206,563017030879158357),(1207,13826056326),(1208,62128917282848),(1209,990910679572709445),(1210,62128917102600),(1211,508960088904769561),(1212,423386198426705945),(1213,30240126844950),(1214,2535581007852477025574502607257678),(1215,436896997308817433),(1216,72542264296177071177646105),(1217,563017031214809165),(1218,122058542899350),(1219,184665178586136593),(1220,8892402627796626964589),(1221,563017029805252677),(1222,33853944816848729333661740),(1223,508929300297359377),(1224,1098981675453816996),(1225,62129655119889),(1226,22541666271252),(1227,495452589698629654),(1228,8634116660276118233255),(1229,12818792558),(1230,120958897053836),(1231,382836208453320729),(1232,936841640957542536),(1233,104466222489745),(1234,43985163067417),(1235,1098981675453817005),(1236,32989040254996),(1237,463901001477644326),(1238,563009333223923732),(1239,38487470710809),(1240,1053946228801650850),(1241,563003285440069692),(1242,604181237950323938583386914886),(1243,1098977826827509908),(1244,382835108740366361),(1245,990895282047819909),(1246,9335178535359059820717),(1247,92368640614409),(1248,1139538264241578148),(1249,6308741171),(1250,391858252256043033),(1251,53332622442513),(1252,12752126013),(1253,609126650398519927660924878935),(1254,414379000178581529),(1255,4612122915425703338009),(1256,463893304023654407),(1257,247715573369208839),(1258,1765445692438265902),(1259,274854728576330454577025859638),(1260,9224227824150620070042),(1261,8855256872091256037399),(1262,238708374114467845),(1263,9002984002601855647837),(1264,9002984002601855197205),(1265,127005875314822),(1266,13826056359),(1267,936845491127328910),(1268,47833453846550),(1269,391851654179504150),(1270,391851654179504153),(1271,1044959372659425413),(1272,120958896734355),(1273,563000534983155732),(1274,83016819294246),(1275,62129319952422),(1276,92365487071272),(1277,75566940623001156706558099),(1278,53332421566534),(1279,945853788350218387),(1280,14295687315),(1281,117110270509203),(1282,84122572750871),(1283,1121531562716471449),(1284,120960977436820),(1285,1053947328313204898),(1286,62127104729096),(1287,67077793439838),(1288,136904701427878),(1289,9150400302811999944824),(1290,103915996954748),(1291,128655545450658),(1292,90712930852889),(1293,1107994922022486151),(1294,134152566751385),(1295,4095641104608263618604),(1296,56630419439654),(1297,463901001544704022),(1298,495452588557656105),(1299,508963387439767593),(1300,51683154124870),(1301,9002983985007522160773),(1302,8389509214),(1303,9076870067985174544455),(1304,14026326024),(1305,1107986125593821207),(1306,118757524684933),(1307,972894630654935133),(1308,16711999704),(1309,103366241058969),(1310,62126970511368),(1311,62126970707985),(1312,8781474434586324025489),(1313,391843406902665236),(1314,463918594066268167),(1315,47833453633555),(1316,120958897053844),(1317,131948912369735),(1318,9076843046387410083975),(1319,999903582626168967),(1320,104463672131679),(1321,68727060881502),(1322,1108016365720617126),(1323,5030646720749273548753976197185702),(1324,124807187701924),(1325,108307264380953),(1326,124806717800596),(1327,9003029029250066129060),(1328,43985028849681),(1329,1040432131183132807),(1330,56630687973398),(1331,60480052453414),(1332,1108016912255041711),(1333,62129319575569),(1334,1040435979809628310),(1335,100615380787239),(1336,62129655570480),(1337,74357940935336641697374386),(1338,9297974247153862492214),(1339,999903583163244694),(1340,122058073038998),(1341,990895283188695173),(1342,76473561092628545058742366),(1343,56630687858696),(1344,8781650092566125265041),(1345,62129319895078),(1346,9298239956233342033961),(1347,74357461319984126634999870),(1348,73752444949314401467441285),(1349,12282282134),(1350,118759537975444),(1351,8389509182),(1352,1121500773102297238),(1353,56630687506451),(1354,138555109933169),(1355,1098981675319574661),(1356,62128917086216),(1357,1053944579265675409),(1358,1787959290313760772),(1359,12617908287),(1360,6510305342),(1361,15053052129185513554001),(1362,7822234720708013883476),(1363,2150079035656061487387155575750660),(1364,7584178224),(1365,1116994974048518160),(1366,3173083187703512612868),(1367,2287643990609495269397),(1368,34088551628819),(1369,34088551653395),(1370,53332421550148),(1371,53332421550112),(1372,45633893752854),(1373,936862533758886028),(1374,999903580948406407),(1375,56631425687559),(1376,1139529467276443829),(1377,626471412470813042770552012880),(1378,936845489248206981),(1379,68726725271643),(1380,247725470047715335),(1381,792728651904958600),(1382,792728651904909447),(1383,7584178256),(1384,22542136057878),(1385,62129655570512),(1386,807167736395659412763515887655),(1387,16912310332),(1388,1747430194417139756),(1389,8389484636),(1390,549493036112371767),(1391,68725651243067),(1392,8187682863),(1393,6308634671),(1394,824227458198544471),(1395,277330608876325199904686833680),(1396,277330607363507519032045912080),(1397,1098981675453816980),(1398,463909248687333417),(1399,247725470584791078),(1400,117110136447129),(1401,382828510462550021),(1402,463901000940683289),(1403,139100503318692),(1404,139100435644470),(1405,100063880544310),(1406,11732678730510846312494),(1407,876638),(1408,6308741179),(1409,67076719501344),(1410,53331616120840),(1411,108312969494662),(1412,22542136057876),(1413,53330877554705),(1414,247720521641435143),(1415,184668476852469765),(1416,110016861820450415651160108),(1417,2029367050631890780169),(1418,12818792542),(1419,14610325770565971460142),(1420,67076719501374),(1421,7382483003),(1422,67077122302031),(1423,15053047628335000698926),(1424,88859811120683203371794438),(1425,74357830281905344559374511),(1426,119860593524822),(1427,139100435513398),(1428,14295687349),(1429,14905473675745324285998),(1430,16040018014),(1431,936845489248256133),(1432,1824016129711661132),(1433,1783483733065326668),(1434,1085496165540438178),(1435,134153036538019),(1436,14462706768234515324934),(1437,9297978721614351212598),(1438,4501446951832817950743),(1439,12148048020),(1440,16376045731),(1441,609136625549358428175966994566),(1442,990904630581035153),(1443,936845491261546636),(1444,1085481871150817420),(1445,792713258406576263),(1446,131957436063918),(1447,17614360175956980570034520299795529732),(1448,56631426162767),(1449,98414478770258),(1450,119860996235415),(1451,1139510221459947574),(1452,53332622385169),(1453,100616454529047),(1454,9187451443338951557268),(1455,62125561405457),(1456,73753219802642991938183378),(1457,855780146803818641),(1458,990895282383323269),(1459,990895283725607045),(1460,12148162713),(1461,118757524570247),(1462,118757524643975),(1463,118757524668551),(1464,9113515823514512384134),(1465,56631157776422),(1466,6751972253422200602687),(1467,1837514832556367876),(1468,103366241132692),(1469,9003096603038974386349),(1470,626471412470925673997553410196),(1471,626471412470925673997687627924),(1472,61661563169435711748235396),(1473,33539064520742),(1474,1099008067021627556),(1475,56631359103061),(1476,56631157776469),(1477,84122707042437),(1478,824251100920053800),(1479,1432213407289286710),(1480,117110136520837),(1481,123706333429800),(1482,1121523314097315975),(1483,136905171460193),(1484,423386199232012313),(1485,414377900465627161),(1486,62128715882575),(1487,262471701406067351385574416388),(1488,9003002018649834405957),(1489,12148162693),(1490,8633932013791847137425),(1491,62126970576913),(1492,62127104794641),(1493,563003285842878496),(1494,563012082338471968),(1495,52232909922324),(1496,60480052543575),(1497,68726054076466),(1498,118758598451333),(1499,549493036112338997),(1500,1121523307318591550),(1501,990910679573217428),(1502,103366241099924),(1503,927850936927461527),(1504,9003096606887668105412),(1505,118757524668439),(1506,824251650810216583),(1507,104466155225230),(1508,8117540273316076634245),(1509,1121520012542263444),(1510,761192459732680849),(1511,8302007727800557535380),(1512,72846340682231216505757705),(1513,609139043437913678975786860679),(1514,1098977826827477013),(1515,999903581149708423),(1516,1121499673456427156),(1517,8560081976655523029127),(1518,1053945678710276258),(1519,84122572750983),(1520,68727060881470),(1521,12148088980),(1522,12148088853),(1523,120958427021460),(1524,122058542628887),(1525,9003002018649833898131),(1526,391843405828882440),(1527,1099005867930976420),(1528,9003024536647971258516),(1529,1842020078028251140),(1530,1013431976446263501),(1531,1135039063399170237),(1532,9187586568371612352681),(1533,1085480221950484616),(1534,54432000286740),(1535,103366241099929),(1536,12148088985),(1537,423386199231766547),(1538,184661330094096391),(1539,990910679573217476),(1540,1108001519562055830),(1541,1040432131183288470),(1542,959366238378950809),(1543,1121523864859762841),(1544,118761551241366),(1545,499953990302744639),(1546,100617461989524),(1547,47832447107091),(1548,14647174191377277050886),(1549,100617462030484),(1550,73753035303675407981904021),(1551,423386197419933718),(1552,981901280825409620),(1553,954847243642388564),(1554,990904628299333777),(1555,1013422626436186257),(1556,563017029335531597),(1557,1040435979809603750),(1558,47834460635158),(1559,1918569481602930360324),(1560,32039854985043497454067756),(1561,423386199433338905),(1562,73753182904654541010337960),(1563,127006882062505),(1564,563017031214538822),(1565,3579091732649788776471),(1566,1842018980395655174),(1567,549493036447842323),(1568,423386197889835033),(1569,7382720599),(1570,20771662150582959212592493219796893702),(1571,104465886920857),(1572,319778115947659271),(1573,792726454291046533),(1574,10773132748769539981316),(1575,1080924390957080656),(1576,563017029805056045),(1577,9150593983434970022036),(1578,262472608100405039658971807788),(1579,391858251249369095),(1580,1432213407289540662),(1581,609136625549358419928757354630),(1582,831924723608170158329017245737),(1583,1013427024415588488),(1584,53332153114646),(1585,59928753053766),(1586,83571205996568),(1587,12752224305),(1588,1008890439305035872),(1589,32989308690468),(1590,130306356584580),(1591,959366238378991749),(1592,563012082741289047),(1593,139100503318697),(1594,423386199232012307),(1595,134152700993689),(1596,68726859505751),(1597,563003285574426644),(1598,144296673057034172132212269816861274718212),(1599,623995533130310265679107096712),(1600,12550840489),(1601,8117540287059636330629),(1602,563003286044188752),(1603,3209981195393813356548),(1604,2535581007852476976026658422292486),(1605,563017029469773901),(1606,53332421533776),(1607,62127776063527),(1608,37782400256208771775676460),(1609,60477300727830),(1610,32040039493016630860300332),(1611,8634089656273022886021),(1612,1022438075987951764),(1613,53332622811168),(1614,1121515609998917656),(1615,9150274193225535225976),(1616,131956831281231),(1617,9187559531922454118424),(1618,1116976830227726456),(1619,30829305680793252013326340),(1620,1571814550109012044),(1621,32038674249289996760563716),(1622,74357719601440899416244374),(1623,1108016365720494249),(1624,626473528607483716876891340950),(1625,1623493642813708484612),(1626,62129789739056),(1627,60479649800254),(1628,972870438513459335),(1629,1008926177124515936),(1630,32039854985043494433767428),(1631,495452587550883862),(1632,495452587550908438),(1633,56628540252207),(1634,1044931881915957381),(1635,130306893258900),(1636,32040076413534074370113612),(1637,18135842874295424141901830),(1638,309517049787042102961261436981),(1639,67077793480783),(1640,5839142991),(1641,3652847186496081797141),(1642,68726724984891),(1643,14610298741271156154444),(1644,13503521126143398363185),(1645,262470492295739758670963064836),(1646,463901001410486280),(1647,9076870067985173766183),(1648,62128782958640),(1649,391847256133115929),(1650,56631157776446),(1651,5963751411286134649463758701772804),(1652,130857387352233),(1653,68725987008574),(1654,139100503318704),(1655,441404995788070962),(1656,13826056329),(1657,1787996129121157170),(1658,3911169165220282744908),(1659,74357719596934552553308294),(1660,1842018981469372422),(1661,4095641109555126394930),(1662,463904850171043881),(1663,4612122918174616887351),(1664,499951789131743254),(1665,120958896783493),(1666,68726724976693),(1667,1013427024415490181),(1668,382835107062530056),(1669,48519296542782107573393370873405177860),(1670,14647174208971610841094),(1671,1108020211259728038),(1672,1071984270166507591),(1673,423386197419933721),(1674,3099395315889243996164),(1675,1062977070576607396),(1676,32040076400016677880995856),(1677,238717171281231877),(1678,262472003526801257100560351236),(1679,9076622340864583655447),(1680,4827785482278566801817606686490711),(1681,116561924366485),(1682,463922444504588329),(1683,68726725238869),(1684,135802303979684),(1685,26391030824985),(1686,210466129132542415076772069380),(1687,4501446958981254275122),(1688,8389492796),(1689,51132458410009),(1690,4169428084752600719385),(1691,53332488675408),(1692,62128917241888),(1693,2535568627544799430176281404489772),(1694,162179173105668),(1695,508963388580618281),(1696,495452589698506793),(1697,60480052510807),(1698,62128917282903),(1699,90712930852872),(1700,17614360175956980680733000241349074965),(1701,1099008066618687525),(1702,103907406004244),(1703,6107619398),(1704,1643872141999194156),(1705,563003286044237904),(1706,53331481591816),(1707,14646962510098753290244),(1708,508958440778506319),(1710,1134998375629815862),(1711,14610330274165867102252),(1712,262470492037476330044412796974),(1713,307041169819196851098277830732),(1714,1787976885586771972),(1715,222657547345936),(1716,32040076255883895471611920),(1718,824220861128753239),(1719,62129789599789),(1720,37480611550193828399530053),(1721,76473708684609283851223188),(1722,100617462030357),(1724,15053106172380907757653)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613087,get4 s2613087 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613087 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d94380871719cd 0x13dc63e4d5b8ade 0x17340738d5b0c5a 0x1c2427b8d0a98fb) (w 0xf8465e44f78eca 0xf8463e4d0b87a2 0x134217849b07a2 0x126c26c8b8907f2)) (q (w 0x1b2427b4b89915e 0x126c1e88d0b0d9a 0x1340a083e507f2 0x126c26c8b89085e) (w 0x126c25a84b7115e 0x197c17b8a1c89ef 0x170c3e988310c5a 0x94c27b8b898b8a))) (q (q (w 0x7b447d44f78936 0x306438e4c7d87d6 0x35ae1b0862c9833 0x246a3dbc0250f6d) (w 0xd4a6bbc9f714de 0x35ee31c8675162a 0xeb41d881c504e1 0x35f601f835306aa)) (q (w 0x8ba587c021161d 0x1926bfc021004e 0x18b26c0c0af010a 0x282a6c1c5c50b86) (w 0xe4c19483c10386 0x94c3a98d7f0586 0xfc18984f701fa 0x112c229860e9417)))) (q (q (q (w 0x136402688ec9b0b 0x1b243848c4c9b0f 0x362e1e684109b13 0x361e457849b1b0d) (w 0x12cc26c80290d29 0x34b234ac49b115e 0x9dc1924d2d8216 0x19f42084d8d839a)) (q (w 0x1a9c35284531b1f 0x364e13c822e9b23 0x161468583a7122d 0xbe40a088f3039a) (w 0x10bc45784d9009a 0x245e24d84b5096e 0xf346858cd30011 0x17326cac1030936))) (q (q (w 0x1ac44164d978052 0x245a6cdca0b1b33 0x2c8248bc8f3039e 0x23b26cec3f907ca) (w 0x2c026cfc04d0216 0x7342c24da1874e 0x178c2c1458585f2 0x21fc2b887a31b47)) (q (w 0x4d40e583b307ca 0x12dc1e584d9115e 0xfc32b88410936 0x8ac53789c29b4b) (w 0x21046d2832107f2 0x12dc45784d9026a 0x29be44089170936 0x29bc081810b1b0d))))) (q (q (q (q (w 0x8bc03382269b4b 0x161418e838304ee 0x1cbc6d282f91b42 0x3f408581030d86) (w 0x1ac444087cf14de 0x12b433486871b36 0x1364026813504a6 0x1732113c8af0936)) (q (w 0x79c11583e5004e 0x20940b8834f00ce 0x1b343b245cd81fa 0xce43168589161e) (w 0x28b41d285cd067a 0x20e406e8677115a 0x282c12984f70f8a 0x126c26c804d026a))) (q (q (w 0x32422e6c227115e 0x8b2505c50f06f6 0xd3c16181e707f2 0x282c42683b30782) (w 0x4d417e831f06f2 0x12dc21784d9115e 0x2272505c49b096a 0xe0a537c5c1145a)) (q (w 0x1cb4590858f145a 0x363438e86c70e22 0x8ac11782fb0536 0x73c0128321064a) (w 0x12dc45784d9009a 0x7345054c918936 0x32446c382fd0642 0x13640268d2d14de)))) (q (q (q (w 0x1c72505c8af0936 0x3636456837d0752 0x1e14032c0af00c9 0x66c0cf8183013e) (w 0x1fc25987bd0a12 0x8a403381e707f2 0x36341c18277045e 0x36842c2831d06f2)) (q (w 0x3f408586c30e5e 0x282c17c8141122e 0x13411385cd14de 0x22bc09a84d907be) (w 0x2c82113c2530936 0x1b9c39487131152 0x1c4459045cd8dc6 0x1c4e115871d18fa))) (q (q (w 0x2ad428885cd0289 0x8401480270966 0x13640268aff0ea6 0x173645780dd0936) (w 0x1d54165879719b1 0x3644229867f0e46 0x7c428886a70d4a 0x12cc55a8ae3067a)) (q (w 0xa40138d7f0456 0x13dc2e687530042 0x126c26c88af04a6 0x1a9227bc22715fe) (w 0xe0a2e6c67f06b6 0x144c57f88090e66 0xbf418f83e10b9a 0x13640e781cd1b0e)))))) (q (q (q (q (q (w 0x361a3a9c49b096a 0x1d4c19082fd1922 0x13640268d2d15fe 0x8a23a9c8af0936) (w 0x22a619e838304ee 0x114c2fc85111a89 0x24f43538d9103d2 0xc746c688a919fa)) (q (w 0x1e643978da10b0a 0x245c0858c3d0d86 0x13dc3a982f90282 0x13640268aff04a6) (w 0x89e11388af0936 0x14743b683e10e4d 0xf9467a44f7885e 0x1d4e316872f87c2))) (q (q (w 0x22a621784f70d12 0x1c7248bc7690c59 0x1d62505c2cb058e 0x31aa537c5170a1e) (w 0xfe46cb4ab586f6 0x3746cf4c6b87ca 0x3744764c7d89b2 0x104438b82009923)) (q (w 0x23ca6c3c3e107ca 0x2b26c6c10b039e 0xe141b342a7854e 0x365e02d8218870b) (w 0x342a6cdc0450809 0x31226cfc3cd07ce 0x1141154c498092 0x312662484dd0096)))) (q (q (q (w 0x369635786b11109 0x228c6d3c6b91111 0x36a611385431b4a 0x2a8c20884310c29) (w 0x36b621885d89b57 0x36be0e381c506a1 0x2bf26d8c15118a5 0x96c12b85c10e6a)) (q (w 0x14743b9876d0b8a 0x126c25a84b7085e 0x89c2a185470a92 0x36d635888809b67) (w 0x1f3a6d8c6b11b61 0x36c45934db78d62 0x19a46d980fd1b6e 0x89c2a18253095a))) (q (q (w 0x160c14483c09b63 0x12dc18f83cb06f2 0x22c542822c9b73 0x36e407e817100ce) (w 0x18dc186878503c2 0x199c3d1835305ee 0x16c15b82190ae2 0xecc1a781ad03ce)) (q (w 0x36c43ed884d02a2 0x89c29d82530936 0x2a1601f8da90c0a 0x1af26d4c8ed09b9) (w 0x13dc3b684dd0282 0x3aa27bc42f0a3a 0x150c27b4db18282 0x363425a84b7175e))))) (q (q (q (q (w 0x126c17c8c571b06 0x33f434f859689ef 0x15246c54db983e2 0x126c17c8d830a8e) (w 0x1a744704d8b987a 0xd0c1a081f11b77 0x36f426b83fe9b7b 0x12cc279851d0856)) (q (w 0x13dc61e87771b16 0x126c17c8c57044e 0xf34259451d950a 0x14742a08cd71012) (w 0x13dc0818c3d0d86 0x315c6c18d8d044e 0x13de542849b05f2 0x95c2e083ab151d))) (q (q (w 0x14746858da88a3b 0xbf417d800b0e76 0x287c2cb451d8936 0x1d6447d875f03da) (w 0x165c1108404950b 0x15245424d8b8eca 0xdec34488a90c5a 0x360c190831f039a)) (q (w 0x12d428b85130a3a 0x147624d84b7175e 0x8b416382c50919 0x1c43b181eb080a) (w 0xb1639488fb07ce 0x1372246c68715ad 0x11443b1c44d1b36 0xc5424682c51b37)))) (q (q (q (w 0xc5662481cd05f6 0xdec45487630589 0x73418a8d83063e 0x145c289851d1892) (w 0x126c25b8baf096a 0x170454f8a8e858b 0xc54389809c862b 0xde41be82c30536)) (q (w 0x8ac117862905f6 0x73c0128321064a 0x2ebc28b82c50002 0x27624d84b5096e) (w 0x1c3c4768d9d09b9 0x126c18c8c490d82 0x2072162c1030216 0x31243618a6f11da))) (q (q (w 0x2b5c081810b0936 0xc6418b82c50966 0xb1604e849b0d0e 0x367c66984fd0c59) (w 0x40c08588ed09ba 0x274162849b1b06 0x312418d8922862b 0x27424d84b1062a)) (q (w 0xc56129822709ee 0x516228814509b9 0x30f400584110dce 0x2e081810b0936) (w 0x12361f380710805 0x12cc27985170016 0x2741628d83062a 0x126c27b822704a6))))))) (q (q (q (q (q (q (w 0x115c3668d8a813b 0x13745428141089a 0xdec34488a90c5a 0xc7c2898517039a) (w 0x12d425b88f3175e 0xbe462b8d831b1a 0x30f46bc42c58936 0x360c27b8227058a)) (q (w 0x27424d82f918ae 0x29941fc8ce6813b 0x2bdc41642c589ba 0x245a18ac8891082) (w 0x1c2227bc69b0bd6 0x12c26e451d8e92 0xf9c373c071189a 0x46cd87550e12))) (q (q (w 0x1d8e02d8b708e27 0x37438487150589 0x23b463584dc858b 0xb14454c0290936) (w 0xa41e687130eaa 0x72c62442c58936 0x360c0708303182a 0x3662181c0fd04b6)) (q (w 0x224a48bc0fd16ae 0x256c33382c514fe 0x30540b881c300ce 0x1f6c426865f02a2) (w 0x152448b889d1072 0x94c01f80fd0a8e 0x150c6d9809d044e 0x16ac2bd4917844e)))) (q (q (q (w 0x2ac60a08ab0950b 0x33e45abc30119de 0x8aa5b8c49b0ed2 0x305c366802b004a) (w 0x30540f88b70982b 0x1c4c3aa841116e3 0x2ebc6da85490936 0x126c25a84b7085e)) (q (w 0x305444e8d62982b 0x12d425b8baf085e 0x842034c158936 0x334e2e78d4a98d7) (w 0x2a12673cc8709b9 0xfc1384a858ae2 0x237601f88dc84e3 0x1e8a4a7c03f129d))) (q (q (w 0xfc4ad47a3807e 0x186e01f861a92b7 0x26c21c7c03f071d 0xfc4a349b1807e) (w 0x285e01f8a16928f 0xe7a1b9c03f06e5 0xfc009439f807e 0x2a6e01f8a9a8027)) (q (w 0x6a00bc03f002d 0xfc3f0401b807e 0x2cd601f8b348fc3 0x23ba5d2c03f1749) (w 0xfc64b48ef807e 0xa4601f8290992f 0x25825eec03f17b9 0xfc4cc4961807e))))) (q (q (q (q (w 0xfe01f8cb09333 0x2d5c3b483cd0ea9 0x151c24d8db51b3e 0x10ac6354cb18a92) (w 0x1ccc1c2872298d7 0x18b4378876501ca 0x183c165869b09ee 0x7a419e833b1b4a)) (q (w 0x840138d7f0456 0x1dcc64384330856 0x27460a84dd1b6a 0x12cc11385490a8e) (w 0x126c10e8687122e 0x1dcc6358c2e81cb 0x12cc2a48547091a 0x245c60a8db50936))) (q (q (w 0x1b4113809d0d0e 0x8841404385843a 0x1c8c1c084070446 0x10d4219842b0e66) (w 0x1dcc6de81e9074e 0xe140708c171562 0x151c04e8c151b6a 0x1a1c48b84b30a92)) (q (w 0x89c07284d70936 0x32c467340e5843a 0x305424d80e50052 0x89c343809d122e) (w 0x2c3c61740e5843a 0x7c460b8a450503 0x2741138c1501ca 0x874343891700da)))) (q (q (q (w 0x305c587810c81cb 0x89c2a180e48703 0xcdc31640e5843a 0x1a6e56d889c870b) (w 0x89a0e9c27d03a5 0x1c7a399c21d0a86 0x1c1c2b7862d06ba 0x2b1c44b81d30e02)) (q (w 0x1b456d82c509fa 0x1c01484b1122e 0x89c04e8d9b1892 0x356a0e9c49b043a) (w 0x38426e862d07f2 0x1b424d88a901ba 0x13f4014821d013a 0x1b404e8227058a))) (q (q (w 0x21121fcc1d3043a 0x2072181c8310606 0x89c0e983f91922 0x1b404e80290606) (w 0x1b9a0e9c49b043a 0x1b74393870708a2 0x408683030db2 0x1cbc5d9410d800e)) (q (w 0x324461784dd01c2 0x1ca436581448607 0x9c590870f0e2a 0x43418180030042) (w 0x544333895a821b 0x20c4422888b0cbe 0x3f408687ff0fa6 0x74c25984f30a2e)))))) (q (q (q (q (q (w 0x1b404e849b122e 0x1372086c21d044e 0x74e0a1814587ce 0x9fc61843038936) (w 0x2ac42a3892312c6 0x13742288303185e 0x274113849b190e 0x12c4086821d00da)) (q (w 0xc0e2588adb0052 0x1d64366875f16ad 0x151c2a487130822 0x27424d8303113a) (w 0x434072821d044e 0x52c3c243038052 0xc0e1e6830287f3 0x325435182cb19b1))) (q (q (w 0x30bc17f83371afe 0x7a43cb8b570c5a 0xe043aa875f03de 0x19dc28b8a6f0dbe) (w 0x1b404e849b1af2 0xcde10e822709e6 0x126c25984f30ee5 0x2f721c0c21d044e)) (q (w 0xdc14680ab1536 0xe740cf8329030a 0xe7632f83931682 0x1f6c1c084271072) (w 0x87404e806d066e 0x142439980fd01ca 0x126c08683030966 0x113418183fe821b)))) (q (q (q (w 0x874113810d08a2 0xc0e33d8adc821b 0x1b424d8b890219 0x2baa086c21d013a) (w 0x212219bc8410726 0x13f663b83818d72 0x2bac4d8815114ed 0x2f5c3ca46df9682)) (q (w 0x78c54d82f50562 0xf04183830903be 0x1b7c1c98a1d0652 0x13f43028be1074a) (w 0xac632f8b41066e 0x1f1c182865f1179 0x214c20143378562 0x20940a8817100ce))) (q (q (w 0x152416283370f8a 0x14ec04e806d0a8e 0x161c07e821d044e 0x2992162c733021a) (w 0x1b41404337826a 0x305c522821d013a 0x2e24162810d03e2 0x87404e806d0936)) (q (w 0x19c19b81708503 0x291435e8701189a 0x1f6c0f88c17161e 0x3f40868281122e) (w 0x874036809d0936 0x4c3e440e581ca 0xd4c3b181ac821b 0xc140a883b3069e))))) (q (q (q (q (w 0x21143af8a6e8503 0xac457582f70c5a 0x197c0908393143a 0x55c1a742b18cee) (w 0x8a43ce81e7058b 0x264416181190396 0xecc35f8ba315d6 0x1f1c182865f0726)) (q (w 0x2d92158c21d0562 0x9c43e483c1050e 0x6140c1805b142e 0x6a40d681c5056e) (w 0x20940a883b3069e 0xac628482b10f8a 0x35e43aa871316e1 0x15242a3809d0936))) (q (q (w 0x2e2428b821d044e 0x126c46884b70562 0x39429d809d00da 0x87411385490a86) (w 0x1b460a891680db 0x27411380e50a86 0xa84547406d843a 0x1b1c56c409d854a)) (q (w 0x1b412987c281cb 0xac617c8c56844f 0x5c0864337987a 0x1ac202410d8036) (w 0x13f62a986ba80d7 0x237436fc8ef0781 0x4c00d87808dcf 0x1c4e0eb824a8e0f)))) (q (q (q (w 0x1c7e41281090f8d 0x7f219bc49b066d 0x27c02041fd957e 0x1d8e39187648e67) (w 0x7fa40ec5af17dd 0x42441648978b1a 0x176c2bf48a98f9e 0x443ca48bd8b6e)) (q (w 0x2943ca49178032 0x66c0c2818304e2 0x264248bc917033e 0x76c40e4a4583b6) (w 0x2d4068481d8cbe 0x44c08f879e94ef 0x2b7661b887e95b3 0x1b0c55883651b61))) (q (q (w 0xcdc19084b70056 0x1bcc24d82b105f2 0x1bce09f82c886cb 0x245e3f3838f122d) (w 0x2845abc18504e1 0x2d961c7819f0336 0x2dc641189030f09 0x7425c4cc3d096d)) (q (w 0x1a3c35e827d0e02 0xc7c19286250056 0x42409e81391232 0x30dc3e8491980da) (w 0x225e44b862c97af 0xe4c522c65f1489 0xee41db827097df 0x1b7e0c286de982b)))))))) (q (q (q (q (q (q (q (w 0x2ffa135c08904d5 0x3f46294bff8742 0xa42617c4ad11a2 0x19e42804c578306) (w 0x2240c187c898d7 0x1f8c0b88291011e 0x1340848d2c8523 0x1c1e00b870698ef)) (q (w 0x184a643cd9f09b1 0x292413845ef8bde 0x144c34a4cb1871e 0x13a45e188ae8d2b) (w 0x12b42a9854319b3 0x7fa673c2270cd2 0x305c5588cef8542 0x2da43978b5299f3))) (q (q (w 0x126c113854709ba 0x100a6a5c6771916 0x5c4366806707a2 0x352c09a84d701ba) (w 0x203c0e980fd1af2 0x1b4113853b0502 0x143c3a94d4b8936 0x203c4a583391ab7)) (q (w 0x4d41f2881914da 0x1a9445784d9074a 0x208c33b8d4b1916 0x3f467388170d62) (w 0x33e24a5c06d0936 0x74c366814114ca 0x10441408715101e 0xa0629d85470eaa)))) (q (q (q (w 0x339e113812119cd 0x352e1f283331031 0x203c0a083f51b3d 0x4d467388171a96) (w 0xf4414088af09b2 0x252c25b84b5085e 0x126c113880d19a2 0x112c208428180da)) (q (w 0x158455b8c9b17e6 0xfd62a1815b020e 0x1b9a34ac5430d29 0xcb4194830703aa) (w 0x1a543ed865b072a 0x3f41fa87c10f8a 0x24dc2a188af0502 0x2fbc3e346958936))) (q (q (w 0x150c66883d1173e 0x12d428584b7085e 0x252e140849b0d2a 0x252c3e281391b3d) (w 0x12dc49b8543115e 0x126c34a84b50a16 0x2ade0a08d9e9297 0x12dc25a850b1296)) (q (w 0x150c45789370d2a 0x82c61546958936 0x339e5f282809297 0x1b7a6a5cbf31af1) (w 0x2f8c1404d8b8fd2 0x6ac02c81a897c7 0x1f9c6c587e900b3 0xfc467882409b17))))) (q (q (q (q (w 0x366e2f4820d0b52 0xe945f086a31086 0xb8452c8d290782 0x1ae44248d8b03aa) (w 0x19dc29d88410f2a 0x4640958a450726 0x1a545f182810726 0x1b9e0c286e697c7)) (q (w 0xe4c5f3832903aa 0x1b9c46e80589b17 0x1a8c6cd87d080b3 0x30c452c8d2917c2) (w 0x16413981d505c2 0xd5c6c581190f3a 0x1f0435c83930fae 0xa045f186f30f9e))) (q (q (w 0x15242a3853b0d2a 0x12d428486771916 0xd425f1c49b19ce 0x1b9c0cd4d298c92) (w 0x352c0a286cc9b17 0x35e424d8101020e 0x362a0a2cbe30f8a 0x20ba6cdc3c105c2)) (q (w 0x1f2466283e50b5e 0x2a2c09a815509ba 0x1f8c50b82d50406 0x3b43e44cc59206) (w 0x1b9c0ce81a9006a 0x33141e08d9b05c2 0x142441289030766 0x1f140a284b50de6)))) (q (q (q (w 0xa0424d8be30fc6 0xbb405541458a76 0x362c0cb83c10886 0x2222221c6e711ba) (w 0x2dc25f1c8411222 0x21341828d7d02aa 0x235c0ea81d90d62 0x21645b84cc58652)) (q (w 0x35741a881550c5e 0x21341d88203060a 0x2f8c6628395142a 0x21660368c650de6) (w 0x1e7c47780ef11d5 0xc14676839503b2 0x222418a89030766 0x21320ecc7f71082))) (q (q (w 0x2bdc40548eb8d62 0x3b45b84af78386 0x23bc1018d5d1896 0x1ac45228387142a) (w 0x1b40ec88eb15ee 0x1a540a28be510b2 0x2f9463286f30502 0xdfc1408695028a)) (q (w 0x225a0a2c1450d2a 0xd041a1869d0752 0x18b42c4876886ff 0x1bce33b86a106c6) (w 0x126c26c89d70d41 0x114c3aa86f3156e 0x143c25b84d90d42 0x22b446888af0a2e)))))) (q (q (q (q (q (w 0x29d244bc49b0cee 0x228c45781351aee 0x76447586b90d62 0x225c140869510b2) (w 0x31920ecc14519ce 0x339c44b81d91866 0x31620ecc1450d2a 0x1b0c26c87390da6)) (q (w 0x22bc09e8bf31916 0xa8c619849b0cee 0x1b4e3e28101020e 0x20b436988970545) (w 0x51634a814503b2 0x7660a28c010501 0x315a34ac08917bd 0x82c11a46d38296))) (q (q (w 0x311c1e081710406 0x1d4a11ac3b302a2 0x7c42cc6cd0602 0x4d40a584dd0f92) (w 0x8d441281d30d2a 0x142414849d78936 0x36c36183d10966 0x275c0b8808f0f92)) (q (w 0x126c11a882503a6 0xf9c42c49d78d2a 0x1f2426e8825003e 0xa44369813502a2) (w 0x275c1bc89230a12 0x19dc6bc8c8b0eb2 0x15242a3853b0936 0x51414086950fc6)))) (q (q (q (w 0x1d4c26e429183b2 0x1b340a083010ea7 0x10c481882507a2 0x12dc08f81130f92) (w 0xa4407e8d791916 0x20b435888390cee 0x126c2a1854703b2 0x2caa148c1450502)) (q (w 0x336242cc755147a 0x2624ebc669095a 0x17a41e088c1047e 0xa8c4568a2d074a) (w 0x143c2588858847f 0x28b44918c8b0552 0x334433b88ad112e 0xa4424d84d907ca))) (q (q (w 0x1e9c11f83790546 0x19c04883df10a6 0x22bc09a817109b2 0x51414889d70936) (w 0x1f2211fc1d90502 0x4d408f811304d6 0x51433484ad115e 0x764148823f0502)) (q (w 0x3f444b88390d62 0x51614881d9047e 0x100a0ecc2a503fd 0x8fe1e884b70042) (w 0x336a135c5310da5 0x55c3cf428187a2 0x41c366429182aa 0x17cc35141018202))))) (q (q (q (q (w 0xa8e00c86d2820f 0xf9c26e80450805 0x225e24487a890b3 0x356a460c42b080d) (w 0x224ebc49b0cee 0x19f43b940098eca 0x32ba53ac3eb141e 0x2ade3338c37121a)) (q (w 0x10ac2038067035d 0x216425b80fd0016 0x5642a381450936 0x2c28b8846835f) (w 0x216425b81091152 0x150c0a283130936 0x83448b48a98a8e 0x145c4754917840e))) (q (q (w 0x126c42c84b70016 0x21040ac8547028a 0x12cc45481af0a86 0x9f418e41af8936) (w 0x42435687d690b3 0x17ac67487d09153 0x9c257bc60f0bd2 0x6a24c2cc15130a)) (q (w 0x1b7a595ca170dbe 0x6a40e286df942e 0x54453c83b31516 0x151c6b84b718a76) (w 0x275a5efc5430a92 0x1e524ebcd9f05fa 0x1a540b886d3011e 0xa6c64a4be58fce)))) (q (q (q (w 0xdec34586110b2e 0x18b419184f70ed2 0x1e54021828105fa 0x7445f2811f0226) (w 0x4d435c884906da 0x1b41e889d709ba 0x1d542a188410a76 0x151c2a486771916)) (q (w 0x126c0a28d790e16 0x6bc258850916e2 0xdec0fc862c8647 0x248c4688c51062e) (w 0x19dc645832303f3 0x15242a381450936 0xc8c2178d628647 0x2f962a181af0a8e))) (q (q (w 0x22f404f88971091 0x23c0ee84050082 0x10c26e8795008a 0x151c24d82811b3e) (w 0x40c0d783cb0a92 0x3f429d814504d6 0xc8c4268be511a2 0x2dc43f385431082)) (q (w 0xecc53c8b2a8647 0x137409a8d4b0f82 0x151c29d83d113ae 0x225e24d86771916) (w 0x225a45ec5f30c21 0x7e40a281af0646 0x19dc64585490a8e 0x6ba44bc49b028a))))))) (q (q (q (q (q (q (w 0x28c2595c89717be 0x13b426e856b008a 0x19a424d84ad1b3e 0x40c0d785470016) (w 0x1f3c46887db0a62 0x2cac44b849b1736 0x51429d85430646 0x10a42188af68017)) (q (w 0x6bc46888a90016 0x2e6c3ed85430f9e 0xc8c24d81451656 0x22f41c0400b912e) (w 0xdec345872115c2 0x19dc164891906fa 0x2e6c21787730eaa 0x2c42087c70e3e))) (q (q (w 0x514189849b0646 0x6bc2a485470a86 0x1e045b382708017 0x6a402d81850306) (w 0xecc50b834f035a 0x5443ef850914f2 0x19dc64581f9101e 0x151c29d81450936)) (q (w 0x1b400582270a92 0x2d41c7819e83f3 0x12243d2828b013e 0x101423986ad103e) (w 0x10c26e8781008a 0x14c413582811b3e 0x2f7c25a80fd0206 0x89c40b81f91046)))) (q (q (q (w 0x15240d7800b0fbe 0x126c29d85430a8e 0x29ba005c14500da 0x12cc081810b0d86) (w 0x1bcc1d541af896e 0x143c39487550e6e 0x114c15486771916 0x7e624d84d9145a)) (q (w 0x1734081810b1955 0x7e449184b518a2 0x1364516804d0552 0x126c33b88ad115e) (w 0x224a0fcc00b028a 0x1dca113c20b0d62 0x302c3fd426b8012 0x31dc26c428b838e))) (q (q (w 0x51424d88af096e 0x1ae445143238016 0x9cc39143818d62 0x364413885f30cfe) (w 0xeb41d886a70d4a 0x89c1a7828b074a 0x154c217838114ea 0x126c26c88af026a)) (q (w 0x9ce38c89d4844f 0xc8c0fc800b044d 0x22461b879a844f 0x23b406d8a3502ee) (w 0xf94274813502b2 0xc8c33484ad07a2 0x136402683df044e 0x14c600588af0936))))) (q (q (q (q (w 0x2b742858b9f17ad 0x136466883df07ca 0x14c421783d10936 0x89e0058323044e) (w 0x1e52298c1f911d6 0xe6c06d8bc91972 0x13a428584d91b3e 0x22bc29881351082)) (q (w 0x2c334849b095a 0x89c42683230a12 0xbec1d541f983f2 0x1d9439c862d0552) (w 0x1b0c33e8c431b22 0xf446cf83e517e6 0x10bc09e81390936 0x1f1c26c88af0646))) (q (q (w 0x126c0a2822703f2 0x31f445741f98016 0x126c25a8b9b0016 0x275a0fcc14503f2) (w 0x19dc64581af0a1e 0x2e4c113c49b19a2 0x126c26c804d028a 0x2c03681f9115e)) (q (w 0x1bce69684b48a63 0x13412981450a62 0x7e4457849b09b2 0x9ec0e845318016) (w 0x1c2c190831f0e3f 0xf446cf880905fa 0x12c4285849b19a2 0x1ce61d28c668e17)))) (q (q (q (w 0x2c26c870b0645 0x51424d8531102e 0x514379806d03f2 0x126c26c804d04a6) (w 0x2e00581f9115e 0xdfc1a087171b75 0xbe424d84d707ca 0x94e21583fe83f3)) (q (w 0x50436682810822 0x1b40fc84dd047e 0x514005849b0562 0x9aa0fcc5490a8e) (w 0x764353423f85f2 0x9dc3a041d9927a 0xe9c153871d0196 0x101c04181d90752))) (q (q (w 0x6d411f842b086a 0x1b5c37c86d10e1e 0xcdc36186bd0d82 0xbe403684b70216) (w 0x239411383e519a2 0x22bc0a0849b0562 0x22041c00b028a 0x20c1e882810d9a)) (q (w 0xac417c8cd107ca 0x22bc0a088e50936 0x1d62004c00b028a 0x2024288850b06ca) (w 0x30cc24d8cd10012 0x260fc800b028a 0x12cc2a385490501 0x2425a81030562)))))) (q (q (q (q (q (w 0x20e0a2800b0936 0x12d40418d9511c9 0xac417c80090966 0x2600581450936) (w 0x1a8c44583a51295 0x170c2e085c51762 0x2ec440e888a8017 0x2440d85c30b82)) (q (w 0x12da041c3cb00da 0xbdc041865f17aa 0x206c2e185c50c5a 0x24418849b00da) (w 0x211417b800a8107 0x126c2e2862d05f2 0x1b440d80830b86 0xbe46c140098012))) (q (q (w 0x1b60a8895a8017 0x20e0ab815510b9 0x16cc065c36f0b49 0x6d64b38402828b) (w 0x217a0ecc90d0b41 0x1020fcc4e7176a 0x2a62113c57f0382 0x136211fc0210052)) (q (w 0x9ae24d88af07ea 0xa9e2a186b71059 0x20ba0fcc1f91795 0x1f241868c0b0fea) (w 0x20b40a88171011e 0x7e624d8bc503f2 0xaa4191c27f01c9 0x1adc135882c866f)))) (q (q (q (w 0x3f415381f90f8a 0x7e60048d75106e 0x922135c49b14c9 0x9c417282a799e2) (w 0x214415e890d08ce 0x19241a785b31186 0xb9633283550616 0x20e21b2c5130969)) (q (w 0x20b41b2836f8d56 0x2fbc41b849b0d6e 0x27020fcc00903f2 0x53c42e436583ae) (w 0x1164221437f8296 0x20421abc39306ae 0x20421fac48f0926 0x19dc3a9442b8a9e))) (q (q (w 0x10d628785170936 0x1a540b8808f10b9 0x12ce21683fe88b3 0x14c62d1812108b1) (w 0x23422e2c0871599 0xcac07e82f7086a 0x76c32f83930652 0x1b5e63088868da3)) (q (w 0x4d409f85310fb1 0x240fc884b0da2 0x176c2db857c8a63 0x2435888a48da3) (w 0x1c2e1d08a3a8de7 0x1b5e00486f30dad 0x1f62379c9c104e1 0x229436b813f17fe))))) (q (q (q (q (w 0x7e4004884b0a62 0x1df452c86f28a63 0x91c12582ad073e 0x1b5e0a58794873f) (w 0x2ed40908bcb0d2a 0x2245b544e789ce 0x1c5e2898cfe8de7 0x1d0604780890f09)) (q (w 0x21042be851307e5 0x2ef42738a5d06f2 0x48432a85b903b6 0xbdc21a892287e7) (w 0x76c194832f06f2 0x19545e581350242 0x23c30d44358242 0x168c34a8a5d0f3e))) (q (q (w 0x10d438b812103b6 0xfce29881f907e6 0xca221acc6d0af9 0x91c15681211362) (w 0x76c2d187410496 0x14c41f9880b0b72 0x76c48a839e87e7 0x2241e48958873f)) (q (w 0x76c2d1839f011e 0x14c432a84ad0b72 0x79c123439f87e6 0x139e57088bc87e7) (w 0x1a8c03b85f3194d 0x186e3318bf88b47 0x16042be803d18d9 0x1d4e2f58bb0807b)))) (q (q (q (w 0xcba3b9c06702c9 0x1df631d863f007a 0x1df433986b709d5 0x195425685b903b6) (w 0x17121cfc39f0a62 0x174418842e385c6 0x14c60a587c88623 0x6a1f9c1cb07e5)) (q (w 0x20b22e2c5250a5e 0x7e441286b70e2e 0x241cf88371072 0x19ce09f826a83f3) (w 0x25bc10386030b3d 0x20da42fc663028a 0x1aac41b48978d6e 0x7e61cf81f90012))) (q (q (w 0x329a1cfc13f18c1 0xf744a348a9991e 0x23b60b0840691d7 0x5923f6c7ed0b41) (w 0x53c1fc491980de 0x25662f4809887f3 0x22424adc20b05c9 0x1594369496794ca)) (q (w 0x201c0ba84590ace 0x3f408487d908b3 0x51610581448da7 0x265a4b0cc1512c1) (w 0x12da4eac5eb07ca 0x18845d849d78502 0x1b5e0a786d69463 0x92c12382ad0435))))))))) (q (q (q (q (q (q (q (q (w 0x5540ab87848437 0x240c64f8458855b 0x24443815101be 0x29d650b83c09477) (w 0xecc4b0891305c2 0x54435b87f712c3 0x68c0cd4a3b9476 0x77412041a39b36)) (q (w 0x68c1df8a17040e 0x2ed42b3826b1122 0x23c09a8807023e 0x24443800906fe) (w 0x151c0a089d6959b 0x126c507826b0a92 0xefc02c49d78cee 0x16bc5ed405985c2))) (q (q (w 0x275c448820d00b2 0x10c04481770aca 0x1b4c22c811310ba 0x1ae44508acd01be) (w 0x7e440388871096 0x31fa22cca3b0012 0x19c40ee86d38ae2 0x9ac5da887f0cde)) (q (w 0x1e7c04786b5026a 0x116435b814f0296 0x50c14081ae93af 0x9ac2a485470282) (w 0x2b3633b849b141e 0x15c44a3841310bd 0x19c3d88a3d0796 0x21fc0b88bcd0d2a)))) (q (q (q (w 0x217e0fc8885159a 0xddc0d2805d17a5 0xefc1de80590dce 0x83412482e111de) (w 0x19c442f8ad902de 0x21fc3fb866f0cda 0x210435a8885159a 0x28ec22c89d70d6e)) (q (w 0x22456c405983f2 0x1adc02c817702ea 0x224202cc45913ae 0x4d40ab89d513c6) (w 0xdde00486b91142 0x16bc1a183f3133d 0x9ac448877305f2 0x42409a83771096))) (q (q (w 0x16400481f90fb2 0x145c28788fa86ef 0xdde35b837687e7 0x21fa22cc5b91251) (w 0x12b4275826b1472 0x4d4373c009110e 0x12ea1bbc05906ee 0x6a40d282ed0a9e)) (q (w 0x244c50b86df0782 0x12da3b9c3b31516 0x1b1c38081d10056 0xdf4671899f0752) (w 0x1dcc42588bb06f6 0x126c40387d90212 0x1adc0fc821d0012 0x1f3c09f86e68ee7))))) (q (q (q (q (w 0x221c3fb89611082 0x2402c83770ee6 0x16446d88a480b3 0x2ed41bf40598012) (w 0x154c25684e906ef 0x2402c87d90012 0x2294289849b1736 0x1b9e00481f900b2)) (q (w 0x22942898553185d 0x243ec86e700b2 0x144c0fc849b1736 0x1b9e02c8009114a) (w 0x86a3b9cd510bad 0x1b4e32881dd0da6 0x54435a880512c1 0x321242fc6b50fae))) (q (q (w 0x275e2a18929890a 0x217e02c86e710be 0x1b4a4f1c7171091 0x4d463046d38b72) (w 0x275c02c4a3b80b2 0x1ad402c885f13c6 0x1b4c3c2485f8dce 0x5440a7814b0e82)) (q (w 0x217c3ed86e70d6a 0x256c3fa88928da7 0x342c5c447419016 0x126c288850b1012) (w 0x5042ae895b87c2 0x121445784d903a6 0x1d0442685430936 0x126c42f88a30da6)))) (q (q (q (w 0x1b9c35a805903f2 0x202c51d89608da7 0x16437386d3139e 0x30cc42646e783f2) (w 0x1b4c4e785430dce 0x1fe202cc05903f2 0x2242369c8ef077a 0x119c67846e7918a)) (q (w 0xee61dc83588e83 0x5123fcc1511095 0x6620a2c1570cca 0x714121485f830e) (w 0xf7c4ac49618386 0x5dc0338a9892b3 0x1624f1c00906ee 0x8ec5ee4a3b8d62))) (q (q (w 0x15ec2c086970bc6 0xddc4f181770796 0x1abc4508657100e 0x22442b885af0012) (w 0x28ec44384e90fea 0x1643ec849b095a 0x150c443423b8012 0x2402c83778d62)) (q (w 0x1b7c01f89d893c7 0xf0448982e111de 0xbb435f403f8766 0x28ee0d887bb0dbf) (w 0x4fc425839b007d 0x8ec4f188af026a 0xfe004880700b2 0x241a11dc379033d)))))) (q (q (q (q (q (w 0x2b361ad89e384f6 0x16256ec90d172d 0x201202cc03f0d56 0x1612368c1c30da2) (w 0x36e426c4585839e 0x12dc2858c8695ef 0x126c2a18141096a 0x101a25bc543115e)) (q (w 0x1744b74b2b88fa 0x2d9e2438a6080bb 0x261a5b5c2b51685 0x1c4450549878362) (w 0x5925b8cb21045e 0xbe41a1899f0442 0x26525c4c109027e 0x4e41404b938212))) (q (q (w 0x2e41384b9b827a 0x1e8c0a0884a9763 0x136c1f3813512b6 0x24448849b126e) (w 0xf2c54c495b8d56 0x2aac2c1807f178b 0x195c13185e30506 0xfc41083bd12b6)) (q (w 0x221c6a288910ae2 0xddc35788a10d62 0x2f0a01fc6ab0012 0x212c25b88af01fa) (w 0xe6c01f83c10766 0x2444383770fb2 0x1aac35884ad09d2 0x23f45b78a12807f)))) (q (q (q (w 0xe5400481210e16 0x13a401f864f106e 0x12b400487d90d62 0x23bc124403f8d56) (w 0x266412144b7922a 0x32040ed836511de 0x2444c43658ae2 0x221a01fc6ab007e)) (q (w 0x1aac24d86b10fea 0x169201fc009007e 0x20c53641d983b2 0xbbc4b0464f8766) (w 0x267c38f88ba8e17 0x23f61d98dae8e3f 0x22bc54c845b1735 0x2346468850b0102))) (q (q (w 0x4fc4258a3b12d5 0xe6c4688821115e 0xddc45088870212 0xfc3558899106e) (w 0x234600486b10d5e 0x212c1828a970c9d 0x126c45388911866 0x1aac1bb83950cb6)) (q (w 0xfe00488d1007e 0x2042327c6671959 0x66c0cf81870152 0x6ee0dd82708153) (w 0x234661a82830af9 0x2e1248ac1e712b1 0xa540cb49598b56 0x256e60a87a2852b))))) (q (q (q (q (w 0x6ea4b0c15102ed 0x6ee34c85e3182a 0x17624ccc5850639 0x34f41004a13885a) (w 0xee610883b89477 0x16842cf821512dd 0x1fd44474b858c06 0x2e6e05184468feb)) (q (w 0x26ea5e1c1cd0639 0x19146bd49bb823e 0xee633383b89793 0x8b25e5cca5033d) (w 0x21442e4bd580e2 0x2e415f8cf697af 0x48c6114bdb817a 0x2f961828c6e97bf))) (q (q (w 0x1b4236bc1510dad 0x199c59146d18392 0x2fbe1808db09647 0xc423bec62f0ef9) (w 0x16bc1b243118b7e 0xade15b8bda86cb 0x33e24d5c1f71355 0xe9c58d4007800e)) (q (w 0x2fe61f38d8697b7 0x245a5ffc44d1ab1 0x195c0dd49178416 0x196c29a8b7e8377) (w 0xe861d0812f0652 0x2fba32dc6570da1 0x170c39746d18946 0xa8e08982a28e5f)))) (q (q (q (w 0x36aa0ddc38f0375 0x4841ce4b7f9552 0x2fbe2df8c88873b 0x32f2600c45d0b3d) (w 0x2ee2605c47f00f2 0x13ac51c4bb98a86 0x30be03e81689847 0x30ce31c864506b1)) (q (w 0x1842215c54d0855 0x8541e34c4784fe 0xffc605840298af 0x20ce36488329817) (w 0x85a62cc1cf0641 0x24543534c65817a 0x31b62a189370746 0x31f631d864906a5))) (q (q (w 0x17a41ac83a50d4d 0x4d42d280990c92 0x199c49b84db07be 0xaf455b4c7f8a86) (w 0x14c60a78530990f 0x27fa644c2fd0641 0x8543c0811b0952 0x27fe5c6866706b2)) (q (w 0x15aa645c13d09b5 0x12a44854c9f891e 0x234455d4cab8236 0x178c0508b85169a) (w 0x131a468c57104be 0x2aee1ed89ef0076 0x1e8c10a88d10b41 0x199c55d808310ba))))))) (q (q (q (q (q (q (w 0x234665585710a6a 0xd6434c864b16c1 0x20c42e82151866 0x13bc65588d10b32) (w 0x1eec1d985350736 0x1abc1bb88a10916 0xfc43686e90aa6 0x1aac42586670fb2)) (q (w 0xddc358888686ef 0x27f45cf43778d56 0x234603b847507f6 0x4400a85350f05) (w 0x7141aa49fd8032 0x93c2b04abb838e 0x27e44b5881e849f 0x32b63578b09170b))) (q (q (w 0x6140c98a9b01a9 0x2dc2ae81a508e6 0x14a43d68c210a86 0x142429a89fd0a6e) (w 0x17345b84193807e 0x10bc1e94529864a 0x27f66a28a990a6f 0x14a40e786bd0e86)) (q (w 0x219c414886b0a86 0x57c09c85cb0d5e 0x3086656803f0b0e 0x2dc65b882fb0641) (w 0x192c34c8b610b49 0x2bc1ac8c331266 0x15c42cc8787042a 0x2d8650186590cce)))) (q (q (q (w 0x1ee2657c2f706b1 0x71462b4cc596c2 0x1314096864b06b2 0x331454c83cb098e) (w 0x308432c8a0309de 0x154c09a815f0326 0x19a435786670362 0xddc656839b0766)) (q (w 0x1d2c4fe4193932a 0x57c29481cf17e6 0x14a64ca8543007e 0x1314096864b13fd) (w 0x13bc20383cb098e 0x19642a9815f090a 0xecc01f88130a6a 0x20ca4fec669103e))) (q (q (w 0x17cc419c35b0046 0x128c45a8321063e 0x137c46688e70092 0x207c4fe816509b6) (w 0x206c40689f90d5e 0x64e65683770326 0x211457d85cb0a51 0x32b40c9880f104a)) (q (w 0x32ba0c9c5870d0e 0xe3c18f8c150422 0x14a633383790732 0x1f2a4fec21104e1) (w 0x256a4ffc03f0a6a 0x85461988ab0bc6 0x1f041d98a030f3a 0x1f2c2a984ef0b32))))) (q (q (q (q (w 0x1f0409a8529007e 0xddc33489ff0f8a 0x1c721bbc1930f8e 0x22d42e682a910aa) (w 0xc7c0e681cf11ce 0xddc26d88cd0642 0x1f143e187d30a86 0x73c59041938326)) (q (w 0x1bd4360870d06ef 0x2aec4ad45298dee 0x4b40cf49ff8cce 0x325c0694a03813e) (w 0x6b20d0c1870342 0x218a55dc54f016e 0x205a610c03f0d62 0x117c06b4c579612))) (q (q (w 0x6da22fc0b7035a 0x205c2c385298a52 0xa640dd4cad905a 0x79c3878c330402) (w 0xb3c0e7822d0d82 0x14d4357888516e2 0xecc62b815f195a 0x220461081350272)) (q (w 0x161c40b85cb0fee 0x205c4ca8193105a 0x9d430a42018326 0x1ac41004b7184fa) (w 0x64c6db8193164e 0x161c14582e48327 0xacc12242018416 0xabe15782708517)))) (q (q (q (w 0xb965a6845d0b51 0x2c9e105866718b5 0x132c0198b070481 0xc2c4778c4b09de) (w 0xd440aa80830c96 0x199c48183b31516 0x1aac43688070416 0x240e358803f0dd2)) (q (w 0x64c48186ab1095 0x15c40ee89ee9207 0x26446189ca9843 0x22d435083a50bd2) (w 0x199c2a18c7f0c46 0x72c233828a9397 0x1924461832110a2 0x2c9a145c20b05ee))) (q (q (w 0x19241458851949a 0x321c674428b8cce 0x68604f81a09867 0x151c250867d0a01) (w 0xa2c51981648a03 0x1abc369824900ce 0x20b2519c20b0cce 0x1ac41058a331396)) (q (w 0x64c33388fd0b5e 0xc8415488329467 0x128c45a8049063e 0x136c26f88cd11ce) (w 0x20ce42281650a86 0x834032ca4d00c9 0x13143ca85710c7a 0x10141e58cab07be)))))) (q (q (q (q (q (w 0x19a42428a9909de 0x4d442085af0cb2 0x280c01f883d0a6a 0x57c3d4839b0a6a) (w 0x20cc01f883d0362 0x1abc42486b11082 0x158464d88d09067 0x21042a1883302d2)) (q (w 0x28cc41288450d62 0xee2419c1931206 0x2adc593828b02ae 0x602145c5710b5e) (w 0x1f1a27fc4ff0dda 0x64c41987c50516 0x16bc4e5428b8d5a 0xbec18f46ed8416))) (q (q (w 0xa2c37687ce91a3 0x64e41987c70326 0xe942d486491855 0x239c45a83df0bd2) (w 0xa2e33384db09be 0x22d42f48a2f09b1 0x168c5f648338d4e 0x18741f383451562)) (q (w 0x18722d1c13f1192 0x4fc64985e91a22 0x16c4132c13f04ca 0x136a2d1c5a3106a) (w 0x128c368870f09fe 0x1dc1ad8ca703fe 0x2fb44d482a100de 0x4fc17c8ce30686)))) (q (q (q (w 0x161c10e85a309ff 0x1b462518ca68b47 0x20b42a18c1f09b6 0x1dc2d183a90d62) (w 0x13fc09f8bed00de 0x168e2c38193043a 0x307c464c91511cd 0x2c4c27f490392fe)) (q (w 0x245609f82f911e6 0x2fb448a8a431019 0x168e0c985870b46 0x1b4248ac11b13e1) (w 0x310460f84db0752 0x4fc48146d1827e 0x27c62d689038a86 0x25a42f98c8f0555))) (q (q (w 0x1cb436383a911e2 0x150c2e684850706 0x150c45a8c6c9467 0x2ade02784de949b) (w 0x1f5a589c1430686 0x26a413d86af1466 0x1a1c35887cf11e6 0x168c3e282f90fa6)) (q (w 0x2cb469041938326 0x2c5432086450cea 0x17a447445a38cea 0x190661b8ce907be) (w 0xf0a33ac47f0c25 0xf5421280170036 0x82c4e548e987b6 0x114c58b4b278b62))))) (q (q (q (q (w 0x2c5e26f88e710aa 0x59a596c061069d 0x11fc52d4c3780de 0x12642508759099a) (w 0x56c28484db10aa 0x3f44b5845b1a8a 0x2a2a625c54315fe 0x1fdc62bc20b0346)) (q (w 0x15cc10a806498b7 0xf1c14887b107be 0xe44558a3f0806 0x131c32186470796) (w 0x1fdc27780811216 0x24540cf85350cce 0x205c29a839b110a 0x21041cd853518b6))) (q (q (w 0x64c07e803f10c6 0x3052032c6af0d62 0x23f40de88ab198e 0xe6c2a1820b0b46) (w 0x23b2148c6670a6a 0x131c4b584850796 0x150c40f80fd09de 0x41462545a38a6a)) (q (w 0x30545b04c4b8cb2 0x22ac26d8cc7026a 0x2d6432184990f72 0xe6c2a184ef1216) (w 0x168c62588050a6a 0x1abc35880fd0522 0x56c24c84da8523 0x3f4277896b1216)))) (q (q (q (w 0x1abc35882911092 0x10bc4a142918a86 0x35141f3861f0d7a 0x3fc0828977090a) (w 0x21ac37688130b47 0xfc0328291107a 0x25ca032c6af0326 0xa460408a9909de)) (q (w 0x315a376c13d186d 0x14d41cd87e301fa 0x20b24a1c03f1052 0x250c40686b10522) (w 0x64c07e88350a6a 0x194412803f1052 0x136c15488b480cb 0x1924a1cb1711ce))) (q (q (w 0x35cc43140658d5e 0x13c24c897f0d62 0xfc10e8ca70562 0xea417c813f0686) (w 0x734002497399c6 0x1ec5d287b0962f 0xb0c0cd822f030a 0xf040f785850a6a)) (q (w 0x205c43188810fee 0x168c4a1407b8d62 0x1ec2a18b130da2 0xe941d389730736) (w 0x3f401f8ce30686 0x3fc08282f9027e 0x1b44027897e80f7 0x168e2a1813f183e)))))))) (q (q (q (q (q (q (w 0x25ce1e082db16c9 0x64c032858700f5 0x307c55b86d080f7 0x8fc2d146d1827e) (w 0x1ac4416821d0b0e 0x1ab441645a3906a 0x168e2d185b11206 0xe941cd853512e5)) (q (w 0x150c4c38c410f4e 0xfc414813f01fa 0x168c4068d990fc6 0x1960c9806500f6) (w 0x19203dc3cb147d 0xbe458b40658d56 0x1ae244806a8b47 0x151c356c4a109b5))) (q (q (w 0x2ade0328db692e7 0x1b6635e86d9021d 0x185430985d51abd 0x17563ac8a0b08fe) (w 0x2c5e36c80270639 0x2a6406e80210db1 0xf9c24c83cb09b6 0x14244da84c9098e)) (q (w 0x3f424284ef1a8a 0x2d862a185530f96 0x1f5a61bc4a318e9 0x1f2c32c8ab716c2) (w 0x2d86032803f0326 0x4d43d083b916c9 0x12641e584db16ce 0x14d448584c70c96)))) (q (q (q (w 0x3f401f87cb0f82 0x1f0c2a984ef0a86 0xee60328193164e 0xc741bc85db1155) (w 0x1b6448580270c86 0xfc27787cb01fa 0x150c5898c370aa6 0x2d841dc87c705f2)) (q (w 0x1943e28193156e 0x324425184da8327 0x37436c43b98db2 0x64e35581928f43) (w 0x2ade1d481e91279 0x5d2593c1230325 0x64c593815109c6 0x45c093879e964f))) (q (q (w 0x199c186895e96c3 0x8b416787b09897 0x1e7c0b880670116 0x82c40b81e71896) (w 0x2214545821516c2 0x128442a85d49897 0x5446254c5789b6 0x34a593c193164e)) (q (w 0x118400b40d3815e 0x19d46184c4b886e 0x1c8a33ac5470d3e 0x2ac461b8dbd0542) (w 0x16142518141182e 0x23cc4d4827b05f2 0x2b260a18ac898b7 0x133262dc2f918b6))))) (q (q (q (q (w 0x101c3cf83cb0952 0x1ec4033808f0912 0x13da636cbcd02e2 0x7bc2698c758d92) (w 0x2c6c2e683411562 0x73c62d83a71706 0x30da63fc2f911e6 0x237465880bd14a2)) (q (w 0x29c0528cbb0db2 0x66c3cf8187003e 0xde463f819f122a 0x2b243fb8881007e) (w 0x134c27b40bd85f2 0x19fc58d83410d4a 0x2b242c286c9074e 0x87c33a44f785f2))) (q (q (w 0x305c5588c3714a3 0xc7401381cd09ee 0x205c05e8c879352 0x220432c815918da) (w 0x48c29a845b05f2 0x1a0447a8992817b 0x1fdc17688ef0f62 0x1a7c62348f58586)) (q (w 0xf9c65346758cea 0x315e61b8c5709be 0xe941bc8c670ce9 0x9041df88f498db) (w 0x29460e68a5091eb 0x2944471853511e9 0x315c636831d0396 0xea41d381e7003e)))) (q (q (q (w 0x5b41a083430f3e 0x116c05e81350296 0x220432c8587007e 0x221460880bd85f2) (w 0x315c1a5867482db 0xea41a1888108b6 0x19d617c8341074e 0x30da471c01f0d0e)) (q (w 0x168c39184a31b7a 0xc740df8817039a 0xea41d3801f11c6 0x4d40a583410f3e) (w 0x22042c380bd02da 0x2f6442812305f2 0x1a1c33a81410db1 0x1ec20b6c159007e))) (q (q (w 0x28f40f383df1b02 0xa40108b0f0806 0x10c4408c7f02da 0x220422d8c87029e) (w 0x2f434a881705f2 0x20b444288410246 0x2c9c0c985870d62 0x5b63918b1e817b)) (q (w 0x19d617c8b171351 0x6b205ec6af0179 0xcc2c148e38aca 0x294632b895891eb) (w 0xd4258bc4a70991 0x136258fc63d0c96 0x24c40d64b278c4e 0x117e05a845f034a)))))) (q (q (q (q (q (w 0x1692498c07d0f75 0x4a4196494d929a 0x31b60f889ec98af 0x27b60f883e513d9) (w 0xf1a63fc63d0999 0x4fc0b34c87884a 0xf945108af6995b 0xe9c3904a2183e2)) (q (w 0x312662486c895ef 0x22fc453833d1169 0xd2c6bf4caf96e6 0x173461b834b8db2) (w 0xbe45648543156e 0x30dc1d389989963 0x16124ccc2f91592 0x266418e8ac91602))) (q (q (w 0x266657f82f9186e 0x1b6216fc2df04e1 0x8440de4b01986e 0x33660a88a8a998b) (w 0x336e5078623114d 0x3f448889db02cd 0x30aa488c0811612 0x32c462d49db842a)) (q (w 0x26662a189990b9a 0x1f8a658c1f113ed 0x17ac6604b37966e 0x1b6094806c9983) (w 0x5c228fcca90a3d 0x1d45f94ca9810a 0x33b603a89dc99cf 0x2e1267bc543049d)))) (q (q (q (w 0xcf44734b858d5e 0x1a8415485f899f3 0x342e31188b519ff 0x5644cc839d1069) (w 0xe743d18afa873b 0x48c0cf80a30142 0x1f5c4888192873b 0x1ee4447839b073a)) (q (w 0x14242428487114e 0x136c09a8aa1074a 0x2bfc127892f0942 0x2e1435785610abe) (w 0x93e2a18687007e 0x93e12785431935 0x1e0405a82130581 0x1f7c4dd8b651536))) (q (q (w 0xe761cd819b030a 0x2b416680730191 0x1da436a871d0d92 0xe9c31687670ebe) (w 0x6ea056cc3705f2 0x2b44078bc9198a 0x4d448a839d0f4a 0x19f455084db074a)) (q (w 0x116c40d87df0942 0x27e466d8819090a 0x3514284819f0136 0xe6c09186af103e) (w 0x22d204dc3a1101a 0x136a056c39b153e 0xb0c03380ad140a 0x10cc21786151532))))) (q (w 0x17cc1f3809b0a3e 0x48c56189b50bd2 0x116c24285090736 0x1abc4fc881f1a8a) (w 0x196401f86871036 0x137 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17614035657403322143307737144580259844),(3,10847144930335655264275),(4,8120885333),(5,58829375463477),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(30,9003056067342853505173),(31,16979255381),(44,92915846799445),(46,13826056335),(47,118758464233607),(50,9335092931777203462169),(53,62127104729095),(54,74357940876775002597507225),(61,108309478973457),(65,1116993323036344440),(75,92369178460297),(76,1071984270166769830),(77,76472417160289552117194792),(78,8388993063),(84,74961518311344329976873080),(94,9335092949921024442455),(101,9076843046387410321542),(105,936828446482432135),(111,92919001432197),(114,3910984495093021786156),(121,1121523314164293729),(123,623996137740766995190386163867),(124,99517748904069),(128,1842018978516606982),(131,67077793103919),(134,981897982156111924),(136,3800452665381587591190),(162,9187519004478375534743),(182,277332120402588641210264829996),(189,14647106637931078631428),(198,9224227824150620029075),(201,1139537711398584407),(208,8301732974134400450693),(209,8117414162081753784468),(215,309517049491880686983496245254),(218,9003056067339631509512),(220,1071984270166646959),(222,8523251546599468048471),(223,972870438513442949),(224,138554573168781),(232,1315075283132653572),(233,47834259185671),(236,74357793388417197140197542),(242,810742502202318980),(252,761166616981053492),(254,88859848212345678522023959),(255,10847144907794660253702),(256,1121523313090568342),(267,819750800968704134),(268,1035923583082487942),(269,70126183859670450447646854),(275,623994323909180582197724250245),(282,846777346602246292),(283,2150158270771006059676888792612868),(285,120956212314173),(287,62128916701189),(295,9335011860383150039072),(297,51132458647620),(298,9187550532977523703905),(300,127005875388591),(302,1806001728584532012),(306,8560329629548071542809),(309,56630687997974),(311,283753167957860360),(312,102266259734690),(313,3910993502292410744876),(320,32039855016569794759639046),(325,8523220012051395698710),(328,41210611673841608228131576293617901593),(330,1067456477390913684),(337,122060555886739),(339,8560217101137689780390),(342,1135007721545826428),(343,860289795288826018),(344,391858251249393671),(345,131957436039345),(346,16040648838),(347,1108012517094187151),(349,84023517582450822507331602),(354,104465886920839),(356,391859898503315476),(361,33853833920188962826453008),(367,8892168410377017901201),(369,95119098388615),(370,609139043400997663483308130470),(385,563003834994483255),(392,37783101318059662709833774),(394,8264880003536931700788),(401,4021867623168180912174),(403,62125158744081),(404,103366241058964),(409,127005875413142),(411,33551713361930227492012084),(421,168797667967603080935804582262497131773958),(422,130306959974522),(423,104465886920854),(427,99517145038996),(434,1139537711465832610),(438,563017031214342189),(439,136901278269492),(441,105015844151461),(443,727939572700690847966047551493),(447,1116976830361927800),(448,15100510320),(450,4501446951832817950759),(455,139100905914530),(463,436896998315450393),(464,16980287669),(465,51681207705638),(476,232759024621524321824216760324),(481,887298196832829572),(482,896305396087570564),(483,950348591616016516),(484,124804368744580),(494,116561924366468),(505,309517049787042102961060036652),(506,9150598490336890331256),(507,262470492369517728866528059396),(508,1134991228871409788),(520,1837526928123871308),(522,923326993851793540),(524,990900232534524037),(525,932334193106534532),(527,32038674249289998237212676),(528,986377388634980484),(529,56630687752199),(530,119860593524899),(533,1117016417612955768),(538,73753035303672658129092740),(545,6936750483770304528516),(554,4058707082415199346758),(556,136905708208297),(557,7584014415),(559,67706856453896995165315208),(562,1580821749363753036),(572,136355549806717),(577,136355548995681),(581,508960090515251217),(582,47833319546887),(594,14351972260597132320786),(597,119860996235410),(601,59928551669828),(603,1044937379474096264),(605,113260906021007),(611,990910679573102740),(615,9261364524272049627284),(627,67077793480751),(635,2292174754797133215703933332373508),(636,32040076413530775432560667),(638,138555110064225),(639,30830818381368988665061396),(640,50583642497050),(643,9224385468831423414426),(654,2662693),(655,37480611536681379847323724),(660,16949604191293171962596845208933040134),(664,810732055700734004),(667,1459217412196442116),(695,26106183779),(703,129757942939812),(706,262460819782265591832420433926),(716,120960776315013),(718,26391030841369),(721,17614035657403322253988199937570127876),(723,56631426015279),(730,212944427136656475319624056836),(734,563017030140862524),(738,123709890871443),(739,508950742452011053),(740,14647097629632178044934),(741,391835709247488007),(742,6308732987),(746,119687825583439990414065705),(747,1639371844329504812),(748,4575283472122610548780),(755,1135039063399170220),(758,62129319985231),(759,508963388110798895),(764,13503521126143398363182),(768,131957436235982),(769,131957436039342),(774,139105000063189),(781,1121530463137759401),(782,391851654649405465),(783,43985028849689),(794,8560239617486827618436),(800,1040432130578694231),(807,8781695141205171814550),(813,139099563647088),(825,463918596079673369),(826,25389656068923175989297158),(834,138555311210682),(842,92919001415815),(845,16912310364),(854,51683154124822),(862,213856219611140),(863,12617965744),(864,216055242866692),(865,218254266122244),(866,136905037242564),(867,1751958533056086060),(868,222652312633348),(869,3318039),(870,224851335888900),(871,73753035303646265017843804),(872,30831076779902308186267652),(873,9076622340315030012066),(875,84122774044726),(876,3099161102320341663748),(877,3252501),(879,103366375317649),(880,3186967),(882,3252503),(883,9150620955552496099390),(884,139104663568468),(885,3350807),(886,47830903496711),(888,3318043),(889,118758598451335),(894,3318049),(895,3350817),(897,3219749),(898,3252517),(899,981897982156013608),(901,132506721788067),(902,3186983),(904,3252519),(905,1044931882184417416),(907,563003285574426679),(908,1769972931565568044),(909,14646976032994075500562),(910,1783483730447679532),(911,88254721026087579625398276),(912,1819512527466643500),(913,1842030525603495980),(915,1751958535203831884),(916,1769972933713313868),(917,1806001730732277836),(919,445905846972022855),(921,7231862348606625349765),(922,3187007),(924,12616982577),(927,3350847),(928,16040648841),(930,3219781),(931,3252549),(932,3318085),(934,3187015),(936,3252551),(937,62129319985239),(938,1824016129241759820),(939,14647120165776485146642),(940,1783483732595425356),(941,14757823148216879308818),(942,15052948535398095282194),(943,26643054691),(945,3911169165218134999084),(946,27381252195),(947,26374619235),(948,27112816739),(949,3219805),(951,3285359),(953,33853944816841031409844268),(954,3318109),(956,103365905195102),(957,3318111),(958,1112516665537896612),(959,80273342496875),(960,756685010740740136),(961,954843394345042004),(962,1134987379439861884),(963,1080944183911415920),(969,80273342496854),(970,819735405523927094),(973,1035908187637710950),(974,684627416702812184),(975,1008886589873487968),(976,3099161103420054618116),(977,1040435979809554582),(981,1121499673590669445),(987,37936372719621),(991,4169428084752130580505),(996,810728206269186100),(1002,6375989316),(1006,9261364524271848161428),(1008,959366238379032738),(1010,990910679572062229),(1012,105015575674934),(1013,262461424171356899302904479748),(1014,609138438975003871660058665129),(1016,1130530513351917630),(1018,8855473044874041417810),(1020,1116976830361829430),(1022,1121530462130856105),(1024,262461424171356899304313880582),(1025,99516071198856),(1028,15053020599040051159118),(1032,1117012568181407864),(1038,127006747828393),(1043,7268841412844082880644),(1049,74357461319966529617059902),(1053,9150409303414520447096),(1059,123705259687960),(1063,8560329705973257527462),(1064,74357498236005666495209609),(1065,1035926876180766772),(1066,1787980734951243780),(1067,1080990366486618164),(1068,490925348289396781),(1069,7859263343234412232836),(1070,1116972980930379896),(1071,120960977109132),(1076,441403896880578610),(1083,68725785616455),(1089,121503618965591),(1094,68725315878991),(1099,123707138703412),(1101,463901001746030614),(1103,508966136889974829),(1107,56631157776466),(1108,279805279438555332391464910852),(1109,1139548160517644476),(1110,8389378110),(1111,51682885672982),(1112,95118830026900),(1113,563009333223923780),(1114,6308913214),(1115,108313439240333),(1116,382838957635182617),(1117,382838957366747161),(1118,62129655119919),(1119,56631157776406),(1120,51132458631176),(1121,1071984270166614182),(1122,67077793439806),(1123,17593863946257),(1124,70126220356796744439488534),(1125,1013432525396541492),(1126,51682885394454),(1127,34088551882774),(1128,32989308690452),(1129,1099005867595505828),(1130,954847243776589908),(1131,135802303979668),(1132,138555176222816),(1133,16711123040),(1134,12819202210),(1135,990909030104334484),(1136,1837535725022232626),(1137,1013429225921888398),(1138,51682885673030),(1139,60479448473622),(1140,119861063303365),(1141,623995533130310265681993105540),(1142,360325355799781397),(1143,102266461036706),(1144,30239925592079),(1145,30240126828564),(1146,9003074081738141540485),(1147,67627347927078),(1148,62129319837744),(1149,32039854985043497118449708),(1150,16510279843),(1151,1098995419684708499),(1152,8892267487367984693388),(1153,8560329635047307403289),(1154,84122707058824),(1155,4575269945379467411500),(1156,84122639433780),(1157,1139529467276443796),(1158,131957435981998),(1159,262474118076930293647676858374),(1161,855784546259771542),(1162,120960574783635),(1163,76473081477272187075461174),(1164,13745371906055),(1165,62129319952446),(1166,972861642084851847),(1167,84122774044758),(1168,1099005867595169901),(1169,8389361724),(1170,9003056067342652514500),(1171,1099005867595538637),(1172,563012082338611285),(1173,12617900199),(1174,118757524570245),(1176,1116971880478351369),(1177,1008915730689867918),(1178,277332120402588647808677019694),(1179,53332153090118),(1180,121502545199184),(1181,32039670540121858879045636),(1182,34088551882790),(1183,563003286044147789),(1184,103915861745684),(1185,4132530091355816509444),(1186,32039855012066195602448388),(1187,76171329727821077353693380),(1188,76171182140357687318487176),(1189,1040435979809603753),(1190,609136625549358428167443202070),(1191,76171182117836391251017861),(1192,32989040255012),(1193,14905252968024146075666),(1194,53332153114694),(1195,1126021967399051474),(1196,1099010816069132452),(1197,1040432130780577942),(1198,75566866777478066511241399),(1199,135252212596886),(1200,118759537975432),(1201,8389492828),(1202,62128917299292),(1203,9150620954450769625110),(1204,3691388975),(1205,62128917299232),(1206,563017030879158357),(1207,13826056326),(1208,62128917282848),(1209,6107619350),(1210,62128917102600),(1211,508960088904769561),(1212,423386198426705945),(1213,30240126844950),(1214,2535581007852477025574502607257678),(1215,436896997308817433),(1216,72542264296177071177646105),(1217,563017031214809165),(1218,8191178623127905386646),(1219,436871705521209361),(1220,8892402627796626964589),(1221,563017029805252677),(1222,33853944816848729333661740),(1223,508929300297359377),(1224,1098981675453816996),(1225,62129655119889),(1226,22541666271252),(1227,495452589698629654),(1228,2515281263460796870643929548398616),(1229,12818792558),(1230,120958897053836),(1231,382836208453320729),(1232,936841640957542536),(1233,104466222489745),(1234,43985163067417),(1235,1098981675453817005),(1236,32989040254996),(1237,56628540219439),(1238,563009333223923732),(1239,38487470710809),(1240,103915996954786),(1241,563003285440069692),(1242,604181237950323938583386914886),(1243,1098977826827509908),(1244,382835108740366361),(1245,990895282383364229),(1246,9335178535359059820717),(1247,92368640614409),(1248,1139538264241578148),(1249,6308741171),(1250,391858252256043033),(1251,53332622442513),(1252,12752126013),(1253,8560329682331609342039),(1254,414379000178581529),(1255,4612122915425703338009),(1256,463893304023654407),(1257,247715573369208839),(1258,62129319895062),(1259,563012082338553941),(1260,9224227824150620070042),(1261,1040435979809603719),(1262,238708374114467845),(1263,9002984002601855647837),(1264,9002984002601855197205),(1265,4575269945379467411493),(1266,13826056359),(1267,936845491127328910),(1268,47833453846550),(1269,391851654179504150),(1270,463918594066292761),(1271,1044959372659425413),(1272,9187518933553432158233),(1273,563000534983155732),(1274,83016819294246),(1275,62129319952422),(1276,92365487071272),(1277,75566940623001156706558099),(1278,8523233532201361793186),(1279,127005875339414),(1280,14295687315),(1281,990909028627521669),(1282,84122572750871),(1283,1121531562716471449),(1284,120960977436820),(1285,14610330271413866733609),(1286,62127104729096),(1287,67077793439838),(1288,136904701427878),(1289,4575283472122811891756),(1290,103915996954748),(1291,12685000866),(1292,90712930852889),(1293,1107994922022486151),(1294,134152566751385),(1295,4095641104608263618604),(1296,463918594066391081),(1297,463901001544704022),(1298,495452588557656105),(1299,508963387439767593),(1300,51683154124870),(1301,9002983985007522160773),(1302,8389509214),(1303,9076870067985174544455),(1304,67627347927127),(1305,2515298597341798908496265521545260),(1306,118757524684933),(1307,972894630654935133),(1308,16711999704),(1309,30829600855720029130375172),(1310,62126970511368),(1311,62126970707985),(1312,8781474434586324025489),(1313,391843406902665236),(1314,103366375415977),(1315,47833453633555),(1316,120958897053844),(1317,131948912369735),(1318,8560329635047307460663),(1319,999903582626168967),(1320,1139543212715466916),(1321,68727060881502),(1322,1108016365720617126),(1323,5030646720749273548753976197185702),(1324,124807187701924),(1325,108307264380953),(1326,124806717800596),(1327,9003029029250066129060),(1328,43985028849681),(1329,1040432131183132807),(1330,56630687973398),(1331,60480052453414),(1332,1108016912255041711),(1333,62129319575569),(1334,1040435979809628310),(1335,14610384314611744284750),(1336,62129655570480),(1337,74357940935336641697374386),(1338,104465417224354),(1339,792729751416569992),(1340,122058073038998),(1341,990895283188695173),(1342,76473561092628545058742366),(1343,56630687858696),(1344,8781650092566125265041),(1345,62129319895078),(1346,1099010816069132484),(1347,74357461319984126634999870),(1348,73752444949314401467441285),(1349,12282282134),(1350,118759537975444),(1351,8389509182),(1352,1121500773102297238),(1353,56630687506451),(1354,138555109933169),(1355,1098981675319574661),(1356,62128917086216),(1357,102266460979345),(1358,1787959290313760772),(1359,12617908287),(1360,6510305342),(1361,15053052129185513554001),(1362,7822234720708013883476),(1363,2150079035656061487387155575750660),(1364,7584178224),(1365,1116994974048518160),(1366,3173083187703512612868),(1367,2287643990609495269397),(1368,47832917008403),(1369,34088551653395),(1370,68723436593188),(1371,30240126918697),(1372,45633893752854),(1373,1013423728363749521),(1374,999903580948406407),(1375,56631425687559),(1376,1139529467276443829),(1377,626471412470813042770552012880),(1378,936845489248206981),(1379,68726725271643),(1380,391843407506776071),(1381,792728651904958600),(1382,4575269946479180365861),(1383,7584178256),(1384,22542136057878),(1385,62129655570512),(1386,807167736395659412763515887655),(1387,16912310332),(1388,1008890439170834528),(1389,8389484636),(1390,9187559539624874721377),(1391,68725651243067),(1392,8187682863),(1393,6308634671),(1394,824227458198544471),(1395,277330608876325199904686833680),(1396,277330607363507519032045912080),(1397,1098981675453816980),(1398,463909248687333417),(1399,247725470584791078),(1400,117110136447129),(1401,382828510462550021),(1402,463901000940683289),(1403,14905446627756126617644),(1404,139100435644470),(1405,100063880544310),(1406,11732678730510846312494),(1407,876638),(1408,232759024621528825423844130820),(1409,67076719501344),(1410,53331616120840),(1411,108312969494662),(1412,22542136057876),(1413,53330877554705),(1414,247720521641435143),(1415,22542538678277),(1416,110016861820450415651160108),(1417,423386197420032007),(1418,12818792542),(1419,9003002020299303198868),(1420,67076719501374),(1421,7382483003),(1422,67077122302031),(1423,116011228913830),(1424,88859811120683203371794438),(1425,8892375605650314944687),(1426,119860593524822),(1427,54432134520902),(1428,14295687349),(1429,53331481886728),(1430,896320791733649543),(1431,936845489248256133),(1432,1824016129711661132),(1433,1783483733065326668),(1434,132503634845858),(1435,134153036390452),(1436,14462706768234515324934),(1437,9297978721614351212598),(1438,4501446951832817950743),(1439,12148048020),(1440,16376045731),(1441,609136625549358428175966994566),(1442,990904630581035153),(1443,936845491261546636),(1444,1085481871150817420),(1445,792713258406576263),(1446,131957436063918),(1447,17614360175956980570034520299795529732),(1448,56631426162767),(1449,98414478770258),(1450,119860996235415),(1451,95669055668379),(1452,53332622385169),(1453,100616454529047),(1454,9187451443338951557268),(1455,62125561405457),(1456,8265100695865148883040),(1457,855780146803818641),(1458,9335043388883439091857),(1459,53330877685777),(1460,12148162713),(1461,609138741206458775315741474950),(1462,118757524643975),(1463,118757524668551),(1464,62127776047141),(1465,56631157776422),(1466,6751972253422200602687),(1467,1837514832556367876),(1468,103366241132692),(1469,9003096603038974386349),(1470,626471412470925673997553410196),(1471,123314603001751481291939888),(1472,61661563169435711748235396),(1473,33539064520742),(1475,56631359103061),(1476,3210116305033915342873),(1477,84122707042437),(1478,824251100920053800),(1479,1432213407289286710),(1480,117110136520837),(1481,382835108136296470),(1482,1121523314097315975),(1483,136905171460193),(1484,423386199232012313),(1485,8707854109071898083473),(1486,62128715882575),(1487,262471701406067351385574416388),(1488,9003002018649834405957),(1489,12148162693),(1490,855787295776981137),(1491,62126970576913),(1492,62127104794641),(1493,563003285842878496),(1494,563012082338471968),(1495,52232909922324),(1496,837764099563708551),(1497,68726054076466),(1498,118758598451333),(1499,549493036112338997),(1500,1121523307318534206),(1501,990910679573217428),(1502,103366241099924),(1503,927850936927461527),(1504,9003096606887668105412),(1505,270245118056177705),(1506,108309479432200),(1507,104466155225230),(1508,138000991436894),(1509,74961518230260293016010872),(1510,761192459732680849),(1511,8302007727800557535380),(1512,72846340682231216505757705),(1513,609139043437913678975786860679),(1514,26391030841351),(1515,74959046177398833338679416),(1516,1121499673456427156),(1517,7382458423),(1518,103365905580194),(1519,84122639843412),(1520,68727060881470),(1521,8264956577926615924790),(1522,959367338091946117),(1523,120958427021460),(1524,122058542628887),(1525,9003002018649833898131),(1526,391843405828882440),(1527,309519165997522238921022537734),(1528,9003024536647971258516),(1529,1842020078028251140),(1530,1013431976446263501),(1531,1135039063399170237),(1532,262470492369517728868474404903),(1533,1085480221950484616),(1534,54432000286740),(1535,62128246104143),(1536,74357719601440902302277839),(1537,423386199231766547),(1538,184661330094096391),(1539,990910679573217476),(1540,1108001519562055830),(1541,2292174755704676207218333193486342),(1542,959366238378950809),(1543,1121523864859762841),(1544,118761551241366),(1545,499953990302744639),(1546,105015642783906),(1547,47832447107091),(1548,262474118076966323544475885574),(1549,100617462030484),(1550,73753035303675407981904021),(1551,423386197419933718),(1552,1044962121438535813),(1553,1121523315842384024),(1554,990904628299333777),(1555,1013422626436186257),(1556,563017029335531597),(1557,1040435979809603750),(1558,47834460635158),(1559,17593863929873),(1560,32039854985043497454067756),(1561,1080990916981219497),(1562,73753182904654541010337960),(1563,51682885427219),(1564,563017031214538822),(1565,3579091732649788776471),(1566,1842018980395655174),(1567,549493036447842323),(1568,423386197889835033),(1569,7382720599),(1570,20771662150582959212592493219796893702),(1571,508967235126427693),(1572,122406949338767741249798148),(1573,1076480171736342663),(1574,10773132748769539981316),(1575,1080924390957080656),(1576,563017029805056045),(1577,9150593983434970022036),(1578,262472608100405039658971807788),(1579,9002970478057132277913),(1580,238718270792957957),(1581,32039744214495517106053140),(1582,831924723608170158329017245737),(1583,1013427024415588488),(1584,53332153114646),(1585,59928753053766),(1586,7637771794018120884358),(1587,12752224305),(1588,1008890439305035872),(1589,4612109407376003186714),(1590,3800421130838347161625),(1591,959366238378991749),(1592,563012082741289047),(1593,139100503318697),(1594,279808000075240944750058061828),(1595,3136266277794537988117),(1596,68726859505751),(1597,563003285574426644),(1598,124807321936022),(1599,9113790571682171748500),(1600,12550840489),(1601,8117540287059636330629),(1602,563003286044188752),(1603,65894242622850078675615876),(1604,29139474219027),(1605,423386199231766535),(1606,53332421533776),(1607,62127776063527),(1608,1992356458997481521156),(1609,60477300727830),(1610,32040039493016630860300332),(1611,1013429776952729733),(1612,1022438075987951764),(1613,53332622811168),(1614,1121515609998917656),(1615,8302034753247350743185),(1616,131956831281231),(1617,9187559531922454118424),(1618,1116976830227726456),(1619,30829305680793252013326340),(1620,689133216293068935),(1621,139102718173331),(1622,391843406298685448),(1623,56631157776439),(1624,508963389050380329),(1625,1623493642813708484612),(1626,62129789739056),(1627,60479649800254),(1628,972870438513459335),(1629,1008926177124515936),(1630,32039854985043494433767428),(1631,495452587550883862),(1632,508963386433019926),(1633,56628540252207),(1635,130306893258900),(1636,32040076413534074370113612),(1637,18135842874295424141901830),(1638,309517049787042102961261436981),(1639,67077793480783),(1640,5839142991),(1641,1099002567046570021),(1642,68726724984891),(1643,14610298741271156154444),(1644,12282282137),(1645,62129319952471),(1646,463901001410486280),(1647,9076870067985173766183),(1648,62128782958640),(1649,391847256133115929),(1650,56631157776446),(1651,15089828488003660734473),(1652,130857387352233),(1653,68725987008574),(1654,238713322386694149),(1655,10847144917140509089798),(1656,13826056329),(1657,1787996129121157170),(1658,3911169165220282744908),(1659,53332153065504),(1660,4058707082414058299431),(1661,4095641109555126394930),(1662,463904850171043881),(1663,110621214004751794283593791),(1664,499951789131743254),(1665,120958896783493),(1666,68726724976693),(1667,1013427024415490181),(1668,382835107062530056),(1669,13503521121195059208270),(1670,14647174208971610841094),(1671,1108020211259728038),(1673,423386197419933721),(1674,3099395315889243996164),(1675,1062977070576607396),(1676,32040076400016677880995856),(1677,238717171281231877),(1678,262472003526801257100560351236),(1679,9076622340864583655447),(1681,116561924366485),(1682,463922444504588329),(1683,68726725238869),(1684,1108010315655078054),(1685,26391030824985),(1687,4501446958981254275122),(1688,8389492796),(1689,51132458410009),(1690,4169428084752600719385),(1691,53332488675408),(1692,62128917241888),(1693,2535568627544799430176281404489772),(1695,508963388580618281),(1696,495452589698506793),(1697,60480052510807),(1698,62128917282903),(1699,90712930852872),(1700,17614360175956980680733000241349074965),(1702,103907406004244),(1703,6107619398),(1705,563003286044237904),(1706,53331481591816),(1707,14646962510098753290244),(1712,262470492037476330044412796974),(1714,1787976885586771972),(1715,222657547345936),(1716,32040076255883895471611920),(1717,441397847553171506),(1718,824220861128753239),(1719,62129789599789),(1726,1107986125593870486),(1727,26391030702085),(1729,7181320242),(1730,62129655373895),(1732,15717548459150905436061700),(1733,8117414163731491078292),(1734,382836208453361669),(1735,1837536275046449228),(1737,490917101146767368),(1739,1035923583082487951),(1743,32039855025580842439712786),(1744,6308716599),(1745,9335151503864080212132),(1747,138554639351904),(1750,4575283472122610491436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613087 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d9c0b880cf0f71 0xf2c1ed88270782 0x126445a84cd074a 0x17845c040ad900a) (w 0x1a6401687870bc6 0x199c5e4817113f6 0x136c44781350ae2 0x266457d80ad114e)) (q (w 0x48c1d0819f106a 0xfc34385350736 0x2bfc35781590cb2 0x2c841658c30805b) (w 0x1e454c802b045e 0x336c25188b50d9a 0x2b63aa87150822 0x1e436186f90365))) (q (q (w 0x10bc2468a99147e 0x32625084a30a3e 0x1c6403c82cb0459 0xc9c0d941bb8d82) (w 0xcf41d381bb0dee 0xd8c31641bb986e 0x1bd43b387350756 0xb360ac81b30dee)) (q (w 0x160c2bf85710b75 0x8bc1e585cf0396 0xb3c03f8a610c2a 0xe760dd83a2864f) (w 0x1734192890902e1 0x6cc64886f70e32 0x88c0338079073a 0x2a642f982cb044a)))) (q (q (q (w 0x10cc217860f0c2a 0x4d426c83e70a3e 0x157422d80c909b6 0xfc0ac8aff090a) (w 0x6ec16642238d0e 0x19f45508c430552 0x136c1f383270446 0x116c66d80c909b2)) (q (w 0x2bfc01684850aba 0x19a432c803f0d0e 0x1abc04d8159049e 0x1bd40d9402d8a86) (w 0x1af43a1409b8e4e 0x12645d084028377 0x2e62111c8a707ca 0x2b0442482258932))) (q (q (w 0x88c44781931652 0x1f5c2a180810a6a 0xb42778659103e 0x88e2a986af0cd2) (w 0x2ca45608225101d 0x27e469a88190326 0x4bc0c942258f86 0x32452d84c4859b)) (q (w 0x32628484850932 0x131c2cf85731155 0x4bc2f4863d0c86 0x15c40c98ac31582) (w 0xe7632c87d10736 0x16ec2cc812f0c69 0xa441e584c5059a 0x13641ef839d0c3e))))) (q (q (q (q (w 0x142422d8cdb0192 0xfc3438aff0aba 0x89424286af0cb2 0x150c2a9866909de) (w 0xb6016824f0446 0xf9431381fd09bd 0x7842c140c9914e 0x89623e84108447)) (q (w 0x12843888b1d0eb1 0x2bfc45380c90c46 0x8fe11f86d8849f 0x1a5448a80df0f0d) (w 0x14d4091839b0346 0x9ec51942918cb6 0xa4411f89a911e6 0x56401f868715fe))) (q (q (w 0x2c4c01686af186e 0x37c3e4429185f2 0x1a5429a81a3122a 0x24241cd8bbd166e) (w 0xb432c803f0522 0x93c23e89b481bf 0x48c320888f07ca 0x87432c88490a6a)) (q (w 0x68e35780df005a 0x210c2d789170131 0xe6c56185e9046a 0x48c4da83df07ca) (w 0x68c242855d0a12 0x37e01680df0cb2 0x313a0bdc14102f5 0xf4a0d1c5bf0b82)))) (q (q (q (w 0x9620283ff004a 0x74206fc54301bd 0x3fc3664291804e 0xa459542cd820a) (w 0x1dc3878bed0e52 0xf941f08ca703fe 0xe843e2439d809e 0x17ac67c891a8747)) (q (w 0x1f4435787d713ee 0x37c2a183130326 0xd5a1d1c0df0746 0x12841ce4573825e) (w 0x30dc26f84db0542 0x8746208aff183e 0x150c1d1813f005a 0xe8e6b687d6873b))) (q (q (w 0x1f1c0168c730f89 0xe8a31ac0df073a 0xc4c0c987d10d5e 0x37c3e385430c6a) (w 0x13442c843a3873a 0x87412746358c4e 0x93e64d839d005a 0x93c357896b111d)) (q (w 0x93e2a180df0326 0xb2320c39d15f1 0x34e4127864118e6 0x1e541718bdc849f) (w 0x14d4501891505da 0xb43f3839b0f52 0xe8c12781b1073a 0x1abc36f87b885c7)))))) (q (q (q (q (q (w 0x93c0d8802d0736 0xb8c6b682e30746 0x1ecc1cd86de873b 0xb40c98543073a) (w 0xe8c12781b101be 0x1f42016c3a105c6 0x326c28f40df8326 0xf944d7424f8abe)) (q (w 0x4d40f3834e85c7 0xe761d989970b2e 0x15aa1d1c53b19b5 0x1a741c2464189c6) (w 0x2ae453243859926 0x1a7613a8a708cb7 0x1b5609e83ed09bd 0x265a36fc4a31805))) (q (q (w 0x165a1f6c13d07da 0x17ac3f3c997067a 0xe72488c6af110a 0xf9435788850bd6) (w 0x28c43514917805a 0x244435788850bd6 0xb41f289171082 0x1a7c4cb49118d62)) (q (w 0x4fc30e8917917e 0xb4358887e9237 0x276c3cf49119222 0x2f8c18283b30076) (w 0x4741898841062a 0xeb44ec431597c6 0x167c4f285a0875b 0x244401680bc925f)))) (q (q (q (w 0x315c5be83289333 0xcc24ecc3950cb2 0x192c34c85798af2 0x13bc26484c70c86) (w 0x14d41ca865913b2 0xc52321c9990cd2 0x3f409487cf1486 0x205c48886870c86)) (q (w 0x2f218ac02d1332 0xb43fb891106ca 0x3f4521402d862a 0xb6358802c817b) (w 0x68a18ac5030a71 0x183a0d1c895090a 0x17042c94503890a 0x23a426246438b86))) (q (q (w 0x170c2e085909223 0x276608286c29333 0x1b624f2c1e9154d 0x15aa4fbc6c314de) (w 0x327a518c54d0a46 0x10c42eb4a338a9e 0x2d442268b2694b7 0x1ff632887fc94c3)) (q (w 0x4144f28a9d0685 0x85a553c2f901fe 0x18e2d0859f00c6 0x85e414803f1055) (w 0x1e0a55cc62f1a1d 0x295a560c02d007e 0x2aa52bc3df0bd2 0xd60ce819b006a))))) (q (q (q (q (w 0x15c42d481c513f9 0x15142f886a693fb 0x2b0e2e98cca8d4f 0x20c441581f91211) (w 0x1a041c5818c83f3 0xe2e1be8bc2831b 0x27ba1dccb010771 0x136a340c1e314ba)) (q (w 0x1c7427a875f167a 0x36842f882a90622 0x19dc51688ad141e 0x134c1a04a5d8ba6) (w 0x1d7c39082ff0606 0x1d643aa810717c2 0x29742a484f31862 0x29762e984330cee))) (q (q (w 0x332257cc50d0821 0xfc41e4afb8a92 0x12241934b01907e 0x2cae2a18cda964f) (w 0x67a59ec5ad0b01 0xaf43274b51942e 0x193e12f82110f46 0x2df612a85e918f1)) (q (w 0x229a5c0cb2b10c5 0x25225c2c4a10a8e 0xb443149498066 0x7242d24b99807e) (w 0xb410b4ba1838a 0x2b7450842179056 0x2942133c267038a 0x124c5fa45db8bb6)))) (q (q (q (w 0x71400a80ca94a3 0x13cc26c40cb8392 0x10bc1294add8942 0x1196232854a84a7) (w 0x2f0e0e481c31a2d 0x16d25f1c33d117d 0x16d617c81030216 0x165a2e4c1030b91)) (q (w 0x12d20fdc1fb07d2 0x1e4a5f6c103093e 0x2fd600a80110032 0x7403384870809) (w 0x4400c8bcd02e2 0x545ef4bcd802a 0x19c1e58a7e9807 0x138c2968173098e))) (q (q (w 0x1f041f28bcc94ff 0x2f345108780979b 0x646018a7f0fee 0x12b43e080150022) (w 0xd041f289169443 0x2fd4510813505f2 0x1adc38b87f6922f 0x245c3f7803f1016)) (q (w 0x1fbc004880717ea 0x265a48bcbf5122e 0x28862f58be116b6 0x1e541d986d7069d) (w 0x540088019122e 0x2cda36bc7c1038a 0x243c949178cbe 0x1f0460687ef14ff))))))) (q (q (q (q (q (q (w 0x71c0e186d70fc6 0x2cde00a80190022 0x2cdc40386551681 0x234a36bc6d70fc6) (w 0x15f42f381c90386 0x30ac595879a91a7 0x5400881c70032 0x1e541d987f3038a)) (q (w 0x2cde00a80110032 0x181413388bf0f35 0x2d0600a80110032 0x7240e1826111a5) (w 0x16bc05687808393 0xf841f385150392 0x1fec25084df0aba 0x181434388bf09b6))) (q (q (w 0x1e0c32e84850ffe 0x445a0885d0012 0x202a056c0150032 0x2d0442e80ad1582) (w 0x2b600a80110032 0x645608267100d 0x1fea469c0150022 0x2b409f86d704ce)) (q (w 0x18b2133c605166e 0x1cbc4d482f90d12 0x2da44da87c909aa 0x143411f8bdf0cba) (w 0x1e0c2ae85090a2a 0x202c133885d0012 0x1f0436b87fb11a6 0x2b409f81430282)))) (q (q (q (w 0x440e380190c0a 0x1e4c59b8485002a 0x2b600a80190022 0x4400c85430f25) (w 0x22ca056c0ad002a 0x131a11fc3cd0ba2 0x1aa43fb42678a5a 0x199447e4689815a)) (q (w 0x1e043f989ed0f2a 0x1b5c34481c90b72 0x4430286510f36 0x32a0e4c019002a) (w 0x7260e486630b5a 0x1a260e181c71819 0x1aa61c98313122d 0x1b2425085471915))) (q (q (w 0x41408480ff0a32 0x71c61548b38eea 0x1e54469c3b3038a 0x23f600a80190022) (w 0x23f43cd83e51441 0x1a443478a5d0f2a 0x202c33b87ff038a 0x440e4885d1582)) (q (w 0x30aa47ec0150032 0x28cc21249178766 0x138c2638441116e 0x67c0cd87c1030e) (w 0x316c38e80fd154e 0x14b43ff8261156e 0x131c04888b6884b 0x300c2718c5f033e))))) (q (q (q (q (w 0x443c1852d04c2 0x260a130c0150032 0x4143688c950d3e 0x1e7467184ff0752) (w 0x1e5421287df04c2 0x1e0c33b87ff11a6 0xdec1be83790012 0x202c35487c911fa)) (q (w 0x540e4885d1582 0x2b43fb80110032 0xa8453340ad8ff6 0x2f845298983192a) (w 0xdec05682618bd6 0x1ffc33b88fd06fa 0x2b0440586a90f92 0x6400881c910ba))) (q (q (w 0x8ec34740ad802a 0x1e4a0e4c5cf0382 0x4400c8015015a 0x8ee2e8868c815b) (w 0x131211fc517047d 0xae430144258a5a 0x285a354c5a50b3e 0x16b435447ff816a)) (q (w 0x23f62f3858291a7 0x1092533c0fd146d 0x16e44a34b378ca6 0x2d6e53489fc9683) (w 0x32ea47ec1e511f9 0x108420a841b0d6e 0x2e1c5924bcd815a 0x2b421084150836)))) (q (q (q (w 0x16b44a34b87979a 0x18145c3879b0ca2 0x2c9401f83c30792 0x2b421084150836) (w 0xa0e1418a5e970f 0xf1c1e184e1166d 0x297e5c38783015a 0x2cac3cd866311a5)) (q (w 0x2c941e283c90c0a 0x105420d8a5f1976 0x1312469c0ad0842 0xf0c65d84ef1106) (w 0x2c940048783078e 0x2b421084150836 0x1a3a52fc8d310ba 0xf0259bc32519a6))) (q (q (w 0x16a436986030762 0x13fc3ca820b0cce 0xf141e486050f36 0x105420d8b250f02) (w 0xdec13080ad0842 0x19dc1b68b3706f2 0xf2429684cd01fa 0x1e0c1e383c30efe)) (q (w 0x2c9456087850012 0x2b421084150836 0x297c3ce88d310ba 0xe941a7879484c3) (w 0x2f8448d813503ce 0x283c31a8a650b2e 0x1e1433b83e50bd6 0x2c94469885d1582)))))) (q (q (q (q (q (w 0x2b421084150836 0x18d440e879a8c6b 0x9843e480ad0786 0x362130c79d0f02) (w 0xa0c00e80a10ad2 0x133409788fd164e 0xf24302852d098a 0x243c183c70786)) (q (w 0x105420d8b251582 0x217410e80ad0842 0x87404a8a5f11a6 0x2b1c26c426184c2) (w 0x197413046358942 0x106c59280090f06 0x21740568421082a 0x2f7c263426191a6))) (q (q (w 0x14242868cbb09c6 0x109627184248da7 0x23f6242853d0ab9 0x1b4c32e84251976) (w 0x243c183c70786 0x106c5928ac10f0a 0x21740568421082a 0x8a2212c26111a6)) (q (w 0x1e0418882c7191e 0x1e6c31685af06ba 0x941f284d10e5e 0x251c2c187470396) (w 0x17442a08cd70cba 0x1a44346855d0b9e 0xf0c3bf83c90c0a 0x2b043c280090f06)))) (q (q (q (w 0x108420a841b164a 0x1094469885d015a 0x2f7c46f4425890a 0xf1c1e184250a12) (w 0x106c59280090f06 0x21740568421082a 0x301a212c26111a6 0xf1c2128cbb09c6)) (q (w 0x2174004878304c2 0x105420d8b2511a6 0x14b405683c30842 0x243c184251976) (w 0x108420a841b164a 0x986469885d015a 0x982133c4e304cd 0x217456087850cee))) (q (q (w 0x105420d8b2511a6 0x1372130c0ad0842 0x82412044158c46 0x1b4e4928946884b) (w 0x234e67085f11459 0x237e0a681530f25 0x249604580850f25 0x297e044808f0f25)) (q (w 0x2d72560c0ff0d81 0x1d522bbc3290aee 0x14542b14b3787c2 0x118c0684b5d88fa) (w 0xde44a840d181b2 0x35f4185827088c7 0x1bc0258166970f 0x276607f89d8979b))))) (q (q (q (q (w 0x14cc29380d10025 0x14cc293801297eb 0x274e03789d29807 0x252a603c571109d) (w 0x12de10584b70616 0x6fa4a5c37b13c9 0x2cd435d403b8076 0x28741e08307181b)) (q (w 0x27d40b94c4f8726 0xf4a4fac0670442 0x2c5c4744c738852 0x15c459e4b178cba) (w 0x149c2644b3d8ca2 0x99e09182669917 0xc92649c39517ed 0x216a64fc27704ea))) (q (q (w 0x2dbc0bc84c90066 0x2f3a42dc52d04ce 0x123c0864bcf87aa 0x1c41f74cbb8926) (w 0x13442c68384998b 0x79c5104385997e 0xfa42014a218b2e 0x160421f8948997f)) (q (w 0xdba4a4c1dd0afa 0x392642c485190a 0x20aa669c3a70752 0x335e41b836f18f2) (w 0x161c66b86b510ad 0x28e44174cd7906e 0x20a266bc83719ae 0x1ad441b4c85990a)))) (q (q (q (w 0x33e60c381aa99c3 0x240a687c2cb0c29 0x1f14595882f0ce2 0x20dc66b84e51056) (w 0x20a2688cce1106a 0xc4433b8d1112da 0xdbc1d48ce1106a 0x25924b6c3a7106e)) (q (w 0x20dc1b7850d0a7e 0x17c42a28a2c9a23 0x25b268bc83706de 0x338441a8d171a22) (w 0xdbc675882a92db 0x25b641b896d1a23 0xad2688cd11106d 0xd441a788c302ae))) (q (q (w 0x1aa2079c66501e6 0x1f242b8894f0826 0x1994343815702aa 0x209468883a501e6) (w 0x19c4595882f12da 0x338441a8cd7190a 0x20dc1b7882b0a86 0xc2c1cb8ba481e7)) (q (w 0x1e9c079835312b6 0x20bc27287c516b2 0x20ac2a18b2b190a 0x338441a8cd70fc6) (w 0x20dc4b688250cca 0x20b2079cd11074a 0x24079c0f3112e 0x7e40b842b59056)))))))) (q (q (q (q (q (q (q (w 0x25b618780fa912f 0x2d6647485dd1509 0x321603b806f0d85 0x138c41580091051) (w 0xf043ff81aa99af 0xd043878cee8fff 0x14b44164ce18686 0x20ac00488291a6e)) (q (w 0x3446079850908e6 0x1a9268bc7470049 0x114c1ff4cff99fe 0x34862a284750d42) (w 0xffc203804907dd 0x151423a855c9a5b 0x1a3419b8a2c9a6b 0x19dc456892306b6))) (q (q (w 0x34e60468ac4866f 0x2a220fcc1f90d29 0x49c6414a89824e 0x3ce33480f29907) (w 0x2e3a086c52b0219 0x255a5c7c7550e7a 0x1d1c1e949578a4e 0x217e293885e9a7b)) (q (w 0x100a463c1b1118d 0x3526a5c40518e6 0x285c4ce4d51815e 0x43216dc2db1536) (w 0x1fc0d9410d8a46 0x3566116859d133b 0xf726adc2bd0c05 0x2b02220c0390882)))) (q (q (q (w 0x112c5304ac1820a 0x54c0a687828897 0xda414282ae94c3 0x12842518c0a850b) (w 0x41401188f2855f 0xebc5e349dd93ba 0x79c52a4bc79536 0x100c30583df045a)) (q (w 0x692305c0810c3e 0x6141ac84bb8976 0x189c0fe4a558616 0x146a0fec4df09b2) (w 0xd6228dc5210812 0x199c10881b9057a 0xc141b4832c8a43 0xda407a8a6c86d3))) (q (q (w 0x29b2078c65f01e2 0xdac1b88aeb01da 0x15c433380f10c9a 0xcc2078c65f060a) (w 0x77c2be82930232 0xc142b8821104e2 0x3d607880190cbe 0x3d418280ed06a9)) (q (w 0xa4c19840f58cce 0xda632f81df0afa 0xda413881550a41 0x15c400c80f101ea) (w 0xf407c40f1860a 0x29ca07ac65f03c6 0x107419882710956 0x15f44b7803d0bbe))))) (q (q (q (q (w 0x3e632f800d03c6 0x70c05685db1009 0x9c21b8c80b06d7 0xda419885e7071a) (w 0x16042be803d07b2 0x8541e281e301f2 0x16842cf81b9038a 0x197c18285710cce)) (q (w 0x286c42740f981e2 0xc142b88667042a 0xf0c5e086a886d3 0x199c1b483c50836) (w 0x3e4078865f0ae2 0x3d6182857101ea 0xf7c5478d1f1859 0x1fcc3f78ba106e2))) (q (q (w 0x3e42f480f5038a 0x2dea07ac3050cce 0x27bc1e140f98cbe 0xc143f043698b02) (w 0x3d406585711646 0x78c1b443718cce 0x16842cf8215078a 0x32c078865f0ae2)) (q (w 0x1e1a1c6c66701ea 0xda40f183c584c2 0x148448643698cbe 0xda410a884f00c2) (w 0x32c07883050ae2 0xdc41c6866701ea 0x2b605688048197 0x32c2cd8305122d)))) (q (q (q (w 0x40158b2081e3 0x1c9c387874307a6 0x2d6c4d840f58e52 0x199c57589b7070e) (w 0x16ac056865f060a 0x180a1b4c0f10196 0x269a1b8c685083a 0xe3632f8c151362)) (q (w 0x16a42d580ad057a 0x3c42b88667042a 0x12ae18289db0196 0x2d6a0a9c15314c5) (w 0x2a5c1c389b10722 0x12ac19980ed078a 0x197c182866706d2 0x3c406585ab015a))) (q (q (w 0x46409583c48197 0x197c0ef8da281e3 0xcce474857a8233 0xda641b80091055) (w 0x197419943919052 0x21b401f887a8667 0x12742878c6a8957 0x45c093841a8a43)) (q (w 0x148c29587068b37 0xdce18583728a47 0xc8a036c66100d9 0x11c4f5432386b6) (w 0x105c2a845db8092 0x53c65447878826 0xcb418482608fc3 0x1fbe194865f03c6)))))) (q (q (q (q (q (w 0x3152402c62b03a5 0x326c2af85610a1a 0xd046778342909f 0x258c1e784b2922f) (w 0x287c39082530d92 0x33ec18144b38bee 0x151c25984d305fe 0x17044568ab10cb6)) (q (w 0x12ca181c42307ca 0x1a7c61b88a70942 0xf942118303074e 0x116c2eb43038b82) (w 0x318a259c5c10eaa 0x196e1298963085a 0x28b426c84a10965 0x1c843918c950f1a))) (q (q (w 0x269e1548a2c8967 0x6140d549b7915a 0x286e16d80d893d7 0x2b2531c5af1841) (w 0x198447f470b8e16 0x244e1d8891291ff 0x315a1b2c36b06c9 0x4c4340436b8cc2)) (q (w 0x1a06332895e8263 0x255a0c6c3af0319 0xec41c643af894e 0x255e33389fc871b) (w 0x5b2191c5bf0645 0x3fc644416d8b82 0x29ce57f8b8e93fb 0xeb254bc21d164d)))) (q (q (q (w 0x62e3418a170316 0x14021d6c0130789 0x33d4316468382fa 0x76c21a4aeb9b06) (w 0x10d62b8865f103a 0x1e64208854719fd 0x9f44a84b219b1e 0x258a593c37d1a62)) (q (w 0x1c9c3b683110a32 0x2dee664896296b7 0x2e3e33c84f30d21 0xd02577caef0451) (w 0x6725d0c35d06b6 0x46c5f54bc18142 0xfc016886497d7 0x30b65d784649843))) (q (q (w 0x8ea228c45110ed 0x11345164877885e 0x32642c0444d889e 0x31561c788aa889f) (w 0x315e411802d1025 0x165e15082a90b2d 0x138c437800910f9 0x31ae2a988da98c7)) (q (w 0x1a02644c96f0d51 0x61c2834ca9826a 0x320447782428a0f 0x163c4734cf583b6) (w 0x318e631817899f7 0x31ac68fc0091149 0x12de61984b69abb 0x347a156c2ad0d01))))) (q (q (q (q (w 0x24ca619c8a30d6a 0xadc15e896f00c2 0x23aa6afc90d08ce 0x1aa45a18413001a) (w 0x35c66af8d638ae2 0x19442d68b970ae2 0x347c3318335095a 0x224c3028d5d1112)) (q (w 0x2d0e4b78b429ae7 0x35744448b2b1ae5 0x150c0884c339866 0x1eac1564111827e) (w 0x347c1b783050726 0x35746308888855b 0xc2c6a68ba486df 0xecc1b78ca905ee))) (q (q (w 0x122c3de8d1f1016 0x357444485430212 0x228c619884d055a 0x117c0458784855b) (w 0xd3c5d28a17041e 0x2a6c1868d5d0766 0x202c619884d0616 0x30cc4268d1f0d02)) (q (w 0x44c049817086df 0x2cf444947ab801e 0x5c401980311656 0x35744448d1f023e) (w 0x1eae3d5878498c3 0x8541a783a51771 0x213468f8b2b1126 0x2ee66ae88891866)))) (q (q (q (w 0xdbc5dc8c610f55 0x30cc42681511146 0x347c35a82ad0fb6 0xdbe0e786cc855b) (w 0xab6156889d00b1 0x6b23d5c15909d5 0x192c51547878f0e 0x5e4515c3f91512)) (q (w 0x1142ed4a8982ea 0x2ee650a89908bb7 0x4a46318a2b02e9 0x31ac45284e30cc2) (w 0x4a45444a2b9112 0x28bc4494a898cc2 0x33940f385e9126e 0xe9419f8cb7116a))) (q (q (w 0xbdc3248c4f0a86 0x19844058a1d0c7e 0x21f42728a2b0aa6 0x202c0364a2f9512) (w 0x3392036ca2f109a 0x2a261f2854316ea 0x21f403686671126 0x1b65158a2f109a)) (q (w 0x28ae43782ad10f9 0x127c140406d80da 0x28be25c84b5093a 0x2dd619481df11b9) (w 0x244c3c280530849 0x30c437582ba884b 0x18ac24e849f0822 0x58c67381688dd7))))))) (q (q (q (q (q (q (w 0x150c28683369867 0x31862a189b6989f 0x32f2631ca9b165d 0xf845824c6b8c6a) (w 0x27a64f48340960b 0xb7a1ebc3d7098d 0x107429c42df85d6 0x3f40b442eb8826)) (q (w 0x1bb637686cc9953 0x29cc67f86071a61 0x14342a1867718f2 0x2c0c3aa87970a2a) (w 0x161c19a88310ac2 0x145428685430cee 0x157c0ac81931072 0xc8c34847978a86))) (q (q (w 0x2562191c67712c6 0x57c2024cb78cba 0xc8c2ad845109be 0x1e5c2a18c61115a) (w 0x1e5e0ac81931072 0x64c2a980f31529 0x32f43cb8934997b 0x22b4191850d0a2a)) (q (w 0x20c42a18c7918c2 0x5640c988390b0e 0x20b435c88348f2f 0x24060508900997b) (w 0x15c42d78851096d 0x32f430284b78cce 0x38438d48518f2e 0x1d64575816506c6)))) (q (q (q (w 0x1a8c4c184d109ae 0x16a42f48a2d1886 0x19dc2c3883107be 0x15c40ac81931072) (w 0x196c6a780f481c3 0x362207ac081135e 0x28b42f4860b0056 0x20e4040822b0dbe)) (q (w 0x1c221b1c1590326 0x5945878c4d1ace 0x79c1b184d702ce 0x2a5c07a83e701c2) (w 0x214440680810cba 0x161c19a883108b6 0x5640c988390cce 0x3cc41b80091052))) (q (q (w 0x20ac3cb8cbd0c0a 0x45c10a87c881c3 0xecc5468a35069e 0x2441484e302a2) (w 0x20b407087c51056 0x26f207ac0f3106e 0x3cc1c843638cae 0x177c6a288348723)) (q (w 0x78426685830a12 0x8543e4812707b6 0x27ec1a9834f0c96 0x199c4568bc9074a) (w 0x20e407a882b0a86 0x20dc07087c5042e 0xe4432e857101e6 0x1f140a887e312b6))))) (q (q (q (q (w 0x110414b40e181c2 0x1a6631b869881eb 0x14542ae842d0d19 0x384572882e8e37) (w 0x3cc41b82171072 0x1ae441647979056 0xf3430f47978f2e 0x20ac429839c8fc7)) (q (w 0x384417879710ae 0xe7664b8c6281c3 0x28b23cbc47d0fc5 0x174c68747e39662) (w 0x1e461b81ba90a3 0x2c142a080250bb6 0x214461841bb87c2 0x176e24285f10a83))) (q (q (w 0x349449a84750375 0x313c456871b0bb6 0x20ac2a18c6118f2 0x20b441288310cee) (w 0xe4425680e1101a 0x3cc10b88368377 0xe440dd88388723 0x209448187c48377)) (q (w 0x227c698439181c2 0x116c38d83111862 0x22b462783a70752 0x150c4188835090a) (w 0x214e07088250cee 0x225a44fcbe316e5 0x16c41c88b0500ce 0x137c09a81bb105e)))) (q (q (q (w 0x181444f893507c2 0x19dc38d8c4f10a6 0x20c445683a918f2 0x85c41c80e1104a) (w 0x20dc416882b0a86 0x135431641bb81e6 0x3cc66b88368723 0x1dc203482d8376)) (q (w 0x225e35c81ba90a7 0x20e248cc13b1231 0x3cc41b8217842e 0x20b44848bce9073) (w 0x128426d813f0f8a 0x232c6d0842716b6 0x17cc2a988310a76 0x6ec00488290be2))) (q (q (w 0x20dc41580e1104a 0x20e444b883501e6 0x2a5c5b687a6905b 0x20a432e81f9101a) (w 0x20d407988370012 0x49c0b941f9912e 0x45c0ba41738116 0x5ce0b987c91197)) (q (w 0x49c0df8a971019 0x5cc3d388cb0f92 0x24414865d03f2 0x225c41a80f3106e) (w 0x11c463285a882e7 0x132c688810d0c7a 0x49c0df83db098e 0x17a40b98531029e)))))) (q (q (q (q (q (w 0x20a432e80e1105a 0x3cc41b882b0012 0x2fc2086c5710376 0x16bc4068a4301fa) (w 0x17a42d480990c7a 0x6ec00488290cba 0x20ac07988370ae2 0x344a0b9c0e1104a)) (q (w 0x5cc0f381f99a02 0x20ac08687c5027e 0x7e2086c0e1104a 0x2a044744173827e) (w 0x14b41d784cd1976 0x290c54b80fd0f4e 0x18e431e85af101a 0x5cc0f385a90132))) (q (q (w 0x15c408684e30f8a 0x2441485e90cba 0x2094416882b0376 0x20dc44b883501c2) (w 0x174c5bd410d81e6 0x20ac64a8c430a92 0xea451682b503f3 0x4345478983074e)) (q (w 0x154c07088251062 0x19dc44b88350376 0x20c40fc410d9072 0x260c0fcc1bb0aa6) (w 0x2a3c1d483a70cee 0x225c42b8835145a 0x4341b480e1104a 0x2baa086c83901e6)))) (q (q (q (w 0x27a45ad84d305fe 0x20ac00485470cb6 0xf7c0dd85531062 0x17cc33b8587021a) (w 0x20d407088250be2 0x3cc41b88ad112e 0x2d6c514882a875f 0x154c418865b056a)) (q (w 0x17cc08683df0376 0xe9c44b88350be2 0x38441283af0d3e 0x20d40fc8a2c8377) (w 0xe9c1d48369112e 0x209433b8983151e 0x6ec44b883501c2 0x3cc41b821701e6))) (q (q (w 0x1a8c3f3882a81e7 0x4341ef85910c42 0x225c079882f10ae 0x5d2070c0e1104a) (w 0x7a457740f3923e 0x6ee4d880e0821b 0x3820fccc8101c1 0x10bc4c54217872a)) (q (w 0xda64928170856b 0x2f945dc811d0849 0x320447786611836 0xf9448d43959016) (w 0x33d42d78893075f 0x109603687db1016 0x285408e82050f09 0xbdc195832f18de))))) (q (q (q (q (w 0x198421281e70686 0xb403687db027e 0xe54426442583b6 0xe5601681db084a) (w 0xed446e89b116f1 0xe4c0978b74884b 0x1b0c2ea45319016 0x228c4c787bc8b53)) (q (w 0x202c1e08b351536 0xc1c0e5806d0fb6 0xe4c097832d0652 0x1b641186610a62) (w 0x14c62b885ab01f1 0x19fc17f83a706cd 0x1f164028ac88f4f 0x198452c8c1d0651))) (q (q (w 0xee658983b88f93 0x201650b82db14ed 0x285a406c5271411 0x23ea411c19116c6) (w 0x41c4c64825856a 0x22b4351845711f6 0x20ae1da8a169053 0x20b645a8b9d1861)) (q (w 0x2a6c17388dd13d5 0x20be06580e085cf 0xf12418c52b07ad 0x163c4bf48358296) (w 0x4b408d83c4906f 0x215e54e8b329073 0x8aa44bca1f02d9 0x4ec2c288f302ba)))) (q (q (q (w 0x24f444d83a7026e 0x1534283489b83e2 0x22b438d8c308a0f 0xaaa45ac677164e) (w 0x23c42fb81f71356 0x277454e41f78752 0xaae4b482aa9197 0x2426016803f10d5)) (q (w 0x20d24b4c37b15bd 0x69234acc530d2a 0x30fa236c1a908da 0x14c1a7498b85fa) (w 0x2443249b180aa 0x11440b649bd90e6 0x27fc17483c093d7 0x382174c3b302a2))) (q (q (w 0x244c50b4a099652 0x2c41604a1582a2 0x9f419240b1841e 0x2922107c37d1a62) (w 0x28a616e8b35142e 0x21f4515839500d9 0x29265b480e0872b 0x21c253bcc2110e5)) (q (w 0x9cc4564adf9732 0x2c4e35a860295df 0x2cf42be83d50bcd 0x7942d685710ca2) (w 0x180c23789e69653 0xa524f3c25f169a 0xa4e458857d0526 0x30d214ac6b71081))))))))) (q (q (q (q (q (q (q (q (w 0x179c1ee857d03c6 0x84c4b78413128e 0x18c2d0859f04be 0x1840d643dd8ae2) (w 0x24346ad896f057e 0x10d62d684349163 0x2df211bc105046d 0xa545a6c5ad0ae2)) (q (w 0x2d8e41f86ab109a 0x2cb610a8b2d1729 0x2da618f80ff1995 0x27ea0a2c1450401) (w 0x15c4328866306e2 0x32c594826304be 0x179e2f38c348403 0x106a0a2c5710289))) (q (q (w 0x104c5ca894f0402 0x16b42b88b13121a 0x25ba100c6ab015a 0xaf4508841b965a) (w 0x80610082110bfe 0xdc43268b550d01 0x104c20e85e704c6 0x32c3318a691626)) (q (w 0x15c412a81450402 0xaf632885ad0d56 0x794209800d1911 0x1b1459e8947051e) (w 0x16b42b886510cc6 0xd241a381ac86e3 0x2434235846f0b4a 0xf642f3825f1626)))) (q (q (q (w 0x95406586510cc6 0x51435585ad0ae2 0x104c3278602868f 0xdc41a388eb104e) (w 0x2b42a980cb09d6 0x9540a282011472 0x19442d686ab0ae2 0x9565b186b5057a)) (q (w 0x17fc691853916a1 0xaf62208413083a 0xaf46ad841b0d51 0x2b42d685710cc6) (w 0xaf635b86ab0d6a 0x2b644b782eb033d 0x16842cf8a17042a 0xdc422082bd0372))) (q (q (w 0x15c433187cf181e 0x1ad405680cb0b5a 0x308a0dcc6b70d56 0x6e635b81b902b2) (w 0x1074131868513f5 0x8544b785e7078a 0x16842cf83d507b6 0x198c0dc820106e2)) (q (w 0x32c2d685710ca2 0x9545b186ab0d6a 0x982065cb63028a 0x1bb20a2ca03122a) (w 0x6e6619810501fe 0x2dbc0a6808b04c1 0xb12100c17502f2 0x4ac55242558766))))) (q (q (q (q (w 0xfc4e782ac8257 0xb2608482c8857b 0x23ac2098d5f0d51 0x31ec15642eb9292) (w 0xc540cb4347807e 0xd2629e86ac862b 0xdc6070812f167d 0x2cf41ea8bf70f91)) (q (w 0xf6632a85710afa 0xf5e0098c0307ad 0x5d21ecc1db07b1 0x252421a441b906a) (w 0x10d633785b30ae2 0x14e60a183e709bd 0x1f222cfc45b1861 0x1a5c5fb45e783b6))) (q (q (w 0x179c1ea857d0c2e 0x15c45cb881d03b6 0x186c27087cf0b66 0x1f322f3c7cb0ca6) (w 0x186c27087cf169a 0x64c3ed87cb0ca6 0x179e50387cd0bce 0x19442b882eb172d)) (q (w 0x34ea175c5b30cc6 0x1ad4175464d86da 0x179c35586b710c6 0xbaa2f3c5b30cc6) (w 0x181425686ab0aa6 0x1ad443c42eb8bce 0x32c17587170cdf 0x179c25686ab1456)))) (q (q (q (w 0x1b1635b887085d7 0x1bb635b86b51109 0x104c3548d5f0fd9 0x19442b8894911d6) (w 0x198c37686050d6e 0xbac2f384ad0d56 0x12c2da42eb8b66 0x1fb63608b388bcf)) (q (w 0xbe41a085e7067d 0x1ad46b883dc867f 0x198c32885710b5a 0x1a1c17580cb066a) (w 0x29bc51743dd895a 0x2edc3b2875f187a 0xf7635b83dc8bcf 0x1adc3e78a0710c5))) (q (q (w 0x236c33183dd0b5a 0x20761be894a87bb 0x1aac4374835863a 0x28aa486ca3909ca) (w 0x243648684ad0d56 0x16b45cb86b51ae1 0xcd433186510ae2 0xf7427286870aa6)) (q (w 0x28e448680cb05d6 0x1f6c5a683dc85d7 0x20721eec2eb0d56 0x1f32486c1030216) (w 0x322a175c2eb07ba 0xafc06a43dd894e 0x321a4a5c2b30c06 0x12fc2bc494f8026)))))) (q (q (q (q (q (w 0x5c1d644bf8c96 0x14bc2e28525075b 0xeb600d83ac8a4b 0x18a297c4810821) (w 0x2532031c5a11256 0xcd42b980631abe 0x198c1c9813f015a 0xbdc06582eb0d6a)) (q (w 0x4bc1c9832d0c92 0x18e2d680e10caa 0x15ce2d28d5f0b41 0x38435a83d91471) (w 0x28e43d582ea87b3 0x1adc43880630af3 0x18c2a9857880c7 0x14fc188860e8af3))) (q (q (w 0x2f6c51683a90a8a 0x21e433b84850d46 0x1aac2f4857900da 0x18c065821d172e) (w 0x1b640a80e10d6a 0x1aac35a84351471 0x16cc35583d901c2 0xbac031890300da)) (q (w 0x2cc2031c5ad0196 0x5c4a7406d8ba2 0x2bcc0808d5687b3 0x298c5a14435961a) (w 0xa9a2bcc571001a 0x180c15986a90572 0xbe441a8342854f 0x15f430b89488573)))) (q (q (q (w 0x20522d9c65103ba 0x24522e2c2eb15a2 0x2d0450b87930982 0x15cc20985ff041a) (w 0x1ad42d982a709d6 0xbac0ac86630c36 0x15c432887f30d56 0x1adc4388b970b5a)) (q (w 0x11ac4cd81ac854f 0x1aac43e86770bd2 0x2dac02d85c5026a 0x21c45cb85ad054e) (w 0x32c19a85710d6e 0x2dac1098b130cc6 0x21c45cb85ad054e 0x32c19a85710d6e))) (q (q (w 0x1ad42b942138cc6 0x16b42b886630426 0xb9c4f342138d6e 0x357c6b18bd31652) (w 0x2dac00680af0d6a 0x198c0d887af054e 0xc4c17580cb066a 0x19443f986ab00c6)) (q (w 0x21c45cb85ad0ae2 0x205a109c2130d6e 0x2a9c52142a78d6e 0x4fc1a181e90e3a) (w 0xe9c67142e785f2 0x17161f38d4a8b67 0xbe41c585b305cd 0x140c35b88808b67))))) (q (q (q (q (w 0x32c2d985bf0b82 0x16ce031821305d6 0xbac10989f10195 0x46c14984428427) (w 0xf142548a1701ee 0x13ac2b9820d040e 0x198c30d86b71292 0x18c1898159066a)) (q (w 0x2b406582eb0d56 0xa9c2d685710ca2 0x18e30285b30426 0x2362056c51915b5) (w 0x18e35580630426 0x32e1be88590d1d 0x3de17c838b05cd 0xe2c4d48aa70e39))) (q (q (w 0x18c37642a785f2 0x14b45f540638426 0xb9e0a88b8a8427 0x2442175c39301c1) (w 0x2cac40a44438a46 0x1adc40b80631032 0x922d6c6b5103e 0x22ec07045b38ba2)) (q (w 0x1f0a1c9c3790726 0x4140b246038246 0x18c43ee461780ee 0x194600488148c37) (w 0x198e22685450ab9 0x203442f83970155 0xe1448d46ed882e 0xe1609f85eb141e)))) (q (q (q (w 0x260c2a483a916b5 0x310c5168a8f17b6 0x2b8c30947ab8cee 0x61c0d247dd8be6) (w 0x19463288812906b 0x1554394878f19fd 0x2462b455588ea 0xfec5238c6a90b3)) (q (w 0x322488c07700de 0x32639489350e1e 0x38248dc67b1315 0xf54263412f825e) (w 0x484070492b8a66 0x252654880e08243 0x32a184c30901c1 0x2a4c642494d8c56))) (q (q (w 0x28c3ef8b50929f 0x67414281a49337 0x35402982df030a 0x46c3c080af01a6) (w 0x1f7c5a4899b025a 0x19745ac40d38146 0x138c093883081ab 0xa1635c881e833b)) (q (w 0x101443b83e71a29 0xb7e33b8489174e 0x1bdc3a285c51581 0x3fc14282df036e) (w 0x242a98165020a 0x104216fc5ad1042 0x26dc2f985471306 0x1c240e88ab50e42))))))) (q (q (q (q (q (q (w 0x4f409c8bf30d92 0x6da384c67706da 0x184c39484890dee 0x17cc57085471306) (w 0x1d1633b845b136e 0x22b426b865b1929 0x1e0612e873b0756 0xdec66a82fb1585)) (q (w 0x1dc0b487450f02 0x19dc22d836d0e12 0x1d1609e8139027e 0x29b40f38a831031) (w 0x4143a24781869e 0xecc3c080e10e12 0x206c09a813f101e 0x291c68e470988b6))) (q (q (w 0x184a3a2c65b09be 0x2da2418c5f315c2 0xdb41bd887785f6 0x604075499b8cee) (w 0x151c26882fd01fe 0x1c8442a86c30de2 0xfec418899b0e3a 0x1bc33b836d0e8a)) (q (w 0xb443340eb88b6 0x1ac456f4181913a 0x1edc165882c90ab 0x1b0c03c8a99079e) (w 0x2642d5886b0baa 0xf7c22985e903ce 0x137c1a488e7183e 0x1a1c0c0802d09b6)))) (q (q (q (w 0x368461b85390012 0xcf4550482d8a86 0xb1c165822b11f6 0x2a641e787b70056) (w 0x24343818100f2 0xf3e22d85431b42 0x282c550833d1ab1 0xf3c0bd86f90baa)) (q (w 0x1a1c0c0845b12d6 0xf3e2a18da10012 0xf3c3dbc6af10d5 0x240168855105a) (w 0x235465c8bde879f 0x64c3578bb50d2a 0x2154334855309d2 0xb434383cf10b2))) (q (q (w 0xf3c42c83650012 0x9f453843658d0e 0x181c6978024879f 0x1a44346874706ba) (w 0x1d5466487590ed2 0x17ac22d8547192a 0x2d6a34ac6770be6 0x21422edc5f30bb6)) (q (w 0x20b647d8b5b090a 0x227615a847f080d 0x17cc41682510d29 0x1a562a3854308b6) (w 0xabc57580e709b9 0xfec1fe86c30b2e 0x41c41885d51306 0x116c33b82570be6))))) (q (q (q (q (w 0x220212bc07900e2 0x68c239853b0c82 0x1f4c4338acf15fe 0x262a157c0810c0a) (w 0x343c07287230eca 0x1b0c4c1847f0bd6 0x142415785d5105a 0x95c1888d3112c6)) (q (w 0x1e4038845b0cee 0x1b240738cf284af 0xfec42887210e3a 0x136466d89b709b6) (w 0x95c20784a10a8e 0x39e03c80710cee 0xde4296841904cd 0x3ca12bc1270d22))) (q (q (w 0x14b4133819f0072 0x2e3c1bc84e30246 0xabe358854710fa 0x3820eac1d501c1) (w 0xcac0704419943a 0xcbe19780e08657 0x382196c32d01c1 0x4a40704387870e)) (q (w 0xcc619880e08253 0x4ca194c32901c1 0x197c07041338626 0x45608a80e089b3) (w 0x38208ec11d01c1 0x19540704125824a 0x195633080e08c83 0x382182c30501c1)))) (q (q (q (w 0x76c0704307860e 0x77e0ef80e083b7 0x7920f1c1e301c1 0x296407041e58626) (w 0x19864c880e08cbf 0x382416cbbd01c1 0x2f9c07048d597b2 0x273e5d180e09323)) (q (w 0x3824f3caf101c1 0x235c07049f1948a 0xd5e1ab80e091af 0x3823bec77d01c1) (w 0xdac07043a18742 0x196189806486d7 0x38206fc31301bd 0x1a2407041318262))) (q (q (w 0x64e18981928d13 0x382189c80301c1 0x324c07045778aee 0x23fe47f80e09007) (w 0x3821c6c38d01c1 0x3c407040f981f2 0x1fbe3f780e081e3 0x382508cb9101c1)) (q (w 0xe5407041198232 0x109621280e0872b 0x3823e4c7c901c1 0x14c4070412b8256) (w 0x12fe25f80e08a63 0x5c2070c78101c1 0x18c432478191be 0x2444d04a1d90da)))))) (q (q (q (q (q (w 0x28e6167822e9343 0x27c2522c13b1809 0xbac4164a4785d6 0x17ac5ed482d8242) (w 0x18b4380856f0d8e 0xa6408584af03a2 0x285c4d489510d22 0x2c9c33b82f906f2)) (q (w 0x1c9c3ea8a5294b3 0x145c31687010ade 0x12bc25881d10a1e 0x26a44a886910216) (w 0x19dc17c821d10ea 0x183a085c83f164e 0x3334345844d0be2 0x362a531c8750fab))) (q (q (w 0xb8408f8bb50ace 0x233c1d283c1123e 0x1bca534c7f3026a 0x6940d480bf0aca) (w 0x23bc16a818508da 0x20a205fc3c11346 0x22b419f8829975e 0x56443a80bf074a)) (q (w 0x29a45158b270cee 0x218441686b10fe6 0x298c4b185d1107e 0x20b452c810b06f6) (w 0x1ac4515883f043a 0x2fe43a87f310c2 0x2fc085c6b910f1 0x2f8409d890e817f)))) (q (q (q (w 0x19dc467893d020e 0x31447c8916905b 0x5940db80690186 0x1f5425c406982c6) (w 0x1c440348a9d0056 0xea4363871d0dea 0x154c35c8879105a 0xbe4084821d10ea)) (q (w 0x28ac45d837d06f6 0x2fc3e6899f0d62 0xd5a034c861107e 0x197c2c140c381fa) (w 0x173c1e584d903b6 0x1192062c9630972 0x19dc35188ad08ae 0xf040fc88ee86af))) (q (q (w 0x143c28b8357074a 0x1a40618393018a 0x21d42a980bf0f9a 0x20fc3588a2b0fe6) (w 0x263c0db406990c2 0x53c3f740bf886a 0x2fc3e681210626 0x1a3c13d822f00ce)) (q (w 0x1cac18884110df6 0xb0c4698c3114de 0x154c35c83c110f2 0x19dc034881510ea) (w 0xea41d285170a1e 0x28ac175883f074e 0x2eda05fc8610d62 0x1a2c3b289a9095e))))) (q (q (q (q (w 0x21e42f88ccf144a 0xfcc39184510d72 0xea41d380bf164e 0x1a440a883f10ea) (w 0x21843588a2b0cee 0x154c287851706ae 0x21843588a2b10ea 0x9fc43a8cd2817f)) (q (w 0x19dc05f869112c6 0x30e41f86b11456 0x24342e480450685 0x1c42c2404585f2) (w 0x11425a88f3093e 0x1012022c6770d22 0x1bac062c44d08a2 0x8aa0fcc31b096a))) (q (q (w 0x592189c8f3121a 0xc6c0fc8357953a 0x30c0228313039e 0x21d41d483a70e3a) (w 0x19dc348827f107e 0x42c2e88069102a 0x28ac43080bf12c6 0x243441440458d62)) (q (w 0x9fc33b893d06f6 0x21d407240c3915a 0x24ec63a41f984fe 0x2fbc2f88d7f01ba) (w 0x2e841ae8b8303de 0x18242f880c303f2 0x11435188ad020e 0x1a444b1810b0ba2)))) (q (q (q (w 0x28ac43a8677017e 0x2054430883f0d62 0x30b4529404580d2 0xd4c31b828280d3) (w 0x199c4ad83970782 0x17a430583cb0ae2 0x30b44568a2d074a 0x4d403488730cce)) (q (w 0x1fcc43a85531726 0x2184084823f008a 0x21ca05fc6b11456 0x2fc40a84b700d2) (w 0x181402288750aa6 0x1ac45158109047e 0x27243f5406990c2 0xb0c1e8806f074a))) (q (q (w 0xffc4188405151e 0x113422885f111a6 0x21d433b820f00d2 0x218408486b11456) (w 0x79c52b857e80d3 0x173c30984050c66 0x2a5c11683cb0396 0x28f451c89930912)) (q (w 0x181433482cf00fe 0x337c20240bf843a 0x47c39940c3845a 0x237c482879283f3) (w 0x160c31b815303f2 0xf2c0d741f98ae2 0x19c038893b03f2 0x181c43985710186)))))))) (q (q (q (q (q (q (w 0x173c43a85e90bd6 0x6ba0fcc1cf0396 0x6be03883fd1276 0x237c4928a9b1589) (w 0xd441a7830d0616 0x11cc0d7822d03ce 0x7e45478613074a 0x8fc3f98875039e)) (q (w 0x17ac60c41f991a6 0x1e40d788310c26 0x2ad4114822f008e 0x22f432641af8cee) (w 0x234c0d781f91a4e 0x1ebc33b836d066a 0x7e643a823f017e 0x19dc6938ccf0c99))) (q (q (w 0x285c0a88a788507 0x2a3c29d83a50782 0x2b841418609145a 0x8fc3f988750586) (w 0x248453843138cee 0x199c0e588730b76 0x7e40d7862f0c76 0xdb43e6831311a6)) (q (w 0xcd443a866900d2 0x218411f8605008a 0x1ac4515821d0cee 0xcac50c87cc835f) (w 0xc1426c82eb1492 0xbac1e041f9808a 0xe340fc83138586 0x6be02287f3035e)))) (q (q (q (w 0x1140d78a471029 0xe9450a83c083f3 0x2b841418609151e 0x19dc3f988750586) (w 0xf040ca87808507 0x268417680911a72 0xe9423984890f5e 0xa0c2f58be10c26)) (q (w 0x1a43e684b710e6 0x8fc0d7881503f2 0x1143588a2b10c2 0x73419240458c0a) (w 0x55c0aa879280d3 0x116022810a832b 0x6be29385330759 0x31620fcc3a70b09))) (q (q (w 0x17c2cd423f820a 0x95a02fc175069e 0x49c62f8c830a12 0x1fcc022805f11be) (w 0x17e358887d0cee 0x21c402f86c510f5 0x79c2b882e484af 0x1ebc03f82cf045a)) (q (w 0x199c296856b091e 0x22b42f5853b10e6 0x1142718815151e 0xec41d2810b0c0a) (w 0x1adc43d86b110fa 0x1142718257096e 0x42c2f588730c0a 0x48c1ee425790e2))))) (q (q (q (q (w 0x21d45ad8427164a 0x17c443884e3095a 0x25f434842838be6 0x95c141837b1a0a) (w 0x19742f884ad10ea 0x19dc2f58873105e 0x1ac443e80450216 0x237c604425790e2)) (q (w 0xeb4474819d098a 0xabc45683a500be 0x1974296825709e2 0x21f4302804509c6) (w 0x17ac43986670d62 0x358202fc8710216 0x1844563835b15c2 0x28b45478d31199e))) (q (q (w 0x1e4a085c6771306 0x6b451a811700a2 0x138c0a88961151a 0x2a3c51683a50a76) (w 0x114358887d00be 0x1adc43d405f90e2 0x17e438805f033b 0x95e50e803f10e5)) (q (w 0x240a141c4e310b5 0x21841d788650b62 0x16ac48142af9026 0x4fc60f81f110ca) (w 0xabe15788610a86 0xb9660f88c909bd 0xabe15786b910c5 0x9941aec69f05c9)))) (q (q (q (w 0x1eaa1c9c5af027e 0x12842ed43b198f2 0x1a5462084db1b42 0x4fc33b8081113a) (w 0xe4c40983b10be2 0xe1443288670762 0x21aa1c2c8610cee 0x2a3a157c385055e)) (q (w 0x9e469843859862 0x8a60e6837d0452 0x56c3618c9b0eb1 0x1ac45cc4279820a) (w 0x21f435888708727 0x184c5ff8a1287bb 0xe041ee8c430c22 0xe061ee83931112))) (q (q (w 0xe02156c03f0559 0xa76126829d0552 0xe0636186f9036d 0xe4e317863f065d) (w 0x5d40bb81131249 0x10d6652817087fb 0x98c3dd8aab1595 0x12be0e68d9284c7)) (q (w 0x12de3348a9710f1 0xe9c15a872316ed 0x21f41c58677156e 0x12b417c88750d5e) (w 0x16165b3865d096e 0x213a2cdc4330bad 0x11443845c99662 0x8ba2edc4ad0a26)))))) (q (q (q (q (q (w 0x2f72304c2cf00fe 0x1fcc304887905ba 0xb7609483290396 0x9c416e87e10f5d) (w 0x78c0ef83070f26 0x1fcc194832d11fe 0x279c40a81290cba 0x16143d7412985d6)) (q (w 0x205409a8925119e 0x20fc0df817502f2 0x3e00f800f151a 0x4a4007826710e1) (w 0x160a007c0f307b6 0x183c0bc85cf0062 0x21e42f58871090a 0x18c35a88730d6e))) (q (q (w 0x132c323800f10f6 0x3e32e80f307b6 0x297a079c6b110f9 0xeec0b88353061a) (w 0x1c4a11ac151046a 0x19c44898b8705c2 0x1fcc11a816f02d6 0x5be43d87fd10f6)) (q (w 0x14fc2a28c3117c1 0x2b4c52985d30ba2 0x21d435a8879090a 0x674438806310e6) (w 0x5be0b7883f10f6 0x5bc11ac6ab10f9 0x44c52f416f90f6 0x21ec336817702ea)))) (q (q (q (w 0xec10d42dd82de 0x52c48f814f14be 0x19b4332806305ba 0xee0b7887b0cd6) (w 0x21ea0b7c6ab10f5 0x48c007421b8cde 0x21ec0ac8861193a 0x28b40368962801f)) (q (w 0x3c289838b0e42 0x17ac67e8cc3074e 0x21d417c86ab10fa 0x205410d819d10e2) (w 0x21ec03188730076 0x29e46cb81ac801f 0x14ec1d98151069e 0x18c4398a5300db))) (q (q (w 0x8d410d887b0076 0x1094527403b90f6 0x9c4529891f0a76 0x1fcc3f781e303be) (w 0xc1c10d806310e6 0xca443d86410832 0x5bc43e82eb0242 0x3e01d883f001e)) (q (w 0xee15282a91279 0x2dba0b7c2c70c26 0x78c3c9819d89d2 0x106417583090652) (w 0x11426c86690242 0x3412094c00f0252 0x17ba10dc2510b36 0x6c43d742a5858e))))) (q (q (q (q (w 0x12a425383d88553 0x11442c7893485bb 0x344c4bf8aff11ce 0x258c1d485150a1a) (w 0xf6609f854319d6 0x344c4bf8cfb0da1 0x414265c543027e 0x166e1c6834e8b0b)) (q (w 0x207a2f7c54311cd 0x284435c8b8d01c2 0x3863ef8305071a 0x9942a48b8f1861) (w 0x206440f85ab05ca 0x203c09f83af14ba 0x19dc348843301c2 0x12b462b881b1a62))) (q (q (w 0x14b45194265902e 0x28f40338c5e8c17 0x183e09182670796 0x1c245d387e502c9) (w 0x207c30787c3137e 0x205442c85530d72 0x182e296860b0f4a 0x131c21b82dd1775)) (q (w 0x1a7c5588ca6886f 0x203c3d586d102e6 0x3ac3a283e501c2 0x1c240b2807700de) (w 0x116c2a984ad1036 0x19dc35c881f1062 0x3f4239881510b2 0x182c29184370c06)))) (q (q (w 0x148c58b84c681c3 0x1c2426d44378c16 0x48c2b587c30a76 0x197422184990aa6) (w 0x207c3058523082e 0x38440a88590d72 0x28c41d64437886e 0x38435c860b086e)) (w 0x1c3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,17614035657403322143307737144580259844),(3,10847144930335655264275),(4,8120885333),(5,58829375463477),(7,10268639318),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(18,1459212464125739078),(22,139102516093015),(26,8117486230121823289488),(29,61026586763311),(30,9003056067342853505173),(31,16979255381),(34,123709286195286),(44,92915846799445),(46,13826056335),(47,100615582384214),(49,2040039),(50,9335092916379678318617),(52,270245117720600596),(53,62127104729095),(54,1035928530884698207),(61,108309478973457),(65,1116993323036344440),(75,92369178460297),(76,1071984270166769830),(77,32039854985043495440547856),(78,8388993063),(84,74961518311344329976873080),(86,105181158474429108314603596),(88,71938096854073946101915783),(94,671084176925335577),(95,1107952036370259985),(97,609138438938087785239549386760),(98,8389255176),(100,152464945569190125257832107003021114064936),(101,563017027187785773),(104,932341889620869256),(105,596753597714881933939966091304),(106,8892371094902989766861),(111,9334737104521325355032),(112,8302007727798073892904),(114,3910984495093021786156),(115,37783101218977171030482953),(117,20771479608894107573492157363119005700),(120,131951395651636),(121,15100510294),(122,71334445664062866655125668),(123,309517049565559564241887109145),(124,1085495068713132084),(128,1842018978516606982),(131,67077793103919),(133,563012083211141226),(134,247725470450524196),(136,3800466176180469702681),(138,84122639949876),(140,1139534963693428788),(142,117107988783156),(144,10268876852),(146,84122639835188),(148,10268360756),(149,954845043612090420),(151,14295408692),(152,127557644099636),(153,7822104116319625445429),(162,8117526762516657520753),(169,1040432131183157383),(182,33854018585804027250196524),(183,4169324478868675223593),(185,499947391085232153),(189,1787976884513071108),(192,558512881428783188),(197,986391135013683362),(198,139100771729555),(201,1139537709519003701),(202,100615448461398),(206,9150593983434970005639),(208,8301732974134400450693),(209,16107004001),(215,131956228137166),(218,9003056067339631509512),(220,15089828494601804316697),(221,103915527094324),(222,8523251546599468048471),(223,972870438513442949),(224,138554573168781),(228,76171182140351086490263674),(232,1315075283132653572),(233,47834259185671),(234,95119098552372),(236,74357793388417197140197542),(237,11342749748),(239,11611185204),(241,11074052148),(242,774711505958502453),(251,56628540227631),(252,262462330939540110118888816646),(253,60480052191239),(254,88859848194340626935234600),(255,10847144907794660253702),(256,7969817682696907923569),(263,68723033874452),(265,1099002018633785491),(267,16980090932),(268,1035923583082487942),(269,13429792697192867651637),(273,9003074081740289319045),(274,15053020599039849799758),(275,623994323909180582197724250245),(276,562979093499682854),(282,16711123030),(283,262470492037476325644151463942),(285,563017031214661709),(287,238718270792998917),(295,307041169856085833996399394848),(297,6241755206),(298,12282282119),(299,1139537163789992038),(300,127005875388591),(302,1806001728584532012),(304,80273342496881),(305,9150364261369926058000),(306,35394103132197305533431577137320886297),(307,123709353918617),(309,56630687997974),(311,283753167957860360),(312,102266259734690),(313,3910993502292410744876),(316,144295842370696156139767130471917680738310),(320,32039855016569794759639046),(321,9003024534995280797844),(322,123706333331496),(325,8523220012051395698710),(328,1315075283132653589),(329,9003056067340236177556),(330,136901412257846),(334,558512880690389039),(337,122060555886739),(338,508963388110790697),(339,2535563661880814667870792604524569),(340,648571678426931225),(341,4058562949632722518030),(342,8322211925),(343,954831846116876313),(344,391858251249393671),(345,131957436039345),(346,68727664648261),(347,1108012517094187151),(348,2535563660369472862852026797801476),(349,84023517582450822507331602),(350,436896998315434009),(354,104465886920839),(356,391859900382388246),(358,1842001386330562566),(361,33853833920188962826453008),(365,990889235673391244),(366,117112150016204),(367,37387945135775478319507517559858708488),(369,463918594938707993),(370,8560329633398039961622),(371,100615582785669),(372,1085494516407263385),(373,1548340),(385,4612185974616713781292),(386,12282388532),(387,12550823988),(388,12013690932),(392,37783101318059662709833774),(393,12751110193),(394,623989487800145833646370226316),(401,563000535184474158),(403,614092012815738930975381725201),(404,103365100077108),(405,1098981675118133300),(406,1098981675118002228),(407,1098976176620339252),(408,9002857882567748780084),(409,8707908162163903733966),(411,563008233846571060),(415,25995041347460474903658517),(419,53332153114644),(420,53332421566486),(421,168797667967603080935804582262497131773958),(422,130306959974522),(423,104465886920854),(427,14646962506250126950404),(430,70126220433357937568047126),(433,1139548159443697837),(434,1139537707438628919),(436,5645379307872887906390),(437,959370086669557812),(438,563017031214342189),(439,15089675365617135403014),(440,14295531572),(441,860288146155643045),(443,727939572700690847966047551493),(447,1116976830361927800),(448,3541923490836615577604),(450,309518259192499581506027970604),(451,12685107252),(453,562979093835259945),(454,105015642701876),(455,139100905914530),(456,4501446954582133850135),(457,135800693096500),(458,138546787590196),(462,68010120971497629306437765),(463,436896998315450393),(464,16980287540),(465,122603130642519),(470,131956026753228),(471,56630687752217),(472,37783101322572059034419255),(476,232759024621528839717696741380),(481,887298196832829572),(482,131951194325124),(483,950348591616016516),(484,124804368744580),(487,508963385963290661),(491,8043753310768690528389),(492,37783064420071764558012441),(494,8322285654),(502,495452589698260999),(505,309517049787042102961060036652),(506,9150598490336890331256),(507,262470492369517728866528059396),(508,1134991228871409788),(510,972861642219069526),(520,1837526928123871308),(522,67625804152854),(524,134152365219892),(525,8855410017022669537412),(527,32038674249289998237212676),(528,986377388634980484),(529,56630687752199),(530,105014233301044),(533,1117016417612955768),(538,9150274193775425273976),(544,14228693133),(549,56630687965263),(550,8389271631),(551,73753035276651610053574804),(552,8389255239),(554,4058707082415199346758),(556,136905708208297),(557,7584014415),(559,67706856453896995165315208),(561,103907540246564),(562,32040076422541273759072332),(566,113812205420694),(572,136355549806717),(577,136355548995681),(581,508960090515251217),(582,47833319546887),(594,14351972260597132320786),(597,139104865648760),(599,490921499461754888),(601,2535571103424767311461891491348524),(603,9003092038407055286289),(605,7600914334117092573328),(607,73753219712566050313175092),(611,990910679573102740),(613,3579060193706488569860),(615,9261364524272049627284),(620,2007092),(627,67077793480751),(635,2292174754797133215703933332373508),(636,32040076413530775432560667),(638,138555110064225),(639,30830818381368988665061396),(640,50583642497050),(641,62129789829217),(643,137454054760658),(653,1567320846489067604),(654,2662693),(655,37480611536681379847323724),(656,563001636575420442),(658,131956496638158),(660,16949604191293171962596845208933040134),(663,15053020595190955098129),(664,132506654711860),(667,1459217412196442116),(668,51682885427207),(672,20771479608895015264152213141454250025),(682,2474731302254601509382149125054540),(695,26106183779),(697,74357793388417197140607142),(699,616564567463064751073685307444),(700,74357498235998521213239429),(703,129757942939812),(706,29319661106850702196678677),(715,56629546967087),(716,120960776315013),(717,824250002146770996),(718,26391030841369),(719,279806488733521518021302476844),(721,17614035657403322253988199937570127876),(723,56631426015279),(724,2292174755704676153160292714463236),(726,16711483432),(729,97927603583770077453484102),(730,212951378718396210410770571270),(734,563017030140862524),(738,11953882019111395975172),(739,508950742452011053),(740,8214685406528861097210794939351072),(741,391835709247488007),(742,6308732987),(746,119687825583439990414065705),(747,1639371844329504812),(748,4575283472122610548780),(749,563016480116621397),(755,20771662150585075091130328788819681286),(758,62129319985231),(759,60479649800214),(764,13503521126143398363182),(768,131957436235982),(772,62125158727697),(774,139105000063189),(779,29138736037893),(781,1130524467044843668),(782,391851654649405465),(783,43985028849689),(794,563009333156831302),(801,7181492262),(806,20771662167918049804654354475398897710),(807,1044962119425319062),(808,116559507824680),(810,16443416628),(813,8389238854),(815,124807187562548),(816,1098981675453677620),(817,68725987049551),(825,463918596079673369),(826,25389656068923175989297158),(832,136901480038550),(833,10404378038771523207186),(834,138555311210682),(836,117108928356404),(844,9335178530961013309619),(845,16912310364),(846,508966138433347621),(851,62128917176382),(852,74357793388417197140459718),(854,51683154124822),(862,213856219611140),(863,12617965744),(864,216055242866692),(865,218254266122244),(866,16710893654),(867,1751958533056086060),(868,222652312633348),(869,3318039),(870,224851335888900),(871,73753035303646265017843804),(872,30831076779902308186267652),(873,76171329727821077353734340),(874,463922444504342535),(875,10939588632),(876,3099161102320341663748),(877,3252501),(879,51682885181459),(880,3186967),(882,3252503),(883,9150620955552496099390),(884,139104663568468),(885,2150148369366570327995353101860888),(886,986405426315788420),(888,3318043),(889,118758598451335),(894,3318049),(895,3350817),(897,3219749),(898,3252517),(899,981897982156013608),(900,415985636301147283581841907735),(901,15570641059),(902,3186983),(904,3252519),(907,563003285574426679),(908,1769972931565568044),(909,563017030140936269),(910,1783483730447679532),(911,88254721026087579625398276),(912,1819512527466643500),(913,1842030525603495980),(915,1751958535203831884),(916,1769972933713313868),(917,1806001730732277836),(919,445905846972022855),(922,3187007),(924,12616982577),(927,3350847),(928,16040648841),(931,3252549),(932,3318085),(934,3187015),(936,3252551),(937,62129319985239),(938,1824016129241759820),(939,14647120165776485146642),(940,1783483732595425356),(941,14757823148216879308818),(942,15052948535398095282194),(943,26643054691),(945,3911169165218134999084),(946,27381252195),(947,26374619235),(948,27112816739),(949,3219805),(951,3285359),(953,33853944816841031409844268),(954,3318109),(956,103365905195102),(957,3318111),(958,1112516665537757236),(959,80273342496875),(961,954843394345042004),(962,1134987379439861884),(963,1008919029224751246),(969,80273342496854),(970,819735405523927094),(971,436895898266837017),(973,1035908187637710950),(974,684627416702812184),(975,1008886589873487968),(976,3099161103420054618116),(977,1040435979809554582),(979,32989308706842),(981,309519166034510312557966426167),(987,139102448910420),(991,4169428084752130580505),(994,47832447131655),(996,8560266648430977515572),(1006,62128715857967),(1008,84122572824711),(1009,14942425710138411982924),(1011,4058747614811174461495),(1012,105015575674934),(1014,30830781591473526803578884),(1015,846758102799622196),(1016,1130530513351917630),(1018,8855473044874041417810),(1020,1116976830361829430),(1023,8191210149424137453713),(1024,262461424171356899304313880582),(1025,1080994216388567092),(1026,8117418661831949516936),(1028,15053020599040051159118),(1030,120410818969748),(1032,1117012568181407864),(1038,2535563662182935433296210846433284),(1041,7010614017409712005261),(1042,2535603289865899420820130624815148),(1043,7268841412844082880644),(1045,12819341474),(1047,15503646772),(1048,67077793251375),(1049,74357461319966529617059902),(1050,120409275154574),(1051,33551491960482140067782681),(1052,131955690741894),(1053,9150409303414520447096),(1059,123705259687960),(1063,309517049934656576951461183520),(1064,563012081197359145),(1065,43985028718597),(1066,16979533920),(1067,262472608284849950850843598852),(1068,756672915240050728),(1070,1116972980930379896),(1071,120410818642060),(1076,441403896880578610),(1083,18136064248735107538690054),(1089,121503618965591),(1094,68725315878991),(1099,277332119812184743360990658604),(1101,3911173644628170973209),(1102,563017031214538760),(1103,463922444504653879),(1107,56631157776466),(1108,279805279438555332391464910852),(1109,1139548160517644476),(1110,8389378110),(1111,51682885672982),(1112,1080995317108293831),(1113,1002760449472315026431040233493),(1114,309517049934656594545794801717),(1115,108313439240333),(1116,382838957635182617),(1117,382838957366747161),(1119,56631157776406),(1120,51132458631176),(1121,1071984270166614182),(1122,67077793439806),(1123,53327991848977),(1125,14646962521644095184919),(1126,51682885394454),(1127,34088551882774),(1128,32989308690452),(1130,1121499673254854708),(1131,135802303709236),(1132,138555176222816),(1133,16711123040),(1134,12819202210),(1135,824242854582845526),(1136,1837535725022232626),(1137,1013429225921888398),(1138,51682885673030),(1140,119861063303365),(1141,623995533130310265681993105540),(1142,360325355799781397),(1144,30239925592079),(1145,30240126828564),(1146,9003074081738141540485),(1147,67627347927078),(1149,32039854985043497118449708),(1150,508960090381574231),(1152,1085481871016599694),(1155,4575269945379467411500),(1156,1139542655241158743),(1157,1139529467276443796),(1159,262474118076930293647676858374),(1160,2535568627544688763223739084251145),(1162,120960574783635),(1163,88859811125191751070040070),(1164,30238247649287),(1165,4612127419023585878035),(1166,972861642084851847),(1167,84122774044758),(1168,1099005867595169901),(1169,8389361724),(1170,689131017068421206),(1171,1099005867595538637),(1172,563012082338611285),(1173,118761551667348),(1174,118757524570245),(1175,9076870068535266394318),(1176,1116971880478351369),(1177,1008915730689867918),(1178,277332120402588647808677019694),(1179,53332153090118),(1180,121502545199184),(1182,34088551882790),(1183,563003286044147789),(1184,103915861745684),(1185,4132530091355816509444),(1186,32039855012066195602448388),(1187,76171329727821077353693380),(1188,1121500773102043188),(1189,8855513630054561226892),(1190,563017029201076269),(1191,1787985682753593353),(1192,32989040255012),(1193,14905252968024146075666),(1194,53332153114694),(1195,8781690619463804051628),(1196,1099010816069132452),(1198,75566866777478066511241399),(1199,135252212596886),(1200,118759537975432),(1201,8389492828),(1202,62128917299292),(1203,9150620954450769625110),(1204,68725651234869),(1205,62128917299232),(1206,7748474768760792842387),(1207,13826056326),(1208,62128917282848),(1209,6107619350),(1210,62128917102600),(1211,508960088904769561),(1212,423386198426705945),(1213,30240126844950),(1214,2535581007852477025574502607257678),(1215,436896997308817433),(1216,72542264296177071177646105),(1217,563017031214809165),(1218,8191178623127905386646),(1219,436871705521209361),(1220,8892402627796626964589),(1221,549493036447866899),(1222,33853944816848729333661740),(1223,508929300297359377),(1224,120956615032884),(1225,62129655119889),(1226,22541666271252),(1227,495452589698629654),(1228,7181492294),(1229,37783101092859337825787910),(1230,1297059234885861385),(1231,382836208453320729),(1234,43985163067417),(1235,68725785485359),(1236,32989040254996),(1237,56628540219439),(1238,563009333223923732),(1239,38487470710809),(1240,104465886683271),(1241,563003285440069692),(1242,604181237950323938583386914886),(1243,8389378095),(1244,382835108740366361),(1245,990895282383364229),(1246,126458065264742),(1248,1139538264241578148),(1249,6308741171),(1250,391858252256043033),(1251,53332622442513),(1252,12752126013),(1253,8560329682331609342039),(1254,414379000178581529),(1255,11946467380),(1256,463893304023654407),(1257,30238717452295),(1258,62129319895062),(1259,563012082338553941),(1260,1787958190802116614),(1261,1040435979809603719),(1262,247727118711201797),(1263,9002984002601855647837),(1264,9002984002601855197205),(1265,4575269945379467411493),(1266,262460819782225059435908317188),(1268,391851654649405462),(1269,309518863839930868903740555308),(1270,463918594066292761),(1271,1044959372659425413),(1272,103366375317556),(1273,563000534983155732),(1274,534836343844368509610429292553),(1275,2535563671855190409825249164050436),(1276,92365487071272),(1277,75566940623001156706558099),(1278,29139474259987),(1279,127005875339414),(1280,14295687315),(1281,990909028627521669),(1282,84122572750871),(1283,1121531562716471449),(1284,14295687220),(1285,14610330271413866733609),(1286,62127104729096),(1287,67077793439838),(1288,117109934825524),(1291,12685000866),(1293,8117504230224869556360),(1294,116556286443604),(1295,4095641104608263618604),(1296,55312968442354950076031046),(1297,463901001544704022),(1299,508963387439767593),(1300,1085488468354941076),(1301,16913170556),(1302,8389509214),(1303,3911124121526621863942),(1304,1013430327178862800),(1305,1013430876934627473),(1306,118757524684933),(1307,972894630654935133),(1309,30829600855720029130375172),(1310,62126970511368),(1311,62126970707985),(1312,8781474434586324025489),(1313,391843406902665236),(1314,247720521171632135),(1317,131948912369735),(1318,8560329635047307460663),(1320,1013431976446238865),(1321,68727060881502),(1322,74356538820644808399437968),(1325,1639371844329447468),(1328,7822243730107432730708),(1330,56630687973398),(1331,972894630654484501),(1333,62129319575569),(1337,37782400256209871622873142),(1338,104465417224354),(1339,139103656943718),(1340,122058073038998),(1341,990895283188695173),(1342,76473561092628545058742366),(1343,657599221734514773),(1344,8781650092566125265041),(1345,62129319895078),(1346,1099010816069132484),(1347,74357461319984126634999870),(1348,100612226949207),(1349,12282282134),(1350,118759537975444),(1351,8389509182),(1353,56630687506451),(1354,138555109933169),(1355,9150684070817994973201),(1356,62128917086216),(1357,102266460979345),(1358,1787959290313760772),(1359,12617908287),(1360,6510305342),(1361,15053052129185513554001),(1363,8052379073469495423900540716916757),(1364,7584178224),(1366,3173083187703512612868),(1367,2287643990609495269397),(1368,47832917008403),(1369,34088551653395),(1370,68723436593188),(1371,30240126918697),(1372,134702926586022),(1373,1013423728363749521),(1374,999903580948406407),(1375,56631425687559),(1376,1769943792292634630),(1379,68726725271643),(1380,391843407506776071),(1382,4575269946479180365861),(1383,7584178256),(1384,22542136057878),(1385,62129655570512),(1386,807167736395659412763515887655),(1387,16912310332),(1389,8389484636),(1390,51133398310982),(1391,139103254290528),(1392,8187682863),(1394,824227458198544471),(1395,277330608876325199904686833680),(1396,277330607363507519032045912080),(1397,36876001039406278252265522),(1398,463909248687333417),(1399,37782842996071042568798252),(1402,463901000940683289),(1403,14905446627756126617644),(1404,123315045764145496264917068),(1405,262472306053471627632829956172),(1406,11732678730510846312494),(1407,876638),(1408,139102449483830),(1409,67076719501344),(1410,53332153065480),(1411,108312969494662),(1412,22542136057876),(1413,53330877554705),(1415,22542538678277),(1416,110016861820450415651160108),(1418,12818792542),(1420,67076719501374),(1421,7382483003),(1422,67077122302031),(1423,116011228913830),(1424,123314566148802328192991308),(1425,8892375605650314944687),(1426,119860593524822),(1427,68723168157741),(1429,62129319977047),(1431,936845489248256133),(1432,1824016129711661132),(1433,1783483733065326668),(1434,132503634845858),(1435,14942340130749100425287),(1437,9297978721614351212598),(1442,990904630581035153),(1443,936845491261546636),(1445,792713258406576263),(1447,17614360175956980570034520299795529732),(1449,98414478770258),(1451,95669055668379),(1453,20771479608896829021843539257555632174),(1454,68725986926624),(1455,62125561405457),(1456,8265100695865148883040),(1458,9335043388883439091857),(1460,18135842874295424141959174),(1463,118757524668551),(1464,62127776047141),(1465,56631157776422),(1469,309517654729616802386811666508),(1471,123314603001751481291939888),(1472,8265096170272201564244),(1473,33539064520742),(1474,6912958551),(1476,3210116305033915342873),(1477,84122707042437),(1479,68725852823612),(1481,382835108136296470),(1484,1139533859148005463),(1485,8707854109071898083473),(1487,262471701406067351385574416388),(1488,33539064520726),(1490,855787295776981137),(1491,62126970576913),(1492,62127104794641),(1493,563003285842878496),(1494,563012082338471968),(1495,52232909922324),(1496,837764099563708551),(1497,68726054076466),(1499,549493036112338997),(1503,927850936927461527),(1504,990895283725615249),(1505,129757943079075),(1506,108309479432200),(1507,797226204553945230),(1509,74961518230260293016010872),(1510,21442624430087),(1512,72846340682231216505757705),(1514,26391030841351),(1515,74959046177398833338679416),(1517,7382458423),(1518,103365905580194),(1519,84122639843412),(1520,68727060881470),(1524,122058542628887),(1526,50583239565331),(1529,1842020078028251140),(1530,66801010639396920578080901),(1531,1135039063399170237),(1532,262470492369517728868474404903),(1533,1085480221950484616),(1534,54432000286740),(1536,74357719601440902302277839),(1539,1044962120432017574),(1541,2292174755704676207218333193486342),(1542,9298276029014987907234),(1544,118761551241366),(1545,499953990302744639),(1546,105015642783906),(1547,47832447107091),(1551,423386197419933718),(1552,1139537157682937943),(1554,990904628299333777),(1555,1013422626436186257),(1556,563017029335531597),(1557,1040435979809603750),(1558,262472306053440099686055247892),(1559,17593863929873),(1560,32039854985043497454067756),(1563,51682885427219),(1564,563017031214538822),(1565,3579091732649788776471),(1570,20771662150582959212592493219796893702),(1571,508967235126427693),(1572,122406949338767741249798148),(1573,1076480171736342663),(1574,10773132748769539981316),(1576,563017029805056045),(1577,9150593983434970022036),(1578,9335178530960543432866),(1581,32039744214495517106053140),(1582,831924723608170158329017245737),(1584,68725987008559),(1587,12752224305),(1588,1008890439305035872),(1590,3800421130838347161625),(1592,563012082741289047),(1593,1459212464192790532),(1595,3136266277794537988117),(1596,68726859505751),(1598,124807321936022),(1599,9113790571682171748500),(1601,8117540287059971874949),(1602,218254735982601),(1606,53332421533776),(1607,62127776063527),(1608,1992356458997481521156),(1610,32040039493016630860300332),(1612,1022438075987951764),(1615,29140346839060),(1616,131956831281231),(1617,9187559531922454118424),(1618,1116976830227726456),(1619,30829305680793252013326340),(1620,81915763957768),(1621,139102718173331),(1622,391843406298685448),(1623,56631157776439),(1624,508963389050380329),(1625,1623493642813708484612),(1626,62129789739056),(1627,1085497268072259748),(1631,56629412298759),(1632,508963386433019926),(1633,56628540252207),(1634,98531217821735768159494153),(1635,130306893258900),(1636,32040076413534074370113612),(1640,5839142991),(1641,3910993503941745344556),(1644,12282282137),(1645,62129319952471),(1646,463901001410486280),(1647,9076870067985173766183),(1648,118478493705750165850341382),(1649,391847256133115929),(1650,56631157776446),(1652,130857387352233),(1653,68725987008574),(1654,238713322386694149),(1655,10847144917140509089798),(1656,13826056329),(1659,53332153065504),(1660,122060489080974),(1662,463904850171043881),(1663,13503566162689428013134),(1665,120958896783493),(1666,68726724976693),(1667,1013427024415490181),(1668,382835107062530056),(1669,13503521121195059208270),(1670,14647174208971610841094),(1673,423386197419933721),(1674,3099395315889243996164),(1675,1787975236923785286),(1676,32040076400016677880995856),(1677,238717171281231877),(1680,67076719501380),(1682,463922444504588329),(1684,1108010315655078054),(1685,26391030824985),(1686,12027736550504988786756),(1688,8389492796),(1689,51132458410009),(1690,6510313551),(1691,53332488675408),(1694,1787975236655292420),(1695,508963388580618281),(1696,495452589698506793),(1697,60480052510807),(1698,62128917282903),(1699,90712930852872),(1700,17614360175956980680733000241349074965),(1701,1459212463454093316),(1704,936845489248239751),(1705,563003286044237904),(1706,53331481591816),(1714,1787976885586771972),(1715,222657547345936),(1716,32040076255883895471611920),(1717,441397847553171506),(1718,824220861128753239),(1719,62129789599789),(1727,26391030702085),(1730,62129655373895),(1734,382836208453361669),(1743,32039855025580842439712786),(1744,6308716599),(1747,138554639351904),(1750,4575283472122610491436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613087 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6dc23f891102cd 0x174c37e89930c2a 0x7fc487871504ee 0x116c3d585f302e6) (w 0xa1409f8ba1075e 0x21642a984ad1036 0x138c3e18815101e 0x9fc5bd417381c2)) (q (w 0x18742a385491862 0x5cc1f385390cb6 0x154c256881b101e 0x216407084e30f86) (w 0xb7c0b34173902a 0x185c40d828501d6 0x1c2414240eb90b2 0x21642a98a0901d6))) (q (q (w 0x38427187c3102a 0x4fc1d540eb82e6 0x2c84250873f09b6 0x1ab45ad4173926a) (w 0x216451681730e12 0x7fe1f283e11036 0x7fc16fcb8f1991 0x34c433b86910866)) (q (w 0x216427187c301d6 0xf8440d84ad0aa6 0x9920ffc81501c2 0x3ac12882851336) (w 0x154c42c84e30f86 0x386070881507ce 0xf8440d82df136d 0x1a442198553095a)))) (q (q (q (w 0x21640758d310cee 0x38607081ff102a 0x154c256881b15f5 0xeac39a876c83ff) (w 0x206c22d8cc884cb 0x34c42198553095a 0x19dc075869115ba 0x384142881510b2)) (q (w 0x22b45c781fe81c3 0x34c4348843301c2 0x205442c867701d6 0xeac55a8a0881c3) (w 0x2a64689802b101e 0x1c44642873719de 0x14343ac8729173e 0x1b7c630881b1a8a))) (q (q (w 0x150c33b871b115a 0x3ae42c80e1102e 0x5cc191837b0d21 0xf9c07589350a1a) (w 0x318463c881b07ca 0x150c33b871b115a 0x38440b885908a2 0x29cc13c831e81d7)) (q (w 0x7fc23a8c3a83ff 0x18ac250813d1412 0x25fc49b84df101e 0x150c36f871b01d6) (w 0x205c42c881b0cee 0x12436640eb81c2 0xc1c60683c083ff 0x22b41d2841905d6))))) (q (q (q (q (w 0x216433487df0a86 0x1f0c0708817005a 0x34a142c65501d6 0x2a52069c533092a) (w 0x227c06442df8cd2 0xf6c37640c9926a 0x126432e84cd11d2 0xb7c064844919a2)) (q (w 0x121c69b85090a1a 0x48c016881b0182 0x318463c80eb0f86 0x27e433b871b115a) (w 0x30642c80e1102e 0x203442f81351045 0x11241f0870709be 0x3ac3e181230fbe))) (q (q (w 0x1a441af816c81d7 0x143428088a718a2 0x34c07580c90942 0x31e4142881b103e) (w 0xe9433b871b18c2 0x21640708817115a 0x205c4fc802d05be 0x30606087a501c2)) (q (w 0x1b1c59889a71541 0x34d43c4878b131a 0x1a8a064c68b0bae 0x30440a40d38076) (w 0x38613f80c88183 0x280a075c5331689 0x2082142c5350736 0x208432880c10b5a)))) (q (q (q (w 0xd6c07040c18b5a 0x16f428989630e36 0xcfa070c677115a 0x323c47b42df8212) (w 0xffa19fc5eb1062 0x25ea1afc3cd08fa 0xa6c47b4419809a 0x7d4072429b95c2)) (q (w 0x39609d8ba1068a 0x12e49e804b119d 0x7d6220843d0629 0xc1c0ef8c0d17b9) (w 0x10de45f887a862b 0x34a21ec4611801 0x1c5c15640d38752 0x107420b84968887))) (q (q (w 0xc9c31780be883b 0x345a193c21d0cd2 0x115223ac75915ce 0x115622685f50a92) (w 0x1a42280cce90181 0x27c4060452393c2 0xffc01081fe8b5b 0x144c4d641ff880e)) (q (w 0x4dc09d86bc8ba7 0x342402389168277 0x1c04386813b12f6 0x2c9c57b40478e3e) (w 0x2cec41e46038752 0x7d60fa819e8c17 0x20f4307c009107d 0x11e17c80468c23)))))) (q (q (q (q (q (w 0x1eba25dc46d0975 0x30230ec7ad007e 0x92c06041db83b6 0x4940f183288497) (w 0x18be26c832c824b 0xcb208ac1150612 0x1fea319c6330c92 0x198c375463b8dae)) (q (w 0x191e1d084aa8c83 0xca4403831506d5 0xdfc62986470aa6 0xb40ce4315910e) (w 0xc1c59a86bb078a 0x13640ef832d17ba 0x45419481c30252 0x49418a4115824a))) (q (q (w 0x13942bb4115822a 0xdac32588d7140e 0xc5622c80c0833b 0x53c05c88e316dd) (w 0x77c21283c504e2 0xc1c18481c3024a 0xf120efc3290c5e 0xcb65b781790062)) (q (w 0x144212878711d5 0x4941e2814f02e2 0x1aac0ce832d0ce2 0x18dc18481df022a) (w 0xca40e186330c5e 0x14435a811480a3 0x26d2028c0510d72 0x14208ac549089a)))) (q (q (q (w 0x224060405185d6 0x14609080508113 0x48617c8a230181 0x126c03189d70fe9) (w 0x16403641258d6a 0x2204031887f19b6 0x210435b86b5110a 0x1c5c036c6b7024a)) (q (w 0x1adc4408058824b 0x34fc4424059824a 0x494031887f0d6a 0x16603680590182) (w 0x162036c45b0bcd 0x166334800f0d6e 0x19a402c82ad001d 0x1ad459588a280b3))) (q (q (w 0x3c03181259126 0x67635588d90cd2 0x21aa0efc5431a49 0x2e02196c0590d6a) (w 0x16450e800f0d6e 0xf1202cc32d0cd2 0x139408b81270de6 0x2dbc20d432d80b2)) (q (w 0xcb402c84e5037e 0x26c45b0432d8c0a 0x13944208a8d12c2 0x6745f083a50d6e) (w 0x148c4d4436b80b2 0xdac69f800e8837 0xcb619680c10cd2 0x17ac1968c79001d))))) (q (q (q (q (w 0x320a0cec19d0cd2 0x3c3cd85431272 0x304424286690296 0x6740918b6f02f2) (w 0xcb602c84e500c6 0xcb41b5c6b710fd 0x223a0cec063033a 0xcb60ce80630d6a)) (q (w 0x21241e281bf0241 0x4d40a8814b029e 0x13940288c110246 0x1ad4196819d00b2) (w 0x486091828280b3 0x3020cec5b90181 0x135460541bf848e 0x1d0c4bd847718e6))) (q (q (w 0x168c35e881d02de 0x128c17c8ac9039e 0x100a123c37b0942 0x1e4014889d166e) (w 0x23cc08686d90e42 0x128433a837b048e 0xe2c56486230946 0x19e43aa424785f2)) (q (w 0x1d941f0847f0c5a 0xa40f88403080e 0x2382141c079161e 0xa0c0bd8a650cee) (w 0x2ad438e87210e46 0xbe41c588f3021a 0x1c743af8bb28507 0xc6c62d432d85f2)))) (q (q (q (w 0x25642e78d311a0a 0x72c44083e510fe 0x8840fc893c88b3 0x1af4272c7431a96) (w 0x197422c84dd0282 0x2b244318881039e 0x2c3c0bd44dd85f2 0x1462291c1f11446)) (q (w 0x196c25989630c6a 0x220439187770012 0x33fc26888e08967 0x148c259867707c2) (w 0x2ad4391871d0f32 0x181444088f3021a 0x1392086c2f90716 0x128c32e86bd08b2))) (q (q (w 0x2b2408681cf09ba 0xbe4440800910c6 0x11661ad8b1a821b 0x41a22bc45702d9) (w 0x174456944b3853a 0x12c01387a089a3 0x209c1338a6089bb 0x1eec00487ac89cb)) (q (w 0x2427245238f5e 0xf8408a44e591be 0x20fc0168b00822b 0x321455f81648aef) (w 0x127c1e68759145e 0x12d425c8baf0bda 0x183c425449f97fa 0x1ae41e245b9907a))))))) (q (q (q (q (q (q (w 0x3045e884028c1f 0x2c2c1ef801d135e 0xf2c1e483c50b4a 0x1e7c1e181c5160e) (w 0x16c438546238c1e 0x1abc405462f8c76 0x18d61e183c50c67 0xde407e844103e9)) (q (w 0x1a1c28989b30972 0x1e7c1e587830c6a 0x38c0ff41f58c1e 0x155418b841115d6) (w 0x258c69885150a1a 0x32dc33b8d210b9e 0x1f0436b863b0d12 0x1e541ec879283ff))) (q (q (w 0x32dc31185cf0cce 0x2c1c13083c50b56 0xc5e307879f03ea 0x4146428cbf0d99) (w 0x10443ac833101fe 0x34c428a850d06f2 0x3f433b8b1d12c6 0x7fc18b879b0b9e)) (q (w 0x7d432e83c504c2 0x2c1c0e3860f0f3e 0xcc61e1877f0796 0x19740e38b07065d) (w 0x2c420e3c1f50786 0x1044286867918a2 0x3fc08286cd0f1a 0xf8c1f4847d038e)))) (q (q (q (w 0x16dc06089af0c3e 0xc5c3cd83311786 0x9841e280fd03fe 0x7d458383cb0efe) (w 0x7fe1e1860f0f3e 0x10b42db861f0181 0x258c2e780c91786 0xf144f9837d06f6)) (q (w 0xf0c0fa877f04c2 0x326307879f0796 0xc5e30f855b1611 0x19c0b4855b080d) (w 0x3042db82f1048a 0x2c1c1e280c9062e 0xf0c585801d038a 0x76307879f0796))) (q (q (w 0x7d400e812f038d 0x31843a88cc4803b 0x23ec3ac840707fe 0x341428a850d0aaa) (w 0x83c69085cf12c6 0x1a2465b80c10cee 0x1f0436b863b0c5e 0x9841e281ff003a)) (q (w 0x7d458383cb0efe 0x18cc307879f0786 0xf1200ec3c3078a 0x602064c7850d5e) (w 0x5640324181855a 0x636187818c80cb 0x95a095c12f0255 0x9b40c541c594ee))))) (q (q (q (q (w 0x71e09683d68317 0x12fa06ac41301a9 0x16fc3b941f58caa 0x9162e0893483ff) (w 0x2fd212bc5bf1319 0x20ac4114261813e 0xa6e14f829a84db 0x115214fc3b714a9)) (q (w 0x73c2d142f187d6 0xc5e08485b4861f 0x3020e4c6870391 0x75406042e185c2) (w 0xb5616a80c083ab 0x302176c2ed0181 0x16dc06042ef85de 0xede2d780c08663))) (q (q (w 0x3021e1c5b10181 0xb6406042318462 0xb5e16b80c085b3 0x30211ec23d0181) (w 0x23c06040918122 0x23604680c0811f 0x302043c0870181 0x80c06042398472)) (q (w 0x81610280c08407 0x302103c2070181 0x82c060420d841a 0x75e0eb80c08417) (w 0x3020eec1dd0181 0x82406042338466 0x90e12180c08413 0x302120c2410181)))) (q (q (q (w 0x87410c40c18492 0x79610e81e48433 0xbd204bc21d012d 0x8742dd4249843a) (w 0x24e10e809285eb 0xec204ac21d0129 0x181454b421d8012 0xc9e30283268763)) (q (w 0x34c21ebc50912c5 0x16021ecc37d095e 0x2f721f5c4d903b6 0xa3c0f243ff86f2) (w 0x1692220c5810af6 0x169c35144558416 0x19742c044af8bee 0x305453a44bf8662))) (q (q (w 0x118c54f893c8aab 0x8c40f381cb03b6 0x1e5410185548b47 0x70c11881d70b46) (w 0xf1435a885c8463 0x168e54487928aab 0x14241ff86930191 0xf1c1778123099a)) (q (w 0x15ec0e181d70b9e 0xf1432e8331097e 0x1e521ffc3c9003a 0x16ac3cd85a303be) (w 0xf2400e865d0882 0xffe3c983ff078a 0x741ff82670f3d 0xcc41f543ff80a2)))))) (q (q (q (q (q (w 0x168e53f87828af7 0x199c22a43ff87fe 0xffc02c885c88ab 0x16be105834e87ff) (w 0x23ca2d8c65d0b05 0x1c6439b83ab154e 0x312439e45b58e3a 0x32c1d581050c56)) (q (w 0x31842da8b27041e 0x19dc2a188ad0dbe 0x2ad43bf83ff0f3a 0x183c3cf87930192) (w 0x4f446680ca8b6b 0xeac39b8ac10e32 0x318433b81050996 0x9ca2dbc543115a))) (q (q (w 0x16d42db88f3041e 0x150c4568c61156a 0x1e743c9860f0f3e 0x16d63bf80c907fe) (w 0xf2400e84bf0789 0x18642d844bf8396 0x72c25f865d0882 0xf2400e83c50b6a)) (q (w 0x155225fc5550b46 0x5ca2d1c7930012 0x25fc38d8da108a6 0x150c6758c6118f2) (w 0x28243c141738cee 0x13322dac4bf0b46 0x16040e183c707ae 0x3f454285ab0b9e)))) (q (q (q (w 0x1e544f68a430f36 0x1e0c32a857b0b6a 0x1e7425f87930b46 0xf1400e83c907fe) (w 0xabc437401d8192 0x70e1b28a768193 0x13c1f28617194d 0xf260eb8240855f)) (q (w 0x1f420d5c0b50355 0x1e8a1ebc06300b2 0x115460a896f00c2 0xffe35c88a080c3) (w 0x15ee2b687531121 0x168e3dd89311419 0x105c209857b0665 0x111435c88a110f6))) (q (q (w 0x2fa44ea457b89c2 0x75c46e83c10322 0x15ec40385b1047a 0x111435c88a10aca) (w 0x13841ea887b1122 0x8f42b68752847b 0x1ae4450887b1122 0xe8c0d4423d89c2)) (q (w 0x3bc076880711ba 0x228425484cd01db 0x21c2ee85e5003a 0x124c06c8447011a) (w 0xf5432e887b05da 0x111a077c4e10a56 0x8f61ea852b047a 0x105c11e83f50b45))))) (q (q (q (q (w 0x22441f284e30fb2 0x138435c88a110f6 0x22441f285a2847b 0x8f42f081c101de) (w 0x1f6443d86b91142 0x3be270889109c6 0x6b42cd80af0431 0x28442b2808314f2)) (q (w 0x27b44258807060a 0x138444884e30fb2 0x3b6076801c847b 0x3b41d1c2db1aa1) (w 0x21ec40384411932 0xbc22740ed8cba 0x286c017c65d0062 0x201c60a823d01da))) (q (q (w 0x138c3ec89ed1096 0x168c270887b1122 0x7042f288a105ea 0x1ac41f285dd0872) (w 0x224427187d901de 0x138429583d510f6 0xf942d183fe8063 0x21ec44884e30fb2)) (q (w 0x124c5cd40ed89c2 0x14ac1ea803101da 0x3b63a58d4a8063 0x1d643a584770049) (w 0x1dc0378c850d9a 0x3be16b8b46804b 0xc44178cad1095 0x138c3ec808110f6)))) (q (q (q (w 0x32b443d423d89c2 0x6a216bc7d90102 0xecc34283750aca 0x614612829e86eb) (w 0x199c209895d097a 0x9c42f28222853f 0x854108801d053e 0x19744fd880707aa)) (q (w 0x1332111c5710cce 0x88c1ac864b1952 0x20409a83b306ea 0x19416b884b0cce) (w 0x21ec27187d9047a 0xc429583d50cba 0x2040b384e1082e 0x88e27084e30fb2))) (q (q (w 0x23cc07e8463033d 0x17940e580611096 0xfac2c085e10382 0x104c11183b70666) (w 0x14ac1ea865d100e 0x15c420b80d509c2 0xf4c20142238062 0x1b342d2874b07be)) (q (w 0x12a41e38043041a 0x41407f84cd0c7a 0xc8425680fd02c2 0x212a11ec80705f2) (w 0x72c0ee823d00c2 0xccc1f585810bca 0xf542138413076e 0x15c420b88070cba)))))))) (q (q (q (q (q (q (q (w 0x28041d1801c847b 0xb5e2708807053f 0xb5c3dd82cf1325 0x35445084470b9e) (w 0x1f64111823d082e 0x138429583d509c6 0xa340f242d78062 0x15c416b84450b06)) (q (w 0x1f640188223047a 0xf5432e84e109c6 0xdc2c142d78a56 0x4b40204359888a) (w 0x252c4ab4041812e 0x3542098a030712 0xd6422385e5082e 0xf54295865d0ae2))) (q (q (w 0x1042ba86a8812f 0x25bc1ac8447012e 0x15c420982d7001a 0x88c11e841701aa) (w 0xf5432e84e30fb2 0xc433384e10a56 0x160c1678d46801b 0x1061fa84390f76)) (q (w 0x3544508571001a 0x88c11e8081082e 0xf5432e84e30fb2 0x3627080310a56) (w 0x10604084170081 0x111c146803703c9 0xde469840378b06 0x7042e788a5033e)))) (q (q (q (w 0x212c0208037017a 0x15c443d8065001a 0x8f420b80d51142 0xf5432e80310446) (w 0x138427187d90a56 0x4bc175819e801b 0x3542f081c1006f 0x14ac018800d082e)) (q (w 0x28c4c787ba8083 0x8f420b80d51142 0x138427187d90446 0x15c432e85830396) (w 0x14ac02084470062 0x10ec01b403187aa 0x36295800d0062 0x4fc4e2858d12f5))) (q (q (w 0x2406440318c4e 0x1060ed8370806f 0x72032c08f1a0d 0x139204bc9611362) (w 0x48c60881790066 0x72019c4e304ce 0x84410a82710312 0x1f6c01687ca817b)) (q (w 0x7060c98c2081ab 0xd541d286491065 0x82c1458135069e 0xa4418f41e58cce) (w 0x1c641bd82fb156a 0x1340b242238e06 0x52c00e40498092 0x6244b6414f829e))))) (q (q (q (q (w 0x15c40ee89ee8313 0xdcc060423d876e 0x1552145c34f06aa 0x6b40c181851762) (w 0x1f9c54741a98352 0x210459383e50606 0x1644438adf1112 0x8cc0da428d80a2)) (q (w 0x5c432e80670472 0x31f41a7820916c2 0x218c1f283b302a2 0xa3402c88870012) (w 0x5c40338d4a836b 0x1d643a3800902a2 0xbc41f2865b170a 0x1644438adf1112))) (q (q (w 0x317447d42399102 0x8ac202822f03da 0x1d840e78079156a 0x8e2117c8810e4e) (w 0x2e1432d822f0246 0xbc4004886307ca 0x221c0da8adf1112 0x8aa117c05100b2)) (q (w 0x180c0fc86c900f2 0x7c42118cfd182e 0x1440da822f1082 0x221c56f88891102) (w 0x82c66c41b580b2 0x16c41a684cc845f 0x244318b6107b6 0x192c186879f03c2)))) (q (q (q (w 0x2b7c44486770c6e 0x2a2c10a89ff0ae2 0x21fc02c888702a2 0x199c0a8895f036a) (w 0x31120f0c1b510fe 0x36841d3837b1562 0x18b211cc2f90cee 0x8e43918765048e)) (q (w 0x4343e2888508b6 0x2c9c0da81591102 0x78442080d305f2 0x221c56f88890cee) (w 0xadc0d2410d80b2 0xa4c31f88dd04e2 0x12a40c1818901f6 0x48c0b880890f3e))) (q (q (w 0x4341db823d18d2 0x6d443f85710fee 0x43602888630cba 0xac45db82390ec5) (w 0x22340288b2701a6 0x19dc440810d0936 0x22240f08841036a 0x43602c888715be)) (q (w 0x62610583c30181 0xa6015802911e5 0xc3a0dac2470505 0x78647989a906f6) (w 0x104211cc37b11a1 0xc442e88ab506de 0x469e848c8507 0xa0e2e882830eb2)))))) (q (q (q (q (q (w 0x301a146cc391861 0x2d2a15bc20b076e 0xa2c0df42d7810e 0x1d603a8d1a837f) (w 0x32ca145c5430da9 0x754125434d87a2 0x90c102805504e2 0xd666a087d083ab)) (q (w 0x6c00b80130039 0x128411f8b9e8027 0x32da00bc8a70c56 0x15f200dc1d70bbe) (w 0x195c2f1836f83ae 0x22404784be86e3 0xa24147824a8113 0xdce1868088851f))) (q (q (w 0x171a1bac10d10e1 0x13d443443c784ee 0x28c05983ac87d7 0xeb2059cd5101ae) (w 0x2ce0598493091e 0xca21ffc0b70025 0x127c494412b8256 0x11c01484b88827)) (q (w 0x1cc51e40478212 0x8c01088f280e7 0x104a20bc0291532 0x58a209c8750bb6) (w 0x15b449044239196 0x11e2898046884f 0x107a21cc2ed0781 0x26a4479823906fa)))) (q (q (q (w 0x11161ba87ce8877 0x22a2223c11f11bd 0x222227c417090a 0x118e0ba81790296) (w 0x21c2023c0470f99 0x4242e944bd89fe 0x10fc5fb8328897f 0x13642be8581007a)) (q (w 0x13962b883b703b6 0xf0c16c82070181 0x10fc401832889eb 0x13642be8581007a) (w 0x10fe2b883b703b6 0x2812295c3e700d5 0x79c106897b17be 0x7ce0f98bd48adb))) (q (q (w 0x15d61bd867b0b79 0x2fb436189690e39 0x160e1638cb48af7 0x2e4c2ce81371039) (w 0x166c54e8a0a8b37 0x197c01e459b9726 0xbac07887ee807b 0x5743808c4c8b47)) (q (w 0x25a09dcb0f0276 0x14f46a94097946a 0x14f62428c8f17f2 0x1b1c2b7891b0d79) (w 0xb1c0e783d30e86 0x20429e859d0456 0xf9c1f2848510a2 0x2b2436c81e08a7b))))) (q (q (q (q (w 0x332434645a585f2 0x2dc29245b59b0a 0x16de02887c68a4b 0xc0618080dd0685) (w 0x1a322ddc2f90715 0x1c7213fc69104fe 0x2341e2435786ae 0x5400e4087810e)) (q (w 0x24b2008c0190022 0x6c46174015811e 0x24f4025844e8033 0x3214201444f9566) (w 0x174e54e897a8b8f 0x177612882571a09 0x26a20ebc1d7052d 0x35a14bc8f313c6))) (q (q (w 0x184a06bcbfb07fe 0xffe1d2869f18ce 0x1b8c25c80290d81 0xbe402582bb05be) (w 0x173445c42bb97da 0xf1c4e1831e85bf 0x202439f88fb0756 0xb7c288850b0212)) (q (w 0xd3425c42df8fba 0x17ac227434d97da 0x12ea2f2cbdb074e 0x1164483460f830a) (w 0x188e53e85028c33 0x154c313c66908f1 0xf8c31085908c5f 0x17622c8cb1d0bea)))) (q (q (q (w 0x25d465a861508a6 0xf1c5c18221043e 0x5bc4d488f3052e 0x17cc2c1416f890a) (w 0xc7c5668320843f 0x1d241e98d208443 0x2ad43c581cf04ae 0x19dc1288d050436)) (q (w 0x5222c1c50d0a2a 0x191434c4615957e 0x18d64e387ba8c67 0xfbe1f78ac10e9d) (w 0x1eea31dc3b70af9 0x124c009407b80f6 0x27c2aa4493891e 0x34604380d10166))) (q (q (w 0x34406c80a30025 0x21aa068c08707ea 0x1a206cc8a30a26 0xfa411b406986fa) (w 0x6c431a423787c6 0x18d601583d28aab 0xb6c5b2809f0265 0x2e941e08269031a)) (q (w 0x2012099c0110736 0x44501809f011a 0x24541368198811b 0x9b6008811b0306) (w 0xe8a323c3971781 0x125600884950146 0xc822aac5550f75 0x19461e98635020a))))))) (q (q (q (q (q (q (w 0x214a32ac2d50781 0x323c15543d187a2 0x4a155c3a911e2 0xd2293c5330a4e) (w 0x1c7201ac01116ae 0xb6a331c37b06fa 0x2f1c06680b7035e 0xf3412b40cd8022)) (q (w 0x12d425c868d093a 0xb6e0278404835f 0x2372138c01104e1 0x441c743cd8022) (w 0x6ee00881ba871f 0x2a6a24ec011142d 0x4421044b58022 0x19ae0088b348843))) (q (q (w 0x3052336c0111749 0x444c2466f8022 0x19e60088b648ce3 0xe3233dc0110ffd) (w 0x4462a438d8022 0x109600884248d0b 0x20aa344c0111451 0x44090468d8022)) (q (w 0x6a600881a88243 0xca030c01100c1 0x440ea40338022 0x2f600880bc83ab) (w 0xe8a14fc011053d 0x441ce43a38022 0xe762f58cb48023 0x222349c1170111)))) (q (q (q (w 0x1a560bb81750226 0x1a663f08b8b10b9 0x1ab60d482e10781 0x30a360c37b0621) (w 0x2c8c24e40c38bd2 0xba62b885ab05d2 0x8b22ecc53f0bb1 0x13420f6c1ed0536)) (q (w 0x1b3629f8b311546 0x2cac44881930d75 0x1b5643d88a10aa6 0x21ec09f89d51121) (w 0x24bc45886a88daf 0x6ac45b46a9887a 0x66c0cc83cd093a 0x331c1b742938526))) (q (q (w 0x2ec23885ff04e2 0x61c1e2881107e2 0x15a41498183030a 0x344a3842b0986) (w 0x15c411e83b70cba 0x64433d40bb8d62 0x13b405d86d68323 0x228436a88870a12)) (q (w 0x117404c40bb8fb2 0x249c20e84971896 0xb92149c5710da6 0x4fc149856b0a76) (w 0x166432e8213078a 0x141c31c86a88527 0x3442a68a31094e 0xf14106829305da))))) (q (q (q (q (w 0x1b5c1098571076e 0x1ac4284865d0b32 0x34643d88a1110e 0x4fc06882c910d9) (w 0x1b543ec80bb10f6 0xf942f58a208177 0x97c2ff806081a3 0x199c10581d90b42)) (q (w 0x2242030c571076e 0x229443d806101a2 0x228436a88870d62 0x221a05dc0bb1096) (w 0x64c35888911656 0x12b4664419390f6 0x11cc1e842139132 0x13b4135856b17e6))) (q (q (w 0x94c208821310da 0x336c443853b09e6 0x22644488b2b07ca 0x1f6443d845b0a12) (w 0x34cc4b98cc88427 0x94e22d8b89027e 0x10ac0a280831579 0x230212fca030766)) (q (w 0x30c516426b885e 0x30e04082cf0912 0x2aec1c480110105 0xecc408825f016e) (w 0x28c1d188388023 0xfd4008800d1256 0x13c428480c30f76 0x199c1358cc90a8e)))) (q (q (q (w 0x12b444385711096 0x2284040845b04a6 0x2fca006c89910f6 0x10441678b9300ea) (w 0x4628b845b0a1e 0x1bec00881b71611 0x42428b850f0e56 0x84c36a800d10da)) (q (w 0x64c452845b1132 0x1f6405d88a110f6 0x97c051829e801b 0x61468140119406) (w 0xb8433882710106 0x1d61d9849d0782 0x28b2051c18504e1 0x229205dc5f10a92))) (q (q (w 0xeaa061c8a10326 0x2e7c08289a90472 0x1cac39d89b7115a 0x19dc00686908327) (w 0x4fc48b42138186 0xf14425804305f2 0x224443d823d00c2 0xb1c0f4859c84a7)) (q (w 0x4600887ba84bf 0x212c30984730912 0x245412982c704be 0x221c2f987110a5a) (w 0x15242a18c950eb2 0x94e450887b1132 0x94c22d89b711f5 0x94e450887b1132)))))) (q (q (q (q (q (w 0xdf42a48c3119c5 0xdec1bc825284d7 0x84c06187d906fa 0x228433b823a8427) (w 0x84e10980c3001a 0x84c11dc9cd10d9 0x84e006887b0fb2 0x9ca129c13f12e5)) (q (w 0xa4e2a388ad136e 0x22644b48c5104a6 0x30c33b800d0fb2 0x2b4a109c87b0426) (w 0x330c135831108fe 0x94e1bd85490a8e 0xb1c53584730021 0x14ec14c8075054a))) (q (q (w 0x2cac443852d19b6 0x19dc13988c48023 0x8ec008887a80eb 0xdf4129884b00ea) (w 0x336c491837906f6 0x84c3ec887b1132 0x3645080c3001a 0x18ea008c631099d)) (q (w 0x30e2e785710cba 0x28a109c6af0019 0x20c42e846d0162 0x124405b8901165e) (w 0x28e2a184368107 0x32058c87b1122 0x1ae4443423b8d72 0x2c600680b104a7)))) (q (q (q (w 0x150c52183c305c9 0xa7e082894284d7 0x161c302854304d6 0x21ec3ec800d1096) (w 0xf0c694845484d7 0x2654164c6670416 0x1f6400684df07be 0x150c14f887b0a86)) (q (w 0x161c3ec800d0c0a 0x2c413583b310f6 0x8ee11d88868163 0xaf43ec40b18162) (w 0x12741e0426b90f6 0x204424a885c853f 0x9c20e3c527038e 0x191c0d280b50316))) (q (q (w 0x20c29381c7030e 0x15542f482f31402 0x84c452854318f2 0x212c1d98135001a) (w 0x21ec3ec80b1027e 0x20e11d855309de 0x21b4006826b04a5 0x82c4e5400d8106)) (q (w 0x9c40c683c48107 0x2644e08207041a 0x2c61db823d0ae2 0x2641bf823302e1) (w 0x61e1db823d0162 0x26408b820d0461 0x8f41db80b1030e 0x2c42f485ee8163))))) (q (q (q (q (w 0x224400688a50956 0x45e450887b1656 0x176499846900b9 0xdfc1b883cd022e) (w 0x154c1db823d0ae2 0x22942558b2b1122 0x45e450887b001a 0xd0461b81f912a1)) (q (w 0x21ec2a182f907ce 0x21ec2a184df1132 0xa243424117822e 0xd4c1cc86450782) (w 0x224433389ff0422 0x5441d9834f1656 0x3443d81171096 0x45e45088a50956))) (q (q (w 0x5dc0bc812706fd 0x22943578116824f 0x5e61708270822f 0x21ea0c3c483022d) (w 0x127453d40a38146 0x22441e184f50496 0x5c41bf85090146 0x1a4400682ef0246)) (q (w 0xe5c45b40a38cee 0x12a448a84cd0332 0x18dc49c818b8306 0x60c3dd80fb090e) (w 0x22404884a90296 0x21ec2a181230146 0x1fe434a40a3801a 0x28c43684e90886)))) (q (q (q (w 0x61c2a9800d10f6 0xdb42cf40a3822e 0x22b44b28d530a2a 0x52e24285430cee) (w 0x5b20c6c5131245 0x17bc26f84530716 0xbe445683a9074e 0x71e2a1887a8333)) (q (w 0x22420ccc8bf0331 0xa7c108c21116e6 0x79c25d81850cd6 0xecc500834f0d32) (w 0x48c0cc884b02a2 0x1814006818d10da 0x28c0c3887b038e 0x141419940a3822e))) (q (q (w 0xafc2ff81ad034a 0x45e2b8838f0d2e 0xacc237846b0359 0x17405881170782) (w 0x15c41db8371079a 0x228459588910956 0x154c09a88a510f6 0x2240b840b1801a)) (q (w 0x229435780b0822f 0x18dc0c540b18146 0x244254818301f6 0x21b409181710112) (w 0x248c00685090a26 0x2c605181350162 0x1af43a18537147d 0x178c0554187803e))))))))) (q (q (q (q (q (q (q (q (w 0x2f1430d40ab8bc2 0x1fc0c380ab1156 0xab40a181410f76 0x28c091819f0162) (w 0x14d41cd800d10f6 0x19e20c6c8a50956 0x1cbc316419988be 0x19dc17c840509aa)) (q (w 0x150c2438d5300fe 0xea41228c78834b 0x150c30284490d4a 0x15e20e3c67710f6) (w 0x84e32e83db18fe 0x7447480af1069 0x4d40e382130882 0x21b432e800d0246))) (q (q (w 0x15c4425887b0886 0x1a620e3c8910b56 0xe6c091818d122a 0x28c45284ab026a) (w 0x150c4b28509001a 0x257a0c6c8a110f6 0xe6433385e30c66 0x2cac448821393fe)) (q (w 0x14d409a88a110f6 0x22940c6884b0956 0x71a0c6c4830146 0xcd40d287bb04da) (w 0x142428a850d03be 0x110c43686af114a 0x150c58a887b026a 0x21ec35788a50cee)))) (q (q (q (w 0x1abc45286770d22 0x71e35788a4834b 0xd3c14f81e70421 0x21b409183b30d12) (w 0x71c2a185090a26 0x2c40c681a51096 0x21ec00680a3026a 0x6340e386770d22)) (q (w 0x2c61e389068147 0x14244dd81870f75 0x63630487ba830f 0x28c1bc81870019) (w 0x29c1bf81a8830f 0x11242a880a91022 0x67c44c83a51862 0x14242868515115a))) (q (q (w 0x48c406837d0a86 0x110c4368379001a 0x34da054c87b0aa6 0x6cc2af41a5890e) (w 0xea439086fd034a 0x6962a18899115a 0x6920d4c3cd0351 0x22941bd837d0152)) (q (w 0x24541bf8116834b 0x142411e800d0246 0x110c43680a306f2 0x21ec4508b2b1122) (w 0x71e43d88a11a8a 0x28c1bc82ef0ef1 0x71c35788a50a86 0x18444841c790f6))))) (q (q (q (q (w 0x84643d88a11656 0x212c10882ef0d7d 0x71e0518379038e 0xdfc266869900f5) (w 0x14e426d81870932 0x22943748543186e 0x71c00689150246 0x21b405183790a12)) (q (w 0x2a1a03dc87b0886 0x22ac4f1863906b6 0x1542b880ab031a 0x5c40c3809300ae) (w 0x4d40a081430d32 0x48c48a819f00f6 0x28c1bc88990a12 0x34221886d0a86))) (q (q (w 0x2cac44881c7156e 0x21ec6a288a510f6 0x15c0548d4480af 0x15e43d80a31142) (w 0x56402b86af0349 0x15e43d80a3001a 0x54a03dc1510425 0x29405080930c66)) (q (w 0x67c4ff8171198e 0x192c12c82488127 0xe433784cd0782 0x24c41d89bb014a) (w 0x342848123033e 0x212c0e380a306f2 0x2284595889100ae 0xab445286e90956)))) (q (q (q (w 0x21ec4508d4510f6 0xf0201cc55308f2 0x19aa049c0a10cde 0xd3c1e082f30c1e) (w 0xe4052c3b302a2 0xde400680571096 0xdcc0df40398146 0x199c1e1820b06aa)) (q (w 0x544500811680af 0x22c5eb40a38246 0x2ae29a86788153 0xf341de818f03ad) (w 0x50e0d681a70d1a 0x1ab41e683bd0791 0x2e602d80b9093a 0xf3414783b70dcd))) (q (q (w 0x2e40d68143074a 0x2e608f8ca502d6 0xedc0f38a831121 0xd20a1c24b0482) (w 0xefc0cf80a705c2 0x7740a182ed05aa 0x22405c817106fe 0x21ec2b285670546)) (q (w 0x1ac4452800d0cee 0xdfa01ac039110e 0x560068695002a 0x1ae400a80351141) (w 0xd3a00ac039110e 0x53404440358412 0x126c33b806c814f 0x229444c853b19b6)))))) (q (q (q (q (q (w 0x29ac2f3406d8d62 0x1b205cc2cf08b6 0x221c425849b03a6 0x2e2036c87b0072) (w 0x2e624d81d30cee 0x10ac0d385250545 0x1eec0548183184e 0x221c00688990172)) (q (w 0x212c45080150072 0x138c60840a990f6 0x50e01c8887001a 0x47c0d480af04c5) (w 0x340b8843500da 0x50c43680b90f76 0x221c42586b1114a 0x226443d80150072))) (q (q (w 0x21465280a880db 0x21b405c87bb00da 0x226435888a50286 0x221c00a800d10f6) (w 0x1b6450884b0072 0x138c2968c83024d 0x21601c8887001a 0x10ac34681ab0939)) (q (w 0x27c0d08c27032e 0x2e43dd811f0116 0x22641bf808510da 0x34425801510f6) (w 0xe444386b1114a 0x221c35c806d1142 0xa1c5e540158072 0x1274338829f00b6)))) (q (q (q (w 0xd3c2b28a79035a 0x221c00a81510766 0x221c2b3800d0072 0x44c04b40398072) (w 0xe40a881750766 0x1322006c015001a 0x2cac3d8401585ba 0xe63d787b90f66)) (q (w 0x2f82007c00f0f99 0x1f5a02dc5eb0fce 0x199418a406d80b2 0x18c3558892810b) (w 0x8d459588da8117 0x228a045c00d0116 0x3404580978d56 0x193436089a88117))) (q (q (w 0x1214268853f0a8a 0x27e52986771986 0x8dc56987470b65 0x1214268853f1666) (w 0x21d4054c09f14a6 0x3403188730116 0x15fc0ee81948173 0x2b4c4a385cf18fa)) (q (w 0x44e34385330982 0x7741ed802f044d 0xd43c9402f825a 0x2804089802f032a) (w 0x1a1c042819d0766 0x18c43986530116 0x2e441f8485001a 0x3ba017c871095a))))) (q (q (q (q (w 0x1804230846b0322 0x2d41a181e70582 0x1ecc1768439053e 0x4fc67588c7074a) (w 0x82412a403585f2 0x98205aca01003a 0x236176808d010e 0x2d4046848b0071)) (q (w 0x150c01a88431402 0xbc006806310fe 0x23405a40358116 0xf9402d40399402) (w 0x2e60688840811b 0xbc01a8c71011a 0x7c05a402f8116 0x2c7420884df17e6))) (q (q (w 0x2eac4bc88490cee 0x223c2af8515112a 0x260201ac54300c6 0xd40d887b90072) (w 0x18c447808b1496 0xbc4428879001a 0xdb411b8800805f 0x121415286770a7e)) (q (w 0x18c4398bad07d2 0xd6006808b10ea 0xdf439186cd0e41 0x21cc24282a506f6) (w 0x34045887500c6 0x23401a8404811b 0x12142b08081090a 0x15144b488fa806b)))) (q (q (q (w 0x134415285570a7e 0x294c242867706da 0x21d40458035011b 0xd6006806310e6) (w 0x18c445814b1085 0x44e166816481df 0x4d426a8b530d01 0x204208872f0226)) (q (w 0x354c077897707ce 0x19dc49f80631116 0x22c2a1845b090a 0x55c10c40ef801a) (w 0x9a418580cd06a2 0x19941d9866d0782 0x1efc07740cd80c6 0x21fa01ac02f006a))) (q (q (w 0x27b4420806301a2 0xd4438806310fe 0xd6017800d0116 0x15845d581b90449) (w 0x29040f38b7281df 0x1ee4066849d077e 0x17a465080ef0362 0x21242a1889518f2)) (q (w 0x292c031888f18da 0x34031888f0116 0xbc01a888510f2 0xd60e88950805f) (w 0x3c0318b2b0fa1 0x164006802f088a 0x328c2314059801a 0x343eb8123095a))))))) (q (q (q (q (q (q (w 0x2122066c02f00b2 0x223c06681df151a 0x48c222800f00c6 0x3402c8ca30fae) (w 0x3435b84ad005e 0x16635b800c805f 0x424042809f107d 0x21c443a887310c2)) (q (w 0x13ac045800d00c6 0x219204fc02f02b2 0x336031887f057a 0x218c04286731081) (w 0x13ac00680cd1656 0x21604f802f02b2 0x11140078b2b07ad 0x2160068085001f))) (q (q (w 0x424040808d02d1 0x21c443a887310c2 0x214045800d00c6 0x27b405c408d805e) (w 0x23406685eb18f2 0x214017808b001a 0x1b2007c00d001e 0x21ac43c800d139a)) (q (w 0x22c343888501b2 0x1ad402c800f005e 0x20dc60f400d801a 0x15ca007c5430bde) (w 0x242c3c9863d041a 0xedc11e85711956 0x19a435d84ef10e6 0x3417c831f01fa)))) (q (q (q (w 0x1661d4841e805f 0x2163e880c31a61 0x132445188831111 0xac420a84990836) (w 0xd0c1508ca7009e 0x70409f8ce309de 0x9c334865d005e 0xc7c07f80fd12a2)) (q (w 0xd0a045c00d05f2 0x2a7464286c305b6 0x121422783a90e3a 0x352046c2f90bca) (w 0x72c256802f010a 0xbe045800d12a2 0x113c20b85e500b1 0xc8413d81a310f2))) (q (q (w 0xf1c046405985f2 0x22e07f8105090a 0x16602c88790346 0x352a046c58509fd) (w 0x23402c409f809e 0x222434f821c80b3 0x21c456f8ce30da2 0x221444084bd020a)) (q (w 0x174a02cc00d00b2 0x34b205cc71d121e 0x17cc2f8866301aa 0x173c1e5874d0a06) (w 0x15f42c087010e0a 0xf1c3e981cb03a2 0x15c41db800d090a 0x3543e640c38fa2))))) (q (q (q (q (w 0x128c3e640cd895a 0x1b6c3af810f0c5a 0x33433b80d30cc6 0xbe432e80c311e6) (w 0x1f5c20b87d3095a 0xaaa061c00d0f9e 0x30a066c2f90076 0x132a017c02f00b2)) (q (w 0x254418f8861004e 0x88202cc2f91176 0x113c0458047019a 0x21e443a8861090a) (w 0xbc02c82f9011a 0x218c0048870808f 0x34017804700b3 0x1f2c00487cc808f))) (q (q (w 0xbe006802f008e 0x17942f58d6f169d 0x254401381f7090a 0x11e17c831f01fe) (w 0x233c0bf8a9d0ddd 0x36841d383670a7e 0x3fc4a880270cfe 0x21e2045c2f9063e)) (q (w 0x11e1d781a3008e 0x2a424285e50161 0x2cc2054c2f903ee 0x355459940c38cb6) (w 0x2a443c40cd953a 0x68c02383af095a 0x26e420989e28153 0x21e443085e50212)))) (q (q (q (w 0x7dc1d780470152 0x11e00681a305f2 0xee01d89ab1969 0x3fc5a7827d0d39) (w 0xbe44a8831f004e 0xbe40fb82968153 0x194206cc5eb17b6 0x260c3458ba7093e)) (q (w 0x19dc529810b036e 0x1d1c054842301b2 0x2f6c39086fd0e3a 0x276417c81f70bd6) (w 0x7ec17c81f70e3a 0x311a06cc5eb17b6 0x2a406c80ef84ee 0x22042f581f717b6))) (q (q (w 0xbc17c8047110a 0x2a63668a52808f 0x1c1420b89070069 0x2f6c2428d6f0e3a) (w 0x1c8439180a90fa6 0x17ac01d8d6f17b6 0x1f5c3e987cf090a 0x522017c02f008e)) (q (w 0x150c0b284050092 0xc7c17e89c3190a 0x2dfa01ac6e5090a 0x355454c81b105a2) (w 0x1d5401a80ff190a 0x9cc3928aa10d4e 0x1c7439087230d8e 0x21340f28892806b)))))) (q (q (q (q (q (w 0xee00681c10a86 0x15bc3168c8d0949 0x3fc023c1d10e02 0x22e418e831f004e) (w 0x121401a867f05f6 0x17c42a286a08227 0x354c28a8192824f 0x44c2a18d450076)) (q (w 0x121401a867f024e 0x1bc6d68a988227 0x1514312867716d2 0x1f7441885030a7e) (w 0x44e24281130be6 0x4b64398061107d 0x18941b681438076 0x12140898b71063a))) (q (q (w 0x1dc0158a988227 0x1bc024840480ef 0x33ac4128d2c8093 0x198c13987511542) (w 0x17c40a1867706f6 0x121408983c70be6 0x2a3c41882728287 0x10c4696414b8cee)) (q (w 0x1cc42a28b310e9a 0x241c1c187dd0e5a 0x52c24283c70076 0xf1c0a1850308b2) (w 0x32089c4850226 0xec43c41438c4e 0x68c01781130286 0xfa403784048077)))) (q (q (q (w 0xcfc43b80348227 0x121408985eb1ade 0x116403a8906806b 0x17ac19f8d6f006a) (w 0x2a2443c4035890a 0xec0d180351092 0x18443f4035805e 0xee01a802f1082)) (q (w 0x21c203acadf0019 0x1d4444414381a2 0x210401d88850286 0x1f3201ac02f006a) (w 0x82c3e783b3037a 0x1f4401780350f8e 0x2cac3e6402f806a 0x1f5c3e7802f0077))) (q (q (w 0x3344b5402f806a 0x1fb201ac08115a2 0x15141ff804b1566 0x19e41da813280eb) (w 0x142414b80fd098e 0xe6c03a89651b42 0x19a40e184ef0f5e 0x20454c83cb12ee)) (q (w 0xd40d8821f090a 0x1aec00681a3082e 0x1d6006802f0cd2 0x34f2066c08b054d) (w 0x3341bd86630b36 0x105c03a8677113a 0x87c0408a990346 0x15dc0064075805e))))) (q (q (q (q (w 0x227429e883e819b 0x12b4066884d0cee 0x68c33480750b72 0xbc0408a9912ee) (w 0x151428f4075801a 0x25c46aa81090a7e 0x3360408b0912d6 0x276a099c5cd120d)) (q (w 0xa1400e84c50c96 0xecc32c8a010a6a 0x7342ab81328287 0xbf44fe8bed063e) (w 0x2e4c1e88049155a 0x1ebc0a188610212 0x19a40e084ef10e6 0x12140408a990796))) (q (q (w 0x3340d88335043e 0x882066c00d0346 0x20e455089db05ee 0x10bc263851f01fa) (w 0x2422d8d450a12 0xecc277887d1456 0x68c33480cd1126 0x87c0408a990796)) (q (w 0x18bc03a800d005e 0x1341f74075801a 0x50e4848878819b 0x1d423c800d1146) (w 0x147a03ac00d0cd2 0x283c4b282df0cfa 0x226c4bb83e3090a 0x2a642f585030862)))) (q (q (q (w 0x35bc21885d90102 0x121454c85eb0a06 0x68c4bb83e30102 0x19a4017807508f2) (w 0x50c006414b801a 0x150c32d80168287 0x50c45188791496 0x68c03a814b0b22)) (q (w 0x2b7c444402f805e 0x8aa017c00d005e 0xc6c3a486c9013e 0x1d64b486910e42) (w 0x27e163826f020d 0x424083c2391ad1 0x20433b809f06da 0x332422689a48287))) (q (q (w 0x3fc03a84f3046e 0x2046768b090212 0x11e4017414b8cee 0x1f32017c00d0cd2) (w 0x53601787db01be 0x1c8469686351569 0x150c28987470ea2 0x25ac2b18b331662)) (q (w 0x5320a9c48516ba 0xec006866908f2 0xbe01787d70f9e 0x224a01cc0390f65) (w 0x299c4b4403b94ee 0x52430b414d8472 0x2b0467041498006 0xbe427f813f13a6)))))))) (q (q (q (q (q (q (w 0xf8423b89a482d7 0x12841b6828c82ff 0xc44e284150bda 0xc61f2813f19c6) (w 0x1fb20c3c50d11f9 0x58c0b380ff00de 0x3340b4418d8c2e 0x33623b83fb031a)) (q (w 0xba0c6c0611099 0x266c05c418f81e6 0xdb44e989dd01a6 0x1cc0db41918cee) (w 0x1c8405c86fd0052 0x34c59382391232 0x1ac6b340738cee 0xd046538603009e))) (q (q (w 0x41407f815b12f6 0xbe433b80d300e6 0x24641be80b880d7 0x64409640739352) (w 0x2e4035812c8173 0xfcc2bd40b98aa6 0xf44418804908a2 0x19dc1b684891752)) (q (w 0xba024c1090472 0xd5a05cc18f0172 0x7bc0fc412d8472 0x56c4bd83410572) (w 0xbe411f812d01fe 0x1260248142825b 0x1464115831907d5 0x1b0c3ba8d4b009e)))) (q (q (q (w 0x1c7439087470ebe 0xdb403a80ff0102 0x13e07f8081113a 0xf2c4d780cd0c3d) (w 0x34140e585cf0b62 0x21840278571156a 0x21cc6768b090212 0x41c082804e819b)) (q (w 0x3114516414386da 0x1e4c22886070086 0xf2c1ed89af0c3e 0x34140e585710b62) (w 0x50c1bd82fb156a 0x41c07e80ff0392 0x2fc02488611402 0x334096883f0cce))) (q (q (w 0x20433b836d013e 0x2184296800d10e6 0x19dc04f80cd0092 0xbc2a980b90102) (w 0xde439c40b9831e 0x170456b8aa9151e 0x2e60c786870172 0xc92066c6b110dd)) (q (w 0x352a083cc9f079e 0x56e364814387d2 0x165a083c0ef020d 0x364139833f07f6) (w 0xdb45f0823902d2 0x9420241918cee 0x294c2328237089a 0x4242f586771306))))) (q (q (q (q (w 0x2ab40b3419381fe 0xcfc2cb83e907f6 0x64c5c7837b04e6 0x64408280ff01b2) (w 0x19dc1b68a5317c2 0x5260a481d08323 0x1bdc37a87030dc2 0x18a41f481b70642)) (q (w 0xcfc2d385970912 0xdb45f080d904e6 0x65611c81910cee 0x165c24483e90701) (w 0x2e3c1bd8273067e 0x65408280ff0326 0x19dc1b6819101b2 0x154c0c78be114a6))) (q (q (w 0x41a06cc0b9005e 0x8e413941078bd6 0x64c27980748323 0x1240c8810501fe) (w 0xdb404f89830296 0x294c44d86770bd6 0x3640c7808117c2 0x21d405c802f0aa6)) (q (w 0xde433687bc8093 0xc2c0b2831f00fa 0x16bc615813505ee 0x13fc426820b0766) (w 0x3402481c10076 0x1c441bb86c28173 0x199c05f852881b3 0x172c0b2884d0272)))) (q (q (q (w 0x2e40408b091486 0xbc2a981c10076 0x9ca05cc00d0092 0xc7c25986a308b2) (w 0x1d4c08386290c42 0x60405c83af0bd6 0x34024802f0aa6 0x248c4be8d308173)) (q (w 0x41e006845b0012 0x7c0b2889d07ed 0xe405a807d1752 0x210c33b820f0526) (w 0x16d200fc4ff0472 0x2ea4418889d0622 0xe633b848900fa 0x2842a687e919f1))) (q (q (w 0x21c05782d70166 0x24543d482ed028a 0xb540bc407d8a5a 0xecc1a883c10616) (w 0x1f4333820b015f 0xa4c08383790072 0x242a9845b041e 0xd4201cc00d0472)) (q (w 0x82c1d980af1282 0xe400f407d8cce 0x184308401f89fe 0x3427f801f137a) (w 0x82c1bc80ae803f 0x222c4228ad70cce 0x7e27f8687003e 0x282c0db8b5f0b39)))))) (q (q (q (q (w 0x2b201cc6f90e3a 0xe4057c40b081e 0x59409c80d90ee2 0x2c240348a430b96) (w 0x242a9801f0102 0xc200fc00d0472 0x9ca018c3e51332 0x8e45f0820f0b2e)) (q (w 0x7c01883e51332 0x7e024802f0172 0x1014295847f1a31 0xa740b08ca7055e) (w 0x338c0b5897312f6 0x60407f8105027e 0xec0c6800d08b6 0xe9c2d44031801a))) (q (q (w 0x4fc67187c512e6 0xe622d80ff020a 0x243a385c501b1 0x20407f8105001a) (w 0x1bbc34185d48167 0x352c3b283908173 0x59c33f82fb0e96 0x6dc28d80b90372)) (q (w 0x2fc05986f90ee2 0x20401c884d0cce 0x3fc08280090062 0x3401d845b0302) (w 0xbc00f85530382 0x3b2018c00d0092 0xfb44cb82cd02ba 0x2401883e50bd6)))) (q (q (w 0x7c082800d0092 0xe6035816a8063 0x25143ac8d650805 0xa4c09e899a80d7) (w 0x2ce33b836d12e6 0x34004889d00d5 0x1c742e884e68173 0x1bc642899b0eb2)) (w 0x2cc05c867706da 0xe622d86770072 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,17614035657403322143307737144580259844),(3,10847144930335655264275),(4,8120885333),(5,58829375463477),(6,983093),(7,3800466176180469571606),(8,1130524467246309524),(9,14631420108),(10,73752592536779443186270356),(11,2150190462048136699010204857344025),(12,53327991832593),(13,1085494518084902952),(14,9798992004),(15,8855121764649909035028),(18,2292174755704897595169913910214665),(20,37936842579973),(22,139102516093015),(23,131956428963893),(24,8855121770701249749017),(25,1013427026428895353),(26,279806488991631800621626236932),(27,9298113842796908961817),(28,170159960956097680440912995437796439244804),(29,126452159684710),(30,73753035240609066991657012),(31,16979255381),(32,14294614056),(34,123709286195286),(35,1360484308434705698642897835295268796627042308),(36,8855121764652123856921),(37,34088551882759),(39,93547249999298835289946083367054047928785252567392260),(40,1253428),(43,72846303851786316103983144),(44,123159530381408),(45,4612194981815968645175),(46,123158658531478),(47,100615582384214),(48,131956898979880),(49,2040039),(50,1013427024415465512),(52,562979093499682836),(53,2150158273491384414333011817988100),(54,136905304703000),(57,170158797800362779108716348274479884042244),(58,11419342031399800816760998730594809599937950580740),(59,508960086690045957),(61,1139537714083192985),(62,1040432122793623572),(65,8560329682326978748456),(66,527412028302549401343434752024),(67,1080944184649654312),(68,689131016530862120),(69,3578938598716579684377),(70,30831187460366751316115481),(71,84121834528808),(72,84122371432488),(73,846777347071942797),(74,684622468900487209),(75,136905304801392),(76,1071984270166769830),(77,32039854985043495440547856),(78,8388993063),(79,549501280100622344),(81,959367336211947560),(82,132503769112729),(83,6752197464743005823016),(84,123325376026403963499503713),(85,1139527815391248529),(86,105181158474429108314603596),(87,1567321396983103572),(88,37480869849639707835056174),(90,117110270361640),(92,170161456479579707403757371405762484568068),(93,68727060750415),(94,8523220015354830086276),(96,1044931881714384936),(97,14942425707938784731206),(98,8389255176),(100,1135023659967504409),(101,563017027187785773),(102,123709286219860),(104,824227458869682263),(105,67073900716079),(106,5608368711287790272536),(107,8892312542607792283784),(108,982955220793479184595938246662),(111,9334737104521325355032),(112,4612190479866280001621),(114,262462028929455148593148272647),(115,37783101218977171030482953),(117,959379433189441681),(119,62129789444141),(120,131951395651636),(121,15100510294),(122,71334445664062866655125668),(123,309517049565559564241887109145),(124,1085495068713132084),(128,1842018978516606982),(133,563012083211141226),(134,123155570753623),(136,3800466176180469702681),(137,56630217744391),(138,73752592523232904739479631),(139,5645379307872887152680),(140,1139534963693428788),(142,117107988783156),(144,134155519828121),(146,9298280535908988756055),(147,67077793390671),(148,10268360756),(149,846766898892406836),(150,20771337505746721876987283508071440392),(151,14295408692),(152,127557644099636),(153,4575269963521610596396),(157,16624648665753294066606101),(161,11953954076705433903108),(162,8117526762516657520753),(164,48522460568961253736570072002130550790),(166,7969952814323684827189),(167,10268893316),(169,20771479608898642668800342889578463264),(173,122415693190057910044000260),(182,33854018585804027250196524),(183,20605326109424016769149425589367939092),(185,309518863655463442462242431001),(189,1787976884513071108),(191,508954591950610457),(192,68177841971287),(195,563012082338586711),(196,8892371075659052679208),(197,9003002016996204372112),(204,5132004293359403101890431344058504),(206,16712015912),(209,16107004001),(215,309521886191328365325746274324),(218,20771479608894108717257859321959841816),(221,12685000756),(222,8523251546599468048471),(224,9334737114967692730421),(225,1139477233024032823),(226,139103657689190),(234,70124560519167615516966952),(236,74357793388417197140197542),(237,11073388584),(239,463924093772029993),(240,2535563670040953260794049395326994),(241,11074052148),(242,1040432125545472040),(246,56628003282952),(249,56628070391815),(250,8744716073670656098356),(251,56628540227631),(252,262462330939540110118888816646),(253,60480052191239),(254,88859848194340626935234600),(255,4132561606655657492524),(256,7969817682696907923569),(257,100617059360808),(258,96218475716648),(259,127005338427432),(261,127005875298344),(263,68723033874452),(267,16980090932),(269,13429792697192867651637),(270,37783396483990237567705143),(272,37480611401553047779131412),(273,118781573940566444449562664),(276,562979093499682854),(279,127005875183656),(282,16711123030),(283,262474421489111940855482228757),(284,68723436593172),(286,127007888285736),(287,238718270792998917),(288,792724804889280552),(289,1044931881714614312),(290,33854018585810625662386222),(291,20771479608894108717383961211843190808),(293,1044931881580167208),(295,307041169856085833996399394848),(299,4132561614353581309996),(302,1806001728584532012),(303,508936997617082393),(306,1571790908461334574),(307,123709353918617),(312,12483674284),(313,3910993502292410744876),(316,144295842370696156139767130471917680738310),(319,68727664771117),(320,32039855016569794759639046),(321,1393950400650893811374437990091773318988636178),(322,139102516289669),(325,463924093771784199),(328,1315075283132653589),(329,37782842982576186873790508),(330,136901412257846),(333,6912614447),(335,12752126126),(338,508963388110790697),(340,648571678426931225),(342,8322211925),(343,1764745439023238241396491630592018),(346,68727664648261),(347,127006882062376),(349,27808467073957205939494936),(354,104465886920839),(356,8892371083906329796648),(358,1842001386330562566),(361,33853833920188962826453008),(362,11879702568),(364,132503030849576),(368,11879686184),(369,463918594938707993),(370,8560329633398039961622),(371,100615582785669),(372,132506654793881),(373,1548340),(375,16174686248),(376,68726389661775),(378,1117024664621465641),(384,30239120072723),(385,4612185974616713781292),(386,12282388532),(387,12550823988),(388,12013690932),(391,2150150837085366486082543937691666),(392,37783101318059662709833774),(393,12751110193),(394,136905708208168),(395,25995041347460474903633926),(401,563000535184474158),(403,544997682687844369),(404,103365100077108),(405,1098981675118133300),(406,2535563674575421231051835860959276),(407,1098976176620339252),(408,16175145000),(411,563008233846571060),(419,53332153114644),(420,53332421566486),(421,168797667967603080935804582262497131773958),(422,227806658857729833640933883910),(428,69518842933483376707182616),(430,70126220433357937568047126),(431,53332018831430),(433,1139548159443697837),(434,1139537707438628919),(436,5645379307872887906390),(437,136904633532512),(438,563017031214342189),(442,15033639008),(450,309518259192499581506027970604),(451,12685107252),(453,562979093835259945),(454,12819292212),(457,135800693096500),(458,138546787590196),(462,62129319977008),(463,436896998315450393),(464,16980287540),(470,131956026753228),(472,1117026855590109201),(475,15638257704),(476,232759024621528839717696741380),(481,132506789404712),(486,1564844),(488,46734613094405),(491,16710942744),(492,562979093499682824),(494,8322285654),(501,53882311630898),(508,1134991228871409788),(510,972861642219069526),(520,1837526928123871308),(522,67625804152854),(524,319785813670150151),(528,120406322233476),(529,14646962521644095184916),(530,12819005492),(531,1099005863433969763),(541,309517048384945420577664040964),(542,9076843046387410673871),(543,1080990918389432360),(545,53332153114679),(546,15033171992),(547,824242854582984790),(549,56630687965263),(550,8389271631),(552,8389255239),(555,33854018585813373099032620),(557,7584014415),(561,972861642084098088),(562,32040076422541273759072332),(570,2271892347914856051129993424060432),(577,136355548995681),(582,47833319546887),(585,123709689569425),(590,1548462),(599,67077122310191),(602,12483698833),(603,9003092038407055286289),(607,4612172460519162552345),(611,990910679573102740),(616,563012082741149773),(620,2007092),(622,207992666979528472166138044437),(626,9298240004068003446824),(634,1085494515534463016),(635,2292174754797133215703933332373508),(636,32040076413530775432560667),(638,138555110064225),(639,30830818381368988665061396),(640,130857387352104),(643,137454054760658),(654,2662693),(656,563001636575420442),(657,136353670103056),(659,14832804046),(661,62128245579783),(663,15053020595190955098129),(664,132506654711860),(672,20771479608895015264152213141454250025),(694,571978776448130820059064344616),(698,563003285439995957),(699,139100435718198),(701,2535563671553217339956758638018564),(705,309518863323381509590119522345),(715,56629546967087),(721,131950388846644),(722,170158797496191007935984131690115557900292),(726,103366374359080),(728,1062973771169169572),(731,100059182432280),(733,562980193548214313),(734,563017030140862524),(739,1787967539536666642),(740,8214685406528861097210794939351072),(741,391835709247488007),(742,6308732987),(747,1639371844329504812),(749,563016480116621397),(750,37783064338996525166714933),(764,13503521126143398363182),(769,14905532219789083598901),(773,9298113876332685008950),(774,139105000063189),(776,116560447348790),(778,84024144933895957916082194),(779,29138736037893),(780,4575287984517189845036),(782,139102449172496),(783,43985028849689),(785,626471412470813042770552037470),(787,131956428742777),(791,131949784932449),(800,170158797699034920383485262300509718806552),(801,7181492262),(807,1044962119425319062),(810,104466222538792),(813,8389238854),(815,124807187562548),(816,1098981675453677620),(817,14610384314609596538926),(822,104466222629009),(825,463918596079673369),(826,25389656068923175989297158),(841,7859002108066067292200),(842,972861642218315816),(845,16912310364),(862,213856219611140),(865,218254266122244),(866,16710893654),(867,1751958533056086060),(868,222652312633348),(869,3318039),(871,73753035303646265017843804),(877,3252501),(879,51682885181459),(882,3252503),(888,3318043),(894,3318049),(895,3350817),(898,3252517),(904,3252519),(908,1769972931565568044),(909,563017030140936269),(910,1783483730447679532),(912,1819512527466643500),(913,1842030525603495980),(916,1769972933713313868),(928,16040648841),(932,3318085),(936,3252551),(938,1824016129241759820),(939,14647120165776485146642),(940,1783483732595425356),(941,14757823148216879308818),(942,15052948535398095282194),(943,26643054691),(946,27381252195),(947,26374619235),(948,27112816739),(949,3219805),(951,3285359),(957,3318111),(958,1112516665537757236),(971,436895898266837017),(979,32989308706842),(987,139102448910420),(994,47832447131655),(996,8560266648430977515572),(1009,14942425710138411982924),(1012,105015575674934),(1016,1130530513351917630),(1024,262461424171356899304313880582),(1030,120410818969748),(1059,123705259687960),(1063,309517049934656576951461183520),(1064,563012081197359145),(1066,16979533920),(1067,262472608284849950850843598852),(1099,277332119812184743360990658604),(1101,3911173644628170973209),(1102,563017031214538760),(1107,56631157776466),(1110,8389378110),(1111,51682885672982),(1113,1002760449472315026431040233493),(1114,309517049934656594545794801717),(1116,382838957635182617),(1119,56631157776406),(1120,51132458631176),(1121,1071984270166614182),(1127,34088551882774),(1130,1121499673254854708),(1132,138555176222816),(1135,824242854582845526),(1138,51682885673030),(1140,119861063303365),(1142,360325355799781397),(1145,30240126828564),(1146,9003074081738141540485),(1149,32039854985043497118449708),(1155,4575269945379467411500),(1156,1139542655241158743),(1157,1139529467276443796),(1162,120960574783635),(1163,88859811125191751070040070),(1164,30238247649287),(1166,972861642084851847),(1167,84122774044758),(1169,8389361724),(1170,689131017068421206),(1177,1008915730689867918),(1179,53332153090118),(1185,4132530091355816509444),(1186,32039855012066195602448388),(1188,1121500773102043188),(1190,563017029201076269),(1191,1787985682753593353),(1192,32989040255012),(1193,14905252968024146075666),(1194,53332153114694),(1201,8389492828),(1202,62128917299292),(1203,9150620954450769625110),(1204,68725651234869),(1209,6107619350),(1210,62128917102600),(1211,508960088904769561),(1213,30240126844950),(1219,436871705521209361),(1220,8892402627796626964589),(1221,549493036447866899),(1224,120956615032884),(1227,495452589698629654),(1228,7181492294),(1230,1297059234885861385),(1231,382836208453320729),(1234,43985163067417),(1236,32989040254996),(1239,38487470710809),(1243,8389378095),(1246,126458065264742),(1252,12752126013),(1253,8560329682331609342039),(1255,11946467380),(1256,463893304023654407),(1257,30238717452295),(1263,9002984002601855647837),(1266,262460819782225059435908317188),(1268,391851654649405462),(1269,309518863839930868903740555308),(1270,463918594066292761),(1271,1044959372659425413),(1274,534836343844368509610429292553),(1275,2535563671855190409825249164050436),(1278,29139474259987),(1280,14295687315),(1284,14295687220),(1285,14610330271413866733609),(1294,116556286443604),(1295,4095641104608263618604),(1299,508963387439767593),(1301,16913170556),(1302,8389509214),(1303,3911124121526621863942),(1305,1013430876934627473),(1307,972894630654935133),(1309,30829600855720029130375172),(1310,62126970511368),(1311,62126970707985),(1313,391843406902665236),(1314,247720521171632135),(1318,8560329635047307460663),(1320,1013431976446238865),(1321,68727060881502),(1325,1639371844329447468),(1344,8781650092566125265041),(1348,100612226949207),(1351,8389509182),(1353,56630687506451),(1356,62128917086216),(1358,1787959290313760772),(1359,12617908287),(1360,6510305342),(1366,3173083187703512612868),(1367,2287643990609495269397),(1369,34088551653395),(1370,68723436593188),(1371,30240126918697),(1372,134702926586022),(1375,56631425687559),(1376,1769943792292634630),(1379,68726725271643),(1380,391843407506776071),(1383,7584178256),(1384,22542136057878),(1386,807167736395659412763515887655),(1387,16912310332),(1389,8389484636),(1391,139103254290528),(1392,8187682863),(1394,824227458198544471),(1396,277330607363507519032045912080),(1397,36876001039406278252265522),(1398,463909248687333417),(1399,37782842996071042568798252),(1402,463901000940683289),(1404,123315045764145496264917068),(1406,11732678730510846312494),(1407,876638),(1409,67076719501344),(1410,53332153065480),(1412,22542136057876),(1415,22542538678277),(1420,67076719501374),(1421,7382483003),(1422,67077122302031),(1423,116011228913830),(1426,119860593524822),(1427,68723168157741),(1429,62129319977047),(1432,1824016129711661132),(1433,1783483733065326668),(1453,20771479608896829021843539257555632174),(1454,68725986926624),(1465,56631157776422),(1474,6912958551),(1484,1139533859148005463),(1488,33539064520726),(1499,549493036112338997),(1503,927850936927461527),(1510,21442624430087),(1517,7382458423),(1520,68727060881470),(1526,50583239565331),(1532,262470492369517728868474404903),(1545,499953990302744639),(1556,563017029335531597),(1557,1040435979809603750),(1558,262472306053440099686055247892),(1560,32039854985043497454067756),(1563,51682885427219),(1564,563017031214538822),(1570,20771662150582959212592493219796893702),(1574,10773132748769539981316),(1576,563017029805056045),(1584,68725987008559),(1592,563012082741289047),(1593,1459212464192790532),(1595,3136266277794537988117),(1596,68726859505751),(1598,124807321936022),(1602,218254735982601),(1608,1992356458997481521156),(1610,32040039493016630860300332),(1615,29140346839060),(1619,30829305680793252013326340),(1623,56631157776439),(1624,508963389050380329),(1627,1085497268072259748),(1632,508963386433019926),(1633,56628540252207),(1636,32040076413534074370113612),(1641,3910993503941745344556),(1646,463901001410486280),(1647,9076870067985173766183),(1649,391847256133115929),(1650,56631157776446),(1653,68725987008574),(1656,13826056329),(1659,53332153065504),(1663,13503566162689428013134),(1666,68726724976693),(1669,13503521121195059208270),(1670,14647174208971610841094),(1674,3099395315889243996164),(1685,26391030824985),(1688,8389492796),(1690,6510313551),(1697,60480052510807),(1698,62128917282903),(1700,17614360175956980680733000241349074965),(1701,1459212463454093316),(1717,441397847553171506),(1718,824220861128753239),(1719,62129789599789),(1727,26391030702085),(1734,382836208453361669),(1743,32039855025580842439712786),(1744,6308716599),(1747,138554639351904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613087 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x22cc17d876907d5 0x2403a80b9009e 0xdb422d80ff020a 0x19dc040889d013e) (w 0x3fc0828039001a 0x51402186bc8073 0x14241bc876d0f6a 0x2b6c56b80af0912)) (q (w 0x2401c8acf10ce 0x3434380ff020a 0x154c024801f0062 0x9405c4039805e) (w 0x19dc22d8b850cb6 0x341f289990012 0x41407f80310072 0x4b200fc049003e))) (q (q (w 0x115c5474025956e 0x2122018c273115a 0xe644784ff00fa 0xad40db84810801) (w 0xe9c64a86fd0093 0x1bc5e680cb0c06 0xabc65384df082a 0x4fc671897b0542)) (q (w 0x228c44a855305f2 0x3fc082800d1212 0x18442440398072 0x21e4017888f0072) (w 0x1e3410d4039803e 0x1f1407b82cd12d2 0x196c3ac404f9486 0xa4c4db854909ae)))) (q (q (q (w 0x59409c80d90e3a 0x2042e5823900d2 0x3448488a3009e 0x7ac622407d912a) (w 0x34ac116831b0632 0x2044db8ae10a92 0x1e2a059c67701fe 0x341410d84331166)) (q (w 0x13c04080750062 0x2cc33b80ff020a 0x1f403ac08107b2 0x242445180090aa6) (w 0xb1203ec895001a 0x1f401c40b3842a 0xe600f802f10f2 0x2a3a03ec01f10f1))) (q (q (w 0x83c50f88fb0b2e 0xf941788b850cb6 0x253c03540b98472 0x196c05c8759020a) (w 0x2a4c1f282f1170a 0x242400488a300d7 0xe400f889500fa 0x51c48b401f801a)) (q (w 0xbe421d80030002 0x26a433187110dca 0x19dc069801f0fa6 0xe600f802f108e) (w 0xe4030c0610f8d 0x100a01cc01f0fa2 0x8c316891709aa 0x10ec3af80010052))))) (q (q (q (q (w 0x198c38888f305f2 0x19dc069807d9352 0x1f443e9803900c2 0xe600f802f108e) (w 0x21205fc01f0f99 0x2d6a042c9510396 0x18b401084a1113a 0x198c36d875f021e)) (q (w 0x1c3c003808506f6 0xe43e985530446 0xdb422d80090f96 0x2fc06982f90fae) (w 0xbc4238677001a 0x7c3e88061003e 0x7c423802e8073 0x16c06887c6805f))) (q (q (w 0x1f5c00480d507ca 0x2fc006801f0072 0x8e4123832c8073 0x2baa02dcab70b76) (w 0x128c0a0806192e6 0x25442e881cf09ee 0x21633b82f91a62 0x16c042831b0369)) (q (w 0x1f5c3e3805b88b6 0x3400480390fa6 0x7c05f80df0fb6 0x27c64a8aee810b) (w 0x19dc1b680e7113a 0x3244251806081b3 0x16c41e5848d13ee 0x73c2e785d10ae2)))) (q (q (q (w 0x2ad468289690396 0x19dc06c82fb0472 0xe43e987d708b6 0x1f2c06f87db0fa2) (w 0xcd400680bf0012 0xa0a030c01f010a 0x42c4cb859701ba 0x2e1405c85eb17c2)) (q (w 0xf94006800908b6 0xe4030802f017e 0x7e00f87d70fa6 0x7c017c6af10f9) (w 0x234041884c8073 0xf0c6d3800d0076 0x7c0e0800d0076 0x250a030c00d0072))) (q (q (w 0x20e17c813f047e 0xc3408d80bd01f5 0x742ef81350952 0x73c4f78cb71286) (w 0x79c10a822b0396 0x18142b885ab1396 0x250a042c5430102 0x21442640bd8c2e)) (q (w 0xec30285430106 0x7a041ca2b001a 0x20c44480858d72 0xe403081c1003e) (w 0x14fc1c24061801a 0x2d745818cff0bf2 0x156c02340838cee 0x2544491810501fe)))))) (q (q (q (q (q (w 0x2c9c17c86771352 0x1d6c2068d0a808f 0x3fc03940bf8eae 0x1d7c31680bf0006) (w 0x11c1bd866304ba 0xbe4111878f0106 0x11e33b80d3164e 0x1e3c3c88ac10845)) (q (w 0x34c593808313a6 0x113467f40738cee 0x12b443a80468107 0x144c48c834c808f) (w 0x11c4308109133e 0x18140308871164e 0x2d2023c83f003e 0x34d40d740b5847a))) (q (q (w 0x21840848513041e 0x19dc3028873016a 0x18400f804710e2 0xf640128072808f) (w 0x181441f88750102 0x21c40238061003e 0x2b8404e822c804b 0x15d42c140738cee)) (q (w 0x1cc1ec803112d2 0x32dc431409d8102 0x341445c81cb0b9e 0xf64018837b156a) (w 0x27443f808100e6 0x18419a809d8c0a 0x11c0128875003e 0x1bc0244025810a)))) (q (q (q (w 0xabc2a48c310dfa 0x2f430186c9179a 0x41407f897312f6 0x4fc67180d31102) (w 0x19dc04684ff164e 0x264103829e808f 0x17a41d2813500ba 0x31e417788ad017a)) (q (w 0x210c42083c30a86 0x18400f8605008e 0x8e40184047804a 0x1ae40234031841e) (w 0x277c4914047803e 0x80c1bc8b1f1572 0x1261d9829f0782 0x80c43181bd10c9))) (q (q (w 0xbbc1d9829f0092 0xecc14c829e8093 0x170463c888080bb 0x3f4084804880df) (w 0xcd4302805d0062 0x19a4277806f05de 0x7c0128061001a 0x11e00f86b9008e)) (q (w 0x1814037804f0139 0xb343bb80ae8093 0x243e2804f1486 0x1d4018404f801a) (w 0x13c04080730012 0x9945474031801a 0xc412d85c1015e 0x1cc0248553009e))))) (q (q (q (q (w 0x18402380810012 0x7c3028025001a 0xc61bd808a804b 0x10ea023c2f91a91) (w 0x7dc59380470c2e 0x7fc4b1404985f2 0xa4203847d0ab6 0x108c0248a9d02be)) (q (w 0xbe40fb871d008e 0x1d72018c031164e 0x58c07f82cd097e 0x7ec2c98557067a) (w 0x2b6c57f800b151e 0x16fc20785c10b86 0x16241f5400b8062 0x7fc5638963145a))) (q (q (w 0x101c1f184810eaa 0x57c0db80290806 0x12437e8423153a 0x7dc11c87210e3a) (w 0x13e2018cb2705f2 0x2f6c3d384330bea 0x11c1bd8d0512d2 0x2c44080310212)) (q (w 0x2e17c81f7164e 0x2cc423e81130291 0x9cc3658705115a 0x8e443a87210e3a) (w 0x18540b24031841e 0x1c8438e86cb190a 0x27f41908629095e 0x272418f404790ea)))) (q (q (q (w 0x12bc5478629074a 0x19dc02380310bee 0x7c302800b05de 0xe4012820f0472) (w 0x22b41f480c28063 0x11e39082730d92 0x11f45ae82b511d9 0x165c29f82368093)) (q (w 0x1242fb8a8f145a 0x14342ee404f8cee 0x25142e3405d92d2 0x314428682370eb2) (w 0x3fc0828109163a 0x17402386770092 0x41458e8875009e 0xc433b804901fe))) (q (q (w 0x181401280390016 0x2e0428871003e 0x882018c74902b5 0x2dcc672862b0542) (w 0x266405c8543126e 0x2e64444403987ca 0x2e401c80478d72 0xe600683e51332)) (q (w 0x350c45f85f504f1 0x266454985430516 0x32024cb8507ca 0xe4024806b008e) (w 0x341f289990012 0x1262bb884c8073 0x9400f80390015 0x7c4321889a8017))))))) (q (q (q (q (q (q (w 0xa6c64f89068073 0x8fc695832505f6 0x16246b5404f839e 0xc7c0e68619120e) (w 0x2ab417e89fd01d2 0xe443a8165009e 0x13e1f4808103da 0x9cc116858f151d)) (q (w 0x13c11c806905a6 0x2040f6803910ea 0x173418f405d8032 0x7cc55f82d30c52) (w 0x184099880080c3 0x73464f8d2a80c3 0x18411c8aee80d3 0x6402e89a50ab2))) (q (q (w 0x21d403481651612 0x6604081ed0072 0x200418f8629157d 0x6dc063822c80bb) (w 0x1d2c31686ff0b16 0x30b42328c7309f6 0xbec1b085cd047e 0x2c2430c89070bea)) (q (w 0x21d40f6805d0032 0x10a4040816500d2 0x13e02789af134a 0x152c20481ff158d) (w 0x1a94351877b0bea 0xdec33b872104e6 0x7b400c805d009e 0x2040b2803910ea)))) (q (q (q (w 0x9400f860500d2 0x1d6c31640198016 0x2040188720809f 0xc607f81050212) (w 0x1e2c35e87490285 0xbc4b4821b0f12 0x41408486050062 0x21d404081ed01fe)) (q (w 0x352c2c78afc8063 0xc743a587370c4a 0x8ac13b82cd1582 0x9440e68d2b13a2) (w 0xe408281090062 0x7c00c808103da 0x11a00cc00b004a 0x5c004854300d6))) (q (q (w 0x269422582e30852 0x6400683e51332 0x2e00f80250016 0x1d0446140178f9a) (w 0xecc0c48c2b0592 0xbbc1e187c70416 0x134c04184008033 0x8c316891709aa)) (q (w 0x143af80010052 0xbe447982390e3a 0x88c38780070f1e 0x1002002c67701a6) (w 0x114422680290042 0xb9467f871d02f6 0x9633b80d31b42 0x150c018c6b90f9d))))) (q (q (q (q (w 0x88c3c78005004a 0x1f4c302867701a6 0x6406f87db0786 0x5c00f800b0fa2) (w 0x1f4400f8019164e 0x2c00b80df0fb6 0x163c23e87e2800b 0x51c201840712f6)) (q (w 0x401480230033 0x1c84371843b0006 0x330c47982390e32 0xa401080188047) (w 0x30c51640038006 0x38c316858b0b1a 0x6617c86770602 0x6408780010005))) (q (q (w 0x330c12e87210dba 0x2ad426e83408003 0x2001c2f9074e 0x8c00187190dc6) (w 0xbc418183848003 0x665c283e50cb6 0x863e38a890061 0x3543e9801f0032)) (q (w 0x3400280170012 0x2c9c01040238016 0x2406a8023003e 0x5c006800b000a) (w 0x19dc4a68936800b 0x8e2c189688043 0x1c6458286f71339 0x31e4011884f02da)))) (q (q (q (w 0x340048c610a86 0x2406a8031004b 0x1f4c0028017001a 0xe6005801f0c0a) (w 0xbf403880791475 0x9341ec85bb0452 0x35433b80390196 0x3400280170012)) (q (w 0x8c39040398016 0x11e006800918c2 0x177403f81ed11f5 0x1d54023865b08ea) (w 0x245c282f10cb6 0x11d2023c3e5001a 0x11c1ec802100fe 0x245c282f10cb6))) (q (q (w 0xe4023c3e5001a 0x1400b800901aa 0x7c302800b0fa6 0xa444d44005801a) (w 0x334431400b92a2 0x7e15b883c802f 0x33201cc18110e9 0x2b7c1ee8009005a)) (q (w 0x18628a8af880bb 0x1a61c5862506d9 0x14840d9847b112d 0x2cc42af855d145a) (w 0x1ae36386f50e42 0x186436387010015 0x2efc02b400b97b6 0x1d6079837480e3)))))) (q (q (q (q (q (w 0x20e32e81210009 0x193a042c00d008a 0xadc0ec85ff177e 0x22e333820b0a02) (w 0x216002808506e9 0x22e2b883b70115 0x140ba869302ed 0x214041810c811b)) (q (w 0x53c0464083800a 0x119c0388004813b 0x184400f808b0a02 0x345200fc00d000a) (w 0x148c51e852b0052 0x19a40338091113a 0x340048677000a 0x4d41ae88ce80e3))) (q (q (w 0x87407e807102e2 0x1c35c886b00fa 0x2c9c06982230e1e 0x219c00f80170cee) (w 0x43400483b70106 0x1e0068085000a 0x7e27180650139 0x2140868007137a)) (q (w 0x20fa003c005001a 0x28c00240718146 0x1ebc09180aa80fb 0x5641dc4085800a) (w 0xc7c18e8027000a 0xbbc35d402785f2 0x9c1d283790782 0x150c2a98669115a)))) (q (q (q (w 0x2a7c526408b801a 0xde435d83c305de 0x150c2a98669004e 0x340168007095a) (w 0x6c3f440278b0e 0x6e01382ef0782 0x33c423483bb0581 0x13d42fe82070132)) (q (w 0xbbc1e1801b093a 0x15c05381888037 0x1aec00282ef0036 0x3401685530cd2) (w 0x262200dc587000e 0x149c4b185fb087a 0x18dc324818b0a12 0x12a40c180fb0c7e))) (q (q (w 0x23c0448091123e 0x48c17783c30036 0x15b40604027800a 0xf0c00284ad004e) (w 0x3433486bb05de 0x1a1c2c380070aa6 0x247c0c18116804f 0xe6c11e819b000a)) (q (w 0x9c00d887d0a6a 0x20fa013c0050246 0x6c0138057845e 0x27ac472401b800a) (w 0x150c63c808b1b42 0x34c5938687000e 0x47c48f40278cee 0x9c044c69508c6))))) (q (q (q (q (w 0x3433484e9000a 0x6c2c380070aa6 0x23e3578a2a804f 0x9e00d8605004e) (w 0x342c3862f000d 0x2240024027804e 0x9c51583650113 0x1c2a9866909d2)) (q (w 0x9e006801b0b0e 0x20f43058d4501c1 0x154c01381e500de 0x28ac2c380070a86) (w 0x8bc41e40918036 0x6e00280270036 0x6e00d803f0121 0x150c1a38c77115d))) (q (q (w 0x6c02b409192aa 0xdd200dc027000a 0xb9c46f401f803e 0x1ca2013c12302e2) (w 0x196c0fe870f170a 0x211451683e50bea 0x6c2a1808b1086 0xb4256801f00af)) (q (w 0x32ba00fc005001a 0xfe4046408b8a86 0x22c1ba84e300ca 0x1400f803b0092) (w 0x1f4006802d0036 0x140ac8000803f 0x2c9c6618875095a 0x600d801f10e6)))) (q (q (q (w 0x138c032891f0119 0x1400f800110e2 0x600f800500e2 0x17ac17c81f70015) (w 0x2e2f584851ade 0x2c032c6af10f1 0x6c439887507ba 0x2e00f800110fa)) (q (w 0x400580a30091 0x2152000c00d000a 0x28ac01d80490116 0x2402b400b801a) (w 0x6200fc687001a 0x18440048b2710ce 0x4005801f000e 0x2192005c00d0036))) (q (q (w 0x6c572801f8122 0x15e00583350002 0x400d801f000d 0x21aa003c00b066a) (w 0x1c00580d10d72 0x1402b83750012 0x5a003c001001a 0x1c01d82ad1512)) (q (w 0x3400d80010016 0xde405286ba800f 0x1434386691246 0x222005c00d0bb6) (w 0x1c022866909d2 0x2492000c001001a 0xb429a87af122a 0x23ca003c005001a)))))))) (q (q (q (q (q (q (q (w 0x30dc18789510696 0x56456485431b42 0xbe40068039000a 0x21f200dc001156e) (w 0x12b400d801f80ca 0xa1448f81988073 0x1ebc00384b5076a 0x66c25b8185010a)) (q (w 0x154c091839b0a6a 0xe43028659000a 0x4256801b10fa 0x1e0068049001a) (w 0x36c1ed842111d1 0x28cc0a283790cea 0xf2c51f87bd123a 0x56409182670a5a))) (q (q (w 0x2b2400284e3095a 0x1ae4451800105f2 0xf7402e800506ea 0x340248007001a) (w 0x296c2168406800f 0x31403089630bae 0x35c2488b248073 0x1722024c80d01d6)) (q (w 0xe403f81b316ba 0x1b1c39186fd0f12 0x140ac80230e42 0x6cc0a940238002) (w 0x1c8439186fd0152 0x8e201cc00502b2 0xe00281590006 0x455b85bb0045)))) (q (q (q (w 0x1214193803880af 0x19dc0018057024e 0x42dd84ad156e 0x22d201cc875001a) (w 0xcf41a484df08a2 0x1c740f086c3161e 0x150c0378003186e 0x154c2dd8ab719d6)) (q (w 0x15e00082f91592 0xb4a01cc4ad0072 0x35fc06284070a5e 0x1694250802900f2) (w 0x1d7c4c5862d03c2 0xbe4001871d0e46 0x16ec00c8677156e 0xe00281590002))) (q (q (w 0x6600380390105 0x8a4628850d17f1 0x56402380250042 0x318433b8001000a) (w 0xdd4010c5430e36 0x6441f8845000a 0x212435c80070cee 0x26c0a940258032)) (q (w 0x150c63881270e36 0x140ac867718c2 0xec4000818700d2 0x1c00086690cba) (w 0xdd4012883f108a 0xa60028019001a 0x14241ea8a330029 0x8e44b4814d01fa))))) (q (q (q (q (w 0x36432e800509c6 0xa432e83b10f52 0x64422883f004a 0x433484ad000e) (w 0x23c43c4007801a 0x2400d4015800e 0x141ba8611002a 0x1aa00ac00d000e)) (q (w 0x25ec026817d06be 0x1c844f2857b0de2 0x15d46c68ab717da 0x56443a88610a26) (w 0x141ba80150b76 0x3400080070c22 0x6400480568033 0x18440028375002a))) (q (q (w 0x1200ac00d000e 0x174515401980ea 0x1c00a80258aa6 0x11400a4029801a) (w 0xa00ac00d000e 0x184400a800910ce 0xe00680070052 0xaec18b851102dd)) (q (w 0x40ac804b1542 0x141ba80030c22 0x34003886110ea 0x279420c8974802b) (w 0x25440e681f913ea 0x88405880fd0206 0x12142748015074e 0x21d41ba800305f2)))) (q (q (q (w 0x184455b88611b1a 0x1400680010cd2 0x19045db4015800e 0x258c05487650ba2) (w 0x144c2ba87210e46 0x2adc00a85bb0cee 0x40ac887510c2 0x141ba80030c22)) (q (w 0x6a00ac00d000e 0xdd400a800900ae 0x340038611000a 0x340038045002b) (w 0x96012800c8037 0x9410e85eb00b5 0x5400d800910ce 0x56400386110006))) (q (q (w 0xe0068001000a 0x9c0cf80cf0125 0x19a41d887af0736 0x3400086590006) (w 0x21f429a80050246 0xec2003c01f10c2 0x21e400680010cd2 0x5643e8657005e)) (q (w 0x14100844707f9 0x19a400a861d09d2 0xc0178879001a 0x1e43e8007095a) (w 0x1e00385530031 0x1fc1ec80730045 0x56000800710ea 0x1ebc0a88a0106d1)))))) (q (q (q (q (q (w 0x48c2568003002a 0x2c4304015800a 0xdd40038003002a 0x19a435d400b800a) (w 0x18143138006802b 0x17a003c00b001a 0xc00280070aa6 0x20340758012800f)) (q (w 0x2a24174803a8017 0x1c01680031146 0x82009c005001a 0x1c00183350cee) (w 0x4c003806f0033 0x52009c00506ea 0x18140068007005a 0xcc00140138026))) (q (q (w 0x4e0028013001a 0x2400987b710dd 0x1ea00ac007001a 0x35b40e28d450a12) (w 0x5c2a18005002a 0x24009886f0006 0xdd200ac00d000e 0x1443380190d72)) (q (w 0x24009886b002a 0x23d200bc00d000e 0x173c00e817118fa 0x18dc18681cb01fa) (w 0xd4c55a82391a0a 0xecc059866701b2 0x5c068886502a2 0x240098867002a)))) (q (q (q (w 0x140018335000e 0x144000c00d0002 0x1600080408007 0x41d080010729) (w 0x330442b8cb0800f 0x2c2409d8ad0801b 0x7d426340138002 0x4bc10b890b0c1a)) (q (w 0x4bc00880010a6a 0x1ac427780010a6a 0x1e0038003114a 0x8d4031812511b1) (w 0x1e00083a1000e 0x4600081290f99 0x7c45768c130b29 0x563e8835907ca))) (q (q (w 0x142428681150489 0x31e438d8323025e 0x19dc2a18ceb18c2 0x542c380310002) (w 0x14400384d90c0a 0x87200ac0010022 0xbac00540178bd6 0x134c575400b8002)) (q (w 0x19dc5ad82ff0682 0x2e8407340198a8e 0x30e444e8d3109ae 0x19dc45680190ba2) (w 0x8742f9845b002e 0x18b43af8a0a8033 0x25cc19e8339045a 0x39c44e8b5b0942))))) (q (q (q (q (w 0x8742f98019074e 0x1f5c241801708b6 0x1f4c3ec8011002a 0x19dc256800500a2) (w 0xd1200ac001000e 0x27ba00cc9e919be 0xcba00dc00103c6 0x5ca00fc309023a)) (q (w 0x7a007c13f001e 0x10b412b401f8002 0x1dbc3b3804e8043 0x2a3c45685f90f1e) (w 0x21ca011c677018a 0x2c240b3813b03e2 0x2ba2012c0010102 0x33740f6864304ea))) (q (q (w 0x9e04081f115ea 0xad4626851d07a5 0x9c063861f0056 0x2040f88af519ba) (w 0x21cc013c0010cee 0x962568007004a 0x7a419e833b0045 0x2c240b380dd0276)) (q (w 0x20400384ad0047 0xa600080250b0e 0x14c02a89330131 0x1242fd80b7012a) (w 0x4bc17582f30016 0x154c0d887af079a 0x16ac00d853102b2 0x21c200dc0010ae2)))) (q (q (q (w 0x94014801b0d72 0x404080228037 0x6e00d88788047 0x3657a80770019) (w 0x72c08584270b25 0x7c457a85eb0c86 0xbd4439800109b2 0x1400d80070c0a)) (q (w 0x34345994025802a 0x248c19b832301ca 0x4bc51b40298002 0x13bc42883cb0052) (w 0x154c24289771532 0x227404f80c502b2 0x443a80810cee 0x11c42ff82708053))) (q (q (w 0x2dc0c283f10142 0x5140cf854f091e 0xbac296800b1322 0x21c4005c001025e) (w 0x942c387af0052 0x6c00384d90762 0x6e0008015000a 0x962a9806f001d)) (q (w 0xa666482b51181 0xad430f402b8646 0x258c13f8257085a 0x1ae4440402d8cee) (w 0x940168029112a 0x19dc2568081018a 0x96003813f12e6 0x33ac24281a30a81))))))) (q (q (q (q (q (q (w 0x2b439440298c0a 0xa40db86f70ed6 0x2041d88167113a 0x19dc4b980250176) (w 0x4fc00284ad09b2 0x400380150036 0x6e00085b7002b 0x6e00d80011411)) (q (w 0x31419b853f0059 0x20fa012c0010102 0x229c5754029802a 0x13243aa849912a6) (w 0x1c6c284850d025e 0x150c67583370dbe 0x211400384d90cee 0x13bc0408b050002))) (q (q (w 0x2104014800502b2 0x2f82016c0150036 0x433b8b850056 0xac00588428057) (w 0x21142568677013e 0x1ea40bf80810aa6 0x1435c88490762 0xa400d84d9005a)) (q (w 0x28240008015000e 0x4bc1c9400b8002 0x400581db062a 0x6e35a800a802b) (w 0x1a8c1d283130739 0x1b1400086770bd6 0x18c4398879000e 0x752014c01b0016)))) (q (q (q (w 0x40dd838705b2 0x7c00e80150f92 0x67409884d903b6 0x77c00fc0010016) (w 0xae00583d70052 0xf5c0158b2b00d9 0x444015c00b0052 0x19b2016c0050052)) (q (w 0x4bc17588d5060e 0x33ac4c383a50f66 0xb40008063027e 0x2c003802b000a) (w 0x1acc22240078052 0x1acc43f402b8016 0x18c00f802b13da 0x289c00a401f8016))) (q (q (w 0x111403683e509c2 0x27b400f800b07ae 0xdac00380050052 0x160058063000e) (w 0xa400d8b2b1091 0x2c00280631086 0x28240058005052a 0x110c3e540058002)) (q (w 0x16dc00880050006 0xbac09540078002 0x90c12580550002 0x40ed833105de) (w 0x4c0f880228017 0x912009c00b0c0a 0xea40408027018a 0x4c2ab88ad145a))))) (q (q (q (q (w 0x181443785150a1a 0x4e35780050016 0x157c2b1853f0041 0x181401240159606) (w 0x4c005800510ce 0x219c357886f001e 0xf32005c605000a 0xbac1e0865f01f2)) (q (w 0x419881db05de 0x4e0028a2a801f 0x1c00586af0a26 0x12e43158aae8037) (w 0x2c6412b84311852 0x258c66980151542 0x4c33b85bd04fe 0x1c00586050d36))) (q (q (w 0x2e35780010036 0x21343058025001d 0x2c4228605000e 0x9c2005c6af000a) (w 0xcac18383cd0caa 0x3e00084d903b6 0x178c17080f50231 0x13f410b865f001e)) (q (w 0x3e000800503b6 0x93a009c0050191 0x4fc2a18cf712e6 0x56343886710c2) (w 0x155c65881c310c1 0x4c435800f002a 0x3e003800b000a 0x21ac0078d4510c1)))) (q (q (q (w 0x13f2007c00b000a 0xaa40b440138016 0x8141208067010e 0xb54078800103b6) (w 0xc1c1b1801584e2 0xcac07e86450612 0x1364284839b0652 0x6e00081db007e)) (q (w 0x12e41e581190029 0x197c07e8309060e 0x6c10b83290656 0x40ed803f09b2) (w 0x6e01f8878802b 0x4dc31185f10501 0xd452281650aae 0x121430f83d10962))) (q (q (w 0x136428585090102 0xe6c00d81a30002 0x2c3cb8014803f 0x860098007001e) (w 0x1c143a88ad51899 0x34d400683d11666 0x204242896512ea 0x7c00d803f0042)) (q (w 0x2c0078013002a 0x2c0d18001000e 0x1b3a006c0050c22 0x3e00084d90cbe) (w 0x21ea009c101145d 0x212c002886d073e 0xca2006c007001a 0xbac0074015807a)))))) (q (q (q (q (q (w 0x144c0ed819d0cee 0x2c002886b012e 0x21e2007c001001a 0x18c447800f13da) (w 0x3400580071092 0x1426c80148017 0x40ed819d0002 0x2182007c00105d6)) (q (w 0x1450e800f13da 0x417540158cd2 0x3e007800c8037 0x14446188b1b11f5) (w 0xe741f182cb0a16 0x17ac2428977054a 0x109200fc6050346 0xb0c51783c101fa))) (q (q (w 0x7c4bb839d07c6 0x68c17585a30086 0x7e00080150c0a 0x5400f844310e5) (w 0x2c006800f00c6 0x1aac305400f800e 0x56007800d000a 0x104200fc6ab1099)) (q (w 0x294c58e853f0026 0x5400f867709a2 0x211430285a30086 0x20f424280631086) (w 0x3c006800b000a 0x1f2a003c001000e 0x426c400b8006 0x3e0008304801b)))) (q (q (q (w 0x1982009c0011291 0x44e740158002 0x86000877c803f 0xe32011c00119a5) (w 0x40ed40258002 0xa600085ac804f 0x10fa015c00109c9 0xc01840018002)) (q (w 0xc3eb402d800e 0x14015402d805a 0x1c00280588057 0xbc35a8886805f) (w 0xc635c8007110a 0x22840318673111d 0x21e4002886b0012 0x2102016c02d0062))) (q (q (w 0xb400388490d72 0x13ac0108314805b 0x221c0ce8027000a 0x860038375005e) (w 0x221c0318cc110fd 0x111409f80210012 0x1c002886310e2 0xc3ec4021805a)) (q (w 0x5c01589bc8007 0x21540048a2b10ce 0xb43028007000a 0x8200bc0030022) (w 0xda013c005008a 0x1c002802710aa 0x44b34027802e 0x21ec436813f0936))))) (q (q (q (q (w 0x18140028017004e 0x601086b7005a 0x84002804510f5 0x14004800a802f) (w 0x2600b80038006 0x141c1d684931501 0x64291863d14a2 0x79c2f487f1147e)) (q (w 0xd1454783df1b3e 0x22b429d854713d2 0x56427686051566 0x15c45158899027e) (w 0xdc43689ed1122 0x400480170d62 0x2e0028021005a 0xc4434780ef0045))) (q (q (w 0x97c26d89730d3e 0x126c22d8677027e 0x21b444c800b074e 0x5c3588a2b006e) (w 0x401080050012 0x601086b7005a 0x1430882951095 0xa2000c001000e)) (q (w 0x2002c0010036 0x1e0008013004a 0x55c0aa801f0039 0x42003c00f000e) (w 0xb0c69540038006 0x6c00a83c10396 0x140128003001a 0x80070002)))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h28 h33 h36 h44 h52 h58 h59 h63 h64 h78 h79 h92 h96 h100 h107 h114 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613087 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4008,(R u1 Z3 1),(R u1 Z3 1)⟩,Z962,(R (R (R u36 Z1840 36) u44 44) u164 164),(R Z2853 u127 127)⟩,⟨⟨(R u36 Z161 36),Z4135,(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z1102 u150 150),(R u36 Z2024 36),(R u121 Z3138 121)⟩,⟨Z463,(R u57 Z1251 57),(R Z2299 u173 173),Z3488⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R Z1523 u14 14) u32 32),(R u114 Z2591 114),Z3767⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4031,(R u1 Z37 1),(R u1 Z37 1)⟩,Z992,(R u101 Z1898 101),(R u57 Z2923 57)⟩,⟨⟨(R u78 Z287 78),Z4162,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u21 Z1140 21),(R u57 Z2076 57),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z497 78),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2355 u14 14),Z3524⟩,⟨(R u79 Z761 79),(R u78 Z1545 78),Z2642,Z3895⟩⟩,⟨⟨⟨Z87,Z4056,Z87,Z87⟩,(R Z1036 u92 92),(R u101 Z1938 101),(R u121 Z2939 121)⟩,⟨Z353,Z1180,Z2154,Z3319⟩,⟨Z528,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2387,Z3613⟩,⟨(R u21 (R u1 Z849 1) 21),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u37 (R u21 Z2716 21) 37),Z3921⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4114 u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1061 85),(R u101 Z1987 101),(R u121 Z2982 121)⟩,⟨(R u1 Z414 1),(R u96 Z1219 96),Z2261,Z3422⟩,⟨Z576,(R u21 Z1456 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3689⟩,⟨(R u114 Z928 114),(R u36 Z1770 36),(R u114 Z2796 114),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4013,(R u1 Z15 1),(R u1 Z15 1)⟩,Z970,(R u37 Z1875 37),Z2863⟩,⟨⟨Z175,Z4139,Z175,Z175⟩,(R u85 Z1106 85),(R u36 Z2030 36),Z3168⟩,⟨Z475,(R u121 Z1271 121),Z2329,Z3495⟩,⟨(R u78 Z650 78),(R u96 (R u78 Z1529 78) 96),Z2606,Z3810⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4039,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1906 37),(R u57 Z2927 57)⟩,⟨(R u78 Z293 78),(R u21 Z1144 21),(R u121 Z2100 121),(R u128 Z3302 128)⟩,⟨Z501,(R Z1335 u92 92),(R u78 Z2365 78),Z3559⟩,⟨(R (R u79 Z773 79) u80 80),(R u63 Z1571 63),Z2646,Z3902⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4061,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1040 u92 92),Z1958,(R u121 Z2943 121)⟩,⟨(R Z376 u136 136),Z1194,Z2166,Z3325⟩,⟨(R Z538 u15 15),Z1381,(R u63 Z2399 63),Z3639⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2742 85) 101),Z3927⟩⟩,⟨⟨⟨Z146,Z4119,Z146,Z146⟩,(R u85 Z1066 85),(R u101 Z1997 101),Z3052⟩,⟨(R u1 Z421 1),(R u96 Z1223 96),(R (R Z2270 u100 100) u107 107),Z3428⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u85 Z1475 85),(R u128 Z2478 128),Z3703⟩,⟨Z941,(R u36 Z1775 36),Z2806,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4021,(R u65 Z22 65),(R u65 Z22 65)⟩,Z980,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z184,Z4151,Z184,Z184⟩,(R u85 Z1110 85),Z2047,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z484 u14 14),Z1282,Z2340,Z3501⟩,⟨(R u78 Z705 78),(R u96 Z1537 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3821⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4044,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1016,(R u37 Z1911 37),(R u121 Z2931 121)⟩,⟨Z332,(R u85 Z1158 85),Z2135,(R u128 (R u96 Z3306 96) 128)⟩,⟨Z505,Z1339,(R u78 Z2371 78),Z3603⟩,⟨Z795,(R u96 Z1584 96),Z2680,Z3909⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4084 u107 107),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1046 21),(R u37 Z1969 37),(R u121 (R u114 Z2974 114) 121)⟩,⟨(R Z400 u80 80),(R Z1203 u32 32),Z2181,Z3351⟩,⟨(R u79 Z544 79),(R Z1389 u92 92),(R (R Z2429 u107 107) u127 127),Z3645⟩,⟨(R Z906 u50 50),(R u36 Z1727 36),Z2767,Z3933⟩⟩,⟨⟨⟨(R u36 Z151 36),(R Z4124 u107 107),(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 (R Z1075 u69 69) 85),Z2009,(R u128 Z3095 128)⟩,⟨(R u65 Z441 65),Z1227,Z2276,Z3447⟩,⟨(R (R Z612 u80 80) u92 92),(R u85 Z1488 85),(R u121 (R u114 Z2516 114) 121),Z3745⟩,⟨Z945,Z1810,(R u63 Z2814 63),(R Z3997 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4027,(R u65 Z31 65),(R u65 Z31 65)⟩,Z985,(R u101 Z1892 101),(R u128 Z2896 128)⟩,⟨⟨(R Z193 u100 100),Z4156,(R Z193 u100 100),(R Z193 u100 100)⟩,Z1129,Z2064,Z3209⟩,⟨(R u78 Z491 78),Z1296,(R Z2351 u14 14),Z3517⟩,⟨(R (R u78 Z719 78) u80 80),(R u96 Z1541 96),Z2629,Z3825⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4048,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1025,(R u101 Z1934 101),(R u121 Z2935 121)⟩,⟨(R u79 Z343 79),(R u85 Z1168 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u128 (R u96 Z3310 96) 128)⟩,⟨Z516,Z1353,Z2376,Z3609⟩,⟨Z830,(R u79 Z1596 79),(R u114 Z2688 114),Z3914⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4094,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1053 21),(R u37 Z1974 37),(R u121 Z2978 121)⟩,⟨(R Z405 u80 80),Z1215,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3412⟩,⟨Z565,Z1393,Z2444,Z3665⟩,⟨Z923,(R u114 Z1757 114),(R Z2778 u50 50),Z3937⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4129 u107 107),(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1080 21),Z2019,(R u57 Z3111 57)⟩,⟨(R u65 Z450 65),(R u57 Z1239 57),(R u37 Z2285 37),Z3471⟩,⟨(R (R Z617 u80 80) u92 92),Z1500,(R u114 Z2586 114),Z3752⟩,⟨Z955,(R u36 Z1822 36),Z2829,Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4009,(R u1 Z5 1),(R u1 Z5 1)⟩,Z967,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R Z2856 u127 127)⟩,⟨⟨Z162,Z4136,Z162,Z162⟩,(R u85 Z1103 85),Z2025,(R u121 Z3150 121)⟩,⟨Z469,Z1256,(R u101 Z2311 101),Z3489⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R Z1524 u14 14) u32 32),(R u114 Z2592 114),Z3769⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4032,(R u1 Z38 1),(R u1 Z38 1)⟩,Z995,(R u101 Z1901 101),(R u57 Z2924 57)⟩,⟨⟨(R u78 Z288 78),Z4163,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u21 Z1141 21),(R u57 Z2080 57),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z498 78),(R (R Z1313 u58 58) u154 154),Z2356,Z3525⟩,⟨(R u79 Z762 79),(R u78 Z1546 78),Z2643,Z3899⟩⟩,⟨⟨⟨Z88,Z4058,Z88,Z88⟩,(R Z1037 u92 92),(R u101 Z1940 101),(R u121 Z2940 121)⟩,⟨Z370,Z1182,Z2158,Z3321⟩,⟨Z532,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u63 Z2388 63),Z3632⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2719 21) 37),Z3922⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4115,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1062 85),(R u101 Z1988 101),(R u121 Z3027 121)⟩,⟨(R u1 Z415 1),Z1220,Z2262,Z3424⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u21 Z1458 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3690⟩,⟨(R u114 Z929 114),(R u36 Z1771 36),(R u114 Z2797 114),Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4014,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z971,(R u37 Z1876 37),Z2869⟩,⟨⟨Z178,Z4148,Z178,Z178⟩,(R u85 Z1107 85),Z2031,Z3178⟩,⟨Z479,(R u121 Z1274 121),Z2330,Z3496⟩,⟨(R u78 Z654 78),(R u96 Z1530 96),Z2607,Z3816⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4040 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1907 37),(R u57 Z2928 57)⟩,⟨(R Z296 u69 69),(R Z1154 u151 151),(R Z2112 u107 107),(R u128 (R u96 Z3303 96) 128)⟩,⟨(R u78 Z502 78),(R Z1336 u92 92),Z2366,Z3560⟩,⟨(R (R u79 Z774 79) u80 80),(R (R Z1574 u15 15) u32 32),(R u114 Z2674 114),Z3905⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4062,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1041 u92 92),(R u37 Z1959 37),(R u121 Z2944 121)⟩,⟨(R Z377 u136 136),Z1195,Z2167,Z3326⟩,⟨(R u79 Z539 79),Z1384,(R Z2404 u15 15),Z3641⟩,⟨Z883,Z1712,(R u101 (R u85 Z2745 85) 101),Z3929⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4120,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1068 85),(R u101 Z1998 101),(R u128 Z3083 128)⟩,⟨(R Z429 u137 137),Z1224,(R (R Z2271 u100 100) u107 107),Z3430⟩,⟨Z595,(R u85 Z1482 85),(R Z2483 u80 80),Z3706⟩,⟨Z942,Z1782,(R u63 Z2811 63),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4023,(R u65 Z23 65),(R u65 Z23 65)⟩,Z981,(R u101 Z1889 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z190 u100 100),Z4152,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1111 85),Z2052,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z486 78),Z1288,Z2341,Z3503⟩,⟨(R u78 Z706 78),(R u96 (R u78 Z1538 78) 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3822⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4045,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1018,(R u37 Z1913 37),(R u121 Z2932 121)⟩,⟨Z333,(R u85 Z1159 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u128 Z3307 128)⟩,⟨Z509,(R Z1340 u92 92),(R u78 Z2373 78),Z3604⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u96 (R u79 Z1585 79) 96),Z2682,Z3911⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4086,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1048 21),(R u37 Z1970 37),(R u121 Z2975 121)⟩,⟨(R Z401 u80 80),(R Z1206 u32 32),Z2183,Z3372⟩,⟨Z546,(R Z1390 u92 92),Z2435,Z3651⟩,⟨(R Z908 u50 50),(R (R Z1737 u33 33) u50 50),Z2768,Z3934⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z4126 u107 107),(R u36 Z154 36),(R u36 Z154 36)⟩,Z1076,Z2011,(R Z3102 u92 92)⟩,⟨(R u65 Z443 65),(R u96 Z1228 96),(R u37 Z2278 37),Z3449⟩,⟨(R Z613 u80 80),(R u85 Z1490 85),(R u114 Z2579 114),Z3746⟩,⟨Z946,(R (R Z1813 u100 100) u107 107),(R u63 Z2815 63),(R Z3998 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4028,(R u65 Z32 65),(R u65 Z32 65)⟩,Z988,(R u101 Z1894 101),(R u128 Z2900 128)⟩,⟨⟨Z247,Z4157,Z247,Z247⟩,(R u21 Z1130 21),(R u57 Z2067 57),(R u63 Z3225 63)⟩,⟨(R u78 Z492 78),Z1305,(R Z2352 u14 14),Z3519⟩,⟨(R (R u78 Z720 78) u80 80),(R u96 (R u78 Z1542 78) 96),Z2630,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4052,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1027,(R u101 Z1935 101),(R u121 Z2936 121)⟩,⟨(R u79 Z344 79),(R u85 Z1169 85),Z2145,(R u128 (R Z3311 u127 127) 128)⟩,⟨Z520,Z1355,Z2382,Z3610⟩,⟨(R u21 (R u1 Z836 1) 21),(R u128 (R u96 Z1636 96) 128),(R Z2698 u100 100),Z3915⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4096,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1057 21),(R Z1983 u167 167),(R u121 Z2979 121)⟩,⟨Z406,(R u96 Z1216 96),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3415⟩,⟨Z566,(R u21 Z1449 21),Z2450,Z3666⟩,⟨(R u114 Z924 114),(R u114 Z1758 114),(R u114 Z2790 114),Z3938⟩⟩,⟨⟨⟨Z158,(R Z4130 u107 107),Z158,Z158⟩,(R u21 Z1081 21),Z2020,(R u57 Z3112 57)⟩,⟨Z455,(R u57 Z1242 57),(R u37 Z2287 37),Z3472⟩,⟨Z618,Z1507,(R u114 Z2588 114),Z3755⟩,⟨Z956,(R u36 Z1825 36),Z2838,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4010,(R u1 Z6 1),(R u1 Z6 1)⟩,Z968,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2859⟩,⟨⟨Z172,Z4137,Z172,Z172⟩,(R u85 Z1104 85),(R u36 Z2028 36),(R Z3155 u127 127)⟩,⟨Z473,(R u121 Z1265 121),(R u101 Z2317 101),Z3491⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R Z1526 u14 14) u32 32),(R u114 Z2593 114),Z3773⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4034,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1001,(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57)⟩,⟨⟨(R u78 Z290 78),Z4165,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u21 Z1142 21),(R Z2086 u33 33),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z499,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u78 Z2359 78),Z3545⟩,⟨(R (R u79 Z771 79) u80 80),Z1553,Z2644,Z3900⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4059,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1038,(R u101 Z1941 101),(R u121 Z2941 121)⟩,⟨Z371,Z1188,Z2164,Z3322⟩,⟨(R Z533 u15 15),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u63 Z2390 63),Z3633⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2720 21) 37),Z3923⟩⟩,⟨⟨⟨Z139,Z4117,Z139,Z139⟩,(R u85 Z1064 85),(R u101 Z1995 101),(R u121 Z3029 121)⟩,⟨(R u1 Z417 1),Z1221,Z2265,Z3425⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u21 Z1461 21),(R u128 Z2467 128),Z3697⟩,⟨Z930,(R u36 Z1773 36),(R u114 Z2798 114),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4017,(R u65 Z19 65),(R u65 Z19 65)⟩,Z972,(R u37 Z1879 37),Z2875⟩,⟨⟨Z179,Z4149,Z179,Z179⟩,(R u85 Z1108 85),Z2035,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z480 u14 14),(R u121 Z1277 121),Z2332,Z3498⟩,⟨(R u79 Z656 79),Z1533,Z2610,Z3817⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4041,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1908 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z326 u5 5) u15 15),(R u85 Z1156 85),Z2117,(R u128 Z3304 128)⟩,⟨(R u78 Z503 78),(R Z1337 u92 92),(R u78 Z2368 78),Z3598⟩,⟨(R (R u79 Z775 79) u80 80),(R u96 Z1580 96),(R u114 Z2675 114),Z3907⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4063,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1044 21),(R u37 Z1960 37),(R u121 Z2945 121)⟩,⟨Z382,Z1198,Z2168,Z3327⟩,⟨Z541,Z1387,(R u79 Z2412 79),Z3642⟩,⟨Z894,(R u36 Z1723 36),(R u101 (R u85 Z2746 85) 101),(R Z3930 u107 107)⟩⟩,⟨⟨⟨Z149,Z4121,Z149,Z149⟩,(R u85 Z1069 85),(R u101 Z1999 101),(R u128 Z3084 128)⟩,⟨(R u65 Z434 65),(R u96 Z1225 96),(R (R Z2273 u100 100) u107 107),Z3443⟩,⟨Z600,(R u85 Z1484 85),Z2488,Z3742⟩,⟨Z943,Z1785,Z2812,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4024 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,Z982,(R u101 Z1890 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z191 u100 100),Z4154,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1112 85),Z2053,(R u128 Z3197 128)⟩,⟨Z488,Z1293,Z2343,Z3505⟩,⟨(R u78 Z714 78),(R u96 Z1539 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4046,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1021,(R u37 Z1914 37),(R u121 Z2933 121)⟩,⟨(R u79 Z334 79),(R u85 Z1166 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u128 (R u96 Z3308 96) 128)⟩,⟨Z512,Z1341,(R u78 Z2374 78),Z3606⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),(R u96 (R u79 Z1587 79) 96),(R u114 Z2684 114),Z3912⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4090,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1049 21),(R u37 Z1971 37),(R u121 Z2976 121)⟩,⟨(R Z403 u80 80),(R u96 Z1213 96),Z2185,Z3384⟩,⟨(R u79 Z550 79),(R Z1391 u92 92),Z2437,Z3661⟩,⟨Z920,(R u114 Z1755 114),Z2769,Z3935⟩⟩,⟨⟨⟨Z155,(R Z4127 u107 107),Z155,Z155⟩,(R u21 Z1077 21),(R u36 Z2016 36),Z3105⟩,⟨(R u65 Z447 65),Z1231,(R u37 Z2281 37),Z3469⟩,⟨(R (R Z614 u80 80) u92 92),(R u85 Z1493 85),(R u114 Z2580 114),Z3747⟩,⟨Z953,(R (R Z1815 u100 100) u107 107),(R u63 Z2823 63),Z3999⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4029,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z989,(R u101 Z1895 101),(R u128 Z2903 128)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4158,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u21 Z1131 21),(R u57 Z2070 57),(R u63 Z3227 63)⟩,⟨Z495,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2353 u14 14),Z3521⟩,⟨(R (R u78 Z721 78) u80 80),(R u78 Z1543 78),Z2636,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4054,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1028,(R u101 Z1936 101),(R u121 Z2937 121)⟩,⟨(R u79 Z346 79),(R u85 Z1170 85),Z2147,Z3317⟩,⟨Z521,Z1358,Z2383,Z3611⟩,⟨(R u21 (R u1 Z842 1) 21),(R u128 (R u96 Z1641 96) 128),Z2700,Z3916⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4098,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),(R u121 (R u114 Z2980 114) 121)⟩,⟨(R u1 Z408 1),(R u96 Z1217 96),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3417⟩,⟨Z567,(R u21 Z1452 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3668⟩,⟨(R u114 Z925 114),(R Z1760 u100 100),(R u114 Z2791 114),Z3981⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4131 u107 107),(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1083 21),(R u36 Z2022 36),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z459,(R u57 Z1245 57),(R u37 Z2290 37),Z3473⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1518,(R u114 Z2589 114),Z3756⟩,⟨Z957,(R u36 Z1831 36),Z2839,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4012,(R u1 Z9 1),(R u1 Z9 1)⟩,Z969,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2862⟩,⟨⟨Z173,Z4138,Z173,Z173⟩,(R u85 Z1105 85),(R u36 Z2029 36),Z3158⟩,⟨Z474,(R u121 Z1268 121),Z2325,Z3493⟩,⟨(R u79 (R u78 Z648 78) 79),(R u96 Z1527 96),Z2594,Z3774⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4037,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1010 u28 28) u148 148),Z1905,(R u57 Z2926 57)⟩,⟨(R u78 Z291 78),(R u21 Z1143 21),(R u121 Z2096 121),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z500,Z1319,(R u78 Z2362 78),Z3557⟩,⟨(R (R u79 Z772 79) u80 80),(R u63 Z1566 63),Z2645,Z3901⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4060,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1039 u92 92),Z1957,(R u121 Z2942 121)⟩,⟨Z373,Z1189,Z2165,Z3323⟩,⟨(R Z534 u15 15),Z1378,(R u63 Z2394 63),Z3635⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2736 85) 101),Z3924⟩⟩,⟨⟨⟨Z141,Z4118,Z141,Z141⟩,(R u85 Z1065 85),(R u101 Z1996 101),(R u121 Z3040 121)⟩,⟨(R u1 Z420 1),(R u96 Z1222 96),Z2268,Z3427⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1470 u157 157),(R u128 Z2473 128),Z3701⟩,⟨Z936,(R u36 Z1774 36),Z2803,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4018,(R u65 Z21 65),(R u65 Z21 65)⟩,Z979,(R u37 Z1885 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z181,Z4150,Z181,Z181⟩,(R u85 Z1109 85),Z2046,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z481 u14 14),(R u121 Z1280 121),Z2335,Z3500⟩,⟨(R u78 Z702 78),(R u78 Z1536 78),Z2613,Z3820⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4043,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1910 37),(R u121 Z2930 121)⟩,⟨(R u79 Z331 79),(R u85 Z1157 85),Z2124,(R u128 (R u96 Z3305 96) 128)⟩,⟨(R u78 Z504 78),(R Z1338 u92 92),(R u78 Z2370 78),Z3601⟩,⟨(R u79 Z776 79),(R u96 (R u79 Z1582 79) 96),(R u114 Z2677 114),(R Z3908 u107 107)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4082,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1045 21),(R u37 Z1961 37),(R u121 Z2973 121)⟩,⟨Z391,Z1201,Z2169,Z3328⟩,⟨(R u79 Z543 79),(R Z1388 u92 92),(R u79 Z2417 79),Z3644⟩,⟨Z897,(R u36 Z1725 36),Z2753,Z3931⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4122,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1073 85),(R u101 Z2000 101),(R u128 Z3090 128)⟩,⟨(R u65 Z437 65),(R u96 Z1226 96),(R (R Z2274 u100 100) u107 107),Z3445⟩,⟨Z606,(R u85 Z1487 85),(R (R Z2511 u33 33) u50 50),Z3743⟩,⟨Z944,(R Z1791 u33 33),Z2813,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4025,(R u65 Z27 65),(R u65 Z27 65)⟩,Z983,(R u101 Z1891 101),(R u128 Z2887 128)⟩,⟨⟨(R Z192 u100 100),Z4155,(R Z192 u100 100),(R Z192 u100 100)⟩,Z1128,(R Z2060 u100 100),(R u128 Z3199 128)⟩,⟨Z489,Z1294,Z2346,Z3506⟩,⟨(R (R u78 Z718 78) u80 80),(R u96 (R u78 Z1540 78) 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3824⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4047,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1022,(R u101 Z1932 101),(R u121 Z2934 121)⟩,⟨(R u79 Z335 79),(R u85 Z1167 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u128 (R u96 Z3309 96) 128)⟩,⟨Z515,Z1352,(R u78 Z2375 78),Z3608⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u79 Z1591 79),(R u114 Z2686 114),Z3913⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4093,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1052 21),(R u37 Z1972 37),(R u121 (R u114 Z2977 114) 121)⟩,⟨(R Z404 u80 80),Z1214,Z2188,Z3385⟩,⟨(R u79 Z555 79),(R Z1392 u92 92),Z2439,Z3663⟩,⟨(R u114 Z922 114),Z1756,(R Z2776 u50 50),Z3936⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4128 u107 107),(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1078 21),(R u36 Z2017 36),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u65 Z449 65),Z1235,(R u37 Z2284 37),Z3470⟩,⟨(R (R Z616 u80 80) u92 92),Z1496,(R u114 Z2583 114),Z3749⟩,⟨Z954,(R u36 Z1819 36),(R u63 Z2824 63),Z4000⟩⟩⟩,⟨⟨⟨⟨Z35,Z4030,Z35,Z35⟩,Z990,(R u101 Z1896 101),Z2908⟩,⟨⟨(R u78 Z284 78),Z4159,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u21 Z1133 21),(R u57 Z2074 57),(R u63 Z3231 63)⟩,⟨(R u78 Z496 78),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2354 u14 14),Z3522⟩,⟨(R (R u78 Z723 78) u80 80),Z1544,Z2641,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4055 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1034,(R u101 Z1937 101),(R u121 Z2938 121)⟩,⟨(R Z349 u69 69),(R u85 Z1171 85),Z2152,Z3318⟩,⟨Z522,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u63 Z2385 63),Z3612⟩,⟨(R u21 (R u1 Z847 1) 21),(R u128 (R u96 Z1647 96) 128),(R u37 (R u21 Z2710 21) 37),Z3920⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4100,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1060 85),(R u101 Z1986 101),(R u121 (R u114 Z2981 114) 121)⟩,⟨(R u1 Z411 1),Z1218,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3420⟩,⟨Z570,(R u21 Z1455 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3670⟩,⟨(R u114 Z927 114),Z1765,(R u114 Z2792 114),Z3982⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4134,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1085 21),(R u36 Z2023 36),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z462,(R u57 Z1248 57),(R u37 Z2291 37),Z3475⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R Z1521 u14 14) u32 32),(R u114 Z2590 114),Z3765⟩,⟨Z959,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2851,Z4007⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
