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
private def s2613087 : Store4 := (node (node (node (node (node (lf 57349) (lf 97318524493969) (lf 15101305049) (lf 12080472116)) (node (lf 9731956871) (lf 68723570860085) (lf 1007667) (lf 9731956871)) (node (lf 1253401) (lf 1794243) (lf 3162371) (lf 1253401)) (node (lf 96218610196615) (lf 117112149942421) (lf 9664380944) (lf 96218610196615))) (node (node (lf 1409359877) (lf 3959857203) (lf 1071983720075411622) (lf 15033983072)) (node (lf 3025491222364862709779) (lf 16980091061) (lf 1728691) (lf 3025491222364862709779)) (node (lf 1794203) (lf 7449747535) (lf 3227941) (lf 1794203)) (node (lf 96768366002340) (lf 123709622493337) (lf 10201423896) (lf 96768366002340))) (node (node (lf 4765048839) (lf 1098981675319574692) (lf 876643) (lf 876630)) (node (lf 10268876947) (lf 12752224432) (lf 16712114393) (lf 10268876947)) (node (lf 999903581216882830) (lf 16040714383) (lf 3211583) (lf 999903581216882830)) (node (lf 1532067) (lf 68725987057755) (lf 1335382) (lf 1532067))) (node (node (lf 2751668233) (lf 1107989974220161190) (lf 9298240007368015970476) (lf 16108052592)) (node (lf 1237015) (lf 5839052807) (lf 68726725247036) (lf 1237015)) (node (lf 10773096719422698307588) (lf 1728595) (lf 3228003) (lf 10773096719422698307588)) (node (lf 1433647) (lf 53332690034775) (lf 13087604776) (lf 1433647)))) (node (node (node (lf 286739) (lf 132503030849681) (lf 1892579) (lf 138550545711156)) (node (lf 13892722831) (lf 12685107381) (lf 2056437) (lf 13892722831)) (node (lf 17593863946248) (lf 6241755205) (lf 3252619) (lf 17593863946248)) (node (lf 127004935774343) (lf 8117540287063797563540) (lf 136349106503696) (lf 127004935774343))) (node (node (lf 4630814725) (lf 12148170899) (lf 8121098343) (lf 16107724912)) (node (lf 14161207443) (lf 4228309039) (lf 16712114389) (lf 14161207443)) (node (lf 12684845197) (lf 7449862223) (lf 3309863) (lf 12684845197)) (node (lf 96768365985928) (lf 136354006204568) (lf 138548666662936) (lf 96768365985928))) (node (node (lf 13355786375) (lf 1098981675319459988) (lf 1925347) (lf 16912449622)) (node (lf 14295408787) (lf 1859779) (lf 8389615675) (lf 14295408787)) (node (lf 1335331) (lf 7583965263) (lf 3350935) (lf 1335331)) (node (lf 4094009381) (lf 68725718556749) (lf 15436374118) (lf 4094009381))) (node (node (lf 84122371432581) (lf 9076653868811560468630) (lf 7449927759) (lf 16913358972)) (node (lf 47830433718279) (lf 581701) (lf 8188182590) (lf 47830433718279)) (node (lf 12148088997) (lf 6107619411) (lf 3195245) (lf 12148088997)) (node (lf 11879702695) (lf 6376087639) (lf 126455112319016) (lf 11879702695)))) (node (node (node (lf 1335429) (lf 16174686381) (lf 134155586797732) (lf 123157516910646)) (node (lf 927837190414786694) (lf 16980091067) (lf 2056439) (lf 927837190414786694)) (node (lf 84122707067016) (lf 15906513101) (lf 3178773) (lf 84122707067016)) (node (lf 127005875298439) (lf 9003002018649834291348) (lf 92369177608216) (lf 127005875298439))) (node (node (lf 11074117765) (lf 6863008549520194945170) (lf 8121016361) (lf 123159530176596)) (node (lf 1220629) (lf 12819292335) (lf 16980549813) (lf 1220629)) (node (lf 120958896783500) (lf 14966989007) (lf 3260715) (lf 120958896783500)) (node (lf 483363) (lf 6376087635) (lf 12080930868) (lf 483363))) (node (node (lf 11208417415) (lf 34088551858198) (lf 68727060930605) (lf 131956428636256)) (node (lf 14295441557) (lf 14295867589) (lf 16980598971) (lf 14295441557)) (node (lf 811043) (lf 6510223377) (lf 3293515) (lf 811043)) (node (lf 12685025453) (lf 14832853205) (lf 16107044899) (lf 12685025453))) (node (node (lf 756683911430455428) (lf 16845873339) (lf 131407143362735) (lf 756683911430455428)) (node (lf 10256632912558071889926) (lf 1486246157188972620) (lf 16980517089) (lf 10256632912558071889926)) (node (lf 6641602578041397330052) (lf 14295916691) (lf 3285391) (lf 6641602578041397330052)) (node (lf 11745419407) (lf 123160269373646) (lf 136350717116456) (lf 11745419407)))) (node (node (node (lf 1335443) (lf 16174686353) (lf 61029808136231) (lf 136351656640566)) (node (lf 936845489248256140) (lf 1548461) (lf 2056419) (lf 936845489248256140)) (node (lf 155035032051730) (lf 15906480269) (lf 3293467) (lf 155035032051730)) (node (lf 216195324652584968) (lf 51682885648406) (lf 116558433779736) (lf 216195324652584968))) (node (node (lf 13221798021) (lf 29140413874196) (lf 925737) (lf 136353669906516)) (node (lf 46730922074117) (lf 12819292335) (lf 16712130791) (lf 46730922074117)) (node (lf 122056126677134) (lf 16040714439) (lf 3178813) (lf 122056126677134)) (node (lf 1532077) (lf 14698569883) (lf 1597603) (lf 1532077))) (node (node (lf 1677795335) (lf 100617327796375) (lf 16175177901) (lf 131956831289446)) (node (lf 12147925125) (lf 954875284410613892) (lf 68726792364093) (lf 12147925125)) (node (lf 1859747) (lf 123709085556881) (lf 3277139) (lf 1859747)) (node (lf 11611185293) (lf 14832804045) (lf 16912449571) (lf 11611185293))) (node (node (lf 13758505101) (lf 12550824091) (lf 62129856946257) (lf 13758505101)) (node (lf 12282175639) (lf 1925325) (lf 2040049) (lf 12282175639)) (node (lf 56628540153895) (lf 50583239802900) (lf 3187075) (lf 56628540153895)) (node (lf 8781505959783715618958) (lf 53332622934048) (lf 116560312827956) (lf 8781505959783715618958))))) (node (node (node (node (lf 155653) (lf 132503030849705) (lf 15101272273) (lf 15772057652)) (node (lf 96216999387271) (lf 68723570810925) (lf 679987) (lf 96216999387271)) (node (lf 18143619768341) (lf 1053962173398220994) (lf 3187075) (lf 18143619768341)) (node (lf 127005338443943) (lf 121510599237829) (lf 123154966773776) (lf 127005338443943))) (node (node (lf 2483101701) (lf 3691405331) (lf 1108012517094375590) (lf 15436636262)) (node (lf 10134659219) (lf 16980091053) (lf 9224480056518695862450) (lf 10134659219)) (node (lf 12550627475) (lf 6375989319) (lf 3309861) (lf 12550627475)) (node (lf 792726454291169416) (lf 136903762026649) (lf 15771828248) (lf 792726454291169416))) (node (node (lf 9597689991) (lf 1098981675319574676) (lf 1007723) (lf 1925206)) (node (lf 99516071190675) (lf 1614019) (lf 136905708437720) (lf 99516071190675)) (node (lf 53328528744465) (lf 8781650092566125265038) (lf 3277119) (lf 53328528744465)) (node (lf 1053944579064430754) (lf 68725718605909) (lf 15033172003) (lf 1053944579064430754))) (node (node (lf 84122371432583) (lf 1107989974220161174) (lf 1957999) (lf 16643981419)) (node (lf 30238247673875) (lf 127007486173319) (lf 16980484285) (lf 30238247673875)) (node (lf 99517413531813) (lf 5839167571) (lf 3309923) (lf 99517413531813)) (node (lf 4228243495) (lf 6510338139) (lf 116559507521576) (lf 4228243495)))) (node (node (node (lf 1161947396767268868) (lf 11879686313) (lf 15906414757) (lf 13087719478)) (node (lf 11745222791) (lf 1548475) (lf 2007267) (lf 11745222791)) (node (lf 17593863929864) (lf 7315497029) (lf 3293443) (lf 17593863929864)) (node (lf 100617059360903) (lf 9003002018649834406036) (lf 138548129792016) (lf 100617059360903))) (node (node (lf 10000343173) (lf 12550856883) (lf 925799) (lf 16644595832)) (node (lf 12013756563) (lf 1432179320012849198) (lf 16712114357) (lf 12013756563)) (node (lf 103364428988556) (lf 7449731087) (lf 3162411) (lf 103364428988556)) (node (lf 368675) (lf 136354476007576) (lf 11274616867) (lf 368675))) (node (node (lf 10134610055) (lf 1499191) (lf 2056427) (lf 126458870415456)) (node (lf 117110136283283) (lf 1613893) (lf 1007707) (lf 117110136283283)) (node (lf 303139) (lf 6510223437) (lf 3162443) (lf 303139)) (node (lf 7315234853) (lf 12839492372788973043788) (lf 1925155) (lf 7315234853))) (node (node (lf 92918464454789) (lf 4228358203) (lf 110620845065368920025317422) (lf 136355548954736)) (node (lf 47832447000599) (lf 4765294601) (lf 8188051518) (lf 47832447000599)) (node (lf 11342749829) (lf 5839151123) (lf 3309933) (lf 11342749829)) (node (lf 12819243183) (lf 6376054863) (lf 11275165736) (lf 12819243183)))) (node (node (node (lf 1597573) (lf 132503030833297) (lf 1099008066618687652) (lf 126456051843126)) (node (lf 1187857) (lf 12685058221) (lf 2023651) (lf 1187857)) (node (lf 118757524684948) (lf 15906480325) (lf 3227925) (lf 118757524684948)) (node (lf 6715398561535624495238) (lf 52232641470487) (lf 98966247473176) (lf 6715398561535624495238))) (node (node (lf 13221601413) (lf 1482805) (lf 843817) (lf 126458065109076)) (node (lf 29138736029715) (lf 1564855) (lf 2007253) (lf 29138736029715)) (node (lf 120958896734348) (lf 16040730831) (lf 3309867) (lf 120958896734348)) (node (lf 10994736881380318609442) (lf 6376087579) (lf 12214255651) (lf 10994736881380318609442))) (node (node (lf 13355901063) (lf 30239925518358) (lf 13429734148749316948012) (lf 136354475212896)) (node (lf 99516071190661) (lf 117111747289221) (lf 16846119099) (lf 99516071190661)) (node (lf 1351843) (lf 62128917192721) (lf 3342667) (lf 1351843)) (node (lf 11879686285) (lf 16980353243) (lf 16107462768) (lf 11879686285))) (node (node (lf 756688309476966532) (lf 12819325107) (lf 1080995317913796814) (lf 756688309476966532)) (node (lf 10268893331) (lf 1695949) (lf 2072817) (lf 10268893331)) (node (lf 1368103) (lf 981901281160872082) (lf 3309935) (lf 1368103)) (node (lf 16040452263) (lf 1843297) (lf 138549740404776) (lf 16040452263)))) (node (node (node (lf 1597587) (lf 8855234388183685070992) (lf 127008828350631) (lf 138550679928886)) (node (lf 936845489248256136) (lf 16980091053) (lf 2056403) (lf 936845489248256136)) (node (lf 155037179789339) (lf 1695823) (lf 3293473) (lf 155037179789339)) (node (lf 97318121824421) (lf 47834259308566) (lf 10201251864) (lf 97318121824421))) (node (node (lf 1105927) (lf 32988905898004) (lf 991273) (lf 138552693194836)) (node (lf 46732801155093) (lf 1564861) (lf 16712130743) (lf 46732801155093)) (node (lf 122058542629014) (lf 13893165199) (lf 3244349) (lf 122058542629014)) (node (lf 1433763) (lf 9224371956933029675162) (lf 14227767331) (lf 1433763))) (node (node (lf 1677795333) (lf 105015642742935) (lf 16980484301) (lf 136354877866086)) (node (lf 14295408773) (lf 1630279) (lf 68727664902236) (lf 14295408773)) (node (lf 1351717) (lf 132505178579089) (lf 3293533) (lf 1351717)) (node (lf 15906218149) (lf 16980353237) (lf 16912769148) (lf 15906218149))) (node (node (lf 13758472325) (lf 16845856923) (lf 16175194349) (lf 13758472325)) (node (lf 100615582834823) (lf 1695939) (lf 2040033) (lf 100615582834823)) (node (lf 88859811084653856798556166) (lf 46734747664404) (lf 3219847) (lf 88859811084653856798556166)) (node (lf 1450033) (lf 53332622835744) (lf 12080300084) (lf 1450033))))) (node (node (node (node (lf 286725) (lf 11879702673) (lf 1013431976714764496) (lf 131953475846196)) (node (lf 113809185431687) (lf 1423171021246464044) (lf 67076786634802) (lf 113809185431687)) (node (lf 18143619768329) (lf 6241787981) (lf 3195139) (lf 18143619768329)) (node (lf 100616656707719) (lf 119311307415701) (lf 126453501706256) (lf 100616656707719))) (node (node (lf 2483200005) (lf 12282405043) (lf 1108016365720617126) (lf 1597547)) (node (lf 14161191059) (lf 1564735) (lf 16980582645) (lf 14161191059)) (node (lf 14698373275) (lf 7449731143) (lf 3211559) (lf 14698373275)) (node (lf 92919873962120) (lf 136354476007636) (lf 131951596797976) (lf 92919873962120))) (node (node (lf 10134560903) (lf 1098977826827436180) (lf 1941739) (lf 16107044950)) (node (lf 117108257235091) (lf 1630403) (lf 2056315) (lf 117108257235091)) (node (lf 158331889188880) (lf 1712209) (lf 3309887) (lf 158331889188880)) (node (lf 4094042157) (lf 68725987057749) (lf 15033720928) (lf 4094042157))) (node (node (lf 92918464454791) (lf 1107986125593821334) (lf 7584211047) (lf 16644923512)) (node (lf 47830433718291) (lf 113263053914246) (lf 9335178535360133824700) (lf 47830433718291)) (node (lf 11611218085) (lf 6107603027) (lf 3342691) (lf 11611218085)) (node (lf 7449468967) (lf 6510338135) (lf 11274993704) (lf 7449468967)))) (node (node (node (lf 1106053) (lf 132503030833321) (lf 134156258132164) (lf 116560447045686)) (node (lf 13892706439) (lf 16980091067) (lf 2007251) (lf 13892706439)) (node (lf 119307280507017) (lf 7315628109) (lf 3326211) (lf 119307280507017)) (node (lf 127005875364007) (lf 9002984002601856041108) (lf 10200834072) (lf 127005875364007))) (node (node (lf 11074084997) (lf 12282388627) (lf 7584145449) (lf 16913031292)) (node (lf 14161240211) (lf 12819325111) (lf 2072821) (lf 14161240211)) (node (lf 120956615032972) (lf 4058707078566841466894) (lf 3195179) (lf 120956615032972)) (node (lf 483373) (lf 6376104027) (lf 11275624488) (lf 483373))) (node (node (lf 11208351879) (lf 34638307680279) (lf 1941613) (lf 15033262176)) (node (lf 10268876933) (lf 5704884293) (lf 1007675) (lf 10268876933)) (node (lf 319523) (lf 5436448785) (lf 3195211) (lf 319523)) (node (lf 7315365933) (lf 123709890978005) (lf 1335403) (lf 7315365933))) (node (node (lf 92919001325701) (lf 4094124059) (lf 132507192058063) (lf 138554572243056)) (node (lf 47832446984211) (lf 43985163288584) (lf 7382745150) (lf 47832446984211)) (node (lf 12148121765) (lf 12470404365078758055954) (lf 3211631) (lf 12148121765)) (node (lf 16040468655) (lf 15101321435) (lf 15771959336) (lf 16040468655)))) (node (node (node (lf 1335431) (lf 11879653521) (lf 1892455) (lf 15772074038)) (node (lf 792713258540826760) (lf 1548469) (lf 2023635) (lf 792713258540826760)) (node (lf 118757524684936) (lf 13758931085) (lf 3211543) (lf 118757524684936)) (node (lf 1384489) (lf 47834326425623) (lf 100065759117336) (lf 1384489))) (node (node (lf 11074183301) (lf 32988906012708) (lf 991345) (lf 15772319828)) (node (lf 46732801122323) (lf 1564847) (lf 2007221) (lf 46732801122323)) (node (lf 12819062935) (lf 14027448463) (lf 3326251) (lf 12819062935)) (node (lf 1433773) (lf 4501428942933745877018) (lf 12215148598) (lf 1433773))) (node (node (lf 13356032135) (lf 34088551759894) (lf 16980517101) (lf 138553498501216)) (node (lf 117108257235077) (lf 13758931077) (lf 1135045110511911098) (lf 117108257235077)) (node (lf 1368227) (lf 123709085573265) (lf 3162451) (lf 1368227)) (node (lf 15906250925) (lf 123709890928845) (lf 16643981347) (lf 15906250925))) (node (node (lf 9731940485) (lf 12819325083) (lf 1080995317913600174) (lf 9731940485)) (node (lf 100615582834835) (lf 1679555) (lf 2072801) (lf 100615582834835)) (node (lf 30239724216359) (lf 1744981) (lf 3342703) (lf 30239724216359)) (node (lf 16040583343) (lf 53332555735073) (lf 100067638165556) (lf 16040583343)))) (node (node (node (lf 873787397950718084) (lf 1466419) (lf 1108016365720846534) (lf 14228676692)) (node (lf 936845489248239752) (lf 2072765) (lf 2056371) (lf 936845489248239752)) (node (lf 1269907) (lf 5436465223) (lf 3178789) (lf 1269907)) (node (lf 92919941079177) (lf 51682885550102) (lf 123155503644696) (lf 92919941079177))) (node (node (lf 2617434119) (lf 103915996995749) (lf 893035) (lf 15033172054)) (node (lf 46732801122309) (lf 1564849) (lf 16577781943) (lf 46732801122309)) (node (lf 122058542629006) (lf 16040845519) (lf 3309885) (lf 122058542629006)) (node (lf 1532079) (lf 1810525) (lf 14228414548) (lf 1532079))) (node (node (lf 22541666230281) (lf 135801968320663) (lf 16980484269) (lf 138553901154406)) (node (lf 14295670933) (lf 5839118407) (lf 68727664902204) (lf 14295670933)) (node (lf 29140078370853) (lf 1008921229322190992) (lf 3318163) (lf 29140078370853)) (node (lf 15906349229) (lf 9298167940976811344076) (lf 98967321215016) (lf 15906349229))) (node (node (lf 13758734477) (lf 9224227824150620029082) (lf 1085498367919390896) (lf 13758734477)) (node (lf 12282159251) (lf 1794255) (lf 1974497) (lf 12282159251)) (node (lf 88859811120685952352403462) (lf 50583239688212) (lf 92368640737296) (lf 88859811120685952352403462)) (node (lf 11216124826914795126800) (lf 53332488618016) (lf 123157382692916) (lf 11216124826914795126800))))) (node (node (node (node (lf 155655) (lf 16174686383) (lf 1594332549051342882) (lf 136351522422836)) (node (lf 11745239183) (lf 1423205656064114732) (lf 2023669) (lf 11745239183)) (node (lf 13745371906056) (lf 7315529805) (lf 3227907) (lf 13745371906056)) (node (lf 127005875314855) (lf 9003002018649834406084) (lf 131951059927056) (lf 127005875314855))) (node (node (lf 4630683653) (lf 12550840499) (lf 9076870067985174806694) (lf 1925315)) (node (lf 10403111059) (lf 4228341815) (lf 2040053) (lf 10403111059)) (node (lf 12550627475) (lf 5302181903) (lf 3260711) (lf 12550627475)) (node (lf 96768366002312) (lf 123159866671256) (lf 136349643374616) (lf 96768366002312))) (node (node (lf 11208302727) (lf 9002857884217955877012) (lf 1958123) (lf 16643981398)) (node (lf 12147925139) (lf 1728707) (lf 1024123) (lf 12147925139)) (node (lf 158336117121040) (lf 6510223439) (lf 3326271) (lf 158336117121040)) (node (lf 7315267629) (lf 68725987057741) (lf 15435874339) (lf 7315267629))) (node (node (lf 92919001325703) (lf 1107989974220062870) (lf 7584211023) (lf 16912449643)) (node (lf 30238247673863) (lf 126457193447558) (lf 8188182622) (lf 30238247673863)) (node (lf 99517145063557) (lf 5704933395) (lf 3178861) (lf 99517145063557)) (node (lf 7449600047) (lf 6510338127) (lf 123156577386536) (lf 7449600047)))) (node (node (node (lf 1204357) (lf 11879686289) (lf 134156258132132) (lf 12214517814)) (node (lf 13892968591) (lf 139100906021045) (lf 2007219) (lf 13892968591)) (node (lf 119307280490633) (lf 14027432133) (lf 3350935) (lf 119307280490633)) (node (lf 127005338427527) (lf 9003002017000365523092) (lf 10939990040) (lf 127005338427527))) (node (node (lf 13221568645) (lf 12550824083) (lf 991335) (lf 14227783764)) (node (lf 7748434236364146507923) (lf 1564859) (lf 16980549845) (lf 7748434236364146507923)) (node (lf 120958896783508) (lf 14027448519) (lf 3244331) (lf 120958896783508)) (node (lf 385059) (lf 6241869907) (lf 12080021539) (lf 385059))) (node (node (lf 13355835527) (lf 34088551858214) (lf 68727060930637) (lf 15772418144)) (node (lf 12147957909) (lf 5704818693) (lf 16980599003) (lf 12147957909)) (node (lf 417827) (lf 7584096337) (lf 3244363) (lf 417827)) (node (lf 11879686309) (lf 15101305051) (lf 1925283) (lf 11879686309))) (node (node (lf 92919001391241) (lf 12819341499) (lf 132507192058031) (lf 138555109113976)) (node (lf 47832446984199) (lf 745551) (lf 2072825) (lf 47832446984199)) (node (lf 12148056197) (lf 14698586323) (lf 3244399) (lf 12148056197)) (node (lf 12819226791) (lf 15101321423) (lf 131952670539816) (lf 12819226791)))) (node (node (node (lf 1597575) (lf 16174686377) (lf 7449927751) (lf 131953610063926)) (node (lf 936828446616682632) (lf 16980091061) (lf 2023603) (lf 936828446616682632)) (node (lf 118757524668552) (lf 14832738445) (lf 3195163) (lf 118757524668552)) (node (lf 22542605918217) (lf 51682885648454) (lf 13087473688) (lf 22542605918217))) (node (node (lf 13221666949) (lf 32988906012692) (lf 8121098281) (lf 131955623329876)) (node (lf 29138736029701) (lf 12819325111) (lf 16443416757) (lf 29138736029701)) (node (lf 104463940632718) (lf 14966972615) (lf 3211569) (lf 104463940632718)) (node (lf 1417379) (lf 14967070875) (lf 1597475) (lf 1417379))) (node (node (lf 1122313) (lf 105015642841255) (lf 16175177933) (lf 15772467302)) (node (lf 117110136316053) (lf 14295801989) (lf 2072701) (lf 117110136316053)) (node (lf 1466531) (lf 132505178595473) (lf 3227987) (lf 1466531)) (node (lf 12684992677) (lf 15101305045) (lf 16644333688) (lf 12684992677))) (node (node (lf 11611021453) (lf 16845889723) (lf 1974385) (lf 11611021453)) (node (lf 10268893319) (lf 1794253) (lf 16712081633) (lf 10268893319)) (node (lf 30239321546759) (lf 50583239802948) (lf 3252619) (lf 30239321546759)) (node (lf 16040452239) (lf 53332622934096) (lf 13087703092) (lf 16040452239)))) (node (node (node (lf 1089541) (lf 3691421747) (lf 1108016365720846502) (lf 1597526)) (node (lf 1543675923) (lf 12685058221) (lf 1859763) (lf 1543675923)) (node (lf 1532059) (lf 6376005711) (lf 3195173) (lf 1532059)) (node (lf 792726454291169416) (lf 136904298930389) (lf 126454038577176) (lf 792726454291169416))) (node (node (lf 4764917767) (lf 846776247694688404) (lf 909419) (lf 15435874390)) (node (lf 10182981044251920580612) (lf 1548465) (lf 2039929) (lf 10182981044251920580612)) (node (lf 122058542596238) (lf 14966972559) (lf 3162431) (lf 122058542596238)) (node (lf 1925295) (lf 53332555817045) (lf 704547) (lf 1925295))) (node (node (lf 1677860873) (lf 855784546461073558) (lf 15906480301) (lf 16107044971)) (node (lf 117110136283269) (lf 6912925767) (lf 68727664771132) (lf 117110136283269)) (node (lf 29139809902597) (lf 1080978823360118928) (lf 3162467) (lf 29139809902597)) (node (lf 15906218125) (lf 1826911) (lf 100066832859176) (lf 15906218125))) (node (node (lf 918828891648401540) (lf 1548349) (lf 1007699) (lf 918828891648401540)) (node (lf 12282159239) (lf 1925327) (lf 138555110064352) (lf 12282159239)) (node (lf 100617059377319) (lf 119311307530437) (lf 98965710602256) (lf 100617059377319)) (node (lf 11879702697) (lf 15101321433) (lf 126455917625396) (lf 11879702697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1392338c2df072d 0x125c133467387b6 0x123c124425f84be 0x894131423f847e) (w 0x3640b3823e8493 0x19d626384ea84cf 0x4aa33bc3630731 0x13aa0ecc1d703b2)) (q (w 0xc5403f467988fe 0x19f614a82428cf7 0x93a33fc2df0739 0x5840d982a902ea) (w 0x140c284851d0a5e 0x5d600585010a0e 0x1a0624b849f083d 0x94202fc05f0211))) (q (q (w 0x120c1cc46838902 0xe4424683888d0b 0xe4624d838a8713 0x72246c36306f1) (w 0x72343c0c301a6 0x90a344c0f301ee 0x15c4293468b890e 0x1a3627d86548a4f)) (q (w 0xad40e1468f89de 0x5a40d24691855e 0x15362bd854c8d27 0x139a34ac363072d) (w 0x1a661cb869788fe 0x3c228bc57b0a2d 0x82c0e140f18a2a 0x1a6e10f82388a2b)))) (q (q (q (w 0x1a7625584a50c11 0x129625284af0c71 0xbc4299855d0aa1 0x32c00e469f8366) (w 0xc9c19586988d43 0xcae0b1823e864f 0x14d60d9850f0a69 0x1a66159818504bd)) (q (w 0x1a8e1ed84af0715 0x72352c1cf0385 0xdea315c5d70c56 0x5540d246a786c6) (w 0x132c27546a982a6 0x14ce29981b28d57 0x69a356c6790731 0x187c34446af83fe))) (q (q (w 0x37c35046898b82 0x1ac6226840e8d43 0x1032359c4c709bd 0x1ad618783118622) (w 0xb0235bc4a70985 0x45a35cc1ef03d2 0xedc1f846bb819a 0x4fc09b83370d7b)) (q (w 0xbc42a6856c8d7f 0xf941cb454d88d6 0x1b0e1de83f68d83 0x12a4362c4b90985) (w 0x1b2610f824e8d8f 0x103420881db08c1 0x7540ed81a88d97 0x135425146cd88c2))))) (q (q (q (q (w 0x50405581270d9f 0xe7427580e1054a 0x1b2c1bf82d7003a 0x55427785a9098e) (w 0xcdc17e82f30b46 0x106c16282e50676 0x12a425c82db00aa 0x11dc363859b07ca)) (q (w 0xdfc27c85a486ff 0x1b1e0b9825286ff 0x8d2368c2d70d95 0x89412246d3843e) (w 0x1b5e1b186c08dab 0xdfe1bf82db0b32 0x166a36cc16d0481 0xa8c0e1437f86fe))) (q (q (w 0x5a420742918522 0x1436287850c8547 0x136a287c6b109b5 0x75c0e146b1889a) (w 0x9241228243056e 0xacc13146db844a 0x1b7e11581c28dbb 0xfda370c4c709b5)) (q (w 0xd3c1fd46e3869e 0x1b9e1e284da8dcb 0xb92374c2c505c9 0x3ac1ce46eb866e) (w 0x1bbe10f82528ddb 0x185c378c3e50dd9 0xd4e1a983fa8de7 0x141e28485070015)))) (q (q (q (w 0x4ea284c4a70819 0x17408446f5823e 0x1bde226847c80bb 0x114a185c30b09b5) (w 0xbc42a585030ace 0x63436f82628a97 0x89412046df82aa 0x1bee13b84a28df3)) (q (w 0x5540e186df0456 0x8a400e46fd831a 0x70a37fc24304ce 0xa9427447018306) (w 0x1c1608f81308e07 0x1be2383c0bb0d35 0x87c11b470982da 0x14be29781b28e17))) (q (q (w 0x70a2a7c54f05e1 0x1bfc14fc29f0512 0x1c3601a82428dff 0x8c2387c0bb0471) (w 0x117427240ab8156 0x1c4e22e840e8e23 0x2a240c48109d5 0xb02280c5030a02)) (q (w 0x3ac1cd45038566 0x1c5e1d384c28e2b 0x123238cc0e10739 0x1c6e1e2848d8176) (w 0x1c3e0a5814f0e1d 0x1bfe0aa86ff0325 0x9f238ec5410555 0xef41c5471f8456)))))) (q (q (q (q (q (w 0x1c8e07582528e43 0x60c17282ff0dfd 0x15435084ab030e 0x72392c2c502aa) (w 0x1c9e251837102de 0x94a394c4ab058a 0x1cae075839b0906 0x74396c2d70821)) (q (w 0xb1435082450452 0x8f4394472f8956 0x55402a841b0e5e 0x6f427784d50972) (w 0x6fc16282e505fa 0x7bc0f482c100aa 0x70c1388726837f 0x90c0eb82e505fe))) (q (q (w 0x6fc0c982250daa 0x12e416286a10e4a 0x12ac20d805502aa 0xfcc25c84ab0e2e) (w 0x12e42538716837f 0x186a0f4c3f303af 0x1ba211ec6490de2 0x38435f46a180aa)) (q (w 0x1b561278253054a 0x1b5238bc11d025d 0xfcc10f86a10676 0x2ac25146d582e6) (w 0xcdc0a0811f09aa 0xa9435082fd0676 0xe7433a836101c2 0x185430783e50d82)))) (q (q (q (w 0x12e416d823d0daa 0x13bc1bf841b02aa 0x5060f484a9037e 0x26211ec6d10039) (w 0x38412946d580ee 0x1c9e15986be8e4b 0x4f439380a70479 0x106c0aa83f30566)) (q (w 0xcdc19d82ff05e6 0x13e402a82c505ca 0x5040f484a909de 0x7a61098098814f) (w 0xe2211ec35107f5 0x6e426a472785ae 0x1bf624d844b0dfa 0x128a394c3e50bc9))) (q (q (w 0xfe2397c371045a 0x474057473187ca 0x10e430247338192 0x6fc05385dd09f2) (w 0x17ec39585f4814f 0x5cc05381870282 0x29e0df837f05b6 0x128a0a0c0ad06e5)) (q (w 0x38408841bf86e6 0xe8c25484c286ff 0x1cde090812e8e6b 0x1cd431d86d70c91) (w 0x13bc25c80a705b6 0x47412b81be8e73 0x1bf416281390d7e 0xb9417e81bf8676))))) (q (q (q (q (w 0x106c02a82c50972 0xdd425384d707e6 0x50425146fd8e72 0x4e413a80ab09aa) (w 0xbf419d82c50d7e 0x554321814185ca 0x135c1f98055058a 0xb1437583750466)) (q (w 0x1bac37e427580aa 0xb6c25c86d704ea 0x129c20d8055058a 0xcdc0df42758e72) (w 0x12e439a82e505fa 0xfcc20d8055058a 0x129c39c84d7014e 0x1cd431a8140837f))) (q (q (w 0xfcc02a82c502aa 0xcdc35041418466 0x12e40df8141066f 0x129c26b80a70836) (w 0x1b3a0a0c2750e72 0x12e439a41bf8462 0x9e42514231814e 0x9cc37d427584f6)) (q (w 0xdcc0df8275027a 0xbf419d80f901e6 0x12e40aa823105ca 0x29c20d8055058a) (w 0x129c119873909ae 0xbfc17241418282 0x15416283370282 0x2460f880908283)))) (q (q (q (w 0xb6c2fd86d70bf1 0x12e405387350282 0xa5435c86fe8283 0xb1402a81550d0e) (w 0xa7c12141bf8956 0x6fc112818d0463 0xbfc25581550d0e 0xb14053814105ca)) (q (w 0x5bc12240a780aa 0x1044189840e8283 0x9ce0308106837f 0x9ee14f87090385) (w 0x108a172c46509cd 0x1be219bc4b90812 0x70a20dc2250e1a 0x9ea145c28b0532))) (q (q (w 0x9ee13082ad0562 0x1a1e029805504c9 0x107a367c33908e9 0x131c27346eb8812) (w 0x1bee16d84268df3 0x38413246fd88c6 0x45401581128dff 0x1ce625c86b68e1b)) (q (w 0x4ba39dc2ad0385 0xb7c322473d823e 0x1a960f586a48e7f 0x9023a0c0490845) (w 0x9123a1c48b093e 0x2a3a2c48b093e 0x12d40a0450d8a1a 0x1d1e16f839a8283))))))) (q (q (q (q (q (q (w 0x9923a4c1f304c1 0x7be112824903de 0x128a3a5c4bd0491 0x7c409f474d84e2) (w 0x4ca3a7c2b904be 0x7bc36d40318062 0x1d46159825e8db7 0x19ea3a9c4c709d1)) (q (w 0x134048467b8066 0x112e22584d48123 0xdca239c44708e5 0xb0c16c4373858e) (w 0x64e0aa819285b3 0x11d2173c2c505cd 0x11142304475888e 0x5c60a9817088c3))) (q (q (w 0x2aa26ac4bb0491 0x54c35240ab84f2 0x1a9622386ce84f3 0x114a33ec0cf0cf9) (w 0x125c3454453887a 0x5f60a6817c8d17 0x11aa0bdc14d02f5 0x1104203446b887e)) (q (w 0x5860a58160880f 0x1c4a34cc0ff0d31 0x12cc39646cf895a 0x1b7e25e86de8e27) (w 0xc9a366c4450d99 0x12cc368432787d6 0x1cb630a86908da3 0x2a0bac14b02e9)))) (q (q (q (w 0x1414005450b8a16 0x141629581b28017 0x6ca295c52d0365 0x154417841b38a62) (w 0xbc62a982f08a5b 0xdb2298c55706d9 0x15541b645518ab2 0x154e2b0840686db)) (q (w 0x101a2aac565080d 0x157c20345578ac6 0x14fe2bc853e880f 0xdb2282c5790a09) (w 0x15e4203436d8af2 0x147e2bd851e880f 0x2a2acc57b0ad1 0x15ec295400b8af6))) (q (q (w 0x144e2bb85128a57 0x14c2290c5770a41 0x15dc2a945318aee 0x6ce2b881b28aa7) (w 0x146a28cc55d0a31 0x15742ad451b8aba 0x142e2ae850a8ab7 0x151a296c55d0a59)) (q (w 0x189c00e45478a92 0xbee17d801c8a93 0x72163c2c70039 0x16dc00e42c38586) (w 0x157e312801c8abb 0x72162c2c50039 0xbd400e42c98592 0xc06180801c85eb))))) (q (q (q (q (w 0x722b0c5e10039 0x18b400e45638c3a 0x15a6314801c8acb 0x722b8c61f0039) (w 0x188c00e45778c16 0x15ee2cb801c8af3 0x722cbc6210039 0x6c181401d8bee)) (q (w 0x16de2dc83028037 0xc0a009c0130605 0x173c2db4017802e 0x15262e785488607) (w 0x1572055c1570155 0x17342af455d8292 0xb260ac82c88abf 0x155220dc4ab0835))) (q (q (w 0x5442ab455582a2 0x101e0a884068aaf 0x15822a9c1510aa5 0x16f42b145618b5a) (w 0x15962ed85648ac7 0x15c22b4c5d30ad1 0x16d42bb45718b82 0x15e62e485788aef)) (q (w 0x165a2bdc58f0af5 0x16c400e458f8b8a 0x165e36f825e803b 0x18aa2dac5b50e59) (w 0x199400980170036 0x3ec07a82c28b6f 0x173625e84228b73 0x8a412245cf830e)))) (q (q (q (w 0xb8428345e182d2 0x17de1cc839d06d6 0x182e30284650bfd 0xb0a30ec1670489) (w 0x3d400e461f86e2 0x61c20f462181f6 0x189601a82408c47 0x189e10782050385)) (q (w 0xb02071c0e30a0d 0xf8c3554629854a 0x1aae11182508c5b 0xefe1df83e307f1) (w 0x26236fc48304a1 0x5dc129472d8112 0x38e07380e282ef 0xa12030c0610211))) (q (q (w 0x132426f42858a72 0x1d5611282428993 0x1d5e30d84f30c2d 0x1d66221843f09cd) (w 0x139a266c4cd09d5 0x1d6e1f383fb0642 0x94a3aec0390585 0xa942754197832e)) (q (w 0x1d760a9875c8ebf 0x11aa2b7c56f08d5 0x63420f47618aea 0x5c2b8476388de) (w 0x1d96321801b0026 0x12dc14a80dd0ea9 0x1da623184e68ecf 0x14b23b5c0750131)))))) (q (q (q (q (q (w 0x70a3b6c3e707c6 0x186a108c211040e 0xa5411f476f878a 0x10740f981928ee3) (w 0x189412147738846 0x1dd604380988c4b 0x37411847778412 0x1de619984748463)) (q (w 0xdca3bdc17f04c1 0x50c11e477d8152 0x1d0602387408eff 0x17a23c0c087026d) (w 0x11408b4783885e 0x5b411f47858226 0x11640b6840e8f0f 0x1e2e21a85ee8f13))) (q (q (w 0x1284272840b071d 0x107a272c243093a 0x103a3c6c41d014e 0x1a4088478f8812) (w 0x10242844791819a 0x1d260fa87488a13 0x1e323c9c191066d 0xcb23cac4b90812)) (q (w 0xc9e23382dd064e 0x1b62196c0d90281 0x189c16042938526 0xf041f083f88db3) (w 0x5340a7824e87c3 0x1aee03686ba8f2f 0x1e523ccc21f0909 0x1e76276879b88c6)))) (q (q (q (w 0x17823cfc169047d 0x38408945e1896a 0x189625a86248f43 0x11d2339c4af0ce5) (w 0x108c20e818f067a 0x1e9625582428f47 0xb021a9c14306a5 0xa543cf47a78d22)) (q (w 0x1eae1b8838a8f53 0x10423d6c1df08c1 0x77423047af8812 0xeee1e783ba8f63) (w 0xf3e1ad80790139 0x1032289c5130a75 0x61c132453b88f6 0x1ed625d87348f67))) (q (q (w 0x8da3dbc0d10225 0x12d412247b9843a 0x30c12247bb844a 0x9f23dec4b502d2) (w 0x5a43dd4127824e 0x1eee1c2841084fb 0x158a3dfc68504a5 0x18d400b80130036)) (q (w 0x30406685628c6b 0x1f0e0f684748f83 0x1f160b482270481 0x69a28ac1ff0a29) (w 0x9823e3c1830406 0xd8c1cd47c9897a 0xc341d682f08f97 0xa9c154869e861b))))) (q (q (q (q (w 0x1f360758676875b 0x173a01cc03902e1 0x2f428647cf8812 0x10d432c47d1816a) (w 0x1a1412847d3885e 0x143418647d581d6 0x137c11b84dd004a 0xac0cf430d846a)) (q (w 0xa0c26f47d7806a 0x1f6e1d281128fb3 0x1484077817702c1 0x5de299852f0a16) (w 0x3bc12980410735 0x1f760cc85aa8a43 0x16ec3efc3630909 0x5440a783a30b7e))) (q (q (w 0xf9433b47e1898e 0x3e412985b28fc7 0x44c070814f029a 0x1f8627785d90fc2) (w 0x28c2ae47e58162 0x1cea3f3c41b0486 0x3642ae473b82da 0x1fae07f855c8fd3)) (q (w 0x89402882950fcd 0x172c0a4827b0956 0x9ee25d84ab044a 0xa7a3bdc2b10ef5) (w 0x7bc3f3c5cb0292 0x1cea3f6c27b0976 0x1fb412085cb0292 0x12ec0f784ab044a)))) (q (q (q (w 0x189213dc27b09aa 0x6a415b81c303a2 0x31c2ae81670056 0x9940f78249030a) (w 0x7be11285cb0292 0xae0b3802b0349 0x59e051825b0fd6 0x59c13080510fd1)) (q (w 0x14611281ef0146 0xac2ae80450d25 0xae02880a304ba 0x14424387e70481) (w 0x7ac0d04051844a 0xac028817f04be 0x1baa015c27d02d2 0x10ec2d54051831a))) (q (q (w 0x9ec2ea802b02cf 0x7be34b83988057 0x9260a7814d04a5 0x96e0a7814d0e45) (w 0x175212ec2a50f2d 0x13cc27785d1086a 0x9f618982d884f7 0x18960a8814f0fbd)) (q (w 0x1a4e26383e505c9 0x139c172879b0b8d 0x131c1f284e68d2f 0x16fc27d85c30dd7) (w 0x119413dc27b0bb2 0x11943ca85c688cb 0x13ec2e1827b08c6 0x9ec27c85d084f7)))))))) (q (q (q (q (q (q (q (w 0x119606b87a884f7 0x116414f87c50385 0x5a40d0840f0306 0x16ac10b84b50812) (w 0x52421a843b0ba2 0x1cee13d85d50b96 0x1e6e25a82890f89 0x16cc12e82950581)) (q (w 0x5243cd85150056 0x10c42d5402b8b96 0x175439d85c70056 0xce4374402b84f6) (w 0x44212ec41f0293 0x157213dc0fb00ce 0x444132806d045a 0x157625e818704f6))) (q (q (w 0x9ee13d82e701f2 0x44a173c7cf0b8d 0x53c0a683a30e4a 0x7ec10b87dc8b97) (w 0x1e5c15282c109fe 0x44c08883a100ae 0x5342e5824901c2 0x59a0fdc4d70296)) (q (w 0x10bc2e380f90aba 0x9243f085d48493 0x8d413f81fb0b66 0x16bc2dd814b01a2) (w 0x1a5a0fdc14f0056 0x13e42e185d107ca 0x12a41c583d70493 0x15741cf82488abb)))) (q (q (q (w 0xd840a582390162 0x54401585af090a 0x1d043744249829e 0x85c20f81a708da) (w 0x16ac20481870f9e 0x10d421d85c70ba2 0x9742e7455d885e 0x9242ae85d48b57)) (q (w 0x10bc2e3455d8b76 0x9242ea855d097a 0x1c8c2d942498b76 0x5340fd858d0492) (w 0x1ba20fdc4c7029e 0x131c31242498312 0x8ac13041fb83f6 0x130e25d84c28abb))) (q (q (w 0x16ee015870f0b5d 0x171e0fd84f50bb1 0x9ee217827b05cd 0x16cc12980e10fb5) (w 0xdd40a7814d04f6 0x16342ea81670baa 0x8e20a6c5c70b76 0xac2d7814b029e)) (q (w 0x5360a680b102cf 0x1c3c11c87e50b19 0xac2d7814b029e 0x144c05f414d829a) (w 0x6ac0048005050e 0x8e40fd814d0362 0x16bc0a5814f046a 0x132c24240058056))))) (q (q (q (q (w 0x260a8814f06d2 0x19e20a8c3050795 0x14e41cc853f0556 0x8d41fc82870206) (w 0x170c1f2816704b6 0x6ac0a5814f0b8e 0x16bc0fd81b1035e 0x1ab213dc0050056)) (q (w 0x5441fd81030556 0x14e429e853f0ab6 0x6c40d781ab050e 0x8d41f2814d03f6) (w 0x53c0b3800904b6 0x1401585af0296 0x12f4028400584f6 0x142e385c28013))) (q (q (w 0xe7437e81ee800b 0x97c13080e1093e 0x16fa015c3e5097a 0x1b408b4005800a) (w 0x48422584a280a3 0x1eb2055c2750156 0x12e43c6414b8632 0x53e25b8230829b)) (q (w 0x10920a8c3eb064d 0x1ef20b3c4210926 0xf9433841ab8452 0x5461a48150835f) (w 0x12120d8c43b0f05 0x3b4126850d0aaa 0xe6433a82e105be 0xd8c1678005072e)))) (q (q (q (w 0x94a0fdc36306ee 0x32c2f0423182f2 0x96e0758272849b 0xe6213ac0eb020d) (w 0x6140d2427b81ca 0x88c129428780ce 0xc2c1bb42e781da 0xe8408b43198792)) (q (w 0x3dc079858e864f 0x123c24387b28693 0xf2e1e283f686ef 0xebe1d783b107ed) (w 0x13a21d8c3b10aa1 0xfac34f44218d06 0xfe2212c00507d2 0x1402182c3fb060a))) (q (q (w 0x140054501800a 0x1436002850c8017 0x142a283c0050a0d 0x14299450b800a) (w 0x14ce00285348a27 0x1412297c0050a5d 0x142954505800a 0x6ce00281b28a57)) (q (w 0x1a7a29ac0050bed 0x140714539800a 0xeb600283ac81c7 0x1f42186c0050619) (w 0x140bb453d800a 0x5de060862a800b 0x14fe2d283a30c6d 0x154606080cd0c55)))))) (q (q (q (q (q (w 0x14a6285852902f5 0x188a2adc68104c9 0x142c291458d8812 0x5c2c7452382c2) (w 0x16be327801b0026 0x4ca2d9c50d05e1 0x1c022ddc1df03ba 0x170e0b385bf82aa)) (q (w 0x171e1f582dd072d 0x16ca078c00b01e1 0x12f43d945b3859a 0x87c07582508b97) (w 0x198410b85ec8ba3 0x176621d84350bab 0x19d22f0c4bd0b19 0x12437445f787ca))) (q (q (w 0x188e25e86228093 0x111c20f80550839 0x154c2a746258892 0x1a5e37484268d07) (w 0x1a7e26383e503f5 0x3ee07a80fb0a91 0x199421484310ba9 0x10b433045d589f2)) (q (w 0x14e22eac5ed0baa 0x354193445188a2 0x85c2158660864f 0x189437445398baa) (w 0x112417f8447083a 0x14e629c86570972 0x1efa2eac2db02cd 0x190c1f2862581d6)))) (q (q (q (w 0x1ab6223816702e6 0x1bf613482db0e31 0xb62380c4bd084e 0x1764332470f806e) (w 0xe420645398a72 0x3340884039881e 0x1c6607683988bb3 0xa8e22484450545)) (q (w 0x188e22484470c45 0x1c52240c481049d 0xa8a36fc0eb0dbe 0x123c13042a3896a) (w 0xa9407082688e47 0x152606085488e4b 0x137239dc0b501e1 0x1a4c3344783898e))) (q (q (w 0x111c0a6865709de 0x193c27c86610892 0xfda224c64309f6 0x1a4e1a7866987ca) (w 0x190a3c6c27f046d 0x190e35682db0de2 0x190c32bc42f0cad 0x17b2321c4490cca)) (q (w 0x10ec2f642a38546 0x112433286230d5b 0x185422486650cae 0x198427e864f0c86) (w 0x190e11082348c47 0x11a61f3846909cd 0x1cca2d1c6230b45 0x188e1b8822d01fa))))) (q (q (q (q (w 0x19ca32bc6290ce9 0x135c27f4733853a 0x1efa3d4c3f30f2f 0x3a428647ad82f2) (w 0xeac35140e581ca 0x5ec29585248a1b 0x1ee613f87b88f67 0x168a3dec47709fd)) (q (w 0x168e2248665086a 0x198218cc3630631 0xbc1c447c589fa 0x1c9e06d87268fa3) (w 0xa8a12ac17304a9 0xa8e22486650876 0x1f76224843b0cc9 0x112433284350f89))) (q (q (w 0x1b42ec464f8c9e 0x1f1607785068bb3 0x15223efc3c509bd 0x1b222a4c5a3019a) (w 0xb040cf82a502e6 0x8dc34d827f02b6 0x19c34c8615043e 0x168c29c80b10a92)) (q (w 0x112435686648a93 0x10d423e86608d5b 0x11f23f0c06f06ba 0x444330806f06ba) (w 0xa8c3018549086a 0x111417f82f9088e 0xfcc22486650a72 0x168c3ee85ed0c9e)))) (q (q (q (w 0x168c0b580fa86bb 0x3ec377861481f7 0x6a40b982a30c06 0xd740708539034e) (w 0x111c35687e10d5a 0x14e422282ff05f2 0xfcc2d184490cca 0xc9437c40fb8c9e)) (q (w 0xbe61f583970547 0xbae1cd82eb020d 0xdea17fc11f026d 0xaaa175c36305d6) (w 0x1be433a826b03ce 0x110c220848486bb 0x2f605e873a86f7 0x1332220c4cb05e1))) (q (q (w 0x5740ba4443854e 0x11742094175843e 0xf241e1854e8827 0xf2614086428787) (w 0x195204fc09f01e1 0x55413040f189fa 0x13d42ce444582ae 0x28607680a0888f)) (q (w 0x1032224c0ed0d55 0x3ec0e144cd8812 0x14e607d86908387 0x165a2a4c0fb0da1) (w 0x3ec36d459781f6 0xa4607d82908b47 0x1b2a14fc0fb053d 0x3ec14545ed81f6))))))) (q (q (q (q (q (q (w 0x9e607d82788517 0x189a009c0fb0025 0x3ec00b460381f6 0x6e07d801a802f) (w 0x8420a7c0fb029d 0x3ec36c421181f6 0x145607d85148c2b 0x170a313c0fb0f4d)) (q (w 0x3ec2df45c381f6 0x3bc170839a81f7 0x190e07985648b7f 0xa12327c0ff04bd) (w 0x87c29042858a0a 0x59422c840e8a43 0x19961f984fe8cc3 0x1a4629c85150581))) (q (q (w 0x1aae009801b0ac1 0x1ab631381650351 0x17f2365c5330aa9 0x912368c59d0176) (w 0x1eba36cc15702a6 0x25236dc4b502d2 0x3342c7473b810e 0x3ac17547a78182)) (q (w 0xae415b81c28fbb 0xfc05d80bc856f 0x2f611685ca807f 0x19da355c0170d55) (w 0x5ea3d0c3a50f42 0xb9c22487e183c6 0x39418e82f08fcb 0x2e41fd83bf060a)))) (q (q (q (w 0x4ea05cc3e50206 0x1a42025c13d0096 0x14e4025431d823e 0x127c130404b863a) (w 0x1a4618e812e877f 0x1fa3f3c2c10416 0x4ac1608317042a 0xc5e18e85390d22)) (q (w 0x19c03681ab0ac9 0x16ce16785b28357 0x1632348c29f048d 0x163625e87cf0d4a) (w 0x70a3e7c1cb0469 0x172237ac2b70dea 0x1c723f4c1570b96 0x3f4315471d8a56))) (q (q (w 0x97421147eb81fe 0x1fb6352841e84bb 0xd8c33b80b9072d 0x1fbe0e682848173) (w 0x1d1a398c3c50e61 0x1240d347f186c6 0xce40e1820d0fe7 0x1a042e781f50d4a)) (q (w 0x994115849f04be 0x13bc304420d8976 0x1fde0b286ce8feb 0x1fe607980f70c55) (w 0xa54133832b062d 0xd541ac85b684cf 0x1fee10181a88657 0x1a7a1f7c3ef0b6d))))) (q (q (q (q (w 0x19c2b2469f878a 0xc4c23047fd80da 0x9f420747ff881e 0x103c01b827c9003) (w 0x125c12280378822 0x58c0e1427d8926 0xa7c121823f044e 0x36406385648927)) (q (w 0x114622784509007 0x181a3f8c0eb0fe1 0x3ac3f1480589f6 0x202616c85ec900f) (w 0xda124c249083d 0x41a3cfc79f0e86 0x3dc321480b80b2 0x203623181668c87))) (q (q (w 0x9723a3c7470cb5 0x3fc2b2480f830e 0xa2c160481181fa 0x1f9c09a812e9027) (w 0x82c15f804a826b 0xafc18e81308097 0xd3c1e542bf8416 0xaf42ae47e787ca)) (q (w 0xce4024455d8a2a 0xae615c8268902b 0x186240bc1870b1a 0x12ec407481981f2) (w 0x484096480f81fe 0x54c0aa81a09037 0x203616d880c903b 0x4543ed806702ed)))) (q (q (q (w 0xafa0bbc6bb0ff2 0xfc417b83d300fe 0x12c18e8137067e 0x1ab41058215057a) (w 0x194a025c5d9053a 0x205a15ec4f507ca 0x85428142bf897a 0x5d218ec1430b12)) (q (w 0x13c374415f82be 0x5d60a48772809f 0x70a02ec14300b9 0x5dc2f843d38116) (w 0x13d433583a50872 0x13bc2d3837509e6 0x1aa428a81a682ef 0x145407d81a0902f))) (q (q (w 0x10243cd81690fee 0x12e07b804a903f 0x1e861ba80c10f41 0x1e842b480670095) (w 0x19441f284ef0d76 0x169427985d309ea 0x10ec21a83a50bde 0xdd40bb84f309ea)) (q (w 0x7b4004404b89de 0x7b63f6842282ef 0x111235dc2171039 0xf9436844458566) (w 0x1b4608087dd0f9a 0x3ac30c831d0dc9 0xa7421c85f10cee 0x13bc15e866b0ca6)))))) (q (q (q (q (q (w 0xc7627a84f30096 0x61c0bb84710fe5 0x1d5c2e7858d0bc2 0x1f4c36885ef0812) (w 0x13d418e843b086a 0x12e02584d709e6 0x13cc2f781690f3d 0xa5c18e843b086a)) (q (w 0x12e1ba804b0962 0x16da0bbc4bd0ab5 0x4bc099812100fa 0xe40e7840e80fb) (w 0xc760b9880c839f 0x165a095c1df0255 0x3e408a41df856e 0xae60c682b88ab7))) (q (q (w 0x107c20e81910dd1 0x6bc32c45e188ea 0x5760ae8234835f 0xdca15cc4bd0571) (w 0x4ca056c0ad0772 0x7dc34b43b98aa2 0x1f02047c08f0116 0x12f43b1455181a2)) (q (w 0x28611180a08d2f 0x168a111c6d90925 0x121c13e44938db2 0x114621e845084fb) (w 0x7ea047c1f1011d 0x1c3f241f1898e 0x12c41ed84e4800f 0x7ee15080dd047e)))) (q (q (q (w 0x1072050c36b0141 0xf943ce42a1865e 0x139621986588963 0xfb41f745a38872) (w 0x179c21b865087df 0x1b6621d878a8da3 0x1b04240831d09d9 0xa94276448187ca)) (q (w 0x59c24f846304d2 0xe6416d80e10846 0x9a61f284bd0d82 0x17fa20bc417072d) (w 0x10bc3094757885e 0x1f1c02485c28ec7 0x185a0dec1bd08de 0x10d430245c3886a))) (q (q (w 0x3241b886a28f3b 0x1de40e7872c8f3f 0x6d422e80770bc2 0xd41c441cf8812) (w 0x107a01ac2d70e26 0x18ac2cb8191039e 0xf6c25e80350fd6 0xacc1d5879f0812)) (q (w 0xaf433583530b12 0x18e425283f309e6 0x13bc30c85a70096 0xd427a8652806b) (w 0x554132403589de 0x10ec01a415782ae 0x73c279878a839f 0x55c0ef4035806a))))) (q (q (q (q (w 0x36c0994157897a 0xcc404d41cf80ea 0x832198c089027e 0x8360c384150fd2) (w 0x70a0d1c7c30345 0x12f42d541eb83d6 0x1d740cf45ab830e 0x1f5c1d5838d005e)) (q (w 0x1fac250822b0a2a 0xacc3a8826101fa 0x175c0c384bd0d32 0x12c25284ef0c72) (w 0x13bc30c438d89ea 0x1c4a1c6c035071a 0x1bf2252c40902d6 0xa9423181670d02))) (q (q (w 0x9a423f867909ce 0x68a134c4bd07ca 0x8e42e7815b0672 0x61c10e849f0d02) (w 0x68c3a085aa8347 0x173a0d1c4bd093e 0xed22f0c2c9058a 0xed61f483690996)) (q (w 0x15c0d186ff020d 0x12f4279855d034e 0x9a42fe44cb830e 0x111427a81870996) (w 0x170a265c035097a 0xe361c684cb09e6 0x16ac0d180ff0571 0x46a0d1c4090b1a)))) (q (q (q (w 0x165208dc3b30a2e 0xd41c685930346 0x61c13441a389e2 0x132e11082368767) (w 0xd40d183b30b39 0x1f2201ac38d0b2a 0x118c1528427093e 0xe740f7867905b6)) (q (w 0xe5a0d1c4bd0732 0x13b433c84630df6 0x118c2ea86de871b 0x3ac12a80eb0842) (w 0x149408d839884ab 0x14a40bd836b0142 0x78c02c805b04d6 0x174412982750e16))) (q (q (w 0x14a2050c0eb043e 0x1efc1cc811b86d6 0xaa427a85fd07ca 0x9d402c805b04aa) (w 0xd40ca80a101d6 0xc740f7417b882a 0xc7637887bf04ab 0x87c34d81970141)) (q (w 0x96c2ee419781d6 0x10540bd8275032e 0x32438b4035806a 0xe64154811a82f7) (w 0x46e07587d50f7e 0x65e1f280eb0639 0xc761f286790901 0x94c210c0410739))))))))) (q (q (q (q (q (q (q (q (w 0x10d42d240ef81de 0xd42d384f3084f 0x5c374403589de 0xb44211841f0672) (w 0x1344267838f01f6 0x102425784910936 0x13143b4870081f7 0x13143af8499093a)) (q (w 0x5c00d82c28903 0xc0e16b82d10606 0x7bc29a83250add 0x14c12f4499873a) (w 0x61c09a8750895f 0xa741ed86d10b8a 0x2c402586310c22 0x4d627984f5006a))) (q (q (w 0xac33985bb056d 0xf940c38481088a 0x1b6425e83db053a 0xe62222c4f30162) (w 0x1b94351810306c2 0x111430b80b10756 0x11161f284f309ea 0x18dc1d984370bc5)) (q (w 0x12c09a84450c1a 0x143209ac4f3006a 0x12c31c839906c2 0xd408186e4888b) (w 0xaf4222866b0ca6 0x2c427a84f3026a 0x79c33c4135806a 0xaf624c81ef0732)))) (q (q (q (w 0x1bc427a850d0c61 0x14a4290804106c2 0x3ac129804b032a 0x12062e882a9043e) (w 0xaf224cc4f50da1 0xf94077811b086e 0x3ac05884810932 0x120605980b7043e)) (q (w 0x13d432983e50889 0x3ac05884150902 0x11162798035026a 0x3ac3df84210235) (w 0x13d40cb85fc8237 0x4d62778135088a 0x10861f483690731 0x2fa222c135088d))) (q (q (w 0x169a05fc5010a22 0xdac38c4447886a 0x4d422385a48903 0x126621d85a6888f) (w 0x131609a83b30b22 0x8d413f84550ce5 0x2fc35180250936 0x12c1d585990162)) (q (w 0xf94077848107e6 0x111c2628595043e 0x4d42c98035088a 0x27c1b58398806b) (w 0x13bc01a409f817e 0x2f607a80bc806b 0x5a04bc081012d 0x194209ac30f0666))))) (q (q (q (q (w 0x14cc3b0430f886a 0x111e1ff813e888b 0x69a24dc4ad0f1d 0x128413044c58302) (w 0x1af409f44cf892a 0xcc60438331026e 0x90a276c6c70845 0xb7c39544f181ae)) (q (w 0x12541c7417982f2 0x143615385128a03 0x2fa104c2090385 0x3e43a840bf8902) (w 0xb9423f86708a23 0x145e0c887c885cb 0x11aa031c0630221 0x19e4273c4e703ce))) (q (q (w 0x13cc36c453388fe 0x3b607687c48a6b 0x99a2aec02502c1 0xd42cf426781ba) (w 0x10d42e9881e8adf 0x13cc3e945d58fa6 0x85435486ac8cf3 0x19cc22d807f00de)) (q (w 0x34414e80fb0266 0x129401a87f707b6 0x14d433c85d50812 0xdac13d40fb89e6) (w 0xab6156871e84f7 0xdae20e86a1083d 0x1012205c40b048d 0x130a1e6c3ed079a)))) (q (q (q (w 0x1540c94535894e 0x17ea02ac41f083a 0x1c8a0c9c5f90096 0x12c2b145d5890e) (w 0x20341cb467981f6 0xa3409343978df2 0xa0c0ae412789a2 0x27e05f809e82bb)) (q (w 0x2fe0b787450e25 0x4ca146c3e505c9 0x7d40bb42e58516 0x5de0da818d0b2e) (w 0x13460a684630dd5 0x1b32350c28d0c61 0x1b42f046a9805e 0x2f40c381a5050e))) (q (q (w 0x12c07d8630817b 0x5540ac8422850f 0x17ec07d81928bc3 0x115622a849a8327) (w 0x5640aa801504b9 0x2d41b3837884bb 0x4400c8570816b 0xa342e9449b802a)) (q (w 0x175c27d85c509f2 0x16b224dc49b085e 0x54c0df46bb8d76 0x103c23081bf82b2) (w 0x6de0ac8153036e 0xe2235ec4350c55 0x126c2bc46c787ae 0x6400a80110937)))))) (q (q (q (q (q (w 0x1b3425c825c8d9b 0x121c3f685e08d9b 0x11dc21481b70b92 0x18ac0dd815902aa) (w 0x5400c80110d9a 0x44366862b0cf2 0x542b880150032 0x136a0acc0110032)) (q (w 0xf5c1c341b7889e 0x10740f984748377 0x21c14543878846 0x6ee25481ba889f) (w 0xb2423b84a70bd9 0xbec3b2804b0586 0x17260ac830105ea 0xb1c161839f0375))) (q (q (w 0x6ee2e4856302b2 0xa342bc84b9070d 0x1d9416282c908ee 0xbd417d81bb0b5e) (w 0x6ee35e81590602 0xe6a2d7c3a10d8d 0x10e4335439b88fe 0xc4618885ec88ff)) (q (w 0xff2005c0b30015 0x2521fec34b078e 0x1b4a04ac09d066a 0xf4084433584fe) (w 0x254009403d80b2 0x4a084c3d907a2 0x114a2e4c3d907a2 0x84427f45598ab2)))) (q (q (q (w 0x1af625387ae8cf3 0xe2a363c2170341 0x3442d746cd87a2 0x1b4614b87b08b5f) (w 0x45c1c5802f0c3d 0xe2e1eb85af0f0a 0x11d405380490d5d 0x16be19e84b9070e)) (q (w 0x103c20883130d51 0xf2c3fa461f82d6 0x1bac2fd43cb869e 0x182a354c6070fea) (w 0x181c20a86a909f2 0x182c39c85fe8c17 0xf2c2fc460b8c0e 0x1aa627c86068797))) (q (q (w 0x164c14681970bfd 0x181c30583a30bf6 0x17e2357c6a90c0a 0x114426386af0dce) (w 0x1fd415486a90c0a 0x1b8a228c2a70c0e 0x181c3fa83c107c6 0x119c1f386f88d5f)) (q (w 0x114236fc6070fea 0x1aa430286df0d5e 0x1fd42fb85fa88a3 0x114630384510d5f) (w 0x522357c6af0c0d 0x98412f868101fe 0xe1a053c4bb014e 0x74204854905e6))))) (q (q (q (q (w 0x12ec26b80ff01fa 0x17d435782a5014e 0xf2c14685ff08a2 0x17ec1f286a90c0a) (w 0x1852053c6070fea 0x98c0ef822b0532 0x164c3bf857f014e 0xa341e585ff0746)) (q (w 0x182c2d885fb07ca 0x17d425d86a90c0a 0x1abc152860708a2 0x29c40285fc814f) (w 0x2b605680aa814f 0x13320a4c22f015d 0x4f20efc30308ae 0x13aa1e5c2c1089e))) (q (q (w 0xd1c1fb444f89ce 0x131414543e787ce 0x1f42228c067042e 0x12fc053445781aa) (w 0x14b42a2835c814f 0x13161e8881a86bb 0x26202fc14300bd 0xa2c38244e78102)) (q (w 0x11d2102c2050c06 0xc5416c454583ea 0x2dc00540338066 0x9bc0e881ea8017) (w 0x180c15782fe83a3 0x246048813683d7 0x9be112826f0485 0x29413780a90e95)))) (q (q (q (w 0x28c3a540a5896a 0x128c13882770eaa 0x89420484bd014a 0x31c12340a5896a) (w 0x70c0b6840f03ba 0x12d41128409031a 0x992054c0a50032 0x12f405482250146)) (q (w 0x103c0ee82468147 0xae2054c4b502da 0x28c05481c301fa 0x8942048019014a) (w 0x5bc01b81408147 0xdcc3a640a5896a 0x116417e82470386 0x5bc20786e9006e))) (q (q (w 0x174a0a0c4b5001a 0x176c0a9815908aa 0x118414781c284df 0xdc16a80a9048e) (w 0x5bc0a08411081e 0x240aa8191058a 0x102425e841f083a 0x2a605184b5044a)) (q (w 0x12f40c886870b99 0x91e11281418812 0xbec161853b070d 0x102425e8247058a) (w 0x29405480a3096a 0x1f2a052c2250812 0x9bc16d87530e4a 0x5542e085bd0bc2))))))) (q (q (q (q (q (q (w 0x12f40548463014a 0x12d43c440a5844a 0x104438982c28153 0x1a5c112814e848f) (w 0x12f4052825d0812 0xb140b78246829f 0x102420f841d0322 0x29412e80a3096a)) (q (w 0x6ec2b4426f897a 0x12d4123816f04e3 0x14c15c86a4848f 0x102412381910b9a) (w 0x29412e80a3044a 0x28e0a7826f097a 0x11d2052c1590ba5 0x1c220a7c44b05fa))) (q (q (w 0x56625a82b7053e 0x31e06380d904e1 0x91e25a816d0825 0x17c212ec3030819) (w 0x972137c6d908fe 0x12c323425d8966 0x8ac13c42778c72 0xa3e13587ee84f3)) (q (w 0xae617982f707e1 0x6ea031c0f700c5 0x12d40b782430452 0x1f8412941bb847e) (w 0x79c37c42ff84a2 0x4f21b9c675062b 0x12dc2784413823e 0x2fe06f80be88ab)))) (q (q (q (w 0x49a06fc4bb0db9 0xac40ac4127855e 0xa3e21e828e82b3 0x6f2157c43f0889) (w 0x1d641ae41bd836a 0xd76217865c8563 0x134c14581250559 0xab620b86f8824b)) (q (w 0x9c220bc4350cd9 0x31c34844458026 0x87c3ce84b502d2 0x134e25f826f043a) (w 0x14b41e181190769 0xa9c2ab85530a32 0x134c1bd824f090a 0xd8c0b9818305ce))) (q (q (w 0x170c2638415014a 0x102425f826f0b56 0x46602584170fa6 0x93e1bd86830909) (w 0x12d436d81690ffd 0x87c269879d036a 0x4641cb83e9049e 0x9bc05285ab0b86)) (q (w 0x12fc3e984150812 0x105c17c84c70632 0x200208cc3630096 0x102425a86db02d2) (w 0x170c07f82be85cf 0x1e74127821d043e 0x6241cb83e905ce 0xc6417c8119001a))))) (q (q (q (q (w 0x1f4c20b8415098e 0x12fc025837504de 0x10ec2f9411986c6 0x46627e8118849f) (w 0x10ec2ef80a30bb9 0xbc41f4844e84df 0x1b4a15fc4410aea 0xc6614187830396)) (q (w 0x4c21bdc2b704c1 0x3243d5439780ee 0x12c07d8632882f 0xa8e19182a28883) (w 0xc7e190831f0df1 0x127c11586610385 0xc8e14886728643 0x134e2f980fb0bc5))) (q (q (w 0x1a3a278c24f0cdd 0x1ba41c3451987e6 0x155e07080de8a77 0xeea2b4c2250c39) (w 0x14540d043bb8242 0x7ba2bac1690f36 0x10ac33644198832 0x173c40a88168b57)) (q (w 0x61c24f822b0d02 0x16f43bd858c8b7b 0x13e425d85ab0cba 0x146408c866e8b1b) (w 0xf9433380b88a33 0x1b5a05cc5190caa 0x1954174c6a705d2 0x1ab205cc0b90a32)))) (q (q (q (w 0x3043fe856508a2 0x19dc07085d90fb6 0xf9427f84f1042e 0x146432a83750bb6) (w 0x37a05cc0b90b52 0x13e405c44519022 0x14c35f44f18cda 0xce404781f50dd2)) (q (w 0x3440443398d4a 0x10241c3877305e6 0x10242dec3390b57 0x92c1ba84a70f2a) (w 0x146432a80b90972 0x1dca2e6c65d08ee 0xa342e645cf8dd2 0x13c627885190caa))) (q (q (w 0x173607583e50f59 0x89414a841b08a1 0x195220dc0b90fea 0x1852228c5190fc6) (w 0x155c10e822b0f1a 0x2e42ed82b308a2 0xf9405d83530b16 0x186c20d85190caa)) (q (w 0x159220dc66d09e2 0xa2c0c5833100d2 0x1464159825f0c2a 0x186c1158603045a) (w 0x2e406f85db09e2 0x442034c4f10c36 0x3e00780c100e2 0xb414686bd0cb9)))))) (q (q (q (q (q (w 0x2e40668111005e 0x1592016c5190caa 0xa94258400f801e 0xa3432e819104be) (w 0x1954278861b0172 0xb4007402f8a32 0x3e43368069005e 0x106c2d484f10c36)) (q (w 0x4e2007c0b909f2 0xe1c05686430682 0x129c30f85af0672 0x197425c87950812) (w 0x19541ba858d0856 0x19b400780b90a32 0x2e411984f90b52 0x10ac39c865c805b))) (q (q (w 0x2e428c8375074e 0x13e4336802d0202 0x4041d3402d8172 0x102430f82e6805f) (w 0x19b4215865d00d3 0xb43fa869d06ea 0x16a2038c0b9001e 0x3c3fa88070356)) (q (w 0x146432a80b9005a 0x4340878492815b 0x186c25d84c3074e 0x1a743fa8375015a) (w 0x2b628c80b9005a 0x3c13281851005 0xb43fa82250976 0x364408410d8172)))) (q (q (q (w 0x2e401687f5021a 0x124c2b4881081b3 0x1a743fa84bb01b2 0x36600780b9005a) (w 0x186c40380cf0b51 0x2e401687f501b2 0x1fea06cc5190caa 0x2b406c822302d2)) (q (w 0xb43fa869d00e2 0x4fa007c0b9001e 0x3c324402d8572 0xd9c2d940718c76) (w 0x2b61be837906ca 0xe2205cc3e506e5 0x84c10440d985a6 0xbcc17e83dc821b))) (q (q (w 0x113c23c8782821f 0xf9426386eb0562 0x14b42b983c70782 0x92c30083fb0eb6) (w 0xf041f284c7082a 0x40401a8609078e 0x137a09cc3e507f2 0x6ae26386e1051e)) (q (w 0x4140be81990bb9 0xe7401d86990a4e 0x740e281c90a86 0x73c14282ab0546) (w 0x180413f826b0562 0x7631186750496 0x72c0e3817d0331 0x15042a1852b0a4e))))) (q (q (q (q (w 0x12cc3c7403b8556 0x17740cc815b02fb 0x7162ac85368333 0x7f40cc817304d1) (w 0x41401d81ad038a 0xa8c233839d01d2 0x743c1844d0dd6 0xf041e383c50bf2)) (q (w 0x2e433a81ab077a 0x10541f281430afe 0x1824300824b0272 0x762ee8101006a) (w 0xd41f980a70f79 0x15341d9801c8077 0x6ac1e083c70076 0xf9437580b90cea))) (q (q (w 0xd430484150c02 0x13f4302401d8202 0x1dc0f4403b8bfa 0x29c21a860680ef) (w 0x762fd801d0076 0x9ba01dc4ad0e21 0x29c30381950496 0x2f40b58620820b)) (q (w 0x17742d8801d0b26 0xc843ce401d820a 0x741bb85cb02ee 0x181c2d881050bba) (w 0xc1c26d401d814e 0x1d5a05ec3c707ee 0x760538607003a 0x29c303843b0bb9)))) (q (q (q (w 0x29c3ce8606820b 0x11f41e086b08273 0xaa437584630a9a 0xd1c18e8477098e) (w 0x85c30083450696 0x64c304842f0272 0x17f400e85f50bf6 0x29c3038757020a)) (q (w 0x17d418e87568333 0x17ec0538607003a 0x6f414541ad8bfa 0x153418d82170c4e) (w 0x19a405e86eb0782 0x19840cc81ad0552 0x1d5c21784b30812 0x1a7c2fc813908ee))) (q (q (w 0x64c1f28609098e 0x17d430085b10bf6 0x29c30385fd003a 0x202a00ec4fd020a) (w 0x7409c40a781ce 0x72073c29f003b 0xc241854105852e 0x11c12685648273)) (q (w 0x145405f85750352 0x3ec2ed81690f36 0x14e414f87868327 0x1eec11f4199856a) (w 0x27a0d6c4b70e86 0x81439d409f81de 0xf4439b40ef8516 0x4a43c0828a837b)))))))) (q (q (q (q (q (q (q (w 0x71e15a828a838b 0x180c10785390825 0x7a6051801c8393 0x18da0fec3ed0775) (w 0x1322104c0fb0096 0xcfc09b420f8502 0x46431a42138276 0x11412f42238eca)) (q (w 0x464319424d808e 0xa8c157426f8c7e 0xa3e3b3801c850b 0x20e0c5808303f1) (w 0xa0c3c181cb0475 0x844145873c8397 0x64c127423b840e 0x18fa0c9c64900e2))) (q (q (w 0xa1c31e424f8882 0xa5e27c8474850f 0x1af420782d108c1 0xa7e0b88409094e) (w 0x1de423a83410da9 0x77409542b5836a 0x1842095c1d9081e 0x5bc01c41d989f6)) (q (w 0x17b423082d9081e 0x6d40c786e905e6 0x102402a841f083a 0x7dc029813e83bb) (w 0xae635285450dd2 0x764169c40909a1 0xb6630784ef0c36 0xb9e0c884af0f25)))) (q (q (q (w 0x1cba106c80f0419 0x102425384b9029e 0x28c14f81b9036a 0xe62308038860f) (w 0xbea106c4090419 0xbcc3c98549060e 0x29420482970d4a 0xb9c374430789de)) (q (w 0x11c40fa833705cf 0x37a183c307031a 0x6e40a784a30efa 0xa5c17982fd0072) (w 0xc1c05184b90e92 0x13bc204814d041a 0x3429d40df894e 0x17b40ed817105e6))) (q (q (w 0x129c25c85090d7a 0x95c09f414f8812 0xcf41a0842304b2 0xe40da82970d4a) (w 0x28c25384b905aa 0x8342778409029a 0xbcc0bb847484af 0x53c12b88090b72)) (q (w 0x2941f980a3074e 0x53410683070e72 0x37c25384ef0812 0xb9206fc2d909f2) (w 0xbf4238870f07ba 0xe1a0a6c03305e6 0x12e40a6854505ce 0x13bc27c80a50812))))) (q (q (q (q (w 0x43c099414d89f6 0xa2c0c887a70dd2 0x534004841f083a 0x16743da814f0066) (w 0x29405184090972 0x2627d84ef09f2 0x13ec004810103ad 0x6e4225872e8013)) (q (w 0x1ba401c827105fa 0x107416882d70322 0x24183814f083e 0x28c20484a70972) (w 0x37c16c84ef09f2 0x193a004c2d9041a 0x1c6c00740338566 0x2ec17540398096))) (q (q (w 0xbcc19c83868147 0x1dc206fc61f1012 0x6b2087c01d01ba 0x103c35e82d10f62) (w 0x3620a6c4ab0812 0x53206cc0130b92 0x1304034414d82d2 0x53e0b481ac80d3)) (q (w 0x103c23d84e30f61 0x1b6c0b4814f05a2 0xe7c2ce84090f2a 0x53e2cc84a90d8a) (w 0xe7c2ce82d30b35 0x16a42cc84a90d8a 0x1cd42cd814f006a 0x102406f8794829f)))) (q (q (q (w 0x13e406fc4b9094e 0x53c27784fb0c62 0xfcc06f414f8972 0x53c23b837509de) (w 0x1a7c27c864481bf 0x13bc038800901be 0x194206fc14f06ea 0x9220bbc4fb09f2)) (q (w 0x202417983870672 0x13ec25384090c3e 0x13bc25c817708ee 0x37e06f814f06ea) (w 0x102427c85bd03b9 0x2412584b9094e 0x53e1ba84d701be 0x154c29e83c30159))) (q (q (w 0x53a056c7990aaa 0x1cd4318414f89f6 0x12e40a784fb0b3a 0x13bc31d414f8d1e) (w 0x1c20c8c7390746 0x6460c8837509de 0x10243ca84f90b79 0xfcc12584b9094e)) (q (w 0x37c0a783a309ae 0x37e39c81910012 0x13bc2d482d3029d 0x37e06f859b01be) (w 0x102a0a7c36f0d99 0x11120c8c4a10702 0x1520dcc01b002e 0x13b202ac41f0d72)))))) (q (q (q (q (q (w 0x92c13380550672 0x12e414a80eb014a 0x87400480df09f2 0x37414a8243093e) (w 0x107a02ac01d0956 0x1ce20ebc4230672 0x53600e84f9029a 0x15439c802f01bd)) (q (w 0x1912017c4fb0c7a 0x179427c80558872 0x13e4034873883bb 0x13bc0a6801d09de) (w 0x37c017819703ba 0x12942e7402f8012 0x1fca034c409001a 0x11d43e1838703e6))) (q (q (w 0x103c23d861e829b 0x17920eec4a702d6 0x5ea030c0df00c2 0x17b414585710706) (w 0x75c17984710312 0x13e40ee814d074e 0x37c08084b90d8a 0x102425385c109de)) (q (w 0x53627d863d0f2a 0x118c19e8703027d 0x3842778649098e 0x5340ba804d00c2) (w 0x102427d863d0f2a 0xa5c25c80090496 0x1e540a68175031e 0x92c20484fb0c7a)))) (q (q (q (w 0x75a030c4b90012 0x102425c806109f2 0x72415a406189f6 0xce42d587a3053e) (w 0x5d4006808109f2 0x12e40a18581029a 0x8cc06f80090496 0x129c2e084ef005e)) (q (w 0x13ec31e87950812 0x13ec2f3400d80c2 0x340cb800880c3 0x4ac18b400d81be) (w 0xdc414580ab0192 0x75c0c4818304e2 0x1b1427d861f074e 0x8cc080824b0972))) (q (q (w 0x2406f84ef005e 0x18420484a7014a 0x2623b8439001a 0xbe14187cf09b9) (w 0x26006800902ed 0x72006c3d7082d 0xa342f24061852a 0x13ec2f380090bd2)) (q (w 0x41a052c4f90bde 0x179202dc05b016e 0xa6403f40ab8232 0x1fe17b81bd098a) (w 0xe2206ec0dd0039 0x7206fc3d905a2 0x135400e40cf819e 0x536114801c820f))))) (q (q (q (q (w 0x5d603c85ad05c9 0x47c09881d1026d 0x25c04c8045021a 0x36c06485610102) (w 0x1e42d6877702ea 0x20625981de808b 0x25e05284350be1 0x7204cc4f5050d)) (q (w 0x19f400e410d82c6 0x58e120801c8263 0x720bac2450039 0xa2400e41778486) (w 0x35e06b801c831f 0x720e4c23f0039 0x30c00e41d1896a 0x32e065801c8187))) (q (q (w 0x72069c0d30039 0x89400e41d7896e 0x77e113801c83bb 0x720b4c1690039) (w 0x5bc00e416d82da 0x5c6119817082df 0x720f9c7430039 0xcb400e420d8f4a)) (q (w 0x89e232801c844b 0x72114c68b0039 0x7ec00e423f84fa 0x90622a801c83f7) (w 0x72121c2330add 0x8cc01a40bf817e 0x8ce368801c806b 0x720acc1590039)))) (q (q (q (w 0x31c00e40a98152 0x6ee0dd801c818f 0x72122c2470039 0x66400e41938326) (w 0x6b60d6801c8333 0x720c8c1910039 0x24319401d8526 0x13f432242478c72)) (q (w 0x10d43224249886a 0x57e153815e84af 0x18ca12cc3a10715 0x65e317842f032e) (w 0x9563df82550739 0x65e0cb84fd0c61 0x11dc133c4350c6d 0x9f40cb863684fb))) (q (q (w 0x9f61d68752832f 0x40c28383050a9d 0x12c0074103816e 0x121c24b8174801f) (w 0x8a439a86468513 0x81c313429381ae 0xa4c2e084370c8a 0x5dc0b681df0386)) (q (w 0x35c25985c10392 0x35e03082270bca 0x1912103c21d02e9 0x2431f84f90856) (w 0x13bc32442278c8e 0x7940f386c88527 0x79e1d2878483cb 0x5340e4816f0ae2))))))) (q (q (q (q (q (q (w 0x12fc067813100c2 0x89c06b824903a2 0xa560a1858081af 0x189437884190235) (w 0x2dc08dc3e501d6 0x7be1f281ee852f 0x134a04bc0970bdd 0x10241b5429f801e)) (q (w 0x13f436c42b5897a 0xe6407582aa85a7 0x153415f83690a8e 0x6ac14084de857f) (w 0x10d42a683c1057e 0x2e437585eb05be 0xf9426380bd0cea 0xb4c2f3829f0546))) (q (q (w 0xac408182368357 0x11a415a85e88207 0x3a414781030636 0xe742ef848306d2) (w 0x2f40d586f10d82 0x131c1f2846304f6 0x179c14f85eb0dd6 0x19e4160410385a6)) (q (w 0xa94098806103be 0x12fc2d683e50cea 0xb4c2f380fb053e 0x4c60eb81030b22) (w 0x1161ec835b0089 0x15320d5c4bf0f79 0xb5c03f427b885e 0xd84259838f0606)))) (q (q (q (w 0x6ac13d831b0b8e 0xd4433483bd0782 0x34407d85eb0126 0x2e437581030b22) (w 0x179c39484c7017a 0x712049c29f05a6 0xe740de84c501c2 0x16b418d82dd0d56)) (q (w 0x40e081859101a2 0x1f6426f826d055d 0xda41e083b50ce2 0x17bc022810304f6) (w 0x2e437581310bd6 0x19d415284c7017a 0x6ac14f82d30bce 0xb4c2f3872901f6))) (q (q (w 0x18b2022c0930afa 0x152c282876d062a 0x114c1f385670ad6 0x794274409389b2) (w 0x11602285e48207 0x17c2049c1cd0125 0x1160228131814a 0x2942f884150361)) (q (w 0x2f41358092814b 0x19d43ef83c50dc2 0x13cc04b4093898e 0x178c2f58092817b) (w 0x2ac2f341ab808a 0x2f42f984770356 0x17c402285e3012e 0x25e05285e90012))))) (q (q (q (q (w 0x25c08c83e50bcd 0x4c402285e30bca 0x5b433c8626808b 0x19fc323409783be) (w 0x2ae19982a0814b 0x3a05ec2a90205 0xbdc1af41038d3e 0xc64286413185fa)) (q (w 0x1dbc30641ab8552 0x183408c860e8363 0x84c04841cd8c22 0x5a60b480448123) (w 0x7220d4c1a90089 0x5da069c0d302de 0x30c0a681e583a2 0x122c24f81768187))) (q (q (w 0x9b60fd827684d7 0x7242eb80970481 0x1fe43ed826d07e6 0x3ec0f340978ca6) (w 0x77c10884ff04e2 0x7440b681770c4e 0x30c0e4815301ae 0x34c04b40c381a6)) (q (w 0x8a439a40978186 0x22c22387848187 0x66413881c301ee 0x5340a980d302da) (w 0x22e0e481e503be 0x10c0cc802d1011 0x34c13880f70222 0x22c04b84ef0186)))) (q (q (q (w 0x9ac0f2848f029a 0x25a016c1c902a6 0xb427e802d09f2 0x19c022402d80c2) (w 0xb6067802c8087 0x19e10f82310089 0xd8c00487e7035d 0x10ac325408b89f2)) (q (w 0x13ec27c86510012 0x22e25f82270116 0x12fc045800f044d 0x13e4146866c8117) (w 0x12fc11380090cba 0x13e431b40978d1a 0x13ec35040c38116 0x12fc0458247044e))) (q (q (w 0x1b0c22b408b8186 0x3cc113857907ca 0x45c3db834f097e 0x2421580d10f0a) (w 0x192a061c08b0746 0x10ac06180cf89f6 0x13e432c40c38012 0x19a069c0c30012)) (q (w 0x3dc30b827100a2 0x34407080f901e6 0x22c1d1802d0f6e 0x14627c80d30186) (w 0x112033c0d104b1 0xca4157408b834a 0x10ac21a865a8187 0x5b627e827081a7)))))) (q (q (q (q (q (w 0x55421d86c70089 0x55616182710eba 0x5542eb80090935 0x13cc13841558586) (w 0x8bc09341778aca 0x4960e08124824f 0x3620ccc731001d 0xbcc04040d981b6)) (q (w 0x760e8801c8103 0x3a06dc1d70321 0x10fc2a6400f83e2 0x69621e854a8323) (w 0x712084c0750211 0x82c02241af838e 0x43608680448383 0x1120e2c1ff0089))) (q (q (w 0x85c02241c7842a 0x66e0cd804483cb 0x1120f3c2030089 0x1bc02241f18402) (w 0x1b6036804480df 0x112035c06b0089 0x5fc022406580ca 0x6060c0804482ff)) (q (w 0x1120c1c1830089 0x61c02241898312 0x5960b28044830f 0x1120b5c16b0089) (w 0x614022419d833a 0x6860d08044830b 0x1120cfc19f0089 0x6540b84045834e)))) (q (q (q (w 0x69e0ca821a82e3 0x1b82039c19500e5 0x5a42084195877a 0x9fc31341ff83a2) (w 0x10340ed81708403 0x61c21141718822 0x80e259841083b7 0x1b22105c2b71025)) (q (w 0x56c0b483350c52 0x82a10ac19b02e6 0x59410a857702fe 0x18aa0cdc1530336) (w 0x856138820b89f2 0xef410084e102ed 0xb1c0f280d1071e 0x10340a98165089a))) (q (q (w 0x55413884b30406 0x12cc0b842018592 0xb410082c902aa 0x76e25e81da8403) (w 0x15e41f2800f0aee 0x5dc1e28571085e 0xb1410085630592 0x3e138843b0d76)) (q (w 0xbec00782230b1d 0x10ec35d82f50602 0x18aa007c2710402 0xba007c00f00a2) (w 0x2c29580e90d0a 0x2dc08d82ab0a82 0xf9433a80b9098e 0x1a6c0e5871c8017))))) (q (q (q (q (w 0x2e41e4843b0016 0x5b42c783e50cea 0x5dc007857b0ae2 0x554101400b8abe) (w 0x82c005815b0592 0xe42c7400b84e2 0x15c4007857b0232 0x2e10a800b0ac6)) (q (w 0x744206844d0dc1 0xf1400582c902aa 0x15c410a81190b1e 0xa3c2b140b982ee) (w 0xe3a074c00b0172 0x10440a982c7032a 0x15e405884cd089a 0x3a42bb817904b6))) (q (q (w 0x2e42b181d703fe 0x3c2bd800b0ae2 0x3e0bb81550592 0x10416f805b0a51) (w 0x2e6043813c8083 0x3a600480510b3d 0x87425e818706f5 0x46e34d82390b86)) (q (w 0x1b4c16381410b85 0xe3c13f84a106e2 0x5ac08d80b10266 0x7fc0a5845f02b6) (w 0x3ec204840d0822 0x10ec27e86450cb2 0xf54168842f086a 0x1c5208dc4b3037e)))) (q (q (q (w 0x145c1c3861905b6 0xdac10a828b03ea 0x12841b083710266 0xbcc058838f092a) (w 0x169c1ea8647037e 0x103422d814b0742 0x12cc204841102d6 0x204335843905a2)) (q (w 0x4f61cf811b05ee 0xadc37480530b2d 0x4f434d405383b6 0x6fc17980530c32) (w 0x10440b4815b08be 0xbdc040866b0872 0xb442598409081a 0x19aa040c11b073e))) (q (q (w 0x46c04080d309fa 0x8142734081873e 0x4f60f887748237 0x43a0a0c119032d) (w 0x1b4193410f82d2 0x156c126800e8297 0x55601a844082a7 0x994152849f0719)) (q (w 0x61c0d180e104be 0x157411b415b897a 0x14ac14082210792 0x3cc007416d8a3e) (w 0x48c0a440f781ee 0x10240b587128247 0x99413c80448293 0xf4c10a416b84be)))))))))) (q (q (q (w 0x4ec09f811d023e 0x14421786528277 0x6560c3851082ef 0x194c21d81770c96) (w 0x112418641a380a2 0x131c22182a70502 0x10ec32941bf843e 0x23c09b41d780a2)) (q (w 0x4ac24b85390386 0xdc408e8123015e 0x34408880430b1e 0x17140eb81490692) (w 0x12cc0bb864b0812 0x6fc365408f8c62 0xc6405e85210f32 0x23c1b182f9005a))) (q (q (w 0x18440bb84c70c9a 0x194c14386550346 0x61c022408f80a2 0xa4013869a8247) (w 0xa614084ca804f 0x148a045c16b0115 0x4340d4416b859e 0x6840c080470386)) (w 0x21b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,17614035657403322143307737144580259844),(3,10847144930335655264275),(4,2040039),(5,80273342496821),(6,1099002018633785491),(7,9798992004),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,11946795060),(19,37936842579973),(20,68723436593172),(21,8523251546599468048471),(22,1253428),(23,563017027187785773),(24,990895283188695173),(25,12282282119),(26,1139537709519003701),(27,1099002568120762517),(28,436896998315434009),(29,1139548159443697837),(30,21442624430087),(31,3136266277794537988117),(32,1764745439023238241396491630592018),(33,84121834545192),(34,96768164429864),(36,13826056329),(37,16979255381),(39,13826056335),(40,2039961),(41,69823804938908291652927528),(42,16106831913),(45,29138736037893),(46,436871705521209361),(47,53327991848977),(48,1548340),(49,84122572824711),(50,79723788034088),(51,1099002018432041113),(52,9076838532890836254853),(53,79723788017704),(54,84121834528808),(55,84122371432488),(56,16913170556),(57,684622468900487209),(59,1085481871016599694),(62,74961518311344329976873080),(63,986405426315788420),(64,123709622493389),(65,71938096854073946101915783),(69,9076622334266440745000),(71,123155570753623),(72,855775748757307536),(73,4612190479866280001621),(74,932341889620869256),(75,16913473660),(76,16979533920),(79,232759024621528839717696741380),(80,30830818381368988665061396),(81,391859900382388246),(82,1116958685198532630),(83,30238247649287),(84,132506319167540),(85,1108012517094465743),(86,20771662150585075091130328788819681286),(90,50583239565331),(92,999903582626201745),(94,67073900716079),(95,14295277620),(97,33854018585813373099032620),(99,131951395651636),(101,117107988783156),(103,136904633532512),(105,16644882545),(107,10268360756),(108,981903480318443653),(109,8744716073670656098356),(110,14295408692),(111,118761551667348),(113,1787959290313760772),(114,1842020078028251140),(115,103915527094324),(116,16710942744),(118,1787976884513071108),(119,8117418661831949516936),(120,138554639351904),(123,10268893316),(125,139102516093015),(129,53332153114679),(130,16980090932),(131,1121500773102043188),(132,8154420244067006873733),(134,56221544604673610776739880),(135,14294614056),(140,123703179010133),(141,8117504230224869556359),(145,1040432131048800296),(146,120409074098350),(147,16980074643),(149,1099002565503434900),(152,131956093886608),(154,1076480171736342663),(156,68727664648261),(157,67102393526068135242793080),(158,936844939492425768),(160,8301989662816593174553),(164,127007888285736),(165,1013427024415465512),(166,12013690932),(167,1098998720098902164),(168,7584014415),(169,7969849224387309486212),(170,9334737114967692730421),(171,127005875339414),(172,105015642701876),(173,1040432125545472040),(174,562979093835259945),(175,262462330939540110118888816646),(176,1315075283132653572),(177,1098981675118133300),(178,11611185192),(179,130857387475110),(180,11073388584),(181,25692219515673418200662022),(182,118781573940566444449562664),(183,11074052148),(184,9003029029247045247017),(186,1098976176620339252),(188,463918594066292761),(189,120960574783635),(190,129757875970212),(191,100617059360808),(192,96218475716648),(193,127005338427432),(194,100616522227752),(195,127005875298344),(196,127004801294376),(199,12685107252),(200,33854018585810625662386222),(201,138546787590196),(202,127005875183656),(203,954829647093620761),(204,53332153114656),(205,6161955694830848868392),(206,91820295004200),(207,792724804889280552),(208,96768164659240),(210,4132561614353581309996),(211,8855234388183684874281),(212,96768030212136),(213,14905532219789083598901),(214,977398229745565748),(215,851269400082391181),(216,9298113876332685008950),(217,1806001728584532012),(219,563017031214661709),(220,131956026753228),(221,846758102799622196),(222,120410818969748),(224,11879686184),(225,102266259734690),(226,11879702568),(227,11879456808),(228,103365100077108),(229,68723033874452),(230,954863184681631798),(231,990909028627521669),(232,2007092),(236,136901412257846),(237,1040455772025577512),(238,12282388532),(239,12550823988),(242,16174686248),(243,132503030849576),(244,15503646772),(245,797226204553945230),(246,9076879075184429351078),(247,60479649800214),(249,124807187562548),(253,16980287540),(254,137454054760658),(259,1098968478964416563),(260,1139542655241158743),(262,1121499673254854708),(263,68725651234869),(264,132503634845858),(265,113812205420694),(266,80273342496888),(274,11946467380),(275,983126),(281,1080994216388567092),(285,1085488468354941076),(286,53332622442513),(287,135803914453044),(289,9334737104521325355032),(290,1139534963693428788),(292,15100485718),(295,139103656943718),(298,1040383196808011798),(299,16107118678),(302,1062973771504853198),(303,104465886920854),(307,131955623403604),(308,1040432130377392215),(311,1035951623581409382),(312,131951194325124),(313,22541666271252),(314,391843405828882440),(315,139104865648760),(318,309518259192499581506027970604),(322,309518863839930868903740555308),(324,135800693096500),(325,12685000866),(326,62129319977047),(327,14295687220),(328,139100905914530),(329,16711123030),(330,648571678426931225),(331,29319661106850702196678677),(337,8389255239),(342,563006584579088466),(343,33854018585804027250196524),(348,1080995317108293831),(350,4132530091355816509444),(372,53332153114644),(376,1837526928123871308),(383,88859811125191751070040070),(385,119861063303365),(391,131956428709984),(392,9298258023415256064196),(396,68723168157741),(398,1040384846075510839),(399,8389271631),(401,9335178530960543432866),(405,9150598490336890331256),(425,508960090515251217),(430,138553901154425),(437,1108016365720846542),(438,14351972260597132320786),(441,8389378095),(447,84122572750871),(451,9076879075184429613254),(452,990910679573102740),(456,9261364524272049627284),(459,990895283725615249),(461,67625804152854),(470,32039854985043497454067756),(471,53332421533776),(472,14757823148216879308818),(476,74961518230260293016010872),(479,1108010315655078054),(485,8191210149424137453713),(486,1013430327178862800),(487,1085480221950484616),(496,563003285842878496),(499,6510313551),(503,1117016417612955768),(510,68725986926624),(515,26106183779),(528,6107619350),(530,32040039493016630860300332),(531,131951596871704),(545,6308716599),(551,13503566162689428013134),(555,8117540287059971874949),(564,67077122302031),(565,13503521126143398363182),(569,131957436235982),(575,136355548954665),(576,51682885427219),(582,414379000178581529),(588,136349642727448),(615,116011228913830),(626,131956831289385),(627,936845489248239751),(640,9113790571682171748500),(641,12617965744),(645,222652312633348),(647,9003029011654390005852),(649,1819512527466643500),(653,3318049),(660,30829305680793252013326340),(663,1783483730447679532),(664,14647120165776485146642),(665,13503521121195059208270),(666,16711876791),(668,12819202210),(671,9187559531922454118424),(680,84122639843412),(681,26643054691),(721,16108011561),(730,105015575674934),(731,1117012568181407864),(733,130306893258900),(735,47834259185671),(737,131953610137654),(742,3800466176180469702681),(744,391847256133115929),(746,134702926586022),(758,9298258023415256023236),(763,68725987008574),(778,855787295776981137),(785,14295687315),(788,12617908287),(789,1116972980930379896),(811,103365905195102),(818,138555110064225),(820,53332488675408),(826,8389378110),(827,51682885672982),(829,108313439240333),(831,56631157776406),(832,130857387319462),(836,84122774044758),(839,16711123040),(841,62128917282903),(842,51682885673030),(845,30240126828564),(849,1139529467276443796),(857,8389361724),(858,134155586904269),(859,16712122584),(863,1008915730689867918),(865,121502545199184),(871,139103388934308),(873,32989040255012),(875,53332153114694),(880,8389492828),(885,68726859505751),(886,423386198426705945),(887,30240126844950),(889,72542264296177071177646105),(890,8191178623127905386646),(891,1085498366040080493),(899,382836208453320729),(901,32989040254996),(902,118757524684933),(905,124259109470341),(910,3910993502292410744876),(912,9002984002601855647837),(915,120960776315013),(921,139105000063189),(927,131948912369735),(931,9150620954450769625110),(935,122058073038998),(937,8389509182),(941,67076719501344),(943,12818792542),(945,126456051998774),(949,936845489248256133),(968,84122707042437),(971,136355549806717),(980,136355548995681),(984,1135039063399170237),(985,262474118076930293647676858374),(987,118761551241366),(988,103915861745684),(993,131957436039345),(996,1040435979809603750),(1001,16108011641),(1004,563017029805056045),(1013,1116993323036344440),(1016,463918596079673369),(1020,1116976830361927800),(1027,436896998315450393),(1034,16040648841),(1036,1116976830361829430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613087,get4 s2613087 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613087 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x6c00b8013001d 0x59422c817c8027 0x6e0b2840e802f 0x2a0b2c4ad08ba) (w 0x8b4005c04300da 0x5de047863c8087 0x26c03c80850371 0xd540dc408589ce)) (q (w 0x4a042c08506b2 0x71c160417d8112 0x6e60bb859c8347 0x44c08b80f30015) (w 0xc4c3d881c8837f 0x7442078411006e 0x1120ebc40902d2 0x7220f8c1e70306))) (q (q (w 0x104401b83130466 0x10240b481d1081e 0x1bbc2a8837e83eb 0xda0ffc1730312) (w 0x31c0dd403783e6 0x1c340a941bb80c2 0x806016859482a7 0x196032806b04e1)) (q (w 0x640088015001d 0x5607186ee8023 0x661e7817d0135 0x26e05a816b06f9) (w 0x1e5a05ac11f0121 0x1622071c3f3097e 0x1d410a416b847a 0x2160328095010a)))) (q (q (q (w 0x21404e80790025 0x18da042c0650656 0x5aa04ac66d078a 0x1ac077409d8286) (w 0x1ae00881cf00ea 0x4740bd81af0259 0xe5a03ac0110192 0x1e408d40c98532)) (q (w 0x162203cc01106b6 0x1d4007409d813a 0xf641e8801280eb 0xa04141852e81df) (w 0xd9416681a48237 0x5ae1bc837d09b6 0x14e20bec0110385 0x4414841a58022))) (q (q (w 0x39e00880e6835f 0x8420e1c0110515 0x4430a41cf8022 0x81600886f48407) (w 0x562105c0110795 0x440f541598022 0x846008832283d7 0x19a10ac0110475)) (q (w 0x4409d40678022 0x14e00880528277 0x2a008c0110219 0x304005410d818a) (w 0x18aa10bc1150226 0x13fa031c0630f22 0xfcc146865b006a 0xe1a10dc6470cd6))))) (q (q (q (q (w 0x876055836b0572 0x6940e180b90cf5 0x2e6095812f025a 0x11c40be85bb0035) (w 0x16dc171808d0686 0x47408f812104e2 0xfbc1c284030172 0x52425980810bda)) (q (w 0x82a00dc4f50812 0x6c06940818252 0x86c32983bd0752 0xcbc0b3401b8cd6) (w 0x1ad4098835f026a 0x952046c4090622 0x3ac046840507be 0x1c9c259800d04e2))) (q (q (w 0x7f4248821c811b 0x2141f683cd06de 0x9c40c4808d038e 0x1c9c069800d0812) (w 0x194c27a83bd0966 0x18e2006c6470cd6 0x191c075800d0146 0x3610d85a70036)) (q (w 0x107c0da847100a5 0x102425e818703da 0x186433580d30037 0xa34329400d801a) (w 0x191c01a84f50cb6 0x3623f800c806b 0x19ba029c11f02f9 0x95201ac66b006a)))) (q (q (q (w 0x191c00d861901d6 0x131c00684de810b 0xeb42e8408d806a 0x1864042828307d6) (w 0x191c33184390036 0xd42d3865b0cd6 0x131c0db4085811a 0x21401a800d0cd6)) (q (w 0x2360758420810b 0xfa433a83730e39 0x198c10787d9011a 0xd4263800d0b4e) (w 0x34a006c647010a 0x36335800d082a 0x3201ac4890721 0x20c029408589e6))) (q (q (w 0x1dac3f5862b0426 0x14e1ab808900ee 0x196c03bc3e50149 0x13f400640838c8e) (w 0x23627e86528113 0x952041c00d0106 0x2dc15e40a387ca 0x191c0518618814b)) (q (w 0x61c1df81da8147 0xb6c13980b9897a 0x191c1f285a7073a 0x3423b83e5014a) (w 0xacc32384150b4e 0x194a041c0830146 0x20e04180898112 0x28e32380390b4d)))))) (q (q (q (q (q (w 0x18aa052c1c30581 0x3bc06c85b700f2 0x21c092817c80f3 0x1e409080c9026e) (w 0x864311805301de 0xf94375809d08c6 0x38400680850cde 0x20c07586190566)) (q (w 0xfcc1d586470b4e 0x28c04640538112 0x360298639001a 0x9a2029c2190581) (w 0x49c1384079830e 0x1b3c0c1818902fa 0x20e0a4840902ce 0x59c3fc819d0221))) (q (q (w 0x66a042c1490106 0x2140b380c50312 0x7ba041c1490106 0x19bc13b808308c6) (w 0x191c146865b001a 0xcec02740858cd6 0x694042804f8d7e 0x52420487f902ca)) (q (w 0x9dc146865b07e6 0x19ac323800d0cde 0x12040af86d2810b 0xf9410f82e104a2) (w 0xf941ce86630c8e 0x842042c0850c8e 0xa6c24e82c103aa 0x12f40ab818d04c6)))) (q (q (q (w 0xacc12f828d0cb6 0x191c042861901f2 0x19ac3378277001a 0x45c06a87f8810b) (w 0x13cc0424089822a 0x7040be40858cde 0x28e3d48084813b 0xc203bc0770c8d)) (q (w 0x196c0f881a90386 0x4443fc83bd00ee 0x137c00681e501a2 0xa6433d4031898e) (w 0xdc40bd838f025a 0x123c3618077823a 0x4742c480af06a2 0x2c037837101e6))) (q (q (w 0x191c1f280d10062 0x206410b4031801a 0xc431c83a50206 0x28c1f9800d0c8e) (w 0xf143594031810a 0xc940ae82ae818b 0xaa415381ef073a 0x191a064c21f0cea)) (q (w 0x19fc06440d387ca 0x634219865a8193 0x47c0e780d5814a 0x188c12f80630122) (w 0x32430c80f90566 0x34062863901a2 0x28c32380d308ee 0x972018c0850062))))) (q (q (q (q (w 0x11c409f8137076e 0x10240d784e303ee 0xd0419e813e80c7 0x20c03182c10f86) (w 0x10240b281a5009e 0x19ac146865b04ee 0xfcc070866f0c8e 0x2c0884063801a)) (q (w 0x19bc27980628107 0x123c03b40638062 0x1bc1b8811d015e 0x18e406881110016) (w 0x1acc00683bd078a 0x18e01880e100c6 0x64437540858872 0x11dc18d84eb0552))) (q (q (w 0x246263864707ca 0x12cc16b850100d1 0x5c403f830280d3 0x1fe20484b300d2) (w 0x1fa042c0850cd5 0x59c023806900ea 0x196c12580e10122 0x40c31c80d10866)) (q (w 0x294237800d0c8e 0xfcc219865b009e 0xef410a83c70782 0x13cc33780d10222) (w 0x191c07081030c72 0x131c1f2875f001a 0x137c32384f30cde 0x1a6279866f098e)))) (q (q (q (w 0x97a03ac4f30cdd 0x344159821501aa 0x1d41de83c50c72 0x18c04280690c32) (w 0x137c006803101c2 0xc60428075098e 0x16dc03d87f90275 0xeb418d83f100fa)) (q (w 0x19d40998663054a 0xf941de83c1078e 0x3406881bd0506 0xfcc081863904fe) (w 0xd4433440638c8e 0x1a40a283f880d3 0x19d415485130a36 0xa0c03183e50cc6))) (q (q (w 0x20a031c66f0502 0x34068817b0ff2 0xc413f83bd0292 0xa3432d81030c72) (w 0x19ac34986470cd6 0x79432b40698c8e 0x19bc1f2803104fe 0x1a6323806909e6)) (q (w 0x19ac146801b0cb5 0x79428140758c8e 0x9fc034861900ea 0x1a633584390062) (w 0x40403484f300c5 0x18e3238031001a 0xb0410c80b5039d 0x1a415980f904be))))))) (q (q (q (q (q (q (w 0x9fc00680630c32 0x10c04540318062 0x10e25e818704ca 0x34407c86230105) (w 0x1a607a800a80c7 0x131c0a8842b0159 0x1eda03ac3630b7e 0xc4329800d0742)) (q (w 0x1d603a863880f7 0x186427a866f00f6 0x198c32380310ca6 0x115c044407b8cd6) (w 0x194c00683a107ae 0x198c3fc80750062 0x19bc00686190c8e 0x19ac018865309ea))) (q (q (w 0xc432984fd00f6 0x1340e983b880eb 0x4fc0e18205014a 0xacc12f83ff0e9e) (w 0xc4329807501f2 0xc43298401001a 0xacc06081528063 0x3401880f90226)) (q (w 0xa342c1400d80ea 0xc62c085870b0a 0x197203ac0510b49 0x1a3a03dc00909de) (w 0x3403d8293051a 0x1f6277866c80f7 0x18fa03dc00d00f6 0x1fe00680090856)))) (q (q (q (w 0xccc19e80810279 0x94c0b981f908e6 0x71c0d180a5010e 0x17dc02f82a50b0a) (w 0xca040c21f01d6 0x216311800f030a 0x71c03580650211 0x1ac1a9803080d7)) (q (w 0x2043098623010a 0x34004864b07ca 0x212018c07b00fe 0xc2035c62300d6) (w 0x7c04240318856 0x11a4178839d01ca 0xf843768617098e 0x19641fc83c70cbe))) (q (q (w 0x1bca00fc3e50012 0x7c0a1858700d6 0x2432c807b0e7e 0xc43288645001a) (w 0x192a018c439003f 0x1392035c009085a 0x7c018800d0012 0x24146859e803f)) (q (w 0x3400f81b9044e 0x6fa018c00d00a2 0x169406883750a7e 0x10cc00f8031001a) (w 0x3401880090cb2 0x3200fc00d09f6 0xe4319403189f6 0x184201cc0090c96))))) (q (q (q (q (w 0xa3431885350fe2 0x4041d3800d0072 0x3a201cc07f003e 0xe40dc8227051a) (w 0x242d14039801a 0x34246807480a3 0x194404a86370c8a 0xe400f807b09ae)) (q (w 0x3600684f90062 0xa5c050401f84ae 0x34187801f0063 0x14bc3d98014803f) (w 0xe6213800c802b 0x7e006842f003e 0x101c24283af06d9 0x170a03dc1610a3a))) (q (q (w 0x3400f87d30036 0x1fe217800c803f 0x7a040c4350019 0x197200fc00d0876) (w 0xa0c00a4087849e 0x27200ac70b014e 0x984160822b038a 0x1ee413040898566)) (q (w 0x12f40c382b30112 0x19d406187528113 0x22430b408b8e3a 0xbb2044c6590142) (w 0x24609c8147069a 0x6ac15384250a36 0xe6c02c803d005e 0x78c0208529073a)))) (q (q (q (w 0x87c07585d10dde 0x824336865f07e6 0x22405980b7001a 0xbc00d8616805f) (w 0x204322801f0cb2 0x7e21d800c8037 0x6e01c807f0036 0xbe00d84f30c91)) (q (w 0x21c01880790c35 0x6c0aa80f1001a 0xaf2017c00d005e 0x13f400d403980b6) (w 0xbe00f802e80b7 0x113c23583e304f9 0x1e626383fd0eb6 0x2dc05983f500f5))) (q (q (w 0x131c38586d30d66 0x14ca03dc319043e 0x20629883b105de 0x20400180b30029) (w 0x46c0d98553090a 0x15b403c807b0502 0x2f418c821f02da 0xc7c2274003898e)) (q (w 0xdd43208002802b 0xf14053809a8007 0xc31780bb0e0e 0x11dc017863d0632) (w 0x212001c60f0036 0xf9c0b540798292 0x18bc05d83c50396 0x131c23b863f00f2)))))) (q (q (q (q (q (w 0xbc00d80030c7a 0x242001c05b003e 0xfac1d6851b00b2 0x6ac285803d0082) (w 0x2cc21086ef0072 0x174405e864d016e 0xc4050831901d6 0x60c0524031898e)) (q (w 0xa94070804f02ce 0x79433a803908c6 0x184c30883e50dd6 0xbc00d84770062) (w 0xa404540318006 0x13f401840398396 0x1c8435940318036 0x5fc13f84cf0baa))) (q (q (w 0xf615980a50582 0x5fc318802b0c65 0x79415980a5007a 0xacc0f080a48057) (w 0x10fc375864c807b 0x2c405d802a8083 0x92c23b803d0072 0x12fc1d5804103ca)) (q (w 0x6c001802f001a 0x10ec00d84fd0062 0xe006842f001a 0x2054340402b8b36) (w 0xacc09187c90172 0xbe0f28595030e 0xe541c9801505d9 0x9c011848505fe)))) (q (q (q (w 0x14bc00285530002 0x15b410f869b0052 0x2f40b68525000e 0x841764001898e) (w 0x3b4151831f004e 0x110c12a844f0a5e 0x1672002c4c7017a 0x141f2800789fa)) (q (w 0x2f40b6856d0002 0x16a42d08477098e 0xc2cf802f0486 0xbc18c802b0036) (w 0x90c2d4859f0036 0x3421780030056 0x19c000c00d0876 0x92400640038966))) (q (q (w 0x452002c00102ee 0x560008113021a 0x40028003011d 0x5607b80148007) (w 0x46400184fd04cd 0x340028001011e 0xe840a580148007 0x560318000800b)) (q (w 0x940008101013d 0x6e10f8237046a 0x9fc16081e509fd 0x12fc33a801b054a) (w 0x8600683e507e6 0x13fc0f286290639 0xfcc25f801b04fe 0x3ec001837507ca))))) (q (q (q (q (w 0x5c2da401b801a 0x5e00d81e50582 0x12419d82bb03f1 0x7c4237818302ce) (w 0x5e0f280170386 0x5c02180690245 0x12fc27f800103ca 0xc00680fb07e6)) (q (w 0x11b405586f6802f 0x1dc1de80ef0dc2 0x2bc24b848f093e 0x1bc3448371023a) (w 0x79400b806d0016 0x112005c00101a2 0x41ba800b03fe 0x3425f84ff03ca))) (q (q (w 0x2e26b800307e6 0x4344811d0105 0xf6c14e8149025e 0x34400580170c92) (w 0x654307400b8002 0x400b800b0037 0x110c14286948017 0xc1f286eb0042)) (q (w 0x131c05e831909ae 0x6fc0668688802f 0x400b8023842e 0xfcc00684bf074a) (w 0x9600584150006 0x11dc01284f300e1 0x38c00140258016 0x822013c025001a)))) (q (q (q (w 0x8c0004029886a 0x9c03880290047 0xfcc25f83a5004a 0x96006800b0006) (w 0x18340d886930125 0xfcc012815b0082 0x2c038800307ca 0x2c0ca860c804f)) (q (w 0x9a005c001004a 0x19da005c00b0096 0x1b5c1f282e9007e 0x4005801a804f) (w 0x140bb400b804a 0x340108762800b 0xdd4002801b8016 0xd74000800d01f6))) (q (q (w 0x5400680fb0016 0x403f863e8003 0x10bc04340018016 0xab400b4005801a) (w 0xd8c3e9876308ee 0x2c00683e50036 0x2c002800309ae 0xc0138632800b)) (q (w 0x1412580010016 0x8a001c00d085e 0xc12484bf074a 0x600f8001001a) (w 0x40874003805a 0x7ec0008192800b 0x36c1c4400b8002 0x37408286a30e66)))))))) (q (q (q (q (q (q (w 0x37401a800107b6 0x13d41d5800107b6 0x25c00580030cde 0x166a005c00103f6) (w 0x1262006c00101ae 0x560008005005a 0x5e000816f0e25 0x6e0a680cb02e9)) (q (w 0x9d412980b1040d 0x6a40d0805702e6 0x3ac0b481d103ca 0x400d401f8002) (w 0x8621d80048037 0xb8c0b340238c8e 0x62012c073008e 0x17c2c4821906ae))) (q (q (w 0x11b400b802501d6 0x140bc865b0812 0x37c0e8814f0026 0x40401183f30756) (w 0x406e8021002a 0x84046800b0f52 0x4e010800508fe 0x4c010828f0c31)) (q (w 0x37414440138002 0x400981690d6e 0x5e27c8012802b 0x6600b80550009) (w 0x39c0c781e70021 0x3c00a81ad0002 0x2fc0e881690036 0x3a421980118002)))) (q (q (q (w 0xa3403a401b8026 0x4c00c80e90036 0x1400c85cd0037 0x8340ef82028043) (w 0xa942c280dd00c2 0x2407585f700ba 0x6c00280210002 0x2e00c80130016)) (q (w 0x6e00984f70371 0x6c0bc84f70c95 0x4600980090022 0x1d41cf842d0029) (w 0x4400980e90372 0x2c002801902f2 0x4c004800b019e 0x5c1468616800b))) (q (q (w 0x1400486130032 0x4c00281d90026 0x1662002c001051e 0x3400280030206) (w 0x692005c0010402 0x18416081f30152 0x10ec000816903ca 0x2c0028196801b)) (q (w 0x4e00686648023 0x15c03282950215 0x40b48181033e 0x560be81c5018e) (w 0x12740a681df0076 0xa740e481630162 0x5a402581d1077a 0x91400a40178002))))) (q (q (q (q (w 0x5340ef837d0596 0x7240b181f30162 0x12c0e88017020a 0x191200ac00102d2) (w 0x4c00a84370096 0x46005800d0022 0x36008800d0b85 0x40e881f30a1d)) (q (w 0x18e440386468023 0x2c0068619000a 0x4e01b81c8801b 0x4200ac4f90019) (w 0xf140b484c700c2 0x54002863700fa 0x1912008c001001a 0x2432c801102f2))) (q (q (w 0x3400a800b0c2e 0x140e880128017 0x18400081690002 0x403040118002) (w 0x4423b80508027 0x772005c00b001a 0x4083400d8002 0x5e0008224802b)) (q (w 0x56200cc001047d 0x40f4401b8002 0x76000801c8043 0x75a011c00102d1) (w 0x40fa40258002 0x600081ba804f 0x1e0058003000d 0x1e00380030b49)))) (q (q (q (w 0x7a012c0050049 0x1944003863d0876 0x13e4329401f8016 0x7e0058651003e) (w 0x1fc432c402989fa 0x18dc08c866b0012 0x7c0148645000a 0x13f43084007800e)) (q (w 0x1e003800b0c2e 0x2c0038477061d 0xe9c00c86b68013 0x243298023000a) (w 0x194a004c00b02ee 0x2c004843700d6 0xc2d34009800e 0x10a4012826e8033))) (q (q (w 0x11dc00580050132 0x6600c8009000e 0x140a082490011 0x1d1a00fc0190012) (w 0x18e40758363004e 0x1400c801f0c8e 0x2427d800708ee 0x1862003c0070872)) (q (w 0x2c00281cd03b2 0x5400d8007800e 0x12640084009800e 0x3f400b800e8017) (w 0x26006800901fe 0x18fa001c0030015 0x1c00880210862 0x10ec008400b8c8e)))))) (q (q (w 0x16240098052801f 0x13f432981990286 0x1c00d800b0006 0xe002800f0c72) (w 0x62c02681eb034d 0x4160803301fe 0x7400d80110026 0x3c001866b001a)) (w 0x38009000e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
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
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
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
  have u116 := (R u52 Z2647 52)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613087 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1214,(R u128 Z2473 128),Z4044⟩,⟨(R u79 Z331 79),Z1507,(R u57 Z2925 57),(R u79 Z331 79)⟩,⟨Z565,(R u101 Z1898 101),Z3317,Z565⟩,⟨Z968,Z2152,(R Z3908 u107 107),Z968⟩⟩,⟨⟨(R u1 Z37 1),(R u57 Z1242 57),(R Z2643 u116 116),Z4086⟩,⟨(R Z429 u137 137),(R u78 Z1545 78),(R u121 Z2944 121),(R Z429 u137 137)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 Z1961 37),Z3491,(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R Z1037 u92 92) u116 116),Z2262,Z3934,(R (R Z1037 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1336 u92 92),(R u37 (R u21 Z2719 21) 37),(R Z4127 u107 107)⟩,⟨(R u78 Z486 78),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u128 Z3090 128),(R u78 Z486 78)⟩,⟨(R u79 Z776 79),(R u101 Z2000 101),Z3608,(R u79 Z776 79)⟩,⟨(R u85 Z1069 85),Z2332,(R Z3998 u107 107),(R u85 Z1069 85)⟩⟩,⟨⟨(R u36 Z161 36),(R Z1389 u92 92),Z2803,Z4155⟩,⟨Z512,(R u36 Z1774 36),(R (R (R Z3184 u58 58) u64 64) u190 190),Z512⟩,⟨(R Z906 u50 50),Z2064,Z3769,(R Z906 u50 50)⟩,⟨Z1129,Z2383,Z4021,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1218,(R u121 (R u114 Z2516 114) 121),Z4048⟩,⟨(R u79 Z335 79),(R u96 Z1527 96),(R u121 Z2931 121),(R u79 Z335 79)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u37 Z1910 37),Z3322,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z972,Z2165,Z3915,Z972⟩⟩,⟨⟨(R u1 Z45 1),(R u121 Z1271 121),(R u52 Z2652 52),Z4096⟩,⟨(R u65 Z447 65),(R u63 Z1571 63),(R u121 Z2975 121),(R u65 Z447 65)⟩,⟨(R u78 Z705 78),(R u37 Z1972 37),Z3505,(R u78 Z705 78)⟩,⟨(R (R Z1041 u92 92) u116 116),(R (R Z2273 u100 100) u107 107),Z3938,(R (R Z1041 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1340 u92 92),(R u101 (R u85 Z2745 85) 101),(R Z4131 u107 107)⟩,⟨(R u78 Z492 78),(R u101 (R u65 Z1704 65) 101),(R u57 Z3112 57),(R u78 Z492 78)⟩,⟨Z830,(R u36 Z2017 36),Z3613,Z830⟩,⟨(R u21 Z1081 21),Z2346,Z4004,(R u21 Z1081 21)⟩⟩,⟨⟨Z178,Z1393,(R u63 Z2823 63),Z4159⟩,⟨Z521,(R u52 (R u36 Z1821 36) 52),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z521⟩,⟨(R u114 Z924 114),(R u57 Z2076 57),Z3811,(R u114 Z924 114)⟩,⟨(R u85 Z1156 85),(R u63 Z2394 63),Z4027,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u96 Z1223 96),(R (R u114 Z2591 114) u116 116),Z4056⟩,⟨(R Z349 u69 69),(R u78 Z1536 78),(R u121 Z2935 121),(R Z349 u69 69)⟩,⟨(R (R Z612 u80 80) u92 92),(R u101 Z1934 101),Z3412,(R (R Z612 u80 80) u92 92)⟩,⟨Z982,Z2169,Z3922,Z982⟩⟩,⟨⟨(R u65 Z67 65),Z1282,(R u52 Z2656 52),Z4115⟩,⟨Z459,(R u96 Z1584 96),(R u121 Z2979 121),Z459⟩,⟨(R (R u78 Z721 78) u80 80),(R u101 Z1986 101),Z3522,(R (R u78 Z721 78) u80 80)⟩,⟨(R u21 Z1053 21),(R u37 Z2287 37),Z3984,(R u21 Z1053 21)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2768,Z4137⟩,⟨(R u78 Z498 78),(R u114 Z1755 114),(R u121 Z3138 121),(R u78 Z498 78)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z2029 36),Z3668,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1104 85),(R u78 Z2362 78),Z4009,(R u85 Z1104 85)⟩⟩,⟨⟨(R Z190 u100 100),(R u85 Z1482 85),Z2851,(R Z190 u100 100)⟩,⟨(R Z533 u15 15),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u128 Z3304 128),(R Z533 u15 15)⟩,⟨Z930,(R u121 Z2100 121),Z3823,Z930⟩,⟨(R u85 Z1167 85),(R (R Z2429 u107 107) u127 127),Z4031,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1228 96),Z2613,Z4062⟩,⟨(R Z403 u80 80),(R u96 (R u78 Z1540 78) 96),(R u121 Z2939 121),(R Z403 u80 80)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u101 Z1941 101),Z3447,(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R (R Z1010 u28 28) u148 148),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3929,(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u52 (R u36 Z2666 36) 52),Z4121⟩,⟨Z474,(R u79 Z1596 79),(R u121 Z3027 121),Z474⟩,⟨(R (R u79 Z772 79) u80 80),(R u101 Z1996 101),Z3598,(R (R u79 Z772 79) u80 80)⟩,⟨(R u85 Z1062 85),(R u101 Z2320 101),Z3992,(R u85 Z1062 85)⟩⟩,⟨⟨(R u36 Z150 36),Z1381,(R u114 Z2792 114),Z4150⟩,⟨(R u78 Z502 78),(R Z1760 u100 100),Z3178,(R u78 Z502 78)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2052,Z3703,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1108 85),(R u78 Z2373 78),Z4013,(R u85 Z1108 85)⟩⟩,⟨⟨(R u78 Z288 78),(R u85 Z1490 85),Z2862,(R u78 Z288 78)⟩,⟨(R u79 Z544 79),(R u101 Z1892 101),(R u128 (R u96 Z3308 96) 128),(R u79 Z544 79)⟩,⟨Z945,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3866,Z945⟩,⟨Z1180,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4039,Z1180⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1215,(R u128 Z2478 128),Z4045⟩,⟨Z332,Z1518,(R u57 Z2928 57),Z332⟩,⟨Z566,(R u101 (R Z1904 u69 69) 101),Z3318,Z566⟩,⟨Z969,Z2154,Z3909,Z969⟩⟩,⟨⟨(R u1 Z38 1),(R u57 Z1251 57),(R Z2644 u116 116),Z4090⟩,⟨(R u65 Z434 65),(R u78 Z1546 78),(R u121 Z2945 121),(R u65 Z434 65)⟩,⟨(R u78 Z650 78),(R u37 Z1969 37),Z3495,(R u78 Z650 78)⟩,⟨(R Z1038 u116 116),Z2265,Z3935,(R Z1038 u116 116)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1337 u92 92),(R u37 (R u21 Z2720 21) 37),(R Z4128 u107 107)⟩,⟨Z488,(R u101 (R u65 Z1692 65) 101),(R (R Z3102 u92 92) u116 116),Z488⟩,⟨Z795,Z2009,Z3610,Z795⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2335,Z3999,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z172,(R Z1390 u92 92),Z2806,Z4156⟩,⟨Z515,Z1810,(R u128 Z3199 128),Z515⟩,⟨Z920,(R u57 Z2067 57),Z3773,Z920⟩,⟨(R u21 Z1140 21),(R u63 Z2385 63),Z4023,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u96 Z1219 96),(R u114 Z2586 114),Z4052⟩,⟨(R u79 Z343 79),(R u96 (R u78 Z1529 78) 96),(R u121 Z2932 121),(R u79 Z343 79)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u37 Z1911 37),Z3325,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z979,Z2166,Z3916,Z979⟩⟩,⟨⟨(R u65 Z63 65),(R u121 Z1274 121),(R u52 (R u36 Z2653 36) 52),Z4098⟩,⟨(R u65 Z449 65),(R (R Z1574 u15 15) u32 32),(R u121 Z2976 121),(R u65 Z449 65)⟩,⟨(R (R u78 Z718 78) u80 80),(R u37 Z1974 37),Z3517,(R (R u78 Z718 78) u80 80)⟩,⟨(R u21 Z1045 21),(R (R Z2274 u100 100) u107 107),Z3981,(R u21 Z1045 21)⟩⟩,⟨⟨(R u65 Z125 65),Z1341,(R u101 (R u85 Z2746 85) 101),Z4134⟩,⟨Z495,Z1712,(R u63 (R u57 Z3117 57) 63),Z495⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z2022 36),Z3661,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1083 21),(R Z2354 u14 14),Z4006,(R u21 Z1083 21)⟩⟩,⟨⟨Z179,(R u21 Z1449 21),Z2829,Z4162⟩,⟨Z522,(R u36 Z1822 36),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z522⟩,⟨(R u114 Z925 114),(R u57 Z2080 57),Z3816,(R u114 Z925 114)⟩,⟨(R u85 Z1157 85),(R u63 Z2399 63),Z4028,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1224,(R u114 Z2592 114),Z4058⟩,⟨Z353,(R u96 Z1537 96),(R u121 Z2936 121),Z353⟩,⟨(R (R Z614 u80 80) u92 92),(R u101 Z1937 101),Z3415,(R (R Z614 u80 80) u92 92)⟩,⟨Z983,Z2183,Z3923,Z983⟩⟩,⟨⟨(R u65 Z68 65),Z1288,(R u52 (R u36 Z2657 36) 52),Z4117⟩,⟨Z462,(R u96 (R u79 Z1585 79) 96),(R u121 (R u114 Z2980 114) 121),Z462⟩,⟨(R (R u78 Z723 78) u80 80),(R u101 Z1987 101),Z3524,(R (R u78 Z723 78) u80 80)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z2291 37),Z3985,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2776 u50 50),Z4138⟩,⟨Z499,Z1756,(R u121 Z3150 121),Z499⟩,⟨(R u85 (R u65 Z862 65) 85),Z2031,Z3670,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1105 85),(R u78 Z2365 78),Z4010,(R u85 Z1105 85)⟩⟩,⟨⟨(R Z191 u100 100),(R u85 Z1484 85),(R Z2853 u127 127),(R Z191 u100 100)⟩,⟨(R u79 Z539 79),(R u101 Z1889 101),(R u128 (R u96 Z3305 96) 128),(R u79 Z539 79)⟩,⟨Z936,(R Z2112 u107 107),Z3824,Z936⟩,⟨(R u85 Z1168 85),Z2435,Z4032,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1231,Z2636,Z4063⟩,⟨(R Z404 u80 80),(R u96 Z1541 96),(R u121 Z2940 121),(R Z404 u80 80)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1958,Z3473,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z1016,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3930 u107 107),Z1016⟩⟩,⟨⟨Z88,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u52 (R u36 Z2667 36) 52),Z4122⟩,⟨Z475,(R u128 (R u96 Z1636 96) 128),(R u121 Z3029 121),Z475⟩,⟨(R (R u79 Z773 79) u80 80),(R u101 Z1997 101),Z3601,(R (R u79 Z773 79) u80 80)⟩,⟨(R u85 Z1065 85),Z2325,Z3995,(R u85 Z1065 85)⟩⟩,⟨⟨(R u36 Z156 36),Z1384,(R u114 Z2796 114),Z4151⟩,⟨(R u78 Z503 78),Z1765,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u78 Z503 78)⟩,⟨Z883,Z2053,Z3747,Z883⟩,⟨(R u85 Z1109 85),(R u78 Z2374 78),Z4014,(R u85 Z1109 85)⟩⟩,⟨⟨(R u78 Z291 78),(R u85 Z1493 85),(R u128 Z2887 128),(R u78 Z291 78)⟩,⟨Z546,(R u101 Z1894 101),(R u128 (R u96 Z3309 96) 128),Z546⟩,⟨Z959,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3868,Z959⟩,⟨Z1182,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4040 u107 107),Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u96 Z1216 96),(R Z2483 u80 80),Z4046⟩,⟨Z333,(R (R Z1521 u14 14) u32 32),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z333⟩,⟨Z570,(R u37 Z1907 37),Z3319,Z570⟩,⟨Z970,Z2158,Z3911,Z970⟩⟩,⟨⟨(R u1 Z43 1),(R u121 Z1265 121),(R Z2645 u116 116),Z4093⟩,⟨(R u65 Z441 65),Z1553,(R u121 Z2973 121),(R u65 Z441 65)⟩,⟨(R u78 Z654 78),(R u37 Z1970 37),Z3500,(R u78 Z654 78)⟩,⟨(R (R Z1039 u92 92) u116 116),(R (R Z2270 u100 100) u107 107),Z3936,(R (R Z1039 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1338 u92 92),(R u101 (R u85 Z2736 85) 101),(R Z4129 u107 107)⟩,⟨Z489,(R u101 (R u65 Z1698 65) 101),Z3105,Z489⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z2011,Z3611,(R (R (R Z798 u14 14) u15 15) u32 32)⟩,⟨(R u21 Z1078 21),Z2341,Z4000,(R u21 Z1078 21)⟩⟩,⟨⟨Z173,(R Z1391 u92 92),(R u63 Z2811 63),Z4157⟩,⟨Z516,(R (R Z1813 u100 100) u107 107),Z3209,Z516⟩,⟨(R u114 Z922 114),(R u57 Z2070 57),Z3774,(R u114 Z922 114)⟩,⟨(R u21 Z1142 21),(R u63 Z2388 63),(R Z4024 u107 107),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1221,(R (R u114 Z2588 114) u116 116),Z4054⟩,⟨(R u79 Z344 79),(R u96 Z1530 96),(R u121 Z2933 121),(R u79 Z344 79)⟩,⟨Z600,(R u37 Z1913 37),Z3327,Z600⟩,⟨Z980,Z2167,Z3920,Z980⟩⟩,⟨⟨(R u65 Z64 65),(R u121 Z1277 121),(R u52 Z2654 52),Z4100⟩,⟨(R u65 Z450 65),(R u96 Z1580 96),(R u121 (R u114 Z2977 114) 121),(R u65 Z450 65)⟩,⟨(R (R u78 Z719 78) u80 80),(R Z1983 u167 167),Z3519,(R (R u78 Z719 78) u80 80)⟩,⟨(R u21 Z1046 21),(R u37 Z2278 37),Z3982,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1353,Z2753,Z4135⟩,⟨(R u78 Z496 78),(R u36 Z1723 36),(R u63 (R u57 Z3118 57) 63),(R u78 Z496 78)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z2024 36),Z3663,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1085 21),Z2356,Z4007,(R u21 Z1085 21)⟩⟩,⟨⟨Z181,(R u21 Z1455 21),Z2838,Z4163⟩,⟨Z528,(R (R (R u36 Z1840 36) u44 44) u164 164),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z528⟩,⟨(R u114 Z927 114),(R Z2086 u33 33),Z3820,(R u114 Z927 114)⟩,⟨(R u85 Z1159 85),(R u79 Z2412 79),Z4029,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u96 Z1225 96),Z2594,Z4060⟩,⟨(R Z400 u80 80),(R u96 (R u78 Z1538 78) 96),(R u121 Z2937 121),(R Z400 u80 80)⟩,⟨(R (R Z616 u80 80) u92 92),(R u101 Z1938 101),Z3424,(R (R Z616 u80 80) u92 92)⟩,⟨Z989,Z2185,Z3924,Z989⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u52 (R u36 Z2664 36) 52),Z4119⟩,⟨Z469,(R u96 (R u79 Z1587 79) 96),(R u121 (R u114 Z2981 114) 121),Z469⟩,⟨(R u79 Z762 79),(R u101 Z1988 101),Z3525,(R u79 Z762 79)⟩,⟨(R u85 Z1060 85),(R Z2299 u173 173),Z3986,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u114 Z2790 114),Z4139⟩,⟨Z500,(R u114 Z1757 114),(R Z3155 u127 127),Z500⟩,⟨(R u85 (R u65 Z868 65) 85),Z2046,Z3697,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1106 85),Z2366,Z4011,(R u85 Z1106 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u85 Z1487 85),(R Z2856 u127 127),(R u78 Z284 78)⟩,⟨Z541,(R u101 Z1890 101),(R u128 (R u96 Z3306 96) 128),Z541⟩,⟨Z941,Z2117,Z3825,Z941⟩,⟨(R u85 Z1170 85),Z2450,Z4034,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1235,(R Z2641 u116 116),Z4082⟩,⟨(R Z405 u80 80),(R u96 (R u78 Z1542 78) 96),(R u121 Z2941 121),(R Z405 u80 80)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 Z1959 37),Z3488,(R u79 (R u78 Z645 78) 79)⟩,⟨Z1018,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3931,Z1018⟩⟩,⟨⟨(R u1 Z102 1),Z1319,(R u37 (R u21 Z2710 21) 37),(R Z4124 u107 107)⟩,⟨Z479,(R u128 (R u96 Z1641 96) 128),(R u121 Z3040 121),Z479⟩,⟨(R (R u79 Z774 79) u80 80),(R u101 Z1998 101),Z3603,(R (R u79 Z774 79) u80 80)⟩,⟨(R u85 Z1066 85),Z2329,Z3996,(R u85 Z1066 85)⟩⟩,⟨⟨Z158,Z1387,(R u114 Z2797 114),Z4152⟩,⟨(R u78 Z504 78),(R u36 Z1770 36),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u78 Z504 78)⟩,⟨Z894,(R Z2059 u100 100),Z3756,Z894⟩,⟨(R u85 Z1111 85),Z2376,Z4017,(R u85 Z1111 85)⟩⟩,⟨⟨(R u78 Z293 78),Z1496,(R Z2908 u116 116),(R u78 Z293 78)⟩,⟨(R u79 Z550 79),(R u101 Z1895 101),(R u128 (R u96 Z3310 96) 128),(R u79 Z550 79)⟩,⟨Z962,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3900,Z962⟩,⟨(R Z1206 u32 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4041,(R Z1206 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u96 Z1217 96),(R (R Z2511 u33 33) u50 50),Z4047⟩,⟨(R u79 Z334 79),(R (R Z1524 u14 14) u32 32),(R u121 Z2930 121),(R u79 Z334 79)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 Z1908 37),Z3321,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z971,Z2164,Z3914,Z971⟩⟩,⟨⟨(R u1 Z44 1),(R u121 Z1268 121),Z2646,Z4094⟩,⟨(R u65 Z443 65),(R u63 Z1566 63),(R u121 (R u114 Z2974 114) 121),(R u65 Z443 65)⟩,⟨(R u79 Z656 79),(R u37 Z1971 37),Z3503,(R u79 Z656 79)⟩,⟨(R (R Z1040 u92 92) u116 116),(R (R Z2271 u100 100) u107 107),Z3937,(R (R Z1040 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z117 65),Z1339,(R u101 (R u85 Z2742 85) 101),(R Z4130 u107 107)⟩,⟨(R u78 Z491 78),(R u101 (R u65 Z1703 65) 101),(R u63 (R u57 Z3106 57) 63),(R u78 Z491 78)⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u36 Z2016 36),Z3612,(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u21 Z1080 21),Z2343,Z4003,(R u21 Z1080 21)⟩⟩,⟨⟨Z175,(R Z1392 u92 92),(R u63 Z2814 63),Z4158⟩,⟨Z520,(R (R Z1815 u100 100) u107 107),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z520⟩,⟨Z923,(R u57 Z2074 57),Z3810,Z923⟩,⟨(R u21 Z1144 21),(R u63 Z2390 63),Z4025,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u96 Z1222 96),(R (R u114 Z2589 114) u116 116),(R Z4055 u107 107)⟩,⟨(R u79 Z346 79),Z1533,(R u121 Z2934 121),(R u79 Z346 79)⟩,⟨Z606,(R u101 Z1932 101),Z3328,Z606⟩,⟨Z981,Z2168,Z3921,Z981⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1280 121),(R u52 (R u36 Z2655 36) 52),(R Z4114 u107 107)⟩,⟨Z455,(R u96 (R u79 Z1582 79) 96),(R u121 Z2978 121),Z455⟩,⟨(R (R u78 Z720 78) u80 80),(R u101 Z1985 101),Z3521,(R (R u78 Z720 78) u80 80)⟩,⟨(R u21 Z1049 21),(R u37 Z2281 37),Z3983,(R u21 Z1049 21)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2767,Z4136⟩,⟨(R u78 Z497 78),(R u36 Z1727 36),(R u121 Z3137 121),(R u78 Z497 78)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z2028 36),Z3665,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1103 85),(R u78 Z2359 78),Z4008,(R u85 Z1103 85)⟩⟩,⟨⟨Z184,(R u85 Z1475 85),Z2839,Z4165⟩,⟨Z532,(R u37 Z1879 37),(R u128 (R u96 Z3303 96) 128),Z532⟩,⟨(R u114 Z929 114),(R u121 Z2096 121),Z3821,(R u114 Z929 114)⟩,⟨(R u85 Z1166 85),(R u79 Z2417 79),Z4030,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1226 96),(R u52 Z2600 52),Z4061⟩,⟨(R Z401 u80 80),(R u96 Z1539 96),(R u121 Z2938 121),(R Z401 u80 80)⟩,⟨(R (R Z617 u80 80) u92 92),(R u101 Z1940 101),Z3443,(R (R Z617 u80 80) u92 92)⟩,⟨Z992,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3927,Z992⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u52 Z2665 52),Z4120⟩,⟨Z473,(R u79 Z1591 79),(R u121 Z2982 121),Z473⟩,⟨(R (R u79 Z771 79) u80 80),(R u101 Z1995 101),Z3546,(R (R u79 Z771 79) u80 80)⟩,⟨(R u85 Z1061 85),(R u101 Z2317 101),Z3990,(R u85 Z1061 85)⟩⟩,⟨⟨Z141,Z1378,(R u114 Z2791 114),Z4149⟩,⟨Z501,(R u114 Z1758 114),Z3158,Z501⟩,⟨(R u85 (R u65 Z873 65) 85),Z2047,Z3701,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1107 85),(R u78 Z2368 78),Z4012,(R u85 Z1107 85)⟩⟩,⟨⟨(R u78 Z287 78),(R u85 Z1488 85),Z2859,(R u78 Z287 78)⟩,⟨(R u79 Z543 79),(R u101 Z1891 101),(R u128 Z3307 128),(R u79 Z543 79)⟩,⟨Z944,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3854,Z944⟩,⟨(R u85 Z1171 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4037,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1239 57),(R Z2642 u116 116),(R Z4084 u107 107)⟩,⟨(R u1 Z408 1),(R u78 Z1543 78),(R u121 Z2943 121),(R u1 Z408 1)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z1960 37),Z3489,(R u79 (R u78 Z647 78) 79)⟩,⟨(R Z1036 u92 92),Z2261,Z3933,(R Z1036 u92 92)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1335 u92 92),(R u37 (R u21 Z2716 21) 37),(R Z4126 u107 107)⟩,⟨(R Z481 u14 14),(R u128 (R u96 Z1647 96) 128),Z3052,(R Z481 u14 14)⟩,⟨(R (R u79 Z775 79) u80 80),(R u101 Z1999 101),Z3606,(R (R u79 Z775 79) u80 80)⟩,⟨(R u85 Z1068 85),Z2330,(R Z3997 u107 107),(R u85 Z1068 85)⟩⟩,⟨⟨(R u36 Z159 36),(R Z1388 u92 92),(R u114 Z2798 114),Z4154⟩,⟨Z505,(R u36 Z1773 36),(R (R (R Z3181 u58 58) u64 64) u190 190),Z505⟩,⟨Z897,(R Z2060 u100 100),Z3765,Z897⟩,⟨(R u85 Z1112 85),Z2382,Z4018,(R u85 Z1112 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1500,(R u57 Z2924 57),(R Z296 u69 69)⟩,⟨(R u79 Z555 79),(R u101 Z1896 101),(R u128 (R Z3311 u127 127) 128),(R u79 Z555 79)⟩,⟨Z967,Z2145,Z3901,Z967⟩,⟨(R u96 Z1213 96),(R u128 Z2467 128),Z4043,(R u96 Z1213 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
