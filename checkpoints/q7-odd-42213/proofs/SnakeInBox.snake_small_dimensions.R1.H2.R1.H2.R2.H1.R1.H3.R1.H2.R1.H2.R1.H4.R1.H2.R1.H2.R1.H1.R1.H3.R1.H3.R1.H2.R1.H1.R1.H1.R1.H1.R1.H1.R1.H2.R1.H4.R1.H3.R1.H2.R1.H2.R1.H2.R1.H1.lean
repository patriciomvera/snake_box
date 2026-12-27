import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2596744 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16913358972) (lf 57349) (lf 57349)) (lf 1433647) (lf 14698569875) (lf 8389615707)) (node (lf 11611021453) (lf 846777897163456660) (lf 68725987057755) (lf 3244315)) (node (lf 2214764553) (lf 811075) (lf 53332488618016) (lf 3285391)) (node (lf 99517413499013) (lf 1925339) (lf 16980484269) (lf 117659824472116))) (node (node (lf 2483101701) (lf 16040452263) (lf 972894631594852500) (lf 68726725247036)) (node (lf 7674638256168252850316) (lf 4228341787) (lf 16980353243) (lf 3326251)) (node (lf 12684894357) (lf 14295801989) (lf 15906414757) (lf 9664552976)) (node (lf 1384489) (lf 13758931085) (lf 140203773452463) (lf 15436636262))) (node (node (lf 1543577607) (lf 62125695639569) (lf 9076798002144061571270) (lf 141304358985967)) (node (lf 14161240211) (lf 11658900734477227950124) (lf 69825498701911) (lf 3342663)) (node (lf 999903581619568782) (lf 14027382981) (lf 495452590436827174) (lf 14362001443)) (node (lf 828759099802157192) (lf 16040845519) (lf 1007699) (lf 14227955796))) (node (node (lf 1122313) (lf 1482805) (lf 1117015867454570708) (lf 141304291852512)) (node (lf 14295670933) (lf 8523341871) (lf 140202699612375) (lf 3162463)) (node (lf 811043) (lf 745549) (lf 893035) (lf 98967321215016)) (node (lf 1417261) (lf 15101206733) (lf 1126035161941164210) (lf 15772418144)))) (node (node (node (node (lf 1106053) (lf 16912449648) (lf 1106053) (lf 1106053)) (lf 4228243495) (lf 51132995510293) (lf 114248139091603012690067514)) (node (lf 918828891648401540) (lf 4161159206) (lf 68725987057741) (lf 3309861)) (node (lf 2147647496) (lf 1859779) (lf 141302345474257) (lf 3187075)) (node (lf 1368103) (lf 6241787981) (lf 1957999) (lf 15772057652))) (node (node (lf 4630683653) (lf 8781505959783715618958) (lf 52232641470535) (lf 1153060609606910172)) (node (lf 1543675923) (lf 12819325083) (lf 139103322218701) (lf 3195197)) (node (lf 990879889287708812) (lf 12027664488512300269574) (lf 129757540286628) (lf 138548129792016)) (node (lf 26940786647049) (lf 1695823) (lf 1144045712696983726) (lf 1925315))) (node (node (lf 4764917767) (lf 97318390276241) (lf 9076798002144061472918) (lf 9445881521099734106334)) (node (lf 5704425491) (lf 12685058221) (lf 12913153249393756520526) (lf 3260747)) (node (lf 270353) (lf 14564253833) (lf 1108016365720846534) (lf 15435874339)) (node (lf 876591) (lf 62128917192783) (lf 679987) (lf 138552693194836))) (node (node (lf 2751537157) (lf 29140413874196) (lf 8255152219) (lf 3195139)) (node (lf 5838659603) (lf 4228358193) (lf 14967038159) (lf 3293535)) (node (lf 1859747) (lf 876623) (lf 1941739) (lf 117659019165736)) (node (lf 4094009381) (lf 1008921229322190992) (lf 17114783975) (lf 139653010145376)))) (node (node (node (node (lf 1204359) (lf 139654889193596) (lf 1204359) (lf 1204359)) (lf 7449600047) (lf 50583239688212) (lf 17114816731)) (node (lf 13892722831) (lf 136901614280873) (lf 12839492374438441861196) (lf 3227943)) (node (lf 1532059) (lf 14295867589) (lf 9445746397716005191840) (lf 10939924496)) (node (lf 6912598055) (lf 7315628109) (lf 69826572574799) (lf 139650057355316))) (node (node (lf 13221568645) (lf 3288719377) (lf 51682885648406) (lf 1153060608667254972)) (node (lf 10134659219) (lf 1548349) (lf 14832804045) (lf 3178821)) (node (lf 990895282853150860) (lf 13893165191) (lf 57731273252903) (lf 12080021539)) (node (lf 468400752277356552) (lf 6375989319) (lf 62129856946225) (lf 16644595832))) (node (node (lf 13355786375) (lf 3959857203) (lf 136903762043093) (lf 9445881518900173848766)) (node (lf 5704687637) (lf 1135011022429913260) (lf 140202833862875) (lf 3211601)) (node (lf 1319057) (lf 118761216065732) (lf 1108016365720617126) (lf 1925283)) (node (lf 1417379) (lf 62127843418129) (lf 2023635) (lf 14362173526))) (node (node (lf 9731907719) (lf 99517816152213) (lf 14832853203) (lf 3293443)) (node (lf 5838659603) (lf 4161241136) (lf 1843297) (lf 3342691)) (node (lf 10773096719422698307588) (lf 1695949) (lf 1941613) (lf 15771959336)) (node (lf 15906250925) (lf 5704933395) (lf 141303956299961) (lf 136354877866086)))) (node (node (node (lf 1597587) (lf 11879702671) (lf 121510599237781) (lf 68726792364093)) (node (lf 44533509398537) (lf 1531963) (lf 139103322218715) (lf 3195179)) (node (lf 14698373275) (lf 14295801989) (lf 1859683) (lf 116557896908816)) (node (lf 127005338443943) (lf 15906513101) (lf 110620845065368920025317422) (lf 14362894422))) (node (node (lf 13221666949) (lf 3288702993) (lf 119311441748167) (lf 69827176546398)) (node (lf 10403111059) (lf 4094074925) (lf 1826911) (lf 3162439)) (node (lf 12819062927) (lf 127008023109831) (lf 495453140528414790) (lf 1335363)) (node (lf 6789194545579406164104) (lf 14966989007) (lf 508967238280806448) (lf 17047249022))) (node (node (lf 11208417415) (lf 12550840499) (lf 15101272277) (lf 141304358969569)) (node (lf 14295408787) (lf 516143) (lf 15101321431) (lf 3244381)) (node (lf 1335331) (lf 118761216065672) (lf 66527500754985) (lf 16644333688)) (node (lf 1925295) (lf 12396716473473078771728) (lf 2056371) (lf 138552827412566))) (node (node (lf 11342520453) (lf 846777897163571364) (lf 14698569883) (lf 3227913)) (node (lf 117657878806662) (lf 1597507) (lf 53332555735073) (lf 3309933)) (node (lf 11611218085) (lf 1695939) (lf 13429788193594314407980) (lf 139649252048936)) (node (lf 12684992653) (lf 14698586323) (lf 136905708208312) (lf 1925232))))) (node (node (node (node (node (lf 155653) (lf 17046683755) (lf 155653) (lf 155653)) (lf 3288719399) (lf 8043744303020015894674) (lf 8389615675)) (node (lf 13758505101) (lf 4228276263) (lf 68725718605909) (lf 3326235)) (node (lf 2147663892) (lf 1614019) (lf 123710025212121) (lf 3309935)) (node (lf 12148121765) (lf 1053962173398220994) (lf 15906480301) (lf 123157382692916))) (node (node (lf 4630585349) (lf 12819226767) (lf 990909030104334484) (lf 141304224653533)) (node (lf 7674638256168252850312) (lf 4501284810151336230938) (lf 123709890928845) (lf 3178801)) (node (lf 12684796045) (lf 1630279) (lf 15839543492) (lf 15771762704)) (node (lf 26940786663461) (lf 15906611405) (lf 131407143362735) (lf 876611))) (node (node (lf 2617319431) (lf 7583703057) (lf 8191327264458147414166) (lf 141304358953199)) (node (lf 7748434236364146507923) (lf 12685107381) (lf 69825498701903) (lf 3162443)) (node (lf 999903581619536014) (lf 14564253893) (lf 131407143526599) (lf 14362632278)) (node (lf 385069) (lf 16040714383) (lf 1007667) (lf 15772319828))) (node (node (lf 1140924423) (lf 33538661720085) (lf 1794139) (lf 141304157634784)) (node (lf 117110136283269) (lf 17114325179) (lf 14967070935) (lf 3211615)) (node (lf 1351843) (lf 876621) (lf 909419) (lf 11274838056)) (node (lf 3288703013) (lf 14027432081) (lf 17114800375) (lf 15033303136)))) (node (node (node (node (lf 1204357) (lf 17046683760) (lf 1204357) (lf 1204357)) (lf 3154436111) (lf 50583239802948) (lf 17114833147)) (node (lf 9731956871) (lf 4161159190) (lf 68725718556749) (lf 3326245)) (node (lf 155037179535378) (lf 1613893) (lf 141302345375905) (lf 3219847)) (node (lf 3154452519) (lf 7315529805) (lf 69826572574823) (lf 12080513076))) (node (node (lf 4630814725) (lf 1450033) (lf 52232641470487) (lf 1153060609606910140)) (node (lf 3422724115) (lf 12550824091) (lf 15101305037) (lf 3277117)) (node (lf 990895282853200020) (lf 12027736546106338197510) (lf 15839297700) (lf 139647641436176)) (node (lf 468400752277372964) (lf 5436465223) (lf 1076488969238724782) (lf 917571))) (node (node (lf 4765048839) (lf 97318457409704) (lf 9076798001593970114710) (lf 9445881521099734106302)) (node (lf 46732801122323) (lf 139100905971885) (lf 12913288357932669026382) (lf 3293515)) (node (lf 6509830161) (lf 14564335813) (lf 1108016365720846502) (lf 15436374118)) (node (lf 876603) (lf 53331750412305) (lf 67076786634802) (lf 139652204838996))) (node (node (lf 2751602697) (lf 32988905898004) (lf 6376087635) (lf 3227907)) (node (lf 188423) (lf 4228358177) (lf 17114587351) (lf 3318163)) (node (lf 1351717) (lf 745539) (lf 1958123) (lf 123156577386536)) (node (lf 7315234853) (lf 1728595) (lf 17114783959) (lf 15435915366)))) (node (node (node (lf 1335431) (lf 4058562945784431820814) (lf 119311307530389) (lf 17114816699)) (node (lf 11745222791) (lf 12416614568) (lf 12839492372788973043788) (lf 3309863)) (node (lf 1794203) (lf 1679557) (lf 9445746397716005126304) (lf 92368640737296)) (node (lf 6912532487) (lf 3984911095072614285324) (lf 69826572574767) (lf 14227767363))) (node (node (lf 10000375941) (lf 7583703087) (lf 47834259308566) (lf 2089087)) (node (lf 10403094675) (lf 4094124085) (lf 16980353237) (lf 3227973)) (node (lf 14966595739) (lf 15503909063) (lf 61029808365607) (lf 12080930868)) (node (lf 101716168335525) (lf 7449731143) (lf 62129856716849) (lf 16912449603))) (node (node (lf 10134610055) (lf 3557187603) (lf 15101272279) (lf 9408965512754617893054)) (node (lf 46732801122309) (lf 1564735) (lf 15101321435) (lf 3244369)) (node (lf 1843361) (lf 972891882010476680) (lf 9076870067985174806694) (lf 917539)) (node (lf 1925293) (lf 62128917192721) (lf 2023603) (lf 15772336214))) (node (node (lf 11342520455) (lf 103916265447589) (lf 16846135515) (lf 3326211)) (node (lf 5838659591) (lf 4161241120) (lf 53332690051153) (lf 3178857)) (node (lf 10773132750418740527108) (lf 1679555) (lf 68727060930637) (lf 11275206696)) (node (lf 12684992677) (lf 6107619411) (lf 141303956054201) (lf 138553901154406)))) (node (node (node (lf 873787397950718084) (lf 16040468655) (lf 121510330671253) (lf 68727664902236)) (node (lf 6493974569610265067656) (lf 4228358203) (lf 15101305051) (lf 3244331)) (node (lf 14698373275) (lf 1613957) (lf 13060772241828601151522) (lf 117657408552976)) (node (lf 127004935774343) (lf 14027432077) (lf 110621361578709332567638062) (lf 15033172035))) (node (node (lf 13221798021) (lf 7583703085) (lf 122610110881991) (lf 69827176546366)) (node (lf 12013723795) (lf 8389107765) (lf 53332690034775) (lf 3211591)) (node (lf 855771900466610318) (lf 118211393151111) (lf 495453140528414758) (lf 1597603)) (node (lf 792726454291169416) (lf 16040730831) (lf 508967238012370992) (lf 117661971955796))) (node (node (lf 13355901063) (lf 12148170899) (lf 136904298930389) (lf 141304224751841)) (node (lf 117110136283283) (lf 1040447) (lf 140202833862863) (lf 3277149)) (node (lf 303139) (lf 118761216049288) (lf 66528037642281) (lf 16912769148)) (node (lf 1532067) (lf 15101206735) (lf 1859795) (lf 139652339056726))) (node (node (lf 11342585993) (lf 846777897163571348) (lf 9224371956933029675162) (lf 3293449)) (node (lf 2214780949) (lf 565315) (lf 53332622934096) (lf 3342701)) (node (lf 99517145063557) (lf 1794255) (lf 13429734148749316948012) (lf 12080144436)) (node (lf 15906349229) (lf 14295916691) (lf 140754200232120) (lf 16643981419))))) (node (node (node (node (node (lf 155655) (lf 17047576702) (lf 155655) (lf 155655)) (lf 4228259887) (lf 1744981) (lf 8523833435)) (node (lf 11610988677) (lf 4228276247) (lf 53332555767885) (lf 3178789)) (node (lf 1476558856) (lf 1630403) (lf 141302345490653) (lf 3342703)) (node (lf 12148056197) (lf 1679437) (lf 139104127393965) (lf 126455917625396))) (node (node (lf 2483134469) (lf 16040583343) (lf 990910679573102740) (lf 141304224653501)) (node (lf 7674638256168252833928) (lf 12819341499) (lf 139103322218709) (lf 3211569)) (node (lf 14832279693) (lf 56630687948871) (lf 15839543460) (lf 9664593936)) (node (lf 22542605918217) (lf 15906480269) (lf 140203773255855) (lf 1925187))) (node (node (lf 4764803079) (lf 91882494582086001678942224) (lf 9076798002144061571222) (lf 141304358887647)) (node (lf 1220629) (lf 139100906021045) (lf 69825364451415) (lf 3195211)) (node (lf 999903581216882830) (lf 13356277897) (lf 127008828350631) (lf 15033172003)) (node (lf 483373) (lf 8781650092566125265038) (lf 811091) (lf 14227996756))) (node (node (lf 2751537159) (lf 32988906012708) (lf 6376104027) (lf 3162371)) (node (lf 1237015) (lf 17114325167) (lf 17114587355) (lf 3244383)) (node (lf 1368227) (lf 647235) (lf 876643) (lf 13087604776)) (node (lf 4094042157) (lf 123709085556881) (lf 16712130791) (lf 136354475212896)))) (node (node (node (node (lf 1335429) (lf 138555109113976) (lf 1335429) (lf 1335429)) (lf 7449468967) (lf 50583239802900) (lf 16980599003)) (node (lf 113809185431687) (lf 3355754518) (lf 12839366271999406669900) (lf 3162407)) (node (lf 155037179789339) (lf 46734412128261) (lf 9445746397716005191888) (lf 3309947)) (node (lf 2751782919) (lf 6241755205) (lf 62129856897103) (lf 136351522422836))) (node (node (lf 10000343173) (lf 3288719401) (lf 52232641372183) (lf 1153060609606779068)) (node (lf 5570224147) (lf 16845856923) (lf 16980386013) (lf 3326269)) (node (lf 990895282853200012) (lf 14430101703) (lf 1892455) (lf 11274616867)) (node (lf 468396903785332744) (lf 6376005711) (lf 1144045712696787118) (lf 1597552))) (node (node (lf 10134560903) (lf 1466419) (lf 123709622509781) (lf 9445881521099733975230)) (node (lf 3556941829) (lf 16980091061) (lf 12913288357382577635406) (lf 3342667)) (node (lf 794657) (lf 14564237449) (lf 1071983720075411622) (lf 1925155)) (node (lf 10994736881380318609442) (lf 62128917192781) (lf 2056439) (lf 123159664394326))) (node (node (lf 9740061023700435124228) (lf 101716973740197) (lf 8255168603) (lf 3252619)) (node (lf 5838659591) (lf 4228259873) (lf 17114587343) (lf 3342687)) (node (lf 29140078370853) (lf 876635) (lf 1925347) (lf 126455112319016)) (node (lf 7315365933) (lf 5839167571) (lf 16577781975) (lf 15772467302)))) (node (node (node (lf 1597575) (lf 11879702695) (lf 121510330785989) (lf 16846119099)) (node (lf 13892706439) (lf 16644513972) (lf 12839492374438441812044) (lf 3326247)) (node (lf 12550627475) (lf 13758931077) (lf 9445746397715736690848) (lf 98965710602256)) (node (lf 88859811084653856798556166) (lf 14027432133) (lf 69826438291535) (lf 14228676692))) (node (node (lf 13221601413) (lf 3288703017) (lf 51682885550102) (lf 69827243532351)) (node (lf 12013707411) (lf 8389107771) (lf 16980353229) (lf 3293509)) (node (lf 12819112087) (lf 14430036103) (lf 56631493189671) (lf 548899)) (node (lf 101716168335497) (lf 7449862223) (lf 508967238281003088) (lf 16913031292))) (node (node (lf 11208351879) (lf 483379) (lf 136904298930391) (lf 141304359002361)) (node (lf 10182981059645083369476) (lf 516155) (lf 123710025162959) (lf 3293521)) (node (lf 15100813457) (lf 114362498449544) (lf 66528037642343) (lf 1335408)) (node (lf 1433763) (lf 12396644407632502292496) (lf 2056419) (lf 14362214486))) (node (node (lf 92918464454789) (lf 101716973625493) (lf 16846151899) (lf 3350935)) (node (lf 14429642899) (lf 4161142816) (lf 53332690051105) (lf 3178861)) (node (lf 99517413531813) (lf 1794253) (lf 68727060930605) (lf 136350717116456)) (node (lf 11611185293) (lf 5839151123) (lf 140754200477912) (lf 139653412798566)))) (node (node (node (lf 1089541) (lf 12819226791) (lf 990910679573217476) (lf 68727664902204)) (node (lf 7674566190327676371080) (lf 4094124083) (lf 139103053766869) (lf 3260715)) (node (lf 10805797013) (lf 14295867589) (lf 1892579) (lf 123154966773776)) (node (lf 127005338427527) (lf 14832738501) (lf 110621361574202983892762670) (lf 15033983072))) (node (node (lf 7231862348606289805445) (lf 3288670225) (lf 122609976631495) (lf 69827176415294)) (node (lf 14161207443) (lf 8389107757) (lf 69825498701915) (lf 3227975)) (node (lf 999887088542466190) (lf 127008023044231) (lf 468430992672604198) (lf 14227767331)) (node (lf 828755251310133384) (lf 14966972615) (lf 508966138500743216) (lf 123159530176596))) (node (node (lf 13356032135) (lf 12550824083) (lf 16711885013) (lf 141304291885304)) (node (lf 12147925125) (lf 8523341871) (lf 15101321423) (lf 3293533)) (node (lf 319523) (lf 647245) (lf 1621361843598311464) (lf 17046683683)) (node (lf 1925307) (lf 14027448465) (lf 1859763) (lf 126458870415456))) (node (node (lf 9731940485) (lf 828761849185206420) (lf 1810525) (lf 3326217)) (node (lf 1543675913) (lf 581699) (lf 53332622934048) (lf 3211631)) (node (lf 12148088997) (lf 1925327) (lf 13429788191944845393964) (lf 13087703092)) (node (lf 15906218125) (lf 14698602707) (lf 2056315) (lf 16644923512))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16643981424) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449485359) (lf 46734814781461) (lf 8523833403)) (node (lf 13758472325) (lf 4228177943) (lf 68725987057749) (lf 3227941)) (node (lf 2147663880) (lf 1728707) (lf 141302345474265) (lf 3252619)) (node (lf 6641602578041397330052) (lf 5436448837) (lf 1135037413930401964) (lf 12080472116))) (node (node (lf 2483200005) (lf 16040452239) (lf 1761367) (lf 139104127525053)) (node (lf 1204243) (lf 12685107355) (lf 15101305045) (lf 3309873)) (node (lf 846764701211852940) (lf 56630687883271) (lf 15168209060) (lf 136349106503696)) (node (lf 26940786663433) (lf 8707854109071898083468) (lf 1144045712696983758) (lf 1597547))) (node (node (lf 2617434119) (lf 97318524493969) (lf 9076770979996205891734) (lf 141304358887615)) (node (lf 3556941843) (lf 16980091067) (lf 69825364418639) (lf 3244363)) (node (lf 1318945) (lf 14564335815) (lf 131407143297191) (lf 15033720928)) (node (lf 876589) (lf 1712209) (lf 811059) (lf 136353669906516))) (node (node (lf 1140924421) (lf 32988906012692) (lf 6241869907) (lf 3187075)) (node (lf 188435) (lf 139650796044462) (lf 140202699579599) (lf 3277151)) (node (lf 1466531) (lf 745551) (lf 1007723) (lf 116559507521576)) (node (lf 7315267629) (lf 15101206673) (lf 16712130775) (lf 138553498501216)))) (node (node (node (node (lf 1597573) (lf 139654620758136) (lf 1597573) (lf 1597573)) (lf 4228243471) (lf 46734747664404) (lf 16980598971)) (node (lf 11745239183) (lf 4161060886) (lf 12839492374438441861204) (lf 3211559)) (node (lf 1269907) (lf 1459208065340948484) (lf 8302034753247350751392) (lf 9663963152)) (node (lf 6912548903) (lf 7315497029) (lf 62129856897071) (lf 138550545711156))) (node (node (lf 11074084997) (lf 62125695688745) (lf 51682885648454) (lf 1139548160517701820)) (node (lf 3025491222364862709779) (lf 9224227824150620029082) (lf 139103053717709) (lf 3350935)) (node (lf 990895282450497676) (lf 15503843527) (lf 61029942616135) (lf 11275624488)) (node (lf 468400752277372936) (lf 7449747535) (lf 62129856946257) (lf 16643981379))) (node (node (lf 11208302727) (lf 434227) (lf 14564384981) (lf 9445881521099197104318)) (node (lf 5704425477) (lf 16980091053) (lf 123710025195735) (lf 3178833)) (node (lf 6509830161) (lf 14564335753) (lf 1108012517094375590) (lf 1335403)) (node (lf 1433773) (lf 53331750395921) (lf 2023651) (lf 126458199326806))) (node (node (lf 92918464454791) (lf 101716973740181) (lf 14967087323) (lf 3260675)) (node (lf 712727) (lf 4094042145) (lf 9371954918371161194702) (lf 3309923)) (node (lf 29139809902597) (lf 12175328519692063703106) (lf 2056427) (lf 11275165736)) (node (lf 12685025453) (lf 6107603027) (lf 2039929) (lf 15435956326)))) (node (node (node (lf 1335443) (lf 12819243183) (lf 117112149942421) (lf 2072701)) (node (lf 927837190414786694) (lf 16644513960) (lf 123709890978005) (lf 3162411)) (node (lf 14698111123) (lf 1745093) (lf 9445746396616225063072) (lf 13087408144)) (node (lf 96218610196615) (lf 14832771277) (lf 69826438291503) (lf 14362001475))) (node (node (lf 11074183301) (lf 62125695672361) (lf 423386199232135190) (lf 69826438225983)) (node (lf 14161191059) (lf 68723570860085) (lf 9298167940976811344076) (lf 3342661)) (node (lf 12819062935) (lf 15503777927) (lf 61029808136231) (lf 1597475)) (node (lf 101716168319113) (lf 14027448519) (lf 508967238281003056) (lf 17046683715))) (node (node (lf 13355835527) (lf 417811) (lf 16711885015) (lf 141304359002337)) (node (lf 12147925139) (lf 8523341883) (lf 140202833862871) (lf 3178845)) (node (lf 15100813457) (lf 118760544960648) (lf 62129454243881) (lf 16643981347)) (node (lf 1532079) (lf 12396716465226540220432) (lf 2056403) (lf 136353804124246))) (node (node (lf 9731907717) (lf 103915996881045) (lf 14967070875) (lf 3178761)) (node (lf 14429642887) (lf 4026925088) (lf 53332689952801) (lf 3260781)) (node (lf 95119098552453) (lf 1925325) (lf 62129722466349) (lf 138549740404776)) (node (lf 15906218149) (lf 14430150867) (lf 140754200477880) (lf 917611)))) (node (node (node (lf 1409359877) (lf 11745419407) (lf 990910679573217428) (lf 68727664771132)) (node (lf 7674638247921714299016) (lf 8254890043) (lf 14832853205) (lf 3309867)) (node (lf 12684845205) (lf 13758931077) (lf 15906660517) (lf 126453501706256)) (node (lf 783718705347707014) (lf 15906480325) (lf 140203773452495) (lf 15435874371))) (node (node (lf 1105927) (lf 7583703081) (lf 118211661586583) (lf 69826371108926)) (node (lf 12013756563) (lf 68723570810925) (lf 53332690001999) (lf 3293511)) (node (lf 999903581619568790) (lf 8486466157489704943750) (lf 495453140528185382) (lf 14228414548)) (node (lf 828759099802173576) (lf 16040714439) (lf 1007715) (lf 126458065109076))) (node (node (lf 7305658333200028598407) (lf 837768498751226002) (lf 16711950553) (lf 141304291885280)) (node (lf 14295408773) (lf 8523341883) (lf 17114603743) (lf 3342685)) (node (lf 417827) (lf 630851) (lf 1925227) (lf 17046986878)) (node (lf 1053944579064430754) (lf 123709085573265) (lf 1728691) (lf 15033262176))) (node (node (lf 95117487743109) (lf 846776247694688404) (lf 53332555817045) (lf 3277077)) (node (lf 2214780937) (lf 680003) (lf 53332622835744) (lf 3260783)) (node (lf 11342749829) (lf 1794243) (lf 16980484301) (lf 116560312827956)) (node (lf 8707709976289488437388) (lf 14430134419) (lf 8523849851) (lf 16912449643))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10ba304c5670c11 0x18ba409c325097e 0x34408148158966 0x6041648280902f) (w 0x5ec140481981ba 0x17fc31e481b81ba 0x207e1f68430903b 0x7d60f981f5024d)) (q (w 0x208630d85c10815 0xf12411c5c10c79 0x86c26e814300b6 0xe840444217842e) (w 0x209606882668743 0x139c2204827849e 0x171c14648298bd6 0x1a4003482b8a7a))) (q (q (w 0x62c144482d80ca 0x1a6c0b881cd05c2 0x19ac333866d0d0a 0x25a417c0070cca) (w 0x3bc0814831844e 0x20d62c5863a9067 0x192241bc17d04fd 0xa2a41cc5d10bae)) (q (w 0x134c1c1483b8b86 0x1724218483d89ba 0xe406c801a907f 0x107a420c41d083e) (w 0x93c14548438bae 0x211e3058628908b 0x1112424c3ed0819 0x6dc13d484b8bd6)))) (q (q (q (w 0x1744224484d84fe 0x135419684438886 0x214618c8420909f 0x1954423485381c6) (w 0x1e343c7879110ab 0x216614885f890af 0x216e3c6845d0efd 0x1bda42ec70b0d89)) (q (w 0x182c31646f78e02 0x218632a85f490bf 0x1fa43f387e50bca 0x15542dd48638fba) (w 0x219e199854e90cb 0x18e2434c333088d 0xc4420e486b8b82 0x21be305862a90db))) (q (q (w 0x17ac27583350891 0x21c619a84428893 0x17ea439c2db0c79 0x66c02f48758522) (w 0x21e632b885e90ef 0xa2243dc5d304f5 0x1092105c20f0416 0x93c134420f8622)) (q (w 0x11f42b8862e90fb 0x178c2f387da90ff 0x1a7c37586ca9103 0x9ea441c1cd06de) (w 0xcd400d488584b6 0x73433a86a0910f 0x22261fb841e8d43 0xbd2445c2cd0c59))))) (q (q (q (q (w 0x12cc20f488d85a6 0x127c2588382911f 0xd5c1ca83589123 0x1d643d8801a9127) (w 0x22561f6840e8f63 0x222a44bc335088d 0x108a44cc4b30c16 0x5f418b827f0bbe)) (q (w 0x178c32a85f69137 0x227e14885f6913b 0x6f2443c305110d 0x18f2450c16302ca) (w 0x183423d48a38c0a 0x229e2508382914b 0x732454c5c9081d 0x12b4445469f8d3e))) (q (q (w 0x100408b847a9157 0x22b616d828e822f 0x1092420c8911081 0x6c258831101be) (w 0x21041fc83fb0706 0x83e258820e9123 0x1082457c3f90706 0x8fc17a48b1862e)) (q (w 0x149245ac2db1167 0x51c17b48b78ae2 0xf1c030835a9173 0x22f62ff861e9177) (w 0xe5445fc3990a45 0x230e25c88729183 0x992462c2db0511 0xe7c2c348c7849e)))) (q (q (q (w 0xef423b84ee9193 0xaba09dc1430276 0xc5c29344778bbe 0x210407088ae89df) (w 0x2242420c45d02ca 0x12bc436489188ba 0xdbc42e86fc915f 0x6ac0b585249197)) (q (w 0x233e2e18872919b 0x1922468c4c1118a 0x1c1c33548d38c16 0x235e003869b11ab) (w 0x161a46cc30b0a45 0x236e291852703ee 0x161c0f881f70381 0x45608a812e91bb))) (q (q (w 0xb1616282cb03bd 0xdbc00388d50d8d 0x2356260842e8597 0x149246fc5710a45) (w 0xb6c17a48e183e2 0x2396089847a91c7 0x239e08984a108f5 0x148a474c25903bd)) (q (w 0x15fc29248eb8afe 0x97430785e091db 0x23c6127828891df 0xb1e16382cf03bd) (w 0x1492453c4b5114d 0xaa417348f382fa 0x19ca154c143027a 0x7c446442e78cea)))))) (q (q (q (q (q (w 0x5f429281c10a4e 0x22dc30d46738522 0x22de46c840a8ceb 0x1ac633386b1061d) (w 0x2212464c36f0d86 0x206c00d888581ae 0x23d62ff861a91b3 0x103a47bc2db11e1)) (q (w 0x18342f048f98b8a 0xe0c2c281de91f7 0x18c4316860d0c1e 0x9a247ec8a7058e) (w 0xb4c14448ff82d6 0x240e0a684fc9203 0x17241344905890e 0x10ec2fa490781a2))) (q (q (w 0x11442fa49098ca2 0x24360a682f29217 0xaec179490f8576 0x244e22e85f49223) (w 0x3bc48ac189051d 0x246615d82f6922f 0x184c0ef491b847e 0x13040778434923b)) (q (w 0x24862ba861c923f 0x1032491c3d309fd 0xaec41349258b82 0x19b43358006924f) (w 0x9a40b586749253 0x2494068892b849e 0x24b606884870a8a 0x237e24388df0c35)))) (q (q (q (w 0x2352497c111027d 0x22cc3b4493187da 0x23460a688d105b6 0x10ca499c06b020d) (w 0x24de1f6893581de 0x24e619183330fb6 0x186a49dc2bb0c3d 0x314208493d871e)) (q (w 0x206c12d801a927f 0x6640ef494184f6 0x2516068887c9287 0x99a46bc8d70399) (w 0xaec06889478b86 0x25263b0893b9276 0xa224a5c69b0399 0x170430d494d8b8e))) (q (q (w 0x1b1c1b7494f881a 0xb2416181de8d8f 0x2506148894112a3 0x254e20585c10c3d) (w 0x255640586551011 0x255e44585d904fd 0x256630884e511c9 0xe0c0ef85830a49)) (q (w 0x67c30886130366 0x242421d821d0c92 0x59418285f50bee 0xffc477421d80ba) (w 0x184e0cc88fc8877 0x97a47ec0d104d1 0xc7c293425f817e 0x256e126827e9213))))) (q (q (q (q (w 0x14924aec5810c5d 0x170c31e495f8b02 0x199c332800692c3 0x258e08981448ccf) (w 0x24d246cc29111b1 0x1f644b2c3ed0646 0x1ac433249678666 0x5344194665800e)) (q (w 0x102a4b4c0d10d63 0x12e427e496b8616 0x24762b7891c92db 0x23f24b7c48709f9) (w 0x194a4b8c15b02be 0x121c492497389ca 0x17e41a188df124b 0x1e042a285e50522))) (q (q (w 0xccc4b38965125a 0x424073882c91bf 0x1a6c336866b0206 0xbdc15e82b5039a) (w 0x1d043cb87d5047e 0x1da4100814d0fa2 0x1740b288df033e 0x237e199896712ca)) (q (w 0x25060b28941033d 0x187c2b885c1116d 0x3ac08349758c42 0x19ac416800712ef) (w 0xad40e6869b0cda 0x1e5c2438975057a 0x1da40a687d10e82 0x33c4a082010332)))) (q (q (q (w 0x1e0446f80c50192 0xc144b287d3125a 0x259c199854500ba 0x19b61e484fe8cd7) (w 0x6244b488f70fb5 0x24c43c8469b8caa 0x10ca416c3230f02 0x236446848df87da)) (q (w 0x25943ed87d5059a 0xc1432a869b105a 0x19ac02e818902ca 0x23443ed469b8666) (w 0xb34453862d0c16 0x192a416c7d3060a 0x227c41648a78c16 0x184c149482d8312))) (q (q (w 0xc1407787d3105a 0x1a6c19785f702ca 0x184e19985e50cd6 0xccc30980ef0fa9) (w 0x20b60c488ac8c27 0x229c468c2d3051d 0x237c0c485e50fb6 0x151c1918613105a)) (q (w 0x184e199866b0d36 0x13fa335c24f0519 0xcbc420469b8b66 0x17e2416c05d060a) (w 0x1724146484188ba 0x149a496c43311b3 0x3bc49649418642 0xc8c19987bb12cf))))))) (q (q (q (q (q (q (w 0xbda309c6130312 0x3340844975847e 0x25ee087812a92f3 0x1740b283051121) (w 0x99c2e1861e9123 0x17e40d9852492fb 0x7642b4819f08ba 0x1740b285e51122)) (q (w 0x184e309832f0a8a 0x1072448c3210849 0x13043bc497f862e 0x2cc09e49818ed2) (w 0x2616062840c9307 0x17824c3c3f70889 0x1872156c2ad0556 0x1b8a4c4c575057e))) (q (q (w 0x133442ec36f10ba 0x263615382d09317 0x140210fc21f012d 0xf4c280498f890e) (w 0x264e0c2827c9323 0x1f324cac5930c71 0xc8c22f899792ce 0x17d24ccc1890bea)) (q (w 0x26762f2899b88be 0x26662f286131331 0x13ac324856f0439 0x15142f289990672) (w 0x266c3f4421d8a8e 0x87630985e5043a 0xa322a2c4d90a1d 0xccc3ed899981de)))) (q (q (q (w 0x14924cfc24f0312 0x268e29389a1873e 0x267c3c888051059 0x20b449c87ca905b) (w 0xc8c1998996905b 0x87441686590312 0xfdc210421d8c26 0x24e62758444905b)) (q (w 0x14e24cbc45f0bf1 0x28a4cfc4330b8a 0x162c31c49a5811e 0x179428e854e934f) (w 0x26ae2d081de9353 0x26b61fe84cf0881 0x19324d7c3ff088d 0x17942fb49b189be))) (q (q (w 0x26d61df85ac9367 0x26de2ca85971105 0x14fa4dcc5c50a79 0x16fc29c453f831e) (w 0x12a41f085169377 0x26fe2ff8638937b 0x20f63be87891079 0x14524e0c2770a51)) (q (w 0x126c28849c389b2 0x17942fc49c5899e 0x624191854e938f 0x26e64dc84329393) (w 0xd4a4e5c111055d 0x11344c349cd8616 0x1f142c587be930f 0x2746028854e939f))))) (q (q (q (q (w 0x153a4e9c5dd04f1 0x177413e49d58bd2 0xb9e173800693af 0x153a4ecc4d70885) (w 0x22c05149db8bda 0x277e19b835893bb 0x16da4f0c4d71095 0x270431749e38b16)) (q (w 0x27962c486529383 0x279e11f823d0e49 0x107a4f4c0910789 0xedc1ad49eb894a) (w 0x27be28e854893db 0x17ea4f8c5ff0c75 0xb4c32649f388be 0xb8c32649f58516))) (q (q (w 0x19424fbc91d03be 0x20c2327c64f0b9a 0xd41d046518786 0x87e02a821e8743) (w 0xcfa2d3c56b0b4d 0x15ac2d5433f860a 0x16a62b585a88b57 0x213a201c3070805)) (q (w 0x5940cf483188a6 0x16b62b585ac833f 0x61a2c3c5690b0d 0x179c485418782c6) (w 0x97e155825e909f 0x15f2155c56b1369 0x15842bd457d8ac2 0x15e62b085788af7)))) (q (q (q (w 0xc3a0cac15d0329 0xbf4194430f85f6 0xcae17e832a8653 0x16722cdc5630b35) (w 0x158c2cc459d8ac6 0x146e2b2851a8b33 0x5ca0b8c15b02e1 0x3dc224417382b6)) (q (w 0x242e2f289968893 0x26da46ec56911b9 0x86410b49b58ac6 0x20be0ad882e842f) (w 0x1a338c671000d 0x19bc00346698cd2 0x19be34b81cc800f 0x73234bc6990399))) (q (q (w 0x1b0c1b741cd8d3a 0x1a76362836e8d33 0xdba361c6c906dd 0x1b341b746c58d96) (w 0x1b26378851a86df 0x182228dc6ef0a35 0x1c2434646098e1a 0x1ae638486b88d1b)) (q (w 0x19ba365c7090dc1 0x1c2434c466f8e12 0x1aa638586a88d33 0x1a5a334c70b0cd1) (w 0x1c2c34e46978e16 0x19e638386788d3b 0x1a42343c7070d0d 0x1c1c35946918e0e)))))) (q (q (q (q (q (w 0x1af638386bc8d67 0x1a366c7010dfd 0x1c040e640078e02 0x1b0e38086c2839b) (w 0x1ad233dc6eb0cf5 0x1bac35f46b58dd6 0x1b5637586d48d7f 0x1ba236ec6eb0db9)) (q (w 0x1bac33846e18dd6 0x1b1637586c48ce3 0x1a0a345c6af0d15 0x1abc34a46838d5e) (w 0x19f6357867c8d2b 0x6a356c6af0d59 0xde400d46af8f52 0xc1e183801a86f3))) (q (q (w 0x6a181c3030035 0x1e9c00d46e98e6e 0xbe617c801a8dd7 0x6a182c3050035) (w 0xdcc00d43098612 0xdfe1bf801a86e7 0x6a377c7650035 0x1ed400d46f18f2a)) (q (w 0x1c063dc801a8dff 0x6a383c7ad0035 0x1e8400d47098f32 0x1c363ce801a8e17) (w 0x6a39bc77d0035 0x641c1401b8e2e 0x1c5e39d83828033 0xe0a007c00f0705)))) (q (q (q (w 0x1d4438b4015802a 0x1abe3a886ae8707 0x1ba212fc16704bd 0x1d3c37546e982b2) (w 0xbe639c82f88dd7 0x1b22184c1690611 0x58428d46c982c2 0x1bbe39786ee8a37)) (q (w 0x1bfa378c73f0de1 0x1d7c38046ff8eb6 0x1c1e3aa87068e03 0x1c2a384c7430e11) (w 0x1d1c386470b8e96 0x1c5e39987368e1b 0x235a00dc7110035 0x1ec2388c25304a2))) (q (q (w 0x1ff400780150032 0x1cee12782668e6f 0x1d960be825b04f9 0x1df63c5858b0f09) (w 0x6c23cac24305e9 0x18ea3ccc24100d6 0x17542fe85530b12 0x1e8615882f68f3b)) (q (w 0xb2e1f883ef0595 0x19323d3c8a904cd 0x6240d547a98c16 0x39c49447ad82d6) (w 0x1ee625e88a28f6b 0x228e1e483cd06dd 0x16f2454c0d70de1 0x272a43fc50110fe))))) (q (q (q (q (w 0x95446b49b784b2 0x15842b185b693f3 0x5740ad81aa93f7 0x138c1fe88e693fb) (w 0x3d406148e78c1a 0x280612d89ff87fe 0x15f2501c0d7021e 0xa2a502c6c50df2)) (q (w 0x28260738a0784ae 0x102a505c0c5081d 0x12f427e4a0d88fe 0x13ac3d44a0f88fe) (w 0x17ac3d44a118bd6 0x28562e4828a9427 0x1aaa50bc60f0c59 0x19fa0e6c2c1039a))) (q (q (w 0x63c29e4007800e 0x36c07182f88cff 0x286e1d1862c9433 0x1cda50ec32d1051) (w 0xa2250fc4e909c6 0x6341464a218b86 0x3c00a87009447 0x1dc0524a25900a)) (q (w 0x1c44ee4a2780fa 0x28a62c5853893bb 0x1ed2515c3cd0a01 0x3dc43847b581d6) (w 0x159c30e87fe90e3 0x159c30d4a2d8ac2 0x28c6227841e945f 0x3dc44b4a3381c2)))) (q (q (q (w 0x28d612a85ca912f 0x187a51bc4e90885 0x17ac3294a398c06 0x289c4ee87b09477) (w 0x28fe0c581ae947b 0x290610282070c75 0x290e17f82fb0815 0x29162b385630c75)) (q (w 0x2902523c2970501 0x288610282031442 0x29261eb86990d9d 0x1102525c7f70f56) (w 0x1112526c5ed0666 0x14f2527c3f7089e 0x80c1474a518b8e 0x15845174a53840a))) (q (q (w 0x29560f28620945f 0x35251cc2b51471 0x33c0844007800e 0xed429c40d580d2) (w 0x13ac4084a578762 0x276e19989da94b3 0x24a436d80c90925 0x18e252dc6c70d86)) (q (w 0x18f252ec5670ac6 0x298616b8a5f8c0e 0xbca531c3330a91 0x299e1698a658562) (w 0x130c27f83af0c71 0x29ae16b82f294d3 0xc0a519c3f71465 0x1944bb4a6d8076)))))))) (q (q (q (q (q (q (q (w 0x29c601381ac94df 0x193252ac1e714a9 0x113c4344a738cc6 0x694146486987ee) (w 0xfdc070842294eb 0x29b60b18a6c94ef 0x29e619184b90885 0x1e4a53dc6070c75)) (q (w 0x641824a7d949e 0xe1c1c5882094ff 0x2a0e15e88d69503 0x1a7a535c2b514d5) (w 0x291a542c22d046a 0xbd2543c0e1059a 0x543844a8985ba 0x2a2e3e98019001e))) (q (q (w 0x133251ec1511479 0x175432944cd8dda 0x2a3e1f7840a951b 0x2a4625a84a10e6d) (w 0xa2a549c60f0c5d 0xfdc52648cf919e 0x162431c4a4d889e 0x3941918442952b)) (q (w 0x2a661998358952f 0x1b1254dc5d50a95 0x1b1a54ec4c3097a 0x283254fc4c3097a) (w 0x645124a0d87de 0x13ac3e54a25900a 0xfdc228841e9543 0x2a962c4863e9547)))) (q (q (q (w 0x21ba553c4eb0f6d 0xf3c2804aa98caa 0x59c0b182789557 0x2abe2ec827c955b) (w 0x2ac607283230895 0x2ace22585db0a9d 0x29fe196833514fd 0x1fe400c80150e0d)) (q (w 0x2ade06d8304956b 0xd6a429c3f710a5 0xbda55cc3e3062a 0x13a42204abb857a) (w 0x1c41ac4abd865a 0x2b061ee8358957f 0xc140b388fb0705 0xb6c4674ac38612))) (q (q (w 0x1524110819e958b 0x1dc55c4ac78a9e 0xd6444983e89573 0xd6401883509593) (w 0x2b3606d84209597 0x6aa567c2b10c41 0x16aa568c16b031e 0x284c4698ad3844a)) (q (w 0x286e50d8aa89427 0x222a56ac04d06a5 0xffc1834ad788fa 0x2b6e045809a95b3) (w 0x16b256ec5d1083d 0x290c3c94adf8776 0x2b8e23585ca95c3 0x13fa572c4eb0ca5))))) (q (q (q (q (w 0x12c1944a5794ae 0xc3c35a86f895cf 0xa4575c57b15d3 0xa22576c40d03da) (w 0xa32577c2d90322 0x19c43da8af18326 0x14e2579c69f1296 0x295e52b83af0756)) (q (w 0x110257ac23905ed 0x162429d4af789c2 0x152410e854a95f3 0x2bf62f1863315f7) (w 0x145257fc2bb0c39 0x2c0e26e8b0187b6 0x4fc09e8223012d 0x26fa04bc37b09a6))) (q (q (w 0x49404e42238b16 0x2c161de833e824b 0x1092583c4030bc1 0x15c42954b09894a) (w 0x274602789d09617 0x18fa586c3d30b79 0x12e44384b0f8b16 0x2c4e4eb85269623)) (q (w 0x149a58ac3c706a9 0x12e43264b178b9e 0x2c6e29084229633 0x9ec2ec85df0c5e) (w 0x1524309854a963b 0x2c7e28e85228c27 0x1884590c30b0ae2 0xfdc2234b2392a6)))) (q (q (q (w 0x2c9e06b86ee964b 0x1174594c3170849 0x38c06d86ee9657 0x179428e8612965b) (w 0x2cc6068840c965f 0x1072599c5910c71 0x115c2fc4b3587ee 0x2ce62f187a8966f)) (q (w 0x25fa4c9c0dd1325 0x11645944b3b88b2 0x22262268888967b 0x13f2593c0dd164d) (w 0xbda59fc4810976 0x27e252ac2bd14aa 0xa3c1458a090322 0xf6c56a883093f3))) (q (q (w 0x125c20d84a3002a 0x11ac2064ad5866a 0x57c144446b88ca 0xbf449a4b4182ba) (w 0x3442074b4385fe 0x17825a2c2fb05fe 0xb6c3db4b478a3a 0x107401c841e9693)) (q (w 0x2d2e2438a428073 0x2d225a6c14d0205 0x172a5a4c5110cb2 0xc0417f8b4f849e) (w 0x1e5a5a9c5ff16a3 0x24d43cb4b559686 0x224606f889096af 0xbfc17e844f16ad)))))) (q (q (q (q (q (w 0x2d6e18b842296b3 0x2d7605980df05f1 0x15225afc1550a1d 0x2d862f4859f065e) (w 0xae417b4b638a3a 0x5f41404b658476 0xbfc14f8a3496cf 0xf840074a358602)) (q (w 0xf6c2874b698a1e 0x17b45314b6b89aa 0x10ca5b7c51d16db 0xbe25b8c2ff05fa) (w 0x290a5b9c019001e 0x22c25bac79308fa 0x14745634b7787ee 0x2dee0fb818696f3))) (q (q (w 0xbe25bec4df0c9d 0xd5a5bfc0b301ba 0x1a1c0b84b818666 0xfdc5ac88b09707) (w 0x113c2104b8596ba 0x2da25c3c3f70642 0x13640a9845316d6 0x2b845a5847d0f36)) (q (w 0x43c17c8b870f26 0x2dfc5a187970f4a 0x2d145c2879296d3 0x2d0c3cb8b690ef6) (w 0x22aa5b4c7b30226 0x5f414b4b6b8c16 0x28a25bfc27b04fe 0x2e162f6879f0aaa)))) (q (q (q (w 0x14aa5c3c51d09dd 0xfdc5aa4b89862e 0x2d0c22987969717 0x9fc2ee8526971b) (w 0x3140c2831b171f 0xbec16682ff081e 0x7325c8cb450ef6 0x288451aca3503ca)) (q (w 0xb6c5c9c2f505e6 0x12cc5ad4b958f6e 0x12cc5c58b5a972f 0xbe45c8879316ba) (w 0x2d325aecb69021e 0xb6c1784b69818a 0x2e6632d88aa9717 0x2e6e2f384570be9))) (q (q (w 0x11125cec32d088d 0x20ca5cfc5e708a2 0x195459c4ba181a2 0x2e8e2f285f49673) (w 0x10825d2c45b13d5 0xbd21cec41f073a 0x17fc4394ba7847a 0x12e426f87b71753)) (q (w 0x10de07784369757 0x10da5d6c4b91751 0x1e5a21bc2ff05fa 0x2ebe25c843709b2) (w 0x266a5d8c4a30849 0x14525d9c6590bc6 0x16c2224bb582aa 0x115c4384bb78882))))) (q (q (q (q (w 0xfdc2288bb69773 0x2ea45534bbb8bce 0x2ee65dc8bbd8972 0x2efe3c98b450ef5) (w 0x19543d58a290f6d 0xc0417e84570bea 0xc5c03983569783 0xa4c5a28793066a)) (q (w 0x115c3bd85e70bf2 0x1eac2ab87629787 0x179c22b85f90522 0x1ecc2f38bc31782) (w 0x525dccb5d1772 0x111c22183b907fa 0x179c22b83591126 0x112a5e0c04f00b2))) (q (q (w 0x2f042a74bc381ee 0x2ee43cf833d0a3a 0x2d542f38b5d0f4a 0x2f1656f83589773) (w 0x26a44e88549033a 0x2f1e2f283370a3a 0x2e625e4c1530a21 0x17d25ccc5f50b9a)) (q (w 0x19325d2cba50ba2 0x20d2569c64915a6 0x2f362ff8bcb85b6 0xc0417e858b0a81) (w 0x3bc1454541831e 0x2f4618b8522979f 0x13f25e9c4c11751 0xfdc20f847d1622)))) (q (q (q (w 0x2a9a5eac14d089e 0x28d2553c4b9158a 0x1cd417a82f314a6 0x177c5bf4a358f46) (w 0x1edc2f58b7f8896 0x2a9c07b8a3505b6 0x2d143d9877b059a 0xcd45ea87931696)) (q (w 0x5345a1879716ba 0x28d65dc8b4d018a 0x2a9e1fb844f115d 0xd42491c14b1245) (w 0xcd45bf4bd78622 0x1e5c51a80e50bd6 0x103c0628b5d1686 0x1dec17d82cd05fe))) (q (q (w 0x2ee45a587b3168a 0x1cd45a58b45172a 0x19825bfc14d0f46 0x2e565dc84f10c66) (w 0x2e543db85eb14f9 0x1e5c51a80e516fe 0x13ac3304a359686 0x1e5c2788bb9146a)) (q (w 0x175c3164a359686 0x2dfe274887094fb 0x1edc16985eb0c99 0xaec2fe85ff05e6) (w 0x2d0c3cb8bbd16a2 0x1e4c0708bd496a3 0x1dec5a187971696 0x28d45ae814d16a2))))))) (q (q (q (q (q (q (w 0xcd42254b518f66 0x230c07b85d70b9a 0x230e2fe860b0f6e 0x2d143bd8b751115) (w 0x47c5ad4b758f26 0x2dd41fb84b30c5a 0x2d4451a8b5d1186 0x66c4ea48c396aa)) (q (w 0x2e4a4eac3370a3a 0x1cd616d87a30e6a 0x1cd407d84c9119d 0x103c24886d70d96) (w 0xd942028b4515c2 0xdac1af82fb05fe 0x2e145db435f85b6 0x1eac1af879307ee))) (q (q (w 0xc0417e86570f6e 0xd7e3cb86170f36 0x21c21b2c4d910e1 0x1e5c1b5c4d908a6) (w 0x129c59e48cf9686 0x230c467879a946b 0xf8428748c396ba 0x2d462c589f0919f)) (q (w 0x22525aac4df0a25 0xfec20f4b5d818a 0x1e9400a8b7296eb 0x2e160fe858696e7) (w 0xfec4584b938a56 0x1e5c4618a00972b 0x14742934a019686 0x61418d8b929773)))) (q (q (q (w 0xd9428782f90736 0x4ac166812909b2 0x28040a98ae108fa 0x2e344618b430f2e) (w 0xbec17f8a0b080a 0xfdc56a841c86cb 0x1e9417e8a1916ae 0x176c46d439b85fe)) (q (w 0x10944588b090946 0xd943c983170736 0x143a1b2cb8d0f4a 0xd945df439b89ba) (w 0xd7c06c82f89403 0x13644f580390a22 0xbf449a879707ee 0x280425384f105fe))) (q (q (w 0x7e41d0435f971a 0xf9c212812b0252 0x2eac133850f018a 0x230c1af87b30576) (w 0xd943bd824f171a 0x7e60a98a01094e 0x13741afc4d316e5 0x280618b835086cb)) (q (w 0xe6420e85d70c51 0x2d4c3d94a19872a 0x2b5632c865b0f6e 0x6c2490c2bd1241) (w 0x54c2874b0982e6 0x2ebc5c6c4ab16af 0x2eae16d828a9727 0x2ef60778baf849e))))) (q (q (q (q (w 0x14525dac4df1769 0x2efe5c9836502a6 0x1eaa5eac1fb0b0d 0x2f663d985ff106a) (w 0xa445e3832f16f1 0x2f643cf85e50bf2 0x1edc56a877b05b6 0x1ebc5df865b0cb2)) (q (w 0x11cc2874b7983f2 0x96c20081530bc2 0x2dcc5e3831b05f2 0x1e9428e88db16f2) (w 0x2f643cf85e506ca 0x1edc56a877b05b6 0x2efc32d8b930cb2 0x11ea1b2c1f90f5e))) (q (q (w 0xd045634b798936 0x15043cf88db178e 0x1eac2fa86590f6e 0xd940fc87af0f4a) (w 0x2dca2a0c6170342 0x176c5bc4b9387b6 0x2e4c46185410baa 0x17445bc454186ca)) (q (w 0x2e4c2a088c30b9a 0x12645c9454186ca 0x2f1e32d85f4977f 0x7e43d785410f66) (w 0x230c23d8b9297b7 0x2f6c2e685d1177e 0x15061b285410f66 0xd7a5a3c5e5168d)))) (q (q (q (w 0xd942a0835f8772 0x2b5442c877a8a83 0x1d8c0fc87af0bea 0x12643d94ad58a82) (w 0x1dec5b98b5308f6 0xd94461887507b6 0x17442e685410ec6 0x1ebc56a85e30f6e)) (q (w 0x2d245ec454183f2 0x150432d85090a16 0x1e7c2f187b706ca 0x7e43d78ad50bca) (w 0xd941f0836506be 0x7e60fc87af08be 0x9921afc23f0b75 0x2f0456343658576))) (q (q (w 0x142619985e71352 0x394145450b8a3a 0x1e7e0db83568a83 0x140256ac317163d) (w 0x2dca45dc1091176 0x12c424f82f916fe 0x22c420e80d901be 0x1e5c5ac831707ee)) (q (w 0x1e6c5a58b430f26 0x5343cd4b4983f2 0x5440444b5383f2 0x182c317857f0b02) (w 0x4ac5c887350f6e 0x1dec06282cd025e 0x2b845a2840f08fa 0x230c17d82ff0f26)))))) (q (q (q (q (q (w 0x1cd65a98b490f66 0x1074062847d1175 0x2d6418b83f70842 0x2d0c3cb8b530e6a) (w 0xd4a0fcc1f90f36 0xc5c59a47358772 0xff427184449177 0x2b861fe84449187)) (q (w 0x148a59ac14f0f29 0x2d0e2ed852716f6 0x10725a2c14f05ed 0x195c4234b49894a) (w 0x143a5acc4a516a7 0x11f43174b738972 0x2dfe26b864896f7 0x28a618082fd1451))) (q (q (w 0xd4a5c8c2cd04fd 0x20fc1464b9380ee 0x3c00c86f0977f 0x26da5e0c7c3002a) (w 0xcf456c49b785c6 0x2b662f68443088a 0x21de19e808b10ed 0x2f6625580830251)) (q (w 0xa3416a80a911ad 0x9e2054c28915de 0x152246bc17d04b2 0x11941b74bdb8bd2) (w 0x17b44344bdd8722 0xb7c170888290d3 0x2f8622d85f497bf 0x27a25f1c03b030d)))) (q (q (q (w 0xb1c54949e987ba 0x34c1734a9383be 0x121c4a94be58196 0x260e058898297cf) (w 0x175c2e886571361 0xf6c1f080149363 0x176c2eb89c097d3 0x3bc41f828a9383)) (q (w 0x7ec15281de907f 0x2ad2152c62d0c52 0x2f7255ac7f9001e 0x99c30e802705ce) (w 0x99a5f5c2650c3e 0xff457b47118e22 0x9240dd4af78bd6 0x14a25f6c07502ee))) (q (q (w 0x128c43645838b06 0x5c25f7c5db10db 0x19c434380f31446 0x18825f8c69f1296) (w 0xf0c2d54bf383d6 0x2fcc1324bf5844e 0x12c2194bf3857e 0x207a5fbc0f3051a)) (q (w 0x5741464bf98982 0x5744624bfb82be 0x3743744bfd82be 0x300623e88bc97ff) (w 0x27f2429c44f10a5 0xb40de49fd847e 0x2ddc39e4c0382f6 0x21ae435843096ef))))) (q (q (q (q (w 0x1ba2602c06b0211 0x27841df83ff001e 0x27f2603c74d13b2 0x135c3d44c098ab6) (w 0x2d043ae82d30bd6 0x302e0af815d118a 0x1d72606c5df04f9 0x57c0ae8657118a)) (q (w 0xa340778740981f 0x303c0af815d1816 0x2e6622f8b989817 0x2662607c0ef103d) (w 0x257a4ccc15f02ba 0x113c4584c118306 0xb4c5084c1387ee 0x176c2774a119682))) (q (q (w 0x3bc5088740982b 0x574462828d0eba 0xac43174a1182be 0xbdc23e8571182f) (w 0xf4c0a785010b7a 0x5d44744c198486 0x1d340ac828104f6 0x77c05982ae91d3)) (q (w 0x5ec0ba82710dd2 0x300a059c74d02b2 0x96c22586e90a8e 0x23a405982790bbe) (w 0x21de03788768167 0x168443b82c50165 0x194c2c4853b0e92 0x3bc3a085eb09d6)))) (q (q (q (w 0x5843a6815902ba 0x1cb41698bfb01ca 0x30643878b411812 0x182c3a986550eae) (w 0x2ce60587451422 0x150e2f085430895 0x9bc2a183ff17fd 0x5ec1ff86e884df)) (q (w 0x2fb22a1c27f0a86 0x112c37481df0a8e 0x150c2ef825b04b2 0x168443b82c504de) (w 0x194c2c4853b0e92 0x3bc3a085eb09d6 0x1cb460c870f0166 0x3945a08c0905a6))) (q (q (w 0x19543a9875717f6 0x1d340ac815d0c16 0x2844605874502c2 0x9be199844a8167) (w 0x298a2a1c2210a9d 0x2ff43ae470f8a3a 0x2cda059c0b30e8b 0x66c37448778bce)) (q (w 0x1d041998a030a9e 0x149c18d828d01de 0x1d242f4851d02fa 0x1d5c2ad85550e5a) (w 0x2cc3a286550ea6 0x2ce508815f02ba 0xa4439689fd0ea5 0x162425c864e8dd3))))))))) (q (q (q (q (q (q (q (q (w 0x1ba42ab87528e8b 0x1d22374c2910e5a 0x1d3414886e90a16 0x1d362eb844a8dd3) (w 0x21da474c3230ca6 0x26643a046e98dd2 0x19642fb46e98dd2 0x13044d349fd8bc6)) (q (w 0x130431c4a118bfe 0x3bc5fc4a638bfe 0x2fee243884897db 0x1ba43ab8c090ea5) (w 0x14f42c488e897ff 0x5743a985550a76 0x17ac374875702c2 0x114c22248e989d6))) (q (q (w 0x30262f585d71807 0x2b64603817b1211 0x176c0ac8439067a 0x114c221415987fa) (w 0x30243298c0302b2 0x23a43a484eb0bd6 0x26643a08bff0e5a 0x19342eb826e82b3)) (q (w 0x13ac2f580b30cc6 0xb4c0ac89990e82 0x57414680e51682 0x1ba45fe875d02be) (w 0x155457c864e84df 0x5840ae87530cc6 0x13ac37487570166 0xb4c0ac89990e82)))) (q (q (q (w 0x57414680e51682 0x2ce5fe875d02be 0x2ce059826f0e91 0xd6a0acc0c504d1) (w 0x586291815d8732 0x9be05989710e61 0x18b2374c4851455 0x2692396c60b0966)) (q (w 0xee428b4749848e 0x1d5e1c484928ea7 0xbda3aec4c11205 0x12d431448e9829a) (w 0x1cf64b8873c9213 0x28c24b8c4a51675 0x27aa4d2c4b307ee 0x161a4f5c3f7089a))) (q (q (w 0x113c39e4a2b8746 0x2cc39889990e82 0x28c6253841e8e7b 0x9a4062826f16ed) (w 0x26643a0815b02be 0x2ce05987310e7a 0x1b220adc3010a35 0xe945c2415f8602)) (q (w 0xc061fb8b9e84df 0x2fba28dc44f1175 0x179430946c988b2 0x1cc61cb8a188c27) (w 0x2f7239ec15717b1 0x182c50d47418ac2 0x26662b08a049177 0x2e9a502c5eb1425))))) (q (q (q (q (w 0x17343ce4a138292 0x286611d8aba8f3b 0x154250dc5e914e5 0x22ea2a6c54d0b9e) (w 0x122c54045518caa 0x1dd403d87269177 0x1dd403987b09503 0x26be05889ae95f3)) (q (w 0x2d0623f848506dd 0x18c44ab85d71635 0x38416684b30c5a 0x199605986649637) (w 0x222a5bbc65711a5 0x1be25c2c60d0942 0xf9c28b46f98daa 0xfd40748432973f))) (q (q (w 0xa6c14e8288974f 0x25364a6853a97b3 0x4125eec207040a 0x3a42184bef81de) (w 0x1a7437184ca97fb 0x2ade0718ab697ff 0x300e2f583fd0895 0x19941b784830815)) (q (w 0xa32603c0b305ce 0x102a604c0f104ae 0x2a0a49ec48b127a 0x1034205861f0052) (w 0x8342ce4a838166 0x306e0f181729817 0x178260ec5a10a99 0x194a321c6430c82)))) (q (q (q (w 0x15ac4d54c1f8b42 0x14422a9c5e90aa6 0x195446947538ea6 0x3086256862e9357) (w 0x308e101820d0b75 0x2662599c5c11665 0x30962da85bb03ce 0x2bd2613c2bd0c3d)) (q (w 0x1442214af58292 0x3d456c4c29809a 0x2e00b800b09b2 0x30ae2f683331359) (w 0x30b630284c50c71 0xcaa617c83b0c75 0x131c4414c318d82 0x2092619c0b3098a))) (q (q (w 0xf7c0074c3584a2 0x176c2114c3787ca 0x13fc1c484fc9873 0x26d605989b49877) (w 0x19a2333c0b30ccd 0x2cc16546698166 0xb9e05982e68597 0x19c2494c0b31251)) (q (w 0x2cc34f46718166 0x1a8605986a08d3f 0x19ba4a5c0b31295 0x2cc34b466f8166) (w 0x220e05988828d2f 0x732542c0b31509 0x2cc52d41cd8166 0x1e059800694b7)))))) (q (q (q (q (q (w 0x2bca3dac0b30f69 0x2cc4fc4af38166 0x2a605980a893f3 0x1c425efc0b317bd) (w 0x2cc5f547118166 0x2f960598be497d7 0x1bba059c0b317e1 0xaec45e4bf181b2)) (q (w 0x16442ca87ee987b 0x3106359830e987f 0x310e33886930329 0x1d5c622c6c30db5) (w 0x31265c387ce988f 0x220a625c6710d3d 0x19da11cca490472 0x1a2233bc06d0cce))) (q (q (w 0x84626c1710ce2 0x26aa0d4c8fd0352 0x130427e4c4f8bc6 0x12ec23f84fc98a3) (w 0x178c2f287f498a7 0x3c00a870c98ab 0xdba62bc7e10032 0xb545424c5985ce)) (q (w 0x14ea62dc2f305ee 0x63c62ec28d0b8e 0x4bc099813098bf 0x4ce1cb8352825f) (w 0xc441ce8039005a 0x7f40fd813098c3 0x250e0b2894298c7 0x123634c86d70919)))) (q (q (q (w 0x99413380271899 0x18e41d685b498cb 0xcf42a74c678b22 0x1b1a634c5ed0336) (w 0x1662635c4bf0976 0xe642874c6d840e 0x93c5e74c6f8746 0x15a42b7862a979f)) (q (w 0x31ce243840c98e3 0x11f424386311001 0x15a45e84c758ad2 0x31de3e18bd18ada) (w 0x152263cc0c510f9 0x15ac63dc54b00ba 0x1af41954c7d8ada 0x63c1444c7f8d8e))) (q (q (w 0x3944224c81849e 0x15b42b488cc9907 0x32160688104919b 0x14ac643c30b0821) (w 0x1fe42ab88cc9913 0x63c3b84c8b8ee2 0x303c3e94c8b9916 0x323e2b58b7c991b)) (q (w 0x30b420580291191 0x1e942af83ed1092 0x114c5454c918b16 0x1454289847d1922) (w 0x15cc1e384b9075a 0x17fc4f185bb0c72 0xddc64788050b16 0x1fe42ab838106fa))))) (q (q (q (q (w 0x14a21bbc7c30ee2 0xdf62b68569062e 0x220a1c0c4590a29 0x63c4664c918aea) (w 0x324e0c7866a919b 0x178c3254c9581de 0x63c0d74c97900a 0x2c561918b149933)) (q (w 0x23ca64dc637051d 0x31da479c56d0ad2 0x2b9264ec0ef103e 0x3145ad4c9f8bd6) (w 0x12c4944ca18206 0xf4c2dd4ca38d8e 0x3bc46f8c76994b 0x32a62f4864a994f))) (q (q (w 0x2efa655c3230a99 0x1ac0d74cad81de 0x30c61738c30995f 0x329a658c8151001) (w 0x31f40cf4ca78646 0x1f4c653854898fb 0x329e2b5856d16da 0x74c2928be30a45)) (q (w 0x152a5f1c56d0ad2 0xac413f4c7d98fa 0x16c02b82a89967 0x13040778ac480af) (w 0x15a42b7862880b7 0x32de0a682f4996b 0x9e24b0c9610511 0x285449a4cb9849a)))) (q (q (q (w 0x194a65dc0ef142b 0xb4c16d88050bd2 0xe265ec56b0ade 0x32c265fc4a507ee) (w 0x15a42b782b10576 0x33060b588c69963 0x1f0c661c0d10f4d 0x33042924cc58616)) (q (w 0x1042663c56d0ad2 0x18bc185847d01a2 0x32c440087c30a46 0x15bc66382b10576) (w 0x2012663c56d0ad2 0x135c3294ae595ca 0xa3a664c56b0ade 0xb6c5724ccb885a))) (q (q (w 0x2b962b5856f05a6 0x331c666c8f30f11 0xb6c2f58804998f 0x17ac5bf4ae595ca) (w 0x205a5bfc56b0ade 0x137c3244ccf829a 0xacc15c86a099a3 0x3356243893a99a7)) (q (w 0x231266bc929153d 0x220a528c18f14a2 0x336e15a8cd9857a 0x26e619380f31371) (w 0x7640e98cc70495 0x3376343894a998f 0x337e30084830c35 0x2df2670c4df0ca5))))))) (q (q (q (q (q (q (w 0x9e25bec56b05a6 0x12e44b04ce38ba6 0x2944665896099cb 0x992665c18f05b6) (w 0x163c4414ce782d6 0x15b42b4852499d3 0x140c48187e099d7 0x178c4d585f50972)) (q (w 0x15a4314847d0ad6 0x179463e45038ade 0x31f625687e09357 0x201416d8a6518e1) (w 0x31f2281c8010a06 0x20043148503029a 0x26aa281c5690ade 0x7662b681d90ad6))) (q (q (w 0x15bc16982db192d 0x213c3e949ab8ad6 0x26ac66a8bcf0f86 0x213e28182910f12) (w 0x2f84253845b15b9 0x209c13387c3018a 0xa443c482bb049e 0x213e281884f0fc2)) (q (w 0x334256ec23f196d 0x31f62b5856f0bc6 0x1f8463e8b511009 0x1dc40ec87ed15ba) (w 0x1fe428189ab109e 0x213e2ff861c8a07 0x179c4028a110fa5 0x140c4f949ab8bc6)))) (q (q (q (w 0x13043e94a118fc2 0x178c2f384fd100a 0x15bc31485f708fa 0x31f60a685030ad2) (w 0x31f440089ab0bed 0x1fe42b686130fda 0x140e50885030ad6 0x13044d5c2db0c7d)) (q (w 0x15ac30987ed0b16 0x195440287f90ada 0x2846281865b0fc2 0x31f650888770fa5) (w 0x1dc264bc23f0ee1 0x1f843fc829115ba 0x201416d8c7d0cb6 0x1032668c5030caa))) (q (q (w 0x13f425c844507d6 0x394158862f08fa 0x344127881704ce 0x15a42b78cd10f12) (w 0x31f42f985f1029a 0x196c3f08bd10f86 0x284650887d30a06 0x31f617888f3192d)) (q (w 0x102a64bcbcd0fd9 0x121c22b87d307da 0x148c18588410f86 0x15b450888010ad2) (w 0x19643f085e30bf2 0x117c32f4cd18a06 0x17e46688a110a06 0xb6c41a87f899db))))) (q (q (q (q (w 0x17fc67685e50fda 0x28444008cd1100a 0x8fc2ab88cc99a3 0x1fb466882910ee2) (w 0x1fe42b6856b15fa 0x1e2466a8c76919b 0x200432c87e1119a 0x26d2466c5031422)) (q (w 0xaec4634ced8902 0xa440ec8c9699df 0x20146688a111002 0x325a0ecc7f9119a) (w 0x7645f181b30a96 0x233440287f919d6 0x28444008cd10be2 0x7662b6856b0a06))) (q (q (w 0x2bca281c16b04d5 0x284606688cd818e 0x61a5f1c7b51295 0x22c3574c97806e) (w 0x992053c0a719a3 0x9541444ceb84a2 0x1364226850e99e3 0x120c5474cf3894e)) (q (w 0x33de33786f499eb 0x19405180a705cd 0x331c3d2806100d2 0x14a41be8cc4814f) (w 0xac41668789030e 0x15a42b781d31842 0xb5c53d4cc58ada 0x331c5138cc499f3)))) (q (q (q (w 0x1c8c3f083e7028e 0x114c2a24cc58292 0xeac599842e8a8b 0x15bc1668c209667) (w 0x15bc6104cfb8ad2 0x331417b82b10ad2 0x1fe43b8823f0fc2 0xdbc2418c76998b)) (q (w 0x1a8430f861d0722 0x18e416e82eb0b22 0x1e942af8a61103a 0x33f63fc85ff1242) (w 0xad46198b6f0fa5 0x15cc2c9863705e2 0x157c2b585bd0b76 0x17fc490823f0f4a))) (q (q (w 0x7643fe87f90ab6 0x34062d789f099ff 0x11f445e861b05d6 0x12e467f83c70a26) (w 0x1fe40a385ff19fa 0xb4c1c0837699fb 0x21945a884b9078e 0x33f43f6858b134e)) (q (w 0x8fc0ec87fd028e 0x238c2ff87f90ee2 0x8fc66288010cba 0x1fe43b887e10c66) (w 0xa6c4f8437783b2 0x4040d843819106 0x1f4c185816b112a 0x15ac5b685230a4a)))))) (q (q (q (q (q (w 0x2c22662c56d0ad2 0x1a14014810101a2 0x220c3378a8f08d6 0xf52584c7a50abe) (w 0x16442dd4cfd80d6 0xe242464cff875a 0x341606486649a07 0x1164683c3e70a1d)) (q (w 0x342e67d87889a13 0xb7428086a11145 0xac40f68c7505ae 0xbdc33082f5141e) (w 0x18cc3d2855f029a 0x31d60ec87f909e2 0x102c20680cf1191 0x16bc31c85c10c0a))) (q (q (w 0x157c27d83cd0792 0x24a22d7c7f90f4a 0x31d2686c94b031a 0x1fe43b88377047e) (w 0x11f43308cb49a1f 0x764278863309fa 0x146a688c801029a 0x1f4c4008d138966)) (q (w 0x343c3e18d110982 0x1ed40834d0f86ee 0x1b1c0a88a27014e 0x331450780d51146) (w 0x1fb466387a50abe 0xf1c2db859113c6 0x16f41e98723079a 0x1fe40ec87fd0ab6)))) (q (q (q (w 0x1fb2053c7f9047e 0x15ac2da858b16de 0x7643fe87f90ab6 0x16cc67c88829a2b) (w 0x345e3e98d15079a 0x34664f18a4d0fd9 0x345a68acd150fa5 0x1f4c68c822f046e)) (q (w 0x12e425e84c30982 0x343c05387c31a22 0x156c1bb87a50abe 0x7643fe87f90ee2) (w 0x8bc2d88380814f 0x16bc25e84c318ea 0x1e942af8487117a 0x31dc3fc85730aea))) (q (q (w 0x265414d8cd8845f 0x319c3d2855f103a 0x186c30e84890902 0x17fc3fc855b045e) (w 0x345211bc1d90ffa 0x186c11b84c109e6 0xddc05385ff045e 0x8fc17840a78ee2)) (q (w 0xac464782d3045f 0x1dc43fc865718e2 0x323211bc0a7100a 0x33143f643778bd6) (w 0x332416982f51916 0x20141bb8c0f0fa6 0x1fe43b8855b014e 0x1dc411f81d90ffa))))) (q (q (q (q (w 0x302460343778ff2 0x32640c7832700d2 0x157c2f487ed126a 0xa3a1c0c3ed0f4a) (w 0x15d40778b091846 0x18642dd83b50ae6 0x156c16982f1056a 0x7643fe87710ff2)) (q (w 0xe0432982d305ea 0x15ac2b785bb076a 0x156c2b980a7100a 0x7643fe87f90ee2) (w 0x40451f45af8972 0x186415a88491612 0x194c16982f505e2 0x15bc2d783ad0702))) (q (q (w 0x15d405388050ad6 0x1fe43b8855b0ae6 0xddc25c81d90ffa 0x1fb21c0c2371002) (w 0x1f4c2f58c8b0e1e 0x29c402856b0702 0xe063fc8771047e 0xb4c2b5856f19c1)) (q (w 0x16c60c78bbe8b5f 0x16bc2f487ed01de 0x1f4c2f58cc88b5f 0x2cf22d7c2d30b5e) (w 0x1e24387c4a701c2 0x16bc4cac2f11962 0x1f0c05388050ee2 0x2b441be4a3f8702)))) (q (q (q (w 0xdf63b885e90fda 0xdf432982d31329 0x15ac2b78a3f0972 0x29c40283810f86) (w 0x1ff43fc87710ab6 0x1fe43b8823f03b2 0x29c2d7880486fb 0x1f0a1c0c7e10ee2)) (q (w 0xaec3c4870f06ee 0x8dc400838105e2 0x1fe43b8823f0fc2 0x170c490894a86ef) (w 0x194604828d1252 0x3264077818f00d2 0x17a43e987ed05aa 0xb4c10886530bd6))) (q (q (w 0x1e942af856b0ade 0xddc25c80a7100a 0xdf43b8855b0b6e 0x1fe43f082371002) (w 0x186a1c0c1d90ffa 0x1f0a2d7c60108ca 0x1b8c387869d1176 0xbc415d84cb0f12)) (q (w 0x16bc05387a50abe 0x156c2db83b50b7a 0x8dc400837d0ee2 0xddc0ec87fd0ff2) (w 0x1fe411f83810fc2 0x327c3e942378ee2 0x13fc24088a286ef 0x154c3f6437d89fa)))))))) (q (q (q (q (q (q (q (w 0x2efc1918189031e 0x1d440e980ef086a 0x29c402856d03ba 0x15bc16983770ee2) (w 0xdde05388050ad6 0x3a41c0c0ed05cd 0x8dc1bb8cb6932b 0x8440f5869e86ef)) (q (w 0x954451853b0b7a 0xa3433882e70b8e 0x1a403281ab1812 0x12ec0778c99031e) (w 0x17ac2f487d30fda 0x15ac2b782d30ca6 0x29c40287a50abe 0x1ff411b87710ab6))) (q (q (w 0xddc25c87f903b2 0x1dc411f8237196e 0xae468540a78ff2 0x201432b8b7c846f) (w 0x20fc3f0837785b6 0x28fe2528cb48ee3 0x30823b8c7711001 0x15a42b782f10562)) (q (w 0x1f843b887d315ca 0xddc41f47719002 0x195c5bf43779002 0x20ec023819495a3) (w 0x162c34b868f12c2 0x157c31e863f14c2 0x8cc11d80a70342 0x2b444028ae50ff2)))) (q (q (q (w 0x2df60f288829613 0x1dc41bb8b090fa5 0x1f4a1bbc8010fc2 0x2c2664e877195ca) (w 0x1fe44138c7d0f11 0x2dfc15d8ccc96ff 0x9342f04b7f814e 0xfdc4c380e50516)) (q (w 0x14a24c3c56d0ade 0x2dfc3e14c2182fa 0x17ac26b8987930e 0xaf411d82f096ff) (w 0x2dfe5bf880498eb 0x1f4c1bb87e1103a 0x1fb21bbcb09193a 0x15b42b5855516da))) (q (q (w 0x13fa3fec1d90ffa 0x79c2da4b6d9146 0x322e185889498fb 0xfcc1e4801f14b5) (w 0x13fc61d8103020e 0x10d4218804b09fa 0x1e942af8bbf029a 0x323607783770ff2)) (q (w 0x329a647c16b1289 0x19e44a54c9f8bda 0x32343b84ca780da 0xbcc23e8c16991b) (w 0x15a42b7814d09fa 0x305e646880106ee 0x1e22646cc9f0fd9 0x1f0c23e8a33121e))))) (q (q (q (q (w 0x2c240a6896f09fa 0x305c1bb8c9d0fa6 0x2c260688d0a86ef 0x1b6e36186db0921) (w 0x1b6a60bc4590a1d 0x21241d88c9d871a 0x2c2446f846b112a 0x20041bb87a50abe)) (q (w 0x342a64fc0ef0fc2 0x195c40282db179e 0x200464f87c3147e 0xbbc6614a3f8fc2) (w 0xe241c8838d0b7a 0x8ec119869e85df 0x1a642c88cff14f6 0xbbc24886d70dba))) (q (q (w 0x11ac3fc87a50abe 0x33ec3c48b0906ee 0x20ba177c7e11002 0x11c01582370566) (w 0xa2414588fd04ce 0x104467d85c90f12 0xb6c50482ef081a 0x201458487a50abe)) (q (w 0x200451f87d315a2 0x93c0d442ef8fc2 0xbd411b8cfb0f12 0x39c3d282db05e6) (w 0x2c24081810901d6 0x1f4c56882ef100a 0x8de3f08801147e 0x364357806f15b5)))) (q (q (q (w 0x51c0a487230246 0xbca091c0a7198e 0x107c158812305b6 0x11341fb862f197e) (w 0x201411b87c3094a 0x15bc51f87d315a2 0x48e3f088010ad2 0x32406780451251)) (q (w 0x3bc4198935020e 0x1e942af83ed18d6 0x289c668423786ee 0x1ec50181510146) (w 0x18bc23e8501078e 0x15a42b78c190e46 0xbcc15880a7198e 0xbbe0a687f915ca))) (q (q (w 0x205c08480470351 0x1e24068824f11e2 0xbd4504823b05de 0x1ba411b87d315ca) (w 0x20043fc87a5029a 0x10c49641a98246 0x1b211bc0ef008a 0x157c177cc6b0cf2)) (q (w 0xddc05381a10f4a 0xb343174679803e 0x15bc1e6850108fa 0x8dc33c46af8ad2) (w 0x3bc08181071832 0x48c0a686af0ade 0x293a33cc7f91002 0x17ac2f0824d0a82)))))) (q (q (q (q (q (w 0xbcc1588c710cc2 0x12e42b6856f15ca 0xfdc0a684f106ee 0x19e43e9854183b2) (w 0x48c40081a90f86 0x62414a81be8cf3 0x93c083828d00c2 0x29c66387d301de)) (q (w 0x15043c4814d03b2 0x48c0d487c30cf2 0x22543e941239002 0x1ff43e1830b01a2) (w 0x23cc5e885230f12 0x15b42b481230353 0x144a091c0a70ff2 0x328c147454187ce))) (q (q (w 0x17fc16d84c5127a 0xfb409187a50abe 0x3241bb83b101de 0x157c5ff4679819e) (w 0xc2c61046af8f4a 0x15b42b48465151e 0x2fda391c377014e 0x1b8c49e86690b86)) (q (w 0x1e9433c84cb0d5e 0xfb449a83b10246 0x1c8c06780c906ee 0x436150810c8cf3) (w 0xb9c5048257015e 0x8dc011836f0d06 0x22544248bef0916 0x3bc49a83b10cf2)))) (q (q (q (w 0xfb41bb87a50abe 0x1e243e981230e46 0x19e634b868e8543 0x164c025819504aa) (w 0x2d444f8828f0516 0x17fc16d89211976 0x48c05381a10abe 0xbb42dd47238ff2)) (q (w 0xeb41d883b51976 0x1f0e1c485bc8f13 0x15cc17582ed0c42 0x1ff616982f285db) (w 0x1fb41d883b5133d 0x1abe25c8cbd0d5e 0x2faa150c2a118ed 0x1fb435781930c02))) (q (q (w 0xa3465e82ed018e 0x2f3c39187890e76 0x157c15d824f01de 0x1f4c1bb84b90f4a) (w 0xbb615087f90246 0x15cc30d83890b69 0xaec67381b88d5f 0x41c0c48061052a)) (q (w 0xbb412780ef051a 0x331c3e982a104c2 0xa860ec8123014e 0xddc25c85ed130d) (w 0x2dfa176cae50246 0x2b9417687ed16a2 0xa843f087f90246 0xbb633c81948543))))) (q (q (q (q (w 0x1dc233cc6af1105 0x3232391c3770982 0x13043e9872316a2 0x1fe409182a106ee) (w 0xb4c331864e8e47 0x13c430b84b90ad6 0x76439188050246 0x19e23b8c3770542)) (q (w 0x1fb429b81911242 0xc8c12a81890aa6 0x32ec41d828b051e 0x12fc25d80ef0ee2) (w 0x157c0ee875103a6 0xa841bb87a50ada 0x1c8c40287f90246 0x17ac331864883a7))) (q (q (w 0x1c8c40281d30fa6 0xddc25c856b0ade 0x48c15084f10c2e 0xb5c34f412383b2) (w 0x6a409141d385ba 0x1fe4053856d0ad2 0x48e4dd8834814f 0x9920d4c3ed1279)) (q (w 0x16fc29d41d983c6 0xa862c589a703bb 0x24a21bbc4891555 0x2e0c4a5455f81e6) (w 0x15ae0c989b88ad3 0xbc447881a304c9 0x121c30f41a3849e 0x15be0f685bc8adb)))) (q (q (q (w 0x41233cc0d31251 0x6ba391c06501da 0xcac3a8c0450096 0xed41d685ba8ee3) (w 0x1e560a487948f13 0x10ca3d2c6570f51 0x265417387d3864e 0xc3c2328a8e8fc3)) (q (w 0x14ea3f6c6b706de 0xa3416d85c70b36 0x1f840c78705051e 0x11a42e547f981de) (w 0x10bc1d989be88d3 0xd9c2484801898e 0xb9c3a8843286cf 0x180430f4491932a))) (q (q (w 0xb644fc47518906 0x40c4ca8b40900b 0xfb420684f5097e 0x10cc02581ac91e7) (w 0x1992496c0ed00ca 0xbec332493d81d2 0xd524dcc0e9130f 0x23243ef872107ce)) (q (w 0x184034806b09ea 0x41408183230762 0xbec1c680ef0866 0x1034207846b0616) (w 0x1402390cc0f07da 0x26ee5a0840b070e 0x12441738c1b1259 0x14d42e544918d16))))))) (q (q (q (q (q (q (w 0xa3c0c68c30925b 0x132c51fc2db1996 0x303c21983b108ca 0x3bc5b884910dda) (w 0x98439080cf0192 0xb6c31d4aab87da 0x2b962b3856315a3 0x158c2da87f91861)) (q (w 0x2d042798a6f0392 0x12443a08aab09ea 0x98439080cf0192 0x3bc21983b116e2) (w 0x1fb23a0cc0f07da 0x1fe626587ed86c2 0x10cc1d88b71147d 0xdb43f64a3f87da))) (q (q (w 0x10cc1d88a3f0996 0x2dc424886ed181e 0x1c8406780c901de 0xc3a3f6c3ed04c2) (w 0x1fb40a68501070e 0x3bc5b884910d6e 0x98439080cf0192 0x1c861f687410816)) (q (w 0x6b60d68c1b035d 0x19923a0c38d0cc9 0x8c46447ed8046 0x28fe21981050762) (w 0x13d4555c0230211 0xfb4207840d11e6 0x11ac0778a3e91e7 0xe343b78763181e)))) (q (q (q (w 0x2c261f6840d081e 0x11ac51f4b718e42 0x1034207838d103e 0x2e0e0778b7f87da) (w 0x1de428e85e9158d 0xfc19384c50eda 0x1dbc3b186651192 0xa3a332c3b10646)) (q (w 0xb6c5e8cc2f0a6e 0x19a461886e30996 0x17a43bc4beb8762 0xa3c28e8ac705b6) (w 0xfc193804b0eda 0x1d8c332836117d6 0xfb42198323103e 0x306e12185bc8ccb))) (q (q (w 0x2dc406480cf0cc9 0x132a332c72101de 0xb9c02588ad915a 0x1d8c361836f0dce) (w 0x119421983b10ede 0x541ef83c49843 0x1bbc0ef85890126 0x43c08880890b6a)) (q (w 0x4ac09887730226 0x291c0c2818302a6 0xe241c88777059a 0x11f461083850916) (w 0x17bc3b586650816 0x32406780c50e5e 0xc8c40f84b916e2 0x1c841f680ef0866))))) (q (q (q (q (w 0x26ec1b74089814e 0x41c02282e70ccb 0x1d8c044814d0976 0x2dc406480cf0ede) (w 0x207c1f684330762 0x2bfa044c72101de 0x28fa390c5610ace 0xbec39187871372)) (q (w 0x159412985ca9373 0x4145bf87ed0ace 0xbec391893c9377 0x11ac39189b91376) (w 0x1034207838d05f6 0x1c8e607808907da 0x332c147818d0655 0xec407786c105b6))) (q (q (w 0x1fe249ec3ed126a 0x24f437687870ef6 0x1dec24889350762 0x1fe61f680c901a2) (w 0x131c2ff81a906dd 0x1fe4607493d898a 0x2fba391c7230112 0x1c8e39180cf00d2)) (q (w 0xe1c3fcc14d0a01 0x12441b78b410816 0x1e1c47980cf0192 0x12ec25f83ed0ef6) (w 0x12463918089181e 0x34420684f51741 0xfb43918c0f0922 0x1d840688b088923)))) (q (q (q (w 0x2daa044c0890922 0xb9445347238cae 0x15324dcc5e90b42 0x1afc0ad49bb954a) (w 0x6aa0adc32b0b96 0xc3a51fc20902e6 0x27ea552c6890d6a 0x17f44394b09847e)) (q (w 0x29c600f8a7096d7 0x2dc600f80270361 0x2e862b385650b95 0x30860b682b904d5) (w 0x20be127816d105d 0x103a02fc08b00bd 0x1b1a3a0c40d0e82 0x33aa638c48b0906))) (q (q (w 0xd741b34c77856e 0x32362e1861a86cf 0x1f8a64fc24f1741 0xac42814ca38cae) (w 0x1b6c1c887c29963 0x2ba3e1c78908ca 0x7e446440af81e2 0x148a65ec029196b)) (q (w 0x16845bb4cbf8baa 0x3c45034cc38bd2 0x33162c08186940f 0x16f2663c5890a99) (w 0x63c1954cc9847e 0x171c480864e999b 0x63c29f853d0b12 0x77e05381de99a3)))))) (q (q (q (q (q (w 0xb1a339c0a70ce5 0x29c4a842c7814e 0x236e05388da92a3 0x27da162c0a70589) (w 0x29c00749f7814e 0x560538014801f 0x29fa00cc0a70031 0x29c1524a7f814e)) (q (w 0x14260538508854b 0x2fa2285c0a70a15 0x29c5494be9814e 0x30de0538c369527) (w 0xcaa053c0a71285 0xa0c2e549438d7e 0x336651787fe8507 0x1c5a670c1eb02e5))) (q (q (w 0xec45ff4ceb801e 0x33fe16c869e99f7 0x6ba248c1a10921 0x6437f4d0b8082) (w 0xf6c5f4800f1a1f 0xf6c5124d1187c2 0x543854d1587c2 0x10ca68bc00f0032)) (q (w 0x2cc43c84d198646 0x346e1278bf69663 0x1ba44644d1d97ca 0x33ae00a8cea9a3f) (w 0x2b3c13f4d218032 0x14ac2ee85711a47 0x3496205830b0a4e 0x349e00780190ddd)))) (q (q (q (w 0x2d9e06282cd16cd 0x77a694c07b06ad 0x16044374d2b85ca 0x34761f68d1c9a5b) (w 0x1ed408382371251 0x3cc5294d2f8192 0xb6450382f51252 0x34ce52a869e9a63)) (q (w 0xe1c27b8d2f18d5 0x34ce51c8d329a5f 0x102c0148a431a5d 0x290e42487f907da) (w 0xf2697cd311a65 0xaec3104d3180fa 0x1884175883a9a67 0xfb4205838f0352))) (q (q (w 0x34d62e182649077 0x30c269bc1f917fd 0x28e411b8a83100a 0x20161f68433184e) (w 0x3bc08382370fd9 0x34e61d889349507 0xb6429a86a102bd 0x2ac5038c090b96)) (q (w 0x1b943708d2e8157 0xa407784cb1076 0xfb4205836106ba 0x20ee1f68d3882bf) (w 0xa3c02589f91861 0x2ac402810705d6 0x1d4461380ef0866 0x290c41d8bff08da))))) (q (q (q (q (w 0xfb4205802903f2 0x290c0af8a391092 0xd52055c84903f2 0x5243948d1100f6) (w 0x7e469b84631506 0x290c3f3840b0616 0xec419188490192 0x2ac2488777126a)) (q (w 0xc9c5f5415f87da 0x5f4293851d0fe6 0x24d4077815f06c2 0xa405587770192) (w 0xfb4424840b0616 0x57e0fc8a430922 0x201600780151a1d 0x27e615982b90d3d))) (q (q (w 0x2ac541c0d10f1d 0x2ae1f6815f081a 0x5c20afc0d10f05 0xb345c74aa5954a) (w 0xc2c20680c502fa 0x22405583ed0816 0x59c0b1827c971f 0x343e172864e984f)) (q (w 0x1e2a589c17d1625 0x343c1634d2f81a2 0xd3c2da88a10b12 0x54c2888513078e) (w 0x15c469784ad0cae 0x22425c88790c52 0x195c30585ef052a 0x2cc4521815f095a)))) (q (q (q (w 0x2ac1f68b8f081a 0x17a41728c1e8113 0x16d4119859c8157 0x290e4ac8ab4869f) (w 0x296a598c2c710bd 0x2e3e0678107046e 0x121c23281f901de 0x22425f848509ea)) (q (w 0x307c0fc88f2983f 0x7e441d8bfe983f 0x20ee044848b08ca 0x1f84404834f0f85) (w 0x132c37386ed0d9a 0x119436d83890722 0xe3420780cf0192 0x20ec49b83b10db6))) (q (q (w 0x7e4044846507da 0x3243f0859c869f 0x103c3668207019e 0x1b9c37685b50f86) (w 0x1b6c2658389071a 0x328c49b85710762 0xfb4166888b0c5e 0x307c044846508fa)) (q (w 0xd3c0fc860b0c2e 0x5f45dc434f983e 0x121c2458bfe8d9b 0x24dc1d8808908ca) (w 0x12145c788f29077 0xec4077846509ea 0x54c3c148f3926e 0x2243bd883b11e6)))))))))) (q (q (q (q (w 0x23cc12187c2971f 0x1e2c1f38715183f 0x1e0c32b8b8f0a26 0x12e441d878f11e6) (w 0xd3c3bd808908fa 0x2cc632b8b30869f 0x20ea5c7c063020d 0x328e04484870f36)) (q (w 0x24a4503810d015d 0x3474134840f0056 0x1a0c1f68d1b049e 0x7e46358b41015f) (w 0x22423284bf090a 0x4440ef410d869e 0xb1c098812b0102 0x1bb45f2840e8d07))) (q (q (w 0x11945ff84cb071a 0x1b7c05786d88ddb 0x346c23286ed06ce 0x4340fc80af87da) (w 0x4361a780891946 0x20ea1b3c68502e1 0x22405786d983f2 0xd3c0fc810d09e2)) (q (w 0x4361c6840e815f 0x1b8c380803f0cd1 0x1f43db84cb021e 0x1cac0ab81310256) (w 0x1e44166880b183e 0x31406780c901a2 0x24dc3f483b11706 0x224232847d11e6)))) (w 0x2bc36c88110f6e 0x89981e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,25389877416323669033009156),(5,1040455223477985427),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(28,990910679573217413),(43,9371945897974813687943),(45,8523620439),(47,7305658333200229924999),(68,4649124500410815144021),(75,68010157747887788702957702),(83,1040433780048076967),(84,2150190453584290749503065928286212),(85,1148555359436914863),(89,17614035677211269466238532514847277060),(106,46731995906053),(134,418881500093194260),(138,8117414171976418877580),(139,1126021967399051411),(145,38387564232378275183771710),(146,66800826099900788803485832),(151,1004423675800354956),(153,8154433770812364849288),(157,628941247698974383220416757902),(172,81917173448740),(173,36876001003375281740070918),(174,1067471872701530248),(175,1008905279020638229),(176,1017932276800454792),(184,1315075283132653572),(185,1315079681447600132),(195,810742502202318980),(202,10847144907794660253702),(207,95668787273862),(209,34088887427113),(212,563017029469773901),(214,88255421988844984502124548),(230,37480611392548597437677612),(233,1819524075560099884),(236,270245118056210477),(238,554003234286264358),(239,102266259734690),(250,779213455983067284),(252,67),(261,3355828239),(263,118761551667348),(267,68009752131199995640807559),(270,1121523314164293758),(271,113260906021007),(273,572025879736934494),(279,62126568210473),(283,5838544903),(284,18611342099260499994968268333337944110),(303,12081062043),(311,16913375373),(321,549493036112404519),(336,4685981958661636603942),(338,77380587633858430155210914),(340,9371945884229978734734),(341,139654017376430),(342,1108009767241474203),(354,1139514621721690274),(355,139100905914530),(357,262468981064678267941168398340),(371,1842008532686258180),(374,262474118076930293647676858374),(375,144295842390971137499199861702962712723460),(380,80273342496835),(384,1121518367436087446),(385,887298196832829572),(386,896305396087570564),(387,950348591616016516),(388,124804368744580),(391,178125984538628),(404,1468220762757849094),(405,1468229558850871302),(415,1035945575865442438),(431,508967238012370985),(434,68723033915428),(435,1747420847360221188),(437,15101255815),(439,15053020595190753755202),(441,923326993851793540),(443,563003284902903825),(444,932334193106534532),(446,1010196855158174857030877593632),(447,986377388634980484),(448,15089828501747421822980),(449,119860593524899),(461,8302025743848535875744),(462,972894631594926228),(464,108313439240333),(513,981902380739747986),(539,6308945987),(541,9335160511064610136211),(545,999917878962077846),(548,140202229817479),(564,441403896880578610),(565,52232909922324),(571,9224322400842373619866),(582,262472305979671137239970709570),(584,544992735355641897),(614,15053110669932885622862),(631,15168348324),(641,90713736257556),(644,1121523315976626344),(645,136904701567144),(653,14765711573),(671,495453140528185385),(672,9445746397716004733073),(673,9076874571584802177199),(674,1013430876867526816),(678,130857387475110),(680,1148557009912176828),(681,631419243840446821342454792354),(687,14647106643978392584196),(692,32038674249289998237212676),(693,57181517570055),(694,563017030140862524),(695,4169432579004164341805),(700,1639378441600868396),(701,1639371844329504812),(702,1639378441399271468),(705,1017926228882333860),(707,138554371571884),(716,13503521126143398363182),(717,13503584177088541343790),(718,13503584176538181550126),(723,139654017630414),(724,139654017630382),(725,131407076245678),(726,139654017433774),(727,68726725271643),(728,463922444504473622),(772,14905536733288342437946),(777,1121527164602957921),(801,9482775003198496850098),(807,1153061708313116862),(808,131401304367238),(818,8275485590897981956027835883208736),(819,1751936540138848260),(820,1769950938648330244),(821,3557081110),(822,508960090515693600),(823,1751958533056086060),(824,1823994134176776196),(825,9298280533713791295624),(826,1017903684128817244),(827,19948751844240868136501252),(828,119989023840511190087385094),(829,3318025),(830,3350793),(831,468430992672604201),(833,76472675441733133845823633),(835,3252517),(837,3350821),(838,3186983),(840,3252519),(842,3350823),(843,1769972931565568044),(844,14352044320389790793794),(845,4169464113549619372064),(846,14499618272979467206722),(847,1819512527466643500),(848,1842030525603495980),(852,3219773),(854,3350845),(855,4612235519711716900941),(856,6510272532),(857,3252549),(858,3318085),(860,3187015),(862,3252551),(863,3318087),(865,14794766178158820032578),(866,14942340130748496445506),(867,14610298737421724516418),(868,124809670992077),(869,3187039),(870,127006747828393),(874,3318097),(877,307041169819187842248950251586),(878,3318109),(880,3318111),(884,508960089911697440),(885,80273342496875),(887,756685010740740136),(888,954843394345042004),(891,3285357),(892,2990417),(895,1134987379439861884),(896,1143994578694602878),(899,80273342496880),(900,963850593599782998),(901,1035908187637710950),(902,1008886589873487968),(903,15101239477),(904,2150098844208105591415719610859524),(907,810728206269186100),(912,8389484597),(913,140204712927413),(918,1153061709319676092),(920,9445872495206566863053),(922,8228220748206714683528),(923,1117012568181407864),(925,4026966036),(926,1013422626436186257),(928,25692699230087530059710468),(930,1153061705090981983),(932,7674633757517434462344),(934,9261373532570748764310),(936,68725584339004),(937,9445746396616225054880),(939,12839492372788973043793),(942,69825498677335),(946,828761848581095571),(952,98531291680769657035685929),(958,1035926878865449012),(964,508963938873499696),(970,7583809553),(972,508963935249268753),(974,9261305965378909757502),(975,7969885260333301702821),(976,12683968544),(978,9408979023552627589310),(979,382843355748802580),(980,9445881522749001416894),(982,752191854459879465),(984,1116972980930379896),(986,218257487486980),(988,69825498669118),(993,2515298597342057203464388349542448),(1001,463918595878076423),(1008,123616465476733269268643844),(1014,2804215883863232159750),(1020,6510313552),(1022,12818284576),(1024,572025877991931983),(1026,1135026966690889852),(1033,463924093772251215),(1034,1139548160517644476),(1035,46732801212438),(1036,101167217877125),(1037,846777897163497605),(1038,69827377741886),(1039,51682885672982),(1040,563009333223923780),(1041,69825297276990),(1042,46733271146546),(1043,5704745013),(1044,9408812373322977894598),(1045,468430990793293846),(1046,972895731307806868),(1047,21103644531929143125007023640412209156),(1048,123709488226454),(1049,5838733332),(1050,572024230469492798),(1051,846776247694729364),(1052,1153061708313116883),(1054,1013432525396541492),(1055,6308945982),(1056,136905708183736),(1057,1130524467246309524),(1058,4161183766),(1059,1153061709319864540),(1060,50583374045204),(1061,9408839395470833500310),(1062,6936791021115222950025),(1063,69827377856572),(1064,972894631594459269),(1065,118211795656837),(1066,1148557009912430812),(1067,71334740735372763992096820),(1068,1121531561642467497),(1069,977380083239649332),(1070,12950091770787864870978),(1071,1153061709319733436),(1072,1148557009912512728),(1073,67707815459380807133347936),(1074,4464621033075656753200),(1075,1108012517094514854),(1076,127008023158934),(1077,572017632124526614),(1078,1013428677710069965),(1079,1153061709319864508),(1080,122060287959175),(1081,8523825246),(1082,1153058408301502633),(1083,16711868600),(1084,1148557008301686972),(1085,1112492474403037332),(1086,3557064724),(1087,5132068656567198261872026636910624),(1088,136905774579798),(1089,262470492037476332793191841836),(1090,103366442524819),(1091,968383332164452484),(1092,1013430876867567764),(1093,1153060609606779061),(1094,12818186272),(1095,1139529467276443796),(1096,120960776315013),(1097,118761014739080),(1098,47834460618772),(1099,1108004270019068039),(1100,1153061709319676085),(1101,8117526762519073726612),(1102,140204713124024),(1103,1153058410314768553),(1104,101166412488840),(1105,123314603042287727034376258),(1106,9335052421375286984858),(1107,9445881522749001547966),(1108,7822234720708013883476),(1109,1153060609606820021),(1110,105784551419033652878950422),(1111,1139529467276443853),(1112,118761551708308),(1113,62126568054816),(1114,69826572001312),(1115,1062973763048087634),(1116,10805018672),(1117,68725181653069),(1118,69827377725500),(1119,124258841370820),(1120,15168315597),(1121,1108005919353659542),(1122,8523235366),(1123,4026966052),(1124,32039854985043497856811012),(1125,13540387581146570522690),(1126,17614360195764928003663795611616059396),(1127,8302034753247350726816),(1128,12818104342),(1129,9445881522749001547998),(1130,572010484829143110),(1131,846779546632364201),(1132,5570347030),(1133,138553633374404),(1134,9298226478423836270728),(1135,47834460635158),(1136,124256693624996),(1137,8523218976),(1138,1126021967399051474),(1139,16980336855),(1140,6510051376),(1141,139103389196484),(1142,139103389196452),(1143,9335160511064274591891),(1144,4161183782),(1146,69827377856604),(1147,8523259942),(1148,54431530385428),(1149,9335160511064878760114),(1150,46732801359908),(1151,90713266470932),(1152,12818202662),(1153,6510329948),(1154,68725987065941),(1155,46734814650404),(1156,1153060609606910157),(1157,136904701649080),(1158,6510067772),(1159,68725986803765),(1160,68723637919776),(1161,140754200477909),(1162,11207688214),(1163,11207893054),(1164,68723033899040),(1165,563012079385387040),(1166,1148555905367113890),(1167,69825498636358),(1168,68727664943149),(1169,62128917299217),(1170,563017579896676372),(1171,8389304373),(1172,1787965337157812228),(1173,8338491338346522386452),(1174,4501469469831491633191),(1175,999903583431557270),(1176,572010484829167686),(1177,22542136033297),(1178,5839142982),(1179,5839167558),(1180,9408947481861890392214),(1181,68725651447861),(1182,1010197460063806521014512951362),(1183,81919790981188),(1184,124259109470341),(1185,1824013929413140486),(1186,5704687652),(1187,67623992074260),(1188,6641584539998488272936),(1189,1783483730447679532),(1190,495453140528119846),(1191,563009333223923732),(1192,103915996954786),(1193,563000536661000252),(1194,1157562001888608368),(1195,77380587498732848476881044),(1196,140202498285778),(1197,846776246755033139),(1198,1139548159443697837),(1199,139103388934308),(1200,69825297104934),(1201,999919526551404686),(1202,13355376725),(1203,5839044646),(1204,53332153114677),(1205,108308070047826),(1206,122602056810528),(1207,563003286044188704),(1208,139103322153170),(1209,9408965512754617868478),(1210,62126433837088),(1211,2147549191),(1212,29139205685253),(1213,990895282853150867),(1214,563000534983155732),(1215,120960776315090),(1216,9371909852130196578344),(1217,999887088206897294),(1218,81919790981202),(1219,342311506039324676),(1220,563017031214342189),(1221,311992929939422362203222278210),(1222,1135011022027194523),(1223,563003285440167968),(1224,508960090381090833),(1225,101167217918085),(1226,1842020080779714564),(1227,136905708282040),(1228,37480722203628425615786028),(1229,140754200477921),(1230,140754200355041),(1231,4058752127208035762198),(1232,124258572869796),(1233,15168282788),(1234,139102651064468),(1235,572024230469492830),(1236,136904701427878),(1237,8523726942),(1238,9076811514592278274246),(1239,9076770979995400183955),(1240,1148557008301613246),(1241,140754200355000),(1242,314470321470415540720478142508),(1243,1148555356550946997),(1244,1153061709319823535),(1245,8523287566048020906046),(1246,9445872500154570481824),(1247,69827377872990),(1248,76473265944736015861588117),(1249,9445746394417134698656),(1250,9445746396066469306528),(1251,136904701575352),(1252,1108012517093335079),(1253,1126004373065261234),(1254,972891882009985093),(1255,1035944471051493460),(1256,1108012517093875847),(1257,1022420481855627428),(1258,140203236073607),(1259,1022418282630906004),(1260,9408852906269715513494),(1261,127008761372838),(1262,936845490254913671),(1263,1040450275138142343),(1264,9408852906269715611798),(1265,4685981960860727042096),(1266,9408965512753543889007),(1267,9664077865),(1268,1071978770998018193),(1269,1139534415213011092),(1270,972891332321771656),(1271,135255904018630),(1272,69827377872958),(1273,140754200305848),(1274,77380661420849020723937302),(1275,77380661402821424854696098),(1276,1819512527668027438),(1277,62129588469808),(1278,140204444491960),(1279,968371786755506323),(1280,118761551691974),(1281,14429888659),(1282,77380661434351023514378446),(1283,5838979091),(1284,507923),(1285,81919321194564),(1286,53332421550148),(1287,572010485097603104),(1288,2150190453584585937947240675246101),(1289,4161085457),(1290,47833453936662),(1291,1153060607593251003),(1292,68727060406304),(1293,631425591586668718407550746814),(1294,1148536666665402575),(1295,1117015317564457080),(1296,8523227183),(1297,27490542338055),(1298,1144034165945630846),(1299,936845490254913669),(1300,572019282063188035),(1301,138554371711148),(1302,16912310332),(1303,8389484636),(1304,1013428677710069908),(1305,120960709206197),(1306,15101239444),(1307,972895730905170070),(1308,8389361723),(1309,9408965508355497582782),(1310,9150521906049252991096),(1311,5922721114836959459402475278508036),(1312,69827176046639),(1313,9408830384972439847024),(1314,8523702334),(1315,9150431836806961201300),(1316,277330608654923736974124138512),(1317,4132476041012858945552),(1318,127008492937429),(1319,1108007568553975958),(1320,572014334193483817),(1321,3288719382),(1322,68725651120160),(1323,3837386691975785865248),(1324,1135029716073300092),(1325,20605184100368234123130393486312914948),(1326,8523702366),(1327,69825297104955),(1328,8523595835),(1329,572025879535558743),(1330,12684083232),(1331,12819341344),(1332,572024229395554336),(1333,69827377455136),(1334,108312969494662),(1335,2751725575),(1336,468396903785209861),(1337,631425591586668726653887955134),(1338,225202523840102409),(1339,990910129817288885),(1340,972895727079120967),(1341,69826370846779),(1342,1153060607593439420),(1343,8043748802220791185540),(1344,1116968032187777040),(1345,1135006070466060309),(1346,1819512527466668073),(1347,9335169511114757439652),(1348,69822209974304),(1349,981902380337037398),(1350,9408947493957323702462),(1351,50583642480708),(1352,1139547059999326328),(1353,9335115471767049961634),(1354,131400163344478),(1355,999917878961037335),(1356,1040450275608494216),(1357,1130538762374013094),(1358,122408425186410819356295234),(1359,119688342092277903713206338),(1360,1004420928631717972),(1361,1121517267924459668),(1362,2804215871770080878596),(1363,139102651064525),(1364,1148557009912430780),(1365,37935298805765),(1366,103366442524835),(1367,1130504673687797908),(1368,9076798001593969074199),(1369,74357461301979076122427542),(1370,119860593524848),(1371,7859209291242790887558),(1372,118761014304901),(1373,68722698330144),(1374,1108004270019068111),(1375,972891882010058887),(1376,972891332254245000),(1377,5132058759699407531524040141357188),(1378,8523595798),(1379,9076838540037124849798),(1380,8265114235804377546888),(1381,118761216065669),(1382,7969952822025031950483),(1383,103912238317660),(1384,8523825262),(1385,77380661420849021262217422),(1386,15839584469),(1387,1153060609606459485),(1388,69823657410009289765077124),(1389,6493974569610130817159),(1390,62128917037097),(1391,139654017458350),(1392,9076798003793396162710),(1393,549493036985049138),(1394,1040491),(1395,1468220762757849127),(1396,200665972908036),(1397,4132561606656395673604),(1398,277331515423093440838376136765),(1399,6912622639),(1400,56628204453895),(1401,2150190453584585924434242635448324),(1402,4026900497),(1403,1148538315999994054),(1404,9150242661430939549736),(1405,9187586565073077551230),(1406,1148554810150936802),(1407,68727664902197),(1408,9445746397715736682656),(1409,1153045214162182304),(1410,1035950524204638342),(1411,619044376919506660841263349906),(1412,62129588469801),(1413,13154680941),(1414,4169450606599229276177),(1415,572019281996005438),(1416,118761685311583),(1417,882806694182461588),(1418,107761266991175),(1419,16577495204),(1420,9445881521099733712991),(1421,140754468642997),(1422,626464158657640977000998150292),(1423,15839584452),(1424,15503040581),(1425,1040400239574032444),(1426,9076770979996407218326),(1427,815243901531111464),(1428,120960776315028),(1429,136903963353236),(1430,7859128219301800099880),(1431,136905171460193),(1432,9408979012007419560098),(1433,4685981953163004616783),(1434,62128917037073),(1435,136905708200120),(1436,1148557009912316094),(1437,123709823819986),(1438,123709823819924),(1439,563003285842878496),(1440,123314344747336099095494722),(1441,950367285595668612),(1442,53330340872209),(1443,1126036811544150194),(1444,9335065929974743187652),(1445,68725986992195),(1446,6509740052),(1447,67076786634805),(1448,572025879736934462),(1449,1148557009039925468),(1450,9445881507354093682848),(1451,1013431976714764496),(1452,1148557009039925461),(1453,120960574963860),(1454,81919455436868),(1455,8302034753247350751377),(1456,140203236540623),(1457,17114652879),(1458,62125964107808),(1459,1139511872942579733),(1460,10000015382),(1461,16845365342),(1462,1010193228122421062065237540896),(1463,15973802199),(1464,468400752277233669),(1465,8302025743848535490655),(1466,990910679572709523),(1467,9408979023553500029150),(1468,9224385468831423414426),(1469,1139548160517439581),(1470,2150158270771006118243477641109550),(1471,3911101603527679721492),(1472,1040450275608395912),(1473,477429394961874964),(1474,140754468692149),(1475,15503892644),(1476,15839436964),(1477,8523317296),(1478,1013431976446263501),(1479,17593662578695),(1480,1139510223473770644),(1481,7969930297429825036421),(1482,118761551200403),(1483,139102516822164),(1484,1153060609539711157),(1485,17181909207),(1486,9076770979996205965462),(1487,9445746396616224669841),(1488,7181320242),(1489,140754200355032),(1490,77380587629357580984950932),(1491,5839044627),(1492,8523849822),(1493,8523235350),(1494,14966317181),(1495,8523259926),(1496,8302007727800557535380),(1497,17114800353),(1498,9445881507353825247377),(1499,9076798002144061571207),(1500,15503753380),(1501,1121518367436087431),(1502,8523538485),(1503,51682885287958),(1504,981901280825409620),(1505,9076798001593970114695),(1506,9372022468515938549896),(1507,1139547611433017560),(1508,1153045214564942040),(1509,69827176570983),(1510,69827377897575),(1511,5838979125),(1512,572013782290120726),(1513,69827377766487),(1514,138554371571901),(1515,972894631460708550),(1516,4094124070),(1517,1148548762367180998),(1518,468430989384081446),(1519,314468809833471633322033012780),(1520,1153058410315129045),(1521,32038969451239472898433028),(1523,563003285440069692),(1524,123709689569415),(1525,1947346557761475259188461386645508),(1526,69825498636373),(1527,5838635016),(1528,7859069662060277170216),(1529,563000534513369133),(1530,16040902799),(1531,47834259144711),(1532,572010484829167638),(1533,563003285574426644),(1534,51682885648403),(1535,311992929976338370547801489474),(1536,121504558719036),(1537,9408839397120100843670),(1538,22542136016913),(1539,20771337580031890127038055711911231492),(1540,5838782483),(1541,13503584176538181550119),(1542,950360688592978068),(1543,6308946005),(1544,139103388999853),(1545,14430150804),(1546,14295916708),(1547,8302034753247149424800),(1548,9335178463333262827537),(1549,508966138500743185),(1550,1148544911861473446),(1552,29140078370836),(1553,508963937866604583),(1554,2515298598550982996049172416266306),(1555,101167217795220),(1556,999917878961578119),(1557,1040455223679320279),(1558,69826371084375),(1559,69826370846742),(1560,30830486412040401280090116),(1561,2576128491667288936085707345477676),(1562,46733271195701),(1563,1013429776952729733),(1564,1022438075987951764),(1565,53332622811168),(1566,69827377725493),(1567,126452360929359),(1568,218258158952452),(1569,252559716987521837668862312452),(1570,12876304794493026664514),(1571,2515281262251981731508037960171586),(1572,963887429252333654),(1573,262463237744553761983627837444),(1574,19948899517284195091136516),(1575,1148557009912447198),(1576,572010485164728352),(1577,436899197473169440),(1578,136905774579814),(1579,1008926177124515936),(1580,262470492037476332790507159556),(1581,1819512527600820256),(1582,495453140527923222),(1583,495453140527947798),(1584,7969952822025636069509),(1585,1067474069577007252),(1586,163426221028544491710826299398),(1587,4686022496006420889679),(1588,1040455773166313607),(1589,119687567288493311217205314),(1590,13503521126143398363185),(1591,8744770122914773704864),(1592,119688268305299409180672066),(1593,563003285440184340),(1594,68727060545581),(1595,68723436593188),(1596,9999654948),(1597,1108016365720846471),(1598,4169459613797343174701),(1599,262474119257666047147430658054),(1600,56629010014249),(1601,10133946421),(1602,46732801130504),(1603,108308070047764),(1604,1062939678187626516),(1605,108307734503444),(1606,68726725247027),(1607,11073658933),(1608,20771479616327491572077834781940203566),(1609,56628405936150),(1610,56630687735849),(1611,810742502202318997),(1612,468430989316923400),(1613,572018181947047958),(1614,307041169819187842248950194242),(1615,7181320245),(1616,990909030102990870),(1618,4169459613798484017169),(1619,2150079032935904588249800676261892),(1620,9445881521099197178046),(1621,130857387212871),(1622,6308945958),(1623,468400752277372945),(1624,103914922221588),(1625,815249400095998013),(1626,3911115110478942609412),(1627,6510067760),(1628,846777897163456563),(1629,5839044670),(1630,3911115110478942609429),(1631,16846258372),(1632,11073454133),(1633,9408979015306290380975),(1634,9335119953376042066052),(1635,127006881923183),(1636,508966138500743209),(1637,572014334193623081),(1638,12027628455864977121286),(1639,53332018634774),(1640,77380661294670157846200361),(1641,1842030525804879918),(1642,68725986992181),(1643,2576128492272046993798198600974340),(1644,16912310364),(1645,309517049676330112222436499502),(1646,1319612968828518444),(1647,68726725238869),(1648,1315111018065862660),(1649,1112492474403037348),(1650,122604069830694),(1651,90713736257586),(1652,18777597050402363529304283675741339692),(1653,8043708269822869651508),(1654,21104030009139818081447655068085469228),(1655,8389042212),(1656,4161232934),(1657,1013428127954239648),(1658,68725584339012),(1659,1643872141999194156),(1660,8523726907),(1661,311992929976338370547667230786),(1662,101553310987325458780332041),(1663,1819512527802286124),(1664,4686036006805369921598),(1665,262472305979671137240172052546),(1666,25692477882694733395968004),(1667,8302034753247350358161),(1668,8302034753247149031569),(1669,3837138962656239214599),(1670,2150098843603384418182525842767876),(1671,1153061708313116847),(1672,1135030815786934396),(1673,16980304085),(1674,1144038015041675390),(1675,1035947774888738918),(1676,109407246106646),(1677,47834259169287),(1679,18777495616067495370434126861096452100),(1680,981897982156111924),(1681,54710461117123921894539356),(1682,54709944536219617390665810),(1683,8043708269822064246824),(1684,972886384317898897),(1685,1148522920823586978),(1686,1153061709319471277),(1687,98963563388949),(1688,7231862348606625349765),(1689,68726725247029),(1690,67623992074276),(1692,52232641462351)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596744,get4 s2596744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d02057c3bf0c91 0x91c163434f8056 0xf8c04180a50262 0x1b66162862c8c93) (w 0x149236fc39906a9 0x13b462b46ed8bba 0xd3c134483b89ca 0x1340dc48f3881e)) (q (w 0xd3e1a7826a97cb 0x313260fc0151a4d 0x23ca626c02b0572 0x8cc17a4ca381e2) (w 0x93c6514d1d85b2 0xfb421780490f6e 0x8240ca4ca3903e 0x34de6048a071a4f))) (q (q (w 0x30ec4ca83ab06dd 0x3ec06784ff141e 0x4fa69dc2fd0982 0x20ca69ec14100a6) (w 0x7e45c14d3f828e 0x102c11d87c29a83 0x1c1449e830d0b32 0x1a5434e86690d2e)) (q (w 0x95402581950d1e 0xa2c1478537041a 0xc361f68433185e 0x8340ca89430d25) (w 0x18fc4b083b30a6e 0x10bc024849105b6 0x836044881f07da 0x166606480cf05cd)))) (q (q (q (w 0x131426084910619 0xb6c50381f9098e 0x18ea044c0ef0112 0x66c0de430d8b26) (w 0x226044820c8e0b 0xbc2106c1eb04c9 0x164c2db47c39482 0x250e0f48170927b)) (q (w 0x2b94044496184ce 0x132c36586ce9a87 0x16d412184f307aa 0xda42b087f713f6) (w 0x21242b1836d06c6 0x1b2e062883686c7 0x41411b802317d5 0xac424386cb081e))) (q (q (w 0xdb42b0861d0c36 0x1e1c49b80ef0f46 0x95c12684910ede 0x15941f685670b96) (w 0x3145c8436d8112 0x350c1b687ff06c6 0xfb42b385cb049a 0x1dbc3c3817d0aca)) (q (w 0xd8e60780890922 0x15942b383ed169d 0x152a044c3630112 0xc2c1aa43638556) (w 0x14ac137803c86db 0x1b2e1218ca48923 0xfb440f8d3b085d 0x20de5fa81408f47))))) (q (q (q (q (w 0x217a4fdc085024d 0x5e44af485f8caa 0x2fae02680f8969f 0x26da652c49b0e6d) (w 0x2a6a4dbc1df123a 0x6642f480ab0b42 0x34e669c8bfe9537 0x34ee1f382491479)) (q (w 0x1c9a6a1c4e50e6d 0x161c2954d458486 0x144428983e10696 0x19745d484b902a6) (w 0x6e26a3c617101e 0x88410d814317d6 0x1764055865317ea 0x5f43b2827d0ba6))) (q (q (w 0x34f43d84beb85ca 0x2fac06b80dd023e 0x25440a982e509be 0xb246a3811f8eb2) (w 0x2fae3f2817d084e 0x1a442d5852d0329 0x784441894b0752 0x2f940a14d3d936e)) (q (w 0x194c69e80930436 0x6240a9880f09be 0xb4c16d82d505b2 0x1ec401f828b051a) (w 0x206c06b824d0bb2 0x2fac1408ce304f2 0x68423e848b0906 0x1f940be875903f2)))) (q (q (q (w 0x22f4407481b8112 0x47e213811f0562 0x206c08f89850501 0x2243f2817d07da) (w 0xb94539411f81de 0x9f44a885d30bb2 0x13f406284b90502 0x2fe4407814d081a)) (q (w 0x185c0be875907da 0x47c077848709e2 0x2eac407411f8112 0xb3413c8879049a) (w 0x224406817d095a 0x29ce2c081de9037 0x20341668b690501 0x5f440d87e50112))) (q (q (w 0x257c0ef481b8112 0x47c077881a97cb 0x235c4e98be4823f 0x6f40e08215058a) (w 0x153240dc17d1142 0x12c61848a18436 0x1c16039870491af 0x2f962f18655113d)) (q (w 0xa0412c817503bd 0x2d025f5c95104f6 0xc9421a4d3d8fc2 0x43c0a04d49897e) (w 0x14941898bd49a97 0x173c67185271a9b 0x19ca6a7c17d132e 0x2c4c4eb8d51869a)))))) (q (q (q (q (q (w 0x1b326a9c5f902fa 0x32426a8c51d1aa2 0x174c6a94c918ae6 0x32e26a9c17d04fa) (w 0x6240cb828d12a2 0x3743868073037a 0x1ac43a380ef01ae 0x354c0628d4f02fa)) (q (w 0x196c4f94cb9823e 0x1c3406b87649aa7 0x2c4c3b283029aab 0x35c3804765984e) (w 0x35543b280ef17f2 0x2f9403980791aa6 0x47e08f8cb91036 0x62589cd531a9d))) (q (q (w 0x1c5265cc49b0956 0x306e1e383e71836 0xb6c4e38b510f09 0x117c3c88d4f8f16) (w 0x1e3c044878d13fa 0x347c2054d57823e 0x13f406784bf0f16 0x347e0a68c73167e)) (q (w 0x1e3c6ab8783090e 0x355e08f81f907da 0x22408f878d1aa6 0x356e16d8b0e9ab3) (w 0x1e0c44e8bed0f21 0x2243c68d571ab2 0xebc2db411f823e 0x318c3764d578b7a)))) (q (q (q (w 0x351c164815304fe 0x5244194d598c66 0x2b7c2a687f09abb 0x1ec4289819100ae) (w 0x73c0f081530d42 0x351c1b780d701ba 0x18cc2638d590cba 0x122c23e861703f2)) (q (w 0x34e40c484b90906 0xfb4147828b04aa 0x1f940be80ef03f2 0x120c24580890522) (w 0x15c16d8d3880af 0x120c24581f907da 0x8ac54081ba80af 0x68417982f10292))) (q (q (w 0x3bc02b881e9a73 0x9346598d3880af 0x32ce147828b0312 0x3bc1f6898502fa) (w 0x96c69d4d398522 0x1d244a889b704fe 0x6843938a8107ce 0x19c269dc1530eb2)) (q (w 0x52450c869f171e 0x31406480cf1a76 0x201c206880f0fca 0xb5416c808907da) (w 0x7e402b8d3905b6 0x224148817d01de 0xe3c2ee8d2280af 0x102c18588c90a4e))))) (q (q (q (q (w 0x13f406280cf097e 0x5342438b3f18e6 0x5f40fc83ed00ae 0x4c412383a080af) (w 0x2be40a981970376 0x149c0ef831b0f62 0x177412c825b12be 0x31416684ad04fe)) (q (w 0xe860be87590342 0x131c36d838d1129 0x20341668879101e 0x119423e80890fca) (w 0x22440687e50742 0x20341d08c0f1092 0x2d32691c0890fca 0x2a6c3f887d30b32))) (q (q (w 0x2d043178581136e 0x3bc3ac83ed08fa 0x22425f84b90c16 0x5f40778cb28fa7) (w 0xb3460787d3130a 0x2fe4407880d07da 0x1f4e04480ef1a46 0x13b44c2c5a50ca5)) (q (w 0x174c2ef89590e6e 0x32cc5b4827e9967 0x18bc2c0857f136e 0x2243ac847d059a) (w 0x32ca5b4c60b01de 0x257c29289b70c46 0x174c2ee87a911da 0x1d6406282cd04fe)))) (q (q (q (w 0x12e45a68cb38c16 0x1f4c1698b6909fa 0x348c5fc814d101e 0x3bc0be8057101a) (w 0x22408f81f90522 0x137c5d4879080af 0x1c541f3850f0972 0x1c523e9c1470292)) (q (w 0x24a428783e7171e 0x11f42638c7102a6 0x12e406780c908be 0x178c32c85f496d3) (w 0x2ea45b4810298e3 0x117c3e98c710f22 0x2243c6878301de 0x2ecc3c847d388fa))) (q (q (w 0x8941634b6985b6 0x15c460d850c9a47 0x207c31484b90f16 0x3bc22f85f50b9a) (w 0x1f4c3c7865b08fa 0x15c3c6878303f2 0x89459847d38112 0x14dc6184c1b895a)) (q (w 0xa3c49a863b0096 0x131c1f680c9019e 0x10342ff80ef103e 0x12b45e44d3987da) (w 0x1e3c6a3c65b1a77 0x1e4440f84b91a72 0x3bc0fc845f18e2 0x22402b878d0f06))))))) (q (q (q (q (q (q (w 0x1e343c18b690fa6 0x1e3a3e9c0570112 0x1e442f1848710c2 0x1e3407787d317f2) (w 0x18b269cc08900ae 0x1e3c2f9860b14ca 0x53423e84871a72 0x1e343e98bf90f22)) (q (w 0x15c044811f01de 0x29961f68d1e823f 0x1f4c02b811f03f2 0x26c09c81269a3f) (w 0x264438a807b02a2 0x2aa40f881fd0f16 0x53439980c5058e 0xb944fb840d05ca))) (q (q (w 0x347c3c786551672 0xfb408f84fd0972 0x1e442f1814d0e66 0x1e3407787d317f2) (w 0x207a04dc0570112 0x121c3c78b390972 0x2ce4532878e823f 0xb4c08f84fd0972)) (q (w 0x2fe40a687910136 0x15c3c680ef0fa6 0x2dda02bc08903f2 0x329204dc59f0bd2) (w 0x136c39b41398956 0x13b46a147d389a2 0x126c65c8cea94cb 0x12642548d20994b)))) (q (q (q (w 0x1f0e16e87c299d7 0x251e15d894715fd 0x10ba49ec2331279 0xcfa68fc3570646) (w 0xcfe1ab835b076e 0x34e60a18bf50ca5 0x350e0bf831b0a55 0x23860bc88e10375)) (q (w 0x236a6acc3e10e6d 0xac3d34d5f8bb6 0x358e15d873a9ac3 0x207c14683b111ad) (w 0x99a46bc3ed0866 0x93c15d826102be 0x359e0c4828c9acb 0x35a61e3822b0b75))) (q (q (w 0x220a6b5c5911105 0x15ea6b6c48b0906 0x52c4c84cf799ee 0x24be171892e9323) (w 0xbda6b7c57115fd 0x2f226b8c1490486 0xbac4194d7389be 0x3444138bcf1aeb)) (q (w 0x1f9a02bc0571aef 0xc9462c4d7992d2 0x64c6254c59864e 0x35f61918cc69af7) (w 0xc464c4851191 0x35fe479840f081a 0x1fc26c0c0910145 0xae40b84cc7998e))))) (q (q (q (q (w 0x23226c1c26704d2 0x91c0ef40018002 0x327420648c98492 0x185c1f68c9d881e) (w 0x99c62688fc9b0b 0x3a43f64c4d81a2 0xe343d7810901da 0x3440a6840f081a)) (q (w 0x90c5864d8787da 0x192625a8648961b 0x2cc267fc2d519fd 0xd3c3d34b31895a) (w 0xc4c65f8628869f 0x361c6674cbf8afe 0x15046ae8726999f 0x12b43f281530972))) (q (q (w 0x357660780d10fca 0x23ca6c3c30b1771 0x5ac6c34d8983f2 0x93c1f68d889b0f) (w 0x36265fc80f101e6 0x2c5a69dc45f1a75 0xb1c316479f8f3e 0x97c0878b069b17)) (q (w 0x17546458526960f 0xac44a2862d02d6 0x1fa406884ad104e 0xb4c5e74d8d92d2) (w 0x207c25c864d1b1f 0x184a6c8c60b0bc6 0x12142064613952a 0x20be0b7882e952b)))) (q (q (q (w 0x168c1e083c30551 0x89c09d89a88553 0x4ee2d68221044a 0x182c32583c10f51) (w 0x4ee154813a844f 0x3012325c14b1265 0x69408249338296 0x3bc127828d128a)) (q (w 0x3bc6c841a581a2 0x34826c8c779180b 0x13043d14d9388de 0x365e1ee83549b2b) (w 0x27da6ccc18f051d 0x1ea417282c51a5a 0x36764e581de9b37 0x1e1a6cfc1f3030d))) (q (q (w 0x3cc2184c9f993e 0x148c66285269b43 0xc6c0c28526998b 0x369602c854e9b47) (w 0x369e3bc855b1015 0x1d826d4c5a10a95 0x1fba6d5c78b0ab6 0x2ee26d6c76d0ab6)) (q (w 0x153a6d7c31b02fe 0xcbc2a64db186c6 0x11f431188b69b67 0x1cdc1ee8a3c916f) (w 0x4c4089810f0106 0x94c3a04db58256 0x156c3aa4db783f2 0x25144a188269b73)))))) (q (q (q (q (q (w 0x7e464f8b829287 0x361c43e4c9f87da 0x3940a24d87912a 0x77c0538da89b77) (w 0xc4c4754da98bd2 0x36f6250862c91d7 0x35f26dfc009030d 0xb5c4da4d7d8312)) (q (w 0x34aa6e0c63d0c72 0x12b443c4d2b85c6 0x1ff60a387fc9b87 0x2720fec1fd024d) (w 0x17f43094dc587ba 0x16ac45346138baa 0xf6c26e850c914f 0x27410c824a9b8f))) (q (q (w 0x5240844dc9814a 0x27e26e6c06b1b97 0x164c6b54dcf8ce2 0x3746149889c9ad7) (w 0x8044414dd39016 0x28946eac1df0752 0x18c4306860f0b02 0xac415c82b30c5a)) (q (w 0x1d7c3db880305ee 0x182c3d0862c9baf 0x11f42428cbf1bae 0x375e0a68c531206) (w 0x804539c60f14e5 0xac44fc862d0c62 0x11f424286c505ee 0x1d7c3db88031092)))) (q (q (q (w 0x12fc0a68c53047e 0x374c11f8dd71ba2 0x27cc44e87e89ba3 0x103a44ecdd10526) (w 0x12ec6bf840d0002 0x200c1278ca3097e 0x196c32a87e90f6e 0x2422000c3ed113a)) (q (w 0x5b4132489d8afe 0x606880009213 0x43bc86551b21 0x184c6e087ee8003) (w 0xac415c862d0bfa 0x314c3d5834f0f56 0xfb4481848508fa 0x53408180e901da))) (q (q (w 0x30fc5ef4ca38982 0x297430986390c7a 0xac415c862d0bfa 0x11f4242823f05ee) (w 0x5344818ca318a6 0x3202309c1f90982 0x375460f463d85b6 0x18c4306860f0b02)) (q (w 0xac415c82b30c5a 0x32fc1a7872f0ede 0x11f424280ed01d2 0x534481810318a6) (w 0x184c0fc84c107da 0x184e14989f2869f 0x131c3ef879b1b09 0x131464e49f3898a))))) (q (q (q (q (w 0x1e6c3ef8c0f098e 0xd3c30b83ed0c26 0x20bc132434f8002 0xd3e068834e97bf) (w 0x1d04185801d1989 0x3c43ee851d081e 0xb6c40f8da11902 0x27cc3cd876b07da)) (q (w 0xd3c068865b1b12 0x364c31640018002 0xac459c82270aa2 0x182c65b82f705a6) (w 0x8fc1a7c14d0bc6 0x43b087910f16 0x1d044cd87828e83 0x1d0600087910bc6))) (q (q (w 0x20f24f9c065020d 0x1e0a61fc511137a 0x33ac61f46138c26 0x2fb43094c3f9606) (w 0x16da309c0010e82 0x2fb43c1474183da 0x184c32a87910cb6 0x26e416340018002)) (q (w 0x94444146138c5a 0x18b4539863098a7 0x89c4534a73858e 0x328e11989f8914f) (w 0x33a265fc4ad14e5 0x20c1d34ce98b1a 0x15fc18984b507c6 0x1f9432b8d5c99d7)))) (q (q (q (w 0x1c9c1588b449abb 0x2a442bf8ceb0c5e 0x2a4630584ed14ca 0x43c681a50ee9) (w 0x30423c8402834b 0x100e2298c2a8183 0x2c2223cc4e11805 0x54c6794b098ab6)) (q (w 0xb2e17f82ca968b 0x326217fc55513c5 0x17b455949e38ab2 0x300e17e8c309567) (w 0x26da3f6c2fd0fd9 0x309c5f549b792a2 0x309e17e8c7e97d7 0x3242154c59f0551))) (q (q (w 0xbf462c4c2b8ac2 0x31662b18ce89863 0x34da5eec19117b9 0x1ec3244005800a) (w 0x2cce1d68b328c93 0x32ca63fc1511b69 0xb2c6034c919672 0x235e0fc88d6980f)) (q (w 0x2c72659c2cd1109 0xb3407082810966 0x1fb602287ec963b 0x2672589c2911625) (w 0x330c152499d8cb6 0x34fc28b4cc38f52 0x33a62568b851a2a 0x33a2679c6b10fd1)))))))) (q (q (q (q (q (q (q (w 0x33a6679865b08be 0x212269bc4b91b35 0x33a432a860b15ae 0x16409d4ad78002) (w 0xcbc4f489a9158e 0x4f209dc51d0bca 0xcdc04589a900b2 0x1284089811706fe)) (q (w 0x54409d8c570c1a 0x4ee4ce874719d6 0x284c40f871d0972 0x109c4ce851d1b46) (w 0x3bc5fc82db0c66 0x33a66cc87dc933b 0x35fe0778bf905b6 0x2e626c2c3e706b1))) (q (q (w 0x26746bf8b998cb6 0x34ea4cec00115ae 0x207c3b584b90cb6 0x2b5c4ce80ef17f2) (w 0x2b5e6c68790933b 0x19543c889690fd1 0x1e0c60287e89a77 0x2b5a602cd3b0d62)) (q (w 0x3016602865b1766 0x30fa69dcb4f03bd 0x1e0c32d845f1a7e 0x30140778bf9177a) (w 0xa446a98cf2980b 0x33ce4ce8c0517ca 0x355269fc33106a9 0x354c40d807300f2)))) (q (q (q (w 0x33cc0778bf90522 0x360a4cec99d180a 0x44c5834c058d0a 0x1f944ce8cce960f) (w 0x2ef44074ccf933a 0x333c2788d5d133a 0x18ba667c99d0f1a 0x33ac6a24cf38baa)) (q (w 0x300a548ca651522 0x22826a2c5910b16 0x92c19b88a1833a 0x14746d18c110f62) (w 0x354c6cc87f09aa7 0x1c9c1f38885147a 0xb6c3ba82971426 0x203c1668bf90fca))) (q (q (w 0x284e4ce80ef199e 0x1ec401f832b1269 0x77c12c827f01ae 0x36bc3798c110d72) (w 0x1d643f8855d0a3a 0x28f22aec17d0342 0x16e41158c7f01ae 0xe241c8855d0b16)) (q (w 0x21241f387490db6 0x5243938a81095a 0x68402b8833028e 0x131440382cd1426) (w 0x2fe43f28c0f098e 0x1fec1f6861701de 0x26744078ccf0f5e 0xf841ed800e80af))))) (q (q (q (q (w 0x13b42cf89e88723 0x46e08d82ae8abb 0x77c39b82e304b2 0x2d8460888eb058a) (w 0x182c3ac851d0156 0x16e60f481cc85c7 0x15c35887230fc9 0x4fa02bc99d199e)) (q (w 0x5bc13446b98226 0x24d43748c308db7 0xcdc0ce89a88de7 0xfb460189348e47) (w 0x12fc53780c9019e 0x12ec3798779181e 0x2fe4401880b181e 0x33c0a680c901de))) (q (q (w 0x52408346f387da 0x368c09d474980d6 0x1d2438e8ce90a3a 0xb6c077881f0972) (w 0x4379876b0fd2 0xa3209dc057084e 0xc6c1ab46f3849a 0x1fec3d180569093)) (q (w 0x4ec3f2880f0982 0x1e8e1c389868277 0x89c1698d37107d 0x2e142f18ab50eaa) (w 0x267632a860b113a 0x13f425c888d1671 0x11f44ce814d047e 0x223632a860b1116)))) (q (q (q (w 0x267632a85e31a6d 0x223609d888d0349 0x222c23e8d3709f9 0x178c0d2860b029a) (w 0x2234397813b0caa 0x26dc5328d0e911b 0xb944c24a138eb2 0x2a44171498589da)) (q (w 0x4ec0d2888d100e 0x9fc0b581aa85c7 0x8fc06280ef0de6 0x1dd43f88557031e) (w 0x2446e246f3900e 0xb343794a658102 0x22341718057034a 0x14742cf8afc85c7))) (q (q (w 0x3bc4ce84308de7 0x1f940d2874707da 0x2e6409dc13b05c6 0x85c39b40018002) (w 0x1d243938ceb18fe 0x1ec40ef8be901de 0x4ac089810f0222 0xb34256875902a6)) (q (w 0xb345238183030a 0x4ec3ba8057018a 0x300a000c1a50002 0x3bc49a828f0096) (w 0x4ee50383ed019e 0x534077811f09f9 0xa74145411f81a2 0x69630b82f3039a)))))) (q (q (q (q (q (w 0xb4c59c84b9023d 0xd3c11d8233034a 0x2fb40778ad71a5e 0x15c0688787029a) (w 0x19546ca8790823f 0x15c0688787023e 0x6962f18860823f 0x47e02b811f02bd)) (q (w 0x34422f8153187d 0x47e08f865b00ae 0x47c1488b6700ad 0x3443c6411f8002) (w 0x1a8210bc11f00ae 0x34ea171c23b0466 0x32442ee825905ca 0x203c0be8a9104fe))) (q (q (w 0x15c06282cd17da 0x201c08f80010eb2 0xe8408f87e5042e 0x47c02b8001042e) (w 0x15542ac87728003 0x1dac2ad87e280af 0x85e6dc872e823f 0xd3e00085ef052d)) (q (w 0xe863b7855b0fed 0x36aa1cdc3db0735 0x2186000808912d2 0x36b410b89b91661) (w 0x195c000808900ae 0x40448861023e 0x21845de8da690c3 0x218600080891b56)))) (q (q (q (w 0x16845ed83370609 0xd3c10b8cb3136e 0x369c28e8da31822 0x22443080571b5a) (w 0x131c09d434f8002 0x303c0778b7f0277 0xe841a781f905b6 0xd3e000808900ae)) (q (w 0x10ba1d0c2b1118d 0x8dc601452f8a5e 0x24d40838861897e 0x33c0a68c0f01de) (w 0x1e8a446c3ed0192 0x24d40838501008a 0xa4064814d01de 0x1e8e1f6840d0816))) (q (q (w 0x77a09dc13b181d 0x18b24cec2c5142e 0x15543c24a178baa 0x1e1c5c14a918f16) (w 0x2ee40b5887d15af 0x22340fc88950616 0x361c3c14b318a5a 0x2a42598cb3102be)) (q (w 0x327a5b3c08912d2 0x45988b6702be 0x7141598c649663 0x2dfe0688d8696cf) (w 0x27da09dc2db0275 0x17a46d481d709be 0x2b5c09d87910cae 0x14745a78b7f0e66))))) (q (q (q (q (w 0x7e4598834f0a5a 0xc3c35a8cfe8277 0xac15c838d140e 0x21f439d840d11e6) (w 0x93c5d08d1b112a 0x4ec54880d107da 0x4ee00081f90112 0xd3c09d8c8b0d99)) (q (w 0x23ce3fb8b8283af 0x1e8c06480cf1a79 0x1fdc3f187ef1026 0x22343ee481387da) (w 0x204e04488130aaa 0x33c46b824d1721 0x14b4446c0c901de 0xd3c09d80c502fa))) (q (q (w 0x1fac5c141d783ae 0x75c0fc88f30aaa 0xa32479c0010112 0x24d429882cd12b6) (w 0x5f41f687ef01de 0xd3c09d88f3018a 0x75e00081d70112 0x5f40eb85551119)) (q (w 0xd3c09d88f3018a 0x9a2000c0010112 0x74c17a413b84a6 0x2f820ebcca30572) (w 0x1cc441e42538cb6 0x12940a385170a22 0x182c32a8612869f 0x20f61ef850e8c27)))) (q (q (q (w 0x223624e84af183d 0x23ce06c83fb111d 0x2a224adc0370849 0x54c6844a89845a) (w 0xbcc65182f495af 0x2e7a5ccc1d31663 0x2440a14b9f88b2 0x5ac5c34bf989ba)) (q (w 0x7ac0f185bc987f 0x1274257873698cb 0x322e2f2825298ff 0x2502648c23b03a5) (w 0x1e7264fc51d02fe 0xbda1b1c5d506c6 0x330a3cec2f31922 0x182c2f4865709be))) (q (q (w 0x1e740e189f89923 0x8c465b479d9732 0x328e12882669733 0x30bc2c48cab1975) (w 0x32ae077891501de 0x1e0c661c4ad1921 0x333e39980ef169a 0x6f2655c2db1955)) (q (w 0xa345f7818900c2 0x3bc127887d02d6 0x33a4667879099d3 0x33a62f782951956) (w 0x1a3c1fa8ba10d2d 0x7a414d81951886 0x1cec1048021046e 0x21f45e7828d17de))))))) (q (q (q (q (q (q (w 0x1a3e07781f9049e 0x247c5df8d7d10d5 0x342606c8716923f 0x93c43e8a750d1d) (w 0x2dcc5624a7581de 0x12b43c8845907ce 0x51c5a68ccf0f06 0x43bf80ef0206)) (q (w 0x29d43b0806b0e2a 0x29d62968ce917de 0x203a562c3df1781 0x1f2a3acc7591922) (w 0x1d64645873f1922 0x184a3acc001095a 0x1ef43a387e90966 0x40778b4d0fca))) (q (q (w 0x9ac0f182f68c27 0x1d643094b738572 0x247a309ca75177a 0x1e0a3acc4c101de) (w 0x1dfc2f28253169a 0x29d407786130f1a 0x179448946138002 0x29d661f887c923f)) (q (w 0x362a645c2b90e75 0x2cf2667c9b90966 0x641814ce9894a 0xc8418e8383002a) (w 0x34be0628b3c9a1f 0x23924f9c0ed13e5 0x2396259860d07f2 0x3143ac8ce90f05)))) (q (q (q (w 0x184c5de80010efe 0x2ce0b680b29a6f 0xfec1fc83830609 0xcbc19b83190622) (w 0x11741ac835b083e 0x27440b283069a77 0xd142ed83fb0a9e 0x34ec20f84250062)) (q (w 0x2f0269dc5e508ba 0x12cc6484d3d9b7a 0x7e412780b29923 0x333e3058cce8167) (w 0x23c3b582470451 0x99434180b30b42 0x51c0a482eb0e3a 0xb5416987470fbe))) (q (q (w 0xa340c48bcf05b2 0x316a059c24f01de 0x8dc3388c4313f2 0xa3416c80b3020e) (w 0x33a43ef87e9179e 0x14b4077824f03f2 0x34dc25980c7019a 0x1ef2059c613018a)) (q (w 0x2cc39f87cb1986 0x373a059cd370002 0x6c40d580650412 0x8dc621426384c6) (w 0x10c443084329987 0x21841f58b9690c3 0x314077814d020e 0x2cc29680c7019a))))) (q (q (q (q (w 0x16140ef4ce98c26 0x98c17b49cb9396 0x3340a6823f05ea 0x41a131c55b018e) (w 0x354e0778237029a 0x8246a982631885 0x3bc1278bcf051a 0x1e4c3e087c70f8a)) (q (w 0x334296800119d2 0x2ce0598613018e 0x98e2cf84ed189d 0x98c16385511a79) (w 0x1954305873f1372 0x34dc0008ce90f96 0xfe45ad40b38166 0x3482131cb631a42))) (q (q (w 0x176c4754b63895e 0x3142598b9704c6 0x1e44000877f0c26 0x2d8a131c0b31a6e) (w 0xc404e4613893a 0xfcc2184035806a 0x2e5e1fa8bfc96c7 0x23c2341c1510d05)) (q (w 0x33225fec2e10316 0x18a428b8571078e 0x8fc121871299d3 0x34f6045809c9a6f) (w 0xe561ca83bb0029 0x2e8a511c0f31445 0xfe420e4d538cb6 0x6fa6aec49d1aab)))) (q (q (q (w 0x3bc3254d7d80f6 0x182c17282a49aff 0x361e6b3854e9b07 0x10726c4c5a1165d) (w 0x325c2114d8b8bae 0x63c4b34c978a52 0x36461ed850c9b1b 0x94a6c9c3e10a19)) (q (w 0x116c5d242538b9a 0x36561c18306974b 0x94e25282530c59 0xf1204dc4db0135) (w 0xc5c64b43c5812a 0x2e5c16f8bde992f 0x20ba5efc24f1446 0x2f7c1328a2314be))) (q (q (w 0x20be52e824f172e 0x11f4511cb6b0c59 0x8442db4a5d89fa 0x1fba52fc9991106) (w 0x362c3164b6b992a 0x362e0c782a097bf 0x1e2a556caad0e65 0x1d5444c8ccf16d6)) (q (w 0x1e2a44cc80b0ee6 0x22642608b1b105e 0x20be15887ab0ee6 0xb6416a823b15e5) (w 0x1db417b80cd018e 0x98c081824f179e 0x3bc3b787630ec2 0x25d441782b11636)))))) (q (q (q (q (q (w 0x20be0a6882f0562 0x297244cc72d1015 0x53441788990982 0x297639687789133) (w 0x11f42db874509f9 0x182c437862d0ae2 0x1e4464a87f48e8b 0xb4c3a28b1b04c6)) (q (w 0x29740a6823f05ea 0x22323a2c899105e 0x36b4316851d16c2 0x156c6d380570c16) (w 0x1d1644c882f0e8a 0x1d1425984c11445 0x32543ee4745905e 0x16dc16985891952))) (q (q (w 0x15c458d878305e2 0x182c158811f108e 0x1dac3f187e9047e 0x325a417c4b30e8a) (w 0x15c431485d50bae 0xb3c13187dd05fe 0x1f8c11f882f1636 0x1f72417c7450ed6)) (q (w 0x12cc417484784c6 0x5ce0108172905f 0x1fa244cc33106ad 0x1cb63a2882f0e5a) (w 0x211a511c58b18bd 0x8fc396857105fe 0x2c6c318876b0fc6 0x1cb641787450966)))) (q (q (q (w 0xbdc179823b19fd 0x289c4ee86ee8e8b 0x3bc218482f82a2 0xf24423cc4707e6) (w 0x185c61d84fd09fe 0x1dcc3b787630002 0x311424949dd829a 0x297603489948927)) (q (w 0xe0621b8b970701 0x1fda5b5c06912f1 0xfd42194c459612 0x3282623c99505ce) (w 0x27a2215c3eb0856 0xc8c34180a30436 0x41c21980c500c2 0x1a0e1ee80910206))) (q (q (w 0x325e1f183dd183d 0x192a650c5db0a51 0x1fdc1b78a4b132a 0xfac6758a429497) (w 0xeac1e5842f0e4a 0x19843fb88470752 0x1cb42f780010c2e 0x11f421b8c3b09e2)) (q (w 0x211a521c4ff09fa 0x290c1e489dd1612 0x13f427f8c3b086e 0x1a0a21bc0010c2e) (w 0x10ac6758c1f01de 0x12e447284b30e5e 0x1dcc60c871302a2 0x10dc21389810c16))))) (q (q (q (q (w 0x8f45b88932908f 0x1b3c28083d71496 0x1fdc3d586990926 0x1c940a88682847b) (w 0x2ad407787550c96 0x2394215823d070a 0x12e400086170966 0x302a11ec4bb097e)) (q (w 0x1c0c0d585b7031e 0x297c36281e903da 0x21fc0fc83cd0536 0x198417a82b10c16) (w 0x8f411f8b0912ea 0x130425f84bb108e 0x1cb42f78617086e 0x2d6a11ec14d09e2))) (q (q (w 0xc1a138c5e104e2 0x9c41fd83f9002a 0x148c5b08da30c46 0x17a45c3826311d6) (w 0x36b418b860b0a3a 0x1cb42f780570cc2 0x85e11e821709e2 0x361a078c0f10abd)) (q (w 0x1d1211ec323085a 0x5c2138c6c513f2 0x31c1734171804e 0xf746c0442b819a) (w 0x10c41f98756885b 0x24b221bc4ff09fa 0x30642cd899f0852 0x12fc25d86090cee)))) (q (q (q (w 0x19c437e86d7086e 0x8dc62186690cce 0x33406382d905aa 0x2d345e78107051a) (w 0x684000861701de 0x182c31981f9042e 0x226a21bc14d049e 0x12cc070855f859a)) (q (w 0x7e45cb80068b37 0x12cc2af4609803e 0x2d34062878b0c97 0x1a6610b843701de) (w 0x54434186491a41 0x1ccc38a84b311ca 0x306400383f50c96 0x7c30484b90d32))) (q (q (w 0x2d3408380c5046e 0x7e410b800101de 0x10de0a684370c16 0x14dc60180cd0d1d) (w 0xbda1d9c04b0766 0x310c57989f903b2 0xa345b382d90ce2 0x7e41278bcf018e)) (q (w 0x1e420ecc0ef029a 0x7c25981d90abe 0x41c0628803046e 0x5340778b4d00b6) (w 0x76610b81a1086e 0x41a21bc17d170d 0x31c16c828d1986 0x93c3478845019a))))))))) (q (q (q (q (q (q (q (q (w 0x157e0fc878501de 0x3145ad83eb1269 0xa345a684b30a62 0x15543c580ef049e) (w 0x85c0d082630abe 0x1a545b6455f83b2 0xb64025819507e6 0x20fc5df84350862)) (q (w 0x14c421a460981de 0x19260778531977e 0x3146cd862504fd 0x13045a6880b0c97) (w 0x14ac2aa86490972 0x3bc2ee8317162e 0x85c0be84ef02d2 0x192c3fa41d983b2))) (q (q (w 0x182425c84c1169a 0x3bc0ec87eb0fde 0x14ac58b85dd02d2 0x5f40d0831709de) (w 0x85c0be8b87042e 0x98a0ecc1f90abe 0x5340ec4217886e 0x13f461d849283b3)) (q (w 0x124e0078306886f 0x157e0b1816909dd 0x182616e85970c75 0xbdc1e3814716a9) (w 0x21e42b882b11992 0x8fc2528b590cae 0x195c6c189b08c93 0x18bc65887608c97)))) (q (q (q (w 0x176c2eb89c10a52 0x5541cd4683818a 0xbfc60f8d370d2b 0x1de434185710afe) (w 0x2cec59e8d5d0c96 0x1dcc2528459062e 0x1a0e0ec876b0e5e 0x7ac3688cfd0361)) (q (w 0xe2c59989990d3a 0x162c61682ff0b76 0x1b3e1fc89588d33 0x315c03083c71a7d) (w 0xfe418381b11992 0x6142b8857f07f6 0x2a1c3178b5b02d6 0x32543c182cd01c2))) (q (q (w 0x17bc11f86610c16 0x7643f1872d0e8e 0x1a0c259831700ae 0xd6c02883508da3) (w 0x1bf66e38ab48daf 0x1bf411f88b919d1 0x2f7c31482b10afe 0x116418b8d5d00ae)) (q (w 0x1b442528b3b0bae 0x332c40546fd8d06 0x1a6651486988eaf 0x162419884dd0789) (w 0x1c042db8015078b 0x270407185710afe 0x1a6468a8c950f22 0x195c6228757047e))))) (q (q (q (q (w 0x2cf46ae83fb0dfa 0x129422c83171676 0x185c02b86830da2 0x2ef43fa468383b2) (w 0x1f743b687ef0c92 0x19263418dad03b2 0x16dc68b8be90789 0x38c2b8857f060e)) (q (w 0x8fc32487851382 0x2cec59e8d5d07f6 0x1fbc2528459062e 0x1f746d6876d0e96) (w 0xa0a1e2c1d90d06 0x21ba141cc2f0c6a 0x3c457846358562 0xb5467f894b0ce2))) (q (q (w 0x192611d82fe81e3 0x3bc16d8bd11975 0x1a660ab8d068d07 0x1cea368cc151675) (w 0x24d237ecbcf1aea 0x8ec2b885b70766 0x30e407883eb0a46 0x31406380cd0846)) (q (w 0xa343f183170dfa 0x3bc1278bcf15de 0x68425987df0f36 0x166c3c140f183b2) (w 0x1f8a078c1d901e2 0x76407883b38aaa 0x267c31b843481e3 0x1bf2211c0ef1976)))) (q (q (q (w 0xf1407884a51a5e 0x1e4432b834e8b37 0x1b44062817d1066 0x3c42528459167a) (w 0x3c61e2859b0d06 0x176c18388eb0029 0xe6c44888f31aba 0x54c22c83171676)) (q (w 0x7643ee84a50e96 0x177456340f181e2 0x148413f434f8ba6 0x166e02c80f8878b) (w 0x365a341c26301e1 0xc1c4e88c57066e 0x1bf62e883fb07f2 0x1bf43abc0e116b5))) (q (q (w 0x1f8c31187990e3a 0x764396876b023e 0x23ac10b816b02c6 0x61428e83170a46) (w 0x47e0788b870d06 0xc1c5f4833706a1 0x2cf459d8d5d01b6 0x61408f84a508b2)) (q (w 0x2e1c18b81630d06 0xb6c3bc40f181e2 0x135c2298440823f 0x85e22a8c7083b3) (w 0x1072341c65b1335 0x62c68646fd9a1e 0x20f626e883c8e5b 0x33439687b50519)))))) (q (q (q (q (q (w 0x67a41fc24f018e 0x211e2a5854900ba 0x2f22437c6571409 0x273c2da489b8932) (w 0x192c31487cb0ae2 0x11ec1e382630f8a 0x239c08985130f76 0x1264445873f02a6)) (q (w 0x15543e2464b8c1a 0x98c22987ba91e7 0x226c32588f30f7e 0x239430684991116) (w 0x15060aa85408c97 0x23960b381690bc1 0x24b63bf80010f01 0x260607880010de1))) (q (q (w 0x1102325c4d30c95 0x13546c8499f865a 0x27060ee863a9363 0x267e26a8453133d) (w 0x2c024e7cacb060d 0x2f024eec45309aa 0x1102502ca8b0002 0x28a62938b170bb6)) (q (w 0x28a2521c5eb16ed 0x133c44d4a4b805e 0x7662f581d894bf 0x2f6a367c49f0d9d) (w 0x40a543c59f0672 0x259a00fc107003e 0x30ca193c193064e 0x252a580c2bd056a)))) (q (q (q (w 0x1e92584ca551472 0x19823d2c5eb09ae 0x2cce318862f0c16 0x5fc29380310375) (w 0x27be2f289ee8063 0x2d5668784a30839 0xdba484c2bf1211 0x8c1654b598902)) (q (w 0x424208840d0082 0x8cc5244b678206 0x3844444a498462 0x294e52982f49113) (w 0x41c12a80431895 0x294c145828f003e 0x177c2204b6d9412 0xc1c2204bc98ba6))) (q (q (w 0x1e943804bd1860a 0x1bc25efc2d305b6 0x302e23e848714ee 0x32a635086fb0af9) (w 0x32c630186011855 0x14aa661c2bb05e1 0x99c0b585c31ade 0x1ef2665c2bb04d6)) (q (w 0x153a667c00101e2 0x17b4199816502d2 0x13846904ce98e86 0x3c44964cfd89ce) (w 0x19544534d0d8f02 0xfdc47248a78bc6 0x2e361f28b8c9a5f 0x1322697c60b1a5d))))) (q (q (q (q (w 0x135c521485d90ba 0x30be16d8c2e9487 0x17ac6974d3f81ca 0x5a40b188ec9a5f) (w 0x233e25588ce9adf 0x19e26bac0c50e75 0xfc420646798196 0x36062ab8d8a87e3)) (q (w 0x161c0b481631345 0x5a40b181d10a4a 0x260447387089347 0x360e0098017001a) (w 0x1b0436385991529 0xe0c1d483290d7a 0x181429c804b1ade 0x18e415085bf0b82))) (q (q (w 0x4c4c0874f0e72 0x162c2aa800d002e 0x1ba461242a19b06 0x27a400d83d30296) (w 0x5c6b78383065a 0x185c39c8013001a 0xa8425c84bd0986 0x1d7c2d4858b1b06)) (q (w 0x344c0870903aa 0x15542968013002e 0x3445c887328543 0x59e0b18167018a) (w 0x11ac27984851849 0xe0c1d48167081a 0x35bc47283eb07fa 0x3438486170e72)))) (q (q (q (w 0x2aaa2d4c013002e 0xea46128cb509f2 0x10342078383090a 0x35bc47283eb07fa) (w 0x155430b874f0e72 0x344c087090bd6 0xa843058013002e 0x14ec573853889f3)) (q (w 0x11fc0b384f8952b 0x17ac2aa85a909fa 0x1c24150814d0c16 0x4c00b800d1302) (w 0x103c0118cb489f3 0x182c2f588e507d6 0x59c5b3810908fe 0x1c24150814d0dd2))) (q (q (w 0x4c00b800d1302 0xa8627c858d0e9e 0x1cfc1508ce90e95 0x343d889810abe) (w 0xa864d18013002e 0x1c2227cc3eb081d 0x13bc39f80011736 0x2b7616d8adc8b53)) (q (w 0x11740d2805b0ebd 0x5c00680010de2 0x16a25c8c2a10026 0x58c009800d002e) (w 0x1ec00d45a982d2 0x5c11582430376 0x5940b18013001a 0xb6c453875e82c7))))))) (q (q (q (q (q (q (w 0x1cba453c1d505a6 0x33a20b1c23f02c6 0x229c65b4b919722 0x268c5c881630542) (w 0x152c63882aa82c7 0x16a2150c5e51352 0x58c3a389a30cb6 0x229e30b89a28b53)) (q (w 0x17f441a83630e95 0x7563af81d502ca 0x103c287843d1399 0xfac22983e700f6) (w 0x12b439f81d511ca 0x1d1c0ab875b1b86 0xeb464e41d582c6 0x2c3c2da85c108da))) (q (q (w 0x1c2c2b8858b106a 0x7542e685ed0c5e 0xa5c5ef87950036 0x59c256874f0e72) (w 0x1d1c3ad8dc30ebe 0x5c2d4873f02c6 0xb345568013001a 0x59e13088a70eb6)) (q (w 0x5942aa89db0e95 0x342d487b102d2 0x22220b2c013002e 0x5940b38169894e) (w 0x268a0b2c1630e8e 0x1ec40b287431302 0x4c00680170b52 0x4c4041838282cb)))) (q (q (q (w 0x1b3c0a984a717f2 0x1d7c16980c50de2 0x2ef45e7873b104e 0x1d6c15d842701f2) (w 0x3400b80131302 0xb4415d8d710036 0x26043ad81db03a2 0x16a43d881650e2e)) (q (w 0x1d1c0098017001a 0x20fc4a5416782c6 0xaec6e1875a83a3 0x1cfc068873b0562) (w 0x5c00681650e2e 0x7560b187470026 0x113439d80c51461 0xaec1fb81630e8e))) (q (q (w 0x1c240ea8d2f0eb6 0x4c0b2871702ce 0x2cea0b2c017001a 0x15120eac4a707ee) (w 0x76e1f38155095a 0x58c3a387950036 0x5c00681670e12 0xb6c453875b0026)) (q (w 0x1512006c1650ebe 0x1154220401387ce 0x12b400941638bce 0x5960a381490036) (w 0x17ac3858b510e01 0xc1422984410bda 0x59437f800d060e 0x53462b416589b2))))) (q (q (q (q (w 0xdcc1bc837f02ca 0xb6c3804165801a 0x13ac225416582ca 0x5340ec8c5682cf) (w 0xde4182837f02ca 0x596006830706e6 0x1d141b1c2bd19fd 0xc1c18281d88707)) (q (w 0x1bac5b6443d801a 0x3940b345a985f2 0x17ac18383050b52 0x340b282f50476) (w 0xc3c54788a28b53 0x1bc400f85010dd2 0xe0c350844f0d6a 0xbe43758c0b1432))) (q (q (w 0x10f462b81650606 0xb641bf837306f2 0x112c5e880e505aa 0x34183830509d6) (w 0x1c2a1c1c5a90bd6 0x7b42a985b70aaa 0x1a7c3a281e10476 0x62402180c90ce2)) (q (w 0xa3400f8b4d020e 0xc1417c86eb0612 0x113c3784553801a 0x93412c85890aa6) (w 0x2ce42f086530f62 0x3941c186ff0c16 0xb54275844b17a2 0xc1c182830905b2)))) (q (q (q (w 0x10f462b85eb02ca 0x341bf837306f2 0x186a1c1c5a905a6 0x113c5e8443d8ae6) (w 0x1bc22a9c00d0bd6 0x1c5c0b28553102e 0x59c07284eb0706 0x342f58307060a)) (q (w 0x1c040b288b482cf 0x115c694438382ce 0x1bbc47182430036 0x3418283030706) (w 0x6e0b3870102ca 0x136431f869b18ad 0xec419443838972 0x16fc34f85390d7e))) (q (q (w 0x162c587883514f6 0x112c2f6870b0aaa 0x2db407280eb0706 0xb6c17a823b0466) (w 0xc141bf82f90dd6 0x34183837306f2 0x59c3808165084e 0x19c200dc01b0f62)) (q (w 0xd5a0b2c0c9019e 0x16b20b3c3050606 0xbe62a785490442 0x2a52194c4510841) (w 0x58a1c1c6c70d7a 0x161c294416389b2 0x16a604081268aa7 0xdcc184861711b5)))))) (q (q (q (q (q (w 0x1bfa34dc00d0606 0xc0c184869b198a 0x1bae00681a104c2 0x1bc6181830911b5) (w 0x236c22e89810f61 0x1ce6184841d0e17 0x122424084bf1105 0xc1c18187388e97)) (q (w 0xde41bf801b1516 0xfa239cc00d06e6 0xc0c1a8835700f6 0x341b98379060a) (w 0x1ce425386eb0dde 0x2a2c18183090e16 0xdcc1bc837f0036 0x281437846eb801a))) (q (q (w 0xdcc1bf801b0dd6 0x2b1a375c00d06f2 0x117420e46f18bca 0x117407084208e17) (w 0x1bfc4c08a050e6e 0x2a2c18383030d36 0xdcc1bc837f0036 0xdfe3758717001a)) (q (w 0x226a34dc2d31631 0xf8c1aa46eb8cae 0x1d3e45f88da8e73 0x1d7e3c48591137d) (w 0x1a334c0c70cd1 0x20fe0fc8a07179e 0xdfa444c6591ae5 0x22fe55a88a7801e)))) (q (q (q (w 0x23961f08be90032 0x1d2a4c0c0711a79 0x140427f820505aa 0x20423a5c2f705e6) (w 0x21ec2fc49a3890e 0x276e2e885f8939b 0x1082503c17d0f21 0x9cc13b831713b6)) (q (w 0x140213bc80f08ba 0x13c432f49db8912 0x17444584a318bea 0x28c613a8a31155b) (w 0x147459586230a45 0x6aa48fc91f062e 0x2c660c78557047e 0x2c644aa8aad1225))) (q (q (w 0x28c430b891f0fea 0x11743bc816b04ea 0x273248fc7cb0f22 0x203c3c889cd81c2) (w 0x9dc48f845d0f96 0x1f2c4078791140e 0x273413a8a34923f 0x9dc48f87e908ba)) (q (w 0x9de3e5880f0f22 0x2d0a01dc03b12b5 0xec4bf891f862e 0x247e48f88b08077) (w 0x2cea4adc23f1985 0xfdc194497f8ba2 0x3d407b87008653 0x28c6258841c939b))))) (q (q (q (q (w 0x343a556ccc104ed 0x56420f4b2b89d2 0x14840ac84249723 0x5ac5c885d7102a) (w 0x204422e84b3049e 0x203c55682b10576 0x1e420acc7cb04ee 0x304c0b58c7901c2)) (q (w 0xef468742778f96 0xfdc56c844708de 0xf0422043bd8bda 0x110a290c5ed0a92) (w 0x2b1a556c3bf0782 0x79c17b4ad99b4a 0xfec5664b9183da 0x2f4615b872c959b))) (q (q (w 0x231c48480c7019a 0x2f7e127828d10fa 0x5ac3db88030f22 0x1de407780f11022) (w 0x15cc63583d49817 0x1b4c2ce85b70b76 0x1dc435f86bd0e06 0x10cc0c781a70762)) (q (w 0x2e5c1fa8c090412 0x1940778007107e 0x8fc0d881a780d2 0x3bc5ef880b0f32) (w 0x1edc0b580f11022 0x56413b87db1006 0x1c3c3f443d58f96 0x302c07783d5169a)))) (q (q (q (w 0x56413b87db0342 0x5640d08da70f96 0x1de46778a0687ab 0x3c4408816b07aa) (w 0x56413b87db0f96 0x3b45c7824482b3 0x1a7c34b86710d4a 0x9de17b82f3040a)) (q (w 0x4a6094898d0261 0x332a1eac4cf15c1 0x343a352c8950616 0x176c29346d389c6) (w 0x1c3e22e83171162 0x107a3b8c4a7182d 0x2bea3dbc3fb01b6 0x32da4c6c51d18aa))) (q (q (w 0x261c205422d845a 0x22ec2804a078192 0xcb40074afb890e 0x10ec0534a7f94fe) (w 0x17b45a788670e2e 0x2a4428e8daf18d2 0x2f44e740a79b56 0x2ab429083bb00b2)) (q (w 0x2cbc28e89a905f2 0x2f619984570bce 0x29fa21dc78d0e66 0x6c6a1857f11ce) (w 0x11042228bb701ea 0x28a24e7c92d0e66 0x23ac18d817f14fe 0x176c1fe83ff060e)))))))) (q (q (q (q (q (q (w 0x18fc25c89cf10e2 0x1df42ab876105b6 0x1e443c1843b0f0a 0x115c2fa81a50cb6) (w 0x24b4053878d0bce 0x272421a443b8e66 0x2ec24e4c0ef195a 0xf7c69049cf863a)) (q (w 0xc5c46d43df87ca 0x21b62e885cf10da 0x244a514c5911ad9 0x2ec63c786550bc6) (w 0x348427385a5189d 0x2aa444e82c70942 0x18cc39985ef10ae 0x2ec449686550c16))) (q (q (w 0x8944fb48578f1e 0x160467e8b39189e 0x19542f187330afe 0x215c3c78bb1125a) (w 0x2ec609a851490af 0x1a7454f8605134d 0x18ea34ec6bb0d7a 0xe0a5efc2db0b7e)) (q (w 0x1ee41c1c6e914ae 0x1e143be8bdf05b6 0x10ec00087870ef6 0x101442b87910f16) (w 0x215c39980bd0f1e 0x2f63c78405125a 0x2f221dc4b9161d 0x1a0c3c140bd829a)))) (q (q (q (w 0x101449685e7017a 0x29fc22340bd8f1e 0xfdc5538a4f09c6 0x16c626085b0888f) (w 0x3d430980390e2d 0x1ccc2238897157a 0x1dfc3c783f70bce 0x111e2f780bd10b6)) (q (w 0x196c252897f17c1 0x2f43bf878f0d07 0x215c02d8790817b 0x2f43c184470f02) (w 0x6640da8bc4817b 0x117c43b89a916de 0x2f2223c50b0666 0xa0a42bc785179a))) (q (q (w 0xa0e62e84290a6a 0xc1a214cc010a25 0x21043bf497f9852 0xab606082ac9083) (w 0x32ba12ac2550e59 0x13a436942418482 0x1a7634e8a948da7 0x6c255ec1130281)) (q (w 0x2d5469041b182d6 0x111423a85e096ab 0x178223ac0b1016a 0x108423983bd0176) (w 0x17b41fb8475083e 0x3d438b43bd8a3a 0x11f41e3850088e7 0x1e0c0a6878308eb))))) (q (q (q (q (w 0xe5c1ed8ca497c3 0x100c6904be197c2 0x147446d4c0187b6 0x20dc3294c0b862e) (w 0x20a641c8828906f 0x20a241cc3db1a41 0x1102414c3bb076e 0x305e2f3845107ee)) (q (w 0x117445883171abd 0x2c2e58586209853 0x1dfc1fc8be11675 0x13044ac8790989f) (w 0x146c3c04c7997c2 0xf1c0a684ff18f2 0x1e0c3bf83f917c2 0x162c0914c4f989e))) (q (q (w 0x31e6367877e8247 0x327627184e91a41 0x2f43c680a71a19 0x146445b40a78c2e) (w 0x1eb429248b78b8a 0x32962e08ad08f5b 0x102c20683871979 0x10245558cb49983)) (q (w 0x16245b7877c9557 0x1ba45078c249987 0x29c3bd83d30296 0x1e346868cc30f16) (w 0xd420a5c617017a 0x113c553831714fe 0x332e07a837e954f 0xd64565844300e2)))) (q (q (q (w 0x185c05e878d1a1a 0x260c2ee80c299d3 0x2d0c66280f5021e 0x1dc03d807106fe) (w 0x32f420640c3869a 0x30942e284f30816 0x29a431c86e90706 0x18e650783830b7e)) (q (w 0x11f4061836d0815 0x329438a8a7302a2 0x13a41dd83c30296 0x153c17c82210752) (w 0x17b41998b6f0a3a 0x18cc33086390f0a 0x109c39987870ef6 0x1dfc3c5814d014e))) (q (q (w 0x34342298783089e 0x30e30b80bd0f1a 0x2ec1a78daf06fd 0xff423c85e100b2) (w 0x153c2cf88eb1a42 0x1e2c1998b6f0a3a 0x2f43c68d0d0bd6 0x34e205dc60b0c2e)) (q (w 0xa2407282d302a2 0x62429d85c7051a 0x182c60c87150bd6 0x1e2c05384530f06) (w 0x23ac67e80bb0f0a 0x185c05e878d1a1a 0xa320a5c0c30f22 0x171c29a859901d6)))))) (q (q (q (q (q (w 0x2d045558383081e 0x261a1a7c6e908fe 0xa406487ed12ee 0x1ba41a78b670816) (w 0x23240a8892e869f 0x14fc3b0807b037e 0x34841f583a9069e 0x1e1c3bd84790896)) (q (w 0x1dfc0a684270e66 0x306438a85eb089e 0x29c22987830c16 0x33f405d87850f16) (w 0x52c061879111d6 0x2f43c68d0d052a 0x32433b436d8c2e 0x40c083818f0326))) (q (q (w 0xdb40728c5d003e 0x534227877f0ef6 0x114c3c1860b1832 0x1e143c580a71a1a) (w 0x1e3406187910176 0x1d821b6c617017a 0x8ac11f8ac30062 0x15c423d85b7017e)) (q (w 0x2b4c29185e1116e 0xd0c21c8a7f0a72 0xdb4191832d066a 0x1ccc4758cfd0296) (w 0x1e2c053844f0efe 0x1e143058d0d0bd6 0x1e3406187910176 0xd3a018c617017a)))) (q (q (q (w 0x14e41c18a5707de 0x109c3c3877b0a32 0x1e0c0a6844f0efe 0x1e2c0538d0d08a6) (w 0x30c3c880bb0f0a 0xc430b80bd0f1a 0x2ee23f898a8063 0x32dc2d987f909fe)) (q (w 0x33ac67e865305a6 0x182c2c68c190e2a 0x2dbc3c887850bd6 0x1ba401885891986) (w 0x113c3c1877f029a 0x109c3c3877b08a6 0x1e343c580a71a1a 0x2ea018c617017a))) (q (q (w 0x1dfc27f85010dd2 0x188c17a851b0b66 0x33f432988d305a6 0x109c3c3877b0afe) (w 0x290c3c1858d0bd6 0x1e1466187910c16 0x1e2c686858916de 0x2ee30b80bd0f1a)) (q (w 0x11f43298a670c5d 0x182c27f85010972 0x194c23e896c817f 0xbd415882d31666) (w 0x2ec05f85b305ee 0x290c3c1860b0bd6 0x34342c48cc30f22 0x185c05e878d0f16))))) (q (q (q (q (w 0x1e445218783029a 0x1e3468685891986 0x184a05dc617017a 0x34341fb851b143a) (w 0xc430b80bd0f1a 0x12846758d20817f 0x1e2c3058c190e2a 0x1e346868a1d014e)) (q (w 0x30e0188617017a 0x25fa0a5cceb0e29 0x33f453f835300ee 0xffc205830b0296) (w 0x2f8425080c307d6 0xc4686873308fa 0x182c60c87150efe 0x2f43c6878b017e))) (q (q (w 0x256205fc0a70c2e 0x2fc3998a7f07fa 0x185c05e878d1a1a 0x34841ee8ce8817f) (w 0xc467e80bf15ee 0x182c60c87151a1a 0x185c05e878d0f16 0x306438a8ceb014e)) (q (w 0x2fe053878b0c16 0x1e92061c225197d 0x2fc3c18a431836 0x2f43c68d0d0e66) (w 0x14742a140bf8c2e 0x169c2d685ed0666 0xd3e69f84428297 0xccc3c282db0245)))) (q (q (w 0x26ac25c834f0646 0xc405d80bf0f22 0x2f43c68d0d0f16 0x2ed2018c0a70c2e) (w 0x135c43740a787ce 0x2fe55689e88177 0x21e18a8087074d 0xd3e221887108e5)) (q (w 0x14421b6c51d18d1 0x102a1c1c51517c2 0x2d6a165c0cf0596 0x28c221cc3fb01b2) (w 0xcd42218c9d0622 0x150e07b83f7089e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,1324114371378741267),(3,25389877416323669033009156),(5,1040455223477985427),(6,1335409),(7,119860593524869),(9,1013430876867133585),(10,119860593524871),(12,119860593524883),(13,968354193227153521),(15,2147663877),(24,16980017204),(26,7674732831760427630725),(28,990910679573217413),(29,8117540287061784068261),(43,92367097765991),(45,8523620439),(47,7305658333200229924999),(67,1062970472298815621),(68,66527433515093),(75,68010157747887788702957702),(77,1148557008704381135),(83,1153061707440652433),(84,2150190453584290749503065928286212),(85,1148555359436914863),(87,77380661420849020725223623),(89,1139537711398051893),(93,9408979014756534509774),(94,136901278269492),(95,67103352950439494349406353),(96,117661972979867),(97,9445872507851755741346),(106,46731995906053),(120,139102516093015),(134,418881500093194260),(138,8117414171976418877580),(139,1126021967399051411),(141,9224358429639392583858),(143,139649251532840),(145,4685981958661636407358),(146,66800826099900788803485832),(148,76170444013856571874508940),(151,1004423675800354956),(153,8154433770812364849288),(156,1117016417478754424),(157,29139474219027),(165,139654017507534),(172,139649050722388),(173,36876001003375281740070918),(174,1067471872701530248),(175,1008905279020638229),(176,1017932276800454792),(177,1121520016703504582),(178,1824004582758588422),(179,7969723103255637049476),(180,123709488275637),(184,1315075283132653589),(185,1315079681447600137),(195,810742502202318980),(202,10847144907794660253702),(207,95668787273862),(209,34088887427113),(210,140204713124056),(211,11510719344381012873594725397280863898103470751753),(212,563017029469773901),(214,88255421988844984502124548),(216,743151116342337544),(230,37480611392548597437677612),(232,262463237744585288282276175893),(233,1819524075560099884),(234,15101255893),(235,122106193763037304974647328),(236,1148541614467727558),(237,139103322169489),(238,554003234286264358),(239,102266259734690),(250,779213455983067284),(252,67),(254,8744603462786767601812),(261,3355828239),(262,490925348289396781),(263,118761551667348),(267,140204444491991),(270,1121523314164293758),(271,113260906021007),(273,572025879736934494),(275,9445881522749001294014),(278,53330475081769),(279,62126568210473),(283,5838544903),(284,18611342099260499994968268333337944110),(286,74357461319927496484380722),(288,508963935249285137),(297,9445872513349314060476),(298,262463237486290336104581316612),(303,12081062043),(305,139103724535895),(311,16913375373),(312,2292174755704676234238832251617312),(315,152464114416257643505816111365042332647428),(321,314470019275912682452529242134),(336,75264155684709945279103142),(338,77380587633858430155210914),(340,1076487318427402390),(341,139654017376430),(342,9076816015442857910427),(354,1139514621721690274),(355,139100905914530),(357,262471096758649569837196681222),(369,1842034377115516977),(371,1842008532686258180),(374,262474118076930293647676858374),(375,144295842390971137499199861702962712723460),(380,9372054001961546662086),(383,4686017992406793510960),(384,1121518367436087446),(385,887298196832829572),(386,896305396087570564),(387,950348591616016516),(388,124804368744580),(390,572024230469156911),(391,178125984538628),(403,6912925703),(404,1121514519011033236),(405,1468229558850871302),(415,8486475169086804394118),(423,67103352950434545338974260),(431,508967238012370985),(433,1819522976048472125),(434,68723033915428),(435,1747420847360221188),(437,15101255815),(438,127008022798471),(439,15053020595190753755202),(441,923326993851793540),(443,563003284902903825),(444,932334193106534532),(446,1010196855158174857030877593632),(447,80273342496881),(448,1842023930479697924),(449,77379554490087313092378676),(456,123709689569413),(458,1076480171736342663),(461,1013430876934627488),(462,972894631594926228),(464,12684009508),(473,1008872844031746144),(478,571994494808431418821982707844),(482,8744644003431160627348),(490,9076811514592278274198),(495,8302016732799110881332),(504,50583239294995),(513,127008694296791),(529,572014334193623110),(532,633893310382759229058416877628),(533,1842008535035191302),(534,932341890627543176),(539,2515281263461055152098503842873376),(540,14765695123),(541,1004372543476129854),(542,563017031214661709),(545,999917878962077846),(547,1144051210053755095),(548,140202229817479),(564,441403896880578610),(565,52232909922324),(569,7932910682650155450420),(570,121510061416480),(571,9224322400842373619866),(572,1148538315932745878),(582,262472305979671137239970709570),(584,9298041808846465335429),(585,65894242622850079749456006),(614,15053110669932885622862),(631,15168348324),(636,116004181540884),(641,90713736257556),(644,1121523315976626344),(645,136904701567144),(653,14765711573),(656,69823804983961882663182534),(663,4095650118955552137298),(664,472934592031678486),(671,495453140528185385),(672,1153045214564941969),(673,968391029953716276),(674,1013430876867526816),(678,130857387475110),(680,1148557009912176828),(681,9298176938828740526244),(686,1148544912465641617),(687,1745059),(692,32038674249289998237212676),(693,57181517570055),(694,563017030140862524),(695,4169432579004164341805),(700,1639378441600868396),(701,1639371844329504812),(702,1639378441399271468),(705,1017926228882333860),(707,138554371571884),(716,1842018981268070406),(717,117658952589458),(718,13503584176538181550126),(724,6936754982421592703121),(725,131407076245678),(727,68726725271643),(728,4685936918815998025750),(732,37480611392548597437677605),(772,69827176489007),(794,1153061709319864381),(798,69825901010985),(801,9482775003198496850098),(804,4686017992406793510957),(805,9445872500154771120212),(807,1153061708313116862),(808,131401304367238),(818,8275485590897981956027835883208736),(819,1751936540138848260),(820,14499438108649581494276),(821,3557081110),(822,508960090515693600),(823,1751958533056086060),(824,1823994134176776196),(825,9298280533713791295624),(826,1017903684128817244),(827,19948751844240868136501252),(828,14647097636781151133702),(829,3318025),(830,3350793),(831,468430992672604201),(833,139104932864213),(835,3252517),(837,3350821),(838,3186983),(839,459414994304696340),(840,3252519),(842,1013430876934627473),(843,1769972931565568044),(844,1013431976714764433),(845,9445881521099732934719),(846,1416251146015577968656245512340924377781076034),(847,1819512527466643500),(848,1842030525603495980),(850,562997787881807892),(852,3219773),(854,3350845),(855,4612235519711716900941),(856,6510272532),(857,3252549),(858,3318085),(860,999919526551486614),(862,3252551),(863,3318087),(865,14794766178158820032578),(866,14942340130748496445506),(867,14610298737421724516418),(868,124809670992077),(869,508967238012510225),(870,127006747828393),(871,17114554581),(872,123709823819940),(873,122609976647877),(874,3318097),(875,118761216049287),(876,77380587633858429484122274),(877,238718270792957957),(878,3318109),(879,1067465824917815432),(880,3318111),(884,508960089911697440),(885,9408979012007554146520),(886,15839158436),(887,756685010740740136),(888,9187519004479382159494),(889,140204444541135),(891,3285357),(892,2990417),(894,8117549295912521187534),(895,1134987379439861884),(896,1143994578694602878),(898,1040432680335081607),(899,80273342496880),(900,963850593599782998),(901,1121517267790217412),(902,1008886589873487968),(903,136903493189780),(904,2150098844208105591415719610859524),(907,810728206269186100),(912,8389484597),(913,136904701239431),(918,262463237744544753136515039236),(920,9445872495206566863053),(922,8228220748206714683528),(923,1117012568181407864),(924,923346788416626824),(925,4026966036),(926,1013422626436186257),(928,4169459613796068098093),(930,1819516378978680864),(932,2751643665),(933,2535563673064448523059526073942048),(934,9261373532570748764310),(935,138553633415364),(936,68725584339004),(937,9445746396616225054880),(939,120960574963893),(940,127002116628567),(942,69825498677335),(943,4686036006805034360880),(946,6789217063576334811268),(952,1013431976244936864),(958,1035926878865449012),(964,508963938873499696),(970,7583809553),(972,508963935249268753),(974,14905541230839514701856),(975,9113664458796836528297),(976,12683968544),(977,53332488675413),(978,1148557008301646014),(979,382843355748802580),(980,9445881522749001416894),(982,8707881108122894729257),(984,1116972980930379896),(986,218257487486980),(987,990910679572979859),(988,69825498669118),(993,69827176136751),(1001,9408956494009484279928),(1008,123616465476733269268643844),(1014,342312608973602825),(1020,6510313552),(1022,12819111996),(1024,572025877991931983),(1026,1135026966690889852),(1033,69521499314169588797161493),(1034,1139548160517644476),(1035,46732801212438),(1036,101167217877125),(1037,1139511872942579848),(1038,69827377741886),(1039,51682885672982),(1040,563009333223923780),(1041,69825297276990),(1042,46733271146546),(1043,5704745013),(1044,77380661294731738014687439),(1045,468430990793293846),(1046,972895731307806868),(1047,7674638260566366494760),(1048,123709488226454),(1049,5838733332),(1050,572024230469492798),(1051,631424986976103888759909777562),(1052,8302016732800721780788),(1053,1148541065248735328),(1054,8302025743848468381841),(1055,3210111805280430899204),(1056,9187586535382839885876),(1057,1130524467246309524),(1058,4161183766),(1059,9076870067985174610088),(1060,118760544469125),(1061,9408839395470833500310),(1062,6936791021115222950025),(1063,69827377856572),(1064,972894631594459269),(1065,118211795656837),(1066,1148557009912430812),(1067,9187514475586222170164),(1068,1121531561642467497),(1069,977380083239649332),(1070,262472306053458114634320543810),(1071,1148557009912299708),(1072,252569087675446006927650267140),(1073,67707815459380807133347936),(1074,4464621033075656753200),(1075,1108012517094514854),(1076,127008023158934),(1077,572017632124526614),(1078,1135042910884659413),(1080,122060287959175),(1081,8523825246),(1082,1153058408301502633),(1083,16711868600),(1084,1148557008301686972),(1085,1112492474403037332),(1086,3557064724),(1087,5132068656567198261872026636910624),(1088,136905774579798),(1089,262470492037476332793191841836),(1090,103366442524819),(1091,968383332164452484),(1092,1148554809278431448),(1093,1153060609606779061),(1094,9335047913926496157736),(1095,1139529467276443796),(1096,120960776315013),(1097,118761014739080),(1098,47834460618772),(1099,1108004270019068039),(1100,972891332119953543),(1101,9445872500154973249752),(1102,140754468946125),(1103,1153058410314768553),(1104,1040440377453437063),(1105,123314603042287727034376258),(1106,9335052421375286984858),(1107,8043708269820587851889),(1108,7822234720708013883476),(1109,1153060609606820021),(1110,105784551419033652878950422),(1111,1139529467276443853),(1112,118761551708308),(1113,62126568054816),(1114,69826572001312),(1116,10805018672),(1117,68725181653069),(1118,69827377725500),(1119,981897982155833478),(1120,15168315597),(1121,1108005919353659542),(1122,8523235366),(1123,4026966052),(1125,13540387581146570522690),(1126,17614360195764928003663795611616059396),(1127,1013431976446238880),(1128,12818104342),(1129,9445881522749001547998),(1130,572010484829143110),(1131,30830818516475327010717700),(1132,5570347030),(1133,138553633374404),(1134,9298226478423836270728),(1135,47834460635158),(1136,1017908634884292744),(1137,8523218976),(1138,123709689569486),(1139,16980336855),(1140,6510051376),(1141,16980394189),(1142,139103389196452),(1143,9335160511064274591891),(1144,4161183782),(1145,954829648503300180),(1146,69827377856604),(1147,8523259942),(1148,54431530385428),(1149,9335160511064878760114),(1150,46732801359908),(1151,90713266470932),(1152,12818202662),(1153,6510329948),(1154,68725987065941),(1155,46734814650404),(1156,562979093835259945),(1157,136904701649080),(1158,6510067772),(1159,68725986803765),(1160,68723637919776),(1161,140754200477909),(1162,11207688214),(1163,11207893054),(1164,68723033899040),(1165,563012079385387040),(1166,1148555905367113890),(1167,7969952805530478215300),(1168,68727664943149),(1169,62128917299217),(1170,563017579896676372),(1171,8389304373),(1172,1787965337157812228),(1173,8338491338346522386452),(1174,1139528367697461300),(1176,572010484829167686),(1177,53329065574417),(1178,5839142982),(1179,5839167558),(1180,9408947481861890392214),(1181,68725651447861),(1182,572019282331631663),(1183,81919790981188),(1184,124259109470341),(1185,1315097823993462788),(1186,5704687652),(1187,68726724927508),(1188,6641584539998488272936),(1189,1783483730447679532),(1190,495453140528119846),(1191,563009333223923732),(1192,103915996954786),(1193,563000536661000252),(1194,1157562001888608368),(1195,77380587498732848476881044),(1196,140202498285778),(1197,563012079989465129),(1198,1139548159443697837),(1199,139103388934308),(1200,88253540411941717050294276),(1201,999919526551404686),(1202,13355376725),(1203,5839044646),(1204,53332153114677),(1205,108308070047826),(1207,563003286044188704),(1208,139103322153170),(1209,9408965512754617868478),(1210,62126433837088),(1212,29139205685253),(1213,990895282853150867),(1214,563000534983155732),(1216,936836693155217543),(1218,1148555360443424943),(1219,342311506039324676),(1220,563017031214342189),(1221,311992929939422362203222278210),(1222,1121527164602138726),(1223,563003285440167968),(1224,62128917282833),(1225,101167217918085),(1226,1842020080779714564),(1227,136905708282040),(1228,37480722203628425615786028),(1229,140754200477921),(1230,77380587498728999716487330),(1231,1108009217821393103),(1232,124258572869796),(1233,9372080965826292457557),(1234,139102651064468),(1235,572024230469492830),(1236,136904701427878),(1238,9076811514592278274246),(1239,9076770979995400183955),(1240,9445746396616225120463),(1241,140754200355000),(1242,314470321470415540720478142508),(1243,1148517422460141730),(1244,1153061709319823535),(1245,8523287566048020906046),(1246,9445872500154570481824),(1247,69827377872990),(1248,4685968447862754230310),(1249,9445746394417134698656),(1250,9445746396066469306528),(1251,136904701575352),(1252,1108012517093523543),(1253,5132068671379934140420398895186082),(1254,1144032512986611838),(1255,1013428677710028948),(1256,1108012517093875847),(1257,1022420481855627428),(1258,140203236073607),(1259,1022418282630906004),(1260,9408852906269715513494),(1261,563003285104599072),(1262,1153045214095073440),(1263,1040450275138142343),(1264,9408852906269715611798),(1265,544992182982221832),(1266,9408965512753543889007),(1267,9664077865),(1268,1071978770998018193),(1269,1139534415213011092),(1270,972891332321771656),(1271,136905171460294),(1272,69827377872958),(1273,47831507533831),(1274,77380661420849020723937302),(1275,77380661402821424854696098),(1276,1819512527668027438),(1277,6936754982421592703109),(1278,140204444491960),(1279,968371786755506323),(1280,118761551691974),(1281,14429888659),(1282,9335034403677772824780),(1283,27808430166965953937588228),(1284,507923),(1285,81919321194564),(1286,53332421550148),(1287,572010485097603104),(1288,2150190453584585937947240675246101),(1289,633902378285772162791825047672),(1290,47833453936662),(1291,1153060608063275196),(1292,68727060406304),(1293,631425591586668718407550746814),(1294,1148536666665402575),(1295,1117015317564457080),(1296,8523227183),(1297,4685981958661636169750),(1298,1144034165945630846),(1299,936845490254913669),(1300,172884213875458018691234231915361341915180),(1301,138554371711148),(1302,16912310332),(1303,8389484636),(1305,120960709206197),(1306,15101239444),(1307,972895730905170070),(1308,8389361723),(1309,9408965508355497582782),(1310,9150521906049252991096),(1311,5922721114836959459402475278508036),(1312,69827176046639),(1313,1148557009174143191),(1314,8523702334),(1315,9150431836806961201300),(1316,262470492148165809932798926895),(1317,67103352950434546412757125),(1318,127008492937429),(1319,1108007568553975958),(1320,572014334193483817),(1321,34088014839830),(1322,68725651120160),(1323,3837386691975785865248),(1324,1135029716073300092),(1325,20605184100368234123130393486312914948),(1326,15089828501748629823497),(1327,9445872500154771898583),(1328,8523595835),(1329,572025879535558743),(1330,932340241360101512),(1332,572024229395554336),(1333,69827377455136),(1334,108312969494662),(1335,2751725575),(1336,468396903785209861),(1337,1153060607593136290),(1338,127007887630356),(1339,990910129817288885),(1340,972895727079120967),(1341,69826370846779),(1342,1153060607593439420),(1343,981902929958592674),(1344,1116968032187777040),(1345,1135006070466060309),(1346,1819512527466668073),(1347,1148544913740849359),(1348,69822142816288),(1349,981902380337037398),(1350,9408947493957323702462),(1351,50583642480708),(1352,1035926878462746676),(1353,9335115471767049961634),(1354,98531513050719486512644174),(1355,999917878961037335),(1356,1040450275608494216),(1357,1148544913472086185),(1358,122408425186410819356295234),(1359,119688342092277903713206338),(1360,1004420928631717972),(1361,1121517267924459668),(1362,2804215871770080878596),(1363,9335034404227595763874),(1364,1148557009912430780),(1366,1076479072627450006),(1367,1130504673687797908),(1368,9076798001593969074199),(1369,8523395679381877997718),(1370,119860593524848),(1371,7859209291242790887558),(1372,118761014304901),(1373,68722698330144),(1374,999919526551486606),(1375,972891882010058887),(1376,972891332254245000),(1378,68010121088617062100770900),(1379,9076838540037124849798),(1380,8265114235804377546888),(1381,118761216065669),(1382,972894630655205523),(1383,103912238317660),(1384,8523825262),(1385,77380661420849021262217422),(1386,15839584469),(1387,1013431976714739857),(1388,9076838540037124849815),(1389,6493974569610130817159),(1390,69826572460073),(1391,139654017458350),(1392,9076798003793396162710),(1393,549493036985049138),(1394,1040491),(1395,1468220762757849127),(1396,200665972908036),(1397,4132561606656395673604),(1398,277331515423093440838376136765),(1399,6912622639),(1400,56628204453895),(1401,2150190453584585924434242635448324),(1402,4026900497),(1403,1148538315999994054),(1404,9150242661430939549736),(1405,563003285440143392),(1406,1148554810150936802),(1407,68727664902197),(1408,2576175536713622981926657091674158),(1409,1153045214162182304),(1410,1035950524204638342),(1411,75566940541929766276989083),(1412,14610384314611676856352),(1413,882795695307456572),(1414,508966138500882449),(1415,572019281996005438),(1416,118761685311583),(1417,136904298635433),(1418,107761266991175),(1419,16577495204),(1420,62129319518244),(1421,140754468642997),(1422,139102516609205),(1423,15839584452),(1424,15503040581),(1425,1040400239574032444),(1426,9076770979996407218326),(1427,815243901531111464),(1428,120960776315028),(1429,1004422578101199045),(1430,7859128219301800099880),(1431,136905171460193),(1432,14905478176593488027680),(1433,9335169523762027266236),(1434,62128917037073),(1435,136905708200120),(1436,1148557009912316094),(1437,123709823819986),(1438,123709823819924),(1439,563003285842878496),(1440,123314344747336099095494722),(1442,123709488275664),(1443,1126036811544150194),(1444,9335065929974743187652),(1445,68725986992195),(1446,6509740052),(1447,139103388934313),(1448,572025879736934462),(1449,1148557009039925468),(1450,557138912105542943020330418228),(1451,1013431976714764496),(1452,1010196854899879905402200621122),(1453,120960574963860),(1454,81919455436868),(1455,8302034753247350751377),(1456,140203236540623),(1457,51683154124822),(1458,62125964107808),(1459,32039928803546090067722260),(1460,1121520014353489972),(1461,29139809861637),(1462,3911007015289644908566),(1463,15973802199),(1464,468400752277233669),(1465,29140078297108),(1466,990910679572709523),(1467,9408979023553500029150),(1468,9224385468831423414426),(1469,1139548160517439581),(1470,2150158270771006118243477641109550),(1471,126999432175669),(1472,1040450275608395912),(1473,477429394961874964),(1474,140754468692149),(1475,15503892644),(1476,15839436964),(1477,8523317296),(1478,1013431976446238865),(1479,17593662578695),(1480,7315234848),(1481,7969930297429825036421),(1482,118761551200403),(1483,6308945939),(1484,53330475081745),(1485,17181909207),(1486,9076770979996205965462),(1487,9445746396616023343249),(1488,7181320242),(1489,140754200355032),(1490,9445872513349314060436),(1491,5839044627),(1492,8523849822),(1493,8523235350),(1494,14966317181),(1495,8523259926),(1496,77379554490087314971680919),(1497,17114800353),(1498,9445881507353825247377),(1499,9076798002144061571207),(1500,15503753380),(1501,1121518367436087431),(1502,8523538485),(1503,51682885287958),(1504,981901280825409620),(1505,9076798001593970114695),(1506,9372022468515938549896),(1507,1139547611433017560),(1508,999917878962077875),(1509,69827176570983),(1510,69827377897575),(1511,5838979125),(1512,20771337532983820851159295846537904132),(1513,69827377766487),(1514,138554371571901),(1515,972894631460708550),(1516,4094124070),(1517,1148548762367180998),(1518,57181517258799),(1519,8523726947),(1520,121510062096436),(1521,32038969451239472898433028),(1522,1148557009911980201),(1523,563003285440069692),(1524,123709689569415),(1525,828761848916811924),(1526,69825498636373),(1527,5838635016),(1528,7859069662060277170216),(1529,563000534513369133),(1530,16040902799),(1531,47834259144711),(1532,8301967182756507205777),(1533,563003285574426644),(1534,69822545518633),(1535,311992929976338370547801489474),(1536,69823768085966836678950964),(1537,3763487110841554223108),(1538,14314912119469337903108),(1539,2535563669437339004807910449528836),(1540,5838782483),(1541,138553968992460),(1542,950360688592978068),(1543,6308946005),(1544,139103388999853),(1545,14430150804),(1546,14295916708),(1547,1121518367436087494),(1548,9335178463333262827537),(1550,1148544911861473446),(1551,981897982156013608),(1552,29140078370836),(1553,508963937866604583),(1555,32040297760945562395926534),(1556,1135044009590882452),(1557,309519165997544756919495245870),(1558,69826371084375),(1559,8523726870),(1560,262474421489161483201370275844),(1561,2576128491667288936085707345477676),(1562,46733271195701),(1563,1013429776952729733),(1564,1022438075987951764),(1565,53332622811168),(1566,69827377725493),(1567,15503892517),(1568,218258158952452),(1569,252559716987521837668862312452),(1570,8121049129),(1571,15089828503949330661380),(1572,963887429252333654),(1573,262463237744553761983627837444),(1574,210470663084111935086501445638),(1575,986403229439524916),(1576,572010485164728352),(1577,2150158270771006118239079124811820),(1578,136905774579814),(1579,1008926177124515936),(1580,279808000370424893023302664236),(1581,1819512527600820256),(1583,495453140527947798),(1584,7969952822025636069509),(1585,1067474069577007252),(1586,508963937866588197),(1587,4686022496006420889679),(1588,1040455773166313607),(1589,119687567288493311217205314),(1590,13503521126143398363185),(1591,8744770122914773704864),(1592,140204444491992),(1593,563003285440184340),(1594,68727060545581),(1595,68723436593188),(1596,1148538313583001652),(1597,1108016365720846471),(1598,4169459613797343174701),(1599,9335169515514951745656),(1600,56629010014249),(1601,10133946421),(1602,46732801130504),(1603,108308070047764),(1604,1062939678187626516),(1605,3557138452),(1606,68726725247027),(1607,11073658933),(1608,9408979015306290307234),(1609,56628405936150),(1610,56630687735849),(1611,981899629007347752),(1612,468430989316923400),(1613,572018181947047958),(1615,127007888580741),(1616,129756533653668),(1617,32989308690452),(1619,2150079032935904588249800676261892),(1620,37480722275684918933962796),(1621,15503188055),(1622,6308945958),(1623,468400752277372945),(1624,37783470270965980770877486),(1625,139100570427539),(1626,3911115110478942609412),(1627,6510067760),(1628,123709890871443),(1629,5839044670),(1630,3911115110478942609429),(1632,32039928826067936898326606),(1633,968372884454891572),(1635,9150476864553676038246),(1636,508966138500743209),(1637,968356942006222961),(1638,12027628455864977121286),(1639,1139533859148005463),(1640,77380661294670157846200361),(1641,1842030525804879918),(1642,68725986992181),(1643,2576128492272046993798198600974340),(1644,16912310364),(1645,309517049676330112222436499502),(1646,1319612968828518444),(1647,68726725238869),(1648,1315111018065862660),(1649,1112492474403037348),(1650,122604069830694),(1651,90713736257586),(1653,16980222097),(1654,21104030009139818081447655068085469228),(1655,8389042212),(1656,4161232934),(1657,1139540463332327612),(1658,68725584339012),(1659,33853944816841031409844268),(1660,8523726907),(1661,311992929976338370547667230786),(1662,9408843898519966613556),(1663,222108462866476),(1664,4686036006805369921598),(1665,262472305979671137240172052546),(1666,25692477882694733395968004),(1667,8302034753247350358161),(1668,7859123705255805616180),(1669,3837138962656239214599),(1670,1139528365549494324),(1671,119861063303365),(1672,1135030815786934396),(1673,16980304085),(1674,1144038015041675390),(1675,1035947774888738918),(1676,109407246106646),(1677,47834259169287),(1678,7583686688),(1679,7969876220142590550098),(1680,981897982156111924),(1681,1139542110183596194),(1682,54709944536219617390665810),(1683,10847144917140509089798),(1685,140200551743650),(1686,1153061709319471277),(1688,7231862348606625349765),(1689,68726725247029),(1690,67623992074276),(1691,92368641335345),(1692,631424986976103888759909777558),(1693,9187519001181854236820),(1694,7674566190327542120583),(1695,10134478958),(1696,58279955439636),(1697,15839076485),(1698,38387564236863727164506116),(1699,1139547610023706840),(1700,463924093772226582),(1701,999903581619511438),(1702,1135031364133298340),(1703,75263602093211804658278452),(1704,9298280536464986382505),(1705,1139547610426384600),(1706,990912329042010308),(1707,508966138500735024),(1708,9150598490336890830968),(1709,69826572509278),(1710,1139531116745236676),(1711,138552626741444),(1712,3136216737647807332357),(1713,8389042196),(1714,1008875042450874421),(1715,11207589910),(1716,941349636483694696),(1717,2576145827664243249198766473297964),(1718,2535563671855448907461402672087084),(1720,7583793169),(1722,9999712309),(1723,5839167541),(1724,9298167887641705095221),(1725,2150190453584585906418744278794244),(1726,828759099802173585),(1727,53332152754193),(1728,572019281996005417),(1730,1013428676702904456),(1732,1148554809680715873),(1734,56630687875113),(1735,12818505781),(1737,9445746397716005191885),(1738,65894242622850078675615876),(1740,56629009915926),(1742,75564874335436931207626914),(1743,851279296895164548),(1745,15168086149),(1747,1144006672785547369),(1748,77077544414110445611589794),(1749,810740300024455220),(1750,1035920281392980070),(1751,15503532165),(1752,9372054001961546399910),(1753,130857387548838),(1755,25692699171557777468342276),(1757,999903581216817175),(1759,810742502202318983),(1761,140204712927420),(1764,62870489056614781230874760),(1765,1342316552),(1766,2751627281),(1767,262463237855265752722788368388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596744 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34222d3c4a71121 0x304c2a185ad81be 0xc0405883048a87 0x3482058cc171776) (w 0x3dc23945b38946 0x28604580a088e7 0x2db22f0c61115a5 0x894469461383ca)) (q (w 0xa96305864d054a 0x2a8a31cc0310f1d 0xfdc22880390162 0x16ce24b85b28073) (w 0xb6c437c58b1381 0x232628e8b4e916f 0x6dc2a783451771 0xd162f2851d036a))) (q (q (w 0x2422334c0cd0cd1 0x21f2469c9210b86 0x24be4bc80cd0042 0x15e24b6c3e31301) (w 0x2e7a2bcc66f0dea 0x261a37ac157094e 0x25de207840d071a 0x123e24a8361091d)) (q (w 0x12563d980f10f25 0x60c29281fb04fd 0x149c4a0830292f3 0x1c1e1bf87068607) (w 0x1d52181c303030a 0xff447d400d801a 0x160e0c185828eab 0x23ee06b80dd0e0d)))) (q (q (q (w 0x25fe3b380010ed1 0x1dfc3c680890f01 0x1f1c00087d69307 0xfe424f841c9357) (w 0xc4c36f8b1e9383 0x14742f289d1066e 0x125c2518c1e9463 0x2aae2e188c494cf)) (q (w 0x61413d825b06fd 0x12c41f4ac38502 0x32ec419828f003e 0x3ec1794b4381de) (w 0xa2c693828c81f7 0x12b432b82a4969f 0xb2e1658410973f 0x1cda60dc3ff0e2d))) (q (q (w 0xa3a251c4970946 0x4440a04c2581de 0x15e02b8dac8223 0x263241dc4df1075) (w 0x1344375498d8a5a 0x16b607085ac8dd7 0x2e925fcc15517f1 0x196c1294ba58cb6)) (q (w 0x26c622989b084a7 0x2802009c1550025 0x139c4144a0188ba 0x31762b08ca89053) (w 0x148201dc45d0075 0xf8460045218672 0x15e62b085789803 0xa8264ec5590a7d))))) (q (q (q (q (w 0x117443642a18a3a 0x4ee063813a90db 0x2922529c2d914a5 0x155c51141c98392) (w 0xbee17d8c4c9447 0x8e2409c1f91025 0x28bc58441c98392 0x27546d781668473)) (q (w 0x1ddc2ad880882cf 0x29262aa87f293ab 0xe3408287ed11bd 0x1fb644a83ed081a) (w 0x207c00183b11969 0x1a92001c8df0fda 0x3143f646a581a2 0x2544126825704f6))) (q (q (w 0x2f6c2f485a1047a 0x24d465583231b4e 0x36ac14b80ef181e 0x17bc00683ed0d4a) (w 0x15c28e800113aa 0x318c094423d8112 0x2924404412984de 0x25e412688d68fdb)) (q (w 0x3bc06280cf0192 0x14941898d410b0e 0x15543ff817d0d9a 0x43f6851d1012) (w 0x2a0c6a049d58112 0x275600087ff13aa 0x132a352c23d0d4a 0x120c36186e71956)))) (q (q (q (w 0xfb4278840b0916 0x237c40f83b105fa 0x41c175861e9493 0x12c02285c3051e) (w 0x3242048c0311ae 0xbf45248b83019e 0x237c296881f0762 0x22b2204c23d13aa)) (q (w 0x301c361804b0dce 0xec417e848b0906 0x31406780c91a4a 0x5f440f88df07da) (w 0x11ac1c6800285fb 0x2a4417e8895081a 0x224278881f0812 0x1a9411e89d507da))) (q (q (w 0xc2c5ae400381de 0x9343f58bb904fe 0x2e842aa817d0562 0xc3fb8787145a) (w 0x4044823d0d4a 0x28bc65e400387da 0x2a3a11ec40b081a 0x120c3a88cdf15da)) (q (w 0x26fa17ec3ed06c2 0xaf457a44098a5e 0x6a60d4823c8a5f 0x1a96089810f117d) (w 0x2cda246c48d11e9 0x1662361c5e70522 0x1b9e084810701d6 0xa2a456c31b0a4d)))))) (q (q (q (q (q (w 0x219a14ec29d0536 0x236a433c5ed0a3a 0x147421288bf8746 0x237e041896c91af) (w 0x25b6253845b1111 0x271a4eac0d916e9 0xd8c17a4a2d8522 0x20cc0b28a8518b6)) (q (w 0x33c082436393e6 0x3c43df4a4980d2 0x134c68b4a838002 0x116c25687530a22) (w 0x1efc54187f10cb6 0x94a3a9c7cf0002 0x1d4c5d282538242 0x1fc422d865b0e62))) (q (q (w 0x1f3c00087bf1506 0x1cc412985168e63 0x1fc422d84ad0cb6 0x1f3c00087bf1506) (w 0x2a0c3df87f1174a 0x345a129c7cf0002 0x54c473850f07b6 0x345a398c253095a)) (q (w 0x94c39884d5099e 0x1d4e26c82528e63 0x1cc43a98153119d 0x1cc422982528e63) (w 0x1ddc078876684a7 0x6d60da83588e63 0x4ac09680330035 0x2014461849b01ea)))) (q (q (q (w 0x54c43888cf0d4a 0x11542f384d91012 0x126c00940338562 0x1d4e17981490e52) (w 0x149c36488250f91 0x1b26189835b036e 0xd641ff807306f1 0x201453f899f1596)) (q (w 0x1d6c3a98d110d92 0x1b261308293049e 0x2b2c1ff887106f1 0xcc196899f07b6) (w 0x179c3ad85f90d92 0xce26c82db08aa 0xce01982171021 0x266a1bcc8290a29))) (q (q (w 0x3bc3ec46c98bce 0x2c4c5d7878e8ea7 0x1d4c3bb89fd1022 0x179c22a85f88ea7) (w 0x129c01c47538ea6 0xa44019878e95db 0x238a019c7770ea6 0x1e3a584c1490486)) (q (w 0xcc3ec8291177a 0x2042019c7770ea6 0xce01987539766 0x155c45bc18f116d) (w 0x107c1fc8d10966f 0x2e1a5aec45b1a76 0x129c5ae8b7584ea 0x2d7601981a10526))))) (q (q (q (q (w 0x3bc5ae8d990fe5 0x1f625aec2db0066 0x6841498b5d02d2 0x21b44cb4b5d8066) (w 0x2e845ae87529743 0xccc2ed816296bb 0x58e01981a10a12 0x23c1128d4b0dfd)) (q (w 0x153c150854b066e 0x14740aa85e508be 0x12e428e8da3122e 0x3bc3a4881f0e52) (w 0x242c0b182930fb2 0x68416d8b370fe6 0x1d4c0198b5d0f92 0x58e0c78c248067))) (q (q (w 0xd2019c0331011 0x196405340358122 0x63c41540a788be 0x233c53f42258ab2) (w 0x14260898b788543 0x1bfe1fc84971675 0x108c260853710d5 0xb545b6475381de)) (q (w 0x12da0e2c1cb038a 0x4f6096813d08de 0x12de01980031019 0x12144948c6b1a3d) (w 0x3a407680610046 0xc2c0818109081a 0xfb43d987ff112a 0x1f9c213840508c2)))) (q (q (q (w 0x11fc52d482b896e 0x207c27e80490756 0x1ffc2178c3b09fe 0x12dc3f383ed0f66) (w 0x21840834049819e 0x19941f689950fc2 0x32402484bf0976 0x1ecc3ff882b019e)) (q (w 0x53425b87e707da 0x2042024c4b70fce 0x259437843ab97da 0x258a332c0490a3a) (w 0x1540a682f505a6 0xcdc4028ad90a9e 0x1ddc11f86651462 0x202428e86f30bc6))) (q (q (w 0x199625b87e70092 0x178c33284b91391 0x2022332c0490a3a 0x1ddc33287f30aae) (w 0xeae25b87e70756 0x1f8625b8bed0fcd 0x1f843f986651021 0x41c06488608ccb)) (q (w 0xfb45248b4d0fc3 0xd7a415c14d01de 0x2792430c7770756 0xf7440288610c22) (w 0x224c1ac8729078e 0xb4c0d7806100d6 0x204417a84b90bc6 0x8fc5f6814d181e))))))) (q (q (q (q (q (q (w 0xfb449a83230092 0x19940c784b70fce 0x21ae40487770756 0x1ce22d8c0ef0b61) (w 0x44c41b47398626 0x2040ef48378c22 0xf0c2d2809d0222 0x54441b880513d2)) (q (w 0x1624546409d8eb6 0xf1c1a5886111b6 0x1ac3948739013a 0x6bc25c82d300c2) (w 0x8fc0a68c0f05ea 0x21ac2d888110bc6 0x24d4191852d1012 0x63c25b87e707da))) (q (q (w 0x19943bb80490756 0x1844272864c813b 0xeae25b8d788223 0x26dc47d81750e09) (w 0x25444e944b797d6 0x6f410a875b0ce6 0x2f40be82910382 0x16c604e83ab0092)) (q (w 0x1e403988fb0ec9 0xeac05e82910b62 0x112a024c049013a 0xff42f684e315b2) (w 0x12e45df409d8a3a 0xc4c36f85228757 0x19962a1877e8b63 0x5342058387131d)))) (q (q (q (w 0x1e04496804907da 0x27cc68246738efe 0x102c339814d0ef6 0x1dfc1f6840d019e) (w 0x297408446738f02 0x228c4ed46df8206 0xdf425f84bb06de 0x1c162d68c1286fb)) (q (w 0x19ca3adc337157d 0x263a339c405090e 0x19cc3c14765829a 0x17bc22b845f10b6) (w 0x6841498d4e900b 0x1e0a402c0bd100a 0x19cc420485b932e 0x20143c885e310b6))) (q (q (w 0x2f421381a10526 0x2016350837c8ce7 0xb5416c878b1432 0x1dec3c380bd029a) (w 0x216e15a82f29083 0x2012430c233196d 0x21840a6885b18ea 0x20163c3877b017a)) (q (w 0x3bc08380431849 0x90c1198ca690d7 0x7c083885b05ea 0x3bc339878710d6) (w 0x21ae17980bd057a 0x129c2878c4f07bd 0x361244ac40508b6 0xfb4219832308be))))) (q (q (q (q (w 0x2ea425c88950efe 0x19cc3b080ef00de 0x51c4028783017a 0x225643581490e2a) (w 0x16b43b88d3b1609 0xc8c49b877f094e 0x117c03d83e706b2 0x1e0c3398761084e)) (q (w 0x52438a8147100a 0x1e422d6c89510d6 0x20143c185ad014e 0x29e43581490e2a) (w 0x2c042c88d6d0879 0xc3431d881d056a 0xbc62ff8c7505e2 0xe0a053cb69014d))) (q (q (w 0x29c3c5438382a6 0x29c3648780814f 0x196442b8790887b 0x1a7a2d6c78b087a) (w 0x111c2d6467382ca 0x10f432c80a70f02 0xff4352847a814f 0xc6c03c835a887b)) (q (w 0x10f45f08473088f 0xcb453f8ae10c22 0x197c67e8733066a 0x2f430b85e70bea) (w 0xc6c1a7443d814e 0x10f422085db11b6 0x185c2fa865f19fa 0xd3e05385e7017a)))) (q (q (q (w 0xd440db83990a55 0x111a21ec3131126 0x11cc2d6cd430732 0x6c1ff8939069e) (w 0xd3c21e83350b5a 0x185c43b85f50cbe 0x1e2c2f380a7017a 0x16b61498876869f)) (q (w 0x58653f831b02c1 0x30521a7c34f0b59 0x1a8201dc70b0076 0x201416a82d91432) (w 0x1dec3c3878b06fa 0x5341a78781017a 0x326205ec0a70f06 0x15ec66f434f8aae))) (q (q (w 0x20122d6c6fb06de 0x1e0405387831082 0x29e3c580bd08ae 0x2f622585470ca5) (w 0x18e22a3c60b0cc5 0x1a82364c4fd090e 0x1dc2402c5ad1472 0xe2c30d484182a6)) (q (w 0x14f227dc48909f6 0xfac2e2828d1562 0xb64337453d8b92 0x21ae014830e90af) (w 0x1acc4518a8f08d6 0x140450c82390d42 0x224e68e86e909fa 0x1e3c2438a39029a)))))) (q (q (q (q (q (w 0x1e2c3bd87870062 0x1e2a44ac77f0f06 0x35fc0818107034e 0x1dec3c3814d01de) (w 0x1d842a18781080a 0x1e020d3c783112a 0x1e0c0d3854317a6 0xc43c78dab112a)) (q (w 0x1e020d3c0a70f1a 0x1d663c185430eb2 0x3bc2988753177d 0x1e0426087590f0a) (w 0x56a298c7830a86 0x200440e80f3050a 0x130449884090862 0x29c3c6808907da))) (q (q (w 0x1e0c298877f0bfe 0x27c2079c0310f1e 0x3cc3c082db1986 0x2722018c0310f1e) (w 0xc943c285e90a3a 0x1e4425f80ef086a 0x7a079c7830062 0x13ec1b782e7029a)) (q (w 0x10c402585c107e6 0x1e1c5df8b97086a 0x1e0c07780f30ef6 0x1e342138d0d0f1e) (w 0x32c42e5415b814e 0x14dc29a82090b6a 0x302412b8ba70aaa 0x8dc00383f5000a)))) (q (q (q (w 0x41c081801f0d26 0x13d427986c51686 0x1dec3c384870912 0x3bc07981a70342) (w 0x1e342138d0d0f1e 0x1e0c0ad84bb014e 0x3cc3fc878281e7 0x19f411b806c850b)) (q (w 0x13dc4518107003e 0x12ec0798991050a 0x6843bd878702b6 0x1e2c3c180ef034e) (w 0x19940a686c881e7 0x56e07987810f06 0x69e07986650f01 0x53468e8c410471))) (q (q (w 0xa1652a88048473 0x3ac3bd8787180d 0x2a3c11c828514a6 0x2d9c4c580cf0192) (w 0x121c57d8765075a 0x3cc018877b0f0e 0x1e0c0d3814d02b6 0x62443340318c72)) (q (w 0x56e1fc841e81e7 0x15645288a97051d 0x34320d3c2db031e 0xc4053878d1486) (w 0x1dfc5f0815a8473 0x29c3c687810006 0x3141f088390062 0x1e0401881491066))))) (q (q (q (q (w 0x1c5463c83de82b7 0x1e343c0800302b6 0x2d7a0adc031014e 0x2102142c77f094e) (w 0x137c5ab43df89be 0x1e04001877f094e 0x56c053878d0062 0x1e04001877f08b2)) (q (w 0x1e4401880a70f1a 0xfce0188c0102b7 0x3482204c3e70061 0xf841ed8153106e) (w 0xc426b879505a6 0x1e2c3c8815b0bd6 0xfce1f984090e2a 0x56a1bdc37b0bc1))) (q (q (w 0x1e445da803108a6 0x1c5a204c3f30062 0x1ccc1b582a11726 0x5543c8815b09ae) (w 0x102c18584c18062 0x56c1f583ff07fa 0x1024283847d07e6 0x126c26044f58062)) (q (w 0xd469044c18062 0x11cc255849b0982 0x56c27a89e101ea 0x141c3c883f302aa) (w 0x141c14280310812 0xc4204815b09ae 0x5542a2879107e6 0xd61f9803102b6)))) (q (q (q (w 0x24a408180c90efd 0x19c031894b168a 0x41c0e28a531432 0xc43bd87870292) (w 0xd438a83f302b6 0x30c11c40358f16 0xd43c787a50cae 0x56c3c880310e66)) (q (w 0x18e0a98030806b 0x2762061c4530541 0x18c2298ae10542 0x17ac01884d70e66) (w 0xd4072879102b6 0x2f5a031ccc3006b 0x56e01883e108b2 0x8e60778c9b1959))) (q (q (w 0x18e430b815b1815 0x111c60d899e82b7 0x31a42298c0105f2 0x1dfc00187810bda) (w 0x1e346d5851d02b6 0xd43198031014e 0x131c2ba848c82b7 0x150c3c08c33185a)) (q (w 0x13c43bd87870efe 0x1df44f842858062 0xa8601a82db0c72 0x12e44c184590705) (w 0x56c4f8881d00c6 0x185c16d865d0542 0xd431980310c72 0xd1c288415b814e)))))))) (q (q (q (q (q (q (q (w 0x197425381530ee2 0x185c0ad86330062 0x12e40538983006a 0x56c1998035103a) (w 0x10bc1f58b3a8543 0xcbc3c089830b66 0x56c19180310666 0xd41508637014e)) (q (w 0x2d541fd87168543 0x1dfc22c8c9f0dfe 0xcbc19b87810006 0xa846d58063068f) (w 0x56c01880a70f1a 0x36ac199834680c7 0x56c01880a70f1a 0x1e2c14289be8063))) (q (q (w 0xccc4c14285806a 0xb7c1708285080a 0x17fc03189f10d5e 0x56c3c580a7006a) (w 0x14e2018c6390062 0x1df40ad832317be 0x1e340188a910f0a 0x2a2a018c035014e)) (q (w 0x18e1cc8035876e 0x2a2a053c3b10a71 0x2a2a0adc4990952 0xd62142c4d109b6) (w 0x1741ab42a19ad2 0xd1e0738af280bb 0x9521c1c0e11825 0x1243e4425584ae)))) (q (q (q (w 0x13841bd43b78fb2 0x45fd804887e7 0x37c06c87068813 0x11ce06f8850885f) (w 0x1422246c36b0e0d 0x174c4ff44c189a6 0x3d406c810f149e 0x136c239870689b7)) (q (w 0x136e22783f710e2 0x165c0c88bdd0425 0x1ed2105c2e10416 0x43e24213925e) (w 0x45c44344f581e2 0x5ac2b88c8889ef 0x13ee243887d129e 0x1f14283c0d11012))) (q (q (w 0xe3e1c78aea8a13 0x35ea288c03f130d 0x93c422828d0412 0x17ac2708ae08a63) (w 0xe0e1c180308a87 0x2b622d9c0771a61 0x15c04445cb8a3a 0x18de49987248bc3)) (q (w 0x18e63ed80030f95 0x199639f80030e85 0x1efa349c459139d 0x15ea364c7cf0006) (w 0xf5e1c583d70df2 0x1efa2bdca7f0895 0x2a0c3e746f981a2 0x1c5e66787cc8e2b))))) (q (q (q (q (w 0x2b1a399c48919d9 0x7ec0fe47538686 0x2c7a0fac1f50a4a 0x2e1c18b827511ae) (w 0x162453141fb938e 0x1d661598c3483fb 0x1f123b0c457076d 0x10045a3477192ea)) (q (w 0x2e023bdc6110803 0x139435c477d88ae 0x196c22a8a5e8d73 0xc7e18f800e8eff) (w 0x98e131865b0f99 0x1f323c0c0330fcd 0x43e6478388be 0x18542388b468f0b))) (q (q (w 0x185654e879c88e3 0x1e1e44889d506fd 0x1a823c5c4ad0c61 0x254413d478d857a) (w 0x1e46173837c8f1f 0x1e3a400c6df06f9 0x115c431478f818a 0x126c00748058bde)) (q (w 0x12d45e048398956 0x37445448418942 0x117c000865e90a3 0x25a401882911366) (w 0x218e3ed845f0fd2 0x21643ed8d770061 0x2f1242cc5e510c6 0x26a43788221009e)))) (q (q (q (w 0x263468c88638a3a 0x1f6c077885907da 0x22a645d8882912b 0x14b422f882b0fd1) (w 0x22543ed88590ef2 0xd140cc8bc49057 0x26342fc850b10ce 0x179441584570666)) (q (w 0x96c06d827e9057 0x1dc038870081b7 0x1094071829290b3 0x1f2c0ac8b86912b) (w 0x12ec5b1482b9056 0xfdc228841c91af 0x310c02181069217 0x7e45e782d9051a))) (q (q (w 0x31c127814d01de 0x2d3429681a1019a 0xb64430491781de 0x5340fc837d0d42) (w 0x24b622e87c490c3 0x24c6018845d1459 0x25bc25c8a9b096d 0x53400689310f8a)) (q (w 0xbda25bc0310522 0x53415e84b70476 0x216e16a885a896f 0x2faa498c14d10c2) (w 0x240c49bc4b91536 0x28b422e87c1090e 0x12dc49880c50522 0x24dc4b744b78062)))))) (q (q (q (q (q (w 0x28b40a6845d0f8a 0x1ac425b8291018a 0x11741db44b78062 0x12dc5f28a2d084e) (w 0x12de41589170062 0xd5c2a6839506b1 0x245e15c8d6a8d63 0x23dc07281891565)) (q (w 0x1e143de4937975e 0x211c15588628f0b 0xa3a155c51d0bca 0x9560fc828b04aa) (w 0x5400c801b1409 0x6e25484a5001e 0x2f42254c2bb0345 0x211e13281f9057e))) (q (q (w 0x15720fdc45d03f5 0x26845dc455d865e 0x253e4e889de9273 0xa924b1c51d11d5) (w 0x28b428549838caa 0x183412d8400931b 0x1c8c2d18a050e0e 0x2cbc6d182ab11d6)) (q (w 0x1e140d28a2d0a3a 0xaae5d1865b131a 0x50604782e50281 0x10064db89510b51) (w 0x35e06b810f0282 0x184408980ab0801 0x2ae446f83728283 0x2ad400a88a68803)))) (q (q (q (w 0x35c0a08401002b 0x506415800d0aba 0x53420680cf0fc1 0x3bc296848707da) (w 0x218415e89748803 0x1f142d4c14d10b6 0x28b420087670f82 0x9cc15744018062)) (q (w 0x25e418981df1772 0x1dec06080b71516 0x190c2d086410c8e 0x197c12d851d0e86) (w 0x368c38486f1077e 0xf1c3b240b78a3a 0x147459780b7129e 0x28b427884010f76))) (q (q (w 0xedc2f285f91746 0x27ba05bc0310556 0xac44bd40c190c6 0x8fc471822f028e) (w 0x368c1828cb905b6 0xcbc19b88fb0a3a 0x31c43ea882b0182 0x28b43a187cd0ed2)) (q (w 0x20e465c8304855f 0xf8404383728803 0x4ac13786a5021e 0x51c15884010262) (w 0xcdc47d88e3045e 0x8fc16d800d065e 0x4ae1c88aca810f 0x20ac51680870181))))) (q (q (q (q (w 0xc41558ba30cbe 0xe4619780c0810f 0x143c1c884010181 0x1c940aa83e70eb6) (w 0x1f1440f87490972 0xabc0778a2d010e 0x2e8c32f800d016e 0xbc2043c0310556)) (q (w 0x126c28783e71a6e 0x54c4678391183e 0x1d9c08f881f0972 0x197c043876f0ee6) (w 0xedc5d18a2d03f2 0x2dc15780ef0556 0x1bc2043c82b0062 0xbc6516875b0a3a))) (q (q (w 0x20404585cb0279 0x5044a889b711f6 0x20ec0a881130156 0x18cc1558a2d0bca) (w 0x18445d18659001a 0x157417883e318ae 0x2e8c32c81490e3a 0x50642d8362827b)) (q (w 0x7e43ef8a2d0ed6 0x24d4191813d0f7a 0x21c32c87bd07da 0x2e8c1db80b7055e) (w 0xc44c680310556 0xf6c5f48492810f 0x27441ab40b787c2 0x3c6ca413d866e)))) (q (q (q (w 0x4f4378832f0962 0x176c1fc83fb082a 0x2ada007c5e5145a 0xc1209ec421001a) (w 0xc5c09e42ab801a 0x7ea007c00f066e 0x28b40608ba30caa 0x3e0188087001e)) (q (w 0x16602680590d61 0x1522060c3191129 0x10942ed83f9072a 0x17942fc8b75083e) (w 0xc24378413d9402 0x17e406087b7027a 0xaaa09eca2d0bca 0x1edc060813d066e))) (q (q (w 0x17942fc8087001e 0x1dda007c031145a 0x1dbc3b487731262 0x177c20b83c4810f) (w 0x32e424d80148183 0x6400a413d8956 0x6628e8938802b 0x7c404f87490e39)) (q (w 0x9bc1a5834d0b0e 0x14742928bb90032 0x3c22f876b01de 0x7ee2ff8ad0813f) (w 0xd0c37880551351 0x26dc0c18bb9013e 0x117c3a3851d0062 0x16240fd882b0b42))))))) (q (q (q (q (q (q (w 0xc202ac00f0092 0x27ba04fc00f1aa2 0x1ef404f805512ca 0x1f343c2800f08be) (w 0x3c22b800f08be 0x29bc06a8c4a80ab 0x7e45358a891412 0x179444f41fb85b6)) (q (w 0x3c22e80548557 0xabe496800e80ab 0x4178c4570fa9 0x3a182c2af001e) (w 0x1fdc1b142f185e2 0x2fb442d84b70ee6 0xc143b0814d03f2 0x15400782af080a))) (q (q (w 0x28bc1b142af85e2 0x53442d8a19010e 0xabc30b81f9090e 0x16a2043c42700aa) (w 0xabc04387670f82 0x21e007845d00aa 0x21a178c5911855 0x27a043c617013e)) (q (w 0x115c3e8409f8c2e 0x1b1467f8cb6860b 0x8fc50c86e903f2 0xabc22b8769029a) (w 0x21c1828055013e 0x115c3b44319801e 0x1a7c16c822c8697 0x28345908cde845b)))) (q (q (q (w 0x1d4a18cc0550632 0xd0c4d44391807e 0x8b414c81df0442 0x60c208839102ca) (w 0x15d458f85250616 0xc40fc85e50ae2 0xc14597851d001a 0xabc043809f0696)) (q (w 0xdfa04fc00f00aa 0x61413783a3022a 0x236c2c181df007e 0x16844c38bb9163e) (w 0x31406480cf0616 0x17fc639840b1056 0xac404f861b0b82 0x185c00680311646))) (q (q (w 0x154597851d055e 0x1eea04fc31906ba 0x27a08ac45d08ae 0x3c0438115090e) (w 0x115c007408780aa 0x53445a834a813f 0x10143b08001045b 0x3c02a82af010e)) (q (w 0xa6403d881a8533 0x20ac16d8b350e36 0xc415785f30caa 0x21c20287610002) (w 0x27e02a809f001e 0x77c00a825908e1 0x23ac37985a1133a 0x1474597882b1822))))) (q (q (q (q (w 0x1d8404f82ab0532 0x1540078031080a 0x27da04fc087001a 0x1bcc2c08bc109ca) (w 0x154455489b90bca 0xc422e89b9058a 0x20ac007809f001a 0xaae22e87c88533)) (q (w 0xaac41586550531 0x1d740078087013e 0x154007809f022a 0x3c02d822c813f) (w 0x1b32116c055055e 0x8b4148881b069a 0x1d82116c031001e 0x362436c429988ba))) (q (q (w 0x8b441586550c16 0x21c04f847d0532 0xc40078055001a 0x15442508014801f) (w 0x179415288250562 0x1954006800f049e 0x18b4237801480ab 0x21e30586550aa2)) (q (w 0x16842cf8055058e 0x2cc08a8b2f001a 0x156415800f04c2 0x3c13080b30f05) (w 0x27c22a8804813f 0x15630b852d00aa 0xbe41a18c8f1771 0x18cc116c1150bca)))) (q (q (q (w 0x27c59783c100aa 0x98422b851d0166 0x2cc11642ab801e 0x98428e80550c66) (w 0xb4c6dd4055801e 0xab412788f1051a 0x23f40b5895f03be 0xf0c2d189a90312)) (q (w 0x2cbc1558055065e 0x117412785e50a3a 0x27c0598743022a 0x156007826108ae) (w 0x26a40d98dbf033d 0x3c13083bf0b46 0x128425a8014813f 0x6ce02a8ba2833f))) (q (q (w 0x8b624e84af0029 0x242c38683bd1a1d 0xa4c116836d193e 0xfdc28e89c70a42) (w 0x9840d9865b04c6 0xaae02a800d001e 0x27c6ae877d1515 0x2e1c18b88eb068a)) (q (w 0x147400782610166 0xa4c4648055138e 0x98415589c7165e 0x1eea04fc055001e) (w 0x3c13080b30296 0x354c3de8b2f034a 0x26a2155c09f00aa 0xaac19c83bb036a)))))) (q (q (q (q (q (w 0x354c3de8293165e 0x2cc04f87bb138e 0x27e02a800f04c2 0x2ab44d480e51acd) (w 0x154007824f0672 0x694597814b036b 0x8046d842ab80aa 0x23c4296818905da)) (q (w 0x209440b82b301d6 0x1f440a682db1916 0x20ac14981a10556 0x179428e89c7034a) (w 0x15413080b3049e 0x15604f800f01a2 0x315c19c81b513dd 0x98c4738c8f0032))) (q (q (w 0x154007809f04c2 0x5200cc1b30cb6 0xd641dd8adf15ee 0x219c21e83450332) (w 0x271c199850b16de 0x8740a88ac880ab 0x9746d488e103ea 0xc5c3bd8b07016a)) (q (w 0x642f288db002a 0x19045b0863300aa 0xd140b3851d15fa 0x3c1308ba30526) (w 0x2c7a04fc00d138e 0xd1404f831302ba 0x271c00782610526 0x27e5d180190cbe)))) (q (q (q (w 0x1eea05accd50f75 0x31c44154167904e 0x27c0078bcf05b6 0xcc00782bb02ce) (w 0x30a20b3c019013e 0xaec39d80c50d26 0x3c00c809f0066 0x145a02ac05502ce)) (q (w 0x27e09e84c111ca 0x1d9c59781fd096d 0xa6422e845f0f7a 0xa64493801900aa) (w 0x59e007801900aa 0x59c05ac0b50f99 0x115c22e845f001e 0x59e00c80550532))) (q (q (w 0x147406884871255 0x1f34007845d0f76 0x15414c845708be 0x1eec06889250032) (w 0x115c22e845f0f9a 0x3c00c80550532 0x6cc5bf800e8367 0xd0c6b389a8836b)) (q (w 0x3bc007824f03eb 0x2ee20fec0550366 0x3c12781fd11fe 0x93c423828c83fb) (w 0x59c00c829902d6 0x6d43e081b301de 0x334063805508ba 0x2ee200cc00f03fa))))) (q (q (q (q (w 0x6cc077801903ea 0x3e02a800f049e 0x6615f820d0c39 0x7e448481d10e75) (w 0x2bc5694055849e 0x20a45d88aac815f 0x59e26b80bb1486 0xc20d9c2910061)) (q (w 0x2eb440541b59626 0x31620e8c0331766 0x7d62db85bd0712 0x7f66bb84d90fb5) (w 0x21b44408d770f95 0x2ecc0fe420d9766 0x1f2c0ac86d083fb 0x8344cd850503fa))) (q (q (w 0x1efa0fecbb3036a 0x1cec06280d1146a 0x6d415d81fd179a 0x7460e88033001e) (w 0x1f543ed8d5b0f9d 0x2ef43e541fd8972 0x179c0fe800112e2 0x21d42fa80310ba2)) (q (w 0x3c0e8865b08be 0x125c6aa41d19766 0x8366bb81b483fb 0xc410ec9270065) (w 0x8343ed86c30efe 0xd6c68a81fd0f96 0x26b20fecbb308be 0x273212ecd150682)))) (q (q (q (w 0x179c22f83d5088e 0x98c1898a2484c7 0xcb422f85e704ba 0x117c2f3825d06b2) (w 0x83610687da84bb 0x7f45d987cb04ba 0x98e32d889a84bb 0x7f60fe831704b9)) (q (w 0x179c1ff89cd0889 0x1c0422f81d1041a 0x2ecc0fe807900e6 0x97625389d4841b) (w 0x1cc380820d0f96 0x2ecc22f81fd00f2 0xffc07a844483fb 0x7446a3821c841b))) (q (q (w 0xc20dac1b508be 0x24420e8cb13177a 0x2f343e2421d85b6 0x179c5e380330523) (w 0x6d43df81d10f76 0x6d60fe845f001e 0xfec59d41d1894e 0x7f603c80730e0e)) (q (w 0xd6c05bc3fb016d 0xaae18b86ff1676 0x744006845f03fa 0x13a405f41b5836a) (w 0x31c43bc40bf94fe 0xb5442b41d18ed6 0xab6259889083fb 0x8cc11d829d0399))))))))) (q (q (q (q (q (q (q (q (w 0x47c17a82f3175e 0x1dac072876f029a 0x19543bc87730cb6 0x299c37e42af8eee) (w 0x178c268837a857f 0x12c44854305801e 0xcbe36980388633 0x6a219cc7570061)) (q (w 0x64c33941a987da 0xc3b341918322 0x110c07a86ee8683 0xd16227885310e2) (w 0x143a1b6c8710ddd 0x1bfc22c8b3b016e 0xdee5338b3c816f 0x162c4d382830845))) (q (q (w 0x33ac60f428381de 0x3445b3437f91ce 0xe5606f8bf08723 0x117c22c83410ee9) (w 0xef62b88ad48683 0xe7463089af0ddd 0x134099439d87ee 0x2c94188839d083a)) (q (w 0x113c50e85eb183e 0x1cd460f404d87ee 0x225c377839d005a 0xfdc220882d135e) (w 0x106c6094133889e 0xfdc220846f0266 0x1dda099c51b089e 0x1db42c589f11a26)))) (q (q (q (w 0x4cc08f85ed0ef2 0x4cc57b804c8267 0x1361968773089e 0xc2099c3210ddd) (w 0x384018416982d2 0x2b42190c2bb01c3 0x1d943b3439d936a 0x6046e443bf8eee)) (q (w 0x1bbc18a8077007a 0x280c59381510106 0xf1c1e987130892 0x1dcc22b8779077e) (w 0x1d9c3bb84871292 0xefe32f85f4862b 0x179c27883150c66 0x2f343b6431588ae))) (q (q (w 0xc4418c43c1801e 0x11741074315862a 0x20ba1e1c0e10633 0x24a40338713192e) (w 0x54469e43c58ec6 0xf1c04c87130106 0x8ac1e28c6b09fe 0xdd41c2876f0ec6)) (q (w 0xbdc03080e9007e 0x40c08482bb029a 0x31406f80d90dde 0xf0c3b4814d0632) (w 0x10ca18cc3150eee 0x2cfc06780c91862 0x1dbc0a680ef081a 0xfb4007876d070a))))) (q (q (q (q (w 0xc643b38777090e 0x1da218ac3150ed2 0x138c60f43198812 0x3dc5934375973a) (w 0x110c19d8b268787 0xf0c4618c1f09d2 0xc543bb8cd50062 0xdd4180433b8bce)) (q (w 0xc21bac3f70bce 0xdd407b8b2d043a 0x37c0584375829a 0xdd43bc872f09d6) (w 0x1ddc19d8767062a 0xc6436787668163 0x4740a1433b818a 0x2546c7811d828a))) (q (q (w 0x13b406f80d90dde 0x1da419d8c1f01c2 0x25606283190ece 0xb5c5b9873314c5) (w 0x1de4070890f18a2 0x1d9c08180e5012a 0x1db43b187690632 0x2560a680c5001e)) (q (w 0x254213834b0161 0x1dca04ac3150eee 0x29fc51b40b18dd2 0x51639788c3183e) (w 0x261216bc5730c41 0x263a18cca1d0bae 0xc6460f84631146 0x1d8c4db82010d42)))) (q (q (q (w 0x8063b9872f0ede 0x16ac09381350ca5 0x17642ef8a1d0d4a 0x60404282c904fe) (w 0x1dcc50c8201039e 0x3d407b86ef09d6 0x53442d84871292 0x179c22b8145001e)) (q (w 0x22f415e839c810b 0x1de408f85ff0f72 0x1db43b1885b010a 0x2c4243814d001e) (w 0x2540a687770ece 0x13a460f4085862a 0x4ca093c46f0163 0x49c1808bbb01ea))) (q (q (w 0x2145518329062a 0x96c0184085812a 0x2dcc6298266812b 0x49e17982f7040a) (w 0x24c2099c48109f9 0x1da43b787731432 0x5163bb8085029a 0x50c5c6808b0d49)) (q (w 0x16ea09fcbf9027e 0x1f020c0c5931482 0x8e20e7c7ff01e2 0x3bc2118c2f0a6e) (w 0x1efc47980010f7e 0x8060788cab0002 0x34d211cc0210211 0x2e4417b8aff03c6)))))) (q (q (q (q (q (w 0x8043dd425b8572 0x1f1c32b84530f96 0x2b12180c5130cb6 0x554180431587ca) (w 0x52180c3e7095a 0x1374269832999d6 0x20f419443018602 0xc042698155095a)) (q (w 0x55425683011a0e 0x6ec13a81be8603 0xb261648030837f 0xc20bac1750061) (w 0x9f4018427984f2 0xcee40c803084fb 0xc213dc27b0061 0xa04018427f84fe))) (q (q (w 0x37606e80308503 0xc2071c0e30061 0x5ec018427584ea 0xdd6426803082f7) (w 0xc2136c26d0061 0xb0c018425984b2 0x5f60be80308587 0xc20c1c1830061)) (q (w 0x9841494185830a 0xa5613082948527 0xb420c3c261030d 0x9cc01842d184c2) (w 0xb36166803084e7 0x25221cec88b0061 0x254401843c584c2 0x97e130825e87ab)))) (q (q (q (w 0xc2162c2c50061 0x275c01843e593a6 0xfee501803087f3 0xc2200ca770061) (w 0x255c0184415948e 0x106e4558030882f 0xc2211ca330061 0x264c018443d964e)) (q (w 0x11be5c28030888f 0xc2238cb1b0061 0x338c0184493956e 0x57e130815e892f) (w 0xc224ec9b70061 0x221401844a190f6 0x12de40d8030895f 0xc2268cbe50061))) (q (q (w 0x304401844dd963a 0x148665980308a17 0xc22a4ca130061 0x98405945519b46) (w 0x160e1308d9e8167 0xc22c8cacd0061 0x23ec01843038606 0x16a656180308b47)) (q (w 0xc2094c2610251 0x98401d45ab955e 0x16ee60680308077 0xc22e5c261160d) (w 0x214401840db81b6 0x18363c780308bcb 0xc2130c261123d 0x30401840d781ae))))) (q (q (q (q (w 0xd161a280308183 0xc21e1c3c30061 0x241c2074031837e 0x1efa0dfc0230042) (w 0x22b230ec7c7001e 0xed442e46418a3a 0xed62ff863b103a 0x190e0698d6104d5)) (q (w 0x52339c16d04d5 0x2f8a358c49f0962 0x1b0e127828d17fa 0x1b0a366c0cd0db5) (w 0x5bc0b688f105be 0x6dc4f6822c8d87 0xc5c277870b0f3e 0x238a368c5d10b9e))) (q (q (w 0xbec20846d38466 0x3ac073862d08fa 0x34441281030562 0x17ec2e686d10f76) (w 0x5340d0824f0bea 0x356c3748a9c85f7 0x454316c82513f2 0x1f340a686d305f6)) (q (w 0x93c3cb87d1036a 0x1da217dcbcd0fb2 0xbee16d82fb1902 0x16bc14d8a4116f9) (w 0x27c44278c670b6e 0x16be2ff86af137e 0x17a432985470c9d 0x187400087ce8a8f)))) (q (q (q (w 0x195c22981668da3 0xf6c47241678f4a 0x1b662298a9887b7 0x1b6e12c82c304fd) (w 0x1232378c1531a95 0x17742a9448d87f6 0x111c0c2833b0636 0x114c0a9848d119e)) (q (w 0x27146ac85168aa7 0x145e4ee84530272 0x124c18185db1161 0x16441a8835b00a2) (w 0x10841378ca080a3 0x1ec40c280e3007a 0xfe4293403d8b22 0x164615a878c8927))) (q (q (w 0x17b422085db16c1 0x337467046f38666 0x122416b47018aea 0xfdc2278a1c8e13) (w 0x224406c83728e1b 0x2e605c847a86e7 0xa0a08dc2590235 0x32ac3df42838aaa)) (q (w 0x1f142ff87bb0506 0x2dbc2c489f08507 0xa4416d82830f7e 0x12600080488523) (w 0x1302391c14b16dd 0x174c13e473387fa 0xde626b837884fb 0x61a356c6ad0df5))))))) (q (q (q (q (q (q (w 0x148c210803703ee 0xde2e785d1162e 0x1bee15d84b30fb1 0x14ac311897d0fb1) (w 0x1eec37d847d062e 0xdc2fa80c50a06 0xc5c01d86fb022a 0xbc19f40378f76)) (q (w 0xdc130870f0012 0x1eec18b8115001e 0x188c1d18c28806f 0x17442ed85f50a46) (w 0x1eec18b88b1084a 0x9863dd80e1022a 0x11f43118d330fb1 0x176c2fa8571083a))) (q (q (w 0x4542778b170a56 0xd208ac7bb062e 0xd6c1ab89c1072e 0xc5c01b85f9036e) (w 0x148a01ac1150f76 0x176c1ad835700c6 0xec6aa870b036e 0xc5c2fc8115006a)) (q (w 0x220a01ac2610f76 0x5f4295403794d2 0xaec3c587d88077 0x7f41b340638562) (w 0x6de062827c822b 0x18ac0cf8985058d 0x15a20fec60b0c52 0x98630f8bf30c06)))) (q (q (q (w 0x2a3213ec4a50e2d 0x2b3c13f43678b9e 0x15a646a880e8a07 0xf7c00a8ceb0cb9) (w 0x129c1ed86f5107a 0x1f9439384590dfe 0x180e0a3814d0292 0x169c12e86d70f61)) (q (w 0x1bfc1ed8459062e 0x3645ca45a78fca 0x18a62598d5e8c47 0x1c457c89e7069d) (w 0x4603088070022 0x203448d89911501 0x1ec21a7c47d0966 0x10e461c80df0022))) (q (q (w 0xc5c22c87e5069e 0x14743f88603100e 0x12cc48d880c8023 0x188c239841d15f2) (w 0x201c18b85db0022 0x12cc46d40118c06 0x68457c84390962 0x148c01781f7030e)) (q (w 0x4618b801109de 0xc5c01d8bd506e9 0x147c5ea8414869f 0xdd40d8852a86eb) (w 0xd3c3ba823f0aae 0x236c0d8c51d0fe2 0x10e404a84b10966 0x3840308807062e))))) (q (q (q (q (w 0x17740d8434f8022 0xc5c25884b311b6 0x440708061100e 0x1fc42ab87988363) (w 0x5ac57c854f0e4e 0x15442e88071009e 0x30e45ad830309de 0x157c1a4834f0362)) (q (w 0x440708807062e 0x22c41078628809f 0x44070804f084a 0xe0c3eb4011862e) (w 0x128c198803c809f 0x1bfc1ed8353094a 0xf622c8011062e 0x1bfc0d8c3db00a1))) (q (q (w 0x83e18b855f08b2 0x5f415889750ee9 0x177c20985bb04f6 0xc0e19c88070c06) (w 0xc5c18180e10849 0xce60b58b188607 0xd264ba82b10502 0x2d84291822d117d)) (q (w 0x16c3f8880f0a3a 0xc0c30183170692 0x38410787e5100e 0xe8c46e404f809e) (w 0x13c3ba803b096e 0x13e00883170606 0x38c20c805d0f61 0x7c413f80db0062)))) (q (q (q (w 0xc61d1858717aa 0x38c20c88990f61 0x189c63f827f01b6 0x13bc2ee803100bb) (w 0x4418b817d0076 0x2f54070827e8063 0xe8c008831700ba 0x60c25985868077)) (q (w 0x13ba01dc3a30076 0x363202ec5dd04da 0x11d43f240db8646 0x38c06d835481c7) (w 0x9d43f88c130fae 0xec291852b0a3a 0x44301831700ba 0xc43ba803d009e))) (q (q (w 0xee14b804e8063 0x30e401d817d09dd 0xc6018831701c2 0x216c16c8b3f1105) (w 0x1ebc01dca19179e 0x203401882d70ff6 0x1f5c30185a7100e 0x11f435883a90e1a)) (q (w 0x1b7c4f9842a807b 0x203415d803c809f 0x287c26d403d8062 0x180c2588c510fae) (w 0xf4407847d0b4e 0x286c1d0812e807b 0xdf202ec4f11a56 0x1742b4404f809e)))))) (q (q (q (q (q (w 0x37c5ad85d707d6 0xc8c19b84390e0e 0x5ac0fb85b1074a 0x14745c388db0a46) (w 0xc400883170abe 0x169c01e851b0fae 0x1f5c301883280bb 0xc5c61c80c50a36)) (q (w 0x36e0b584ef007a 0x3bc09d801f0f21 0x36c12780ef15e2 0x180c3fd87af100e) (w 0x1fc42d38031101a 0xf428d87d700ba 0x180c0668102807b 0x1984539405d8062))) (q (q (w 0x176077805c81b7 0xf402e8d130fad 0x31fc196835680bb 0x4418b851b089e) (w 0x2d945794011807a 0x211457782d5018e 0x1fec3d7824f0206 0x1fc4403805d0c06)) (q (w 0x443eb803d0166 0x443eb80ef0062 0x137c39780b68023 0x1cc202ec153094e) (w 0x129c34a40b78092 0x35c41908b2881c7 0x129c3b9812f816e 0x7543b480e30e26)))) (q (q (q (w 0x12e4111876c81c7 0x1974427850d077a 0x3c42f7805d0ef2 0x1dcc1bd832114ce) (w 0x7543b480b701c6 0xf9c097871280bb 0x1dcc0718a6700ba 0x17622c81d50ed2)) (q (w 0x12fc27f83c90ee5 0x38e02e876b029a 0x7c083804505cd 0x12041b780ef086a) (w 0x1dbc5cb84fd1876 0x1dac0a680b70ec6 0x9fa022c0e300ba 0x2bcc176412f8306))) (q (q (w 0x93c335825b018e 0x1b209dca53038a 0x33fc441867b06ee 0x12241774223829a) (w 0x2d0c111852f14aa 0x41c11b81c514a6 0x10143b1876f003e 0x12ec071814d016e)) (q (w 0x3bc02e876b008a 0x2edc1ca88b0808b 0x1143b4844f07ee 0x7241e58244816f) (w 0x4cc27f8c3b1146 0x1a8435180b70972 0x81412d82d50cde 0xaec0a6890f05ee))))) (q (q (q (q (w 0x1d8c3b787790bd6 0x1143b4805d0ed6 0x79c5358036816f 0x1f0c17b84890902) (w 0xaec45e8aff029a 0x1743b580b70bfe 0x2c201bc76f0ec6 0xc74200405d89c6)) (q (w 0x2c602287690962 0x2c402e8a7f0689 0xdc02287690e5e 0x17424f842280bb) (w 0xde01b80450ed2 0x1143b4804d1119 0x1da428d80370eee 0x223437e4037808a))) (q (q (w 0x11441fb84e309d2 0xe2022c0370eea 0x1dd439780450966 0x1cbc5764045806e) (w 0xdc3ba80850ed6 0x133c15f404d808a 0x11441fb804d09aa 0x1dd402280850ed6)) (q (w 0xf043ba4045806e 0x1de2026c773006e 0xdc3ba804d12da 0x1761ed850c809b) (w 0xcc32d84a504c6 0xdc3ba845b009a 0x2162f18982809b 0x1de4022805b0ed1)))) (q (q (q (w 0x1dac0a284b3010a 0x1cbc01b8775009a 0x2ef40d8876a809b 0x6946ae877900b6) (w 0x1143b4872f062e 0x11601b877508ba 0x13425c8ba90ef1 0x13426f80450eee)) (q (w 0x1dd402281450ed6 0x7ac2db4037806e 0x11615c823b04ca 0x1dca026c2b31945) (w 0xa5c2d440b19ab6 0x1b406282cd007e 0x41c081801f102e 0xdc3b385ef01ca))) (q (q (w 0x148205bc14d0ee6 0x1dbc14b8d1d04e2 0x3722071c5ef0ec6 0x1f603e807702a2) (w 0x15ea071c0e30ddd 0x1b4273802309f2 0x166423c8109183e 0x1d8c397803f066a)) (q (w 0x19f42f580370ece 0xb34068812680db 0x160403e41278562 0x1b40938b3301c6) (w 0x228c675867d016e 0x11fc1e383c90eee 0x13f427f896f0e26 0x1da40a689230dd2)))))))) (q (q (q (q (q (q (w 0x1dbc2f787730bc2 0x14b401b87670ec6 0x1b627880b10ef2 0x139c270857f183d) (w 0x514042897f10aa 0xdc397806d0eea 0xa92036c0b10ef2 0x25fc32b85eb09ae)) (q (w 0x364a03ec0370e5e 0x307a05bc4d708a6 0x14b405b83f31362 0x114c28740b78bd6) (w 0x1c4c0ab84d701c7 0x1c4c1f387731ae2 0x38a093c7731ae2 0x154a071c15707ce))) (q (q (w 0x135c09382bb052e 0x1f405b86590eee 0x1b43b580b10ef2 0xc5d98774816f) (w 0x1b43b580b70ed2 0xdc3b380b10ef2 0x2c6308873280db 0x2de01b89050ecd)) (q (w 0x1daa093c1e3118d 0x1da40248003016e 0xdc3b3800f0eea 0xff408c88a48267) (w 0x19142c08c1f03be 0x3c3308b3316c2 0xb1c539851d11d6 0x219c5b782210e5e)))) (q (q (q (w 0x466036876d0266 0x114c1ed894f158d 0xccc2f6851d0806 0x2dc08c87768363) (w 0x1db409981b10ed6 0xccc04e406d80da 0x2a1c39780da813b 0x3c28e88eb183e)) (q (w 0x6c44338b6f0442 0x1834639409d813a 0xa5c22585df07d6 0x1ddc24383c515b2) (w 0x6c4110876b013a 0x1cbc5b788670666 0x17b428e806d0972 0x27601b8767001e))) (q (q (w 0x2de319811f0245 0x162c0c08c2303b9 0x1bbc413855081b7 0x307c352809701ea) (w 0x14641b58153119e 0x1d9c1d483b10a72 0x12e42298699006e 0x1db43b9858b00da)) (q (w 0x16bc30c885d013a 0x11943b587730b16 0x1d8c3b784870916 0xdc3b3842700da) (w 0x2d4204bc09d0eda 0x132208cc633023e 0xd841c586e30eca 0x1dbc67b869706ba))))) (q (q (q (q (w 0xdc3b38a39084e 0x23d40f681190c12 0x1b42ff80970c3e 0x2da04bc09d0eda) (w 0x175c22984410646 0x1dcc3178b330b9a 0x1aec57381dc816f 0xeb434b863b0246)) (q (w 0x16d449e864905d2 0x33e405b857105fe 0x17bc21384b90ede 0x2de3b9858b0562) (w 0x1a5c2df86bb1529 0x77208cca7b0c76 0x1b2099ca410406 0x1ddc04e876d016e))) (q (q (w 0x47c08c40b7812e 0x162c31984270ede 0x16d467c8c5c8303 0x162c0c0835d075a) (w 0xeb463e87888303 0x102c435840c838b 0x2a7c34e86b30b8a 0x15120e4c58b09e6)) (q (w 0xf1c0e4876b1172 0x1dbc2bb81e710ca 0x162c0e284270ec6 0x71632480370ece) (w 0x266423682e10c75 0x4cc1d682ff0716 0x162c0e2818101b6 0x1b405b87730ec6)))) (q (q (q (w 0x15c04b809d0eda 0xabc2224097813a 0x29b429240b78bce 0x2dc2ed83ff0a46) (w 0x12e430b862510e2 0x9ca05bc5e70bea 0x148c292831b0b06 0x9cc017858281b7)) (q (w 0xc4c29383e106b6 0x31ba06dc0db17aa 0xf6a0c0cbd502a6 0xbc153835b08f6) (w 0x9cc2c181f305a2 0x2e418441c58a56 0x714189831b183e 0x267c2228bb70302))) (q (q (w 0x197c06d85d50bb6 0x18cc03684b9016e 0x109c1a585f510ee 0x2de04b87750bce) (w 0x2edc22280f50611 0x21da05cc5e70bb6 0xf0c13f40db8526 0x111405c80db030a)) (q (w 0x1b425c85dd0bb6 0x1dd42f384270696 0x332a05bc0b7012e 0x11145db80db0aa2) (w 0xd2c3b9806d0972 0x25c3ba85e7084e 0x292c42440b9816e 0xbc0ae40db8636)))))) (q (q (q (q (q (w 0x148c06d852714fe 0xff458883070636 0xd2c05b80b907fe 0x12e439780970eea) (w 0x74204bc42700da 0x12e43978085028a 0x29fa05bc77900da 0xbc1ab835b1182)) (q (w 0xc6c1fe85db0a4e 0x21c4183402f8e5e 0x12e439783ff005e 0x10f4249402f80da) (w 0xbc5db831b030a 0x1de42f5806d0972 0x1ddc49380b9812e 0x1bbc14b80370ece))) (q (q (w 0x212c2f58bb701ea 0x1b425c8779005e 0x2e206dc5ef012e 0x1f43b5814d102e) (w 0x17bc072829701b6 0x3d437780370ece 0x12e40178bb71096 0x25c3bc85eb00da)) (q (w 0xbc05b8774805f 0xea41bf402f812e 0x3064389898b00fb 0x1ddc305877300ae) (w 0x14043b2847f090a 0x1de421387630ede 0x53404e80370ece 0x1dac22b8775012e)))) (q (q (q (w 0x2de036802f08a6 0x1c4c0c2843d0b65 0x1dcc37483d30722 0xc6c05b83ad09e6) (w 0xdc3b3876f0012 0xbc229876b029a 0x144437740b780da 0xfec54780c9019e)) (q (w 0x1dbc1c8898b16ce 0x109c01b87670ec6 0x2e41e687728173 0x1dac04b814d09e6) (w 0x326036802f08a6 0x140423f84851315 0x1b43b1876f0192 0x114c3b5814d084e))) (q (q (w 0xbc01b8767012e 0x34dc3c44097816e 0x1ddc03e877300ae 0xdc3b383ad0eca) (w 0x1dac22b8775013a 0x25c036802f08a6 0x8f445d8764805f 0xc3b5848707da)) (q (w 0x1da401b87670092 0xc3b584bf0976 0x1d9c017876900da 0x2ecc3b54057806e) (w 0x25fc02b8775028a 0x1dca036c037005e 0x1d9c024807d979a 0x15c3ba800f0eda))))) (q (q (q (w 0x1da40368779006e 0x11c422402f805e 0xe1c5b3405791e2 0xf3c389406d8822) (w 0x8ac023882f0596 0x47c47188c50516 0x1b4068840707f6 0xf1c2618cc10b92)) (q (w 0x140450784fd0ed2 0xbc23e876f0eba 0xdc3b3814d0c66 0x14a41668a2a808f) (w 0x61419d828107f2 0x133204bc02f0636 0x2e401f83610b32 0x1d8c1fd80970dde))) (q (w 0x1da4017847d09fa 0x1b401b8767018a 0x5343d184fd075a 0xbc23e876f052e) (w 0xdc3b385ef008e 0x25e017847d0ff2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,123703179010133),(2,1324114371378741267),(3,25389877416323669033009156),(5,1040455223477985427),(6,163),(7,2040039),(8,16644743288),(9,123709823836305),(10,14631420108),(12,563017027187785773),(13,9335065932723857768561),(15,2147663877),(23,14765326376),(24,136353737015348),(25,138555177050236),(26,9187586552977307648084),(27,14295564328),(28,9187478468785342161058),(29,20771479608897131142590955774645018656),(30,138555109843064),(34,4169459613795531243565),(35,92367500353576),(36,8322211925),(38,3959857172),(39,2535581006945450578922961417609248),(40,7969952820925520166964),(42,37782842842948655171092521),(43,4161183751),(44,8523377665533124206727),(45,8523620439),(46,9445746397716005208280),(47,7305658333200229924999),(49,77379960331966627763953717),(54,32039928803547739469381652),(62,756674564776058920),(66,9408979025201693687970),(67,9408979025201760682172),(68,66527433515093),(74,12013690932),(75,756671264361709608),(77,1148557008704381135),(79,77380476840801799465713824),(80,7674638256168252833927),(83,4058752127208774164559),(84,2150190453584290749503065928286212),(85,1148555359436914863),(87,77380661420849021262217415),(88,140202833830103),(89,139103723774005),(90,8265105231898758266933),(93,9408979014756534509774),(94,42374213577181429352227435052864430230),(95,539807147055717298810484080785),(96,8744716073670656098356),(97,68010268689594547740885152),(106,46731995906053),(107,77077212084472447358869556),(110,10000310324),(112,14295408692),(113,1013431976714756241),(120,139102516093015),(121,15503908903),(125,34088887181333),(134,418881500093194260),(136,1153061708849963198),(138,3910993494594889752580),(139,1126021967399051411),(140,21103725760616665366321801553984733228),(141,9224358429639392583732),(142,999903580948439182),(145,4685981958661636407358),(146,66800826099900788803485832),(147,32988906004525),(148,9298226487218318508085),(149,1013429777422925957),(151,846774598091571252),(153,4685968447862754123823),(156,1117016417478754424),(157,20771337532981402519850667029643182084),(158,15101305038),(159,68010268680573601973452945),(160,37782842964560689389445152),(162,1135044006570106920),(165,139654017507534),(172,139649050722388),(173,9335065932723589333078),(175,1008859098793811989),(176,559614792184122704719116304517),(177,56630687809577),(178,1824004582758588422),(179,1148557008637272279),(180,123709488275508),(184,1315075283132653589),(185,1315079681447600137),(186,95119098552372),(189,92919806599220),(190,11342749748),(193,11611185204),(194,11074052148),(195,774711505958502453),(200,262474421304599456974683562005),(202,10847144907794660253702),(207,16980353230),(209,34088887427113),(210,140204713124056),(211,67103352950395508716527657),(212,37783433282891796420665422),(214,88255421988844984502124548),(216,127008694263976),(217,136901614182452),(218,16711950505),(219,1112490274036547605),(223,382835106726879237),(230,37480611392548597437677612),(231,558512881428783188),(232,9187451418594301968424),(233,1819524075560099884),(234,15101255893),(235,122106193763037304974647328),(236,1148541614467727558),(237,139103322169489),(238,554003234286264358),(239,102266259734690),(250,18777536198221792527885992874081648684),(252,67),(253,38388006936211196383404064),(254,9445881522749001531554),(256,139096744730711),(261,572014334193319983),(262,1108007568621101203),(263,15101239348),(265,1787965339506835479),(267,140204444491991),(270,69827377405984),(271,113260906021007),(274,544992184458616854),(275,9445881522749001294014),(278,139103053717710),(279,62126568210473),(283,5838544903),(284,20343112761349),(288,508963935249285137),(297,139103657795686),(298,3910988990995329368068),(300,12550823988),(301,68723033874464),(302,123709555384467),(303,12013756469),(304,20771337597356400662571190830609244164),(311,16913375373),(313,103916265316404),(315,152464114416257643505816111365042332647428),(316,846777896962129972),(317,846777896961998900),(318,9335047914476721348704),(319,846774597487591476),(320,846777896022474804),(321,7896161296496068599892),(322,9408852910117939150934),(328,954832948380508244),(329,12416516149),(330,16644513845),(332,138555176984700),(334,4094124054),(336,65289299967055072836042856),(338,77380661434359819607441570),(340,1076487318427402390),(341,8302025743848871051400),(342,139102718173317),(353,12685107252),(354,1139514621251829812),(355,139100905914530),(356,12684992564),(358,16980090932),(369,1842034377115516977),(374,262474118076930293647676858374),(376,2576175538829833561149505236582446),(380,9372054001961546662086),(381,633900563642164194244161093685),(382,563011532180086869),(383,4686017992406793510960),(384,1139534415011127380),(386,1153061709051338971),(387,950348591616016516),(390,572024230469156911),(391,178125984538628),(394,8302016734450324480084),(396,9408947481861890367663),(399,119860593467525),(403,6912925703),(404,139102852333713),(405,1468229558850871302),(407,9187469458837174001826),(412,90717293436969),(413,101166680678452),(415,8486475169086804394118),(416,1013429224444977192),(419,2150190453584585924434242635489284),(421,1121515615501860904),(431,508967238012370985),(433,309517049565681167479475609632),(434,68723033915428),(435,1148548762098712766),(437,15101255815),(438,67103352950418050382856232),(439,15053020595190753755202),(441,66498890031623878579757190),(443,563003284902903825),(444,77380661308242536896782496),(446,1010196855158174857030407831584),(448,1842023930479697924),(449,14430150708),(455,504463086280081412),(461,1013430876934627488),(462,1153060609606778932),(469,122601385279510),(473,1008872844031746144),(474,2576175536713659888931101622157374),(475,138552828133500),(479,9372081033456257859800),(482,6198669009303070220328),(490,103915527094324),(491,4132561609405778722832),(493,15101280465),(495,140202833780944),(498,1022420481855488052),(504,50583239294995),(508,1022418281489924148),(509,14429610036),(513,127008694296791),(516,53332153114644),(523,77380587498732847335899188),(525,1153060609606819892),(532,633893310382759229058416877628),(534,932341890627543176),(535,14295408774),(539,2515281263461055152098503842873376),(540,14765695123),(541,1004372543476129854),(545,999917878962077846),(547,101167016222772),(548,140202229817479),(564,441403896880578610),(565,52232909922324),(567,140754468692020),(568,140754468642868),(569,118761551708293),(571,9224322400842373619866),(582,123709487611956),(583,1567320846489067604),(584,9298041808846465335429),(585,882806693041438772),(586,558512880086581315),(587,1112492474402897972),(590,1148513574035144756),(592,1112492474402766900),(596,68723637919785),(599,103366442246196),(603,1139511872137003060),(608,137454054760658),(616,1148557009911881780),(621,14899929301),(622,139102516609076),(631,15168348324),(634,139096342003799),(635,619037123143232548330211131524),(637,563003285439946772),(641,53803250171508646583435316),(643,1134968685258776629),(644,1135023661846896693),(645,139103388934196),(651,9445849982156366151800),(653,14765711573),(656,139100570148916),(663,8388976657),(664,2150190453584585937943940529537028),(670,74357129228999522687541286),(671,495453140528185385),(672,1153045214564941969),(673,1148538315999994006),(674,1013430876867526816),(675,77078171657476889766510782),(676,633902378285772162791220641844),(678,130857387475110),(680,15167692852),(686,140203236384913),(687,1745059),(693,57181517570055),(694,563017030140862524),(695,4169432579004164341805),(700,4575296993365510701100),(701,609133602755144512689226924182),(702,1639378441399271468),(707,138554371571884),(712,1842040974185308206),(716,1842018981268070406),(717,117658952589458),(718,13503584176538181550126),(721,10000318516),(724,6936804515419081547828),(725,1130504672546816052),(726,8275532637153536919841301003255852),(728,124258572877960),(732,37480611392548597437677605),(741,75566940541929766276784181),(754,954845043612090420),(777,32038969469262118080741398),(778,2576145826152753955805151369797664),(782,116556286443604),(785,14497259667),(790,172882219891467664330856289539106498002976),(794,1153061709319864381),(795,648579925502402580),(796,9371959417022582866041),(798,69825901010985),(800,15503491205),(801,46733271146501),(805,9445872500154771120212),(807,1153061708313116862),(808,131401304367238),(818,1013427578130948217),(819,1751936540138848260),(820,1769950940997263366),(821,3557081110),(822,508960090515693600),(824,1823994134176776196),(825,270245117720600596),(826,1017903684128817244),(827,19948751844240868136501252),(828,14647097636781151133702),(831,468430992672604201),(833,139104932864213),(835,3252517),(837,3350821),(838,3186983),(839,459414994304696340),(840,3252519),(841,123709353992340),(844,1013431976714764433),(845,9445881521099732934719),(847,1819512527466643500),(848,1842030525603495980),(852,3219773),(854,2990397),(855,4612235519711716900941),(856,14832804046),(858,3318085),(860,1148538314254712982),(862,3252551),(863,3318087),(865,38387305779774817938227237),(866,14942340130748496445506),(867,14610298737421724516418),(868,8486515701484524347494),(869,508967238012510225),(870,29140413915141),(871,17114554581),(872,9335088446873300566118),(873,69826572050464),(874,3318097),(875,118761216049287),(876,1040455223410819208),(877,102815344263220),(878,3318109),(880,3318111),(883,1842018981268160520),(884,508960089911697440),(885,1148557008301678808),(886,15839158436),(888,1013431974700933262),(889,9408879931166081867983),(891,3285357),(892,1035944469373296661),(894,8117549295912521187534),(896,2535581007852476854415173825634308),(898,118211795271732),(899,9798992004),(900,563012082338471996),(901,1121517267790217412),(904,2150098844208105591415719610859524),(906,1139537163924217958),(907,1139533865389334624),(912,8389484597),(913,139653480636622),(918,262463237744544753136515039236),(923,1117012568181407864),(924,112713230590088),(925,4026966036),(926,1013422626436186257),(928,4169459613796068098093),(930,1819516378978680864),(932,2751643665),(933,2535563673064448523059526073942048),(934,9261373532570748764310),(935,138553633415364),(936,68725584339004),(938,9335160511064878801074),(940,5704736821),(943,4686036006805034360880),(946,68725986992208),(952,954809304517779488),(960,138555176222816),(962,1139533865390080096),(963,990910679572594801),(964,508963938873499696),(970,7583809553),(974,14905541230839514701856),(976,12683968544),(977,53332488675413),(978,1148557008301646014),(979,382843355748802580),(980,9445881522749001416894),(982,8707881108122894729257),(986,218257487486980),(1001,9408956494009484279928),(1014,1135033558257049705),(1022,12819111996),(1024,2535581006945450578922960612229140),(1033,8486511146749217382421),(1034,1139548160517644476),(1035,46732801212438),(1038,69827377741886),(1040,563009333223923780),(1041,69825297276990),(1042,46733271146546),(1043,5704745013),(1048,123709488226454),(1049,5838733332),(1050,572024230469492798),(1051,77078097834466849771208864),(1055,3210111805280430899204),(1056,1139532215988371540),(1057,1130524467246309524),(1058,4161183766),(1060,118760544469125),(1061,9408839395470833500310),(1068,1143994579432841342),(1069,8389091360),(1070,262472306053458114634320543810),(1071,1148557009912299708),(1074,4464621033075656753200),(1075,15503909030),(1076,127008023158934),(1079,4685981958661636341798),(1080,122060287959175),(1081,8523825246),(1083,16711868600),(1084,1148557008301686972),(1086,3557064724),(1087,5132068656567198261872026636910624),(1088,136905774579798),(1091,968383332164452484),(1092,1148554809278431448),(1095,1139529467276443796),(1096,120960776315013),(1097,2535581006945450601451405787480096),(1099,1108004270019068039),(1102,140754468946125),(1104,1040440377453437063),(1105,123314603042287727034376258),(1106,9335052421375286984858),(1108,20771337592412197324946041076980236332),(1110,15167946885),(1111,1139529467276443853),(1113,62126568054816),(1114,69826572001312),(1115,572019282063188009),(1117,68725181653069),(1118,69827377725500),(1121,1108005919353659542),(1122,8523235366),(1123,4026966052),(1125,13540387581146570522690),(1126,17614360195764928003663795611616059396),(1127,1013431976446238880),(1128,12818104342),(1129,563012079385419817),(1131,53332421566486),(1132,5570347030),(1133,138553633374404),(1135,112710680453255),(1137,8523218976),(1139,16980336855),(1140,6510051376),(1141,16980394189),(1142,139103389196452),(1143,9335160511064274591891),(1144,4161183782),(1145,954829648503300180),(1146,69827377856604),(1147,8523259942),(1148,54431530385428),(1150,46732801359908),(1152,12818202662),(1153,6510329948),(1156,562979093835259945),(1157,1121517267924459716),(1158,6510067772),(1159,68725986803765),(1160,68723637919776),(1161,140754200477909),(1162,11207688214),(1163,21103786620225480697436294949458362421),(1164,68723033899040),(1166,1148555905367113890),(1168,68727664943149),(1171,8389304373),(1172,1787965337157812228),(1175,3557031941),(1177,53329065574417),(1178,5839142982),(1179,8523395679381877678133),(1181,68725651447861),(1183,81919790981188),(1184,124259109470341),(1185,1315097823993462788),(1186,5704687652),(1187,68726724927508),(1189,1783483730447679532),(1190,495453140528119846),(1191,9076838540038333137031),(1193,563000536661000252),(1194,1157562001888608368),(1196,140202498285778),(1197,563012079989465129),(1198,1139548159443697837),(1200,88253540411941717050294276),(1201,16980435149),(1203,5839044646),(1204,53332153114677),(1205,108308070047826),(1207,563003286044188704),(1209,9408965512754617868478),(1210,62126433837088),(1211,3136315798696392441860),(1214,563000534983155732),(1216,936836693155217543),(1218,1148555360443424943),(1220,563017031214342189),(1221,311992929939422362203222278210),(1224,62128917282833),(1228,37480722203628425615786028),(1229,140754200477921),(1233,9372080965826292457557),(1234,139102651064468),(1235,572024230469492830),(1237,1139547059529613432),(1244,1153061709319823535),(1245,8523287566048020906046),(1246,9445872500154570481824),(1247,69827377872990),(1249,9445746394417134698656),(1252,1108012517093523543),(1253,5132068671379934140420398895186082),(1254,1144032512986611838),(1260,9408852906269715513494),(1262,1153045214095073440),(1265,544992182982221832),(1267,9664077865),(1268,1071978770998018193),(1269,1139534415213011092),(1272,69827377872958),(1273,47831507533831),(1274,77380661420849020723937302),(1275,77380661402821424854696098),(1276,1819512527668027438),(1277,6936754982421592703109),(1278,140204444491960),(1283,27808430166965953937588228),(1284,507923),(1285,81919321194564),(1286,53332421550148),(1287,572010485097603104),(1288,2150190453584585937947240675246101),(1290,47833453936662),(1291,1153060608063275196),(1292,68727060406304),(1293,631425591586668718407550746814),(1294,1148536666665402575),(1295,1117015317564457080),(1296,8523227183),(1297,572019281995571222),(1299,936845490254913669),(1300,172884213875458018691234231915361341915180),(1303,8389484636),(1306,15101239444),(1308,8389361723),(1309,9408965508355497582782),(1310,9150521906049252991096),(1311,5922721114836959459402475278508036),(1313,1148557009174143191),(1314,8523702334),(1318,127008492937429),(1321,3154378774),(1322,68725651120160),(1323,3837386691975785865248),(1324,1135029716073300092),(1328,8523595835),(1330,932340241360101512),(1332,572024229395554336),(1335,2751725575),(1336,468396903785209861),(1337,1153060607593136290),(1338,127007887630356),(1340,972895727079120967),(1342,1153060607593439420),(1343,981902929958592674),(1344,1116968032187777040),(1346,1819512527466668073),(1347,1148544913740849359),(1349,981902380337037398),(1353,9335115471767049961634),(1354,98531513050719486512644174),(1358,122408425186410819356295234),(1359,119688342092277903713206338),(1360,1004420928631717972),(1362,2804215871770080878596),(1363,9335034404227595763874),(1365,8523833382),(1372,118761014304901),(1373,68722698330144),(1374,999919526551486606),(1376,972891332254245000),(1381,118761216065669),(1384,8523825262),(1385,77380661420849021262217422),(1387,1013431976714739857),(1389,6493974569610130817159),(1390,69826572460073),(1393,549493036985049138),(1394,1040491),(1396,200665972908036),(1399,6912622639),(1401,2150190453584585924434242635448324),(1402,4026900497),(1405,563003285440143392),(1409,1153045214162182304),(1410,1035950524204638342),(1412,8523751441),(1413,882795695307456572),(1414,508966138500882449),(1415,572019281996005438),(1418,107761266991175),(1419,16577495204),(1420,62129319518244),(1429,1004422578101199045),(1432,14905478176593488027680),(1433,9335169523762027266236),(1434,62128917037073),(1435,69826572509225),(1436,1148557009912316094),(1439,563003285842878496),(1440,123314344747336099095494722),(1444,9335065929974743187652),(1445,68725986992195),(1446,6509740052),(1447,10847144909993683369990),(1448,572025879736934462),(1449,1148557009039925468),(1452,1010196854899879905402200621122),(1456,140203236540623),(1459,32039928803546090067722260),(1461,29139809861637),(1463,15973802199),(1464,468400752277233669),(1465,29140078297108),(1467,9408979023553500029150),(1469,1139548160517439581),(1473,477429394961874964),(1475,15503892644),(1476,15839436964),(1477,8523317296),(1479,17593662578695),(1483,6308945939),(1484,53330475081745),(1485,17181909207),(1487,9408979023552627589282),(1491,5839044627),(1492,8523849822),(1493,8523235350),(1495,8523259926),(1497,17114800353),(1502,8523538485),(1505,9076798001593970114695),(1507,1139547611433017560),(1508,999917878962077875),(1509,69827176570983),(1510,69827377897575),(1511,5838979125),(1514,138554371571901),(1516,4094124070),(1521,32038969451239472898433028),(1523,563003285440069692),(1526,69825498636373),(1527,5838635016),(1529,563000534513369133),(1530,16040902799),(1531,47834259144711),(1533,563003285574426644),(1534,69822545518633),(1535,311992929976338370547801489474),(1538,14314912119469337903108),(1540,5838782483),(1545,14430150804),(1547,1121518367436087494),(1548,9335178463333262827537),(1550,1148544911861473446),(1551,981897982156013608),(1552,29140078370836),(1555,32040297760945562395926534),(1556,1135044009590882452),(1557,309519165997544756919495245870),(1559,8523726870),(1563,1013429776952729733),(1564,1022438075987951764),(1566,69827377725493),(1567,15503892517),(1569,252559716987521837668862312452),(1570,8121049129),(1571,15089828503949330661380),(1572,963887429252333654),(1578,136905774579814),(1579,1008926177124515936),(1580,279808000370424893023302664236),(1581,1819512527600820256),(1582,4575283464424686731308),(1583,495453140527947798),(1586,508963937866588197),(1590,13503521126143398363185),(1593,563003285440184340),(1594,68727060545581),(1595,68723436593188),(1597,1108016365720846471),(1600,56629010014249),(1601,10133946421),(1602,46732801130504),(1603,108308070047764),(1605,3557138452),(1606,68726725247027),(1608,9408979015306290307234),(1609,56628405936150),(1610,56630687735849),(1614,544996034964144169),(1621,15503188055),(1623,468400752277372945),(1626,3911115110478942609412),(1627,6510067760),(1629,5839044670),(1635,9150476864553676038246),(1636,508966138500743209),(1638,12027628455864977121286),(1639,1139533859148005463),(1640,77380661294670157846200361),(1641,1842030525804879918),(1642,68725986992181),(1643,2576128492272046993798198600974340),(1644,16912310364),(1645,309517049676330112222436499502),(1647,68726725238869),(1650,122604069830694),(1651,90713736257586),(1653,16980222097),(1655,8389042212),(1656,4161232934),(1657,1139540463332327612),(1658,68725584339012),(1660,8523726907),(1661,311992929976338370547667230786),(1663,222108462866476),(1664,4686036006805369921598),(1665,262472305979671137240172052546),(1669,3837138962656239214599),(1673,16980304085),(1677,47834259169287),(1678,7583686688),(1681,1139542110183596194),(1685,140200551743650),(1686,1153061709319471277),(1688,7231862348606625349765),(1689,68726725247029),(1692,631424986976103888759909777558),(1694,7674566190327542120583),(1695,10134478958),(1698,38387564236863727164506116),(1700,463924093772226582),(1702,1135031364133298340),(1707,508966138500735024),(1710,1139531116745236676),(1713,8389042196),(1714,1008875042450874421),(1718,2535563671855448907461402672087084),(1720,7583793169),(1722,9999712309),(1723,5839167541),(1726,828759099802173585),(1728,572019281996005417),(1734,56630687875113),(1742,75564874335436931207626914),(1753,130857387548838),(1755,25692699171557777468342276),(1761,140204712927420),(1765,1342316552),(1766,2751627281),(1767,262463237855265752722788368388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596744 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14041d680d100d9 0xbc23e876f029a 0x240c04b80370ece 0x9fa04bc02f08fa) (w 0xd2c2fa409d927e 0x51432a85e30002 0x11c3bc80970eea 0x1db2023c0370ece)) (q (w 0x7442ff800f134e 0x1dac00187750682 0xdc3b38049008e 0x11f40d48048812f) (w 0x1242ff802f016f 0x74404b84c7098a 0x1d9c00187750682 0x1dcc023876b006e))) (q (q (w 0x6c403e876c812f 0x11c3b580970ed2 0x114c2f38bc680fb 0x1f425687768173) (w 0x1f6023876b005e 0x1f43bc8217052d 0x11c3b580970ed2 0x12ac24d8c1e80fb)) (q (w 0x326023876b005e 0x1da422980f506d9 0x111c023876b012e 0x29fc41884d51792) (w 0x1f4255849b0192 0x1da4229802f0e5e 0x1f6023876b012e 0x1d9c25683c50eed)))) (q (q (q (w 0x1dac017847d006e 0x9fa017c07d008e 0x348c3184037818a 0x12b432b8a430f4a) (w 0x6e24c801a808f 0x1d5203ec6c31289 0xb54298409784be 0x3bc5e780c70e2a)) (q (w 0x185c0e781f90166 0xc0438c40c98002 0x47e330847081b7 0x77433c804b0a71) (w 0x187c4be894b0b7e 0x199a0a2c2bb1472 0x2d3a0aec0e701d6 0x5743358c850086))) (q (q (w 0x10e4a186850d1a 0x6063e580010fb5 0x10a0d4c33303b1 0x438d4043849e) (w 0x155c43741b18e32 0xb6c00787cf0faa 0x7260be802e838b 0xbd40e981d70ce5)) (q (w 0x11fc1af83c90d8a 0x53411f8557090a 0x17da0e8c0d10b16 0x1f6c32a88810526) (w 0x3c3e7818f038a 0x9cc29541d7805e 0x54043857f0626 0x17dc1138b390222))))) (q (q (q (q (w 0xb1469640878caa 0x195404382e51a56 0x7143ed888103ae 0x1f3c3a1802f031e) (w 0x227400a4087801e 0x178c30582270222 0x160431a41c58caa 0x19540e28d2b104a)) (q (w 0x244c26887bb049e 0x19542f180870e86 0x149c1a685f883af 0x5f425b849707ca) (w 0x5f616680870366 0x77600782fb0f9d 0x2cd41158d7d0e35 0x62416d814d11c6))) (q (q (w 0x5f40da87cd11ee 0x1f5404381d70fb6 0x93c369862c83cf 0x1f4401a81f3829a) (w 0x1f3c0da87cd0f2e 0x79c2f985f1001e 0x75c3ed817d03ba 0x2a2a01ac7d5010e)) (q (w 0x21e4b9865309da 0x9ea0bec1c1005d 0x156c04441b58bba 0x75e00887c68383) (w 0x35b20eec5550111 0x6f401741e7864a 0xb6416a8be2837b 0x88e06e827e840b)))) (q (q (q (w 0x8f627484e318ad 0x42407380eb0ced 0x3c3e7425f8206 0x120c24583b484c7) (w 0x97622c825c84cb 0x1c62098c5a30261 0x9b638d87270006 0x33d2138c14d0e39)) (q (w 0x340447a42738616 0x144c214847d05d6 0x5213ac147078e 0x2102145c4e109ce) (w 0xac401b42a78966 0xde2438be70822 0x73a157c0490929 0x3842f241cf8092))) (q (q (w 0xa1626b8284857f 0x1b42162c6590609 0x136411e42cb8e2a 0x9c60a48270847b) (w 0x2b5a168c15111bd 0x139c37942d7894e 0xb9e2f5831885c3 0x122174c00f1435)) (q (w 0x157c55342ef85fa 0xaae2af82aa85f7 0x4ca00bc01701ad 0x3c2a340d7840e) (w 0x81e2c982f08267 0x20da178c5610e01 0x17a405e42fd89ca 0x7f600681fc817b)))))) (q (q (q (q (q (w 0x6fa181c0031025 0x92401741bf819e 0x5de0bb802e8493 0xba0bac175005d) (w 0x1ec0174247848e 0x1d603a802e80f7 0xba037c06f005d 0x5ec017407380e6)) (q (w 0x65e0cb802e82f7 0xba0ccc199005d 0x5e4017419b8336 0x5fe0bf802e82f3) (w 0xba03cc079005d 0x6e401741b38366 0xbe0dd802e8373 0xa5a0c3c1a1030d))) (q (q (w 0x68412541bb8342 0x6860d082928497 0xa4e17a861305e5 0x61a14bc1c90a4d) (w 0x61e293852303ee 0x1f220a0c14d0281 0x8413442838506 0x36da082c0cd020a)) (q (w 0xe3418742698b92 0x1d40524305881e 0x4ca03ac07f0492 0x27ea03fc2e50b42) (w 0x4d469581370592 0x261424e413581ba 0x37419d85ab026f 0x5941f886708613)))) (q (q (q (w 0x112c1a184448633 0x1fec00787ea863b 0xc962438d328643 0xd060bf831b0921) (w 0x1eea1a1c57f1665 0x14d4335434589b2 0xd262e280ef126a 0x109c05980f10595)) (q (w 0x31dc0b882668697 0x2b2a0b8c2b704a2 0x2b2c38342518776 0x14740a583bb129e) (w 0x52e19985ed16de 0x1ef20d0c1a110ed 0xade06280d11826 0x176c20e847d12f9))) (q (q (w 0xc5c36b82bb0e9e 0x38406f80d90e0e 0x28ea06cc617018a 0x19fc2c485c71202) (w 0x153206fc18f0a7e 0x25021a7c3370336 0x48a1a9c51d02fe 0x6ca091cb0f14f2)) (q (w 0x61a1aac5f9166e 0xe245ff41878bb6 0xac014887c86bb 0x10cc1d8843086c3) (w 0x2a1467f8cf086db 0x1bc56d4375846a 0xc5c0c3870a86f7 0xdfe1d987dc830f))))) (q (q (q (q (w 0x25320bbc177005d 0x9240ff4387831e 0x14920ffc1790102 0x5f20bcc58102f2) (w 0xdba0fbc1f103ee 0x7942b742e385c6 0xe2e07389288713 0xbac32685fd0ad9)) (q (w 0x1c843ff438d85a6 0xe565b983468723 0x33d466f80cf071d 0xa241eb8c8c819f) (w 0xb6417a82310406 0x14041d685ad0d42 0x2d2c27e8afb14aa 0x80e2438a2f1472))) (q (q (w 0x2e7a118c46708d1 0xa262f584d7001a 0x31621c7c2530fe5 0x106a0a2c1450ae6) (w 0xedc1d0c6570c16 0x20c04680148747 0x1d2046c0a10146 0xde203ac49b186e)) (q (w 0x195c05d87a50ffa 0x2ee2c48a3a8143 0x24bc081815d1809 0x7e4127814d01a2) (w 0x9240c481b886f3 0x341698d2b11e2 0xe960728d388373 0x84e0fc82130205)))) (q (q (q (w 0x1ec42281b90749 0x84c0a3827105d6 0x5ac30584eb1296 0x25143ac87e70572) (w 0x57c5778927104e 0xa541bc87df0fba 0xe962f585ef049e 0x1e9c24581eb1549)) (q (w 0x24ec4a3864304d6 0x15120f5c0d10576 0x54c05883b387b6 0xbac64143b588fa) (w 0x252c061821313b2 0xae457781530162 0x249c41387590fe6 0xa241c8824f01a2))) (q (q (w 0xe9422984d7001a 0xb5411d88cc8723 0x93c48688e90e76 0x8ee0a6892f1a3a) (w 0x2bcc4a580c70425 0x24bc11d82b90566 0x1f140a6824f1a3a 0x1ef43df87930f82)) (q (w 0x2fcc29842138722 0x4fc23e80e51472 0x31c0b580e30372 0x1cec4638153019a) (w 0x1c6403d8295049e 0x17bc0508d710f92 0x114c26b87930f82 0xe443df82130f8a))))))) (q (q (q (q (q (q (w 0xaec14487c88143 0x28610983910142 0x38e04483790f99 0x4fe3f189690fa9) (w 0xb2c0dcccd50fe5 0x38c09f85550fba 0x1c5c0f587e681c7 0x38e05080e2827f)) (q (w 0xaec109cdc3076d 0x28407188270562 0x7fe2c081fe81c7 0x19da11dc31b1a61) (w 0x32406382b915ea 0x15ac419892f020e 0x1eec3df879301de 0x24bc09d40c9829a))) (q (q (w 0x1f240778d630ad6 0x1f043de814d0192 0x38c3dd87bf0f26 0xf6c28940c98142) (w 0x12b426f864b02a6 0xdb4265413b8cae 0x642e086010862 0x31c3348af30dc6)) (q (w 0x2bbc2b5810505aa 0x3bc1278bcf1ac6 0x1f04319813b0f92 0x38c3dd87bf0f26) (w 0x23cc06484f10142 0x52050c0e30f7e 0x7fc473849d130a 0x182c2f582cd19d6)))) (q (q (q (w 0x1b4067898a8193 0x25bc1d688bb14aa 0x38e19a8bc2819f 0x9e414085df0b46) (w 0x112c27b857a8277 0x8c23e840f07d6 0x42412f8b67003a 0x39423e834303f2)) (q (w 0x342f7810316ce 0x15ec07b87068513 0x17742ef855111d6 0x8c47c8a568597) (w 0x314084825f0512 0x7e40e482cb04fe 0x239c1fd82cd001a 0x17ac275814d0dd2))) (q (q (w 0xa5a011c60b1832 0x3dc18e425f8616 0xa2614b85510e0e 0xb2e2ee85df012a) (w 0x8a18ec5850029 0xb0448640238142 0x1aa42cc8103050e 0x5340c986bb0d82)) (q (w 0x158c2b2853b152a 0x2241b481cb038e 0x11fc4cc419383f2 0x26446b8858d03da) (w 0x34aa0e3c6cb161a 0x343268ad314ca 0x175c14441cb82a2 0x1ec143c1cb0baa))))) (q (q (q (q (w 0xfec2f581c70e52 0x198c0a686e914b2 0x18cc2f781930046 0x3172011c1f90142) (w 0x21942db83d103da 0xb4c16a8a3b0b12 0x35c43ca82431a3a 0x32438e41938292)) (q (w 0x1f9c305800d0326 0x19c1c5419389d6 0x8c0c941c79296 0x32438f40238142) (w 0x1f743f9860b1832 0x8e00680a10046 0x185c66c81f91125 0x97a0c9c4871472))) (q (q (w 0xb2c0e580370baa 0x9c4275807b0392 0x47201bc5eb0326 0x193c2d18bf501ee) (w 0x1e5415882d304fe 0xa1a0e5c4eb1ae2 0x1ec27585eb07f6 0xb2c0e5871d04bf)) (q (w 0xdc2f581c909d6 0x8c2f786170cc6 0xfac4bb40238142 0x3dc07380670896) (w 0x42401f8335006f 0x1c9406285a3169a 0xb3406482cb04fe 0x7240a681cb89d6)))) (q (q (q (w 0xa1e00688090bd6 0x18cc0a680cf0ec9 0x121c66c81f90112 0x8c3f182870c2e) (w 0x174c13f40238142 0x8840cb80870b46 0x34ac24e8247005e 0x1d0c0e48ceb03fe)) (q (w 0x1c6c03d82cd0c16 0x33e044860b1832 0x5340678193076d 0x8c04487cd0142) (w 0x33c04487d4819f 0x126c06140238046 0x1ec34c815706b2 0x33e229800d07ce))) (q (q (w 0x168c0cbc0790681 0x7d2143c36b091a 0x16f20fac4830c32 0xa2666f8d571152) (w 0x149418585dd0139 0xcd62b8809d8a56 0xac415a81f50512 0x34746b882430a5e)) (q (w 0x5ec5e4827e83eb 0x54c24685a30186 0x3426b836b0162 0xb9c00a417b88a6) (w 0x54c0bd88cf07aa 0x114c00684d70162 0xb9e011817b8142 0x20405182470939)))))) (q (q (q (q (q (w 0xda603d89810116 0x168c1a0c3410e0d 0xde603d801706d2 0xde20fac14903e9) (w 0x7240fa826d07ce 0x137c3cb86650bde 0xedc04487d102a6 0xb9c3e787d50742)) (q (w 0x8e05080890046 0x424443803f006d 0x31406e85a3169a 0xb34064827f0e3e) (w 0xfec0a681c9001a 0xde27585eb0596 0x121c12f89910e3d 0x17bc01b87ed0cc6))) (q (q (w 0x8c05085550fba 0x80c0e587ec806f 0x7240a6800d0bd6 0x28401180370fc6) (w 0x15543ea403782f6 0x72e000871502f7 0x1f743e784870f45 0x1fdc1818b8283eb)) (q (w 0x7e40fa85550faa 0x254c1858b0a83eb 0x72c0fa83b68407 0x1b220e5c0370046) (w 0xdc0e5800302f6 0x32438c40238046 0xde39f860b1832 0x2c344c886191ae1)))) (q (q (q (w 0x1f24331825f0e32 0x155405085ef006e 0x8c3de87bf0f8a 0xdc0b38286806f) (w 0xa8401740378142 0x2e9c0c483230a6e 0x41c00380611812 0x3bc2b58833003e)) (q (w 0x5343c981c90aaa 0x2842f787bd08c2 0x1efc3e280370f76 0x1bb413f40c98046) (w 0xbdc2db82b10ae2 0x62429b802f0456 0x1c0308c09174e 0x20cc00f8107018a))) (q (q (w 0x15542b580ef0392 0xafc00b834082f7 0x1ec180836909be 0x51c0a4871907ce) (w 0x1f143c9817b0e7e 0xdc3dd80a10192 0x1f32011c0230f7e 0x5f201bc7dd03ba)) (q (w 0xac419a40a180f6 0x5ee0bf86408193 0x77c1fe88ef0e0e 0x14744758179002a) (w 0x72e43381990336 0x21f4021814d0471 0x7ac06881f90fce 0x14b428e8b610396))))) (q (q (q (q (w 0x191c4e540438bd2 0x15342ee8a170c5e 0xb1c30585e90a9e 0x177c4e5862e83bb) (w 0x19ac16980e5017a 0x540ee818911e2 0xb1c275860b033e 0x3402140bd91ce)) (q (w 0xb1c6ce40438046 0x139403f8d2b0bbe 0x23ac0cf801512b2 0x2d841db860b02f2) (w 0x8c006851d19aa 0xc1a021c043027e 0x276409583ff00b2 0x114c20183330352))) (q (q (w 0x23ac14282a48257 0xeda09fc6570036 0x14745b0813f03d6 0x8c09580030bd2) (w 0x8c09587d5001a 0x10e0218003001a 0x17a428e8b610395 0xc2c410413f801a)) (q (w 0x72429285270ae2 0x96413c41a98a3a 0x776465859c8397 0x7ae03980790e0d) (w 0x1b9c67f809905e9 0x7e41e5836f0d8a 0x9240524099829a 0x2620fac1510102)))) (q (q (q (w 0x4fc0114099879e 0x8e60cd8706827f 0x5d412fc8670c82 0x1fc1fd89f702eb) (w 0x4fc3318a59050f 0x17a400686330bde 0x6a2150c0430046 0x13ac14342bf890e)) (q (w 0x17bc15086170cc6 0x10c01185e9001a 0x12742d08086850f 0x14740bc88eb1a56) (w 0x1241db860b0bd2 0xa1c0218023001a 0xa860218023057e 0x122c49a8cfb1391))) (q (q (w 0xfb428e81a90906 0x1f7c3e687170fce 0x17a431982a10f36 0xa1e14380430046) (w 0x66c03780f700bd 0x4ac143406f867a 0xa120cdc00d0046 0x56c5a982a50afe)) (q (w 0x17a400686570136 0x56e14380030046 0x44c150cb610029 0x6a423e8153025a) (w 0x149c137839f17aa 0x8c28e81c90a4a 0xa1c0ad83b70086 0x4fc3e441138336)))))))) (q (q (q (q (q (q (q (w 0x28438c412d8226 0xa544748d710456 0x4b415d8cef02d6 0x44c3e287bd0bde) (w 0x1eec296834a8143 0x4b601181130142 0x8cc34581710d41 0x534474837d04b6)) (q (w 0x4b41db813f8576 0x1e4c3e080a10f76 0x28608987c50f7a 0x1634880051251) (w 0x239c4dc831d13ed 0xd2c3dd8345008e 0x14b400686570136 0x44c05080230bd2))) (q (q (w 0x4b6006812a808f 0xc7c383415b8046 0x1cf404183a7021e 0x2a1c09e80150252) (w 0xc5403780b10a3a 0x31438c81530162 0x1f1415d8d631ae2 0x11c05080230f92)) (q (w 0x4541b2406f8226 0x170400c80a1849e 0x19ac1048c431a36 0x1a3c07780cd018e) (w 0x1f2403787bb179e 0x8c296824f008e 0x6608987930f82 0x1fc1fd81750939)))) (q (q (q (w 0x8c00686331542 0x77a023c1130032 0x44405586250236 0x142c00a8d2b09ca) (w 0x7244758b610a4a 0x182c2f4800d0a3a 0x8a2037c0230032 0x664172808f048e)) (q (w 0x16441be408f8b42 0x3bc0a6874b14a6 0x12740f081f5078e 0x8c006807b011e) (w 0x44c00c87930f82 0x12fc25d8cda821f 0xddc68e84ff05ee 0x1c640a7824307a6))) (q (q (w 0x1f143c987c1021e 0x1f2402387bb0f7a 0x56c023c11300de 0x4c403a8706821f) (w 0xf54124808106f6 0x55426f8017093a 0x1203ac719011e 0x41c00f894b046e)) (q (w 0x5242978d1d10b6 0x1bc3e4807501de 0x1f04011852d001a 0x11c3e280190f26) (w 0x16089810f0f76 0x1ed46108d1d1295 0x1d640a6881701aa 0x1462281f901a2))))) (q (q (q (q (w 0x54406886368033 0x13ac16980e51a72 0x1f546408c930bd6 0x182c00280190fde) (w 0x5bc5f140238002 0x324c58c82d502da 0x1f743f18aef1902 0x31140fc824f0046)) (q (w 0x1d343264023800a 0x334416980e50646 0x11e2f58c811926 0xaec4ad838d12e9) (w 0x17ac27580470fe6 0x156c2f780230cc6 0x28e40a24047800a 0x24243a8832515de))) (q (q (w 0xedc3e784870576 0x93c2ad81c1008e 0x8c0028c4503f2 0x1f9a023c0230a0e) (w 0x8c023806f9aca 0x175c19180de8047 0x11e2f584450886 0x135c64980e508a6)) (q (w 0x1d600285590046 0x8c03a8927071d 0x8bc2b8806280eb 0x1ea42c482d30b6e) (w 0x18e32b823f16ee 0x1c446b182b10425 0x104010816d0152 0x324c57789e31632)))) (q (q (q (w 0x1f4411f824f031e 0x1d436487d50f2e 0x8e00280230006 0x2f203ac6790e21) (w 0xca2047c3330aba 0x373438e88e70aba 0x1400c815f00de 0x2ac04740198046)) (q (w 0x344499872509d6 0x1400688090c16 0x1be00c87e30046 0x1bc047c6170a11) (w 0x8a00cc0190fc6 0x19aa00cc019025a 0x258c00a406f9a16 0x34ac23b81de8153))) (q (q (w 0x67c00a895d12b2 0x1fc163855d12c6 0x156c60c81b1001a 0x2ae30587cd000a) (w 0x2ac27684e50151 0x17a4305851d0b96 0x140e080190046 0x2a427d83b68153)) (q (w 0x140e087cd01a2 0x15fc5a940a98032 0x7042ad8063050a 0x17a404d80050036) (w 0x252c03780748037 0x68c16a82d90e5a 0x1cec06580d311a6 0x8c00d83b70576)))))) (q (q (q (q (q (w 0x8fc3e887970ab6 0x1400c81c10152 0x12466a87e28037 0x6400d87d50006) (w 0x317c16980ba8033 0xb0200dc18f051e 0x16dc0f6857d0d5a 0xb4c14d8a3b0b12)) (q (w 0x8fc4ba86e905ea 0x18e19c813a8047 0x142ad814d0045 0x15f2011c60b0032) (w 0x6ec031406f8dee 0x142f585ef059a 0x13ac01187dd0032 0x15f45748a0c8047))) (q (q (w 0x16dc1e481ed1332 0x2964327406390ca 0x1ba416980630b12 0x5344748cb701aa) (w 0x1f9c3f987b30cc6 0x18cc2f7823f0046 0x2f0a011c0050ab6 0x25da031c707110e)) (q (w 0x3fc080828d04ae 0x63c4f1806900ca 0x15c40cf862e80cb 0x4cc2c4859f0b6e) (w 0x25d417a82b105a6 0x142ad823f0046 0x157400a40758c16 0xcec383809b85a2)))) (q (q (q (w 0x1fc1fd88e7093a 0x17bc03a82710376 0x8c00c8005001a 0x78448e407589d6) (w 0x296403f81cd05d2 0x23a468e82d30536 0x18cc11f814d196e 0x1f9c00c8023001a)) (q (w 0x8e00280750ffe 0x8403ac2f10511 0xe1c58c89e30b1e 0x2a62ad8c75047e) (w 0x2ae011814d0325 0x347415e82b500e9 0x1d611f855b12ea 0x2a611782b50151))) (q (q (w 0x18a05dc0751631 0x35405d4063801a 0x643ee87df0f36 0x2ee0558023000a) (w 0x14f405d823f00c9 0x156c2f587dd031e 0xc6205dc0ab000a 0xad467f82890c32)) (q (w 0x34744ba82f5057a 0x156c06a8a6f047e 0x1f7c3cd8023017b 0x26a055c0ab000a) (w 0xcec031870707fa 0x9c41fd807f13ee 0x342f786630376 0x185c2f58019000a))))) (q (q (q (q (w 0x13ac01180bb0156 0xc8c2eb81d88047 0x39426b82250036 0x4ba023c4d7008e) (w 0x30c0ec409b8592 0x2ae26b85d70c22 0x123400a833b026d 0x2ac2f581bb0162)) (q (w 0x342f78453119e 0x8c26b80050032 0x2ee2d185a88157 0x8e01181530155) (w 0x2ae0c280770475 0x5ac33883750355 0xb3400d813b01ce 0x156427585eb0c16))) (q (q (w 0x281c639401b831e 0x6c404848715f6 0x17ac2ac818f0a7a 0x29bc06a85ef0376) (w 0x1eac3f18019029a 0x8c3fb800509d6 0x9e42ef80628037 0x12741ea81830676)) (q (w 0xfec00d87ef00fe 0x342f781bb09d6 0x8c2f58019000a 0x156422980468037) (w 0x233c00a407f8fde 0x54c22982e10187 0x135c002807f0162 0x188200dc0230036)))) (q (q (q (w 0x28e417582d905e2 0x8424380750152 0x8658c823f13c6 0x23a468e8bd90b71) (w 0x8fc58c8021029a 0x1f343e887970032 0x140c781c10036 0x19407f88d88043)) (q (w 0x1f3a011c18f13c6 0x140e0801b0042 0xcdc0ce8c1c8043 0x2ec0e681e1093a) (w 0x347405e82b10536 0x5344748cb70376 0x6400685ef047e 0x6c3e687d10f2e))) (q (q (w 0x8601080050382 0x168c38380950135 0x153c2d08337093a 0x14742a885e90a96) (w 0x1d628e87ad00cb 0x1a1c0d781730355 0x355c14486c70316 0xa1428a407f99be)) (q (w 0x195c37589bd07b6 0x2f411f8022812b 0x16dc45d81dc8047 0x32e11f8cc91aae) (w 0x32c03ac57100e9 0x1d4416c80230f9e 0x1e5c0068633045e 0x643e883a3047e))))))) (q (q (q (q (q (q (w 0x84002855b0382 0x22ec03f40238036 0x1f3c03a823f1992 0xbac15e82b50152) (w 0x8fc1d180bd0046 0x7043cb87d10042 0x64002800d0ab6 0xe0435b40198036)) (q (w 0x32d418784bf06da 0x102446d8029070a 0x1474177840b0616 0x1f8c2ac84870fde) (w 0x22402483ed0002 0x643fb87d50006 0x1efa00cc0050036 0xf3462e401b8256))) (q (q (w 0x16242db835f03da 0xb4c16a82d90ca6 0x53447482f51542 0x156c31987c90c16) (w 0x1f1411f87bd0bd6 0x38a010c0050032 0xb4c32680bb0bae 0x23a465b89190562)) (q (w 0x198c55081bb029a 0x17bc11f80210c2e 0x142f587c50c66 0x6b2010c0190f7a) (w 0x29c40ae80fd0d0a 0x114c023801a8047 0x1f14010855b001a 0x13a00dc0050032)))) (q (q (q (w 0x32541a587c9029a 0x143e287930f82 0x6c00c87bd0f76 0x1aac03785b68043) (w 0xa6c0e682c10422 0x12744c283288053 0x54417e802903c2 0x32dc169800d0a5a)) (q (w 0xf343e08c190e32 0x8447482b110fe 0x5342ad87c90c16 0x1ef43e28005047e) (w 0xf3461340298032 0x21fc5d380290792 0xac406280070942 0x2d340dd8a6f003e))) (q (q (w 0x17bc11f814d11d2 0x182c01087930f82 0x156c07788d70f92 0x1eec3de80050f8a) (w 0x28fa003c0190036 0xaf4345859116e2 0x534474837d1002 0xa62ad823f196e)) (q (w 0xf344518c27188d 0xa400340478792 0x1e4c3e087bd0042 0x6c3dd80050f8a) (w 0x32541a540078032 0x64002801b0f76 0x6400387c90742 0x18841ae84308043))))) (q (q (q (q (w 0x17043008cc91aae 0x8fc15e89210aea 0x1a45b88bee8053 0x2e9c3c4832a809f) (w 0x63c0c6872d172e 0x33fc35f82d5047e 0x19c2034c0ef0052 0x1a460481af046e)) (q (w 0x13c077802919fe 0x13c12a855b047e 0x3bc2ad823f0052 0x1eec27880210053) (w 0x1f043c987c50036 0x1c00c8633000a 0x5940738b4c800b 0x2aea003c1f90ce2))) (q (q (w 0xaec02a4019846a 0x2d3200dc2d905aa 0x5341278aef072a 0x534497873b0566) (w 0x15626d80048043 0x12a2034c7b50cd5 0x6ec26e401b8036 0x13ac02a406f8bde)) (q (w 0xe5c1b9841e80ab 0xccc434835100b2 0x34188844f07ee 0x68c02b8dce80b3) (w 0xa2a03acbfd05b6 0x21432a860b113a 0xbcc48b863e80ff 0x3403f4085809a)))) (q (q (q (w 0x11fc3628b308113 0x1d12054c14d090a 0x32d205ec6c519a6 0x32e3d3826b0056) (w 0x11fc05484c30109 0xb6c0a680d1090a 0x2d0466980ca810b 0x18fa065c48508fe)) (q (w 0x32e06584c30b2a 0xea415883430e6d 0x11f447380a9104a 0x201c3d787fb09e2) (w 0x2f45a040d3849e 0x339a05ec48508fe 0x2ccc29580df8562 0xea439b857f0626))) (q (q (w 0x11f412788e7017a 0x201c3d787fb09e2 0x38c16c80d281c7 0x2bbc06540d3829a) (w 0x202c068824f05b6 0x32e0fc87f70fde 0x542bf8cf311d5 0x2a413383a90562)) (q (w 0x38e068824f08fa 0x175429580df0c5d 0x542bf88eb0626 0x38c16c80bd0752) (w 0x11f4401824f11ce 0x29140f940df83f2 0x1fac04240e385b6 0x32c06f800f01c6)))))) (q (q (q (q (q (w 0x3c22b81f9034a 0x75c042c14d01a6 0x3403f87ca8197 0x29fc560801480ff) (w 0xe7c54940d3801a 0x7d4052835b048e 0x544069808307c6 0x2cd438c807b11ce)) (q (w 0x1f1403f845705b6 0x3423e80850196 0xe44738b2a80ff 0x32c03f800d1216) (w 0x33ac38c403988fa 0x13a417a80150486 0x1c1a03fc8e70f8a 0x176c0bf844501ea))) (q (q (w 0xc4c2bf88eb0a56 0x2122041c8710bce 0x11041ff870700f2 0x216438808314fe) (w 0x1f1a052c14d0439 0xe44068487007a 0x34197890a807b 0x58206fc47d0197)) (q (w 0x150c42584430bb6 0x35c438c40f5801a 0x5207ec2bb1572 0x5207fc959143a) (w 0xff421f865304a2 0xb4c07e80ff0bae 0x1e43e280f51222 0x2a84224820d0e0e)))) (q (q (q (w 0x5342f3847d0f96 0x2f3406f848708ae 0x37c243861d0f8a 0x176c07f40f5807a) (w 0xd6c29585270732 0x1c1c03c831b02fe 0x11f452c8449041a 0x7cc40884570bce)) (q (w 0x1ecc3ff87f31012 0xe406f80f50f92 0x1dc201cc03d001e 0x121c0a6851b0576) (w 0x229201ec47d0072 0x2a1c00a83fd012e 0x19142f6851d12c6 0x219c1108a730cc2))) (q (q (w 0x20343f884f116de 0xf6006847d007a 0x2f405481c319fd 0x121423f814d0d8a) (w 0x1f1c403814d0cda 0x25e3fd87af0022 0x74404b87891315 0x109c403823f0aae)) (q (w 0x11fc01c87af0ff6 0xf400887c7090a 0x33ac05f8014807b 0x115c04bc00d11ce) (w 0xf40d080388153 0xf612987dc8073 0x11f406580b90f79 0xf6c28740bd8072))))) (q (q (q (q (w 0xb1426b805c817f 0x11545e687cb0cb2 0x32c30e87c50f7a 0xe423e80bd0f02) (w 0x3c31e803c80bb 0x22604487e8817b 0x21205ec47d017a 0x179c16d88e70876)) (q (w 0x2f4007803d0fc6 0xb3c0ff403d801a 0x22422b803c810b 0xf605c803908fa) (w 0x17401e89270f01 0x5fc456403d8072 0x54c47380be80bb 0xe43f2808989b2))) (q (q (w 0x1f94229803d08fa 0x145a05ec03d0072 0xe43f2865d02a6 0x2f601e80bd0c66) (w 0x1f9405e83b5101d 0x1efa01cc039007a 0x1f2a01ec7f3090e 0x164c51440bd9346)) (q (w 0x32e03c8176817f 0x1fc425c8333126d 0x1fec01c81f309fa 0x37e403814d0f5e) (w 0x14041e4846b1315 0x3440a686e909fa 0x1fec40387af084e 0x443e380df0072)))) (q (q (q (w 0x340ef40df8fca 0x3f600682c681eb 0x127207fc00d14fd 0x346484101801a) (w 0x44e0068d2a821f 0x221a028c00d00a1 0x341844115801a 0x4a600681348237)) (q (w 0x1f1a006c00d00c9 0x35d420f40659276 0x129c22683f70576 0x203401c806501be) (w 0x12b4229808880cb 0x19603280df0113 0x93c504875915e5 0x1f60c7807c81bf))) (q (q (w 0x4ae0fe85810225 0xbec07f83b9182d 0xc5c28d8d5d045a 0x4be22b83f7115e) (w 0x2cd407280a90e3d 0x3c09787bf102e 0x3c3fa82db029a 0x39404b413180ca)) (q (w 0x1c6403d80d2812f 0x239c03f8b350106 0x4bc16d8457029a 0x7e4071407f80ca) (w 0x1ec67580d28107 0x1fe041807e81c7 0x26445a680970e55 0x115c09787cb01a2))))))))) (q (q (q (q (q (q (q (q (w 0xe4032813100fe 0x13407581c680ff 0x1c7436988170212 0x322c3ef81f904e2) (w 0x1ef447380e302be 0x115c03f87e9025e 0x115c2f383bf00ca 0x1be46b1407f80ca)) (q (w 0x209c3e54083979a 0x2f1c3c082bb0106 0x3c03f84f103aa 0x1fe03284570bce) (w 0x30f4404812f00c9 0xe1466b40838072 0x110c38380ff003a 0x12e44618871041a))) (q (q (w 0x13f407280eb01ce 0xe404187c5102e 0x1fdc3d584570bce 0x1f8c0a6880b00ca) (w 0x249c3e2401d80fe 0x13c40ea8bc70f02 0x115c2f3807f003a 0x924065401d80ca)) (q (w 0xa341f485870312 0x14ac425839901ca 0xc6c1ad832d0bb6 0x1e4424805d02fe) (w 0x13ac224820d0e0e 0x115c0d282170bce 0x76032801d049e 0x7600e81a100c9)))) (q (q (q (w 0xf7a01cc1b90f7d 0x35dc3eb405d87b6 0x4600887c7003a 0x74a032c0670ce1) (w 0x194203cc2f315ea 0x87c2a5854f066e 0x1fe2f4851d16c2 0x712041c59f1b65)) (q (w 0xd43ec409785a6 0x12cc1568186806b 0x38e00880cb88ba 0x217c158809705e5) (w 0x149c2ed870a812f 0x16c0248159062e 0x4be22e84b3034a 0x1fa2098c3dd0029))) (q (q (w 0xd40d2812f177a 0x4be008845d003a 0xd6c38585db0e9d 0x1cc099c45d062e) (w 0x1b5a09ac45d0f0e 0x30a42178501078e 0x11f4258845d062e 0x1e040a68135026f)) (q (w 0x38c097c011025e 0x4d6448818681c7 0x440a681370532 0x1e02071c12f01c6) (w 0x4bc07180110196 0x38e0a680968197 0x38c153812b044d 0x16c0c085e30caa))))) (q (q (q (q (w 0x4401a80490f92 0x12406587bd003a 0x32e00e8011006a 0x202402d80971015) (w 0x1243e284b3029a 0x7401a87e31012 0xca04bc0110196 0x32e00880970d06)) (q (w 0x117c0d28bbd0301 0xd406580970066 0x1ac2019c01d0022 0x4cc1ab833f0662) (w 0x3c18b862303d6 0x185c008801d08ba 0x5344ba40978066 0x12c406c8c288197))) (q (q (w 0x25c22e8617026a 0x1f7204bc0110066 0x352401d40398072 0xaec0a6870901de) (w 0x185c01c87c10f26 0x25c00e80b5001e 0xe6019801119aa 0x2d401c8d770f79)) (q (w 0xe60198097003a 0xcc01c808f0fc5 0x174404f4039812e 0x117c4cd8b030b9a) (w 0x3c5e687be8077 0x23c5d987ca811f 0xe404b8011124e 0x2c141a840338066)))) (q (q (q (w 0x134c00a831305a2 0xe6c39583e70d32 0x117c00781531112 0x745de87d4811f) (w 0x2ecc405401d8066 0x44019801d012f 0xbb403440118072 0xbb200ec1f91296)) (q (w 0x238c510803380ae 0x53416d88f715ca 0x1a607d82668073 0x211408587b50d01) (w 0x298416f82a3097a 0x231c01381f90c0e 0x9e1278267018e 0x1fca04fc1e50e81))) (q (q (w 0x2b4440140b58e2a 0x1d206cc5670ac6 0x1f2a03acbaf01ce 0x38e06280d113d6) (w 0x3ee3fa80550f9d 0x42e40880550fb1 0x1fa2095c38f0fb9 0x2842097c7cd00aa)) (q (w 0x373c0344133849e 0x82c16d8bab00ae 0x1a606380cd049e 0x4d61278aef068d) (w 0x4de3e880551005 0x38e008805501c5 0x2e2a0a2cccf0fcd 0x422093c2b9024e)))))) (q (q (q (q (q (w 0x1f2a020c1030082 0x23da0a7c7db134a 0x1c1a019c2db0066 0x202a0adc3530872) (w 0x19da0aec7d500aa 0x1f120afc2d91732 0x1854336416183aa 0x1efc50786e90d8a)) (q (w 0x5343f7879d1a26 0x5b60fc87f30256 0x13a427180590029 0xacc0134059949a) (w 0x12e44dd40278072 0xb6c47b89370312 0x5b40b8c3330073 0x366008805501b2))) (q (q (w 0x39c00e815f0211 0x24bc068875901d6 0x7e402c87cb102e 0x4402a813701f6) (w 0x1caa00ec0d9029a 0x1b64030807b1b96 0x1fa4071840307b6 0x36407d810b003a)) (q (w 0xaaa00ec01100aa 0x12b422c825d03d6 0x1ec0a4871a81b3 0x5ac51081bd05ea) (w 0x251401982950312 0x1f442f782db11ee 0x3643dd80110eb2 0x743ec80270f9a)))) (q (q (q (w 0x14744b182a0804f 0x443ed80050d9e 0x743e787d9004e 0x1ca416b8144803b) (w 0x10d40a4814d0972 0x310c11b804b020e 0x334063866b05b2 0xabc34780ef179e)) (q (w 0x9e0088427076e 0x9a019c6cf00b9 0x76008801d0696 0x31406889a50f7d) (w 0x1763f98c8b004f 0x3140688039029d 0x4402a84271916 0x52406d40398666))) (q (q (w 0x7401c805c81c7 0x34402c87c88073 0x7402e80391916 0x231c0b58c488073) (w 0x322c06887bb0572 0xe405a80b3003a 0x1ac40ad405d8022 0x6246218083007e)) (q (w 0x3bc06680c70cd6 0xedc3d981c30d1e 0x1f6405a8bbd1022 0x7401c805d0022) (w 0x21f40b78074803b 0x109c3f580fb004e 0x1d2013c1f90022 0xe60fc824f0d9a))))) (q (q (q (q (w 0xfe00e8171004d 0x21a422784731399 0x2734154405d87ee 0x2dbc320815105f2) (w 0x37340b5872b0a3a 0x1743e580d1128a 0x9c2f68333007e 0x9e0088055003a)) (q (w 0xfe06280d1029d 0x1c9202ec3e30261 0x1b0a03ac7e303b6 0x1643e4894501e6) (w 0x109c08587ff0f66 0x7401387f30022 0x1f4401c801c804f 0x4401380b50166))) (q (q (w 0x34746e789748073 0x1f340a687d514de 0x29d406680c7021e 0x1f6c00287d10f2e) (w 0x7401c80110166 0xe60088027016a 0xe402ccbbd0fb1 0x30fc4634083804e)) (q (w 0x31c15c872c8167 0x2d34059866b05aa 0x1ffc3d980ef179e 0x1f641db814d16d6) (w 0x9c00e80b50072 0xcc0a2401d8022 0xedc0418811003a 0x4401380390fb2)))) (q (q (q (w 0xbcc1598134803b 0x2b9416d8baf024e 0xfc010402783f2 0x24bc0fc8027026e) (w 0x4402a8427029a 0xe64fc8078804f 0x4ca013c0270039 0x2bbc0fc82b90566)) (q (w 0xb54099403f849e 0xbdc17988c703c6 0x7e40a68021007e 0x1f42010c24f15de) (w 0x44010803f839e 0x20e002818080f3 0x9e00e802700f1 0x344134896111f9))) (q (q (w 0xc64056830480f3 0x1a1434486670d6a 0x1040df80d100f2 0x1e606881030212) (w 0xdbc3028ae310e5 0x165429983d90726 0x29a056c8f7049e 0x2b4408c863f0b7e)) (q (w 0x24ba053c2db15ca 0x162c2bc80ad0292 0xd84012848f014e 0x334c33886d50dba) (w 0x282402b804d13f2 0x1a443e873b0416 0x2b9412782db024e 0x9600e8027084e))))))) (q (q (q (q (q (q (w 0x2a5426486bd0dc9 0x16fc30285390762 0x165c16e863b0c7e 0xfbc2648822809b) (w 0xac2ca86e1081e 0x251406f80a70d3e 0x13457282db024e 0x94015c75901a2)) (q (w 0x9600e8027084e 0x4438b80d90f75 0x104074806480af 0x2e3a020c1030212) (w 0x334063867101da 0x36c07180390082 0x1c5c01f805701e2 0x3c407140398022))) (q (q (w 0x35c16e804d05ea 0xe600887170072 0x1c5c01c80030055 0x740138011004a) (w 0x14b40b0837e804b 0x440128555004e 0x52403a402b803a 0x1554013802b00f2)) (q (w 0xae00e8011004a 0x155401584f50fa9 0x9600e8011004a 0x92015c8e70765) (w 0x9600e81f90c7a 0x1543f481d50f95 0xa1409086928073 0x195c04a83db0a1a)))) (q (q (q (w 0x11643ed88790dd6 0x20c38b80f104fa 0xaa01cc0110072 0x1fa403c84ad028e) (w 0x7e420280430302 0x1caa015c0390022 0x37343f484ad0026 0x34401580050302)) (q (w 0x9c0128039080a 0x1ffc01040138022 0x162012c01d0026 0x943e487e703aa) (w 0x136406740278026 0x1ecc03c81490e52 0x1f420283b70fce 0x1ecc00e8025004e))) (q (q (w 0x1f9a00ec0130ffe 0x1401280278066 0x44009801d1022 0x1c1c038808c8027) (w 0x294009401d944e 0x24bc1028106804b 0x78c0be8061121e 0xa54474816b0456)) (q (w 0xaec00885ef19de 0x7e409b814d0026 0x1f2a012c0250022 0x4fc13b402b800a) (w 0x7e449782d5018e 0x1c8448782bb0d1e 0x4c012814d04b6 0x863908020804b))))) (q (q (q (q (w 0x9201cc48916b1 0x1efa010c0130042 0x52a012c7cf03aa 0x31451a400b8016) (w 0x26242e08bf6807f 0x93c39080a11886 0x340a020c2d903f2 0x11463282310b1a)) (q (w 0x1042aa83490266 0x19ac0828261018e 0x35dc6b182d505b2 0x33bc0fc8bcf01de) (w 0x4439082bb049e 0xac019880a8083 0x2ef43f180110006 0xce00980210082))) (q (q (w 0xa42020ca350055 0x4c0688011007e 0x34406280110082 0x4415b87cc8023) (w 0x4a008c0330042 0x4c00d80111ac6 0x6e02e801c8023 0x4600987210021)) (q (w 0x13a427186b10df9 0x4e22783f709b6 0x1302005c4530015 0xb3440a401d8ba2) (w 0xe0c3ec40218022 0xfe02d80338022 0x10dc58b85d50d35 0x235c18b84ef107e)))) (q (q (q (w 0xc9c6a48103003e 0x5343ff87b3080a 0x17bc331803f1022 0x72401980ef09e2) (w 0x2e1c05a403f8022 0x109c0e4803f0083 0xe2201fc0110066 0xb640e68b19008e)) (q (w 0x7c53788d702d6 0x3141408cb7053a 0x8fc0dd82b10206 0x3bc01f89750ab6) (w 0x5343ff87b30bde 0xce00888090066 0xcc3f381690fb1 0x162c617403f8022))) (q (q (w 0x3bc21388090082 0x10600881c9007e 0x104013c0271021 0x12c6a240418066) (w 0x30bc65d8a09051e 0x8fc02780ef05b6 0x1d3c02840438ab6 0x4428e831708b2)) (q (w 0x20240218026808b 0x9e01f80330082 0x1c142278b17112d 0x440e483f7062e) (w 0x30bc07281228067 0x47a01fc58b05b6 0x18cc00885ef09e2 0x11e22c8b488083)))))) (q (q (q (q (q (w 0x162429c8b150b69 0x1c6c089807b010e 0x155402087db161a 0x11c3e680f10faa) (w 0x15fc2ea85db0a32 0x312427785710b02 0x72418b8b89162e 0x4401380f10066)) (q (w 0xcc008806e8067 0x6cc2fc4027804e 0x9c01840338022 0x30421240278022) (w 0x384166888f0042 0x38442180110966 0x1082010c0110966 0x1443a785db01c2))) (q (q (w 0x9c14c8041862e 0x117401040478022 0x17da010c047004e 0x3d2013c0110366) (w 0xf9429240478db6 0x30e425885868097 0x8430b80e10136 0x2e2427780110bba)) (q (w 0x13600881c9062e 0x13e00883830fa9 0x40407d85a118f5 0x5ac0ac81831632) (w 0x2ec14081b50942 0x238c17b82b101c2 0x44027823f080a 0x44107812e80a3)))) (q (q (q (w 0x2f2c01287dc80ab 0x8420280550bfe 0x11400987cc804b 0x53401280210c2e) (w 0x1340dd804f00a2 0x2e9c1b68ccc8027 0x1af449483f51812 0x252a012c0ef03f2)) (q (w 0x27cc00c8025188a 0x3bc529885b003e 0x83c3f140198042 0x10c014401f8022) (w 0x840fc801f188a 0x1340098019029a 0x102009c0110062 0x6600880210c2e))) (q (q (w 0x6200fcbd50a49 0xbda009c01308ba 0x228a00cc0390b22 0x6431085010b22) (w 0x2dec04e40199856 0x32447a40218022 0x69a012c0110406 0xa616d818f19ca)) (q (w 0x12a018c17b0471 0x7240be81ef03ee 0x16c3e540398022 0x2fb405e4041800a) (w 0x1402080010f46 0x63c5348c6c8083 0x2a141ba829f19f2 0xb6c57288e305e6))))) (q (q (q (q (w 0x18a021c703029a 0x15fc06e801509d2 0x2ccc53e84170b9a 0xfec47382cd073a) (w 0x13c433080458022 0x143e582910f92 0x12e00881c90026 0x10b4092821b008d)) (q (w 0x3fc02e89e90122 0x67c25a808502a2 0x4403d81c911ce 0x13f438c84b9008f) (w 0x534025847d166a 0xa443e482db0f8a 0x22d400980050f96 0x143dd87cb0f8a))) (q (q (w 0x912025c14d0026 0x1b9c0ca80670b16 0x2d0434889290d4e 0x2f645348a9f153a) (w 0x73414f8a6119f2 0x440f28487090a 0x228c3538244809b 0x1b404c859902ca)) (q (w 0x13427e85010986 0x282451081e501d6 0x238c507829305e6 0x1360a682db15ca) (w 0x4c23e80450179 0x6a027c4f10cc2 0x118c36d80f5048e 0x3140f581f502a2)))) (q (q (q (w 0xf24036872b1316 0x13f42808991078e 0x202c37483fb009e 0x72402687db1006) (w 0x4c025814d000a 0x8fc021404d8022 0x1672021c14d11c6 0xe240f483af1632)) (q (w 0x8fc65b8cff013e 0x10c4058d1d0ab6 0x3114003870318b6 0x12c0268a6f01aa) (w 0x1040a68013000a 0x19d2003c01303f2 0xaf40fd404187ca 0x102021c14d117a))) (q (q (w 0x47413d40418022 0x1c403404b8126 0x121c022880c809b 0x13c4319866108fa) (w 0x4c3e38bed0fae 0x33ac50f8046809f 0x14600881c9008a 0x17742ed822300c5)) (q (w 0x15600883fb0b9e 0x1c9c02880251019 0x19840e4804f166a 0x2fb43eb84f10c66) (w 0x4400987c705b6 0x542d28a3a809f 0x182c47381130202 0x15fc14580518022)))))))) (q (q (q (q (q (q (w 0x182c166862f12ba 0x121c024880d0fae 0x203c00987c708fa 0x14202bc011009e) (w 0x13ac02a88ed02f2 0x12440687d7059a 0x440e480130f8e 0x156643852680a3)) (q (w 0x17542ed80af0895 0x97c5a680e500aa 0x7242f584eb07f6 0x2fec3eb40558022) (w 0x14430b866300aa 0x203c00987c709e2 0x9fa02ac057009e 0x177c2ed85b1003e))) (q (q (w 0xfec03181eb022a 0x65c0e485eb09d6 0x17644fa40598022 0x19607785d3049a) (w 0xac417b870905c5 0x12e425f806504fe 0x1f5c481885b167e 0x14430b866300b2)) (q (w 0x13c402b8055018a 0x203c0a681c90ff6 0x1c0fc804d009e 0x2b74026404f8022) (w 0x12c0804051809e 0x18c0c185df0226 0x2427580f70276 0x17ac0dd85210176)))) (q (q (q (w 0x12440687d7059a 0x13c02680130f8e 0x440038051101e 0x40410d85488013) (w 0x54416889810102 0x12bc1e38727147a 0x198c3b289910176 0x13c02684f10376)) (q (w 0x121c30b8051101e 0x1c00987c70012 0xac406540078022 0x1e027804d000e) (w 0x2600882c30395 0x10e2438a2f0085 0x17fc45e82b10081 0x2a44f388e28083))) (q (q (w 0x21dc0d9828f01ca 0x25540c7801105b6 0xd443b8b9b0366 0x4c3e288090092) (w 0x440a6800f0fde 0xfe46a684928097 0xfb420680c50502 0x7240d988770faa)) (q (w 0x13600880130f8a 0xb413f89e70f41 0x15441ad85dd00ee 0x83438381850636) (w 0x115c1e384b90892 0x1f54440876512de 0x13402181411016 0x5340258617090e))))) (q (q (q (q (w 0x4400987c50fee 0x124a016c00703f2 0x724039834d0b46 0x85408040438022) (w 0x10c0be8039037a 0x178c01980110392 0xc6c03b84908097 0x112438385a3030a)) (q (w 0x2e6c22b83fb0cbe 0x4a41b3404d8022 0x1464425853b0b12 0x83438385510bb6) (w 0x22d43e58aa10892 0x4c30e818f0aae 0x115c2f3814d0bde 0x13e00888770366))) (q (q (w 0x146675885901a5 0xfec02882410e55 0x155c0c7881111ce 0x146008814d116a) (w 0x195402682410e51 0x115c5cd84f100a2 0x21dc0d98557031e 0x4405540518022)) (q (w 0x17742b8850280ab 0x61418d85510a56 0x11241fd85a30e0e 0x185c32f8011090e) (w 0x115c5cd84f100a2 0x13438f404f809e 0x1fd432a803d1322 0x21dc0d9804f15ba)))) (q (q (q (w 0x3c27880131736 0x12c3e5403d8022 0xf400987bb00b6 0x4400381b3005a) (w 0xd42438040809f 0x6dc639404197da 0xedc32f83ed004e 0x13c400981810fb6)) (q (w 0x9e00881b30392 0xe40de821501e9 0x724004804302fa 0xe62fc80098022) (w 0x13c020804b004d 0xb401e81c90366 0x52013c011000e 0x178c32a8111044e))) (q (q (w 0x1f2459f80188083 0x1ac38c87390082 0xb4c16c82d500c2 0x259c45981af0646) (w 0x1eec3e580ef1a92 0x8fc01e80130f82 0x53445a8557031e 0x1f6c0a083b68033)) (q (w 0xd2020c1811006 0x1dc38340358092 0x28bc0a0404380e2 0x86c080404b890e) (w 0x54040833113d2 0x5c02182d11a7a 0x1c1a021c01102a2 0x6c02185a300aa)))))) (q (w 0x6e0088151002e 0xf2425c898b08c6 0x1d944b786e9078e 0x264402587d10e36) (w 0x640208035090e 0x5340098027116a 0x7e4003802d007a 0x33)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979255381),(1,123703179010133),(2,17114497145),(3,2031713),(4,14564130856),(5,139653480718551),(6,140203236048948),(7,2040039),(8,53),(9,213),(10,14631420108),(11,9408839364679943987252),(12,843873),(13,1148539965401596049),(14,137455531204827),(15,1135031364603060388),(16,9335178530958865629269),(17,31434506514407811365134357),(18,738660166266486869),(20,7969961783589520334889),(21,116556689252436),(22,917601),(23,792724804889280552),(24,127004801384488),(25,136905708208168),(26,136903559970901),(27,69521499733023047719583829),(28,136905707946024),(29,140754200305824),(30,136903626989665),(31,7969961783588983472231),(34,77380587624853431870218404),(35,9335052421924773830696),(36,8322211925),(38,1135044010329170065),(46,14631444625),(47,7305658333200229924999),(61,9731907624),(63,140203235868815),(68,16980386007),(71,9187491979584156450832),(75,136904298184816),(88,140202833830103),(91,8154010369218023432270),(92,139104932864215),(93,846777894008922164),(95,21104030014093996422269803700605632556),(97,8302034752147839107232),(110,10000310324),(122,12483674284),(125,1035897191648772182),(126,16980091054),(128,140199410892852),(133,1134976383652405334),(134,418881500093194260),(137,17114325164),(139,1126021967399051411),(141,77078097730863163929305140),(149,126452159529056),(150,140203236532439),(151,1008875593884500054),(156,1117016417478754424),(158,15101305038),(174,69277353640022),(177,56630687809577),(178,1824004582758588422),(179,1148557008637272279),(192,1144053407936053374),(194,11074052148),(200,262474421304599456974683562005),(203,138548398301224),(204,127005338427432),(216,1139528367697166352),(217,136901613223976),(221,16644513833),(224,544997683157966889),(228,11073388584),(243,170158797820731854187705256459707433205804),(245,9799016488),(250,936843839980765224),(252,67),(256,139096744730711),(259,314474553079813667132507963450),(262,1108007568621101203),(267,140204444491991),(279,62126568210473),(286,122609976574048),(288,508963935249285137),(291,97318524297256),(292,97318390079528),(293,97318457409577),(300,12550823988),(305,136903559790678),(306,2576175536713659902441901108248638),(310,9150598488138068394000),(313,108310284689493),(314,633893310382394418246206496801),(319,846774597487591476),(321,9298122900026627661908),(328,954832948380508244),(331,124257967702056),(340,1076487318427402390),(358,16980090932),(382,9408947489558740058272),(383,4686017992406793510960),(390,572024230469156911),(400,8053940326),(403,6912925703),(423,130857386958888),(426,75264709041942277309390900),(433,309517049565681167479475609632),(437,15101255815),(469,122601385279510),(475,138552828133500),(565,52232909922324),(567,140754468692020),(582,123709487611956),(587,1112492474402897972),(645,139103388934196),(672,1153045214564941969),(680,15167692852),(707,138554371571884),(717,117658952589458),(721,10000318516),(782,116556286443604),(796,9371959417022582866041),(844,1013431976714764433),(855,4612235519711716900941),(860,1148538314254712982),(888,1013431974700933262),(899,9798992004),(913,139653480636622),(932,2751643665),(943,4686036006805034360880),(962,1139533865390080096),(970,7583809553),(1001,9408956494009484279928),(1038,69827377741886),(1049,5838733332),(1050,572024230469492798),(1068,1143994579432841342),(1069,8389091360),(1070,262472306053458114634320543810),(1083,16711868600),(1104,1040440377453437063),(1115,572019282063188009),(1122,8523235366),(1127,1013431976446238880),(1128,12818104342),(1133,138553633374404),(1162,11207688214),(1203,5839044646),(1205,108308070047826),(1237,1139547059529613432),(1247,69827377872990),(1249,9445746394417134698656),(1262,1153045214095073440),(1272,69827377872958),(1278,140204444491960),(1285,81919321194564),(1290,47833453936662),(1292,68727060406304),(1297,572019281995571222),(1310,9150521906049252991096),(1344,1116968032187777040),(1365,8523833382),(1374,999919526551486606),(1384,8523825262),(1412,8523751441),(1419,16577495204),(1435,69826572509225),(1448,572025879736934462),(1456,140203236540623),(1463,15973802199),(1485,17181909207),(1492,8523849822),(1497,17114800353),(1509,69827176570983),(1510,69827377897575),(1514,138554371571901),(1526,69825498636373),(1557,309519165997544756919495245870),(1578,136905774579814),(1579,1008926177124515936),(1594,68727060545581),(1614,544996034964144169),(1621,15503188055),(1623,468400752277372945),(1635,9150476864553676038246),(1636,508966138500743209),(1653,16980222097),(1663,222108462866476),(1695,10134478958),(1702,1135031364133298340),(1728,572019281996005417),(1734,56630687875113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2596744 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x9e00881b30071 0x2fb442d8c5506c6 0xc843df87cf006a 0x7e4009803d0032) (w 0x53400385ef001e 0x178c0134007805a 0x6e02e801a8033 0x962013c01104fd)) (q (w 0x440c2402d8022 0xf600882cc8073 0x125a020c01108dd 0x4408040438022) (w 0x13e008850a8097 0x5a028c0110aa1 0x442d140178022 0x15e00880dc80ab))) (q (q (w 0xa5a02cc0110919 0x440d9405b8022 0x18600881c880bb 0x46a031c01106a9) (w 0x4405d40658022 0x8e008802280cf 0x2c5a006c0110019 0x462e780431a9a)) (q (w 0x1f8a034c10d0819 0x994012406b800e 0x4c14889f10ac6 0x9616d800703f2) (w 0x2022036c27310b9 0xa403080250112 0xa60358453084e 0x14ac2ee8bd5004d)))) (q (q (q (w 0x15401c831b00a2 0xdac0a98059119e 0x2e4229805189b2 0x1ac014880700df) (w 0x179c22a80328053 0xa400587ee80e7 0x201a014c63300d6 0xa40ae880b042e)) (q (w 0x10a014c06b084e 0x17446785cf003e 0x54c22f80610066 0xb6c5d484b902c6) (w 0x201c00787ef0002 0x4c3e280490006 0x1f540018807012e 0x4c03587c50052))) (q (q (w 0x33ac11e8046803f 0x1c740308007008a 0x18cc2f786611612 0x21da014c007003e) (w 0xa4022c7e500ba 0xaa45b74029800e 0x19c3ee8c5701ee 0x22dc01e804119d6)) (q (w 0x1e5417a871d028e 0x17bc2ad86610376 0x8fc16d80070c66 0x1f72014c029003e) (w 0x3c2f3845700c6 0x7c00380290fca 0x2172014c0070fce 0x11ac1d885c500d2))))) (q (q (q (q (w 0x162c6c08c9d0a76 0x63c51180230ab6 0xa421380248047 0xf6003804500c2) (w 0x236c4df86af00d9 0x1c8c2c483710752 0x17fc30b863316de 0xa401187dd0a3a)) (q (w 0x1f7c213803d0ab6 0x7e400f80130f7a 0x2f2c3ee4023800e 0x17fc01187e5001e) (w 0x8e003801f0052 0x1f343de8cab006d 0x1c00f80130046 0x197c00485fa8053))) (q (q (w 0xa43f2805d0c66 0x4c01180070f0a 0x3c51187dc8013 0x3bc00481c10fca) (w 0x4c3de80230f9a 0xfa004c01f000e 0x24229812b0aaa 0x109c0128007003e)) (q (w 0x224406402380c2 0x7c01187f1179a 0x18cc005800900e6 0x2cdc09540238012) (w 0xa6011801f000e 0xa400486330015 0x62c555830c8053 0x2774061403785b6)))) (q (q (q (w 0x118c25c865d08a6 0x51c13a8cc9040e 0x12e411782f5056a 0x156c4f8865d103a) (w 0x2431981f90bde 0x8c11f82db0c2e 0x142011c01f0052 0x8c30b87f108aa)) (q (w 0x7c01485ff1796 0x24319800b0012 0x1eec10082828047 0x162469f40298026) (w 0x1f3c19b834f00be 0x8402a857105fe 0x3f4016860f004e 0x8ac123824901ea))) (q (q (w 0x6c403d8061005e 0x8600980031612 0x3f41858a0b004d 0x1f3c28e819900b6) (w 0x9342e185c9106a 0xedc0108189118a 0xa400182db004a 0x8c004801f0026)) (q (w 0x196c6a6402180c2 0x17ec2e78b170086 0x1f1c22f805d0066 0xca012c0610026) (w 0x46030805d0022 0x9e1db80351355 0xb6c5688b51198d 0xb6c50a83230bfe)))))) (q (q (q (q (q (w 0x1f5c009802701de 0x1f5c07782db122a 0x2401080250046 0x117c008402d803e) (w 0x9c30b802d0023 0x240098021004a 0x8c01440218046 0x28c450824a804b)) (q (w 0x19c038808b066e 0x6ec3ca81b107ce 0xac42f783b7009e 0xb6c17a8147045e) (w 0x22dc3e7851d047e 0x7c00980210ab6 0x8c00480250006 0x148c1f7896a8053))) (q (q (w 0x2fc30d85711856 0x27c43af8c75056a 0x1f3c28e80290bfe 0x8fc45b8037045e) (w 0x9400187d105b6 0x2400f81f90ab6 0x1872012c0210046 0x1f5a014c013166e)) (q (w 0x2dc2a0402d84c6 0x12e426284c704da 0x19740778ba90e92 0x2f2c01686170c66) (w 0xa400980270bfe 0x240118021004a 0x2dc34c4033803e 0x12e426284c70e3e)))) (q (q (q (w 0x117c0778ba90e92 0x2f2c0168033001e 0x8401480270bfe 0x9400f80130012) (w 0xac3e340098046 0x8e09787e48043 0x65a012c0890215 0x185c013c05900ae)) (q (w 0x9a014c009004a 0x24407812d02ce 0x2400380230052 0x1f5c00287da8047) (w 0x8e00480130046 0xe00280030fd1 0x12c08982191579 0x5c0fa801b147a))) (q (q (w 0x9b41f3815709be 0x7c40787951502 0x2401080030fca 0x8c2138013000e) (w 0x7ac018802e804f 0x161c308811703e2 0x4e418987d3002a 0x14745b085270a4a)) (q (w 0x20ca00ac80f00c2 0x52450c40298322 0x259c0f3840c8057 0xac67f802902ca) (w 0xb641f68049064e 0x7e4014c14905aa 0x864025402b803e 0x6c0fa8a3d157a))))) (q (q (q (q (w 0x2a0413683e7002e 0xb4c26f81530056 0x203c00a87f1004e 0x109c00187e50ff6) (w 0x8400380230002 0x1fa2000c0130012 0x2400080070032 0x27f40c080108007)) (q (w 0x402e800300e6 0x18e2000c0090026 0x143f24003800a 0x19744e140118fd2) (w 0x90439583e702aa 0x114c30b80fb031e 0x142ad80250016 0x7c00480110002))) (q (q (w 0x162138013000e 0x54c05880650185 0x135c229820d0e0e 0x1c1c01c836b0bd6) (w 0x114c1b5820d0376 0x1440785eb09ae 0x1c00480110002 0x7417e40058026)) (q (w 0x54c136801b0c22 0x7e40b182d30052 0x137c01087d70ff6 0x4400187f1101e) (w 0x240098007003e 0x3e2005c0050002 0x5c55e86b900a6 0x1bc42cd40158036)))) (q (q (q (w 0x137c00a807f0286 0x340c488d102a6 0xc3eb80ef101e 0x24008800b000a) (w 0x1c72001c013000e 0x2e6c32a804d195e 0x3c3ee8557031e 0x8fc00487e90006)) (q (w 0x160038001003e 0x16002806f0005 0xb4c0a883ab0029 0x8fc65781630e3a) (w 0x1f340c7855701de 0x7c00387e90fba 0x14001800f0012 0x24437840078002))) (q (q (w 0xd64282813d10b2 0xb4c1f3803b011e 0x32bc0b1872b02a6 0x363422f8323047e) (w 0x1f6c3fa818f0aae 0xc0078009003e 0x2ecc0038001000a 0x3000e)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h12 h15 h27 h28 h32 h44 h58 h59 h64 h76 h78 h79 h91 h96 h100 h114 h116 h120 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2596744 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4159,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1129,(R u121 Z2109 121),(R u57 Z3111 57)⟩,⟨(R u78 Z287 78),(R Z1340 u122 122),Z2332,Z3445⟩,⟨(R u12 Z576 12),(R u37 (R u1 Z1678 1) 37),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3823⟩,⟨Z926,(R u101 Z1901 101),(R u114 Z2797 114),Z4040⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1168 85),(R Z2167 u122 122),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z403,(R u21 Z1461 21),(R u78 Z2365 78),Z3525⟩,⟨(R u78 Z709 78),(R u114 Z1758 114),(R u114 Z2586 114),Z3912⟩,⟨Z989,(R u101 Z1938 101),Z2850,Z4090⟩⟩,⟨⟨(R u1 Z90 1),Z1201,Z2217,Z3239⟩,⟨(R u65 Z450 65),(R Z1525 u14 14),Z2388,Z3651⟩,⟨(R u79 Z774 79),(R u100 Z1845 100),(R (R Z2620 u59 59) u179 179),Z3997⟩,⟨(R Z1041 u116 116),(R u101 Z1998 101),(R u57 Z2924 57),Z4118⟩⟩,⟨⟨Z141,Z1288,(R Z2272 u76 76),(R (R Z3315 u96 96) u120 120)⟩,⟨(R u78 Z504 78),(R u27 Z1571 27),Z2420,Z3750⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1875 37),(R u37 (R u21 Z2710 21) 37),Z4017⟩,⟨Z1076,(R u100 Z2048 100),(R (R u121 Z2945 121) u122 122),Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4163 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1140 21),Z2135,Z3129⟩,⟨(R Z296 u69 69),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2343,Z3495⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u101 (R u65 Z1704 65) 101),Z2475,Z3866⟩,⟨Z936,(R u37 Z1907 37),Z2806,Z4045⟩⟩,⟨⟨(R u1 Z44 1),Z1180,Z2181,(R Z3205 u122 122)⟩,⟨(R u1 Z408 1),(R u85 Z1487 85),Z2369,Z3599⟩,⟨(R u78 Z719 78),(R Z1787 u36 36),(R (R u114 Z2592 114) u122 122),Z3916⟩,⟨Z1001,Z1958,(R Z2854 u120 120),Z4094⟩⟩,⟨⟨(R u1 Z103 1),Z1220,Z2221,Z3258⟩,⟨(R u12 Z463 12),(R u78 Z1543 78),(R Z2404 u15 15),Z3666⟩,⟨(R u32 (R u12 Z794 12) 32),(R u100 Z1853 100),(R Z2641 u116 116),Z4003⟩,⟨(R u21 Z1052 21),Z2019,(R u57 Z2928 57),Z4122⟩⟩,⟨⟨(R u12 Z155 12),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3319⟩,⟨(R u12 Z516 12),(R u32 Z1608 32),(R u79 Z2426 79),Z3755⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1880 37),(R u101 (R u85 Z2736 85) 101),Z4024⟩,⟨(R u21 Z1081 21),(R Z2061 u120 120),(R u121 Z3036 121),Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4167,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1144 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨(R u79 Z335 79),Z1435,(R Z2353 u14 14),Z3501⟩,⟨(R u79 (R u78 Z647 78) 79),(R u100 Z1749 100),Z2484,Z3899⟩,⟨(R u27 Z954 27),(R u37 Z1913 37),Z2814,Z4049⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1190 32),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3210 u122 122)⟩,⟨(R u65 Z434 65),Z1500,(R u78 Z2373 78),Z3632⟩,⟨(R u78 Z723 78),(R u100 Z1798 100),Z2604,Z3983⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1969 37),Z2863,Z4098⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1242 57),Z2252,Z3262⟩,⟨(R u12 Z475 12),(R Z1548 u96 96),Z2411,Z3690⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R u100 Z1865 100) u116 116),(R Z2645 u116 116),Z4008⟩,⟨(R u85 Z1061 85),Z2027,(R u121 Z2937 121),Z4127⟩⟩,⟨⟨(R u100 Z174 100),Z1322,(R u101 Z2307 101),Z3325⟩,⟨(R u27 Z528 27),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2435,Z3774⟩,⟨(R Z906 u50 50),(R u101 Z1889 101),Z2753,Z4029⟩,⟨(R u85 Z1106 85),(R u57 Z2074 57),Z3085,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1158 85),Z2156,Z3178⟩,⟨Z372,Z1447,Z2358,Z3519⟩,⟨(R u78 Z654 78),(R u100 Z1753 100),Z2488,Z3907⟩,⟨Z969,(R u101 Z1934 101),Z2829,Z4084⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1196 32),Z2198,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z443 65),(R u32 Z1511 32),Z2382,Z3642⟩,⟨(R u79 Z764 79),Z1808,(R (R Z2615 u59 59) u179 179),Z3991⟩,⟨Z1036,(R u101 Z1986 101),(R (R Z2883 u64 64) u184 184),Z4102⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1268 121),(R u100 Z2260 100),Z3296⟩,⟨(R u78 Z492 78),(R u32 (R u27 Z1558 27) 32),(R u79 Z2415 79),Z3745⟩,⟨Z830,(R (R u100 Z1869 100) u116 116),Z2656,Z4012⟩,⟨(R u85 Z1068 85),(R Z2036 u36 36),(R u121 Z2941 121),Z4131⟩⟩,⟨⟨(R u100 Z183 100),(R Z1336 u122 122),(R u101 Z2320 101),Z3353⟩,⟨(R (R Z562 u76 76) u91 91),Z1659,Z2450,Z3816⟩,⟨(R u114 Z922 114),(R u101 Z1894 101),(R Z2775 u50 50),Z4033⟩,⟨(R u85 Z1110 85),(R u121 Z2096 121),(R (R Z3102 u116 116) u122 122),(R Z4155 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4160,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1130 21),Z2112,(R u57 Z3112 57)⟩,⟨(R u78 Z288 78),(R u27 Z1352 27),Z2335,Z3449⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),Z2462,Z3824⟩,⟨(R u114 Z927 114),(R u101 (R Z1904 u69 69) 101),(R u114 Z2798 114),Z4041⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1169 85),(R Z2168 u122 122),Z3198⟩,⟨Z404,(R Z1470 u157 157),Z2366,Z3545⟩,⟨(R u78 Z714 78),Z1765,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3913⟩,⟨Z990,(R u101 Z1939 101),Z2851,Z4091⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1202 32),Z2218,Z3242⟩,⟨Z455,(R u78 Z1532 78),Z2390,Z3661⟩,⟨(R u79 Z775 79),(R u100 Z1846 100),Z2632,Z3998⟩,⟨(R u21 Z1044 21),(R u101 Z2000 101),(R u57 Z2925 57),Z4119⟩⟩,⟨⟨(R u12 Z146 12),Z1305,Z2276,(R (R Z3316 u96 96) u120 120)⟩,⟨Z505,(R u79 Z1595 79),(R u79 Z2421 79),Z3752⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1876 37),(R u37 (R u21 Z2716 21) 37),Z4020⟩,⟨(R u21 Z1077 21),(R u100 Z2050 100),(R u121 Z3026 121),(R Z4137 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4164 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1141 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3132 121)⟩,⟨(R u79 Z331 79),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2346,Z3496⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1712,Z2481,Z3868⟩,⟨(R u27 Z941 27),(R u37 Z1908 37),Z2811,(R Z4046 u120 120)⟩⟩,⟨⟨(R u1 Z45 1),Z1182,Z2183,(R Z3206 u122 122)⟩,⟨(R u1 Z414 1),(R u85 Z1490 85),(R u78 Z2370 78),Z3602⟩,⟨(R u78 Z720 78),(R Z1788 u36 36),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3917⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1959 37),(R Z2855 u120 120),(R Z4095 u120 120)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1230 u96 96) u120 120),Z2222,Z3259⟩,⟨Z469,Z1544,(R Z2406 u15 15),Z3668⟩,⟨(R u12 Z795 12),(R u100 Z1855 100),(R Z2642 u116 116),Z4004⟩,⟨(R u21 Z1057 21),Z2020,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4123⟩⟩,⟨⟨(R u12 Z158 12),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3321⟩,⟨(R u27 (R u12 Z520 12) 27),(R u32 Z1609 32),(R u79 Z2427 79),Z3756⟩,⟨Z883,(R u37 Z1882 37),(R u101 (R u85 Z2742 85) 101),Z4025⟩,⟨(R u21 Z1083 21),Z2064,(R u121 Z3037 121),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1154 u151 151),Z2147,(R u121 Z3144 121)⟩,⟨(R u79 Z343 79),(R (R (R Z1441 u76 76) u91 91) u96 96),(R Z2354 u14 14),Z3505⟩,⟨(R u79 (R u78 Z648 78) 79),(R u114 (R u100 Z1750 100) 114),Z2485,Z3900⟩,⟨(R u27 Z956 27),(R Z1931 u166 166),Z2815,Z4081⟩⟩,⟨⟨(R u65 Z66 65),(R u32 Z1191 32),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3211⟩,⟨(R u65 Z437 65),(R u32 Z1501 32),(R u78 Z2374 78),Z3635⟩,⟨(R u79 Z754 79),(R u100 Z1799 100),Z2607,Z3984⟩,⟨Z1017,(R u37 Z1970 37),Z2869,Z4099⟩⟩,⟨⟨(R u65 Z125 65),(R u57 Z1245 57),(R u100 Z2254 100),Z3263⟩,⟨Z479,Z1553,(R u79 Z2412 79),Z3691⟩,⟨(R u79 (R u78 Z807 78) 79),(R u100 Z1866 100),Z2646,(R Z4009 u120 120)⟩,⟨(R u85 Z1064 85),Z2031,(R u121 Z2938 121),Z4128⟩⟩,⟨⟨(R u100 Z177 100),Z1325,(R u101 Z2310 101),Z3327⟩,⟨(R u27 Z532 27),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2437,Z3793⟩,⟨(R Z908 u50 50),(R u101 Z1890 101),Z2767,(R Z4030 u120 120)⟩,⟨(R u85 Z1107 85),(R u57 Z2076 57),Z3097,Z4152⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1159 85),Z2161,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z400,(R u21 Z1449 21),(R u78 Z2359 78),Z3521⟩,⟨(R u79 Z660 79),(R u114 (R u100 Z1754 100) 114),(R Z2511 u50 50),Z3908⟩,⟨Z972,(R u101 Z1935 101),Z2830,Z4085⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1197 32),Z2201,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z446 65),(R u32 Z1513 32),Z2383,Z3644⟩,⟨(R u79 Z771 79),Z1809,(R (R Z2616 u59 59) u179 179),Z3992⟩,⟨(R Z1038 u116 116),(R u101 Z1987 101),(R (R Z2884 u64 64) u184 184),Z4114⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1271 121),Z2261,Z3302⟩,⟨Z495,(R u32 (R u27 Z1560 27) 32),Z2416,Z3746⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u100 Z1870 100) u116 116),Z2665,Z4014⟩,⟨(R u85 Z1069 85),(R u100 Z2042 100),(R u121 Z2942 121),Z4132⟩⟩,⟨⟨(R u100 Z186 100),(R Z1337 u122 122),Z2325,Z3357⟩,⟨(R u12 Z566 12),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3817⟩,⟨Z923,(R u101 Z1895 101),(R Z2776 u50 50),Z4036⟩,⟨(R u85 Z1111 85),(R u121 Z2100 121),(R (R Z3104 u116 116) u122 122),Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4161,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1131 21),Z2117,(R u57 Z3117 57)⟩,⟨(R u78 Z290 78),(R u27 Z1353 27),Z2340,Z3488⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u101 (R u65 Z1698 65) 101),Z2464,Z3825⟩,⟨(R u114 Z929 114),Z1905,Z2799,Z4043⟩⟩,⟨⟨(R u1 Z41 1),(R u85 Z1170 85),(R Z2169 u122 122),Z3199⟩,⟨Z405,(R u85 Z1475 85),Z2367,Z3546⟩,⟨(R u78 Z715 78),Z1782,(R (R (R u114 Z2589 114) u116 116) u122 122),(R Z3914 u120 120)⟩,⟨Z992,(R u101 Z1941 101),Z2852,Z4092⟩⟩,⟨⟨(R u1 Z92 1),Z1205,Z2219,Z3245⟩,⟨Z459,Z1533,Z2394,Z3663⟩,⟨(R u79 Z776 79),(R u100 Z1848 100),Z2636,Z3999⟩,⟨(R u21 Z1046 21),Z2009,(R u57 Z2926 57),(R Z4120 u120 120)⟩⟩,⟨⟨(R u12 Z149 12),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3317⟩,⟨Z512,(R u79 Z1599 79),(R u79 Z2424 79),Z3753⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1878 37),(R u37 (R u21 Z2719 21) 37),Z4021⟩,⟨(R u21 Z1078 21),Z2052,(R u121 Z3027 121),Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4165,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1142 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨Z333,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R Z2351 u14 14),Z3498⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1730,Z2482,Z3871⟩,⟨(R u27 Z944 27),(R u37 Z1910 37),Z2812,Z4047⟩⟩,⟨⟨(R u65 Z63 65),(R u32 Z1187 32),Z2188,(R Z3207 u122 122)⟩,⟨(R u1 Z421 1),(R u85 Z1493 85),(R u78 Z2371 78),Z3604⟩,⟨(R u78 Z721 78),(R u100 Z1796 100),Z2594,Z3981⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1960 37),(R Z2856 u120 120),(R Z4096 u120 120)⟩⟩,⟨⟨(R u65 Z116 65),Z1235,Z2250,Z3260⟩,⟨(R u12 Z473 12),(R u78 Z1545 78),(R Z2408 u15 15),Z3670⟩,⟨(R u32 (R u12 Z796 12) 32),(R u100 Z1859 100),(R Z2643 u116 116),Z4006⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2025,(R u121 Z2935 121),Z4124⟩⟩,⟨⟨(R Z164 u36 36),Z1316,(R u37 Z2290 37),Z3322⟩,⟨(R u12 Z521 12),(R u32 Z1614 32),(R u79 Z2428 79),Z3757⟩,⟨Z894,(R u37 Z1885 37),(R u101 (R u85 Z2745 85) 101),Z4027⟩,⟨(R u21 Z1085 21),(R u57 Z2067 57),(R u121 Z3039 121),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1156 85),Z2148,(R u121 Z3150 121)⟩,⟨(R u79 Z344 79),(R (R (R Z1443 u76 76) u91 91) u96 96),(R Z2355 u14 14),Z3506⟩,⟨(R u78 Z650 78),(R u100 Z1751 100),Z2486,Z3901⟩,⟨Z959,(R u101 Z1932 101),Z2823,Z4082⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1193 32),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3227⟩,⟨(R u65 Z440 65),(R u32 Z1504 32),(R u78 Z2375 78),Z3639⟩,⟨(R u79 Z756 79),(R u100 Z1800 100),Z2610,Z3989⟩,⟨Z1023,(R u37 Z1972 37),(R (R Z2880 u64 64) u184 184),Z4100⟩⟩,⟨⟨(R u65 Z126 65),(R u57 (R u27 Z1248 27) 57),Z2255,Z3291⟩,⟨(R Z484 u14 14),(R u32 (R u27 Z1554 27) 32),Z2413,Z3694⟩,⟨(R u79 Z812 79),(R (R u100 Z1867 100) u116 116),Z2652,(R Z4010 u120 120)⟩,⟨(R u85 Z1065 85),(R Z2033 u36 36),(R u121 Z2939 121),(R Z4129 u120 120)⟩⟩,⟨⟨Z179,Z1328,(R u101 Z2316 101),Z3328⟩,⟨(R u79 Z551 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2439,Z3810⟩,⟨Z920,(R u101 Z1891 101),Z2768,Z4031⟩,⟨(R u85 Z1108 85),(R u57 Z2080 57),(R (R Z3099 u116 116) u122 122),Z4153⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1166 85),(R Z2164 u122 122),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z401,(R u21 Z1452 21),Z2361,Z3522⟩,⟨(R u78 Z698 78),(R u114 Z1755 114),(R u121 (R u114 Z2516 114) 121),Z3909⟩,⟨Z981,(R u101 Z1936 101),Z2832,Z4086⟩⟩,⟨⟨Z87,(R u32 Z1199 32),Z2207,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z447 65),(R u32 Z1515 32),Z2385,Z3645⟩,⟨(R u79 Z772 79),Z1811,(R (R Z2618 u59 59) u179 179),Z3995⟩,⟨(R Z1039 u116 116),(R u101 Z1995 101),(R (R Z2885 u64 64) u184 184),Z4115⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1280 121),(R u100 Z2263 100),(R (R Z3312 u96 96) u120 120)⟩,⟨(R u78 Z502 78),(R u32 Z1562 32),(R u79 Z2417 79),Z3747⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1873 37),(R (R Z2671 u36 36) u50 50),Z4015⟩,⟨(R u85 Z1073 85),(R u100 Z2044 100),(R u121 Z2943 121),Z4134⟩⟩,⟨⟨(R u78 Z284 78),(R Z1338 u122 122),Z2329,Z3359⟩,⟨(R u12 Z567 12),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3820⟩,⟨(R u114 Z924 114),(R u101 Z1896 101),(R Z2778 u50 50),Z4037⟩,⟨(R u85 Z1112 85),(R u121 Z2102 121),Z3105,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4162 u120 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1133 21),Z2126,(R u57 Z3118 57)⟩,⟨(R u78 Z291 78),(R u27 Z1358 27),Z2341,Z3491⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u101 (R u65 Z1703 65) 101),Z2473,Z3854⟩,⟨Z930,(R u37 Z1906 37),(R Z2803 u120 120),Z4044⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1171 85),Z2170,Z3204⟩,⟨Z406,(R u85 Z1481 85),(R u78 Z2368 78),Z3550⟩,⟨(R u78 Z718 78),Z1785,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3915⟩,⟨Z995,Z1957,(R Z2853 u120 120),Z4093⟩⟩,⟨⟨(R u1 Z102 1),Z1214,Z2220,Z3246⟩,⟨(R u12 Z462 12),(R u78 Z1536 78),Z2399,Z3665⟩,⟨Z777,(R u100 Z1849 100),Z2639,Z4000⟩,⟨(R u21 Z1048 21),Z2011,(R u57 Z2927 57),Z4121⟩⟩,⟨⟨(R u12 Z152 12),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2281 37),Z3318⟩,⟨(R u27 (R u12 Z515 12) 27),(R (R Z1601 u91 91) u96 96),Z2425,Z3754⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1879 37),(R u37 (R u21 Z2720 21) 37),Z4023⟩,⟨(R u21 Z1080 21),(R u100 Z2055 100),(R u121 Z3028 121),Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4166,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1143 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3138 121)⟩,⟨(R u79 Z334 79),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R Z2352 u14 14),Z3500⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R Z1735 u36 36) u50 50),Z2483,Z3898⟩,⟨(R u27 Z945 27),(R u37 Z1911 37),Z2813,Z4048⟩⟩,⟨⟨(R u65 Z64 65),Z1189,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3209 u122 122)⟩,⟨(R Z429 u137 137),Z1496,Z2372,Z3613⟩,⟨(R u78 Z722 78),(R u100 Z1797 100),Z2600,Z3982⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1961 37),Z2862,Z4097⟩⟩,⟨⟨(R u65 Z117 65),(R u57 (R u27 Z1239 27) 57),(R u100 Z2251 100),Z3261⟩,⟨(R u12 Z474 12),(R u78 Z1546 78),Z2409,Z3689⟩,⟨(R u32 Z797 32),(R u100 Z1862 100),(R Z2644 u116 116),Z4007⟩,⟨(R u85 Z1060 85),Z2026,(R u121 Z2936 121),Z4126⟩⟩,⟨⟨Z173,Z1317,(R u101 Z2304 101),Z3323⟩,⟨(R u27 (R u12 Z522 12) 27),(R u32 Z1620 32),Z2429,Z3773⟩,⟨Z897,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2746 85) 101),Z4028⟩,⟨(R u85 Z1104 85),(R u57 Z2070 57),Z3052,(R Z4150 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1157 85),Z2152,Z3158⟩,⟨(R Z349 u69 69),(R (R (R Z1445 u76 76) u91 91) u96 96),Z2356,Z3517⟩,⟨(R u78 Z651 78),(R u114 (R u100 Z1752 100) 114),Z2487,Z3905⟩,⟨Z968,(R u101 Z1933 101),Z2824,Z4083⟩⟩,⟨⟨(R u65 Z69 65),Z1195,(R (R Z2196 u59 59) u171 171),Z3231⟩,⟨(R u65 Z441 65),Z1507,Z2376,Z3641⟩,⟨(R u79 Z762 79),(R u100 Z1801 100),Z2613,Z3990⟩,⟨Z1029,(R u101 Z1985 101),(R (R Z2881 u64 64) u184 184),Z4101⟩⟩,⟨⟨(R u65 Z127 65),(R u57 (R u27 Z1251 27) 57),(R u100 Z2257 100),Z3293⟩,⟨(R u78 Z491 78),(R u32 Z1557 32),Z2414,Z3742⟩,⟨(R u78 Z818 78),(R (R u100 Z1868 100) u116 116),Z2654,Z4011⟩,⟨(R u85 Z1066 85),(R Z2034 u36 36),(R u121 Z2940 121),Z4130⟩⟩,⟨⟨(R u100 Z180 100),Z1331,(R u101 Z2317 101),Z3351⟩,⟨(R u79 Z556 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2444,Z3814⟩,⟨Z921,(R u101 Z1892 101),Z2769,Z4032⟩,⟨(R u85 Z1109 85),(R u121 Z2093 121),(R (R Z3100 u116 116) u122 122),(R Z4154 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1167 85),(R Z2166 u122 122),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z402,(R u21 Z1456 21),(R u78 Z2362 78),Z3524⟩,⟨(R u78 Z703 78),(R u114 Z1757 114),(R u114 Z2574 114),Z3911⟩,⟨(R Z983 u91 91),(R u101 Z1937 101),Z2849,Z4089⟩⟩,⟨⟨Z88,(R u32 Z1200 32),Z2211,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z449 65),Z1518,Z2387,Z3649⟩,⟨(R u79 Z773 79),Z1817,(R (R Z2619 u59 59) u179 179),Z3996⟩,⟨(R Z1040 u116 116),(R u101 Z1996 101),(R u57 Z2923 57),Z4117⟩⟩,⟨⟨Z139,(R Z1282 u91 91),(R u100 Z2266 100),(R (R Z3314 u96 96) u120 120)⟩,⟨(R u78 Z503 78),(R u27 Z1566 27),(R u79 Z2418 79),Z3749⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1874 37),Z2700,Z4016⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2046,(R u121 Z2944 121),Z4135⟩⟩,⟨⟨Z285,(R Z1339 u122 122),Z2330,Z3417⟩,⟨(R u12 Z570 12),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3822⟩,⟨(R u114 Z925 114),(R u101 Z1898 101),(R u114 Z2796 114),Z4039⟩,⟨Z1128,(R u121 Z2106 121),(R u57 Z3106 57),Z4158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
