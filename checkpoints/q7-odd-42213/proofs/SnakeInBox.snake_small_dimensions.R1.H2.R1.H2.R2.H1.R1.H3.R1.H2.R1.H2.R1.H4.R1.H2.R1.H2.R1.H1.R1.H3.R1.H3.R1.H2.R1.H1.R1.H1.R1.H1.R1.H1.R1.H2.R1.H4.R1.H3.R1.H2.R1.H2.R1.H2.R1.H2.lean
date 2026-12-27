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
private def s2577582 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11879686289) (lf 53332555817045) (lf 3309867)) (node (lf 13892706439) (lf 516155) (lf 9445746397716005191840) (lf 548899)) (node (lf 990895282853200020) (lf 118760544960648) (lf 16040911023) (lf 123159664394326)) (node (lf 101716705222823) (lf 15101206673) (lf 16846119099) (lf 101716705222823))) (node (node (lf 4630683653) (lf 32988905898004) (lf 123709890928845) (lf 3293515)) (node (lf 10403094675) (lf 4161142816) (lf 61029808365639) (lf 17046986878)) (node (lf 15100813457) (lf 1679437) (lf 140753462198448) (lf 138553901154406)) (node (lf 1433763) (lf 46734814781461) (lf 69827176546398) (lf 1433763))) (node (node (lf 4765048839) (lf 136901614280873) (lf 69825364451415) (lf 3211625)) (node (lf 14295670933) (lf 1745093) (lf 9076870067985174806694) (lf 117659824472116)) (node (lf 11611218085) (lf 5436465223) (lf 2056419) (lf 11611218085)) (node (lf 15906218149) (lf 51682885648406) (lf 17249050873) (lf 15906218149))) (node (node (lf 9731907719) (lf 4094124085) (lf 17114587355) (lf 92368640737296)) (node (lf 2147663892) (lf 14430036103) (lf 1941677) (lf 1925187)) (node (lf 127005338427527) (lf 8781650092566125265038) (lf 140754200477912) (lf 127005338427527)) (node (lf 12819226791) (lf 16711885015) (lf 3277077) (lf 12819226791)))) (node (node (node (lf 1204359) (lf 434227) (lf 68725987057749) (lf 3350935)) (node (lf 2951695242168969035784) (lf 8523341871) (lf 1859683) (lf 14228414548)) (node (lf 14966546575) (lf 745549) (lf 140203773452495) (lf 136353804124246)) (node (lf 101716705222793) (lf 5839167571) (lf 68727664902204) (lf 101716705222793))) (node (node (lf 13221568645) (lf 101716973625493) (lf 15101305037) (lf 3178845)) (node (lf 5704425491) (lf 581699) (lf 495453140528414758) (lf 116559507521576)) (node (lf 417827) (lf 6241755205) (lf 140753327751344) (lf 16912449643)) (node (lf 1053944579064430754) (lf 46734747664404) (lf 9445881521099734106334) (lf 1053944579064430754))) (node (node (lf 11208351879) (lf 1531963) (lf 12913288357382577635406) (lf 3309933)) (node (lf 188435) (lf 13758931077) (lf 893035) (lf 15772057652)) (node (lf 12148121765) (lf 7449731143) (lf 1859763) (lf 12148121765)) (node (lf 4228259887) (lf 122610110881991) (lf 1157564759124410592) (lf 4228259887))) (node (node (lf 11342585993) (lf 8389107765) (lf 17114587343) (lf 117657408552976)) (node (lf 155037179535378) (lf 127008023044231) (lf 16980484301) (lf 16912449603)) (node (lf 1384489) (lf 1513254010252525584) (lf 2056315) (lf 1384489)) (node (lf 8781505959783715618958) (lf 16711950553) (lf 3178789) (lf 8781505959783715618958)))) (node (node (node (lf 1597587) (lf 417811) (lf 12839492374438441861196) (lf 3211591)) (node (lf 7674638256168252850316) (lf 17114325167) (lf 15839543492) (lf 15435874339)) (node (lf 999903581216882830) (lf 1679555) (lf 17248936173) (lf 15033262176)) (node (lf 828759099802173576) (lf 5839151123) (lf 141304224522429) (lf 828759099802173576))) (node (node (lf 13221798021) (lf 828761849185206420) (lf 16980353237) (lf 3342685)) (node (lf 5704687637) (lf 1630403) (lf 127008828350631) (lf 11275165736)) (node (lf 1466531) (lf 14027432133) (lf 811091) (lf 138555109113976)) (node (lf 7315267629) (lf 990910679573217476) (lf 9445881518900173848766) (lf 7315267629))) (node (node (lf 7305658333200028598407) (lf 4228341787) (lf 123710025162959) (lf 3285391)) (node (lf 712727) (lf 47834057990151) (lf 1941739) (lf 14227767363)) (node (lf 3154452519) (lf 4058707078566841466894) (lf 16712130791) (lf 3154452519)) (node (lf 7449468967) (lf 9076770979996205891734) (lf 3227907) (lf 7449468967))) (node (node (lf 13758505101) (lf 12685107381) (lf 53332690051105) (lf 15771762704)) (node (lf 1794203) (lf 13356277897) (lf 1957999) (lf 117661971955796)) (node (lf 26940786663433) (lf 15101206735) (lf 8523833435) (lf 26940786663433)) (node (lf 3288703017) (lf 8255152219) (lf 3211559) (lf 3288703017)))) (node (node (node (lf 2483101701) (lf 1482805) (lf 15101305051) (lf 3162443)) (node (lf 3422724115) (lf 4228259873) (lf 15839297700) (lf 16643981347)) (node (lf 794657) (lf 1925327) (lf 17248919761) (lf 139653010145376)) (node (lf 876591) (lf 14698602707) (lf 1139548160517701820) (lf 876591))) (node (node (lf 4764803079) (lf 4161159206) (lf 69825498701915) (lf 3293535)) (node (lf 14295408787) (lf 1459208065340948484) (lf 1108016365720846502) (lf 139649252048936)) (node (lf 29139809902597) (lf 15906480325) (lf 2056439) (lf 29139809902597)) (node (lf 11879686309) (lf 990910679573102740) (lf 141304359002337) (lf 11879686309))) (node (node (lf 1140924421) (lf 12685107355) (lf 15101321423) (lf 3187075)) (node (lf 14429642887) (lf 14430101703) (lf 1941613) (lf 15033172035)) (node (lf 6912532487) (lf 14966972615) (lf 16577781975) (lf 6912532487)) (node (lf 11879702695) (lf 14564384981) (lf 3326211) (lf 11879702695))) (node (node (lf 96216999387271) (lf 139100905971885) (lf 53332622835744) (lf 11274616867)) (node (lf 12684845205) (lf 14564335753) (lf 13503516619794991923246) (lf 15772319828)) (node (lf 468400752277372964) (lf 14027432081) (lf 16980599003) (lf 468400752277372964)) (node (lf 97318524493969) (lf 16846151899) (lf 3162411) (lf 97318524493969))))) (node (node (node (node (lf 1106053) (lf 11879653521) (lf 68725987057755) (lf 3326251)) (node (lf 13892968591) (lf 8523341883) (lf 9445746397716005126304) (lf 1335363)) (node (lf 990895282853200012) (lf 118761216065672) (lf 17114718415) (lf 126458199326806)) (node (lf 101716168335497) (lf 1712273) (lf 2072701) (lf 101716168335497))) (node (node (lf 4630814725) (lf 101716973740197) (lf 139103322218709) (lf 3342667)) (node (lf 7748434236364146507923) (lf 4026925088) (lf 56631493189671) (lf 98967321215016)) (node (lf 15100813457) (lf 5436448837) (lf 130857723101360) (lf 139653412798566)) (node (lf 1532079) (lf 51132995510293) (lf 69827176546366) (lf 1532079))) (node (node (lf 10134560903) (lf 12416614568) (lf 69825364418639) (lf 3228009)) (node (lf 117110136283269) (lf 14295801989) (lf 66527500754985) (lf 123157382692916)) (node (lf 99517145063557) (lf 6376005711) (lf 2056403) (lf 99517145063557)) (node (lf 15906349229) (lf 47834259308566) (lf 141304224751841) (lf 15906349229))) (node (node (lf 11342520455) (lf 8389107771) (lf 140202699579599) (lf 98965710602256)) (node (lf 1476558856) (lf 15503777927) (lf 16980484301) (lf 1597547)) (node (lf 783718705347707014) (lf 1712209) (lf 140754200477880) (lf 783718705347707014)) (node (lf 11745419407) (lf 15101272277) (lf 3326229) (lf 11745419407)))) (node (node (node (lf 1335431) (lf 3959857203) (lf 68725987057741) (lf 3178821)) (node (lf 97317584773257) (lf 8523341883) (lf 13060772241828601151522) (lf 14362001443)) (node (lf 999887088542466190) (lf 745551) (lf 140203773452463) (lf 138552827412566)) (node (lf 828759099802173604) (lf 6107603027) (lf 68727664771132) (lf 828759099802173604))) (node (node (lf 13221601413) (lf 103915996881045) (lf 16980386013) (lf 3244381)) (node (lf 46732801122323) (lf 680003) (lf 468430992672604198) (lf 117659019165736)) (node (lf 811043) (lf 7315497029) (lf 1007715) (lf 16913358972)) (node (lf 1417261) (lf 50583239688212) (lf 9445881521099734106302) (lf 1417261))) (node (node (lf 11208417415) (lf 4228358203) (lf 123710025195735) (lf 3342701)) (node (lf 5838659603) (lf 14295801989) (lf 909419) (lf 136351522422836)) (node (lf 12148056197) (lf 5302181903) (lf 1728691) (lf 12148056197)) (node (lf 7449485359) (lf 9076798002144061571270) (lf 3162371) (lf 7449485359))) (node (node (lf 756683911430455428) (lf 8389107757) (lf 9371954918371161194702) (lf 123154966773776)) (node (lf 155037179789339) (lf 8486466157489704943750) (lf 16980484269) (lf 16913031292)) (node (lf 26940786663461) (lf 15101206735) (lf 8523849851) (lf 26940786663461)) (node (lf 1450033) (lf 1117015867454570708) (lf 3227941) (lf 1450033)))) (node (node (node (lf 873787397950718084) (lf 12550840499) (lf 12839492372788973043788) (lf 3227975)) (node (lf 7674638256168252850312) (lf 139650796044462) (lf 15839543460) (lf 15436374118)) (node (lf 1318945) (lf 1794253) (lf 16040960209) (lf 15772418144)) (node (lf 828759099802157192) (lf 14430150867) (lf 1153060609606910172) (lf 828759099802157192))) (node (node (lf 1105927) (lf 846776247694688404) (lf 16980353229) (lf 3211615)) (node (lf 46732801122309) (lf 1728707) (lf 131407143297191) (lf 15771959336)) (node (lf 1859747) (lf 14832771277) (lf 811059) (lf 139654620758136)) (node (lf 4094009381) (lf 990910679573217428) (lf 9408965512754617893054) (lf 4094009381))) (node (node (lf 1122313) (lf 8254906427) (lf 140202833862871) (lf 3309935)) (node (lf 5838659603) (lf 56630687883271) (lf 1958123) (lf 14228676692)) (node (lf 2751782919) (lf 14027448519) (lf 16712130775) (lf 2751782919)) (node (lf 4228243471) (lf 9076798002144061472918) (lf 3252619) (lf 4228243471))) (node (node (lf 13758472325) (lf 139100906021045) (lf 53332689952801) (lf 136349106503696)) (node (lf 14698111123) (lf 14564335815) (lf 69826438291535) (lf 123159530176596)) (node (lf 57727112241161) (lf 14027448465) (lf 8523833403) (lf 57727112241161)) (node (lf 3288702993) (lf 6376087635) (lf 3227943) (lf 3288702993)))) (node (node (node (lf 4630585349) (lf 32988906012708) (lf 139103053766869) (lf 3195211)) (node (lf 5570224147) (lf 4094042145) (lf 1892455) (lf 16644333688)) (node (lf 6509830161) (lf 1794243) (lf 17248919729) (lf 15435915366)) (node (lf 10994736881380318609442) (lf 14430134419) (lf 1153060608667254972) (lf 10994736881380318609442))) (node (node (lf 2617368583) (lf 4161159190) (lf 53332690001999) (lf 3318163)) (node (lf 117110136283283) (lf 14295867589) (lf 1071983720075411622) (lf 12080144436)) (node (lf 10773096719422698307588) (lf 13758931085) (lf 2023651) (lf 10773096719422698307588)) (node (lf 12685025453) (lf 1761367) (lf 17249067257) (lf 12685025453))) (node (node (lf 2751537157) (lf 12819325083) (lf 17114603743) (lf 3219847)) (node (lf 2214780949) (lf 15503843527) (lf 1639370194860736556) (lf 15033983072)) (node (lf 88859811084653856798556166) (lf 16040714439) (lf 2039929) (lf 88859811084653856798556166)) (node (lf 12819243183) (lf 136903762043093) (lf 3350935) (lf 12819243183))) (node (node (lf 11745239183) (lf 16980091061) (lf 53332488618016) (lf 11275624488)) (node (lf 10805747853) (lf 118761216065732) (lf 13503584176538449985582) (lf 136353669906516)) (node (lf 468396903785332744) (lf 15101206733) (lf 16980598971) (lf 468396903785332744)) (node (lf 11879702697) (lf 14967070875) (lf 3195179) (lf 11879702697))))) (node (node (node (node (lf 1335429) (lf 797232803100295312) (lf 68725718605909) (lf 3178801)) (node (lf 44533509398537) (lf 516143) (lf 9445746397715736690848) (lf 1597603)) (node (lf 990895282450497676) (lf 118761216049288) (lf 17114718383) (lf 14362173526)) (node (lf 101716705222821) (lf 15101206673) (lf 68727731888189) (lf 101716705222821))) (node (node (lf 10000343173) (lf 99517816152213) (lf 15101305045) (lf 3178833)) (node (lf 1220629) (lf 1597507) (lf 61029808136231) (lf 11274838056)) (node (lf 303139) (lf 6241787981) (lf 1153052362329948336) (lf 16643981419)) (node (lf 1925295) (lf 50583239802948) (lf 69827176415294) (lf 1925295))) (node (node (lf 11208302727) (lf 16644513972) (lf 12913153249393756520526) (lf 3342697)) (node (lf 954862087049461892) (lf 1613957) (lf 197919140266024) (lf 126455917625396)) (node (lf 12148088997) (lf 7449747535) (lf 2056371) (lf 12148088997)) (node (lf 1433647) (lf 51682885550102) (lf 17249050849) (lf 1433647))) (node (node (lf 9731907717) (lf 68723570860085) (lf 14967038159) (lf 13087408144)) (node (lf 2147663880) (lf 127008023109831) (lf 16980484269) (lf 16643981379)) (node (lf 1035920284480454790) (lf 53331750412305) (lf 136905708208312) (lf 1035920284480454790)) (node (lf 16040452263) (lf 136904298930389) (lf 3244315) (lf 16040452263)))) (node (node (node (lf 1597575) (lf 3557187603) (lf 68725718556749) (lf 3293509)) (node (lf 7674566190327676371080) (lf 8523341871) (lf 1892579) (lf 14362632278)) (node (lf 999903581619568782) (lf 876635) (lf 140203773255855) (lf 139652339056726)) (node (lf 792726454291169416) (lf 5704933395) (lf 68726725247036) (lf 792726454291169416))) (node (node (lf 11074183301) (lf 846777897163571364) (lf 139103053717709) (lf 3277149)) (node (lf 3556941829) (lf 811075) (lf 495453140528185382) (lf 123156577386536)) (node (lf 1351843) (lf 7315628109) (lf 1007699) (lf 17046683755)) (node (lf 3288703013) (lf 121510330785989) (lf 9445881521099733975230) (lf 3288703013))) (node (node (lf 13355901063) (lf 4094124083) (lf 140202833862875) (lf 3211631)) (node (lf 188423) (lf 1630279) (lf 876643) (lf 138550545711156)) (node (lf 6641602578041397330052) (lf 7449862223) (lf 1126035161941164210) (lf 6641602578041397330052)) (node (lf 4228243495) (lf 8191327264458147414166) (lf 3187075) (lf 4228243495))) (node (node (lf 9731940485) (lf 68723570810925) (lf 1843297) (lf 126453501706256)) (node (lf 1269907) (lf 14027382981) (lf 15906480301) (lf 17046683715)) (node (lf 22542605918217) (lf 1712335) (lf 8389615707) (lf 22542605918217)) (node (lf 3288719401) (lf 1794139) (lf 3309861) (lf 3288719401)))) (node (node (node (lf 1089541) (lf 12148170899) (lf 123709890978005) (lf 3293511)) (node (lf 7674638256168252833928) (lf 4228358193) (lf 15168209060) (lf 1335403)) (node (lf 270353) (lf 1695939) (lf 17248936145) (lf 136354475212896)) (node (lf 385069) (lf 14698586323) (lf 1153060609606910140) (lf 385069))) (node (node (lf 1543577607) (lf 846777897163456660) (lf 1826911) (lf 3244383)) (node (lf 10182981059645083369476) (lf 1859779) (lf 135805189808295) (lf 136350717116456)) (node (lf 1351717) (lf 15906513101) (lf 679987) (lf 139654889193596)) (node (lf 7315234853) (lf 972894631594852500) (lf 141304359002361) (lf 7315234853))) (node (node (lf 1140924423) (lf 4501284810151336230938) (lf 15101321431) (lf 3342703)) (node (lf 5838659591) (lf 12027664488512300269574) (lf 1925347) (lf 14362001475)) (node (lf 6912548903) (lf 14966989007) (lf 17114783975) (lf 6912548903)) (node (lf 7449600047) (lf 9076798001593970114710) (lf 3260675) (lf 7449600047))) (node (node (lf 918828891648401540) (lf 16980091067) (lf 53332622934096) (lf 138548129792016)) (node (lf 14698373275) (lf 14564253833) (lf 69826438291503) (lf 126458065109076)) (node (lf 57727649128485) (lf 15101206733) (lf 114248139091603012690067514) (lf 57727649128485)) (node (lf 3288670225) (lf 8255168603) (lf 3309863) (lf 3288670225)))) (node (node (node (lf 1409392645) (lf 32988906012692) (lf 14832853205) (lf 3244363)) (node (lf 3025491222364862709779) (lf 4161241136) (lf 61029942616135) (lf 16912769148)) (node (lf 1319057) (lf 1925339) (lf 15906513073) (lf 15772467302)) (node (lf 1433773) (lf 14698569875) (lf 2089087) (lf 1433773))) (node (node (lf 2617434119) (lf 3355754518) (lf 69825498701911) (lf 3342687)) (node (lf 12147925125) (lf 1679557) (lf 1108012517094375590) (lf 13087703092)) (node (lf 10773132750418740527108) (lf 8707854109071898083468) (lf 2023635) (lf 10773132750418740527108)) (node (lf 15906250925) (lf 52232641372183) (lf 141304358969569) (lf 15906250925))) (node (node (lf 2751602697) (lf 9224227824150620029082) (lf 140202699612375) (lf 3342715)) (node (lf 1543675913) (lf 13893165191) (lf 2072813) (lf 15436636262)) (node (lf 96218610196615) (lf 16040845519) (lf 141303956299961) (lf 96218610196615)) (node (lf 11879702671) (lf 15101272279) (lf 3178761) (lf 11879702671))) (node (node (lf 13892722831) (lf 16980091053) (lf 9445746397716005191888) (lf 12080021539)) (node (lf 12684894357) (lf 972891882010476680) (lf 17114718439) (lf 138552693194836)) (node (lf 468400752277372936) (lf 14027432081) (lf 17114816731) (lf 468400752277372936)) (node (lf 11879702673) (lf 9224371956933029675162) (lf 3244331) (lf 11879702673))))) (node (node (node (node (lf 1597573) (lf 1466419) (lf 53332555767885) (lf 3277117)) (node (lf 2951695242168969052168) (lf 1040447) (lf 9445746396616225063072) (lf 14227767331)) (node (lf 990895282853150860) (lf 647245) (lf 16040714415) (lf 15772336214)) (node (lf 101716168319113) (lf 1728595) (lf 68727664902236) (lf 101716168319113))) (node (node (lf 11074084997) (lf 103916265447589) (lf 139103322218701) (lf 3293521)) (node (lf 3556941843) (lf 565315) (lf 495453140528414790) (lf 13087604776)) (node (lf 319523) (lf 7315529805) (lf 140753461969072) (lf 16644923512)) (node (lf 1925307) (lf 50583239802900) (lf 69826371108926) (lf 1925307))) (node (node (lf 13355786375) (lf 16644513960) (lf 12913288357932669026382) (lf 3178861)) (node (lf 1237015) (lf 14295867589) (lf 1925227) (lf 12080472116)) (node (lf 11342749829) (lf 6375989319) (lf 1859795) (lf 11342749829)) (node (lf 3288719399) (lf 423386199232135190) (lf 17249018081) (lf 3288719399))) (node (node (lf 11342520453) (lf 4094074925) (lf 17114587351) (lf 116557896908816)) (node (lf 2147647496) (lf 118211393151111) (lf 15906480301) (lf 16644595832)) (node (lf 1035923583015338118) (lf 53331750395921) (lf 140754200232120) (lf 1035923583015338118)) (node (lf 16040583343) (lf 16711885013) (lf 3326235) (lf 16040583343)))) (node (node (node (lf 1335443) (lf 483379) (lf 12839366271999406669900) (lf 3342661)) (node (lf 7674638247921714299016) (lf 17114325179) (lf 15906414757) (lf 15033720928)) (node (lf 999903581619536014) (lf 12175328519692063703106) (lf 9372022478413690945710) (lf 126458870415456)) (node (lf 828755251310133384) (lf 6107619411) (lf 141304224768189) (lf 828755251310133384))) (node (node (lf 13221666949) (lf 846777897163571348) (lf 14832804045) (lf 3293533)) (node (lf 5704425477) (lf 1614019) (lf 495452590436827174) (lf 126455112319016)) (node (lf 1368227) (lf 6241755149) (lf 1007667) (lf 17047576702)) (node (lf 4094042157) (lf 121510599237829) (lf 9445881521099197104318) (lf 4094042157))) (node (node (lf 13356032135) (lf 8254890043) (lf 15101321435) (lf 3244399)) (node (lf 5838659591) (lf 56630687948871) (lf 1007723) (lf 139650057355316)) (node (lf 1368103) (lf 7449731087) (lf 17114800375) (lf 1368103)) (node (lf 3154436111) (lf 9076798002144061571222) (lf 3195139) (lf 3154436111))) (node (node (lf 11611021453) (lf 11658900734477227950124) (lf 53332690051153) (lf 9664552976)) (node (lf 1532059) (lf 14564253893) (lf 139104127393965) (lf 17047249022)) (node (lf 57727112241189) (lf 14027448465) (lf 8389615675) (lf 57727112241189)) (node (lf 3288719377) (lf 6376104027) (lf 3326245) (lf 3288719377)))) (node (node (node (lf 1409359877) (lf 12550824083) (lf 139103322218715) (lf 3342663)) (node (lf 1543675923) (lf 4228358177) (lf 129757540286628) (lf 1925283)) (node (lf 6509830161) (lf 1794255) (lf 17248936113) (lf 138553498501216)) (node (lf 483375) (lf 14295916691) (lf 1153060609606779068) (lf 483375))) (node (node (lf 2617319431) (lf 4228177943) (lf 53332690034775) (lf 3277151)) (node (lf 12147925139) (lf 1613893) (lf 1108016365720846534) (lf 138549740404776)) (node (lf 29140078370853) (lf 14832738501) (lf 67076786634802) (lf 29140078370853)) (node (lf 7315365933) (lf 990909030104334484) (lf 17249067261) (lf 7315365933))) (node (node (lf 2751537159) (lf 12819341499) (lf 140202833862863) (lf 3252619)) (node (lf 14429642899) (lf 12027736546106338197510) (lf 2056427) (lf 14362894422)) (node (lf 6912598055) (lf 16040730831) (lf 17114783959) (lf 6912598055)) (node (lf 4058562945784431820814) (lf 123709622509781) (lf 3293443) (lf 4058562945784431820814))) (node (node (lf 9731956871) (lf 12685058221) (lf 53332622934048) (lf 139647641436176)) (node (lf 10805797013) (lf 14564335813) (lf 69826438094895) (lf 14227955796)) (node (lf 216195324652584968) (lf 1712333) (lf 17114833147) (lf 216195324652584968)) (node (lf 11215841098488869093392) (lf 14967087323) (lf 3326247) (lf 11215841098488869093392)))) (node (node (node (lf 2483200005) (lf 29140413874196) (lf 16980353243) (lf 3260747)) (node (lf 10134659219) (lf 4161241120) (lf 57731273252903) (lf 17046683683)) (node (lf 1843361) (lf 1053962173398220994) (lf 140753462198480) (lf 136354877866086)) (node (lf 1925293) (lf 1744981) (lf 69826438225983) (lf 1925293))) (node (node (lf 4764917767) (lf 4161060886) (lf 69825498701903) (lf 3342691)) (node (lf 14295408773) (lf 13758931077) (lf 1108016365720617126) (lf 116560312827956)) (node (lf 99517413531813) (lf 1695823) (lf 2023603) (lf 99517413531813)) (node (lf 12684992677) (lf 51682885648454) (lf 17249067233) (lf 12684992677))) (node (node (lf 9740061023700435124228) (lf 1548349) (lf 14967070935) (lf 10939924496)) (node (lf 2214780937) (lf 15503909063) (lf 1941709) (lf 876611)) (node (lf 127005338443943) (lf 16040714383) (lf 141303956054201) (lf 127005338443943)) (node (lf 16040468655) (lf 136904298930391) (lf 3326217) (lf 16040468655))) (node (node (lf 11745222791) (lf 1564735) (lf 8302034753247350751392) (lf 12080930868)) (node (lf 846764701211852940) (lf 114362498449544) (lf 16040911055) (lf 139652204838996)) (node (lf 101716168335525) (lf 1843409) (lf 17114816699) (lf 101716168335525)) (node (lf 11879686313) (lf 1810525) (lf 3260715) (lf 11879686313))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xefa2bac4cf0ae9 0x166239bc2cf0876 0x2c407047398862 0x2f40a182348e77) (w 0x1cf62b585a48287 0xe9239fc3890781 0x16923a0c5870a5a 0x1341b047438a5a)) (q (w 0x76c0ef8459021e 0xcee19d80748e8b 0x8243a3c0b10439 0x155c23183ca8e93) (w 0x12ac299823c8e97 0x15c02d80008e9b 0x14fc2a484b88e9f 0x1d4e06880e08ea3))) (q (q (w 0x16a23aac1450465 0x8ea3abc53d0a86 0x113c18f47598a5e 0x14d41e0475b88b2) (w 0xbc05c80128ebb 0x8ea3afc3b10766 0x15dc2c947618412 0x1d961c483a68ec7)) (q (w 0xf4a3b3c557079d 0xb641e6c3cd0a7a 0xb0c1da476988a2 0x1d8a3b6c0c30ed7) (w 0x1b2c36686cf0b6a 0x1dbe26e86cc8ec7 0x15923b8c4dd0df9 0x14e42c947738482)))) (q (q (q (w 0x1b2c1f386be8eeb 0x1de632d861a8eef 0x6a23bdc5770b2d 0x1374248477d8522) (w 0x1e0616f84bc8eff 0x16823c1c2df07a1 0x1e1e1df87858a5a 0x16523c4c2bb0761)) (q (w 0xb841e9478b8aee 0xf321e9c55708ce 0xa1c2d2478d85c2 0x1e462dc877a8f1f) (w 0x8e23c9c53f045d 0xee20e7c1d3039e 0x82410f41d38576 0x1e5e26e859a8f2b))) (q (q (w 0xc3c300863b0c41 0x14140d447998336 0x8ba3cec4d30f37 0x1e8605d879f842a) (w 0xd2e1a5834f0f0d 0x180a1a7c2e10025 0xeca301c19b0bb6 0x1d0c1df47878726)) (q (w 0x1e8e13d85968e87 0xeca3d2c27f0541 0x10bc18f47a78862 0xcc418147a9883a) (w 0x1b9c00947ab8602 0x138c2cd46e78d36 0xe241d447ad8866 0x1ec617083d08f5f))))) (q (q (q (q (w 0xeda3d9c43d08f1 0x51416082330a96 0x1ede12085628f6b 0x63a1a7c2b1069d) (w 0x16923dcc12d025e 0x137428f45718ae2 0x1ef629a83a88f77 0x1e8a300c6010335)) (q (w 0x3cc1fe47bf8856 0xa1c11f40f3873a 0x1d7e3d4875e8f83 0x10bc15d80bf0771) (w 0xe541cb831f0026 0x10bc0e947a98ebe 0x1f0e1ca831f03a7 0x124a3e2c2c10769))) (q (q (w 0x14c18247c789b2 0x15ac2c547c986c6 0xcc419a84908f97 0x1f3e26f85228f9b) (w 0x8e23e8c4350f1d 0x82410d47d3850e 0x1f5e16084948fab 0x1f0a3ecc5810a99)) (q (w 0xf9c097875f0182 0x1f0e29a821c8ebf 0x1e223d4c3e70f51 0x1de43264789885a) (w 0x1e3a3edc4f9061e 0x1f7e3e987dd8a5e 0x47408747e1887a 0x1f962bb85a88fc7)))) (q (q (q (w 0x17f43f3c6570ba1 0xadc24847e98002 0x9cc13c81a88fd7 0x43f3861c84e7) (w 0x10f41df47e7861e 0x1fbe26c84908fdb 0xff23f8c2870541 0x107c1fe47f381e2)) (q (w 0x13a424847f581e2 0x1fe610482388fef 0x1fee13a827d0351 0xa4a3fec1450925) (w 0x42e087810b04b6 0x161a12dc5db0bb1 0x1fac1d245d98f8e 0x173430582b88bb7))) (q (q (w 0x1ffe18786190fd7 0x16923cfc0b70f3d 0x15ac2c348018ad2 0x201614387f89007) (w 0x16a2403c135043d 0x9fc11c480988ce 0x203617784949017 0x46423b480f82fe)) (q (w 0x10d4409c4091023 0x2c429a821e902b 0x206620485d8902f 0x14841a984e7063d) (w 0x58a1a9c2b10a4e 0x7842b08563101e 0x4bc2a888150b62 0x203e25884b3009e)))))) (q (q (q (q (q (w 0x6f629381bd0a3d 0x20562d883c90ac1 0xa7a40dc3db0ac1 0x207e134881d8232) (w 0x58c120881b0d7e 0x158c40a827f03c2 0xa7a410c04f025e 0xf9c2b0482384d2)) (q (w 0x2084413c6f1104b 0x20a60a7823e9043 0x10d41e2482b81a2 0x344415827f0b62) (w 0x20be3f78588905b 0x12cc41082cd1059 0x6040b148218aa2 0x203c410418183b2))) (q (q (w 0x20862bf81a8901f 0xf12413c551104d 0x20c621e882d81a2 0xf9c37f4833859a) (w 0x15442b088271066 0x2062413c80f05be 0x1b3c2b5856302fe 0x161a40cc4b10aa2)) (q (w 0x14b41d3483389b2 0x20de1348748906b 0x20662a887b71032 0x20e62e985d10001) (w 0x82410f81350bb1 0x12c441a80b11077 0xe9a41ec0b10812 0x161a41fc4090a6a)))) (q (q (q (w 0x3923f7c4090fde 0x3441e1484180ba 0x1c34422c3891087 0x149a423c2cd05be) (w 0x15840b181d905e6 0x154440788271032 0x203e259804f025e 0x162a40cc3990fb1)) (q (w 0x180c32a482784d2 0x212e06380e09093 0x136a426c32b0b0d 0xc3c30c85cd0c8e) (w 0x214605283aa909f 0x8bc0a182150025 0x214e0af81a88287 0x66a42ac0b10f29))) (q (q (w 0x14bc10e47e98fd2 0x209c13480b110af 0x66a42cc6a3104f 0x14cc11c485b8bfa) (w 0x217e13f85b290bb 0x6a230ec61d061d 0x50c430c27704e2 0x14b42c541438482)) (q (w 0x170439a4863874a 0x151411948658b76 0x11843f948678f46 0x13b424948698afa) (w 0x15fc0bf831f0352 0x7842d481630afa 0x15842b188150792 0xf26027812f0562))))) (q (q (q (q (w 0x11e2276c0b1043d 0x13ac24948158232 0x21b629785a490d7 0x17362e685cb0001) (w 0x21be1c482cd1085 0x172a438c2df0e16 0x1d4a2e5c0010fd6 0x21ce05887eb8232)) (q (w 0x208243ac43508ed 0x102423b482189ae 0x49409484ec90ef 0x21ee23085b290f3) (w 0x1f4c386487d8afa 0x20d6204883490ff 0x53c41f85bb10fd 0xb7c438880f10de))) (q (q (w 0x4bc0a18162901f 0x136429685da8287 0x39241fc58d0b16 0x1d3c000887f819a) (w 0x66c2fe85d30ba2 0x102441f826b04c6 0x464382868b0daa 0x50c0e2815f0d56)) (q (w 0x203c05280a9015e 0x21bc383883d0d82 0xb7c258804f0562 0xe241e1414390e2) (w 0x50e2e081428ba3 0x6022e9c5770b55 0x12cc0278527025e 0x50c2b082f30ac6)))) (q (q (q (w 0x9fc11f41438aa2 0x13e414188488303 0xbce2d085a503aa 0x11e22fec2090479) (w 0x1f84383474f86c6 0xac416d875e8fc3 0xf9c2b2475f809e 0xf0c29a823c901f)) (q (w 0x20fe1658494907b 0x1bc4424c0d11079 0x50c0a782cd05be 0x21c605680e68287) (w 0x13c09782b10f51 0x15940bf84928f53 0x694268816307ce 0x13c09785510f52))) (q (q (w 0x50e0a182db0962 0xec23d4c2cb0771 0x10f435c48818582 0xa3c2d948838d56) (w 0x221e2e08526910b 0x1de618787790c65 0x15fc44248898892 0x222e0fa82a2910b)) (q (w 0x8c2446c40908f5 0x2124380488f8296 0x120a449c3e91123 0x224a44ac3ff0226) (w 0x224e0a78561059a 0x224a44bc3e90ac1 0xf22449c5510286 0xb9423385a909ae))))))) (q (q (q (q (q (q (w 0x12cc25885511126 0xf2444b87188793 0x11fa1e4c1430aa2 0x34411e44b188aa) (w 0x53c16f870d0967 0x1cbc3af48938412 0x1bfa3afc8930d9e 0x22423afc75f108e)) (q (w 0x16f40a782cd05be 0xf260a183c90ebe 0x129a3afc14f0bf9 0x24a423c3c30a62) (w 0x123425e489180f6 0x142c0d448938aa2 0xe6422583ca9133 0x227622d85ac9137))) (q (q (w 0x227e27984f50f31 0x12b2450c5310955 0xdd424348a382aa 0x15ac2d048a5884e) (w 0x1af4364875a914f 0x22a62a885648eb7 0x22ae0a782cd0979 0x149a450c8a10785)) (q (w 0x3bc12e48ad86fe 0x7840258162915f 0x22ce26e85949163 0x16aa45ac0470979) (w 0x152411648b78a82 0x22ee2a482309173 0x12e212dc25b0001 0x1dc04948bd8aaa)))) (q (q (q (w 0x23061718302917f 0xd82461c4530ecd 0xdfc18148c580fa 0x232621183b2918f) (w 0x168a465c48d096d 0xfa42b348cd8ad6 0x234617188c6919f 0x16c42d685051041)) (q (w 0x13f4442877d11a7 0x150424b477d8aaa 0xa3c2d648d58b26 0x16c246bc8210352) (w 0xcea2d7c5af0a72 0x4bc458402b8056 0x59609781648677 0xbaa287c4d30a1d))) (q (q (w 0xf743b442eb8562 0x58e09781628b63 0x5320b3c12f02cd 0x154c40d414d825a) (w 0x206e2e388ce8ed3 0x56a26dc4c909b5 0xa9c15c415b824e 0xb5615482d48573)) (q (w 0x13ea16bc2a905ad 0x132c27c44fb8996 0x122e266848a89f3 0x4f209dc1250275) (w 0x3641e9413d824a 0xd4e0cf835287a7 0x227a1a5c4430695 0x7743a2489f8996))))) (q (q (q (q (w 0x175e2eb800083bb 0x22e7c5cf0001 0x17e40cd40018baa 0x17e62fd819a8bab) (w 0xc3a0cdc5ff0335 0x186c18745fb8c32 0x186630f830e8bff 0xc3a30dc621061d)) (q (w 0x18fc245430f8c46 0x15d632e85748917 0x17ea2eac6590ba9 0x196c2e745fb8cb2) (w 0x17e632d85f88b9f 0x17aa2ffc65b0bfd 0x195c2f945eb8cae 0x184e32b86128be7))) (q (q (w 0x230fc6570c85 0x19440cd40018ca2 0x186632886188337 0x1852306c63b0c19) (w 0x18ec31346158c76 0x188e31d862e8c43 0x175a313c63b0c71 0x18ec30d45d78c76)) (q (w 0x17be30485ee8c37 0x17da2f3c6090bcd 0x18242ef45f78c12 0x178e30485e28bbf) (w 0x4a18ac3150025 0xabc00942b38566 0x18263718012855f 0x4a152c2a50025)))) (q (q (q (w 0xad400942b18562 0xc461888012856b 0x4a18dc31b0025 0x1b4c009462f8d4e) (w 0x18ee37580128c73 0x4a31fc6ef0025 0x1b7400946438dae 0x195e36d80128ca3)) (q (w 0x4a32cc6bd0025 0x4418f40138cca 0x196e342831e8023 0xc7a003c007063d) (w 0x1a5c32d400d801a 0x182634a8608863f 0xad2152c6830549 0x4ac24542b58266))) (q (q (w 0x18be33d862e8917 0x18ea31cc6890c71 0x1a8431f463b8d3a 0x190e34686428c7f) (w 0x195a328c6930ca1 0x19fc32c46578d1e 0x4e32f80128cb3 0x1c00680110dcd)) (q (w 0xdec28f465b8e4e 0x115c006465d89be 0x82410e465f889a 0x51410a82308ccb) (w 0x1a1627e85208d07 0x1f9a353c25f0545 0x87235ec38d0716 0x15dc2d646d38f7a)))))) (q (q (q (q (q (w 0x1b6e06488388daf 0x15c236ec1550951 0x2dc31c45718872 0x1bae10988ae8dc7) (w 0x1fd2377c20f0fd1 0x1d162bc845f0732 0x8541cd80d70145 0x1302051c0b701da)) (q (w 0x36c11d47bd85be 0x1fd6108823a8fcf 0x2941d448af8192 0x212e089884a9163) (w 0x11da46cc4010749 0x1b5a46dc4010872 0x155c36b48dd88ce 0x238629a823a91bf))) (q (q (w 0x66e137819b0c0d 0x1692000c0010bc1 0x554255426f886a 0x119422f865a8bc3) (w 0x238e29782388c0f 0x18fa472c1530479 0x239e3978007001a 0x1b603680650129)) (q (w 0x1b6a45fc061117d 0x3643c646db819a 0x133c2c487288f1b 0x133c2c348e98992) (w 0x23b61ec83b291d7 0x14da3d8c0d90f61 0x15bc2c548ef841e 0x23ce2ab85b291e3)))) (q (q (q (w 0x23d603688bf0dcd 0x23de06b80d90dcd 0x23e60e481cb0b45 0x23ee15582a70749) (w 0x23f60e481cb0b4d 0x8d247fc0a501cd 0x238c47c4901848e 0x1892471c1c9038e)) (q (w 0xf2a312c3690bf6 0xf3a481c55905be 0x1f92482c39307b2 0x16dc46f49078b6e) (w 0x242e29984aa9213 0x24360e481c7047d 0x1632475c4c911d5 0x98c478490f835e))) (q (q (w 0x600080b491e3 0x39a488c03f0955 0x129a489c05b015e 0x244248ac347069a) (w 0x119c39a4911807a 0x246627e8526922f 0x20e431680a90825 0x168248dc61d0c32)) (q (w 0x169248ec4cf0996 0x12da48fc2830ae6 0x248e27e892185be 0x2372492c25f053d) (w 0x168246ec5570b6e 0x249e21f8479068a 0xaba494c283053d 0x15c43f492b8062))))) (q (q (q (q (w 0x24b600f817a90ff 0x16ca487c1b1121d 0xf643c1492f89fa 0x5b411e47838726) (w 0x155c27e84be82db 0x24ce06083b69263 0x1692495c12d1255 0x15cc2d145a5887e)) (q (w 0x24de48286d0926b 0x9e613c84e50f15 0xac23bdc5b70ef5 0xc9c3a049398022) (w 0x195427c493b8646 0x24fe13587e8927b 0x24a24a0c4fd0971 0x7c4300492984c6))) (q (q (w 0xa24150494383da 0x251e2db8278928b 0x44003800d0c85 0x47447a49498e0e) (w 0xf542a384b691eb 0x11224a5c2df09fa 0x15042d944498c7a 0x252c25b833b129b)) (q (w 0xb7c2ac84fd1262 0x24c61c583a48677 0x253e219841f0cb5 0x8ea4a8c57b0b31) (w 0xe4c48147dd8fba 0xb341e6490387b2 0xb7c1814953818e 0xdb41bb865a92ab)))) (q (q (q (w 0x25663d6865a92af 0x235a4adc57b0b29 0x9e446f87e503ce 0x257628084be84f3) (w 0x6a413984e50b29 0x257e006892a89cb 0x13f42d485410971 0x150425b49618b76)) (q (w 0x13f40a189638b52 0x234a4b0c5bb12c2 0x10e430d49658522 0x10e430e4967887e) (w 0xe2c46c4969887e 0x1cbc00888e68717 0x239e23386fe91b3 0x25ae1c983db0765))) (q (q (w 0x169a3b4c5bb0ed1 0x119c376496d89e2 0x170413d87ac92df 0x25ce2da878a92e3) (w 0xf524bac36708f5 0x25e60638977859a 0x25ee1ea85470979 0x24e616c82e11271)) (q (w 0x1db24bec0bb0561 0xafc182497f8726 0x260e13582a29303 0x261606382df0799) (w 0x261e16c84650795 0x58a3eec2870fb9 0x262625e84b703ca 0x262e03083830605)))))))) (q (q (q (q (q (q (q (w 0x2636181802905f5 0x1e8a4c7c0bb0769 0x1ec048499187fe 0xa442d5499383fa) (w 0x218411749958a0a 0x16ec2b049978182 0x23ec36849998a9e 0x267623385b29337)) (q (w 0x192248ac91508f1 0x267e26d82b90c1a 0x26861d381b70042 0x268e14281570471) (w 0x175c36d81590479 0x129a4d2c60110b6 0x129e48a83450682 0x248a48ac1f30545))) (q (q (w 0x13c425449238aae 0x162c2b4852b0b66 0x12dc1e484b8934f 0x26a62a7859d0793) (w 0x16624d5c2690b11 0xdac24249ad89ba 0xbaa4d8c459135f 0x17142c949b386b2)) (q (w 0x26de26c8498936b 0x126245ac0451169 0x137c29449b989be 0x26f6003862e9377) (w 0x26f24dfc4350f19 0x2524dec011001a 0x14ec24a49c180de 0x27161ca83b69387)))) (q (q (q (w 0x271e27081490925 0x12e24e4c48f076d 0x124a0a1c4b70286 0x16ec2b149cb891a) (w 0x273e2468490939b 0xee24e8c0b70c5d 0x27561f389d38582 0x275e06180bb0c5d)) (q (w 0x50a4ecc5c10ac5 0xe9a4edc551091a 0xd2c1a849dd8162 0x13743ba89d88697) (w 0x1dd61c983b086a3 0x1b5a4efc3e10ac9 0x2f444749e18a9e 0x22061f18880911f))) (q (q (w 0x1e1a4e9c3e313a5 0xdfc294478787ae 0x274605e89d093c7 0x2796201843708ed) (w 0x279e135890f0545 0x8ec45781570ddd 0xdfc24246ef847e 0xe9a4f5c3dd13d3)) (q (w 0x8e21f9c3ef07e6 0x210a4f6c1270252 0xea24f7c2ab0552 0x27c615382ab0162) (w 0xeca4f9c2870dd9 0x23ea017c3b1005e 0x46407049f58812 0x27e6104853693ef))))) (q (q (q (q (w 0x16ba4fdc2ad0556 0x27bc36a49fd8a0a 0xdfc1ee847c93ff 0x280e42186d49403) (w 0x280a3d4c0bf0f51 0x280e15582a907b2 0xa92502c2c1076d 0xa7a503c0a1017e)) (q (w 0x164c12f85b713e6 0xe1424149f38b32 0x282e16d84b69413 0x8d2506c5550a12) (w 0x13f42d44a0f828a 0x93c4774a118aaa 0x1a477c2ad0556 0x11fa509c47f06ea))) (q (q (w 0x248250ac45106d6 0x285e24689218ab2 0x286615582a90785 0x15dc50dc4dd0b25) (w 0x140c22b85ae943b 0x4400382a4943f 0x288e1ff88fa9443 0x10943684a258da2)) (q (w 0xe4c3e24a239446 0x28a60e0814c944f 0xa92515c45b0b5d 0x16ba050c0a1017a) (w 0x4ea516c50308d2 0x280c3e24a2f8bd6 0xed2518ca070726 0x28ce1c982cb07b2)))) (q (q (q (w 0x47c1ee8a151425 0x27d41ff86d908aa 0xa9451986d11336 0x27bc36a86e101da) (w 0x28c436840a18142 0x1b5405086bb13e2 0x28637480f113de 0x91a509c5770f7d)) (q (w 0x28561178233028a 0x27fa518c48d0fad 0xf7436a4a338726 0x152424a4a3593de) (w 0x52c1628a378466 0x9ec15583a9014a 0x28e64f886bb054e 0x28ee47781af0335))) (q (q (w 0x28f6150829f11c6 0x281251fc6ed050e 0x28cc5024a418862 0x28e43688a070862) (w 0x28605080ed054a 0x14da503c0a513ed 0x28ce15682ab0ad2 0xa72521c5771329)) (q (w 0x170c3df4a45850e 0x154c1f08560948f 0x292e16c83d09493 0x29362a983db079d) (w 0x2782527c0b10ea5 0x15442b049e18b6a 0xecc19b83b494a3 0x29560fa82a094a7)))))) (q (q (q (q (q (w 0x1bb452bc56b0f1d 0xaa406883c694b3 0x10841dc43c78556 0x16f42a7889694b7) (w 0xf2c02683ce94bb 0x297e1f0878c809b 0x154c1c983db0099 0x10d452b896e94c3)) (q (w 0x158252fca5f14c7 0x29962a983e10b82 0x297e0508a5f0dd2 0xf341aa83990019) (w 0xf8418187ab07a2 0xd56022804b0aa6 0x154c1ef85c70ac1 0x299e26e84928f57))) (q (q (w 0x120252fca5f13fd 0x89c2494a69823e 0x158429c8a4694d7 0x29b6068823a948f) (w 0x149a537c2c10921 0x10f452b4a718406 0xffc4df847694e7 0x4641ec83930766)) (q (w 0x10d43ee896e94eb 0xa7c4868a3a94ef 0x28ee36f86810542 0x28561ea854b1429) (w 0x28ec14386ed0aae 0x1aec13d8a7701b2 0x1b444fa89f10dd2 0x1b5405082e114ea)))) (q (q (q (w 0x27dc052811913de 0xf643c44a3b94be 0xb8450a47898726 0x1b5451d80c70aae) (w 0xea405280a113de 0x1aec153827b0556 0x297c4fa86e913e2 0x1a044fa89f1147e)) (q (w 0x27ca50ac1190dbe 0x66c26e82091466 0xa7c47188ef035e 0xa1c36f86810542) (w 0x285436884310b06 0x11b42ce85c90232 0x155c49b48ef94be 0x31c50a88ef0dda))) (q (q (w 0x23be4f786d51476 0x138c219880113e5 0x119c00682870b92 0x10d41fd896f08ca) (w 0x284370811911de 0x27bc36a846d14be 0x20061b6830487f7 0x16b2477c4650f19)) (q (w 0xa7c376827f0aae 0x27ec13485690ad6 0x24de4f786d514c6 0x27d436880c114e9) (w 0x24dc35d89ef0daa 0x1ba41fd80a10232 0x25be17083d4926f 0x1f4406c85430a72))))) (q (q (q (q (w 0x1f462b485770dda 0x27c435d8a250f45 0x3e450249f38da2 0x27cc1c984310b2e) (w 0x24dc1fd80a10fa2 0x1a0451e40f993fe 0x1e321fdc2870dbe 0x1b54340c45507ba)) (q (w 0x10944e947d193de 0x3e43e886d8926f 0xdd423f40a18142 0x1f461bf848281f3) (w 0x27ce26e83ff0b25 0x1ba24fdc1df0a3d 0x10d42e285bf14b2 0x47c1bf847f090e))) (q (q (w 0xe5c1d949ff946a 0x27fe51189fe942b 0x256a510c00d1441 0x1b84510495b89ba) (w 0x288e0ed85249443 0x1252512c3970f89 0x116423f4a33891a 0x28ee16d82fa946b)) (q (w 0x164a51ec2c105f5 0xcc419a83b10a86 0x28fe08f847e866b 0xa1c11d4a598852) (w 0x298e0688a5f8412 0xff253ac11f0909 0xffc23d43fd8832 0x224c1aa898894ef)))) (q (q (q (w 0xd5624682df0aa6 0x29e61be80710129 0x22ca53dc27b0f2d 0x149a53ec57704f6) (w 0xd5c2904a7f86da 0x16dc5214a818a52 0x9e62db82789487 0x1f2607387c908f5)) (q (w 0x107415288ef1441 0xec405c80bf085e 0x280c16083930f8a 0x27d44f786d10daa) (w 0x1b62510c9ff0db2 0x1d2541c9ff0232 0x166427484eb023a 0x28e41fd86ed0aee))) (q (q (w 0x29413d81050202 0x27c41d483ff0d76 0xa9c15586d11336 0x2a0c51086e90142) (w 0x2941ff87c880eb 0xb041c983b50762 0x1b5454180751406 0x1d64ff86d913de)) (q (w 0x28616c836d1479 0x12e2082c5070a41 0xb043ba43fb82c6 0xe6422f83ce8dab) (w 0x266e1cc83ce8eeb 0x151c24a8a290921 0x27c61bf830493df 0x164a4ffc5c50f2d))))))) (q (q (q (q (q (q (w 0x280e2bb84dd0b6e 0x1662510c43508fd 0x9ec1194a2987fe 0x248e24689229473) (w 0x18e2541c75d0479 0x1be400680070022 0x1bae14786ea950b 0x7f40d4882110c2)) (q (w 0x25c3f44a878402 0x8e44d1823d0502 0x514109822c8fd3 0x14040fd85209513) (w 0x642545c59b0ff6 0xbaa0c8c15f03f6 0xbec182835b008e 0x2a3e2aa84b6951b))) (q (q (w 0x12fa3c1c5590f05 0x1e62548c4fd0aaa 0x1582549c28b051a 0xc40a64a9587ca) (w 0x2a6624881bf152f 0x164c2a08a9b8926 0x2a762e084dd0f2e 0x2542462c36f1189)) (q (w 0x96a4a8c1a90ff6 0x218a54fc0ab0166 0xdd40064aa18812 0x1d7411d4aa386d6) (w 0x95c0d4475d81a2 0x2a962cb85930386 0x17ac06a88e50275 0x17ae300885b0bae)))) (q (q (q (w 0x35411e80410785 0x2aa61a082d6954f 0x1f4a555c43d0e7d 0x23a556c129024e) (w 0x25fa047c09301f6 0x45c23c40fb87b2 0x1eee2e287ba92ff 0xf02513ca270d0d)) (q (w 0x17407347858f0a 0x2ac63e9869e955f 0x1cfa523c3e9148d 0x49c2594ab381a2) (w 0x52443544b38252 0xe4c1ec87c4956b 0x2ae62a387d6956f 0x2aee27e85550ba5))) (q (q (w 0x2ac255ec55313bd 0x4a409385610b76 0xf52558c3e10aa6 0x1a2a55fc5b30a86) (w 0x158a558cab10966 0x1682560c54f0b7a 0x1e3a561c56b087a 0x3445554ac5887a)) (q (w 0x2b262048764958f 0x12ba565c4c30951 0x25de278854312ee 0x1a2c23385571295) (w 0x49c11e80c70966 0x252e556869f0252 0x49c2d789770b59 0x1ff24bbc5570256))))) (q (q (q (q (w 0x130c1ea86790a8e 0x144425784a9059a 0x1a64095812709e2 0x51440644af9562) (w 0xb3425584c30cf2 0x15042a183cf07aa 0x4ac4bb84af0b66 0x12cc34584670aae)) (q (w 0x8f406389ed04fe 0x2ab434f8129024e 0x1a42093cab10d32 0x2572093c1271296) (w 0x140c53f412b82be 0x19e6052821e895f 0x19f2348c4fd1351 0x286a34cc12710f2))) (q (q (w 0xffc4d6469f8b8a 0x16dc459480d874a 0x97c05282209297 0x25de0fc889092bb) (w 0xa8a4d4c43d1021 0xd5c28749ad8232 0x164a4f6c5210a52 0x21e43434a7f8866)) (q (w 0x21e61c988ec8d0f 0xf5c46448ed8862 0x7ac29048c98726 0x1a2c1ec8686955b) (w 0x1a1e093867d0966 0x2ac6091838100d9 0x87c0528699144d 0x12cc34581250252)))) (q (q (q (w 0x496093867d0d0e 0x2932093c2ad0915 0x16dc55d41298726 0x122e1ec86d4855b) (w 0x2582259c5551399 0x15440a1467d8aaa 0xcd619983348287 0x29f21a8c5c106a1)) (q (w 0xf6405046878b6e 0x1a2e08a8a548143 0x12fa34cc555125d 0x273225dc4bb0a76) (w 0x103449d44bf8a9e 0x9e62ab82788dab 0x24be35a80690ce5 0x24ee35a80630dcd))) (q (q (w 0x25862008407061d 0x27224e6c42b14f5 0x165c2cd88670a86 0x219e060827b0862) (w 0x172a4afc01112bd 0x16e43f245cb824a 0x289e2df8a089393 0x1e8a526c2010a51)) (q (w 0x192253ec579083e 0x32c1e146498c42 0x93411c4abb8722 0x21742544acd8496) (w 0x2b3e0e581c910bb 0x11f2568c0d101c5 0xf02569c37f07c6 0x18cc2234ad58196)))))) (q (q (q (q (q (w 0x1bb43968ad78bfe 0x25f6061897c95b3 0x2b6e2ab839907a9 0x172c18784050749) (w 0x8f256ec12504b6 0xe9256fc0d30422 0x24fa426c40d109a 0xe9c1d2858b0042)) (q (w 0x6b409e493f824a 0x4f62f4813c95c3 0x155426084d31131 0x1c00880129133) (w 0x1f92571c671001a 0x10ac2cc4ae58b6a 0x155c22983d495cf 0xdec214848295d3))) (q (q (w 0x2bb6135858a95d7 0xf3248ac1151229 0x226a023c043008e 0x168a577c55905be) (w 0x185c16b4af18eb2 0x2bd6105874695e7 0x11da57bc547076d 0xbca192c479064a)) (q (w 0x49444f42f3824a 0x173609285cc913f 0x1af22e7c1250b9d 0x49412d46bd824a) (w 0x20e6092883884b7 0x18022ebc1250bad 0x4943014601824a 0x216e092885a8c07)))) (q (q (q (w 0x17e22eac1250ba9 0x4943cc45f9824a 0x250e09289428f33 0x246a0cdc1250335) (w 0x494000491b824a 0x1b6e09286da8003 0x1bba4d2c1251349 0x4943f446ef824a)) (q (w 0x2a4e0928a928fd3 0x17aa54fc125153d 0xd8c2944125824a 0x9a43e545eb83d6) (w 0x2bee2e086fc95f3 0x2bf62eb85f502b5 0x1c0a316c6190c59 0x175c3004aff9462))) (q (q (w 0x193e41c864e9603 0x189631281f30f31 0x177602f85cd0bb9 0x2c0e09d85d70bd9) (w 0x11da572c54f15c9 0x15443914b05887a 0x3432b4b078a9e 0x2c263898011000e)) (q (w 0x2c2e27183770a3d 0x250a586c25b061d 0x2c3e14f82a30502 0x2c4611e85330951) (w 0x13742944b1382aa 0x214e0978852962b 0x17ee2fd8629081d 0x86c10e801f1605))))) (q (q (q (q (w 0x10ec21b861c8c53 0x13e60e584f89607 0xe9a536c20914d9 0x13445374b178812) (w 0x10f439e4a6f89aa 0x29be53786f89633 0x12da58dc0a50f29 0x135426984b9009e)) (q (w 0x187430982d6963b 0x8240aa8238963f 0x2c8e0aa85fc9643 0x5540be4b2581a2) (w 0x2ca62cf823e964f 0x1ff626a84d10ff9 0x2cae06885d114dd 0x12ea596c5550b55))) (q (q (w 0x3445414b2f859a 0x1be41f187129663 0x3441e285d1087a 0x2bce12d8af29667) (w 0x1caa3dec5590f79 0xb345954b358e72 0x2c7658e81629657 0x24843838b2b096d)) (q (w 0x1242595c4d309aa 0x67c59bc493152e 0x12e259cc4d509a2 0xe1428f4b1d963a) (w 0x1c1a59dc7130b8e 0x135458e4b3d85be 0x1be259fc1a509a6 0x44c23f8425108a)))) (q (q (q (w 0xa1c52b82a1086a 0xb3459f85590e0e 0x1cbc2e2872b03d6 0x13441c2851f0b7e) (w 0x6940cf820509a6 0x10d4089810a967f 0x295c02580490542 0x7ac25d8163050e)) (q (w 0x16fc39785c50e56 0x134c26883850a3e 0x42e0d2819f040a 0x1cbc2ac8b330e0d) (w 0x8c0bb4b33859a 0x96c057805b0752 0x33c2218441061e 0x174442683bf0196))) (q (q (w 0x131c1f186f90712 0x2cf4166856b0dc2 0x2cfc59984b9029e 0x16fc395872f0216) (w 0x134c1c2851f0b8a 0x1acc0f584d509a2 0x42e0d2819f040a 0x11ac02580490fc5)) (q (w 0x2a3c2ac829302c6 0x69c26984b70976 0x42c26a831d0632 0x69e0d2819f040a) (w 0xa4e21e80d10fb9 0x42e397810b0e26 0x1c1c2ac82e907f5 0x13540d284d30216))))))))) (q (q (q (q (q (q (q (q (w 0x155458e410b834e 0x69426a84d30216 0x69e0f587f08217 0x1cbc2aa87a50b65) (w 0x134c0f584d7034e 0xa820d3c7130232 0xc6614382e98232 0x210a18ec86d0471)) (q (w 0x42a1fdc0d111c2 0x2b9c395410b8ffa 0x135c14e825f04d2 0x16ca235c1eb09a2) (w 0x9fc143872f0aaa 0x1b223d2c4d309ae 0x1e940d3810b08d6 0x1cbc14387428217))) (q (q (w 0x134c25d41a78aaa 0x2a3c3ef872e88d7 0x1354269846b029e 0x2caa235c10b086a) (w 0x12e225ac46b096a 0xb7c38384b5034e 0x42c21a846b059a 0x2cd2085c4d509a6)) (q (w 0x134426b825f04d2 0x11ae09a87d4834f 0x12d626a84d10926 0xadc1ff80b10755) (w 0x1cac37c84910b32 0x12d412f8269034e 0x69e26a84d109ae 0x8fa25ac99d0e5d)))) (q (q (q (w 0xa1c25a4743877a 0x12d626984d704fe 0x69c3d2c7fd0d91 0xa1c2ab872e834f) (w 0x46439d44b5896a 0xa4c1f087068fc7 0x98413386028ffb 0x154c3f0871290db)) (q (w 0x1f862b385650b8e 0xe14389843d1029 0x1574383851f06c6 0x205626884d30aa6) (w 0xe6c15982e11315 0x171c38982930e0e 0x88c40a85610a9a 0x124c59c87e10062))) (q (q (w 0x1a5c26b81550922 0x42c38e84d509a2 0x6940cf82050d66 0x1a5e20488268063) (w 0x147a018c1a70061 0x1ff401847e18706 0x81426884d31676 0xc60d2819f034e)) (q (w 0x1ff60aa890b0fa5 0xd2416a825b0c2d 0xd400c8211077a 0x1ff40bc823f0b46) (w 0xa1c52b8b270fa6 0x1cac261856b02aa 0x1c4c1c2851f0b8a 0x7ac37084d109a6))))) (q (q (q (q (w 0x1acc0d2819f040a 0x1c9c085871d034e 0x7ac18c40318062 0x16fc28f40318062) (w 0xc6626884d3070a 0x12d60f584b505d1 0x205616980d51141 0x216c08c81b30545)) (q (w 0xa0414288151072 0x12d43838adf05d2 0x1c740f586e1098e 0x5e40be80190216) (w 0x1c7435984c303d6 0x1cbc18c87130216 0x67c0d382050062 0x42c38e8155034a))) (q (q (w 0x1f82085c1a70d66 0x1cbc08587270b76 0x67c0d382050062 0xc626881a509a6) (w 0x42e2b684050b0d 0xc720cfc27f1455 0x55414387fd0e86 0x69e09a821a834b)) (q (w 0x81626a84d10925 0x134426980310a41 0x12d62b585888633 0xc623a1c2870b4d) (w 0x10243e547e18b82 0x1c1c1c483a49143 0x203c37c840907c2 0x1cac2688491056e)))) (q (q (q (w 0x153c2b284d50fc2 0x203e18c85bd0e26 0x134c24882f70a45 0x159401884d509a2) (w 0x242e2e3871291c3 0x23842a98707158a 0xc64407872f0ad6 0xc62407c7e10e56)) (q (w 0x100c44f48e18b76 0x24ac4df87de9317 0x2b140aa87070736 0x90411186b30a9a) (w 0x203c2af855d09ae 0x1f84395856b0632 0x1cbc26981430e3a 0x134426a849111c2))) (q (q (w 0x9a43ea4223840a 0x4d411186c90abb 0x242c3f0872b040a 0x4d411042058632) (w 0xc6621e84748447 0x157e05680a71349 0x532364c6db10b5 0x102453747df805a)) (q (w 0x83c11c47e188f6 0x10fc27985a0901f 0x242e202893091c3 0x1f824cec5d50c8d) (w 0xd8c1bf87130232 0xc426884d30a46 0x1c4c1c286708fc3 0x148a4dfc119022a)))))) (q (q (q (q (q (w 0x2b1601884d109a6 0xec00e832f1235 0x21c044817d01ce 0xfbc21f81f500ba) (w 0xe0c23d84790ce2 0x1b842638ac506c6 0x4642db872f0d66 0x1f8439585c50e26)) (q (w 0x24843d98706803b 0x130c291871d06c6 0x135426884d3003a 0x16dc39786b30062) (w 0x1cac2e287130232 0x7610287270fc2 0x134c00e837f0a49 0x11ea01dc03109a2))) (q (q (w 0x26fc01d871313e6 0x135c00e852506c6 0x1cac01884d109a6 0x2c43d2401d8fc2) (w 0x39c05288790df2 0x324070403b87fe 0x131c4b4891b1072 0x21e21f83ef0dc2)) (q (w 0x154043840714dd 0x10f4383803b00b2 0xe0c23d84790ce2 0x1344269852306c6) (w 0x4642db872f0062 0x148439585c50e26 0x134426987e1003a 0xa0c49a401d8062)))) (q (q (q (w 0xee1ee84b08063 0x11fa02ac0a90b95 0x2261f180878702 0x81642d81531071) (w 0xcbe21280c113a5 0x12c62b683ef0b0d 0x131e06580cf04b5 0x13462b782650b11)) (q (w 0x11fa269c2b70f5d 0xa1c14f44d587c6 0xe401b883c89af 0x944075467181a2) (w 0x56c2fc85f081d7 0xa24141860084a3 0x35400c88388d67 0x1b8656f817902fa))) (q (q (w 0x25d237cc3891099 0x5ac3fc47078816 0x28bc42d4713853a 0x1c9e0ac88148e3b) (w 0xa743fc816b0435 0x46c52a416b8412 0x9fc0a787f88e57 0x15c06780e28e5f)) (q (w 0xe4020817c8f4b 0x20562dc86d68fc3 0x131c12d82d30785 0xae41f7893090f3) (w 0x1efa4bac60f061e 0x13ec25447bf8b8a 0x8fc11e82870a66 0x34443c81550caa))))) (q (q (q (q (w 0x26fe1a488a68cab 0x1f443d684591379 0x47c2e2827b14fa 0xc2c20849bd803a) (w 0x104655483be8617 0xf0a4f9c45b144d 0x1f86263825b0fc2 0x28be202856d0b15)) (q (w 0x258252ac2850ddd 0x11c421d80e1098e 0x5ea537c389074e 0x33c02b83c30082) (w 0x2b1606585ca9553 0x2b9e2cc85690b41 0x273638c85c51399 0x172a2b7c56f0b11))) (q (q (w 0x2cae0658b1d854e 0x1c44337838105fd 0x16c02e84710ffe 0x384166834700a6) (w 0xca406883c301c6 0xea41f982b7054e 0x19be5598389074e 0x25841d2832308f5)) (q (w 0x96c5708aa89667 0x14da2f7c5ef0fc2 0x54c57947e18946 0x2aa614381a5047e) (w 0xf0c1a383ef088e 0x28642f7863d1566 0x19bc05780a901a2 0x168a59ac3890432)))) (q (q (q (w 0x133c2658b39850e 0x66432a8af29677 0x2cd4238896110fe 0x19bc05780a90bde) (w 0xf0c1a38a190432 0x666559838901a2 0x111c32ac30912e9 0xd1c50c8aa892eb)) (q (w 0x1952554c3890786 0xd1c5548447061a 0x17bc31e8ab30786 0x2bc05480d11432) (w 0x19561c482190cde 0x46423d83230571 0x28642f7860f0caa 0x19bc05780a901a2))) (q (q (w 0xe240cc83a50432 0x5ec570817c8333 0x195619485ca8c1f 0x1ffa337c01b0b95) (w 0xf0c07183470036 0x2aa600d80e69433 0xea41d38a6f08e2 0x34450c4a6f8712)) (q (w 0x1ac43528ab307e6 0xe241d383a90652 0x286259ac19915c3 0xea4194873f07e6) (w 0x34459ec389074e 0x12342aa8988967f 0xb4c22086af0d72 0x1a942e587ff0066))))))) (q (q (q (q (q (q (w 0x172e1a382cd0d62 0x2bc45a0c4a5047d 0x18cc22382871687 0x173e1a385cf15e6) (w 0x262414385550d71 0x104357823f091a 0xc242e7803305a6 0xb3439f86a50b96)) (q (w 0x2a405783890786 0x172e0cc80d1166a 0x96c02087c1088d 0x1a9430c830f0c6e) (w 0xfbc1e183470d62 0x10344de86b68c33 0x172c1d283ff0c32 0x2cd405480af0d5a))) (q (q (w 0x6641c480d10e7e 0x1866599830e8b97 0x10dc072803904b6 0x1ac435285cb0232) (w 0xd1c59a80a9015e 0x34439f83890786 0x14bc42641998332 0x132426789aa8b97)) (q (w 0x1b1c5958a188c6f 0x14da4dec2a70f4a 0x19bc26784cd041a 0x2b1250cc0e3167a) (w 0x26f450c82a70f4a 0xca415383f30f4a 0x6641c483a70752 0x54c16b42a79566)))) (q (q (q (w 0x185c14381a5047e 0xe24421834701a2 0x1b1c35d8974834b 0x210c1a381a50c7a) (w 0x2a405886bb0bde 0xa9c0cc8ab30712 0x2bc02d8ad0834b 0x46423d41a5834a)) (q (w 0x25841d28323054f 0x2bc05485ef061e 0xe2435d86c714de 0x66455984370876) (w 0x11c452745ef834a 0x2acc2f780b1074e 0x2b820d2c389034a 0x6640d286a30162))) (q (q (w 0x17be2dc8a128333 0x155428582910ba5 0x1e962df87d08ba7 0x12ea4bac37f05f5) (w 0x98c2b7496d92da 0x17b430682b88adf 0x284e1a48ae6937b 0x27ca496c0171259)) (q (w 0x133429b49f38246 0x99c1104a19899e 0x12345474a4f826e 0x19541d44ac589fa) (w 0x101430e4655874e 0x137424c461d881a 0xc2e183830a95c3 0xfc61f8824f0ae9))))) (q (q (q (q (w 0x94e11c82530a6d 0x1b32595c52f0b0d 0x2352599c6cf1406 0x13743cb825f0446) (w 0x1f9412b879a8447 0x4b40df853b11a6 0x22cc26e8ae10922 0x1e6e2db801d0aee)) (q (w 0x27246ac11f0fa1 0x13f4596409d81a6 0x15542468940966b 0x2d162e286c29283) (w 0x1ffa49ac6b31269 0x2d1e01087ff80ea 0x27225a4c5410921 0x1fd24e4c5550a16))) (q (q (w 0x8457947f581a6 0x2d3627884ba9697 0x13c4299880b0b5d 0x2d3e0aa88a30956) (w 0x1fea0d4c01d0351 0x7443047fb803a 0x1df600e877c90c3 0x235a139c01d04e5)) (q (w 0x7400348d7803a 0x3600e800c800f 0x197a008c01d0021 0x7413c465f803a) (w 0x139600e84e484f3 0x24e24cbc01d132d 0x745524939803a 0x2a2e00e8a8a954b)))) (q (q (q (w 0x2a1a1aac01d06a9 0x745514a87803a 0x254600e89509547 0x214a4afc01d12bd) (w 0x185416b401d803a 0x94e107825285af 0x196230ac8eb0e51 0xa143004853800e)) (q (w 0x6960b481a496a3 0x1c5a9c0110c75 0x2d561ba836b1546 0x2d5e1ba836b11b1) (w 0x1c008800d0ca1 0x2d6e16683c296b3 0x2a9a4eec9dd0d9d 0x2d7e54f8b5d8412))) (q (q (w 0x445b0c00d10a5 0x504270849296c7 0x504270849896cb 0x1c008862e96cf) (w 0x29413d8a0e96d3 0x2dae4ca88d6941f 0x9cc4fec29113f9 0x2dbe14881a896db)) (q (w 0x1514109879d0b65 0x2d7e1c48b5e8f3b 0x1b6c07286711071 0x3544864b718152) (w 0xa143fa82a11072 0x2dd64f3860096e7 0xc8c2398b711605 0x2dd64788b7496e3)))))) (q (q (q (q (q (w 0xe9401088fb16e1 0x23ee3b282a70712 0x16325b8cb7316e9 0xa5c3ac4b7384d2) (w 0xe9419586f90b1a 0x14bc10d4b758712 0x2de603a8ad696ef 0x19c449f8a5515e5)) (q (w 0xe241e18aed11e2 0x394338866e927f 0xd1c4214a5581a2 0x128c301812696f7) (w 0x1fd456f8537050a 0x189c5b840998132 0x3442238b750c6a 0xe9418483070042))) (q (q (w 0xe245bd46358712 0x1043778af296e3 0x24fc0728297047e 0x2bb406883c30132) (w 0x2dc456b83f5145e 0xe94010807511f6 0x18d447887650712 0x2663b2807511f6)) (q (w 0x19d45aa806905fd 0x2de41f68a55022a 0x1c5c1d282b700ea 0xb343b280a911f6) (w 0x69435b8843068e 0x173a31ac3890132 0x1254246872105a6 0x34431a8309028a)))) (q (q (q (w 0x26435b80a91086 0x1d941d282b70042 0x1d447d81a50712 0x1c0068b528c6b) (w 0x18a40d6829c8ddf 0x99c30046298436 0x2c4366493f84c2 0x18d41d3809914ab)) (q (w 0x2c436140998712 0x2d4e5bb858a8c6b 0x28da4dec9bd0275 0xe9c052814504f6) (w 0x2641c483a5056e 0x4b411841998332 0xa442d74a378262 0x10ac2dc8a1c96ab))) (q (q (w 0xe9c4ee88fb0c6a 0x26604c83890332 0x246a0ccc5490979 0x23ee05780e50ce2) (w 0x10241f7807501a2 0x26421d840708e2 0x287603a8a6e93bb 0x1dee2db8b6d0ef5)) (q (w 0x2b5a4eec9dd1439 0x10341f7807516e2 0x47c3d24a1d8132 0x287438b83ff086a) (w 0x16dc3d14a1d8132 0x28742bb809907fe 0x51451947a393ba 0x10242068ad693bb))))) (q (q (q (q (w 0x21141a3809907de 0x101c47d8a6e943b 0xd1c06883ef08e2 0x47c36148fb908a) (w 0x26435d8a1d11f6 0x287447d86c30f4a 0x1aec04c83ff086a 0x1b6450e47a38f46)) (q (w 0x6a23d2c0990812 0x634537c1fb03fe 0x1fd4075809c96db 0x87c1d480231072) (w 0xe245ae820916be 0x2c0c4b0809d8bce 0xfbc21d840700ea 0x6a2075c7a30132))) (q (q (w 0x41c080806f01de 0x2a7c1d445e78ff6 0x2b5c22383290c7a 0x2743154ad787de) (w 0xfbc56b830b0c62 0x1d404ec38916ba 0x1e8c04c87a501d6 0xc2e2f4813a81d7)) (q (w 0x274315c0751439 0x1d4075846d0132 0xca41d4409d8f46 0x2c44e686ce81d7) (w 0x1bb404c88fb167e 0x2acc04e862b0e6a 0x2a4439782ac8133 0x18ae22d88d4813b)))) (q (q (q (w 0xc3a318c00d16d1 0x236c19284c70682 0x10f406d80af08f2 0x44c3a9472f8552) (w 0x1e9603a8b3e8f47 0x148246ac57b0351 0x17dc49e476f8ede 0x12940e8804102b6)) (q (w 0xe241e18af1047e 0x56c16b85f48bef 0xc741a484a503a2 0xfc0d282870b4e) (w 0x26439f8389077e 0x2a4057825a85af 0x110c0d285f684b7 0xb5c0688099050e))) (q (q (w 0x17141b884828133 0x8740d9813a85af 0x17de59d80988beb 0x10d439686950ef5) (w 0x1d523bdc76507fe 0x6c2e74755814a 0x1d541d480e30ce2 0x16242c3825f0812)) (q (w 0x34436f830d0992 0x69435886c7108a 0x133c29b8211040e 0xc3604c84cd0712) (w 0x1ca43bd80a51471 0x14dc10385f7061a 0x5142668389099e 0x2640d286b10d8e)))))))) (q (q (q (q (q (q (q (w 0xe244fc41a59566 0x69404c84cd099e 0x1cfc39783be8133 0x102458241a58712) (w 0x133e0d58798861b 0x12e229bc14110d5 0x106432d45f78a02 0x6a441086ea8dbf)) (q (w 0x1cbe1a384468dd7 0x1f442bc845912b1 0x1cc413d87bf0b8a 0x116416b4755823e) (w 0x1dee230865a85af 0x6a23dfc4eb0351 0x9cc54488b910d6 0x1f460c7819303b2))) (q (q (w 0x23ee2d184f10971 0x1ee60a287b90fa1 0x1ede2a785b50f6d 0x4ae0c882f50255) (w 0x8d4109813f0351 0x233a0c8c861045e 0x2dc34147d18b86 0x10a400846838cae)) (q (w 0x10ac3aa49598832 0x273608a87528eab 0x63408381f90055 0x1b9c49d811f02ba) (w 0x21ac24a81a9058a 0x8cc2a48213042a 0x5a4052827b0856 0x16ca015c1450d36)))) (q (q (q (w 0x16f42b0486b8a1a 0x2974367493b8a9e 0x28e62158a68943b 0x259446b4a898b86) (w 0x1b7e21486de92cb 0x2b5e28281fb1159 0x2da626f82bd0931 0x2dc622684570cb5)) (q (w 0x2d823bdc4690ef5 0x17da5b0c41912b2 0x1dba5bac1a9003a 0x9d43fd8a6f0a0a) (w 0x2d8a3b7c5830cfe 0x22c25bcc417084e 0x215c4d548b1856e 0xefa5bdc26910af))) (q (q (w 0x12625bec301059a 0x1b4a5bfc147058a 0x9a43324b818046 0x2e160a7823c9707) (w 0x2e1e20684050f31 0x11d24cec99d09b5 0x13644d544118822 0x2e2e1bb85289713)) (q (w 0xbfa4f4c3e913d1 0x1d4a5c6c053059a 0x1d245368b8f852e 0x21cc38b4b918162) (w 0xb4c1678b0c9727 0x2e560ac8b00961b 0x24a5a6c2cd1699 0x99c09d4b9780fa))))) (q (q (q (q (w 0x19ba09dc21d043e 0x1b9407380cf0196 0x4641d483a70652 0x2c025ccc3890162) (w 0x2d425cdc281050a 0x29bc0824b518502 0x2a0213ac2750ff6 0x137413a895b14de)) (q (w 0x1f8e5cc87e284eb 0x10d450489cd0ce5 0x1c542158715023e 0x28ca4e6cab30162) (w 0x28e2504c135056e 0x134c24a4a3987d2 0x21542cb81350a82 0x2c4215874904be))) (q (q (w 0x29b2269c8730e32 0x10d42d68a8184fe 0x2e662bb854f0e7e 0x2aba420c1171081) (w 0x3445cc4aaf822e 0x2e7621e81a49733 0x12ea5cfc155047d 0x1a44bb4ba189fe)) (q (w 0x2e8e06a83c092ef 0x2e96162814b0929 0x185a5d3c04b0979 0xe241d38411153e) (w 0x4b40998a668823 0x2a7e28584b88c2f 0x28ca5a5c3491695 0x176a5d4c2c5028e)))) (q (q (q (w 0x1e5c45983ff0a82 0xb6c25d45db89ba 0x196c1b788f49757 0x41c07880ed00e2) (w 0x13a43c541078202 0x2c561bf8b14975b 0x83603a820d0ca9 0x19563d78a090f29)) (q (w 0x2a7a504c2db1741 0x2a7e2aa81a9003a 0x23623fbc2bd0fed 0x6a25d0c4fd09fe) (w 0x7f44484baf851e 0x282e27f8a0a9123 0x158a5d8c1d90a41 0xdb45b145638486))) (q (q (w 0x2ed6283851e9767 0x14a25d8c1e51761 0x124c17b8bb78372 0x2a6c4594bb9966e) (w 0x170426e85390a76 0x2ee65dc84909537 0x15dc3c589950ff5 0x2a6c2b14bbb89ba)) (q (w 0x2edc24945638b82 0x107c2a08957166e 0x2a6e26e859b0b2a 0x2ede59b81b90925) (w 0x107c4ab8bb50cb5 0x2cdc2a08a1b0866 0x137454d827d0ff6 0x166213ec5630d36)))))) (q (q (q (q (q (w 0x2d3254dc579083e 0x21cc38a4b4d829e 0x158c365827d0b8a 0x158e1478b6e84fb) (w 0x39a5b7c36508f1 0x2efe02e8bbd822a 0x1efa5e0c5d7127d 0x13a453f47bf8af6)) (q (w 0x2f0e09b821a94ff 0x2c825e2c4610c61 0x9fc44e4bc7850e 0x15e02b80e49793) (w 0x2de424088a50eb5 0x174c3fd4bcb9362 0x1efc2cd4bcd8b2e 0x166a3dfc7fb0b2e))) (q (q (w 0x13be3fd81a909de 0x1efa5e7c1bf092d 0x1c419e4bd18856 0x13a415e843306f2) (w 0x1c542dc89cc97a7 0x2bbe1ee8aee939b 0xfc256dc45d15b5 0x171c4f443f18b0a)) (q (w 0x27a62e28b148b0b 0x9e2155c2ab0d79 0x130c593427988ce 0x25ee2ac897a8d7b) (w 0x19ba579c2a915e5 0x2184375466f8552 0x64651b81908dd7 0x2c7a51bc5bf15ad)))) (q (q (q (w 0x14fc3ce4ad78552 0x2c361548b0c8f3b 0x2b3a58ac5b71775 0x16dc3b74acf82ae) (w 0x41e08e81068edf 0x2b72179c91d05e5 0xaa42e74add8556 0x2c7e13d879e8b9f)) (q (w 0x206a337c0390cdd 0x4c43ce4b278482 0x1dbe13d876e8f3b 0x2a925ddc55113b1) (w 0x121a36bc6d71392 0x10ac53e8b570f46 0x2f563f587189393 0x2f542e183e91391))) (q (q (w 0x15dc4c887649393 0x1d9613e89c90b6a 0x22ca4c8c28f09c9 0x257a4e4c4dd14d6) (w 0x272c2bc895f857a 0x13744e48a0b139e 0x12342a885c113b2 0x147c0ef81a897af)) (q (w 0x2e7c3874bd98a52 0x2e7e0688aab050e 0x2e7c523c5c3148d 0x2ad45ec4b9f97ae) (w 0x1d9255ac54106da 0x28e25cfc27d173e 0x1cfc35684350b86 0x1d945cf80d11556))))) (q (q (q (q (w 0x134e26986ce8ecb 0x16d436788730e31 0x1b0c5cc87189473 0x134a51cca390fd6) (w 0x28e651c85c314ba 0x2e661b685070a4d 0x170c1f487a31795 0x3445558a630d86)) (q (w 0x1f445ea47a39472 0x1d943d187b70482 0x28e616e82fe8f6f 0x1ee403180670d05) (w 0x34455582410fa2 0x1a0e3b287a30f6e 0x1f8a09dc5e90275 0x1d9634187150d06))) (q (q (w 0x27343418a630e65 0x1a0c365876508da 0x1e8e2a085988ecb 0xffc15b8b490b31) (w 0x1d942c187548f6f 0x1ccc0688aab0e2a 0x264415647558d06 0x1ee62db85770ba6)) (q (w 0x1d543f585ef0e29 0x87a2f7c6830eca 0x115c4d746838272 0x1d9656388d88eab) (w 0x2ad23e8c5070351 0x1f8e45984dd12b6 0x9ec4b88a7d0eca 0x1f8c58447658b82)))) (q (q (q (w 0x1d9413d897114fa 0x2b1c35047658b82 0x224a3b2c7650d1e 0x1d9413e47e39052) (w 0x17408a80e48ecb 0x1c940d285ee8fd7 0x1d9438a8733087a 0x39402982fe834b)) (q (w 0x25c61918b1c8ecb 0x6960d2868704f9 0x1a6c375877b16a9 0x11a4148886a9323) (w 0x120e08f848290d7 0x273613e8a470349 0x2f4c08381dd0cb5 0x2a8c06887eb0ce6))) (q (q (w 0x3b407786e70352 0x1a6c08f810101e2 0x5240a5827b0856 0x17bc052827b1202) (w 0x9f44e681a50d6a 0x8fc0208af281df 0xe2405780d11086 0xe0c4bb41018fea)) (q (w 0x6962e08a50820f 0x2b1c269854f1629 0x7762f780b10cfe 0x7742da8b9d0d9d) (w 0x18d42f780b10d8e 0x47c5e541dd8bde 0x170c2f780b107d2 0x4442941dd83ba))))))) (q (q (q (q (q (q (w 0x17ba13ec44d0cbe 0x3bc0ee8241141e 0x17bc05886ca83bb 0x1a1c39944d383ba) (w 0x134c0ee8715158e 0x197e57e88048c6b 0x3bc269802b0c69 0xe9a015c1dd0bde)) (q (w 0x3be1c487af0f6e 0x77635684c30e1d 0x134e35c84c30e45 0x17be015855b048d) (w 0x1044203840115ad 0x10461c483c1007e 0x1fb418e8b4d0b4d 0x2a6c46c4635887a))) (q (q (w 0x2cdc0df8a0b0fee 0x1ede26e89cb091a 0x1fb4573834905e5 0x16642b48389087a) (w 0x282c3fb8b0885e7 0x282c46c4853891a 0x3ba480c5390af2 0x169c2b4880d1696)) (q (w 0xa1c3c780d304f6 0xf043f6803f09ba 0x1d0a069c389087a 0x28d2069c0d3093a) (w 0xa1c31a497786d6 0x2edc34287b68c6b 0x1edc2db848d09ba 0x6fc29c880c8d0b)))) (q (q (q (w 0x272c1c48b370d0a 0x13742468491056e 0x286c29c85f68d0b 0xe9413983ff1762) (w 0x123424882b70bb6 0x1fdc48047b789ba 0x1edc2db827b101a 0x123424882b70d0a)) (q (w 0x1ede26e86170712 0x11d404b803f12e1 0x1e6c21a83c1077e 0xe9c1d28021056e) (w 0x7742698a0307fe 0xac04c83890f6e 0x14e42bc885288eb 0x6ac0df880d05e6))) (q (q (w 0xe941ff89cb0936 0x13742468491056e 0x284a0dfc4750712 0xf0401f8ad704f6) (w 0x1fb41c58407123a 0xe941ff849b087a 0x1e4c42942f38712 0x17bc179827b1536)) (q (w 0x124415b87af014a 0x12340df8b3708ea 0x104436241bf89ba 0xaa404c8349093a) (w 0x10f448e87ed0e86 0x11d404c81bf03ba 0x2032179c02b0712 0xbca1c5c2b704f6))))) (q (q (q (q (w 0x10f43f682a901a6 0xe2423a81bf03ba 0x18c2069c02b0132 0x109c2818b590986) (w 0xdfc501851f082e 0x6fe2e284dd09a6 0x147c4da84171741 0xaf41bf86871202)) (q (w 0x6fc24686850922 0x171426e802b0132 0x2a644e5402b81a6 0x96408641bf891a) (w 0x6a41ae827f0226 0x143c1af829d0546 0x147c0f581bb03be 0x185c0df837f13d2))) (q (q (w 0x97c2ce85c509ba 0xdfc4fd89e8837f 0xac2ed81bf04e6 0xe2426e80d30b8a) (w 0x110c080402b8c2e 0x34e55980d1167a 0x4065378353153d 0x28441478a8f08c2)) (q (w 0x15dc2db82ad09fa 0x96631a86c2837f 0x86c09383f113f1 0x1ebc1048b5f074a) (w 0x49e24d83890dda 0x25445ae81c50cbd 0x2ac05983a507fe 0xe2409387af00ea)))) (q (q (q (w 0x4d429b849b02d2 0x137424882b71396 0xac2468617037e 0x49c12c86ce824f) (w 0x123430b8389037e 0x10ac54541278056 0x49c2e2861709ba 0x2d7c4b041278056)) (q (w 0x280c39687230e6e 0xe243d783a507fe 0x2f020dfc075024e 0x268c10d80ab0166) (w 0x1c8c104879516ba 0x71603a83890e5a 0x1e2c12cc25f0fa9 0x2b8409a81c50b6e))) (q (q (w 0x49c26e81bf056e 0x69e0d38a66837f 0x97c0d3853b1629 0x16dc3c581a78412) (w 0x185c26e81bf0e32 0x16dc3b7878a837f 0xac26e81bf0d9e 0x88409a8ae0837f)) (q (w 0x3bc1d4825f056e 0x2bf2077c4dd0712 0x20142d3849f03a2 0x1fb43ee803f050e) (w 0x5a404c8389087a 0x18a20e2c0750056 0x8245ae81571782 0x1c3c3888287100a)))))) (q (q (q (q (q (w 0x3bc05580b3038a 0xac0b4838900ea 0x1fb2055c1bf024e 0x10f4143831d093e) (w 0x6fc05586c50d86 0x2ae09380990712 0x185c4f481fb17a1 0x2ae01580ab0b8a)) (q (w 0x3be21d867115e5 0x39423d803912e1 0x2a408c80d11086 0xe241d383a50042) (w 0x2b842a0838a8043 0xac1c4814514ce 0x13f445e402b8156 0x2ae09781330d42))) (q (q (w 0x3400880070569 0x4be0588654824f 0x2a520dfc6b3053d 0xcd43ad41c58b86) (w 0x108c08984870902 0x15dc2da8bcc8553 0x170426e8bb885e7 0x1e9a19ac48d034a)) (q (w 0x149a1afc0b9072e 0x7b44a2438b8706 0x22608f808887e3 0x104620b84271509) (w 0x6a223ac1351461 0x15440e245db83b6 0x18a60a3883e8bdf 0x15542dc845b0dad)))) (q (q (q (w 0x7bc17446358aee 0x82e105821c8cab 0x2bc42788b2f07f5 0x197e068882901a2) (w 0x1b0c342c42b0c69 0x1b5e33f80d113ee 0x63a39bc2870cbd 0x8f4568814f00a6)) (q (w 0x3441048795026a 0x1d0c36b86ce8e87 0x1d0e2ad82450e6e 0x17e23adc39115f9) (w 0x2bf42f883911432 0x19c40d9824b02b6 0x2b4433281cd0032 0x8243ca8a6d047a))) (q (q (w 0x1e122f8c0d100ea 0x1dbe4188a83169a 0x17c23c5c0b90cb1 0x344104879502da) (w 0xe0451087dc82db 0x1b0c21586cf07c6 0x38408989f70dae 0x198c01586bf01a2)) (q (w 0x2b440b686a300ba 0x1d6a0b6c49b0e86 0x1d7454183c1051a 0x1cca36bc0d100ea) (w 0x1bfa3a1c69b0c6a 0x1d0c2f786890c6a 0xbca2f7c02b0856 0x1bcc34787190862))))) (q (q (q (q (w 0xac06889f70e2a 0x8840d682a285e7 0x17bc179463584ce 0x1dba179c16d14c6) (w 0x1b0a2f7c43d01a2 0x1afc2a881c513ee 0x5b406882f30d96 0x99c332416d8056)) (q (w 0xbce0348b96838b 0x8f43a1c0410789 0x15a447d475b81aa 0x274a3b7c5390a82) (w 0x4415747a78846 0xb2c163831f001a 0x1f7605289d28f6f 0x1b0a02bc0cf00ad))) (q (q (w 0x1afc05285ef0f4e 0x1fb60b68a630056 0x1b5a092c1370249 0x1b5e0688a830e86) (w 0x49603a82090249 0x7a2079c0f30021 0x142c03d86ad03f2 0x19ac10d85e7024a)) (q (w 0x1c440898115052e 0xa14140827f0d1e 0x34411e814f14da 0x24fc58741258412) (w 0x39433885d715fa 0x29b411e8285024a 0x1d43d387110e32 0x2b424d80d10412)))) (q (q (q (w 0x2943f68431014e 0x1a14379412582da 0xac09286890dfe 0x10d43ae41258fda) (w 0x7e61568a1104fe 0x3be1e080ef0785 0x39407783871481 0x73457e450b8232)) (q (w 0x294068850a8d0b 0x49424d80a7015a 0x464072412582da 0x15dc2db81f882db) (w 0x1fb401581250dfe 0x7e62348ae4824b 0x2d8a285caf70921 0xf02216c41b085a))) (q (q (w 0xe4456a4743871e 0x179e08e85e68f4f 0x1fb614681510ff1 0x32046c0770119) (w 0x2392198c33106ae 0x180c49e40d581aa 0x20361ca83b086af 0x10c4501441b8836)) (q (w 0x22f6068884090a7 0x88a0fcc50303f1 0xeda111c3b7014a 0x28421dbc4970fbe) (w 0x11a44fe4497889a 0x29bc08281a88fbf 0x13742a0857b0a6e 0x14de0aa8848820b)))))))))) (q (q (q (q (q (w 0x1e5c54e854114d5 0xd4626e8a1b06a2 0xd82472c31f0565 0x1f7c5d748fb8102) (w 0xb0411147df945a 0x1b3a111ca1b0a86 0x1492480ca0314f6 0x46415181eb0e9e)) (q (w 0x15a426e85a109e2 0x10f43cb825f1436 0x1d3e21882231202 0x1b0a480c1fd0351) (w 0x10c43a7822310ce 0x1d3e592870e8447 0x47403688bf0c5d 0x104e316841280db))) (q (q (w 0x1cb2316c05b10e1 0xdbc31848bf923a 0xef43b2436f86f2 0xd0441643bd859a) (w 0x11e401585830826 0xf1e45f83c7064a 0xbfc57b805311fd 0xefc16682c10922)) (q (w 0x16dc26e83c7071e 0x11e41b1847707fe 0x2cca111c46d0446 0x294060825f0442) (w 0x4d42a08af70e72 0x10c41608ae10922 0x88c21e858309ba 0x89450242238232)))) (q (q (q (w 0x17ac15142258a9a 0x104e16082fe878f 0xf1c23d45eb80d2 0x280c45983ff04be) (w 0xf1e2db857709ba 0x1d96541849f0789 0x166245fc0070565 0x23fe2a08af712ba)) (q (w 0x1f5a49ec1350862 0x23fa49fc12d0266 0x13d42d1495d826a 0x24f424849718512) (w 0x1b0c26e82c115c2 0xb04285493d8446 0x24f421880c109ba 0xede5e783b68a17))) (q (q (w 0xedc3db811f05ad 0x1a7c2a085430af2 0x142c21184dd13fe 0xede28585c510ce) (w 0x21a2285c4f1033d 0x2d0c1fd4867872a 0x1a434c0d1050e 0x21a49ec36d06ee)) (q (w 0x2ae444040878246 0x29b45c78664936b 0x21a45018718939b 0xf124fcc2230862) (w 0x3441fd88470b3e 0x108c3ee89cc908f 0x16e415447dd93f2 0x2940a287530d9e))))) (q (q (q (q (w 0x108c1f189d3136a 0xedc3ee886913f2 0xacc3fb800c8553 0x1ea41af841b0a8e) (w 0xf8c160888112ee 0x1c3c2118693023e 0x632111c2a90446 0x6a445a875103be)) (q (w 0x85410982af003a 0x304502401d8a7e 0x1234160877e83bf 0x175430242238446) (w 0xa1c35c41f783ee 0x114c1ee83ca8553 0x106e12f88e8876f 0x2b2a302c11b1115))) (q (q (w 0x232a3a8c4cd0996 0x1f0c1d347dd89fe 0x8160a882048f87 0x136a434c5c70e2d) (w 0x1b6c11e48e98656 0x29c056820512ef 0x13c0b149b58412 0x29a24e6c4b9096e)) (q (w 0xac36049f9882e 0xb641e549fb8d7e 0x26ba507c45107ba 0x25d24d7c3dd08a2) (w 0x4400382af1272 0x2a12509c3dd001a 0xf2a50cc9490056 0x112c4fc4a218a8e)))) (q (q (q (w 0xede2ab83b693f3 0x212e4d7884b0b61 0x2a3a433c41d10cd 0x382172c50905ca) (w 0x21224d7c0e5002e 0xc3a424c15905a6 0x180c3ae843b0e0e 0xa84135826303de)) (q (w 0x216a51ac9e5053e 0xef2520c9e711e2 0x114c40a4a478582 0x154446548158aae) (w 0x2b1402789409197 0x156416d87dc809f 0x29a61368bc28fbb 0x5e2137c26f079d))) (q (q (w 0x6c1554a6b8366 0x39c1d583a7006a 0x3043c34a7b81c2 0x29f648682a08f0f) (w 0x39410780371601 0x29f411d823f135e 0x152c1e54a8b915e 0x454445453f8a7e)) (q (w 0x14bc5c484989117 0x9a4110821d026a 0xac11186f29533 0x118c22e8b62953f) (w 0x156b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25389877416323669033009156),(3,119860593524869),(6,119860593524871),(8,119860593524883),(9,657604719426961424),(14,38386042690662957084099721668462919812),(16,53332488675413),(21,16979255381),(23,990910679573217413),(24,8523726907),(29,1013430876867526816),(35,999917878961578119),(38,9076798002144061571207),(39,17114652807),(42,25692477882694733395968004),(43,47831507533831),(54,7674638260566366494760),(58,67),(67,1013431976714764433),(68,1013431976714739857),(70,7674566190327542120583),(71,7674638250120938897544),(76,6980034645),(78,1148557008704159797),(80,14430150863),(81,14429888659),(85,15503483006),(105,38387305941923099174256702),(106,47832111587335),(117,418881500093194260),(119,252569087675446006927650267140),(121,9224371956932157210771),(124,8302034753247350726816),(125,118211795656837),(128,42540468468895521613713903614246068386),(130,9445872514447617368226),(131,96218610139281),(133,68726725238869),(146,1139537711398051893),(147,124809201172684),(148,1121518367436087446),(149,9076838535088383058089),(151,126999432175669),(157,14314912119469337903108),(158,1747425245675167748),(161,1121527164602957921),(166,810742502202318980),(173,10847144907794660253702),(177,95668787273862),(178,126455112851590),(179,126455515504774),(181,34088887427113),(182,6509740040),(192,12818104342),(200,828761848916811924),(204,1108012515215171750),(205,37480611392548597437677612),(207,1153061708313141311),(210,139104932913368),(211,1148557005885292597),(212,102266259734690),(222,140753461969069),(223,14905541226988136923168),(226,3557138452),(231,3355828239),(233,118761551667348),(238,8486511172590022500448),(239,120960574963893),(251,32038674262801896899411984),(252,140204713124047),(258,262463237744544753136515039236),(261,32989308690452),(262,25692699171557777468342276),(273,16980287575),(274,619044376919515667490628083877),(296,262474118076930293647676858374),(297,53881573171238),(300,12684009508),(301,1842018981268070406),(311,609131789255712075314554159166),(313,1139514621721690274),(314,1153060606720680098),(316,1148557007630278818),(318,77077323039681759478710324),(329,8523620439),(338,80273342496835),(339,6510313552),(340,139649251532840),(341,32039670540121858879045636),(342,140204712976574),(343,887298196832829572),(344,896305396087570564),(345,950348591616016516),(346,124804368744580),(348,178125984538628),(362,1468220762757849094),(363,1139534415548506272),(370,1148544913740849359),(372,6510067760),(373,1035945575865442438),(377,7674777876554405118097),(389,1747420847360221188),(390,4686035998007800537120),(391,15053020595190753755202),(392,923326993851793540),(394,932334193106534532),(396,572010485164728400),(397,986377388634980484),(398,69825297104934),(399,119860593524899),(402,53332622811168),(407,15101239477),(408,1076480171736342663),(410,1139547610426015912),(413,1148544913472413864),(421,38387453479846891496267846),(423,968383332164452484),(424,1153060609539670184),(425,9445804942310728138925),(426,136904701567144),(427,33551602663459632861003820),(431,139102718173331),(439,981899629007347752),(453,140753461706897),(475,1148541614467727558),(478,7674728292422779461664),(483,140204711878688),(484,9187586565073077551230),(486,999917878962077846),(489,140202229817479),(504,69822142816288),(505,52232909922324),(509,5839044670),(510,9224385468831423414426),(520,9335065932723455115348),(521,117111948624008),(525,16912982123),(534,9335047913926496256052),(548,15053110669932885622862),(565,11073454133),(570,15503892517),(577,1153045214564942032),(581,14765711573),(587,9445881521098727366875),(595,3837386691975785865248),(599,140754602811568),(600,68726725271643),(601,140204444541112),(602,69827377856572),(605,130857387475110),(607,17114800312),(611,1842020080779714564),(615,428359293447726618612752400430),(616,68726724976693),(617,9371981909726180876393),(618,8302034753247149424800),(619,8523317280),(621,200118431744044),(626,77380587633839737786450082),(630,46732801359908),(631,77380587498742194661343394),(636,1648378493358686257),(637,1648386740299874350),(645,1153061707439792191),(647,1144045712428351662),(667,56630687875113),(671,999917878962077875),(686,8389042212),(687,2150190453584585937947240675246101),(689,140200551743650),(695,8389492795),(696,69825498669118),(698,15053110685878018850874),(706,136904298971296),(722,572024229395554366),(727,1153061708313116862),(728,123709488226454),(741,562996688169050163),(742,1751936540138848260),(743,237713202851742561160629633028),(744,47834460635158),(745,1153061709319823535),(746,1751958533056086060),(747,1823994134176776196),(748,1017903684128817244),(749,860289795288826018),(750,19948751844240868136501252),(751,3350793),(752,468430992672604201),(753,3350805),(755,9335043388883439091857),(757,959381083128144017),(759,127002116628567),(760,459414994304696340),(761,3252519),(762,88253540411941717050294276),(763,1108012517094187174),(764,1769972931565568044),(765,262472305979671137239970709570),(766,3557081110),(767,14499618272979467206722),(768,1819512527466643500),(769,1842030525603495980),(770,53330340814865),(771,1117015317564457080),(772,80273342496875),(774,3318085),(775,88255421988844984502124548),(777,3252551),(778,16912310364),(779,2072739),(780,8275485590897981956027835883208736),(781,14942340130748496445506),(782,119688268305299409180672066),(783,3252585),(784,3318097),(785,3318109),(786,2150158271677774314969489413120046),(787,3318111),(788,124259109511301),(789,140754602959068),(790,29139809861637),(791,756685010740740136),(792,981897982156013608),(794,29140078297108),(795,8389484597),(796,954843394345042004),(797,1134987379439861884),(799,1143994578694602878),(801,963850593599782998),(804,2990417),(807,1652857348336697348),(808,1035908187637710950),(810,53330475081745),(811,1008886589873487968),(812,810728206269186100),(813,1117012568181407864),(814,140753462108365),(815,127002116546622),(818,4026966036),(823,342312608973602825),(824,5838544903),(828,81917173448740),(830,1148554809681100897),(832,15101255815),(833,238718270792957957),(834,252559717614711136174987067396),(835,17114833077),(837,4161085457),(840,140204444541154),(843,68725986992181),(844,1148555359436914878),(847,139104999973084),(851,12683968544),(857,1819524075560099884),(862,544992182982221832),(868,32038969451239472898433028),(873,382843355748802580),(874,68725181653069),(875,4685932413567103205380),(877,218257487486980),(878,495453140528414761),(879,1117016417478754424),(880,982955826473932651420346269719),(881,7822234720708013883476),(883,1116972980930379896),(885,1148517422460141730),(887,1135026966690889852),(892,563017029469773901),(899,563003284902903825),(905,279256165802909733),(910,32038674249289998237212676),(915,57181517570055),(917,53330475032593),(919,12913288357932669026375),(923,15503188055),(924,1139548160517644476),(925,46732801212438),(926,69827377741886),(927,51682885672982),(928,563009333223923780),(929,51683154124822),(930,16980336855),(931,46733271146546),(932,5704745013),(933,9408812373322977894598),(934,468430990793293846),(935,8486511133005321773097),(936,544994385696464934),(937,5838733332),(938,9445881507353825239200),(939,1153061708313116883),(940,8254898198),(941,51682885386247),(942,6308945982),(943,11207614486),(944,4161183766),(945,71334740735372763992096820),(946,472934592031678486),(947,9408839395470833500310),(948,140204444410069),(949,972894631594459269),(950,972894631594729605),(951,1130530511204114494),(952,130306355986516),(953,1121531561642467497),(954,1108005919353659542),(955,977380083239649332),(956,12950091770787864870978),(957,1148554259388268664),(958,9445881510652762488994),(959,16980394180),(960,1108012517094514854),(961,127008023158934),(962,572017632124526614),(963,1013430876867567797),(964,139102651064525),(965,7859123705255805616180),(966,122060287959175),(967,8523825246),(968,1148557008301686972),(969,1112492474403037332),(970,3557064724),(971,140754468700348),(972,262470492037476332793191841836),(973,140204712902852),(974,9408839381174900383916),(975,103366442524819),(976,959370087072440467),(977,1139540463332327612),(978,58279955439636),(979,6308945939),(980,120960776315013),(981,16711950551),(982,140754468577468),(983,47834460618772),(984,1108004270019068039),(985,572010484829126688),(986,8117526762519073726612),(987,119861063303365),(988,1148557008704020642),(989,139104194666704),(990,1071983720075550886),(991,1153060607593136290),(992,8523137046),(993,414377898989232148),(994,118761551708308),(995,15167946861),(996,7969876198701979140116),(997,69827377725500),(998,15168315597),(999,130855844028592),(1000,1076474122878681250),(1001,8523235366),(1002,4026966052),(1003,15168348324),(1004,9076816018191502762162),(1005,274854729019115366590001463342),(1006,15503909071),(1007,1153061706232332450),(1008,4501469469831491633191),(1009,1121523314096324630),(1010,9445881522749001547998),(1011,34088216174613),(1012,2150190453584290749503065928286212),(1013,2751643665),(1014,69822545518633),(1015,8338811095571346759765),(1016,8523218976),(1017,1126021967399051474),(1018,5838979091),(1019,16980394189),(1020,4161183782),(1021,139100905914530),(1022,572014334193483817),(1023,3911115110478942609412),(1024,118761148940424),(1025,69827377856604),(1026,8523259942),(1027,90713266470932),(1028,9445881521099734106327),(1029,12818202662),(1030,990912329042010308),(1031,4161232934),(1032,6510329948),(1033,68725987065941),(1034,1148557008301646014),(1035,46734814650404),(1036,9076816018191838306482),(1037,16711950520),(1038,6510067772),(1039,68725986803765),(1040,1148555905367113890),(1041,68723637919776),(1042,140754200477909),(1043,68725651447861),(1044,11207688214),(1045,11207893054),(1046,6308945990),(1047,1017921276314861628),(1048,69825498636358),(1049,130300517498972),(1050,563017579896676372),(1051,8389304373),(1052,1787965337157812228),(1053,8338491338346522386452),(1054,47833453740054),(1055,124259109470341),(1056,53329065590801),(1057,5839142982),(1058,5839167558),(1059,572014334193623110),(1060,6912925703),(1061,1153045214095073300),(1062,563017029335531597),(1063,32947139699609123953328172),(1064,81919790981188),(1065,17114833109),(1066,5704687652),(1067,563009331076177940),(1068,6641584539998488272936),(1069,1783483730447679532),(1070,495453140528119846),(1071,9408965512754617892927),(1072,103915996954786),(1073,563000536661000252),(1074,141303955308668),(1075,17114554581),(1076,1157563659410440288),(1077,1148555360443424943),(1078,1842030525804879918),(1079,13355376725),(1080,29139205685253),(1081,53332153114677),(1082,122602056810528),(1083,563003286044188704),(1084,123616465476733269268643844),(1085,9408965512754617868478),(1086,1148553160883396798),(1087,2751725575),(1088,123709823819986),(1089,9371909852130196578344),(1090,1148553160883421371),(1091,1139547610896007344),(1092,311992929939422362203222278210),(1093,4026867729),(1094,563003285440167968),(1095,101167217918085),(1096,936844940499099784),(1097,136904701427878),(1098,9445746397715198877729),(1099,140754200477921),(1100,631419243840446821342454792354),(1101,9076811514592278274246),(1102,9445881521099733999806),(1103,314470321470415540720478142508),(1104,572025878663045180),(1105,495453140528185385),(1106,9445872500154570481824),(1107,69827377872990),(1108,136904701575352),(1109,1108012517093335079),(1110,140753462108336),(1111,507923),(1112,108311895253074),(1113,140754468946108),(1114,1108012517093875847),(1115,9445881518900173889726),(1116,1022420481855627428),(1117,1022418282630906004),(1118,53332152754193),(1119,65894242622850079749456006),(1120,1040450275138142343),(1121,9408852906269715611798),(1122,1071978770998018193),(1123,123709555261576),(1124,1139534415213011092),(1125,136905171460294),(1126,69827377872958),(1127,140754200305848),(1128,1040455223477338247),(1129,77380661402821425928437922),(1130,1139548706112372898),(1131,77380661402821424854696098),(1132,1144034165945630846),(1133,572010485097603104),(1134,140204712845502),(1135,9445881522747390746814),(1136,572024229798355023),(1137,8523227183),(1138,65894242622850078675615876),(1139,1004420928631717972),(1140,200118431686700),(1141,8389484636),(1142,139102651064468),(1143,118761685901447),(1144,8389361723),(1145,9408965508355497582782),(1146,9150521906049252991096),(1147,1117010915222388856),(1148,69827176046639),(1149,8781650092566125265031),(1150,69825296998447),(1151,626468994877572400713564594212),(1152,837766849014022289),(1153,127008492937429),(1154,1108007568553975958),(1155,1148557009711120606),(1156,1148557008100319422),(1157,68725584339012),(1158,3288719382),(1159,68725651152941),(1160,468430992672219143),(1161,46731995906053),(1162,4026900497),(1163,1135029716073300092),(1164,1153061707843240112),(1165,20605184100368234123130393486312914948),(1166,8523702366),(1167,8523595835),(1168,130857387704535),(1169,17114652887),(1170,12684083232),(1171,572024229395554336),(1172,69827377455136),(1173,108312969494662),(1174,468396903785209861),(1175,1116968032187777040),(1176,50583642480708),(1177,990909030104334517),(1178,14905541229190247309356),(1179,15101239444),(1180,8043748802220791185540),(1181,140204444491992),(1182,14631444613),(1183,1745059),(1184,17114652838),(1185,1819512527466668073),(1186,69822209974304),(1187,140204712566957),(1188,981902380337037398),(1189,140204713132220),(1190,9408947493957323702462),(1191,1139547059999326328),(1192,9335115471767049961634),(1193,999917878961037335),(1194,1040450275608494216),(1195,136354073288824),(1196,123709890871443),(1197,140754468438203),(1198,626468994877572400713565511733),(1199,119860593467557),(1200,123314344747336099095494722),(1201,77380661402830224773333190),(1202,9445881518899099697314),(1203,122408425186410819356295234),(1204,119688342092277903713206338),(1205,1121517267924459668),(1206,8523287566048020906046),(1207,9076798001593969721479),(1208,69827176489007),(1209,1148557009912430780),(1210,123709555261636),(1211,1787965339305558020),(1212,9076798001593969074199),(1213,8523395679381877997718),(1214,7859209291242790887558),(1215,53332622835729),(1216,972891882479747205),(1217,68722698330144),(1218,1040453574210543639),(1219,1108004270019068111),(1220,9076838540037124849798),(1221,21104030009139818081447655068085469228),(1222,118761216065669),(1223,7969952822025031950483),(1224,633902378285772162791825047672),(1225,936844940499099788),(1226,1153061709118619823),(1227,7859141737249454276770),(1228,17114800344),(1229,9076798003793396162710),(1230,4021867631414518071340),(1231,490934145456111620),(1232,32946623168259260972310589),(1233,6912622639),(1234,2150190453584585924434242635448324),(1235,42374132388109497791028127430919815206),(1236,69825498677335),(1237,68727664902197),(1238,6510051376),(1239,2147663877),(1240,1153045214162182304),(1241,1035950524204638342),(1242,982956430162043181591093911573),(1243,13154680941),(1244,13758922916),(1245,140751448678576),(1246,2804215871770080878596),(1247,572025878461669447),(1248,7674638263316085088392),(1249,16577495204),(1250,990912328840544404),(1251,15168086189),(1252,9445872513899136753845),(1253,15839584420),(1254,9076870067985174610088),(1255,15839584452),(1256,815243901531111464),(1257,123709823819924),(1258,136903963353236),(1259,7859128219301800099880),(1260,139104933036216),(1261,136905171460193),(1262,127006747828393),(1263,136905708200120),(1264,1148557009912316094),(1265,140753327890608),(1266,563003285842878496),(1267,68725651120160),(1268,16980385968),(1269,1153045214564901024),(1270,9445877009802451091630),(1271,950367285595668612),(1272,123709555245192),(1273,140202833838225),(1274,68725986992195),(1275,6509740052),(1276,9445872500154771898583),(1277,1139528367697461300),(1278,140754602934447),(1279,139103322210492),(1280,1153045214564942039),(1281,17114833116),(1282,120960574963860),(1283,10000015382),(1284,15503843494),(1285,135255434215631),(1286,140203236540623),(1287,1108009217821393103),(1288,1153061709118496990),(1289,8302016736099391078562),(1290,990910679572709523),(1291,15973802199),(1292,9335034403677772824780),(1293,140754468946140),(1294,1121520014354006068),(1295,1153061707440578750),(1296,9076820523440800456902),(1297,9445804952206936891567),(1298,118761551200403),(1299,9408852909568585629841),(1300,1139548160517439581),(1301,1153061708313141438),(1302,140754602811582),(1303,68725584339004),(1304,15503892644),(1305,15503753380),(1306,309517049934625056153189744657),(1307,140202833469609),(1308,936862535100989575),(1309,1040450275138724036),(1310,118761551691974),(1311,1013431976714764496),(1312,14610384314611676856352),(1313,140204713099439),(1314,8523317296),(1315,7859249776355403423776),(1316,17181909207),(1317,9076770979996205965462),(1318,1153051260938985617),(1319,29140078370836),(1320,140754200355032),(1321,972894631594926228),(1322,1135006070466060309),(1323,8523849822),(1324,1013431976446263501),(1325,8302007727800557535380),(1326,17114800353),(1327,8523259926),(1328,1121518367436087431),(1329,8523538485),(1330,16980582615),(1331,16980394148),(1332,562979093835259945),(1333,3837197513300155637798),(1334,5838979125),(1335,102266461036706),(1336,1153052360450580625),(1337,69827377766487),(1338,1153045214564909264),(1339,121502545084448),(1340,923334691372802184),(1341,32039928803546090067722260),(1342,34088014839830),(1343,140754468946125),(1344,12818505781),(1345,51682885287958),(1346,981901280825409620),(1347,1148517422661386385),(1348,1139547610023706840),(1349,3911007015289644908566),(1350,8818579613909079687364),(1351,1148548762367180998),(1352,140203236311206),(1353,314468809833471633322033012780),(1354,1153058410315129045),(1355,887308094182588581),(1356,107760528564244),(1357,139104060399804),(1358,1139547609687818408),(1359,139103254085719),(1360,563003285440069692),(1361,123709689569415),(1362,77380587633858430155210914),(1363,47834259144711),(1364,37935298805765),(1365,572010484829167638),(1366,140753462198321),(1367,53329065574417),(1368,123706870472837),(1369,6308946005),(1370,9408843898519966613556),(1371,14430150804),(1373,5839044627),(1374,16711868600),(1375,631423777755100336306609701014),(1376,140204444491960),(1377,572025879535558743),(1378,17114652870),(1379,69825498636373),(1380,563003285574426644),(1382,4094124070),(1383,57181517258799),(1384,5838635016),(1385,1153045214564942037),(1387,32040297760945562395926534),(1388,76771438557433324471173196),(1389,1148538315932745878),(1390,2535563669437339004807910449528836),(1391,5838782483),(1392,16980148388),(1393,981897982155816976),(1394,1148557009912447198),(1395,76473265944723366846775390),(1396,9408852905719624155286),(1397,1153045214564819104),(1398,68727664771117),(1399,127008694296791),(1400,69826370846742),(1402,46733271195701),(1403,1022438075987951764),(1404,69827377725493),(1405,1157562007659970644),(1406,252559716987521837668862312452),(1407,963887429252333654),(1408,262463237744553761983627837444),(1409,119687567288493311217205314),(1410,572010485164728352),(1411,136905774579814),(1412,1008926177124515936),(1413,140754468847821),(1414,262474421489161483201370275844),(1415,1819512527600820256),(1416,495453140527923222),(1417,495453140527947798),(1418,140204713099426),(1419,563003285440184340),(1420,572025878663061566),(1421,9999654948),(1422,342311506039324676),(1423,139100570427539),(1424,56629010014249),(1425,56628405936150),(1426,56630687735849),(1427,136904298635433),(1428,572018181947047958),(1429,68726725247027),(1430,9445881521099197178046),(1432,6308945958),(1434,1153061709118496958),(1436,8523825262),(1437,1040491),(1439,477429394961874964),(1440,499956188252192790),(1442,1157564204535513140),(1443,3911115110478942609429),(1444,16846258372),(1447,77380661294670157846200361),(1448,222108462866476),(1449,563000534983155748),(1451,1144038015041675390),(1452,1035947774888738918),(1453,109407246106646),(1456,8302030241950336450612),(1457,981897982156111924),(1458,15168020649),(1459,13154754729),(1460,1679524),(1461,77380661420849020724936866),(1462,6862949995027451101320),(1463,436900846203306001),(1464,9408956494009484279928),(1465,68726725247029),(1466,74357461319977529968500898),(1467,67623992074276),(1468,9335065932723052249140),(1469,68726724927508),(1470,7969876220142590550098),(1471,15839076485),(1472,3136216737647807332357),(1473,8389042196),(1474,11207589910),(1475,2535563671855448907461402672087084),(1477,140753327726768),(1478,114362363207689),(1480,5839167541),(1481,9298167887641705095221),(1482,2150190453584585906418744278794244),(1484,140751381332143),(1485,32038969473756369778688004),(1489,51682885648391),(1490,15168086149),(1491,9076838540037124710535),(1492,15503532165),(1493,130857387548838),(1494,1153061709319610556),(1497,981899631423553588),(1498,1153051260939264175),(1499,1062973768954421416),(1501,139104932913336),(1502,1342316552),(1503,2751627281),(1504,262463237855265752722788368388),(1506,9408843893572164190248),(1507,69825901010985),(1508,9445881521099733999679),(1512,1153060607928680610),(1513,16980222097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577582,get4 s2577582 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577582 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ae6360822313f5 0xc7a565c5c714a1 0x94c2fc4ad58832 0x94e16a82ab0c22) (w 0x193411e820f0bf1 0x26412984fb1222 0x184626e89ca84a7 0x17ea326c42915a9)) (q (w 0x1de422245fb865a 0x24461438af08ef3 0x252a56ac3ff0b19 0x10a407c494b8aee) (w 0x2bc6052866481f3 0x8ca1c6c38d074d 0x47c01d4af3814a 0x230e1ee88c2965f))) (q (q (w 0x2e8a3c3c4250f0d 0x103c2eb838f0882 0x188c05680b1014e 0x103e4da885a871f) (w 0x2202311c0b10be1 0xea4dac4250726 0x9ac5a84b338702 0x2a405785d6966f)) (q (w 0x2d0e1eb83b4967b 0x1de25a5c3db0769 0x3fa5a6c3ef081a 0xffc499406f80de) (w 0x2d562a889889267 0x15f42bf8101151d 0x16fc50884fd0a82 0x2a3e29683c28203)))) (q (q (q (w 0xa825aec37905fd 0x29b40004b5f96a2 0x1d523fac0750fea 0x106437f8a850b7a) (w 0x16f61f48429084a 0x1cd23aac0610119 0x2e3e0158b898812 0x163e2a2858f045d)) (q (w 0x15925cbc7930ac9 0x5143674b9d8a7a 0xb045ce83b4973f 0x1ccc1f382270456) (w 0x20416e8360844f 0x146428884df001a 0x11dc248863f086a 0xed42a38397072a))) (q (q (w 0x52c4ea83ff0582 0x27b25cec5610452 0x6760ce81b90382 0x8a45ce853d0f89) (w 0x27b637f86cf07ce 0x1b3c5cbc0c1172d 0x27b41f386ff0e66 0x1bfc39986cf044e)) (q (w 0x8a449b49ed8232 0x27b438c83e7172e 0x1bfc39986cf044e 0x27b61348b52844f) (w 0x22025cbc4df0921 0xe4c5a54b9d8a7a 0x35c06c863e9697 0x2e8e21783b09743))))) (q (q (q (q (w 0xeca235c46b044d 0x19e41dc4baf8cf2 0x2ebc2a18739091e 0xf9c2188209026a) (w 0x11ac12f82690e6a 0x89e37f82270e66 0x4d458d80c10d9d 0x2622235c6ff156e)) (q (w 0x1074003448f974e 0x6c41514679885e 0xe5c4c74739836e 0x2c6e1328204931f) (w 0x1f5453480a7015a 0x2e9e104823d0f2a 0x4d4376872d0d9e 0x1ae406882230e6a))) (q (q (w 0xb8c03082fe975f 0x16c32784fa9763 0x5e40bd8b11121a 0x14dc0aa82cf15be) (w 0xe0c5d844fb81a2 0x1c641f189748a6f 0xb8c29b86771082 0x24361a38ad68c9f)) (q (w 0x66256bc3870f89 0x21844cb82cd0f26 0x2b7c44883c3029e 0x1a84000811d0722) (w 0x88c39a80d1174e 0x2ebc39686ed026a 0x91c37f846b0e1a 0x294113855b02d2)))) (q (q (q (w 0x14c27d83830e46 0x19dc072887f135e 0x1c3406888410232 0x666376813508d6) (w 0xb341f182c112e9 0x1c641f18ad70786 0x1c3406880a50332 0x1c620ccc6ff08d6)) (q (w 0x3440cc89f7065e 0x11ac3868169175e 0x97c56a41998dfe 0xe5c05d87a1140a) (w 0x273c32784d90c7e 0x664269814b0582 0x91c06882230e6a 0x1c340b48baf0ab6))) (q (q (w 0x66637f822708d6 0x66435c855d173d 0x1bfc1118735026a 0xda20ccc46b0e1a) (w 0x89e23d84770686 0x1eda197c44b1335 0xb7c4ba446b88be 0x193e28c830489f7)) (q (w 0x1352350c41d0765 0x2ec1d944d5884a 0x2c1c1e447a1872e 0x16fc48c43c9891a) (w 0x102436a847a9233 0x266e2738b8a932f 0x24e649c82d9000d 0x34459888ab0789)))))) (q (q (q (q (q (w 0xb1e1638a5a9157 0x1b342da854f1049 0x118c2868ae4904b 0x29fc3fd841f16c6) (w 0x19fc2ad876312e6 0x27ec2da85770b3a 0x235a286c6cd104a 0x2ad44f08ae503ce)) (q (w 0x153c33f84e909d6 0x1b3441289fb0b6a 0x13ae0f381a889d3 0x27ea274c4e90a19) (w 0x1436366839f14ca 0x241422f893907a1 0x19621e8c3930f12 0x261c06b842d005e))) (q (q (w 0x154c33f83d10f62 0x1ddc35f86cd0726 0x2a521e8c55b0a1a 0x1b342e18423173a) (w 0x1b3a286c50d0d7e 0xf4436084e90526 0x264a1e8c50d0d86 0x141c5b1807106fa)) (q (w 0xdec5b144e9823a 0x6bc14f450d86e2 0x209615e8b968ec7 0x14a429381c309d5) (w 0x22dc0a141c384ae 0xf844cc41438a9e 0x11ae232846a89d7 0x1ddc1f08ab30d81)))) (q (q (q (w 0x24161bb89ba916f 0x273a4b9c13516d1 0x35c32c49e189be 0xffc1b1847a94b7) (w 0x2ad636181190d86 0x2ad4199836b16c1 0x1d2e3ab874a956b 0xf2a51ac1191469)) (q (w 0xf2e2a983db0726 0x273a56aca730d9d 0x26dc2c64ad789c2 0x16642888596936f) (w 0x165e2a389210a86 0x2b9622f846516c5 0x27e2583c11b0541 0x2ae43618b4507ba))) (q (q (w 0xa1c1e386ce96c3 0x2e5e08d8b071717 0xd742d8804714b5 0x19fc49c8b630606) (w 0x147c21383dd06fe 0x122c050842c808f 0x2e2c17440a19572 0x2de25c5c119085b)) (q (w 0x2ae45c586c3141e 0x2edc2a3853b03d6 0x97c4d64a0f89ba 0x283c34f85990d86) (w 0x7ac26e8bb70a82 0x13743538598941f 0x198c0f58b968d4f 0x2d840234b798406))))) (q (q (q (q (w 0x2ad455c86c3168a 0x15ec08a86a716f2 0x2dfc1018a6f0cc6 0x137433f81eb141e) (w 0x27a421686c2808f 0x464361442d808e 0x283e02389e90d4f 0x198c5e9874516c5)) (q (w 0x23f4312833f06ca 0x1aec48f832508f2 0x236c2168ab90d8e 0x1b0c50783c70d9e) (w 0x28435f804713d2 0x18962968b3886cb 0xe941d38323168d 0x148c278862511fb))) (q (q (w 0x10fc363836308de 0xe8c55487fe968b 0x19fc27485e68747 0x1e62274cab90e8a) (w 0x179e0f981ef126a 0x198c1c184e90a45 0x18941d480a50bce 0x2eca274c6c70d76)) (q (w 0x13a4278852306ee 0x101c4b387450746 0x1aec5a28a7708f6 0x10fc46d8ab90d8e) (w 0x10b41e386cf06ca 0x11c4f486c3141e 0x11e26e80a10d7e 0xcf2050c3ff10e9)))) (q (q (q (w 0x241a039c2bf00e6 0xe0c53842bf8aae 0xf343c68a5a867b 0x118c15f4365886a) (w 0x2ad424043a38a06 0xaac1d243c7890a 0x46426b42ab815e 0xe5c05c8a04885b)) (q (w 0x18c16e841288c7 0x2b9415d8ba28827 0xe4c1ec82e1079a 0x2fc3c5448181b2) (w 0xac2240cab70902 0xf2c5308129013e 0xf2e2108b62813f 0x1fca210c0d914b5))) (q (q (w 0x6bc15044d7883a 0x4641438a8b085a 0x1de03b8090885b 0x16b455281e70fc9) (w 0x11c36641e78aee 0xbc04f896a89d3 0xf2a017c39307b6 0xa1c39543cb882a)) (q (w 0x12f41788a328bcf 0x15442468183030e 0x95c0dd85da8307 0x2b400c8794830f) (w 0xde43aa41bb90e2 0x1ba411186d084af 0xde61ce87d885e3 0xe7634e812d0c21))))))) (q (q (q (q (q (q (w 0x1aaa2bfc57f1131 0x12422edc6a90056 0x26436046258f6e 0xb0456b47558d7e) (w 0x72419387988f17 0x23c4151829f0b1a 0x14bc3e941c993ce 0x140c16c874a8f6f)) (q (w 0x114c1ee847d0c9a 0x12523a5c5bf06fe 0x4c41c482331162 0x29ea099c133025a) (w 0x22344cb834315e6 0x1a3c08c840910ee 0x19fc09986430e96 0x4c4007825f04d2))) (q (q (w 0x1a54096800b000a 0x27cc257864c8267 0x45434780130b7e 0xa7414f81eb0232) (w 0x14007827f0266 0x4ce49f86890016 0x4ce09986170d39 0x1fd234ac123144d)) (q (w 0x1d4c11f89af0082 0x20823ecc0d107f6 0x1fd648c8a1103b6 0x3441fd849f047d) (w 0xaae15583aa90e3 0x9ac14e81b10b11 0x21d6068823e8363 0xd8402481e302c5)))) (q (q (q (w 0x108c20841e38976 0xf2624d83c88823 0x2cca44cc5bb14a1 0xf9c51e48b18242) (w 0x13ee1ee84fa920f 0x135a49ac3931685 0x185c13a44d7872a 0x13be21984ee84eb)) (q (w 0x70a082c6170209 0x15042bf41c3830e 0xd5e26583568aff 0x284a4b3c4c31145) (w 0xa1453e49f3863e 0x76098801c941f 0x722098c8eb1481 0x19bc2e841c991d6))) (q (q (w 0xe241d3832901c6 0x5bc2f8466f8f5e 0x2c4104823d0f2a 0x8ca0b7c0d10132) (w 0xac3d780a50836 0x187439b87348837 0xb341688ac5074a 0x1d41c4802b0ba2)) (q (w 0x1cd451b886085a3 0x96c26382d09427 0x131430f8645015e 0x106c03a849b02d2) (w 0x12345d289c7003a 0x5144ee82b70132 0x764ee82b70f5e 0x1b3a168c4430bfd))))) (q (q (q (q (w 0x1104168416f82de 0x1b1c2b58ab30df2 0xb4603a802b0d9a 0x40416684351059) (w 0x126c055816f158a 0x188c168416f803a 0x1314320801d02de 0x7624d809902d2)) (q (w 0xe941d388eb168d 0x116416d81e282df 0x2782168c37f09fe 0x113c241441b857a) (w 0x11661bf84418832 0x28bc08589a11261 0x120e1c48309080a 0x3400382b11589))) (q (q (w 0x7416888d90022 0x273200ec7370156 0xb4629184b903b2 0x125a00ec41b0039) (w 0x96a24bc5bf0afa 0x18f41d3852f154e 0x2b64223840d109a 0x11b455985d1068e)) (q (w 0xac39a86ed0712 0xfb424b85ff81a2 0x17fa00ec737003a 0xa1c438462387da) (w 0x7401580990e42 0x21c426580d28c83 0x34e04c82871672 0x188c322c6410ad6)))) (q (q (q (w 0x2bc337462380ea 0x127c1698adf0b9e 0x3442e88ab30132 0x188c2df84588cdf) (w 0x84c4e381a888b3 0x284c0a282330a92 0x1e9434e80a514aa 0x1adc3208735146e)) (q (w 0xac39487210986 0x17fa311c01d0132 0x188c2df85ff8906 0x17fe2ff86228c83) (w 0x17fc257866f16b1 0x241422c801d08da 0x17fe32086230906 0x187c507861d0261))) (q (q (w 0x1c6c33684c5022a 0x2acc421866f068e 0x120c1c4809901a2 0x188c03a801d08da) (w 0x2c32098c5ff0406 0x2bc054823d0b96 0x120c2e88b3f093e 0x1ac406883890132)) (q (w 0x188c00e81310d5e 0x80c179413180ea 0x1316135891485e7 0x188c2b5807501a5) (w 0x5445c340d38262 0x6c411f82490b0e 0x76c26c81a90eb2 0x16bc28f81bd04fe)))))) (q (q (q (q (q (w 0x2bac08983bc8263 0x54621a837f057a 0x2d6425785030261 0x191432084d302a2) (w 0x2acc2e88435068e 0x1a4c0b4845906fe 0x34438d862300ea 0x7404c80d30986)) (q (w 0x20840ec84b8803b 0xa82069c5550a82 0x6d43ea4131822a 0x27ca0a8c26d096a) (w 0x13ec3ee8aef057a 0x154c12089de83b7 0x15b41f7858a8493 0x394066825a87df))) (q (q (w 0x92c11d445981ce 0x12343c0424d849a 0x1c412b44af8ab2 0x134e05c8a1484af) (w 0x12dc0a282ed05a1 0x273c4e5848d0ab2 0x210c48683c085a3 0x904454456d81a2)) (q (w 0x174624f88428b97 0x250c5878b370541 0x17fe02b8753167a 0x187602d80af01c5) (w 0x187e01582230de9 0x1c0a1f9c3f30ef1 0xdac5ac461f8c3e 0x10ac08f874508fe)))) (q (q (q (w 0x112c5ac447f8c3e 0x11fe30f847f08a2 0x3e2311c4550c3d 0x11fe23f8623023e) (w 0x11fe23f83dd0c3d 0x229a311c347137d 0x12b21a2c3450686 0x1c2a0eac1cd03aa)) (q (w 0x297c366464181a2 0x1adc5608735164e 0xf7c2b246418c82 0x1b32320c6410aa6) (w 0x1eac385824114c6 0x1cd2320c6b70c82 0x28c2320c64114ba 0x1edc2d142298452))) (q (q (w 0x19b60aa88748c8b 0x1c84385866f850e 0x266452887ab0e6a 0x190423683e910d2) (w 0x130c0aa874c8c83 0x3e607c89388d27 0x2202078c0f107f9 0x19d21fec395082a)) (q (w 0x12943c246ed822e 0x344423843d0df3 0xba40d7881c8e9b 0x2db23acc1191516) (w 0x1a740aa86b7028a 0x1a623c0cadf029e 0xb343c087210afe 0x68c1e1814f086a))))) (q (q (q (q (w 0x1bac1c88adf0f4e 0x6ac13386cd0002 0x34404c869d0dd2 0x175c053819a8347) (w 0x1ba439481a30c02 0x68e140828504fe 0x10dc0ad85750fc1 0x1e9c10883c302e2)) (q (w 0x175c2f9839115be 0xa14300885b0c06 0x19c40d182a30502 0x1cd44d780e500a6) (w 0x3443ac80e1085a 0x56e08c87290dd2 0x1b34375811d020d 0x2083c69d014e))) (q (q (w 0x1adc33a81070faa 0x6ac0f881ad122a 0x19c40d182a302b6 0x1cd407289af00a6) (w 0x464216875901c2 0x34404c86e90e52 0x190400e8730820f 0x20e45818b7c82b7)) (q (w 0x33c029801b080e 0x38407383a70196 0x1ba439487af056e 0xeec1cf83eb0712) (w 0x246a067c15b0e2e 0x11dc01f83410802 0xefc19284790e7e 0x1c5c1c486e90e52)))) (q (q (q (w 0x3920b8c0af02b6 0xe24263887901de 0x5c421d84370c32 0x1ca406780af0152) (w 0x56c38b83890dd2 0x33e0ad87170232 0x2b7a0b8cac70e69 0x13f44ed41a3829e)) (q (w 0x8460ad8717019e 0xfe451688250ddd 0x9fc2d785ab0a82 0xd06067854f0cda) (w 0x2da448281b90dd5 0x6e634e84610dde 0x235c2d68541138d 0x33c2a7869d0372))) (q (q (w 0xd0428185050302 0x1c5a0c0c0d102aa 0x1cd20dcc15b158e 0x6e60dc87210422) (w 0x84636686b7164a 0x56c38b8ac710c9 0x2a40774341819e 0xe2430e89f701ca)) (q (w 0x2d721c8c11901a2 0x10f454143bf857a 0x1c5c1a081810e6a 0x3440aa821102b6) (w 0x50a0c0c1b90d6e 0x16b20a1c5bb09fa 0x2e4a0dcc57d08c2 0x12fc0b8434182b6)))))))) (q (q (q (q (q (q (q (w 0xd040c083d10482 0x56e0ad8717019e 0x1c5c56285ef0e69 0x2adc1f182f50e16) (w 0x18ec0a680bb144a 0x14dc3c58a3100ca 0x1adc26187210582 0x25f420e89c482e3)) (q (w 0x28120c0c2c10d3a 0x53401682f5883a 0x60637783950302 0x14dc0b882ff05b6) (w 0x28c4160878b0836 0x1adc1c184c30e42 0x117c24783d482e3 0x1bbc1a0c3990ab2))) (q (q (w 0x12343ee82df077e 0xefc0308988877f 0x33c38582df0ab2 0x12342ad81710dfa) (w 0x33e35b84c30e42 0x19d41bf88bd0e2d 0x19d20b8c6b7019e 0x33e35b80cf117a)) (q (w 0xff41f18a3b0ddd 0x106c0b880cf0e2e 0x1c840ad86fd0582 0xbfa067c6b70986) (w 0xd0437782bd06ee 0xb7c0b8c989008a 0x12342ac87dd095e 0x130c39080cf0e16)))) (q (q (q (w 0x12341a040cf8d6e 0x1f742ac81708683 0x2a0a0b8c48d095e 0x13fc0f1814f086a) (w 0x1c5a0f1ca0906da 0x78c37783fd0bde 0x56c37e841b01a2 0x2b1439a81710e16)) (q (w 0x1e2c20d818082e3 0x1c2c0ad86fd1462 0x5c416f82db05c6 0x5544a0872082e3) (w 0x102c2c34181829e 0xefe24086be83c7 0x4641d283231119 0x1b044fd815b0712))) (q (q (w 0x15c02a43eb8d7e 0xe941f581190d76 0x1afc1c483a7015e 0x291c55d40558d82) (w 0x1afc07089af016a 0x46423d847706c6 0xbca05ac0d10bc6 0x1c1c5b18663023a)) (q (w 0x2d418743eb8642 0x10dc1b1886707d6 0x1b1c23b847b0686 0x1a8c35f81190d76) (w 0x2d8a05ac3bf0d82 0x47404a82f300e2 0x7cc33180690706 0x2d4413582a303d6))))) (q (q (q (q (w 0x11c36686c70fb2 0x11c421d861b10ce 0x100c35186bb0d8e 0x1b0402386cd0816) (w 0x1fd20f9c6bf0902 0x125c2d7850d037a 0xbce2df867f09fa 0x1561cf840900a9)) (q (w 0x2d8a1f5c1191119 0x234c0dc81ff1336 0x153c33f85bb145a 0x131e131829e87f3) (w 0x295c21a811f078d 0xf441f289990d9e 0x174411f43c78b8e 0x13fe14380d10712))) (q (q (w 0xa1c06882cd0fc5 0xf0c04c84ff0d8a 0x3441e386bf0712 0x80448043c7943a) (w 0xf1c3d586c08403 0x13fe59e8600878f 0x143616280670609 0x15ac143842104dd)) (q (w 0xe6c2a983d10d9e 0x9be4cc82e10cb2 0x1b3c2b583650f1d 0x9be1e8826f1332) (w 0x1afc1f583630a19 0xf1c36183d10902 0x90c55e426f84de 0x9c3eb426f84de)))) (q (q (q (w 0x2b52170c54713de 0xf1c36183d11332 0x2137c26f0d82 0x138452643659576) (w 0xc3c26d810a8843 0x156c45b45378c96 0x9fc43a457584de 0x127c2ba843507f2)) (q (w 0x1a8c04c830d0d9e 0xf84360811900aa 0xf1c361826f0eee 0xe2442183d10ab6) (w 0x156c3bb83e10d82 0x10d433e405584de 0x102453988110d9e 0x1ddc1e386c307a2))) (q (q (w 0x9bc1f086c10ab6 0x12d202ac0550d8a 0x19745b1426f8e72 0xc3627e84970b7e) (w 0xf1e23b840909d1 0x16fc44e85431185 0x14dc478860287a3 0x127e08f84d487f3)) (q (w 0x2ae4366873d086a 0x72423d44d58902 0x71c0e584ac8393 0x17aa0e5c1d50542) (w 0x180c29b41d58706 0x10e435d884e8aeb 0x10243638811087e 0xa1c3f3457f8d7e)))))) (q (q (q (q (q (w 0x213419585350756 0x15fc2b58409132e 0x15ac2c58587036e 0x2b122bfc6bf0812) (w 0x29cc36286cf10de 0x2ae43aa82110986 0x1a8c36586bf0d82 0x248c362421180aa)) (q (w 0x1a8c02a86cb0986 0x182c0e585d48ba3 0x279c58e82b9007e 0x1b1c04b8119132e) (w 0xfe35f840911e2 0x14bc4268aed04a5 0x8f414283490942 0xfc588823f0d26))) (q (q (w 0x1b1c1d383a5125a 0x1afc20480550d96 0x25e4255403f82aa 0x14d41c38531047a) (w 0xcec3628155007e 0x174435184670aae 0x175201fc2110d9e 0x15fc01f4097850a)) (q (w 0x291a01fc6c309d2 0x43d38abb0706 0x3844d780570cc6 0x1aec08c80d1117a) (w 0x1a8c24086c1073e 0x1b0201fc6c3007e 0x72e36184810bde 0x3443b2874d1505)))) (q (q (q (w 0x1b0421e81cb0d8a 0x198a0e5c6c30902 0x148419e81eb160e 0x13c440184d90b92) (w 0x1afc2048287119a 0xfc02386cd0396 0x72e36180550b3a 0x1b142aa848d1155)) (q (w 0x10ec06883c5059e 0x84636181cb0d9e 0x26bc2ef867100bd 0x2d202fc0d101ca) (w 0x1b1c02f830f0daa 0x1b3c01f81690d76 0x1b0c4f282110396 0x17e1dd8ab90d9a))) (q (q (w 0xd9c187825b0169 0x394070867100be 0x5a435d86c713ca 0x8440e586cf007e) (w 0x2ae436686c301a2 0xa9c36181190776 0x7cc3d3405f8d86 0x3844d786710002)) (q (w 0x17c20486a701ca 0xfc0b486bb01a2 0x2ae436681cb0d9e 0xf1a01fc6c30776) (w 0x1b0436183bf0232 0xefc360405f807e 0x279c1fc403f807e 0x1aec3638adc816b))))) (q (q (q (q (w 0x2a405a8a0f019a 0xfac1a18a7b015e 0x1aec3638409132e 0x1b0c01f811900be) (w 0x53c257403f89d2 0xfc1bf84d480bf 0x254c11f40b5850e 0xa1c0aa84c30ffa)) (q (w 0xb7c51089208397 0x13c40e586c50ab2 0xf7436688cd08aa 0x1afc00e86c1008e) (w 0x1b2c01f8287016a 0x1b0205ac6a300aa 0xfc21a84530eba 0x2d4367803f05e6))) (q (q (w 0x67e0cf803e83e7 0x1b3c2df84fd03e6 0x2ba20f9c03f016a 0x3442f086c1059a) (w 0x8e411f8533018e 0x1b2c261819f0eae 0xfc0aa845b00aa 0x2ba42a18bc88423)) (q (w 0x14cc36082390aae 0x12a406380d1059a 0x8442788b11095a 0x1b2c2618155007e) (w 0x16fc0f986c500aa 0xfc35180b50d9e 0x16fc33f88d6816b 0x7ce2ab803f08a6)))) (q (q (q (w 0x62c0c9804502cd 0x9140f981ff0282 0x50628280b500aa 0x2a3456982bb04f9) (w 0x1afc1e5837f07c6 0x140c0a086c1003a 0xfc2df80550d96 0x7ac098866280ab)) (q (w 0x67c05a88ad067a 0x15602a803f0b7e 0x13cc401856f170d 0x233426c81b109ea) (w 0x45433141318ad6 0x2d40f582030fe2 0x1b3409885228283 0x1afc0a0804706fe))) (q (q (w 0xfc35d86c70902 0x15436782870d8a 0x23345a083fa8263 0x1b0455c80d10d9a) (w 0x13c446684e88283 0x1b3c14381410262 0x1f6a02ac6c500aa 0x65c478840d080a)) (q (w 0x8fc1ee89848263 0xd34098835703a2 0x23340d884550e7a 0x197c36084810d7e) (w 0xa1c02386cd0ad6 0x126c01f86bb0d8e 0x115c186404780aa 0x15402386cf0202))))))) (q (q (q (q (q (q (w 0xfe01f867f016a 0x3e2023c45b093d 0x2ca4598405587ba 0x61c29240b581a2) (w 0x115c28183710b5e 0x22cc20b84271292 0x15dc346869f09ba 0x4c615687028203)) (q (w 0x50620b84271291 0x59e22684571291 0x61e14381550c89 0x20cbc0c91349) (w 0x12ec390419f95be 0xb340a7815509e2 0x3444188b310f0a 0x7ce24689c683a3))) (q (q (w 0x846385815b0df9 0x94e0158ac902b5 0x216a13ec0bf0ed5 0x113c07842f392ee) (w 0xc360dd86da81e3 0x13d40ab88e303ad 0x267a0e7c28d039e 0xcc58e41d78656)) (q (w 0x8f40e68b948657 0x1e6219dc2090ec2 0xbea0e7c1cf11c2 0x2e1c1d3435785ba) (w 0x1c3400e86fe874b 0x1a2400e868c877f 0x252400e8a84878f 0xb1e1f182c68797)))) (q (q (q (w 0xfe6381801d0de9 0x229a22bc4e5007d 0x882240c43f09ee 0x192426d449f836a) (w 0x28121b4c32706d2 0x24e41ea44a187fe 0x135654f8700895b 0x2b0a272c40b1315)) (q (w 0x98457a44e989e2 0x14861f0821089ef 0x27e21bcc3790021 0x1a1efc5c307be) (w 0x190438b42c98592 0x149601587008a47 0x8ba2bfc26b0c05 0x1a2e8c0a510c2))) (q (q (w 0x2cb22efc4290832 0x178e34884fd0a82 0x10ce20f84331509 0x6422f5c0bd0dc5) (w 0x15441d380a50256 0xfa438c8b8f0712 0xfa438c8873007e 0x1c64439803f0482)) (q (w 0xfa095c70d07d2 0x4ac3b9870d1722 0x1454181412b8aa2 0x224c5aa80450323) (w 0xf245ad85f3891a 0x1c34068812b0712 0xe4438c460b94a2 0x4ac35c849b07d2))))) (q (q (q (q (w 0x642095c60b0e1a 0x15941aa81918306 0xf8416f83c90ac2 0x90a095c5510256) (w 0x28c2061c3b90186 0x4ae09586ff0332 0xec21c8c4370e85 0x3921e4c39307b6)) (q (w 0xa1411e8afd006e 0x464068807514da 0x5a405680a70412 0xde06889f70936) (w 0x12ca263c281098d 0x4ac01b803f0482 0x12ec1988302806f 0x53c4bd460b8602))) (q (q (w 0x186652f8805018e 0x5aa292c5250de5 0x9b458d461d84d2 0x1a82322c21b00ea) (w 0x6f42b14649872a 0x197645a88c08cb3 0x1d40b580d51735 0x12343fb40d58412)) (q (w 0x179e2f386668cbf 0xd522dac5b503cd 0xa4408646638b96 0x2184037407b80f6) (w 0x2dc076807b0dd6 0x17bc44c812a80df 0x14041bc81a880f7 0x8541ad81f30836)))) (q (q (q (w 0x1a342a8864316aa 0xfaa05bc48d174a 0x276c05b865d06c6 0x172c03d86f1091a) (w 0xfc0d282110aa2 0x2de2f988ca80f7 0xac2086cacb0e01 0x2da148c5df12b2)) (q (w 0x172c2e386f310de 0xfc03d810d14a2 0x43626385fe80f7 0x1ee01f866300f5) (w 0xdd41b58aa3117d 0xb8c45a830086b7 0xdd600388e486d7 0xdac5aa82db085e))) (q (q (w 0x151c1ca8397075a 0x2aa1b5c5510b96 0x2ae32b86431062 0xb341da898f12fa) (w 0xb3405582b0875b 0xb8c16083ac8157 0xdae1b5876d05be 0xdac52885cb016d)) (q (w 0x2de01f807b1596 0x10e021804b0c15 0x12da025c2c30185 0xee42a383950662) (w 0x15442b282290766 0xad45aa40c3920e 0x159402587a10186 0x2aa061c5cb0aa2)))))) (q (q (q (q (q (w 0x12c06182df05c6 0x1ec56580b70f42 0xfc2e585510aca 0x1ee2b58b388097) (w 0x1ec278882b0971 0x56c348812b050e 0xfa437987010a4a 0xf84246804b0aa2)) (q (w 0x244c58040b78096 0x24a41f888af10fe 0x4aa061c28700ea 0x8a613f82870bc6) (w 0x2de02583e7016d 0xdd2198c3e70095 0x29cc378436b801a 0x4ac19886fd0492))) (q (q (w 0x154412084b313b2 0xe2a198c0b7007e 0x28d4174866703d6 0x13f40a185bb04fe) (w 0x2dc03a8a730256 0x12c1f086f10dee 0x221c0f582e88287 0x4aa1bac0b709fa)) (q (w 0x199c1c183750bde 0x1bf457d82290fd6 0xf8437880d10286 0x12c19880b70d52) (w 0x23520a1c04b07ce 0xe740f989c90a02 0x2eec2e0848d13b6 0x8a605b803f0b06)))) (q (q (q (w 0x1a44278807b0255 0x8a4290848d13b6 0x12c05b8143073e 0x1ee1f086aa8097) (w 0x1bc205bc2ef1125 0x1482095c3e707c2 0x5fc05b414387ce 0xcd426e8611139e)) (q (w 0x69402582191776 0xd540c88a16816f 0x5fe52888a905be 0x60c528864f139d) (w 0x22a402582190486 0xbb428a88ca8323 0x2dd410b8378834b 0x197418180ab001e))) (q (q (w 0x2ea45b28191034a 0x106c50582430306 0x12344548a5102fe 0x2ae02582190aa2) (w 0x2aa0bfc6970de1 0x13a401b40ab9596 0xfa437986a913b6 0x2dc055814307ce)) (q (w 0x2dc0558143106e 0x5fc38040378096 0xf9c1f4804b006e 0x2dc055814307c2) (w 0x2c4204883a806f 0x12c1f386f1091a 0x50c1f083e90e02 0x2c441a80b70156))))) (q (q (q (q (w 0xf9c1f487010de2 0x2dc055814307c2 0x4bc025417f8096 0x2e14449412f82fe) (w 0x12c104818385de 0x646055817f01a2 0x8240c888071465 0x191411e41918096)) (q (w 0x2dc0a181350412 0x1bdc0bf80d1006e 0x29c05583e7025e 0xde0258191015a) (w 0x34401b81831465 0x2ac025820902fe 0x2a4c36d8760806f 0x2ae0a78a908097))) (q (q (w 0x1d4534840f0cc9 0x90401f40b78412 0x50e593803e825f 0x27c415e844f0019) (w 0x420bfc3e900c6 0xce40d082af089e 0x62445689e30a1e 0x26cc46382fb131a)) (q (w 0xdfc52e803702fe 0xfa42e387ab1036 0x231c0c488ac82ff 0x206c0bf835906ba) (w 0x20320bfc5c707d2 0x2e440a14183882a 0x64641b86408313 0x1c3412483df007e)))) (q (q (q (w 0x2d5c0c186ff0312 0x60e52e83e9060a 0x6865ab82ed1135 0xfa4197850d1741) (w 0xaf446c41a58aa6 0xfa42a981a1034a 0x154c0d0830305b2 0x62438641a187d2)) (q (w 0x297437f81a10313 0x60e0c182c10306 0x154c1cd8ba1079d 0x18fc1f4817f0312) (w 0x29740c1806700c6 0x68621284d28313 0x18c31f81890dfe 0x29741f4818300ce))) (q (q (w 0xe6c06b83ce8307 0x5fc54481908313 0xfa0a1c14307d2 0x208a0c8cb2714c6) (w 0x1eac37841a5850e 0x50e0c181430322 0x2204182839706b5 0x2b4a0c1c2c107fa)) (q (w 0x5fc0a185c7084a 0x1ab449d86b88287 0x25e140809682ff 0xfa017c46b005d) (w 0x77c01f41919266 0x85e2348bc483bf 0x5660ab815909fd 0x18ba114c01d0d51))))))))) (q (q (q (q (q (q (q (q (w 0x2a4c39e42418f1a 0x9be13786b28493 0x26aa176c0b114f5 0x1ad2197c26916ee) (w 0x8a61f483e30452 0xfa165c2cb0c5d 0x30401f43318f0e 0x141451185aa8183)) (q (w 0xce62338964866b 0x1adc13489730441 0xf6c1c98a53014a 0xd5445086a886ab) (w 0x1adc27586b904d2 0x1ec44c7862e86ab 0x3ee1c982bb01f6 0x98c1acc89f1671))) (q (q (w 0x10243e5857104d6 0x1a9415480fb0d52 0xdc35785530642 0xfc27586b90ad6) (w 0x98c44f85a281f7 0x10242b587cb04d6 0x102423b84390552 0x46407d83db0d52)) (q (w 0x1a9427586b906aa 0xc8401b86af0d6e 0xd561f381d281f7 0xdbc036435b8182) (w 0x1a9441c80590cc2 0x1c408e808c80b3 0x11e41b180850cc2 0x1a940f580591606)))) (q (q (q (w 0xcc18983210d62 0x46415180530196 0x18bc07080e704d2 0xd5405280bf0172) (w 0x1adc1ad86ab0232 0x2c341e1405981f6 0xe9c4f280af0152 0xc84358811901a2)) (q (w 0x10241c480370d5e 0x1aac02c86a90d6e 0x94c355405981f6 0x292c22f8630810b) (w 0x32e06c89d0811b 0x11941e682e713a1 0xfc06587750c62 0x154c02c86b70d2e))) (q (q (w 0x154c04681288197 0x69401f408d8726 0x46404680d913ae 0x119c05f809e811b) (w 0x16404686b90cf6 0x23635b80cb0d52 0x29404288670d51 0x44407b810e813f)) (q (w 0x18bc0408a810197 0x30423480bf0172 0x1aa4355809f0c62 0x2b0a04fc0a5010a) (w 0x2c14141863509ca 0x27c35c80c1103e 0x21435480e1018e 0xdc35786a50d56))))) (q (q (q (q (w 0x23204fc119014a 0x1adc04f83bb00f6 0x200c35c407b80b2 0x10241f5832709d6) (w 0x9ac1ac408d8d6e 0xaa42b585710f96 0x1a9426384eb0d72 0x102408c80370d5e)) (q (w 0x23635b86a9011a 0x27e1fb84650c61 0x4a453080d70595 0x25ac5a58059013e) (w 0xfa046c07b011a 0x100c23b409f842a 0x85c53986b881ef 0x23435580590d6e))) (q (q (w 0xffc03d89d481f7 0x1ee35b84090d52 0x1aac53989990d71 0x6ac0ac8874821f) (w 0x16ec2d68b6b04fe 0x131c35c854f0afa 0x1aa404280d11556 0x1a94318810f07ce)) (q (w 0xdc357867b0d62 0x196451640858d56 0x220c28185bb06da 0x464042867b08ee) (w 0x16404680fb00f6 0x16ec51640598d6e 0x177c4ac80c480f7 0x88c37b4085884a)))) (q (q (q (w 0x129405a408d8e52 0x147c2788910818b 0xa4c26a85c506fe 0x160c3b880d10776) (w 0x6b45bb40fb8056 0x99c39c82a31356 0x44613b803e821f 0xfa094c13f007d)) (q (w 0x8c401f413f845a 0x856117803e82b3 0xfa116c233007d 0x2f401f422f846a) (w 0x2ee05d803e817b 0xfa109c213007d 0x51401f423184e2 0x5260a4803e828b))) (q (q (w 0x90a0a5c14b007d 0x86412242338432 0x53610c814c846b 0xfa115c22b007d) (w 0x1ed401f424384f6 0x94e10c8858848b 0xfa138c861007d 0x22e401f427384e6)) (q (w 0x9ee45d803e84ef 0xfa051c0a3007d 0x9e401f4283928e 0xb2e4e8803e84f3) (w 0xfa173c88f007d 0x86454e43138d0e 0xd6610c89ee86ab 0x2a5a1adca87007d)))))) (q (q (q (q (q (w 0x1e7401f435d8432 0xdd6375803e86df 0xfa1bcc793007d 0x2c7c01f438b8f3e) (w 0xeb64c8803e873b 0xfa1dac7b9007d 0x86409243b9974a 0x896112803e824b)) (q (w 0xfa1e1c58f007d 0x271c01f43db931e 0xb46168803e87bf 0xfa170c21905c1) (w 0x174401f43f18bd6 0x7ce0f9803e87fb 0x21201fc06f007d 0x205c1d4406f8432))) (q (q (w 0x1bd200dc01b0032 0x1de2042c6fb006e 0x15ac2d1873d069a 0x2cc5c082208433) (w 0x8f43f686c88167 0x13745a4440f8412 0x2b434144159166 0x1fe4145840e889f)) (q (w 0x2552207c139026e 0x8c4116446b87ba 0x114c4f544b38426 0x9ee13d849489d3) (w 0x1c7227fc2630afd 0x8f410f81570032 0x106434a41578412 0x2e4188421f889a)))) (q (q (q (w 0x136c258444d8f52 0x2632258c4450612 0xec31c841901f2 0x1a241ee86810146) (w 0x3141fd40f9823e 0x1cf421a80f90de2 0x31614388cd06fe 0x1f2c25a83ef0bf5)) (q (w 0x18f432584b081f3 0x13d40d880f909fe 0x15ac466873d09e6 0xeec23686d10dee) (w 0x129437a40f9850e 0x2a0c2f783c50f0a 0x12c6378843d01a2 0x2d60aa80b51621))) (q (q (w 0x312286c7370de1 0x1bcc28686f514c6 0x1bc407d86fd0962 0x143629985e08963) (w 0x2ab4174450f8472 0x2ce437985c909e2 0x16742ad8287018a 0x1bca28ac56b0b06)) (q (w 0x2ce42b7826b09ca 0x15ac2c486d1018a 0x31628a84d91006 0x1bd450b84f11199) (w 0x312272c2870962 0x12c407c86f3103e 0x1432062c4e5050e 0x55443f823905aa))))) (q (q (q (q (w 0x56e015815a81f3 0x532272c1550a1d 0x10c438541c18382 0xcb426d450d84d2) (w 0x136e134858b1356 0x42a287c1450931 0xc1228ac309133e 0x25c185451f927a)) (q (w 0x19a41b1897e8617 0x252219ec33d0a4e 0x108c26a452188c2 0x121404585268847) (w 0x9417087c48117 0x32012c2c100ce 0xacc41280631002 0x134c2a3839506b2))) (q (q (w 0xb0449f83b10f52 0xacc1b6841285c3 0x24fc1cb836b06b2 0xdb41ab43598582) (w 0x45c3e44357801a 0x195c17d83830026 0x1f1405280b90562 0x10941ff893f06b2)) (q (w 0xb84217841d06ae 0x9428f44138582 0xb04170841d0826 0xd5c1dc8314804b) (w 0x1f14324854706d6 0xf6c49f80c103a6 0x19da012c2c1004a 0x19a457188670632)))) (q (q (q (w 0x30417a41d3822e 0xf640e9847a85c3 0xc6606089c483a7 0xd5e160811715c6) (w 0x2abc334843d0ced 0x29423c88671106 0x4641ff8395140a 0xddc1b6838303a6)) (q (w 0xf6e01283d906c6 0x49c3eb81c10921 0xddc16083db127a 0xacc0c841c186da) (w 0xddc49e800d0022 0xffc0e0831906da 0x94160893f03a6 0xdb41bb838306c6))) (q (q (w 0xb40a680c08323 0xb623d83ff140a 0x5365a980a50941 0x70616082691532) (w 0x6440a281d3826a 0x5360a682208633 0xfdc11a835708f1 0xd5e1f385a9086a)) (q (w 0x200c23d81170ced 0x11c4598833c87b7 0xfde21a84d6867b 0xf6c1fb833d08f1) (w 0x6340c9814f06ae 0x136428e85130a32 0x1f5c24c8541024e 0xe0c1b183191386))))))) (q (q (q (q (q (q (w 0x64417c836d06ee 0xc6601283d90582 0x1bb411181170cd1 0x143c4ae8490867b) (w 0xd5e16084dd15c2 0x1bbc21e88670e69 0x11e41ff83570e16 0xdb41bb836308f6)) (q (w 0xe0c18c833d0322 0xdaa0c8c02507b2 0xbd218cc397072a 0x9940ab42f5814a) (w 0x19943ca8ad10366 0x1c4417a80d10be2 0x135438b81691612 0xdb418c81910e02))) (q (q (w 0x941f183d906ee 0x19c42e783648367 0x3443a980e5135e 0x6340a78adf1662) (w 0x514287851d022a 0xbe4160839f0366 0x1c041c1866b0db2 0x6441ec8b0907da)) (q (w 0xf8c1bb836d0632 0xbd456841b3804a 0x19ac58486ad00ba 0x6441ec87010706) (w 0xf8c1bb836d0632 0x2a6202ec1b3004a 0xf6426a871705ea 0xb8401283e30582)))) (q (q (q (w 0x2e6443585c88323 0x3042598a6f0352 0xf6426a83e7127e 0x270c5b3802507c6) (w 0x5143eb85410582 0x9960318a388367 0x6cc58442e1862a 0x941f1814516d2)) (q (w 0x2e418a41b38322 0x174132893f017e 0xffc5b942658582 0x2c2426c8265140a) (w 0x1c5c1608b690932 0x6cc0c883d909aa 0x1c5a0c8c02507c6 0x6cc1ec84d50382))) (q (q (w 0x64409a802507c6 0x18a41ac81448323 0x151c1ca87d7104a 0x282c3a741918322) (w 0xe5c1ca882506d6 0xf64380853d0a8e 0x941f181910d5a 0x13540e987168367)) (q (w 0x6cc01283e307b2 0x6e4288887a8367 0x6cc518874e8383 0x64435683d90e02) (w 0x6a20d9c02507c6 0x11a41b088850106 0x209458441d38a06 0x1c3a132c5410afa))))) (q (q (q (q (w 0x74c16682db0d26 0x644356805d127e 0xf8c1ec870101a2 0x217c11f42f5804a) (w 0x2c4459884f1086a 0x1ab438781dd02aa 0x27c2a642f981a2 0x2b141dc83190562)) (q (w 0xbe4246841b009e 0x1c0449f82f504ca 0x64401283e307b2 0x52424c42658366) (w 0x2e340bd42f589c2 0x77406881550d26 0x270c2aa81350e1e 0xf64380805d04ca))) (q (q (w 0x941f181910d5a 0x99616081b305ea 0x136440183ff03bd 0xb0429d853d0922) (w 0x1c5c13287190366 0x941f183d909aa 0x1c3c0ee80b483bf 0x17da05ac0d10d5a)) (q (w 0x2ec0d4865702c2 0xffc1128a050b02 0x136458483191006 0x106c4e78a0b0772) (w 0x77c05a848d1462 0x6cc17a82650e32 0x1c0426a87170322 0xf8c1ec82c1127e)))) (q (q (q (w 0x12943ed40b5804a 0x20c448e87850c46 0xa3420584031662 0x10f403a8b191006) (w 0x74435b40bb81a2 0x10f426e84d90176 0x227c0d78a6a82c3 0x2d20c8c07502aa)) (q (w 0x1e54060416182c2 0xcfc18c8a05014a 0x1d457f87db026a 0x6ce01283d90e0a) (w 0xa340d984c30321 0x64648f88a70e7a 0xb544b3859f01f1 0x282c18c40f990fe))) (q (q (w 0x2bfc246802d0a7a 0x138426f80b50e06 0x3e2016c02507b2 0x11c4309802d0986) (w 0x644237843f12d2 0xffc2058403096a 0x1c1438586ab1006 0x1d401283d902c2)) (q (w 0x137426f84d9016a 0x54426881ce805b 0x102c2b580750412 0x91207cc8030806) (w 0x6ec02541618182 0x1d421f896908e2 0x229c24081b28097 0x54407c804b0492)))))) (q (q (q (q (q (w 0x100c25a825f02c2 0x1c2c40183ff0816 0x1d401283d90e0a 0x137426f84d9016a) (w 0x136405d402d805a 0x1c82025c0b5005a 0x2cc44188785094a 0x10f402580d10bde)) (q (w 0xb605a84dd005a 0x2cc441886f90dad 0x1434056843d01a2 0x294502821b02d2) (w 0xf6428782090f2a 0x12442a380b5004a 0xb040168499026a 0x5ec5c684aa8097))) (q (q (w 0x1c0c26180bb82aa 0x12c14980f98d56 0x273c24c8489026a 0xf64160802d0922) (w 0xb605a805d004a 0x8f402d853501dd 0x12e068817b15be 0x161c12681b70409)) (q (w 0x20e4581840b0b16 0xb341e28abb151e 0x1d4029805b05fe 0x3be0b6815301a2) (w 0x2ec38d87210096 0x88c05a805d0582 0xef455d404b81a2 0x21242ae80010f4e)))) (q (q (q (w 0x1abc35b80e1135e 0x2d41cf804b0232 0x174068822300ea 0xef41b2404b8582) (w 0x3943b2855d0ce2 0x46435780e1135e 0x88c0678075073e 0x5cc0cf40bb81a2)) (q (w 0x27dc02b89af01ca 0x2e9c06880750232 0x33c05d84c30e36 0xb041cf80d10096) (w 0x88c03a80b500ba 0x15b40f187208097 0x210c11e83910946 0x14c4295853301a2))) (q (q (w 0x2a9c24884d9099a 0x12c29985310912 0x12e11180b50582 0x2cac42184710779) (w 0x344598823d0a6a 0x2dac28885b280af 0x3bc35c82170ac6 0x2ee26c805701a2)) (q (w 0x2ec38d81550d61 0x41a05dc4d900ae 0x150427080bb019e 0x270c5b487d70932) (w 0xb0449f804b026a 0x88c01680b500ba 0x25040a780568097 0x273c0b8819909b2))))) (q (q (q (q (w 0xb041cf804b1462 0x88c01680b500ba 0x122409a80f88097 0xb0424889cf0932) (w 0x941ec804b00ba 0x2ee29d894c80af 0x2b3c0f8805b05e5 0x3e40bc817b0a66)) (q (w 0x11a405d87d7026a 0x130c43389490a06 0x1aac160870302aa 0x158c26c856f09be) (w 0x214c385805709c2 0xb4386870500ba 0x12c01283d900ea 0x21f44a4405b927e))) (q (q (w 0x1234506855509fa 0x137c270856300b6 0x24fc025870d00ae 0x12e016802507b2) (w 0x15e09a855d0289 0x16e28184690175 0x12642a081c11292 0x15c4e18b690fae)) (q (w 0x1c34429870b0ac6 0xb401283d9127e 0x33e160804b16ce 0x12c5b3893f0ac5) (w 0x49a02dc05b0582 0x2da424c805b0382 0x2d9c2b185410a76 0x16e49f82c10096)))) (q (q (q (w 0x15c39082670675 0x1d8410d86150496 0x1d43ca80a7015a 0x5141048135091a) (w 0x29457b83ff01a2 0x16c09a81450f2a 0x33c111804b0582 0x11cc0ea83da80b7)) (q (w 0x2a3c1e082cd077a 0x2d402e85870a5a 0x66424c84d901a2 0xb439a82c1073e) (w 0x17602580cf0446 0x1994268826d02ad 0x2bdc05280c101c6 0x34426c805d07fe))) (q (q (w 0x1cd439687230932 0xe7c246805b0332 0x12c0b4802d0582 0xd6202dc0cf0446) (w 0x99c4d2405d872a 0xffc30a80570e42 0x92c0a78941140a 0x29b42fe821b039a)) (q (w 0x1e5405280a7015a 0x66409a822300ea 0x174104839f005a 0x12c31487d7028a) (w 0x33c068805b104a 0x10744358126805b 0x12e2a08375085e 0x2ea02bc9fd06e9)))))))) (q (q (q (q (q (q (w 0x16e17589b30a06 0x17653985630e65 0xbd41f18715127e 0xf641f387090582) (w 0x9ea05ac025005a 0x70400640cf8182 0x1ccc067824705c2 0x2400180b514e6)) (q (w 0x1c241f18715127e 0x941ec83e7005a 0xb0424c8b691386 0x196a001c7d70a82) (w 0x1ccc02d81c103a6 0x15043848a7300ba 0x270c17a83d9127e 0xc24c8b691462))) (q (q (w 0xf8c1f3802d0e2a 0xe3eb82c1004a 0x2d42d587b30e65 0x15041ec87091386) (w 0x126428c851306c6 0xb438a8673022e 0xc1c183e307ce 0xe01282c10fae)) (q (w 0x7a41b082dd02c9 0xeb450680830a36 0x1244412877b0cb6 0xdd4282886700ba) (w 0xbd40018145127e 0x1c2453987330582 0xf9c1f1871507b2 0x2bda004c02d004a)))) (q (q (q (w 0x304004853b0096 0x1ccc16082f5127e 0x1c541ec870914e6 0xb401283e707c6) (w 0x5544a0871e8013 0x2104339404b829e 0x51435a80090706 0xf6438480d10006)) (q (w 0xb41f183e70e2a 0x8ac2cc4003804a 0x2ed41394009940a 0x10c4004405b8b22) (w 0x2b8424885410a8e 0xb04001873109ba 0xe01283e7005a 0xb0424c84d916e5))) (q (q (w 0xb4218873107fe 0x26001802507ce 0x1cc4004813513d9 0xf9c01683ff0862) (w 0x20ba004c003004a 0x86c0a6852f0a8e 0xc13480030582 0x137447f849080bb)) (q (w 0xb4160805d0e62 0x24001802507ce 0x1d4c3844003826a 0x941f3802d07b2) (w 0xc3eb8af7014a 0x1c5408c80090582 0x941f383e3005a 0x2604183608007))))) (q (q (q (q (w 0x287a012c26f053d 0x524116402d8b7e 0x20e21c80f680bb 0x16d205ac5c106a1) (w 0x97c3a440cf8a9e 0x3be130820a81c7 0x1cf207cca570d6d 0x1aa4355815b0552)) (q (w 0x90a083c59d0006 0x2b9c297825f0e8e 0x1d8c17441178b42 0xc9408b889f050e) (w 0x1374352811911b6 0xc35480f9123e 0x171422a8a00822f 0x41c07c81170d5a))) (q (q (w 0x280c40986b681f3 0xc35480f90d72 0x155c22981e6820f 0xc33d85db0b72) (w 0x16fc2298a00822f 0x41c35680f90d72 0x7452e86b4824f 0x41c35681270d56)) (q (w 0xc35480f90d72 0xc40986a881f3 0x49e0d687d4820f 0x56c00e81070d59) (w 0x1aa401b86b50d56 0x2a6c318414d8006 0x1efc3fd87dd0a22 0x12bc50b81e50cf6)))) (q (q (q (w 0x1abc24687f7029a 0x1ab408386b701f2 0x3e4357814d03b6 0x41e16f834081f3) (w 0x12343fb87dd0c61 0xff458b4107820e 0x91c1ea854b070e 0x1adc2048253091e)) (q (w 0x76c0f286ad020e 0x19ec50b84af05be 0x156424680f9086a 0x41e00186a9006e) (w 0x28fa0a6c3430a6d 0x1ab421a815186fe 0xf7400186a90812 0x1aa407c84090d5a))) (q (q (w 0xfac22241538006 0xc1c18483270c66 0xeec358899d0bf2 0x25c400186a911e2) (w 0x54c2c58803036e 0x41c35780f90ad6 0x12b4063842c820f 0x15042a18579104a)) (q (w 0x27fc2cc86ad0a72 0x1a9433d86b109ba 0x41c35b80f9086a 0x1714500415384be) (w 0x464154829e82af 0x10d40a981570d5a 0x41c35b859d01f2 0x54e1bf8b2e820f)))))) (q (q (q (q (q (w 0x5fa0abc92b0925 0x10d433d80cf00b2 0x24e2067c6b901f2 0x9c18083050f9a) (w 0xb141cc8547092a 0x1e3415940278cf6 0x10d433d839b004e 0xb2c13d402781f2)) (q (w 0x9c02682c50296 0x1ae42ab80f9086a 0x1adc41b8161820e 0x18bc12380030d52) (w 0x1d9c2ab804d01ae 0x3e421a86b9004e 0x5820b2c55b020e 0x45c35681190e76))) (q (q (w 0x156c063824702ca 0x35c31780030d52 0x10d4013804d0ece 0x41c35c855701f2) (w 0x9c06786b4804f 0x280c35b4027820e 0x1ae4067c3eb009b 0x1ab408380030d52)) (q (w 0x242a08bc02707ba 0x265c4f388890a2a 0x1a94358879b0d6e 0xc35486b9086a) (w 0x45c1a1846f02c3 0x4641dd8015058a 0x9c1ee86ad020e 0xcac317401581f2)))) (q (q (q (w 0x28c49880a9015e 0x1ac4176888914f6 0xeec00186a90d4a 0x2a436a804c8153) (w 0xc35486b908de 0xf7435681070232 0x2222026c0f9004e 0x13423d8401080e)) (q (w 0xeec07c86a50d62 0x41c1ee86ad0232 0x5401380030d52 0x1ae41a180ce802b) (w 0x1ab408380030d52 0x5407c802707ba 0x5bc36a83ea802b 0x7435684090712))) (q (q (w 0x1aac00186a902b6 0x74356843b086e 0x1aa400a86ab01f2 0x10d42c240278006) (w 0x164356804d823e 0xc2ed80270d6a 0x8b200ac0f9002a 0xf43b040278296)) (q (w 0x20402840598ff2 0xeac1918a7a80a3 0xaac1b386608103 0x8ec0f5803d00da) (w 0x28c15487f10fa6 0x14d404080b10742 0x1aac1b1843f11fa 0x26a423d88db08ee))))) (q (q (w 0x167400a83ff0d62 0xf600186a90232 0xffc23b82c502c1 0x96c224406d802a) (w 0x18bc05480330612 0x11dc35280a300da 0x2bc355801507fe 0xd0c04080030d52)) (w 0x1ac408c802108ee 0x1aa401e801507fe 0x541ff82a70006 0x7b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,25389877416323669033009156),(1,213),(3,119860593524869),(4,8781650092566125265071),(6,119860593524871),(8,119860593524883),(9,657604719426961424),(10,14765326376),(13,382835106726879237),(14,123703179010133),(16,53332488675413),(18,14905541237436584525856),(19,846774596413726772),(21,16979255381),(22,140202833731774),(23,9187469458837174001826),(24,8523726907),(27,2040039),(29,1013430876867526816),(30,92365486719016),(31,77077212084472447358869556),(33,8523377665533124206727),(35,140202833780944),(37,1148554252474720295),(38,16711950431),(39,17114652807),(40,7637843850511506276487),(42,68010268689594547740885152),(43,9445881505701604638772),(44,4161183751),(45,626468994656157425334517776436),(46,846774598091571252),(47,15503908903),(55,1013431426018877493),(57,1062970472298815621),(58,67),(59,7674638256168252833927),(61,140204444344510),(64,32039928803547739469381652),(65,572025878663094304),(66,116556286443604),(67,1013431976714764433),(68,1013431976714739857),(69,633897239502416522232036728969),(70,68176902283348),(71,7674638250120938897544),(75,213862125658156),(76,6980034645),(78,1148557008704159797),(79,12013690932),(80,122610378350624),(81,14429610036),(85,140203236311079),(89,46733271146501),(90,139104932823208),(91,37782842842948655171092521),(93,1148548762098712766),(94,10000310324),(96,14295408692),(97,38388006936211196383404064),(98,954832948380508244),(101,999903580948439182),(105,77078282337941328869294242),(106,262469584678925240280568446980),(113,12684271669),(117,418881500093194260),(119,3959857172),(120,137454054760658),(121,9224371956932157210771),(123,563003286044237856),(125,139102449033303),(128,9445881522747592065110),(130,1153060609673781417),(133,68726725238869),(134,37782842964560689389445152),(135,68723033874464),(136,12684992564),(146,139103723774005),(147,32988906004525),(148,95119098552372),(149,136903760986196),(151,136901614182452),(152,9408979005958091751510),(153,17114325155),(157,14314912119469337903108),(158,1747425245675167748),(159,846777896962129972),(160,9335065932723589333078),(161,16711950505),(162,11342749748),(164,11611185204),(165,11074052148),(166,8275532635339742362051384898502700),(168,123709958095064),(169,15101296855),(171,1062973770095018118),(172,828760198978109492),(173,8322211925),(177,95668787273862),(179,9408852910117939150934),(181,34088887427113),(191,9187451418594301968424),(192,1148556451766411303),(193,8302025743848871051400),(195,69826371182633),(196,1108007568621101203),(203,2150190453584585924434242635489284),(204,139649050722388),(205,37480611392548597437677612),(206,1153061158020030629),(208,123709555384467),(209,11207893011),(210,69827377405984),(211,1148557005885292597),(212,102266259734690),(216,68727664525357),(220,1153061708849963198),(221,3557031941),(222,140753461969069),(223,14905541226988136923168),(225,1153035866635477154),(226,3557138452),(228,309514329667076999896671682592),(229,67103352950395508716527657),(233,77078097735379410222416034),(235,59928014585860),(249,15503564852),(251,32038674262801896899411984),(252,140204713124047),(256,102266460979345),(258,262463237744544753136515039236),(262,25692699171557777468342276),(264,138552828133500),(265,12550823988),(266,846777896961998900),(268,2576175536713659888931101622157374),(271,140202833830033),(273,16980287575),(275,12396648917279309037584),(276,1013429224444977192),(278,846774597487591476),(279,846777896022474804),(280,12685107252),(281,12416516149),(282,16644513845),(288,67103352950418050382856232),(289,16980090932),(296,262474118076930293647676858374),(297,6198669009303070220328),(299,112710680453255),(300,12684009508),(301,1842018981268070406),(312,103915527094324),(313,1139514621251829812),(314,140754468593833),(315,1022420481855488052),(316,1148557007630123060),(317,882806693041438772),(318,118761551708293),(321,140204712501300),(328,8302030241950000758918),(329,8523620439),(338,80273342496835),(342,140204712976574),(343,887298196832829572),(344,896305396087570564),(345,950348591616016516),(346,124804368744580),(348,178125984538628),(351,1148557009174118615),(355,123709353992340),(356,119860593467525),(360,1071986469190164532),(363,1139534415548506272),(370,1148544913740849359),(371,101167016222772),(372,6510067760),(376,68175560081475),(378,13154754612),(389,3910993494594889752580),(390,1787965339506835479),(391,15053020595190753755202),(392,923326993851793540),(393,17114832948),(394,932334193106534532),(397,986377388634980484),(398,69825297104934),(399,119860593524899),(407,68726724927524),(408,123709488275508),(410,77380661420849021664755887),(412,9445881518898629935266),(418,69827377635407),(421,38387453479846891496267846),(423,968383332164452484),(425,9445804942310728138925),(426,1139547609687719989),(429,1148515222631358516),(430,887303695867617333),(431,139102718173331),(436,490936894839160848),(439,9408839381174766108724),(442,1148513574035144756),(444,1112492474402766900),(453,103366442246196),(454,50583239294995),(455,8214690355266556165292224770646037),(456,53332421566486),(462,139100570148916),(465,140204712845519),(466,20771337580031890126993015319470374932),(474,1148557008703864884),(475,1148541614467727558),(476,15167692852),(479,9371959417022582866041),(481,9482766002593492795444),(483,1013427578130948217),(484,1121517267924459716),(485,68010121097625910757654649),(486,999917878962077846),(488,9408947486809692553366),(489,140202229817479),(495,15168020532),(501,68725986992208),(503,68725852823612),(504,954845043612090420),(505,2150173131189781296628164591108116),(508,8486515701484524347494),(509,5839044670),(519,38387305779774817938227237),(520,1139534415615606868),(522,140754468503740),(525,1892557),(528,140751448416401),(529,1139532216122646624),(537,1139532215988371540),(544,140752589643984),(550,66498890031623878579757190),(551,29140413915141),(555,77380587633839737316589620),(556,1842018981268160520),(561,14765695123),(565,1040455223410819208),(570,15503892517),(575,139103657795686),(577,68725584355413),(581,14765711573),(587,140203236532443),(591,490925348289355796),(595,3837386691975785865248),(600,117661972291668),(601,102815344263220),(602,69827377856572),(605,130857387475110),(607,17114800312),(610,8388976657),(611,8389091360),(615,428359293447726618612752400430),(618,139103255052384),(621,1639378992027312172),(626,468430990793490473),(628,1153061707440644256),(629,17114800343),(630,46732801359908),(631,9445872489157440684194),(635,5704736821),(636,1648378493358686257),(637,127008694264004),(639,1842040974185308206),(645,1153061707439792191),(656,9408843897970345214038),(657,138555176222816),(658,1139533865390080096),(667,1010196854899825853960200667180),(671,999917878962077875),(686,8389042212),(687,2150190453584585937947240675246101),(689,140200551743650),(698,2535563669437339004807913134211116),(715,9335092953771664892092),(722,572024229395554366),(727,1153061708313116862),(728,123709488226454),(734,9187491980130288386132),(742,1751936540138848260),(745,1153061709319823535),(746,1751958533056086060),(747,1823994134176776196),(748,1017903684128817244),(750,19948751844240868136501252),(752,468430992672604201),(755,7822068075424689848361),(760,459414994304696340),(762,88253540411941717050294276),(763,1108012517094187174),(765,269902968640626434002379194434),(766,3557081110),(768,1819512527466643500),(769,1842030525603495980),(770,53330340814865),(771,1117015317564457080),(772,80273342496875),(774,3318085),(775,88255421988844984502124548),(776,16980435108),(778,16912310364),(779,2072739),(780,8523395679381877678133),(781,14942340130748496445506),(782,68723637919785),(783,139103657705574),(784,3318097),(785,69827377619015),(786,1062973771504853198),(787,3318111),(789,140754602959068),(790,29139809861637),(792,981897982156013608),(794,29140078297108),(795,8389484597),(796,954843394345042004),(797,1134987379439861884),(799,1143994578694602878),(801,963850593599782998),(806,123709890871459),(808,1035908187637710950),(810,53330475081745),(811,1008886589873487968),(813,1117012568181407864),(815,16980435149),(818,4026966036),(822,56630687809577),(823,69825901289513),(824,5838544903),(828,121510330744965),(832,15101255815),(834,252559717614711136174987067396),(837,4161085457),(841,544992184458616854),(843,68725986992181),(844,1148555359436914878),(862,544992182982221832),(868,32038969451239472898433028),(873,382843355748802580),(874,68725181653069),(877,218257487486980),(878,495453140528414761),(879,1117016417478754424),(880,982955826473932651420346269719),(883,1116972980930379896),(899,563003284902903825),(905,279256165802909733),(915,57181517570055),(917,53330475032593),(919,12913288357932669026375),(923,15503188055),(925,46732801212438),(928,563009333223923780),(930,16980336855),(931,46733271146546),(932,5704745013),(933,140202833797283),(936,544994385696464934),(937,5838733332),(941,51682885386247),(943,11207614486),(944,4161183766),(948,140204444410069),(951,1130530511204114494),(952,130306355986516),(954,1108005919353659542),(958,9445881510652762488994),(959,16980394180),(961,127008023158934),(964,139102651064525),(966,122060287959175),(968,1148557008301686972),(970,3557064724),(971,140754468700348),(972,262470492037476332793191841836),(977,1139540463332327612),(980,120960776315013),(981,16711950551),(982,140754468577468),(984,1108004270019068039),(989,139104194666704),(990,1071983720075550886),(991,1153060607593136290),(992,8523137046),(993,414377898989232148),(995,15167946861),(997,69827377725500),(998,15168315597),(999,130855844028592),(1000,1076474122878681250),(1001,8523235366),(1002,4026966052),(1003,15168348324),(1006,15503909071),(1007,1153061706232332450),(1010,9445881522749001547998),(1012,2150190453584290749503065928286212),(1014,69822545518633),(1015,8338811095571346759765),(1016,8523218976),(1017,1126021967399051474),(1021,139100905914530),(1022,572014334193483817),(1023,3911115110478942609412),(1025,69827377856604),(1026,8523259942),(1028,9445881521099734106327),(1029,12818202662),(1031,4161232934),(1032,6510329948),(1034,1148557008301646014),(1036,9076816018191838306482),(1037,16711950520),(1038,6510067772),(1039,68725986803765),(1041,68723637919776),(1042,1851597),(1043,68725651447861),(1044,11207688214),(1046,6308945990),(1049,130300517498972),(1051,8389304373),(1054,47833453740054),(1055,124259109470341),(1058,5839167558),(1061,1153045214095073300),(1062,563017029335531597),(1064,81919790981188),(1066,5704687652),(1067,563009331076177940),(1069,1783483730447679532),(1070,495453140528119846),(1073,563000536661000252),(1074,141303955308668),(1075,17114554581),(1078,1842030525804879918),(1082,5838979110),(1083,563003286044188704),(1086,1148553160883396798),(1087,2751725575),(1090,1148553160883421371),(1092,311992929939422362203222278210),(1093,4026867729),(1096,936844940499099784),(1098,9445746397715198877729),(1099,140754200477921),(1105,495453140528185385),(1106,9445872500154570481824),(1112,123709823836305),(1113,140754468946108),(1118,53332152754193),(1122,1071978770998018193),(1124,1139534415213011092),(1126,69827377872958),(1127,140754200305848),(1128,1040455223477338247),(1129,77380661402821425928437922),(1131,77380661402821424854696098),(1132,1144034165945630846),(1134,140204712845502),(1135,9445881522747390746814),(1137,8523227183),(1139,1004420928631717972),(1140,200118431686700),(1141,8389484636),(1142,139102651064468),(1143,118761685901447),(1144,8389361723),(1145,9408965508355497582782),(1146,9150521906049252991096),(1147,1117010915222388856),(1148,69827176046639),(1149,8781650092566125265031),(1153,127008492937429),(1156,1148557008100319422),(1157,68725584339012),(1159,68725651152941),(1161,46731995906053),(1163,1135029716073300092),(1164,1148544913673683120),(1167,8523595835),(1169,17114652887),(1170,12684083232),(1171,572024229395554336),(1172,69827377455136),(1173,108312969494662),(1174,468396903785209861),(1175,1116968032187777040),(1178,1013428127954141332),(1179,15101239444),(1180,981902929958592674),(1181,140204444491992),(1182,14631444613),(1183,1745059),(1184,17114652838),(1185,1819512527466668073),(1186,69822209974304),(1188,981902380337037398),(1189,17114833084),(1191,1139547059999326328),(1192,9335115471767049961634),(1195,136354073288824),(1197,140754468438203),(1199,119860593467557),(1200,123314344747336099095494722),(1201,77380661402830224773333190),(1205,1121517267924459668),(1206,8523287566048020906046),(1207,9076798001593969721479),(1210,123709555261636),(1216,972891882479747205),(1217,68722698330144),(1219,1108004270019068111),(1222,118761216065669),(1225,936844940499099788),(1226,1153061709118619823),(1227,563003285440143392),(1228,17114800344),(1230,4021867631414518071340),(1233,6912622639),(1235,42374132388109497791028127430919815206),(1238,6510051376),(1240,1153045214162182304),(1241,1035950524204638342),(1242,15101255893),(1243,882795695307456572),(1244,13758922916),(1245,140751448678576),(1246,2804215871770080878596),(1248,7674638263316085088392),(1257,123709823819924),(1260,139104933036216),(1266,563003285842878496),(1267,68725651120160),(1268,16980385968),(1269,1153045214564901024),(1273,1013429777355882700),(1274,68725986992195),(1275,6509740052),(1278,140754602934447),(1281,17114833116),(1283,10000015382),(1284,15503843494),(1286,140203236540623),(1288,1153061709118496990),(1291,15973802199),(1292,9335034403677772824780),(1293,140754468946140),(1300,1139548160517439581),(1301,1153061708313141438),(1306,37782843009597785174949905),(1311,1013431976714764496),(1313,140204713099439),(1314,8523317296),(1316,17181909207),(1319,29140078370836),(1323,8523849822),(1324,1013431976446263501),(1326,17114800353),(1327,8523259926),(1329,8523538485),(1330,16980582615),(1331,16980394148),(1332,562979093835259945),(1333,3837197513300155637798),(1334,5838979125),(1337,69827377766487),(1338,1153045214564909264),(1340,923334691372802184),(1343,140754468946125),(1350,8818579613909079687364),(1354,1153058410315129045),(1356,107760528564244),(1357,139104060399804),(1359,139103254085719),(1360,563003285440069692),(1368,123706870472837),(1369,6308946005),(1371,14430150804),(1374,16711868600),(1375,631423777755100336306609701014),(1378,17114652870),(1379,69825498636373),(1382,4094124070),(1383,57181517258799),(1389,1148538315932745878),(1391,5838782483),(1392,16980148388),(1400,9999712309),(1404,69827377725493),(1405,1157562007659970644),(1406,252559716987521837668862312452),(1407,963887429252333654),(1412,1008926177124515936),(1413,140754468847821),(1414,262474421489161483201370275844),(1415,1819512527600820256),(1417,495453140527947798),(1418,140204713099426),(1424,56629010014249),(1425,56628405936150),(1429,68726725247027),(1432,6308945958),(1434,1153061709118496958),(1436,8523825262),(1437,1040491),(1438,1824004582758588422),(1439,477429394961874964),(1446,2535563672762512274618840083185730),(1447,77380661294670157846200361),(1448,222108462866476),(1452,1035947774888738918),(1455,1819512526795538464),(1460,1679524),(1463,436900846203306001),(1464,9408956494009484279928),(1469,68726724927508),(1473,8389042196),(1475,2535563671855448907461402672087084),(1476,9372080965826292457557),(1480,5839167541),(1488,1144032512986611838),(1493,130857387548838),(1494,1153061709319610556),(1502,1342316552),(1503,2751627281),(1504,262463237855265752722788368388),(1507,69825901010985),(1512,1153060607928680610),(1513,16980222097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577582 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ec1a180b10101 0x541ff86b10232 0x204401e80030d52 0x8b201ec01507fe) (w 0x13452b406d90a2 0x7411486b502fe 0x1ab400186a902b6 0x1eac123404d807a)) (q (w 0x134355803d0d5a 0x10a420c86308153 0x33e01e86ad002a 0x1aac1ee80d70481) (w 0xb9c01e86ad009a 0x24e42d884510a7e 0x2a42148419019e 0x1aac1ee80150cf6))) (q (q (w 0x13601e86ad009a 0x1aa421582530d6d 0x1ab400a83ff0006 0x1fea00ac04d007a) (w 0xddc27187ad066a 0x136052822c807b 0x2d62054c40f10a9 0xd2a067c65b006e)) (q (w 0x3e61a284f30886 0x41e06480cd0b99 0x45e37f802b0e19 0x58600382c91371) (w 0xbdc21a85070011 0x158423b8a1905de 0x14e42bc81a9057a 0x22cc4ad841507fe)))) (q (q (q (w 0x1a340a485c1016a 0x1652004c1690232 0x13742e084930a82 0x233a0b6c24302cb) (w 0x5be2e181690466 0x2d40a0837100b5 0x5bc34684dd02ca 0x256c3e8417182d2)) (q (w 0xdc402d819d0f76 0x2d40a0816f02e2 0x1704346859d09ba 0x1c3202dc03702d2) (w 0x16e2e0805b0202 0x16c080c1430029 0x506119856680b7 0x59420a819d06b9))) (q (q (w 0x97c2e080371296 0x10c41aa416582d2 0x5be0b480b10de2 0x5c60b781650441) (w 0xffc1d787c30de1 0x4d426e80b50932 0x5040b2816f02e2 0x5b405ac1690b82)) (q (w 0xc12180088283 0x50405a805b0e02 0x16e0a280148013 0x414533895f0921) (w 0x13742e085410af2 0x14ec0c289d8816b 0xccc57084911376 0x41626e85c1066e))))) (q (q (q (q (w 0x41413a841f1291 0x542e080b51436 0x20944a440098012 0x286c2a0857905ae) (w 0x2d608f85c50856 0x9427f88f91289 0x1c1c041861b061e 0xbf2012c56b0236)) (q (w 0x64c00a4083927a 0x5064268574820b 0x22441ad89c106e9 0x59600186fa828b) (w 0x1b220b6c18f0029 0x20f20b7c2850502 0x12dc25c82cd029e 0xb34055417181a2))) (q (q (w 0x2ec13f83fb047e 0x155427e80d102e2 0x15dc2ab88088157 0x101420682188177) (w 0x5ce1f181a082e3 0x19a4339801d0ccd 0x5fe08c866a82f7 0x1dfa0c2c4310865)) (q (w 0x55e15a84dd02ae 0x63e2258451063d 0x646157893f078d 0x5544cc87c10c7d) (w 0x1a6c01b83e90ca2 0x5432180d10322 0x1f1c4014191855e 0x64c1ff8a3e8327)))) (q (q (q (w 0x18ec0c7874b0c7e 0xf741bf8617057a 0x63e157892b056a 0x6420c9c93f055d) (w 0x18e400e869b0286 0xabc0c786430326 0x3de1f780f68287 0x18e420487c70e81)) (q (w 0x50c32b82b7127e 0xad44958a670c76 0x97c0264143855e 0x1362048aa10756) (w 0xbc20abc1570c75 0x56c046418f82b6 0x30606083f0811b 0x5fa0b3c45302cd))) (q (q (w 0x47412b417f822a 0x64e32682908323 0xce2044c4250111 0x13244ce419d8aae) (w 0x686241815a833f 0xfa0c1c93f0305 0xe14045403f801e 0x3e616780f88117)) (q (w 0x5200dc0af0035 0x4a400a41b383fe 0x6de10180148253 0x520e0c1fb0029) (w 0x18c00a406980d2 0x5760ae801480c7 0x520afc15f0029 0x19c00a4147828e)))))) (q (q (q (q (q (w 0x4be097801480cf 0x520c5c18b0029 0x5a40b14015831a 0x6360b4824682c7) (w 0x8ca035c16900d5 0x1bc1d8416982d2 0x58a037c93507ae 0x156425e84b703ca)) (q (w 0x1fba0e6c2b1056a 0xf744ba41cf8ad6 0x55c15a81ce83a3 0x50c15881d11612) (w 0x18e418883150636 0x136459541cf8006 0x31c0aa823d0922 0x18fc2ab846707aa))) (q (q (w 0x7445848409039e 0x73432880030c72 0xacc1588143056a 0x55c18a831b0622) (w 0x73e02d8494839b 0x55c15a81430d2e 0x136409a832e83a3 0x74431c8625092a)) (q (w 0x73c0ab83150636 0x18e20e8c2b50286 0x74432b806f106e 0x50c15a81cd039e) (w 0x1be18a82b302ae 0x22420e6c0030c71 0x7840b141d1823a 0x2b14401863e83ab)))) (q (q (q (w 0x55c0588a9883b7 0x2be431f41dd8286 0xf241ff81570ed2 0x77e0ee86390286) (w 0x6fa0eec1dd0399 0x22a0dfc115098a 0x2a3417d806b1366 0xdfc1f4812f060a)) (q (w 0xdc0ee81431036 0x22e1dd806b8b8e 0x4bc086c1190219 0x195c149863f097e) (w 0x55c30482a50116 0x29cc31f408b83ba 0x18e40ab83e71332 0x1ac32b408b8116))) (q (q (w 0x1ae37383bb0116 0x50c037812d0929 0x1ac321808b856a 0x18fc2ab83d080d7) (w 0x9fc07280c7050e 0x2cf44a181ce83c3 0x39c13183310c72 0x182415282a1053e)) (q (w 0x55c0ee82b50286 0x78e0f0823f019a 0x73a0f2c2b50f79 0x79432881e782aa) (w 0xad40a188cd09e2 0x53c0f0815703ba 0x50c0f341e183c6 0x7960f181dd056a))))) (q (q (q (q (w 0x13042d781330561 0x114c0f2865109fa 0x78431f85570b7e 0x4ce0f1814f056a) (w 0xc120f0c8f903ed 0x14c0a1837f07ba 0x1a418241338266 0x19442df863f0396)) (q (w 0x50c27d83dd13d6 0x4c1c2806b0226 0x4e0998455022a 0x11ec1a183ef0391) (w 0xac40ed413388ee 0x130c09684d90ca2 0x50c0e784950922 0x102404c81dd056a))) (q (q (w 0x190c035801d0cae 0x734045c1570116 0x55e29a820c825b 0x7261d483290571) (w 0x72e59e838d0bad 0x7361ea82ef079d 0x124c15e853b0c0e 0x126416288f70932)) (q (w 0x6cc0e081a883b7 0xeec092861e83c7 0x79e33c87a883cb 0x1bca0b4c1691579) (w 0x7a605280b1156e 0x13c4299880b11e5 0x7de0aa88a30bc2 0x7ee2468147107d)))) (q (q (q (w 0x1e341e680d70cad 0x283443e8b0883ff 0x1c3c24684fd16d2 0x5f40bb84c3026a) (w 0x5f64a0870e82ef 0x7c44a18b51101d 0x53c0aa817c8407 0x82e295858882fb)) (q (w 0x83614484f51199 0x1c5c26a868f04f1 0x9cc1998334842f 0x15dc2718bad0b26) (w 0x9fc590870e8433 0x135422e88df1422 0x29fc58442258aee 0xe8c2bb8217044a))) (q (q (w 0x2c5210bc71709aa 0x1c5c26a85570d1e 0x8a649e8980844b 0x1140d481290209) (w 0x57c2fb404582ba 0x5760aa885c8253 0x57e213841713e5 0x14a2115c3a31406)) (q (w 0x1262119c4e10366 0x6f4069423b80b6 0x8f627e80d39232 0x4b2022c0450315) (w 0x1e008800d000e 0x3c002800b03b9 0x9a42048132801b 0x4ce31a81968023))))))) (q (q (q (q (q (q (w 0x13dc39d81bb1346 0x1d400887210162 0x2bc0eb40118412 0x23ca057c90b0216) (w 0x15040ce85630a22 0x119c0e7823b05ea 0x8e41b48b2a8217 0xa1415081ef038e)) (q (w 0x11ec1a185370c06 0x27d423b899713ce 0x71e20488eb11e2 0x1574411810f0615) (w 0x77623f872083af 0x1a0f7c0b50421 0x1f400342418372 0x140058012848b))) (q (q (w 0x15a426d4013801e 0x13c447942478c8e 0x1d1401e80068493 0x155c2bb85b70746) (w 0x384083813a807b 0x82408c80b10376 0xc34070413b80ea 0xf438b424b80ea)) (q (w 0x4ee006813b106e 0x1b4c20681b51379 0x209c5bd80b30442 0xea059c0b104d2) (w 0x16fc53a403b86fe 0x9361ee845306fe 0xf437e413b8276 0xc2a129c00d04d2)))) (q (q (q (w 0x4644d6829f035a 0x1bdc10d821d003e 0x4ec37982530412 0x16fc119819c8277) (w 0x3409d821b86fe 0x9a44a582108277 0x1c5a129c74904be 0x94a059c4d50166)) (q (w 0x1f41e5413b8276 0x48404a809300e2 0x340d3894a812b 0x7c08c81d68243) (w 0x48437e855d1706 0x10420d3c6f70de6 0x75e50187bb0a06 0x2da43ef8441000d))) (q (q (w 0xdfc006855d026a 0x8cc0eb86fd0b7e 0x4ec0d3837f0b7e 0x2040578888801b) (w 0x21dc1a186d513ce 0x22c06c81cc815f 0x152c04f81cf0772 0xf7c0e9413b8a92)) (q (w 0xbdc2a38007034f 0x3641e983d515b6 0x2be05783ea839f 0x2b6c2a381a71611) (w 0x7fc06c82f707aa 0xb14051834f00de 0x16c5b484670216 0x132037c68f0aae))))) (q (q (q (q (w 0x16c085813b056e 0x106402a404d8aae 0x1a404381230606 0x4e1ee80130702) (w 0x124c15b854900d9 0x1b626c80558932 0xb14045834f039d 0x2da448b80a30216)) (q (w 0x21e2ab859d00b6 0x21c233804d00dd 0x22a026c00d0626 0x1be00780050016) (w 0x1bc10d404d809a 0x1024010404d809a 0x26da043c70f0e06 0x71a09dc863056e))) (q (q (w 0x18f422341a78232 0x68416982cf04b6 0x1c045598845167e 0x1d404381a70e22) (w 0x3418982110b3a 0x59c02b404d809a 0x16fc02d823316d2 0x1bc026801d06fe)) (q (w 0x140c47d404d801a 0x36456d82f7000e 0xb140a1834f07a6 0x28c02d810b16d2) (w 0x34344859d11ce 0x53c00a4087809a 0x12cc00081e315be 0x2940298671002e)))) (q (q (q (w 0x1a2402d80e101ca 0x608c80d10da2 0x1a24119845b00ad 0x437985bf06fe) (w 0x3402680870de2 0x3622e80068003 0x1a2200bc25f00d9 0x13bc003404d80de)) (q (w 0x1b6125885a80af 0x2037c5b70175 0xb6c29040879246 0x16dc3f28b0b013a) (w 0x13f42aa815b0422 0x1a5c059409d8002 0x1a043c087013a 0x150411e82e506f6))) (q (q (w 0x125c2df84531422 0x6f42b185aa813b 0x13f42aa837f047a 0x13400080870b7e) (w 0x2ce109813e810f 0xdd205dc55512c5 0x155424681f30252 0x21c000804d01b3)) (q (w 0x62c36d875e8253 0xa1414081eb10b6 0x46440f89ad021e 0x2e0c09a801f046a) (w 0x1bc37e82690aba 0x1bcc36886f70ab6 0x1be00084fd0252 0x29c2fe875b0d09)))))) (q (q (q (q (q (w 0x3445368435015a 0x1bc410480ab0be2 0x4a4368849b00de 0x78c1a9406f8002) (w 0x116c442877d0176 0x16fc24b84fd0aaa 0x364026800100de 0x7da000c04d0002)) (q (w 0xf3c1e68543059a 0x9fc124406f8aae 0x2ee0aa823f1626 0x2ec1668543076d) (w 0x1bc06384530d26 0x44402e406f88a6 0x2ee109881880bb 0x1be26183dd00dd))) (q (q (w 0x22941bf81670909 0x17a430740d98b72 0x376496810701ba 0x1a083c2370dc1) (w 0x4c4108410f96d2 0x130c491870e8223 0x4c646e87208253 0x1b20a1c8dd0e51)) (q (w 0x40588119149e 0x9fc0a182850502 0x130c491813080db 0x86400641318002) (w 0x155c2db89090746 0x604535819a801b 0x4c4036800d135a 0x413f804d0286)))) (q (q (q (w 0x4f2006c2850502 0x23a42c6406d812e 0x11ea098c4091542 0xa5c4cb8477029a) (w 0x25c30186470262 0x1854142828100ea 0x26b413585830812 0x65a006c00d027b)) (q (w 0x1d41048b23026e 0x5e400c82850502 0xc4c35e84c302aa 0x56c08882110e0a) (w 0x4f4006800104fe 0x13c436e870e801b 0x15a429585b30d32 0x1624206819e827b))) (q (q (w 0x6403641438b16 0x5f40bb814d82f2 0x191c000827f09b6 0x409e8711012e) (w 0x119c2ab827f044a 0x1c04094800d0e02 0x1cba094c00d0002 0x4a455988450342)) (q (w 0x1c442ce8b510c4e 0x5f40bc4129801a 0x4f42c481b502ef 0x264380855708ce) (w 0x5f6112826b0002 0x248c16688450e01 0x4261870f158a 0x6840be81288343))))) (q (q (q (q (w 0x2092006c27f001a 0x15f400381298a82 0x16fc2ab84530b5a 0x22542c5417d805a) (w 0x34c59a41a78546 0x34e1bf85bf09fa 0x4fa0dac06f0e41 0x156c0c681bd8292)) (q (w 0xdec0d3825f04d2 0x15a42be8007036a 0x16bc2d684fd0a8a 0x155c40a845311a6) (w 0x401685bf009a 0x1b45c18210834f 0x14cc00c87e9016a 0x2d3c25481790072))) (q (q (w 0x13f41fc86bd02aa 0x1c1422d8a2b09e2 0x1d42df827f034e 0x66006801d0002) (w 0x130c0be80d307f1 0x234a01cc001009a 0x1b62df855708a6 0x5540bc813706e9)) (q (w 0x116c4fe877d07f2 0xe400c81ab00da 0x13413f800d0b7e 0xba4112400d8002) (w 0x341744019801a 0xb340638abe80db 0x574272823f09e2 0x4fa069c55702aa)))) (q (q (q (w 0x15140bb8135031a 0x1b4069870f0d32 0x64134825f0ab6 0x119c0068001053a) (w 0x250402781d48033 0x85c2db8716826f 0x55406f823e82ef 0x4dc38740df8d7a)) (q (w 0x4150801901be 0x1c0200cc06d001a 0x264006801905d2 0x5e61048a688033) (w 0xa8408985bf09d1 0xfe20bec00d0032 0x427884fd02ba 0x37c09b83f8834f))) (q (q (w 0x69c15085bf0b5e 0x3400c800102fa 0x67a00cc01908b6 0x68206fcb2b109a) (w 0xa82036c01900da 0x341fc84e90226 0x6400085bf0986 0x1b401c813700da)) (q (w 0x280a006c0010032 0x89a00cc9090142 0x191c098829b132e 0x23c430085d50c42) (w 0x6400840398812 0x55413f82990ea2 0x46000800d1642 0x134008803d0e41)))))))) (q (q (q (q (q (q (q (w 0x2cf406489f68023 0x80a00cc0750bae 0x244c00c81810e52 0x4413c811910fe) (w 0x46000800d009a 0x8444a580e30625 0x4600081770022 0xe60fa81ed0071)) (q (w 0x102448785830c2a 0x1b6000800d007b 0x14bc29a820f01bd 0x50c233813c8143) (w 0x155c13f8281052a 0x2e1c05040df83e2 0x139411c8349041e 0x1c4403a80df02ba))) (q (q (w 0x1c040f88acf02aa 0x264008806d0e1e 0x9e2008c001001a 0x1c84381894b04b2) (w 0x243c01c406d82b6 0x1340ba806d0812 0x400684c30e36 0x248c008c0110342)) (q (w 0x1b609b81108073 0x264008849b0072 0x4006803d0002 0x28401c87008143) (w 0x117434c40398132 0xb4426f80070afa 0x28627e87dd026e 0x56c491849b00d9)))) (q (q (q (w 0x3401e80010022 0x4601c81a10002 0x400881b50456 0x7bc008804d013a) (w 0x4201cc011003a 0x184045403d849a 0x2ac422d803f012a 0x7ac41b8123043e)) (q (w 0xf40bd83850072 0x4400681f50ab6 0x82c253400d8002 0x260a008c799033e) (w 0x9fc0ae403983e2 0xf615f890909e2 0xa141408269016d 0x5540a686bc80db))) (q (q (w 0x4420589a68117 0x1b4045829501ee 0x1bdc13f8281050a 0xe40aa800d0da2) (w 0x6f2008c0010232 0x8e42b1825f040e 0x4440f80d3103a 0x156c01e86fd031a)) (q (w 0x5542ab800d009a 0x342ce88e70002 0x4600686f50de6 0x9745d680f5000d) (w 0x9cc2b187df0426 0x27f4090828308ae 0xf602685770b6e 0x22e0aa892d0ea5))))) (q (q (q (q (w 0x175a04ac20316bd 0x1bdc01c80950116 0x1c9c0aa8adf0da2 0x1bf408c800d0002) (w 0x1bc437986f5007a 0x2cc201ec00d0022 0x1bc40aa803d086a 0x3400086f50022)) (q (w 0x16dc47387e48023 0xf627e85550b3a 0x9fc04b82470d31 0x157413481790e26) (w 0x1bdc01e86fd08ce 0xf60008011001a 0xa3c230846900ad 0x16dc15687e50ba6))) (q (q (w 0x15e27e8555009a 0x4e406a81a31281 0x1bf42ae826902f2 0x1bdc01e86f100ae) (w 0xf60008011001a 0x4400680a10de1 0x2dba02bc03d0002 0x41c1c8861b0876)) (q (w 0x98c1428b5110b6 0x7d4302872b0e0e 0x3fa01cc11b0072 0x24413880c10212) (w 0xdf4038899300ee 0x2ac2308469000e 0xe4333811d06b6 0xf402b83b50dfa)))) (q (q (q (w 0x436886f7009a 0x46008800d0de6 0x8fa01cc00100de 0x1bc40688b130a16) (w 0x16fc00681550072 0x28aa01cc0010022 0xe437a84fd026e 0x442df8001001a)) (q (w 0x1c1bb87ce8023 0x4dc0b181d910fa 0x13c4a084fd0aaa 0x130c37a8ac505b6) (w 0x600680010022 0x8244d1813313ed 0x6ec33282610232 0x16c00a400d8232))) (q (q (w 0x5606b812c8023 0x3c002800b0259 0x19c0a38104800b 0x3e00180008017) (w 0x187201cc6db0bf9 0x11341d9403d80da 0x1e0c17d80430666 0xaec1ec839305be)) (q (w 0x940f04043800a 0x91404940259252 0x1a026c11d14f2 0x6dc53c804d06e6) (w 0x13e3d18a66809b 0xa1c0b580591781 0x8c3ff40578fda 0x132011c6d30442)))))) (q (q (q (q (q (w 0x4a42cc404d823a 0x1e6419f865b09c6 0x99c12f86e50e4a 0xf5432f860680db) (w 0x1c7c16f85970ab2 0x1b410483ff1346 0x3bc063825f0e8a 0x2c408c873b0e8e)) (q (w 0xffc200840714ca 0x15142cc406d8412 0x2584436802280df 0x169a011c4070802) (w 0x268c011843f09e6 0x592011c209050e 0x4ac2b0407780da 0x154c03683bb0b82))) (q (q (w 0x4640d2406d80ee 0x1cc4204816480ef 0xbc1e4408b80da 0x2945c1402f800a) (w 0x1f34294409192d6 0x16b4003854109ce 0x16ec13f807b0372 0x239c0ce81b31046)) (q (w 0x1bfc2dd81190aa6 0x1420483ff0122 0x1582048c0770116 0x8c1f0855310ca) (w 0xffc24586fd0162 0xdc39087290dd2 0x8e036808b0122 0x1aa036c45f000d)))) (q (q (q (w 0x644039810301da 0x47432d84e300e2 0x8a035c3830e8a 0x1bca011c08b02d2) (w 0x8c1ff802f0f56 0x299441b8522805f 0x542017c023005e 0xffc011871508aa)) (q (w 0x8c38a83dd005e 0x2e2437f4023805e 0x10bc20e8006805f 0xc5c16c808280e3) (w 0x1ce0f380670586 0x76a035c94f00d5 0x14d41c384ed026a 0x13740588023074e))) (q (q (w 0xc37d86970e62 0x140d440838e2a 0x24600288d68117 0xc52049c00511a5) (w 0x1449c4095800a 0x276002835a812f 0xdd2050c00512a1 0x145e840ab800a)) (q (w 0x34e00287be816f 0x158a06ac0050385 0x1410040d7800a 0x38e002834e81bf) (w 0x1f7a076c0050289 0x140f140f5800a 0x116002804481ef 0x9e207fc0050215))))) (q (q (q (q (w 0x209c37d4005800a 0x9a457883b28207 0x20c21283d70726 0x40e39880230206) (w 0x40c041842b02a5 0x2a60aa80a88107 0x1bca04ac8ef0129 0x14c1144103904e)) (q (w 0xf3407381df012e 0x10d43ba878d0312 0x2c40708477018e 0x4641f085530dfa) (w 0x2be437f410794ca 0x41e00181070d2e 0x148c00187ab0205 0x20c5328023020e))) (q (q (w 0x8e04183e11332 0x1c22023c37f008d 0xc37d80231722 0x1f2c2fd85888107) (w 0xb7402841038ad6 0x41e2848baa80a3 0x4b2004c0090e15 0x1bc2031c06700c6)) (q (w 0x22033c0230006 0x19c0118083106e 0x34a033ca630047 0x153c0fc8a43030a) (w 0x19c00186fd0dfe 0x133c04940d38106 0x2c3441684350876 0x1ec0dc80070642)))) (q (q (q (w 0x2b4053827f050a 0x153c41184c713ca 0x1bcc37f811913ee 0x34c00186f50dee) (w 0x8c03380d100ea 0x1f5a049c083006e 0x266429d8a630332 0x20c01183e5152a)) (q (w 0x69452e86fe8213 0x24c06981090106 0x121c53185bc81a7 0xfa41bf80d30226) (w 0x24e04980830046 0x24c011cb910045 0x19c00186fe8127 0x20c04985bb0046))) (q (q (w 0x19e4d880068047 0x1d442d82510071 0x16602c82508073 0x201459d87f111c6) (w 0x1792041c119050e 0x10e43b080e90db6 0x15cc48f828b04aa 0x29c3ea801f00ea)) (q (w 0x1c8200fc209043a 0x32402b40938c3e 0x232437f405794be 0x1c8a069c0a50162) (w 0x3c39a40e9801e 0x42e0ee870e8213 0x8c391804707f1 0x46e104855e8223))))))) (q (q (q (q (q (q (w 0x48610489a3032d 0x34a091c00f0e59 0x1c5a069c023001e 0x127c42b4129953e) (w 0x49c522413184da 0xd4073412784ce 0x23b437f403581c2 0x16440241338e1a)) (q (w 0x118c0964059850e 0x1a4026413783f6 0xa1432a85dc809b 0xd7c04a8006827b) (w 0x1d143c483d900e6 0x1bd427b808280e7 0x1ce390810b00e6 0x119422f8043000d))) (q (q (w 0x98400f40439206 0x10d44b6401f8106 0xa1c4028619029e 0x5fc3a2804c8107) (w 0x42e16f8082812b 0x4f4073407380e6 0x13dc06680c90072 0x1bfc39d81bb0162)) (q (w 0x48c07480750086 0x1cc08c8023001e 0x1a45de86768073 0x34c1bf846b00a6) (w 0x3a408480390e32 0xe6011800f00e6 0xf8c0b980630305 0x45433440738856)))) (q (q (q (w 0x238c0b682a100d2 0x16411a814f026a 0x156c143880510aa 0x1bc401184f70e0a) (w 0x1c2c00f870100e6 0x2834003401f8072 0x4433848d0cbe 0x7c01180598e1a)) (q (w 0x7e01c87030e16 0x10d433a80890251 0x3941e281150232 0xa1457e86710082) (w 0x29b405680a70bfa 0x8440c785f101a2 0x7e00f81e50776 0x29405888ed0de9))) (q (q (w 0x10639081c50073 0x29405880830265 0x8c00783bb038a 0x1a600f804105be) (w 0x71405880430df9 0x10600f804100d2 0x99c3ea813515fd 0x7c0e280b10de2)) (q (w 0x1a60208093024a 0x41c0198071026d 0x29c2fe814f15fa 0x6542f880d1015a) (w 0x298c39a82110dd2 0x104034870b0126 0x4e402b401f803e 0x1c6c07480390f2a))))) (q (q (q (q (w 0x15a019c0750046 0xe603a8209089e 0x10600f810b0065 0x1e0c1ec827d1741) (w 0x4d430840578726 0x10402b86ff10aa 0x8c007801f0066 0x29405881328067)) (q (w 0x215402f840e8083 0x1ca437480430dfa 0xcc39080230212 0xe400f4033803e) (w 0xcc04981250e0a 0x8c09280588073 0xe601980930072 0x1c2a021c27f0d15))) (q (q (w 0xcc01c805794c6 0x17e23a87d480b3 0xa0405382670409 0x29b44fb805f0bfa) (w 0x18b439486e901a2 0xe438582110232 0x7e019801f0126 0x1cd400f80470251)) (q (w 0xe4385821100b2 0x984090401f8066 0xa1c52f8127053e 0x32019c0751676) (w 0x1d401981230082 0x3c1dd81190376 0x46a019c01f0046 0x268c03a826704c2)))) (q (q (q (w 0xa0408d40398412 0xa8c14f87d5035a 0x1d408c800d0072 0x1c12006c2091346) (w 0x45a01cc00d011a 0xcc01c40418002 0x17d42764033803e 0x72201cc0b102ae)) (q (w 0x173430681cb0136 0x2c401c85e90bda 0x38407380350036 0xc379401b8162) (w 0x27a40e080b6806b 0xcc01a80398b8a 0x212c0af8486806b 0x2541ee85c506fe))) (q (q (w 0xd4058801b0226 0xd401c84d4806b 0x7c03a8bc70066 0x1c644da86fe806b) (w 0x3f41634039801e 0x3641bf847d02ce 0xf8c38687910b72 0x10426a82230846)) (q (w 0xea01cc0230072 0x1c6400d842b0226 0x1d41cf8087022e 0x19da020c0390046) (w 0x2efc38c842b1162 0x2c40208001022e 0xcc01a8039073e 0x1ca400640338046)))))) (q (q (q (q (q (w 0x15a006c01f0066 0x3437e8717136a 0x115400940358066 0x1ba400d81150cea) (w 0x2a41cf82110e2e 0x1ba400f800d006a 0x1c5a009c0330e52 0x1cd4000800d008e)) (q (w 0x3601180330026 0x5bc072401380ee 0x414029881f0376 0x26b409a81eb035a) (w 0x8c2ad855d046a 0x48c08c800d04d2 0x4e009802300ea 0x24da00dc0010dfd))) (q (q (w 0xffc4e9401f814a 0x4b446881108067 0x24dc05f80b900c6 0xeec00e801b07c6) (w 0x3c38c40358046 0x8c5318035001f 0x29401940358026 0x6fc02686668067)) (q (w 0x1d4081838f07da 0xcb407c86370066 0x7413487cb096a 0x4c40cf40338046) (w 0x12d4196820d01de 0x19aa01cc2690f96 0xe3c1f681bf009a 0x2c401986d90206)))) (q (q (q (w 0x12d407c832d0072 0xce31b82690f96 0x8c00e801f0035 0xd4019800f1706) (w 0x3e00680130046 0x31200dc9370035 0x340588023003e 0x2c405280230036)) (q (w 0x6c0f487008037 0x32007c00f0026 0x3401e800f1706 0x52006c00d0c6e) (w 0x106404b83cd131a 0x1a0408f8a590076 0x3e1bf83dd08aa 0x3c2009c19301e5))) (q (q (w 0x3405d40158a7a 0x94174401b8116 0xa1c08c81b10b4a 0x15200fc56b00ea) (w 0x1504121800d1452 0x34011c4dd14ce 0x4ec00b8802804b 0x152402e4017801a)) (q (w 0x2492019c00d07be 0x437f82870232 0x38406381cc806b 0x2941ff8477086a) (w 0x151c01a822d0b32 0x8ec29d85410a92 0x31437e877114ce 0xc00086f10dfe))))) (q (q (q (q (w 0xd6006805b0232 0x14c23d845912c1 0x53c293801106c6 0xc4566892709e2) (w 0x7c2e4819b049e 0x940f588e3035e 0xa1c3f88b3b053e 0x16c08c800108da)) (q (w 0x7e0068003006a 0x8e006805b0045 0x8c39a802f015d 0x401a801f0e5a) (w 0x7e03a81190006 0x9600082930dfd 0xac0108ac7005d 0x23a010c001004a))) (q (q (w 0xe0c06f802580c2 0x1a2c050866700fe 0xf0c09f80c10292 0x166c2cc806f0af6) (w 0xa1c00680030486 0x1bfc06287710dfa 0x179a015c0030002 0x1ff427882cd118a)) (q (w 0x1f7437a84c3030e 0xac1ff8477086a 0x8400f818d0de2 0xc00086ff0232) (w 0x140400d8006806b 0x61200dca170836 0x31437e802b006a 0x7c0c680010dfe)))) (q (q (q (w 0x13e2015c0030042 0x93c0188155124e 0x1fc414f89430406 0x194c08c82871676) (w 0x14c1c181d08063 0x2efc07380a10cee 0xf0c09f80a50292 0x1e5c26e859900de)) (q (w 0xc00083ff005e 0x4b2017c00d0232 0x52c2a58ba112de 0x2941178379042a) (w 0x11ec21a83430102 0x97c051802f08ee 0xc4386872d161e 0xac43f89130032))) (q (q (w 0x7c0c681190002 0x6600680030042 0x13a00fc0270259 0x102439884dd0486) (w 0x16c00186fb07fe 0x20cc02a4021801a 0x16c3e5825f001a 0x1762013c00d0ad6)) (q (w 0x9c37d402b84ee 0xd82017c0210006 0x1c02880490a06 0xfb447b812d01c6) (w 0x28c44482c500c6 0x1ccc39283bb01fe 0x3402d8b69086a 0x186c2628b50800f))))))))) (q (q (q (q (q (q (w 0x1c3848437146a 0xd0c1b187250e0e 0x46423b86fb07d6 0x1e01780210006) (w 0x24bc006811d01d9 0xbc39980070ce6 0xc37d83eb06c6 0x299c2a381da800f)) (q (w 0x56c398870909ba 0xc37d805b000e 0x255c0124007801a 0x28433981fd00f2) (w 0xb9c0a4812d0d16 0x1bc14383c3027e 0x1ccc54d859b0b32 0x1426e8243073a))) (q (q (w 0x10240ad87310e12 0x3400186fb07fe 0x1f2c13580c28043 0x3401540258232) (w 0x1fc06582148057 0x35c09688f706de 0xac0a4814b0156 0x1c941dd888907ea)) (q (w 0x341c584350e66 0xbe45e87088057 0xbc015825f0c09 0x11dc1a180750e0e) (w 0xfac0c680210232 0xae00180190df6 0x27408e803f11e9 0xd8c21a802b0ce6)))) (q (q (q (w 0x1ccc08c83eb08ee 0x1c940c68021004a 0x1d400380030df6 0x256a015c00d0032) (w 0x1f41b080df0a2e 0x2f4c03588f5012e 0x11dc21a868b0ce6 0x4640028733050e)) (q (w 0x90c26e8a9b12ae 0x1cc4384839d001a 0x634010802b02b6 0x1d400380030df6) (w 0x1b2002c00d0032 0xee4096878d11de 0x902003c00d104a 0x20941ef80d701ea))) (q (q (w 0xa4c08b4019801a 0x1bf452483130012 0x86006800315f6 0x52c0b0845f0fe5) (w 0x151c3d88987025a 0xffc05180070a82 0x31c11f402b801a 0x4b40a581610eea)) (q (w 0x1c2a387b1130e 0xa1c051802f801a 0x4bc39a872102aa 0x2af453283e109d6) (w 0x840ad80090aa6 0x26002800d006e 0x8600682310165 0x4b405e802904f5))))) (q (q (q (q (w 0x8407b8045020a 0xa6006805b0146 0x151c3d880c1003d 0x1f2c003825f0a92) (w 0x4ac2a9802b0146 0x340018a730de2 0x2ac5038032803f 0x34400c8541132a)) (q (w 0x26642dd812b001a 0xc00f86ff0a9e 0x9e2048026803f 0x2c022809f0259) (w 0x8405280f702b2 0x9c3868389074e 0x16c09784bf157a 0x2e006801f0812))) (q (q (w 0x9620488eb0049 0x97c032888b0ced 0x2f4162822d060a 0x1c09685490296) (w 0xf84006878d0146 0x21dc3868363086a 0x464396810d07d6 0x1e00f800b004a)) (q (w 0x10842d680430cd1 0x27f400c80910a82 0xfac43b8363086a 0x153c0058119003e) (w 0x2e00384eb0b76 0xbd411682f701a9 0x152404885ad0292 0x29400c89fd0a82)))) (q (q (q (w 0xe2440883a7086a 0x153c4cc85bb0016 0x3400f8409000e 0x2ac2a08994800f) (w 0x1a005c00d0032 0x16004800500ea 0x522003c00d0145 0x340a54009801a)) (q (w 0x7e00680aa8033 0x12ca012c00d03e5 0x340974027801a 0xc6006805a8057) (w 0x42019c00d01b9 0x83c0a0400d801a 0x83431181b10a6a 0x5543fe82870fa6))) (q (q (w 0x1bca008c4c30ad6 0xe9a011c0030046 0x14d401983f301d6 0x1f4c18e823f068e) (w 0x8c0aa84c30ffa 0x1c643888075050e 0xc00286f30002 0xd345a680168047)) (q (w 0x4452b8b390062 0x15ac379871100ea 0x1c641dd80230e2e 0x4600280030002) (w 0x14d410780330749 0x2ce2011c239047e 0x264422856b093a 0x4429287010422)))))) (q (q (q (q (q (w 0x1437980010e32 0x123400d40118006 0x1c3c2ac87dd004a 0x1c0200dc0050022) (w 0x44387801b0e6e 0x1400180010e32 0x6e01580288023 0x5541f08007005d)) (q (w 0xa1c01b870f0036 0x4438a80050aa6 0x13ac38c4007800a 0x140088715000e) (w 0xa1c414818a800f 0x12fc010871901ee 0x6e06880310056 0x1ec0dc8009021d))) (q (q (w 0x16ec2a7827f0016 0x5543378719047e 0x34401b870f0036 0x1c540038701000a) (w 0x5a003c0050022 0x31446684cb02e2 0xa1c00280750006 0x2e00780068013)) (q (w 0x41df80fb0169 0x834011400f8006 0x6c426581550986 0x233452b834d0ad6) (w 0x4c0964011850e 0x12ec3b78a0905c6 0x36c42683f28027 0x53c3e9823f0a6a)))) (q (q (q (w 0x441fc841b0026 0x2400c80310186 0x13c4258801d000a 0x15ac0d880750996) (w 0x233452b834d086a 0xefc143800f0422 0x2c00380030002 0x9c07b800c8003)) (q (w 0x38407280a500a6 0x160688031029e 0x19cc49781b70019 0x21d40a78005022a) (w 0x40808709050e 0x1bc2002c0070016 0x2614380850cda 0x12f406785390029))) (q (q (w 0x123420d88291412 0x2114166866d0e3e 0x24143870901a2 0x2c0008003000a) (w 0x3c40334003800e 0x20941f485c7023e 0x225c29c853b0a7a 0xe00380030b8e)) (q (w 0x16fc11989fd003d 0x4045b4873316e2 0x18aa002c03106fe 0x16fc13f802d0dbe) (w 0x1ccc068804b047e 0x2362002c0050e12 0x209408f84411362 0xfa444b893b0a76))))) (q (w 0xc1bf80050b8e 0x3800b0002 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2577582 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z1224 120),Z2330,Z3524⟩,⟨(R u79 Z344 79),(R u32 (R u27 Z1554 27) 32),Z2484,Z3989⟩,⟨(R u78 Z720 78),(R (R u100 Z1868 100) u116 116),(R u120 Z2839 120),Z4124⟩,⟨Z1020,(R u100 Z2055 100),(R u121 Z3150 121),Z1020⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2366,Z3668⟩,⟨(R u65 Z437 65),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2606,Z4016⟩,⟨(R u79 Z812 79),Z1905,(R u120 (R Z2907 u116 116) 120),Z4152⟩,⟨(R u85 Z1065 85),Z2126,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1065 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1435,Z2394,Z3794⟩,⟨(R u78 Z504 78),(R u114 (R u100 Z1752 100) 114),Z2646,Z4040⟩,⟨(R u114 Z922 114),(R u37 Z1959 37),(R u121 Z2939 121),(R u114 Z922 114)⟩,⟨(R u85 Z1109 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u120 Z3301 120),(R u85 Z1109 85)⟩⟩,⟨⟨(R u100 Z174 100),(R u32 Z1501 32),(R u79 Z2424 79),Z3900⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u100 Z1800 100),(R u120 (R u114 Z2792 114) 120),Z4092⟩,⟨Z981,Z2009,(R (R Z3099 u116 116) u122 122),Z981⟩,⟨(R u85 Z1166 85),(R u100 Z2257 100),Z3417,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 (R u27 Z1239 27) 57),Z2341,Z3613⟩,⟨(R Z379 u136 136),(R u32 Z1562 32),Z2488,Z3996⟩,⟨(R u79 Z765 79),(R u37 Z1875 37),Z2849,Z4130⟩,⟨Z1032,(R u57 Z2067 57),(R (R (R Z3180 u58 58) u64 64) u190 190),Z1032⟩⟩,⟨⟨(R u65 Z65 65),Z1328,(R u78 Z2370 78),Z3742⟩,⟨(R u12 Z463 12),(R u37 (R u1 Z1672 1) 37),(R (R Z2616 u59 59) u179 179),Z4023⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1910 37),(R u120 (R Z2911 u116 116) 120),Z4158⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3258,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1447,(R Z2408 u15 15),Z3816⟩,⟨(R u27 (R u12 Z515 12) 27),(R u114 Z1757 114),(R u37 (R u21 Z2710 21) 37),Z4045⟩,⟨(R u114 Z927 114),(R u37 Z1970 37),(R u121 Z2943 121),(R u114 Z927 114)⟩,⟨(R u21 Z1131 21),Z2201,(R Z3313 u96 96),(R u21 Z1131 21)⟩⟩,⟨⟨(R u100 Z186 100),(R u32 Z1513 32),(R u79 Z2428 79),Z3908⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1811,(R u114 Z2796 114),Z4099⟩,⟨Z989,(R (R Z2034 u36 36) u56 56),Z3105,Z989⟩,⟨Z1180,(R u100 Z2266 100),Z3488,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 (R u27 Z1251 27) 57),(R Z2353 u14 14),Z3644⟩,⟨Z403,(R u79 Z1599 79),(R (R (R u114 Z2588 114) u116 116) u122 122),Z4003⟩,⟨(R u79 Z776 79),(R u101 Z1890 101),(R u120 Z2887 120),Z4135⟩,⟨(R Z1040 u116 116),(R u57 Z2080 57),Z3200,(R Z1040 u116 116)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1338 u122 122),(R u78 Z2374 78),Z3749⟩,⟨(R u12 Z475 12),(R u101 (R u65 Z1698 65) 101),Z2636,Z4028⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1932 101),(R u57 Z2926 57),Z4165⟩,⟨(R u21 Z1080 21),(R Z2164 u122 122),Z3262,(R u21 Z1080 21)⟩⟩,⟨⟨Z139,(R u21 Z1461 21),Z2413,Z3823⟩,⟨(R u27 (R u12 Z522 12) 27),Z1783,(R u101 (R u85 Z2736 85) 101),Z4081⟩,⟨(R u27 Z941 27),(R Z1983 u167 167),(R u121 Z3027 121),(R u27 Z941 27)⟩,⟨(R u21 Z1142 21),Z2220,Z3321,(R u21 Z1142 21)⟩⟩,⟨⟨(R u78 Z288 78),(R u78 Z1532 78),Z2439,Z3913⟩,⟨(R u79 (R u78 Z648 78) 79),(R u100 Z1848 100),Z2806,Z4114⟩,⟨Z995,(R u120 Z2045 120),(R u57 Z3117 57),Z995⟩,⟨(R u32 Z1193 32),(R u37 Z2284 37),Z3500,(R u32 Z1193 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1288,(R u78 Z2359 78),Z3661⟩,⟨(R u1 Z414 1),(R u32 Z1614 32),(R (R (R u114 Z2593 114) u116 116) u122 122),Z4011⟩,⟨(R u32 (R u12 Z796 12) 32),(R u101 Z1896 101),(R u120 Z2899 120),Z4140⟩,⟨(R u21 Z1052 21),(R u121 Z2102 121),(R Z3209 u122 122),(R u21 Z1052 21)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2385,Z3755⟩,⟨(R u78 Z492 78),(R (R Z1735 u36 36) u50 50),(R Z2642 u116 116),Z4033⟩,⟨Z897,(R u101 Z1937 101),(R u121 Z2935 121),Z897⟩,⟨(R u85 Z1103 85),(R Z2169 u122 122),Z3293,(R u85 Z1103 85)⟩⟩,⟨⟨(R u12 Z152 12),(R u85 Z1481 85),(R u79 Z2417 79),Z3866⟩,⟨(R u79 Z556 79),(R u100 Z1796 100),Z2753,Z4085⟩,⟨(R u27 Z956 27),(R u101 Z1995 101),(R u121 Z3039 121),(R u27 Z956 27)⟩,⟨(R u85 Z1156 85),(R u100 Z2251 100),Z3327,(R u85 Z1156 85)⟩⟩,⟨⟨Z332,Z1544,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3981⟩,⟨(R u78 Z703 78),(R u100 Z1862 100),(R Z2829 u56 56),Z4119⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z2050 100),(R u121 Z3137 121),(R (R Z1011 u28 28) u148 148)⟩,⟨Z1214,(R u101 Z2316 101),Z3517,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z1227 120),Z2332,Z3525⟩,⟨(R u79 Z346 79),(R u32 Z1557 32),Z2485,Z3991⟩,⟨(R u78 Z721 78),(R (R u100 Z1869 100) u116 116),(R u120 Z2840 120),Z4126⟩,⟨Z1023,(R u120 (R u100 Z2056 100) 120),Z3158,Z1023⟩⟩,⟨⟨(R u1 Z45 1),Z1316,Z2367,Z3670⟩,⟨Z455,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2610,Z4017⟩,⟨(R u78 Z818 78),(R u37 Z1906 37),(R u120 (R Z2908 u116 116) 120),Z4153⟩,⟨(R u85 Z1066 85),Z2135,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1441 u76 76) u91 91) u96 96),Z2399,Z3795⟩,⟨Z505,(R u100 Z1753 100),Z2656,Z4041⟩,⟨Z923,(R u37 Z1960 37),(R u121 Z2940 121),Z923⟩,⟨(R u85 Z1111 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3302,(R u85 Z1111 85)⟩⟩,⟨⟨(R u100 Z177 100),(R u32 Z1504 32),Z2425,Z3901⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u100 Z1801 100),(R u120 Z2793 120),Z4093⟩,⟨(R Z983 u91 91),Z2011,(R (R Z3100 u116 116) u122 122),(R Z983 u91 91)⟩,⟨(R u85 Z1167 85),(R u100 Z2260 100),Z3420,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1242 57),Z2343,Z3632⟩,⟨Z396,(R u27 Z1566 27),(R Z2511 u50 50),Z3997⟩,⟨(R u79 Z772 79),(R u37 Z1879 37),Z2850,Z4131⟩,⟨(R Z1037 u116 116),(R u57 Z2070 57),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z1037 u116 116)⟩⟩,⟨⟨(R u65 Z68 65),Z1331,(R u78 Z2371 78),Z3745⟩,⟨Z469,(R u37 (R u1 Z1677 1) 37),(R (R Z2618 u59 59) u179 179),Z4024⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1911 37),(R u57 Z2923 57),Z4159⟩,⟨Z1076,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3259,Z1076⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1449 21),Z2409,Z3817⟩,⟨(R u12 Z516 12),(R u114 Z1758 114),(R u37 (R u21 Z2716 21) 37),Z4047⟩,⟨(R u114 Z929 114),(R u37 Z1971 37),(R u121 Z2944 121),(R u114 Z929 114)⟩,⟨(R u21 Z1133 21),Z2217,Z3317,(R u21 Z1133 21)⟩⟩,⟨⟨(R Z188 u76 76),(R u32 Z1515 32),Z2429,Z3909⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1817,(R u114 Z2797 114),Z4100⟩,⟨Z990,(R u100 Z2042 100),(R u57 Z3106 57),Z990⟩,⟨Z1182,(R Z2272 u76 76),Z3491,Z1182⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1268 121),(R Z2354 u14 14),Z3645⟩,⟨Z404,(R (R Z1601 u91 91) u96 96),(R (R (R u114 Z2589 114) u116 116) u122 122),Z4004⟩,⟨Z777,(R u101 Z1891 101),(R u120 Z2888 120),Z4136⟩,⟨(R Z1041 u116 116),(R u121 Z2093 121),(R Z3205 u122 122),(R Z1041 u116 116)⟩⟩,⟨⟨Z88,(R Z1339 u122 122),(R u78 Z2375 78),Z3752⟩,⟨Z479,(R u101 (R u65 Z1703 65) 101),Z2639,Z4029⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1933 101),(R u57 Z2927 57),Z4166⟩,⟨(R u21 Z1081 21),(R Z2166 u122 122),Z3263,(R u21 Z1081 21)⟩⟩,⟨⟨Z141,(R u21 Z1462 21),Z2414,Z3824⟩,⟨(R u27 Z528 27),Z1785,(R u101 (R u85 Z2742 85) 101),Z4082⟩,⟨(R u27 Z944 27),(R u101 Z1985 101),(R u121 Z3028 121),(R u27 Z944 27)⟩,⟨(R u21 Z1143 21),Z2221,Z3322,(R u21 Z1143 21)⟩⟩,⟨⟨(R u78 Z291 78),Z1533,Z2444,Z3915⟩,⟨(R u78 Z651 78),(R u100 Z1849 100),Z2823,Z4115⟩,⟨Z999,(R u120 Z2047 120),(R u57 Z3118 57),Z999⟩,⟨(R u32 Z1196 32),(R u37 Z2287 37),Z3501,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2361,Z3663⟩,⟨(R u1 Z421 1),(R u32 Z1620 32),Z2594,Z4012⟩,⟨(R u32 Z797 32),(R u101 Z1898 101),(R u120 Z2900 120),Z4148⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2106 121),(R Z3210 u122 122),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z100 1),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2387,Z3756⟩,⟨Z495,(R u100 Z1749 100),(R Z2643 u116 116),Z4036⟩,⟨(R Z906 u50 50),(R u101 Z1938 101),(R u121 Z2936 121),(R Z906 u50 50)⟩,⟨(R u85 Z1104 85),Z2170,(R u120 Z3295 120),(R u85 Z1104 85)⟩⟩,⟨⟨(R u12 Z155 12),(R u85 Z1487 85),(R u79 Z2418 79),Z3868⟩,⟨(R u12 Z566 12),(R u100 Z1797 100),(R (R Z2776 u50 50) u56 56),Z4086⟩,⟨Z959,(R u101 Z1996 101),Z3052,Z959⟩,⟨(R u85 Z1157 85),Z2252,Z3328,(R u85 Z1157 85)⟩⟩,⟨⟨(R u79 Z334 79),(R u78 Z1545 78),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3982⟩,⟨(R u78 Z708 78),(R (R u100 Z1865 100) u116 116),(R Z2830 u56 56),Z4121⟩,⟨(R (R Z1013 u28 28) u148 148),(R u120 Z2051 120),(R u121 Z3138 121),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u120 Z1215 120),(R u101 Z2317 101),Z3519,(R u120 Z1215 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1229 u96 96),Z2335,Z3545⟩,⟨Z372,(R u32 (R u27 Z1558 27) 32),Z2486,Z3992⟩,⟨(R u78 Z722 78),(R (R u100 Z1870 100) u116 116),(R u120 Z2841 120),Z4127⟩,⟨Z1026,(R u120 Z2057 120),Z3168,Z1026⟩⟩,⟨⟨(R u65 Z63 65),Z1322,(R u78 Z2368 78),Z3689⟩,⟨Z459,Z1659,Z2613,Z4020⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1907 37),(R u120 Z2909 120),Z4156⟩,⟨(R u85 Z1068 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1443 u76 76) u91 91) u96 96),(R Z2404 u15 15),Z3800⟩,⟨(R Z509 u76 76),(R u114 (R u100 Z1754 100) 114),(R (R (R Z2670 u36 36) u50 50) u56 56),Z4043⟩,⟨(R u114 Z924 114),(R u37 Z1961 37),(R u121 Z2941 121),(R u114 Z924 114)⟩,⟨Z1129,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z3304 120),Z1129⟩⟩,⟨⟨(R u100 Z180 100),Z1507,(R u79 Z2426 79),Z3905⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1808,(R u120 Z2794 120),Z4097⟩,⟨(R Z986 u91 91),Z2020,(R (R Z3102 u116 116) u122 122),(R Z986 u91 91)⟩,⟨(R u85 Z1168 85),Z2261,Z3445,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1245 57),Z2346,Z3639⟩,⟨Z401,(R u27 Z1571 27),(R u121 (R u114 Z2516 114) 121),Z3998⟩,⟨(R u79 Z774 79),(R u37 Z1885 37),Z2852,Z4132⟩,⟨(R Z1038 u116 116),(R u57 Z2074 57),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z1038 u116 116)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1336 u122 122),Z2372,Z3746⟩,⟨(R u12 Z473 12),(R u37 (R u1 Z1678 1) 37),(R (R Z2619 u59 59) u179 179),Z4025⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1913 37),(R u57 Z2924 57),Z4160⟩,⟨(R u21 Z1077 21),Z2148,Z3260,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1452 21),Z2411,Z3820⟩,⟨(R u27 (R u12 Z520 12) 27),Z1765,(R u37 (R u21 Z2719 21) 37),Z4048⟩,⟨Z930,(R u37 Z1972 37),(R (R u121 Z2945 121) u122 122),Z930⟩,⟨(R u21 Z1140 21),Z2218,Z3318,(R u21 Z1140 21)⟩⟩,⟨⟨(R u78 Z284 78),Z1518,Z2435,Z3911⟩,⟨(R u79 (R u78 Z645 78) 79),(R u100 Z1845 100),(R u114 Z2798 114),Z4101⟩,⟨Z992,(R u120 (R u100 Z2043 100) 120),(R u57 Z3111 57),Z992⟩,⟨(R u32 Z1187 32),Z2276,Z3495,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1271 121),Z2356,Z3649⟩,⟨Z405,(R u32 Z1608 32),(R (R (R u114 Z2591 114) u116 116) u122 122),Z4007⟩,⟨(R u32 (R u12 Z794 12) 32),(R u101 Z1894 101),(R u120 Z2893 120),Z4138⟩,⟨(R u21 Z1044 21),(R u121 Z2096 121),(R Z3206 u122 122),(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1340 u122 122),Z2382,Z3753⟩,⟨(R Z484 u14 14),(R u101 (R u65 Z1704 65) 101),Z2640,Z4031⟩,⟨Z883,(R u101 Z1934 101),(R u57 Z2928 57),Z4167⟩,⟨(R u21 Z1083 21),(R Z2167 u122 122),Z3291,(R u21 Z1083 21)⟩⟩,⟨⟨(R u12 Z146 12),(R Z1470 u157 157),(R u79 Z2415 79),Z3825⟩,⟨(R u27 Z532 27),(R Z1787 u36 36),(R u101 (R u85 Z2745 85) 101),Z4083⟩,⟨(R u27 Z945 27),(R u101 Z1986 101),(R u121 Z3036 121),(R u27 Z945 27)⟩,⟨(R u21 Z1144 21),Z2222,Z3323,(R u21 Z1144 21)⟩⟩,⟨⟨(R Z296 u69 69),(R u78 Z1536 78),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3916⟩,⟨(R u79 Z660 79),(R u100 Z1853 100),Z2824,Z4117⟩,⟨Z1002,(R u100 Z2048 100),Z3129,Z1002⟩,⟨(R u32 Z1199 32),(R u37 Z2290 37),Z3505,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u78 Z2362 78),Z3665⟩,⟨(R Z429 u137 137),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2600,Z4014⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1901 101),(R u120 Z2901 120),Z4149⟩,⟨(R u85 Z1060 85),(R u121 Z2109 121),Z3211,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2388,Z3757⟩,⟨(R u78 Z502 78),(R u114 (R u100 Z1750 100) 114),(R Z2644 u116 116),Z4037⟩,⟨(R Z908 u50 50),Z1957,(R u121 Z2937 121),(R Z908 u50 50)⟩,⟨(R u85 Z1106 85),Z2188,Z3296,(R u85 Z1106 85)⟩⟩,⟨⟨(R u12 Z158 12),Z1496,Z2420,Z3872⟩,⟨(R u12 Z567 12),(R u100 Z1798 100),(R u120 (R u114 Z2790 114) 120),Z4090⟩,⟨Z968,(R u101 Z1998 101),Z3085,Z968⟩,⟨(R u85 Z1158 85),(R u100 Z2254 100),Z3351,(R u85 Z1158 85)⟩⟩,⟨⟨(R u79 Z335 79),(R u78 Z1546 78),Z2482,Z3983⟩,⟨(R u78 Z709 78),(R u100 Z1866 100),(R u120 Z2837 120),Z4122⟩,⟨(R (R Z1014 u28 28) u148 148),(R u120 Z2053 120),(R u121 Z3143 121),(R (R Z1014 u28 28) u148 148)⟩,⟨(R u120 Z1218 120),Z2325,Z3521,(R u120 Z1218 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1235,Z2340,Z3602⟩,⟨(R Z378 u136 136),(R u32 (R u27 Z1560 27) 32),Z2487,Z3995⟩,⟨(R u78 Z723 78),(R u37 Z1873 37),(R u120 Z2842 120),Z4128⟩,⟨Z1029,Z2064,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1029⟩⟩,⟨⟨(R u65 Z64 65),Z1325,Z2369,Z3694⟩,⟨(R u12 Z462 12),(R u37 (R u1 Z1666 1) 37),(R (R Z2615 u59 59) u179 179),Z4021⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1908 37),(R u120 (R Z2910 u116 116) 120),Z4157⟩,⟨(R u85 Z1073 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1445 u76 76) u91 91) u96 96),(R Z2406 u15 15),Z3810⟩,⟨Z512,(R u114 Z1755 114),Z2700,Z4044⟩,⟨(R u114 Z925 114),(R u37 Z1969 37),(R u121 Z2942 121),(R u114 Z925 114)⟩,⟨(R u21 Z1130 21),(R (R Z2196 u59 59) u171 171),(R u120 Z3307 120),(R u21 Z1130 21)⟩⟩,⟨⟨(R u100 Z183 100),(R u32 Z1511 32),(R u79 Z2427 79),Z3907⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1809,(R u120 Z2795 120),Z4098⟩,⟨(R Z988 u91 91),Z2026,(R (R Z3104 u116 116) u122 122),(R Z988 u91 91)⟩,⟨(R u85 Z1170 85),(R u100 Z2263 100),Z3449,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 (R u27 Z1248 27) 57),(R Z2351 u14 14),Z3641⟩,⟨Z402,(R u79 Z1595 79),(R u114 Z2586 114),Z4000⟩,⟨(R u79 Z775 79),(R u37 (R Z1888 u5 5) 37),Z2858,Z4134⟩,⟨(R Z1039 u116 116),(R u57 Z2076 57),Z3188,(R Z1039 u116 116)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1337 u122 122),(R u78 Z2373 78),Z3747⟩,⟨(R u12 Z474 12),(R u101 (R u65 Z1692 65) 101),(R (R Z2620 u59 59) u179 179),Z4027⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1914 37),(R u57 Z2925 57),Z4161⟩,⟨(R u21 Z1078 21),Z2154,Z3261,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1456 21),(R u79 Z2412 79),Z3821⟩,⟨(R u12 Z521 12),Z1782,(R u37 (R u21 Z2720 21) 37),Z4049⟩,⟨Z936,(R u37 Z1974 37),(R u121 Z3026 121),Z936⟩,⟨(R u21 Z1141 21),Z2219,Z3319,(R u21 Z1141 21)⟩⟩,⟨⟨(R u78 Z287 78),(R Z1525 u14 14),Z2437,Z3912⟩,⟨(R u79 (R u78 Z647 78) 79),(R u100 Z1846 100),Z2799,Z4102⟩,⟨Z993,(R u100 Z2044 100),(R u57 Z3112 57),Z993⟩,⟨(R u32 Z1190 32),(R u37 Z2278 37),Z3496,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1280 121),Z2358,Z3651⟩,⟨(R u1 Z408 1),(R u32 Z1609 32),(R (R u114 Z2592 114) u122 122),Z4008⟩,⟨(R u12 Z795 12),(R u101 Z1895 101),(R u120 Z2894 120),Z4139⟩,⟨(R u21 Z1050 21),(R u121 Z2100 121),(R Z3207 u122 122),(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u27 Z1358 27),Z2383,Z3754⟩,⟨(R u78 Z491 78),Z1712,(R Z2641 u116 116),Z4032⟩,⟨Z894,(R u101 Z1936 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z894⟩,⟨(R u21 Z1085 21),(R Z2168 u122 122),(R u120 Z3292 120),(R u21 Z1085 21)⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1475 85),Z2416,Z3854⟩,⟨(R u79 Z551 79),(R Z1788 u36 36),(R u101 (R u85 Z2746 85) 101),Z4084⟩,⟨(R u27 Z954 27),(R u101 Z1987 101),(R u121 Z3037 121),(R u27 Z954 27)⟩,⟨(R Z1154 u151 151),Z2250,Z3325,(R Z1154 u151 151)⟩⟩,⟨⟨(R u79 Z331 79),(R u78 Z1543 78),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3917⟩,⟨(R u78 Z698 78),(R u100 Z1855 100),Z2826,Z4118⟩,⟨(R (R Z1010 u28 28) u148 148),(R u120 (R u100 Z2049 100) 120),(R u121 Z3132 121),(R (R Z1010 u28 28) u148 148)⟩,⟨(R Z1205 u56 56),(R u101 Z2304 101),Z3506,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u78 Z2365 78),Z3666⟩,⟨(R u65 Z434 65),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2604,Z4015⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 (R Z1904 u69 69) 101),(R u120 (R Z2906 u116 116) 120),Z4151⟩,⟨(R u85 Z1064 85),Z2117,Z3231,(R u85 Z1064 85)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2390,Z3774⟩,⟨(R u78 Z503 78),(R u100 Z1751 100),(R Z2645 u116 116),Z4039⟩,⟨Z920,Z1958,(R u121 Z2938 121),Z920⟩,⟨(R u85 Z1107 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z3298 120),(R u85 Z1107 85)⟩⟩,⟨⟨(R Z164 u36 36),Z1500,(R u79 Z2421 79),Z3899⟩,⟨(R u12 Z570 12),(R u100 Z1799 100),(R u120 (R u114 Z2791 114) 120),Z4091⟩,⟨Z969,(R u101 Z2000 101),Z3097,Z969⟩,⟨(R u85 Z1159 85),Z2255,Z3359,(R u85 Z1159 85)⟩⟩,⟨⟨(R u79 Z343 79),Z1553,Z2483,Z3984⟩,⟨(R u78 Z718 78),(R (R u100 Z1867 100) u116 116),(R u120 Z2838 120),Z4123⟩,⟨Z1017,(R u120 (R u100 Z2054 100) 120),(R u121 Z3144 121),Z1017⟩,⟨(R u120 Z1221 120),Z2329,Z3522,(R u120 Z1221 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
