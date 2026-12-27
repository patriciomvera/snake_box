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
private def s2545636 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 15101206733) (lf 1925172) (lf 9518817198302440767492)) (node (lf 2147663892) (lf 17114603743) (lf 2147663892) (lf 2147663892)) (node (lf 7315365933) (lf 62129856716849) (lf 7315365933) (lf 7315365933)) (node (lf 4228358193) (lf 3342661) (lf 4228358193) (lf 4228358193))) (node (node (lf 13221601413) (lf 1761367) (lf 1597564) (lf 13221601413)) (node (lf 1843361) (lf 1892455) (lf 1843361) (lf 1843361)) (node (lf 16040583343) (lf 8523849851) (lf 16040583343) (lf 16040583343)) (node (lf 1679557) (lf 3244383) (lf 1679557) (lf 1679557))) (node (node (lf 9740061023700435124228) (lf 122060556427418) (lf 131955757547606) (lf 9740061023700435124228)) (node (lf 1368103) (lf 66527500754985) (lf 1368103) (lf 1368103)) (node (lf 483379) (lf 140203706269886) (lf 483379) (lf 483379)) (node (lf 647245) (lf 3187075) (lf 647245) (lf 647245))) (node (node (lf 3556941829) (lf 53332690001999) (lf 17046683755) (lf 3556941829)) (node (lf 468400752277372936) (lf 1957999) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 4094124085) (lf 3326245) (lf 4094124085) (lf 4094124085)) (node (lf 8707854109071898083468) (lf 1335416) (lf 8707854109071898083468) (lf 8707854109071898083468)))) (node (node (node (lf 1597575) (lf 16175079633) (lf 17046683700) (lf 1597575)) (node (lf 155037179789339) (lf 1843297) (lf 155037179789339) (lf 155037179789339)) (node (lf 15906218125) (lf 1153054011731837136) (lf 15906218125) (lf 15906218125)) (node (lf 4161241120) (lf 3162443) (lf 4161241120) (lf 4161241120))) (node (node (lf 2617434119) (lf 47834259308566) (lf 15033172052) (lf 2617434119)) (node (lf 319523) (lf 56631493189671) (lf 319523) (lf 319523)) (node (lf 7583703087) (lf 68727664902204) (lf 7583703087) (lf 7583703087)) (node (lf 56630687883271) (lf 3342687) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 13758505101) (lf 68725718605909) (lf 15033262176) (lf 13758505101)) (node (lf 6912598055) (lf 909419) (lf 6912598055) (lf 6912598055)) (node (lf 29140413874196) (lf 3162371) (lf 29140413874196) (lf 29140413874196)) (node (lf 1679555) (lf 126453501706256) (lf 1679555) (lf 1679555))) (node (node (lf 1237015) (lf 69825364418639) (lf 17046683772) (lf 1237015)) (node (lf 96768365985928) (lf 69826438291535) (lf 96768365985928) (lf 96768365985928)) (node (lf 8389107757) (lf 3326247) (lf 8389107757) (lf 8389107757)) (node (lf 6375989319) (lf 11274977320) (lf 6375989319) (lf 6375989319)))) (node (node (node (lf 1409359877) (lf 6107603027) (lf 14362894422) (lf 1409359877)) (node (lf 990895282853150860) (lf 53332622835744) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 4228243495) (lf 1153054011597390000) (lf 4228243495) (lf 4228243495)) (node (lf 565315) (lf 3293515) (lf 565315) (lf 565315))) (node (node (lf 11208351879) (lf 122060287959190) (lf 16107044948) (lf 11208351879)) (node (lf 1368227) (lf 468430992672604198) (lf 1368227) (lf 1368227)) (node (lf 7583703081) (lf 69827176546398) (lf 7583703081) (lf 7583703081)) (node (lf 15503843527) (lf 3228009) (lf 15503843527) (lf 15503843527))) (node (node (lf 1543675923) (lf 68725718556749) (lf 15033401440) (lf 1543675923)) (node (lf 783718705347707014) (lf 1958123) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 4161159190) (lf 3252619) (lf 4161159190) (lf 4161159190)) (node (lf 1053962173398220994) (lf 1335363) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 5838659591) (lf 123710025195735) (lf 5838659591) (lf 5838659591)) (node (lf 10994736881380318609442) (lf 140203907735783) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 1564735) (lf 3260715) (lf 1564735) (lf 1564735)) (node (lf 8781650092566125265038) (lf 139649252048936) (lf 8781650092566125265038) (lf 8781650092566125265038)))) (node (node (node (lf 4630683653) (lf 50583239802948) (lf 1597547) (lf 4630683653)) (node (lf 1318945) (lf 9445746397716005126304) (lf 1318945) (lf 1318945)) (node (lf 12819243183) (lf 811091) (lf 12819243183) (lf 12819243183)) (node (lf 1630403) (lf 3244381) (lf 1630403) (lf 1630403))) (node (node (lf 1140924423) (lf 1794139) (lf 123159664394326) (lf 1140924423)) (node (lf 10773096719422698307588) (lf 130857387475110) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 132503030800529) (lf 140754603065566) (lf 132503030800529) (lf 132503030800529)) (node (lf 127008023044231) (lf 3211631) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 1220629) (lf 15101305037) (lf 16107044971) (lf 1220629)) (node (lf 57727112241189) (lf 13429734148749316948012) (lf 57727112241189) (lf 57727112241189)) (node (lf 4228358203) (lf 3326217) (lf 4228358203) (lf 4228358203)) (node (lf 6241755205) (lf 15033720928) (lf 6241755205) (lf 6241755205))) (node (node (lf 14429642899) (lf 140202833862871) (lf 14429642899) (lf 14429642899)) (node (lf 4094042157) (lf 140203773452495) (lf 4094042157) (lf 4094042157)) (node (lf 8523341883) (lf 3350935) (lf 8523341883) (lf 8523341883)) (node (lf 12396716465226540220432) (lf 14362001460) (lf 12396716465226540220432) (lf 12396716465226540220432))))) (node (node (node (node (lf 1335429) (lf 16174948557) (lf 16107044916) (lf 1335429)) (node (lf 1476558856) (lf 17114587355) (lf 1476558856) (lf 1476558856)) (node (lf 15906250925) (lf 508967238281003056) (lf 15906250925) (lf 15906250925)) (node (lf 4228358177) (lf 3211591) (lf 4228358177) (lf 4228358177))) (node (node (lf 1543577607) (lf 52232641372183) (lf 17046683715) (lf 1543577607)) (node (lf 15100813457) (lf 61029942616135) (lf 15100813457) (lf 15100813457)) (node (lf 16040452239) (lf 8389615707) (lf 16040452239) (lf 16040452239)) (node (lf 13758931077) (lf 3277151) (lf 13758931077) (lf 13758931077))) (node (node (lf 92918464454791) (lf 1810525) (lf 14362280022) (lf 92918464454791)) (node (lf 3154452519) (lf 66528037642281) (lf 3154452519) (lf 3154452519)) (node (lf 417811) (lf 141304358904033) (lf 417811) (lf 417811)) (node (lf 745549) (lf 3219847) (lf 745549) (lf 745549))) (node (node (lf 5704425477) (lf 69825498701911) (lf 17047576702) (lf 5704425477)) (node (lf 468400752277356552) (lf 69826572574823) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 8389107771) (lf 3162407) (lf 8389107771) (lf 8389107771)) (node (lf 5436465223) (lf 1335420) (lf 5436465223) (lf 5436465223)))) (node (node (node (lf 1335443) (lf 15101206673) (lf 688195) (lf 1335443)) (node (lf 1269907) (lf 53332690051105) (lf 1269907) (lf 1269907)) (node (lf 3288719399) (lf 1153054011731837104) (lf 3288719399) (lf 3288719399)) (node (lf 4161142816) (lf 3195211) (lf 4161142816) (lf 4161142816))) (node (node (lf 4764917767) (lf 51682885550102) (lf 15435874388) (lf 4764917767)) (node (lf 417827) (lf 61029808136231) (lf 417827) (lf 417827)) (node (lf 3288703017) (lf 68727664771132) (lf 3288703017) (lf 3288703017)) (node (lf 12027664488512300269574) (lf 3309923) (lf 12027664488512300269574) (lf 12027664488512300269574))) (node (node (lf 9731956871) (lf 53332555767885) (lf 15772418144) (lf 9731956871)) (node (lf 6912532487) (lf 876643) (lf 6912532487) (lf 6912532487)) (node (lf 32988905898004) (lf 3187075) (lf 32988905898004) (lf 32988905898004)) (node (lf 1695939) (lf 9664692240) (lf 1695939) (lf 1695939))) (node (node (lf 188435) (lf 12913153249393756520526) (lf 188435) (lf 188435)) (node (lf 483373) (lf 69826438291503) (lf 483373) (lf 483373)) (node (lf 68723570810925) (lf 3162411) (lf 68723570810925) (lf 68723570810925)) (node (lf 7449731143) (lf 126455112319016) (lf 7449731143) (lf 7449731143)))) (node (node (node (lf 2483101701) (lf 5704933395) (lf 15033172035) (lf 2483101701)) (node (lf 999903581619568790) (lf 53332488618016) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 7449468967) (lf 1007715) (lf 7449468967) (lf 7449468967)) (node (lf 581699) (lf 3342667) (lf 581699) (lf 581699))) (node (node (lf 13356032135) (lf 999917878962077846) (lf 983124) (lf 13356032135)) (node (lf 1351717) (lf 495453140528185382) (lf 1351717) (lf 1351717)) (node (lf 7583703057) (lf 69827176546366) (lf 7583703057) (lf 7583703057)) (node (lf 15503909063) (lf 3178861) (lf 15503909063) (lf 15503909063))) (node (node (lf 3422724115) (lf 12839366271999406669900) (lf 15435915366) (lf 3422724115)) (node (lf 1035923583015338118) (lf 1941613) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 3355754518) (lf 3293443) (lf 3355754518) (lf 3355754518)) (node (lf 5436448837) (lf 688163) (lf 5436448837) (lf 5436448837))) (node (node (lf 712727) (lf 140202833862875) (lf 712727) (lf 712727)) (node (lf 1053944579064430754) (lf 132507192058063) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 516155) (lf 3309867) (lf 516155) (lf 516155)) (node (lf 62128917192783) (lf 548916) (lf 62128917192783) (lf 62128917192783)))) (node (node (node (lf 4630814725) (lf 50583239802900) (lf 16107724912) (lf 4630814725)) (node (lf 270353) (lf 9445746397715736690848) (lf 270353) (lf 270353)) (node (lf 12819226791) (lf 811059) (lf 12819226791) (lf 12819226791)) (node (lf 1613893) (lf 3277149) (lf 1613893) (lf 1613893))) (node (node (lf 2751537159) (lf 6376104027) (lf 126458199326806) (lf 2751537159)) (node (lf 10773132750418740527108) (lf 15503769766) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 434227) (lf 140754603065534) (lf 434227) (lf 434227)) (node (lf 972891882010476680) (lf 3285391) (lf 972891882010476680) (lf 972891882010476680))) (node (node (lf 3556941843) (lf 1826911) (lf 16108052592) (lf 3556941843)) (node (lf 216195324652584968) (lf 16175177933) (lf 216195324652584968) (lf 216195324652584968)) (node (lf 4228341787) (lf 3326235) (lf 4228341787) (lf 4228341787)) (node (lf 7315497029) (lf 15436374118) (lf 7315497029) (lf 7315497029))) (node (node (lf 14429642887) (lf 15101321431) (lf 14429642887) (lf 14429642887)) (node (lf 7315267629) (lf 8855513644349823500462) (lf 7315267629) (lf 7315267629)) (node (lf 8523341871) (lf 3178821) (lf 8523341871) (lf 8523341871)) (node (lf 15101206735) (lf 15033172020) (lf 15101206735) (lf 15101206735))))) (node (node (node (node (lf 1597573) (lf 132506252353741) (lf 983092) (lf 1597573)) (node (lf 2147663880) (lf 17114587351) (lf 2147663880) (lf 2147663880)) (node (lf 11611185293) (lf 508967238012370992) (lf 11611185293) (lf 11611185293)) (node (lf 4094042145) (lf 3293511) (lf 4094042145) (lf 4094042145))) (node (node (lf 2617319431) (lf 51682885648454) (lf 17047249022) (lf 2617319431)) (node (lf 15100813457) (lf 57731273252903) (lf 15100813457) (lf 15100813457)) (node (lf 1450033) (lf 8389615675) (lf 1450033) (lf 1450033)) (node (lf 1630279) (lf 3293535) (lf 1630279) (lf 1630279))) (node (node (lf 9731907717) (lf 53332555817045) (lf 14362312790) (lf 9731907717)) (node (lf 2751782919) (lf 1621357445551800360) (lf 2751782919) (lf 2751782919)) (node (lf 32988906012708) (lf 17249059040) (lf 32988906012708) (lf 32988906012708)) (node (lf 745551) (lf 9664102416) (lf 745551) (lf 745551))) (node (node (lf 5704687637) (lf 69825498701903) (lf 16107143280) (lf 5704687637)) (node (lf 792726454291169416) (lf 62129856897103) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 4094074925) (lf 3211559) (lf 4094074925) (lf 4094074925)) (node (lf 6376005711) (lf 17046986878) (lf 6376005711) (lf 6376005711)))) (node (node (node (lf 1597587) (lf 16174948497) (lf 1597524) (lf 1597587)) (node (lf 1794203) (lf 53332689952801) (lf 1794203) (lf 1794203)) (node (lf 4228259887) (lf 1085498367919390896) (lf 4228259887) (lf 4228259887)) (node (lf 4026925088) (lf 3244363) (lf 4026925088) (lf 4026925088))) (node (node (lf 4765048839) (lf 122060287959238) (lf 876628) (lf 4765048839)) (node (lf 811043) (lf 495453140528414790) (lf 811043) (lf 811043)) (node (lf 7583703085) (lf 68726725247036) (lf 7583703085) (lf 7583703085)) (node (lf 12027736546106338197510) (lf 3342691) (lf 12027736546106338197510) (lf 12027736546106338197510))) (node (node (lf 13892722831) (lf 68725987057749) (lf 131956428636256) (lf 13892722831)) (node (lf 88859811084653856798556166) (lf 1007723) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228276247) (lf 3195139) (lf 4228276247) (lf 4228276247)) (node (lf 1794255) (lf 426019) (lf 1794255) (lf 1794255))) (node (node (lf 5838659603) (lf 12913288357932669026382) (lf 5838659603) (lf 5838659603)) (node (lf 483375) (lf 110620845065368920025317422) (lf 483375) (lf 483375)) (node (lf 11658900734477227950124) (lf 3195179) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 7449862223) (lf 11275165736) (lf 7449862223) (lf 7449862223)))) (node (node (node (lf 4630585349) (lf 5839151123) (lf 15033983072) (lf 4630585349)) (node (lf 999903581619568782) (lf 141302345474265) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 7449600047) (lf 1007699) (lf 7449600047) (lf 7449600047)) (node (lf 680003) (lf 3293521) (lf 680003) (lf 680003))) (node (node (lf 7305658333200028598407) (lf 122060220711062) (lf 1015892) (lf 7305658333200028598407)) (node (lf 29140078370853) (lf 15973802182) (lf 29140078370853) (lf 29140078370853)) (node (lf 97318390276241) (lf 69827176415294) (lf 97318390276241) (lf 97318390276241)) (node (lf 14430036103) (lf 3309933) (lf 14430036103) (lf 14430036103))) (node (node (lf 5570224147) (lf 12839492374438441861196) (lf 15436054630) (lf 5570224147)) (node (lf 1384489) (lf 68727060930637) (lf 1384489) (lf 1384489)) (node (lf 4161060886) (lf 3326211) (lf 4161060886) (lf 4161060886)) (node (lf 6241787981) (lf 1335380) (lf 6241787981) (lf 6241787981))) (node (node (lf 5838659603) (lf 15101321435) (lf 5838659603) (lf 5838659603)) (node (lf 1417261) (lf 140203907735759) (lf 1417261) (lf 1417261)) (node (lf 516143) (lf 3326251) (lf 516143) (lf 516143)) (node (lf 62128917192781) (lf 1597492) (lf 62128917192781) (lf 62128917192781)))) (node (node (node (lf 13221568645) (lf 46734747664404) (lf 1597560) (lf 13221568645)) (node (lf 794657) (lf 13060772241828601151522) (lf 794657) (lf 794657)) (node (lf 11745419407) (lf 679987) (lf 11745419407) (lf 11745419407)) (node (lf 46734412128261) (lf 3342685) (lf 46734412128261) (lf 46734412128261))) (node (node (lf 1140924421) (lf 6376087635) (lf 14362173526) (lf 1140924421)) (node (lf 11611218085) (lf 66528037642343) (lf 11611218085) (lf 11611218085)) (node (lf 3959857203) (lf 140754602934462) (lf 3959857203) (lf 3959857203)) (node (lf 114362498449544) (lf 3342703) (lf 114362498449544) (lf 114362498449544))) (node (node (lf 5704425491) (lf 53332690034775) (lf 1015915) (lf 5704425491)) (node (lf 468400752277372964) (lf 16175177901) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 8254906427) (lf 3178789) (lf 8254906427) (lf 8254906427)) (node (lf 7315628109) (lf 1335403) (lf 7315628109) (lf 7315628109))) (node (node (lf 2214780949) (lf 140202833862863) (lf 2214780949) (lf 2214780949)) (node (lf 4094009381) (lf 9372026984762365821102) (lf 4094009381) (lf 4094009381)) (node (lf 17114325179) (lf 3227973) (lf 17114325179) (lf 17114325179)) (node (lf 16174948559) (lf 15435874356) (lf 16174948559) (lf 16174948559))))) (node (node (node (node (lf 1335431) (lf 123709085556881) (lf 1015860) (lf 1335431)) (node (lf 2147647496) (lf 17114587343) (lf 2147647496) (lf 2147647496)) (node (lf 15906349229) (lf 508966138500743216) (lf 15906349229) (lf 15906349229)) (node (lf 4161241136) (lf 3342663) (lf 4161241136) (lf 4161241136))) (node (node (lf 4764803079) (lf 51682885648406) (lf 14362001492) (lf 4764803079)) (node (lf 303139) (lf 61029808365639) (lf 303139) (lf 303139)) (node (lf 3288719401) (lf 68727664902236) (lf 3288719401) (lf 3288719401)) (node (lf 56630687948871) (lf 3318163) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 11342585993) (lf 68725987057755) (lf 126458870415456) (lf 11342585993)) (node (lf 6912548903) (lf 893035) (lf 6912548903) (lf 6912548903)) (node (lf 32988906012692) (lf 17248944352) (lf 32988906012692) (lf 32988906012692)) (node (lf 12175328519692063703106) (lf 9664364560) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 46732801122309) (lf 69825364451415) (lf 1015928) (lf 46732801122309)) (node (lf 96768366002340) (lf 62129856897071) (lf 96768366002340) (lf 96768366002340)) (node (lf 8389107765) (lf 3309863) (lf 8389107765) (lf 8389107765)) (node (lf 7449747535) (lf 11274715176) (lf 7449747535) (lf 7449747535)))) (node (node (node (lf 873787397950718084) (lf 5839167571) (lf 14362001475) (lf 873787397950718084)) (node (lf 990879889287708812) (lf 53332622934048) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 7449485359) (lf 1153054011731607728) (lf 7449485359) (lf 7449485359)) (node (lf 1597507) (lf 3260747) (lf 1597507) (lf 1597507))) (node (node (lf 11208302727) (lf 999917878962077846) (lf 1925204) (lf 11208302727)) (node (lf 1351843) (lf 495453140528414758) (lf 1351843) (lf 1351843)) (node (lf 3288670225) (lf 2089087) (lf 3288670225) (lf 3288670225)) (node (lf 14430101703) (lf 3211625) (lf 14430101703) (lf 14430101703))) (node (node (lf 7674566190327676371080) (lf 68725987057741) (lf 15033368672) (lf 7674566190327676371080)) (node (lf 127004935774343) (lf 1941739) (lf 127004935774343) (lf 127004935774343)) (node (lf 4161159206) (lf 3227907) (lf 4161159206) (lf 4161159206)) (node (lf 1794243) (lf 1335348) (lf 1794243) (lf 1794243))) (node (node (lf 188423) (lf 12913288357382577635406) (lf 188423) (lf 188423)) (node (lf 876603) (lf 110621361578709332567638062) (lf 876603) (lf 876603)) (node (lf 12685099180) (lf 3244331) (lf 12685099180) (lf 12685099180)) (node (lf 16040714383) (lf 11275305000) (lf 16040714383) (lf 16040714383)))) (node (node (node (lf 2483200005) (lf 51132995510293) (lf 15436636262) (lf 2483200005)) (node (lf 999903581619536014) (lf 8302034753247350751392) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 11879702695) (lf 1007667) (lf 11879702695) (lf 11879702695)) (node (lf 811075) (lf 3178845) (lf 811075) (lf 811075))) (node (node (lf 1122313) (lf 15101272279) (lf 17046683732) (lf 1122313)) (node (lf 29139809902597) (lf 15973802150) (lf 29139809902597) (lf 29139809902597)) (node (lf 132503030833321) (lf 69826371108926) (lf 132503030833321) (lf 132503030833321)) (node (lf 127008023109831) (lf 3342701) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 3025491222364862709779) (lf 15101305051) (lf 139653412798566) (lf 3025491222364862709779)) (node (lf 26940786663461) (lf 68727060930605) (lf 26940786663461) (lf 26940786663461)) (node (lf 1531963) (lf 3350935) (lf 1531963) (lf 1531963)) (node (lf 7315529805) (lf 14362632278) (lf 7315529805) (lf 7315529805))) (node (node (lf 5838659591) (lf 123710025162959) (lf 5838659591) (lf 5838659591)) (node (lf 3288703013) (lf 140203907735727) (lf 3288703013) (lf 3288703013)) (node (lf 1040447) (lf 3277117) (lf 1040447) (lf 1040447)) (node (lf 53331750395921) (lf 688180) (lf 53331750395921) (lf 53331750395921)))) (node (node (node (lf 11074117765) (lf 50583239688212) (lf 1015875) (lf 11074117765)) (node (lf 6509830161) (lf 15839297700) (lf 6509830161) (lf 6509830161)) (node (lf 16040452263) (lf 67076786634802) (lf 16040452263) (lf 16040452263)) (node (lf 1459208065340948484) (lf 3211615) (lf 1459208065340948484) (lf 1459208065340948484))) (node (node (lf 2751537157) (lf 8255168603) (lf 15772336214) (lf 2751537157)) (node (lf 774711505958748292) (lf 62129454243881) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 3557187603) (lf 1153061708313116862) (lf 3557187603) (lf 3557187603)) (node (lf 118761216065672) (lf 3252619) (lf 118761216065672) (lf 118761216065672))) (node (node (lf 46732801122323) (lf 69825498701915) (lf 1925244) (lf 46732801122323)) (node (lf 468396903785332744) (lf 1080994218401956012) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 12685107355) (lf 3309861) (lf 12685107355) (lf 12685107355)) (node (lf 15906480269) (lf 16107462768) (lf 15906480269) (lf 15906480269))) (node (node (lf 2214780937) (lf 15101321423) (lf 2214780937) (lf 2214780937)) (node (lf 7315234853) (lf 1974385) (lf 7315234853) (lf 7315234853)) (node (lf 17114325167) (lf 3293509) (lf 17114325167) (lf 17114325167)) (node (lf 123709085573265) (lf 876596) (lf 123709085573265) (lf 123709085573265))))))
set_option maxRecDepth 65536 in
private def p2545636 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcd2235c0650101 0x83c113446d8642 0xc9c18a821888df 0x11ce032814688e3) (w 0xc6c0a944758276 0x1cc04044778562 0x11ee18b815088f3 0x54223ec31d044d)) (q (w 0x83c10d447f8276 0x120e1e1838a8903 0x8ca242c17f01e5 0x5dc19a4233836a) (w 0x122609d8148890f 0x71c1b983a70721 0xd5c1ba439181e2 0x1074007437581e2))) (q (q (w 0x83c10e43e187c2 0x122e18e821c883b 0xcaa1b9c37301e1 0xb6c186448d8642) (w 0x12460bb814e891f 0xee2249c13b0289 0x125617681c70906 0xdbc24bc3bf069d)) (q (w 0x125c1c644998002 0x89224bc1c70002 0x5dc0c5449b84c6 0x127e09d814e893b) (w 0x67a1aac35706a9 0xe241abc34b06f6 0xc8419344a1838e 0x12960bb849e8947)))) (q (q (q (w 0xa3a253c171029d 0xc740a444a9813a 0x40c18444ab80ca 0x2740c44103861e) (w 0x3040aa44ad82ce 0x12c6039822a895f 0x11d2259c2d70651 0xd3c00044b582ce)) (q (w 0x83c24d434f86a2 0x126e039822886a3 0x59c19544b7841e 0x12ee0ed83268973) (w 0xe241a583b305b1 0x19424444bd838e 0x126624c80f0897f 0x194260c317028d))) (q (q (w 0x3c225cc4b902ce 0xc6c0a7436f86de 0x86c18a83268987 0xe361c681c6898b) (w 0x131e10c83150655 0xcd2264c0650291 0xd240004335862e 0x69424d434b8696)) (q (w 0xd5c1a444cb841e 0x2ac26443498002 0xa0c1a040ab814e 0xd5e03780848507) (w 0x54a266c20f0451 0xc0414844cf8276 0x8a418e81528603 0x134e030808689a3))))) (q (q (q (q (w 0x13560a383170655 0xe7a26bc17d0681 0x9be13781c70906 0xa4a0afc15f02dd) (w 0x9ec14b416f849a 0x9c6138822c8907 0xaca26cc3190561 0xc8419844db818e)) (q (w 0x3040d282ba8663 0x136626c822889bb 0x226fc209061d 0x9e4117435586aa) (w 0x138e13c823089c3 0xcf2272c3210665 0x121617884d7090a 0x135e079817d0679))) (q (q (w 0x34217dc2d105f5 0x2c406940d18162 0x34e16882fc8163 0x2fa168c2cf05bd) (w 0xb1c16c40af815e 0x2a605480cc817f 0x6aa066c191033d 0x64c0d6419f8326)) (q (w 0x6b616482ee8357 0xa7216cc2c905d9 0x29c05c429d8596 0x29e05380ba8173) (w 0x205dc3530001 0xdac0784001869a 0xbb61b680f085bf 0x71a078c37101e1)))) (q (q (q (w 0xe2c0e342ef8712 0xd361c781c685fb 0xa720e3c393038d 0xeac14e4353875a) (w 0xd8e1e08362853b 0xbba16fc3c105bd 0xf0c00042ef8782 0xbb61e182ec8003)) (q (w 0xdf217ec3c305f9 0xefc1d8436b877e 0x3c61dd80f086db 0xdfa1a6c3bb0699) (w 0xe9c1c24371874e 0xdfe1d3839486fb 0x2ea1c2c3a70749 0xde41b040bb874e))) (q (q (w 0xd6e1bc835a86c3 0xd621b4c37906d1 0x72c007435986f2 0xde620c800e8397) (w 0x3a0c7c18f001d 0x72400741998332 0x73e0e7800e8393 0x3a1c4c40d001d)) (q (w 0x1094007438b8842 0xe4e20d800e871f 0x3a1cac411001d 0x105400743a5882e) (w 0x3e1fa800e874f 0x742006c00d03a1 0x240e84005800a 0x7461ee83788013)))))) (q (q (q (q (q (w 0xd4a0c7c3d1031d 0x2b414e4353815a 0xa761ea8388815b 0xe3a1bcc3e30715) (w 0xf7c1c9438987ca 0xe3e1eb83948717 0xe9a1c9c3db0749 0xf3c007439587b2)) (q (w 0x4fc09e8498801f 0xb6c1028308874b 0xeae09d8146874f 0xeb620182e307f9) (w 0x125a1d8c1330315 0x51a1ddc2130422 0x1ac1a743bf8916 0xf0e06382ae8783))) (q (q (w 0x7ce0f981f5038d 0xc0a1e8c1410931 0x5421eac2c70592 0x50c0a8407d80fa) (w 0x5421ecc06b07af 0x3c41bb43dd863a 0x31c15840f182da 0xdde062815282db)) (q (w 0x118c00280090711 0x7d60fa829287bf 0x8ca1e0c06f0781 0xb34193423380f6) (w 0xfd6192832a87cb 0x10360ca81910431 0x552208c31b0561 0xf9220ac10d0216)))) (q (q (q (w 0x3e419643e5858e 0xfd60b183f481f3 0x21a20bc02b0561 0xab220cc03f00c6) (w 0x105a20dc1e903da 0x6cc15a40298052 0xd5a210c2f1082f 0x5c06f43578076)) (q (w 0x3e607d80f8884b 0xcf41a082f1068d 0x125e00681988917 0x75e0e981d708e1) (w 0x1262238c3bd05b1 0xbc415b44e782d2 0x49c0958372856f 0x14004838e89d3))) (q (q (w 0xad21c7c43f001a 0x84410c443f85e2 0x1a40d2822e8423 0x13b60bf833c89d7) (w 0xf7e231800d07bd 0xcda231c285086d 0x69411a44ef85c2 0x6d424b44f180d2)) (q (w 0x241c541b5835e 0x63224bc45b001a 0x6cc11744f382d2 0x48417d422f80d2) (w 0x106e20d82908243 0x2fc06683710769 0xed610d81010032 0x13d60ba80c9029d))))) (q (q (q (q (w 0x2ec1e080cb02a5 0xab227bc37306de 0x78e20d81e703c6 0xc4c1a082e1055d) (w 0x59c194441b8656 0x13ee16d831089f3 0x13f6123825d051d 0x13fe0b480f90319)) (q (w 0x5441ec80c907a1 0x82414d43d182aa 0x8f410d4501846e 0x19410e423d8476) (w 0x202281c191032a 0x4ec18f4505813a 0x142617b833e8a0f 0x142e17c81b10569))) (q (q (w 0xcfa286c2f10671 0xa1c19f450f8502 0x19423c451185ea 0x121e19084868a27) (w 0xfca28ac0a30535 0xcf2281c40b0a06 0x542090c3390242 0x4e4187451780e6)) (q (w 0x121e13184868a33 0x8ce13d82370465 0xb4228dc201052d 0x5a425942d18212) (w 0x96405082968967 0x4ec0bb81508a3b 0x1452290c0730a3f 0x95c12045158502)))) (q (q (q (w 0x148e0b381448483 0x2ba0fec1fd061d 0x1140dd40af820a 0x41623e8152808b) (w 0x24002800d0539 0x12404741bb885e 0x14424c430f84b2 0x53c27a815302e6)) (q (w 0x17c03383548933 0x131e12684c68a4b 0x149e0fd82010011 0x11f6039847d02a1) (w 0x116e22d8005092d 0xcb21d2c3a5028d 0x7bc17d449781fe 0x125c0a241238246))) (q (q (w 0xb411441ef82d6 0x11ba17dc07702a6 0xbd40fe449780e6 0x7d612581f483fb) (w 0xf4a294c09d0319 0x2b2055c3cd0156 0x65c1a940ad832e 0x77e0ef82d0832f)) (q (w 0x13ca168c0a5061d 0x9440eb430f825a 0x91412581c683af 0xd260558348848b) (w 0xd4e10a806d0451 0x4341e6c4c3055d 0x1cc041410d821e 0x130e036822687a7))))))) (q (q (q (q (q (q (w 0x14ae17e839f04d9 0x862230c42308c2 0xd541a481c70492 0x50c0a9452d8156) (w 0x12ec10c452f80ea 0x6427344bb84a2 0x2ac10d82190656 0x14c607b80a689cf)) (q (w 0x8d2299c35d014d 0x96414c453584f2 0x5a41954205840a 0x9c60d982708a6f) (w 0x6aa29cc47b0665 0x4f4239453b870e 0xd2e055834a827b 0xeea000c0ab0001))) (q (q (w 0x2ac1aa43bb8156 0xd3e055834e86ab 0xdca05dc0ab0175 0x2ac1ba43738156) (w 0xdbe055836e86eb 0xbb216fc0ab05bd 0x2ac1c842ed8156 0x11ce05584e88723)) (q (w 0xf02078c0ab01e1 0x2ac27b43c18156 0xf4605583d089d3 0xe9224cc0ab0931) (w 0x2ac29243a58156 0x13de1b580cc8157 0x149605d83670151 0xe5229ec0bb06e5)))) (q (q (q (w 0x112c00680050012 0x112e1aa81c6872b 0x14fe0a9831b055d 0x41c0484541818e) (w 0xe5c12941078212 0x9741c6410985de 0x4ec28b425384c2 0x4ec063814e85df)) (q (w 0x145e034847e872f 0x87a2a1c0650105 0x133a2a2c29f0336 0x31c0704547818e) (w 0x152e0d282b88a93 0x14ea082c0730209 0x2740c5453b86aa 0xcd619a814e8a9b))) (q (q (w 0xf7603983dd0935 0x124a22fc16708bd 0x1941df454f8166 0x153c14f819b085e) (w 0x5520cdc45f059e 0x66c20042cf8446 0x100612684b88337 0x104606384110921)) (q (w 0x10be0d4807709b1 0x117e1918249064d 0xcd2248c1710a1d 0x31c0bb8411059e) (w 0xb9e1738390859f 0x124a26cc3210651 0x16c274454f82ce 0xf041b7455180c2))))) (q (q (q (q (w 0x15560a0814e8aa7 0x120a2abc2df0765 0x82c14b4483846e 0xdbc062834e8ab3) (w 0xc8c11d83268ab7 0xa4412381f28abb 0x1c41aa4291851e 0xe6c12a455f80da)) (q (w 0x94268439b869a 0x222268c073004e 0xbb41b2408982b6 0x15860ea830682b7) (w 0x12ea0adc15b0151 0xc4c1574563841e 0x61c06b849e8acb 0x10be065842e8acf))) (q (q (w 0x61c24f80d70289 0x19c1a740d78276 0xec03880828ad3 0x9c01680e08ad7) (w 0x7b40f283048adb 0xec604d83b0860b 0x71c066823b0421 0x7ac19843818702)) (q (w 0x9522b7c269044a 0x15b411441c5838a 0xcaa12ac55f06aa 0xf422b6c2490646) (w 0x157c122457182ea 0x86c14582610102 0xb406f4573841e 0x37e038803b0452)))) (q (q (q (w 0xca22bac06d0691 0x6441a44325864a 0x37a036c06d0aef 0xd8412a83550a62) (w 0x9560bb833281bf 0xe0613681c30701 0xd22298c1d90691 0x542504349802a)) (q (w 0x1286114808303d2 0x15cc1458015010d 0x15ce107821d0436 0x764237823d0941) (w 0x15e6107821b043a 0xaac0aa457b80e6 0xe7c13681770a72 0x15f60f480010a76))) (q (q (w 0x13e22bfc3170975 0x12822c0c2c7059a 0x6442b583ff00da 0xb2c09f831e80db) (w 0x20c2bc8349059a 0x6442b585748943 0x8f42b5806d0942 0x86c10e81d90322)) (q (w 0x6aa036c497041e 0x5dc1678155018a 0x126c0f48073070e 0xfcc1c04191841e) (w 0x7a40c883a907fe 0x1941f980df0936 0x71a0c8c20f00ba 0x99c13483210ac6)))))) (q (q (q (q (q (w 0x1b40c88496859f 0x18c01f83d280db 0x274149406d80da 0x91410c81d30323) (w 0x18c02e80df038e 0x83c1f983ff0ae6 0x1b424b825d04c2 0x86c145851281bf)) (q (w 0x1b424b80df00ca 0x13bc15c406d841e 0xc7c1be80ac81bf 0x29c06e40ad8356) (w 0x58c19240a78222 0xd7c1b880cc8517 0xe0609883d4864b 0x38a1c3c0110849))) (q (q (w 0xc7a071c011002e 0x52a1eac2cd0596 0xd2212c0b502ca 0x14c410e40358096) (w 0x9241c644a18436 0x7040e2438d84a2 0x53c0ae831e838b 0x13be18b832682bb)) (q (w 0xe6e1cd81dd0ac1 0xe6a00fc01f015d 0x15a057c3050476 0xbc419d405780ea) (w 0x1d603a83d68677 0xcfa1cdc131060d 0xac4170831b094e 0x3ca1ebc0c709b6)))) (q (q (q (w 0x66c24240f38336 0x129e0cd84d6890b 0x22002c19b0009 0x66c00640098336) (w 0x6d60cd81b4801b 0x6aa0cdc19b0a4d 0x5040ae44d786fa 0x136e1f2845c82bb)) (q (w 0xdca289c005001d 0x8c070452782ea 0x3400483928a63 0x4ec17d4561800a) (w 0x144a2b9c0ab0ad7 0x1422289c00d0012 0x5fc079450982fe 0x15ce107857282ff))) (q (q (w 0xf0404284d1069d 0x1dc20a457580ba 0x5d403a818b069e 0x161627f83728b07) (w 0x74c146857504a5 0xa361fa858483a7 0x86400c840d03a5 0x74e2408191041e)) (q (w 0xcb2146c5830519 0x60c23d440d82ce 0x8640ed8563065a 0xc5c0a24575841e) (w 0x139c2b8853a8b07 0x8a429b83f509a2 0x7a424d44e7841e 0xaa41ba81968ae3))))) (q (q (q (q (w 0x1d4297831f02ea 0xe14146405380a6 0x1cc13685750742 0x8640e181c10032) (w 0x83c2b84197841e 0xb41e8853a8383 0x139c042818302aa 0x14dc039822900a6)) (q (w 0x704295823f0ada 0x86400c850303a6 0x65c1fa8481041e 0x14e240850303a6) (w 0x14c0cbc065080d 0x2e2029c20f0436 0x94429541c1864a 0x7a4029823b049a))) (q (q (w 0xfcc20381d3896e 0x93420981d2847f 0x22402b428d80a6 0x87400d834f00ea) (w 0x15ac09d85730292 0x91402bc35b041e 0x984125850304a6 0x22611f80530476)) (q (w 0x7641d480ab0439 0x2ae11d852b04da 0x7141ce80570731 0x83c2b5823b0156) (w 0xa34044850300af 0x2e2044c23f00a6 0x140c0e940ab86ba 0x224144805300ae)))) (q (q (q (w 0x14e24b823f0a06 0x15e0ba81290315 0x15ea044c1110151 0x4b405741298a06) (w 0xb3c0ce82d90432 0xbf400082ed077a 0xb4054836506d2 0x55415581130282)) (q (w 0x83c114853902a2 0x2a426b8366815f 0xcd40f582ab0226 0xac0368177066e) (w 0x14c237820f044a 0x1740318354833b 0x98c03680ae838b 0x1d4281826904ce))) (q (q (w 0x674039805302ee 0x1b607f814480a7 0x51c057c0fd0171 0x74e1ff8052833b) (w 0xb2c166820f0a0d 0x252029c1d300a6 0x7a413640958246 0x74e016853a8247)) (q (w 0x8fe12b82590019 0x79e18381e70605 0xa7a122c4ed094d 0x13e2125c2db0342) (w 0xefa129c1670982 0x59c1d5401b8036 0x54c0f481d2851b 0x74e107822908de)))))))) (q (q (q (q (q (q (q (w 0xa7e12882490721 0x632154c557017d 0x11e2099c09b0266 0x19423a82ef0306) (w 0x6a40d3844a8557 0x32e065853c8597 0x51c0a481650171 0x5cc0ba853c8173)) (q (w 0xb3e0b98526859b 0x128216cc073099d 0x11d209fc503027e 0x3ca057c4bf015e) (w 0x5f40bf430382fa 0x5fe05a814482fb 0xb9a01dc03b0109 0x8dc13842e585ca))) (q (q (w 0xb9e161838084e3 0x15220cac1950775 0x64c29d43078582 0xc960c98348863f) (w 0xb92165c1930595 0x32408642e58592 0x4360ca852c8193 0x15f20e9c50303a5)) (q (w 0x9c19243358326 0x2e61ae80b8864b 0xde04280370379 0xc7a0dec0a10531) (w 0x1cc24d8155005a 0x1d603a820f00c6 0xa661f882c108ad 0x1cc2bc826900e9)))) (q (q (q (w 0xa8c1124075892e 0x100c15e83fc844b 0x9fc02680968547 0xb842a583dc8693) (w 0x1cc25780730a72 0xbb21b3c17706b7 0x14941b2821507aa 0x134407e81590152)) (q (w 0xf4c1d581110026 0x4ec24482ef02a6 0x6ea054c0730a06 0x3dc0c6415983fe) (w 0xea0ddc1650296 0x74027403b80e2 0x854261401d8042 0x5ec061849e8043))) (q (q (w 0x1c603b8376809f 0x14320bdc37508e1 0xa1c28441ff84e6 0x157a10ac5110606) (w 0xb9c22c4273807e 0x6941118036850f 0x18402d8354806f 0xb9e17084908447)) (q (w 0x8b2181c0a50ab1 0xd9613c8355846e 0x2fa1b4c0c30ab5 0xf040a9437783b6) (w 0x4ec02d806106d2 0x8dc0d7822c8703 0x6dc15a422d84ee 0x4404041b785f2))))) (q (q (q (q (w 0xfd41b74011810a 0xcc15b427789fe 0x5ac0bf4033887e 0x3f607e80dc82ff) (w 0x86c01180150329 0xbe60408087043e 0x14f21ccc4150315 0x440428141004a)) (q (w 0xf641cc815102aa 0xe860b38186873b 0x6541c1815d05d9 0x504176415d833e) (w 0x6b401483b902a6 0x1472014c05302ba 0x774084415d840e 0x65612c851a8213))) (q (q (w 0x86a0cfc05f0ad1 0x11d414e41ad8426 0x1c1f1821382ce 0x3c176c0030016) (w 0xe003800b0006 0x2a2003c38106dd 0x6641aa400b80ca 0xe521aac27b0006)) (q (w 0x72c0e78355013a 0x8d21aac0030392 0x11ac14e4381850a 0xe4a1c1c00f06aa) (w 0xc0cc82bd0576 0xe0403483828727 0xe521c0c0030332 0x96c13d83370602)))) (q (q (q (w 0x4b41ce8069046a 0x63c0e881770316 0x7240e58199039e 0xe041c483550006) (w 0x17403180ba825b 0xad408f80d2831f 0x30416c40d38576 0xa741f080530726)) (q (w 0x7240e7812d071e 0x47e00780030396 0x62a096c3430a19 0x16c00041c9859e) (w 0x72e002811e8003 0x66c00681cf88b6 0x93c149419b8402 0xafc09880dc83a3))) (q (q (w 0x4c41d0429d818e 0x40407d818c8577 0xa3c0f281f8857f 0x57c04841f98526) (w 0x75c149408f811e 0x6bc0024091849a 0x1374115415f836a 0xcca082c073020a)) (q (w 0xda20d7c1770626 0x80c27d41b58282 0xc0603c800e85b3 0xcce0fd82710a25) (w 0x62a04ac0950681 0x105c1d6409f813e 0x83428c433785c2 0xc0603d8300841b)))))) (q (q (q (q (q (w 0x5fa000c0610001 0x12221aac4b3062e 0xe0626980610026 0xfe208fc11f0715) (w 0x7821c1c3f700a6 0xa940aa401f803e 0x54a1c5c07307ba 0xca2044c1510112)) (q (w 0x3ee0b4818701f6 0x7c4018811d01a1 0x28c1a440318572 0x61e1008332823b) (w 0xe620bdc2c902f5 0xf9413b41f182ea 0x20c19284cc84ef 0x1074107821b03b2))) (q (q (w 0x122406c80a88573 0x14c032813b02a6 0x41c04740d980e6 0x65c094408f83be) (w 0xd9c136410788ba 0x944124834d0746 0x64c10782890432 0x4a6266846f03d2)) (q (w 0x55404281830655 0x74c0168027062e 0x18c02e8217063e 0x7a40c981290af6) (w 0x41c26682a108de 0x1cc15580530546 0xbf2094c2ab07fe 0x364204419384d2)))) (q (q (q (w 0x158c133819281b3 0x101c1ff8321092e 0x96c25841938a06 0x36421f812d034a) (w 0x64a06cc1290542 0xb141d780d90016 0x14c09482ff01aa 0x7c125400b8542)) (q (w 0x6c4018401f85b6 0xc610482f304fe 0x36612b82750379 0xed410841938412) (w 0x70c124856d08be 0x66421f4197841e 0xf7c0068009000a 0xc00581290062))) (q (q (w 0x96400f403186ce 0x4a410480310342 0xd0c0ff400b8016 0xc5c17d81c4803f) (w 0x94425d83a90436 0x13340f4846104da 0x108c1078289092e 0x7c018c07308d2)) (q (w 0x4a41b3800b0472 0x6f611c80308017 0x14c22a81770715 0xb2403a41d38016) (w 0x14c0bb82550716 0x74e0e9832100eb 0xae20dec503037a 0x6a4297833500c6))))) (q (q (q (q (w 0x133424b8053054a 0xd0c0c941a980e6 0xcc20c9c1bd0252 0x65c01841bd844a) (w 0x41c09482ff0686 0xa240d484568063 0x4a417f81970016 0x6a42b041df820e)) (q (w 0x2c14481df03fa 0x41c0cb82d90326 0x77e018812905fe 0xdb40f8838d04ed) (w 0x114c1e482c50136 0x125c24d81a903d2 0x65c107805300e6 0x41c281800b0512))) (q (q (w 0x77c09c812905fe 0x15fc16541a98252 0xa94031805d02a6 0x14c0cb84cd0af6) (w 0xfac1f68073041e 0x2c09482ff0352 0x1d20d4c503020e 0x6a408383210a06)) (q (w 0xc9c061829e80eb 0x11ec07d815502ae 0x5c408c82d301e6 0x30e19f83090206) (w 0x6841028099006d 0x30a01bc25b0412 0xdc2b081fd05ea 0x7a40e980310532)))) (q (q (q (w 0x82424b84cd04b6 0xf6c06a81930252 0x1cc22981070a06 0x2c02980750582) (w 0xc604d818a8017 0xde046808b039d 0x1d6191823b0655 0x30e08881150565)) (q (w 0x11da00ec04d0039 0x57a026c2c1018e 0x23412040f3832a 0x3ac0b9839c8207) (w 0x30429740eb81de 0x236046809481df 0x30406382b708a9 0x2041398086812b))) (q (q (w 0x71c0f981d0822b 0x466148826104ba 0x117a094c09d02dd 0x55e1db81c7017e) (w 0x7c1a183a70a25 0x934203401f85e2 0xfd41ba415f851e 0x43c159416f82ae)) (q (w 0x30e061818b0216 0x99412f83f30979 0xfdc12683ff0952 0x87c0bb807c8217) (w 0x24425d81db063a 0x4040858321049a 0x934190832b064e 0x132c21f407d87ee))))))) (q (q (q (q (q (q (w 0xb0424383fd0812 0xfdc1fc8383020e 0xff2080c3e7080a 0xf9c20282c10842) (w 0xdec06182de8217 0x13fc2bb80cd0056 0xffc028809d0122 0xae1fb824d07ea)) (q (w 0xc5c25d85370051 0x54c0ba81eb054e 0xac29f8155009a 0xffc10d8219070e) (w 0x31c1fb824d080a 0x54c27882b08053 0x31c014831d0632 0xa1417f842107fa))) (q (q (w 0x404204810b07ce 0xae0ba82de8053 0x101c17f807d0051 0x64066402987f6) (w 0xdac0f98211047a 0xa4c187827706ea 0x27402b81f5051e 0xffc203824d07ea)) (q (w 0xfdc1fd840307e6 0x53405640198052 0x89c2b7846d00ee 0x83c1318351037a) (w 0xfec1fb832100a6 0xbfc19b4029880e 0x49404f83c4809b 0x100c1a2830b041a)))) (q (q (q (w 0xb8425182d3009a 0xa41fc817709ca 0x6420383f7049a 0xff2014c3fb065e) (w 0x1cc11581a7020a 0x102026c3fb04c2 0x214008835909a2 0x75c1fb401180e6)) (q (w 0xfcc1ff8011038e 0x13f4026801901aa 0xfda008c40707f6 0x440fb81c7038a) (w 0x13f4042808109a2 0x1cc02683f307fe 0xfec04e840707f6 0xfda008c3fb0322))) (q (q (w 0xfec2038011049a 0xfdc04e815e8023 0x13dc13b401987f6 0x5ba020c09d00ae) (w 0xffc086404d89fe 0x1340f8806f07e6 0x18c02e82110082 0x4a40f282f904de)) (q (w 0xfcc1ff824d0122 0x27400c80110052 0x4620383fb07ee 0xb0420884eb02a9) (w 0xff200cc177018e 0x9ec1708019082e 0xfe411b840709ca 0x440bb83f70016))))) (q (q (q (q (w 0xfe200cc3e7080a 0x4412d827908fa 0x642048011025a 0x10624880108053) (w 0x10241a182f10052 0x14d2014c0110032 0x5b4026c3f9034a 0x55418d806900e6)) (q (w 0x10141608041029e 0x132028c011018e 0x14fc159806900e6 0x31c008805105c2) (w 0xa41fe84050582 0xf9c00c84090686 0xf3c25340198022 0xa600882790686))) (q (q (w 0x39c074802f0161 0x640148137017a 0x2c1fb402985ee 0x1014014802f87f2) (w 0xc41e240298022 0x6426f820d024a 0xa400883430082 0x128c145829e8053)) (q (w 0xb4c07d82eb05d2 0xf12018c32109ca 0x49409c849d0136 0xc418640198032) (w 0xfdc00c8209080e 0xff400883f307fe 0x66014840902ee 0x6417084e5080d)))) (q (q (q (w 0x66014840902ee 0xfd412882490929 0x8dc117402981da 0xa40bd811302aa) (w 0x3ec13d846d03da 0xd6c1fc83f709ca 0xffc0bb84070642 0xa8417f801107e6)) (q (w 0x9f400f40298032 0x640148409025a 0xbc20240198022 0x440c3801f8022) (w 0xc610580108053 0x7ec050808d0a25 0x9e41d881710402 0x100c204801f0022))) (q (q (w 0xa401883c50032 0xc60e681208053 0x14540088237003d 0x10601480110812) (w 0x8cc0798045001d 0x102400f8279079e 0x4412b80110146 0x3c00e8512801f)) (q (w 0x1e4180825904ae 0xa4051801f09c6 0x4402082950812 0x4400f80a30906) (w 0x1741fb400f8052 0xe41b7834f0102 0x3ac0f8830f007a 0xfcc1ff809b010a)))))) (q (q (q (q (q (w 0x64201800f078a 0x8dc079400f880e 0xa611b8230803b 0x102400f801104f2) (w 0x34a007c00f00d2 0xfdc00583f9045a 0xcbc00c8011080a 0xeb4272401f801e)) (q (w 0x3c0bb84070032 0x6cc017401f803e 0x4600f8011080a 0x7c0d281af0559) (w 0x4415183fd075a 0x3e00784050032 0x6d2008c06b09d1 0x41c21a40198286))) (q (q (w 0x40a017c445003f 0xe041e0403984ea 0x2cc1698544807b 0x11941268489098a) (w 0x116218804180ca 0x11fc0a981110195 0x2c215404d8276 0x58409e40518876)) (q (w 0x1de0d1800480bb 0x46203cc16906e9 0x1a411a407d822a 0x640aa40858a3e) (w 0xb3200cc50302a2 0x4ec28180d700e2 0x116c00481ca80e3 0x23612c823f04ae)))) (q (q (q (w 0x1b60b5806d0651 0x140c0bf80070755 0x5cc01540078276 0x27e14282448057) (w 0xda051c247051d 0x24c04b815d0096 0x4c0434037823a 0x13e407b85828097)) (q (w 0x24e0b282bf031a 0x87204bc20702b1 0x5600a80130956 0x6e033801b0295) (w 0x4ec0a9804f0aa5 0x2dc05a849f02f2 0x2b60fd819a809f 0x140405682710061))) (q (q (w 0x1e2018c2790536 0x2fc2ae407982c6 0x422058c26b0386 0x2f624684d900ea) (w 0x1e41d483b70161 0xba417580fb017a 0xc84272846d05c6 0x884144840b085a)) (q (w 0x148400740b182ee 0xc6c0b640bd884e 0xb8427240c3829e 0x5dc05e842b082e) (w 0x34e256800e8197 0x5dc05e80b10852 0x31c06140b18196 0x13e40ee80be817b))))) (q (q (q (q (w 0x2aa05fc1670656 0xec11140ab8056 0x56a01dc119022a 0x133c049805b09d2) (w 0x24e0f880eb0276 0x2941058237052d 0x32e0f281568187 0xfbc073c4b5001d)) (q (w 0x13c25f40e987d2 0x67c01682ac809f 0x13541b783130aca 0xb60b383f50656) (w 0x1be035806f0695 0x133c2a180250111 0x2bc1ae836300de 0x2260d98364804b))) (q (q (w 0x14a012c13b0049 0x1d405140af8586 0x28e10480ac80eb 0xaa2018c2370061) (w 0x65c08340ad858e 0x56031801481d7 0x3a2031c13501d1 0x11c07440ed826e)) (q (w 0x10e02180e8808f 0x3a2067c0cf01d1 0x35406840e581ca 0xde4109800e81a3) (w 0x3a608d80d081ab 0xbc400181990569 0x522079c389023e 0x20e03080830026)))) (q (q (q (w 0x33207dc31d027d 0x2ea066c21d03b2 0x1032080c18f035a 0x10fc2264103849a) (w 0x14aa082c44f0586 0xa0c1ca410983aa 0x1134178824b0a16 0xb0416180b3088e)) (q (w 0x89a06dc0e101b6 0x111a085c22903d2 0xb3c2aa410d856e 0x432087c12b08e6) (w 0xca2086c0c1018e 0x31c1e641138626 0xb740768310822b 0x2400280d481db))) (q (q (w 0x5c419e4005801a 0x362c0845c8013 0xb92008c1bb0021 0xd02016c02d05aa) (w 0x1bc05c40d585c2 0x27403283810102 0x392037c5030276 0x5f424f80630182)) (q (w 0x202031c2ed02e2 0x114201ec503007a 0x1be03780b9896a 0xefc12880ff0381) (w 0x12e4129801b0296 0x120a00dc06502ce 0x90c05080390146 0x13840c185168147))))))))) (q (q (q (q (q (q (q (w 0xe41b7801d007a 0x11540b284f50142 0x19425a847500ba 0x9e4176800d0276) (w 0x10d2006c06f046e 0x3dc055406f82ce 0x5c04e85290312 0x4ec2168145028e)) (q (w 0x3400bc42900de 0xfd40f7804c81cb 0x18c01b824300d2 0x18402d80b30186) (w 0x4ec1d584930142 0x4cc21a83c7008e 0x8dc13c840b085a 0x3421580e50862))) (q (q (w 0x27a006c00d00de 0x34104834301da 0xba006c2ed01ca 0xde006847502ce) (w 0xa3421783810125 0x10a404e843500e6 0x109c215840b085a 0x9b2026c00d006e)) (q (w 0xc5419182270216 0x4274839f00da 0x10bc041817300b6 0x4ec177828d09ea) (w 0x10b4197843500e6 0xdc213842b0816 0x60268289001a 0x92c10a80d90009)))) (q (q (q (w 0x824176854f0166 0xd0c07684350686 0xaf421880170412 0x3c01b842b0002) (w 0x6fc12b801c8003 0x82c0238303014a 0x12a006c2370006 0x11442448025013a)) (q (w 0xa8400d80650a06 0xf41b7401d8002 0x22400d802e804b 0x143200dc01d0002) (w 0x3a00ec34304f2 0x1ec01a401b8036 0xd60dc80cf0086 0x3ca00bc01b002d))) (q (q (w 0x1240f0808b00ee 0x234002808f05a2 0xd401c832f036e 0xf1c0508039012e) (w 0x59c146813300b2 0x5c00084350862 0x2ac29140358036 0x15ac18a806d0276)) (q (w 0x16c26781110a4a 0xbbc054807300c2 0x4ec21a8035084e 0x102c21680010542) (w 0xa0419c401b8036 0x5c00d834305e2 0xdba000c00f0002 0x10641e0842500ae))))) (q (q (q (q (w 0x19402e809d08d6 0x5e00082870a06 0xaea00dc009072d 0xa1400d84550012) (w 0xb200dc001068e 0x15b408184f507ea 0x10ec126816702fe 0xb0c057801b005e)) (q (w 0x414385030276 0xa200dc0b90082 0x6c13c854700d2 0x12d422a40298002) (w 0xa3401740298052 0x4c05a8499005b 0x151c183829d0046 0x10f4098813b018e))) (q (q (w 0xa40288441081e 0x6e000801b0016 0x2e2014c19f0749 0x1142264017802e) (w 0x22400d4017802e 0x14c42674017802e 0x5d41b4836f0052 0x19c1aa80d702e6)) (q (w 0xbc0b383ab00be 0x4c421e840f0586 0x6e0008017015e 0x2c08384010899) (w 0x5e00b801b0882 0x5542a0817101a9 0x5c007401b818e 0x1a413c801a802f)))) (q (q (q (w 0x8dc00dc2790462 0x22421540298582 0xde00b8434806b 0xd1c23180090a99) (w 0x4218832f0262 0xd2004c0170852 0x2416182370036 0x2600080170862)) (q (w 0x10b421a809d0075 0x109c00084310816 0x6e00480170852 0xd8403c80e3014d) (w 0x14a408c807d02d2 0xb0c098854d013a 0x10b4214801b006e 0x109c00084310816))) (q (q (w 0x89a00dc0170012 0xe6c0f3832d0212 0x12cc16b83150646 0xf4a01ac13102d2) (w 0x6aa01cc03f01c6 0xda40108353060a 0x5cc09880c7018a 0x1cc01a82cf06fa)) (q (w 0x38426880ba8043 0xd416780210a5e 0xb0c098803900e6 0x4c401a80390032) (w 0xa2401b80730586 0x102c2188009084e 0x5c1978001085a 0x108422340098036)))))) (q (q (q (q (q (w 0x109401240178582 0x5cc0008065013a 0x115200cc45d02ea 0x2400082c10842) (w 0x25407e80f08037 0x117400d80190a52 0x5d40b980010012 0x6e01585328033)) (q (w 0x93426383770659 0xa3c06582928043 0xecc01081830122 0x5cc281802b06ea) (w 0x5a412684db02ea 0xbfc00c80258a52 0xbfc012802f0012 0xf0c22340198012))) (q (q (w 0xc4c1a0848b05c2 0xca412880ac804b 0x4c00d40358656 0x43406d803781ba) (w 0x5c400482ff017e 0x112401583b30002 0x5c42288001004a 0x5c00c8439050a)) (q (w 0x6400480010872 0x12dc0758122802f 0xb3c1c28017092e 0x112400482ff065e) (w 0x43406e40178032 0xa14012832901fe 0x400480530872 0x10e2015c45102d2)))) (q (q (q (w 0x41421081a5096e 0x2400082c1088e 0xe401580168073 0xcf200bc1710032) (w 0x2400cc34304f2 0xee1a1833a8057 0x6a01ec02908a9 0xc6c0098499005a)) (q (w 0xf5c15780dd004e 0xbc40288307018e 0x10f4140850f05c2 0x241a181710056) (w 0x5c00580010a06 0xac01d80508017 0x4e00480010582 0x31c06e80b5001d))) (q (q (w 0x64140848500a2 0xd0c009800b01ea 0x40018171002e 0x2e2a680038012) (w 0x111a00bc0d50229 0x400580170916 0x3a200bc2850006 0x55200cc2b70066)) (q (w 0x6e18380c700fe 0x5c00d8019088d 0xc00080090316 0x153421c40178016) (w 0x5e0298003002e 0xc2013c13b02fd 0x62c04c80090686 0x142015c003002e))))) (q (q (q (q (w 0x2417082f1022a 0x64028402d8002 0x241a1833f0036 0x4015802d0316) (w 0x5c1408003002e 0x6e2108008802f 0xae27784bb0159 0x2e00b800b0071)) (q (w 0x14401880990315 0x241a182c10006 0x6400580170002 0x400b800b0026) (w 0x2440fc40038012 0xdfc1d98021030a 0x9341fa837305be 0x63c03585048017))) (q (q (w 0x43a009c5030176 0x1064009809508ba 0xc004809d06ae 0x2a009c4510002) (w 0x136c005c12f024e 0xc00bc24d01f2 0x86000800905fe 0xc5c18e81410055)) (q (w 0xd414280248057 0x4ac0b881730302 0x50414f802a804b 0x45405e814f03d6) (w 0x31c2248503004a 0x111c21c812b0192 0xbfc02980130042 0x8600080030012)))) (q (q (q (w 0x115412680f90015 0xc16082ff08a6 0x8401c80010012 0x5c009400b8036) (w 0x2417f80010006 0xc00584388007 0xc01c400b80a6 0x401e80038016)) (q (w 0xbc0048003003a 0x44c0f1400381ce 0x13ca005c391015a 0x59c00340138256) (w 0xc1a003c17502e6 0x106a00bc0c7006e 0x60403a800b049e 0x5cc0ba8007002e))) (q (q (w 0x10b400482ff02e2 0x4c06380030816 0x10d40698001013a 0xc19784630006) (w 0x1e001842b0852 0x2e063838708f1 0x2ea00bc10f0391 0x10b400980170016)) (q (w 0x10bc063852f0816 0x10d404e80030002 0x1c21384290856 0x5c424540078006) (w 0xa142a781670ace 0x40038003086a 0x1c407782b68017 0x153c0b38027016e))))))) (q (q (q (q (w 0x240058427086a 0x40038003085a 0x40148007801e 0x150417381548017) (w 0x31c005842700e6 0x2400383430006 0x64287400b8002 0xc005842b05e2)) (q (w 0x2400383430002 0x14101848e800f 0x6406881170506 0x6c401982b705e2) (w 0xb042158009087e 0x60018001000e 0x4ec27a80110a09 0xe041d58161013a))) (q (q (w 0x9342194003813a 0x28c227400588ce 0x12e42194005800a 0x13a002c467000a) (w 0xaac2214007818e 0x11a2002c433000a 0x4ec2a840098002 0x20401180868017)) (q (w 0x30412d80de8023 0x6cc0bb84a5010a 0x1114002800908aa 0x5840054013803e) (w 0x4ec27a850302ca 0x3dc0b9800a802f 0x5c0c681890926 0x13d4281809d0006)))) (q (q (w 0x67426440038276 0x332005c06501f6 0xd2c1b8810100aa 0x194005835d06be) (w 0x2040438011002a 0x1174001400b80ca 0x9ec00640038026 0x107c005809b0796)) (q (w 0x10d4003802f08a2 0x117420f80130006 0x10da001c0050012 0x19405840018002) (w 0x19400280010006 0x414680028003 0x1e 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2545636 : (runProg 5 (evenMask 217) (s2545636,get4 s2545636 0) p2545636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h27 h28 h32 h44 h58 h59 h64 h76 h78 h79 h91 h96 h100 h114 h116 h122 h188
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
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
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
  have u92 := (R (R (R (R (R Z1443 u76 76) u90 90) u91 91) u96 96) u124 124)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2545636 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u100 Z2048 100),(R Z4045 u90 90),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u79 Z2418 79),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1085 21),Z2869,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u32 Z1608 32),Z3641,(R u32 Z1608 32),(R u32 Z1608 32)⟩⟩,⟨⟨(R u65 Z68 65),Z2170,(R Z4100 u126 126),(R u65 Z68 65)⟩,⟨(R u79 (R u78 Z807 78) 79),Z2594,(R u79 (R u78 Z807 78) 79),(R u79 (R u78 Z807 78) 79)⟩,⟨(R u85 Z1170 85),(R u57 Z3106 57),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u114 (R u100 Z1750 100) 114),Z3753,(R u114 (R u100 Z1750 100) 114),(R u114 (R u100 Z1750 100) 114)⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z2325 u105 105) u125 125),Z4129,(R Z164 u36 36)⟩,⟨Z936,Z2656,Z936,Z936⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z3263 u123 123) u125 125),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u37 Z1873 37),Z3866,(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩,⟨⟨(R u12 Z473 12),Z2387,Z4160,(R u12 Z473 12)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2806,(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨(R u32 Z1501 32),Z3496,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z1957,(R Z4012 u124 124),Z1957,Z1957⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u100 Z2054 100),(R Z4049 u90 90),(R u65 Z27 65)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z2435,(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u85 Z1112 85),(R Z2906 u116 116),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z3661,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z4115 u106 106),(R u1 Z102 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2610,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u32 Z1191 32),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1785,Z3757,Z1785,Z1785⟩⟩,⟨⟨(R u78 Z288 78),Z2335,Z4135,(R u78 Z288 78)⟩,⟨(R u27 Z954 27),(R u37 (R u21 Z2716 21) 37),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z3317,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u101 Z1890 101),Z3911,(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩,⟨⟨Z512,Z2399,(R Z4167 u126 126),Z512⟩,⟨(R (R Z1041 u92 92) u116 116),Z2823,(R (R Z1041 u92 92) u116 116),(R (R Z1041 u92 92) u116 116)⟩,⟨(R u32 Z1515 32),Z3506,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u37 Z1969 37),(R Z4023 u106 106),(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z2070 57),Z4084,(R u1 Z37 1)⟩,⟨(R u78 Z723 78),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R u21 Z1140 21),(R Z2911 u116 116),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3668,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z2219 u105 105) u123 123),(R Z4120 u106 106),(R u65 Z126 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z2618 u59 59) u179 179),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u32 Z1200 32),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u100 Z1797 100),Z3795,(R u100 Z1797 100),(R u100 Z1797 100)⟩⟩,⟨⟨(R u1 Z408 1),Z2346,(R Z4139 u126 126),(R u1 Z408 1)⟩,⟨(R Z983 u91 91),(R u101 (R u85 Z2742 85) 101),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z3322,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3991,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨(R u12 Z521 12),Z2409,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2837,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1553,Z3522,Z1553,Z1553⟩,⟨Z2009,Z4033,Z2009,Z2009⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z2138 u44 44) u58 58) u170 170),Z4093,(R u1 Z44 1)⟩,⟨Z777,Z2485,Z777,Z777⟩,⟨(R u85 Z1157 85),(R u57 Z2926 57),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3745,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u12 Z146 12),Z2276,Z4124,(R u12 Z146 12)⟩,⟨(R Z906 u50 50),(R (R Z2643 u113 113) u116 116),(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1227,(R (R Z3258 u123 123) u125 125),Z1227,Z1227⟩,⟨Z1811,Z3820,Z1811,Z1811⟩⟩,⟨⟨Z459,(R u78 Z2370 78),Z4154,Z459⟩,⟨Z993,(R Z2776 u50 50),Z993,Z993⟩,⟨(R u21 Z1449 21),Z3359,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u37 Z1910 37),Z4000,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R u79 Z551 79),Z2414,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u21 Z1078 21),Z2849,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u27 Z1566 27),Z3613,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2034 u36 36),(R Z4040 u90 90),(R Z2034 u36 36),(R Z2034 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u100 Z2049 100),(R Z4046 u90 90),(R u65 Z22 65)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u79 Z2424 79),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1106 85),(R (R Z2881 u64 64) u184 184),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u32 Z1609 32),Z3644,(R u32 Z1609 32),(R u32 Z1609 32)⟩⟩,⟨⟨(R u1 Z90 1),Z2188,Z4101,(R u1 Z90 1)⟩,⟨(R u79 Z812 79),Z2600,(R u79 Z812 79),(R u79 Z812 79)⟩,⟨(R u85 Z1171 85),(R u57 Z3111 57),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u114 Z1757 114),Z3754,(R u114 Z1757 114),(R u114 Z1757 114)⟩⟩,⟨⟨Z173,Z2329,(R Z4130 u124 124),Z173⟩,⟨(R u27 Z941 27),Z2665,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z3298,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u37 Z1875 37),Z3868,(R u37 Z1875 37),(R u37 Z1875 37)⟩⟩,⟨⟨(R u12 Z474 12),Z2388,Z4161,(R u12 Z474 12)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2811,(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨(R u32 Z1504 32),Z3498,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u37 Z1959 37),(R Z4014 u126 126),(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u100 Z2055 100),(R Z4081 u106 106),(R u65 Z31 65)⟩,⟨(R u79 (R u78 Z645 78) 79),Z2439,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u21 Z1130 21),(R Z2907 u116 116),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z3663,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z4117 u106 106),(R u1 Z103 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2613,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u32 Z1193 32),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z1787 u36 36),Z3773,(R Z1787 u36 36),(R Z1787 u36 36)⟩⟩,⟨⟨(R u79 Z331 79),Z2340,Z4136,(R u79 Z331 79)⟩,⟨(R u27 Z956 27),(R u37 (R u21 Z2719 21) 37),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z3318,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R u101 Z1894 101),(R Z3916 u126 126),(R u101 Z1894 101),(R u101 Z1894 101)⟩⟩,⟨⟨(R u27 (R u12 Z515 12) 27),(R Z2404 u15 15),(R u27 (R u12 Z515 12) 27),(R u27 (R u12 Z515 12) 27)⟩,⟨(R u21 Z1046 21),Z2824,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1518,Z3517,Z1518,Z1518⟩,⟨(R u37 Z1970 37),Z4027,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z2074 57),Z4085,(R u1 Z38 1)⟩,⟨(R u79 Z773 79),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u79 Z773 79),(R u79 Z773 79)⟩,⟨(R u21 Z1142 21),(R u57 Z2923 57),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3670,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u65 Z130 65),(R Z2221 u123 123),(R (R Z4121 u106 106) u124 124),(R u65 Z130 65)⟩,⟨Z883,(R (R Z2619 u59 59) u179 179),Z883,Z883⟩,⟨(R u32 Z1202 32),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u100 Z1799 100),Z3810,(R u100 Z1799 100),(R u100 Z1799 100)⟩⟩,⟨⟨(R u1 Z414 1),(R Z2351 u14 14),Z4148,(R u1 Z414 1)⟩,⟨(R Z988 u91 91),Z2753,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z3325,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩,⟨(R u37 Z1906 37),(R Z3995 u106 106),(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨(R u27 (R u12 Z522 12) 27),Z2411,(R u27 (R u12 Z522 12) 27),(R u27 (R u12 Z522 12) 27)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2838,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u32 (R u27 Z1554 27) 32),Z3524,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2019,(R Z4036 u90 90),Z2019,Z2019⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z2140 u44 44) u58 58) u170 170),Z4096,(R u1 Z45 1)⟩,⟨(R u32 (R u12 Z794 12) 32),Z2486,(R u32 (R u12 Z794 12) 32),(R u32 (R u12 Z794 12) 32)⟩,⟨(R u85 Z1166 85),(R u57 Z2927 57),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1712,Z3746,Z1712,Z1712⟩⟩,⟨⟨(R u12 Z149 12),(R u37 Z2278 37),Z4126,(R u12 Z149 12)⟩,⟨(R Z908 u50 50),(R (R (R Z2644 u113 113) u116 116) u123 123),(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z3259 u123 123) u125 125),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u100 Z1866 100),Z3823,(R u100 Z1866 100),(R u100 Z1866 100)⟩⟩,⟨⟨(R u12 Z462 12),Z2382,Z4155,(R u12 Z462 12)⟩,⟨(R (R Z1010 u28 28) u148 148),(R u114 Z2791 114),(R (R Z1010 u28 28) u148 148),(R (R Z1010 u28 28) u148 148)⟩,⟨(R u21 Z1461 21),Z3449,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u37 Z1911 37),Z4004,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨(R u79 Z556 79),(R u79 Z2415 79),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u21 Z1080 21),Z2855,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u27 Z1571 27),Z3632,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u100 Z2042 100),(R Z4041 u90 90),(R u100 Z2042 100),(R u100 Z2042 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2051,(R (R Z4047 u90 90) u124 124),(R u65 Z23 65)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u79 Z2427 79),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1108 85),(R (R Z2884 u64 64) u184 184),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u32 Z1620 32),Z3649,(R u32 Z1620 32),(R u32 Z1620 32)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z2191 u44 44) u59 59) u171 171),Z4102,(R u1 Z91 1)⟩,⟨(R u78 Z818 78),Z2604,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1182,(R u57 Z3112 57),Z1182,Z1182⟩,⟨Z1765,Z3755,Z1765,Z1765⟩⟩,⟨⟨(R u100 Z180 100),Z2330,(R Z4131 u126 126),(R u100 Z180 100)⟩,⟨(R u27 Z944 27),(R (R Z2670 u36 36) u50 50),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z3313 u96 96) u124 124) u126 126),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R u37 Z1879 37),(R Z3901 u90 90),(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩,⟨⟨(R u12 Z475 12),Z2390,(R Z4163 u126 126),(R u12 Z475 12)⟩,⟨(R Z1036 u92 92),Z2812,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u32 Z1511 32),Z3500,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u37 Z1960 37),Z4016,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u100 Z2056 100),(R Z4082 u106 106),(R u65 Z32 65)⟩,⟨(R u79 (R u78 Z648 78) 79),Z2444,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u21 Z1131 21),(R Z2908 u116 116),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z3665,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z2217 u105 105) u123 123),(R Z4118 u106 106),(R u1 Z104 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z2615 u59 59) u179 179),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u32 Z1197 32),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z1788 u36 36),Z3774,(R Z1788 u36 36),(R Z1788 u36 36)⟩⟩,⟨⟨(R u79 Z335 79),Z2341,Z4137,(R u79 Z335 79)⟩,⟨Z959,(R u37 (R u21 Z2720 21) 37),Z959,Z959⟩,⟨(R u27 Z1353 27),Z3319,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u101 Z1895 101),(R Z3983 u90 90),(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R u12 Z516 12),(R Z2406 u15 15),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u21 Z1050 21),Z2829,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R Z1525 u14 14),Z3519,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u37 Z1972 37),Z4028,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z2080 57),Z4086,(R u1 Z39 1)⟩,⟨(R u79 Z774 79),Z2473,(R u79 Z774 79),(R u79 Z774 79)⟩,⟨(R u21 Z1144 21),(R u57 Z2924 57),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3694,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨Z139,(R (R Z2222 u105 105) u123 123),(R (R Z4122 u106 106) u126 126),Z139⟩,⟨Z894,(R (R (R Z2641 u113 113) u116 116) u123 123),Z894,Z894⟩,⟨Z1220,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1220,Z1220⟩,⟨(R u100 Z1800 100),Z3816,(R u100 Z1800 100),(R u100 Z1800 100)⟩⟩,⟨⟨(R u1 Z421 1),(R Z2353 u14 14),(R Z4152 u126 126),(R u1 Z421 1)⟩,⟨Z989,Z2767,Z989,Z989⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z3327,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩,⟨(R u37 Z1907 37),(R Z3996 u106 106),(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R u27 Z528 27),(R u79 Z2412 79),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1076,Z2840,Z1076,Z1076⟩,⟨(R u32 (R u27 Z1558 27) 32),Z3525,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨Z2025,(R Z4037 u90 90),Z2025,Z2025⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z4098 u124 124),(R u65 Z65 65)⟩,⟨(R u32 (R u12 Z796 12) 32),(R Z2511 u50 50),(R u32 (R u12 Z796 12) 32),(R u32 (R u12 Z796 12) 32)⟩,⟨(R u85 Z1167 85),(R u57 Z2928 57),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1730,Z3749,Z1730,Z1730⟩⟩,⟨⟨(R u12 Z152 12),(R u37 Z2287 37),Z4127,(R u12 Z152 12)⟩,⟨(R u114 Z922 114),Z2652,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R u57 Z1242 57),(R (R Z3260 u123 123) u125 125),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u100 Z1867 100) u116 116),Z3825,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩⟩,⟨⟨(R u12 Z463 12),Z2383,(R Z4158 u126 126),(R u12 Z463 12)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u114 Z2792 114),(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u21 Z1462 21),Z3488,(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨(R u37 Z1913 37),Z4007,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R u12 Z566 12),Z2416,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u21 Z1081 21),Z2856,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u79 Z1595 79),Z3635,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u100 Z2043 100),(R Z4043 u90 90),(R u100 Z2043 100),(R u100 Z2043 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2052,(R (R Z4048 u90 90) u126 126),(R u65 Z26 65)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u79 Z2428 79),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1111 85),(R (R Z2885 u64 64) u184 184),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z3651,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z4114 u106 106),(R u1 Z92 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2606,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u32 Z1187 32),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1782,Z3756,Z1782,Z1782⟩⟩,⟨⟨(R u100 Z186 100),Z2332,Z4134,(R u100 Z186 100)⟩,⟨(R u27 Z945 27),(R u37 (R u21 Z2710 21) 37),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z3316 u96 96) u124 124) u126 126),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z3907 u106 106),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨Z479,Z2394,(R (R Z4165 u124 124) u126 126),Z479⟩,⟨(R (R Z1037 u92 92) u116 116),Z2813,(R (R Z1037 u92 92) u116 116),(R (R Z1037 u92 92) u116 116)⟩,⟨(R u32 Z1513 32),Z3505,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u37 Z1961 37),(R Z4017 u90 90),(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2067 57),Z4083,(R (R u65 Z34 65) u69 69)⟩,⟨(R u78 Z719 78),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u21 Z1133 21),(R Z2910 u116 116),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1659,Z3666,Z1659,Z1659⟩⟩,⟨⟨(R u65 Z117 65),(R Z2218 u105 105),(R Z4119 u106 106),(R u65 Z117 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z2616 u59 59) u179 179),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u32 Z1199 32),Z3211,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u100 Z1796 100),Z3794,(R u100 Z1796 100),(R u100 Z1796 100)⟩⟩,⟨⟨Z401,Z2343,(R Z4138 u124 124),Z401⟩,⟨Z972,(R u101 (R u85 Z2736 85) 101),Z972,Z972⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z3321,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩,⟨(R u101 Z1898 101),(R Z3984 u90 90),(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩,⟨⟨(R u27 (R u12 Z520 12) 27),(R Z2408 u15 15),(R u27 (R u12 Z520 12) 27),(R u27 (R u12 Z520 12) 27)⟩,⟨(R u21 Z1057 21),Z2830,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),Z3521,(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,⟨(R u101 Z2000 101),(R Z4032 u126 126),(R u101 Z2000 101),(R u101 Z2000 101)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2135,Z4090,(R u1 Z43 1)⟩,⟨(R u79 Z775 79),Z2483,(R u79 Z775 79),(R u79 Z775 79)⟩,⟨(R u85 Z1156 85),(R u57 Z2925 57),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3742,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z141,(R u100 Z2254 100),(R Z4123 u106 106),Z141⟩,⟨Z897,(R (R (R Z2642 u113 113) u116 116) u123 123),Z897,Z897⟩,⟨Z1221,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1221,Z1221⟩,⟨Z1808,Z3817,Z1808,Z1808⟩⟩,⟨⟨(R Z429 u137 137),(R u78 Z2359 78),Z4153,(R Z429 u137 137)⟩,⟨Z990,Z2768,Z990,Z990⟩,⟨Z1447,Z3328,Z1447,Z1447⟩,⟨(R u37 Z1908 37),Z3998,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨(R u27 Z532 27),Z2413,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u21 Z1077 21),Z2841,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u32 (R u27 Z1560 27) 32),Z3602,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨Z2026,(R (R Z4039 u90 90) u106 106),Z2026,Z2026⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z4099 u126 126),(R u65 Z67 65)⟩,⟨(R u32 Z797 32),(R (R u114 (R Z2590 u113 113) 114) u116 116),(R u32 Z797 32),(R u32 Z797 32)⟩,⟨(R u85 Z1168 85),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R (R Z1735 u36 36) u50 50),Z3752,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩⟩,⟨⟨(R u12 Z155 12),(R u37 Z2290 37),Z4128,(R u12 Z155 12)⟩,⟨(R Z930 u90 90),Z2654,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u57 Z1245 57),(R Z3261 u125 125),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u100 Z1869 100) u116 116),Z3854,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩⟩,⟨⟨Z469,Z2385,(R Z4159 u126 126),Z469⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z2803 u126 126),(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u85 Z1481 85),Z3495,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z1941 101),Z4010,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨(R u12 Z570 12),(R u79 Z2417 79),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R u21 Z1083 21),Z2859,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u79 Z1599 79),Z3639,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2046,(R Z4044 u90 90),Z2046,Z2046⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2545636 ok2545636)
