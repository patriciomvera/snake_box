import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2691715 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080185396) (lf 57349) (lf 57349)) (lf 6912548903) (lf 14027432133) (lf 7584210991)) (node (node (lf 40134926016521) (lf 138553901154406) (lf 40134926016521) (lf 40134926016521)) (lf 15906218149) (lf 14698602707) (lf 8389615707)) (node (lf 1220755) (lf 101716973740197) (lf 6510338135) (lf 3211553)) (node (lf 990895282853200012) (lf 811075) (lf 128108608643271) (lf 3219847))) (node (node (node (lf 873787397950718084) (lf 15301640259) (lf 873787397950718084) (lf 873787397950718084)) (lf 216195324652584968) (lf 5302181903) (lf 62129789829168)) (node (lf 13758505101) (lf 11745419407) (lf 1108007568553951430) (lf 141304224768221)) (node (lf 47830433718279) (lf 311318) (lf 53332689952801) (lf 3326251)) (node (lf 1319065) (lf 1630279) (lf 136904835915945) (lf 10939990040))) (node (node (node (lf 13221601413) (lf 15301640264) (lf 13221601413) (lf 13221601413)) (lf 128105521160329) (lf 53331750412361) (lf 1007715)) (node (lf 44532435656713) (lf 3288670225) (lf 14832853147) (lf 141304224751857)) (node (lf 18143619751945) (lf 12819325083) (lf 1153045214564941984) (lf 3244363)) (node (lf 1466531) (lf 1035941177349128326) (lf 1925347) (lf 12080930868))) (node (node (node (lf 13355835527) (lf 126458870415456) (lf 13355835527) (lf 13355835527)) (lf 1532079) (lf 123709085573265) (lf 1728691)) (node (lf 5570224147) (lf 434227) (lf 1810651) (lf 3326211)) (node (lf 1269907) (lf 12685058221) (lf 130307766132933) (lf 3293535)) (node (lf 95119098552453) (lf 1794253) (lf 139104396091621) (lf 16912769148)))) (node (node (node (node (lf 548871) (lf 126455917625396) (lf 548871) (lf 548871)) (lf 88859811084653856798556166) (lf 15906480325) (lf 132507192058063)) (node (node (lf 79791760605864921497911300) (lf 16644923512) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8707709976289488437388) (lf 14765670548) (lf 16980599003)) (node (lf 1253525) (lf 103916265447589) (lf 12913153249393756520526) (lf 3227941)) (node (lf 14966546575) (lf 1859779) (lf 131407143297191) (lf 98965710602256))) (node (node (node (lf 4630585349) (lf 876611) (lf 4630585349) (lf 4630585349)) (lf 26391030824968) (lf 14027448519) (lf 141303419347177)) (node (lf 13758734477) (lf 16040452239) (lf 1108007568553853078) (lf 141304224522429)) (node (lf 10256777027746147745798) (lf 136901614182553) (lf 53332622835744) (lf 3350935)) (node (lf 15100813465) (lf 47833655336967) (lf 136905372803241) (lf 13087473688))) (node (node (node (lf 7231862348606289805445) (lf 16107044936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118005452542083208) (lf 62127843418185) (lf 811059)) (node (lf 6493974569610265067656) (lf 91882494582086001678942224) (lf 9224371956933029675162) (lf 141304157634800)) (node (lf 17593863929864) (lf 1548349) (lf 6913040483) (lf 3178833)) (node (lf 55528357437477) (lf 43985364631620) (lf 62129722662989) (lf 1335368))) (node (node (node (lf 7305658333200028598407) (lf 136354475212896) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1053944579064430754) (lf 132505178579089) (lf 16577781975)) (node (lf 10403111059) (lf 417811) (lf 1843421) (lf 3326217)) (node (lf 14698111123) (lf 1135011022429913260) (lf 1062977070778040484) (lf 3342691)) (node (lf 125905424130181) (lf 1925327) (lf 139104396091565) (lf 11274879016)))) (node (node (node (node (lf 1204357) (lf 136351522422836) (lf 1204357) (lf 1204357)) (lf 127005338427527) (lf 15906480269) (lf 1080995317913600174)) (node (node (lf 84122371432581) (lf 138554572243056) (lf 84122371432581) (lf 84122371432581)) (lf 3154436111) (lf 1761367) (lf 2072701)) (node (lf 12147925125) (lf 846777897163571348) (lf 15101321431) (lf 3227943)) (node (lf 999903581619536014) (lf 55530236715013) (lf 9076843046387410583718) (lf 117657408552976))) (node (node (node (lf 4630683653) (lf 16107044931) (lf 4630683653) (lf 4630683653)) (lf 128104984289447) (lf 14966972615) (lf 141303419314353)) (node (lf 113809185431687) (lf 3288719377) (lf 8255152219) (lf 1153060609606779068)) (node (lf 14429659287) (lf 136351858360472) (lf 123710025113761) (lf 3293509)) (node (lf 15100813457) (lf 98530627489893313900199942) (lf 1117024664621465768) (lf 125354526933016))) (node (node (node (lf 2617434119) (lf 125358687682646) (lf 2617434119) (lf 2617434119)) (lf 483373) (lf 53331750363153) (lf 2023651)) (node (lf 7674638256168252850312) (lf 97318390276241) (lf 1567305453124927564) (lf 3162371)) (node (lf 6789122479188201341064) (lf 4094074925) (lf 1876069) (lf 3227987)) (node (lf 29140078338053) (lf 43985364615176) (lf 62129722466349) (lf 15301640227))) (node (node (node (lf 40133852209159) (lf 15772450916) (lf 40133852209159) (lf 40133852209159)) (lf 4094009381) (lf 1080978823360118928) (lf 141303956185273)) (node (lf 29138736029715) (lf 837768498751226002) (lf 16980353229) (lf 3277077)) (node (lf 14832328845) (lf 491552) (lf 1892455) (lf 3342701)) (node (lf 6641602578041397330052) (lf 1679437) (lf 8855504637150434525356) (lf 126455112319016)))) (node (node (node (node (lf 1335431) (lf 14362001475) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 6376005711) (lf 62129856946225)) (node (lf 756683911430455428) (lf 12819243183) (lf 51682885648454) (lf 68727664902204)) (node (lf 1237015) (lf 3422871575) (lf 1008928926708973774) (lf 3195179)) (node (lf 53328528744465) (lf 13758931077) (lf 136904835916005) (lf 15771762704))) (node (node (node (lf 11074084997) (lf 16912449603) (lf 11074084997) (lf 11074084997)) (lf 128105521160357) (lf 14966972559) (lf 8892402629997261095088)) (node (lf 13892706439) (lf 62125695672361) (lf 4501428942933745877018) (lf 8188182622)) (node (lf 1253401) (lf 549472143847866394) (lf 141302345474209) (lf 3293511)) (node (lf 417827) (lf 118211393151111) (lf 876643) (lf 131951596797976))) (node (node (node (lf 10134560903) (lf 131955757547606) (lf 10134560903) (lf 10134560903)) (lf 1417379) (lf 101553901283135817486237712) (lf 2056403)) (node (lf 3422724115) (lf 797232803100295312) (lf 15101305051) (lf 3252619)) (node (lf 828750302635278472) (lf 11658900734477227950124) (lf 59380406698020) (lf 3277149)) (node (lf 88253503491431971867082756) (lf 745539) (lf 110016824881924623630630956) (lf 1925283))) (node (node (node (lf 40133852209157) (lf 15435915366) (lf 40133852209157) (lf 40133852209157)) (lf 12685025453) (lf 12470404365078690807826) (lf 136905708339384)) (node (lf 10268876947) (lf 32988906012692) (lf 1826911) (lf 3277079)) (node (lf 12684796045) (lf 1597507) (lf 60480052543558) (lf 3309935)) (node (lf 1368103) (lf 6241755205) (lf 7584211047) (lf 136350717116456))))) (node (node (node (node (node (lf 155653) (lf 117659824472116) (lf 155653) (lf 155653)) (lf 56627600613383) (lf 14832771277) (lf 7449927759)) (node (node (lf 40134926082057) (lf 16107044971) (lf 40134926082057) (lf 40134926082057)) (lf 12684992653) (lf 14430134419) (lf 8389615675)) (node (lf 12147925139) (lf 101716973740181) (lf 6510338127) (lf 3244321)) (node (lf 990895282853150860) (lf 1614019) (lf 131407277777095) (lf 83572547584016))) (node (node (node (lf 1089541) (lf 15302418532) (lf 1089541) (lf 1089541)) (lf 26391030841380) (lf 7449862223) (lf 62129789599792)) (node (lf 112711552868493) (lf 16040452263) (lf 999917328870719638) (lf 139105067180253)) (node (lf 5838675991) (lf 101716973658265) (lf 53332555735073) (lf 3178801)) (node (lf 1319057) (lf 47834058006599) (lf 136905372803301) (lf 92369177608216))) (node (node (node (lf 11074183301) (lf 15435874376) (lf 11074183301) (lf 11074183301)) (lf 6789194545579406164104) (lf 62127843434569) (lf 1007699)) (node (lf 2951623176328392572936) (lf 7583703081) (lf 16846151899) (lf 141304224751841)) (node (lf 17593863946260) (lf 16845889723) (lf 9445746397716005126304) (lf 3260747)) (node (lf 1859747) (lf 40136939708425) (lf 2056427) (lf 548899))) (node (node (node (lf 11208417415) (lf 15033262176) (lf 11208417415) (lf 11208417415)) (lf 1925295) (lf 132505178595473) (lf 1126035161941164210)) (node (lf 10134659219) (lf 3959857203) (lf 16980353243) (lf 3350935)) (node (lf 1532059) (lf 139100905971885) (lf 128108474179749) (lf 3318163)) (node (lf 125905692598437) (lf 1925325) (lf 132507057823949) (lf 98967321215016)))) (node (node (node (node (lf 548883) (lf 12080472116) (lf 548883) (lf 548883)) (lf 96218610196615) (lf 13758931085) (lf 132507192058031)) (node (node (lf 84122371432583) (lf 16912449643) (lf 84122371432583) (lf 84122371432583)) (lf 1433647) (lf 14094467220) (lf 16980598971)) (node (lf 99516071190661) (lf 103916265447573) (lf 123710025195735) (lf 3309861)) (node (lf 855771900466610318) (lf 1613893) (lf 9076870068535266394310) (lf 9664225296))) (node (node (node (lf 1409392645) (lf 1925187) (lf 1409392645) (lf 1409392645)) (lf 97318121824421) (lf 14966989007) (lf 132507057856721)) (node (lf 918828891648401540) (lf 1450033) (lf 9076798001593970114710) (lf 139104127525053)) (node (lf 10268893331) (lf 101716906541208) (lf 53332488618016) (lf 3178821)) (node (lf 15100813457) (lf 56629748359175) (lf 1117024664621465828) (lf 10201137176))) (node (node (node (lf 1105927) (lf 16643981384) (lf 1105927) (lf 1105927)) (lf 8560118009301034123400) (lf 62128917192781) (lf 679987)) (node (lf 7674566190327676371080) (lf 97318524493969) (lf 1810525) (lf 141304157634784)) (node (lf 101715094462613) (lf 4094124085) (lf 106993846205060452603936802) (lf 3211601)) (node (lf 29139809902597) (lf 360328107062231048) (lf 62129722662957) (lf 14362001443))) (node (node (node (lf 1122313) (lf 138553498501216) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 132506252353681) (lf 2039929)) (node (lf 12013723795) (lf 12550840499) (lf 139103322218701) (lf 3326223)) (node (lf 12684894363) (lf 12819316910) (lf 1044961022799544484) (lf 3178861)) (node (lf 99517413499013) (lf 1794243) (lf 139104127590605) (lf 117659019165736)))) (node (node (node (node (lf 1335429) (lf 138550545711156) (lf 1335429) (lf 1335429)) (lf 783718705347707014) (lf 8707854109071898083468) (lf 1076488969238724782)) (node (node (lf 92918464454789) (lf 138555109113976) (lf 92918464454789) (lf 92918464454789)) (lf 7449468967) (lf 52232641470535) (lf 68727732019293)) (node (lf 1220741) (lf 828761849185206420) (lf 15101321423) (lf 3309863)) (node (lf 999903581216882830) (lf 11953832472922519257092) (lf 9076870068535266164902) (lf 123154966773776))) (node (node (node (lf 4630814725) (lf 16107724912) (lf 4630814725) (lf 4630814725)) (lf 101716168335497) (lf 16040714439) (lf 132506789224625)) (node (lf 11745239183) (lf 7583703087) (lf 6376087635) (lf 1139548160517701820)) (node (lf 118207768879239) (lf 1531963) (lf 141302345490593) (lf 3342661)) (node (lf 123705863905425) (lf 98531217785703672605851654) (lf 1925227) (lf 126454038577176))) (node (node (node (lf 4764917767) (lf 126458199326806) (lf 4764917767) (lf 4764917767)) (lf 483375) (lf 62127843385361) (lf 2023635)) (node (lf 7674638256168252833928) (lf 132503030833321) (lf 1567320846489067610) (lf 3187075)) (node (lf 720660063086346376) (lf 8389107765) (lf 59930162520101) (lf 3277139)) (node (lf 55528894341157) (lf 630851) (lf 68726792429645) (lf 15302156388))) (node (node (node (lf 40134925950983) (lf 131956697071716) (lf 40134925950983) (lf 40134925950983)) (lf 7315234853) (lf 1728595) (lf 140754200477928)) (node (lf 29138736029701) (lf 1482805) (lf 1810637) (lf 3293461)) (node (lf 12684894357) (lf 4026925088) (lf 61029808365607) (lf 3211631)) (node (lf 8412490009117514285188) (lf 5436448837) (lf 9298240007368015970476) (lf 11275165736)))) (node (node (node (node (lf 1597575) (lf 14362894422) (lf 1597575) (lf 1597575)) (lf 26940786663461) (lf 7449747535) (lf 62129856716849)) (node (lf 756688309476966532) (lf 11879702671) (lf 51682885648406) (lf 68727664771132)) (node (lf 1677910035) (lf 409638) (lf 1843297) (lf 3244331)) (node (lf 6509830169) (lf 125907840311429) (lf 128108608659625) (lf 131951059927056))) (node (node (node (lf 13221568645) (lf 16913031292) (lf 13221568645) (lf 13221568645)) (lf 128104447385737) (lf 16040714383) (lf 9445818464107209818288)) (node (lf 13892968591) (lf 3288702993) (lf 14967087323) (lf 999534)) (node (lf 18143619768341) (lf 12819341499) (lf 141302345375905) (lf 3342663)) (node (lf 811043) (lf 127007486173319) (lf 1007723) (lf 136349643374616))) (node (node (node (lf 11208302727) (lf 136353804124246) (lf 11208302727) (lf 11208302727)) (lf 1532077) (lf 101553901350691461298487312) (lf 2056371)) (node (lf 5570207763) (lf 1080961229026328744) (lf 139103322218715) (lf 3260675)) (node (lf 828750302635262088) (lf 12685107381) (lf 486444291670442020) (lf 3293533)) (node (lf 88255274378863047984037892) (lf 12175328519692063703106) (lf 110016382146554406048989228) (lf 16107044899))) (node (node (node (lf 40134925950981) (lf 15772467302) (lf 40134925950981) (lf 40134925950981)) (lf 15906250925) (lf 1761491) (lf 140754200363192)) (node (lf 99516071190675) (lf 29140413874196) (lf 53332690034775) (lf 3293463)) (node (lf 846764701211852940) (lf 565315) (lf 60480052543526) (lf 3342703)) (node (lf 3154452519) (lf 7315497029) (lf 62129856897103) (lf 138549740404776))))) (node (node (node (node (node (lf 548869) (lf 123157382692916) (lf 548869) (lf 548869)) (lf 6912598055) (lf 15906513101) (lf 7449927727)) (node (node (lf 79790579942186610048679940) (lf 16108052592) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906349229) (lf 14161584277) (lf 1007707)) (node (lf 10268876933) (lf 103915996995749) (lf 6376087639) (lf 3326241)) (node (lf 14966595727) (lf 1630403) (lf 128108608413863) (lf 10939924496))) (node (node (node (lf 1409359877) (lf 15435874371) (lf 1409359877) (lf 1409359877)) (lf 22542538801160) (lf 7449731087) (lf 62129655382064)) (node (lf 11610988677) (lf 12819226767) (lf 1108007568553951382) (lf 141304224653533)) (node (lf 5838659603) (lf 136901614280873) (lf 53332622934096) (lf 3211569)) (node (lf 1843361) (lf 56630151028807) (lf 132506789388457) (lf 98966247473176))) (node (node (node (lf 13221666949) (lf 876616) (lf 13221666949) (lf 13221666949)) (lf 8560118009301034123428) (lf 62128917192783) (lf 1007667)) (node (lf 114908697059465) (lf 62125695639569) (lf 14967070875) (lf 141304224686305)) (node (lf 13745371906056) (lf 12550824091) (lf 1153045214564843680) (lf 3293515)) (node (lf 1351717) (lf 44535120453641) (lf 1941613) (lf 1335363))) (node (node (node (lf 13355901063) (lf 15772418144) (lf 13355901063) (lf 13355901063)) (lf 1532067) (lf 132506252353741) (lf 16712130791)) (node (lf 10403094675) (lf 3557187603) (lf 15101305037) (lf 3227913)) (node (lf 1794203) (lf 16980091061) (lf 130307497435301) (lf 3342687)) (node (lf 99517145063557) (lf 1695939) (lf 132507057823917) (lf 11274838056)))) (node (node (node (node (lf 9518817198302440767492) (lf 15772057652) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338443943) (lf 15906611405) (lf 132507191861423)) (node (node (lf 92918464454791) (lf 16913358972) (lf 92918464454791) (lf 92918464454791)) (lf 3288719399) (lf 120960373522580) (lf 16846119099)) (node (lf 10268876933) (lf 101716973625493) (lf 15101321435) (lf 3326245)) (node (lf 999887088542466190) (lf 55530505183301) (lf 9076870068535266394278) (lf 13087408144))) (node (node (node (lf 2483134469) (lf 1597547) (lf 2483134469) (lf 2483134469)) (lf 101716168335525) (lf 16040730831) (lf 141303419347121)) (node (lf 1216014783430647814) (lf 3288719401) (lf 6376104027) (lf 1153060609606910172)) (node (lf 118207768879251) (lf 136351858458792) (lf 141302345490653) (lf 3195205)) (node (lf 10805780625) (lf 56630687948871) (lf 1080992019110461608) (lf 117657945423896))) (node (node (node (lf 2617319431) (lf 16912449608) (lf 2617319431) (lf 2617319431)) (lf 8560118009301034107016) (lf 53331750395921) (lf 67076786634802)) (node (lf 7674638247921714299016) (lf 132503030849705) (lf 68725987057755) (lf 141304157569248)) (node (lf 101715094462601) (lf 8389107771) (lf 15504023779) (lf 3293521)) (node (lf 55528894308389) (lf 40136872591368) (lf 68727060930637) (lf 14362632278))) (node (node (node (lf 40133315338247) (lf 126459138850916) (lf 40133315338247) (lf 40133315338247)) (lf 4094042157) (lf 1080987069898670284) (lf 141303956300009)) (node (lf 7748434236364146507923) (lf 12148170899) (lf 15101305037) (lf 3178773)) (node (lf 12684845205) (lf 4094042145) (lf 1062975421309026468) (lf 3195245)) (node (lf 125906229502117) (lf 1925339) (lf 139104127590573) (lf 123156577386536)))) (node (node (node (node (lf 1597573) (lf 589891) (lf 1597573) (lf 1597573)) (lf 1035923583082487970) (lf 1695823) (lf 1974385)) (node (lf 92919001325701) (lf 495422350444249102) (lf 52232641470487) (lf 68726792364093)) (node (lf 1482901) (lf 846776247694688404) (lf 14967070935) (lf 3326247)) (node (lf 1318945) (lf 11953940561512599404548) (lf 9076870067985174806694) (lf 125353990062096))) (node (node (node (lf 9463472261) (lf 16643981379) (lf 9463472261) (lf 9463472261)) (lf 97318121808009) (lf 13893165199) (lf 9445818464107210014928)) (node (lf 13892722831) (lf 62125695688721) (lf 8255168603) (lf 1153060608667254972)) (node (lf 14429642899) (lf 4094124083) (lf 141302345474257) (lf 3211591)) (node (lf 303139) (lf 98531217821735768159698950) (lf 893035) (lf 10201423896))) (node (node (node (lf 4765048839) (lf 14362173526) (lf 4765048839) (lf 4765048839)) (lf 10994736881380318609442) (lf 62128917192721) (lf 2023603)) (node (lf 1543675923) (lf 132503030833297) (lf 1567320846287716428) (lf 3195139)) (node (lf 828750302635278484) (lf 8389107757) (lf 59930162274341) (lf 3342675)) (node (lf 55528357404677) (lf 745549) (lf 68726792429613) (lf 15436374118))) (node (node (node (lf 13745036271621) (lf 136354743648356) (lf 13745036271621) (lf 13745036271621)) (lf 7315365933) (lf 6107619411) (lf 1153058410315186360)) (node (lf 1243006692703223812) (lf 33538661720085) (lf 2072797) (lf 3211543)) (node (lf 14832377997) (lf 393248) (lf 56631493189671) (lf 3244399)) (node (lf 8412526037914533249156) (lf 6241787981) (lf 9298226494919463764140) (lf 15771959336)))) (node (node (node (node (lf 1335443) (lf 15033172035) (lf 1335443) (lf 1335443)) (lf 26940786663433) (lf 6375989319) (lf 62129722499121)) (node (lf 9731940485) (lf 16040468655) (lf 47834259308566) (lf 68726725247036)) (node (lf 47830433718291) (lf 409622) (lf 53332690051153) (lf 3260715)) (node (lf 6509830161) (lf 15369543813) (lf 136905372803303) (lf 136349106503696))) (node (node (node (lf 10000375941) (lf 14362001480) (lf 10000375941) (lf 10000375941)) (lf 101716705222793) (lf 8781650092566125265038) (lf 9445818464106941382832)) (node (lf 927837190414786694) (lf 7583703085) (lf 14832853203) (lf 999518)) (node (lf 13745439023113) (lf 12685107355) (lf 1153045214564942032) (lf 3162443)) (node (lf 1351843) (lf 127008023044231) (lf 1941739) (lf 138548666662936))) (node (node (node (lf 13355786375) (lf 138552827412566) (lf 13355786375) (lf 13355786375)) (lf 1925293) (lf 101553901350691461298454544) (lf 1859795)) (node (lf 1812127763) (lf 1080961229026328720) (lf 15101305051) (lf 3293443)) (node (lf 155035032051730) (lf 139100906021045) (lf 55531914428452) (lf 3211615)) (node (lf 88255274414894044026257412) (lf 1695949) (lf 110016824881924623630434348) (lf 16107462768))) (node (node (node (lf 22541666230281) (lf 131956831289446) (lf 22541666230281) (lf 22541666230281)) (lf 12684992677) (lf 1794259) (lf 2056315)) (node (lf 10268876947) (lf 32988905898004) (lf 6510338139) (lf 3195163)) (node (lf 990879889287708812) (lf 581699) (lf 56631426072614) (lf 3252619)) (node (lf 56628003282983) (lf 7315628109) (lf 62129856897071) (lf 12080144436))))) (node (node (node (node (node (lf 155655) (lf 125356405981236) (lf 155655) (lf 155655)) (lf 6912532487) (lf 14832738501) (lf 110620845065368920025317422)) (node (node (lf 79791760533807327459983364) (lf 16643981419) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15906218125) (lf 14765670596) (lf 1007675)) (node (lf 12147957909) (lf 99517816152213) (lf 6376054863) (lf 3178789)) (node (lf 12819062927) (lf 1728707) (lf 127008828350631) (lf 92368640737296))) (node (node (node (lf 2483101701) (lf 15436636262) (lf 2483101701) (lf 2483101701)) (lf 26391030841352) (lf 4058707078566841466894) (lf 141303419363565)) (node (lf 13758472325) (lf 16040583343) (lf 1108003719927611542) (lf 141304224653501)) (node (lf 5838659591) (lf 136901614280857) (lf 53332622934048) (lf 3277117)) (node (lf 10805780625) (lf 56630687899719) (lf 136904835899561) (lf 10201096216))) (node (node (node (lf 13221798021) (lf 1925192) (lf 13221798021) (lf 13221798021)) (lf 8560081976655523119240) (lf 53331750395977) (lf 811091)) (node (lf 114909770817673) (lf 7583703057) (lf 14698569883) (lf 141303956250849)) (node (lf 17593863946248) (lf 16845856923) (lf 1153045214430625952) (lf 3342667)) (node (lf 29140078370853) (lf 44535120437257) (lf 68727060930661) (lf 1597603))) (node (node (node (lf 13356032135) (lf 131956428636256) (lf 13356032135) (lf 13356032135)) (lf 1925307) (lf 123709085556881) (lf 16712130775)) (node (lf 12013707411) (lf 483379) (lf 16980386013) (lf 3293449)) (node (lf 14698373275) (lf 16980091053) (lf 1062977070778040516) (lf 3309923)) (node (lf 125906229469349) (lf 1794255) (lf 139104396091597) (lf 13087604776)))) (node (node (node (node (lf 1106053) (lf 131953475846196) (lf 1106053) (lf 1106053)) (lf 127004935774343) (lf 14832738445) (lf 131407143362735)) (node (node (lf 92919001325703) (lf 136355548954736) (lf 92919001325703) (lf 92919001325703)) (lf 7449485359) (lf 14765555860) (lf 1135045110511911098)) (node (lf 12147957909) (lf 846777897163571364) (lf 123710025162959) (lf 3211559)) (node (lf 999903581619568790) (lf 42336097181701) (lf 8781695141208057757862) (lf 9664266256))) (node (node (node (lf 2483200005) (lf 1925315) (lf 2483200005) (lf 2483200005)) (lf 101716705222823) (lf 14027448463) (lf 141303419314385)) (node (lf 9731956871) (lf 62125695688745) (lf 6241869907) (lf 1153060609606910140)) (node (lf 10268893319) (lf 136351858458776) (lf 141302345490641) (lf 3227973)) (node (lf 15100813465) (lf 56630687883271) (lf 1117020816129425576) (lf 123155503644696))) (node (node (node (lf 4764803079) (lf 123159664394326) (lf 4764803079) (lf 4764803079)) (lf 385069) (lf 62128917192777) (lf 2056439)) (node (lf 7674638256168252850316) (lf 132503030849681) (lf 68725987057741) (lf 141303889133792)) (node (lf 101715631349909) (lf 68723570860085) (lf 8634112179769926238370) (lf 3162451)) (node (lf 55528088969221) (lf 43985364631560) (lf 68727060930605) (lf 15033720928))) (node (node (node (lf 22541666164743) (lf 15301697636) (lf 22541666164743) (lf 22541666164743)) (lf 7315267629) (lf 1008921229322190992) (lf 141303956299961)) (node (lf 1220629) (lf 12550824083) (lf 16980386013) (lf 3227925)) (node (lf 12684845197) (lf 491568) (lf 1062977070777794724) (lf 3309933)) (node (lf 125906229436549) (lf 1053962173398220994) (lf 130307497500845) (lf 125355600674856)))) (node (node (node (node (lf 1204359) (lf 1597512) (lf 1204359) (lf 1204359)) (lf 1035923583015338118) (lf 5436465223) (lf 62129856946257)) (node (lf 92919001391241) (lf 11879702695) (lf 52232641372183) (lf 68727664902236)) (node (lf 12147925125) (lf 846777897163456660) (lf 14967038159) (lf 3162411)) (node (lf 2214797329) (lf 15369609413) (lf 132506789404901) (lf 126453501706256))) (node (node (node (lf 10000343173) (lf 16644595832) (lf 10000343173) (lf 10000343173)) (lf 128104984289445) (lf 16040845519) (lf 9445818464107210014896)) (node (lf 11745222791) (lf 3288703017) (lf 6376087579) (lf 8255299679)) (node (lf 14429642887) (lf 8254890043) (lf 123709890896033) (lf 3227975)) (node (lf 319523) (lf 127008023109831) (lf 909419) (lf 15771828248))) (node (node (node (lf 9597689991) (lf 15772336214) (lf 9597689991) (lf 9597689991)) (lf 1433773) (lf 101553310987325458780586000) (lf 2056419)) (node (lf 1812111379) (lf 132503030800529) (lf 1567320846489067596) (lf 3227907)) (node (lf 828746454143238280) (lf 68723570810925) (lf 59380406698052) (lf 3178845)) (node (lf 55528894275589) (lf 647235) (lf 59930162339885) (lf 1335403))) (node (node (node (lf 22541666164741) (lf 138553766936676) (lf 22541666164741) (lf 22541666164741)) (lf 11879686309) (lf 5839151123) (lf 140754200477880)) (node (lf 1243022085866012676) (lf 32988906012708) (lf 16980353229) (lf 3227927)) (node (lf 14832607393) (lf 4026925088) (lf 61029808136231) (lf 3285391)) (node (lf 8412526040113556504708) (lf 7315529805) (lf 1957999) (lf 131952670539816)))) (node (node (node (node (lf 1597587) (lf 15033983072) (lf 1597587) (lf 1597587)) (lf 26940786647049) (lf 7449731143) (lf 62129789829200)) (node (lf 11611021453) (lf 12819226791) (lf 51682885550102) (lf 141304224768237)) (node (lf 1677910023) (lf 3355754518) (lf 53332690051105) (lf 3309867)) (node (lf 1297089471455625232) (lf 1026932878448541828) (lf 132506789404841) (lf 138548129792016))) (node (node (node (lf 11074117765) (lf 15033172040) (lf 11074117765) (lf 11074117765)) (lf 128105521225897) (lf 1712209) (lf 9445818463007429755056)) (node (lf 1187857) (lf 62125695672337) (lf 16846135515) (lf 901214)) (node (lf 18143619768329) (lf 16845873339) (lf 1013431976714698912) (lf 3195211)) (node (lf 1368227) (lf 963883583311200390) (lf 1958123) (lf 11275624488))) (node (node (node (lf 11208351879) (lf 125359358771296) (lf 11208351879) (lf 11208351879)) (lf 1433763) (lf 132506252353743) (lf 1859763)) (node (lf 3422740499) (lf 1466419) (lf 16980353243) (lf 3318163)) (node (lf 155037179535378) (lf 16980091067) (lf 59380406452260) (lf 3244383)) (node (lf 99517413531813) (lf 1679555) (lf 110016824868412175078228012) (lf 16644333688))) (node (node (node (lf 40133852274697) (lf 136354877866086) (lf 40133852274697) (lf 40133852274697)) (lf 11611185293) (lf 1728659) (lf 1024123)) (node (lf 12147925139) (lf 103916265447603) (lf 53332690001999) (lf 3293467)) (node (lf 990895282853200020) (lf 680003) (lf 60480052314150) (lf 3187075)) (node (lf 2751782919) (lf 3984911095072614285324) (lf 7584211023) (lf 13087703092))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x126244ac3a70931 0x1aca44bc3ad09fe 0x226e1a4889989ea 0x4440f58361062d) (w 0x4440f2831683d7 0x227e33f86bc913b 0x228613e827f02f5 0x10f2451c6430d79)) (q (w 0xa74289819100ca 0x102c05542998532 0x229e1d383cc914b 0x76c12a81fb0635) (w 0x1b4c36c87070e36 0x22a600686d10dae 0x22ae32a865f0b19 0xe7a456c5f90d75))) (q (q (w 0x121c24485e1008a 0x22be23e86890d5a 0xc72458c07f028d 0x14341f748b38c8a) (w 0x192c24d48b58a26 0x1140808020916f 0x122245cc4870912 0x22f635688bb8cb2)) (q (w 0x8245fc2e10639 0x12a2460c12b025e 0x201a251c4a30ca6 0x12a640788130bc2) (w 0x562461c64f0d59 0x15242bc48c58352 0x23260878488918f 0x1fe2465c7810e7d)))) (q (q (q (w 0x54a466c323064e 0x144425248cf8352 0x234e32186b891a3 0xca440848d58932) (w 0x9a2466c8cd0fc6 0x6f40ef81e710e2 0x1bf63c086fc91af 0xc4246cc1a10315)) (q (w 0x1bd409448db8caa 0x237e0d0815091bb 0x632148c2910635 0x104435948e18342) (w 0x239617082fa91c7 0x2042473c10f1001 0x178435a48e9821e 0x1b7e36f86fa91d7))) (q (q (w 0x1d1237dc10f101d 0x9541ed871f0ec6 0x23be333867691db 0x23c608182ed0621) (w 0x2352479c1030041 0x1c82210c421084a 0x54a212c2550dc6 0x11ec24447218212)) (q (w 0x23d6451849891ab 0x1ac247bc6490ab9 0xc8c40148f986ca 0x6840a948fb8fd6) (w 0x1bde3be86f691fb 0xfba47fc4f50911 0x82480c4e109e6 0x1ad241bc7df106e))))) (q (q (q (q (w 0x14a2481c4f70bce 0xc9433a49058a02 0x6f40df8248920f 0x242e2e286b49213) (w 0x1af2486c5110945 0x1a24264490f8d0a 0x244e275853c9223 0x1afa38fc71f04a9)) (q (w 0x228c24d49158bf2 0x1f3440d88c0922f 0xedc41e48c18262 0x240648088b89233) (w 0x2402479c11711e5 0x246e1df890188f6 0xdd248ec2e105f1 0x11ec252491f8586))) (q (q (w 0x248e33f869a9243 0xbda492c2631201 0x4140ad4927839a 0x24ae20485f29253) (w 0x1222496c4c50a31 0xdda497c6630d42 0x198a498c2c7033a 0x191434d49338d1a)) (q (w 0x24de2808498926b 0x140449cc44f0a51 0x24f61a9869a9277 0x24fe1ed88cb0ee5) (w 0xe1448d49418c0e 0xc6a48dc067037e 0x1edc48d494385c2 0x251e32286bc928b)))) (q (q (q (w 0x252e28089498636 0x252c3d683b71289 0x68c0c8494583f2 0x253e0ce8528929b) (w 0x14a24a8c1f91295 0x2043c14953832a 0x1c6c3be86d692ab 0xa042f94957801a)) (q (w 0x9a24acc5670ad6 0x734111495b86c6 0x257e2e2862492bb 0x256a4b0c4cb0919) (w 0xe841e4495b86ba 0x25961a9869892c7 0xbda4b3c5c70c49 0x19042ac496985c2))) (q (q (w 0x25b6161862492d7 0x25be0b284e30991 0x15a21b9c34906e5 0xd9c13449718bd6) (w 0x7342ae497386be 0x6341a0836a92eb 0x1b8c37043418322 0x1b8e17680ec8dc3)) (q (w 0x15ac13d862d1255 0xc940f38569049a 0x25de34486629257 0xc824bcc44f0a55) (w 0xd4c1b8497b8246 0x84a4bfc19b12fb 0xdda4c0c297045e 0x250c401498386a6)))))) (q (q (q (q (q (w 0x261e1618226930b 0x113c1e749898106 0x20c1e7498b8106 0x263e091849e931b) (w 0x263a4c8c2e1063d 0x173c34c49938a02 0x265e3328672932b 0xb0c4c149998b0a)) (q (w 0x266e08c81469307 0x1b5e36c86d70019 0x212436cc19b123d 0x24ce2408932933b) (w 0x50a4cfc0830799 0xfec34b49a18232 0x269615583749347 0x9524d3c20d04d1))) (q (q (w 0xb04110495792ae 0x261e04189870f36 0x1e3c161807d0441 0x14aa110c9871092) (w 0x113c1e4498788a2 0x1c6e38d82549353 0x155a4d5c6490635 0x1d041ed49ad8c82)) (q (w 0xd841ad82688e83 0x26be32d831486c3 0x25724d8c1650991 0xe404d49b38586) (w 0x26de13e8310936b 0x60a4dcc19b0a51 0x1fc3c349bb813a 0x17b42b449bd8106)))) (q (q (q (w 0x1b4c368800c937f 0x1b4e091849c8da3 0x26024e0c11f028d 0xe141df4981837e) (w 0x271607981489387 0x84a4e3c9390fd1 0x272e03389c9837e 0x261628081f91309)) (q (w 0x3bc4e6c4cb0911 0xbc413383ee939f 0x101c07584df13a3 0x24be245892f0912) (w 0x13c426f89d10cc5 0x8402284870d42 0x11ec252892f01c6 0x6fc3328385076e))) (q (q (w 0x13e44c2858700ce 0x24be4c4883c8d43 0x24e24c2c8590fd6 0x186c29449d18336) (w 0x20f44e888588c37 0xe1427a88b908f6 0x1a843608067037e 0x25144cc81f91296)) (q (w 0x101c26f83ee8d43 0xefc23d848b0912 0x252c4c248b9870a 0x1b040fc88b9076e) (w 0xe140df806711e6 0x8644a289990d42 0x22144c4884693a7 0x1b044a281f913a6))))) (q (q (q (q (w 0x24144c249899332 0x1fa445c844f076e 0x7e43fa87f70336 0xe140df806711e6) (w 0x274e19286789173 0x1b0435089891172 0x25142c286651332 0x161433289d28d43)) (q (w 0x1274325831e9173 0x1fac09183a11313 0x262609189889333 0x12fc33182df0635) (w 0x1224245840707de 0x7e41c283b708f6 0x19944cc87f50b0e 0x19c479894503f2))) (q (q (w 0x266645c8385037e 0xefc1f386a10d1d 0x15aa4e9c067070a 0x25444c249d5873a) (w 0x844ea85f50c72 0xc244e9866308fe 0x16140fc866505fe 0x6fc4a285870b12)) (q (w 0x98412b86a11172 0xefc21483dd052e 0xbfe0338263070a 0x25462fa86390d99) (w 0x2616176802113aa 0xf74479851b0626 0x19d41c283bf0852 0x25460f7895093a7)))) (q (q (q (w 0x198c23f89d78042 0xe141df842907ba 0xbfc4e983050cea 0x146c12b8263052e) (w 0x16142c485870d42 0xbfe33281bf00ce 0xbfa4e9c64b0939 0xf9c13086a10d1e)) (q (w 0x19c1318385077e 0x24061db890085ff 0x19c0df838505fe 0x19c48042ff84c6) (w 0x24061318385037e 0x11fc18a80470041 0x23cc244848f0cc2 0xbfc1c281bf00ce))) (q (q (w 0xc5c17689d693b3 0x26124ebc6750622 0x5d406649858602 0x159431c822101a2) (w 0x840f9847f0916 0xc540e289b512a2 0x27644eb8673130a 0x16242c281f90cca)) (q (w 0x6fc47989450b0e 0x266428d86a11172 0xbfc14b82a104ae 0x24041df842907ba) (w 0x5d60338263070a 0x84a110c083028d 0x19c0df88b902ea 0xa860e6822482eb))))))) (q (q (q (q (q (q (w 0x270a17fc1f91285 0x5840bf43bf80ce 0x162616383768b0f 0xc7a350c93505f1) (w 0x140429248b98232 0x2406280852691e7 0x253a4a2c4510a51 0xe74247494f88a2)) (q (w 0x2616161837692a3 0xa824ccc0830291 0x14043f549b58106 0x27664a5880293af) (w 0xedc0ba81f905fe 0xbfc406891a93b7 0x11b20bac9db02ea 0x246e06480d10142))) (q (q (w 0xb7c18949db835a 0x277e04880ca93bb 0x19e24f0c09701a1 0x69c06849e38652) (w 0x279e23f88fe93cb 0x19ea4f4c16502fd 0x6840aa49eb8652 0x27be2e3869693db)) (q (w 0x198a4f8c1a10321 0xdda1a2c347068a 0x232c3ae49f38582 0x2744ef475d87b6) (w 0xcf619e83689197 0x19e419489250425 0x19c1c28665037e 0x84e1db81750b0a)))) (q (q (q (w 0x27621b4c3270cf1 0xbfc0ba81f9064e 0xb5c4f041758426 0x19940ba86788427) (w 0x20c11341758b0a 0x16161c5848e85ff 0x10c4492c4290a7d 0x11ec24549d989d2)) (q (w 0x27d6324855893c3 0x191c2bc49f785f6 0x194c24349f9893a 0x3424fdc4e70cee) (w 0x17e435c49fd8166 0x16642a6859093ff 0x143c2504a018cca 0x120428584a09407))) (q (q (w 0x281e23d84a6940b 0x2826041807d0f1d 0x15ea505c38b0ad9 0x1e043964a0d8a92) (w 0xbac0f9830e8e5b 0x10cc3084a0f84b6 0x284e13f81829423 0x2856301860511d9)) (q (w 0x15fa50bc6470af9 0x56250cc5f90402 0x17e45064a1b80b6 0x56c01c8312943b) (w 0x19042bc4a1f8216 0x288e08783129443 0x1ae2512c5c50d5d 0x203445a4a278cfe))))) (q (q (q (q (w 0x117c2a248b58ffe 0x28ae28885449453 0x28b622f850f0a89 0x1502517c4ed0a8d) (w 0x28ce2858a3189ba 0x165251ac5c70d31 0xdc0aa4a378742 0xec2454a3982b2)) (q (w 0x28f6086815b1477 0x19e251fc03b091d 0xc42520c6650b32 0x29161a48a43821e) (w 0x204523c45307a1 0x285e50b849c9493 0xc5a525c4e70d69 0x5fa526c0370072))) (q (q (w 0x17843574a4f82c6 0x294e357888c94a3 0x122a52ac05d0b21 0x17e45134a57821e) (w 0x296e32f830e94b3 0x165252ec65f0625 0x11ec52b4a5f8cd2 0x1b86370800c94c3)) (q (w 0x1642531c67f0d2d 0x29962a685970cd2 0x188a533c08107a1 0xc4a534c4530bf2) (w 0x17e431049b7936e 0xb0c160879a94d7 0x29be29c815a94db 0x60a538c4530c49)))) (q (q (q (w 0x15242be4a73807e 0x17e42bf4a75874e 0x7045114a77874e 0x139c2444a79837a) (w 0x29f627c854094f7 0x28f253fc54d0b15 0x15843564a3d8ca6 0x2a0e27389fb1503)) (q (w 0x15b2542c67f0d75 0x7ca543c6ad0cae 0x2292544c03f04fe 0x6f454448a58082) (w 0x8560df82149513 0x1a3a178c1c105e1 0x16fc309468f8b86 0xf061c283c08c27))) (q (q (w 0xe7a2a7c3890a9d 0x6fc10b439f8706 0x18462df8610842f 0x17ca2f8c5bd0be1) (w 0x16f42fa45f38b7a 0x7ce0de81f28beb 0x7d20f8c1bd03e1 0x6f40fb41f5837a)) (q (w 0x2a2e333867283ef 0x2842546c6670cf1 0x16d42ef4a118b7e 0x17762da85dc8bbf) (w 0x17622edc5b50bb5 0x6dc10445d98b6a 0x11e61bf84788413 0xec21cac37b0729)))))) (q (q (q (q (q (w 0xdf41da43b186fa 0xece1be83b2876b 0xe4a0ecc1b503b1 0x16dc303439386f6) (w 0x152e2dc854a8c0f 0x7720edc1b503b5 0x6b446541dd836a 0x27ee36189fa9197)) (q (w 0x2a0a507c265141d 0xfac4574a838d86 0x10862838420915f 0xa6250ac5b71429) (w 0x6d445442998536 0x1b7636e800c9153 0x3236ac6d50019 0x1c5c12a400d8db6))) (q (q (w 0x1c5e38c82548db7 0xf6a12ac71d04a9 0x1cfc1ed47198e7a 0x1cf63a183da8e3b) (w 0xf6a39fc74507b5 0x1d4423c43db8e8e 0x1d163a984788e87 0x11e23a3c75508f1)) (q (w 0x1da42a544798e9e 0x152e3b3854a8e9f 0x1c6236dc77f0db5 0x1dfc23c47198efe) (w 0x1d463c0876c88f3 0x1c5a36ac7810da9 0x1e0438e47178f02 0x1b963be86e48e3b)))) (q (q (q (w 0x1c22377c77d0ddd 0x1df438847098efa 0x1cbe3be872e8e23 0x1d0a39bc77d0e6d) (w 0x1ddc00647438efa 0x9563bb8254801b 0x1b9a39ec7770e79 0x1d8c37946e78ec6)) (q (w 0x1bfe3b186fe8de7 0x1ce2398c7630e61 0x1d8c3a647398ec6 0x1d4e3b1875a8e9b) (w 0x1b723aac7630ec1 0x1d8c39f46dd8ec6 0x1bae39486ea8e7f 0x1c52386c7290e19))) (q (q (w 0x1ca437447158e52 0x1c1639487048dd3 0x82394c82f0041 0xe1c01043e587ca) (w 0xe0e1c18020870f 0x823adc82d0041 0xe14010437986f2 0xe261c48020870b)) (q (w 0x821efc3df0041 0x1f9c01043eb87d6 0x1d8e41180208ec3 0x823b3c8170041) (w 0x20cc01047699076 0x1dde40d80208edb 0x823bec8270041 0x207c010477f8f52))))) (q (q (q (q (w 0x1ea63ff80208f03 0xfba010c78d0041 0x1f1c1f7401f803e 0x5600a83ee8f1b) (w 0x1e3200dc01b07dd 0x1f6439443ef8fb2 0x153e0e1854e8e53 0xde23adc7d70eb5)) (q (w 0x70c1c443798f8a 0x1d3e0dd874e8713 0x1d822a5c1bb0a95 0x1f4c3b147618f7e) (w 0x1e363e487668ec7 0x1db23b4c7e10ed1 0x1f343bb476d8fba 0x1df63ea877c8eef))) (q (q (w 0x1e023bfc7a10efd 0x1f043d447818f9e 0x863c280208f53 0x24aa3c2c3e1115d) (w 0x192417d47c78b4e 0x1ffe0e689f68fcf 0x197434e85c50ad9 0x205e247848b0996)) (q (w 0xbda40dc1cd0abd 0x255a40fc1cd11ee 0x20da411c2e505c6 0x222400a801b003e) (w 0x20b64fa82f6904f 0x20be2f882850d61 0x122424784090cb2 0x20ee2738833917a)))) (q (q (q (w 0x1d82457c2ed0625 0x29c2495c0fd021a 0x20224fac2c70b8e 0x20224fbc801074e) (w 0xdd2547c80f0bf2 0x7941894a91858e 0x20be41786ac9527 0xe0a54ac45f0a79)) (q (w 0x123c4648a9788fe 0x2a6e03e82289533 0x1ac254ec4f50d69 0xe2c2464a9f89ea) (w 0x260e0cd89829543 0x2a8e51a8645124d 0x1654552c5f70d75 0x25e2553c6570cfa))) (q (q (w 0x4642534aa98336 0xbac021830e9557 0x1cac1c94a0f941e 0x15642ab8719039e) (w 0x2ab654481828e57 0x17c2557c44f07a1 0x80c4ab4ab18502 0x283c188495783fa)) (q (w 0x46c36b4a0f85d6 0x17e4100857a9567 0x13f44874ab58a92 0x111422583da956f) (w 0x12e634284b89573 0xc542f8865b0d65 0x60c544809f0142 0x2af61008a0c9577)))))))) (q (q (q (q (q (q (q (w 0x2afe2da85b70c41 0x2b060db81b50445 0x1a2428a848112dd 0x2b0e09a80ec92df) (w 0x5841768ac58906 0x1dbc2ef4ac781fe 0x1bc37045df8e7e 0x46c18e476f80ee)) (q (w 0x7ec21286e105ce 0x89c0e781c903fe 0xba418e4ac98452 0x2b22566c11b1597) (w 0x242a3b7cacd0ede 0x2b2629586250996 0x1ac2567c64b0639 0x9543934ad18d16))) (q (q (w 0xa1c452435986b2 0x1acc0c1848d1576 0x86432d84f5022a 0x1c9e23d81950c2a) (w 0x4540c18a890629 0x65410c872709ea 0x13d408a8aba8e4f 0x6643938ad38f22)) (q (w 0x1c9e30a8219032a 0x155c2ac81cf0725 0x1c643ab84d48727 0xe7a56bc4ad15ab) (w 0x102418a8ad9808e 0x1ad4246865b15b7 0x11ec27a81150d62 0x2b7630a851b0d9e)))) (q (q (q (w 0x152456fc2010af9 0x40c08b837895c3 0x2b4c0d1879095c7 0x146c3678ac908aa) (w 0x1c9c56e86150432 0x2b2608a84888e4f 0x45c2444ad389ea 0x145c28a882695bb)) (q (w 0x15e2573c4a515cb 0x2bae2a48ae98bf2 0xf4411485550c49 0x1c9a576c083089e) (w 0x191418d472786ca 0x2bc60ff831e95df 0x187a579c5c50c3d 0x1f4257ac5b50b6e))) (q (q (w 0x2bde0da81bb0ab2 0x2aca57cc4230c3d 0x3bc4b04ab3823e 0xf440a4852b0716) (w 0x51a4b0c083089e 0x17e430f4aab9556 0x1c9e161872695f7 0x20e457ec5c70aad)) (q (w 0x2bfe1bd83811042 0x16d42dd86991115 0x2c0e33f8a349603 0x1cae32086810e55) (w 0x1222582c0a1073d 0x1041cf4b0781de 0x60c246840b1613 0x16ec34b4b0b822a))))) (q (q (q (q (w 0x25864b08840961b 0x2c3e43b8aed1099 0x1cac34b851d113d 0x2bb431284450896) (w 0x1932222cabf0b8e 0x145c251444b85ce 0x2bb6341869a8e57 0x2c3c222819b12c1)) (q (w 0x1c9c57f847b0586 0xc543308b0a92c3 0x1112587c1831512 0x2584428885d0586) (w 0x209a222c72715fe 0x4dc41b472789e6 0xa3c35d4961826a 0x2c4e07781489623))) (q (q (w 0x177258ac331062d 0xfdc58bc7190ed6 0x2c5a58cc5b504de 0x2c6e1378b178b6a) (w 0x2c761468aef1621 0x1d2258fc0310abd 0x2c8622c87498e32 0x1cb438e83810725)) (q (w 0xc6a591c4590e96 0x155c2af86490436 0x2c9e13785dc964b 0x1b6c10d82e70635) (w 0xdec1c0876b0aba 0x16d458b85dd0f86 0x1b4437680f69653 0x2c8c2dc83929657)))) (q (q (q (w 0x1d2c3968751164e 0x87418f439388b2 0xc40a44459828e 0xdf41bd899e8e5b) (w 0x2c641f98b248ea3 0x15621c9c8150726 0x7141ed8b238b72 0xd241c88b150dc2)) (q (w 0x47c57b8371164a 0x51c58c80ef01aa 0x20c22387510292 0x111410c81390726) (w 0x149c16084fd0832 0x1aea1c9c19b0a56 0x19242be4af78c0e 0x2c9e1468320964b))) (q (q (w 0x23b2586c5b51619 0x17dc31d88310fb6 0xaac1a686cb0d76 0x9b433f8b110d22) (w 0x13f434b85c50ba6 0x111428d867f1246 0x14ac20c843f161a 0x2c36136869c8fb7)) (q (w 0x267a596c34d15d9 0x26b434b4b2f876a 0x19324d6c5d307e6 0x66c3ed45538aa6) (w 0x71458a43938726 0x2cce0cd85269663 0x14c2be43938726 0xa3c1468a0c966b)))))) (q (q (q (q (q (w 0x2ce62a48558966f 0x2cee20e84230af1 0x1b82396c0770e59 0x73c0a4814701aa) (w 0x14459a4b3d843e 0x2cfe2a48556966b 0x157a58fc1cf163d 0x1ac25a0c3f907fa)) (q (w 0x2c6a5a1c3150cb6 0x1dcc57b4b1b87fa 0x2ce432085b90e3a 0x277257bcb410ab2) (w 0x52418d80ef0662 0x27760e2821f0436 0x12b42818b1b15ee 0xe4c22282190272))) (q (q (w 0x1ae25a2c2ad0336 0xdc25a3c5bb0b6e 0x4e44ee4b498692 0x2c6a4eec19b0432) (w 0x190435e4b4b956e 0x2d2e5a58559169b 0x27745a5841b0d7d 0xe4c2228b450a52)) (q (w 0x1a1c35e49dd8336 0xf645948556968b 0xf5c1bd838107a6 0x111415682b713ba) (w 0xf661fe855687af 0x12324eec5491669 0x17143564b2988f6 0x14a420d86b89697)))) (q (q (q (w 0x16d45914b4f8a06 0x175413686989647 0x35408f8b2a96a3 0x87c0e781470292) (w 0x2bdc34a837096a7 0xbcc0cd8b4f16a6 0x2bde33f8b11099a 0x2a825a9c7511029)) (q (w 0x6ec2ae847b022a 0x1a4c2a941b5836a 0x154e22083ce8377 0x132c5a981b515ed) (w 0x1a4e06a8b2a836b 0xf5a57bc0470705 0x6d62228393036a 0xf420afc6fd02bd))) (q (q (w 0x25ac5a8439388a2 0x80411243d78baa 0x1cdc01783b50dfb 0x5243a080530d26) (w 0xf342918441028e 0xe2c420808307a2 0x133c26681151652 0x20843e8886f05e6)) (q (w 0x2c2a4b5c4cb036a 0x2d4623d83650346 0x2d5626582c10f2a 0x21da5abc06f1381) (w 0x25ae0da896b16aa 0x111c1e6872d0729 0x12ac42083a10106 0xbc112472d88f6))))) (q (q (q (q (w 0x21b40a4820116ab 0x1cb436e866900ee 0x20843e881190236 0x1dc36e472d96ae) (w 0x1cb422c814705d2 0x21bc212871f0e66 0x11665ab88210fa2 0xd3443b84f516a1)) (q (w 0xab40cd845906e2 0x13e41608795056e 0x11660cd85270a56 0x5400f801b0ec5) (w 0x6d44b584588e5b 0x11661378b0c836b 0x1f460e780770451 0x1a4a0dac1b506e9))) (q (q (w 0x89c0a3814900a2 0x13e444f496b9582 0x8a40778b309583 0x11ec08a848c961b) (w 0x6d60cd81b49663 0x2bda556caad1629 0x1f444b54af7837a 0xe8427c84a292d7)) (q (w 0x2d6628186bc96a3 0xe125adc6870d75 0x118c0674b5d826a 0xedc21e4b5f816a) (w 0x145c05a84630c12 0x2d8e3bd860696c3 0x14743ed84fd1631 0x2c7c2ae86410d7a)))) (q (q (q (w 0x105c34981cf0fa2 0xe2c1e683d100a6 0x51c0a480ef091e 0x1114179883d0106) (w 0x6d442888190f96 0x2c7e1a68370888b 0x2d9615682b70e3d 0x2d9e08a83651629)) (q (w 0x214429387db06e9 0x13d442e47db836a 0x111426587db16d3 0x6c3bb41b5836a) (w 0x111642b801f002a 0x6d23edc115161d 0x14741e841b58336 0x2db604183d096d7))) (q (q (w 0x20c5b54b6f8716 0x23b42e9869696d7 0x13f41ba82ad056e 0x2dc6596867f0a06) (w 0x12aa5b9c1370945 0x2d144764b7588f6 0x2de634586b296ef 0x121a5bdc9470639)) (q (w 0xe441e64b7d8cb2 0x2e062a4855c96ff 0x2e0e08c83a10945 0xcfe347833f141d) (w 0x12242458407073d 0x2e160088103141f 0x2d423181a30195 0x2e1c2708014970f))))))) (q (q (q (q (q (q (w 0x122c2038041108e 0x2e143c681170912 0x11ec25284a100ca 0x282403581b50cce) (w 0x11ec5694b898106 0x13e4041889f109a 0xe2c1e64b899712 0x11ec4cd84a49717)) (q (w 0x6d45c48b8d8cce 0x121c2658526971f 0x2e4e00a839e9723 0x2e56244848b080e) (w 0x2e5e28184fd0e7d 0x8925b5cb6b16e1 0x1dbe3b78b57167a 0x2cf628184fd0e81))) (q (q (w 0x26e42208ab70e81 0xe441c68ab3167a 0x111c1e84b718642 0xf6a5b8cb711733) (w 0x140c27e8b710ede 0x2acc0a3476f9292 0x2e6e220852896e3 0x2dc459e8ab70e82)) (q (w 0x2cba5b8c391071a 0x2e642818b3d0e6e 0x1dbc0ff8b710402 0x2e662fb86be965f) (w 0x2e761ba82ab0c7a 0x2e525c8c47b1721 0x2e7e28a85171626 0x3bc5d0c4cb11a9)))) (q (q (q (w 0x145c08a8b949747 0x2e9623d88470a2a 0xe2c4cf83a11555 0x199c23d8b91174a) (w 0x2e3c5c484f9036a 0x2e26041899c9557 0x2e3655581b5171a 0x2e2423d8885173d)) (q (w 0x14a25c4cb8d1556 0x2e242278b8f89f2 0x2676555899d171a 0x14aa555c42908d9) (w 0x6f41874b89889a 0xe842554b8d8382 0x132c5314b918232 0x2e961de84a6973f))) (q (q (w 0xc524cec19b1339 0x6f41a48ba7822a 0xd541bb4ba98382 0x2eb628b84a09757) (w 0xe140e0897707dd 0xa8c4e449778712 0x12825d7c5910b16 0x17042a74bb1971e)) (q (w 0x2ed6081848a9767 0x1a3a512c3491449 0x86c3104bb7897e 0xe1a5dcc559141a) (w 0x11444dc4bbb8906 0x2efe0508182977b 0x33a5e0c2c312cd 0xc425e1c2cf0166))))) (q (q (q (q (w 0x1af25e2c11506c2 0x2dc40cd867f16d6 0x66c42a88190f96 0x2674428883d0106) (w 0x14a421f8b9c96d7 0x215440c87cb165e 0x1b040cd88510106 0x20f40da8b6b10ba)) (q (w 0x8043b74b2f933a 0x6d4597859d10a6 0x66c42a88190f96 0x2674428883d0106) (w 0x2164161896a836b 0xbcc41e8083036a 0x26740cd88511032 0x1dbe05780c8836b))) (q (q (w 0x1f2e2a485f91771 0x14a21c9c07f0725 0x25ae22083c9083a 0xdd24cec071028d) (w 0x174c2ab4b2f966e 0x12cc3264b37871a 0x2dc6204839e96d7 0x14a25cec3a50791)) (q (w 0x1541d84b3b9676 0x2f1e102831a9773 0x2acc5e4c207063d 0x2f2e38f871b0dba) (w 0x2f3620d84170af1 0xe042ab4b3b9676 0xf2440a4bcf86f6 0x33a5e8c37d06f6)))) (q (q (q (w 0x209a5e9c0d1006a 0x146c3654bd58802 0x2f6613981d897af 0x160e2c184330781) (w 0x136407180150709 0x194243848b09ca 0x2f76093820897b7 0x2f25efc5650919)) (q (w 0x2f860c7818d054a 0x18825f1c6c30ced 0x14e42474be58b8e 0x2fa636286ac97cf) (w 0x1ab25f5c4e7091d 0x15844174bed8bc2 0xec3308a5697df 0x1741e04bf1943e))) (q (q (w 0x2fd609888d097e7 0x1d8252ac05b14a9 0x17142ab4bf78076 0x2fee048815a97f3) (w 0xf025fec6c10ced 0x2ffe25384a50862 0x562600c6670906 0x300e04581a7025e)) (q (w 0x17ee2fd83a50af1 0x7ca602c13302b1 0x56a603c0470ac6 0x15aa604c15500b2) (w 0x26dc0f94c0b94ba 0x11f42464c0d8626 0x30461a48922981f 0x304e2f281ed0ad1)))))) (q (q (q (q (q (w 0x163260ac5c714c5 0x15a260bc58b02ea 0x168c33a4c198a9a 0x41404881509837) (w 0x16642a68566983b 0x306e3608c1a983f 0x19942cc854d182d 0x308e091849a9843)) (q (w 0x309633285990ce9 0x109a613c5ff0d71 0x17fc1d184218842 0x17844618c1a884f) (w 0x30a64db8c069837 0x149a615c07f148d 0xdda616c4cd09f6 0x1e2a22cc35508b2))) (q (q (w 0x30c60a38c2f80fe 0x30ce1bf837d0da5 0x2a8a61ac54d0cc5 0x1142444aa386a6) (w 0x2544944c37890e 0xc441768af69253 0x66c0a14c39862e 0x30f661c848c9877)) (q (w 0xde261fcc331031 0x2b7c3f24c4181ca 0x20c42ce85a9104a 0xdec1be83c9089e) (w 0xb843264c438702 0x19fc622c38106fe 0x31260d48540988f 0x3102625c6d30f4d)))) (q (q (q (w 0x19fc3264c41821a 0x313e1c0837f189b 0x20541bd837d1351 0x394089837898a3) (w 0x31565a486b298a7 0x17142f085571041 0x315462bc38106f6 0x316e21f8bd098b3)) (q (w 0x122262ec1ab0a7d 0x11ac2a14c5f9882 0x171c5e74c618d8a 0x318e09884a4979f) (w 0x20c2632cc511061 0xc5a62ccc5118b2 0x24da633c32303ce 0x31ae1bf8c6986fa))) (q (q (w 0xd2c09486f70e35 0x2441487c3117e 0x1f0c1ac40098016 0x9b458e80091052) (w 0x31b609c837106ea 0xdfc637c3370895 0x2bdc18a4c718702 0x19345308ac705be)) (q (w 0x2433f87fd0212 0xe041bf8b1d18da 0x9b41a488190272 0x261b88c7106ea) (w 0x31b6082809102a5 0x6743c5816106f2 0x20740048131032a 0x2640e8c6b1032))))) (q (q (q (q (w 0x249262fc47b18bd 0xdf424e49258a1e 0xec0a94c7386fe 0xf32620cc41091e) (w 0x31d61bd837d00d6 0x6a463981191881 0x31060048c5f1032 0x54c03583cd1029)) (q (w 0x464620837901ca 0x20641bd837d18e6 0x310600481a918be 0xde262fc22b0b19) (w 0x310263bc01f002a 0xf32004c00909d2 0x129a620c37b06fa 0xdec4ba4c798cd2))) (q (q (w 0xa040f84c7b8702 0xe041be8ade98fb 0x2d4e5a987e495bf 0x20841c0837b0ab9) (w 0xdfc33e864c98ff 0x2ba44124c818702 0x32161ce848a9907 0x32141bc4c8788f6)) (q (w 0x206423d8c5302c2 0x3132629c7a71866 0xdfc626c7fd05c2 0x2e1c6174c858702) (w 0x2e540b8803b079a 0x11ec244848b102a 0x20641bd882b06fa 0x20845e788311866)))) (q (q (q (w 0x243d3816518a6 0x5841bc41719072 0x20e46428ae302e2 0x7140f38c7e82e3) (w 0x30be3348c82979f 0x139c61b847b187d 0x7941984c5386f2 0x1e9a63fc311062a)) (q (w 0x5840b8800918a6 0xb84136835898a7 0x19341b88b1d05ce 0x13d462c867d06ea) (w 0xe0441487c306fe 0x2b8c63f4c598d22 0x31660cd8c5898ff 0x1e9c0b88c53103a))) (q (q (w 0xd40a940098012 0x151201ac1050306 0x10c4253417188c2 0x199c2524c53894a) (w 0x322619383109907 0x2352645c4f111a9 0x25c0a84c8d89ea 0x101c2454c8f834e)) (q (w 0x2b7c3f24c918912 0xdd264ac8251927 0x17dc2bc4c978582 0x11ec5fa4c99904a) (w 0x2b7e56f882497eb 0x22b44128a4115fd 0x19ca57fc8390cfe 0x30fa64dc6650b3a))))))))) (q (q (q (q (q (q (q (q (w 0x16644cb4c9d91de 0x3286272848e993f 0x1292651c47b0941 0x2072652c4a100ca) (w 0x199c65285111886 0x310e004847b102a 0x128a649c5a71925 0x3292653c1370772)) (q (w 0x2a32654c66708f6 0x2b046544cab8652 0x32be02e84a6995b 0x91a658ca591061) (w 0x20c2659c06b05ae 0xdf433986c115d2 0x32b441c86670702 0x1842574cc430012))) (q (q (w 0x16442c58211086e 0x32d6215801a995b 0x19ca65bc1370955 0x32ee3338cb98d8e) (w 0xef43338137094d 0x32ec6564cbd8cba 0xef42c880630946 0x199c5034cbf8cce)) (q (w 0x330e2f085689983 0x32f42c880631981 0x310c5748825077a 0x129a574c6670012) (w 0x17bc0f84c4380c6 0x1f944cf87a68bdf 0xdec1be8325064e 0x1ff440a8aff197b)))) (q (q (q (w 0x1b1c41c8831188e 0x2bfe635881d0d86 0x16643f289751041 0xe041bd86730b42) (w 0x19dc65e87fd0cca 0x6942a04cc18cca 0x2bfc6608814998b 0x22b257fcae91032)) (q (w 0x20e44188cc18cfe 0x29ea663c6c30d8e 0x193c32986b10616 0x332627386730cf6) (w 0x32f433b864f1505 0xc242b44a839992 0x2a0e6638a829997 0x22f2666c4f90a79))) (q (q (w 0x14f2667c4e7022a 0x18ac00d8cd18a26 0x139c3c28ccf0bce 0x43c64e87a6999f) (w 0x3324667883b197a 0x2074663882b1506 0xe7c20486ac9507 0x139c33b89fb0c9e)) (q (w 0x27ec1948c4a93f7 0x331c1bf837d0b5a 0x20740078c93104a 0x5b435849fb904a) (w 0x27ec649c6730c9e 0x20742738825198e 0x194c2b0867293f7 0x20ec64ec8bd17d6))))) (q (q (q (q (w 0x209466389fb14f6 0xe7a4fdc81d09ce 0x2fac65ec5e10bce 0x324a664c4e7117a) (w 0x208463d87e50b52 0x31ee66484e70ffa 0x332463d816d11d5 0x331c00784e713f6)) (q (w 0x27ee4128a83103a 0x131421584650035 0x30c2262c5410a8e 0x2072541c1950356) (w 0x13e46584c3189d2 0x1e9c0d48541098a 0x20e4618882b1866 0x209440e8cc713f6))) (q (q (w 0x2ba400488151032 0x8044a144c595fe 0x20c416b863c93f7 0x114422785f70f16) (w 0xdf41e48579087e 0x51a57fc38106f6 0x31ac40c4c318246 0x13162628ae918f7)) (q (w 0x205a574c501113d 0xbdc17c81c501de 0x324e2be8824902f 0x315c1708c8118a9) (w 0x2c74638826d06b2 0x20a43e1837506e2 0x12aa638c4f50d22 0x31c43674c818772)))) (q (q (q (w 0x13140cd851b0d96 0x42447f4c718f4e 0x2064663c47b1963 0x31c428d86cb1993) (w 0x6a635c4c518d6 0x23241dc8c910982 0x13e43fe84a3021e 0x20ac33f889f188a)) (q (w 0x20e2638c47b0266 0x242488c711992 0x131c260848898e3 0x31c66388c7a898f) (w 0x153c664c2df0cc5 0x1f9457f85a5189e 0x31443a888251062 0x20ac2558815077a))) (q (q (w 0x153e619881908f6 0x2054198823915fd 0xd2408a8311062a 0x1954334882506e2) (w 0x311c3fe8c331032 0x31ac63887a70336 0xd1c34744c5898a 0x4dc56084c50a9e)) (q (w 0x20e40b28c331032 0x31ac63887a70012 0x131662c87a6868f 0x13122a7c4f90d79) (w 0x32d21a3c34718e2 0x1ab42a385410812 0x1e2c52487e4898b 0x54c045808f102a)))))) (q (q (q (q (q (w 0x13143628831025e 0x131c2448beb0cb2 0xdec41581af0212 0xd1c40e84ef0012) (w 0x13161bf837d1896 0x20c423d8c2f1949 0x20741c0837d0d8a 0x196465247519032)) (q (w 0x5ac3584aff8c9e 0x2bfc3a884ef0a82 0xd1c40e84c51032 0xd1c40e85110012) (w 0x14fa0b5c4c51032 0x139421f83191506 0x6c3268bd10afa 0x20541dc867f104a))) (q (q (w 0x11ec65284a30cd2 0xe041bf882b06fa 0x30cc40c81370a22 0x4cc6398818898b) (w 0x31d43904a838232 0x1e9c0d48a839506 0x20e40b28815098a 0xd1c40e800902d6)) (q (w 0x5ae27485428013 0xd1e2cb85a51929 0x3ec176848301d9 0x11fc24444c5825a) (w 0x20ac00d8c76985f 0x312e14385f2988f 0x14fa62cc54d0ad5 0x142c4884c6b8a26)))) (q (q (q (w 0x142c2878c469223 0x14fc27c84991032 0x102c1bf837d18b6 0x24084848f02fa) (w 0x4041bc4c4789d2 0x29ec61b85410ea2 0x1b4c40c847b0a22 0xdfc1be8c470f4e)) (q (w 0x14fa3a8c4e90a36 0x1d4441c8ac118b6 0x1ab23a8c1a509d2 0x100420284870cb2) (w 0x316e0d48546988f 0x14fa4cac3551329 0x31ce2768c71834a 0x22fa56fc59d15bd))) (q (q (w 0xdf42bc4c758246 0x114c3114c778702 0xa142f94c95858e 0x333e2408ca4996b) (w 0x31da669c5a10cf1 0x100c6234c778bf2 0x335619388ee988f 0x206266bc2c30c45)) (q (w 0x314440e4cd99516 0x2b7c3f24c518ea2 0x336e62888310b52 0x321266ec10911a9) (w 0x20e466d866706d2 0x31ec62888310d82 0x19cc63dc751103a 0x8044a54cdf99b6))))) (q (q (q (q (w 0x337c332882519c3 0xca43f28751103a 0x336466d8c7b0cf6 0x34a63dccdb18f6) (w 0x1e9a66dc4690142 0x23aa619cc7b1866 0x30cc66c4cdf86ca 0x31ec1958a8c99b3)) (q (w 0x3da671cc331032 0xdd40a48b650de6 0x1441487c3163e 0x66c67182f30016) (w 0x20c466c86c11072 0x8643a8881d18a2 0x31ec3d388150106 0x2e628883115be))) (q (q (w 0x1b041928c4d1071 0xe041bf8a8b151a 0x1f942d48c331032 0x2e62888310016) (w 0x4e416f8b4918fd 0x2c3a8881d0336 0x313c1b288388f87 0x2c3e1813918fe)) (q (w 0x2b7e5a488989053 0x196c3a8881d0336 0x313c41c4c3398ae 0x1f0e3e188291866) (w 0x1f0c1bc82ed1585 0x1f0e23d800915c6 0x3262414cbcf16a5 0x2f5c31f863b0b3e)))) (q (q (q (w 0x1c343b885dd0d22 0x1e2c13981d905ae 0xe4c2ae85c5087e 0xdf4410855717a2) (w 0xf4c1c0837b000a 0x18540058751103a 0x1640a821905e6 0x91c0fc820f1925)) (q (w 0xe4c035878b05ae 0x205400283471882 0x20741c0837b06fa 0x2d4c41487c30ea2) (w 0x178456f4005987e 0x19fc41c400b8cfa 0x2074622819b0016 0x2e00287fd0ea2))) (q (q (w 0x20e427a8bf918a9 0xdec00588210cfe 0x311433e819b0702 0x143fe8751103a) (w 0x163a8881d18ca 0xde2005c60d0c6d 0x13141ce88151506 0x143d38a610012)) (q (w 0xd1e09881528013 0xe7a1e9c0050f4e 0x324400483d30076 0x20640ca847b14c2) (w 0xdfc1be84990a4e 0x1e9c0878751103a 0x69c3d343d3800a 0xf0425044c5800a))))))) (q (q (q (q (q (q (w 0x1f0e4e4858c8e1b 0x131400489371031 0xf24228878b06fe 0x207440a837d06f6) (w 0x14841b840098ea2 0xc8c18b834917a2 0x71400287a7021e 0x20841bd83810aba)) (q (w 0x1d4440e83d30012 0x148410f8374898b 0x1f9440a8bd11882 0x20742ae83d3098a) (w 0x20841bd83810ea2 0x87c1bb43d38012 0x20545e88c410a46 0xc8c3f28751103a))) (q (q (w 0x6ec34a82df0626 0x15742ab81c507a6 0x43c1c0837b06fe 0x2441080050f4e) (w 0x2641c8c851072 0xdfc3a88c691039 0x1466387a68377 0x160dd88190012)) (q (w 0x1292004c10f11a9 0x42424541bb8902 0x15ac63e8566843f 0x4240aa437b8cba) (w 0x1aca262c1a907a7 0x1b14475452392be 0x1e2e2ce86788ea3 0x121a3d3c353103d)))) (q (q (q (w 0x6a40aa482989ce 0xec022815692bf 0x79c07d8312808b 0x2a0e13f81f082af) (w 0xc7a561c6910d95 0xef45dd48b7916e 0x2b8e33484a3094a 0x2d4e0f382eb061d)) (q (w 0x16342c786691385 0xff425683da9777 0x2f4602381f0979f 0x15a4619c56704fa) (w 0x178447586ad0cae 0x4541894c3f8d82 0x9a44b98b789883 0x6c00f877e96f3))) (q (q (w 0x2442626c7b7002a 0x245a488c4db0902 0xcec1344c4f8246 0x39c18182f08677) (w 0x208e41182f898a3 0x122a62ac12f11f9 0x9cc34e4c5781fa 0x245a34ec35705ee)) (q (w 0x140424d4c658a02 0x31ee265892298d3 0x1562549c1171525 0x1cdc3ba4c7d8b8a) (w 0x11ac0d980d098ff 0x324e469849a990b 0x1ab264cc4e70011 0x19841894cd989ce))))) (q (q (q (q (w 0x33960f689be99c7 0xf22673c3490d65 0x1cf43a24ce987f6 0x6dc0dc831a99d7) (w 0x6e627c89fe836f 0x33b633c86551445 0x1b8a677c5010d79 0x323a678c47f02c2)) (q (w 0x10cc4e14cf38646 0x1e2a67bc58d19eb 0x48c45b478b8cca 0x242e1a4890a99f3) (w 0x33ee20882870be1 0x2a7a4c7c3a7131d 0x19642464cfd8692 0x3406077858499ff))) (q (q (w 0x25c681c2cb13f9 0x341e21585469a0b 0x2cca684c3f509a9 0x190c49b4d0b8a02) (w 0x1892686cb4f082e 0x10b43094d0f87ea 0x1512688c6370c7e 0x29ea689c1b308d6)) (q (w 0x345e0778d1588f6 0x1d3a2a5c3810a95 0x1044625474f8702 0x320e23d8c829897) (w 0x234260bc665182d 0x199461a48d18cce 0x306e3608c1a9a33 0x55a5e7c5b5179d)))) (q (q (q (w 0xc9c67641578646 0x1e1626f878499db 0x300230ec61d1631 0x43c54c4b19802e) (w 0x177e2da85de9533 0xf5a553c64f154d 0x141c21343d784d6 0x163c3288592884f)) (q (w 0x55e17681568b1f 0x30fa2c9c47f1709 0xfd44d64b858b46 0x109e2218426935b) (w 0x25d2600c1cd11c9 0x13bc66f4c3f8a92 0x2d0c32c8bde99bf 0xd9427a86b10d6a))) (q (q (w 0x11c5b84bdf822a 0x2d0c35a8659091a 0x13d408a836511f2 0x28244aa87aa91f3) (w 0x33ee67d818292ab 0x75c17d4d1b8d6a 0x80c03782249a3b 0x2a240d281828407)) (q (w 0x348620486b49a3f 0x288a691c20114e9 0x194c32a8a571852 0x30a6193810f0cee) (w 0x1272692c201116d 0xe9c693c477023a 0x34ae19a831a9a53 0xa3c4d5c9ab0af5)))))) (q (q (q (q (q (w 0x11c2b1839e9a5b 0x34c61d385789a5f 0x11cc5504d338a92 0x51269ac4990792) (w 0x21c43964d378246 0x17a41b186b48e5b 0x34ee1918a429a73 0xc7a69ec3a70939)) (q (w 0x77269fc12505d2 0x42c5fd41dd84d6 0x4bc095878097f7 0x2bee2e38afa9a83) (w 0x15026a1c03107a1 0x13bc3594d079a0e 0x119427685429a8b 0xa3414986229a8f))) (q (q (w 0x309e3218c269a93 0x187c311826f0bbd 0x1d1625987449a97 0x19da6a6c3550d35) (w 0xa0c19d4d4f8d9a 0x23840be817f054a 0x1440944283831e 0x128a152c31d0636)) (q (w 0x23b202cc05900ba 0x15742ac83fb0b96 0x141435c433b836e 0x6ac0c648e18d0a) (w 0x354e45986ba9aa3 0x23b239dc73b0765 0x35560db85050a0e 0x355e23384610029)))) (q (q (q (w 0x356629483f50a4d 0x356e33386c10ce5 0x255a50ac1b71429 0x6dc3684957836e) (w 0x360db800c8da3 0x1b8236ac1b70da9 0x6dc36b46e1836e 0x1b760db86dc8daf)) (q (w 0x109238fc1b70e3d 0x6dc38d4425836e 0x1b6e0db86da8e37 0x95238bc1b70e2d) (w 0x6dc5bb4255836e 0x23b60db88ec96ef 0xd625b2c1b716c9 0x6dc5954359836e))) (q (q (w 0x1a4e0db86929657 0x2f2a559c1b71565 0x6dc4114bcb836e 0x208e22088ec836f) (w 0x2a7a6aec1010ec1 0x199c5fe4a9f8cfa 0x1b74389820897fb 0x342439e87589abf)) (q (w 0x342636e871e8eb3 0x358630386d70ee9 0x225449b841f0752 0xaee15d88ec9ac7) (w 0x359642881cd0fd5 0x359e42684510f3d 0x35a60ed86dd0e15 0x35ae0d6809702b1))))) (q (q (q (q (w 0x188a6b6c5070d7d 0x140435f4d6f889e 0x5400d87809ae3 0xf6a6b9c865003e) (w 0x138c6264d758dc2 0xe8c1e44d7789ee 0x101c6904d798882 0x35ee0e682fa9a43)) (q (w 0x60a6bec65b0d59 0x269a6bfc287050a 0x1640a949a7837e 0x1d5c2684d818266) (w 0xbc6b44d838e32 0x187a6b4c2f705f2 0x36162ff86b90832 0x361e28383a30931))) (q (q (w 0x16426c4c1d305ed 0x362e334820f077a 0x363627f84fb0e81 0x14fa6c7c28f0c0d) (w 0x12326c8c40d080a 0x7e451b4d93822e 0x36560e68228946f 0x365e2de85c30d5d)) (q (w 0x16fc4c68a3705fd 0x8dc62f4a378b82 0x162a62fc5c10b7e 0x16fc6ccc58d00ce) (w 0x20c69b4d9b8b82 0x367e08387b69b3b 0xc6a65bc3bd196d 0x365c4464da18402)))) (q (q (q (w 0x564071815a9b47 0x369e50583d09b4b 0x89a6d4c5f917c9 0x7145054dab8402) (w 0x17042de822907a2 0xfdc3a484569417 0x188c47085010a0e 0x16cc2fc8a6b1926)) (q (w 0x11ec3864dad9056 0x23b2386c6671952 0x8044c84daf8b9e 0x170c2de8cd89b63) (w 0x36ce6b7884699b3 0x5526dac0fd0e51 0x2baa6dbc0fd025a 0x8044ae4db98742))) (q (q (w 0x287650e888492bb 0x2192614cc290cf5 0xe842c74dbb89ce 0x215c2808cf89b7b) (w 0x163c2c581f90cd2 0x203267cc5c10b7e 0x1b8439d4dbf836a 0x282e0418a0a8e77)) (q (w 0x22326e0c6ad1119 0x192c3694dc39132 0x170c3564dc5863e 0x2f442b34dc78b7a) (w 0x16f412e8bd18ad2 0x8ac2b44dc98b82 0x373606d864c9b97 0x126a6e7c39d0ad9)))))))) (q (q (q (q (q (q (q (w 0x42c3944dd1824a 0x1844f84dd381f6 0x18c4e44dd580ca 0x286e0318a1a9baf) (w 0x27226ecc4e90a7d 0x37626cdc58d1b36 0x227c1ba84f9032a 0x18d4362888d0556)) (q (w 0xb6c2df85bd08d6 0x376e131825d05b2 0x377603280610681 0x1464031805f1299) (w 0x163c334836b1392 0xfa413385bf0b16 0xb646ed85c107da 0x37724a6c26304ba))) (q (q (w 0x313a6efc2630346 0x377c5dd4de18a02 0x252c28c81f91bbf 0xfb41f485bf0922) (w 0xb646ed88650b82 0x252e131894d04ba 0x215c33483bd0f85 0x170413185bf1296)) (q (w 0x144468947c3929a 0xd241a98da29297 0x344e155836e929b 0x318e42b847b18c5) (w 0x13e40cd85010f6e 0x368e28088570cd2 0x13e40ca816b10ca 0x365c446889f06ea)))) (q (q (q (w 0x18c43198d130692 0x98c12e82db0f86 0x368c1ba46338556 0xdba3e1c8650556) (w 0x171c6e0489b9136 0x1b3c29286250996 0x211c4388885089e 0x170c2d0859b0b3e)) (q (w 0x219431982ab0b7a 0x235c2b44da38f86 0x16f4133826310e2 0x377c2c748d78b82) (w 0xdd40ce879907d2 0xaac2e085bf1b46 0x7e44a44da390ca 0x1f0e3e18da31b83))) (q (q (w 0xd246d1c2df061d 0x8bc115836f0636 0x376e31982ab03f2 0x377e0918acf0da5) (w 0xdd40ca8ddd1775 0x98c2df8ddb0b1e 0x2eee15585c107d2 0x376e1a98d451119)) (q (w 0x16f42e1836f0692 0x1f0c5dd880d0556 0x170c1a98dc29777 0x215a6e1c3490b7a) (w 0xe143db83bd1bbe 0x1f6444e80ff020e 0x370c40683170742 0x17042df8c5f0b2a))))) (q (q (q (q (w 0xdbc1a4823f0462 0x317e15586331776 0x19541878ddb1019 0xdbc1a48c5f046e) (w 0x16f42e18bbb047e 0x8de3e186330556 0x30da3e1c47b1051 0x215a5ddc4e708f6)) (q (w 0x8dc27c83bd11ea 0x9c438b48f58742 0x1a14104833b0e1e 0x1442ff86010c82) (w 0xdbc5a286bf0d7a 0x20ac2d9894916f6 0x13e410c85710556 0x22142cd8871046e))) (q (q (w 0x252219dc6330b3e 0x16340fc823709f2 0xcec33485bf0b82 0x18ce1f488f51386) (w 0x37042df833b0b1d 0x8de319823709f2 0x1e6219dc3511b11 0x294a319c88505ae)) (q (w 0xb5c44286cf1982 0x170c432819d0f32 0x8dc43d866b0b7a 0x2f345e388ec91eb) (w 0x190434283f704ea 0x29ac3118b5b0c8a 0x20ac2d985f9115a 0x294e11b887b0556)))) (q (q (q (w 0x34ec44683531019 0x1e640cb87b71a8a 0x23d4529888505ae 0x170c1b783750692) (w 0x23d632a82ab0b7a 0x34c42bc84971b59 0x17e445686bf0c82 0xaac3cc82d7110a)) (q (w 0x34ea62fc23710f6 0x370c1b74d3b8692 0xc826d6c2ab1b13 0xe9c4234dc1892e) (w 0x21ec69d87b71bbe 0xbc0ec4d3b846e 0x54418382489bb7 0x46409187b70646))) (q (q (w 0xaac1ba831d032a 0x215c6898d3b05be 0x1eda183cdad101a 0x1ca4077808f1a6e) (w 0x8f411a8a4d062e 0x34ec176830700d6 0x203442b8d130692 0x9d42ac43079b5a)) (q (w 0x4c40a84d3b84e2 0x1edc6f1c323020e 0x221416b8799032e 0xaac1ba819514a6) (w 0x36b4155836f101a 0x65c3cc4307860e 0x41c39487b7011a 0xd24526831701fe)))))) (q (q (q (q (q (w 0x8f411a836f06ea 0xaac6d6880d060e 0x8f627a86ac846b 0x1092183c35306dd) (w 0x2252526c34b06a2 0x36a44464dad9146 0x379636386c3110a 0x26e26f3c47b10ad)) (q (w 0x66c1ba49b98a02 0x37ae0418daa9bd3 0x46469e864b1b41 0x804592831a9bdb) (w 0xba436a88dc964b 0xc8418d807300f6 0x12446f582011b56 0x21ec3fa88471056))) (q (q (w 0x23761558235046e 0x215c6f7c3a71649 0x8dc43d884711ba 0x285a11ac2350fea) (w 0x123a46ec3af024e 0x24a43944a17822a 0x323a6f8cda51806 0xdda647c0f90256)) (q (w 0xb7c6d04df39b86 0xd4c4068107062a 0xdbc1a48d97111a 0x368611b887b0556) (w 0x1fd411b8ae110f5 0x211c1d385a310e2 0x8d4131825d05b6 0x1eda570c23710f6)))) (q (q (q (w 0x25746f4880d19aa 0x1fd411b887b0556 0xb6c2d188710c62 0x215c11a826304ba) (w 0x252c16c495d95c2 0xb6c318895d10ca 0x215c11a826304ba 0x37ac3db42d995c2)) (q (w 0xaac3fa884705b2 0x219216cc23710f6 0x36a44468be31ade 0x169c438823f0556) (w 0x16a444285f9108e 0x8dc43d823505b2 0x34c4423494b8cce 0x17e42d388710a92))) (q (q (w 0x8d416c85a9110a 0x215a16cc23710f6 0xdd216cc2d91296 0xf046ee894b832a) (w 0x8dc15583e904c6 0x2b861a4836e92bb 0x22124aec95d16e9 0x6743cc82d7122a)) (q (w 0x13e42888865134a 0x22225bac23710f6 0x2dd44ae82d911ea 0x20340e28da292bb) (w 0xc6c4fd82230692 0x1fd410082ab06de 0x257611b887b12ba 0x18ca5bac2010641))))) (q (q (q (q (w 0xdbc1ba8a53032e 0x4c43db8b750fea 0x21ec155895d0232 0x7146d04633846e) (w 0xb6c10086310446 0x18cc11f83310fea 0x8d4155826304ba 0x8fe16c823710f6)) (q (w 0x54a16cc0830451 0x215a319c4a717e6 0x2fc16d823f18be 0xb7612e826305ba) (w 0x8045928dc11291 0x8dc43d87f512bb 0x227a529c23f10ae 0xd3459b8c5f9aaa))) (q (q (w 0xd2469d86af111a 0x152469986051a26 0x18c42d2884710e2 0x20ac2de85b30b86) (w 0x8fc42b823710f6 0x8d616e823514a6 0x372a11fc0671885 0x8d42e085bd0462)) (q (w 0x29d4438821505bb 0x211c11a81f904c6 0x8fa318c23710f6 0x98c10a821711ea) (w 0x215c23d8237046a 0x10943bd46318c62 0x294e0cd8d9e91eb 0x8c4318867b1111)))) (q (q (q (w 0x3794621c235045e 0x235c31888890556 0x8dc43d82350462 0x219452989a48463) (w 0x7e418d42318462 0x8c418982df1b3f 0x8ae11a822b045e 0x85c4d281951435)) (q (w 0x8d4117823704c6 0x8be17a8376842f 0x1edc155819b1be5 0x85e115880d042e) (w 0x85c43286c71439 0x8dc43d82dd10e2 0x8d4318888903f2 0x98c10a42179886))) (q (q (w 0x85610b8237046a 0x85e2e085bd0ad1 0x2192115c6651b35 0x27ec277887b182e) (w 0xca419387f5101a 0x365a118c5c10b7e 0x36ea11ac88d1692 0x8d411887b70336)) (q (w 0x16f42e1888d0d5a 0x8d60e68b388463 0x170413185bf0455 0x31d454588568457) (w 0xc9440683290f6e 0xb76660887a846f 0x8c411b86318456 0x16fc10a8637110a))))))) (q (q (q (q (q (q (w 0x19fc34c42318b7a 0x8c6118867a846f 0xe9c2fc812313f1 0x305c48a887a9113) (w 0x1b0444285c10b7e 0x1b0c4328501134b 0x13e44d24a1b8462 0x305c50d88570e1a)) (q (w 0x16fc11886c310ca 0x22324d2c3e90b82 0x14044d28a1b913e 0x310e5468857143b) (w 0xc9c3fa89fb1019 0x305c43d8c430652 0xb72621c5c10b7e 0x219436388850cca))) (q (q (w 0x269444682311886 0x366e1a98b029b2f 0x22146cb8369101a 0x223462188650d8e) (w 0x3722621c231134a 0xda4621887113c6 0x22b44424c439b2e 0x215c67788650d8e)) (q (w 0x19e4332866710f6 0x269444682310cfe 0x36861a989689b2f 0x33bc0da4da3901a) (w 0x310c3db83250fea 0x2694446867f1b2e 0x27364e689229887 0x11ec331826718a2)))) (q (q (q (w 0x20341a98a1d10ae 0x19bc2e185511886 0x26942e0888d1b2e 0x33bc6f34a1d8462) (w 0x19bc2e183010cc6 0x223433f82311b2e 0x21c410b85c1134a 0x85c0e28da3143a)) (q (w 0x26944468a1d10e2 0x21ec1618da8943b 0x2234192822b0fea 0x1b1c4428d97134a) (w 0x8ae1188a1d10ca 0x8ac40683531469 0x22144d2888d0cfe 0x8c450e88650d8e))) (q (q (w 0x223419286308457 0x1b1c4428d97134a 0x18c61188a1d10ca 0x3724116858d05b9) (w 0x8ac43882170c62 0x287443286c7110a 0x26944468d970cde 0x85e2e085bf0462)) (q (w 0x2baa115c1c505f9 0x80453b422d874e 0x23bc42b423190ae 0x19be22788f28c63) (w 0x2214423822d0c61 0x21ec2d388710b52 0x1e62318c2170b42 0x42424749a5812e))))) (q (q (q (q (w 0x29de5c7870c943b 0x37c2621c44f07d2 0x6743db8799012e 0x215a628c1950336) (w 0x2194628893b1886 0x16a444286310d86 0x85c3fa85a1108e 0x24ee660888c8c63)) (q (w 0x16a443d88850c62 0x18c610b87f50b42 0x348c42b4c4399c2 0x167443d88470c62) (w 0x221410b85a310e2 0xe442ae4c5191de 0x310c43d41cf839e 0x314436388650b3a))) (q (q (w 0xbda621c217110a 0x73423d866305be 0x170c0da880d06a6 0x219433686310b82) (w 0x3144360888d0d8e 0x85c44285a310e2 0x3752336cc4310ae 0x128c1e08d9786d6)) (q (w 0x99c13184f90262 0x19b43db86bd07d2 0x223433f8c4310ae 0x22142ce8c510d82) (w 0x260c6df466d842e 0x26e622789b89307 0x15440e6880d036a 0xb0c42380830452)))) (q (q (q (w 0x310c6d388709887 0x16f40418229038a 0x113c31882c30b82 0x318a621c66d108e) (w 0x199429484f90a02 0x1edc30a82190b5a 0x18c4423844f1886 0x35ba628c2170cda)) (q (w 0xb0c631c87b0bf2 0x368e33688470c62 0x85c6d1859918a1 0x172c2e488ec98a3) (w 0x55451c8db49b47 0x270c4e485949b4f 0xfa413185bf1806 0x1edc31882190b82))) (q (q (w 0x31440ce87991886 0x300c6d349c98cca 0x65462187b70262 0x310e628819d0f32) (w 0x86410b89c90b59 0x310c33686150c62 0x27242cc8c629393 0x19b431882c3042e)) (q (w 0x247c33649c9908e 0x2f8c50d4c438c62 0x376250dc9c910ca 0x13e44b38c51887e) (w 0xb0c5f1888d1436 0x310c0ca86310cda 0x286e43889c910ca 0x286c3328ab510f5)))))) (q (q (q (q (q (w 0x286e438866d0c62 0x21943368be31275 0x286c2cc887b1392 0x199c118493b842e) (w 0x166443d86310cda 0x286c49d8217108e 0x4c451c8ae28463 0x29dc42b46318352)) (q (w 0x10fc1f4819b120a 0x8c433885bf0c76 0x16743db82150b7a 0xdd2336c217110a) (w 0x11ac3cc82c1032e 0x1fd43368865120b 0x16fc44285a90c76 0x8c433882150b7a))) (q (q (w 0x8f2336c7b7042e 0x8c433885c30b7a 0x168416e493b842e 0x24ec446866d042e) (w 0x260e6f089829393 0x114c2a281ab0f31 0x227c4b384f9087e 0x219442382c30ce2)) (q (w 0x85c2cc88711306 0x24ec44689c90fea 0xb7411887b70cda 0xb76336893b111a) (w 0x21ea030c0610781 0xca43fa859d13f6 0xb74193880d042e 0xb0c1b7466d8462)))) (q (q (q (w 0x253433688851277 0xca419387f5101a 0x85c118867105ba 0x48c4868856842f) (w 0x1e455942318232 0x19b6251885685bb 0x2cf43a084cd0a49 0x37324a6c82b0b66)) (q (w 0x2acc36b814505d2 0x19324b3c3d10722 0x3c4172814501c2 0x260e1e883910dae) (w 0xf0c2ae8bd90aad 0x2534384896700f2 0x19fc41583ab074a 0x255a1e1c549166e))) (q (q (w 0x8c078834f06ae 0x7c411282fb05ee 0x20ac2d9825d038a 0xbda4a6c80d0fea) (w 0x180c35c496785c6 0x1a445eb49c98a06 0xe9c3364a1b842e 0xd02336c3cf0742)) (q (w 0x48c42b8d8b017a 0x51c08c866d10f6 0x11ac3cc807f032e 0x18e421f852f0a76) (w 0x16f41f482630b7e 0x260a297c2150b82 0xb2403f814713ba 0x2c4438d87170e4a))))) (q (q (q (q (w 0x20ac2d98b1f06ee 0xd4c34c85d50a92 0x144429f453b8cfe 0x1c40a081b68cdb) (w 0x34cc1e7860500f2 0x6543368857074e 0x132c41585b30a76 0x19fc34c85d51246)) (q (w 0x277436e414186a6 0xb9403f8147138a 0x12bc3a6864d08b6 0xddc58888ed0e3e) (w 0x152441585b3163e 0x19fc1a986990baa 0x12b425788949307 0x6543368d8310ae))) (q (q (w 0x132c0a08bcd1306 0x20ac2d983531246 0x5062a48b3710ca 0x51c1e783a10461) (w 0x18141eb8d088463 0x16cc5428375159a 0x1c41ebcb1f1056 0x8c611884af80f2)) (q (w 0x35d24c1c4e90cd9 0x180c03c80710a0a 0x34a469983cf1a6a 0x4544c18857074e) (w 0x16cc118819509d2 0x20342a48b371056 0xe7c01183d694ef 0x27741f1847b0916)))) (q (q (q (w 0x5240778871028e 0xf5c091885687af 0xf5e43884af028e 0xe9c23a85050931) (w 0x1c744c18857095f 0x6540cb845b0e96 0x50453b8bcd07ae 0x21ec4388549166e)) (q (w 0x14bc317859f0b4a 0x219441585b30432 0x1b6c3b54141910a 0x9bc2ed8b1107af) (w 0x248c34c837707fa 0x14be58f867f0b66 0xc454285770799 0x2c540e2822512ae))) (q (q (w 0xd241a98355101a 0x52406a80ef0a5e 0x20ac2d98b1f028e 0x1edc3fa8083042e) (w 0xadc4ab452f8aa2 0x894114802305c6 0x15b40e281f1129a 0xe9c69483cd0716)) (q (w 0x974179898310ae 0x20ac2e085bd0b66 0x89212ec7f50106 0x15b454281c50aee) (w 0x16f44c683d10716 0x248a317c0830b82 0xdb4282894d9b06 0x11cc1148d870932)))))))))) (q (q (q (w 0xfcc2b6848d038a 0x215c1d383cd0716 0x18bc08a84e91306 0x14bc0ca825d101a) (w 0x17042d985710b5e 0x18e404182171056 0x1edc43287f5120a 0x16f42df8885042a)) (q (w 0x14436e8b6484bb 0xd4c15089c506ee 0x51c06a882b0b66 0x2caa297c0830292) (w 0x26341e880530722 0x18be06a80831056 0x1ce40fc8b6505fd 0x124433483b50b2a))) (q (q (w 0x21ec2e085b30b7e 0xadc11449578742 0x125c42b41c98392 0x14c20b89570d7a) (w 0x215c0908b2a92af 0x267c1c5839113c2 0x3bc297862f12ae 0x2c7c0a3814901aa)) (w 0x165c438867f1056 0x854482863910f6 0x20c2de85bf110a 0xa5f))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,120960708944025),(5,77380144848956864486310063),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(26,8117414157133347471493),(34,887310291930628229),(44,122060220211335),(48,126457663250575),(160,636372210820150329208507801625),(171,1031423831812808851),(175,216060074876946),(181,1153045214564843680),(184,9445746397715132317841),(186,1121523314164293729),(218,8412530502476195242009),(219,2150098844208105591415719610859524),(220,122603734704231),(221,1108007568822427798),(228,55528357437448),(231,454917443333464069),(236,10773132750418941878276),(237,10773348923201055662084),(238,10773348927599706152964),(245,101167217877125),(248,810742502202318980),(249,1026915284316102788),(250,1026919682362613892),(251,1026919682631049348),(257,463893304023654407),(260,10847144907794660253702),(265,72845455238512379174199438),(266,1925297),(267,2040043),(271,14094467225),(272,328785314934104086),(277,90713736257556),(278,508963389520404553),(279,238717171012993045),(280,4766923367658553317895202264055833),(282,486445391383273513),(283,8389492796),(286,140754468946156),(287,1108003719927357575),(298,1806001728584532012),(302,581882598956925753568615202889),(321,4746633559128831132590811559149716),(328,3355828239),(332,68009752131199995640807559),(336,454892702174330888),(338,1252047978764632082),(349,2150158270771006118241827769663505),(364,328789163828871193),(366,14647043593583743655945),(376,102266662445202),(383,328789163828887577),(387,8389042224),(413,55528894382125),(414,1135011022027194523),(415,76171587928187214358814888),(416,999894785526513806),(418,1108009767241474203),(419,968361891083747464),(428,37480611392548597437677612),(432,1053946228801650850),(436,1121531562716209305),(441,12683968544),(444,80273342496835),(445,70126147096801536703266948),(449,887298196832829572),(450,896305396087570564),(451,950348591616016516),(452,124804368744580),(457,436889300592959505),(458,1459221259950268420),(463,125358017388676),(472,12027664488512367419398),(473,12027736546106405347334),(474,12027736550504854511622),(479,117661570228391),(480,126457663250566),(481,319886196182454577349546886961635470409753),(489,101165808427158),(491,1643872141999194156),(492,454917444675936324),(493,15053020595190753755202),(495,923326993851793540),(498,932334193106534532),(501,986377388634980484),(503,119860593524899),(528,4058707082415199346758),(530,1842030525603495980),(531,62128246087753),(546,981902380337037398),(549,67076786634811),(556,68725651120160),(572,1751949738842415122),(593,122060220711062),(596,8744567407048492089396),(599,56630956449865),(604,423388948615282714),(610,123707407409302),(611,14698111124),(657,76473782453557429774450736),(663,4766923367658885363788278225174553),(669,319886196365001216751494881902993093165081),(677,222108194734179),(679,1826938),(681,436892599463755784),(705,131407277514886),(706,14765162565),(707,990895282853150867),(708,62126433763345),(711,1071984270166769830),(713,15302303891),(748,13429788193594314358828),(749,13429734148748914294828),(750,13429788193594314162220),(751,307042076661112988414421516332),(759,71637304344289428509073540),(760,1080994217999302828),(761,1135039063399170220),(762,1135037413527748780),(765,508963389319012425),(771,13503521126143398363182),(776,131957436039342),(777,131407076245678),(781,4169464113549619372064),(782,37480722203630075017445425),(792,69823768117495331263103129),(793,4990042279903893563844248003068052),(822,1013430876867526816),(823,508960090381541449),(839,138555311210682),(841,2435204417556077133828),(846,563000534513369133),(848,563000534983155732),(872,1751936540138848260),(873,47834259308569),(874,1769950938648330244),(875,1787965337157812228),(876,62128916865049),(877,1751958533056086060),(878,1823994134176776196),(879,3318039),(880,1842008532686258180),(881,7748447747163028619411),(882,3252489),(883,3318025),(884,3350793),(885,3350799),(887,3252501),(889,3318037),(891,3252503),(893,1080948033208582196),(894,56627600588808),(895,3318043),(898,3350817),(900,3252517),(902,1121522765952377038),(904,3252519),(906,3350823),(907,1769972931565568044),(908,14352044320389790793794),(909,1783483730447679532),(910,14499618272979467206722),(911,1819512527466643500),(912,87971199107208),(915,1117014218254172280),(916,129202415255684),(917,118211393142934),(918,1026940575633997924),(919,3252549),(920,3318085),(923,3252551),(924,3318087),(925,252563344724350999821138575364),(926,14794766178158820032578),(927,14942340130748496445506),(928,14610298737421724516418),(929,1787978535861379090),(930,1801492083522560018),(931,1837518131762454546),(932,12433582936723997425730),(934,3318097),(935,224307217989731),(936,9335137994716412084412),(937,3318109),(938,3318111),(940,307041169708493862060008505410),(941,80273342496875),(942,12950091770787864870978),(944,756685010740740136),(945,1026900988382969956),(947,729663412976517192),(948,1134987379439861884),(950,1080944183911415920),(951,6493974569610130817159),(955,963850593599782998),(958,1035908187637710950),(959,684627416702812184),(960,1008886589873487968),(962,140754468872411),(965,136905372786872),(966,80273342496840),(979,563005483322351657),(980,810728206269186100),(993,139103322169540),(995,5213203265182545509298726564601992),(997,508966138433806377),(1000,454889953395154949),(1005,8412706192895818137760),(1011,54429382639636),(1023,486444288650321940),(1035,8449491560009442959410),(1037,486444289657053225),(1039,454900949786730537),(1041,17614238560735380151456110419145769004),(1043,1117012568181407864),(1044,139103322128580),(1046,486444289120182308),(1047,77380587633869427754893516),(1049,9445872508401713119380),(1051,1116972980930379896),(1053,9445872508401713160340),(1092,508963388580765721),(1098,463922444504809545),(1099,463924093772251215),(1100,139105000063164),(1101,139105000063024),(1102,846777897163497605),(1103,1024094),(1104,779213455983067284),(1105,770131),(1106,108313439240333),(1107,463918595274473480),(1108,17614299348536116937945032780293390340),(1109,1071984270166614182),(1110,8188207207),(1111,828761848245551251),(1112,328780366661992465),(1113,1007638),(1114,1013432525396541492),(1115,51682885287958),(1116,10133848102),(1117,16846127252),(1118,1153060608667254932),(1119,434198),(1120,84122774044758),(1121,1153060609405583580),(1122,1013411081497002120),(1123,60480052568134),(1124,120960373399705),(1125,936832844864536709),(1126,833250051756556328),(1127,1013394038865428616),(1128,1121520016703504534),(1129,7382745171),(1130,14765711508),(1131,1058473467928977508),(1132,855768601864618126),(1133,1112492474403037332),(1134,56630687612935),(1135,828746454143238280),(1136,7382720599),(1137,9335178522163913654413),(1138,3557064724),(1139,84122639335476),(1140,1116976830227611700),(1141,9445872508951536042172),(1142,262470492037476332793191841836),(1143,140754200223928),(1144,103366442524819),(1145,53332488675408),(1146,1652879341253935148),(1147,55529901023268),(1148,140754468765877),(1149,7896039713597162946600),(1150,84122707067016),(1151,16980263060),(1152,53332488675360),(1153,1153060609002676412),(1154,8892389113149520158745),(1155,9445854497302006636713),(1156,1044936279962443912),(1157,1153060607592603709),(1158,123709488152726),(1159,770139),(1160,1139534415481462938),(1161,9445872500154973159629),(1162,7584145502),(1163,6308945942),(1164,1040445326731427912),(1165,594278926303732231058777817224),(1166,4026966036),(1167,7583637536),(1168,135254830145686),(1169,8389361724),(1170,8302025743298712887456),(1171,454896551270432809),(1172,828755250907390085),(1173,756688860038086696),(1174,1008928926440472731),(1175,7895715417587332726809),(1176,62128917020689),(1177,9076816018191838306482),(1178,68725651243059),(1179,53332153090118),(1180,508960090515644448),(1181,7583793193),(1182,68727664771125),(1183,13540387581146570522690),(1184,2271904730338006202848682145497134),(1185,434214),(1186,436900845800652817),(1187,770099),(1188,770086),(1189,1318960),(1190,309517049897745085402662322236),(1191,53332622778385),(1192,125908846542981),(1193,88517196365904),(1194,83572547723273),(1196,623994323983129723818510745796),(1197,9335106447525834768546),(1198,6912925737),(1199,1013411081497002132),(1200,1117010915222388856),(1201,109406776270916),(1202,68727664902197),(1203,32989308690468),(1204,4026966052),(1205,436892599463739424),(1206,62129655382057),(1207,16980336855),(1208,9335097462319832735908),(1209,1139539361270186146),(1210,454917442998018089),(1211,5132058759699407531524040141357188),(1212,508960090381426720),(1213,5838782489),(1214,8389042208),(1215,68725986730009),(1216,101716705206406),(1217,123709488234656),(1218,62126433837088),(1219,436899746289025041),(1220,47833453740057),(1221,4169401049959085973529),(1222,360328107062009881),(1223,463922444504735769),(1224,3557081110),(1225,53332152991769),(1226,68727664943149),(1227,140754200363239),(1228,328785314934104084),(1229,83015275585544),(1230,328780366661992455),(1231,328801260268757017),(1232,83015275585556),(1233,563017029805252677),(1234,1058438831433392144),(1235,8634116660276118233255),(1236,508960089106333764),(1237,7382818854),(1238,68726255394893),(1239,1130506872711053460),(1240,1126021967399051474),(1241,508962286787174438),(1242,3726571094801937383449),(1243,828761849185280148),(1244,508960090045882393),(1245,8117414157133011886213),(1246,756683907134595081),(1247,9335097462319832473764),(1248,17593863831559),(1249,117661570228358),(1250,238708374114467845),(1251,6198614968856924717088),(1252,67077122302031),(1253,109413085282471),(1254,115458654052412),(1255,14093623317),(1256,508960090515644441),(1257,47833453846550),(1258,1044961022799282309),(1259,963862685744357416),(1260,123708951290016),(1261,594278926303732227210487120008),(1262,56631627014151),(1263,62870046267194771252543621),(1264,14430011540),(1265,1121531562716111001),(1266,7674638252319962153096),(1267,16979755155),(1268,990912327162527892),(1269,1153058409375146137),(1270,101165338640532),(1271,563017031214735452),(1272,999903581149773966),(1273,32988100558865),(1274,563012082606874641),(1275,1035926876180766772),(1276,495452589698629654),(1277,6912647209),(1278,7674638264415596716168),(1279,67077793439838),(1280,1121523316177813670),(1281,9076811512392852299974),(1282,1108009218089869510),(1283,135254360244374),(1284,79167588868105),(1285,71032840871473328574242841),(1286,60480052568102),(1287,125358419640452),(1288,131957435981998),(1289,8117414164280978440340),(1290,33551491928950896100589612),(1291,14765555893),(1292,62129319755817),(1293,141303015776353),(1294,14765555865),(1295,6789217068524942598277),(1296,67627347927110),(1297,828761849185206425),(1298,1153060609605869629),(1299,8389509214),(1300,9445818456959444705440),(1301,1153045214095081632),(1302,9445818456958974943392),(1303,1153045213625295008),(1304,1153045214564933792),(1305,1153045214363574432),(1306,563017031214735420),(1307,609137532243065544873781567513),(1308,828750302635278469),(1309,115458654150789),(1310,1112490273768939653),(1311,120956212289669),(1312,136904701681848),(1313,846777897163571353),(1314,828761849185116221),(1315,508946894630821896),(1316,508946894631018513),(1317,1153060608667295932),(1318,1842030525804879918),(1319,990895284665188500),(1320,9445872513900143747260),(1321,1058445428234395681),(1322,9076843046387410083975),(1323,115461875736729),(1324,68727060881502),(1325,1022420481855627428),(1326,1022418282630906004),(1327,8781690634858913120422),(1328,118210654806169),(1329,8389492828),(1330,8892371100950437871782),(1331,360328106927792145),(1332,508963387641036817),(1333,62129655570480),(1334,131951059410985),(1335,77681785940469776760602760),(1336,508966136420106257),(1337,8117414159882596286597),(1338,463926292795432998),(1340,101167217795225),(1341,139103322128532),(1342,1153045214430232671),(1343,9076870068535266418886),(1344,77380587633865579531305157),(1345,810740302977540228),(1346,1024110),(1347,77380587570812985120686244),(1348,125355601207437),(1349,140754200363223),(1350,136904768676024),(1351,1080990366486618164),(1352,7583563793),(1353,828761849185247365),(1354,9445818456959444811983),(1355,950367834143244420),(1356,8117382633035467374724),(1357,216195324518277137),(1358,140754468831420),(1359,140754468438139),(1360,120960373129285),(1361,563012082606710825),(1362,1958010),(1363,138004213055654),(1364,508960090381426713),(1365,1080987069898653895),(1366,5030602148861385268364493989281940),(1367,508960089106317320),(1368,1080994217999302821),(1369,1787965337627713540),(1370,62129320009769),(1371,794715),(1372,123314603042287727034376258),(1373,42041703709569996652487871197344858257),(1374,60480052568105),(1375,7584178224),(1376,1826941),(1377,141303889002621),(1378,968371786755506323),(1379,14429888659),(1380,14765670581),(1381,180243),(1382,204819),(1383,679958),(1384,1153060607593251003),(1385,16980263093),(1386,37480611536681379444654146),(1387,37480611545690227966836802),(1388,125358017388709),(1389,71637267414776882990039188),(1390,120960373399685),(1391,139105000063008),(1392,1548336),(1393,8523395679379461947524),(1394,1117015317564457080),(1395,74962477582580656228188280),(1396,8389402711),(1397,62129320009798),(1398,68725651243067),(1399,1007654),(1400,27490542338055),(1401,130299712094288),(1402,7584178256),(1403,108312969494662),(1404,508966137896763471),(1405,563012082741321808),(1406,563012082607079492),(1407,138003609215111),(1408,16912310332),(1409,68727060865084),(1410,1026929026667749508),(1411,14765670421),(1412,125358017388685),(1413,8412706204990915911840),(1414,5030503101870477696266551345455112),(1415,68916889132202542184530068),(1416,8187682863),(1417,81915763957768),(1418,74960337607122626161082516),(1419,307042983687519092713074475052),(1420,1121522765482082451),(1421,307042983687532610109160570929),(1422,401455),(1423,8389091360),(1424,2271892346101135253292025345753104),(1425,7181475876),(1426,6912786473),(1427,3288719382),(1428,120960709066900),(1429,2435204416456364179460),(1430,8389361723),(1431,56631627210784),(1432,120960709066933),(1433,53332622934041),(1434,56631425687559),(1435,563005485335814217),(1436,59380540940324),(1437,463924644199129120),(1438,14610298741271156064322),(1439,59380540940356),(1440,55531578957860),(1441,77380587498732848476881044),(1442,770107),(1443,876638),(1444,1548320),(1445,1153060609606778989),(1446,811102),(1447,67076719501344),(1448,118207567093831),(1449,8449455565305607004329),(1450,184668476852469765),(1451,22542136057863),(1452,8188076111),(1453,901179),(1454,7932996257091530309764),(1455,8892262985418631422092),(1456,1085494518219399313),(1457,15053047628335000698926),(1458,1819512527466668073),(1459,9335169493521698947224),(1460,121510397182038),(1461,549493036985049138),(1462,360328106927792153),(1463,887253111956381721),(1464,130307430326404),(1465,122060220711047),(1466,6912548886),(1467,262471701406026817888745537580),(1468,76473266007791356970631330),(1469,770070),(1470,16846127300),(1471,454903699236519941),(1472,56631627382820),(1473,122060219670551),(1474,76473745654667421699965096),(1475,1085481319381696648),(1476,436899746557460497),(1477,108306794856456),(1478,103366442524835),(1479,122602056712224),(1480,9076798001593969074199),(1481,8634103167071704154309),(1482,8634103167071972606100),(1483,14942340134597927993410),(1484,1957982),(1485,436900846203641888),(1486,463914747386470468),(1487,14832083052),(1488,14429618269),(1489,14429167637),(1490,9076838533990616055943),(1491,103366241173668),(1492,12148039741),(1493,68722698330144),(1494,1108003719927685318),(1495,74357498236005667501834374),(1496,74356870952116169260793888),(1497,15436906723),(1498,115461875736723),(1499,138555311235258),(1500,12027664488512367419431),(1501,139103322169477),(1502,436900845800595473),(1503,8117490733720645304465),(1504,563012082606932009),(1505,8892267488468502978700),(1506,8633904988345255444642),(1507,6912622639),(1508,56628204453895),(1509,17614360195764927892965315670062546948),(1510,56631426162767),(1511,15053034108739421585474),(1512,71335183677961894102401192),(1513,7674638256168252850309),(1514,9150566960191495512184),(1517,579423948211471653439678988439),(1518,88859811269304740122779671),(1519,140754468774069),(1520,67102983767830900373586054),(1521,1139547611433017528),(1522,563012083211083824),(1523,1157548812446998676),(1524,9335178533710866424028),(1525,139103322013844),(1526,9445872513900143747292),(1527,5192923331761425261500518847054021),(1528,6789217058628868055173),(1529,126457663250569),(1530,135255031472281),(1531,7268773850052505419816),(1532,130298906689604),(1533,6789217058628868120709),(1534,1139547611097391288),(1535,9076834030390988685446),(1536,55528894308372),(1537,101165338599559),(1538,7932928701997742358663),(1539,1049447026616762533),(1540,828750302635262087),(1541,70126147029240945290018964),(1542,68915560935102388437680260),(1543,120960977502356),(1544,12684599388),(1545,8892375604550803300525),(1546,68727060865116),(1547,9187550532977523703905),(1548,1062977070912282788),(1549,9335174030110769250488),(1550,6789122479188201316485),(1551,1121526065091354820),(1552,1121527164602982497),(1553,51682885648409),(1554,1153058409308528824),(1555,62128715882575),(1556,9445854463213723517081),(1557,508946894630887441),(1558,563003285842878496),(1559,14765162643),(1560,47830903496712),(1561,584377824689863841435209760933),(1562,9224480049372071608498),(1563,14765670533),(1564,7268863942938726662278),(1565,53327991848980),(1566,66498668558093459783843974),(1567,463926291520200745),(1568,101167217918116),(1570,8187830325),(1571,140754468610253),(1572,1153045214564941977),(1573,138554573168781),(1574,981897982155882520),(1575,6308945945),(1576,123709957603409),(1577,1108003719927685270),(1578,84122572750983),(1579,115461875507347),(1580,1044962122512498852),(1581,1153045214430625945),(1582,1013431976714698897),(1583,309517049565640635082829316140),(1584,76473450434700800018350225),(1586,6510272534),(1587,8449455562006065258644),(1588,53332153090070),(1589,1013430876397756576),(1590,720660063086321797),(1591,53881573187643),(1592,123709958095056),(1593,123709957996749),(1594,5838905369),(1595,7584145475),(1596,1040449725517054102),(1597,14832083004),(1598,130298906689572),(1599,3006791),(1600,74357129229057803783684231),(1601,136904097587350),(1602,72846082459332233862955144),(1603,125908510998661),(1604,9187325324955051303060),(1605,139102650998932),(1606,16980304020),(1607,828755250437578897),(1608,14094540948),(1609,60479448473622),(1610,62129789542417),(1611,2751725585),(1612,1139534415212748953),(1613,140754200436967),(1614,633901773859715322775500120212),(1615,140754200355045),(1616,123708817047700),(1617,135254830145734),(1618,1108007568553951367),(1619,122060220784775),(1620,136904097587335),(1621,1121523864993865881),(1622,609139043437913678975786860679),(1623,9076766473643772420231),(1624,16980263065),(1625,72846340682231216505757705),(1626,1135039063399170237),(1627,9076838537839242788999),(1628,1121531563320606945),(1629,1121528813937500375),(1630,1139543212782297220),(1631,75264192600716641195188359),(1632,8389533799),(1633,9335137996365948010660),(1634,140752589668572),(1635,16980304025),(1636,1126035161941164083),(1637,71335183677961894706487477),(1638,1153045214430625887),(1639,1108007568822427783),(1640,1153045214430625999),(1641,1121531562649125033),(1642,1153058408234393753),(1643,62129789599785),(1644,140754468823265),(1645,8892253978219376681096),(1646,14765711513),(1647,9445872508951536083125),(1648,56631359103017),(1649,950360688592978068),(1650,9335097462319832539309),(1651,1139548160517701693),(1652,490936345016475718),(1653,262470492332655769768214151186),(1654,1121523862712123545),(1655,8188076119),(1656,99515869855891),(1657,6678482547142590365841),(1658,131406002446470),(1659,609136625549358436973200851078),(1660,8671014676763920572441),(1661,72544293960510362747142292),(1662,140754468945981),(1663,138003474841748),(1664,14764515349),(1665,7674633757517434462344),(1666,7674633757517434527889),(1667,1153045214430617760),(1668,262463237744553761983627837444),(1669,53332488675353),(1670,436896998047211552),(1671,508966137762521136),(1672,77380144848956866029813934),(1673,1450044),(1674,139103322169492),(1675,139103322169365),(1676,9224493560170953719986),(1677,633901773527669423098173849748),(1678,454892702778163205),(1679,68917073743762315646640276),(1680,1153060606586691772),(1681,463926292795433001),(1682,463922444504473622),(1683,47833453633555),(1684,463918595274121235),(1685,4094124070),(1686,56628137549862),(1687,128106796458149),(1688,495452590436966473),(1689,495452590638293065),(1690,66496380738436621734060102),(1691,47830433693704),(1692,9445872508950931742893),(1693,55531914371117),(1694,463918595878494230),(1695,5838782483),(1696,1008890439305035872),(1697,360328103773405189),(1698,1139548160517742780),(1699,9445818456959444689056),(1700,62127776063527),(1701,2515298598550835422096582739853378),(1702,68727664771117),(1703,9298280544712867446968),(1704,8302034716959037333646),(1705,901142),(1706,262472003526792244406432153644),(1707,8634089656273022886021),(1708,53332622811168),(1709,1139547611097530583),(1710,756686660008181800),(1711,252559716987521837668862312452),(1712,2271904729128194831414527776571396),(1713,152464945386648437918088218512290643853316),(1714,8412679160296561352741),(1715,1134986279256858705),(1716,2028404386586195586886435954900998),(1717,828755250437603473),(1718,7382687823),(1719,508967237542551600),(1720,7382769751),(1721,1008926177124515936),(1723,1139532215585275928),(1724,436896997912944708),(1725,454892702778335252),(1726,1153060608667254963),(1727,1067474069577007252),(1728,8191322730618124664967),(1729,32040076413534073967444034),(1730,67077793480783),(1731,47834259382345),(1732,15771017264),(1733,8560329705974398263431),(1734,119687567288493311217205314),(1735,13503521126143398363185),(1736,1067476821644779680),(1737,990907379897245829),(1738,454892702644117512),(1739,8191250687319147225223),(1740,9076870068535266394247),(1741,68727060865077),(1742,391853302507315220),(1743,1368114),(1744,8389042212),(1745,2292182188181463838263381710028846),(1746,828750302635253896),(1749,56628070391816),(1750,56631157776457),(1751,20771479616327491572077834781940203566),(1752,56628405936150),(1753,1058408042221805616),(1755,968375085693083795),(1756,109408991109221),(1758,1071984270166507591),(1761,15771082805),(1762,391851653038546966),(1763,140754468823260),(1767,1062975421308764293),(1768,51682885648403),(1769,1058445428503257222),(1771,95668787273879),(1773,10773132750418941878293),(1774,999908530361467015),(1775,5839044633),(1776,6510272537),(1777,7932915196147132473480),(1780,6509953049),(1782,680100174420844585),(1783,56630687899689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691715,get4 s2691715 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691715 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19b444f8d5510ad 0x2d0426582e31622 0x73449182f70452 0x19fc41585b306a6) (w 0x18be0ca80830392 0xbfc6c1836d1245 0x165435e81f90a0a 0x123442b86530746)) (q (w 0xe3408a84e91306 0x26341e883a10716 0x19fc41585c10b66 0x18bc40681950106) (w 0x21ec2cb88710a5e 0x16f42df82150c72 0x18be4328885120a 0x1d224abc74908b5))) (q (q (w 0x16cc35e845b0a0a 0x106435c47499056 0x260c42b87490836 0x6540cb862f135a) (w 0x21ec2cb88710a5e 0x1fd4482863904ba 0x286c432867f0282 0x221410a85bd0b7e)) (q (w 0x1e620a0c8470f6e 0x66c0cb886508d6 0x16fc482863a84bb 0x1d02297c2150b7a) (w 0x14a426684cf083a 0x1b5c29788650a56 0x52402980d50062 0x263404183d1028e)))) (q (q (q (w 0x10fc41585b3108e 0x16f42df863b04ba 0x10fc118452f842a 0x167c43d884704ba) (w 0x14bc3fa85a510e2 0x16fc10a86370c76 0xf22118c8850b7a 0x215c598838b0786)) (q (w 0x14a429d8501101a 0x8c4432852b0996 0x1694423887b10e2 0x97429787f50b3e) (w 0x50431b863b087e 0x221410a85bd0b7e 0x170c56f41418f6e 0xfe429542318b7a))) (q (q (w 0x8c21e1c44707a2 0x2194118c7b70336 0x22140a0888d0d8a 0x11ac64b87988a5f) (w 0x14bc31d825d0fea 0x221410a85bd0b7e 0x132c6e3453b8f6e 0x97429d88650a56)) (q (w 0x16fc297863b087e 0x1edc44282150b7a 0x1572297c141111a 0x35436b8391005e) (w 0x20ac0a3814913ba 0x20ac559453b8a92 0x20341b288988abb 0x1b5c2ae814301e2))))) (q (q (q (q (w 0x2cf429d807900e2 0x20ac2de85b30b86 0xe341ec852a8a77 0x12c435e43d9888e) (w 0x149c56a85270963 0x2cec1ec853b0abb 0x223441585b30a92 0x370c1b8453b8336)) (q (w 0x21c42d288d7101a 0x1c436a87248c5f 0xf3c3a4c2c900f2 0x2b341d08b1d04da) (w 0x33e405f837506e2 0x167c31c843f08de 0x211c317853b10f6 0x16f41f483e30b7e))) (q (q (w 0x66c10c82151056 0x221444686c510ca 0xe9c3e188568a77 0x1fc1e883cf0716) (w 0x18be21f846b0f32 0x219429584cb0d59 0x974423887b0c5e 0x18dc31d859f087e)) (q (w 0x504446852f0a76 0x16f42df85c3110a 0x12620a0c7b7042a 0x351212ec417184e) (w 0x14be2de85c306ca 0x16f42e18ae11a89 0x5043fa82c310ca 0x19a451b88468a77)))) (q (q (q (w 0xd346aa88570c5f 0x188c2e6860106de 0xb0c41585b30c4a 0x5043db867f132a) (w 0x241630b8a8491af 0x10fc2a184cb0d2e 0x19fc44f84f911ae 0x5aa46bc141032a)) (q (w 0x27fc31184f9087e 0x65446b887b0bf2 0x19fc0a087f50586 0x14ec44686c906ea) (w 0x1fd443286150586 0x360a0b5c2170282 0x282c423453b895a 0x26361fa853a91af))) (q (q (w 0x171c30b88d710e1 0x2032438c1410f6e 0x7fc36b48d78a5e 0x1b3c6e34a0b8e36) (w 0x50430a85270996 0x22340cd82170a36 0x18bc43d4a1b8f6e 0x5043db86230bf2)) (q (w 0x18bc22788468c5f 0x50450d850110ae 0x5043fa816b0586 0x5044388db28c5f) (w 0x21c430c8a8490e3 0x14744b648718282 0x19fc4388697113e 0x1fd40a0816b0c5e)))))) (q (q (q (q (q (w 0x1a04256869682d7 0x14a42668ab88c5f 0x48437048718a4e 0xd3c34c411d823a) (w 0x180438d4a1b8d06 0x16f42e1889a946f 0x1444490489b911a 0x22cc028820894ef)) (q (w 0x17e438b870f1292 0x16cc35e86bf168a 0xacc15e816b0432 0x226e44f889b0282) (w 0x248408c8cc90639 0x2b7e2e085c308f6 0xd5459ec2bd06dd 0x188c137861e97af))) (q (q (w 0x309e1fe861e97b3 0x235a621c38d0791 0x219444687b718ea 0x1ca4046876e91af) (w 0x65c3cc81790202 0x5ac3db8215032a 0x2eec244834906e2 0x215c273847b0d66)) (q (w 0x22342de85c311ae 0x1346e2417990ca 0x5e23b7c123009e 0x1c3a0bcc88d0462) (w 0x82417382318e2e 0xc74300805511af 0x377c6608a850642 0x8642d9867f132a)))) (q (q (q (w 0x1edc0a0817902d6 0x5ae42b87b70246 0x330456f866910f5 0x5e40a0889b09f2) (w 0x8c4104414182d6 0x22b20bcc60102d7 0x3512118c5f91442 0x14bc44647b78692)) (q (w 0x22143628cd88a5f 0x173468786969137 0x16cc1b7834d1aaa 0x1aec30089951056) (w 0x132c2a04a218cfe 0x1b2451086190d2e 0x19fc35d86910c2a 0x1b5a510c4f9042e))) (q (q (w 0x88c1138127004e 0x363c14983211a7e 0x1d0438e87730c0e 0x164a56fc82b0b66) (w 0x24431c87290b2e 0x54c02b80bd08d6 0xfa413185bf021e 0xd040a082150b7a)) (q (w 0x15e0a081a904c6 0x7ec0ff80231ac1 0xc74190872905d2 0x15c08c812b025e) (w 0x13e4415895d10f6 0x221433f86bb0846 0x227c0a081a91442 0x23c05e40578a5e))))) (q (q (q (q (w 0xfa41318cf302a2 0xd0408381410646 0x90a083c2630282 0x1ca40fc809503ca) (w 0x464095812f0642 0x15c3fa8323020e 0x13e40a082150352 0x2b8a02bc52f113e)) (q (w 0x2f443d81530122 0xe846ee8b251ba6 0xd0408384a30fea 0x98c3ec81310352) (w 0x14bc44f84f907d2 0x15e0a0805710ae 0x56a05ec10f0281 0x6a40a042438076))) (q (q (w 0x1f6634388ac8a5f 0x3bc16389a502a5 0x4640a0891d06de 0x1afa4d2c2e1063a) (w 0x1edc4d2417982f2 0x15c40685bd0b86 0xb0c6c4452f8a5e 0x15c406852f0fea)) (q (w 0x14be432888d1136 0x227c35d84230a75 0xd4c34c892307fa 0x20ac2d9852f0cfe) (w 0x15e4328057101a 0xc82297c11312a1 0x6bc0ad453b83f2 0x2196274848e8f6f)))) (q (q (q (w 0xdbc44683490d5d 0x1b3c2de85c3113e 0x85c02b851b0586 0x85e02b85010c2a) (w 0x8c05781610e51 0x1b541a0818f0f32 0x35643b98195033a 0x24dc20f8adf0c0e)) (q (w 0x228c35f8ab703f6 0x46409381251292 0x98c1b5895d16f6 0x146c28c882b04ce) (w 0x140424883ed07d2 0x85e3fa821700ae 0x35641ba82bb0f31 0x24dc0ca81a7083e))) (q (q (w 0x1afc55b81070526 0x2dec08c89491146 0x50441585b3168a 0xfb41f4851b0a32) (w 0x85c02b85010922 0xaee320857a820f 0x1b541a881d105ed 0x15dc104870f0e2e)) (q (w 0x228c35f89370526 0x2dec4a18125024e 0x2d1441585b305c2 0x85c10c80570a02) (w 0x34a083c107101a 0x4bc394809d08da 0x1e64647809719e6 0xfa41f18195033a))))))) (q (q (q (q (q (q (w 0xc8c02b851b042a 0x133c5c441d18282 0x85e09386d6842b 0xf8e36886ed01e9) (w 0x1fd21f6c20711b9 0xdc41618a5303a2 0x746442805706de 0x363a2decac70e51)) (q (w 0x16543bd83a10aa6 0x1afc0fc821d084a 0x15c43348949168a 0x215c2e085b30b7e) (w 0xab415b8057020e 0x21ec10089488b67 0x18541b788470b66 0x86c17b41d183a2))) (q (q (w 0x86e170836f1286 0x1be20e8c1d1101a 0x35401782a5001a 0x22fc4a182f700a2) (w 0x378c40682e1123a 0x6540ce8799012e 0x50409c882b06e2 0x1fd4083885700ae)) (q (w 0x22c2de400d83a2 0x6740a987990076 0x242658527032a 0x41c42b814114c2) (w 0x4c440680bd00ae 0x370c08388570282 0x113c292400d801a 0x2f60ce8c9680af)))) (q (q (q (w 0x19a46cb83e90781 0x98c23d84a3094a 0x41c42b814104ce 0x215c098800d09f2) (w 0x188a006c141020e 0x2a42083c4230832 0xebc24e4141832e 0x289a0e8c11d0dc2)) (q (w 0x13bc5564263883e 0x175434c426786ca 0xfa63418698875f 0x89a2d9c61f1105) (w 0xc820eec22503ba 0x16fe6a985bd8aee 0x17061a881d305f9 0xfa21d7c355075d))) (q (q (w 0xb0c55f43e9869a 0xeb40fe88ec8b87 0x1abe0128b5483fb 0x1be6012802f0451) (w 0x1ca62dd85b90c99 0x1e660e3835105f9 0x22a23fac6010d7d 0x20360e682e1038e)) (q (w 0x152a034c0af00d1 0xe8c1d3882b8e7e 0x152e2a5864c908f 0x215e15c82af0e35) (w 0x2a1a43dc34f12cd 0x178447583490456 0x221601f8a828457 0x1272446cce705f1))))) (q (q (q (q (w 0x1cc1e6489b824a 0x17e42a548a98752 0x195c2b3454b8d6e 0x25462cb856691bb) (w 0xeca4b3c1251595 0x15344a849a58402 0x2024254880f12a3 0x3413444a9900e)) (q (w 0x1f1e00687c684d3 0xd824b9c00d12e5 0x344ac4361801a 0x256e006895a92b3) (w 0x6a00ac00d0029 0x3400f401b801a 0x28860068b94803f 0x2f12529c00d1725))) (q (q (w 0x345ed4a83801a 0x2afe0068b78950f 0xa0a56fc00d1aad 0x344d34283801a) (w 0x269e0958768801b 0x1ea2225c6830895 0x35fc2f84b55802a 0x99a5bcc6b30822)) (q (w 0x7c3b44267834a 0x2de65bc81829713 0x5400f801b0ef9 0x2e561d0849c9727) (w 0x2f160f385a51815 0x7c5aac01b16a9 0x1b603683ce97b7 0x302e00a801f0ec1)))) (q (q (q (w 0xbda024c09d0091 0x166c62c4c638c8a 0x5400d8b8898b3 0x35a4135836e9713) (w 0xd4438f4c8f85ee 0xea424e4cc98696 0x7040de831299b3 0x27c05085f099cf)) (q (w 0x33622f8c1830d66 0x25c0ad4cd9824e 0x33e62e3855e99e7 0x32262cc1e718b1) (w 0xb4c1344d0f8166 0x58c1344d57859a 0x60c0bf809f1ac3 0x79c2f84d7592e6))) (q (q (w 0xd9418883170cb6 0x365e13e86b49b13 0x2e226d3c1610505 0x302a6d4c46108ce) (w 0xacc1ba4c0b8036 0x25cc52782689b67 0x2ac32d88e2949f 0x60c1888d8903be)) (q (w 0x1ea244ec89d062e 0x4ac6d348e381c6 0x369e2e2855e9b13 0x36226dac6010d75) (w 0x19044564d89803a 0x36fe13982f69b77 0x1a6435d861906dd 0x370e33f83531b83)))))) (q (q (q (q (q (w 0x371635d8d8f06dd 0x371e362845f0a85 0x18826e4cb1106dd 0x178446e4dcb8c02) (w 0x1afa46ecbed0b4a 0x9c40ed4dcd942a 0xf226e9c2fb05f2 0xb843944dd587ea)) (q (w 0x33de67b85909bb3 0x28442c64ddd8b42 0x37964fb88c69bc7 0x26fa6f3c9f70931) (w 0x4bc41b4deb83c6 0x182c2c64df18256 0x37d60ce89869be7 0x151a6fbc1230285))) (q (q (w 0x209a6fcc6c508d6 0x144c6e34dfb8a26 0x37fe1fb83c89bfb 0x15a2700c6c517d9) (w 0x9a2701c5e10b4a 0x26fc1344e058bda 0xa5c4ad8b5314b6 0x19ea52dc249049a)) (q (w 0x17ca5a9c5a90d8e 0x15ac703c5690812 0x1ab42028c5a9c13 0x17dc2c64c5b905e) (w 0x242452d4e0b8d76 0x2c446e5490983ce 0x1e43008d5e94b7 0x1b0433d4e0d8d76)))) (q (q (q (w 0x334a708c5a91c1f 0xa2c1344cd38cca 0xbac0ef82689c27 0x36ba70ac311062e) (w 0x4ac3d44daf8b9a 0x1374276801e9c2f 0x386e6a48d5e9c33 0x22c270ec28b1abd)) (q (w 0x13bc66248b1832e 0x25404783889c3f 0x55c2d289091c06 0x38645aa4e2183ce) (w 0xacc6e54b5589ba 0x48403881449b97 0x269e09789a69c33 0x15aa711c5f70b1d))) (q (q (w 0xe9c4fc4e258ca2 0x60a713c5f913f3 0x169c33c4e299896 0xf5e1eb85da9c57) (w 0x1622716c45f104d 0x151a2c4c79d032e 0xca45a94e2f88ca 0x38ce0b2817c9c63)) (q (w 0x388a6eec6651bb9 0x6745484e238742 0xb4416582689523 0x136c27588269c6b) (w 0x38e61638a689c6f 0x1f7271dc36d0c49 0x203271ec1bd1c06 0x183c626480d8396))))) (q (q (q (q (w 0x10ec1a04e3f84d2 0x299a720c60f086e 0x12ec5ed4e4388a2 0xbf448587fe9c8b) (w 0x242e54489ae8fff 0x7da4d7c0630b21 0x378c2c84a898bc2 0x392632089fe9c8f)) (q (w 0x27f2725c5e904d1 0x59c26449fd859e 0x21e0ce808682cf 0x3062711c1f91c45) (w 0x1b746644c198b2e 0x393e0fd89b29c9b 0x3812728c28b11d9 0x13dc3564e058d16))) (q (q (w 0x30843d94e538bd6 0x2f4272ac5f70bf2 0x177a72bc6ad0cae 0x7ec4a14e5987ee) (w 0x397636e8cc91cb7 0x2662037c06f028d 0x10144174e5f8336 0x1ac470286b4905f)) (q (w 0x20bc3564e0592e6 0x17b46cb89be905f 0x365e1598cc8937f 0x22d2730c4ef1c09) (w 0x1b0c2a3854509d6 0x71c17b4e638352 0x26ee08289ba9ccb 0x2f8a733c3bb0b21)))) (q (q (q (w 0x6944c14be38cce 0x38f60e18e3c9307 0x1cea254c6910951 0xc8c710473b86fa) (w 0x38565c68e149c43 0x211a318c5110c61 0x16d46d743818702 0x368e2da8da2908f)) (q (w 0x34b2141c1a10505 0xd9444e4d2d840a 0x7f61be81fc913b 0x2dc212ec41904b9) (w 0x12342b28c3d001e 0xc4432d86b30cc2 0xd9408a831709ea 0x158461b839e86fb))) (q (q (w 0x194c24384090cf6 0x19dc32784e70d5a 0x2f7c47c465b8d86 0xe062dc838091f3) (w 0x29422dcc0f91b11 0x29f2528c5e11996 0x39643114a7d832a 0x219c670887c97bf)) (q (w 0x1ad43458e4a987b 0x5226c4c9730d62 0x392e0cb8daf80fe 0x1fe26fdc50d1bf5) (w 0x17e439d4e599332 0x9d4310473b8bfe 0x31fe63f86068c43 0xbea734c67d0d79)))))))) (q (q (q (q (q (q (q (w 0x65c0a34e6b8396 0xd9455d407d80fa 0x39b620581829577 0x150a5a1cd1f1685) (w 0x13bc5a14d1f88c2 0x242c6a24b4386ca 0xd942778cfb0306 0x28a2485cb430d8a)) (q (w 0x28a62758e371bf6 0x151c2a084651bf5 0x326a514c1a91452 0x256c70a4b438d82) (w 0x252471186be9c2b 0x306271bc501126e 0x9a2619c54d1866 0x35a2568c95b15a2))) (q (q (w 0x385a6b4c2510696 0x46445f4e17825e 0x39c616f831c9cdf 0xbea3ffc1cd0ffd) (w 0x75c0db42e585ca 0x19ca17dc5c105fa 0x311c45a4e738d86 0x13c46054e758a82)) (q (w 0x4044f34e7789be 0x25e6265897893cf 0x14a273cc043091d 0x35bc3d54e7b9a1a) (w 0xdc46cb83749cfb 0x27408981829b2f 0x144c05a81909cff 0x64421580d09d03)))) (q (q (q (w 0xe5c2b64e83816a 0x112430f4e858bd6 0x3a2603c89c49d0f 0x33240b180a51c25) (w 0x44c36e817f0306 0x7a44ea4e138046 0x2dc43594e8b8a9a 0x3a3e66482fa9d1b)) (q (w 0x3a1a25cc4750971 0x3a1e47083db0b92 0x75c68e839111ed 0x3a46200839e91ef) (w 0x355426b815d0971 0x112437f87530e7e 0x17146e586251992 0xd441a5836d0d66))) (q (q (w 0x310a0aec6910692 0x125c282873f0892 0x1bfe04680688973 0x148e1a4836d0a45) (w 0x34da621c2e305f1 0xea419089671c1a 0x48c45980051bbe 0x17dc6de8dde9c1b)) (q (w 0x48c29d81231aa6 0x203c6dec59f0a77 0x8642b88c751c1a 0x383463a88009c1b) (w 0x22dc7118c929c1b 0x4043d448b79326 0x1f8c6ce88009927 0x161a706ce0d18ea))))) (q (q (q (q (w 0x9ac1bb45878202 0x22da749c35105fa 0x23b245bc5010246 0x141c1498c4d07e2) (w 0x1af435d83bb0a0a 0x1433e8689154e 0x5aa74ac1f90f6a 0x1b142e287b91b96)) (q (w 0x1dfc74a86b11a8a 0x49c0928e13101a 0x6942c388bf1286 0x1ed43d080050ae2) (w 0x13d41a8834b0692 0x33be33e8cee9d2b 0x1b3c451859f1c6d 0x33bc3588e978a02))) (q (q (w 0x3a661a484f50f5e 0x1ee474dc44f12d9 0x30043d885e10f56 0x1acc2e28e990f46) (w 0x13d474a87af19de 0x3a56472891d0692 0x5e274cc3511239 0x3a543d24179968a)) (q (w 0x34746af4e959c1a 0x14044518e369d3b 0xc7c02a849e9c6f 0x16841954e9f824e) (w 0x199432d8e731d43 0x49c1498e9c9d47 0x15c445f894312ce 0x3a763d882e1000a)))) (q (q (q (w 0x140435f85f71842 0x35ec3d84ea58432 0xcac33a85991d4f 0x19941708ea50f46) (w 0x1e9474a8ea30f5e 0x395474e46759c1a 0x1ebc10c85010d7e 0x2f744a14e9d8f72)) (q (w 0x39547534bdd917e 0x3a743d182e10d7e 0x1e9433a86c10f72 0x3a5475187af0a02) (w 0x1ec36b46759c1a 0x195c33e8e0a9c1b 0x6c4e14e558c9e 0xe5c2c8858d0866))) (q (q (w 0x1a2c344848d001a 0x166c2a6864f0cb2 0x20ce27a88329d2b 0x19643448a530919) (w 0x20b60e6882c9d3b 0xe0a751c2c10451 0xe5c1f7801b003e 0xe1c2464ea5873a)) (q (w 0x6c00a8a53003e 0x68c68d4ea787de 0x3aae0cd83709d53 0x161621f858507a1) (w 0x29c2756c39f19fd 0x4840374a71858a 0x486090899c80df 0x13d4344847d1361)))))) (q (q (q (q (q (w 0x240c6fe8e9c933b 0xc4017855a9207 0xb9c6af88071b46 0x36d4282859b0c92) (w 0xea418e832112ce 0x377c5bd853b084e 0x48c45980050ae2 0x2caa2adc8010432)) (q (w 0xc844b386f903fe 0x203c2ad87e30586 0x1c5a2adc0050246 0x181c04187730392) (w 0xb9c0fd8801100e 0xc846a985070b2e 0x1f8c5bd853b063a 0x202c2ad86151b7a))) (q (q (w 0x48c33a857118ea 0x1b0c64f883a8ab7 0x8be11782289167 0x22ca5fcc38b17f1) (w 0x28475648b39686 0x13d40c18e7f0be2 0x66c161822e8be3 0x13c45ed4e9d8106)) (q (w 0xec0654ead89be 0x357a757c39f0082 0x250c09382c30566 0x1b2758c8bf06de) (w 0x1c0c1d4819f08a6 0x3d437686ef0da2 0xe84553406d800a 0x9417b83cd02ba)))) (q (q (q (w 0x7e40368031005e 0xb8445f8943024a 0x139c3da80050cea 0x1e943dc84270f5e) (w 0x11d424d406d8ab6 0x1c445ee415d8a0a 0xb0c15986ed8e36 0xdc41ba834b06a2)) (q (w 0x1ee43d287b50ae2 0x156c3d5806d0ab6 0xf8e00283e280db 0x33f40d287511205) (w 0xf8c01782f70692 0xb8445f8127024a 0x1e94273867501de 0x1ebc03686c50ab6))) (q (q (w 0x174451b406d8ab6 0x215c22486250c46 0xbc17b46ef8e82 0x941f1470387c6) (w 0xe2c24d8aaf01aa 0x122424783a908e6 0x113c33784cb1a6a 0x37423a8c50101de)) (q (w 0x1d443d5485788ee 0x156c33a806d0f72 0x240e0d18d748ea3 0xbdc1a48cbd1131) (w 0x8c017848f0cb2 0x3bc1f184f511fe 0xb842808e9f10ae 0x1e9433a806d0ea2))))) (q (q (q (q (w 0x3541f1406d8ab6 0x22fc37c81270ceb 0x42403647518586 0x277c21c853e946f) (w 0x1041ce8adf1d4e 0x122423e848f0732 0xb0c16387868873 0x32e05780ca93bf)) (q (w 0x1af44a3867d1119 0x54c1208cf6911b 0x12441c381bf0352 0x233a5eec65d0ca6) (w 0x23c4674dd1812a 0x29ec23f8dd117ba 0x13141968a3700da 0x10b400d44c580da))) (q (q (w 0x39bc2624a378802 0xdd4291836e97bb 0x19643c482c708a6 0x43461b84391002) (w 0x6a4095812f0f52 0x13145ee880f09ce 0xbc75844c580da 0x494170891d05ee)) (q (w 0x15842464523917e 0x1ad468d86591caa 0x13d429183490d62 0x1b3c0fc81090342) (w 0x219c00285711286 0x23944b3880c97bb 0x2bc60938af09ba3 0x12326e8c2e11ba2)))) (q (q (q (w 0x1b742a54eb188fe 0xc744b381ff092a 0x37446958b5b168a 0xb844728c010396) (w 0x13145ee88048a97 0x3bc3ff44c580da 0x3ace1a4881e97bb 0xfbc1c383831051)) (q (w 0x119400d8015003e 0x139c2a38d070f0a 0x3ade0d48eb58d8a 0x20b275cc06d098a) (w 0x2fb4356885f0b8a 0x207c0778aa09d77 0x96c0554aa18ffe 0x207c68082fc84b7))) (q (q (w 0x10945b14d01839a 0x226413f8a8896c7 0x355c0478e55048e 0xb0437c4a898b3e) (w 0x5441f1808b0f26 0x2a243f6832d1ba2 0x60c70981630f02 0xd2c27a817f0b0e)) (q (w 0x218c09c80050692 0x259c03681090f9e 0x7e445f81270232 0x1c0c48e4a899286) (w 0x6845444dd185c2 0x22fc4b381271ba2 0x3062544c06d0272 0x3ae45444ebd8bc2))))))) (q (q (q (q (q (q (w 0x3adc0364a89898a 0x13162628a89100a 0x1964544c39f1051 0x16642a38c5b188e) (w 0x139c361810d029e 0x1994459865b1ce6 0x18c0a94c5b9686 0xeec0558a010116)) (q (w 0x1e046b98d7f19f6 0x1964020840b1132 0x32c44f3848f098e 0x42427a817f0306) (w 0x334a67dcb430692 0x33ec1b74ebf8652 0x219c75f87ed0586 0x131462d81a11686))) (q (q (w 0x1c140cf44c580da 0x365c3008c951d0e 0x141c00284b91992 0x3a1e37c83e28973) (w 0x346e08484f51a35 0x250c42b81ff1d0d 0xb0c5a380050a96 0x142b885228a97)) (q (w 0xb8419d86ec9d0f 0x15c468d89730516 0x21cc3ee8b45168e 0x146c36785011d0e) (w 0x3b062cd8e369a37 0x346e68d8e870fee 0x1222743c2e1124d 0x11f42434ec388fa)))) (q (q (q (w 0x30ca763c4df1d8b 0x1262619c5e10b2e 0x11444214ec98c8e 0x24b40c84ecb8f2e) (w 0x62e0598e830316 0x6463ce807f1095 0x1ab461b8b71090d 0x3a0e3298cb0925b)) (q (w 0xb8411a8a25124d 0x38461948e10944b 0x24b632786531259 0x2fb446e86891d49) (w 0x30a61938c2891bb 0x3aee55086591d75 0x1714246838b1035 0x1ac435a8ecd8cb2))) (q (q (w 0x1ffc0778ebb0692 0x386670c81b69d77 0x341c3c284651815 0x2fa2767c4e70a8e) (w 0x249c32c864918fa 0x3b460e684e71542 0xd245258ecd0d61 0x139c3ff80ef1da2)) (q (w 0x1234077822a8fff 0x371c21b863a8457 0x6cc75a4dc788be 0x355c00582689d9b) (w 0x178432b868b1bd6 0x23dc70c400b8b4a 0x26c20e9c2fd03a6 0x139c344847d0a1a))))) (q (q (q (q (w 0x3866388877491ef 0x2fac3308a93073d 0x139c464810f0646 0x139c61b8a889da3) (w 0x1234584817c9513 0x3b4e00588dc9613 0x262610083a71311 0x183c10883bb0b29)) (q (w 0x2e1432b8cca9dab 0x17845f68c1b11d6 0x19645444b858b46 0x306e32c88289513) (w 0x332e52586b116e2 0xcaa76bc30b022e 0x2faa76cc65b1d6e 0x2fe627388bd17f2))) (q (q (w 0x179c3158cd11815 0x292a315c78509ce 0x3b3c5fc862b02e6 0x24b433987ff0a92) (w 0x1ffc3f8462b89ce 0x3342315cb430c56 0x139c76b4bf988be 0x3b3e239889499a3)) (q (w 0x139c4178c471511 0x3b763278e729db7 0x3b7e27385a317da 0x32762738c9d14f5) (w 0x2a063448a811d8d 0x292c35885611835 0xfbc1c34c1b89ce 0x1ac460d8edc9dc3)))) (q (q (q (w 0x34e45684c1b89ce 0x34e616b824a95a3 0x249a76ec8f91009 0x36b2771c7f119fa) (w 0x3b9e3f48ee593ae 0x3ba64fd87ed0922 0x2d8a775c4c510c1 0x1afc49b841f0526)) (q (w 0x2d1c4a18b451146 0xb84774833b0a02 0x13d475d4ee98c2a 0x1fba75dcee90fda) (w 0xd4447a4ee993f6 0x1afc6e88d870c0e 0x396c42b8af11146 0x1b409c8b4505c2))) (q (q (w 0x1fbc2808ee910da 0x3aec42f886f1082 0x200275dc61505e6 0x73c6b14ee991f2) (w 0x1afc4a486410526 0x140435e88571146 0xab41ba4d638fc6 0x185447c8d629ddb)) (q (w 0x358e75d8ee9000a 0x1b5438b807b0391 0x361c14986070ee6 0x49c45186bf1292) (w 0x2d146918b7b10ae 0x3a8e0408ea28393 0x358e75d8d631db9 0x3aec6b188f9100d)))))) (q (q (q (q (q (w 0x3aee08a87a49ac7 0xa4c20f8c7f0765 0x251c18d89370aee 0x319409388a30d7e) (w 0x2d1440643b38a02 0xb8442b82f715e2 0x33bc5f6480d968e 0x9a263fcd6309ea)) (q (w 0x69c0688279059e 0x2043d78793016a 0xf3421f806b0106 0x3a9441f83a70792) (w 0x30cc430822b0716 0x31fc3f687cf05e6 0x2fb4344868b0cb2 0x13d463f8edd1ac6))) (q (q (w 0x9e427a88ea84f3 0x42424642799ac6 0x203447c880e98ff 0x140473486b0901b) (w 0x190c44a4d6389ea 0x23e403649ff93fe 0x2df65be86b09dbb 0x20325c6cb8d0f81)) (q (w 0x9e441887f70a02 0xa7c2c6480d8692 0x14044c289c69dd3 0x1fc24e3c80d0692) (w 0x140468d8eef93fe 0x1e8c47c87e30fd2 0x6540cd893b0cd6 0x203413c8349138e)))) (q (q (q (w 0x16c472b480d9ac6 0x19ac2b88a6b0b8a 0x20b432c8b4a938f 0x271c430482d9542) (w 0x2014416885f098a 0xb0c1a488f906ce 0x20343f6827910ce 0x29ac775482d89ea)) (q (w 0x1fb443382c30b8a 0x201413c880d05e6 0x203427a88f90d6a 0x243c3ac4279905a) (w 0x20362948d0d0eb3 0x1a446ac882d8a4e 0x12444eb87f30fca 0x6c23180d0938f))) (q (q (w 0x5943b080a10116 0x5fc4dd81830b0e 0x14c1f14aa18212 0xbdc49b80d503ae) (w 0x251c48b88a3111a 0xd2435383650fc6 0x240c05982cf1542 0x1efc0ca819d0f0e)) (q (w 0x146c13c89d709ea 0x271c08481390922 0x356440646a78fde 0x1f9468587f30336) (w 0x1e8c24889d70d22 0x9e433586cf0d4e 0x22c0a846a78a36 0x271e27a8b78901b))))) (q (q (q (q (w 0x231a5a5c0771389 0x45455d4b79875a 0x13d45874abb89ea 0x7245904d0d86ca) (w 0x2b542938525033a 0x185400286a70d22 0x155a590cab70393 0xff41fc8b4d969a)) (q (w 0xfdc1f98b4c9a37 0x2d1c5908d1b0a4a 0x11f40b28b089643 0xe8c0848d349613) (w 0x185429284cb0766 0x234c49b4b4d9642 0x2c845a684170836 0x2c862e1888291a7))) (q (q (w 0x9e433588d30d9d 0x722469c5010a36 0xb0454d41c9968e 0x72655b81c89537) (w 0xd945564b4d9cf6 0x2de2556c4f5022a 0x2ab403687b30c06 0x7245a681950336)) (q (w 0x206a0e4c8d30cd6 0x14943d283f707e6 0x6540cd8d1b155a 0x1a9c33581c91ab2) (w 0x19ac367850111a6 0x2b520e4c51b04f2 0x1a4441644b18962 0x724280882110de)))) (q (q (q (w 0x21bc25885248d4f 0x1d8a258c5011042 0x284045839f1d62 0x4245e188cb01a2) (w 0x12c240dc0b3059e 0x206c21f8d350746 0x6743ca88411aea 0x1f4c34886a7032a)) (q (w 0x72408484f50a02 0x1a9e2808e7a8963 0x1a9c28086910ab9 0x208425887b10336) (w 0xe7a258c1c910de 0x594246817d013a 0x206c231872d08fa 0x1ec43ca81091aea))) (q (q (w 0x1f4c0ca819b033a 0x12c41f88d5909ea 0x271a0e4c1c90a02 0x1b3a258c109035a) (w 0x146c13c866b0392 0x15bc2a685b08393 0xe2c2e281c50ada 0x20453386250452)) (q (w 0x11043ac455d858a 0x2d1c6ac80050d22 0xecc353c5290a4e 0x185436747598a02) (w 0x9e433587591037 0x36b43f847598a36 0xb3c55083651866 0x2cc0ca87e90392))))))))) (q (q (q (q (q (q (q (q (w 0x1efc27a81091206 0x1b3c3ac819d0f0e 0x208628d82790cd6 0xa423b80730da1) (w 0x35e43ab8499079e 0x20b656a84d50746 0x178444c83650659 0x126c08c81511cd2)) (q (w 0xf4403581091146 0x1a44292882d07f2 0x1d6400281950cd6 0x20b65a381c91042) (w 0x240c14586070d7d 0x71460c87d51d96 0xf145a28b650452 0x11045a385e1074e))) (q (q (w 0xf321e2c1090ef2 0x12341c588a91c1a 0xf1424c847308ee 0x111c39f87410212) (w 0x2084002882d0882 0x13d44878b470392 0x9e433586cf0766 0x19ac40d43c58a36)) (q (w 0xf161e2851b04f2 0x313444a8ed50f65 0x194c239865d08fa 0x240c2478489072e) (w 0x13d4297877f0f42 0x22343d2477993ce 0x1e0c3bc80ef022a 0x1eac0cd84f5033a)))) (q (q (q (w 0xf14367819b0bc2 0x72428d82790cd6 0x20020e4c5010eb2 0x34146ba43c59272) (w 0xa4c37647598212 0x37444a183510d7e 0x181a3bccb47168a 0x22546c382091c32)) (q (w 0x1afc45181270526 0x72410c8b7b1292 0x206e30a83b30c2a 0x69c68181091205) (w 0x11443ee879b012e 0x10fc40d81c91272 0x208629384cb0a52 0x1d663e487590f1d))) (q (q (w 0x72442484550342 0x132c294843f1036 0x208641084558a4e 0x16e41f2812f0505) (w 0x324215809d02de 0x340c05982cb13b6 0x1e6c04b89030be2 0x1f740ce84f50212)) (q (w 0x1de20b7c1950a36 0xa0e42b81c90432 0x340c3678e69105d 0x1f043c480971206) (w 0x2236191889c905b 0xe9c1d48283105a 0x4e428d866b1a6a 0x113c29284cb032a))))) (q (q (q (q (w 0x6740e4881b02de 0x1c0a0b7c1091042 0x2004170891d1d3e 0x1e3c2f8834906ca) (w 0x674084813910ae 0x5bc41081951036 0x215c6d6877882df 0x379a141c2e11d3e)) (q (w 0x38841418e371146 0x4e40e482190b4a 0x1b3c35a470382de 0x4e410c82829037) (w 0x13d444642838392 0x3b044fb4821901e 0x14942658d35111a 0xa0c0848821089e))) (q (q (w 0x72435381950e06 0x18541d9416f82de 0x82c37f428382de 0x2742dc83e5025e) (w 0x276c064842b0852 0x25c48180b30596 0x4243e487590f1e 0x65414184f5033a)) (q (w 0x5bc0e4851b08aa 0x85e092821682df 0xa0e2da85b70b65 0xf3c1e480290729) (w 0xf8c23b889a8767 0x5ba22ac3a707da 0xff456a416f8a02 0x3c437045b38c3e)))) (q (q (q (w 0x16cc29546a781e6 0x1b474b88f88b67 0x1afc24c85770f66 0x19ac28089491146) (w 0x37840b781c90a36 0x7261e2880e82df 0xf1601380290abd 0x2012381c06d0f65)) (q (w 0x1d6643087ed13f6 0x20244038d231001 0x1ffc3d848218fc6 0x3adc63a86c50f46) (w 0x5bc3ac88210fff 0x1fb46f7883e8eb3 0x377a410c16f10c2 0x1b1447c482d874e))) (q (q (w 0x1d663ac882110af 0x3a94232822b17b5 0xaac27c8dc70a86 0xdc40ca836f0d7a) (w 0x19f43628a4b0692 0x17845f486590d12 0x8ae410875909ce 0x8aa446c3a7133d)) (q (w 0x1d6441086c519be 0x1d6627c89fe8457 0x1fba44ac1ab0a85 0x21ca44dc7f715d6) (w 0x257444d489d9a46 0x7f244dc22b074e 0x2bac2bd88e116b6 0x17e43e585cb0b92)))))) (q (q (q (q (q (w 0x212442288410a92 0x7f6115889b0fd2 0x172e2fc8dbb1a61 0x197441447cb8fee) (w 0xf242e2838b0ace 0x4341bd489b92da 0x1f2e4ae87ca86f7 0x115c1bb80c10451)) (q (w 0x177c3a5827504e6 0x335c1fb825d0e3a 0x17e416188e114d6 0x1fa440a8849108a) (w 0x1a440fe85510f96 0x17c2060c22b02de 0x207c3f3834901de 0x7f643681cd12ea))) (q (q (w 0xe2c5f580ef1801 0x8a4040879703fa 0x21b416181cd0352 0x1aca0fec87d1086) (w 0x19841b7834915b6 0x43c4648beb0cb2 0xb0c27381fd1012 0x208406087f110fa)) (q (w 0x45413341fd8456 0x20c11481cd1012 0x19ac43681fd0f66 0x210c3f8887d0586) (w 0x7f611588210182 0x22fc29184970a95 0x99e084848884bb 0x2094421825d1135)))) (q (q (q (w 0x15bc01f81f084bb 0x3a942f584130146 0x1e5c289850d1726 0x97421f84530a7e) (w 0x19ac2d888090352 0x21f442181fd09ce 0x3043d9822b0fe2 0xa6416d403f9042)) (q (w 0x22c0d9846101a2 0x292454c87970162 0xe2c1ce8ce51d4a 0x23245f5865d08fa) (w 0x16c43d9803f021e 0x1f543f884e70cd6 0x2084060884310fa 0x202201fc1fd0456))) (q (q (w 0x8a40e28b6718ea 0xb0c01f81390106 0x3043f8887d1086 0x1ec201fc22b0cd6) (w 0x125432640a38212 0x15246998dad0d6e 0x3065678d3c8163 0x29d406083190161)) (q (w 0x217c0b7883f03fb 0x125c6a9422b82de 0xa66116883e84bb 0x17e4575825d1229) (w 0x3adc0fe884904bb 0x125c2bc41fd8456 0x1aec35f82db8c82 0x3adc43985f91aa6))))) (q (q (q (q (w 0x1eaa0fec22b03fa 0x1ec417088bf0162 0x2c442b87a48163 0x2c412e87b88163) (w 0x2c611581fd0f62 0x377a0fec26b14d5 0x2dfa115c1230b7e 0x8ac058425d80f2)) (q (w 0xc6663b88308163 0x38f42738ed31c01 0x84c05544138c2a 0xf2405c8deb087e) (w 0xe3c6b986570f02 0x2264709818307e2 0x1b7427a85b9133a 0xd4466481a11aaa))) (q (q (w 0x259c6478d690692 0xb845e3810907da 0x1f3c43185510432 0x13e42f085a5074e) (w 0x219a109c16f1b5a 0x20fc10984578b96 0x2c401f816f0f5e 0x1b142094213800a)) (q (w 0xf241c786dc8827 0x376421f8cc91aaa 0x36b427c84950a7e 0xb845e388bf074e) (w 0x152e1a8896707da 0xb6e45682db1229 0x152c42485b18bf2 0x259c0d48c8f1ad2)))) (q (q (q (w 0x86445f82e107da 0x104c2a884e7000a 0x152e01f80b10426 0x1ee42fc82db117d) (w 0xfc10984130a96 0x115c41f42138162 0x84c3d788051c42 0xb6e0b7803f0162)) (q (w 0x257a22bc32319c5 0x172c40786fb0646 0x23222a5c0c10232 0x200447381e708ae) (w 0x104c27382130a96 0x84e01f80b105b6 0x84c3d585cb0f71 0x2c401f82db0826))) (q (q (w 0x84e1718d688163 0xaf41a88dbf14d5 0xacc5ef8dca85b7 0x8ac058424f849e) (w 0x5bc75b88608163 0x5e2115c0b10f66 0x22fc1a880510972 0xfc10c85231286)) (q (w 0x21f40b78879104a 0x5e6058886d0456 0x82c1a48d130495 0xe641ef8311011e) (w 0x164c5f58e150cc2 0x43c46483231da2 0x8ac2d581791012 0x139c3ea803f0cd6))))))) (q (q (q (q (q (q (w 0x2c40b788610f66 0x93a0bcc0b11086 0x1de437685050c02 0x144092834b06a2) (w 0x109c4a188bf0a46 0x21e441282190d22 0x2184209887d0aa2 0xfc0bc884302de)) (q (w 0x1984511422b8162 0x20240f388c90646 0xfc3d981790456 0x5bc058886109ce) (w 0x2c2a115cc7502f3 0x93e0d289c70cb2 0x139c42b8365022a 0x2c4430822b1012))) (q (q (w 0x39c418a42e382de 0x79c0918365022a 0x5e4171822b1012 0x163201fc0b1007e) (w 0xdf2058c58b077e 0xfa0bcc66b0662 0x3432115c16f098a 0xb8e115810f0342)) (q (w 0x68c0e28a9b0f25 0x1ebc0368aad16ce 0xfc33587ed05c6 0x36f436742e382de) (w 0xdf447c83230f5e 0x5bc01f866b0456 0x19ac75c42e385c6 0xefe171803f02de)))) (q (q (q (w 0x115e3598ab10629 0xefa25cc1950a7d 0x1aca291c2e310ae 0x2b4222bc4570812) (w 0x271a2a5c26504c2 0x139c12745bf8cb2 0x148c1df82e306ca 0xc52127c3bf022a)) (q (w 0xefe35982e38aca 0x39542c382110f01 0x22640d08a4f03de 0x165c2f08ce50ad2) (w 0xfc12787cf0a9a 0x19ac367816f06ca 0x5e427a82790456 0x9e611581150456))) (q (q (w 0x55c484808f0f01 0x14ec3d745238646 0x166c745822b0a46 0xfc127816f04f2) (w 0xe0c76a895a82df 0x1efc49d87dc84f3 0x38041df834904f2 0x11fc23e839d1d4a)) (q (w 0x2fac32986590cc2 0x139c2a6810f1192 0x8ac01f824f02f2 0x7bc6e7417982de) (w 0x3a941078e6684f3 0x194c23f847d070e 0x3a2c2a68a7b17d6 0xc8c0878ce70b36))))) (q (q (q (q (w 0x22ac14e82468a47 0x36006826914aa 0xe0a14ec365077d 0x195417682eb001a) (w 0x124474a829c801b 0x3164006816f09ce 0x3a2c6f5822b03ce 0x93c2a681790b36)) (q (w 0x361158115007e 0x166c006853b0f41 0x5bc0bc822b0a46 0x21fa006c03f049e) (w 0xfe43a87f91a46 0x20244028ce10fc5 0x5e6741867282df 0x3401fc03f1095))) (q (q (w 0x348c670885e8457 0x1fa45128800849f 0x8aa14ec8431082 0x27fc3fb417982f2) (w 0x12443f687f113ae 0x30f44d9885e8457 0x39721dfc20119c2 0x49448e822900f6)) (q (w 0x22fc3a882c3024e 0x21e4436887d039a 0x20121dfc005077e 0x8ac1df880919c2) (w 0x1fa44fd8800877f 0x1b041df85239086 0x4e40068179007e 0x2184691885e807f)))) (q (q (q (w 0x1fb477287f082f3 0x1a8c58343bf8922 0xb847718d7b0cb2 0x172c734823c8b97) (w 0x5e4127886d0a02 0x16b4360816f077e 0xa720b7c03f0b5e 0x1b040b7883f19de)) (q (w 0xfe01f85af0b5a 0x1e9440089890fc5 0x14044ff416f9012 0x8f64c4883e82f3) (w 0x1fc43d189d7131d 0x31d43d9424f8922 0x1eba127c24f19c2 0x93c43087ed1312))) (q (q (w 0xfc0b7803f0a46 0xb2436d8722807f 0x1b040bc87b882df 0x8b4447424f8f76) (w 0x1b0c1dfc875053b 0x172e49686728a47 0xefa2efc7ff007d 0x148c27385cb001a)) (q (w 0xfc00685df0b5a 0x39cc31585ac877f 0x21b4291c6c3125a 0x139c00683bf10fe) (w 0x148c42043bf807e 0x139c00683bf1096 0x3b642d643bf807e 0x2044361892d1ce6)))))) (q (q (q (q (q (w 0x3401f84e7077e 0x1fe21dfc8f9007f 0xefc360886919c2 0x1b3c1df4523801a) (w 0x1aa424445df8a46 0xc9c1b4865311b6 0x93c3d745f1821e 0x177c11585f11312)) (q (w 0x341df85230b5a 0x37843d9422b807e 0xefc36085ad0be2 0x34115887f10c2) (w 0x37843d5422b807e 0xefc36085ad0be2 0x34115884b107e 0xa7443f403f807e))) (q (q (w 0x1b0c362884b10ea 0xfe006803f077e 0x5842468b0502f9 0x244045883708fe) (w 0x69c27a810902a2 0x1e7419688bf0232 0xfc179806d129e 0x8ae280800d1096)) (q (w 0x68c127c94f0f39 0x13d408a8365161e 0x2044280800d1096 0x8ae00688690456) (w 0xfa14ec03f1686 0x42441943bf9dba 0x148e14e83bf877e 0x2b622efc10902b5)))) (q (q (q (w 0x32243308a571922 0x288a315c10f062e 0x23242478661180e 0x43c31583630d52) (w 0x199433c84c506c7 0x18ae1158523007e 0xb8449381a119f5 0xfc3158327100a)) (q (w 0x18ae11587ed10be 0x22c40ca8abb0f25 0x1fb404181231862 0x20fc315806d0f5e) (w 0x115a315c29d007e 0x2b4c24786590cc2 0x115e27a811506ca 0x1b2351c9d71271))) (q (q (w 0x56a354c03f08ae 0x254c0aa46b78342 0x113c2808c690232 0x305c2fb8cd68ddb) (w 0x11cc22786ed0ce2 0x3acc25846ed8cba 0x21cc407894f0f36 0x32c432c84570dda)) (q (w 0x42427a848f0716 0xd8c2f844b18a02 0x30245fb4363864e 0x4644f845f182b6) (w 0xaa430788bf0a32 0x25cc3388c17054e 0x11f40d089c70be2 0x279c24786590cba))))) (q (q (q (q (w 0x1f8c27a81091962 0xfc24884b10f7e 0xa7431586a906c6 0x305a154c22b0a46) (w 0x197428086711732 0xec3c643639962 0xd8c0d0815b1812 0x13d408489e7091e)) (q (w 0x148c31586a90552 0x8ae115803f053a 0x22cc6688c5b00d9 0x8ac01f86c30cb6) (w 0xaa6668883a853b 0xfc76e800d1451 0xd8e1df822b053a 0x20c1b98b0d1cb1))) (q (q (w 0x1fe4161884b0f76 0x1b14447806d001a 0x8ac14e8363001a 0x6545564373807e) (w 0xa7401f806d06e6 0x43c0ca890a86e7 0xec52a8a98877f 0x12c6464865d0ca6)) (q (w 0x223c16183bf06e9 0xa743fc83630d8a 0x13141158373001a 0xfe01f822b0a36) (w 0x75c38b834b05ed 0xcec1048d5f0e1e 0x250c4b3831d024e 0x14046d6422b85c2)))) (q (q (q (w 0x21bc0e68b2286c7 0xa0c227884486e7 0x16ec4b242839106 0x13e435f43bf8b6a) (w 0x17c63048a7e8a47 0x18ae07784f51651 0x282a354c0270445 0x1b1c44846ed83f6)) (q (w 0x136429f46fb90d6 0xdec243474b8a1a 0x1064764437b891e 0xb541344751979a) (w 0x1bb4559831e8ef3 0x1f2e17080f101e6 0x162a3f3c2051419 0x11c23ffc58d1396))) (q (q (w 0x14f41f083e70f0a 0x207e26d85410356 0x20860a38b91079d 0x198a153c2a706d5) (w 0x1f32412c1c10386 0xa341144833801a 0xa860e680830542 0x128433185811765)) (q (w 0x5fc01e80aa8b03 0x25543f4403d8302 0x19742ca4181937a 0x21be1c187c290af) (w 0x2b7c00d801f07de 0x143c0b8489b88ce 0x228e285881e82e3 0x22a628185ff0d7d)))))))) (q (q (q (q (q (q (q (w 0x22ce0a380250285 0x2eaa0eac1d50ab1 0xd346aa4559856e 0x8541ed48d386aa) (w 0xac42128c4f09fe 0xdc41ba8355069a 0x1e455742b1985a 0x352c2e883fb1796)) (q (w 0xfee27e844f0c3e 0x19942a685990b15 0x3a9427284868ba3 0x239e1ab8e6491c3) (w 0xf6a484c6611921 0x13c2be490b899a 0x243e4ee8147009a 0xdd24a9c11511a9))) (q (q (w 0x1346844955964e 0xc84459814705ce 0x257e5668955063a 0x25d632a86610941) (w 0x263e1c283870941 0x267628285071b05 0x2cc24d9c89f15d2 0x1b2c31f49cb8996)) (q (w 0xd9463d876893b7 0x27763bb80090692 0x15aa4f8c4530ab9 0x2cdc4764a0b8b32) (w 0x28a60cb89f2944b 0x1642527c1b50fd5 0x200a533c1bf0386 0x16641cf4a6b801a)))) (q (q (q (w 0x60c3d4840b14aa 0x42401a848f02a6 0x1974329834909d2 0x1b1c64d4a7f88fe) (w 0xec439b871a9533 0x2a862fc877c9537 0x297e0e181bf14bd 0x2a8c3e985991c11)) (q (w 0x70c0de82590d22 0x11ec41242598fba 0x2a9633f8aa4904b 0x70c0df87d50b1a) (w 0x32ac3df4aad8cce 0x1ea455689430402 0x64009801d06d2 0x27ec3b04aad8cce))) (q (q (w 0x33043b685a91563 0x2aee00c8013003a 0x16742d082590ec1 0x4c00e8abb0faa) (w 0xc9c53c4abb8032 0x2ab455d87c114f3 0x2aee66387e0955b 0xd8c3e74aad955a)) (q (w 0x1f244fd87bf1c62 0x29e43d48aad0f9a 0x2b3e00e80130032 0x16442c686091385) (w 0x2b3c3ea86650b3a 0x1f7c55681c3037e 0xd8c3c64acf8032 0x1f34194865b0f9e))))) (q (q (q (q (w 0x1f7c66087e1155a 0x1f7400e80130032 0x29e43d48ab1159e 0x1f7c00e80130032) (w 0x2b6626786969563 0x1e8256dc2c30ec1 0x646ee4ab19562 0x280256fc1c3037e)) (q (w 0xa74582c5991bc6 0x2b7c3b082590fc2 0x2b3c55887d50cca 0x2ab43e68a790f52) (w 0x97c0e181bf0fbe 0x64009801d0f42 0x6fc00c8cf684b3 0x13a42434a798386))) (q (q (w 0x1f040848314955b 0x6f40e0834906a6 0x11d425684989563 0x2b3e1fc8dd488eb) (w 0x248c34c83fd1365 0x343f08ab10cfe 0x26ce3eb87c50f9a 0x129256fc3fd1b05)) (q (w 0x124444f84f91182 0x2c3655d801308f6 0x2c323aec75d0a11 0x26ce3ea89b30cd2) (w 0x2c363b082c317c9 0x2c3e0e181bd0ad1 0x180c5bb85011b05 0x1d8c69985d50c0a)))) (q (q (q (w 0x11d41fe85c5161e 0x1f1433f89230d32 0x1f8455883a70fae 0x4c00e8019001a) (w 0x3411b87e09647 0x16941008760964f 0xf2459186170eda 0x2c9c2e2856d0716)) (q (w 0x1f4c0e181bd1562 0x343f089b3074e 0x4c3d082590f1a 0x14fa5a3c01d0032) (w 0x147427c87cf0352 0x191c34d84990996 0xf2421f85790c82 0x2c9c2e2856d0716))) (q (q (w 0x1f4c0e181bd1562 0x2d361d3800d0fc2 0x20423a851d12ad 0x191c3b0869b0932) (w 0x1db42be85a50c82 0x1d445a68617168e 0xe2c1e483cd07ee 0x1f4c59385c50ada)) (q (w 0x1f5c3e281c3037a 0x343f08ab1074e 0x9644d9878d1646 0x1e8400c8013003a) (w 0x285425c8b1e8933 0x11d428e85d50f9e 0x1f1434d86990996 0x152459b8d331562)))))) (q (q (q (q (q (w 0xe9c00687e1087e 0x17545bb44b989f2 0x1a6c34c84b908ea 0x1f5c3e287510cfe) (w 0x152459b8ab1074e 0x1f846998a750526 0xc8c5114475801a 0x115225cc1bd0382)) (q (w 0x1ea417d83c90052 0xf3c02685af0972 0x15c4335855108ea 0x2ac43eb83a71646) (w 0x34cc53a82930f8a 0x1e844d9878d0932 0x4c00e800d0fc2 0x2e72026c2590032))) (q (q (w 0x3bc4e64259979a 0x2aec23d8ab1123a 0x64009801d0eee 0x43c4ee831485f7) (w 0x6f40e082fb0f82 0xbee00c8013003a 0x15b222ac48107dd 0x11d60e181bd0bc2)) (q (w 0x1363d0804d05f5 0xbee10383ab0afd 0x128c5f084350319 0xe2c453878c8933) (w 0x15f621483c08973 0x15fe1a483531719 0x14aa2d7cba70f81 0x24545ad8425179e)))) (q (q (q (w 0x1340cd87d70f8a 0x35bc30f82bd0bf2 0x17ea2eac44f0bf2 0xacc2ea85031c92) (w 0x23b22eac5f91ade 0x2c7c267869515f2 0x66c1b887d70f8a 0x37a415982bd095a)) (q (w 0xb740a44617809a 0x1f0418a80ef0286 0x70439f87411992 0x1343eb87c5037a) (w 0x297c55042dd8692 0x2b3c2d983a10bee 0x343bb850305ba 0x37a415986170fc2))) (q (q (w 0xdc449c8aa9095a 0x1f1400c8013003a 0x1340cd844f0fae 0xedc22a897685bb) (w 0x64009801d0b2a 0x35ba22ac1c3037e 0x17543be45b395b6 0x175600c801d0026)) (q (w 0x16841d0898b0ec1 0x4c00e858d0b2a 0x1340e181bf0032 0x742d085b28c2f) (w 0x299a2d9c0190026 0x185c2fb85b31422 0x14043bb86670baa 0x64009801d0c2a))))) (q (q (q (q (w 0x14a416e87df04be 0xb76026819b089e 0x16ce0de81c11881 0x15e22eac4cb04cd) (w 0x16ba2bdc57b1772 0x1f222d7c34906a6 0x199458242dd85ba 0x6fc30a8e468c2f)) (q (w 0x191e332825f0386 0x28d234ac4030a81 0x2a8c3e0867f1752 0x34840b985468ea3) (w 0x13ac64587c31db6 0x1d443f086c308aa 0x16843b086650b06 0x1f3c30b87630c8e))) (q (q (w 0x6fc0e1825f05ba 0x64009801d0c2a 0x18442878ca288ab 0x70c332859504be) (w 0x1f3c30a8455037e 0x15fc51a445585ba 0x1f8433f8a670ce2 0x97c30a86c31422)) (q (w 0x15fe33282dd0f9e 0x185c3b185f71619 0x18540df81c304be 0x160e00c8013003a) (w 0x19942c185a10ce5 0x97c30b87630afe 0x7430a81bf0386 0xa722bfc0190026)))) (q (q (q (w 0x185c2bf87e11bba 0x70c0df80190c2a 0x15fe22a87cd04be 0x15122c1c5b30f81) (w 0x2a8c2c18671034a 0xa743b084310fc2 0x16844e184290ec6 0x15fc2c685950b32)) (q (w 0x6fc33284550f9a 0x7416e87cf0386 0x16ba0e1c0190026 0x1f8222ac1bd0382) (w 0x740e1877d1982 0x306a2bfc0190026 0x1b0c1548c9d0616 0x1f343ac85408553))) (q (q (w 0x306c2d38a8b02e6 0x740e1877d193a 0x139c36180190026 0x70e16e87cf0afe) (w 0x3b6c2a381731995 0xcaa2d7c4e71076 0x185415485af0386 0x196c02681390026)) (q (w 0xb743e7857f0d86 0x1d9428441c38f92 0x15fe27489528553 0x37022d9c2dd0f9e) (w 0xc541a486478cfe 0x1f3400687e1022a 0x20dc0de81c10b66 0x6400e80130386))))))) (w 0x387 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(4,120960708944025),(5,633901773933556344464017268898),(6,16979533911),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(26,8117414157133347471493),(30,66498447197157976790220944),(31,139103523110999),(34,887310291930628229),(36,7231862348606625349765),(38,1335320),(43,508960090515800137),(44,122060220211335),(48,126457663250575),(52,7305658333200229924999),(54,1139537711398584407),(55,391835709717291015),(62,22541666271249),(67,653661659850286218500846436356),(81,125354325606424),(88,74357719601440902302318798),(94,6509895697),(96,56630687899670),(101,7674566190327542120583),(131,62128782958640),(142,15089828501747556081668),(144,391853301903335431),(160,7583506449),(171,1031423831812808851),(174,6107619350),(175,216060074876946),(179,9224371956933029675195),(181,262474118076930293647676858374),(183,277330607474187983474303238160),(184,9445746393866841620625),(186,1121523314164293729),(188,508963389251969097),(192,756688309945835529),(197,4543789646985258791548578461524104),(200,1116971880478351369),(218,8412530502476195242009),(219,2150098844208105591415719610859524),(220,122603734704231),(221,1108007568822427798),(225,12148039793),(228,8855247856646134071328),(231,454917443333464069),(232,1012666085185398941849200246788),(233,17614319682943736301792859883428847636),(234,486444291670253573),(236,10773132750418941878276),(237,10773348923201055662084),(238,88255274414892394825711620),(245,101167217877125),(248,810742502202318980),(249,1026915284316102788),(250,1026919682362613892),(251,1026919682631049348),(254,508966138433347621),(257,463893304023654407),(260,10847144907794660253702),(265,30225580726324976785965062),(266,563003284902903825),(267,1787976885251268612),(269,4026966057),(271,14094467225),(272,328785314934104086),(277,262474119663534943666920865832),(278,508963389520404553),(279,1955571067137462280200),(280,7584145478),(282,486445391383273513),(283,8389492796),(286,8264605268565895225369),(287,1108003719927357575),(289,7268845915344198598789),(295,9150233644883486949449),(298,1806001728584532012),(300,463924642991120452),(301,918837137985609860),(302,454903699236659205),(305,68725785616455),(307,14765670553),(308,102266259734690),(316,1062975421308903557),(321,16107004001),(328,3355828239),(332,8264650308411399602263),(334,1139547610224590935),(336,3726571094802340061209),(338,1252047978764632082),(339,16040583354),(340,15052975561944064507982),(344,309517049934625056151176421393),(349,67627347927078),(364,328789163828871193),(365,508963386298875949),(366,10939670625),(369,71637304308265030409142420),(370,29139474219027),(376,102266662445202),(381,60480052338695),(383,328789163828887577),(387,8389042224),(396,16106971203),(413,55528894382125),(414,1135011022027194523),(415,76171587928187214358814888),(416,999894785526513806),(418,1108009767241474203),(419,968361891083747464),(428,37480611392548597437677612),(432,103915996954786),(433,56631359103049),(436,1121531562716209305),(441,125351506649129),(444,80273342496835),(445,70126147137333933349601433),(446,16980050101),(448,30226798351064124178899015),(449,887298196832829572),(450,896305396087570564),(451,950348591616016516),(452,124804368744580),(457,436889300592959505),(458,1459221259950268420),(463,125358017388676),(471,68727664844845),(472,12027664488512367419398),(473,11953940563712092479558),(474,12027736550504854511622),(479,8389484597),(480,126457663250566),(481,436891499951816712),(482,59380405968901),(489,101165808427158),(491,277331515939669825596911108140),(492,3726683708984293662752),(493,15053020595190753755202),(495,923326993851793540),(497,108097937136992260),(498,932334193106534532),(500,8389492795),(501,986377388634980484),(502,6912925703),(503,119860593524899),(509,6227577691809514510937357455654844334760505805061675840380946),(521,1139543212245655721),(528,4058707082415199346758),(530,1842030525603495980),(531,62128246087753),(540,68010194641375386232037509),(546,981902380337037398),(549,68726054076475),(554,10939768893),(555,139104328908981),(556,68725651120160),(570,1139543212245418147),(572,1751949738842415122),(588,67103315809224227145515142),(593,122060220711062),(596,76471790025011701868167220),(599,56630956449865),(600,574474001811953893463502823561),(604,59544983668844934791356424),(610,1139537711398125655),(611,14698111124),(657,1826926),(663,15369732229),(669,127558851682329),(677,9445872508950931792053),(679,1826938),(681,436892599463755784),(684,68722496970784),(685,9335092931777203462169),(686,5030631862141673035567899817091089),(701,98531513046213137300832328),(702,126457864577158),(703,15101255861),(704,619044377177806118267718877362),(705,12349366324),(706,990906826919321608),(707,120958896832659),(708,9150233644884560412697),(711,1071984270166769830),(713,15302303891),(727,9445872508401713160324),(728,62129319895063),(732,999920074293977235),(734,61029808136214),(735,76473413554717402019922068),(736,55528894341140),(737,7584178217),(741,9445872513349783945436),(744,1121527164602982598),(746,14094114909),(748,13429788193594314358828),(749,13429734148748914294828),(750,13429788193594314162220),(751,101165808427144),(759,71637304344289428509073540),(760,74357830281905344760897734),(761,1135039063399170220),(762,1135037413527748780),(765,508963389319012425),(771,13503521126143398363182),(776,131957436039342),(777,131407076245678),(779,75264487748623469882228902),(781,4169464113549619372064),(782,37480722203630075017445425),(784,508967235126427693),(789,139102650925077),(791,68726725271643),(792,8523409190179820552345),(793,4990042279903893563844248003068052),(803,8389533756),(813,139104932864184),(822,1013430876867526816),(823,508960090381541449),(826,108099036849946628),(839,138555311210682),(841,2435204417556077133828),(842,9445746397715266904224),(846,563000534513369133),(848,563000534983155732),(849,64683729964351516362211360),(851,15089733919008555704326),(852,216195324652363781),(855,22542538678277),(859,101165338624136),(872,1751936540138848260),(873,47834259308569),(874,1769950938648330244),(875,1787965337157812228),(876,62128916865049),(877,1751958533056086060),(878,1823994134176776196),(879,3318039),(880,1842008532686258180),(881,7748447747163028619411),(882,3252489),(883,3318025),(884,3350793),(885,3350799),(886,262463237744544753136515039236),(887,8032114009534794968867087099314217),(889,3318037),(891,3252503),(892,26391030702085),(893,9482761497890326970464),(894,56627600588808),(895,7305671852795540676743),(897,9334863232799689334808),(898,3350817),(900,3252517),(902,1121522765952377038),(904,3252519),(906,3350823),(907,1769972931565568044),(908,14352044320389790793794),(909,1783483730447679532),(910,14499618272979467206722),(911,1819512527466643500),(912,87971199107208),(915,1117014218254172280),(916,7181320242),(917,118211393142934),(918,1026940575633997924),(919,3252549),(920,3318085),(923,3252551),(924,3318087),(925,34156249905595844747378692),(926,14794766178158820032578),(927,14942340130748496445506),(928,14610298737421724516418),(929,1787978535861379090),(930,1801492083522560018),(931,1837518131762454546),(932,152458630924802334858062705820768063848457),(933,123709756670112),(934,3318097),(935,224307217989731),(937,3318109),(938,3318111),(941,80273342496875),(942,262472306053458114634320543810),(944,756685010740740136),(945,1026900988382969956),(947,729663412976517192),(948,1134987379439861884),(950,1080944183911415920),(951,47830433603591),(955,963850593599782998),(956,8892168410377152118929),(958,1035908187637710950),(959,684627416702812184),(960,1008886589873487968),(962,140754468872411),(965,136905372786872),(966,80273342496840),(972,29140078370836),(979,563005483322351657),(980,810728206269186100),(987,1013411081496985736),(993,139103322169540),(995,636377351706831180215142916232),(997,8052379075887457743594241323638805),(1000,454889953395154949),(1004,7584145467),(1005,8412706192895818137760),(1011,60480052568111),(1018,7584071727),(1023,74357719601440902301991080),(1030,55616491349509745386070151),(1035,8449491560009442959410),(1037,76473708756679523212951740),(1039,1153060607929073883),(1040,4990022472863264430258459691393032),(1041,17614238560735380151456110419145769004),(1042,137455464013987),(1043,1117012568181407864),(1044,139103322128580),(1045,262474119626695511910847709250),(1046,56630687899673),(1047,77380587633869427754893521),(1049,139102583545977),(1051,1116972980930379896),(1053,9445872508401713160340),(1059,309519165997544756919495245870),(1067,9076870067984168173734),(1074,15101100180),(1079,76472860093821454723891332),(1080,1010196855158174857030877593632),(1085,68723436593188),(1090,98967322140813),(1092,508963388580765721),(1094,3800421132488487018521),(1098,9445746397716005126289),(1099,463924093772251215),(1100,139105000063164),(1101,76472860107361394892587153),(1102,72543961396635150991302697),(1103,1024094),(1104,779213455983067284),(1105,1153060607929049303),(1106,108313439240333),(1107,463918595274473480),(1108,7584096335),(1109,1071984270166614182),(1110,8188207207),(1111,828761848245551251),(1112,40133852315665),(1113,17593863946245),(1114,1013432525396541492),(1115,1044962113653235737),(1116,10133848102),(1117,16846127252),(1118,1153060608667254932),(1119,434198),(1120,84122774044758),(1121,1153060609405583580),(1122,1013411081497002120),(1123,60480052568134),(1124,120960373399705),(1125,936832844864536709),(1126,833250051756556328),(1127,1013394038865428616),(1128,1121520016703504534),(1129,309517049860838085356178350126),(1130,14765711508),(1131,262474117818675876615743135750),(1132,855768601864618126),(1133,1112492474403037332),(1134,77380587593330983257620649),(1135,828746454143238280),(1136,8449622215535994978509),(1137,6641507992001781465140),(1138,3557064724),(1139,562979093835259945),(1140,1116976830227611700),(1141,9445872508951536042172),(1142,262470492037476332793191841836),(1143,140754200223928),(1144,103366442524819),(1145,53332488675408),(1146,1652879341253935148),(1147,16980386011),(1148,17181941941),(1149,7896039713597162946600),(1150,84122707067016),(1151,16980263060),(1152,53332488675360),(1153,9335043388883439091857),(1154,68727060930641),(1155,9445854497302006636713),(1156,13758783636),(1157,1010196854899879905402200621122),(1158,123709488152726),(1159,3800484196624749502471),(1160,1139534415481462938),(1161,9445872500154973159629),(1162,7584145502),(1163,6308945942),(1164,1040445326731427912),(1165,594278926303732231058777817224),(1166,4026966036),(1167,7583637536),(1168,135254830145686),(1169,8389361724),(1170,8302025743298712887456),(1171,454896551270432809),(1172,828755250907390085),(1173,756688860038086696),(1174,1153060609405518044),(1175,7895715417587332726809),(1176,62128917020689),(1177,9076816018191838306482),(1178,68725651243059),(1179,53332153090118),(1180,508960090515644448),(1181,7583793193),(1182,68727664771125),(1183,13540387581146570522690),(1184,2271904730338006202848682145497134),(1185,434214),(1186,436900845800652817),(1187,770099),(1188,770086),(1189,1318960),(1190,309517049897745085402662322236),(1191,53332622778385),(1192,1085497268072390852),(1194,3154378774),(1196,76171182117838041390874820),(1197,1139514621721690274),(1198,6912925737),(1199,3911007005393234894870),(1200,1117010915222388856),(1201,109406776270916),(1202,68727664902197),(1203,712723),(1204,4026966052),(1205,436892599463739424),(1206,62129655382057),(1207,16980336855),(1208,9335097462319832735908),(1209,139100905914530),(1210,122060220711091),(1211,5132058759699407531524040141357188),(1212,995357646566006816),(1213,5838782489),(1214,8389042208),(1215,68725986730009),(1216,101716705206406),(1217,15101255888),(1218,62126433837088),(1219,436899746289025041),(1220,463918595274252313),(1222,32040076422542922690969666),(1223,74357129229031411410845828),(1224,3557081110),(1225,53332152991769),(1226,68727664943149),(1227,140754200363239),(1228,328785314934104084),(1229,83015275585544),(1230,32040076422542923093606466),(1231,328801260268757017),(1232,83015275585556),(1233,563017029805252677),(1234,98530332314965985013850118),(1235,1134991228871409788),(1236,508960089106333764),(1237,7382818854),(1238,68726255394893),(1239,74357498236005667501695111),(1240,1126021967399051474),(1242,3726571094801937383449),(1243,828761849185280148),(1244,508960090045882393),(1245,8117414157133347430533),(1246,756683907134595081),(1247,77380587552798587014054061),(1248,17593863831559),(1249,117661570228358),(1250,238708374114467845),(1251,76473782543651417588236436),(1252,67077122302031),(1253,118210654806109),(1255,14093623317),(1256,508960090515644441),(1257,47833453846550),(1258,1044961022799282309),(1259,963862685744357416),(1260,123708951290016),(1261,623996742093041386156436619440),(1263,92368641335345),(1264,14430011540),(1265,1121531562716111001),(1266,7674638252319962153096),(1267,2072723),(1268,990912327162527892),(1269,1153058409375146137),(1270,101165338640532),(1271,563017031214735452),(1272,614090803484090946724127121425),(1273,32988100558865),(1274,563012082606874641),(1275,1035926876180766772),(1276,495452589698654230),(1277,6912647209),(1278,8892267488468502978696),(1279,508963389050642505),(1280,1121523316177813670),(1281,9076811512392852299974),(1282,1108009218089869510),(1283,135254360244374),(1284,79167588868105),(1285,9187519006130528878756),(1286,60480052568102),(1287,125358419640452),(1289,8117414164280978440340),(1290,33551491928950896100589612),(1291,14765555893),(1292,62129319755817),(1293,68726724976693),(1294,14765555865),(1295,6789217068524942598277),(1296,1026940575902449812),(1297,828761849185206425),(1298,170158797780179415287230888715701123924012),(1299,8389509214),(1300,32988100501521),(1301,1153045214095081632),(1302,9445818456958974943392),(1303,1153045213625295008),(1304,1153045214564933792),(1305,1153045214363574432),(1306,563017031214735420),(1307,1076480171736342663),(1308,828750302635278469),(1309,115458654150789),(1310,1112490273768939653),(1311,120956212289669),(1312,136904701681848),(1313,846777897163571353),(1314,828761849185116221),(1315,508946894630821896),(1316,508946894631018513),(1317,1153060608667295932),(1318,1842030525804879918),(1319,68916667739741308687400985),(1320,5192923331761462132468469508546741),(1321,1026940575633998021),(1322,9076843046387410083975),(1323,115461875736729),(1324,68727060881502),(1325,67077793480751),(1326,1022418282630906004),(1328,118210654806169),(1329,8389492828),(1330,8892371100950437871782),(1332,508963387641036817),(1333,1139528365549494324),(1334,131951059410985),(1335,77681785940469776760602760),(1336,508966136420048913),(1337,8117414159882596286597),(1339,135255031472278),(1340,1108013067185864867),(1341,139103322128532),(1342,1153045214429700129),(1343,41376907162560745236953248558368661556),(1344,9445872504553489531099),(1345,828761849185288354),(1346,1024110),(1347,68009825913684786888851607),(1348,1139548709736685772),(1349,140754200363223),(1350,136904768676024),(1351,1080990366486618164),(1352,7584096273),(1353,828761849185247365),(1354,9445818456959444811983),(1355,950367834143244420),(1356,136905372786913),(1357,2150148367250544283765036835766278),(1358,140754468831420),(1359,140754468438139),(1361,563012082606710825),(1362,1958013),(1363,138004213055654),(1364,508960090381426713),(1365,1080987069898653895),(1366,15101214916),(1367,508960089106317320),(1369,1787965337627713540),(1370,62129320009769),(1371,794715),(1372,123314603042287727034376258),(1374,60480052568105),(1375,9335115471767049961634),(1376,1826941),(1377,141303889002621),(1378,968371786755506323),(1379,14429888659),(1380,14765670581),(1381,180243),(1382,204819),(1383,51132458672198),(1384,77380587593326032837787810),(1385,16980263093),(1386,37480611536681379444654146),(1387,37480611545690227966836802),(1388,563017030879158349),(1390,120960373399685),(1391,32947139726638968994381890),(1392,1548336),(1393,8523395679379461947524),(1394,1117015317564457080),(1395,74962477582580656228188280),(1396,8389402711),(1397,62129320009798),(1398,68725651243067),(1399,1007654),(1400,47832111587335),(1401,130299712094288),(1402,7584178256),(1403,108312969494662),(1405,563012082741321808),(1406,563012082607079492),(1407,138003609215111),(1408,16912310332),(1409,68727060865084),(1411,14765670421),(1412,8412706209939791806612),(1413,8412706204990915911840),(1415,129757943210147),(1416,8187682863),(1417,81915763957768),(1418,74960337607122626161082516),(1419,307042983687519092713074475052),(1420,1121522765482082451),(1421,307042983687532610109160570929),(1422,401455),(1423,8389091360),(1424,16107003945),(1426,6912786473),(1428,120960709066900),(1429,2435204416456364179460),(1430,8389361723),(1431,56631627210784),(1432,120960709066933),(1433,53332622934041),(1434,56631425687559),(1436,59380540940324),(1437,463924644199129120),(1438,7583793197),(1439,59380540940356),(1440,55531578957860),(1441,139104932995303),(1442,770107),(1444,1548320),(1445,238713322386694149),(1447,67076719501344),(1448,118207567093831),(1449,1121528813467402409),(1450,8302030241950336450612),(1451,22542136057863),(1452,8188076111),(1453,901179),(1454,7932996257091530309764),(1455,8892262985418631422092),(1456,1085494518219399313),(1457,277332120402588641210264829996),(1460,121510397182038),(1461,549493036985049138),(1462,360328106927792153),(1463,887253111956381721),(1464,130307430326404),(1465,122060220711047),(1466,6912548886),(1467,262471701406026817888745537580),(1469,770070),(1470,1153060607593316540),(1472,56631627382820),(1473,122060219670551),(1474,77380587629366377950445736),(1475,1085481319381696648),(1476,1135026966690889852),(1477,108306794856456),(1479,122602056712224),(1481,1035947774888738918),(1482,109407246106646),(1483,14942340134597927993410),(1484,1957982),(1485,436900846203641888),(1487,14832083052),(1488,14429618269),(1489,14429167637),(1490,9076838533990616055943),(1494,1108003719927685318),(1495,74357498236005667501834374),(1496,74356870952116169260793888),(1498,115461875736723),(1499,138555311235258),(1501,139103322169477),(1502,436900845800595473),(1503,8117490733720645304465),(1504,563012082606932009),(1505,8892267488468502978700),(1506,72846230123373860933148820),(1507,6912622639),(1508,56628204453895),(1509,17614360195764927892965315670062546948),(1512,71335183677961894102401192),(1513,7674638256168252850309),(1514,9150566960191495512184),(1515,8389533741),(1516,62129789599789),(1517,981897982156111924),(1518,77380587498711402630520873),(1521,1139547610023649464),(1522,563012083211083824),(1523,1157548812446998676),(1525,139103322013844),(1526,9445872513900143747292),(1527,5192923331761425261500518847054021),(1528,6789217058628868055173),(1529,126457663250569),(1530,135255031472281),(1532,1153054010859290831),(1533,6789217058628868120709),(1534,1139547611097391288),(1535,9076834030390988685446),(1536,55528894308372),(1537,101165338599559),(1538,7932928701997742358663),(1539,1049447026616762533),(1540,828750302635262087),(1541,981897982156013608),(1542,68915560935102388437680260),(1543,120960977502356),(1544,12684599388),(1545,8892375604550803300525),(1546,68727060865116),(1547,9187550532977523703905),(1548,1085497268072390820),(1549,9445872513349582594236),(1550,6789122479188201316485),(1551,1121526065091354820),(1552,1121527164602982497),(1553,51682885648409),(1554,1153058409308528824),(1555,508967237274173517),(1556,1153058405952585881),(1557,508946894630887441),(1558,563003285842878496),(1559,14765162643),(1562,9224480049372071608498),(1563,14765670533),(1564,7268863942938726662278),(1565,53327991848980),(1567,463926291520200745),(1569,32989308690452),(1570,8187830325),(1571,140754468610253),(1572,1153045214564941977),(1573,138554573168781),(1574,981897982155882520),(1575,6308945945),(1576,123709957603409),(1577,1108003719927685270),(1578,84122572750983),(1579,115461875507347),(1581,1139547610426384537),(1582,1013431976714698897),(1583,309517049565640635082829316140),(1584,76473450434700800018350225),(1585,67623992074276),(1586,6510272534),(1587,8449455562006065258644),(1588,53332153090070),(1589,1013430876397756576),(1590,720660063086321797),(1591,53881573187643),(1592,123709958095056),(1593,123709957996749),(1594,5838905369),(1595,7584145475),(1596,1040449725517054102),(1597,14832083004),(1598,130298906689572),(1599,120960373522585),(1600,74357129229057803783684231),(1601,136904097587350),(1602,72846082459332233862955144),(1603,125908510998661),(1606,16980304020),(1607,247607957346947703477079523334),(1608,14094540948),(1609,810729855536627764),(1610,62129789542417),(1611,2751725585),(1612,1139534415212748953),(1613,140754200436967),(1614,9445872513349582594196),(1615,140754200355045),(1616,123708817047700),(1617,135254830145734),(1618,1108007568553951367),(1619,122060220784775),(1620,136904097587335),(1622,609139043437913678975786860679),(1623,9076766473643772420231),(1624,16980263065),(1625,72846340682231216505757705),(1626,1135039063399170237),(1627,9076838537839242788999),(1628,1121531563320606945),(1629,1121528813937500375),(1630,1139543212782297220),(1631,75264192600716641195188359),(1632,8389533799),(1633,9335137996365948010660),(1634,140752589668572),(1635,16980304025),(1636,1819512527668027438),(1638,1153045214430625887),(1639,1108007568822427783),(1641,136904701313193),(1642,1153058408234393753),(1643,62129789599785),(1644,47834259333127),(1645,8892253978219376681096),(1646,14765711513),(1648,56631359103017),(1649,950360688592978068),(1650,9335097462319832539309),(1652,490936345016475718),(1653,262470492332655769768214151186),(1654,1121523862712123545),(1656,99515869855891),(1657,6789163015433339699345),(1658,131406002446470),(1660,563012082606833700),(1662,140754468945981),(1663,138003474841748),(1664,990847447385677865),(1667,1153045214430617760),(1668,262463237744553761983627837444),(1669,53332488675353),(1671,6494042131851214160008),(1672,77380144848956866029813934),(1674,139103322169492),(1675,139103322169365),(1676,9224493560170953719986),(1678,454892702778163205),(1679,77379554490089513927573649),(1680,1153060606586691772),(1682,463922444504473622),(1683,47833453633555),(1684,463918595274121235),(1685,4094124070),(1686,6912614447),(1687,128106796458149),(1690,66496380738436621734060102),(1691,47830433693704),(1692,72846340749786860317974664),(1693,55531914371117),(1694,463918595878494230),(1695,5838782483),(1696,1008890439305035872),(1697,360328103773405189),(1698,1139548160517742780),(1699,9445818456959444689056),(1700,62127776063527),(1702,68727664771117),(1703,9298280544712867446968),(1704,8302034716959037333646),(1705,901142),(1706,262472003526792244406432153644),(1707,1085469776657326242),(1708,53332622811168),(1709,1139547611097530583),(1710,756686660008181800),(1711,252559716987521837668862312452),(1712,95669055668379),(1714,8412679160296561352741),(1715,1134986279256858705),(1717,828755250437603473),(1718,7382687823),(1719,508967237542551600),(1720,7382769751),(1721,1008926177124515936),(1723,1139532215585275928),(1726,1153060608667254963),(1727,1067474069577007252),(1728,8191322730618124664967),(1729,32040076413534073967444034),(1730,67077793480783),(1732,9445872508950931685538),(1733,8560329705974398263431),(1734,119687567288493311217205314),(1735,13503521126143398363185),(1736,1067476821644779680),(1737,990907379897245829),(1738,454892702644117512),(1739,1819516378978623520),(1740,9076870068535266394247),(1741,68727060865077),(1742,391853302507315220),(1743,1368114),(1744,8389042212),(1745,279807395833728110513388732462),(1746,828750302635253896),(1747,130298906443812),(1748,9298172442926566744188),(1749,56628070391816),(1750,56631157776457),(1751,328780366661976081),(1752,56628405936150),(1753,7583686688),(1754,8188207151),(1755,968375085693083795),(1756,109408991109221),(1759,490925348289396781),(1761,8389533749),(1762,13503566162689427882044),(1764,8187772975),(1765,7584186415),(1766,31133308248328310979248172),(1768,270245116311126022),(1769,88255274419400942389723140),(1771,95668787273879),(1773,10773132750418941878293),(1774,75264155684703894810968198),(1775,5839044633),(1776,6510272537),(1778,69519875951160303622479924),(1780,6509953049),(1781,9335097462319832473769),(1782,680100174420844585),(1784,1116976830361927800),(1785,74357830281905344559308966),(1786,53332488560657),(1787,47830903496724),(1788,9335137992517052792977),(1789,1117016417612955768),(1790,9335137992517053178016),(1791,490934695480574020),(1793,9335137994716478775460),(1794,9445872502353861918882),(1795,623994323909329235073576566948),(1797,9076843046387410321530),(1799,1139547611097530552),(1800,1139547611097014425),(1803,810732055700734004),(1804,3006759),(1805,2292164849161604518157858751168516),(1806,433309843793433652415088869380),(1807,140754468741342),(1809,1044962114592628775),(1810,1112516666678870180),(1811,508963388580765718),(1812,76171182140351089174904980),(1813,1121531562514907305),(1814,74962293160180313788874872),(1815,9445818456959310471328),(1816,1121528813467279513),(1817,990912325283381388),(1818,837766848812695697),(1819,127558851764311),(1820,62129319780369),(1821,508966136889974817),(1822,1139536611148849264),(1823,4848067889464883355353859535077400),(1824,1076487318427402390),(1825,436889300593090577),(1826,8228243265655498244148),(1827,74357793388417197140197542),(1829,40133852299281),(1830,262463237855265752722788368388),(1831,508962286787223593),(1832,433311053604868139712348897324),(1833,1153060609606852813),(1834,138004280434854),(1837,3557154857),(1839,436889298781020180),(1840,9445872502354197463202),(1841,76473745582598280105369652),(1844,2056286),(1845,238718270792957957),(1846,8117490738670326775956),(1847,1237045),(1849,1139547611433074913),(1850,633901772974231066042017513524),(1851,1139532215585407016),(1852,120959433744517),(1854,5608319165645246038040),(1855,990895282853126277),(1856,8301967182756507205777),(1858,1139536614974398628),(1859,55529364168745),(1860,328791912003870725),(1861,1044962122512277637),(1862,76473782489603824617488516),(1863,1000287592003346619396503273478),(1864,125358352932996),(1865,29140078297108),(1868,3557138452),(1869,508966138030923817),(1870,34155733401255486446313493),(1872,9187528014426543653016),(1873,40134926172177),(1874,125908712800453),(1875,8412706209390170570900),(1876,633901773527669423098173751441),(1877,6510051353),(1878,1139532215585505332),(1879,68916446482411162749247630),(1882,139104395993248),(1883,139104395993241),(1885,83572883357720),(1886,1139543212379906212),(1887,136904701190297),(1889,14765744276),(1890,14765744324),(1891,16980336836),(1894,1139543211976630417),(1895,950316152532951113),(1898,9076838540037728886919),(1899,633901773084934054530061344917),(1901,9445872508401713160401),(1903,9445872513350387933409),(1904,65894242622850078675615876),(1907,7895963124916445437992),(1908,74357719601440902302130351),(1910,3154452512),(1911,69519433242808384733388840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2691715 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x70c3d48c750099 0x16ce00c801d0026 0x1df23a8c66917e9 0x370c3d447599982) (w 0x6400e80130386 0xfbc233866c8ecb 0x13bc4b781a51d02 0x22fc0a081190042)) (q (w 0x1f3c132825f06d6 0x1ea42d9877705ba 0x4c3b287e10386 0x70e0268019003a) (w 0x243212fc6670941 0x70c43742658262 0x1284334875885bb 0x1da40e18387070a))) (q (q (w 0x129a16ec51105ba 0x16ce0e18387070a 0x17e45428cc70ed1 0x16cc334877d0eb3) (w 0x35cc0cd8c4d1182 0xf7c1f283eb05ba 0x35ca16ec4910386 0x13e428886bf0c36)) (q (w 0x23b41ec83fa8b67 0x1d5420e83b10a12 0x12d438f85790e72 0x22b45ad86450c82) (w 0x1df42fc89151982 0x47c2d984ab0cd2 0xaf4159895f0232 0xde43ad8375159a)))) (q (q (q (w 0xf7c1f2838507d6 0xb7424881c3070e 0xe1409884a685bb 0xf7c16e8c4d070e) (w 0xec60e183eb07ca 0xec433489150ef9 0x1d6462643b189f2 0xfac1f283df05ba)) (q (w 0x230425543fb8386 0x16ce2488387070a 0x16cc33483fb0ef9 0xf7c16e8c4d0762) (w 0xb760e183eb07ca 0xec622484430eb9 0x18421fdc1c30ecd 0xa8e2c8858b0546))) (q (q (w 0xe2430a86650b42 0x16ce0e183e5070a 0x1df230dc5a712b1 0x48c1fd85b31c4e) (w 0xe0c1c38a570efe 0xf7c1f282dd088a 0x36723acc1c307d6 0x1d643b0848b01de)) (q (w 0xe0c1c38a570efe 0xf9416e844507f6 0x1d660e183eb07be 0x15b43b2c27d1425) (w 0x16cc3be47679afe 0x1a4430d8763045a 0x11141c183890c2a 0xfac1ef83e505ba))))) (q (q (q (q (w 0x278a2d9c3fb0386 0x186e332806d0b42 0x1df40bc88291ae5 0xe0c2d987690c36) (w 0xf9416e8445070e 0xfec0e183eb07be 0x125429445b38eb2 0xe1c1c18aac8f8b)) (q (w 0x2a8c3b447d38386 0xa8c2cc8763007e 0x18540bc877d0cca 0x1d643d483850712) (w 0xb7422285b30ec2 0xf7c1f287d31ae6 0x16ce1fd81c307d6 0x35cc24384cb1551))) (q (q (w 0xf7c1f283870706 0x1dfc1fd81c307d6 0x132c50e47598fa6 0x113c27d85248faf) (w 0xe0c3eb8aad1ae6 0xf9416e8445070e 0xfec0e183eb07be 0x352411147d78eb2)) (q (w 0xcd43b08847055e 0xe043be864d0b36 0x7141d983a70926 0x36344ac856d0e5e) (w 0x1cb42e285cd09fe 0x27bc34d86970a4a 0xde43ad83890c2a 0x111400687690706)))) (q (q (q (w 0xfac1ef83e505ba 0x1f5c2d988370386 0x31fa157c3fb089e 0xe1c1c182af0996) (w 0x35ca157c7590386 0xf7c1f282af0fa6 0x1da433f81c307d6 0x11142d98837001a)) (q (w 0xfac1ef83e505ba 0x143c65242af8386 0xe062858ca485bb 0x289a1fdc6430939) (w 0x1dda249c1070bfe 0x1dda2d9c0910116 0x1b52321c08f012a 0x19fc1ac472f81e2))) (q (q (w 0xdc469d8b2f066e 0x3c406c864d0e52 0x122a06cc5490286 0xc5c3accc911a5e) (w 0x1f5e49a89268fa7 0x320a414c19d13e5 0x327441d486f8262 0x10245f78672921b)) (q (w 0x123c45e86530cb2 0x46411049358912 0x255e267852a92a7 0xedc2f8498b888e) (w 0x9dc1408d109367 0xb0c6b749cd84ae 0x27ce077899893bb 0x322508c0471cf1)))))) (q (q (q (q (q (w 0x159a064c0d3085e 0x6ea217c5a30bc6 0x29bc5084a138a2a 0xc1a50ec10d0072) (w 0x13fc24f43078586 0x299e28b8ea494bf 0x129c25d84311d49 0x29d6334847b15c6)) (q (w 0x19a42c584370941 0x1bf604186fc9543 0x524d7c9af175d 0x280a558c4f309c2) (w 0x34a501c669076e 0x121a0c2c0cd030a 0x13947174abb89ea 0x9d4137837695b7))) (q (q (w 0x270603889c095f3 0x2c1607180e902f5 0x16e2586c47f1769 0xcf40c145b98342) (w 0xfcc1ca433d82fa 0x1b1c2d1867a872b 0x2a2c2d485ae87e7 0x2eec197832b0d86)) (q (w 0x2c9e28581ba9647 0x2cde22f86c70a79 0x3a92505c54d1415 0x13842444b478a2a) (w 0x2d960848864969b 0x2d9e23f81030911 0x90a450c8a103e1 0x90e61b848b0a72)))) (q (q (q (w 0x56c244803b152d 0x6bc2748b651812 0x1f845bcc109152f 0x1d645114b7f8cb6) (w 0x554604838301d6 0x295e2448a570a72 0x288c6048c0717cd 0x198423f8387136e)) (q (w 0x338c1214a5794ae 0x1c7a121ca57143a 0x129a50eceed172e 0x100c5ed4a57825a) (w 0x32825c6c4bb0856 0x117c5aa4b91872e 0x2b6c45a85450a82 0x139c73a8e62973b))) (q (q (w 0x2e725d3c1a90d86 0x201a5cec6c70352 0x22d42a04ba993de 0x6a408484e91722) (w 0x2ece60a88069757 0x203c5d388131756 0x11845ed4ba7973a 0x15f42514bb588ce)) (q (w 0x1b0c66088129773 0x2f365d586c7101e 0x1c0638b8701033d 0xcf25e7cac115c5) (w 0xe6e053839b0ece 0x2f6c2768bcf020a 0x153440987c1164e 0x2ebc1db8131035e))))) (q (q (q (q (w 0x153475f8665197e 0x1b0c5e688090b32 0x95c3ff47679756 0x270c2b484330be6) (w 0x26bc032895915ee 0xe6a5e7c0110a9a 0xe6e2a68bcf09da 0x10246258cb51609)) (q (w 0x3a44508a0b0ad2 0x52c032839b0f52 0x3afc33286c7135e 0x29040d785990a9a) (w 0x2eac3618bcd1012 0x27644e140e98ece 0x19943908a55175e 0x6bc2cc854d1d7e))) (q (q (w 0x3a43b38bcd1012 0xd65cf803481d3 0x4641908acb0dd9 0xd241a68355006a) (w 0x204c0d78b030b8e 0x265c40787e30d86 0x202c3fe8a991d7e 0xd601180e9100e)) (q (w 0x2a3a0a5c10502a5 0x19ac4668abd173a 0xd440480e9100e 0x3a455e88068737) (w 0x9240e28b3889db 0x7e427687e3012a 0x203c54785c7141a 0x201c1cd867b0d8e)))) (q (q (q (w 0xd601a880901d2 0x19cc32984e7186d 0xd601a88130d86 0xca45dd803f1005) (w 0x92640980e916fe 0x3a412484cb1765 0x13b65ce880e8737 0x29c43c4439b8736)) (q (w 0x11c2390c5c70122 0xd244dd8183014e 0x19c458185471a0e 0x3a4403872102b6) (w 0x20041cd8249006a 0x29e08281af0c2a 0x200c1cdc6671945 0x2bac11683a10e43))) (q (q (w 0x202407488071002 0x29c3f180350b42 0x1684404867f0372 0x92401a80a70fc6) (w 0x139445a403589da 0x6e62728bda814f 0x53c45e8b71091d 0x29c01a80e91d6a)) (q (w 0x2b0440986c316fe 0x311c3448bda8493 0x53c2a38d07105e 0x2dfc05380e9121a) (w 0x92456088130d86 0x31242658ba6814f 0x4b43d4414f814e 0x2bac40442498266))))))) (q (q (q (q (q (q (w 0x128c57183a109db 0x37923b3c7c10492 0x1d9c4018809151e 0xd405386c7101e) (w 0x29e0a780e9100e 0x29c0848a7f0911 0x1b0c4098b03035e 0x1b1c40780e9100e)) (q (w 0xd470b84e9029e 0x29e5c386cc806b 0xa740538e430f11 0x1f8c40088051006) (w 0xe740208bdb0262 0x122c64884e10716 0x385c75f8035186e 0x199433c814d0ce6))) (q (q (w 0x26bc67a8c16814f 0x2014053865d08f6 0x3c75f8665006a 0x19bc40140a79c2e) (w 0xd440288010996 0x4c4053859d101e 0x11cc6348802814f 0x2014053848911aa)) (q (w 0x1e92053c119006a 0x19ac46680e99bc2 0x3844074414d8432 0x186c4048179101e) (w 0x2022074c8131002 0x1f8c01f8ce11482 0x2e12074c81301d2 0x5e440786c109ea)))) (q (q (q (w 0x53e4008813007e 0x53c4048b991841 0x5344098501007e 0x16a46ad40e981d2) (w 0xe144bc8c36829b 0x329464184a1026a 0x1f040cd86bf09f2 0x3a4401847b0cce)) (q (w 0x13e4437414f9002 0x2a3c0a787a5122a 0x200c0a6880f0ae2 0x35aa0a7c81301d2) (w 0x1e943c483290262 0x184a14ec19b033a 0xedc5d6461396be 0x204c2438ead0c37))) (q (q (w 0x2ec23b3c47b0cce 0x11ec3b3838b12c6 0x53c404829d0cce 0x200422780e91006) (w 0x4d44c7429d901e 0xa723b3cae3026e 0x53c40485a11ab6 0x53e07488031026)) (q (w 0xcaa14eccc70f49 0x2c4c46a482f8262 0x21be041819b09ea 0x200c400814f0fc6) (w 0x200c14e881301d2 0x2f6a074c81301d2 0x200a0a7c45f08ca 0x86401f865b1646))))) (q (q (q (q (w 0x204c0748805006a 0x2eec2d7429d8aa2 0x204c0a685af8d86 0x1f8c2a880e9100a) (w 0x33344ff414d853a 0x39cc2d4880f1db6 0x53440184e7125a 0x20042a8829d0fc6)) (q (w 0x3a440288130d86 0x2ed471c8788829b 0x27fc27c881f0a7a 0x200c2738edf101e) (w 0x201440986c31002 0xa760a6880701d2 0x2f8c33985a70655 0x534403829d0cce))) (q (q (w 0x201401a88130d86 0x327c2d7414d81d2 0x202403688031686 0x201401a86c3029a) (w 0x2ed2074c81301d2 0x5362a085470a16 0x53426e81710371 0x27d4074414d8362)) (q (w 0xa740a68788853b 0x32543c4429d900e 0xa7464f8a8f029a 0x2d542a0414d8c2a) (w 0x14440d28a2d1a8e 0x22862d48cba853b 0x5360a6829d101d 0x15042a3850b029d)))) (q (q (q (w 0xa7451681b8853b 0x3a20dcc29d09b2 0x189214ec8091982 0x113c30f42b98572) (w 0x16340338980925b 0x58c0bd49798b16 0x314c2f18e44931f 0x1ea4712856f194a)) (q (w 0x43407e824903e2 0xdee23d848b06f6 0x198a470c8e117b5 0x38c07384a50986) (w 0x29d4075866281cf 0x39c244848b097e 0x39e2a6866908f6 0x2542075c6691365))) (q (q (w 0x123225fcea50bc6 0x19fc34b84cb0202 0x12a42b388130b8a 0x122461b88e29367) (w 0x238426c8b270702 0x2386334847b1406 0xbc2471c01101cd 0x1654331861104c2)) (q (w 0x8fc65283bd0986 0x30da261c66908f6 0x238c26187a909c2 0x130e2a6847b0f82) (w 0x2f6c75284f3090d 0x11ec30d847b0986 0x3a944d944c38cd2 0x18542b8855101ce)))))) (q (q (q (q (q (w 0x3a2c3d4847b01d6 0x153426185971b16 0x3a94245461b8f82 0x26ce23d80fd01ce) (w 0x2f442f188e317b5 0x165c075854d0f82 0x3a924ddc61b0986 0x26ec2f2856711c6)) (q (w 0x165c075854d0f82 0x10c24649bb8986 0x179453181f10996 0x25442b588130b8a) (w 0x15342b885510952 0x1c6a254c5970c2a 0x2d6c39b826b163a 0x17dc1da8227044a))) (q (q (w 0x29942c5841703f2 0xef404183cd16da 0xe743d488010096 0x124440584a90716) (w 0x1534334857108f6 0x186c3f189bb0b2e 0x2e941f544a98986 0xe7475282491366)) (q (w 0x926334847b0f82 0x165c4a885e506f5 0x186c25487a50492 0x926261859701d6) (w 0xc7c35782e91655 0x1ff408c81450402 0xf341d083ab0946 0x1b5a1bdc0830716)))) (q (q (q (w 0x27da254c07900e2 0x90411983cf0b1e 0x10b421488010132 0x4421f8bb517b6) (w 0x100c26c806b002e 0x385c0aa81530912 0x3f423f80110352 0x385c0b0818c8133)) (q (w 0x244063808b0f52 0x14aa062cb8d018a 0x2aa440240c7833a 0x1e9440784cb09d2) (w 0x100c5aa42339002 0x15544f888068483 0x2041148a470c4a 0x203c33587e3058a))) (q (q (w 0xad415f8a24858b 0x189432086810d06 0xf9215ac5c713de 0x19a440180991d16) (w 0x166c2c7858b041e 0x1ff415a88070a9a 0x105421f87c11016 0x11843c48429085a)) (q (w 0x9042308789058a 0x204c40784cb087e 0x266119880109ea 0x201440084cb0cdd) (w 0x328a119c80f0132 0x2aac11988030cd2 0x2662018b8d0132 0x8ce04c84d9029d))))) (q (q (q (q (w 0x6ea120c19b0a55 0x13845ed41bb8262 0x118c0ce8788856b 0x10fc29584e117b6) (w 0x201404c84030996 0x2bc0c640998466 0xafe2be80650467 0x6643c484630569)) (q (w 0x132c21f852b0806 0x4c415f84a2858b 0x13040ca8099171a 0x14ac201846317b6) (w 0xb143d284cb087e 0x10a409884a2857f 0xb143d282bf08de 0xafe2018b8d0a36))) (q (q (w 0x201429a85370371 0x330440741b9857e 0x26440481b9057f 0x201204cc4f51026) (w 0x26440188f309d2 0x2ea204cc4cb087e 0xb1c5348809193e 0x2ed440787891002)) (q (w 0x19fc29a84cb029e 0x136404c881101d2 0x66c158414f900a 0x30c01581488373) (w 0x199c0dd402b80ea 0x20244fb8a1880eb 0x56c0a988cd014e 0x2f6c23180c5101e)))) (q (q (q (w 0x100c27081a10212 0x31a053c0991022 0x30e0a784cb087e 0x1e9406180a70f11) (w 0x2644088b8d0e42 0x100c2708bdb0852 0x53c265843f0482 0xf9c285870c8133)) (q (w 0xf841f3846c814f 0x5b457986b28187 0x17e4061891114f6 0x185423e8099087e) (w 0x3a44088a6b0d12 0x2f22061ccc11026 0x145c5ed40c5966a 0x4c425180c78a2a))) (q (q (w 0x3ae2cb80ea829f 0x110435c841f0791 0x22c06541bb8a06 0x140c22085248483) (w 0x15342cd8d8a8563 0x151404c8540858b 0x12cc06d8cea883f 0x11be1de8c7881b7)) (q (w 0x2341558dab0fc5 0x68c06580cf00d6 0x1e242058401015e 0x13e40638bbd090e) (w 0x130623d81370946 0x28fa261c10d1475 0x315c3d44525821a 0xe841e684c30716)))))))) (q (q (q (q (q (q (q (w 0x11ec063814f00b2 0x12920a7c4f300d6 0x53c66e44c3971e 0x261c3c4414f9002) (w 0x14de08488ce8a6b 0x4c40a7810911f9 0x5360a68800829f 0x169c2d084ed100d)) (q (w 0x203c40082210fc6 0x53c3d2819b1516 0x320c08c839b0742 0x13b42d4882e89db) (w 0x20144778a8b1906 0x12ec51044ed829a 0x4640778c530912 0x1f8c04182210292))) (q (q (w 0x11ec2d485a31002 0x20140cd8a8b0cce 0x13b40a787a5029a 0x66c27684f90392) (w 0x53c3d2814d100a 0x53428886cc829b 0xf7a0e4c0e90d22 0x30dc46a839f01c6)) (q (w 0x101c5aa44ed88f6 0x32a46418a8709da 0x238450181c904be 0x534366847b0f82) (w 0x203a0e4c0e90d22 0x32a0e4c1c9053a 0x102c09b81a3195e 0x121c080839f0f52)))) (q (q (q (w 0x10fc2658c3711aa 0x2ef429485270f12 0x13e40cd866708f6 0x53c3d288051002) (w 0xa760a681c90d8e 0x14d2203c1131925 0x283c01d8041170e 0x20140cd8bdb1002)) (q (w 0x1e940a681c90d8e 0x132c2458c91029e 0x1c32276c47b0912 0x101c14e84ed07ce) (w 0xe1214ec29d1952 0xe6c6548c8301c6 0x13e4654840681c7 0x20140a787a51666))) (q (q (w 0x132c0a681c90d8e 0x32a45ae8c82829b 0xe7406387c10736 0x11ec0a68c910916) (w 0xe5c063414d853a 0x30dc46a848701c6 0x11ec3e0829d029a 0x72609b846e829b)) (q (w 0x534203829d88f6 0xe6c1db82b489db 0x13b46488489018e 0x31a0a6c47b029a) (w 0x204a15ac8d509e6 0x16944ed44ed89ea 0x171415f869105ae 0x1f8c3c484ed14c6))))) (q (q (q (q (w 0x2024400837b0726 0x5340a787a50492 0x201404c84cb0716 0x66c50e8526829b) (w 0xb5c13487e30666 0x3abc069829b05aa 0x1e2401d80410346 0x202c3fe8393073e)) (q (w 0x9d42e9838b0f82 0x248c4f78a63101e 0x200427688070cfe 0x20142658099029a) (w 0x122415a814f0f4a 0x13a423d848b08f6 0x11ec648847b0912 0x68c02e80ca8133))) (q (q (w 0x101c23788090982 0x2640a787a508f6 0x100420583930f12 0x201440084870716) (w 0x13cc0a787a508f6 0x1e245da8982829b 0xf840a680ef1c96 0x53c3d280991002)) (q (w 0x53409b8406829b 0x13844d8414d8132 0x2bfc1dc8bdb029f 0x101c06381370946) (w 0x2660a6809908f6 0x31e1e483a116e5 0x1de20a6c4e11c65 0x92604e8bd31786)))) (q (q (q (w 0x3aac13ac26d06e9 0x2ca214dc19b12be 0x9b44af42b5873a 0x30dc07188d4857f) (w 0x4dc640433388f6 0x13064528b6486f7 0x37aa276c5f91355 0x1ef229ac54d0b36)) (q (w 0x1cba30dc7fb0652 0x2fcc253466f81e6 0x9c472468398a6 0x51235cc9c501e6) (w 0xca469c41818302 0x1dac2ec4721812e 0xf5426945d98db6 0x3441c44d389ae))) (q (q (w 0x1cbe081831489af 0x7b42b482850629 0x70c75e87dc8ef3 0xe0a3d4c7e1037a) (w 0x1db23e0c56b13aa 0x1f040f7876d855e 0x1f760e187dc8f83 0x1f8e0b2850d1aa1)) (q (w 0x159a417c4f10d65 0x17bc50548e19d4a 0x16642a68ea511c2 0x108c25689408bdf) (w 0x1af435d828f0c32 0xff43488b0106de 0xd4c491867f12ca 0x3f408683e48c33)))))) (q (q (q (q (q (w 0x13642728c0a91e7 0x18044d688d291fb 0x244633f8bc1146a 0x14661ee83e10a31) (w 0xc8418e821d11ad 0xf445678497009e 0x24fa027c3f507f2 0x248c34c8dc507fa)) (q (w 0x19fc34d84ad0cfe 0x876542889f0846 0x336224bc12f1019 0x1154755480d8c96) (w 0x2256235889491af 0x208a49fc13b06e1 0x35642938529099a 0x298c02786249047))) (q (q (w 0xd3446988470892 0x141430089950c8e 0x13e33f86bd0846 0x23d66c78b1d11e9) (w 0x42429f806b0b09 0x46409187a50a6e 0x6945b182930642 0x8741a6835509d2)) (q (w 0x13e43fe880b009e 0x201433f86bd0846 0x29ac409880315d2 0x298c1c78dfe809f) (w 0x285438f8acf0dba 0x9bc34c45858c0a 0xc6a4d5c35506de 0x1254173844b0ae6)))) (q (q (q (w 0x259c06085050b0a 0xe9c00285b7113e 0xfdc67443ed87da 0x38f2225cacf14c6) (w 0x11d43ee41c38386 0x16162cd8e8a88eb 0x1d24d8c66706d1 0x45420340758a2a)) (q (w 0x26ce3618c9c880f 0x17c24ddc6c31835 0x12041c045f18b2e 0x2436361890c8703) (w 0x53a4ecc48314ad 0x16a4390414f88fa 0x2e0e1800a8e43 0x226a0e1c4df1501))) (q (q (w 0xedc55044df88c2 0x1d9e33487669137 0x2d8a2ecc5b50bb1 0x153430b49db8b6e) (w 0x27be1d18a5e8c2f 0x602172c0f105c9 0x314c31941818272 0x27c610c89f08c67)) (q (w 0x221419e827d0305 0x312c6bf833c84fb 0xcf6452833c910b 0x18e42c682970ffd) (w 0x27de2e28236852f 0x1db2506c45f0879 0x5940b08a19802a 0x1ca4415864c943b))))) (q (q (q (q (w 0x211c2688a629057 0x1a6a268c7190eae 0x257a340c681095a 0xc7238cc375057a) (w 0x8f44304335866a 0x45c4f08a0b109e 0x17c211ec1ef073a 0x1534217801b0776)) (q (w 0x43c54b442f8cca 0x17c640083270f92 0x1b223abc6c51495 0x257e683853f08be) (w 0x32ea510c101185d 0xc946694a258b46 0x144434a8a2a9477 0x28ae2338b928d2b))) (q (q (w 0x28fe32d81090655 0x13bc2a38a3309bd 0x137c3364a578362 0x3442984ef0362) (w 0x137e006885312de 0x21fa515c4611455 0x137e52b86c309be 0x38d4046820b048d)) (q (w 0x1ab41af8a3f0aca 0xfac4dd8e610386 0x3b6c08986891d8e 0x37e451089351456) (w 0x21fc361854711f2 0x6c426f8853001a 0x2e4a0e1c4ef0faa 0x13bc68385410a1a)))) (q (q (q (w 0x214c006887f0d86 0x24340b989ba86bf 0x207c5c9845f1db6 0x1b0c623835f0a62) (w 0xd7e429800d10fe 0x1b0c1af81a50a8d 0x214c006887f09de 0x387c26fc51106bf)) (q (w 0x9940a087b28a63 0x25bc29f8b930852 0x70c3cb84ef034a 0x14c4362887d06be) (w 0x143c2858b928387 0x1f0a0e1c35f0386 0x70c26f8c730802 0x107413141c386be))) (q (q (w 0x106c20c8a2684c7 0x106e00687fa86bf 0xf32043c19b010d 0x19da1cac3cf072a) (w 0x143451844df864e 0x224448a88808a63 0x1f5627c8b5319a6 0x100e2a084030a89)) (q (w 0x21745bf81230f79 0x17e44fc885c903f 0x22444268cd31102 0x207e40f87fb16a6) (w 0x1f5412f83a1118d 0x11ec5a988910bf2 0x169c43b8cd31102 0x1fec40f86670cf2))))))) (q (q (q (q (q (q (w 0x6ce0d98cf284bf 0x1f843eac4e90665 0x31d4409481f8a22 0x207c42e8325118f) (w 0x97e3fd825f0c36 0xd240848e6d16c9 0x249c12f481f89ca 0xe5c5b249f985c2)) (q (w 0x204c40f89f910ee 0x144c5c48b7f064e 0x1ef240fc1a90a1a 0x207e27c881f189e) (w 0x31424fcc32716fd 0x22c43cf81ab103e 0x4544324a2b8246 0x28ac5b6838b10cb))) (q (q (w 0x27e64fc87bd04be 0x86409c88650655 0x2d943de486584be 0x2202432c38b10ca) (w 0x10a4216858b13f6 0x197423e86711712 0x14fc2a084010ca6 0x4242748b650912)) (q (w 0x97c1938813035e 0x21945b6481f903e 0x97c40f87bd1456 0x27e446387bc903f) (w 0x13b240fc81f16fe 0x207c42648658402 0x13a446a885d118f 0x46446849f98212)))) (q (q (q (w 0x231c2bf885c91a3 0x97c10c89f90656 0x28b40538b88918f 0x1bec4488c9b15b6) (w 0x136419f46fb8a36 0x3a416f83330b02 0x2dec45f831d09f2 0xbfc10088811482)) (q (w 0x1bec54688d10586 0x207c42e866708f6 0x8643f088c7109a 0x97e4fc87bd04be) (w 0xcfe29985390665 0x199c19f88c70ced 0x97c3f0881f10ba 0xe2c61f425f909a))) (q (q (w 0x59426e84c8867f 0x4c4632885c89bb 0x16645d745818232 0x2eba37dc65d0ca6) (w 0x1404692481f9386 0x2fc44d348c78246 0x244045876891a3 0xe2c524884c8123)) (q (w 0x224419187fb16ca 0x28ae0f6831493f3 0x118428986c90a89 0x2c3437181691d4a) (w 0x1e7c048859308fe 0xc9c0d4815313f2 0x13a45b34169821e 0x43c0d481530122))))) (q (q (q (q (w 0x198451584c08dc7 0x13a424481830fb6 0x1e7c160836f0692 0x43c19187fb0dc6) (w 0x2b843ed44c18352 0x6a419184e90a5e 0x13044d387fb0582 0x192c5ca46e38646)) (q (w 0x144c18e85f7141a 0x13945c48d53016a 0x1e7c23584390e96 0x269c098885d0dc6) (w 0x6a408784c10232 0x27c42aa88768983 0x114c31282291492 0x10e2229c8910102))) (q (q (w 0x2134229879f09d2 0x22440b482c3134e 0xc8c3fd81a90982 0x23220b4c327021e) (w 0x21aa21cc47d09b2 0x23440aa416982d2 0x21ac08781a90f6e 0x114e2c0816982d2)) (q (w 0x14ac1e1841d15ad 0x359c0ce8529079e 0x1ac67880910f3e 0x222c426845302a6) (w 0x6840b4810f1072 0x114e0d3849682d3 0x125e00286b91c99 0x357c3ba82c31b1d)))) (q (q (q (w 0x130608f80051566 0x1da41de88570955 0x13e42fb84c10046 0x2d145ad8b5903f2) (w 0xd6456383371a56 0x19a4445826d159a 0x125c40981191102 0x222c42e829b023e)) (q (w 0x2c745668eab000a 0x13066f0819b06ea 0x246400f801b12ed 0x193c32c8689154e) (w 0x14ac2658acf0d62 0x363c30a8ab90d9e 0x1ce43bd83f1076a 0x1c3c38987150e3a))) (q (q (w 0x7e46af82090046 0xcdc6958b5b16b2 0x19ac28d84c106b2 0x9b455b8de10692) (w 0x1414d811f092e 0x3aac5668375163a 0x2b622c0c5710336 0x2d6447a88ed108e)) (q (w 0x1b8e33f8a85069a 0x2c7400285710b02 0x66c1ba826d156e 0x1437145819d56) (w 0x1b8e1368ab7163a 0xb1c1dc86ff0f2d 0x1dec1f88d8f1726 0x1c3c38a877d0e3a)))))) (q (q (q (q (q (w 0x7e46af82090046 0xcdc6958b5b16b2 0x1b8c260835912de 0x214c40487f1158e) (w 0x4641368ab71bc2 0x1414d811f092e 0x3aac5668375163a 0x2cc219bc5810336)) (q (w 0x2ae44ab43b989ea 0x21c427f84fb07b6 0xa1c20885f48983 0xf061e08a04850f) (w 0x3a4408809914d5 0xfd462f44119026 0x26440187fd12da 0xfa45eb880b0c02))) (q (q (w 0xb0c5f284110b8e 0x305420843f58822 0x2b6c45a43f587ea 0x13ee04c88028823) (w 0x201a27fc3a30aa5 0xcac40783f51482 0x262440481390432 0x154e2ce8cb887eb)) (q (w 0x227c280880507ea 0x3a44c488090cca 0xacc6f443f59002 0x2f5c21284c08b03) (w 0x16040cd84c1963e 0x160640587fd01d2 0x1c09180f70285 0xacc12a86f10002)))) (q (q (q (w 0x1e58f8bd706ea 0x1c4404483a70411 0xb1c159871b0dca 0x22cc0a38b1f06ea) (w 0x48c1fa880b000e 0xc72003c0e906aa 0x48c003808993a6 0x1e1b881230642)) (q (w 0x18c4048a01073d 0x1f8c0618ec500ca 0x13a429f8467176a 0x2ed2061c0af001e) (w 0x30c29f84071d86 0x65c3c48ac109d2 0x16044028007032a 0xe64247400781d2))) (q (q (w 0xd400387a48187 0xd60d2841e800f 0x203c36381a50821 0x203c3638035000e) (w 0x6945174007800e 0x1e00384fa806b 0x3de23d80e3141d 0x3a201bc03713c1)) (q (w 0x200c003880515d2 0x1e2c6a740078132 0x14741e740e98cca 0x48609086e087eb) (w 0x101e4918adf046d 0x2532208c46b0a7d 0x2d9220fc50511a6 0x173c15c44fb8716))))) (q (q (q (q (w 0x20041f6804e8573 0x204c33f89ab0d76 0x13e04c880314d6 0x8045928b830641) (w 0x16062748c5c8133 0x11242e68e3b0d31 0xcb404a814a8b9b 0x52e31881310ece)) (q (w 0x1e003804f1021 0x15e2027c43500c1 0xfe44d14061883a 0x80457786ba886b) (w 0xf1422780868af3 0x88c114896d03fe 0x332437381cd06ea 0x215416182e1124e))) (q (q (w 0x2adc6d143c59c9e 0xd2c0438d6f0bfe 0xb844938cc90dce 0x88c0ff82291c9e) (w 0xa92043c1cd0586 0x1b7c40c80870006 0x215417089271992 0xb0c1ba83c51c9e)) (q (w 0x8a608d8bca810f 0xb761c082dd0035 0xce634382e70671 0x304a1e2c6d70ddd) (w 0x2bc22e7c54d0b2e 0x26bc2554631901a 0x11ec3e083bd195a 0x1b8e2a686690fba)))) (q (q (q (w 0xcb2372c6c51225 0x1b9e0a98155012e 0x1c2c379896701e9 0x27a207ac02f03b6) (w 0x3441e41db89c2 0x1bc627280c28ddf 0x1a379c13308dd 0x4ac3b646ff9852)) (q (w 0x44c080876c8e17 0x137628684dc8e23 0x2bb214acb1d0529 0x132c3eb450d869e) (w 0x1c5600688908e27 0x17d239cc4cb1821 0x95c2fa4775881a 0x8dc13982fc8beb))) (q (q (w 0x5a43de477b86ae 0x1e2e00688528f13 0x21423d2c00d109d 0x381c50547d7801a) (w 0x327a3f1c5990a9a 0x26bc23747fd8d9a 0x95c5e84801877a 0x33241b848038c22)) (q (w 0x201e36e88059dda 0x2bda404c0ef1cbd 0x19144b2480b81ce 0x1b4361884e901b) (w 0x204612f886a901f 0x12f634684bd1a31 0x204e73f8587055d 0x50c07980f10241))))))))) (q (q (q (q (q (q (q (q (w 0x151a090c9ef07b6 0x43c121485788ce 0x21c61aa84248487 0x3402406c80d05f1) (w 0x145c25547138e26 0x254c26148b5876e 0x234636688ee8987 0x217247ac1b5000d)) (q (w 0x3a6c41e49139546 0x25361b081829233 0x20f22fac5f50c71 0x20124a9c84d00da) (w 0x2ac461b473f8e7e 0x18241db858e92af 0x268e514879092ef 0x1cba4d3c6c3132d))) (q (q (w 0x115c003472f85da 0x197452a838688af 0x27a61a9891c93a7 0xe1a4fcc06b028d) (w 0x22e0a98c6d0116 0x28161938ce30911 0xe6a506c13118a5 0x121a514c3b70a2e)) (q (w 0x255c5074a2b88f6 0x5455880c2945f 0x1c2e38581548187 0xaf4159822b01e9) (w 0xa3411540f5800a 0x28842798c4c9463 0x255c3b3877f0a2a 0x250c0fc81c912ee)))) (q (q (q (w 0x168457487ad08f6 0x1e8619280070f42 0x8643d08b430c35 0x279c08982ae8f43) (w 0x11ec0e48a3f991a 0x1b452bc7ad1493 0x1eb43668a8a80db 0x1e843dc806d0a36)) (q (w 0x2ba419285a10652 0x1e843dc806d0c36 0x1b619483250432 0xb841b780f505ed) (w 0x1c1a9891d0ae2 0x324426c8c4c81eb 0x1eb423d8a0311aa 0xd4c48e80ef01ea))) (q (q (w 0x19cc36187b91022 0x1c03687af1532 0x199419483250f6a 0x1b666985a10432) (w 0x346207ac5230941 0x1db2177c68b05de 0x3b5c19544a18266 0x139c486865b193e)) (q (w 0x1a2d0ca990d86 0x6943ed47a1822a 0x1c581834909d2 0x2a643dc87b11546) (w 0x16023edc06d0f46 0x22946568a5f88c2 0x198475287790776 0x60c24787c1098e))))) (q (q (q (q (w 0x454510817f0912 0xdd41a4819509d2 0x1664520832b06de 0x16843de87db0a9a) (w 0x199454c87b90586 0x1ebc03687a3009a 0x131c1a986fe898f 0x1a4430a86cd00da)) (q (w 0x217c2cc86728dff 0x185436686ff1606 0x1a37fc6910cca 0x131c33283690436) (w 0x219c2ce806d0fda 0xc9c07446ff8dfe 0x1a4437f8353000e 0x274c0a940e9898e))) (q (q (w 0x13d42c38cb10046 0x250c37681190212 0x1c1a58351117e 0x14332896706d2) (w 0xfa37fc34910c6 0x68437f47db8b32 0x213a37fc7ed0fb6 0xb0c1b786ff198e)) (q (w 0x20443f68b4310ce 0x131c026806d01d2 0x139c76d854681d3 0x1f6e1a9821a8dff) (w 0x131c0748c5b1022 0x22942a987f6914b 0x154e03680e90cca 0x137a250c4a115c5)))) (q (q (q (w 0xc9c121c3690486 0x3a43328553000e 0x154e036804d098e 0x1b402686650485) (w 0x1fba121c4c701d2 0x90c0038d9b060e 0x316c40885531482 0x90e03684c701d2)) (q (w 0x16642b481af04f9 0x171426587ef0a9a 0x19fc4b2869b1606 0x2044193800706a6) (w 0xd4c48e80ef060e 0x154c1218327000e 0x131c0748c5b1022 0x1bcc1c140e980da))) (q (q (w 0x23545158c3701fa 0x4b4571424388f6 0x4c4395427d8942 0xb0c73e44a1876e) (w 0x17dc03687a3098f 0x2d322a9c0e91842 0x3a6c3d5472b88fa 0x154c452c7b10b8e)) (q (w 0x2ba4074455381d2 0x3132535c7ad13a7 0x69c1204a71897e 0x29d631386cc8483) (w 0x1664535866506d1 0x1a53fc9d310a2 0x1fac53f8a818fb6 0x249c53fc06d13a6)))))) (q (q (q (q (q (w 0xd4c170806d0fd6 0x249c1b48006924f 0x249e53586650b3a 0x249c42c85c71231) (w 0x29fc074806d0fd6 0x300c5fd870a9233 0x43c003470b834e 0x24664e98918821f)) (q (w 0x24640268ac104f9 0x274e0ca8c6c924f 0x54c01d80391415 0x1e1c55181050f2a) (w 0x1b4098892713a6 0x3a40ce81951232 0x2a8c52087b08073 0x1c01c87a30656))) (q (q (w 0x1664371403980da 0x2b1c452891900da 0x2464074806d0f46 0x1b3466a41058072) (w 0x146c01c81050dc7 0xe648c869101d2 0x1fdc3668cd51501 0x146c03680390f72)) (q (w 0xe648c869101d2 0x1a44074851b0dc5 0x25f400341059232 0x1ee201cc039020a) (w 0x1b401c87a30aa6 0x26042fa8dd68073 0x25dc2318c53047e 0x32443958c4d0c12)))) (q (q (q (w 0x11ec05e8783022a 0x19944d887a30cf2 0x2464074869100da 0x4162a880390b3a) (w 0x62407c8c7b02f9 0x2b8c12080cf07be 0x302c63684690142 0x1e1c4bb80750262)) (q (w 0x250c3ed81f90f46 0x6542ce8919009a 0xdbc1558371033a 0x414003835301d2) (w 0x238207cc06d0072 0x308464f80750c4e 0x7e43f789770a9a 0x26c400389430fb6))) (q (q (w 0x167448c80e900da 0x29c2082c0f90072 0x182c13482eb1266 0x308407580071826) (w 0x1e8c3d887db0a9a 0x1b40268665020a 0xe42ce891901d2 0xfc428403981f2)) (q (w 0x41626387b881f3 0xe43de87a314a2 0x30842fb85990a9a 0x1b4612832b01d2) (w 0x1a243458e3e8313 0x3a4610804d0312 0x1b4612832b19ca 0x15342cc80390f7a))))) (q (q (q (q (w 0x307c1848d208313 0xcac0c485eb12e2 0xe43de806d184a 0x4120c4c5990a9a) (w 0x30842fb81890d82 0x3a43d187b10f7a 0x3a2082c03900da 0x39020c4c5f713ba)) (q (w 0x16644d782419296 0xb0c0c488410a9a 0x626219806d0cca 0x6540d389df06e9) (w 0x15344d781051c82 0x1fbc2cc84330cca 0x29b20c4c18900da 0x16c12082ab13ca))) (q (q (w 0x166450089af175e 0x6243fb88730a9a 0x182421d8433085a 0x16e082806d0cca) (w 0x21dc01f84a110a1 0xe4036805b1842 0x90a02dc10501d2 0x1cb401f885109e2)) (q (w 0xe4026806d10ee 0x87a0c4c05b020a 0xc26752824188f6 0x4121efcb431005) (w 0xc260c4805b0612 0x3c00d83690bdd 0x1b43328309103e 0x16642a6805b020a)))) (q (q (q (w 0xda41ef405b8312 0x6262cc854d0cca 0x3e4082807500b5 0x3e601c806d10ee) (w 0x11f413082f11a31 0xf9c5a186890c22 0xc246b8885c8613 0x17dc082803906d2)) (q (w 0x207c00b80e91842 0xf9c07c854d0b32 0xc26332806d00b6 0x1340c486a50485) (w 0x3a4610805b07ce 0x4141848c9f00da 0x11c405410581f2 0x1b343138569183e))) (q (q (w 0x120464f8801020a 0x15342cc8c210612 0x1b4332805b01f2 0x16e02680e90a36) (w 0x54c507847f0121 0x253c08c879f18da 0x6844268501117e 0x1c084855110ba)) (q (w 0x3a401c805b02d2 0x11ec5068a2e8123 0x16c08485510cca 0x290a048c09101f3) (w 0xda419387d30cc2 0x21c1b780070692 0xfc3f588590586 0x2445a180f90212))))))) (q (q (q (q (q (q (w 0x154403680e90cca 0x295c3dc408780b6 0x16c2a8803f1686 0x21c01c87bd00da) (w 0x16e3e886ec8073 0x3b82036c1fb11a5 0x28dc2c54087802a 0x1224247865d08fa)) (q (w 0x189c58781b48123 0x326c53c858d0922 0x1db41c281750b3a 0x19943c087610712) (w 0x20fa074ca3b0072 0x293a07cc7ed133e 0xe2c1ce80f91326 0x2b7408b847b091e))) (q (q (w 0x28ec01c83a101d2 0x66c35140e996ce 0x31a2082c7e90fee 0x4140bac1b50246) (w 0x219c5818810820b 0x19c449a810510be 0x338c5d783490b3a 0x197423d86fb062a)) (q (w 0x45c508866108e6 0x28ec01c866515ba 0x16745d7410581d2 0x3a408283890eda) (w 0x3a65b38a3b0cca 0x3a4007839f142d 0x1b458141058b32 0xb0c40882ff113e)))) (q (q (q (w 0x213c42f8867007e 0x1443187ed107e 0x1b62cc859d0072 0x5d43f589d71845) (w 0x11ec08283f100da 0x166451d803908e6 0x17c28c819280db 0x18442ca823f00c6)) (q (w 0x1a3c13083450686 0x198c1ee83e11a42 0x121c181830b073e 0x3a4007806d141e) (w 0x199433b85990b3a 0x1b608a8a0e80c7 0x41650786611819 0x18c3388175822a))) (q (q (w 0x1664074800f1476 0x18c32e806c80c7 0x18e074800f0b32 0xe7c2058a550195) (w 0x283c24780910cba 0x1e4c00781150346 0x1fb4427812300fa 0x19940748a3b0072)) (q (w 0x6e43c3406d80c6 0x32e00287f30ff6 0x3340658a09028d 0xc540ca81f304ee) (w 0x84402f83610306 0xe7c205859114aa 0x123c04886610cba 0xfc0918115141e))))) (q (q (q (q (w 0x28ec01c806d149e 0x1994074800f0032 0x17e074829d00c6 0x34642b4869f14e9) (w 0x265c2448303061a 0x1b62a686650cf2 0x2463048ea5085d 0x32e330848505c5)) (q (w 0x336247830d1415 0x1b341ae80cb0d65 0x334242877904d2 0x1964330847d0122) (w 0x1744500821100da 0x19e44cb805f0a9a 0x3a400c866500c6 0x290475280cc80bf))) (q (q (w 0x3e43698a4e80c7 0xe8451d80390716 0x11f40318473077a 0x285c074805f0776) (w 0xc343f1405f9592 0x185c23e82570912 0x1f041dd80671d4a 0x2a643ee8b670a9a)) (q (w 0x16644d38a41019a 0x32b42168c7080c7 0x1f0403182a30ba2 0x2d9c332854d0b32) (w 0x18e02f8a990fba 0x19c415180671c15 0xf7420080350cca 0x283c247865d073e)))) (q (q (q (w 0x19fc0318a99022a 0xe409c85a11022 0x3c02f851b1476 0xbfc1a6805a80cf) (w 0x19e033800680b7 0x10b42c586711989 0x1b633284290856 0xd241b8819518d5)) (q (w 0x1bc418a808700da 0x2844330865d08fa 0x19c3b68add022e 0x1c02f8a9916ce) (w 0x45c5088ce280bf 0x17c0ba806795ba 0x17e0038a3b00c6 0x213a031c01b1431))) (q (q (w 0x2aa43fb406d949e 0x9a418084bc8123 0x189c5878c1911c2 0x173c2a6859d0c16) (w 0x149c27c839a819b 0x1b40da8c0b076e 0x28ec01c819b116e 0x1dd414b40e98b3a)) (q (w 0x162c3ff842904ae 0x11c24540f98c12 0x197c32e8315141e 0x35cc491834901f2) (w 0x13a426580e91022 0x3a6332859d1476 0xbb423f8bb71a31 0x36643ff878104c2)))))) (q (q (q (q (q (w 0x1fb411e8d730c12 0x15342ce80390cca 0x308430480cc81f3 0x326c33c80e901f2) (w 0x13a451d86650b3a 0x217c60a8810819b 0xe40368d0b10ce 0x1ff42c980631452)) (q (w 0x45427084f3019a 0x17c26584e909ea 0x18a02fc0071476 0x6c442b4063803e) (w 0x28cc0b8806280db 0x11c2036c1b100da 0x3c50e817d013a 0x3a6342875c819b))) (q (q (w 0x1a07cc1fb13b5 0x6c043411786c2 0x5c62ff8846810f 0x5d614682931add) (w 0x5f623e86891869 0x5f447085eb0889 0x11fc177417d85e2 0x138c27b80628313)) (q (w 0x6d61a5816a8327 0x19da0dcc94300bd 0x4e433289971d42 0x84602f82f30072) (w 0x266417c81750369 0x215442c883d1d32 0x123c51580ef02eb 0xbcc2ad82e10ae2)))) (q (q (q (w 0x17c5a180390272 0x3bc14e8174836b 0x2dc444c865911fe 0x15c43b6804b036a) (w 0x4e4179855b05c2 0x279c02f8b430072 0x5d62a881b909ea 0x20f43f58e9d1331)) (q (w 0x197423d8ddd10b2 0xbcc2ad800f186e 0x2d0c01c813900be 0x6d45a48174836b) (w 0x66c0dc81f909ea 0x292443341758072 0x5d410886c3101e 0x17c17980390272))) (q (q (w 0x39c75241759686 0x16145158781036b 0x226c1958193058a 0x11ec2a685991482) (w 0x844361880f10be 0x17c17980390272 0x11ba0dccb430fba 0x323451f80ef1342)) (q (w 0x214423d8b4310e6 0x4e402f82f30ab6 0x84601c81b90336 0x270c130801702f9) (w 0x5e2a682a30c22 0x9a410781890eed 0x199400b860f1c8e 0x4e402f82f30ab6))))) (q (q (q (q (w 0x15345a187dd0072 0x5e2c285350b32 0x64c3b681b51455 0x5c23d889b058a) (w 0x2904610832b0b0a 0x6e4108854d0b32 0x17c17980390272 0x5e0ba8b430fba)) (q (w 0x30dc26480e50705 0x3a9452940e5890e 0xccc54384d909ca 0x1f743328ca31242) (w 0x144423d8a031532 0x189c07388e082eb 0x308407582c50ed2 0x5c3f0854d0b0a))) (q (q (w 0x17c179832b1936 0x4e4332859d0cf2 0x28a44ab40e78072 0x7243b4417d88f6) (w 0x11ec00b8a0f0202 0x39c366410182fa 0x146c00b8101193e 0x39c4bf803881cf)) (q (w 0x153c07b40e780be 0x20443e7867f02fa 0xe0a07bc175002e 0x28ac510832b058a) (w 0x248c265817d151a 0xbcc09c87cf06a6 0x17c00b88110072 0x39c0ba80f70b32)))) (q (q (q (w 0x21646cd805e81cf 0x39c00b885d1532 0x1ddc5528d9881ef 0x21442a685990a5e) (w 0x19942748a2101ee 0x3de00b80e710ba 0x5c42e897f00bd 0x39c01c80f7109e)) (q (w 0x39e0788142802f 0x1438d87cb1b39 0xb84091831f03f6 0xe463a805e81ef) (w 0xd5c6df86988073 0xb8447380f680bf 0x5e01c801681ef 0x214201cc325000d))) (q (q (w 0x245442441018a22 0x5d627c80171086 0xc9409188bf000d 0x16a45458b53107a) (w 0x5d471887ab0d8e 0x5f6660825e82eb 0xca4718865b1092 0x20f20c4c0171086)) (q (w 0x212445081b598ea 0x1c00b88431982 0xccc0da41b9864a 0x1c0dc881109ce) (w 0x1f240ba851b064a 0x2d4c456884882eb 0x97c33f80171086 0x1eaa0bac1750cb6)))))))) (q (q (q (q (q (q (w 0x22ba0bac1750312 0x2882081c3250206 0x4d4252418989d2 0xd4c49141b58906) (w 0x84619a83588373 0x59e240851502cd 0x1d8211ec9bd028d 0x3a94243423f986e)) (q (w 0x9de2798a2a8487 0x1fc414bc1790fd1 0x3cc0a2429d802e 0x125c00342a380f2) (w 0xa6c1be8b1d023e 0xcc41ba8acd1d56 0x19ac09c87f30fca 0x534753429b8336))) (q (q (w 0x27459482b50732 0x3572162c1a31562 0x318c4b242e38226 0x13a446a42ef86a6) (w 0x1a180c92b05e3 0xd4c3d043038afe 0x17e400b87f08613 0x1b92186c7f70d92)) (q (w 0x3a944a8432588ca 0x27a43fd43438bc2 0xd1623d8c9101de 0x1c23d81151921) (w 0x4246484345868a 0xd146f087ea86af 0x301c279848e86bb 0x288c4db865306d2)))) (q (q (q (w 0x1e8c46689091922 0x1e84003866b06ba 0x1a6c25483f486bb 0x27bc24f83fb0e82) (w 0xe9c1f887f30fca 0x12a44e243619a52 0x1f941ed8741023a 0x1f121ddc3f10fe6)) (q (w 0xd841dd88970882 0x1fa4694819b06a6 0x66c61680170fe2 0x288462a876086c3) (w 0xf7408484f30186 0x1ac1b087a307c2 0x1fa41c588a68187 0x30c08484f3091e))) (q (q (w 0xd843d180170fe2 0xd143fd835d0fd6 0x1e8c4bf87a08187 0x18ca1a2c7fb0212) (w 0x1e8c0988b190116 0x6540ce819b0f0e 0xd7633380170f7e 0xda2048c0910fd1)) (q (w 0x1c46683490fa6 0x199c335897d1246 0xd8646a84cb08f6 0x12ec1b4c5171815) (w 0xd741b087fa8777 0x2e1c11e4361868a 0x1d84048803b0082 0x32a43868119026a))))) (q (q (q (q (w 0xd843d183bb1906 0x30c1ae80170fd2 0xd1446a84cb13c2 0x30e17680068123) (w 0x198433c85631819 0x19c464848f0ca6 0x1c33588cd140a 0xbb62668526847b)) (q (w 0x1fc202fc64b00bd 0x2443f580171dce 0x45608a894c868b 0x1bc21aec5e70ead) (w 0x2c443114361821a 0x3444543bb8c02 0x134422782b8877b 0x19fc6da42b991da))) (q (q (w 0xae4224896c87bf 0x109c1ef88470b86 0x141444f42b9800a 0x13a44af42b98572) (w 0x77e0ef800687bf 0x1a193c327000d 0xc4c003430f861e 0x7ae0f580068627)) (q (w 0x1a188c311000d 0xc5c0034315862a 0x4460888006862f 0x1a07fc0ff000d) (w 0x42c00340fb81f6 0xc2e18580068217 0x1a191c323000d 0xc1400341e583ca)))) (q (q (q (w 0xbae1758006860b 0x1a1adc35b000d 0x7b400341e783ce 0x7be0f7800683db) (w 0xcba195c2f30655 0xbcc196432f85e6 0x7c617981f0865b 0x7da0fac2f303e9)) (q (w 0xd9400341f785e6 0xf86483800686cb 0x1a1fac7c7000d 0x256c003442794c2) (w 0x10be50f8006885b 0x1a219ca5d000d 0x2b1c003443b95a6 0x11be59880068883))) (q (q (w 0x1a241cb15000d 0x164c00344859616 0x127e5418006892f 0x1a252cc67000d) (w 0x232400344bd9872 0x132666a8006898f 0x1a26ccc99000d 0x2400344e39526)) (q (w 0x55e0ab80068013 0x1a278cced000d 0x364c00344f791f2 0x14d65e280068a33) (w 0x1a2a9c8f1000d 0xdf4003455b91b6 0x131617984c486fb 0x1a2b1c2f30e05)))))) (q (q (q (q (q (w 0x152c003427984f2 0x15fe56880068a97 0x1a2c2ca45000d 0x12c4003458b9396) (w 0x16364d880068963 0x1a2c9ca43000d 0x1f0400345958fa6 0xcf6179833c8b33)) (q (w 0x22122cecc13000d 0x10e400345a185e6 0x5a60b480068873 0x1a1dcc3b9000d) (w 0x1e2400345d199c6 0x52e179814a8bd7 0x1a2f7c2f30dcd 0xbcc4a945f58e5e))) (q (q (w 0x173e2e7800685e7 0x1a26fc4df000d 0x41400346098e16 0x32e0658006820b) (w 0x1a033c067000d 0x40c003460f9592 0x1e08a80068207 0x1d7208ac46901a5)) (q (w 0x19fc35d889f0846 0xd7c13183ce8c23 0x198e0798e6a8c2f 0x24b42e48ad51551) (w 0x172635f850309fa 0x213c76d85230a79 0x21542a885c909ea 0x21742fc86151032)))) (q (q (q (w 0x81438f45239982 0xb6c25a85090eaa 0x17ec35d8b5b122a 0x17e417088551286) (w 0x250c2ba823085b7 0xe3c55742db85b6 0x2d6c5e588ed00f2 0x13f428182e1159a)) (q (w 0x35bc15e85f90d7e 0xe3e17085f9178e 0x15d6175835b0629 0x15b22e4c47b0485) (w 0x1984182848d081a 0xd344384305872e 0x17ee08c8a76881b 0x2e02332c5f91aa5))) (q (q (w 0x9742ed4689838a 0x1c7c317876b0dba 0xb9c2258a150db6 0xc8418e8577040e) (w 0x227c5668a850c0a 0x8dc3408ade84bb 0x8044bd468f9246 0x227c4d58d548d3f)) (q (w 0x1d7c28446a38cfe 0x193435e84b30e86 0x2eec65e87c28d4b 0x14440a546d38eae) (w 0x1954189414b802e 0x51407783128dc7 0x128c4ba81191b62 0x2b4226802a8dcb))))) (q (q (q (q (w 0x1964242402b8592 0xd943d084f5138e 0x323c1a8816a815b 0x22fc10842138426) (w 0xd4c5b4421186e2 0x1b1c4898858889b 0x80c36e46e78d86 0x52407980f1100a)) (q (w 0xff42ed42038106 0xd4c34d89650bb7 0x1bc65cb88228ddb 0x2c7c21287710dd9) (w 0x66c10181c71dda 0x2d3c47641c78cfe 0xc9c37184de8407 0x214c1608daa8ddb))) (q (q (w 0x1e443f5806b002e 0x1bee00880950b66 0x6ce0d989f50f21 0x1c0e194810d0f6d) (w 0xd241a98a4b10b9 0x8d611a85c51d0e 0xb8418f8119119d 0x1cb619387b68e17)) (q (w 0x5c42982010e15 0x43439687030fd6 0x1b9c11a46fb8df6 0x214400b88530fd6) (w 0x38c46608858846b 0xca45bf801710a6 0x6ca11ac85b046a 0x38c442c8b7f021e)))) (q (q (w 0x6ce193885102ea 0x6cc193810f0209 0x41642d82350df6 0xfcc0d9c4ed10b1) (w 0x8d600b88530402 0xc9a276c4cb14f9 0x214c10082351286 0x216c08287eb002e)) (q (w 0x55c32183f4846b 0x1b0c660885c87eb 0xca42d388590cf6 0x214c08282351c62) (w 0x1e42082c85b002e 0x25f40fc819d0e42 0x216c082884f1286 0x8d6348885b07ea))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,67),(3,8117351107838545592372),(4,120960708714548),(5,77380587638373577205080233),(6,16979533911),(10,119860593524869),(11,2040039),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(21,227504470936384110036926869848439179156593069816594437),(26,140752589553869),(27,118210654445701),(28,136901614182452),(30,66498447197157976790220944),(31,139103523110999),(34,887310291930628229),(36,7231862348606625349765),(38,1335320),(39,15436669071),(43,508960090515800137),(44,122060220211335),(45,170158797780117511031084400113588541530130),(47,563017029201076269),(48,495452590437032015),(49,131956026753228),(51,120958628175924),(52,7305658333200229924999),(54,9445813953359683182737),(55,391835709717291015),(58,136903896260761),(62,22541666271249),(67,981900731069595794),(68,5839044630),(69,522459663977772105292355616913),(72,9298280527665604337704),(76,122060219932713),(81,125354325606424),(83,1121522766153736407),(86,1139542662422200372),(88,74357719601440902302318798),(94,6509895697),(96,56630687899670),(97,12013690932),(98,56631425908743),(99,8191322716869329756228),(100,7637744768020833730696),(101,8744788131264694026292),(102,594277717488728213050944028805),(108,31133566466692353886437395),(109,262472003489930288054682533909),(113,9187478466033005797508),(114,619037123143232545578948927622),(115,238708374114582547),(116,304565289740626086699383488578),(117,1085494519158989007),(122,1108003719927611502),(123,309517049565627119885565108249),(124,277332120254906591233475682343),(125,84122639949876),(127,10000425012),(128,1026944425064693846),(129,1121489226954858548),(130,1013427574171172950),(131,62128782958640),(133,84122639835188),(135,10268876852),(136,10000310324),(138,72845344589573133771571336),(139,103915527094324),(142,15089828501747556081668),(144,144295842289559089481199881114191210422294),(160,7583506449),(165,69823768085940995202687029),(166,120407261872268),(167,16779034843),(171,1031417233669251124),(174,6107619350),(175,216060074876946),(179,1126020867820282043),(180,138548733771828),(181,262474118076930293647676858374),(183,277330607474187983474303238160),(184,309519166071417308204323258414),(186,136904298537032),(188,508963389251969097),(190,1135044010395443303),(192,756683903913345044),(194,8228184702363708260488),(196,1843347),(197,4543789646985258791548578461524104),(200,1116971880478351369),(201,139104328851662),(217,1080981565226008614),(218,135254830145683),(219,2150098844208105591415719610859524),(220,8389361717),(221,549492486155345988),(225,139103657795686),(227,170159794802600684415802297804855145996313),(228,127008023134343),(231,454917443333464069),(232,1012666085185398941849200246788),(233,17614319682943736301792859883428847636),(234,486444291670253573),(236,10773132750418941878276),(237,120409141018772),(238,88255274414892394825711620),(239,95119098552372),(242,92919806599220),(243,125905424130100),(245,101166680678452),(246,125905692565556),(247,125905155432500),(248,774711505958502453),(249,1026915284316102788),(250,1026913085091250229),(251,1026915284114505781),(254,508966138433347621),(257,20272877111325525395355467232955432992),(260,10847144907794660253702),(264,4575269937132190564374),(265,144296673259828550656315061170883338059782),(266,563003284902903825),(267,1787976885251268612),(269,4026966057),(270,4612190479866615316540),(271,14094467225),(272,328785314934104086),(276,17614360195764927892965315670062587908),(277,262474119663534943666920865832),(278,508963389520404553),(279,1955571067137462280200),(280,7584145478),(281,8191075029339883053191),(282,42706337992349752667087021556978614358),(283,8389492796),(286,75263749595091958298476584),(287,8117513240722726240296),(288,14430011545),(289,1031445275578351822),(292,596749969941091719748711989381),(295,9150233644883486949449),(298,1806001728584532012),(300,463924642991120452),(301,918837137985609860),(302,2535578531065593306040900746682390),(303,138555177050236),(305,8389255239),(306,123709488152729),(307,14765670553),(308,102266259734690),(314,4094009376),(315,14430085316),(316,1062975421308510260),(318,72544072572557129944342660),(321,16107004001),(323,138554371768461),(328,3355828239),(330,60476293955598),(331,6198614972155661312040),(332,8264650308411399602263),(333,9334809172561394728985),(334,9187235215573672189992),(336,3726571094802340061209),(337,328791911534084101),(338,1252047978764632082),(339,16040583354),(340,15052975561944064507982),(343,80273342496881),(344,53332488609865),(346,1031445275376517253),(348,4612194973018936000553),(349,67627347927078),(351,32038969464751920242696214),(354,968387179515617413),(364,328789163828871193),(365,64681700777466863154700341),(366,9076811512392852275335),(369,92368977051688),(370,29139474259987),(373,12550823988),(374,563003286044237856),(375,68726724927524),(376,15101255828),(377,8523359615945275932725),(381,60480052338695),(383,328789163828887577),(384,8302003199458428370984),(385,15101255732),(386,69219342024600676442734644),(387,68727060471849),(388,10000244797),(389,103916265185332),(390,9482761492945477427240),(391,846777896962129972),(392,846777896961998900),(393,828760198978109492),(394,846774597487591476),(395,846777896022474804),(396,16106971203),(401,101716168220724),(402,1139543211977195725),(403,136901614051380),(405,101716101103669),(406,136351858360373),(407,136351858229301),(409,1121518367771648162),(410,4094124054),(411,4464589503479815667737),(412,4027015194),(413,55528894382125),(414,623988277988702335302102024245),(415,887265758219247657),(416,999894785526513806),(417,9335137995816192131278),(418,1135044006570106920),(419,968361891083747464),(427,14094540953),(428,37480611392548597437677612),(429,12685107252),(430,1139543211977056444),(431,8389271631),(432,123708816695429),(433,56631359103049),(434,16980090932),(436,8228229759804418359336),(441,125351506649129),(444,80273342496835),(445,9076798001593970188423),(446,16980049972),(448,1108009218089869447),(449,887298196832829572),(450,896305396087570564),(451,950348591616016516),(452,124804368744580),(455,279806489213181898284958392345),(457,436889300592959505),(458,11953940559863398596612),(461,136904097587398),(463,125358017388676),(471,68727664844845),(472,2292174757518692216020673917165634),(473,11953940563712092479558),(474,12027736550504854511622),(476,139102650925108),(477,67077793251375),(478,68177841971287),(479,8389484597),(480,74357424422003927749869702),(481,436891499951816712),(482,153825243944818340660871594896876508332036),(489,101165808427158),(491,277331515939669825596911108140),(492,3726683708984293662752),(493,15053020595190753755202),(495,9298276029567159885984),(496,9445854497302006538292),(497,108097937136992260),(498,932334193106534532),(500,8389492795),(501,986377388634980484),(502,4612185974616713928748),(503,119860593524899),(505,1121528813736173752),(509,67625804152854),(513,1153045214564819104),(515,37782843005095835620360252),(518,1842040974185308206),(520,8892344075504718184593),(521,1139543212245655721),(525,756672915240050728),(527,2535563672762512247592843668373550),(528,4058707082415199346758),(530,1842030525603495980),(531,118210654576692),(534,1139514621251829812),(535,6789203547829985910836),(537,1022418281489924148),(538,68727664648261),(540,123709756219444),(541,16980262964),(544,14429610036),(546,981902380337037398),(549,68724644716614),(550,995413171164913717),(553,828746454008995975),(554,10939768893),(555,139104328908852),(556,68725651120160),(567,120960709066804),(570,139103590449315),(572,1751949738842415122),(577,74960337548573631176671284),(578,8412706204990915739700),(585,68727060684848),(587,15302025268),(588,67103315809224227145515142),(591,828760199649312820),(592,127008023109785),(593,122060220711062),(594,8449455555407921709108),(596,14647043593583743614985),(599,56630956449865),(600,574474001811953883017538248756),(604,59544983668844934791356424),(606,7268863942936511954996),(607,8892371100950639263949),(608,309519165886895822622431756320),(609,4990005140187388196255666880643097),(610,1139537705760907317),(611,120960373170228),(612,1153058408234164276),(616,20771479608896829021816516559608692782),(617,191323345518685),(619,68177841807427),(620,1139534415212519476),(622,137454054760658),(623,1153058410314539060),(625,828760199313530932),(630,1153045206041075745),(632,1121523861571182644),(635,17181941812),(637,15100747845),(639,436896997912944648),(646,68725651234869),(652,990907379896852532),(657,633889981814892170360285372441),(658,120956547833989),(663,15369732229),(664,140752589643936),(666,72846230123373860127670324),(667,123705327009928),(669,127558851682329),(677,9445872508950931791924),(679,1826938),(681,103366442246196),(684,68722496970784),(685,1112492474402766900),(686,5030631862141673035567899817091089),(689,9334737104521325355032),(698,102815344263220),(700,7382818857),(701,98531513046213137300832328),(702,126457864577158),(703,77380587593326032367927348),(704,123709957996689),(705,12349366324),(706,828760198239199284),(707,120958896832659),(708,9150233644884560412697),(709,118210654085172),(710,1121523864993734708),(711,1071984270166769830),(713,846777896962039860),(714,8597128597636841111604),(716,594281345004146868788713799732),(718,8892375604550803234868),(720,76171182140351087295758389),(727,9335174029560946368727),(728,62129319895063),(729,7895895594564756512854),(732,122060555886739),(734,61029808136214),(735,76473413554717402019922068),(736,55528894341140),(737,7584178217),(740,1031445275578392782),(741,9445872513349783945436),(742,4612235519709502054433),(743,1085494519158644788),(744,950360687451996212),(746,14094114909),(748,37480832969673354212917292),(749,13429734148748914434092),(750,13429788193594314162220),(751,101165808427144),(757,138546787024920),(759,74959304463343812181368885),(760,1121520012541624372),(761,1135039063399170220),(762,103365100068916),(765,135255031472151),(771,13503521126143398363182),(772,8855265901834593771572),(775,14765670452),(776,37782843005095836157313090),(777,596759340739570269703627743372),(779,68724778934280),(780,68726322380853),(781,9298280511169976664088),(782,37480722203630075017445425),(784,508967235126427693),(789,139102650925077),(791,68726725271643),(792,47833655091207),(793,609136020496080732015968829588),(801,7895967656007152246870),(803,8389533756),(813,139104932864184),(817,238718270792998917),(818,7584145430),(822,1013430876867526816),(823,14499438108649850052614),(826,108099036849946628),(832,68725852823612),(833,9076834030390988685449),(836,90716622331972),(839,37782843005098584399429692),(841,2435204417556077133828),(842,1153045214095057056),(846,563000534513369133),(847,56630687637529),(848,563000534983155732),(849,37782842964555741587259438),(850,36875853492477485363118098),(851,15089733919008555704326),(852,216195324652363781),(855,22542538678277),(859,101165338624136),(860,29139205824517),(872,1751936540138848260),(873,1139543211977138364),(874,1769950938648330244),(875,1787965337157812228),(876,62128916865049),(877,1751958533056086060),(878,1823994134176776196),(879,3318039),(880,1842008532686258180),(881,1112490274037334068),(882,4503227306076180759024732161122312),(884,3350793),(885,3350799),(886,9445854452216728027188),(887,139102583201864),(888,551278205749530051448163509318700694339616),(889,1040449725516685447),(891,3252503),(892,26391030702085),(894,463910896545333273),(895,9445872508401713160352),(896,262472304688200871703444914192),(898,3350817),(900,3252517),(901,8301723965285273608230),(902,1121522765952377038),(904,16107348102),(905,563005482785480745),(906,1080932088410931287),(907,1769972931565568044),(908,4169441578504891342870),(909,1783483730447679532),(910,14499618272979467206722),(911,1819512527466643500),(915,1117014218254172280),(916,7181320242),(917,1794196),(920,3318085),(923,3252551),(924,14832607357),(925,34156249905595844747378692),(926,14794766178158820032578),(927,262470492037476332792856256544),(930,1801492083522560018),(931,1837518131762454546),(932,152458630924802334858062705820768063848457),(933,123709756670112),(934,3318097),(935,224307217989731),(936,127008694263961),(937,3318109),(938,3318111),(940,128107198849172),(941,80273342496875),(942,262472306053458114634320543810),(944,756685010740740136),(945,1026900988382969956),(946,990887036851585172),(947,1040453574143000708),(948,1134987379439861884),(950,131951194325124),(951,47830433603591),(954,1135037413527888044),(955,963850593599782998),(957,68723033874452),(958,1035908187637710950),(959,684627416702812184),(960,1008886589873487968),(962,140754468872411),(965,1139537163924217958),(966,80273342496840),(972,29140078370836),(976,1220660),(978,1139533865389334624),(979,563005483322351657),(980,127008962273404),(993,139103322169540),(1002,1121520017173307554),(1003,1139536064412590180),(1004,7584145467),(1005,8389042217),(1006,1966243),(1011,60480052568111),(1018,7584071727),(1026,1819512527131058208),(1027,262463237560063796651325702148),(1028,671089675691434009),(1030,563009331076177940),(1032,138555176222816),(1033,8117414157132810469489),(1035,8449491560009442959410),(1037,76473708756679523212951740),(1040,4990022472863264430258459691393032),(1042,137455464013987),(1043,1117012568181407864),(1044,53330340814865),(1045,2474706541639984282934696663859250),(1046,56630687899673),(1047,1139548160517578940),(1049,139102583545977),(1051,1116972980930379896),(1053,9445872508401713160340),(1059,309519165997544756919495245870),(1074,7584145449),(1079,9335020828548131004441),(1085,68723436593188),(1092,508963388580765721),(1094,3800421132488487018521),(1098,9445818456959444811921),(1100,139105000063164),(1102,72543961396635150991302697),(1103,1024094),(1105,1153060607929049303),(1108,7584096335),(1109,1071984270166614182),(1110,8188207207),(1112,40133852315665),(1113,17593863946245),(1114,9076838533990616522902),(1116,10133848102),(1117,16846127252),(1118,1153060608667254932),(1119,434198),(1120,84122774044758),(1121,1153060609405583580),(1122,1013411081497002120),(1123,463924093771915289),(1125,936832844864536709),(1128,9298280541413258748088),(1129,309517049860838085356178350126),(1130,14765711508),(1131,89618587066393),(1132,855768601864618126),(1134,77380587593330983257620649),(1135,828746454143238280),(1136,8707908163813708087502),(1137,8523427206779433664659),(1138,3557064724),(1140,1116976830227611700),(1141,9445872508951536042172),(1142,262470492037476332793191841836),(1143,140754200223928),(1145,932334193576419462),(1146,8412152194057900466201),(1147,16980386011),(1149,7896039713597162946600),(1150,1013431426019033128),(1151,16980263060),(1152,53332488675360),(1153,9335043388883439091857),(1154,68727060930641),(1157,1010196854899879905402200621122),(1158,1139547611030364308),(1159,3800484196624749502471),(1160,2535581008456939957900914641616937),(1162,7584145502),(1163,6308945942),(1165,594278926303732231058777817224),(1166,4026966036),(1167,7583637536),(1168,135254830145686),(1169,8389361724),(1170,8302025743298712887456),(1172,828755250907390085),(1175,7895715417587332726809),(1176,62128917020689),(1179,53332153090118),(1180,508960090515644448),(1181,7583793193),(1182,68727664771125),(1183,32987026743317),(1184,2271904730338006202848682145497134),(1185,434214),(1186,436900845800652817),(1187,770099),(1188,770086),(1191,53332622778385),(1192,1085497268072390852),(1194,3154378774),(1196,76171182117838041390874820),(1198,6912925737),(1199,76171477234214174658781344),(1200,1117010915222388856),(1201,109406776270916),(1202,68727664902197),(1203,712723),(1204,4026966052),(1205,436892599463739424),(1206,62129655382057),(1207,16980336855),(1209,139100905914530),(1211,8892375605649576943782),(1212,74357719601440902302081201),(1214,8389042208),(1215,68725986730009),(1217,15101255888),(1218,62126433837088),(1219,436899746289025041),(1220,463918595274252313),(1221,563003284903239712),(1222,32040076422542922690969666),(1223,846779545021481100),(1224,3557081110),(1226,68727664943149),(1228,328785314934104084),(1229,83015275585544),(1230,32040076422542923093606466),(1231,328801260268757017),(1233,7895855029177056305177),(1234,98530332314965985013850118),(1236,508960089106333764),(1237,8389607469),(1238,68726255394893),(1241,1139547610292166804),(1242,3726571094801937383449),(1244,508960090045882393),(1245,1139547610292166844),(1246,756683907134595081),(1247,77380587552798587014054061),(1248,40134322102279),(1251,76473782543651417588236436),(1252,67077122302031),(1254,9445818460808271995045),(1255,14093623317),(1256,508960090515644441),(1258,1044961022799282309),(1260,1108003719121936531),(1261,33854018585804027250196524),(1263,92368641335345),(1264,14430011540),(1265,1121531562716111001),(1267,2072723),(1268,8389042196),(1269,1153058409375146137),(1270,101165338640532),(1272,74962256284648831390654481),(1273,671076479404343321),(1275,15905824828),(1276,75318694191126),(1277,6912647209),(1278,8892267488468502978696),(1279,508963389050642505),(1281,1040455223410835663),(1283,135254360244374),(1287,125358419640452),(1288,14765301893),(1289,135254628819094),(1290,33551491928950896100589612),(1293,68726724976693),(1296,1802387),(1298,1121528813736173783),(1299,8389509214),(1301,14765711556),(1302,9445818456958974943392),(1303,125358420115604),(1304,2150187988283678258519415934222375),(1306,563017031214735420),(1308,828750302635278469),(1310,1112490273768939653),(1315,508946894630821896),(1318,1842030525804879918),(1322,9076843046387410083975),(1324,68727060881502),(1325,67077793480751),(1327,123709957988497),(1329,8389492828),(1330,8892371100950437871782),(1331,1031446924845834437),(1332,508963387641036817),(1335,77681785940469776760602760),(1337,8117414159882596286597),(1341,139103322128532),(1346,1024110),(1348,1139548709736685772),(1349,140754200363223),(1350,136904768676024),(1352,7584096273),(1354,9445818456959444811983),(1357,2150148367250544283765036835766278),(1358,140754468831420),(1359,140754468438139),(1361,563012082606710825),(1364,508960090381426713),(1366,15101214916),(1367,508960089106317320),(1369,1787965337627713540),(1370,62129320009769),(1371,794715),(1373,16980263108),(1375,9335115471767049961634),(1376,1826941),(1377,141303889002621),(1378,968371786755506323),(1382,204819),(1386,37480611536681379444654146),(1389,1153054010859167904),(1394,1117015317564457080),(1395,74962477582580656228188280),(1396,8389402711),(1397,62129320009798),(1402,7584178256),(1403,108312969494662),(1404,7315234848),(1405,563012082741321808),(1406,563012082607079492),(1407,138003609215111),(1409,68727060865084),(1411,14765670421),(1412,8412706209939791806612),(1415,129757943210147),(1416,8187682863),(1419,307042983687519092713074475052),(1420,1121522765482082451),(1421,307042983687532610109160570929),(1422,401455),(1423,8389091360),(1424,16107003945),(1426,6912786473),(1427,1108009218089869462),(1428,120960709066900),(1429,2435204416456364179460),(1430,8389361723),(1431,56631627210784),(1435,9187564039927511089359),(1437,463924644199129120),(1438,7583793197),(1439,59380540940356),(1440,55531578957860),(1442,770107),(1443,1031446924644434117),(1444,1548320),(1445,238713322386694149),(1447,67076719501344),(1448,118207567093831),(1451,22542136057863),(1452,8188076111),(1453,901179),(1456,1085494518219399313),(1458,15101100185),(1461,549493036985049138),(1462,360328106927792153),(1463,887253111956381721),(1464,130307430326404),(1466,6912548886),(1467,262471701406026817888745537580),(1468,123707407483033),(1470,1153060607593316540),(1472,56631627382820),(1474,77380587629366377950445736),(1475,1085481319381696648),(1476,1135026966690889852),(1477,108306794856456),(1480,125909182554260),(1483,14942340134597927993410),(1485,436900846203641888),(1487,14832083052),(1488,14429618269),(1489,14429167637),(1500,8486502191235196960902),(1501,139103322169477),(1503,8117490733720645304465),(1505,8892267488468502978700),(1507,6912622639),(1509,17614360195764927892965315670062546948),(1514,9150566960191495512184),(1515,8389533741),(1516,62129789599789),(1518,77380587498711402630520873),(1521,1139547610023649464),(1525,139103322013844),(1526,9445872513900143747292),(1532,1153054010859290831),(1534,1139547611097391288),(1535,9076834030390988685446),(1536,55528894308372),(1537,101165338599559),(1538,7932928701997742358663),(1540,828750302635262087),(1541,981897982156013608),(1543,120960977502356),(1546,68727060865116),(1548,1085497268072390820),(1550,6789122479188201316485),(1555,508967237274173517),(1557,508946894630887441),(1558,563003285842878496),(1563,14765670533),(1565,53327991848980),(1567,463926291520200745),(1569,32989308690452),(1570,8187830325),(1572,1153045214564941977),(1573,138554573168781),(1574,981897982155882520),(1577,1108003719927685270),(1582,1013431976714698897),(1584,76473450434700800018350225),(1591,53881573187643),(1593,123709957996749),(1594,5838905369),(1595,7584145475),(1597,14832083004),(1598,130298906689572),(1601,136904097587350),(1602,72846082459332233862955144),(1603,125908510998661),(1606,16980304020),(1607,247607957346947703477079523334),(1608,14094540948),(1611,2751725585),(1618,1108007568553951367),(1619,122060220784775),(1620,136904097587335),(1624,16980263065),(1625,72846340682231216505757705),(1626,1135039063399170237),(1627,9076838537839242788999),(1628,1121531563320606945),(1632,8389533799),(1633,9335137996365948010660),(1634,140752589668572),(1635,16980304025),(1636,1819512527668027438),(1639,1108007568822427783),(1643,62129789599785),(1645,8892253978219376681096),(1646,14765711513),(1648,56631359103017),(1660,563012082606833700),(1662,140754468945981),(1663,138003474841748),(1667,1153045214430617760),(1668,262463237744553761983627837444),(1671,6494042131851214160008),(1674,139103322169492),(1675,139103322169365),(1678,454892702778163205),(1679,77379554490089513927573649),(1680,1153060606586691772),(1683,47833453633555),(1684,463918595274121235),(1685,4094124070),(1686,6912614447),(1690,66496380738436621734060102),(1691,47830433693704),(1694,463918595878494230),(1695,5838782483),(1696,1008890439305035872),(1697,360328103773405189),(1698,1139548160517742780),(1700,62127776063527),(1702,68727664771117),(1705,901142),(1706,262472003526792244406432153644),(1707,1085469776657326242),(1709,1139547611097530583),(1711,252559716987521837668862312452),(1712,95669055668379),(1714,8412679160296561352741),(1715,1134986279256858705),(1718,7382687823),(1719,508967237542551600),(1720,7382769751),(1721,1008926177124515936),(1723,1139532215585275928),(1726,1153060608667254963),(1728,8191322730618124664967),(1729,32040076413534073967444034),(1730,67077793480783),(1732,9445872508950931685538),(1735,13503521126143398363185),(1736,1067476821644779680),(1738,454892702644117512),(1739,1819516378978623520),(1740,9076870068535266394247),(1742,391853302507315220),(1743,1368114),(1744,8389042212),(1745,279807395833728110513388732462),(1746,828750302635253896),(1747,130298906443812),(1748,9298172442926566744188),(1749,56628070391816),(1750,56631157776457),(1751,328780366661976081),(1752,56628405936150),(1753,7583686688),(1754,8188207151),(1755,968375085693083795),(1756,109408991109221),(1761,8389533749),(1764,8187772975),(1765,7584186415),(1766,31133308248328310979248172),(1768,270245116311126022),(1769,88255274419400942389723140),(1773,10773132750418941878293),(1775,5839044633),(1776,6510272537),(1780,6509953049),(1782,680100174420844585),(1784,1116976830361927800),(1785,74357830281905344559308966),(1786,53332488560657),(1787,47830903496724),(1789,1117016417612955768),(1790,9335137992517053178016),(1793,9335137994716478775460),(1794,9445872502353861918882),(1799,1139547611097530552),(1800,1139547611097014425),(1804,3006759),(1805,2292164849161604518157858751168516),(1806,433309843793433652415088869380),(1809,1044962114592628775),(1811,508963388580765718),(1812,76171182140351089174904980),(1813,1121531562514907305),(1814,74962293160180313788874872),(1819,127558851764311),(1829,40133852299281),(1830,262463237855265752722788368388),(1832,433311053604868139712348897324),(1833,1153060609606852813),(1834,138004280434854),(1837,3557154857),(1839,436889298781020180),(1840,9445872502354197463202),(1844,2056286),(1847,1237045),(1849,1139547611433074913),(1851,1139532215585407016),(1858,1139536614974398628),(1859,55529364168745),(1860,328791912003870725),(1862,76473782489603824617488516),(1863,1000287592003346619396503273478),(1864,125358352932996),(1865,29140078297108),(1873,40134926172177),(1874,125908712800453),(1876,633901773527669423098173751441),(1877,6510051353),(1882,139104395993248),(1883,139104395993241),(1885,83572883357720),(1886,1139543212379906212),(1894,1139543211976630417),(1895,950316152532951113),(1898,9076838540037728886919),(1901,9445872508401713160401),(1903,9445872513350387933409),(1908,74357719601440902302130351),(1910,3154452512),(1911,69519433242808384733388840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2691715 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xca411a86510cf1 0x278a11ac85b0b52 0x283a1fac85b0b52 0x194c0d081091252) (w 0x414366823507ea 0x8d6348885b0652 0x330442c85a913d5 0xfd642d801710a6)) (q (w 0x1b9e37686530eb1 0x1dda11ac23507e9 0x300c6d2815b021a 0x35ba1fac097034e) (w 0xfd43c842c7858e 0x17e4082884f058e 0x217470888590652 0x8d442d801710a6))) (q (q (w 0x17e466b4235907a 0x27ec42942c7889e 0x8d43f5885b002e 0x28e416f88b887eb) (w 0xfd419381a1085e 0x5c42987eb0402 0xf4a217c23510b6 0xc9c0d0842f1182)) (q (w 0x250a1fac85b07ea 0x3a8c3c8442f8526 0x7bc3bb8453107a 0x43c18b8553038a) (w 0x213c41487908ddb 0x43c0aa81a9034e 0x7bc46086ed0692 0x132c4c3884e8df7)))) (q (q (q (w 0x55424481950352 0x23043bb84530f22 0x248c42e4703907a 0x9e428c86ab0996) (w 0xc4c0618703073a 0xd2437d84330ba2 0x17ca376c10f0dda 0x146429a82850d56)) (q (w 0xc142e8839d04f2 0xa160f384330626 0x190c14288c111bd 0x1bb43f584a502ae) (w 0xba40944157821e 0x2c9418d832100a6 0x1c6c4ed86f70402 0x286c0e685da850b))) (q (q (w 0x2142128c25110f6 0x13a443543059d0e 0x139c3d244a586a6 0x11fc23e80868a33) (w 0x14d61a9880c810f 0x14ea2edc7a10629 0x2b6c60546ab8b2e 0x2314196810e8ddb)) (q (w 0x4c418080591b02 0x16633581a90a22 0x50c0c081950821 0xc0608c847b160e) (w 0xc02208c45f1305 0x1e8c288841111fa 0x10fc62e430180b2 0xf341e489bd0823))))) (q (q (q (q (w 0x13a43f484870716 0x1e8c23d84a30742 0xc06288830100b2 0x121c072838b018d) (w 0xb8a063c47b0c9e 0x119c03180c7194a 0x6040ca866d087e 0x1fa423d87bf0286)) (q (w 0x31e28880ef11fa 0x30ac1e484110f0d 0x128c1d084870716 0x11ec28880c70232) (w 0x1e8c47e87f70fd2 0x23f4244830100b2 0x297c3c340c788f6 0x1fa402c87a31c96))) (q (q (w 0xbc407780c70a1e 0x144c0d2895e80b3 0x1fac006866b09d2 0x14c437640c780b2) (w 0x11942a78c7281cb 0x106c33f80c71816 0x1e8a0c0c0590fd6 0x1e1c07781091c96)) (q (w 0x1d2c235872b0fd2 0x12220c0c1a50302 0xb8e2478401010e 0x14c2180c8fd0212) (w 0x119c0d580630d92 0xb8c0778e4b0f0e 0x3433583010f46 0x1fa40c080c711fa)))) (q (q (q (w 0x1e82171c0590fd6 0x106c0778309123a 0x151a180c0590fd6 0x1e1c0d883098d92) (w 0xc04247838b1856 0x31c47e800d0cd6 0x1fac3f481810fee 0xc220d8c2e300b2)) (q (w 0x19ac0d887a3035e 0x60406388fd001a 0x16617180590fd6 0x1643f68ae90835) (w 0x9bc58f8202818f 0x37241bb84cf099a 0xd4c49189650336 0x13f417641818cfe))) (q (q (w 0x80e28a83688363 0x1fb43f287f30301 0x4245d0426f80b2 0x31c3f5826f0f46) (w 0x2bda137c67f127a 0x1af427c8d810882 0x19fc4918349062a 0x4c43f542e38caa)) (q (w 0x6841714301818e 0x1cac605830118a6 0x43c64885d5084e 0x9bc06387eb08f6) (w 0xc062798bbe85c7 0xdc4134828b0819 0x60c1ed816304fe 0x6c426584cf02fe)))))) (q (q (q (q (q (w 0x23b45888de88613 0x298c2958d4d07ee 0x19fc58f81b10612 0x66c3f287bf0fe6) (w 0x1643f6866b0906 0x9bc3d082e30f46 0x66c5a48c0b082a 0x1643f682e30f46)) (q (w 0xda61c987868613 0xddc05b82ab019e 0x12143b080070692 0xe5c1cc840b0802) (w 0x13cc23787e90716 0x66c23d87bf0612 0x1643f682e30f46 0x31c3f5826f0882))) (q (q (w 0x1fa41c58392816f 0x1fac02c87ed08de 0x11443f440cf818e 0x1e1c06784cb0a56) (w 0x66c13780b70346 0x1643f682e30f46 0x1641b487ec816f 0x4dc11940cf8fd2)) (q (w 0x33c0d182c50ec2 0x14540b28c0f0716 0x110405b83e709c2 0xb8c3d180c70fd6) (w 0x1fb205bc26f0f42 0x331c3d180590536 0x31c3f580b70ff6 0x4d473b823e80b3)))) (q (q (q (w 0xe6c2538517026e 0x1643fc866708f6 0x5c57587f0816f 0x1b0473486ac818f) (w 0x10243f780c70fee 0x80c73b84871d4a 0x11ec27c85150a2e 0x1643fc80b70742)) (q (w 0x2dc27a8332816f 0x2de02c87f90f7e 0x2443f687bf0fa9 0x144405b80590ff2) (w 0x1fe405b80910fda 0x13a4307409180b2 0x31e087823c816f 0xe9c243838b0795))) (q (q (w 0x1fa43d189bd010e 0x6a40d5843f08ca 0x1fc459b85410a7a 0x1b1c04887eb002e) (w 0x31ec043c0590ff2 0x34f2067c6470fee 0x11cc3d187e90246 0xd4c274860f018e)) (q (w 0x1fac00b87f1019e 0x31e02c87f90122 0x277c3c38a690fd1 0x21c2a087f70356) (w 0x31c12f86c309ce 0x1643fc80170fe2 0x31e5c2803e810f 0x1fac02c829d0ff1))))) (q (q (q (q (w 0x33e04387ed0122 0x1fac06780c70fed 0x1fb41a284f50122 0x31e02c87f9010e) (w 0x31c36082970fed 0x2443f580170fe2 0x1fe404387ed068a 0x5c777408780b2)) (q (w 0x21c27c80590ff2 0x31e04887eb0fd2 0x39dc21584370c69 0x21c2d185e1170a) (w 0x1fe406387f70d82 0x2443f5803f00b2 0x144c0d280e48123 0x5c3f88a590fee))) (q (q (w 0x1fb43fd808709f2 0x1643fc8091068a 0x1b1c1868a26818f 0x13e41a287ed018e) (w 0x1fe404887fb010e 0xd2c621405980b2 0x2463608b84810f 0xaea063c26b12d1)) (q (w 0x33e2fc83bb1a92 0x15ea072c27506e1 0x1aec38b86410e6a 0x5c053413596b6) (w 0x80e3028a84814f 0x8ce4a18051117d 0xc5211ec5131a3d 0x131a11fc1c1037a)))) (q (q (q (w 0x9be19185930cc2 0x1e44056c1ab0159 0x9d642c87ad0282 0x48c45880ad0f39) (w 0x9bc13a800d0f76 0x13dc36286c309ce 0x27fc3dc40ad86ca 0x158a137cdf709f2)) (q (w 0x14f40ca826f1bee 0x20ec76d86ff01de 0x196c19485cb0b52 0x21fa137c4e70d86) (w 0x146c44784c5045a 0x119401a427590ea 0x1b143c28bf9104e 0xd6137827509ce))) (q (q (w 0x172c2d4852310b1 0x1eb400b86c310a6 0xd4428823510b6 0x2f2a01ac0ad09ce) (w 0x75c56686a50d0e 0x146c0028b8104b2 0x2f1c2a488550676 0x332449f423585c2)) (q (w 0x22fc56686dd1d1e 0xe44137c855000a 0x15240628bc7046a 0x196447f40c585c2) (w 0xbe41a481091132 0x16ac12342358b8a 0x11fc36282ab0c86 0x139c53d88bd06de))))))) (q (q (q (q (q (q (w 0xc6c17a81f90cd6 0x17140e2823501de 0x1eb427d8b3f1702 0x2b41708571018a) (w 0x1aca062c0350fae 0x8d61a482f51b4e 0x357a13ac23302d5 0xdbc14682978466)) (q (w 0x35445f429b800a 0xa740eb829a853b 0x190c385823512d2 0x139c53d865908fe) (w 0x1eb427d821901de 0x122475a85be83af 0xd240d784ef0212 0x1eb40eb82f9046b))) (q (q (w 0xd43eb80ad05c2 0x372c42c41d7818a 0x1acc35885c50d8a 0x5ac21786bb0cfa) (w 0xd2c27789430466 0x2154170833b0692 0xa34119826e8537 0xbe4079894306de)) (q (w 0x86406281d70536 0x2b401a87d705c2 0x2a2201ac035001a 0x139c5be86b11a42) (w 0x10245fc8444815b 0xc2c3c28beb117a 0x172c056832b0b5a 0x216c00b86c30cb6)))) (q (q (q (w 0x31601a84e7007e 0xd4062803f0209 0x21647668790818b 0xdba082c2c30582) (w 0x1640068105046a 0xdf2082c0c5006a 0x18ea0ebc0831b2a 0x1afc22285f70bce)) (q (w 0x318447b8dfd09f2 0x1e4436281ab08d6 0xaac16182c110b2 0x1f5c3d684e703ae) (w 0x19ac082833100b2 0xd401f8035018a 0x75e04b803e820b 0x20da11acb4b100d))) (q (q (w 0x9be02c8093011a 0x157214dc1130589 0x108215dc2190cd6 0xb161af86030a0e) (w 0x1eba171c6cf09ed 0x273c34d42f58606 0xc360b08ac48613 0xcee08d811f0da1)) (q (w 0x6ce00b81b310a5 0xd1633580c51079 0x8641a284e70121 0x5d420980348123) (w 0x23d201ac09100b2 0x168c01a884f060a 0x24633583f50f5a 0x2441a48c7d0d69))))) (q (q (q (q (w 0x23d42a48d6509ea 0x5c42985a310a2 0x86401a884f0d82 0x24633583f50f5a) (w 0xfd4360832b0cf5 0xd1610c80910cd6 0x17842b486510ce5 0x19ac1fa87ad11ea)) (q (w 0x1b041a28035109e 0x1bf441e40918122 0x5c4298091038a 0x24633583f50f5a) (w 0x33fa1a2c6c109ed 0x27340fb8043008e 0xd2422688eb0d62 0x1642d486c1002e))) (q (q (w 0xd144b483450122 0x2c46e4043838a 0x82c3bb400b97da 0x19546ab84e3048a) (w 0xf84081854b0afe 0x16a436087cd0072 0xfd475587ac8207 0x7de01a884f0cd6)) (q (w 0x1c6c36e8ab301cd 0xd446c4828b1992 0x27040fb8e890696 0x10c27a8103107a) (w 0x1b043e6881910aa 0x16401a884f0336 0x19ac1fa87ad0122 0x214c10081b2806b)))) (q (q (q (w 0x10e02c8035002e 0x246021803906f9 0x206442a838f1079 0xd442c801710a6) (w 0x19ac1fa87ad0122 0x213c16d817481cf 0xd442c804301ce 0xd6048801710a6)) (q (w 0x3adc0d589a30f59 0x1b1427388eb0692 0x246082883c8087 0x2c02c80431d69) (w 0x2e36284e70122 0x3ad4209804300b1 0x103458883748087 0x8540d883db06e2))) (q (q (w 0x162073c67f033a 0x197c1884103849a 0x6ce0f380588363 0x3ee07d80c30625) (w 0x34d20f3ce2b00b1 0x1620fbc50706be 0x4b458c408f811e 0xc2448e4215802e)) (q (w 0xb6e5188942849b 0xc2628b85151ae5 0x1aec1afc42313b5 0xe66322894706d3) (w 0xe6e6f483f701d1 0x19d21e4c44f15f5 0xf8611983cb805e 0x1e4a1f3c01710a5)))))) (q (q (q (q (q (w 0x1eba200c7830336 0x1422205c197033a 0x10d459f43d587aa 0x180c20f44118ba6) (w 0x19fc35d889f0c0a 0x206c16a82888827 0x58407f817e8837 0x7de1d181f681ff)) (q (w 0x150c265890514c5 0xfba1d1c195087e 0x23d21f7c50b0a1e 0xcc4372441f987e) (w 0x2bdc02c839707de 0x115411b43ef8272 0xe0c58784218b8a 0x1db421bccc30ed2))) (q (q (w 0xfba222caf70712 0x1df41c5899f0742 0x1342d280590106 0x28941c184450b2e) (w 0x260a1f7c78d0eda 0xfbe1f784459d22 0x1a3a226c00d0189 0x146c22a889f0a0e)) (q (w 0x1df4446805888e7 0x1d6c2394483809a 0x1e34226876906f2 0xe0c1f78777072e) (w 0x11ce446877c889b 0x1db42d285970905 0xe7a241c3830716 0x10843b4444d889a)))) (q (q (q (w 0x1db42d18cc3161e 0x11341c18af70712 0x120c4fb8b0e8843 0x1e34006876908aa) (w 0x10843ef44838706 0xe0c1f787770906 0x2d1436d43ef889a 0x177458b876b09fa)) (q (w 0xfdc1fe852a8843 0x66c5978b3b0842 0x15241bc875b055e 0x1df459f8b8104e6) (w 0xfbc3c087630716 0x2adc588894087ef 0x6ec1f88de90d76 0x20943c6839f0cfa))) (q (q (w 0xabc1fb85710cd2 0x1ddc1c583790eb6 0x6ee1c183ef0f02 0x267c02c8cb30799) (w 0x16441c983a10042 0x2bdc1c583890eda 0xfbc3c08383037e 0x1643d388f487ef)) (q (w 0x19a43c683f70b3e 0x1d8c3bb838b0eda 0xfde1f787810376 0x1c9438e868105d9) (w 0x2cbc22a83770592 0xde43ad82af0336 0x174c5c082730706 0xe4c2a48259167e))))) (q (q (q (q (w 0x1d8c3be838b0f1a 0x1df420f83ef0f02 0x1e041c581bb07ee 0xe0c026876307de) (w 0x96602683828377 0x6ec1c5801708e5 0xcc42c142ed84b2 0xbb410c81390f4e)) (q (w 0x8643c6803f0ed2 0x6ec3b183830716 0x235c3b442ed84b2 0x1e0412c8383001a) (w 0x1f221fbc1bb07de 0x91c16b802100fe 0x9640df8af700d6 0xbb402c876d0b52))) (q (q (w 0x9661c183f70fbe 0x1f7c00b84b90ef9 0x6ec12c838307ee 0xfbc75587808377) (w 0x9661c1804d08aa 0x2bdc0dd85a3086d 0x1e02176c76d0712 0xe0c02683ef0336)) (q (w 0x8d4198831287df 0x266411080ef01aa 0x4e44cf83ab07de 0x380c026877d00b2) (w 0x1db412c87e10f52 0xe2c1bc83890eb6 0xe0c3c681c115ee 0x2ca20ddc2ed0376)))) (q (q (q (w 0x1e040cd84f513e6 0x1f240dd804d0f86 0xfc3bb41c180b2 0x1da40e081bb08ea) (w 0x7060dd87c2807f 0x2b5211acaf90841 0xf1c295852909fa 0x2cec1ec82350aae)) (q (w 0x167c3be8549165e 0x8403582d7048e 0xabc3b68e4b0292 0x1e040cd81bf037a) (w 0xfc3ad878d0382 0x6ec23a876306f2 0x6ec315804d0ed2 0x3140ba41bf8ed2))) (q (q (w 0x20cc3ef8de10f02 0x13401f81bf0eee 0xfe3b481bb08ea 0xfc1c381bb1575) (w 0x2f1c664403f8ed2 0x59e3468166818b 0xc220bac517194d 0x102c20041bf8a22)) (q (w 0x8d600b870c8383 0x12fa12cc1ad1839 0x6ac11e42ed87ba 0x9f63ee827c847b) (w 0xf5a124c0130491 0xd4c2c243098b6a 0xf1e0dd858a8707 0x16621ebc6050fcd)))))))) (q (q (q (q (q (q (q (w 0xdfc06d43d98fba 0xdfe2db894081b7 0x5c21eec1a31025 0x19fc6e441718c02) (w 0x22e0d6808a87df 0x243a0d6c3ad0589 0xca402c42c58a92 0x1621d6c67b0653)) (q (w 0xb4402c43f78b52 0xb4e169805885a3 0x1620f0c1e100b1 0x169c02c41df83be) (w 0x102e2d280588803 0x16220fc59b00b1 0xb5c02c44218b3e 0xb36166805885af))) (q (q (w 0x162165c2cb00b1 0x25402c4097812e 0x24e0498058812b 0x162046c08d00b1) (w 0x8e402c41e583ca 0x82e10580588473 0x162106c20d00b1 0x78c02c420f841e)) (q (w 0x7a60f4805883c7 0x16211dc23b00b1 0xe402c43238646 0x91612280588073) (w 0x162125c24b00b1 0x8640f94059848e 0x7c610c81f083e7 0xcc20fac21903e9)))) (q (q (q (w 0x8642d642478432 0x26e10c809a8663 0xcb2195c2190655 0x18544f842198432) (w 0xaee30a82ba865b 0xafe1ba82bf06e1 0x1df221bc2e70509 0x1db4205859713f6)) (q (w 0x17141e38a62889b 0x1dfc37e81c50ada 0x1e343be844d084e 0x6ec1c4840b0b2e) (w 0x162a226c03f0eda 0x1714140869703e2 0xe24470867f0ad6 0x11341f283eb0376))) (q (q (w 0x6cc2b54281807e 0x17140e282ee88ab 0xf941f588e10ad6 0x6ec2268455007e) (w 0xfa140c2810712 0x102c22a42ef9586 0xe1c0dd821e87d7 0x602026c139009a)) (q (w 0x87e01f875b06f2 0x2ab2226c04d0efe 0x1e04239c1bb08f6 0xd4c350444d889a) (w 0xff4209861888eb 0xde41a98923046e 0x1ddc28d803f0eb6 0x87c3c04413889a))))) (q (q (q (q (w 0x87e026877f0826 0x104e0268de10efd 0x26241fb80390cf5 0x104c3c086c70f1a) (w 0x87c026877f0eda 0x104e41b80170efa 0x1ddc0dd87a113c1 0x5ba209c21f0826)) (q (w 0xa4c1cc416f9622 0xe6618e832105ce 0xa02226c7a1062d 0x1dfc47a82470b06) (w 0x104c335821f009a 0xa0623987810922 0x36c59580d902d5 0x50c4aa88b3063e))) (q (q (w 0x195416f84ab0232 0x18fa06cc4f90922 0xc440ef82390eea 0x8fc1c280d9062a) (w 0x2cb4348875b06f2 0x14ac20c843f08b2 0x8416b898b0a4e 0x27043b183c71bea)) (q (w 0x66c3b6838907d6 0x87c3c684730f02 0x1343bf847b0376 0x1e84140846f007e) (w 0x87c0dd83710692 0x1dfc23987810336 0x11cc33582ef009a 0x108429d40218826)))) (q (q (q (w 0x843bb876d01b3 0x1df211cc04d0efe 0x1343bf8239105a 0x8e63c680210eee) (w 0x19fc35d83af0731 0x8e4091869f047f 0x843bb803f055e 0x8e63b1804d0efe)) (q (w 0x6f41c38b9f0919 0x25442cb85c50ad6 0x26246ce877d01de 0x1ddc11c83eb0f1a) (w 0x1343bf821f0042 0xfc3b681bb0712 0xe9c1518d5e8043 0x179460c403f80aa))) (q (q (w 0x45616b81148377 0x18e20dec6691241 0xeec47642398816 0x19fc26785030a3a) (w 0xb4c16682688503 0x178c1cb856e8547 0xbbe1a4844c855f 0x123218fc23710b9)) (q (w 0x343de43798ba2 0xe1e1a88b3c870b 0x4be097812b0041 0x123a071c11301c5) (w 0x27521c4c4f3072e 0x7a620f854d03d2 0x9de0df839704ed 0xe6648a8b510461)))))) (q (q (q (q (q (w 0xc5a1ddc39d084d 0x86408543c78646 0x5aa085c15302b2 0x331c43544198526) (w 0x43c373867a889b 0xeb222cc32709be 0x13c21d6c6c107ee 0x281a237c4010366)) (q (w 0xfda253c6671b72 0x12e66ad8bfd0656 0x32344f381130825 0x131623d8bfe897f) (w 0x1a0a032c06501e9 0x138e333801708f6 0xc4a01bc03b006d 0xc8c24b80c30366))) (q (q (w 0x5c14c88608187 0x3bc48e810e8533 0x6544be86e2892f 0x440078a3d15ee) (w 0xe0c24b8a0f0916 0x19e443586530caa 0xa6443383f7075a 0x104a007c5510652)) (q (w 0x13d40ad8c090a4a 0x21ac0d0810913ce 0xca4335891d06a6 0x3e007885e8023) (w 0x122c1ce8d4113d9 0x3c20086790ca6 0x46194801101de 0x3e008846f001d)))) (q (q (q (w 0x40a008c09502b5 0xf2c4b4410385a6 0x69c64b87928533 0x43c6f68155032a) (w 0x218441f800f064e 0x27ec4304383802e 0x3e0078383002e 0x1aec4d583ed107d)) (q (w 0x12443d2886b0cfe 0x18621c1c00f10d2 0x12443d2886b103a 0xeb61c1800f10d2) (w 0x3ec3718d990905 0x7a419181b308aa 0x104e087854d083e 0x89a241c6470439))) (q (q (w 0x204160832d01f2 0x232c6a083408103 0x219c4ed84630516 0xc046b980b50572) (w 0x6840ed80810f26 0x104c2418349069a 0x26ac27c85070bee 0xeb408786bd0d76)) (q (w 0x19fc431881d107e 0x1e94435838310c2 0x20600788690922 0x19fc2e98d550d79) (w 0x191c2e9837e81f3 0x1aec129834d07d2 0xfbc4ed42538cfe 0x19fc4d586bb0c8e))))) (q (q (q (q (w 0x24440e283c68573 0x276c07c84350abe 0x141c33f89ab0d46 0x8405c8d7281f3) (w 0x58c13480a50152 0x3fc0c1817f02ca 0x13cc6b940a58f9e 0x5840b280210172)) (q (w 0x103c12d40a98682 0x2a40c7817b06d6 0x1b840cf8023017e 0x298c2e983db0e0a) (w 0x49c1a080a50996 0x2c7411f83750232 0x42407c828b0c02 0x94c15c83490342))) (q (q (w 0x259c27c85050a0e 0x217c1d686bd0d76 0x207433f83830102 0x1e94435813910c6) (w 0x3e00788690922 0x259c5e382db191d 0xb8410d823306de 0xcc01888e48103)) (q (w 0x2961a78c428067 0x2a624e841d0935 0x25411d80fb0041 0xff418440b9811e) (w 0x5ee1a6870081f3 0x67e33f8a150d75 0x8ee210820d1be5 0x5400d801f08e5)))) (q (q (q (w 0x2a52129c4eb09b6 0x11c0f8425b8a1e 0x208215cc9bf008f 0x1e7c240807f032e) (w 0x10fc232846b1712 0xb6e4c488808583 0x7c00d80150041 0x7e1c083c0802b)) (q (w 0x1a542988a2d0029 0x14c428980148613 0x78c0dd432d95b6 0x17b40f185688377) (w 0x23c04a821e83c7 0xd3e36e8d96843f 0xd3a1b5c00f109d 0x8a21a7c005159a))) (q (q (w 0x25401043819d26 0x55e19181568707 0x4121d6c0b50029 0x9447240438086) (w 0x960198aaf004e 0x177a081c1df0205 0x101423641df835e 0x27c06980c90512)) (q (w 0xa261b587ae81a7 0x14012844f1c35 0x56c095821e8783 0xc3e175830e8257) (w 0x1084166820d0495 0xf1e2048cb48497 0x10160888a730629 0xcec09e870703b9))))))) (q (q (q (q (q (q (w 0x1aa4113413d8d5e 0x1dc37c8d3683bb 0x2f1c1c08c3a80ef 0x1d22113c19b05c2) (w 0x24c3b6433b80fe 0x33240db4381811a 0x24741a582268827 0x162113c19b0d72)) (q (w 0x82236c1b30816 0x4e00e80130032 0x66049809d0191 0x45200ec1991b5d) (w 0x8bc4cc40c98142 0x46c40341158106 0x198c0cd822116ae 0x91c1be419985c2))) (q (q (w 0x132239c66b045f 0x3a94594404d821a 0x11ec0878c90821b 0x125e4b780628917) (w 0x126e58f80e702dd 0x127636b80d51ba5 0x68c66d83ad01a1 0xeb42318014875b)) (q (w 0x1aea26dc2d719b6 0x87a275c5bb0b6e 0x10bc35f44f182c2 0x63e278818e89f7) (w 0xf02278c38702d5 0xd2c19c88ad01ba 0xc744a180510d0e 0x148439f40dd85c2)))) (q (q (q (w 0x3932289c4fd088e 0x86e72d821b0466 0xd446e6452189d6 0x148e0cd808706e2) (w 0x1ac26dc1a309b5 0x14f672581490f3a 0x152e28186030d7d 0x1acc55f865703c5)) (q (w 0x4c4b988750bc2 0x15761c9879c83c7 0x209c306823908c6 0x17840f182cd12de) (w 0xff459f88750816 0x2adc56a83f107f2 0x221c348887f0a96 0x331c3dd884b106a))) (q (q (w 0x140c5cd41e38996 0x266c255455f95aa 0x209c5b083b70322 0xfc4334896f15ca) (w 0x78c55b855f0adb 0x11ec41a88870d22 0x331c3dd884b0336 0x212c4a2879c83c7)) (q (w 0xa3e14789da8adf 0xed61da866f0e69 0x309c26a87531b2d 0x66c443887f0bf2) (w 0x3aa226ac84b089e 0xdc40f4879d0692 0x12ac08c89611162 0x32dc0318711076e))))) (q (q (q (q (w 0x157c1f88ae512de 0x20d444386910996 0x146c367819b08f6 0x78c4258cc70f76) (w 0x1eec34884d50cd2 0x18e0f1888f198e 0x113c03184fd0a51 0x331c3dd819b1096)) (q (w 0x2a2a031c1e3111e 0x12ae36081e387ee 0x2adc29144d580c6 0x21f441884f907e2) (w 0x25bc5334523802e 0x331c3dc8523073e 0x28ac199847b186e 0x148e00988d501de))) (q (q (w 0x13e400b89150f65 0x210c25388408a53 0x5c1cb81371272 0x10c424b439789f2) (w 0x24e442185f901ea 0x11ec3338017072e 0x331c294819b09f2 0xccc51584bf0a46)) (q (w 0x4c265806309aa 0x11ec13387ba80c7 0x224c265897f04cf 0x107c2b4439780c6) (w 0x19fc2a783328863 0xe5c26584978026 0x14541f88014897f 0x152c55b8ad50a2e)))) (q (q (q (w 0x222c41c84cb0666 0x12fc00980171102 0x1bc2031c063072e 0xddc4028eed056e) (w 0x221c1a9819b163e 0xdde133884b106a 0x3a9472f87131081 0x235428b851501de)) (q (w 0x4c1a983331456 0x132c03184cf06ee 0x12fe08487b2872f 0x28c26ac517168d) (w 0x23541c584bf187e 0x4c00b83331456 0x132c2678377072e 0x2f0c48140a380c6))) (q (q (w 0x68c050846901de 0x2614447856f0292 0x4c42580830336 0x68c4f9830086ef) (w 0xddc1a4856f072f 0x13e40cd884b15ca 0x132c03180a31126 0x113c5b78b288a2b)) (q (w 0xe5a2a7c88f0e22 0x2d8400a83770692 0x25bc2a7819b0ade 0x212c334847b196e) (w 0x140c2b68ad486ef 0x32dc2a7837709fa 0x21fc33485151096 0x20d444380630996)))))) (q (q (q (q (q (w 0x28c449847b0336 0x10f402e809a86ef 0x2ec231860d075a 0x240c08682b5059e) (w 0x21d202ec01312de 0x2ca402e838b187e 0x15bc49c888f1012 0x224c0cd81390996)) (q (w 0x28c1bb884b0a2a 0xfe45b6405d80c6 0x13f428e850315aa 0x221c031884b00ba) (w 0x224a02ec0a3106a 0x1743dd80a3198e 0x3bc72f84be80bb 0x132c421801711aa))) (q (q (w 0x26e02e801700c6 0x4243de8e5f1099 0xcac54640bb91aa 0x331c26a80170662) (w 0x132c05d83331456 0x28c0318ba30026 0x11c2b340bb80ba 0x11e5f686571986)) (q (w 0x132c086c33f1455 0x28aa031c09b00c6 0x132c43b833309aa 0x17405d84b90026) (w 0x132c66e80630146 0x168c2f0804680bb 0x5cc36940478d82 0x217c031cd150612)))) (q (q (q (w 0x362412b8047021a 0x218204dc0130d82 0x26c0f140a38386 0x26e00b80a30d82) (w 0x129a05dc5af10bd 0x2ec43385f900ca 0x235438884d50b5e 0x199c23d83331456)) (q (w 0x26c00980170146 0x2042032c05d0996 0x1742658065092e 0x26e737839880cb) (w 0x28e23084670029 0x84299821f1809 0x235461b867701fa 0xca4333847b0666))) (q (q (w 0x5cc18440bb8026 0x43668a86d30d8a 0x2eec4f381c90041 0x174032886908f6) (w 0x78e04d887e8393 0x21a4086888f0392 0x53a0e4c06500ba 0x117c413801f0c9e)) (q (w 0x15c4288898308ca 0x7e032805d10d2 0x21fc2888c370ecd 0x21a423d84cb003e) (w 0x7e009806500ba 0x223c364806d0b11 0x21a43dd84cb003e 0x724449835300ba))))) (q (q (q (q (w 0x193c26e401f80ca 0x224a036c481164e 0x3bc0b68d4513d2 0x13c6c08aff031a) (w 0x546c8814b0afa 0x4c429f892500da 0x4c0d7851104ca 0x1b604b80c8809f)) (q (w 0x21a4265804f003d 0x5200fc05d00ca 0x1b1419288a304b6 0x1761658d0e809f) (w 0x82032c3c90f61 0x11ec3348cb703d2 0x52e3348cb68193 0x53e285850f0b91))) (q (q (w 0x16ba0b6c3a50a11 0xcca0e4ce730802 0x352414a425b8026 0x138400a42658522) (w 0x358401e429189e6 0x2aa4425403d8026 0x1eec434888f003e 0x111c7288902852b)) (q (w 0x14ac158879d09fa 0x20d44438df50a4e 0x3aac1a8834b0026 0x13d44b7853d01de) (w 0x66c00f81b91126 0x1eec14a884b10d2 0x14ac1588512852b 0x20d4443801f0a4e)))) (q (q (q (w 0x21a43dd884b0336 0x4c1344295852a 0xac6009897284d3 0x10b208bc013022d) (w 0x4c1f242b58026 0xc26009849e859f 0x3982192c013157d 0x4c70243338026)) (q (w 0xdde0098902867f 0x238a1cbc0130961 0x4c47943998026 0x22e009808a875b) (w 0x2de2003c013000d 0x4c07143c98026 0x4e00982a281c7 0x1c44652866903c5))) (q (q (w 0x223c23d8d15029e 0x1f0a0f1c29509de 0x78c14a8bbb088a 0xd4c00f892283c7) (w 0xa5408681e28547 0x78c151889283c7 0x284c0c9824283c7 0x87a0c9c47b18a6)) (q (w 0x5660ac815501fa 0x23c57281610931 0x54c27985ef043e 0x4240d0813104ce) (w 0x21fa047c1e30272 0x20da047c08f13f6 0x9a2121c45304b2 0xa5602e82b1131e))))))))) (q (q (q (q (q (q (q (q (w 0xac416881e101a5 0x34e04e805d052a 0x11ec1338c530e4d 0x23c09c86691426) (w 0x21f2047c1e30262 0x19ca0f0c0171552 0x16ec45641e38802 0xa5600f8aa884cf)) (q (w 0xa5404784f50a45 0x99c63b838e852b 0x99c0dc889084cf 0x23c00f81e1052a) (w 0x323429480e283c3 0x38e0f0808f0f72 0x1b343de81e300c9 0x7843d987b901c6))) (q (q (w 0x146c0478667002e 0x38e0898c8680cb 0x130a089c175059d 0x113c333847b0336) (w 0x64e08c819282eb 0x20c400b81c710f9 0x71e44885511106 0x5c19886cd0ce5)) (q (w 0x5d428d81c70cce 0xb1c3d9417590de 0x1940ba87b9002e 0x26c4214065811e) (w 0x1940478849002e 0x199c0c988be80cb 0x199c6dc80f482eb 0x217c43085f908f6)))) (q (q (q (w 0x3d600b81750b5e 0x219a0bac6670391 0x194047817501ea 0x5d6274825a81eb) (w 0x3d40c9c1b91021 0x3d6047801f00ca 0x6d43c08711190d 0x71e33382771952)) (q (w 0x143c0a784e50029 0x1940e380a702ea 0xcac33c4065811e 0x3d433380650662) (w 0x331c032c08f002e 0x23c032832911a2 0x8d41d6815a814f 0x2ec29685391952))) (q (q (w 0x87c19486670cee 0x19404780a7042a 0xb3c0998c52814f 0x331c18388808177) (w 0x19405389fb002e 0x27ec43e4065811e 0x29c0478065002e 0x29e0da877e80cb)) (q (w 0x31207ac1b91101 0x46c03c8eab0dba 0x270444581430292 0x1e623a82e10336) (w 0x186a062c1b91099 0x50e54684ab0372 0x1b7466482051285 0x1e474480f11d56))))) (q (q (q (q (w 0x140cd888b1382 0x1e60dc801701ea 0x64a07ac4ab018a 0x50a07ac0f50956) (w 0x19207ac0f507ee 0x1e20a1c08f0972 0x50c062808f003e 0x50c0c94079803e)) (q (w 0x1e603c808f003e 0x3d400b89fb0f65 0x23c00f806500f2 0x314c1ab801a803f) (w 0x199c00b847b098a 0x220200dc0750262 0x6c00f40658fb6 0x7ec17f401b811e))) (q (q (w 0x1d62a68430803f 0xf6c0908e890239 0x19fc48089c9099e 0x9bc26d40798336) (w 0x1e66168078811f 0x1eec00d8c7510b5 0x3d60c58376818b 0x10ac03485b90ed9)) (q (w 0x834068891b0852 0x69c04b80d30596 0x3ba2034c3770166 0x195432f8d7d0ac2) (w 0x3b40eb848d11b2 0x5442fb847f02c2 0x1a410c86bf0486 0x13d408483770166)))) (q (q (q (w 0x21fc08c879d034e 0x212c0bc88bf1522 0x216c4498501018a 0x146c367888f0036) (w 0x21fc4b1858e80d3 0xe2c1cf840b1b5a 0x27421f847d091a 0x27f426d82a7053e)) (q (w 0x25c07a826100ba 0x1e7416b837700da 0x4640348501129e 0x224c08484f5117e) (w 0x216c28d884b0342 0x3af2068c0c50036 0x9640eb825703e2 0x4240a884f506ee))) (q (q (w 0x86443f824f0342 0x22fc08c80d119c2 0x216c28080c51096 0x2ba4034801b1126) (w 0x132034c01b10b6 0xdda026c0af01fa 0x17413440d189ea 0x34e04b84da80bb)) (q (w 0x14c42a38d0717a9 0x87c6f8853681db 0x1b2408289e70a5e 0x13a40d7801b01da) (w 0x314034886916ca 0x63c0a940ed9096 0x321402685ee81eb 0x1360d482d7012e)))))) (q (q (q (q (q (w 0x37ec0a68e2d0a7d 0x13a40d783610082 0x87a04bc10916ca 0x37c429b80fd8312) (w 0x3140348869012e 0xf2406240ed81da 0x3b410c806910d2 0x21340bc888080d3)) (q (w 0x31600b885d1122 0x1e5c3c981790f1d 0x1eb2076c7910f36 0xd442e411d87ea) (w 0x5c4dc8842806b 0x50e10f86b68243 0x1ecc25f832913ce 0x5c43088810242))) (q (q (w 0x3784444883e829f 0xb2c02c4161829e 0xd20bac401067e 0x58600d806902c2) (w 0x50e19481090285 0x58403487ab13ce 0x1a401a814f02f2 0x53e00d81610512)) (q (w 0x4ae0d0812b02b1 0x53c3de861b0212 0x1b640a7c06902c2 0x5c713886082b3) (w 0x1a400d8035107e 0x6c01a81590246 0x2a44076415980d2 0x279c45f81190116)))) (q (q (q (w 0x5c3d984bf1962 0x27ec00d828900d2 0x104a045c159029e 0x17f41f186dd0f32) (w 0x36ac0928d6f00f6 0x1ee00282c3024e 0x1ec00b8db11101 0x213444580171102)) (q (w 0x53c0ac82890116 0x1ee00d8069006a 0x6c01a8de110cd 0x4aa045c06900f6) (w 0x4ae08480ed8652 0x219c04587b919c2 0xd400b807b10fa 0x1bfa03dc01b00d2))) (q (q (w 0x5d2045c0ad02e6 0x2ab423885650702 0x230c68385471ca6 0x5cc105864f0ca6) (w 0x22c4dd833303c6 0x1c444f386c309de 0x424195408b921a 0x97c32d890d0116)) (q (w 0x330403dc06900f6 0x6c034801710a6 0x1a20a7c5010117 0x53c52c808b0242) (w 0x3304430412180f6 0x1a4090807b002e 0x21240cd80788243 0x21f4441883100f6))))) (q (q (q (q (w 0x6c42c8069002e 0x3b203cc12110ce 0x3b600b87b3097e 0x6c14485010239) (w 0x4ac3d5412180f2 0xa43748084829f 0x26a41d983cf0e66 0x1ec429780210096)) (q (w 0x24c40a18a21089e 0x3b3c24340299442 0xa42a48afd0716 0x15c1d384cb099e) (w 0x1a40a7835301da 0x1e4144807b023a 0x1ea014c1210036 0x1ee2014c0290fb6))) (q (q (w 0x1e401480690256 0x47400b887d19c2 0x1a4014801b0512 0x31d4045402980f2) (w 0x15e19483c88097 0x1e600b8cc10f65 0x1ec034804b00ae 0x1d940f840858052)) (q (w 0x3a9468386710ad2 0x122432e872b0a5e 0x27ec436408b89d2 0x2d941e485a10116) (w 0x1a4403c8109035e 0x12c00b8aa309d2 0xa4034807b010a 0x15c63a87b88097)))) (q (q (q (w 0xa4025801b10b2 0x262443e405780d2 0x22c44e4079802e 0x6bc5b283c90b42) (w 0x15c03c87b90212 0x13a403d86911092 0x1a400b887d0052 0xa600d804b10b2)) (q (w 0x24c04e814d09b5 0x1a44bf80348097 0x194c12640578036 0x15c42786c70ce6) (w 0xd4c01483f70cfe 0x1e600d8069006a 0xa419583f30609 0xd41a9801b00d2))) (q (q (w 0x15c427813900f2 0x8202bc01b00d2 0xcb42a0404b8096 0x1b1c0d2807989d2) (w 0x15e63a805680f7 0x21603480171085 0x11a045c07b10c1 0x1b0427a8a9d06ce)) (q (w 0x11e01485e100d2 0x179404f86130c6d 0x20fa090c25705aa 0x2104095c5a31972) (w 0x1a402b80ec8287 0x15c1b1811c81db 0x1eca076c0ed0036 0x1a400b814d99c2))))))) (q (q (q (q (q (q (w 0x56602b801b023a 0x6c02b8ce10239 0x5660ac80ec82c3 0x22f4247852516e1) (w 0x11c27a81a102a6 0x1b0445f8119097e 0x56402b80ed0052 0x5c0328069002e)) (q (w 0x3b40b0806901da 0x11c0a78068808f 0x11c042816100ae 0xa2403d8028808f) (w 0x6e034801b00ae 0x6a014c6c71dbd 0x10bc132401b808e 0x2c7413a404785c2))) (q (q (w 0x66c4a184eb06ea 0x66c1b883510696 0x19649f82f880af 0x12d408384490eb9) (w 0x36d458e84fb1a92 0xe1c032834b02d6 0xc7463a89430466 0xb8402b886710c6)) (q (w 0x8cc2784057800a 0x113c06e8943008e 0x15c3dc87b50f5e 0x10bc6968d6e80af) (w 0x1b746648eaa80d3 0x66c07980f11382 0xa0c1138bc7010b 0x7f206ec00505c2)))) (q (q (q (w 0xbc0788bcb04e6 0x14170896905f2 0x53e136862081db 0x1aec3678a9f10d5) (w 0x2d6c07683491982 0x219c43185f9178e 0x15c170866b01ba 0x368c24e40dd8036)) (q (w 0x1c2418e8ab71152 0x187c17d8b5b0e36 0x942fc806917b2 0x1ee43da87af089e) (w 0xb84002805701ba 0x14e02983b480af 0x2ca41c5899f12d6 0x266411080ef09ea))) (q (q (w 0x6c0068859000a 0x1a40c0889080d3 0x140cd81150586 0x15c4fd80570506) (w 0x2db420b805280d3 0x13d4594838b133e 0x144cc814701de 0x6c3d2800d0106)) (q (w 0x22fc08d852080a7 0x1416182d90396 0x1a6034886700ae 0xdea06ec0050c31) (w 0x13d400a83dd0a2e 0xaec742878312de 0x1ec41a481c50a9a 0x113c600891d11ca))))) (q (q (q (q (w 0x6c23d87b30cd2 0x3b63de85630f5a 0x2abc039829d07c5 0x3bc27a8b290716) (w 0x1ef42b187ad01da 0x1ee402b87af004a 0xb1c002861900d2 0x1a43dc80570f5e)) (q (w 0x1a63c5888080af 0x1ce4e086b9069d 0x22fa076c43f1305 0x1f0c1c583d1027e) (w 0x1e7c2988da8822b 0x19ac08a86c91306 0x65c0ca80570036 0x1ce039805701da))) (q (q (w 0x11c27d86850761 0x2b3410980479b6a 0xc6c45f855100a2 0x206428d82e1020a) (w 0x14602b807310ba 0x267c08c83a1140d 0x1f0c077838b028a 0x1ce33480831a2a)) (q (w 0x45645f811b0435 0x1416182d90396 0x1466e184eb00a2 0x110c22480e91229) (w 0x5b2067c0cf1b6a 0x17e435d82310d0a 0x2d6c35f871f0eaa 0x53c59e40e98bf2)))) (q (q (q (w 0x15c28d80cf01d2 0x14602885f90632 0x14442a80ed15e9 0x22fa028cc7500ae) (w 0x33e33480570bf6 0x82074c05110fa 0xfbc0e940ed8296 0x17140e2807510e6)) (q (w 0x220c43e853505fa 0x3444883531062 0x15541e6411b8036 0x1c403a896510e6) (w 0xfc6af85a107f6 0x264404081c5034a 0xd4c43e81231b42 0x220c274800d1122))) (q (q (w 0x3c407980ef1062 0x3a442c801b0236 0x94201fc05700a2 0x3dc353850d0ee2) (w 0x224401f8d9d0c62 0x6c0748859001a 0xfe02888831062 0x1e6c4b780a31305)) (q (w 0x15c42c8d171c96 0x1444662407180a2 0x1b241a989230996 0x19ac42c80711122) (w 0x1c600d805100ae 0x12bc225877b033d 0x67a052c0a5074e 0x360c325850d0d3a)))))) (q (q (q (q (q (w 0x2941ed80f303a2 0xe9c0d684af0896 0x1c400688911a52 0x220c41880570a36) (w 0xfe00d803f00a2 0xfc3d680cf0f65 0x35c25b815e80a3 0xce45a2870f123a)) (q (w 0x11c0b582090696 0xb8418d83870466 0x1402b851b008f 0x15e01f87b90f6a) (w 0x1c62b180dd0f79 0x1eb202bc03f00ae 0x15c01f87b90136 0x1ee466083848137))) (q (q (w 0x26c00d803f00ae 0x1ef46e187b880af 0x27ec01f80510ac6 0xcdc430403f80ae) (w 0xcdc3c940518036 0xb5c6cf824480af 0x23940e28e4b00ae 0x26e21082e10036)) (q (w 0x27041ba8b1d1abd 0xb8405f81c10636 0x8cc70e80d0814b 0x15c19b831b10d6) (w 0x3bc07980f1014a 0x19ac028832f0136 0x6c1708005007e 0x15e0e1888080a3)))) (q (q (q (w 0x280c4c185110581 0xfc23d86690da6 0x10e021885c8137 0x26c45f834900c9) (w 0x14402182e100ae 0x52028c4eb007e 0xa44134816705da 0x31d4028409b8476)) (q (w 0x296002819880a3 0x2182067c87900a2 0x33e067805780ae 0x267c0fc83a114c9) (w 0x25440e2838b044a 0x35e04185e11d7a 0x3422074c3730149 0x3cc09d833504da))) (q (q (w 0x3a1c6ca81ff05ca 0x26d40e68c010542 0x14074805310be 0x35c02883730106) (w 0x14e0678051007e 0x14c3d288550149 0x10a029c0510036 0xfc067805300e6)) (q (w 0x198c08a404380a2 0x10c445805385c2 0x10e63a8051000a 0x3ac2a681bb0135) (w 0x37402140518cd2 0x13e273804e8087 0x15dc22d83d50d7d 0xcc1e883cd074a))))) (q (q (q (q (w 0x2f2c3a687550952 0xd2c66482270e36 0x250c0028acd04e2 0xb845e388e5123a) (w 0x37a2039ce4b09d6 0x1cc021409b9a5a 0x212039c03f0c2a 0xb141ca40858136)) (q (w 0x1cc436e84a90756 0x13ac042409b8e36 0x39340324085800a 0xb845e3831d0466) (w 0x1c7a032c0f101e6 0x13ac032409b8136 0x20e2052c04300e6 0x29440e8819021a))) (q (q (w 0x10c01f8073010a 0x80c58f809a80e7 0x19fc62280a4810b 0x2f1c114407380e6) (w 0x34435409b85c2 0x10c4168072814b 0x71475e87bc8087 0x33e16e802080e7)) (q (w 0x6540e0835d0079 0x35dc16982d706ea 0x25dc122828b163a 0xd2c0fc81c502d6) (w 0xcbc3de82330692 0x186448e894311ca 0x10843da80050cd6 0x6c021803f0f66)))) (q (q (q (w 0x1ec201ec0430f5a 0x170417e877b00e6 0xf41a88043007e 0x2ca201ec0430f66) (w 0x14401183491d1a 0x37444bb8e551aee 0xa7411981f907c6 0xfc3d984211286)) (q (w 0x10c01e80ef0f5a 0xf430c87bc807b 0xdba01ec043000a 0x1c2039c351018e) (w 0x91201ec03d0086 0x33f435986290c5a 0x15240e2864d0cfa 0x6dc24e88e50692))) (q (q (w 0xa9400180d501c2 0x1c5c38d86f50e12 0x22fc1708bc7007e 0x7e4119866b065e) (w 0x13d400287b51286 0x1c6021801b007a 0x1c41a58299010d 0x1ef40218233117e)) (q (w 0xf844b440718086 0x31e1a988bf13d2 0x2ddc476851f163d 0x35e33f89c9099a) (w 0x1cc02180c700e1 0x80c06b840680e3 0x6b422584af1246 0x1ed40028353074e)))))))) (q (q (q (q (q (q (w 0xf40388043070a 0x17c49b40d78036 0xe1406b83a70cfe 0x6c0388043007a) (w 0x6b4257840680bf 0x1c41c2805f06a6 0x1ed4002801b007a 0x3af43d8403d8086)) (q (w 0xfc4b48e87038a 0xd0a02fc03d0086 0x2f0c134407181d6 0x20bc050868b0836) (w 0x540fa85e708d2 0x1e0c5b0829b0346 0x1c43d881cd1d46 0x17c1a484f512de))) (q (q (w 0x10c01f866b0a36 0xae202fc01b007a 0x3af42f0895104a6 0x1b14075854d0b2e) (w 0x139c5ee8d1480e3 0xfc36280710f62 0x1eba01fc03d0086 0x10c3de803f00be)) (q (w 0xfc3ed803c807f 0xf44fd80430f66 0xe1201fc0430f5a 0xf401f80430fb6) (w 0xa5c4a1403d8036 0x10e19b801a807f 0x21c02fc2751285 0x3cc078803e80e3)))) (q (q (q (w 0xe6c6da403f80e2 0x18043fa8623020e 0xfe01f82b31b96 0x2124426810d107d) (w 0xfc01e8043107a 0xf440a803d108a 0x12441798068807f 0x1cc00d803d007e)) (q (w 0x21140028052807f 0x26a01fc03d007e 0x22fc03983710696 0x66c35c800509d6) (w 0x1bbc00d4043807e 0x1c61de885480a7 0xf6c3428b6b0d79 0x180c2b9845d07fe))) (q (q (w 0x18204dc94305c2 0x1aec09a86bf0c82 0x65c35c406189d6 0x1842fc85d90136) (w 0xcc68e802d09a6 0x293436e874d0ea6 0x2b3411980871992 0x194472891d178e)) (q (w 0x124427582e100e6 0x14c01e803f0086 0x213401e8815007a 0xa04531402d807a) (w 0x2a1444f8ab702e2 0xefc40a81808067 0x242a01fc02d007a 0xbc441e4043899e))))) (q (q (q (q (w 0x20fc01e8c7501de 0xb44f4803f007a 0xb401e87aa805b 0xdac75b885c805b) (w 0xb442c80dd007b 0x14e3a8802c807f 0x31c02b403f807e 0xfc030c02d0272)) (q (w 0x1430c844c807f 0x14e029806080cb 0x20f2030c1310059 0xfc42a8005008e) (w 0x1941b5403f80a6 0x3d201fc03f005a 0xd04084817f030e 0x4641a484a509f2))) (q (q (w 0x22fc145808109f6 0x21dc1de822b0352 0x6c006800501ba 0x11e016803f001e) (w 0xcf2029c1090059 0x323c2528b650212 0x4bc026823312ce 0x19ac0dd82e10352)) (q (w 0x342a8800f000a 0x11c0f4802d007e 0xe2c523404d8036 0x17bc4ac806b0f3e) (w 0x6a40978b9102a6 0x374448884d00a6 0x153420f866b009a 0x11c0f4801b001a)))) (q (q (q (w 0x136016803f001e 0x6a409780fd02a5 0x27a440b80ef073a 0x1a41a9804705c2) (w 0x3c248801b009a 0xbe201fc02d007e 0xb409c82f70796 0x1e4408480d0808f)) (q (w 0x13e40de885d005a 0xa4c1ba86bf033a 0xd2c02f828b051a 0xc6c11984eb008e) (w 0xfc45f811900e6 0x1430c82e10ae2 0xf04448404d8ae2 0x49c42689490842))) (q (q (w 0x2ba42808e37024a 0xfc026800d117e 0xc7201fc01b0ae2 0xbe401681390796) (w 0x2672026c96905c2 0x248c44f85b507fa 0x2ba41a98005046e 0x12942c3821e80bf)) (q (w 0x6a402681530692 0x1404103811906d6 0xe9c6d689430112 0x17c034884d00a6) (w 0x6c006803f005a 0x12b428f8610809b 0x8dc491889f07fa 0xd4c42a800506e2)))))) (q (q (q (q (w 0x18a402c405f809a 0x271c35888990026 0x15240e2864d0cfa 0x127447281630aa2) (w 0x354070817f043e 0x4a40d085870006 0xfc4298139000a 0x7e411988bf05c2)) (q (w 0x13d401681091286 0x1c24026805f10ba 0xd2c664871b0dbe 0x22fc11980470692) (w 0xb845e3885500e6 0xe01f804d10a6 0x1360168139018d 0x18cc10f86550619))) (q (q (w 0xb402981a102a6 0xc45f811908f6 0x6841e94003807e 0x1843358219005a) (w 0x276a01fc01b0006 0x21744268d7109fe 0x161c2d9405f807e 0x6c00684f50f22)) (q (w 0x85a030c03f005a 0x2174426805f004a 0x54438d806b00c2 0x68408483490696) (w 0x2f40ff8119008e 0x27ec0398943117e 0xc01680051cb6 0xfc00d82e100e2)))) (q (q (q (w 0x6c001866b0432 0x4bc2748524804b 0x6a4029815502b6 0x94016803f06d6) (w 0x6c001866b0432 0xc0400a4003809a 0x2b0429f401b83b6 0xc8c2198cc2804b)) (q (w 0xb600181b30816 0xfe0018cc702d1 0xc8c06186e30175 0xeec23d810f0366) (w 0x276401040478006 0x13633486f3076e 0x1bd415b81dd0da9 0xb9c06f8129050a))) (w 0x181418d83210756 0x15e43018201164a 0x53800a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,53),(2,67),(3,990887586271690804),(4,120960708714548),(5,1139543211977130070),(6,16979533911),(7,123155570753623),(8,6789122479188067000360),(9,132503634845736),(10,14631420108),(11,2040039),(12,7637744768020833673256),(13,927844888069963921),(14,436889297707237393),(15,328789164231565337),(16,9798992004),(18,1013430876397371517),(20,1139547611097506017),(21,227504470936384110036926869848439179156593069816594437),(22,9335137994711579656232),(25,37783101304552711313113132),(26,136903559970902),(27,14429528197),(28,136901613223976),(30,8892294497969222975574),(31,14429659260),(33,123315045764145496264917058),(34,887310291930628229),(35,1031442526060617768),(36,7231862348606625349765),(37,72843684256498013764108328),(38,8523364151436311208068),(39,1139543211977195735),(40,1085494519158988840),(41,33853834122871288835153944),(43,126452159529056),(44,8560081975006121230376),(45,170158797780117511031084400113588541530130),(46,56221397012697277078241320),(49,1153060609002840279),(51,120958628175924),(52,1035945570361876582),(54,8892253969422813896744),(55,391835709717291015),(56,117656066662507),(58,1062976521021718568),(59,391839558611968005),(60,140753663434912),(61,16712081633),(62,22541666271249),(66,20771337624595011015351621044303708164),(68,5839044630),(69,1121528813802274912),(70,79723788034088),(71,74962293128615529683025960),(72,1139536065151549526),(73,79723788017704),(74,84121834528808),(75,9150670551775460761720),(76,122060219932713),(81,123709689569425),(82,1008874494372872279),(83,74357129229025913047384088),(84,47834259382294),(86,1153060608130425020),(88,74357719601440902302318798),(91,15101214772),(92,8597011484801921089576),(94,6509895697),(96,56630687899670),(98,9298280541412586913889),(100,8523427208428700975144),(101,8744788131264694026292),(102,594277717488728213050944028805),(103,74357239909522245839634564),(105,1085487367232561192),(108,1085494509628096537),(109,32040039488516880866050069),(113,15369691269),(114,368672),(115,4612163453319438155793),(118,8523395679382683140228),(124,33853944789828779494457388),(125,828752501658509364),(127,990895282853142580),(128,1026944425064693846),(129,72846340749789057327202344),(130,1139536065151549513),(133,74959304463343811375964201),(135,10268876852),(136,10000310324),(137,118211392716932),(139,12685000756),(142,117655797940248),(144,633898146455071686177347338385),(149,9187586566722209710152),(151,10268893316),(158,247607957051745748504121892885),(160,7583506449),(161,9187586566713552666696),(165,1040453574143393927),(166,8486186874381906812952),(171,8449572640197643239464),(174,6107619350),(180,138548733771828),(181,262474118076930293647676858374),(183,302091223419552976038078513168),(184,37783101327077308130410554),(188,508963389251969097),(189,2535563672761257684329552112975888),(190,1135044010395443303),(194,8228184702363708260488),(200,1116971880478351369),(216,1022420481855356980),(217,125905154768936),(221,1085494519158644776),(222,127008492937366),(223,122609976574048),(224,123155504037921),(231,454917443333464069),(234,486444291670253573),(236,10773132750418941878276),(237,120409141018772),(239,123707407409288),(242,90718635196456),(243,1121531562514907176),(244,127008962027560),(245,101166680678452),(246,125905692565556),(247,125905155432500),(249,1026915284114505769),(251,8117233993902369398857),(257,8389451823),(260,10847144907794660253702),(261,96218475716648),(262,127005338427432),(263,127004801294376),(264,4575269937132190564374),(266,136903627317395),(270,4612190479866615316540),(272,328785314934104086),(278,508963389520404553),(279,1139547055367553065),(283,8389492796),(284,72846562344935913623519272),(286,1153045214430617745),(287,563011532918398998),(288,14430011545),(291,136351858229289),(292,72845455315073572302602373),(293,8892371076208741384232),(298,1806001728584532012),(302,2535578531065593306040900746682390),(303,138555177050236),(305,8389255239),(308,12483674284),(316,1062975421308510260),(318,8855477608954727702660),(321,16107004001),(322,18611443550924110667645999363486195736),(323,138554371768461),(324,123159664394264),(327,33854018585804027250221100),(328,1810638),(333,118211325599877),(340,15052975561944064507982),(343,1085495068914720932),(346,139100905914420),(351,477417846532677654),(358,132503030849576),(363,132503030603816),(364,328789163828871193),(365,76170812696489731849265177),(369,1139547061274542132),(373,12550823988),(375,101166076108852),(378,968357489211244568),(385,15101255732),(388,101167016558644),(389,103916265185332),(391,846779546632224820),(392,846777896961998900),(393,828760198978109492),(394,846774597487591476),(395,846777896022474804),(399,1135024761089998908),(401,101715093651496),(402,1139540462862188716),(403,136901614051380),(408,1080992019110461481),(410,4094124054),(411,4464589503479815667737),(413,18610672720312785016853357644136726537),(416,999894785526513806),(418,139104932995124),(419,968361891083747464),(428,37480611392548597437677612),(429,12685107252),(431,33854018585813373099032620),(434,16980090932),(436,36876370028338093454901292),(437,123159664861280),(444,8117450199125244149812),(446,16980049972),(447,277332120254960645426268094510),(449,689131016531525672),(450,684615321202122776),(452,15369609364),(457,436889300592959505),(459,70126220924310776131428404),(460,1040457422702567571),(463,125358017388676),(465,77379554490037280816373793),(471,68727664844845),(476,139102650925108),(477,1031442522436575284),(478,68177841971287),(481,436891499951816712),(482,153825243944818340660871594896876508332036),(483,1135039063399112893),(484,15101001881),(491,6913040431),(492,72544109497576520995094580),(495,9298276029567159885984),(499,136903559790678),(500,8389492795),(501,8892362092100639424552),(502,4612185974616713928748),(506,117658012811350),(507,136905372803112),(512,136904835899432),(513,1153045214564819104),(514,8117414167029421744180),(515,37782843005095835620360252),(517,132506789388328),(518,1842040974185308206),(520,563017030543646797),(524,274854729018971232707811794950),(527,128108608659496),(528,132506789404712),(530,1842030525603495980),(531,118210654576692),(538,68727664648261),(539,18611443550924110667614474166094602264),(540,123709756219444),(541,16980262964),(544,14429610036),(554,8560320698773867495464),(555,139104328908852),(556,140754199715892),(566,72846230033291969760231464),(567,1121522211564716072),(569,1139494276729045033),(572,1751949738842415122),(577,563008234383228988),(578,8412706204990915739700),(581,118211258556468),(585,68727060684848),(589,170161456459297299915393789868696710479904),(592,127008023109785),(593,122060220711062),(606,7268863942936511954996),(608,309519165886895822622431756320),(609,4990005140187388196255666880643097),(611,120960373170228),(612,1153058408234164276),(616,20771479608896829021816516559608692782),(618,125909048418501),(619,68177841807427),(620,1139534415212519476),(621,1085487366695616552),(623,1153058410314539060),(625,136903627292809),(629,107),(630,1153045206041075745),(635,17181941812),(652,1139532216121892960),(669,127558851682329),(677,6913007695),(681,103366442246196),(684,68722496970784),(685,1112492474402766900),(686,74958714018885523680559129),(698,102815344263220),(704,123709957996689),(710,1121523864993734708),(711,1071984270166769830),(714,8597128597636841111604),(718,8892375604550803234868),(728,62129319895063),(734,61029808136214),(737,7584178217),(742,4612235519709502054433),(743,1085494519158644788),(744,950360687451996212),(746,14094114909),(749,103366039732276),(757,138546787024920),(760,1121520012541624372),(761,1135039063399170220),(762,103365100068916),(771,13503521126143398363182),(772,8855265901834593771572),(775,14765670452),(776,37782843005095836157313090),(779,68724778934280),(782,37480722203630075017445425),(791,68726725271643),(803,8389533756),(813,139104932864184),(818,7584145430),(832,68725852823612),(836,90716622331972),(839,37782843005098584399429692),(841,2435204417556077133828),(847,56630687637529),(853,1085494519157940249),(874,1769950938648330244),(875,1787965337157812228),(877,1751958533056086060),(878,1823994134176776196),(880,1842008532686258180),(881,1112490274037334068),(885,3350799),(887,139102583201864),(888,551278205749530051448163509318700694339616),(889,1040449725516685447),(894,463910896545333273),(906,1080932088410931287),(908,4169441578504891342870),(909,1783483730447679532),(911,1819512527466643500),(916,7181320242),(917,1794196),(923,3252551),(924,14832607357),(925,34156249905595844747378692),(926,14794766178158820032578),(930,1801492083522560018),(931,1837518131762454546),(935,224307217989731),(940,128107198849172),(951,47830433603591),(976,1220660),(1003,1139536064412590180),(1004,7584145467),(1032,138555176222816),(1045,2474706541639984282934696663859250),(1046,56630687899673),(1051,1116972980930379896),(1059,309519165997544756919495245870),(1074,7584145449),(1092,508963388580765721),(1098,9445818456959444811921),(1100,139105000063164),(1103,1024094),(1109,1071984270166614182),(1110,8188207207),(1112,40133852315665),(1113,17593863946245),(1114,9076838533990616522902),(1117,16846127252),(1120,84122774044758),(1123,463924093771915289),(1125,936832844864536709),(1129,309517049860838085356178350126),(1140,1116976830227611700),(1142,262470492037476332793191841836),(1143,140754200223928),(1146,8412152194057900466201),(1149,7896039713597162946600),(1158,1139547611030364308),(1163,6308945942),(1167,7583637536),(1169,8389361724),(1175,7895715417587332726809),(1181,7583793193),(1192,1085497268072390852),(1194,3154378774),(1198,6912925737),(1203,712723),(1205,436892599463739424),(1206,62129655382057),(1207,16980336855),(1212,74357719601440902302081201),(1217,15101255888),(1220,463918595274252313),(1221,563003284903239712),(1222,32040076422542922690969666),(1226,68727664943149),(1228,328785314934104084),(1234,98530332314965985013850118),(1237,8389607469),(1238,68726255394893),(1241,1139547610292166804),(1245,1139547610292166844),(1252,67077122302031),(1256,508960090515644441),(1261,33854018585804027250196524),(1264,14430011540),(1276,75318694191126),(1287,125358419640452),(1288,14765301893),(1289,135254628819094),(1301,14765711556),(1303,125358420115604),(1306,563017031214735420),(1322,9076843046387410083975),(1325,67077793480751),(1329,8389492828),(1335,77681785940469776760602760),(1341,139103322128532),(1346,1024110),(1350,136904768676024),(1352,7584096273),(1357,2150148367250544283765036835766278),(1370,62129320009769),(1371,794715),(1376,1826941),(1382,204819),(1386,37480611536681379444654146),(1395,74962477582580656228188280),(1396,8389402711),(1403,108312969494662),(1406,563012082607079492),(1409,68727060865084),(1412,8412706209939791806612),(1416,8187682863),(1421,307042983687532610109160570929),(1422,401455),(1423,8389091360),(1424,16107003945),(1426,6912786473),(1429,2435204416456364179460),(1430,8389361723),(1437,463924644199129120),(1439,59380540940356),(1440,55531578957860),(1442,770107),(1447,67076719501344),(1451,22542136057863),(1452,8188076111),(1453,901179),(1456,1085494518219399313),(1458,15101100185),(1464,130307430326404),(1466,6912548886),(1472,56631627382820),(1475,1085481319381696648),(1477,108306794856456),(1480,125909182554260),(1483,14942340134597927993410),(1500,8486502191235196960902),(1505,8892267488468502978700),(1515,8389533741),(1521,1139547610023649464),(1525,139103322013844),(1543,120960977502356),(1546,68727060865116),(1565,53327991848980),(1572,1153045214564941977),(1573,138554573168781),(1574,981897982155882520),(1577,1108003719927685270),(1591,53881573187643),(1593,123709957996749),(1601,136904097587350),(1611,2751725585),(1620,136904097587335),(1632,8389533799),(1635,16980304025),(1639,1108007568822427783),(1646,14765711513),(1648,56631359103017),(1660,563012082606833700),(1683,47833453633555),(1685,4094124070),(1695,5838782483),(1697,360328103773405189),(1705,901142),(1706,262472003526792244406432153644),(1711,252559716987521837668862312452),(1715,1134986279256858705),(1718,7382687823),(1728,8191322730618124664967),(1730,67077793480783),(1735,13503521126143398363185),(1740,9076870068535266394247),(1742,391853302507315220),(1745,279807395833728110513388732462),(1749,56628070391816),(1753,7583686688),(1754,8188207151),(1755,968375085693083795),(1773,10773132750418941878293),(1775,5839044633),(1776,6510272537),(1780,6509953049),(1786,53332488560657),(1799,1139547611097530552),(1804,3006759),(1809,1044962114592628775),(1812,76171182140351089174904980),(1829,40133852299281),(1864,125358352932996),(1874,125908712800453),(1877,6510051353),(1883,139104395993241),(1885,83572883357720),(1886,1139543212379906212),(1898,9076838540037728886919),(1910,3154452512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2691715 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x43c0a984f5072d 0x9e44608003034e 0x1a42cb854d12a2 0x4e405e879100a6) (w 0x178401e861500e2 0x5a400681570dde 0xb8a01ec003007e 0x186001805f8a36)) (q (w 0x19600183651131 0x32a030c66b00c1 0x1ae001806506ca 0x146426388bb091e) (w 0x5a4087803d00c2 0x212a01ec003007e 0x186001832303ce 0x22aa038c00308dd))) (q (q (w 0x21fc2fb841f041a 0xad428081790d7e 0x139c26340738006 0x1c4447807310d2) (w 0xc4c18b86e300c2 0x6cc191802d0ba2 0x2bda016c003021e 0x3fc327860b1b32)) (q (w 0x13d41b283250342 0x3af44a8800300ca 0x21fc2cb854d0b9e 0xc0168ce10bc2) (w 0xc360845880c3 0x17c030c06100e3 0x18243cb405f8006 0xc670887d1522)))) (q (q (q (w 0x17c00b832700e7 0xc016810f00c2 0x22ec035402d87ea 0xdac2738beb14f6) (w 0xf4001810f005a 0xb60018169007e 0xcec5ad85771715 0x2c741ac831b07d6)) (q (w 0x39456682df0cbe 0xdc41a4831506ea 0x1ef40cd888b1072 0x6cc30a884d005a) (w 0x14444087a10006 0x220201ec00310ba 0x9a40d1801b1daa 0xbac3cf86fd0042))) (q (q (w 0x2f40e281ed03de 0xc5c188855b0362 0x3bc1b883490882 0x19ac01e8999048e) (w 0x217401687bd0336 0xd6201ec003109a 0xc75583370fb2 0xb0c15e82b3007f)) (q (w 0x222c01e889106ea 0xf601687bd0336 0xf40168de10f79 0x21ac181885c807b) (w 0x1a201ec003007a 0x102c426882d0a76 0xb43de803d0922 0x1a420f853a80bf))))) (q (q (q (q (w 0x124402f88910cca 0xb43de803d0246 0x213435582da80bf 0x17c01687bd007a) (w 0x1541e2873a80c3 0x2b3419085ff066a 0x354c1b7815d1bbe 0x1ae16180770246)) (q (w 0x20e402f80611122 0xb43de803d1116 0xc33582e2807b 0x18600182e280bf) (w 0xb34105808d08d9 0x198418a40778006 0xc3d083650876 0x21e00181b30103))) (q (q (w 0xc239409b807a 0xe7426a80ec8177 0xb405d40c388f6 0x19201ec09b007a) (w 0x79a04dc4f51176 0x28aa063c0030072 0x13540c28015081e 0x284c64184e318a6)) (q (w 0x10fc6b382ab0232 0x21342618de90642 0x199c063820108f6 0x1ef40cd80171102) (w 0xf44498811005a 0x32c23d843a8197 0x19a445a40cb8006 0xf4043889281a3)))) (q (q (q (w 0xc3d0809a810f 0xb411788928137 0xf6001803d010e 0x20440658de10069) (w 0x21e01e802d0f7a 0xc20080391c1d 0x35e0bc87aa81ab 0x196c14480d50f72)) (q (w 0xc00b87b30072 0xa4670828881ab 0xa606a80170f66 0x35600b80d70f65) (w 0x26cc32d830b1375 0x3543dc40d78006 0xa2401680350052 0x32c043803d01ae))) (q (q (w 0xf401c837c8053 0x20fa016c003010e 0xc1a240d59bc2 0x5c463884281bb) (w 0x21f206fc0d7107e 0x5c280898913a2 0x3844c4886081c3 0x5c01680dd01be)) (q (w 0x35c06580350052 0x6a014c087007a 0x171423182370692 0x1e0c31b863d0346) (w 0x1e842ba80e70026 0x1ecc54285f70c06 0x333a016c0030f6a 0x3ec00a80210976)))))) (q (q (q (q (q (w 0x2401ec3bb0dc6 0x21e0878323008e 0x14420582af005a 0xb600181b30052) (w 0x1ecc27c84410191 0xa43dc8cc1113e 0x122c01e40cb8006 0x43c19180470012)) (q (w 0x6cc002802d0196 0x55c3d640098006 0x1b2c004402d8006 0x2601486910a36) (w 0x122c00181b3010d 0x2417a403d8006 0x26001802d007a 0x24016cae90051))) (q (q (w 0xc19183c8807b 0x1e842ba8268808f 0x17141f489db0516 0x141c3d980750376) (w 0x2a144d5889f07da 0x6cc33f86150f56 0x1a043c0030052 0x298c12b84cb034a)) (q (w 0x171420485f31896 0x153420f807508aa 0x21c3dc8cc10f66 0x1a4401e8289008e) (w 0x2424881b30052 0x17d401040098006 0x13e41a481a11b02 0x1754087889f1246)))) (q (q (q (w 0x2ee201ec00308f6 0x36040988635037a 0x17dc2e281a10eb2 0x2a14531803d09f2) (w 0x17541dd810f113e 0xf6001802908f6 0x9f404c817110f9 0x248c27c84fd069a)) (q (w 0x1444f8a8514c6 0xa423d85d50776 0xd0201ec03d0006 0x118c14588cb1182) (w 0xd3400d8285016a 0x1854029821d0692 0x26ac0d0810f000a 0x24ea00dc0030cfe))) (q (q (w 0x6c42c8033069a 0x13e428187911356 0x20f4542889f017a 0x19fc002803d10aa) (w 0x1a4428d86cb0012 0xc0c430403d8052 0x227c27c8099010f 0x13475240998006)) (q (w 0x11ec37980210732 0x26400183bb084e 0x6bc1ef404d8052 0x2e4400a889f09f2) (w 0x1a44026884f0872 0xf408780090052 0x71418a403d8006 0x7ec18d822305be))))) (q (q (q (q (w 0xd241a6828f13b6 0x16dc4ae821d1356 0xc33f8005150a 0x5420a8615009b) (w 0xa40878b910872 0x211c31240998006 0xdd41b783a3069a 0x13e428286010586)) (q (w 0x1b2444f8a85009a 0x105400286910132 0x43c5c88439002a 0xc014802d001e) (w 0x82007c009007a 0x11045b0814b0536 0x14c05e87b30f06 0x18543d6847b0f6a))) (q (q (w 0xf6001889f09f2 0x1eb401487ab05ea 0x2e5c3d740538006 0xd342e6871f0606) (w 0x26ac49d83750f56 0xb0c44f8a850c02 0x143d680530f72 0xc01487b50cfe)) (q (w 0x141c75d804c80a7 0x14c0148615113e 0x17343d540998006 0x180449d837511a6) (w 0x1ee4161889f150a 0x3c3da80530132 0x24014867f000a 0xc7424a882a8013)))) (q (q (q (w 0x19fc00284d105ce 0xf1c2b5400f8a0a 0xa4348841f00ea 0x1602029c0030366) (w 0x26ac24d40998146 0x1405acde90336 0x272405a40cb8cfe 0x20fc028867f1086)) (q (w 0xa4002883d108a 0x330401440b59092 0x211419b883e81af 0x12205ac0b501ae) (w 0x1dc010839d0126 0x15d40d1812104d2 0x102c0d987a10882 0x32c01440498006))) (q (q (w 0x19fc4e4800909d6 0x10fc6a140778052 0x18f403f8e4b010a 0x12400987930382) (w 0x2b342fb87a10aea 0x1a4436586bb1356 0x240d98139000a 0x218c2b880290cfe)) (q (w 0x1dc43380030816 0x32a03bc009016a 0x1dc42a884f1392 0x1de014867f0012) (w 0x240288879066d 0x220c19b40b580ee 0x2d603b8009016a 0x2d4430805110cd))))))) (q (q (q (q (q (q (w 0xcdc42740b580ee 0x2403b80b510aa 0x2d6424d8de880ef 0x19fc002819b1356) (w 0x32e6608336816b 0x35e30a80290506 0x10242fa81bf0191 0x107c03a805308aa)) (q (w 0x35c66088610a9a 0xc30a80290366 0x2154065884e8193 0x2403b80290192) (w 0x20b429d886080ef 0x2ba4433840b107e 0x32603b80090052 0xba423b87290981))) (q (q (w 0x51c459876f1656 0x140cd8c3b1b66 0x1dc01480030246 0x3a06bc0c90012) (w 0x227c38c86010b9a 0x1433f882d150a 0xe2400a84150246 0x218c2a887a10e56)) (q (w 0x1dc0018029107e 0x3e06480d70012 0xc00ac3031079 0x2ac32f859c80ef) (w 0x8c05f8183062a 0xdc4042816f0692 0xabc0028b1f06ea 0x19fc4d581b30816)))) (q (q (q (w 0xc3d08029159a 0x18bc20682a8810b 0x11ac11c85c5063e 0x69404281970f22) (w 0x1e8427485750026 0x146c0d986910606 0x17dc101889f09d6 0x1dc33f86bb0c06)) (q (w 0x176a009c0030052 0xa4c18d807785be 0x8741a4834d13b6 0x1427581b30026) (w 0x19fc35d84231356 0x4e0018029113e 0xc009830310b1 0x210a007c009001e))) (q (q (w 0x14ec04483210aee 0x4e091867f0d76 0x21642480290816 0x16dc17383a90831) (w 0xc7404489ab0642 0x48c33f882d0d76 0x3c01480850157 0x1dc326400f8012)) (q (w 0x103412a874f0e8a 0x2b346da8349069a 0x191c44f89951982 0x6cc2a8867f09d6) (w 0x210a03bc0030052 0x2ac3328013083e 0x14c71440858246 0xa4348854d00ea))))) (q (q (q (q (w 0x32600187a10366 0x3c03b80850051 0xc41c9400f8012 0x1243ce801d0d26) (w 0x212c0288005023e 0x76001800f0012 0x740a380490321 0x3c004819b00a2)) (q (w 0x21a401486910d96 0x76007888f001e 0x12633f88ad10fd 0x153420f80c308a9) (w 0x7401484410092 0x216c1818003001e 0xb400ec003001e 0x23a024c00f10d2))) (q (q (w 0xc3d085f503b6 0x48c060884a80a3 0x216004801d00ef 0x19542c8408f801e) (w 0x20dc3d0820f062a 0xdc41d083490bea 0x222060c0031bbe 0x45c106858f0742)) (q (w 0x13a444a80510c4e 0x3040ca81970f3a 0x1d40f4889f09f2 0x102c047887f0a9a) (w 0x7409181b30052 0xc0248009001e 0x3c042887e80a3 0x83c4fc8058810b)))) (q (q (q (w 0x17cc2fa827b07b2 0x1d402984550812 0x1a44042854d083e 0x2409181b30052) (w 0x14e0018051003a 0x13a4064888910fd 0x1444478053032a 0x24007801d1096)) (q (w 0x98c54d400f8092 0x210c5928eed163e 0x185c4ed401d908a 0x8040fd8a85163e) (w 0x20c4cc8147027a 0x145ab8559003a 0xda444f401d8006 0x12633f8eed163e))) (q (q (w 0x154400e85710ab2 0x11ac4c1401d8052 0x65c41e878f107e 0x3e434c40518336) (w 0xc6c32282e70d36 0x36ac13582ad06da 0x14e04182010dfa 0x144029808710a5)) (q (w 0x276a029c0030336 0x26ac1a6836d003e 0x13ac24186bb0c2e 0x15c402880830cfe) (w 0xa4002855100a6 0x21641818866803f 0xc00e819b003e 0x20fa00fc91f003b)))))) (q (q (q (q (q (w 0xdba00ac003002a 0xb640e2800305de 0xb0c00f819b002a 0x4e40078247003a) (w 0x2a44d240158012 0x1b5c23b8d3f1a4e 0x7609180050e6e 0x20c00e88450e35)) (q (w 0x2c7c459806f0ab2 0xa4091814712aa 0x4c2cb8842803b 0x1aa009c0290d3e) (w 0x1400988491642 0x13a40fb804c8027 0x3bc4c48861003f 0x740cd86ab1b3a))) (q (q (w 0x219a028c0290026 0x740cd8051003e 0xa40098d9d01de 0x4c2e1806a8027) (w 0x3c0048005002a 0xc8409e81488013 0x66c04180050402 0x211c4b6400f8006)) (q (w 0x13e465480a68027 0xc2c68667113e 0x2407180290b46 0x1ecc45687b8802b) (w 0x122c06786cc803b 0x5400e84df042a 0x5c01486910cfe 0x24333847b01c6)))) (q (q (q (w 0x24335811d0006 0x11040898290802b 0x7e001847b0c1e 0x1e84371405181c6) (w 0x240d98039018e 0x194c30740538006 0x213c36384e90ce6 0x15442d1883d001e)) (q (w 0xc004801710a6 0x3c4978858801f 0x14442980530402 0x3e0048017002a) (w 0x1e0a00ac003016d 0x6540d58051992e 0xa24363845900f2 0x166001849115d2))) (q (q (w 0x35409586530029 0x2624045406f8012 0x164574801700de 0x3c014800900a6) (w 0x7419383c880b3 0x2400b802d0512 0xa433f800f0922 0x26200ec00300b2)) (q (w 0x13e43cb87a10e56 0x1a7c430889f00fa 0x2ba40918009002e 0x3c00e80030052) (w 0x2ba41c2400980a6 0xc1ad830e801f 0xa600181ea803b 0xc5a016c0030629))))) (q (q (q (q (w 0xc3d040538006 0x1be001830a80b3 0x76203ac0030221 0xc17540798006) (w 0x21600183648107 0x23ea043c00311d1 0xc08b408b8006 0x266001843a811f)) (q (w 0x1212053c0030881 0xc1ac40a98006 0x3060018692816f 0xc22061c00311e9) (w 0xc25e40c78006 0x33e00184c88193 0x156a06bc00309ed 0xc2a940df8006))) (q (q (w 0x38e001830281c3 0x1632074c00308ad 0xc2ca40eb8006 0x3be00185f081db) (w 0x1742078c0030771 0xc2f540f38006 0x3de001860e81eb 0x136207cc00306f9)) (q (w 0xc08740fb8006 0x1e001800681fb 0x19a07fc003064d 0xc01c40678006) (w 0x41e00183228073 0x792086c0030361 0xc05c410f8006 0x40e00181028173)))) (q (q (q (w 0x376a088c00306f1 0xc20241138006 0xe001848a822b 0x2a141a6835506bd) (w 0x1af208bc21d113e 0xb208dc685095a 0xe45f1412185be 0x20e0418268824b)) (q (w 0x3be3d580ef1095 0x216a093c8111125 0x28445b8412987ce 0x164040809b091e) (w 0x136a040c00909ea 0x2bc046818d02ca 0xa6a046c1a3026e 0x68c04680210032))) (q (q (w 0x13e4073878305ae 0x1ee4053889f16b2 0x3d433f81070f6a 0x210c2508a2e8033) (w 0x26e00480fd08f6 0xe7c01b81a10215 0x91c12080030262 0x6600480050032)) (q (w 0x2cfc62680d10f65 0x2b5458d811907e2 0x1e0c58e8df50422 0x68c4b580e506ea) (w 0x3c4054838b032a 0x2adc27a808512de 0x331c3d887b50f56 0x11ec00280190d22)))))))) (q (q (q (q (q (q (q (w 0x11450740198012 0x11ec07e82410262 0x7402e40458012 0x43c0148093013a) (w 0x1e0c0d1808d0042 0xf427c850301ce 0x3d405387ab113e 0x1143da87b901f2)) (q (w 0x6a00cc0050032 0x227c5428b5909f2 0x20407a401b8cfe 0x2f43c8883d0036) (w 0x1eb442a88590116 0x1b42708b08803b 0x2d64073879101a6 0x3e40d0885d0cfe))) (q (q (w 0xa600480fd10aa 0x20f407c801b10b9 0x7401480bd0f22 0x643d6885910aa) (w 0x36c6374019800a 0xf0c2a48b3b168a 0xcec19b80b70292 0x9b405a8877109a)) (q (w 0xdc45668b1d09d6 0x240cd80c31bd2 0x21041c987948037 0x1874295401d8012) (w 0x15cc00e85571636 0x2d6c5ac819b066e 0x9b405b86871a56 0xdc458e84eb156e)))) (q (q (q (w 0xe2c0cd80c306ea 0x3c405481a30012 0x1a4423d84f5010a 0x2d64147401d8012) (w 0x1400e801a8053 0x1fc1c683d08037 0x149c1648b9708a2 0x1b6c38f80430e46)) (q (w 0x762a583d7084a 0xa633f80291509 0xf64c586f10e3d 0x2c7c136801d0051) (w 0x221c0cd837506e2 0x7600488751096 0x2a41c581a30ab9 0x212c23d84f501e2))) (q (q (w 0xd2400e80091126 0x1400d819b06e2 0x6e00480190186 0x1bac370802b0e79) (w 0x11e43a387450e46 0x76004819b0186 0x15241048e191b1d 0x2d145a7801d18de)) (q (w 0x2dc3438d2b16b6 0x2c7455b811f04da 0x37a415f8371159a 0x6c4288855016a) (w 0x6400280c30336 0x13d405440198012 0xe8459288608037 0x6fc2518107037a))))) (q (q (q (q (w 0x760018131008a 0x2e04010814b00ad 0xbc01884f90046 0x5240538b450182) (w 0x20fc05d833b016e 0x2c74566847b10d6 0x47c1ba837104da 0x1ebc42f8863057e)) (q (w 0x2e02011c009003a 0xcec1c88149005e 0x276c2a4883f039e 0x2a1438f84230dba) (w 0x47c0118b1f113e 0xdc415f8b1d04da 0x1ebc566886306ea 0x8e004885f003a))) (q (q (w 0x6e00480850035 0x29c02c808d0095 0x1a3c1b6805a8053 0x2a1427c84230052) (w 0x21ac33f83af113e 0x6540e0883f0036 0x743d78acd0046 0x213c433886308f6)) (q (w 0x1400c885f10d2 0x5dc06f40198012 0x42011c15518a6 0x4b4064802102ee) (w 0x11ec14880230266 0x41c1208cdd01fa 0x2f5c1f480328023 0x17c07a40238b8e)))) (q (q (q (w 0x18543da87b10046 0x26a014c009000a 0xa466380f51982 0x6541a3402b8032) (w 0x113c1cf852b0076 0x90400184cb0056 0x6401480fd19ba 0x32c01f40298012)) (q (w 0xaf415984eb0057 0xa4061819b06ea 0x1eea014c0090032 0x4c457340118022) (w 0x4455a887f0cd2 0x21d423d87bb0006 0xd5401e40038012 0x19fc1b88db5069a))) (q (q (w 0x66c42580d71126 0x1b3c01488870006 0xe00c80050c2a 0x460728db30055) (w 0x8c014c0d701e9 0x8e004885110aa 0x8c061819b0021 0x1b3c001885b10aa)) (q (w 0x2400c80050c2a 0x4600e87ae8007 0x28d426583490151 0x21ac0d1867f182a) (w 0x440a0879300c2 0xc42f884f08f6 0xe00480190c2a 0x8403a810f00a5)))))) (q (q (q (q (q (w 0xe4546401181c2 0x3da00cc00307ee 0x19e432980df0e72 0xfdc01a803900b2) (w 0x23ba00cc0190006 0x3304094401d8072 0x7442c80350cd6 0x3e400180190d9a)) (q (w 0x14200cc0030072 0x30c3dc8b870382 0x2400c800301fe 0x30c49180f4803b) (w 0x7454680ed0692 0x28bc26580370082 0x26407b801f13c2 0xc23d801900b2))) (q (q (w 0x4645ba401d8012 0x11ec07b829118a6 0x5c00e88610cce 0x1eca00ec0190006) (w 0x7e00487b1156a 0x5c00f833101d5 0x6400e80090c2a 0x2400c80c30006)) (q (w 0x7455a80188043 0x5c010886110be 0x1eb200ec0090006 0x6433583f50186) (w 0x24001801d109e 0x41c00787ba8007 0x665748002801f 0x3d4001800f01f1)))) (q (q (q (w 0x40c04180c6801f 0x3a00ec4210496 0xc6f0800315d2 0x8600680f4801f) (w 0x3c01c80f901e9 0x8e6f08002801f 0x640018de1001d 0x4542f481f2801f)) (q (w 0x19643308065005a 0x2404284f50036 0x34043888f0342 0x3d400687bb0006) (w 0xc6f08003001e 0x3f4039400d8032 0x53400b80ff00e2 0x5c007800301ea))) (q (q (w 0x88406a400d801a 0x340cd80030246 0x223a006c019001e 0x8c014400f8e2a) (w 0x6e00686150d9e 0x2443a87d710ed 0x6e00c801a8047 0x312014c61501d1)) (q (w 0x1854001849101d2 0x64004801b001a 0x29406e8868801b 0x219c006886b0006) (w 0x344358029001a 0x16f411f40198012 0x6e0918d530112 0x34248828910be))))) (q (q (q (q (w 0xa600c80090006 0x10d457e86490639 0x48c0ae833509a2 0x218c40e84910512) (w 0x171c52d8b031b0a 0x3442f80290006 0xe00480190cfe 0x21440018101009d)) (q (w 0x2443b800910e6 0x1ac40378a7a801b 0x26240a1864f0ca6 0x21b407f80390f62) (w 0x8c00b865b09ce 0x21dc362800d0922 0x2443980030a36 0x660718002801b))) (q (q (w 0x4ba014c00910a2 0xae0aa815b012a 0x3f400181070352 0xc600487b1005f) (w 0xce0268507113d 0xa401887b101fa 0x276a01ac009001a 0x141c149857705ce)) (q (w 0x1aec4d58321063a 0x19fc091889f1bbe 0x360068029006a 0xa636280630015) (w 0xa442c80fb0f71 0x38c02387ac8053 0x10dc18d40358006 0x108c2db820107ae)))) (q (q (q (w 0x19fc1d7889f150a 0x1640904037801a 0x7ec111831b038a 0x87408b836d0692) (w 0x16dc1d780370092 0x3d433f8035150a 0x3400280030052 0x36046db83828053)) (q (w 0x41c08481af03be 0xc005885c806b 0xe44344400b8032 0x1c7c16f86dd005a) (w 0x47c59683490c9a 0x97408d86810966 0x152410184110c22 0x16444f80030a36))) (q (q (w 0xa456688551032 0xde006867f1356 0x58c3c8809f04d1 0x1c1ba817f032e) (w 0x8741458b110692 0x13a433f8029022e 0x206400181a500b2 0x2c41e803710aa)) (q (w 0x6442c40078032 0x29bc66e4007800e 0x18e2005c0b901fa 0x1084058897908be) (w 0x1ecc329865d050e 0xd241f680a90306 0x1640d284070f56 0x14248851b09d2))))))) (q (q (q (q (q (q (w 0xe1434880030f6a 0x26ac00485f7020e 0x2a1444f85070a0a 0x1c08383850cfe) (w 0x6a407e802a8053 0xde01480030057 0x4406f810d14a9 0x1ecc1a48421003a)) (q (w 0x1aec28283ed080e 0x13a43d581f7113e 0x1ed4002851b00b2 0xebc1c280030cfe) (w 0xa401b83850cfe 0x1eea008c007001a 0x46008801d805e 0x377c2bb80d900d1))) (q (q (w 0x12440918d530642 0x3400d80068053 0x4400380290037 0xbe082884a8053) (w 0x1dc00340378012 0xc847118a848077 0xec43f84210112 0x124401b88930246)) (q (w 0x440148003000e 0xa601080068023 0x1dcc2eb81d50da9 0xb9c1bf860713b6) (w 0x107402a82930c92 0x245c18e815d0642 0x25745668ddf1aa6 0x3426b80290246)))) (q (q (q (w 0xcc003400d800e 0x4400680590053 0xce33080a8801b 0x454016827f03e5) (w 0xb600480590306 0x9201bceb70005 0x25c2748b651d22 0x3d400480030352)) (q (w 0x9600687bb006e 0x240478033018d 0xe7c0f981108067 0x2cc5e182490142) (w 0x11ac019825704c2 0x13a402c807d0f3a 0xc1238009034a 0x3409181390022))) (q (q (w 0xb2006c007004a 0x1ec00640118cc2 0xa4023400d8006 0x1c00180fd001e) (w 0x6c3dc4025801a 0x34003800f004a 0x3c07f83c8801f 0x1bc056401b8006)) (q (w 0x3c361865b121a 0x96004800d0006 0x3c00b8b7510f9 0x3400d87b90246) (w 0x2b046394007800e 0x123c033839f1d22 0x1c01c84e900b2 0x3c001802504be))))) (q (q (q (q (w 0x3643280078012 0x38c007c0090121 0xdc200dc0f50006 0xc44f892309da) (w 0xa601a8002804b 0x2fc43684a108e1 0x100c4b6817b0b8e 0xdd40ca83a30a8a)) (q (w 0xd5427c80290586 0x9444f85b70c02 0x185428d8cc1150a 0x1b240048003000e) (w 0x9600386150d22 0x298c27c84cb1891 0x9442885c7113e 0x6c34886c90006))) (q (q (w 0x6e00480070c2a 0x6e00d80190f59 0x36004800d10d9 0x33c07583310015) (w 0x5c003861501fe 0xc00d866b023a 0x4940be400b8012 0x1c00587b3003e)) (q (w 0x6c335811d002e 0x3c42e400b8006 0x52200dc0190006 0x1e4013811306da) (w 0x26b45a087070c4a 0xd341aa88ed0db6 0x8dc25686010bfe 0x2c44f8a8514c6)))) (q (q (q (w 0x6c2e388551032 0x2400c8851000e 0x3e00780028017 0x124c60a898d12d9) (w 0x3c42e85c7113e 0xc28d800b0586 0x21544288819000e 0x1e2005c0090032)) (q (w 0x354a007c6db0e0e 0x1c2fc800b0b62 0x6e010800a8033 0x2c00385ff1ad9) (w 0x357c6d181d4803f 0x180432482e702d6 0x354c18e832100aa 0x6c0918ddf02ba))) (q (q (w 0x259c00c83bd09ae 0x12440118007003e 0x6a00cc66b0016 0xef426b801900d6) (w 0xc6a00cc0070016 0x3c324800102d6 0x355421a8b410aae 0xd341aa85b70c02)) (q (w 0x298c11b8a85113e 0x330433f800b0b8e 0x2102000c019000e 0x2c00080310156) (w 0x4a000c0090032 0x24ec1ba834d0746 0x124c30084f90a0a 0x41618a85113e)))))) (q (q (q (q (w 0x1854364800b0006 0x19ac00c8691000e 0x5c0064001800a 0x16004800110ea) (w 0x1401c865b02f9 0xc43a801710da 0x160048001000e 0x3601c81070f75)) (q (w 0x2c2488039005d 0x3e400480030002 0x1c11680ee801f 0x400180050016) (w 0x5c01587b28027 0x36000800d0006 0x3200bc0010039 0xe7a006c0170026))) (q (q (w 0x28c2338c0f019a 0x1e7427c823d0a86 0x69442588b1113e 0x185400184e900b2) (w 0x2c09180070002 0x185401c86c90012 0x146c000800f024e 0x2600680070006)) (q (w 0x3cc1c581c519f1 0x13a402c8015091e 0x49c0048003000e 0x4001851b001e) (w 0x6940084009800a 0x2c0c27480150692 0x146c0008127000e 0x2404080050006)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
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
  intro h27 h28 h32 h44 h52 h58 h59 h63 h64 h78 h79 h91 h96 h100 h106 h108 h122 h127 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2691715 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4038 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u27 Z945 27),(R u101 Z1932 101),(R u63 Z2815 63)⟩,⟨⟨Z160,Z4152,Z160,Z160⟩,(R u85 Z1109 85),(R u121 Z2102 121),(R u57 Z3111 57)⟩,⟨(R u106 (R u78 Z492 78) 106),Z1316,(R u63 Z2388 63),Z3470⟩,⟨(R u78 Z721 78),(R u37 (R u1 Z1678 1) 37),Z2623,Z3868⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4087,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1010 u28 28) u148 148),(R u37 Z1971 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u78 Z288 78),(R u85 Z1167 85),(R Z2217 u108 108),Z3187⟩,⟨Z521,(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),Z2444,Z3525⟩,⟨(R u79 (R u78 Z804 78) 79),Z1765,Z2682,Z3921⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4106 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1035,Z2016,(R u57 Z2923 57)⟩,⟨Z371,(R u32 Z1199 32),(R u101 Z2311 101),Z3301⟩,⟨Z576,(R u85 Z1487 85),(R Z2484 u108 108),Z3665⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1814 u100 100),(R u101 (R u85 Z2745 85) 101),Z3984⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4134,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1066 85),Z2046,(R u121 Z2944 121)⟩,⟨(R u1 Z421 1),(R u57 (R u27 Z1239 27) 57),(R u106 (R u78 Z2362 78) 106),Z3327⟩,⟨(R u79 (R u78 Z645 78) 79),(R u78 Z1543 78),Z2579,Z3755⟩,⟨Z921,(R u101 Z1891 101),Z2790,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4043,(R u1 Z11 1),(R u1 Z11 1)⟩,Z959,(R u101 Z1937 101),Z2838⟩,⟨⟨Z164,Z4157,Z164,Z164⟩,Z1128,(R (R (R u106 Z2166 106) u108 108) u122 122),(R u121 Z3137 121)⟩,⟨(R u106 (R u78 Z498 78) 106),Z1325,(R Z2404 u15 15),Z3491⟩,⟨(R u79 Z765 79),(R u101 (R u65 Z1704 65) 101),Z2639,Z3901⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4091,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1985 101),Z2896⟩,⟨(R u78 Z293 78),(R u85 Z1171 85),(R Z2221 u108 108),Z3200⟩,⟨(R Z534 u15 15),Z1440,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3613⟩,⟨(R u79 Z810 79),Z1774,Z2691,Z3927⟩⟩,⟨⟨⟨Z87,(R Z4110 u100 100),Z87,Z87⟩,Z1039,Z2023,(R u57 Z2927 57)⟩,⟨Z400,Z1205,Z2325,(R (R Z3312 u96 96) u127 127)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1500,(R u57 Z2490 57),Z3689⟩,⟨Z896,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2765,(R Z3994 u100 100)⟩⟩,⟨⟨⟨Z139,Z4138,Z139,Z139⟩,(R u85 (R Z1075 u69 69) 85),Z2053,(R u121 Z3039 121)⟩,⟨(R u65 Z443 65),(R u57 (R u27 Z1251 27) 57),(R u106 (R u78 Z2368 78) 106),Z3359⟩,⟨(R u79 Z657 79),(R Z1548 u96 96),(R Z2589 u122 122),Z3774⟩,⟨Z925,(R u101 Z1896 101),Z2794,(R Z4022 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4047,(R u65 Z21 65),(R u65 Z21 65)⟩,Z981,(R u101 Z1941 101),(R Z2856 u127 127)⟩,⟨⟨Z178,Z4163,Z178,Z178⟩,(R u21 Z1141 21),Z2170,Z3158⟩,⟨(R u78 Z502 78),(R Z1337 u122 122),(R u79 Z2415 79),Z3501⟩,⟨(R u79 Z775 79),Z1728,Z2644,Z3908⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4095,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1022,(R u101 Z1995 101),Z2903⟩,⟨Z333,(R u32 Z1190 32),(R u37 Z2284 37),(R Z3207 u122 122)⟩,⟨(R u79 Z545 79),(R (R Z1445 u91 91) u96 96),Z2470,Z3639⟩,⟨(R u78 Z818 78),Z1787,(R Z2698 u100 100),Z3932⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4125,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1046 21),Z2029,(R u121 Z2936 121)⟩,⟨Z404,Z1220,(R (R Z2351 u14 14) u42 42),Z3317⟩,⟨Z612,(R u32 Z1511 32),Z2541,Z3701⟩,⟨Z900,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2769,Z4001⟩⟩,⟨⟨⟨Z150,Z4143,Z150,Z150⟩,(R u21 Z1081 21),(R Z2060 u100 100),Z3096⟩,⟨Z462,(R Z1282 u91 91),(R u106 Z2372 106),Z3417⟩,⟨(R u78 Z706 78),(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160),Z2594,Z3817⟩,⟨Z930,Z1905,Z2802,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4083,(R u65 Z26 65),(R u65 Z26 65)⟩,Z989,(R u37 Z1960 37),Z2863⟩,⟨(R Z190 u100 100),(R u85 Z1157 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z512,(R u27 Z1355 27),(R Z2429 u127 127),Z3519⟩,⟨Z795,(R u106 Z1756 106),Z2675,Z3913⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4099,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1030,(R u101 Z1999 101),Z2908⟩,⟨(R u79 Z344 79),Z1195,(R Z2299 u173 173),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z565,(R (R Z1470 u31 31) u157 157),Z2477,Z3649⟩,⟨(R u21 (R u1 Z847 1) 21),Z1809,(R u37 (R u21 Z2719 21) 37),Z3936⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4129,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1061 85),Z2034,(R u121 Z2940 121)⟩,⟨(R u1 Z414 1),(R Z1229 u96 96),(R u106 Z2356 106),Z3322⟩,⟨(R Z616 u108 108),(R Z1525 u14 14),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3746⟩,⟨Z904,(R u37 Z1882 37),Z2775,Z4008⟩⟩,⟨⟨⟨Z156,Z4148,Z156,Z156⟩,(R u85 Z1104 85),(R Z2086 u42 42),(R (R Z3102 u108 108) u122 122)⟩,⟨(R u78 Z486 78),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2382,Z3427⟩,⟨(R u78 Z714 78),Z1659,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3824⟩,⟨Z936,(R u37 Z1910 37),(R u63 Z2811 63),Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4040,(R u1 Z5 1),(R u1 Z5 1)⟩,Z946,(R u101 Z1933 101),(R u63 Z2823 63)⟩,⟨⟨Z161,Z4154,Z161,Z161⟩,(R u85 Z1110 85),(R u121 Z2106 121),(R u57 Z3112 57)⟩,⟨(R u106 Z495 106),Z1317,(R u63 Z2390 63),Z3471⟩,⟨(R u78 Z723 78),(R u101 (R u65 Z1692 65) 101),Z2626,Z3895⟩⟩,⟨⟨⟨Z35,Z4088,Z35,Z35⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1972 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z289,(R u85 Z1168 85),(R Z2218 u108 108),Z3192⟩,⟨(R u27 Z522 27),Z1434,Z2450,Z3545⟩,⟨(R u79 (R u78 Z805 78) 79),Z1770,Z2684,Z3922⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4107 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1036,Z2017,(R u57 Z2924 57)⟩,⟨(R Z375 u136 136),(R u32 Z1200 32),(R u101 Z2316 101),Z3302⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u85 Z1488 85),Z2485,Z3666⟩,⟨(R u85 (R u65 Z875 65) 85),Z1822,(R u101 (R u85 Z2746 85) 101),Z3989⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4135,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1068 85),Z2047,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u65 Z434 65),(R u57 Z1242 57),(R u78 Z2365 78),Z3328⟩,⟨(R u79 (R u78 Z647 78) 79),Z1544,Z2583,Z3756⟩,⟨Z922,(R u101 Z1892 101),Z2791,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4044,(R u1 Z16 1),(R u1 Z16 1)⟩,Z968,(R u101 Z1938 101),Z2839⟩,⟨⟨Z172,Z4158,Z172,Z172⟩,Z1129,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z3138 121)⟩,⟨Z499,Z1326,Z2409,Z3495⟩,⟨(R u79 Z771 79),Z1712,Z2641,Z3904⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4092,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1016,(R u101 Z1986 101),Z2897⟩,⟨(R Z296 u69 69),Z1182,Z2222,Z3204⟩,⟨(R u79 Z539 79),(R (R Z1441 u91 91) u96 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3632⟩,⟨(R u79 Z812 79),Z1775,(R Z2694 u100 100),(R Z3928 u100 100)⟩⟩,⟨⟨⟨Z88,(R Z4111 u100 100),Z88,Z88⟩,Z1040,Z2025,(R u57 Z2928 57)⟩,⟨Z401,Z1214,Z2329,(R (R Z3313 u96 96) u127 127)⟩,⟨Z594,(R u32 Z1501 32),Z2511,Z3690⟩,⟨Z897,(R (R Z1840 u44 44) u164 164),Z2766,Z3997⟩⟩,⟨⟨⟨Z141,Z4139,Z141,Z141⟩,(R u21 Z1077 21),Z2057,Z3052⟩,⟨(R u65 Z446 65),(R u121 Z1268 121),Z2369,Z3390⟩,⟨(R u78 Z700 78),(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z2591 u122 122),Z3810⟩,⟨Z926,(R u101 Z1898 101),Z2796,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4048,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z983 u91 91),Z1957,(R Z2858 u127 127)⟩,⟨⟨Z179,Z4165,Z179,Z179⟩,(R u21 Z1142 21),Z2181,Z3166⟩,⟨(R u106 (R u78 Z503 78) 106),(R Z1338 u122 122),(R u79 Z2417 79),Z3505⟩,⟨(R u79 Z776 79),(R Z1734 u42 42),Z2645,Z3909⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4096,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1023,(R u101 Z1996 101),Z2904⟩,⟨(R u79 Z334 79),(R u32 Z1191 32),(R u37 Z2287 37),(R Z3209 u122 122)⟩,⟨Z547,Z1447,Z2471,Z3641⟩,⟨Z821,Z1788,Z2700,Z3933⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4126,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1050 21),Z2030,(R u121 Z2937 121)⟩,⟨Z405,Z1221,(R (R Z2352 u14 14) u42 42),Z3318⟩,⟨(R Z613 u108 108),(R u32 Z1513 32),Z2548,Z3703⟩,⟨Z901,(R u37 Z1874 37),Z2770,Z4002⟩⟩,⟨⟨⟨Z151,Z4144,Z151,Z151⟩,(R u21 Z1083 21),Z2064,(R (R Z3099 u108 108) u122 122)⟩,⟨Z473,Z1288,(R u106 (R u78 Z2373 78) 106),Z3418⟩,⟨(R u78 Z709 78),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z2607,Z3820⟩,⟨Z932,(R u37 Z1906 37),Z2803,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4084,(R u65 Z27 65),(R u65 Z27 65)⟩,Z990,(R u37 Z1961 37),Z2869⟩,⟨(R Z191 u100 100),(R u85 Z1158 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u27 Z515 27),(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),Z2435,Z3521⟩,⟨(R u32 Z796 32),Z1757,Z2677,Z3914⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4100,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1031,(R u101 Z2000 101),Z2909⟩,⟨(R u79 Z346 79),(R u32 Z1196 32),(R u101 Z2304 101),(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨Z566,(R u85 Z1475 85),Z2481,Z3651⟩,⟨(R u21 (R u1 Z849 1) 21),Z1810,(R u37 (R u21 Z2720 21) 37),Z3937⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4130,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1062 85),Z2035,(R u121 Z2941 121)⟩,⟨(R u1 Z415 1),(R Z1230 u96 96),Z2358,Z3323⟩,⟨(R Z617 u108 108),(R u78 Z1532 78),(R (R Z2564 u52 52) u178 178),Z3747⟩,⟨Z906,(R u37 (R Z1888 u5 5) 37),Z2776,Z4009⟩⟩,⟨⟨⟨Z157,Z4149,Z157,Z157⟩,(R u85 Z1106 85),(R u121 (R u106 Z2093 106) 121),(R (R Z3104 u108 108) u122 122)⟩,⟨Z488,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2383,Z3428⟩,⟨(R u78 Z718 78),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3825⟩,⟨(R u27 Z941 27),(R u37 Z1911 37),Z2812,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4041,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u27 Z954 27),(R u101 Z1934 101),(R u63 Z2824 63)⟩,⟨⟨Z162,Z4155,Z162,Z162⟩,(R u85 Z1111 85),(R u106 Z2152 106),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u78 Z496 78),Z1319,(R u63 Z2394 63),Z3475⟩,⟨(R u79 Z759 79),(R u101 (R u65 Z1698 65) 101),Z2630,Z3899⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4089,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1974 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u78 Z290 78),(R u85 Z1169 85),(R Z2219 u108 108),Z3198⟩,⟨(R u27 Z528 27),Z1435,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3546⟩,⟨(R u79 (R u78 Z807 78) 79),Z1771,Z2686,Z3923⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4108 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1037,Z2019,(R u57 Z2925 57)⟩,⟨Z386,Z1201,(R u101 Z2317 101),Z3304⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u85 Z1490 85),(R Z2486 u108 108),Z3668⟩,⟨Z883,Z1825,Z2753,Z3991⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4136,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1069 85),Z2051,(R u121 Z3027 121)⟩,⟨(R u65 Z437 65),(R u57 Z1245 57),(R u106 Z2366 106),Z3353⟩,⟨(R u79 (R u78 Z648 78) 79),(R u78 Z1545 78),Z2586,Z3757⟩,⟨Z923,(R u101 Z1894 101),Z2792,Z4020⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4045,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z969,(R u101 Z1939 101),Z2842⟩,⟨⟨Z173,Z4159,Z173,Z173⟩,(R u21 Z1130 21),(R (R u106 Z2168 106) u122 122),(R u121 Z3150 121)⟩,⟨(R u106 Z500 106),Z1328,(R u79 Z2412 79),Z3496⟩,⟨(R u79 Z772 79),Z1724,Z2642,Z3905⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4093,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1017,(R u101 Z1987 101),Z2900⟩,⟨(R (R Z326 u5 5) u15 15),(R u32 Z1187 32),(R u37 Z2278 37),(R Z3205 u122 122)⟩,⟨Z542,(R (R Z1442 u91 91) u96 96),Z2464,Z3633⟩,⟨(R u78 Z814 78),Z1782,(R Z2696 u100 100),Z3930⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4112 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1041,Z2026,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z402,Z1215,Z2332,(R (R Z3314 u96 96) u127 127)⟩,⟨Z599,(R u32 Z1504 32),(R u121 Z2516 121),Z3694⟩,⟨Z898,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2767,Z3998⟩⟩,⟨⟨⟨Z148,Z4141,Z148,Z148⟩,(R u21 Z1078 21),(R Z2058 u100 100),Z3083⟩,⟨Z455,(R u121 Z1271 121),(R u78 Z2370 78),Z3412⟩,⟨(R u78 Z703 78),(R u32 Z1620 32),(R Z2592 u122 122),Z3811⟩,⟨Z927,(R u101 Z1901 101),Z2797,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4079 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z984 u91 91),Z1958,Z2859⟩,⟨Z181,(R (R Z1154 u31 31) u151 151),Z2183,Z3178⟩,⟨(R u106 (R u78 Z504 78) 106),(R Z1339 u122 122),(R u79 Z2421 79),Z3506⟩,⟨Z777,(R Z1737 u42 42),Z2646,Z3910⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4097,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1027,(R u101 Z1997 101),Z2906⟩,⟨(R u79 Z335 79),Z1192,(R u37 Z2290 37),(R Z3210 u122 122)⟩,⟨(R u79 Z551 79),(R u21 Z1452 21),Z2475,Z3644⟩,⟨(R u21 (R u1 Z836 1) 21),Z1791,(R u37 (R u21 Z2710 21) 37),Z3934⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4127,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2031,(R u121 Z2938 121)⟩,⟨(R u1 Z408 1),Z1224,(R (R Z2354 u14 14) u42 42),Z3319⟩,⟨(R Z614 u108 108),(R u32 Z1515 32),Z2560,Z3706⟩,⟨Z902,(R u37 Z1875 37),Z2771,Z4004⟩⟩,⟨⟨⟨Z152,Z4145,Z152,Z152⟩,(R u21 Z1085 21),(R u57 Z2076 57),(R Z3100 u122 122)⟩,⟨(R (R Z481 u14 14) u42 42),Z1305,(R u106 (R u78 Z2374 78) 106),Z3424⟩,⟨(R u78 Z712 78),(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160),Z2610,Z3821⟩,⟨Z933,(R u37 Z1907 37),Z2804,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4085,(R u65 Z31 65),(R u65 Z31 65)⟩,Z995,(R u37 Z1969 37),Z2875⟩,⟨(R u78 Z284 78),(R u85 Z1159 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z516,(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),Z2437,Z3522⟩,⟨(R u32 Z797 32),(R u106 Z1758 106),Z2678,Z3915⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4104 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1032,Z2009,Z2910⟩,⟨(R Z349 u69 69),(R u32 Z1197 32),(R u101 Z2307 101),(R (R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨Z567,(R u85 Z1481 85),(R Z2482 u108 108),Z3661⟩,⟨(R u85 (R u65 Z862 65) 85),Z1811,(R u101 (R u85 Z2736 85) 101),Z3938⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4131,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1064 85),Z2036,(R u121 Z2942 121)⟩,⟨(R u1 Z417 1),(R Z1232 u96 96),(R u78 Z2359 78),Z3325⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1533,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3752⟩,⟨Z908,(R u101 Z1889 101),Z2777,Z4010⟩⟩,⟨⟨⟨Z158,Z4150,Z158,Z158⟩,(R u85 Z1107 85),(R u121 (R u106 Z2096 106) 121),Z3105⟩,⟨(R u106 Z489 106),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u63 Z2385 63),Z3443⟩,⟨(R u78 Z719 78),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3854⟩,⟨Z943,(R u37 Z1913 37),Z2813,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4042,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u27 Z956 27),(R u101 Z1936 101),Z2829⟩,⟨⟨Z163,Z4156,Z163,Z163⟩,(R u85 Z1112 85),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u78 Z497 78),Z1322,(R u63 Z2399 63),Z3488⟩,⟨(R u79 Z764 79),(R u101 (R u65 Z1703 65) 101),Z2636,Z3900⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4090,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z1983 u167 167),Z2887⟩,⟨(R u78 Z291 78),(R u85 Z1170 85),(R Z2220 u108 108),Z3199⟩,⟨(R u27 Z532 27),Z1436,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3602⟩,⟨(R u79 Z808 79),Z1773,Z2688,Z3926⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4109 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1038,Z2022,(R u57 Z2926 57)⟩,⟨Z397,(R u32 Z1202 32),(R u101 Z2320 101),Z3307⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u85 Z1493 85),(R Z2487 u108 108),Z3670⟩,⟨Z894,Z1831,Z2764,Z3992⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4137,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1073 85),Z2052,(R u121 Z3028 121)⟩,⟨(R u65 Z440 65),(R u57 (R u27 Z1248 27) 57),(R u106 Z2367 106),Z3357⟩,⟨(R u78 Z654 78),(R u78 Z1546 78),(R Z2588 u122 122),Z3773⟩,⟨Z924,(R u101 Z1895 101),Z2793,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4046,(R u65 Z19 65),(R u65 Z19 65)⟩,Z972,(R u101 Z1940 101),Z2851⟩,⟨⟨Z175,Z4162,Z175,Z175⟩,(R u21 Z1133 21),(R (R (R u106 Z2169 106) u108 108) u122 122),(R Z3155 u127 127)⟩,⟨(R u106 Z501 106),(R Z1336 u122 122),Z2413,Z3500⟩,⟨(R u79 Z773 79),Z1725,Z2643,(R Z3906 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4094,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1020,(R u101 Z1988 101),Z2902⟩,⟨(R u79 Z331 79),Z1189,(R u37 Z2281 37),(R Z3206 u122 122)⟩,⟨(R u79 Z543 79),(R (R Z1443 u91 91) u96 96),Z2469,Z3635⟩,⟨(R u78 Z816 78),Z1785,(R Z2697 u100 100),Z3931⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4124,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1044 21),Z2028,(R u121 Z2935 121)⟩,⟨Z403,Z1218,Z2343,(R (R Z3315 u96 96) u127 127)⟩,⟨Z603,Z1507,Z2537,Z3697⟩,⟨Z899,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2768,Z4000⟩⟩,⟨⟨⟨Z149,Z4142,Z149,Z149⟩,(R u21 Z1080 21),(R Z2059 u100 100),Z3085⟩,⟨Z459,(R u121 Z1280 121),(R u78 Z2371 78),Z3415⟩,⟨(R u78 Z705 78),(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),(R Z2593 u122 122),Z3816⟩,⟨Z929,(R u101 (R Z1904 u69 69) 101),Z2798,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4080 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z988 u91 91),(R u37 Z1959 37),Z2862⟩,⟨Z184,(R u85 Z1156 85),Z2188,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u106 Z505 106),(R Z1340 u122 122),(R u79 Z2426 79),Z3517⟩,⟨(R u32 Z794 32),(R u106 Z1755 106),Z2674,Z3911⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4098,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1028,(R u101 Z1998 101),Z2907⟩,⟨(R u79 Z343 79),(R u32 Z1193 32),(R u37 Z2291 37),(R u63 Z3225 63)⟩,⟨(R u79 Z556 79),(R u21 Z1456 21),Z2476,Z3645⟩,⟨(R u21 (R u1 Z842 1) 21),Z1808,(R u37 (R u21 Z2716 21) 37),Z3935⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4128,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1060 85),Z2033,(R u121 Z2939 121)⟩,⟨(R u1 Z411 1),Z1227,(R (R Z2355 u14 14) u42 42),Z3321⟩,⟨(R Z615 u108 108),Z1518,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3742⟩,⟨Z903,(R u37 Z1878 37),Z2772,Z4007⟩⟩,⟨⟨⟨Z155,Z4146,Z155,Z155⟩,(R u85 Z1103 85),(R u57 Z2080 57),(R (R Z3101 u108 108) u122 122)⟩,⟨(R (R Z484 u14 14) u42 42),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u78 Z2375 78),Z3425⟩,⟨(R u78 Z713 78),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2613,Z3823⟩,⟨Z934,(R u37 Z1908 37),Z2806,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4086,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1001,(R u37 Z1970 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u78 Z287 78),(R u85 Z1166 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3186⟩,⟨(R u27 Z520 27),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2439,Z3524⟩,⟨(R (R Z799 u14 14) u15 15),(R Z1761 u100 100),Z2680,Z3916⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4105 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1033,Z2011,Z2911⟩,⟨Z353,Z1198,(R u101 Z2310 101),(R (R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨Z570,(R u85 Z1482 85),(R Z2483 u108 108),Z3663⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1813 u100 100),(R u101 (R u85 Z2742 85) 101),Z3982⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4133,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1065 85),Z2045,(R u121 Z2943 121)⟩,⟨(R u1 Z420 1),Z1235,(R u106 Z2361 106),Z3326⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u78 Z1536 78),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3753⟩,⟨Z920,(R u101 Z1890 101),Z2778,Z4012⟩⟩,⟨⟨⟨Z159,Z4151,Z159,Z159⟩,(R u85 Z1108 85),(R u121 (R u106 Z2100 106) 121),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u78 Z491 78),Z1315,Z2387,Z3447⟩,⟨(R u78 Z720 78),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3866⟩,⟨(R u27 Z944 27),(R Z1931 u166 166),(R u63 Z2814 63),Z4037⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
