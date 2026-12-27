import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2720998 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1474612) (lf 57349) (lf 57349)) (lf 35737416622097) (lf 8855446076609906966672) (lf 141303419347121)) (node (node (lf 26940249612297) (lf 136354743648356) (lf 26940249612297) (lf 26940249612297)) (lf 4094124083) (lf 136904298930329) (lf 141304224653501)) (node (lf 119307280507029) (lf 35738289143856) (lf 53332690051105) (lf 3195149)) (node (lf 12282355879) (lf 1794253) (lf 68727060930637) (lf 3342667))) (node (node (node (lf 11074084997) (lf 125356405981236) (lf 11074084997) (lf 11074084997)) (lf 16174686381) (lf 51132995625029) (lf 2056439)) (node (lf 10403111059) (lf 68723839311917) (lf 68725718605909) (lf 140203773386943)) (node (lf 12684894363) (lf 1153027620096835744) (lf 15504023779) (lf 3195173)) (node (lf 11141415048) (lf 15906611405) (lf 139104127393965) (lf 3293535))) (node (node (node (lf 13355786375) (lf 116561118134336) (lf 13355786375) (lf 13355786375)) (lf 12550856883) (lf 52232641470487) (lf 17114783959)) (node (lf 12147925125) (lf 16980123837) (lf 123709890928845) (lf 141304358772929)) (node (lf 10805780625) (lf 56630687948871) (lf 129757741858980) (lf 3178801)) (node (lf 7315365933) (lf 16040730831) (lf 13503584176538181550126) (lf 3285391))) (node (node (node (lf 9731907717) (lf 139652204838996) (lf 9731907717) (lf 9731907717)) (lf 34638307680279) (lf 136903762043093) (lf 8523833403)) (node (lf 100615582834835) (lf 11732696719070832541742) (lf 69825364451415) (lf 9482761497348356702400)) (node (lf 11611185285) (lf 14564335815) (lf 1108016365720846534) (lf 3326271)) (node (lf 3154436111) (lf 12396716465226540220432) (lf 1974385) (lf 136349106503696)))) (node (node (node (node (lf 1106053) (lf 1753174) (lf 1106053) (lf 1106053)) (lf 62126769446957) (lf 5704933395) (lf 1153054011731837104)) (node (node (lf 6493974569610265067656) (lf 136354877866086) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8254906427) (lf 6376104027) (lf 1139548160517701820)) (node (lf 720660063086346376) (lf 35738154827808) (lf 53332622934048) (lf 3227927)) (node (lf 15503646887) (lf 5436448837) (lf 13429788193594314358860) (lf 3293521))) (node (node (node (lf 13221798021) (lf 138550545711156) (lf 13221798021) (lf 13221798021)) (lf 16174686353) (lf 50583239802948) (lf 2056419)) (node (lf 10268876947) (lf 11658900734477227950124) (lf 68725718556749) (lf 9445881521099197104318)) (node (lf 14832378005) (lf 55531042021381) (lf 59930162520101) (lf 3162407)) (node (lf 483375) (lf 5436465223) (lf 1957999) (lf 3228003))) (node (node (node (lf 11208417415) (lf 126456722931776) (lf 11208417415) (lf 11208417415)) (lf 33538661834789) (lf 51682885648406) (lf 16577650871)) (node (lf 7822230218758660702340) (lf 16980091053) (lf 15101305037) (lf 141304224686305)) (node (lf 15100813457) (lf 14430101703) (lf 1892455) (lf 3309873)) (node (lf 15906250925) (lf 13893165199) (lf 140203907735759) (lf 3187075))) (node (node (node (lf 10268844169) (lf 131955757547606) (lf 10268844169) (lf 10268844169)) (lf 34088551858198) (lf 123709622509721) (lf 16980598971)) (node (lf 118209782161559) (lf 140200686117047) (lf 12913288357382577635406) (lf 3227907)) (node (lf 15369281669) (lf 14564335753) (lf 1108016365720617126) (lf 3227973)) (node (lf 4058562945784431820814) (lf 14027448465) (lf 62129454063665) (lf 98966247473176)))) (node (node (node (node (lf 1089541) (lf 1966192) (lf 1089541) (lf 1089541)) (lf 11216124826914795126800) (lf 14430150867) (lf 1153054011597390000)) (node (node (lf 7674638256168252850312) (lf 139654083887216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16845889723) (lf 8255168603) (lf 69827243663423)) (node (lf 972865490711134344) (lf 141300197744817) (lf 8302034753247350751392) (lf 3162395)) (node (lf 127005875298439) (lf 7315497029) (lf 139104396091621) (lf 3293523))) (node (node (node (lf 2617319431) (lf 117659958689846) (lf 2617319431) (lf 2617319431)) (lf 3959857203) (lf 119311307415701) (lf 1859763)) (node (lf 14295408787) (lf 12685107381) (lf 12839492372788973043788) (lf 141304359002353)) (node (lf 990895282853200012) (lf 15369609413) (lf 59930162274341) (lf 3309863)) (node (lf 1532079) (lf 7449731143) (lf 69826572574799) (lf 3228009))) (node (node (node (lf 1122313) (lf 139650862661696) (lf 1122313) (lf 1122313)) (lf 4026966052) (lf 9076798002144061571270) (lf 140754200477912)) (node (lf 30238247673863) (lf 35738356211759) (lf 16980353237) (lf 141303956250817)) (node (lf 123708011454617) (lf 14430036103) (lf 61029808365607) (lf 3326259)) (node (lf 15906349229) (lf 1712209) (lf 140203773452463) (lf 83572547584016))) (node (node (node (lf 1207006484530044932) (lf 125359358771296) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 855784546461073558) (lf 15101272277) (lf 2072701)) (node (lf 963853893275631750) (lf 864796144299327662) (lf 140202833862871) (lf 3318163)) (node (lf 1026919682631049348) (lf 118760544960648) (lf 66528037642343) (lf 3227975)) (node (lf 12819226791) (lf 16174948557) (lf 508967238012370992) (lf 117657945423896)))) (node (node (node (node (lf 2483134469) (lf 100067638165556) (lf 2483134469) (lf 2483134469)) (lf 132504104607919) (lf 14430134419) (lf 811091)) (node (lf 5570224147) (lf 68723839311931) (lf 9224371956933029675162) (lf 69827176546366)) (node (lf 12550627475) (lf 1153027620231151792) (lf 9445746396616225063072) (lf 3244321)) (node (lf 11879620745) (lf 14832771277) (lf 139104396091565) (lf 3293533))) (node (node (node (lf 4764917767) (lf 131953610063926) (lf 4764917767) (lf 4764917767)) (lf 11289668611578937106450) (lf 990909030104334484) (lf 16712130791)) (node (lf 14295441557) (lf 12953559221) (lf 15101305051) (lf 141304358969569)) (node (lf 53328528744465) (lf 125908377247941) (lf 486445941139210276) (lf 3244331)) (node (lf 4094042157) (lf 7449731087) (lf 61029808201775) (lf 3309933))) (node (node (node (lf 9731907719) (lf 126458065109076) (lf 9731907719) (lf 9731907719)) (lf 99517749035156) (lf 9076798002144061472918) (lf 8523849851)) (node (lf 47832446984199) (lf 69823216672815) (lf 69825498701915) (lf 9482770506747171700928)) (node (lf 55528894275589) (lf 127008023044231) (lf 495453140528414758) (lf 3326269)) (node (lf 3288719399) (lf 62128917192781) (lf 1144046262788341934) (lf 117657408552976))) (node (node (node (lf 1216014783430647814) (lf 138553498501216) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1107989974220062870) (lf 14564368537) (lf 68727664902236)) (node (lf 1677901832) (lf 35738356260913) (lf 1008928926708973774) (lf 3211529)) (node (lf 56628540137479) (lf 745549) (lf 1941613) (lf 3195211)) (node (lf 16040583343) (lf 16175079633) (lf 132507192107185) (lf 131951596797976))))) (node (node (node (node (node (lf 155653) (lf 1490998) (lf 155653) (lf 155653)) (lf 62126769446959) (lf 1728595) (lf 132507057660081)) (node (node (lf 1771031555610981269512) (lf 138553766936676) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 8254890043) (lf 16711884953) (lf 1153060609606910172)) (node (lf 119307817394327) (lf 35738289143840) (lf 53332689952801) (lf 3293453)) (node (lf 11745419399) (lf 1794255) (lf 68727060930605) (lf 3178833))) (node (node (node (lf 13221568645) (lf 126455917625396) (lf 13221568645) (lf 13221568645)) (lf 132504104607917) (lf 50583239802948) (lf 2023651)) (node (lf 12013723795) (lf 68723570810925) (lf 53332555767885) (lf 9445881521099734106334)) (node (lf 10403094669) (lf 1613893) (lf 15436906723) (lf 3227941)) (node (lf 11812520072) (lf 15906480269) (lf 1080994217999302828) (lf 3318163))) (node (node (node (lf 10134610055) (lf 117660629778496) (lf 10134610055) (lf 10134610055)) (lf 12282388627) (lf 47834326425623) (lf 17114783927)) (node (lf 14295408773) (lf 12685058221) (lf 139103322218709) (lf 141304224751857)) (node (lf 12953329817) (lf 56630687883271) (lf 125909249589412) (lf 3211569)) (node (lf 3984766962290204639244) (lf 14027448463) (lf 140203907735783) (lf 3309935))) (node (node (node (lf 10268778629) (lf 123159664394326) (lf 10268778629) (lf 10268778629)) (lf 30239992635415) (lf 119311441764505) (lf 13946306041455445753914)) (node (lf 118207768879251) (lf 106115691405495) (lf 69825364418639) (lf 3162371)) (node (lf 15369347237) (lf 14027382921) (lf 1108016365720846502) (lf 3350935)) (node (lf 7449468967) (lf 12396716473473078771728) (lf 62129856946257) (lf 138548129792016)))) (node (node (node (node (lf 1204357) (lf 1835104) (lf 1204357) (lf 1204357)) (lf 62126769446929) (lf 6107619411) (lf 1085498367919390896)) (node (node (lf 7674566190327676371080) (lf 138553901154406) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819341499) (lf 6241869907) (lf 1153060608667254972)) (node (lf 7969714099905612644488) (lf 106115691421873) (lf 53332622835744) (lf 3277079)) (node (lf 15503515783) (lf 6241787981) (lf 13429788193594314358828) (lf 3342673))) (node (node (node (lf 7231862348606289805445) (lf 139650057355316) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8855301943827497320592) (lf 6174711876) (lf 2056403)) (node (lf 99516071190675) (lf 106115557187765) (lf 12839366271999406669900) (lf 9445881518900173848766)) (node (lf 14832607393) (lf 1459212463857246212) (lf 55531981545509) (lf 3211559)) (node (lf 163831125229612) (lf 6376005711) (lf 69826572574823) (lf 3309923))) (node (node (node (lf 13355901063) (lf 131954281152576) (lf 13355901063) (lf 13355901063)) (lf 32988906012708) (lf 47834259308566) (lf 2039929)) (node (lf 1237015) (lf 1564735) (lf 16980386013) (lf 141304224686273)) (node (lf 15101075617) (lf 15503843527) (lf 61029942616135) (lf 3162419)) (node (lf 12684992677) (lf 16040845519) (lf 140203907735727) (lf 3219847))) (node (node (node (lf 1187977) (lf 136353804124246) (lf 1187977) (lf 1187977)) (lf 30239925518358) (lf 16711885015) (lf 17114816731)) (node (lf 118209782145171) (lf 140200686117039) (lf 123710025195735) (lf 3252619)) (node (lf 99517413499013) (lf 118761216065732) (lf 9076870067985174806694) (lf 3293509)) (node (lf 11879702695) (lf 132506252353743) (lf 508967238281003088) (lf 100065759117336)))) (node (node (node (node (lf 872488965) (lf 2031736) (lf 872488965) (lf 872488965)) (lf 12953460911) (lf 14698586323) (lf 1007715)) (node (node (lf 7674638256168252833928) (lf 138555109113976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9224227824150620029082) (lf 4501428942933745877018) (lf 69827243532351)) (node (lf 972865490711117960) (lf 141300197744801) (lf 9445746397716005191840) (lf 3195163)) (node (lf 1035927981531652230) (lf 7315628109) (lf 132507057823949) (lf 3178845))) (node (node (node (lf 4764803079) (lf 123157516910646) (lf 4764803079) (lf 4764803079)) (lf 3557187603) (lf 990910679573217476) (lf 1728691)) (node (lf 117110136283283) (lf 139100906021045) (lf 12839492374438441812044) (lf 141304359002337)) (node (lf 990895282853150860) (lf 15369674949) (lf 486445941139456068) (lf 3326247)) (node (lf 12483674284) (lf 5302181903) (lf 69826572574767) (lf 3178861))) (node (node (node (lf 13745036271623) (lf 117661971955796) (lf 13745036271623) (lf 13745036271623)) (lf 103915996881045) (lf 8191327264458147414166) (lf 16712122584)) (node (lf 47830433718279) (lf 69823350956087) (lf 16980353229) (lf 141303956119745)) (node (lf 1351717) (lf 15503777927) (lf 56631493189671) (lf 3178813)) (node (lf 15906218125) (lf 62128917192783) (lf 131407143362735) (lf 1179664))) (node (node (node (lf 9731940485) (lf 126458870415456) (lf 9731940485) (lf 9731940485)) (lf 1107989974220161190) (lf 136904298930389) (lf 68727732019293)) (node (lf 963870385950048390) (lf 9371810785588751548590) (lf 140202833862863) (lf 3326211)) (node (lf 1368103) (lf 118761216065672) (lf 66528037642341) (lf 3293511)) (node (lf 11745419407) (lf 14027432081) (lf 508966138500743216) (lf 123155503644696)))) (node (node (node (node (lf 4630618117) (lf 105565196386356) (lf 4630618117) (lf 4630618117)) (lf 132503030849681) (lf 14698569875) (lf 811059)) (node (lf 369322658980085779) (lf 68723570860085) (lf 1810525) (lf 69827176415294)) (node (lf 14698111123) (lf 1153027620231151776) (lf 1859683) (lf 3293473)) (node (lf 96768164659336) (lf 15906513101) (lf 132507057627309) (lf 3342685))) (node (node (node (lf 4765048839) (lf 136351656640566) (lf 4765048839) (lf 4765048839)) (lf 12282405043) (lf 990910679573102740) (lf 16712130775)) (node (lf 99516071190661) (lf 139101174472885) (lf 139103053766869) (lf 141304358969537)) (node (lf 53330676293657) (lf 125908377182341) (lf 130307497681061) (lf 3260715)) (node (lf 7315267629) (lf 4058707078566841466894) (lf 69826438094895) (lf 3342701))) (node (node (node (lf 10268778631) (lf 131955623329876) (lf 10268778631) (lf 10268778631)) (lf 846776247694688404) (lf 9076798001593970114710) (lf 8389615707)) (node (lf 10256632912558071889926) (lf 11732417495893935570990) (lf 53332690001999) (lf 9482770506747171569856)) (node (lf 1315079681447600132) (lf 1035945575865442438) (lf 468430992672604198) (lf 3211583)) (node (lf 4228259887) (lf 53331750395921) (lf 1080995317645164718) (lf 123154966773776))) (node (node (node (lf 96216999387271) (lf 139653010145376) (lf 96216999387271) (lf 96216999387271)) (lf 9076653868811560468630) (lf 136903762026649) (lf 68727664902204)) (node (lf 17593863946248) (lf 35738356260897) (lf 1144036915530088654) (lf 3227913)) (node (lf 1324087980348203014) (lf 745551) (lf 68727060930661) (lf 3244363)) (node (lf 16040452239) (lf 15101206673) (lf 141303419363505) (lf 136349643374616))))) (node (node (node (node (node (lf 155655) (lf 1572928) (lf 155655) (lf 155655)) (lf 62125695688721) (lf 5839167571) (lf 141303419117745)) (node (node (lf 2951695233922430500872) (lf 139653278580836) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 4228341811) (lf 9150593986187843240088) (lf 1153060609606910140)) (node (lf 119307280507017) (lf 292768064666468384) (lf 53332555735073) (lf 3293455)) (node (lf 15503581351) (lf 14631420108) (lf 68726792429645) (lf 3211601))) (node (node (node (lf 11074183301) (lf 131953475846196) (lf 11074183301) (lf 11074183301)) (lf 12953460881) (lf 6174711890) (lf 2023635)) (node (lf 14161207443) (lf 11658630518499585720364) (lf 68725987057749) (lf 9445881521099734106302)) (node (lf 10805747853) (lf 55531042086981) (lf 1876069) (lf 3309861)) (node (lf 11812503688) (lf 8707854109071898083468) (lf 1135039063399170220) (lf 3342687))) (node (node (node (lf 11208351879) (lf 123158187999296) (lf 11208351879) (lf 11208351879)) (lf 12550824083) (lf 52232641372183) (lf 16577781975)) (node (lf 14295670933) (lf 139100905971885) (lf 15101305045) (lf 141304224751841)) (node (lf 15100813465) (lf 1468220762757849094) (lf 1062975421309026468) (lf 3244337)) (node (lf 11879686309) (lf 14966972615) (lf 132507192058063) (lf 3342703))) (node (node (node (lf 10268778629) (lf 125358687682646) (lf 10268778629) (lf 10268778629)) (lf 34638307581975) (lf 15101272279) (lf 17114833147)) (node (lf 100615582834823) (lf 140200686117051) (lf 12913153249393756520526) (lf 3187075)) (node (lf 12148056197) (lf 14564253833) (lf 1071983720075411622) (lf 3178821)) (node (lf 4228243471) (lf 15101206735) (lf 62129856946225) (lf 139647641436176)))) (node (node (node (node (lf 1204359) (lf 1867876) (lf 1204359) (lf 1204359)) (lf 11215908654132681342992) (lf 5839151123) (lf 9445818464107209818288)) (node (node (lf 7674638247921714299016) (lf 139653412798566) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16845873339) (lf 8255152219) (lf 2089087)) (node (lf 972865490711134356) (lf 141300197744829) (lf 53332488618016) (lf 3293463)) (node (lf 127005875364007) (lf 7315529805) (lf 13429734148748914294828) (lf 3227987))) (node (node (node (lf 1105927) (lf 105565330604086) (lf 1105927) (lf 1105927)) (lf 1466419) (lf 117112149942421) (lf 2056371)) (node (lf 117108257235091) (lf 12953559227) (lf 12839492374438441861204) (lf 9408965512754617893054)) (node (lf 846764701211852940) (lf 1459221259950268420) (lf 59930430971973) (lf 3227943)) (node (lf 1433773) (lf 7449747535) (lf 62129856897103) (lf 3342691))) (node (node (node (lf 13356032135) (lf 136352327729216) (lf 13356032135) (lf 13356032135)) (lf 4026966066) (lf 51682885550102) (lf 140754200477912)) (node (lf 30238247673875) (lf 35738356244535) (lf 139103053717709) (lf 141304224555201)) (node (lf 106113677861009) (lf 13893165191) (lf 57731273252903) (lf 3227955)) (node (lf 11611185293) (lf 16040714383) (lf 132507191861423) (lf 3309947))) (node (node (node (lf 1253513) (lf 138552827412566) (lf 1253513) (lf 1253513)) (lf 34088551759894) (lf 14564384921) (lf 17114816699)) (node (lf 118209782145159) (lf 140200551866551) (lf 140202833862875) (lf 3260675)) (node (lf 125906229502117) (lf 972891882010476680) (lf 62129454243941) (lf 3342661)) (node (lf 12819243183) (lf 123709085573265) (lf 508967238281003056) (lf 105563317338136)))) (node (node (node (node (lf 2483101701) (lf 2064508) (lf 2483101701) (lf 2483101701)) (lf 11879702673) (lf 14295916691) (lf 1007699)) (node (node (lf 1204243) (lf 139654620758136) (lf 1204243) (lf 1204243)) (lf 1548349) (lf 14967087323) (lf 69826438225983)) (node (lf 155035032051730) (lf 141300197728433) (lf 9445746397716005126304) (lf 3293467)) (node (lf 11879637157) (lf 3984911095072614285324) (lf 132507057823917) (lf 3244381))) (node (node (node (lf 1543626759) (lf 125356540198966) (lf 1543626759) (lf 1543626759)) (lf 3959873587) (lf 990910679573217428) (lf 1126035161941164210)) (node (lf 10268876933) (lf 16980091067) (lf 123709890978005) (lf 141304359002305)) (node (lf 1318945) (lf 14295801989) (lf 486445941139456036) (lf 3162411)) (node (lf 1417261) (lf 7449862223) (lf 69826438291535) (lf 3195245))) (node (node (node (lf 13745036271621) (lf 123159530176596) (lf 13745036271621) (lf 13745036271621)) (lf 103366241173668) (lf 9076798002144061571222) (lf 17181909208)) (node (lf 47832447000599) (lf 69823350956079) (lf 1826911) (lf 141303419248833)) (node (lf 29140078338053) (lf 127008023109831) (lf 61029808136231) (lf 3277117)) (node (lf 8707709976289488437388) (lf 53331750412305) (lf 140203773255855) (lf 100065222246416))) (node (node (node (lf 11611021453) (lf 131956428636256) (lf 11611021453) (lf 11611021453)) (lf 1107989974220161174) (lf 123709622493337) (lf 68727731888189)) (node (lf 1253401) (lf 1144019871287689390) (lf 140202699612375) (lf 3350935)) (node (lf 30239724199943) (lf 118761216049288) (lf 1621357445551800420) (lf 3342663)) (node (lf 16040452263) (lf 132506252353741) (lf 141303419363565) (lf 125354526933016)))) (node (node (node (node (lf 4630814725) (lf 117659824472116) (lf 4630814725) (lf 4630814725)) (lf 12953460909) (lf 981902380739747986) (lf 679987)) (node (lf 10134659219) (lf 35738221977645) (lf 53332555817045) (lf 69826371108926)) (node (lf 14698373275) (lf 9445602264933595480224) (lf 6913040483) (lf 3326241)) (node (lf 11812520100) (lf 14832738501) (lf 139104127590605) (lf 3211615))) (node (node (node (lf 10134560903) (lf 138550679928886) (lf 10134560903) (lf 10134560903)) (lf 12550840499) (lf 1761367) (lf 16712130743)) (node (lf 117108257235077) (lf 12953559213) (lf 14832853205) (lf 141304358904033)) (node (lf 53330676293649) (lf 1026937276964839556) (lf 130307497435301) (lf 3309867)) (node (lf 4094009381) (lf 14027448519) (lf 13503521126143398363182) (lf 3211631))) (node (node (node (lf 10268778631) (lf 136353669906516) (lf 10268778631) (lf 10268778631)) (lf 103366241058964) (lf 123709622509781) (lf 8389615675)) (node (lf 10256777027746147745798) (lf 96114251527134608856891438) (lf 69825498701911) (lf 9482770506746634698944)) (node (lf 1315106069726666756) (lf 14564253893) (lf 495453140528185382) (lf 3277119)) (node (lf 7449485359) (lf 62128917192721) (lf 1144046262788145326) (lf 125353990062096))) (node (node (node (lf 113811198713999) (lf 126459138850916) (lf 113811198713999) (lf 113811198713999)) (lf 1531963) (lf 16711950553) (lf 68727664771132)) (node (lf 2147688456) (lf 35738356162593) (lf 1843297) (lf 3293449)) (node (lf 1324114368627269638) (lf 181425459019852) (lf 62129722662989) (lf 3260747)) (node (lf 8781505959783715618958) (lf 16174948497) (lf 132507191877809) (lf 138548666662936))))) (node (node (node (node (node (lf 141838207991812) (lf 1736788) (lf 141838207991812) (lf 141838207991812)) (lf 35737416605713) (lf 6107603027) (lf 1153054011731837136)) (node (node (lf 114910844690577) (lf 131956831289446) (lf 114910844690577) (lf 114910844690577)) (lf 4228341787) (lf 1794139) (lf 1153060609606779068)) (node (lf 88520954912905) (lf 35738289045536) (lf 53332622934096) (lf 3211543)) (node (lf 12282290311) (lf 1679437) (lf 68726792429613) (lf 3260753))) (node (node (node (lf 13221666949) (lf 136351522422836) (lf 13221666949) (lf 13221666949)) (lf 16174817457) (lf 5704925252) (lf 2023603)) (node (lf 7748434236364146507923) (lf 11658900736126696767532) (lf 68725987057741) (lf 9445881521099733975230)) (node (lf 12684894357) (lf 46734412128261) (lf 59930162520133) (lf 3326245)) (node (lf 385069) (lf 1695823) (lf 1135037413527748780) (lf 3195235))) (node (node (node (lf 13355835527) (lf 125357211287616) (lf 13355835527) (lf 13355835527)) (lf 1482805) (lf 51682885648454) (lf 16577781943)) (node (lf 117110136283269) (lf 16980091061) (lf 139103322218701) (lf 141304224751809)) (node (lf 12953329809) (lf 1468229558850871302) (lf 129757741613220) (lf 3260721)) (node (lf 12685025453) (lf 16040714439) (lf 132507192058031) (lf 3252619))) (node (node (node (lf 1122437) (lf 126458199326806) (lf 1122437) (lf 1122437)) (lf 34088551858214) (lf 136904298930391) (lf 16980599003)) (node (lf 118207768879239) (lf 106115691372719) (lf 12913288357932669026382) (lf 3195139)) (node (lf 15369412773) (lf 14564237449) (lf 1108012517094375590) (lf 3195205)) (node (lf 7449600047) (lf 16174948559) (lf 62129856716849) (lf 1245208)))) (node (node (node (node (lf 9798992004) (lf 1884262) (lf 9798992004) (lf 9798992004)) (lf 11216124835161333678124) (lf 12470404365078758055954) (lf 1153054011731607728)) (node (node (lf 7674638256168252850316) (lf 138554572243056) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819325083) (lf 6376087635) (lf 69827243663455)) (node (lf 972861642219094152) (lf 106115691323553) (lf 9445746397716005191888) (lf 3326231)) (node (lf 127005338427527) (lf 6241755205) (lf 13429788191944442740780) (lf 3277139))) (node (node (node (lf 1543577607) (lf 116560447045686) (lf 1543577607) (lf 1543577607)) (lf 3691421747) (lf 121510599237781) (lf 1859795)) (node (lf 12147925139) (lf 139101174472891) (lf 12839492374438441861196) (lf 141304359002361)) (node (lf 990895282853200020) (lf 14295867589) (lf 57731139018789) (lf 3260711)) (node (lf 1532077) (lf 6375989319) (lf 62129856897071) (lf 3211625))) (node (node (node (lf 7305658333200028598407) (lf 138551351017536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3557179428) (lf 135804653068439) (lf 17181909238)) (node (lf 47830433718291) (lf 69823350956091) (lf 14832804045) (lf 141303956250849)) (node (lf 123705863905425) (lf 15503909063) (lf 61029808365639) (lf 3309875)) (node (lf 15906218149) (lf 8781650092566125265038) (lf 140203773452495) (lf 3342715))) (node (node (node (lf 1206988890464952324) (lf 139652339056726) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 105015642742935) (lf 136903762043033) (lf 16846119099)) (node (lf 819738705199775878) (lf 140200551833775) (lf 123710025162959) (lf 3293443)) (node (lf 125906229436549) (lf 114362498449544) (lf 66527500755045) (lf 3211591)) (node (lf 16040468655) (lf 15101206733) (lf 508967238280806448) (lf 116558433779736)))) (node (node (node (node (lf 4630585349) (lf 2080894) (lf 4630585349) (lf 4630585349)) (lf 16174686383) (lf 14698602707) (lf 1007667)) (node (node (lf 3422740499) (lf 139654889193596) (lf 3422740499) (lf 3422740499)) (lf 35738222026805) (lf 14967070931) (lf 69827176546398)) (node (lf 155037179789339) (lf 869299194305052832) (lf 9445746397715736690848) (lf 3326235)) (node (lf 11208532105) (lf 14027432133) (lf 139104396091597) (lf 3277149))) (node (node (node (lf 2617434119) (lf 126456051843126) (lf 2617434119) (lf 2617434119)) (lf 3691405331) (lf 972894631594852500) (lf 17114800375)) (node (lf 12147957909) (lf 106115557138605) (lf 139103322218715) (lf 141304358969585)) (node (lf 35736342700049) (lf 15369543813) (lf 468429893160960036) (lf 3195179)) (node (lf 3288703013) (lf 6375989263) (lf 69826438291503) (lf 3260781))) (node (node (node (lf 1188959098322862084) (lf 125358553464916) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 103366241173652) (lf 9076770979996205891734) (lf 2056315)) (node (lf 47832446984211) (lf 69823216705591) (lf 53332690034775) (lf 9482770506747171700960)) (node (lf 55528894341157) (lf 127007486173319) (lf 495453140528414790) (lf 3309885)) (node (lf 1433647) (lf 62127843434513) (lf 1144046262788341966) (lf 105562780467216))) (node (node (node (lf 13758505101) (lf 136354475212896) (lf 13758505101) (lf 13758505101)) (lf 1107986125593821334) (lf 16711885013) (lf 68726792364093)) (node (lf 2147688470) (lf 1581121) (lf 140202699579599) (lf 3178761)) (node (lf 56628540203047) (lf 647245) (lf 1621361843598311524) (lf 3162443)) (node (lf 12819226767) (lf 123709085556881) (lf 132507192107217) (lf 126454038577176)))) (node (node (node (node (lf 10000343173) (lf 123157382692916) (lf 10000343173) (lf 10000343173)) (lf 11879686289) (lf 1744981) (lf 67076786634802)) (node (lf 14161191059) (lf 68723839311925) (lf 68725987057755) (lf 141304358887615)) (node (lf 10805797013) (lf 1153027620231053472) (lf 194620404039779) (lf 3178789)) (node (lf 96768164659336) (lf 15906480325) (lf 139104127590573) (lf 3244383))) (node (node (node (lf 11208302727) (lf 139650191573046) (lf 11208302727) (lf 11208302727)) (lf 12148170899) (lf 52232641470535) (lf 17114783975)) (node (lf 117110136316053) (lf 139101174472877) (lf 16980353243) (lf 141304358904001)) (node (lf 1297089473536073744) (lf 1630279) (lf 129757741859012) (lf 3326251)) (node (lf 7315234853) (lf 14966989007) (lf 13503584177088541343790) (lf 3244399))) (node (node (node (lf 1122439) (lf 138552693194836) (lf 1122439) (lf 1122439)) (lf 1499191) (lf 14564384981) (lf 8523833435)) (node (lf 10256777044238822162438) (lf 11732696719620923932718) (lf 69825498701903) (lf 9482770504547611443392)) (node (lf 12148121765) (lf 13356277897) (lf 127008828350631) (lf 3309887)) (node (lf 4228243495) (lf 12396644407632502292496) (lf 1144045712428351662) (lf 126453501706256))) (node (node (node (lf 113261375774854) (lf 131956697071716) (lf 113261375774854) (lf 113261375774854)) (lf 4228358203) (lf 15101272217) (lf 68726725247036)) (node (lf 88520954929301) (lf 35738221944865) (lf 53332690051153) (lf 3326217)) (node (lf 1324114369164140550) (lf 1695949) (lf 62129722662957) (lf 3293515)) (node (lf 1450033) (lf 132506252353681) (lf 141303419347153) (lf 139648178307096))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22661a084db088d 0x226e41b85711071 0x9c6138862704f1 0x3040b582c304b9) (w 0x9e611d827482d7 0x2276060816504b9 0x112244fc6590d35 0x185421148a1880a)) (q (w 0xbac0d948a38cf2 0x185434d48a585ca 0x22a63608518914f 0x1142455c22f0499) (w 0x572456c64109ee 0x18c42b148af8e3e 0x3da459c6271163 0x16ac34c48b581aa))) (q (q (w 0x189431586a2916f 0x22ee30b82689173 0x3a45ec61d0891 0x8bc13448bf8162) (w 0x230e33286829183 0xbce122824305e5 0x1152462c4050849 0x2ec00748c78c82)) (q (w 0x189422c48c98156 0x13bc1a4845388a6 0x31c19a843688b3 0x1cbe3e0872e9197) (w 0x233636386c51089 0x2102467c51d0aad 0x2172468c84d08ee 0x1fba469c48308f2)))) (q (q (q (w 0x234e46987fb08ee 0x2356241847f10ed 0x23543fd847d0fe5 0x199435a868691af) (w 0x20a4362865491b3 0x213a46dc827103e 0x214246ec6bb0d5e 0x237646e88970d8e)) (q (w 0x1eda46fc7cb0ef1 0x54440547b78f82 0x238e332868691c3 0x1a1a472c2bb11b1) (w 0x239e3598665058a 0x13a474c6af0c99 0x1864223404f86a2 0x23b623c884091d7))) (q (q (w 0xd3c32281890acd 0x23be4218849105a 0x115a478c34f0acd 0x196434b48f3869e) (w 0x23de30a869691eb 0xcbc21948f9888e 0x23f6202842691f7 0x202a47fc47f10f5)) (q (w 0x196434c490188fe 0x241633286849207 0x1964483c2d30d35 0x242e35988e29213) (w 0x1c4a486c56f10e1 0x50c40247138f96 0x6ca488c111121f 0x8740d9491382be))))) (q (q (q (q (w 0x209e2418826922b 0x99a48bc22f049d 0x10ea0f0c1e503c2 0x89c1904919865e) (w 0x24761fc85189237 0x1a2248fc2cb060d 0x248e24d89218af2 0x249631b863b10dd)) (q (w 0x1a2a493c63d0ca5 0x1bc438649298b22 0x1cf43d1877e8de3 0x6ca386c1ab06fa) (w 0x18ec328492b8b96 0x24be0c38276925b 0x2cc498c23f04ad 0x24d6059800e9267))) (q (q (w 0xece1d983b911f1 0x3a47cc2270631 0x57c12e493786a2 0x24ee15d86869273) (w 0x1cfe0d586f50e7d 0x9d249ec4110869 0x2506174893f8c86 0x1a1a4a1c18704e1)) (q (w 0x19a40d94945858e 0x1c263e38708928f 0x10d24a4c5ab0d39 0x133c1c2494b89a2) (w 0x95a4a7c4bd129b 0xe5c1b949518476 0x1bd4387495386e2 0x25560e281b28e1f)))) (q (q (q (w 0x134c4abc5970d15 0x133c058843a92b3 0x15cc3fa495b865e 0x90c007495d8ff2) (w 0x624323856892bf 0x258e163825692c3 0x6ca4b2c18104e1 0x18cc21c42ed85da)) (q (w 0x59c199896784b6 0x18dc357864e92d3 0x25b625287fc92d7 0x25be43181511085) (w 0x202a4b8c2270349 0x1b2c1904973828a 0x197c34d4975844e 0x1894319827692ef))) (q (q (w 0x25ee333849892f3 0x9da4bec4c70a1d 0x12fc1c2497f8c86 0x260e30e84269303) (w 0x194239ec73d0355 0x62c0d149858c6e 0x26262658944930f 0x9da4c5c3c70bbd)) (q (w 0x624323835312be 0x12541ce838492bf 0x263628b8519078a 0x46e20d811b0931) (w 0x6924c7c5a90d39 0x57c0d249918442 0x89c18f4993843a 0x265e1108610932b)))))) (q (q (q (q (q (w 0x229c22449998b32 0x39c071800e9337 0x50c05b8112933b 0x26863248276933f) (w 0x3a4b1c23b12c5 0x142a4d1c0e501c2 0x89c0d149a589ba 0x26a64d1883e934f)) (q (w 0x26ae0a182c10641 0x246249ac0c71269 0x1adc43749ad899e 0x19fc32c857b10d2) (w 0x1441ba49af8cfa 0x26ce32c867c9363 0xc5a4dac2d304cd 0x3a4dbc1f103d6))) (q (q (w 0x26ee05a89b98152 0x16924dec0b50225 0xccc2a149bf873e 0x270e23b86529383) (w 0x1ef24e2c61d0499 0x271e2de837d11be 0x185c48349c985aa 0x273626e89b51397)) (q (w 0x1a8a4e7c6390ca5 0x1f1c37449d18cca 0x150c0e785a493a7 0x73c0d249d58a7e) (w 0x27662d289d78392 0x10e24edc2c50365 0xacc4ed49dd8936 0x1c4e9877a93b7)))) (q (q (q (w 0x8bc12549d386fa 0x27863e3877a93bf 0x111a4f1c23b04b1 0x167429f49e589ba) (w 0x27a6169830693cf 0x27ae12286690c69 0x99a4f6c61b04cd 0xb240d949ef845e)) (q (w 0x134c4c049f1856a 0x27ce0f9807e9303 0x29a379c6f50de5 0x18044df46f5847e) (w 0x15040d285430392 0x1864299460182ce 0x2bc00749bf8846 0x18d24fbc0c113eb))) (q (q (w 0xc8c29f49f98482 0x2bc49849fb8846 0x27f644e800f1263 0x6ca4ffc0af12c5) (w 0x3044b14a018482 0x281620284469407 0x27ba503c6590cf1 0x199c31a4a0985a6)) (q (w 0x283631c864e9417 0x1422507c2e30635 0x15ec41c4a118276 0x166c1c24a13906a) (w 0x28563078609077a 0x285e30781c90c0d 0x113250cc66d0365 0x287626e8a1b81aa))))) (q (q (q (q (w 0x20b250fc5830cf5 0xf742854a1b9436 0x288e1e8850c9443 0x28962a085790cf1) (w 0x19f2513c29f1155 0x19642528a29853e 0x1ce639c81aa9457 0x28b600386e90dd6)) (q (w 0x1ba637586e9000d 0x1bae33c86150849 0xf742864a2f894a 0x7ac18c4a318272) (w 0x18742124a3383e2 0x1cfc3e24a35849e 0x28e606580f6946f 0x206251dc3910cf1))) (q (q (w 0x280413a4a3d8312 0x8ec12a4a3f831a 0x290e11f800e9483 0x6ca522c257113a) (w 0xb0c1588a47830a 0x292e16586989493 0xc5a526c57b0cf1 0x185c1264a4f844a)) (q (w 0x28a6514829f14a3 0x28ba529c2cb0d59 0x62441f4a558af6 0x2966309853294af) (w 0xdf252dc6d11009 0xaac0d9477b8ef6 0xb0c15881b294bb 0x297e30a867c8587)))) (q (q (q (w 0x4ec4024a618846 0x220c357888494c7 0x299e0d782f094cb 0x95a534c6af102d) (w 0x1b0c3274a6b8396 0x29be363864e94db 0x109a538c59f0a81 0x185c34d4a738646)) (q (w 0x1b94371800694eb 0x1b9606a844a8dc7 0x624202833f107a 0x29de1a7886d0fce) (w 0x113253cc4dd1409 0x19645264a7b8196 0x29fe25288c494fb 0x2022540c4050dc9))) (q (q (w 0x29de1a78a7714fe 0x21942bc861513f5 0x26be4d7867f0cfa 0x1f9a4fdc2c713f9) (w 0x19c446e84dd1436 0x29dc363834f1086 0x20c246ec189067e 0x295a4fec1891412)) (q (w 0x279409d88b50d5e 0x21ba50dc33f080a 0x1abc0b98a1b13fa 0x20ac4e68a3c93fb) (w 0x27ea40ec173103a 0x23744fe881d009a 0x1f9c1a78a770d5e 0x237633286a4903b))))))) (q (q (q (q (q (q (w 0x207631c881d0c9d 0x79c2de82cf146d 0x22424fdc6970d36 0x8bc13549fd89ba) (w 0x207640e88069437 0x133451ec4bb0709 0x29de23b89ce94af 0x1054007481d903a)) (q (w 0x2a1619d85429507 0x2a1e12686170cf9 0x10ea388c7c90e21 0x90c31a433b8676) (w 0x13742844a89882a 0x2a360c4882c9517 0x194a547c11905e9 0x11bc3294a9188f6))) (q (q (w 0x2a5640e86391527 0x27360b989cd1005 0x202254bc0690121 0x273654a8189139a) (w 0x1b1c4218a791081 0x18e44e68a910c9e 0x273654a881d067e 0x18e44e68a690c9d)) (q (w 0x29a62418652939b 0x19524e6c9cd1029 0x2a4c4044a958906 0x2a6e51b85bc9533) (w 0xcfc31c8a791531 0x2a444034a79903a 0x29e454cc81d0c72 0x160c151867a94f3)))) (q (q (q (w 0x29e653c8816953b 0x237e1be88df0f39 0x7cc04444e989d2 0x210c14f89ae953f) (w 0x18c00749af894a 0x2a8e03681129543 0x2734552c4a50849 0x2aa6065844a954f)) (q (w 0x1aec4d78405154d 0x2a644e6855f14f2 0x26be2bd880c8abf 0x207431c8a930abd) (w 0x137440b455f9002 0x297615b8a5c939b 0x2a5a524ca490abd 0x29420e4a798452))) (q (q (w 0x23245248a44883b 0x283440e804d0abe 0x207624086548abf 0x155a522c61b0a69) (w 0x119c4964a498c32 0x18b40e28254925b 0x1a5a54bc1c90d0a 0x11cc3284a998b56)) (q (w 0x18e4367864e954f 0x6b40d782f49557 0x2c00480f0835f 0x2abe2e881b2955b) (w 0x1142496c6d31259 0x13ac2284ab189de 0x106422b4ab3882e 0x2ade32480eb156b))))) (q (q (q (q (w 0x1a9a55cc0eb001d 0x2aee32482e909e2 0x2af615682bd0365 0x15622a2c3230a89) (w 0x1f2c3b34abf8a3a 0x2b0623e86528ecf 0x9da561c14b0641 0x972562c04b009a)) (q (w 0xf1c2ee4ac782a6 0x16d42db870c9593 0x2b3630c855a9597 0x158a567c49b0a1d) (w 0x16ac55f4ad18a42 0x44c010825895a7 0x86418f4ad58176 0xc841738abc95af))) (q (q (w 0x2af45074ad9863e 0x2b6411182190366 0x2b6e3098556941f 0x131c56ec3ef0a31) (w 0x2b86192842895bf 0x19ea571c0651379 0xcfc2b54ae58af6 0x2ba6165889e95cf)) (q (w 0x9da575c57b0a71 0x1b3c32a4aed8196 0x2bc605b825c95df 0x2bce343862d04ad) (w 0x2bd62d181c90641 0xb8c17382230365 0x9ca57bc31b0642 0x2b342254af9831a)))) (q (q (q (w 0x190c1748272959b 0x7c010825c95f7 0x2aee3608aba803f 0x216257ec5910d09) (w 0x255257fc85b0b56 0x1042b3495583da 0x2c0e05f84369603 0x159a582c63104a9)) (q (w 0x18c412c4b078c7e 0x2c0e2088b029613 0x1a585c3f90c1d 0x13ac22946f38de6) (w 0x2c3e2788452961b 0x9da588c21914b9 0xb9c52e4b138322 0xbd258ac321063e))) (q (q (w 0xbbc1764b178516 0x2c660b7825885db 0x9da58dc1f504e5 0x2c7611d827903e2) (w 0x9e257cc64715f1 0x2c7458b4b1f8c8e 0xd4c1b94b1784f2 0x29ae53582589643)) (q (w 0x2e005800901e5 0x2c8e0b982cb04e1 0x2b1a592c5ab0bd9 0xbb413c4ac7852a) (w 0x2ca628e855a964f 0x2c5e11d8b1704ad 0x1a92593c643164d 0xfe41b94b2b9432)))))) (q (q (q (q (q (w 0x2cbe0248272965b 0x6ca598c4c30869 0x2372599c2bf055e 0x1a9259acb3303de) (w 0x14842b04b378c5a 0x2cee23e86549673 0x286259ec3531659 0x2cfe35586a70b96)) (q (w 0xcb41be89e10ed1 0x2c545888af693c3 0xadc11183209623 0x1aa431086aa962b) (w 0x11602289f28d53 0x9e222cc46508b1 0x18f432746ab8c7a 0x2c0e2318b0293e7))) (q (q (w 0x95a5a0c6cf1675 0x17c4c34b438c4e 0x2d1631c8ac0930f 0x236a54bc2c5152d) (w 0x191c51f48d591aa 0x28fe2b68ad291b7 0xeca569c4a915c1 0xc5459a43b389c6)) (q (w 0x1bbe3778006862b 0x1a373c6e7000d 0x1cd40d540078dda 0x1cd639b81aa8ddb) (w 0x8e20d5c73b0355 0x1d3c11c47378e9a 0x1d2e3a582388e77 0xdf211cc7510471)))) (q (q (q (w 0x1de41be474d8eee 0x1d463be837c8e9f 0xdf23bbc77f06f9 0x1e44207437d8f02) (w 0x1df63c6840e8ef3 0x147a207c78f081d 0x1eb428f477f8f52 0x1e363d3851e8f03)) (q (w 0x198a28fc7ab0a3d 0x1f34331478f8f9e 0x1ca63e487288cc7 0x1d2a376c7c90dd9) (w 0x1f243a6474b8f92 0x1c063e587008e9b 0x1ed2390c7cb0e41 0x1f2c37347918f96))) (q (q (w 0x1cd63e587348dcf 0x1e323a7c7cb0e9d 0x1f1c37d478d8f96 0x1c8e3e387228df7) (w 0x1da2396c7c70e59 0x1f1c3b847698f8e 0x1e9e3e387b08ee3 0x1df239bc7c70e6d)) (q (w 0x1f1c3bf477d8f8e 0x1d1e3e087468eff 0x1a3c3c7c10f0d 0x1f040d540078f82) (w 0x1d463e087508357 0x1c0a37ec7a30df9 0x1e8c38247038f46 0x1c563d187148e0b))))) (q (q (q (q (w 0x1daa38dc7a30e35 0x1e8c3b9476b8f46 0x1e263d187888ee7 0x1e823ccc7a30f31) (w 0x1e8c37747a18f46 0x1dde3d187768ddf 0x1d823bcc7a30ef1 0x1d8c39347618ec6)) (q (w 0x1c5e3b187168e4f 0x1bfa399c7630e65 0x1d8c3ac46ff8ec6 0x1c763b1871c8eb3) (w 0x9c211cc7630471 0xc2c18a476391b6 0xc5630d824e8617 0x2cf23d1c4f30709))) (q (q (w 0xcd400747a980ba 0x130c21a843b082a 0x8cc1188a2c8f57 0x1ec632385668f5b) (w 0x13b43d147b58312 0x1f1e0e886868f83 0x7b411547c98b46 0x6840e281708f97)) (q (w 0x9623e6c18b130e 0x24fa3e7c167047e 0xe4438648db85da 0x2b8629a85370376) (w 0xbc259ac5c30c11 0x19944e886a703f2 0x20942d58822968f 0x2d2e10583069693)))) (q (q (q (w 0x9625a6c0e5001d 0x2d4611d8b4f82ca 0x2d4e41285731041 0x2d5644285731121) (w 0x2d5e41a85731071 0x2d664418573111d 0x2d6e2b78573110d 0x1a0a5aec187001d)) (q (w 0xfac28747c98f92 0x1f225afc4f307d7 0x230c3328433073e 0x6242b14b618986) (w 0x190c29085c316c7 0x2d9e175831e96cb 0xc7a185cb330616 0xc2c18d4b6985ce))) (q (q (w 0x15ac2d486988617 0x9525b5c6290cae 0x1d941954b6d804a 0x14d4309867896df) (w 0x102420389d296e3 0x2dd60e785a296e7 0x1a1c12a8b778742 0x2de631086270d0a)) (q (w 0x251a5bdc9830499 0x251e34586870392 0x1ba25bec6650d4d 0x13644bb4b7f819a) (w 0xf4c1ec837c92ef 0x2e0e2be837c9703 0x17ca5c2c57d0bd5 0x1c2a491c50d1246)))))))) (q (q (q (q (q (q (q (w 0x163a5c3c0df000e 0x10aa5c4c7770f72 0x8dc1344b8b8722 0x28e25c7c0cd171b) (w 0x12742114b91826a 0x127426c85089727 0x2e5e3208b7c972b 0x2e6640182e9102d)) (q (w 0xe125cdc3a10b45 0x18741344b9d89ea 0x149e293861e973f 0x1d525d0c6690d0d) (w 0xaa61548ba38356 0x13445d2c0c50869 0x2ea61d08686974f 0x155a5d5c3491159))) (q (q (w 0x99a5d6c51d0b56 0x1840494baf8c2e 0x1ad45be406180e6 0x2ece2bc85ea9763) (w 0x2ed63b0866105b5 0x187a5dbc3d90a19 0x3445bf44218842 0x2ee62d585ea96ff)) (q (w 0x14325ddc1470fa5 0x19645724bbd894a 0x1bb43a982a4977f 0x15ec2528b709783) (w 0x2f160d5875c9787 0x2f2613f8bc785be 0x2f2e062845f0869 0x1ab25e6c65d0cf9)))) (q (q (q (w 0x3b455c4bcf8c82 0x76c0ee86989573 0x76c0ee869c97a3 0x2f5635a890497a7) (w 0x76c0ec8baf17a1 0xf843a68782975f 0x19141a7845097af 0x2f6e35889d097b3)) (q (w 0x1ce25eec5c313a1 0x9b25efc2850e6e 0x19fa5f0c1db03b2 0xc944df4be38372) (w 0xa645e64be58b0a 0xe2452c867897cf 0xe42ad4be98b0a 0x7740ec8abe97d7))) (q (q (w 0x2fbe28e853497db 0x1094215832516e5 0xebc1da855697e3 0x2fd615d895097e7) (w 0x183a5f5c03717d5 0x14742994bf78b86 0x2fee15d8a4097f3 0x2ff61bd837907c1)) (q (w 0x20f441686cb1071 0xe3c1c9853897ff 0x300e16d86989803 0x1a6a602c73f0f75) (w 0x212a603c2cf0cc2 0x2242604c6b10d6a 0x302e60488510d96 0x223c42786bf112d))))) (q (q (q (q (w 0xd3c2b04c0b9816 0x2faa607c5c3181b 0xff41b74c118a3a 0x30562bc86829827) (w 0x137c28583ad0d2d 0x30661678302982f 0x187a5e5c4111795 0xa40074c1b8a52)) (q (w 0x2f8e0dd8be28053 0x1a9c35685c30dc1 0x104422f88f2983b 0x30863248278983f) (w 0x114a611c2cb0d35 0xe344df4c2589aa 0xcfc6124c278712 0x20e03c8082984b))) (q (q (w 0x1a62614c4df0d35 0x17244e84c2b8cc2 0xb142cc8904985b 0x238e35888e2985f) (w 0x30c61c4838d1145 0x30ce3bb87b90b19 0x158a61ac7710ef5 0xa6460c4c378b86)) (q (w 0x30e616a83069833 0x30ee2e3818d0ac5 0xb8261ec6b1185d 0x18a43564c3f8eba) (w 0xd4407684569883 0xbb43534c438c92 0x19943588c2f188b 0x31262038422988f)))) (q (q (q (w 0x9a2625c6690d11 0x229459f49cb9396 0x22945954c4d8d7e 0x2cae35f82230432) (w 0x313e15c80c512a1 0x2f62628c7c30b79 0x6ca629c45f0822 0x31562b3856103ea)) (q (w 0x1a1c2cc86290cd2 0x17e43424c578d16 0x316e165831898b3 0xe1262ec34f06e5) (w 0x1a1262fc3e707e2 0xeac2844c618cd2 0x31962e3856898c7 0x319e26f84d90eed))) (q (q (w 0x31a626f84d90ef5 0x10d25c9c4071725 0x1422635c41108c2 0xf6c2864c6d894a) (w 0x6ca637c4a307b7 0x2292638c2230432 0x18b412c4c2f985e 0x116c317856698e7)) (q (w 0x31de252883c98eb 0x26fe252857b137d 0xe1263cc2b904b9 0x86c0474c7b8692) (w 0x31f61c485328437 0x19e2465c4111195 0xa841844c7f8cb6 0x254c19e83709903)))))) (q (q (q (q (q (w 0x272e16989ca9907 0x16602c83fd06e5 0x32161b9802306d5 0x10da643c33d06d5) (w 0x2db412b4c898166 0x322e0fc85da96db 0xdb25cbcb9713a2 0x126c4a24c8d807a)) (q (w 0xd440768452991f 0x324e20c800e9923 0x32562cb84cd1185 0x325e06282c304ad) (w 0x326631b86b70c99 0x270c06286250869 0x32761e085dc9937 0x187a64fcbed060d))) (q (q (w 0x54c0cf4ca1891e 0x2fce5f9850a9947 0x1ee2652c03b0689 0x329e2c6832d0ed6) (w 0x32a62c283251145 0x67a631cc630a19 0x5dc1334cab80a2 0x5e41354cad85a2)) (q (w 0x1ce43778b7f195f 0xea42ab4cb18e7a 0x2fce5f98cb3875a 0xc2265ac22d0c3d) (w 0x6041394cb7840e 0x32ee2bc867e9973 0x303a65ec4f508a1 0xca42154c0f8c82)))) (q (q (q (w 0x330614f867a997f 0x11be31d846f0ca1 0x1e003870b01b5 0x1952661c6d10ca9) (w 0xb4c1814cc588ee 0x332605b8256998f 0x23d2665c3e50a2d 0x1b143264ccd8b56)) (q (w 0xf261e4835a999f 0x17b2668c6b91309 0x2ec0894cd38af6 0x190c46e4cd580ca) (w 0x3366364868299af 0x1a0a66dc4c30875 0x190c1854cdd8b22 0x31c45b4430b85d2))) (q (q (w 0x2bde57b82af1666 0x2caa589c6471625 0x151a595c63f0b86 0xfc5804cdf8af2) (w 0x33862c986109603 0x2f524c2c6bb1309 0x172c59983190bf2 0x1ad418545f991ba)) (q (w 0x338e35a88dc8617 0x194257bc6cb15ed 0x25e422b4ce58d86 0xf742f94ce781d2) (w 0x33ae02e800e99d3 0x33b658a88a50635 0x33be086803d0225 0xcb2678cb090a85))))) (q (q (q (q (w 0x1a22679c6e30eca 0x19843864cf58b3e 0x1a7434d83b10b66 0xaf418b4cf7888e) (w 0x15842af856299f3 0x33ee35b864e8abf 0x2c6a67ec5210a7d 0x104422b4b1b83f2)) (q (w 0x18f459786aa99ff 0x30bc2fc46ab8476 0x174459b8afa8bf3 0x134446c4b2f831a) (w 0x14842af4c2f8582 0x16c434b455f8c72 0x33c06986f29a03 0x34160e483189a07))) (q (q (w 0x10ca1d9c3b30775 0x11ac32943bb8822 0x1a9c58d8a189a0f 0x10ca684c2ed0d52) (w 0x24f2685c4710666 0x130c3454d0d88ba 0x34461fc86109a1f 0x344e28e856d0a69)) (q (w 0x345624f84d70a11 0x2f8e1508be30611 0x345e23283f90a2d 0x3466244848f0849) (w 0x346e21980270869 0x97412b823f0051 0x347e09d80f69a3b 0x24ea690cd1d0871)))) (q (q (q (w 0x11942874d238d8e 0xcd421d4d2587f2 0xffc28a4d278186 0xd2c2b04d298d92) (w 0x34b631f85cf1a57 0x1a8a697c16704b9 0x672698c63f0b86 0x19146064d3382ce)) (q (w 0x34de19b836c9a6b 0x1a2a69cc64508ad 0x89c4d54d3b8582 0x34fe036810e9a7b) (w 0x10da479c64511e5 0x13443444d418666 0x321e6428c869a87 0x34441fc84650b2e))) (q (q (w 0x199415f86849a8b 0x1c8c0ae4d478b3e 0x352e33289889a93 0x115a6a6c5211381) (w 0x11526a7c455078a 0x4226a8c63b08c2 0x7fc0cf4d5380d2 0xc0a6aac17302a6)) (q (w 0x1b4c32a4d57853e 0x52c28a4d598902 0x114402584549ab7 0x18ec20884611abb) (w 0x119c367864c9abf 0x16442a04d618c76 0x359602484569ac7 0x322e3518c8b0d4d))))))) (q (q (q (q (q (q (w 0x24226b3c2290c1d 0x16c0d14d6989ba 0x35b609c8a209ad7 0x118c6b7c0b91295) (w 0xf9c1ba4d718822 0x158a6bac33d1ae7 0x126c46c4d778316 0x14840c58b069af3)) (q (w 0x5442894b0786a6 0x8bc30f4d7b8d9a 0x35fe1f785109afb 0x18426c0c5ab1205) (w 0x105421a4d83844e 0x31862c88c609b0b 0x16926c3c1ed0c19 0x10546a04d8983a6))) (q (q (w 0x363629085429b17 0xc024bdc4eb12f5 0x1b41b94d8f85a6 0x364e31586829b23) (w 0x36561cb839b0866 0x365e322834f0ad1 0x9a250fc2a1143d 0x3546ccc22f05a6)) (q (w 0x367632c861e9b37 0x19426cfc1d10b49 0x341a328c63b08d6 0x10644794d078c76) (w 0x24a616389289b43 0x368e33282c715f9 0x18226d2c3e70c1d 0x4b26d3c6110782)))) (q (q (q (w 0x5cc0ce4da980e6 0x36b60a985469b57 0x6826d7c5cd0c11 0x12942114db18316) (w 0x36d630181a49b67 0x24f605f84631279 0x11521ddc3330775 0xfe41ba4db7882e)) (q (w 0x36ee0c481a09b73 0x4426dec0ad1b15 0x36fe072805d80ba 0x19942c886b10d05) (w 0x370e0f185be9b83 0xdd26e2c2e904e1 0x130c2194dc780da 0x130c35988c29b93))) (q (q (w 0x37360c482769b97 0x43a6e7c0bf04b1 0x2a426e8c023004e 0x18c413b4dd38c7a) (w 0x341668289049bab 0x4426ebc49b0d11 0x376e23f8dd980da 0x5ea616c4f31859)) (q (w 0x59c4f14ddd8e5e 0x10c621885429bbf 0xcf26f0c05f0341 0x378e1b58c85073e) (w 0x324a6f2c8bd04d5 0x1914229845506b2 0x379e0f785dc9927 0x37a60b3823d04a9))))) (q (q (q (q (w 0x68a48ac2131229 0x9ca6f5c185042e 0x18e45344ded8c8e 0x37c6202844a9bdf) (w 0xdf26f9c63f0ac1 0x307a6fac3930912 0x191c4fc4c1f8c8a 0x170c31f856893f3)) (q (w 0xb5c16c870c9bef 0x156c0f1817a9bf3 0x14843da4dfb8aae 0x37fe2bd85329bfb) (w 0x1f9a700c13d0fa5 0x1b2c3454e038276 0x27c46254e058582 0x105c4bd4c4b8366))) (q (q (w 0xfbc1c2497b896e 0xbb466b4e0787ca 0x35445e826899af 0x74414581b29c13) (w 0x932705c6870d06 0x105c65e47ad8f5a 0x11e40894cbd8c82 0x740034e0d80da)) (q (w 0x934128822f0466 0x3a423484529c1f 0x18a416086849c23 0x385626088fa9c27) (w 0x19fa6a4cd490e71 0xf342ed4e17837e 0x385c1254e1983f6 0xec2254e178546)))) (q (q (q (w 0xd1a70dc0d904d6 0x13744cd4e1d8752 0x1ddc3314e1f85a6 0x388623e8cd08cc7) (w 0x232711c2e71971 0x2d3a092c091024a 0x3b44974b4f818e 0x232e22f88ca925f)) (q (w 0x2d42708c4f11c21 0x2840784e258176 0x389e1398293030e 0x1efa568c18d15a1) (w 0x23dc2244e298ee2 0x131c2d1868491ef 0x104422f8d409c57 0x170c31f88dc9c5b))) (q (q (w 0x15e414a86889c5f 0x14342f983090936 0x38c610583dd027a 0x672606c5211819) (w 0x1ae43274e3382be 0x196426e86968d73 0x38de35d864e9c6b 0x319271cc58d0cf5)) (q (w 0xaac6f44c65830a 0x29744528ad68557 0x42256bcced162a 0x10e258ac0e500b6) (w 0x11cc32a4ced8666 0x36962e48da49c77 0x38f60c583530acd 0x14fa71fc4771309)))))) (q (q (q (q (q (w 0x9041394e418736 0x247623f891c9c87 0x39161d181d30b45 0x422551c47f1545) (w 0x128c5db4e4780da 0x39262658686976f 0x1a1a725c33f13c9 0x172c5994e4d89a2)) (q (w 0x3946036810a9c9f 0x12c2729c3bf0a31 0x13745084e558716 0xfe423885189caf) (w 0xea430a89e49cb3 0x191c5684e5b982e 0x39761e8850a95a3 0x12945434e5f89aa))) (q (q (w 0x398e03181129cc3 0x18426d0c0e31b41 0x23ca732c59707ea 0xb044ac4e6788da) (w 0x36261d18d889cd3 0x351a6a8c4111aa1 0x1ac47174d478d6a 0x23a631b88e89c5f)) (q (w 0x36f21ddc45f0775 0x18dc71b4dbd88f2 0x39ae31f8cfa9c6f 0x39a26d0c46d1b41) (w 0x11fc3d44e698d96 0x2d7e35e8b5e8f53 0x2afa594c56f1651 0x15bc6084e6d8ade)))) (q (q (q (w 0x36561cc8d949cdf 0x368a497c649125d 0x11c43d54da38d62 0x2eb62b68bac8f57) (w 0x32a25f7c56f17dd 0x19246734ca98952 0x1f3600487cc99cf 0x311a5b0c6b316c1)) (q (w 0x19045cb4c478c86 0x2b5e35f8ad6972f 0x37fa597c647165d 0x18845b54e718ae6) (w 0x32061048c8096d7 0x3072684c6431a11 0x1afc2fc4c1d8c7e 0x35163648d448bf3))) (q (q (w 0x15962b286230ad1 0x1f322b4c63719f5 0x12a45f247cd80be 0x309e1c58c2697cb) (w 0x2fa2597c2ef165d 0x12a46184be98716 0xdc40138c829863 0x1f742b787de804f)) (q (w 0x39ce02f800e99f7 0x2fea55ac09d1569 0x128c1be4bfb82be 0x132c4944e75893a) (w 0x3141638af29253 0xe8c2d14af389a2 0x39e672281329cef 0x274273dc159049d))))) (q (q (q (q (w 0x12fc4a24e7d8d66 0x1e243dc4e7f8cce 0x1bbc2d9873c8f73 0x185c11982310d2e) (w 0x3a062bf8531049e 0x3a0e13f828104cd 0x7740ed89ed0ab1 0x3a1606a80f893db)) (q (w 0x18d2743c1ef1939 0x1a2a744c6650c86 0xe12745c599058a 0x143a746c4b7098e) (w 0x1122747c3f908e2 0x61c0d04e91819e 0xd044e94e9380b6 0x228422380cf1d2b))) (q (q (w 0x1d3c3ce84e69d2f 0x3a662be853289cf 0x116a1aec35d0869 0x9aa74dc641082e) (w 0x108a74ec0d7046e 0x43274fc4a91476 0x31e2750c0e30156 0x2022751c0bf02ca)) (q (w 0x35ac0074ea5939a 0x84c05f8257047e 0x8fc0c1800e9d4f 0x3a8c75380bf04ae) (w 0x95c11e81b30572 0x2fc15c825d02be 0x394e72985129d47 0x3a9e245848f0a0d)))) (q (q (q (w 0x3aa60ec81e30be1 0xe12680c6151a01 0x62457d4eab89da 0x3abe247840e9d5b) (w 0x372758c137196d 0x3ace1348267006e 0x3ad6024804d08a5 0x3ade01e804108a5)) (q (w 0x2ace322834f1565 0x3ae632f84e10d2d 0xd1a75dc8bb0d31 0x138c3864ebd8eea) (w 0x8c41264ebf89c2 0xfdc1f683849d83 0xfde317843887db 0x3b0e285838b0a11))) (q (q (w 0x68a672c63b19c9 0x20da762c05b030e 0x3b1e49386530c72 0x3b2642f86c310b5) (w 0x5f2765c0cb0891 0x20da766c6ef0e62 0x1e5a767c8350ade 0x395672a8ed18ea2)) (q (w 0x3b4e4328d4d10cd 0x3b56377873102f5 0x3b0c5eb82070e19 0x18f453642078a16) (w 0x3b663f587fd1daf 0x6925b1c52116c5 0x6040d94edb80da 0x1884316866904ee))))))))) (q (q (q (q (q (q (q (q (w 0x15c37186f69dbb 0x3b8637787249dbf 0x27cc3278637107d 0x1ce4396817a9dc7) (w 0x3b9e271869c9dcb 0x333a774c46b124d 0x12343314ccf88ce 0x1422331c61f17e2)) (q (w 0x1a72775c4d7093a 0x1740074eed89ba 0x3bbe571805d9346 0x3bc62cb83f10c0d) (w 0xe12561cabd1585 0x12541c24ef38796 0x3bde30d85589deb 0x3be60bb82d913dd))) (q (q (w 0x106432480eb08a9 0x129434487fc9df7 0x393c6714efd8936 0x3bfe033800e9c9f) (w 0x3c060d180210339 0x74e0e981d10265 0x3c0e0738eb70215 0x39c75a8eb7009d)) (q (w 0x1d343c984aa809f 0x7440e4831c9e0b 0x240c0f189ee9e0f 0x12a42508df90e1a) (w 0x17aa784c2a30536 0x3c2e2d886970756 0x1dea786c1570495 0x16f2787c4db09ae)))) (q (q (q (w 0x6045004f1183ba 0x3c4e13888db1403 0x373278ac2ed0d59 0x11e421d4dcd8c8e) (w 0x3c6619a80bd1e2f 0x3c6e11780d504d1 0x227a78ec64716c5 0x1dc41a34f1f9d4a)) (q (w 0x2740894f218ef6 0x16ac6694f238222 0x3c9e2c1870c9e4b 0x44a794c69504d9) (w 0x2fc5514f2b817a 0x3cbe31f86a49e5b 0x3792798c33f0ac9 0x1bcc75e4f3381aa))) (q (q (w 0x9ec19f8a7a9d7b 0x9ac30e86e494f7 0x3cde206861e9e6b 0x112279cc77f0c3d) (w 0x18fc6714f3b81ae 0x3cf624d850c99c7 0x272e26e80d51395 0x1b9279fca7504cd)) (q (w 0x9ca5cfc0d5173e 0x70429a4f418476 0xa7439f4f43837a 0x3d1e73a8f45852e) (w 0x28a2792c56d1e49 0x3645664f49894a 0x4ec1834acd8686 0x56c39187389e97))))) (q (q (q (q (w 0x196c25086789e9b 0x3d4631382549e9f 0x151a6b2c04d1ac9 0x16bc3864f53832a) (w 0x3d5e32c867a9eab 0x36027acc57b1a25 0x127c5654f5b85a6 0x3d7e0a982509ebb)) (q (w 0x4327b0c4dd0a0d 0x15f43864f638172 0x26430f4f658afe 0x3da6118824a9ecf) (w 0x3dae26f85b50d2d 0xdf2624c4a11891 0xb3c6154f6d89c6 0x3dc60f1873e9edf))) (q (q (w 0x19e27b9c3fb0a21 0x2e027bac65b0912 0x3dde284850b093e 0x3de632e829b0cf5) (w 0x142a7bdc1b90e19 0x6ec2f54f7d9702 0xc8c47e4f7f8be2 0x355e09d8d569f03)) (q (w 0x3e0e14b82030e19 0x35401980311e69 0xa1e14381169e6b 0x17ca7c2c7350e55) (w 0xe2c2f54f878716 0x5f27c4c5810cf2 0xb3c39e4f859f0a 0x2b6c45b4f8b85aa)))) (q (q (q (w 0x2b6e7378df0916f 0xdf274fc4051d3d 0x132c69d4f8d8762 0x30c19d4f8f8d9a) (w 0x3e461af85468677 0x391a7c9c17304d9 0x184c2ac4f95816e 0x3e662d58a991f2f)) (q (w 0xf6a7cdc0b91c19 0x5e456643db894e 0x77c0f38558959b 0x3e7e1e8836c9f3b) (w 0x67a7d0c46d1bb1 0xeac2f84fa382e2 0x4dc5a54fa5876a 0x3ea6790844a9f4f))) (q (q (w 0x3b9a7d5c6b316f9 0xa041804fad9f16 0x26227d7c73b050a 0xec447a4fb18d92) (w 0x3ed627184471f67 0x15a56dc34315b5 0x1e5c2574fb7826e 0x1e6c25747978ea2)) (q (w 0x112c2238d031a32 0x10142128427071e 0xdbc1fc84849f73 0x191c5ee4fbb86e2) (w 0x3ef61bd84ae97bb 0x1e6c257837b068d 0x3e40698d030eea 0x10f419f8fbb00a2)))))) (q (q (q (q (q (w 0x196c33e4fbf81ea 0x12743bd4fc18942 0x111c76185090752 0x14327e1c4050a16) (w 0x136c7878e75184e 0x34c68186e91f86 0x161c33d4c278276 0x3f16142873a9e1f)) (q (w 0x3f1e25c84c90709 0x3ee43c983af0e99 0x109c1c78d19095e 0x39d27dcc405084a) (w 0x136c07b8fc99a06 0x3f2e20284250a02 0x26a7e6c2cb1205 0x1bcc5c78237050e))) (q (q (w 0xca479a837d0e2e 0x109c7428d19071e 0x101437283af084a 0x38e27e7c0d51142) (w 0x19ea71cc7b30cba 0x52c405465d8cba 0x3f4e16986989fa3 0x3f5641a8bf51105)) (q (w 0x27827ebc01719e5 0x112c07c83af002e 0x3f6e00b80fc9fb3 0x109c2128fcb0a02) (w 0x34647ec4fcb880a 0x1094213838f1142 0x15541364fdd880a 0x19dc1284fdf9d76)))) (q (q (q (w 0x191c321888c9fc3 0x2e8c1534fe384ee 0x3f960f382da9747 0xdf27f3c6ef0e75) (w 0x138427186591d3e 0x3fae09d850c9fd3 0x3fb614e815704a1 0x1a6c34e848d1f19)) (q (w 0x3fb468186ef1f16 0x34c067838f0652 0x3dc0198fb69f1b 0x1bfc681844b01f2) (w 0x14746ce8fb88dff 0xcc37983470466 0x340c3b8844b01f2 0xe3c271837d0ef6))) (q (q (w 0x109c1948d19084a 0xa847874d9d880a 0x1ff43598d4a9e1f 0x352e3f487f30ffe) (w 0x187a7dbc3f906d5 0x123475c83470a9e 0x16443084fef86f6 0x3fce05b89629fe3)) (q (w 0x187a4c7c98f0ac9 0xa6432e426384c6 0xaec36683209feb 0x1b7c2ff836a9fef) (w 0x13f424d8efd128a 0x3bf625287fd058e 0x36a7fcc2830c3d 0x39d44f0870f0006))))) (q (q (q (q (w 0x1a5c48383b11ff7 0xe3c1918efd0cae 0x1fb424e8039067e 0xe3c7fd4ffd8d1a) (w 0xec47904ffb893a 0x3e6459189489fff 0x40060c885669647 0x188432b8c2304e9)) (q (w 0xb8c17381b29847 0x25fa802c2752007 0x53c3e950078476 0x1fe43588944a013) (w 0xec42f549458cca 0x197c1be500b8752 0x1a7434d83b1201b 0x197c1d88796a01f))) (q (q (w 0x1a72808c69b0d3a 0x2fd43f550138b66 0xec43bb50158fd2 0x185c53a86971f8a) (w 0x198413f869aa02f 0x406e1d4850aa033 0x40762e185211be5 0x9ea48ec1451239)) (q (w 0xb04416501f8c86 0x12a4250877aa043 0x40962c88546a047 0x3ef27b4c29b1ed1) (w 0xe3c6794fbd86ee 0x1e3a679c425084e 0x1e23c7c48d0506 0x185c33c407983ca)))) (q (q (q (w 0x190c1768b7ca04f 0x337434188390b3e 0x1ac440850298cca 0xe12814c80d2052) (w 0x132c48e502b8cce 0x200c5ee880e923b 0x2a3c0534bdd8d62 0x1b243658844951f)) (q (w 0x1e5c1c98f86a05b 0x2ec27c3cfa50912 0x26a5d8c64305d2 0x13847b6502f81ae) (w 0x18fc2908c369edb 0xcb43b58724986f 0x40ce314853ea063 0xe125c6c0d71719))) (q (q (w 0x8d47fc50358b9e 0x238647087e69ff3 0x1cf2588c6d51621 0x2b1c33f503785a2) (w 0x3d0c1524ac796e2 0x149e3398526854b 0x1a241d181d30b45 0x31120e9c13311c6)) (q (w 0x1acc33288e70c86 0xb1c33281d28ce7 0x1b0435f887483a7 0x2dc61098abc91cf) (w 0x386a563c57b158d 0x2a8c4054c45845e 0x36e2470c0f511c2 0x59c678503980da))))))) (q (q (q (q (q (q (w 0x40ee0c08a5c99e3 0xc6c190821d1149 0x58c2ca8540a07b 0x58c2ca8546a07f) (w 0x190c1768b3ea083 0x229448a831e967f 0x40f415f82af2087 0x411e0a190458d6a)) (q (w 0x38aa824c1630349 0x24544a382ab0cd2 0x3fdc48d8213152e 0xb8c48a4e2b8576) (w 0x2da27fbc3210636 0x3fdc1578b33122a 0x412e2a88ff896d3 0x2d1e313823d168d))) (q (q (w 0x3c4c0d982411c4d 0x2fac6fd4e278c86 0x1f540348c12a09b 0x14c40ae4c138646) (w 0x414614f867ea09f 0x20d2829c6170495 0x394282ac5310a8e 0x154c0be505788fe)) (q (w 0xa5c14e873ca0b3 0x41760368370a0b7 0x157282fc1451545 0x40c40ae506183be) (w 0x11fc0368b2ca0c7 0x419e2ce8384a0cb 0x40e2834c3af0dc9 0x147429b503988fe)))) (q (q (q (w 0x41b60c181a0a0d7 0x41be1f4834b06dd 0x2042838c3e90121 0x5043e94bdd97ba) (w 0x143483ac3dd20e7 0xa743865077826a 0x41ee4728804a0f3 0x238c3e98e311021)) (q (w 0x41f633282c70282 0x1ff20e9cd2f03a5 0x3f2c3f6507f9f96 0xc0c8258266a103) (w 0x17ac11a82cd0b82 0x80c10485790e7e 0x251416389230d12 0x23948408fcb0fd6))) (q (q (w 0x126c202907f0cca 0x39d428084ff094a 0x122426d87770f86 0x74a3e1c8c50946) (w 0x41ec16380b720fa 0x129424d87c3102a 0x61c13941d3918a 0x29040af82ed001e)) (q (w 0x8ec16389ff1406 0x231425288150c86 0x2a0440141d383a6 0x122427383af0fce) (w 0x17b23e1c8c50952 0x1f0c40a49238cee 0x25161c784268f87 0x2a041d789ff8f2e))))) (q (q (q (q (w 0x231424484051a96 0x1f0c401867103a6 0x251427347c383a6 0x23142448405128b) (w 0x25cc7ca4d4b83a6 0xebc6f8904b8196 0x1f0e3e181d31a96 0xc0a6a5c2290345)) (q (w 0x59c6c6507b8532 0x42060e9880aa0ff 0x37340b9855d101d 0xed46f880cb04ee) (w 0x12a424484e7075e 0x420e11d8643118a 0x32e2842c0cb1be1 0xb0c49c508785da))) (q (q (w 0x420a49cc2ef05da 0x25fa0e9c7c303a6 0x19cc40a497f830e 0x1b423f810e8ce7) (w 0x42040e98672a107 0x1f0c26a88c50936 0x129425484e683a7 0x2a041d788c50912)) (q (w 0x74e0e988008ce7 0x40f415682bd2085 0xbbc70542ad8d82 0x190c35986650d4e) (w 0x2314252880a857b 0x250e07289428f87 0x410e10b82210365 0x1ba45c68287205d)))) (q (q (q (w 0x8bc1278427003a 0xa1e38b8405188a 0x3f7238bcfcb0fcd 0x3f3e7e78fcb81aa) (w 0x201238bc7171015 0xc2e48788150616 0x2b6e8148adb17b9 0x17c413f81e705c1)) (q (w 0xb861058b4b0612 0x50440a87d315b6 0x17ac4f88920a05f 0x190c35685a90ba2) (w 0x6d47c150818cca 0xb2c17683070606 0x198a840d0811f07 0x1ba4119824d052e))) (q (q (w 0x198e21383290a3a 0x128c3bd82871005 0x231424484db1cea 0x198c5ee508983a6) (w 0x1f4c1708bdda052 0x126c2028141205e 0xc2c3b0850109fe 0x1dec1439089102a)) (q (w 0x74c26d8e750946 0x1f0c38b88c50912 0x444f0502989aa 0x354c33180e1001e) (w 0xb8484087d3101e 0x2c54202842717ba 0x1f0c18588152052 0x74c251877b050e)))))) (q (q (q (q (q (w 0x136c73a87610912 0x231424d84ff0a02 0x2c5626a87172112 0x203c6a983431551) (w 0x2b6c17090810fa6 0x126c2029029162a 0xc2c3b0850109fe 0x1dec1439089102a)) (q (w 0x74c26d8e750946 0x1f0c38b88c50912 0x3e0c5ee42e189aa 0x2d4007802d1286) (w 0x101440a82e10152 0x422418585010936 0x39d4251877b050e 0x1c5c462848909b6))) (q (q (w 0x202c0e984d50f86 0xc2e244894485c3 0x3ef43cd82870f29 0xa1e20284890616) (w 0x201238bc14b1009 0xb8438b87c3855a 0x14c40df88ae928b 0x185c00e867b0dc6)) (q (w 0x33c5bd824d04a2 0x37c43f388af81a6 0x139c1d78945053e 0xb8427e81d30912) (w 0xa9a4a2c8c50952 0x4fc11880850372 0x93c12887590e3a 0x7400d879b01fa)))) (q (q (q (w 0xeac1db8fbd002e 0x10147dc830b084e 0xb8427e81d3118a 0x1bb40bf81e88617) (w 0xbfc17d829d0e52 0xed43c982310aae 0xc5412883af076e 0x1e5c25780fd049e)) (q (w 0xe3c00b801d0002 0x1f9c213830b1f72 0x23142448405128a 0x5fe17084fd03a6) (w 0x2012185c14b0559 0x25cc3e1471d9762 0x1f0e170817f09fa 0x41524a2c4fd12e5))) (q (q (w 0x185c0a9867b0af2 0x109c12682510646 0x1f0c0e9829f080a 0x1acc23f85129553) (w 0x126c26a8aa9107a 0x2314170817f128a 0x37342ab880e82ff 0x32c126822d0c36)) (q (w 0x139c1d783b50896 0xb8427e8489080a 0xa7c46284a902fe 0x20523e1c7c303a6) (w 0x13540bf87c3057a 0x5fe46282e10936 0xaf641690451079 0x112c3e1c0cb1bb5))))) (q (q (q (q (w 0x13f424484e7075e 0x1f9c0a284a9080a 0xb84462817f0ce6 0x251682c861e8ce7) (w 0x13f44628673050d 0x5fe0e9817f05c2 0x205a0e9c1671481 0x14746fd417f82fe)) (q (w 0xb860a58b68850f 0x2012339c0cb1141 0xb0446c4aa9a08a 0x340c7ed842695b7) (w 0x87467c4b15880a 0x389a5eecf131763 0xba418c8213043a 0x199435a82c119f3))) (q (q (w 0x389e3f587ed0ffa 0x3a5c3ba8e1d0a15 0x4d407e80171a06 0x3e0e202844701a6) (w 0xaf44028b9917b9 0x228406584271f06 0x1274202843d1c4e 0x5fc46284a3094a)) (q (w 0x142c0288f9e857b 0xc8c1b54bdd81fa 0x121428583d111fa 0x13f420f864b087a) (w 0x380c2028447067e 0x228215ec17f057a 0x3e0e3f38e2781aa 0x13e215ec17f057a)))) (q (q (q (w 0x13e65be88dd0796 0x2ec2789c2ed1e25 0x20f41748f130286 0x2ec645080cb208e) (w 0x212c7cfc5991185 0xf743eb4c099812 0x3ee609a81410a16 0x3ef60e781c90335)) (q (w 0x2a400781870d12 0x1b41648109016a 0x32c7898c091f72 0x213c41686651142) (w 0x231424d84a51762 0x14ac3c7861e9763 0x74679878f8de6 0x8bc48b88ab084e))) (q (q (w 0x50c7ca88291813 0x32c06b80d9208e 0x231425284051142 0x2ec60bf82bd1762) (w 0x1a1430881ef13b5 0x3ee62cb83f11de2 0x276c82185cb0c19 0x1a0c34283990566)) (q (w 0x2012306c6650b2e 0x39ec3c74bb19762 0x1e3e213824f049a 0x3e527cfc6b11f3d) (w 0x129440a880120fa 0x228406588c50936 0x3e5615e8bb102fe 0x40a646284a51029)))))))) (q (q (q (q (q (q (q (w 0x304c1b7813d1cb9 0x304e41c806d0646 0x304c7898f9f1021 0x111c19f80cb084e) (w 0x8544f84c13880a 0xfcc03b80930266 0x302606b8c08a05f 0xe4252849b1826)) (q (w 0x3e5420284471142 0xaf40bf8bb1118a 0xf441b74c13a052 0xc8c223833f0a16) (w 0x3fea823c405084e 0xec4790877b0cc6 0x141470782ff0be2 0x128c252849d0072))) (q (q (w 0x1b48234663884e 0x101422388a10cc6 0xaf407a88c51f2a 0x30240bf8bb11826) (w 0x111c4508039094a 0x5fc4628f95080a 0x5ac4fa8938857b 0x3c4c13c8277030e)) (q (w 0x32c40186430476 0x3e0c400817f1142 0x17c1b7466382fe 0x25fe11d897e9763) (w 0x3026400904b1141 0x198a609c33f088d 0x198e0bf82bd1812 0x21c2604c01d19e5)))) (q (q (q (w 0x202a7cac8731bfa 0x26ec7235047857a 0x19ec2988cf2a097 0x109c30b8233003a) (w 0x4156202824d04a2 0x1094127878f1811 0xa74786478f884e 0x416601e819a9e1b)) (q (w 0xaf44028fd10559 0xa7c82a42ada08e 0x156440750558072 0x9ec2d481730312) (w 0x8b432182ed19ae 0x16bc2f6507d8c36 0x3af4377873d0406 0x2044406900b0652))) (q (q (w 0x41f42cc859f036a 0x15e4213878f0462 0x41f66fe880c8f1f 0x2054359878f1185) (w 0x111c82a80390196 0x33c20284250936 0xab43f388031142 0x3e0c0bf8663208e)) (q (w 0x90c6e642ad82fe 0x1e3e26390348cc7 0x40d62e182210c11 0x5fc45089730f85) (w 0x205c15e9047055a 0x142458a8e7482ff 0x8ec6e642ad8276 0xb441018306857b))))) (q (q (q (q (w 0x2c5631887b48f87 0x77c0be50479b9a 0x1fb480a87fca0ab 0x18c411e8c54a02b) (w 0x20545fa8257106e 0x3f540af83291d2e 0xae4697825d1686 0x258c4274bf5880a)) (q (w 0x2fd680a8bf5105a 0x3c62ac05f06e1 0xc8c44e8fd5815e 0x54c2bc8534a02b) (w 0x405615c9014a103 0x20b44278a031fa9 0x12145fa8323202a 0x107c325843d09fa))) (q (q (w 0x22844f28039067e 0x109c1c78a7f09ba 0x5fc2028425093a 0x5fc26e8f831002) (w 0x3f560c48dec97eb 0x3c8280acd031fd1 0x2c4401688111eb2 0x284405880d001e)) (q (w 0x57c401823b200a 0x2d0c44e812f02a6 0x138415c8d2f04ba 0x5fc32c8e9f09c6) (w 0x360413f82a49a5f 0x8ec80242a58a3a 0x112c0af80cb1006 0xae4697825d1686)))) (q (q (q (w 0x3f4420284250936 0xa9480a8fa89a5f 0xca4016881115ca 0x202c406800f1622) (w 0x2bc060880303a6 0x1ddc3ab84050572 0x138432c8e9f09c6 0x1f9c697817f1fa2)) (q (w 0xa965fa8405084e 0x20141528fcf0fcd 0x2c4604e800e854b 0x38aa152c2a51001) (w 0x3f4440588150d9a 0x20145fa82a51a5f 0xb644a242a59002 0x2516134826b0d26))) (q (q (w 0x149c30f854f0a3d 0x1a5c80c865d050a 0x153c79042858cb2 0x1d7c7f245278c3e) (w 0x111c34b83b10eee 0x984293465d880a 0xec43bb82850cba 0x109c22386970072)) (q (w 0x231445084a90942 0x5fc2028659113e 0x9845fa8d2e84c3 0x410c0d14261854a) (w 0x9861308804854b 0x2002170c6cd05c1 0x1374470426184c2 0x692293c0b702fe)))))) (q (q (q (q (q (w 0x19760b382ab122a 0x2004402852704c1 0x23860c389a68a4f 0x391a5fac14304c1) (w 0x149c5fa86738ce6 0x201413080b704c2 0x11fc6df42619002 0x108c1048f868a4f)) (q (w 0x1f147f483270b7a 0x1ccc3a786e70e6a 0x8d401d817d0e56 0x9a4136855503c6) (w 0x2fd6202844b1d76 0x1cc4697c773068d 0x15540f18dbf82fa 0xb4c34e8f3f0762))) (q (q (w 0x228420284470072 0xca437f4e2b82fe 0x3fa42708fd9080a 0x5fc32c8e9f080a) (w 0x101421382610dff 0x258c40a4f878fce 0x3e1e7c388031f53 0x146c2908dfb106d)) (q (w 0xca441a81670a86 0x405439984270646 0x11140bf84051fd2 0xe3c3cb4fe581a6) (w 0x27fe4ff88c4a113 0x137420287eb1fca 0x3e1c0bf84e309c2 0x1fdc7378286a117)))) (q (q (q (w 0x377c40642878fea 0x1ccc14390150652 0x5fc20284271fd2 0x32c15e8ddf088a) (w 0x10144ff908b1f0e 0x5fc27184e109ba 0x138426e8bf4850f 0x5fc1698b8d09c6)) (q (w 0x27fc06a87e693ff 0x109a143c28704c2 0x145237fc4050dfe 0xfec0c38d4b0db2) (w 0x21c43ee89f700d6 0x337c33d4bf58652 0x2fd40b381d3052a 0x5c07e8135026e))) (q (q (w 0x1f9c37f8fe51a06 0x1a3432586710cb2 0x126c26e84d505ee 0x23141c7837d0646) (w 0x101421384e309c2 0xe3c26e879702fe 0x109c27184e1118a 0x98a37fc17f080a)) (q (w 0x1fdc2ab855b0d1e 0x59c2a1851b0a42 0x36437983290fea 0x27fc7e78b8d088a) (w 0xe3c1be86ff05a6 0xa1c46284270646 0x138c2708261080a 0x16cc34c426382fe))))) (q (q (q (q (w 0x1a3e15e880e850f 0x2d4440589a32105 0x5fc26e88030dff 0x7b40cd4bf584c6) (w 0x2dc5fa4cdf93b6 0x2d2c8044bf584c6 0x4447c3c811026a 0x202c480903900da)) (q (w 0x27fc06584270646 0x13741318bf505a6 0x98e0bf8261080a 0x32c37f90831065) (w 0x81c7a183048dff 0x147434e85b71596 0x1a440bd8abe840f 0x2524103430585aa))) (q (q (w 0x25c28e861f060a 0x12741c780db1ff6 0xea4384872d1e42 0x391c09a850b1f86) (w 0x109c1c786ff093a 0xe40658c07118a 0x98c4508405088e 0x2dc07a817f04c2)) (q (w 0x187c04b9016840f 0x23142508f210a9e 0x196447a8e9f0762 0x228420284470072) (w 0x16240e1430582fe 0x187c3a58bdf0f66 0x197c75c8a990a9e 0x1e5c16a82fb05fa)))) (q (q (q (w 0xd043f380fd2022 0xca400e801b0d1e 0xe3c6038405002e 0x1e6c7f784ae8387) (w 0x301c3798fe70eea 0xbf620284470072 0x59c2a182c71609 0x111c0e18835107a)) (q (w 0xc8c10380cb080a 0x23141c782fd0652 0x98413188a1060a 0x1e5a0e1c8fd02fe) (w 0xbf61a08a990cbe 0x22840e180cf0fcd 0x1a0e1c263040e 0x1e2028cf3184e))) (q (q (w 0x3ff4182c13b01f9 0xbdc32580170652 0x8ec6118efc8b13 0x32c17b868d0fd6) (w 0x1014223833f1142 0x192c21e84fd090a 0x1624003468f883e 0x13f4242868f019e)) (q (w 0x23f419188c50386 0x192c21e841f040e 0x228420284470072 0x38ac0bf826104c6) (w 0x1e400826104c6 0x191c6fe8ac916c5 0xab409d901a8387 0xa92103c405088e))))))) (q (q (q (q (q (q (w 0x411c6e683650482 0x179418042618312 0x19ec54e8f8b0d32 0x240a131c659053e) (w 0x3c4418042a59f16 0x1b5450742ad8d32 0x1a3e16589428b13 0x1a4636a86c9109d)) (q (w 0x203c30f822d1b99 0x2b8c588451f8a3e 0x24045518ddb0a4e 0x1bfe0bf84dd12e6) (w 0x202a3a5cbd10601 0x200c0bf84dd0dfe 0x6fc00e904e8dff 0x240614f867b04a2))) (q (q (w 0x3afa4ffc5b30bd9 0xa6c6c085ab20c2 0x11144578a9d0a3e 0x16247ee88110196) (w 0x1f9c4028d9d0e2e 0x1ddc20286ff09ba 0x240427084e31d3e 0x5fc32c8fe90e4e)) (q (w 0x1374405800711fa 0x1374844451f82fe 0x23f40bf84e309c2 0x147e40188c50a3e) (w 0x1d6c142890105b5 0x408c3a787770e46 0x79c32c8e9f0942 0x111c47a83b1084e)))) (q (q (q (w 0x101444f8425080a 0xa1628f800702fe 0x1bfe42482e11115 0x25cc6ed47278312) (w 0x147c45080cb09fa 0x33742c89032915f 0x7417d82509203 0x33c7eb8cf301fa)) (q (w 0xe41c784051f1a 0xe3c80887e716c7 0x111c003817f09fa 0x2f7e28f88a1080a) (w 0x223c38b8691141d 0x3af2507c80505c2 0x211c1948e812016 0x1fb406788491bfa))) (q (q (w 0xe419f800702fe 0x2fd64508405088e 0x16cc33081b50e7d 0x1a7434d900f0366) (w 0x9c416582e305ce 0x283c17e872717ea 0x32c27e838f02fe 0xbf620284471142)) (q (w 0x2a641be81df1769 0x2fd44a483411f32 0x111c47e838f02fe 0xb6a393c51f080a) (w 0xbf2507c7350eb6 0x23f4142851f17be 0x24043fa42fd915e 0x672457c7fd0ff2))))) (q (q (q (q (w 0x411a5dacf0102e2 0x574127495f92be 0x2fd6285887297bf 0x308e57b9047026a) (w 0x309e7c58acb0d39 0x1ddc613829d1c1d 0x250c8254c27871e 0x127480882cb12e6)) (q (w 0xe41a08c269b3b 0xbec0c48bf4984f 0x185c165824d04e2 0xea41d886970d3a) (w 0x301c6ce8c271e42 0xe406580f5071e 0x221c0a18af697eb 0x367682388491116))) (q (q (w 0x26e269ec6cb1a79 0x142c09a8e47004a 0x694762836f07a2 0x1e5c408806d044e) (w 0x50c57b88749373 0x20144dc849d10f2 0xe3c1918d9d0682 0x3a4dcc0cb067e)) (q (w 0x2d4054869d0d1e 0x50c7908e470762 0x411c4248873093a 0x2fd44dc8b23067e) (w 0x228406584470072 0x147c003817f080a 0xbf447e838f050a 0x1fcc5b190108d1f)))) (q (q (q (w 0xbec70749b9871e 0xea41d8850b0d3a 0x12741038c271e42 0xe41c78c071372) (w 0x81e4508405088e 0x222c44383a91845 0x26e619f8f211092 0x3eec09c806b0fad)) (q (w 0x107c3f6884b17ba 0xcfc191864b087a 0x39725b1c405088e 0x2bdc2c88de3026a) (w 0x2fd63fe87f91c0a 0x8c453a8f9d05b5 0x3a5c00e824f0c36 0xd0473a876117ea))) (q (q (w 0x32c24d90471372 0x202c24e8b630072 0x22842028447067e 0x12140bf8285040e) (w 0xbf420f864b087a 0x147c47e838f0d1e 0x2ccc36b49b9800e 0x7fc4b2831f062e)) (q (w 0x1a742f881350596 0x3c841d483b10a16 0x26e42f087271646 0x192c103880b093a) (w 0x32c1c782850d1a 0x228420284470072 0x23f417e868f000e 0x2314401817f0a3e)))))) (q (q (q (q (q (w 0xa161f385de840f 0x93417ec1bd02b9 0x187c2a983468a3f 0x9a439886930ee6) (w 0x138c222894504d6 0xe3c00e89d28bbf 0x112c06b8427049e 0x8bc27084e30bbe)) (q (w 0x1c0bf8405188a 0xb6480745df840e 0x6f437986e90e72 0x93c347d019003a) (w 0x35c213838f1c1e 0x3d42ef8a051142 0x5fc2028c45045e 0x3e0a003c207000e))) (q (q (w 0x1e10380070bbe 0x93c126838f0d1d 0x5fe06b822f084e 0x1e20280070849) (w 0x2b62103c0b720bd 0x158a2efcff716e2 0x18f4560468f9592 0x2002393c8130d27)) (q (w 0xb0c4a849459f52 0x190c49c82730302 0x1a4c4dcc23b112a 0x2b142b349d3800e) (w 0x2b664e98800940b 0xbbc5b1cea510f5 0x95c161818104e6 0x2dc611d89b90c7a)))) (q (q (q (w 0xaa5fac32306dd 0x2dc4400402b9b12 0x2b66003843d15b2 0x1bba5b8c0071025) (w 0x7e45644c2381a6 0x411c6e688b304e2 0x4ec6364c278312 0x26a44e987ff10f6)) (q (w 0x2c7413982ef112e 0x95c0b282c30302 0x258c4dc863d13c6 0x258e11d825f000e) (w 0x8ec12b82b91009 0x29ac8028b169373 0x7045e049d38476 0x29726edc1e71b3b))) (q (q (w 0x94c66f4e059c46 0x5944d18b1c99bf 0x2dc66489e30586 0x2a2a4f1c63d0476) (w 0x388e09d8e0f894a 0x251439387e71016 0x3c2393c00713c6 0x60413981ed20b2)) (q (w 0x251631e823b0586 0x2bc21e825384a6 0x388c560880a9c57 0x202a711c63d0fce) (w 0x20442d58ac11dda 0x18f440a880f1dae 0xdfc19e906e9c8f 0x68c2b287cb1bce))))) (q (q (q (q (w 0xb2c40a8e471dae 0x1aac0c38ac5007a 0x74c0af8e2301e2 0x2bc0608e2b1482) (w 0x8ec21e841f0e4e 0x2dc44f1863d05ee 0x27dc4e947278d1a 0x1a343938277030e)) (q (w 0x1c9e5b8863d0476 0x94a3e5cad912c5 0x3a944504253815e 0x10f4560887b12c7) (w 0x57c07886ab05da 0x18f421e82531482 0x9da4e9c0cb015e 0x3044e98ad996ba))) (q (q (w 0x278c39387cb015e 0x1c9e5b8863d0476 0x201480186ab01e1 0x94c520815f087a) (w 0x2b6405780b7087a 0x18f44dc80af0182 0x94e393823b16e2 0x2002393c23b1c09)) (q (w 0x1b14724425384a6 0x7e41308ac88f97 0x9c445987b50ca6 0x98631e82770c62) (w 0x74a4dcc4831bb1 0x27ca4a2c167128a 0x4044a249d394ca 0x274c6ef8653013a)))) (q (q (q (w 0xb0c0e949458c7a 0x251458e89d313c7 0x58c53849458c7a 0x2b660358d4a93a7) (w 0x139a6a5c4dd1141 0x85c0d24e05a0d2 0x85c0c181a29c47 0x1f8609c87e09c57)) (q (w 0x2bc2723c22d04a9 0x167c0d94af1858e 0x29c653881b29c93 0xcf41e2838109f5) (w 0x40e483283f90a1e 0x131c19e4e818d92 0xcf2740d0391d02 0x3af635990390c1a))) (q (q (w 0x276c6f48b0514e1 0x29c60d081a503d6 0xc5a6f4c16700da 0x29645264efd828e) (w 0x3e0e0318cea94b3 0x3e3600780630349 0x3ea605b82c304b9 0x35d27ddc33d06e9)) (q (w 0x68c026835b06fe 0xb0c0b282171906 0x267c66482590dba 0x267e0368207016e) (w 0x7ac013804d0325 0x1b476d81a104b2 0x29a431c86270906 0xdfc1de8fba9aeb)))))))))) (q (q (q (q (q (q (w 0x18044cf4edb9906 0x189c31b86390caa 0x29a403684830c46 0x267e5b8843d083e) (w 0x143a7ddc2d31291 0xe041cd8fc389f6 0x3f963e4868306fe 0x29c27f3c18b001d)) (q (w 0x2dc69f4a7182ce 0x320c76d835b0096 0x37bc5388d7502ca 0x107c4cf806d0906) (w 0x267e5b88253087a 0x35d641b8bad1071 0x1b4c43f8f5b108d 0x16ac71a4edb8d9e))) (q (q (w 0x3fbe06a8d4a9fd3 0x27fa6ffc51d1bfd 0x1b0c32a4ffb97a2 0x7fc0a98daa9ffb) (w 0x15ec6698d130ab2 0x1fdc3fc85ab0a3a 0x334e3fa87fd0ffe 0x19c804c095001d)) (q (w 0xca41b886e900be 0x19e421390230646 0x196419f83430682 0x20d441f8a131aea) (w 0x1b14202880f107a 0x2d145a0847d1676 0x35d61298b711c42 0x2b4c0bb82091d7d)))) (q (q (q (w 0x20542028a3f1e4a 0xb4c61580d51142 0x5cc6f04ad38b56 0x2bc0608a3f001e) (w 0x213c7ac815304b2 0x189c5a0881115a6 0x2cec36286d31582 0x37860a98d1295a7)) (q (w 0x304007805f20d9 0x964805c2c3015e 0x15ec6f086271ea2 0x388456988971122) (w 0x2cec3628ac11682 0x221476d888295a7 0x334c4078d7515a6 0x2d145a08b3b0d8a))) (q (q (w 0x2b4e5b8899f1c42 0x6ca669c05f1b61 0x267c3f34d7583ae 0x3b6e19e836e9b63) (w 0x379c807cc9d06fe 0x261c1a9856503de 0x2ec2808c05f0316 0x31925d8c34d07ce)) (q (w 0x244a80acdeb06ca 0x244e12b825d047a 0x17ec2b250178586 0x406e0c5898706a6) (w 0x412e56990291015 0x24c4827d011001d 0x109a82cc2c7113a 0x19c42028797064a))))) (q (q (q (q (w 0x138c270842510e2 0x101441980d51142 0x18e453690108f2f 0x41861948426a0bf) (w 0x3bac26e84a31d2e 0x142474bc13b080a 0x3c016905f106e 0x20d4163889d1262)) (q (w 0x4ec26e868d083e 0x1e5e3cb813b116a 0x21ec82fc13b1169 0x1e5c836c83f20d3) (w 0x4204342479792d6 0x21cc3108f510a3a 0x2114506864f0576 0x2a2a466c871119a))) (q (q (w 0x1a1c48d849b026a 0x1b1c327862116f2 0x193a840c82d0576 0x348e3638d230c42) (w 0x205c26e8e272101 0x412c4b58797119a 0x2dc41298ad31b62 0x15041988d9e8f2f)) (q (w 0x188c7a88543119b 0x2b4e0b38ac11682 0x18026d8c4dd113d 0x33c4584860186ce) (w 0x33c6327865302ce 0x412e2d781770ab1 0x1fca793c5811e4d 0x2b4c20287fd154a)))) (q (q (q (w 0x9643138cf0a103 0xb0c7234cf182ce 0x6840b9818304d6 0x2bc060800f00be) (w 0x20f2723c83301aa 0x33c47238405154a 0x391c82f816715a6 0x33c456981672102)) (q (w 0x17c03389f49c8f 0x39ca840c8450cba 0xae432e889d1262 0x420446284a5109e) (w 0x94c7238ad319e2 0x94e3cb8b71133e 0x1f3a4cfc6c51675 0x3a678c00f13ee))) (q (q (w 0x19c67847cf8f9e 0x94c678ca7100be 0x206a129c8010f2e 0x3c8c00747978582) (w 0x39ce0f186989c8f 0x42062f983ad0bd9 0x420e1a084e3088d 0x177a845c48115dd)) (q (w 0x2c6e8508d8296 0x164c19885468017 0x42462908d62a11f 0x1d2a849c0331e41) (w 0x2944660474b85aa 0x80c4ff5095853e 0xdd41de835aa12f 0x16a42b2509986e2)))))) (q (q (q (q (q (w 0x4276681837ca137 0x427e0b483370a8d 0xae0b483370056 0x200a850c01d16f5) (w 0x1a4c12990a3944e 0x150a349c81516e2 0x4f41f050a58c46 0x9c434f88b2a14f)) (q (w 0x202a854c1891b9a 0x3d2412946938d26 0x2b1400746938d26 0x1a4e3498814958b) (w 0x4ec07b80d31d2d 0x18f45344e978a12 0x64a856c7e72157 0x42be0d281a103d6))) (q (q (w 0x2dc440586d31009 0x7fc2f850b18d26 0x12a4250870ca167 0x42de2958426a16b) (w 0x2f2613581df1791 0x30142c650b99e36 0x1a4e3498804980b 0x42c640a8a7f2161)) (q (w 0x42ee48a83111c85 0xfe4832898d2071 0x4dc1058308931b 0x42fe1f88610a17b) (w 0x3442860d08b0fcd 0x3c8c5a64de39bc6 0x3544014b4d8222 0x431654a87e6a187)))) (q (q (q (w 0x4312863c6370c9d 0x3a5a864cb712162 0x195274bc13b09ba 0x2af481e50cb91ae) (w 0x50c55e8320a19b 0x43360a190cca19f 0x43341758213063d 0x1ed41b281a2a19b)) (q (w 0x3f4418d50d18312 0x22ac13482950596 0x3c6a869c22f01aa 0x200a62dc29518b6) (w 0x1a4c85889f321a6 0x1a4e12990c916e2 0x20ca62dcc5b1155 0x2a9434950b19676))) (q (q (w 0x4332349c815080a 0xd0c74a50c98286 0x426e19f909a9d2b 0x3c740e181f904e1) (w 0xf742f850cd8312 0x33cc00e8426a1a7 0xc4476250d5849e 0x2abc45943119286)) (q (w 0x2d2a4a1cded0482 0x128c4f04aaf827a 0x109c212800321af 0x1c4438f50d9a1aa) (w 0xa5c0ae849d022e 0xc06b809b053a 0x4354126824f084a 0x572388c405045e))))) (q (w 0x436e126824f053a 0x6ca86bc00121ad 0x3bac7be50dd842a 0x437e14e82fb0e7e) (w 0x870c6ef1f15 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,66527433515093),(5,7969957318476893986949),(15,103366240837765),(19,8412688191692588884104),(20,108312969494662),(21,9298240002964197539973),(34,13825794191),(39,8191327264454321750151),(44,1085486270740832391),(46,7969817686545534173316),(48,936845490254913669),(60,1216014784571498502),(65,5476443726140886613743508215889926),(141,1126021967399051411),(146,7674638250120938897544),(181,12148121733),(191,172879062711266732600041178527995361681414),(213,220455974060076),(215,139650863194285),(225,9372026980363983577262),(233,125906699346101),(240,30239925592079),(259,15100977305),(269,72845455265533976401526924),(284,15089697890763104739346),(297,57180443811892),(304,9372067512757542764694),(305,14905541237437054328885),(312,104465886920854),(316,1107989974220185750),(322,9372031488361724780718),(323,572024230469156911),(338,14905541237436853002284),(340,4575067281746565644332),(341,125907034923189),(342,7423676388582859890083266424193084),(350,127005875413142),(353,12685058222),(368,139103321989303),(374,140200551833772),(377,9371810785588281720979),(382,1315106070867517444),(386,53330676228104),(389,17114603713),(392,1157531219388473479),(394,6644211748),(413,1031445275444158597),(430,8117526774614909821076),(446,224306412503116),(473,38387453479846891496267846),(477,125908847091925),(484,1035945575395221638),(493,563003284902903825),(501,77380144799411771899838671),(502,123709689569425),(507,1022438075987951764),(519,14757800630218742456338),(526,981902380739747991),(528,4501446957881608413234),(536,8449626718586067517589),(553,999917878962077846),(556,123709488226454),(567,140754200223897),(627,4649011904371877331020),(628,4649007398023202455628),(636,633902378470275643323539177662),(655,10773348928149529075716),(659,1013410532210974855),(674,1062975421308764229),(687,1121527164602982497),(690,130857387475110),(692,17114800369),(708,1085491218207924384),(751,140750441865376),(764,9408979023553701093557),(768,77682782100701648134906037),(774,9445881522748665733301),(808,17181909207),(814,125907034873992),(817,127005875159187),(825,5903647235700213604437),(839,628947897750357090495676924070),(840,1157557610485874752),(841,138545445134421),(852,1153061708313116862),(853,1121500773102297223),(860,140204444664033),(881,213856219611140),(882,391858252256043033),(883,216055242866692),(884,218254266122244),(885,68726725247061),(886,213858904293420),(887,222652312633348),(888,3318039),(889,224851335888900),(890,7748447747163028619411),(893,3252489),(894,3318025),(895,8486515684436188381248),(896,3219725),(897,3318029),(898,3318031),(900,3252503),(902,3320765255823988736044),(903,3350807),(904,247617327518318020268919267334),(905,3219739),(906,3318043),(907,15100813376),(909,3318049),(910,1148557008100057152),(912,3219749),(913,3252517),(915,1107991623890297013),(916,3186983),(918,3252519),(919,3285287),(921,3350823),(922,216057927548972),(923,14646976032994075500562),(924,217707194990636),(925,14905230450026009223186),(926,222105241501740),(927,224854020571180),(931,3285297),(933,572024227247915055),(934,213861052039244),(935,216060075294796),(936,220458121805900),(940,3350845),(944,3350847),(945,1040435979809554582),(947,3219781),(948,3252549),(949,3318085),(952,3252551),(953,3318087),(955,222657145061452),(956,14942268070955837972498),(957,217709342736460),(958,14647120165776485146642),(959,218259904036963),(960,224307217989731),(963,3285329),(964,3318097),(966,216060880781411),(967,77078356129421226556498138),(968,3219821),(971,1139514621653680180),(972,3318109),(976,3318111),(977,1148541615004664012),(979,3252585),(980,1085494518890045575),(981,1139534415078260870),(982,2213848004917117108228),(984,1040455772025577638),(986,127008761233591),(987,3285357),(988,2990417),(992,140202833862860),(993,508942495712141344),(995,9445872513899875238061),(996,77380587633869427754893516),(997,1139548161390158012),(998,127008895303815),(999,1031423830403367044),(1008,9150233644883486449689),(1038,140754200305817),(1043,977380085454536756),(1100,463924093772251215),(1101,8855473083358559150134),(1102,12617949317),(1103,69827377741886),(1104,51682885672982),(1105,563009333223923780),(1106,140200686117036),(1107,69825297276990),(1108,77077323026176458423279776),(1109,4026982453),(1110,9408812373322977894598),(1111,633891798266001797567702925336),(1112,1108016365720461478),(1113,130857387319462),(1114,47832447057945),(1115,38387564232378275183771710),(1116,1153061708313116883),(1117,67624126308374),(1118,51682885394454),(1119,117107988676740),(1120,34088551882774),(1121,1153061709319864540),(1122,6174728277),(1123,9408839395470833500310),(1124,99516071190662),(1125,118211795656837),(1126,76171182104325591295041700),(1127,495453140528439366),(1128,977386680309416000),(1129,119305065365528),(1130,6641516985456201039924),(1131,119305065463832),(1132,1148557007965921468),(1133,1148518522240204950),(1134,9445881522749001547966),(1135,192970331111500),(1136,1085473625350406279),(1137,1148557009375428796),(1138,1148557007965921461),(1139,1157565304919687264),(1140,140204713124056),(1141,54432134520902),(1142,977386682524008512),(1143,8338793068526037368886),(1144,1108012517094514854),(1145,1040450275608510614),(1146,69827377872990),(1147,572017632124526614),(1148,1153054008711561404),(1149,990910679573217485),(1150,5839167556),(1151,1144033612632408160),(1152,9445872508951536042180),(1153,69827377872958),(1154,1153061709319864508),(1155,572024229194113079),(1156,572025878461554743),(1157,1148557008301686972),(1158,8412724170455587283040),(1159,10805780544),(1160,972861642218995776),(1161,103366241140884),(1162,12953534641),(1163,3691421732),(1164,990910679573176468),(1165,1153054008711544992),(1166,1153060609002840217),(1167,105007722922016),(1168,1139548159443697773),(1169,37783101322570959925256240),(1170,136905774579798),(1171,16711876791),(1172,9445872508951536083125),(1173,1148550412171165868),(1174,136904298913985),(1175,118209782366343),(1176,12617949331),(1177,117110606307475),(1178,117110136283270),(1179,118210855846020),(1180,1148522920622334100),(1181,9445872513898734166197),(1182,990910129817165977),(1183,1148522370866495638),(1184,1148524020133937302),(1185,9408879913571680878758),(1186,75263528301732459881398372),(1187,9445872497403912134830),(1188,572019281996005438),(1189,1139529467276443796),(1190,121510666346702),(1191,14832804046),(1192,103366375415956),(1193,118761014739080),(1194,105015844151461),(1195,9445872508950931939516),(1196,1153060609002676412),(1197,118761551667347),(1198,8855464059666629992472),(1199,127005875159172),(1200,130857387475127),(1201,9371909813096862621718),(1202,104465886994582),(1203,66498779274588898083504276),(1204,8449599694787602456724),(1205,17114833145),(1206,9297843613625530097688),(1207,7895931627206777421888),(1208,132504104501384),(1209,10805780576),(1210,1139543209829433504),(1211,69825498669118),(1212,116010759012502),(1213,1139534415481462938),(1214,77380587521269540660576461),(1215,1148518522441351303),(1216,16980353230),(1217,5704810547),(1218,140204444418241),(1219,15503589511),(1220,1153060609606820021),(1221,1144045712428294318),(1222,9445818456959041667225),(1223,8523287566048020906046),(1224,132502762324104),(1225,106115020202120),(1226,1153054008711561376),(1227,1153054011597389997),(1228,1153060609002700973),(1229,572008835561537558),(1230,118207768879236),(1231,16980582625),(1232,968374537145335958),(1233,100615582834820),(1234,572010484829126688),(1235,132504104517768),(1236,9371635123209427206198),(1237,1153060605781213337),(1238,118761551667348),(1239,125352715100269),(1240,118761216049161),(1241,69827377725500),(1242,571992890495352870),(1243,869298093920936096),(1244,136899936329878),(1245,10268876934),(1246,972865490711019653),(1247,37783101295547713162223684),(1248,125909249728676),(1249,16712122581),(1250,5570527285),(1251,33854018585810625662386222),(1252,2576143351784017104486727181410367),(1253,4685909891719199383577),(1254,139644487065687),(1255,16711999704),(1256,9445881522749001547998),(1257,139103590695085),(1258,9298240002969432588484),(1259,15906218120),(1260,1135039063399170184),(1261,139100905971886),(1262,959382182505381981),(1263,32989040255012),(1264,3689754181594427990020),(1265,125906363785390),(1266,572010484829143110),(1267,1139536614974398660),(1268,571992890495336480),(1269,9335160511064274591891),(1270,3837386668333064380454),(1271,34088551882790),(1272,16980091054),(1273,17181909175),(1274,99515802632324),(1275,12147925126),(1276,9224412492627606724791),(1277,314473646348514927369418973228),(1278,9372026914934182633559),(1279,4685981960860726591535),(1280,100617327837351),(1281,139100503318661),(1282,74357461319975881103687815),(1283,69827377856604),(1284,571992890495377446),(1285,9335160511064878760114),(1286,17181909223),(1287,2361467000100808409132),(1288,436900847075991577),(1289,8855464076159572877366),(1290,77380144857956366622785709),(1291,1153054011731607725),(1292,140204578291884),(1293,30240126844950),(1294,4685909891719534927897),(1295,563017031214440493),(1296,508960090515308561),(1297,114905475416096),(1298,8449626689443103457372),(1299,68723839262773),(1300,68725651284021),(1301,4686035998007666155573),(1302,2140029502323630850052),(1303,68726725288021),(1304,508960090381033489),(1305,1153027620096827559),(1306,50583239565348),(1307,201764276387884),(1308,10133700633),(1309,563017029805252677),(1310,1139532216055480524),(1311,572019281996062758),(1312,103366375415972),(1313,99517815898244),(1314,486445941139071012),(1315,127006076666023),(1316,495453140528291910),(1317,105011884277870),(1318,563017031214735452),(1319,869299194304921745),(1320,8254881845),(1321,9408965512754617892927),(1322,563012082607071317),(1323,139103053717710),(1324,37783101313563761207640132),(1325,141303956250688),(1326,106115557138606),(1327,68725651431484),(1328,563000536661000252),(1329,105559626096665),(1330,9482747975546707083364),(1331,864796144030826669),(1332,16712122521),(1333,99517749108884),(1334,139104933036273),(1335,139104933036225),(1336,139103590326408),(1337,13221142610),(1338,69825297104947),(1339,16711999701),(1340,8892267480221696008334),(1341,609126650398519927660924878935),(1342,572025879736918108),(1343,68725987008597),(1344,391859901523484697),(1345,117112149426308),(1346,1031448573777313925),(1347,68725651243061),(1348,9224480046622218576019),(1349,572010485164728352),(1350,1040437078246555702),(1351,5152252032179510946872818144542867),(1352,136905708183705),(1353,136905708200089),(1354,17181909145),(1355,1153060604975915181),(1356,572024230469492830),(1357,33854018585804027250196524),(1358,563017031214342189),(1359,53199193175658590463164552),(1360,84122438541446),(1361,123705796796564),(1362,68725986992210),(1363,1153058410315129045),(1364,140204712394816),(1365,136905372786913),(1366,117657945956485),(1367,508960088569397265),(1368,74357239914028594649227462),(1369,1040455223679320279),(1370,9076770979995400183955),(1371,972895730301067411),(1372,118209782145156),(1373,9408965501208202059959),(1374,12953559214),(1375,495453140528439334),(1376,16712122593),(1377,1153045212618424494),(1378,9076694401208206639236),(1379,54709354136819870991163484),(1380,1144046262788087982),(1381,38387490413869084560539692),(1382,468430991934283783),(1383,9445746397715736690781),(1384,1071983720276615343),(1385,1135044010664796341),(1386,7969808689242353901701),(1387,1148550409084117152),(1388,16174596241),(1389,140204712886465),(1390,9445746396616225038496),(1391,9445872500154570481824),(1392,2109620692289712716710386317246500),(1393,118757994471557),(1394,563017031214735420),(1395,9076870067985174544455),(1396,105011884302430),(1397,4612194982366663966756),(1398,1107986125593821207),(1399,136905372737752),(1400,139100368961689),(1401,140754468642997),(1402,633897844408075202315341496480),(1403,1139543209829392544),(1404,1040435979809603759),(1405,1148524020133937318),(1406,9445872513900143747260),(1407,8855473099851636269140),(1408,1108012517093875847),(1409,968391031027835033),(1410,124807187701924),(1411,140203236565127),(1412,124806717800596),(1413,1153054011731746992),(1414,8302021240249378193558),(1415,9408852906269715513494),(1416,83023128215684),(1417,1040432131183132807),(1418,127006882062515),(1419,76775866208404963610247316),(1420,1031423832416747653),(1421,1108016912255041711),(1422,1107986125795221654),(1423,1040435979809628310),(1424,1040450275138142343),(1425,55313890842610679671480414),(1426,4685981960860727042096),(1427,1148518522441531542),(1428,544992186539229222),(1429,1148550411634352305),(1430,1085491219751551112),(1431,9445881510650816422063),(1432,9335065929974743187604),(1433,139101174472878),(1434,9445881516151260635312),(1435,9445881518900173586611),(1436,1108016365720871110),(1437,17181909217),(1438,8892371098751481217159),(1439,9445881516150320717996),(1440,16712081633),(1441,135802303979668),(1442,16711999713),(1443,633902378470167539337880051891),(1444,8855473082259450224692),(1445,508942496181780497),(1446,7969817686545534091396),(1447,117110136520837),(1448,100617461858437),(1449,8855464075059792781364),(1450,9372026978707803414633),(1451,8855464076159304409142),(1452,9298240002412830990441),(1453,1080990362527146085),(1454,100616522317956),(1455,9408924968811891458255),(1456,631425893449098665299034153170),(1457,1144037465016746079),(1458,1148550411634647223),(1459,9445881489758954578080),(1460,1153060605781270688),(1461,9261305965378909757502),(1462,103366241173637),(1463,1747442840008957956),(1464,136346421878869),(1465,3136320334185749331972),(1466,1080994217999302821),(1467,1080994217999442085),(1468,77380587620358628872519861),(1469,46733808074805),(1470,9445881522749001416894),(1471,1787959290313760772),(1472,1837530776884428881),(1473,15053052130835049431118),(1474,4169459613798752714829),(1475,3173083187703512612868),(1476,37480722248671019093557292),(1477,59929558425677),(1478,47832917008403),(1479,34088551653395),(1480,10805764121),(1481,53332421550148),(1482,572010485097603104),(1483,633902378470248625024578281678),(1484,106115690905654),(1485,1080994217999442092),(1486,1148540514956067020),(1487,391851654649405465),(1488,1153060607593251003),(1489,4575080794195117850668),(1490,990910679573217461),(1491,1139529467276443829),(1492,9445872513899875115196),(1493,1148536666665402575),(1494,572019281996062790),(1495,69822679752751),(1496,132505044287623),(1497,1067415241476603984),(1498,1026919682899542182),(1499,508960089911697440),(1500,4685981960860727042128),(1501,12953329680),(1502,563003285440167968),(1503,572025879736918076),(1504,2361457992901419450412),(1505,37783101295547713162223652),(1506,175375997321260),(1507,4648867771589467684908),(1508,311980235037594166445973274646),(1509,120960709206197),(1510,68725651243067),(1511,9408965508355497582782),(1512,69827176046639),(1513,69825296998447),(1514,1148557009039663292),(1515,4132476041012858945552),(1516,1040453574210543826),(1517,9408979023553701462238),(1518,65289300052602024003633177),(1519,10773348928149529133060),(1520,30239858483222),(1521,563000535318634528),(1522,563007134804648013),(1523,68725651284027),(1524,563007134804615245),(1525,468430992672219143),(1526,468430992873758767),(1527,544994935452770340),(1528,3726656680789526233092),(1529,3837386691975785865248),(1530,114362497957957),(1531,9445881516150924902576),(1532,486445941273698372),(1533,1139516820879220909),(1534,1513271053555212304),(1535,9482446177196128600118),(1536,468429892825489444),(1537,787368252881775604444546121774),(1538,33853944789819433645621292),(1539,69825297129531),(1540,30226281806191365070143494),(1541,1157494381789184064),(1542,1108016365720871127),(1543,1148550411634622679),(1544,468430992873545735),(1545,109407715909714),(1546,1153060609606778989),(1547,572024229395554336),(1548,572025876515348512),(1549,4501496501875354517541),(1550,5172638446277990141194655717916862),(1551,127008023158934),(1552,968378385771700374),(1553,14942254526617757040644),(1554,972895727079120967),(1555,1144046262251085974),(1556,572024229395554366),(1557,69826370846779),(1558,77380661434359820882550991),(1559,140204712829121),(1560,68725181653069),(1561,33853944789827131569438764),(1562,179776191578188),(1563,1148550411634647206),(1564,571992890025566240),(1565,9076883578784056795311),(1566,1148557009375109293),(1567,14757962747159199006766),(1568,9408947493957323702462),(1569,972895731106373767),(1570,391858251249393671),(1571,9408979020803646873781),(1572,68725584339012),(1573,1139540462862188716),(1574,9408947495606255362220),(1575,117110941868213),(1576,14905473675745324285998),(1577,127008492937429),(1578,118760544960647),(1579,633901773749088904827306033340),(1580,77380587633869978248642737),(1581,77378373691230085932556313),(1582,1040450275608494216),(1583,16175022289),(1584,9445872508951535780027),(1585,53332488609824),(1586,1108018014988058799),(1587,1824027674583752780),(1588,1783495277937418316),(1589,1121517267924459668),(1590,563003286044188704),(1591,436895898266763281),(1592,132504104681649),(1593,138000857333908),(1594,74357461301979076122427542),(1595,9297978721614351212598),(1596,106115020128404),(1597,119861197504711),(1598,3984965149814424215629),(1599,68726725247067),(1600,563012080190726176),(1601,8412688191692588777604),(1602,118761216065669),(1603,8412688191693260423366),(1604,7969952822025031950483),(1605,633902378359595187678180262094),(1606,7969930297429825085575),(1607,1153060609606459485),(1608,999917878961954951),(1609,8523395679932774531204),(1610,9445881522748665798861),(1611,117110136520878),(1612,140204444623064),(1613,1121517267991568565),(1614,1144046262788169902),(1615,31435871794158843363450912),(1616,549493036985049138),(1617,96768164429861),(1618,1468220762757849127),(1619,33853944789819434383802372),(1620,68726255427661),(1621,96768164659209),(1622,463906499438460975),(1623,463901001544548359),(1624,2089231806845254059076751080964100),(1625,468430992672694351),(1626,98414478770258),(1627,292766964148076561),(1628,1107989974220161199),(1629,130300517253180),(1630,1148538315999994054),(1631,55531511914501),(1632,563017030878896181),(1633,136905372664001),(1634,17181909205),(1635,571992890830938144),(1636,103366241173657),(1637,9445746397715736682656),(1638,572025879736934494),(1639,1139547611433017559),(1640,140204444491992),(1641,15503491207),(1642,972877036053012613),(1643,9445881522748464226476),(1644,9335178533710866424028),(1645,9335065929974743072916),(1646,9445872513900143747292),(1647,76471605598141298865512584),(1648,9445818459157528420528),(1649,9408979019154983493822),(1650,1139547611097399511),(1651,7969961822626344386713),(1652,4169450606599229276177),(1653,84122438541444),(1654,1031445275242807444),(1655,972865490711117959),(1656,16980418741),(1657,3689731665791421562884),(1658,9335178527112722612397),(1659,2576145822525718206518734099038252),(1660,633902378359451046648762261656),(1661,8486529173794392449040),(1662,129757876101316),(1663,9076770979996407218326),(1664,572019281391935567),(1665,1842020078028251140),(1666,77380661434330680401559725),(1667,2040023),(1668,9445881505702342967468),(1669,1031448024491663570),(1670,1013430876867567764),(1671,9445872506202488479932),(1672,1153054011597529264),(1673,508966138433806372),(1674,563003285842878496),(1675,9445818456959444770976),(1676,6376087637),(1677,990910679573217413),(1678,887312492832915590),(1679,53330676228118),(1680,66498779337639292866560134),(1681,1139547609687924917),(1682,9445818456959444811991),(1683,120960776315013),(1684,76473450434700800018350225),(1685,1108016365720846543),(1686,140203236540623),(1687,1824013929413140486),(1688,9445881521099398504670),(1689,125906229526694),(1690,130857387704535),(1691,8449581677640984625285),(1692,8523368657784919343254),(1693,1153060608667254977),(1694,139104395731097),(1695,118757524684948),(1696,1031443076219551892),(1697,1139548160517644476),(1698,626470506071762926246175490224),(1699,1148557008569901229),(1700,3689610048812018343940),(1701,572010484829167638),(1702,127008962683044),(1703,9076770979996205965462),(1704,1121518367436087446),(1705,720660063086346385),(1706,74770079342629),(1707,4612122903329531928601),(1708,136904298733721),(1709,9445746397716005126337),(1710,9076798002144061571207),(1711,1121518367436087431),(1712,136905372737751),(1713,1139543212245663908),(1714,9076770979996205637767),(1715,1153054011731607697),(1716,4686035998007800373303),(1717,96768164569223),(1718,508960090515251217),(1719,1139529467276443801),(1720,139102651064473),(1721,1085486271345229960),(1722,12483657775),(1723,1108016365720846471),(1724,1148557006153941085),(1725,76472860125378542650794137),(1726,549493036112338997),(1727,8302034753247350726816),(1728,572025879736934462),(1729,1153054011597390017),(1730,990910679572709523),(1731,77380144857966262831538351),(1732,138554573168781),(1733,1031443076219043987),(1734,127008962543780),(1735,571992890830938160),(1736,118761216065689),(1737,1153060608667254995),(1738,9445872495206566863053),(1739,130857387614374),(1740,571992890495377430),(1741,4685864843627626668057),(1742,4021678471983831351342),(1743,1135039063399170237),(1744,127008022667411),(1745,1148557009375502517),(1746,1153061708514320560),(1747,1153054011597381808),(1748,6936696432327499325573),(1749,11812503591),(1750,129757741613093),(1751,9445818463005751771311),(1752,572025878663061566),(1753,563003285440184388),(1754,1085497816351277192),(1755,9076798003793396162710),(1756,1085491219751534728),(1757,127005875273864),(1758,125908376821907),(1759,3763487110843433541638),(1760,1148557009375502556),(1761,13503584177088541343783),(1762,1148524020133838998),(1763,118761216049305),(1764,9335065929974743187652),(1765,1148557009039925461),(1766,127005875388566),(1767,959366238378950809),(1768,972885831676248197),(1769,136903493345433),(1770,1108010315185176726),(1771,1139548160517439581),(1772,118757994471574),(1773,33551713172779043142451252),(1774,1805973140476846086),(1775,125906363785364),(1776,743156068171702373),(1777,5192893614550836907584111668412592),(1778,423386197419933718),(1779,1144046262788145329),(1780,139103590326425),(1781,132506654728328),(1782,1040435979809603750),(1783,16711999641),(1784,47834460635158),(1785,1148548762367180998),(1786,1837528577726980174),(1787,1148550411634393254),(1788,38386715538020300621275180),(1789,88859885128367218314625030),(1790,127008962560183),(1791,4612194982366798454852),(1792,79171347292193),(1793,83569393803297),(1794,2555821323262962288069097571147801),(1795,15101280465),(1796,423386197889835033),(1797,9445872513898734149806),(1798,117108727029908),(1799,4686035998007800537120),(1800,9408852905718818726041),(1801,1153060608667312321),(1802,1013428677710069965),(1803,563000534513369133),(1804,131957436235919),(1805,391858251249369095),(1806,1468229559052197894),(1807,4685909891719199383574),(1808,17114800353),(1809,132502896541832),(1810,100617461899397),(1811,423386199433338905),(1812,3006791),(1813,132502896312455),(1814,125908511531156),(1815,1148557009375518910),(1816,76473781971626089083576337),(1817,99517614891174),(1818,572025879535558743),(1819,17114800321),(1820,960679253549839124742575448108),(1821,140754200305877),(1822,135255434215559),(1823,140204444393665),(1824,1031448573509214404),(1825,1107989974488637606),(1826,131957302001805),(1827,7969714099904673005700),(1828,1139541013222080686),(1829,896286151345365074),(1830,1153060609606721724),(1831,77078356160951919358492861),(1832,972865490711134356),(1833,9445746396616225054880),(1834,37480131907821365780660300),(1835,4685909894469454929945),(1836,9445818456959310536864),(1837,4685909891720273322016),(1838,114905475432480),(1839,122609573044256),(1840,563003285440004149),(1841,972865490711117957),(1842,9445872508951267483824),(1843,1040449725516685462),(1844,139104395829441),(1845,140204444623079),(1846,544996034964398118),(1847,544992186538844167),(1848,4612231016111485501508),(1849,572024227046481959),(1850,1837521980522930254),(1851,1080994217999040653),(1852,72544293960510362747142292),(1853,55528894382085),(1854,9408979023553500029150),(1855,140754468692149),(1856,42208120912556818846592187533595189380),(1857,33539064520742),(1858,47832447000584),(1859,1144046262788169905),(1860,9408979012556504359090),(1861,9445872508950931742893),(1862,139103322218702),(1863,9445818456959444811989),(1864,423386199231766547),(1865,100616321048711),(1866,31133160660864922755940356),(1867,314467903545020866413271195673),(1868,4169432590551519699012),(1869,9408839397120100843670),(1870,47832447107091),(1871,563017029469773901),(1872,7969961813278951940243),(1873,117110941851801),(1874,139652338819167),(1875,53332421533776),(1876,508963937866604583),(1877,1148541615004565708),(1878,1148544911525994674),(1879,14757823148216879308818),(1880,292766964148019217),(1881,84023517582450822507331602),(1882,999917878961823879),(1883,999917878961578119),(1884,69826371084375),(1885,572017629976780822),(1886,5172640919437247721031143905239172),(1887,38386900045993434027507756),(1888,4027015221),(1889,53332622811168),(1890,100617126355079),(1891,136903694008374),(1892,9482747966750479745108),(1893,83019436843090),(1894,3763342978061292322820),(1895,8486529194685113376822),(1896,191870819483724),(1897,7896165820435117408342),(1898,1992455546985175367684),(1899,139104932995255),(1900,9187563999788758646808),(1901,68916594074382001775902852),(1902,1139548706716352662),(1903,81073589989720068),(1904,161079661477892),(1905,140754199494710),(1906,2140065532221906542598),(1907,572017631654699070),(1908,16711868599),(1909,436899197473169440),(1910,572017632325853246),(1911,972878135564640402),(1912,1153060609002946765),(1913,131406606581964),(1914,122610379243724),(1915,495453140528029734),(1916,572013781216305199),(1917,999917878961954963),(1918,869299194305052817),(1919,9799016582),(1920,11812520069),(1921,67103352950413652806238343),(1922,3542193746401240399948),(1923,9445800424966601416864),(1924,314474552341826793549437788213),(1925,4686022496006420889679),(1926,454899300049502253),(1927,563017030409134125),(1928,13503521126143398363185),(1929,140200014872726),(1930,77078245480485829779841196),(1931,990909029164458132),(1932,120960574496901),(1933,391847256133115929),(1934,130857387729079),(1935,9371909829592087273534),(1936,3763541157889266212870),(1937,972865490711109768),(1938,4686036006804967432240),(1939,37783101318059662709833774),(1940,4685972946511357853718),(1941,7969952794534355206277),(1942,1013427026294735001),(1943,9445881521099197178046),(1944,130857387212871),(1945,423386197419933721),(1946,391843405828792327),(1947,549493036447842323),(1948,14647264289761727758386),(1949,423386199232012307),(1950,121502545084448),(1951,572008833883758630),(1952,1107989974220185766),(1953,468429893160902701),(1954,1842007985816510510),(1955,240188478282967622498522669102),(1956,563003285440045109),(1957,436884902143983641),(1958,2140056525022651785220),(1959,68726725238869),(1960,135802303979684),(1961,1062975419295604903),(1962,279808000370424894123485380652),(1963,69827377856572),(1964,563012082741321764),(1965,4686036006804967137335),(1966,2576175538225075449395465706487852),(1967,11073454133),(1968,572010485164728400),(1969,972894628239057046),(1970,34156176249234388490338350),(1971,549493033964593171),(1972,68723436593188),(1973,572024229798355023),(1974,1837538473331581004),(1975,69826370871355),(1976,1842033274382549031),(1977,8302034753247350358161),(1978,68726725271643),(1979,15053106176229332729888),(1980,68726724976693),(1981,27203708975711765798461486),(1982,15053052124237509902368),(1983,508967238012370989),(1984,13221158997),(1985,10268852361),(1986,3763397025106856566790),(1987,8855450553817697361982),(1988,4612235519711716900941),(1989,1819524072808636460),(1990,792723704639537286),(1991,139104060448961),(1992,1062975419496824969),(1993,91813382119446),(1994,8265033158360258347104),(1995,554003234286264358),(1996,4685981958661636603942),(1997,14295498905),(1998,468430992672546863),(1999,1148557009375428781),(2000,118208238657686),(2001,68915413338628501955215492),(2002,508963938873499696),(2003,508942496181723153),(2004,99517480599705),(2005,9408979023552627589310),(2006,122106193749516061940129836),(2007,122103906101030099490308114),(2008,1139548160853287093),(2009,572025878461669447),(2010,572025877991931983),(2011,1085491219751551172),(2012,9445872513900143550645),(2013,4685981958111276572727),(2014,130303739084936),(2015,22655962907017433922369577055454558456647275192324),(2016,68725584339004),(2017,5192925800084979504328948749828302),(2018,14905252968024146075666),(2019,15101305038),(2020,240188478356786131135161884676),(2021,450407797197561881),(2022,105011884302446),(2023,47834460512281),(2024,12953329760),(2025,572024230267854903),(2026,127006345191602),(2027,3689691126247949672454),(2028,2028476196176672308781893372026902),(2029,37935298846725),(2030,450407797197316118),(2031,4685936904520669257750),(2032,563009883046584356),(2033,6752310062980900307046),(2034,42540448223629862054801941758622761174),(2035,127004801384580),(2036,4686036006804967399511),(2037,436899746759057433),(2038,55529699713069),(2039,4685909891720541560857),(2040,9445872508951535943856),(2041,139100503318681),(2042,68726725025851),(2043,1153027620096893088),(2044,441397847553171511),(2045,4686022496006420889647),(2046,139104932995288),(2047,4095636601008636354566),(2048,9076838540037124972679),(2049,106115691372716),(2050,9076667379610442629270),(2051,1148518522441482390),(2052,8993669139),(2053,103915996872853),(2054,1837538475210555468),(2055,42207857236280210738079268007993999492),(2056,76775645023141205654954116),(2057,572019281391763503),(2058,1108018014988214447),(2059,12148129940),(2060,69825297096763),(2061,141303419297927),(2062,1148550411634647238),(2063,9408695262138332397718),(2064,1139514621787897910),(2065,1783494178157273166),(2066,1139543212245418148),(2067,68726725247027),(2068,138544975372373),(2069,139105066926284),(2070,1157564208629153856),(2071,76472675581343621977350280),(2072,1319609671501783044),(2073,138004548853956),(2074,9445881516151260635309),(2075,14905261980171605827628),(2076,132506252247193),(2077,869298644213735591),(2078,1153061705292939424),(2079,132506520928429),(2080,132506520682669),(2081,16174760113),(2082,140204712665248),(2083,127006882062486),(2084,125905893957768),(2085,4169432591651031146543),(2086,88859885128367218314625047),(2087,76775645023141205655044228),(2088,563009333223759925),(2089,67623992074276),(2090,1324114369768120326),(2091,1013397887357468820),(2092,76776124679021169091444917),(2093,1819489987679658030),(2094,118760544960665),(2095,436896996973273113),(2096,55531042127877),(2097,3689691126249694732292),(2098,132506252263577),(2099,1139541013222342862),(2100,76775054254375360639983641),(2101,468430992873914404),(2102,76775054506598381725949977),(2103,1040445326530584712),(2104,7637744768020833747080),(2105,10805780496),(2106,725163660230271057),(2107,725163660230271068),(2108,222852783929048801469377454126),(2109,562985691710447648),(2110,127006882062436),(2111,127008962543797),(2112,508966138500735024),(2113,572013783364026447),(2114,83018967064646),(2115,9408947463717465219244),(2116,4575224926977527496773),(2117,136905372737689),(2118,140752589430967),(2119,132506520756388),(2120,1139543212379906212),(2121,3763541157889266212873),(2122,68726725025845),(2123,4685981960860726730799),(2124,8486475169086804394118),(2125,127004733988935),(2126,27204041026120535947534340),(2127,15839568005),(2128,382838957232398341),(2129,100063947268149),(2130,135805055565988),(2131,831929559901757939104627564577),(2132,1157565307470405782),(2133,16711606425),(2134,16711606296),(2135,1035927980860309638),(2136,1153058406019104822),(2137,797199263834374224),(2138,37782363340203724858834988),(2139,454917993894920229),(2140,20937105661722705870220209271324483606),(2141,9482734445510197125286),(2142,508942496047505425),(2143,1153054011597365424),(2144,136905372737560),(2145,100061396803607),(2146,17181909016),(2147,17181958393),(2148,140754602696857),(2149,1153058401858355224),(2150,9372026980363983577238),(2151,1153027619291512985),(2152,1040455773300646064),(2153,4169459613798484017169),(2154,30226281806182569849536518),(2155,247617327739701478148230651911),(2156,2028481147936755663327796568408070),(2157,10773348934746800275460),(2158,102266461061265),(2159,153823748644475007592568984539406925209646),(2160,38385793133245025526792196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720998,get4 s2720998 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720998 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109c21283291f91 0x1e647d64fc9880a 0x3eb684484af0b62 0x142a5eec33f17b9) (w 0x422609d8fc907a6 0xe12871d0bb0345 0x235c56f50e58782 0x82c67450e790ee)) (q (w 0x40be269902e99d3 0x4ca81bc2cd206d 0x84c4a350e9852a 0x36ba4d5c9ab0582) (w 0xad615a89f12086 0xad463090431b4d 0x15468142b58b22 0x43b602a80fca1d7))) (q (q (w 0x4ec26e908901ed 0x2dec6048250a113 0xcc481986829813 0x6f45d150ef8b3a) (w 0xc62879c27f21e3 0x43d611385992006 0x69267cc66519f1 0x1b1440550f780d6)) (q (w 0x43ee5b8869321f3 0x2dc487d86af1399 0x1b0c40850fd8d26 0x228287fc69316e2) (w 0x42ac5b850fda1fa 0x26e2880c8030fce 0x2dc487f8aaf20e6 0xb4c87d90fd0196)))) (q (q (q (w 0x1b1c40287e72202 0x1abc40b869316e2 0x33ca4dccb710d26 0x101484484271fb6) (w 0x3dc06780d321fe 0x205c87d89b90276 0x26e65b886930d5e 0x3f6e0a983231b19)) (q (w 0x26e45b886c71009 0x27c462b49b98d26 0x27cc41b4c5798ca 0x26e454a8b70a113) (w 0x27cc40150fb8fce 0x43fe4dc8b7121fb 0x3b5c31e8ac110e9 0x94c87d8d9b1006))) (q (q (w 0x1faa560c69316e2 0x29a43fc50fb952a 0x43ee87d8ed70c7a 0x126c31c8e4b18ad) (w 0x315e20284dd0a12 0xad4877902b19b9 0x315c8448e97106a 0x142424d8ed7056b)) (q (w 0x2dc44dc90fb0276 0x1a4e56084dd0d26 0x2dc434989f31071 0x2a543fb46939372) (w 0x39d42124c57941a 0x36420290610de6 0x420c3888d4b01ae 0x2b046a580d9080a))))) (q (q (q (q (w 0x389c62b869304a6 0x2dc456084dd0d26 0x82477246939372 0x27cc50688369583) (w 0x366406a90ca9c97 0x94c4dc8b71000e 0x3eec62b4e97a1fe 0x43fc74b84dd1c4e)) (q (w 0x1a4e4dc8b710d26 0x205a62bc9f10d0d 0x26e45b890c70d26 0x3a5e31b88168d27) (w 0x202a841c05f1dfd 0x140445a4d599ab2 0x43f471388c52113 0x195423e880aa18f))) (q (q (w 0x42c64f990b0a197 0x2c8e22480cb1645 0x2df26a3cd471149 0x43be33286a50796) (w 0x94287dc09d04ed 0x40ac3e450ff852a 0x440e2e28564a203 0x109a882c5991149)) (q (w 0x1b1c86251078a5e 0x431436390c6a18b 0x431436390caa18b 0x431e2418ffca18b) (w 0x183a862d0c51009 0xe8477a50cb8b8a 0x2dc68628b709deb 0x438a862d0c51025)))) (q (q (q (w 0x1822871c6470312 0x2cac2e18e2f220a 0x26ae26589aaa213 0x442e19b816f0a85) (w 0xc62827c0ab209d 0x195c343510d8426 0x127479083b10d2e 0xe4462849b0946)) (q (w 0x101426e89e51142 0xcc46d38384a21f 0x369e29f866718e2 0x37b2888c06d0345) (w 0x26ac40551138482 0x68a88ac7e7221e 0x291c0369117922a 0x4454157c2bf055e))) (q (q (w 0x18a46d351158fce 0x369e2c88afd18c2 0x338a88ad115101d 0x442440b4ce38ba2) (w 0x446e2b9880ca233 0x15cc438511d9022 0x125427c511f90ea 0x18fc6a388d916fa)) (q (w 0x10f427e881716fb 0x26ae4d5887aa243 0x26ac822815116f9 0x446421e911d2242) (w 0x2df62e885629357 0x445440782af1355 0xabe8628b710fce 0x42424d5c0ab04ad)))))) (q (q (q (q (q (w 0x291c0ce504582ce 0xaac0b389d3122a 0x3843b142ab8a42 0x5a46c65115a006) (w 0x5fc4625119866e 0x8bc70d89e51142 0x2d5a0bfc4dd080a 0x15cc438817f21c6)) (q (w 0x3a70dc06d1022 0x202a871c311222a 0x19ca0bfc6cd02fe 0xc4400746738152) (w 0x446426e86731006 0x438c41943118286 0x1b3488c817f0622 0x1b2c70d852113a6))) (q (q (w 0x205a0bfc8010d9a 0x95a0bfc17f0d6a 0x445a188cb6d209e 0x264c188823d148e) (w 0x1f9c0bf82ab00da 0x1ad436590c5083e 0x203c1608b71055e 0xabe365881082ff)) (q (w 0x1fd2188c1ef0bb5 0x2032339c7f91b4e 0xabc4088b719b4e 0x431400385710ade) (w 0x164441a417f82fe 0x5fe160817e855f 0x159a70dc1ef15a1 0xd2c2b2468f8d1e)))) (q (q (q (w 0x2fec8018deca09f 0x338a871c23b0312 0x338e59982bf114a 0x3fc25fdcbfb2005) (w 0x8cc6794ff187f2 0x20e46d38834a22b 0x12747ff8696a243 0x109430b89e5064e)) (q (w 0x101447e90d519e6 0x15bc87a9120864f 0x1a2c4088007221e 0x1094450849b01aa) (w 0x34444054cf3880a 0x389c113880321ea 0x2282679ccf31022 0xb9c8864fffa186))) (q (q (w 0x448e09a80f6a21b 0x443e0038571221d 0x3ffc892cfd116d1 0xaac5ab510fa21e) (w 0x443c67942ab9136 0x20fc884883699e7 0x389c5cc8318a21f 0x369c4425127844e)) (q (w 0x33e47138838a253 0x3d421e91271122 0x245c17e88aaa24f 0x1a9c8778ef485fb) (w 0x18fc6a388d9120a 0x20fc44d8b570cca 0x22345c88c269deb 0x389c77a8cf916d2))))) (q (q (q (q (w 0x15c42f080f5087a 0x33ce6798007224e 0x449e48b852f11f9 0x4494401512b800e) (w 0x449667984dd1f9e 0x3f3c15581d31019 0x44b67e7817e8557 0x44be4488cf916ad)) (q (w 0x33e487a8d1116c5 0x44b48978227221e 0x10f4292856f0ae6 0x4494679800701ea) (w 0x70a5b1c17f218a 0x2d5444683190426 0x33ce47c8ef519f2 0x448467c91291121))) (q (q (w 0x22340e18884a21f 0x3bd46798cf905ce 0x44b488785e10ae2 0x1c07a843d16c6) (w 0x2d8e0bf90c5224a 0x2ed2679c49b0849 0xb045b14bb58302 0x1c2b9881096c7)) (q (w 0x3c12182729deb 0x191c0c482e706a6 0x443e88c81c31bfa 0x20ca890c5711046) (w 0x1a5c2a583271f2a 0x33c19f90d50c2e 0x1014450844701a6 0x309c4394327800e)))) (q (q (q (w 0x21d47ec85710196 0xc9c26e84e11066 0x101447e8425071e 0x44844124327800e) (w 0x1c1938b531032 0x43140bf8ef51f9e 0x2d8c35a86cd0d96 0x13747138bfe864f)) (q (w 0x15cc5ad887521c6 0x4314003817f0ce2 0xc9c5b186cd0d96 0x21fc2b8887c9f2b) (w 0xc9c7ca82aa9fb3 0x1b2c862800702fe 0x32c7ee42ab96c6 0x22347e7883f184e))) (q (q (w 0x19c460585710ae6 0x1b2c862800702fe 0xaaa0bfcb630d6a 0x5fe0bf83270576) (w 0xaae30485c71665 0x245a193cc6118e1 0x20125b1c8fd1fb6 0xd2c881417f82fe)) (q (w 0x31862cc90349817 0x18fc0d98a4716f9 0x279e19889e696fb 0x108a7cac3e72195) (w 0x406c0074fdb8936 0x40d62cc81b2a037 0x18a43348c3b0d16 0x47424c50c58d0e))))))) (q (q (q (q (q (q (w 0x34ae2e28d2aa197 0x335a881c1eb0c11 0x44864f882c90b96 0x426a881c1f52205) (w 0x30ec0d9512582e6 0x27c2894c6290cd2 0x416a896ccd70ba2 0x340c7be512f8dde)) (q (w 0x418409d80f71dd6 0x19a47244f7d880a 0x109486b84269c93 0x134c3415061a1b2) (w 0xb5486f50d78b3a 0x43660bf829709ba 0x33dc53a829d0499 0x33dc86c8c0899ef))) (q (q (w 0x3dc25180d3019e 0x101409d8a111dd6 0x2d3267bc4dd02fe 0x8c43864eeb95c6) (w 0x437e1cd87c8a1b3 0x27c43438e490d15 0x437e86f86829c93 0x27c40d985a10d15)) (q (w 0x44c634a85f08b43 0x3922899c20320b5 0x16b47aa4e498996 0xfcc03b83a49eab) (w 0x1de2ce833109a6 0x2aca1d2ceab0a25 0x13d474d4ab388ca 0x2d3e11d8b4e9d37)))) (q (q (q (w 0x3032667c63b199d 0x1acc6164c0d8c8a 0x39963648e64985b 0x2472027c46d009d) (w 0x1ac837491d8d92 0x3fc63648ff0a0df 0x2c9261dc6471875 0x190c78a4b258ae2)) (q (w 0x31d63228c749e2b 0x18322c4c14b0b11 0x267c569460d8d62 0xae033802a95a7) (w 0x44224c6c47f1319 0x1ac489051098d7e 0x2d1e11d8b46a243 0x351287ac6cb21e9))) (q (q (w 0x5dc4f64d459fe2 0x44d616b8c2a93db 0x33e2817c06b205d 0x11fc7404cf98d6a) (w 0x44de16389309d03 0xe7c1b38e2b0b45 0x73c11e81b3086a 0x18cc21c853d1a42)) (q (w 0x134412b862d0d12 0x348616380c504ba 0x3f5a715c6c51c75 0x15cc5634fd78066) (w 0x44e631c8a6c958f 0x44ee16380b71685 0x3b8a770cee102b5 0x29a43ff4ee38d86))))) (q (q (q (q (w 0x205a89ec63912d6 0x3df467b513f92d6 0x40d267bc4dd02fe 0x3df6343868b0cd2) (w 0x1734307503593e2 0x2564815514187ce 0x1b0c15a502b8d0e 0x284424d8cf71072)) (q (w 0xad60bf84dd0276 0xad476b8cf71021 0x1b1485842b59016 0xad44004a1189fa) (w 0x44fc40190ad1422 0x5fc6cd8800856b 0x1a4c893871099ef 0x1a4e0bf8d4b01b2))) (q (q (w 0x1a4c46b90f90ca9 0x1a4e89f82b519ee 0x3ff426e8b490d39 0x1fa446a88271bde) (w 0xad41698cf70d26 0xad60bf8671227e 0x280c89b901101e1 0x15b44468693984e)) (q (w 0x94c44889450a4a 0x107c3388ee3107e 0x3d44b58247087a 0xb1c0e98692904f) (w 0x10f420f91391072 0x323c28448d592d6 0x13743618a6d0c42 0x168c1c0841c928b)))) (q (q (q (w 0x126c3348c4b0c6a 0x9dc284895503da 0x17c0c386ab0346 0x74c007815f0a46) (w 0x280c16391371482 0x8ec31e843d083e 0x137446a8839083b 0x29c480846ab928a)) (q (w 0x44dc44e800f00be 0x25144b5841f058e 0x4ec26e841c91ab 0xd9c2a3441d82fe) (w 0x74c53881670d02 0x15b467888348d03 0x235420e883704a6 0x251407a82470d56))) (q (q (w 0x209c405817f0276 0x1a4c3fb441d9422 0x94c34087f50ada 0x3b644f989270ff2) (w 0x10f420f86710fd6 0x94a340c96b048e 0x20d441c86938ada 0x120c6f4863d1d8e)) (q (w 0x91c34090c714d2 0x417c20ec2b5083a 0x5fc4b5899f10f6 0x22442b68a648907) (w 0x22348638a951bd2 0x94c241913d0ffe 0xad44b582470ce2 0x1a061a6836e8907)))))) (q (q (q (q (q (w 0xcf40078bb10709 0xb1c89b889d1cfe 0x29b43108fb9083e 0x59c6b146ab8d86) (w 0x209e53686230d56 0x21c42b6905910e5 0x21d41238253083e 0x209c67880d51a96)) (q (w 0x29a2413c96b133e 0x1aac3fc88d5a276 0x41643fb46ab99e2 0x107c3fa82530ada) (w 0x25ac46a85e1048e 0x120c41386ab19e2 0x3f9215ac2b5083a 0x1a1220ec667096e))) (q (q (w 0xad4409448395ea 0x1884316827a856b 0xc8c81986888d57 0x7042f648278936) (w 0x251671485bc91ab 0x1702482cba91209 0x2c81c4a11946e 0x394c1d24a659d7a)) (q (w 0x3a342798cca874b 0x1acc87383a5874a 0x2c740487790ee 0x37a4532400ba072) (w 0x29a6028836e94cb 0x6040d14af581f6 0x254415989db2086 0x2ec64ed89129753)))) (q (q (q (w 0x1092005ca650015 0x209e20288fd104e 0x13744f2813b17b9 0x1a7417d8a5094cb) (w 0xec42858bdd8d2e 0x101426e89e50752 0x128c24e8f2099e3 0x10142248039118a)) (q (w 0x101426e89e519e2 0x3cfc892869c99ef 0xe126a5c4dd13ca 0x34ae31086671a56) (w 0x38a62c88fdb0d11 0x3ae434b861720c1 0x13744f28cf10a96 0x37ca678c007080a))) (q (q (w 0x352a609c4d51826 0x18c413a4ebd85a6 0x42143b14ec78c46 0x2b442b381f9067e) (w 0x1d8e2908647031a 0xbb2568c353001d 0x31863588e2f18c2 0x28568218a1516f9)) (q (w 0x1ac42e18c131a61 0x304e20288170cca 0x3194679ccf31c15 0x135476cc447067e) (w 0x205c3588e2f1a62 0x101460986230c52 0x3b8e19f8df09827 0x3ee6442856f1119))))) (q (q (q (q (w 0x2086410856f1045 0x3f6e003856f101d 0x304e15a8c13101a 0x3db2486c90d10e5) (w 0x3efc6f884471a06 0x1094191838f0652 0x192c202841f11fa 0x9ec165869c9edb)) (q (w 0x159c2b286310b52 0x2794224833f0196 0x202a7dfc4dd0c8e 0x304c400854919ee) (w 0x13545674fe582fe 0xcfc19184470846 0x1f9c23f90652072 0x13f420283f91eda))) (q (q (w 0xad46098671159f 0x20347f286c90a92 0x21f467888709edb 0x1c7b688211fb6) (w 0x33c615a817f1826 0x1c338856f159d 0x33c440686c9056a 0x268c4af4acf9826)) (q (w 0x7fc51186109827 0x54c8124a238612 0x109c14a832304a2 0x209e2c88405104e) (w 0x2b3a678c54b088d 0x3922413c801104e 0x1b247f88acf842e 0x97c71289a89c93)))) (q (q (q (w 0x26a407b87fe9353 0x21ec56c87e5027a 0xaf40c48c610196 0xf2c24b83849edb) (w 0x1ac4623860d19ae 0x148c7dc8e89187a 0x183611d8f6d092f 0x1b46f580b7202d)) (q (w 0x20fc7e787ff187b 0x38bc2028ed8988f 0x1ac469884d50c7e 0x209c3068c470cca) (w 0x183615a800702fe 0x311e0368deb1761 0x323e3588665191d 0x3a263fa856f0fed))) (q (q (w 0x18347dc8c8f0849 0x209c15a8007080a 0x6242028fbe8c1b 0x3b6609b80f6991f) (w 0x3b643f98e251345 0x18346478ad90fb6 0xaf4065818902fe 0x29943f54c8f904e)) (q (w 0x121447e8ebd0646 0x192c202841f087a 0x18141b74485987a 0x3c4c38353128e) (w 0x276c5d880bb0156 0x126c3f9806d1bd6 0x23f419184251f9e 0x209c20284851066)))))))) (q (q (q (q (q (q (q (w 0x323c15a817f0c1a 0x3f5c1d48fc8890b 0x128c07e89e50a16 0x23f407b8509019e) (w 0x181626e84050276 0x5fc3028ff31d11 0x209c15a8007121a 0x203a4a3c4850c1a)) (q (w 0xb4c79f89e50a9a 0x243426e89471d9e 0x1c202860d090a 0x38a2242c2b502fe) (w 0x40943148323058e 0x101424281671ac6 0x3b643f24485904e 0x6243ff80cb15b2))) (q (q (w 0x209c0bf8c61057a 0x125e11d84968c1b 0xad400388270c1a 0x125c63082bd1352) (w 0x125e41382b5000e 0xcfc6328b6b19e5 0x121436484051be2 0xb2c15e80cb0c8e)) (q (w 0x209c0c4823b1bda 0x2e840d9460d892e 0x3b744c4494793b6 0x68c02880f90196) (w 0x3a2c4a38181042e 0x3a24212849b0d92 0x121400384050c1a 0x3a02306c2b5104e)))) (q (q (q (w 0x125c346860d1c4a 0x1214413841f087a 0x18a44ac8d2a892f 0x1b244138fb1058e) (w 0x3f3c767460d890a 0x1c3068e89092e 0x11fc005460d856a 0x107c21e84970c1a)) (q (w 0x1b244948485104e 0x3f62005c827090a 0x3bd4406448596b6 0x1a1a24bc2b50016) (w 0x3114388460d8c52 0x250a388c4052256 0x70a413c18905da 0x2c408492983f2))) (q (q (w 0x26262b8880e9287 0x15c441149439286 0x209c0e149a9904a 0x2c29089d30ec6) (w 0xad40038943092e 0x21cc2b888748ec7 0xe1420d800e9287 0x18fc6968b070c6a)) (q (w 0x8b467b883f0cca 0x15240bf8917049e 0x16746c6816902a6 0x148447e83230a7e) (w 0x202c3b18801092e 0x226c38889428837 0x1c3b1841b1352 0x106e00582b502fe))))) (q (q (q (q (w 0x29d401c8d2f1f15 0xdec27088a1088e 0xa74485883f1f5a 0x54c128824f052a) (w 0x20e424d838f1b1a 0x23f45b184250646 0x13f400584050ce2 0x125c3b185490836)) (q (w 0x40da20dc80102fe 0xe3c5c6832d0ed6 0x109486a801d053a 0x311447e89171156) (w 0x3662388c405045e 0x15c440849438196 0x26a4388889a94cb 0x149400580070836))) (q (q (w 0xad40bf8763092e 0x106e7c0907e82ff 0x1fe2388c49702fe 0x37a43fc4ad980da) (w 0x5fc24b800b1f9e 0x3f3c6f487f6960f 0x1d8c44d8b070ae2 0x1c388849702fe)) (q (w 0x1932005c2b50016 0x305c4e4417f88ee 0x93a15ac8a70d2e 0x33c07b44978466) (w 0x9440ac87ac8e23 0x122c22347639fda 0x27263b987771c3a 0x272424580d30891)))) (q (q (q (w 0x3e2c18149c98eee 0x2d6e3628aa6960f 0x2d8e05884151295 0x34ea5c6c2e921dd) (w 0x338c46c4ba189a2 0x323e2e3860e987b 0x1f1e33287c71185 0x9ea679ce5b0a15)) (q (w 0x400c0c68cf7845a 0xa5415f8b33049a 0x13341c24d2b8c8e 0x1b24358887a899b) (w 0xc0c89983069a5f 0x4ca6c6cf8b1a77 0x17ca099c0730186 0x204a6f4c1bf036e))) (q (q (w 0x42a41304e1d93e6 0x73c0b842618312 0x2012712c19d1e02 0x98406580f71c06) (w 0x30fe0d58c3e9c53 0x387670e8e291025 0x6ca714cde7033d 0x38744054e5b83da)) (q (w 0x3a0610187629c3b 0x27ca70ece1d1005 0x158a75ec8130d8a 0x18e45ad4ed9993a) (w 0x387475e883b105e 0x1b1c4f94b5b8016 0x1a140e7819c9c3b 0x9c4316830f2006)))))) (q (q (q (q (q (w 0xc3e5b481891b9a 0x373611390f50c21 0x283270ece1d1025 0x387441d8ebd8d8e) (w 0xb5483c4b5b96b6 0x102c453824d182e 0x301c761861d0c2a 0x201a70ec4dd1f7e)) (q (w 0x13448624edd8016 0x32aa77acedd0c8e 0x32ae18480fd03fe 0x54c655813b1015) (w 0x3eb60c48f6d84a2 0x211442889c51f7d 0x3eb44004fb19036 0x318477a82951f62))) (q (q (w 0x1a6443d4ef58312 0x32c07b813b05f6 0x16a456481f90d56 0x183432b85630f6a) (w 0x62432384d10d0e 0x3eb43328e4c9f5b 0x3eb60c48f6d1dba 0x6247d682951ed9)) (q (w 0x3eb61048f8a9edb 0x201477a8f6d1001 0x4ec70e88169deb 0x3d7c6554e1d8312) (w 0x1ac470e880a9957 0x185420582b49c3b 0x4ec26e8ec31f7e 0x1ac470e881f1056)))) (q (q (q (w 0xad60c485490bc2 0x67c0e48a570d11 0x93c5be85cf02a6 0x8b431882411166) (w 0x350a52bc6650312 0x295c13d82ed1f7a 0x295e33281890c8e 0x201c52b82951955)) (q (w 0x3dc07e80cb00a2 0x2c40581890276 0x14840b48a8494af 0x1b7c52b880096fb) (w 0x2d6c77a864b056a 0x15944598a7a856b 0x229c34b82cb0b52 0x191c26e8fbf0c2a))) (q (q (w 0xad615a880494af 0x1aac2b181f905e9 0x191c343860d0cd2 0x38a2355c4cb0312) (w 0x93c3da8153078e 0x62411686311166 0x1794256839494f7 0x138400b80130bce)) (q (w 0x1e6437786991d7e 0x3634101861714ea 0x54c4088817049e 0xb2c18381ff033e) (w 0x1aac3648a7b04f6 0x32ac14a829d052e 0x32c06780d300a2 0x2c33880f701fa))))) (q (q (q (q (w 0x4e323818909fa 0x135428983610a29 0x32c3da833f089a 0x1aae26586ab0c1a) (w 0x14542b285fd1d0d 0x14426a833f033e 0x187407c88bd0896 0x17f678e880c8a2b)) (q (w 0xc045e881f90ec6 0xb2c145881705ea 0x145406580d304f6 0x944116861702a6) (w 0x132c3558295049a 0x3afa28ac6470312 0xa1c29b85350722 0x185c30d824914ea))) (q (q (w 0x3b9c75c8b828d57 0x1ba439c85b3212e 0xa5c3558e7b1a06 0x1aae06980cf1fda) (w 0x34c3558e810601 0x18a476c46ab8ae6 0x73c0e686890126 0x87c0c48647033e)) (q (w 0x29ec5808efe9707 0x29ee32386310486 0x4c2494c9291e39 0x312c14785a30746) (w 0x5c40cf81ed05ea 0x328a098c1af0266 0xa544f8825103da 0x1aac07c80510262)))) (q (q (q (w 0x201c1658929101a 0x204440b81890016 0x3c4021808a8263 0x168c05081230736) (w 0x312c33482931cf2 0x62413d8b830366 0x8547d1408b8c8e 0x2ab404581ad0247)) (q (w 0x22e323818904f6 0x386c1fd81250f55 0x3c740e1804b03f6 0x48c4f841259bfa) (w 0x144092808b0592 0x9ec0658aad01f2 0x29ec40387d30262 0x4d409b85150d92))) (q (q (w 0x624265843d0026 0x44b2009c00b0c8e 0x1994359868303a2 0x4e26580131216) (w 0x2002045c1cb0365 0xad45ad88050026 0x48e82d87628027 0xb54092c2fb0ec5)) (q (w 0x3dc0678c228263 0x4ce1268e7b05f6 0x70e1818fad0611 0x1384205865f0925) (w 0x32c695830e8527 0xad65b4813501ee 0x3e2164c6cd1002 0x68c0288a7b15da))))))) (q (q (q (q (q (q (w 0xad436586b52176 0x33e215ac1890c8e 0x295c415430f99c6 0xb240c482b5103e) (w 0x4e21e8013061e 0x416a15ac0170a6d 0x69e6c681c3034e 0x45a009c0131005)) (q (w 0x4c3f341178e26 0x15ac3188dec8027 0x229c19f85a90596 0x191c224844d11ee) (w 0x16a457384468387 0x2e7a164c69d114e 0x35475d85a91e62 0x3e12187c0d51f26))) (q (q (w 0x77c79a81bd04fe 0x3c6c1358e851156 0xe8e06a822f122e 0x28746f2912511ed) (w 0x4c1d188008a2b 0x6dc18440138a92 0x1452355c29d04a2 0x1f9a28ac4dd01aa)) (q (w 0x2b7c1c240138026 0x13744538d4a903f 0x9ac01d844c94f7 0x134462b4ae781b2) (w 0x2d6e09a830295db 0x159c2b183c70709 0x199c21c8a470672 0x1484310862b0cd2)))) (q (q (q (w 0x2da60a48d288cd3 0x295a5c1c3390709 0x4ec1814a578312 0x312e52b88029847) (w 0x29ea62bc2d3061d 0x9844f94ca385a6 0x30b42cb8eaa84c3 0x199431f8dcb1a62)) (q (w 0x32ae8908958985b 0x1384671c40b0891 0x34a62068f3a99f3 0x1a740b9909b13c9) (w 0xb4c26e89b5114e 0x352e05c80129a57 0x10d420a81451ddd 0x198a6c6c4c308ea))) (q (q (w 0x3634405466381c2 0x3a6a5cd4b0026 0x33aa6c6c0ad017a 0x336c08784151ba2) (w 0x4c23a80b91662 0x105421e80f29ba3 0x4c23a80b91662 0xe5e1cb90e481e7)) (q (w 0x135470dc9730a21 0x1242b583970892 0x18bc20980f30096 0x2cc466d86250806) (w 0x11d42618d4b0172 0x202c6e880cb0026 0x352e364898c81e7 0x2cca2a2c5790a89))))) (q (q (q (q (w 0x374618f832103e2 0x2e3270ec0ad0869 0x104c2194b8d8c86 0x572740c4bb1c53) (w 0x12ec46c4e858032 0x2f5488283189d0f 0x3b9e14a88aa9db3 0x3bbe40282271db2)) (q (w 0x3a1a76cc2271db1 0x200c32184f91c9e 0x1a3427e843d1732 0x269a27cc8051dde) (w 0x18cc1394e8780da 0x36941c24eef8c4a 0x3bfe15d88009deb 0x57c12a4ed99db2))) (q (q (w 0xafc4528e4e9e63 0x23742e58aec9c9f 0x6b453348dd8cca 0x299e30e89e4835b) (w 0x2e0a576c62915f9 0x240666e89010cce 0x230c3e4839f0875 0x5446a548c38cca)) (q (w 0x3cee31584329e6b 0x396626191231cb1 0x2cca7afcb331ef9 0x33626d7c2271b5e) (w 0x336626186671c4a 0x3aaa7b6d0212055 0x44844014c95992a 0x3df640b84c31216)))) (q (q (q (w 0x22a23dfc72d0f7d 0x35ea454c47502a2 0x167426184751d56 0x36541c2459d9b96) (w 0x11d40a88519083a 0x544729441d8986 0xd5c2b54d7b88ea 0x437a0c7c5d3031e)) (q (w 0x199426188a90b3a 0x11c41f2850e86af 0x130c6bd841c8ad7 0x3cc42d18d0e883b) (w 0x130c3e4862d0576 0x11c41f7850e8b3b 0x22a60c08b328ba7 0x932687c47b0ca9))) (q (q (w 0x37226cac687052a 0x130c5c190671b26 0x364e86b83849707 0x372626181271215) (w 0x26324a3ce8b128d 0xb5c39e498d82a2 0x199414a8e4c9d17 0x2bce57988009c9b)) (q (w 0x1874798cf0d1dc9 0x42c20a8cea9f27 0x3b644024ceb886a 0x3c646754ed9848e) (w 0x25141a34ceb88f2 0x27942aa81e30762 0x229c34e8a7504ce 0x137470f82d301b2)))))) (q (q (q (q (q (w 0x1e5e163879681b3 0x252454c828905b5 0x251632b8c148513 0x2c8e54c86151645) (w 0x1a1a60ac4031d95 0x63c1c24e1f9e76 0x3b2e23c8d40831f 0x251654c89451649)) (q (w 0x350c31584791add 0x134405c81431cf2 0x1cbc3ae4f3b8582 0x77c06a828902f6) (w 0x39b44a488f70686 0x40da7d1c5ab175a 0x3eb618483030412 0x8b611680cb127d))) (q (q (w 0x1e2437790ed17f9 0x25dc16a813b20b6 0x24fe2058449019e 0x33aa258ced10961) (w 0x305623c8435182a 0x33ae2688e791a85 0x350e2d68341119d 0x33ca4e4c9c918a1)) (q (w 0x5046754c5189ba 0x77c1444e798172 0x16f2144cf991292 0x229c2dec69703ce) (w 0xe47904ed18c2a 0x10ea7d8c4470892 0x2e460a4fbd8172 0x11e42688fbc982b)))) (q (q (q (w 0x111457a4fbd8666 0xccc78b4af5867e 0x183c2e38f5e9e2f 0x142c28483d10936) (w 0x30bc40b4fbf8d96 0x236677388d89f93 0x3ae269ecd3d1e75 0x13e44284ee78b56)) (q (w 0x3f6635888169e77 0x1a1c0eb82950ec5 0x201440684d1206a 0x8bc5738d3d0cca) (w 0x3f6457988170d62 0x197c48388049fb7 0x3f9600586710962 0x34f47ed80d91009))) (q (q (w 0x190c46e4fdb8bc2 0x40d27f8c8171006 0x200c7f882ef09a2 0x3f6c40b8ff18d62) (w 0x416c65b8bfca023 0x1c2c37887350f0e 0x153c4fd470b8e0e 0x36c04b86ab0c3e)) (q (w 0x111c16a80390e16 0x197c4bb8eb90892 0x201460384b10816 0x142c67985e101ea) (w 0x2ea204bcec30a12 0x348440040db817e 0x2c33880970a9f 0x25e8088fdb1a7a))))) (q (q (q (q (w 0x1c2e09a84d11829 0x41d460a4097812e 0x126c28580971022 0x268c08740978a12) (w 0x27ee86c824c8f0f 0x25a5fec0bf1001 0x1b2c6c140978e16 0x32de7518800982b)) (q (w 0x371a69ec1ff0611 0x164460a88ed0666 0xccc23c83749d47 0x371a56cc0f515b2) (w 0xf446e3c33308f2 0x25e04b870b0a16 0xf441e08f3d1201 0x1b2c1138c150c12))) (q (q (w 0x174401470b8b22 0x1b47068f23017a 0x3a9205ec13508f2 0x201246cc43d11b2) (w 0xa545114901996e 0x37043588afd0936 0x200a511c5910cca 0x126c46c471d8e3a)) (q (w 0x1f4c40883dd0a1a 0x4d40a686b509f2 0x53604b8aa9100a 0x13e63588fc91e75) (w 0x36520a6c14d1201 0xc0a46cc6650d62 0xa5431285a914a6 0x2e46758d6f0bd6)))) (q (q (q (w 0x38c425890730afa 0x143424d88d91022 0x136c26a800b0ce2 0x8bc0a6866509ae) (w 0x240604b880d08f2 0x39e246cc4d111b1 0x1f4c3bb8fad052a 0x23644088e3107b2)) (q (w 0x199426b84db1202 0x236604b822f029a 0x143424d80b91e2d 0x236646c8dc707a2) (w 0x24063bb905b1f59 0x2d8c81a807b001d 0xff4030809109a2 0x380423c806d0452))) (q (q (w 0x23643588061826a 0x41c41c2407b829a 0x3c20982150086 0x42c6b78f1913e2) (w 0x2e45b1902f1cf2 0x380423c806d09a2 0x1ec7de8665026a 0x3a942a7814d11b2)) (q (w 0x3fc2021c097087a 0x1ee04b804309ba 0x204471890731f35 0x10c38e866500f6) (w 0x25c752809709aa 0x30bc4024043887a 0x17ac1c984b080f7 0x25e02187e68123))))))))) (q (q (q (q (q (q (q (q (w 0x14320a6c07b20be 0x15541d140918122 0x236447b881691b3 0x5f246cc0d5089a) (w 0xec42aa8ed10f7e 0xec224881711ee 0x1cc23dfc0d5089a 0x2a646df4a538ee6)) (q (w 0x18543df88171a02 0x113422481df0076 0x3540a68e091bca 0x53421e8ea5012e) (w 0x3d7c4cc8bb4829b 0x1c2e38586cb044e 0x5cc2a98cb5203d 0x2666199836e8f7f))) (q (q (w 0x178c18482491a25 0x421c4ed4aa98bce 0xb16321823b058a 0x3d7c11391411ed9) (w 0x19c4416883917fe 0x20125dac5090936 0x142424d83d10e16 0x20440a68bb50a16)) (q (w 0x1d6c75c874e8e17 0xf4c40b82890b56 0x5342858ec30e16 0x10c009880f00f6) (w 0x2ed60a688028e17 0x308c46ec2cb11b9 0x25c35888e3052a 0x2fcc72a4cb58c86)))) (q (q (q (w 0x204265bc6190816 0x142424d8bb5196a 0x102c72a4cb58e16 0x430c04b4ceb888e) (w 0x6d41018ee49b2b 0x1efc16582ed1e96 0x187c1188aa90ab2 0x203428e8e55091a)) (q (w 0xf443e9806b1332 0x19c4221833f07a6 0x1994718814d0016 0x33ac04b80d30196) (w 0x3dc6ca83d31d86 0x2c04b850b0a12 0x20043858cb50ce2 0x1d8c157860a8887))) (q (q (w 0xb542d4830903fe 0x39544bb8eb9127e 0x3b0c41f883918a2 0x142407b80d307a2) (w 0xabe338800b0a16 0x25dc49f82d50ec5 0xad23b1c817101a 0x142a15ac0fd02b2)) (q (w 0x188c6ea47638ec6 0x26642a3853f032e 0xf443b185910666 0xcfc06982af0196) (w 0x3b0c0a680f71caa 0xd0404b85090a16 0x65e40886710016 0x39542468a99102d))))) (q (q (q (q (w 0x32dc44c8447032e 0x142c761800b0ce2 0x1c2c22188010a12 0x65e0218013101e) (w 0x340c00a83152099 0xabe07b80fd088a 0xc5626b84db0961 0x24626b84db0121)) (q (w 0x242157c733055d 0x24615784d71702 0x3a9426a814d0e39 0x2042157c197087a) (w 0x65c26e814d1fe2 0x110e0cb843d1d4a 0xccc0b1859f0a8d 0x1994401880d1e2a))) (q (q (w 0xc541c7839317f2 0x2442d484d50a1a 0x53404b81970886 0xc2218ac6710016) (w 0xf642f3877720b6 0x19c404885af062a 0x135c26d814d0016 0x110c04b82af032e)) (q (w 0x203c4008197139a 0x23e2048c0430026 0xaec5fd81978d96 0x54c1918966855f) (w 0x1a242bc8bef0a66 0x348404843158a3a 0x24409d807a8123 0x25d44084443812e)))) (q (q (q (w 0x4ec40281350582 0x293a246c0970122 0x2c8c2f3c7e51732 0xdc6ee470b8582) (w 0x3e6447b8bd30eba 0x13442d589450512 0x178438588510dbe 0x13f43258443091a)) (q (w 0x4e409d8135029a 0xa265da80970122 0x1ec42882c10bcd 0x203a221c13509ba) (w 0x10c00984430512 0x24409c813b029a 0x269a021cd21012e 0x2ccc0368091a206))) (q (q (w 0x15bc4068b710b22 0x28f204bc6cb0086 0x30546d788af07e2 0x3a2433985910666) (w 0x152433886cb012e 0x25e021856f0ae2 0x1fe42428e5d15b1 0xe120a6c5710a92)) (q (w 0xccc1f383f11d02 0x1fb447688471d46 0x15bc005814d012e 0x13e442840978086) (w 0x13747e4881b1096 0x25e0218571012e 0x203a0a6c0130fed 0x10f41138ea51f7e)))))) (q (q (q (q (q (w 0xa2604b8c2f1022 0x36f41998ad106e1 0x110e5be847900da 0x12360218573101a) (w 0x203a27cc44316ad 0x25c0a68289091a 0x1a343588f3a8513 0x15cc2218846891b)) (q (w 0x14246798fe48bcf 0x123442884dd1d86 0x212441685e71096 0x25c0a682891036) (w 0x23646f240978086 0x16a475c428981aa 0x3b0c1e884b10c1e 0x1374679850b0a12))) (q (q (w 0x89c3658817091b 0xa22339c00b0ce2 0x26a444d828989ba 0x10c2b886731122) (w 0x30bc04b80f50026 0x20dc1d188228ce7 0x3d400986730e17 0x203204bc805012e)) (q (w 0x10c51186738ade 0x15c4408871d812e 0x3974307475d8086 0xb2c26a830703fe) (w 0x203c2e18e2f1a62 0x1d8e33280970d62 0x136c26b83871201 0x3a041de850b070a)))) (q (q (q (w 0xccc3e183d106e2 0x221c23c806d1b8e 0x10c41b8823090a 0x105470e47bf812e) (w 0x3c641b98353001e 0x110c88e80429037 0x23662218b52915f 0x5343b188af0f7d)) (q (w 0x364767475d8eba 0x3ef42b885491f72 0x1ffa3b1c043012e 0x1d8c457c7eb01b2) (w 0x1d7404b80430ae2 0x20dc06c888c8ec7 0x8bc69588169203 0xf4424d881a927f))) (q (q (w 0x11e4036850b0a12 0x240449f883f09ba 0x25c3b1814d0eba 0x328c411481b8bc2) (w 0x25c40d88191056 0x13e240dc7630eba 0x1d7404b8043127e 0x1d8c0a6881b0f7e)) (q (w 0x53440d87bf11b2 0x27920a6c0430ec6 0x12c42058eb90a96 0x13746288e571d86) (w 0x2c338905f107e 0x1c74021814d012e 0x13e482f883889f3 0x3d4009870b0ae2))))) (q (q (q (q (w 0x25e0218097029a 0x40920a6c6b11db1 0x2dc227cc1670666 0x13e442382bb0d96) (w 0x311a27cc0430ade 0x1c2e3f380bf817e 0x59c15d8b051381 0x15c4242884b0e3b)) (q (w 0x179c425475d8a92 0x212438e84848bcf 0x59c6a6471d8eba 0x1fe23b1c71d0ebb) (w 0x11323dfc7f70ae2 0x10a40dcde50a9a 0x25a411c80f14ca 0x374474340979a42))) (q (q (w 0x211a46cc2270d96 0x3a22480c8490ade 0x30bc46c8fb90512 0xa2602188211202) (w 0x164440286cb1741 0x203a144c1350512 0xa2604b828909f2 0x2ffc76785911741)) (q (w 0x10c3388289105a 0x236440242898bc2 0xa2404b81350026 0x200a27cc2890e16) (w 0x4c0a688170a2a 0x53614484f901ea 0x29e41b980470791 0x33ec23c806d07fa)))) (q (q (q (w 0x13446e042899d12 0xa242f08fbd115e 0x25c09a813b027a 0xa260a6843d0086) (w 0x178406c8fd900c1 0x25c0a688030026 0x27f2030cd210512 0x10c2b8881b00f6)) (q (w 0x3ef43df80d50746 0x121444d871d1352 0x447203dc0610086 0x4a06cc04300c2) (w 0x1ec06c87630886 0x1efa03dc0610086 0x447206cc4851f7a 0x1ec09d80d90886))) (q (q (w 0x5360218061012e 0x534009875d12b9 0x18403d813b01b2 0x1232030c043012e) (w 0x30bc57b8fb9026a 0x19c448082270d96 0x1ee03080430016 0x400c13988a91b4d)) (q (w 0x33c475c40978d96 0x3b0c25840d98816 0x53626e8cf30a12 0x188c31880971009) (w 0x164419990410a7e 0x133203dc06100f6 0x3c0148f191d02 0x2fc6058dbb0f9a))))))) (q (q (q (q (q (q (w 0x624331847900da 0x251c10b8c8e812f 0xabc52b8850817f 0x1ec63080970026) (w 0x304c009409780c2 0x25c144cb7d208a 0xc0a03dc06100f6 0x3934358864311ba)) (q (w 0x8840b840978d62 0x2b40078ec51d26 0x142424d8f190f0e 0x1ec04b8fb909ba) (w 0x10c05e806d08f2 0x1b406d806104be 0x97c7f8409780c2 0x272205ec68d00c2))) (q (q (w 0x25dc75c80d905aa 0x395c2858ec3029a 0x2f47dc84dd18a2 0x4ec2f0800b0ce2) (w 0x1ec02180971d12 0x18a487f8688812f 0x54c40084d1017b 0x164419990250a7e)) (q (w 0x6040ce40d9812e 0x74c15989db2086 0x18404b80d902ce 0x3c2688f18812f) (w 0x25c00986630f9a 0x17ec62c40d980c2 0x68c5d48cdf2252 0x12c01e81af0aca)))) (q (q (q (w 0xaf46308647001e 0x36e0c4823b1bda 0x4054632835f086d 0x10540598ba91762) (w 0x3645a7864701b6 0x18404b807b05ee 0x1ee03080970512 0x25e42585711091)) (q (w 0x444a06cc07b1045 0x1b406dd11705c6 0x5360c4895d0bce 0xa264258573108d) (w 0x53407a801321c6 0x1ec02180d900c2 0x209c52b8b54829b 0x1f346dd800f02c2))) (q (q (w 0x1843318d2100da 0xd7e03d804301b2 0x29040ce81ed13b5 0xc1c2f488108793) (w 0x57c4138b55134a 0x4ec6f682cb0792 0xd7c009895d0476 0x62403d8043029a)) (q (w 0x4a021c06101b2 0x10c6a6844302ce 0x450427d404381b2 0x24ec47282190cce) (w 0x1b2406a8e5880c3 0x437c6e4851880f7 0x130c33286b31186 0x1e147d383de81b3))))) (q (q (q (q (w 0x15f43bb874f1f16 0x5362f685f10afe 0x202a1afc61b1f39 0x3cd440243c98086) (w 0x107221bc3c90fce 0x130c3668d7b06ae 0x10dc1e4843d100a 0xaec1978e1e86af)) (q (w 0xd5c3f3441d8b3a 0x7d466c84fa86af 0x130c21e8f5f192a 0x251a21bc3cb044e) (w 0x3a3c585843700c2 0x10c816843d044e 0x18640283c90986 0x10de56f8e532201))) (q (q (w 0x3dc7d184451759 0x130c20e44439022 0x3f2220ec4710d9a 0x130c21b81350886) (w 0xf2440686cd08e2 0x186402806106ae 0x415a1abc4451d75 0x205c6cc80cb0172)) (q (w 0x252221bc04312e6 0x205a1abcbad06ae 0x2d2c3f2444385a6 0x20ac7968135029e) (w 0x2d241ab414f9122 0x3e1c7964357904a 0x10dc221814f06ae 0x11d4030891d01b2)))) (q (q (q (w 0x3b8206cc80d0792 0x2fe418081b7003a 0x242c2bc82951a26 0x1f9a0a7c4c31b96) (w 0x25cc29340d981b2 0x3c643c380ad001e 0x10c23a880300da 0x82459243578986)) (q (w 0x3ae41a18ee51eca 0x16ac5d68d43157e 0x1f9a21bc2d5059e 0x3661e480d906ae) (w 0x3541698fdf173d 0xd0c30b8f3086af 0xb3c55f88cf0d2e 0x39bc7c9444385aa))) (q (q (w 0x12362aa844d088e 0x233c1a18fed1dc9 0xb541678695157e 0x39bc0678a2c899b) (w 0x29d44cd85b71e1a 0x29d473d869d180e 0x36403d83c889f3 0x438203dc3c91efa)) (q (w 0x112445e840d1e1a 0x33c37781228a4f 0x12342ad83430a4e 0xb3c28e83570886) (w 0x4c415a412385aa 0xd5c26681230002 0x2da43e941238a3a 0x187c22080f68263)))))) (q (q (q (q (q (w 0x1a1c57086570492 0xc0c5f68295052e 0x4c2220c51d060e 0x138c2708441026e) (w 0x1b2426184f909aa 0x1b2457941238246 0x1841e4807b0246 0x1ee339880d01b2)) (q (w 0x22d411782fb0499 0x233c1a18ed48247 0xd0c2264131957e 0x1034748444181a6) (w 0x49609282b48887 0x4c2099c2330265 0x5ec3988133024a 0x3e7455f88cf0686))) (q (q (w 0x31418a41258a3a 0x362098c4d1058e 0x2092091c0610246 0x124430f41338262) (w 0x1034694823709ce 0x7419587650dc6 0x1f246898bf9070e 0x2c6e586b30af2)) (q (w 0x2b34261851d0086 0x4c4415417b9a86 0x2e9a098c13302f6 0x18ac332882b08e2) (w 0x12141e481230262 0x335c401412380f6 0x1acc3e381250b52 0x121403080d90986)))) (q (q (q (w 0xf24091881700f6 0x20041628802824b 0x49440b84c31216 0x23a091c3c90246) (w 0x200c3e98cd71c32 0xc0c0ff8135026e 0x437c14a8e770602 0x372c359890b0f8e)) (q (w 0x23e40b84c30cca 0x36403d83c91e36 0x4ca092c12300c2 0x2e3c5668665029e) (w 0x4ce0a48f728263 0x22447d384710fca 0x130c70484d50262 0xf240918125011e))) (q (q (w 0x1ec242806101b2 0x10dc408408f901a 0x2fb4560412386ae 0x2afc6158343029a) (w 0x16ac6a18bad1d72 0xd5c02181231022 0x1ec242808f101a 0x2002030c06101b2)) (q (w 0x381c1ba407b82ce 0x3a0420a9083011f 0x130c23883331a16 0x18640780610792) (w 0x3ca06cc1ff1b1d 0x38f2021c0610086 0x96a079c62f0c4a 0x276a091c68916ea))))) (q (q (q (q (w 0x1a22092c7ab031e 0x4940914131873e 0x18cc3178413065e 0x2cc466d86250c56) (w 0x2fa091c4710986 0x261a05fc6c907f2 0xdcc5b083e51bce 0x62c02f80f30aca)) (q (w 0x2cc063800f06a6 0x2d6a05fc0bf0246 0x191c7a040f3852a 0x130c05f41238312) (w 0xf24030804308e2 0x1a2429e825a817f 0x22cc0f7819e824b 0x3c52381b31602))) (q (q (w 0x536313823f047a 0x130c33482c70249 0x59c83f814d0792 0x14845be89d30086) (w 0x10c0628061017e 0x84437687408087 0x2fe1658dec80c3 0x49633082d70d35)) (q (w 0x3ea410a8a9f0335 0x1a40a0807302ca 0x5360748e6680d3 0x53e278846508a1) (w 0x5ee3248abb0c56 0x63e63a86a10ac9 0x19f20f7c0c71631 0x171459c4215894a)))) (q (q (q (w 0xd5e36a8d5a862b 0x10921e4cc85001d 0x15e46604437938a 0x32cc1d588ea891b) (w 0x13360bb8abe8923 0x1a1a27cc6b3172d 0xe043e441218242 0x4844bd45278cce)) (q (w 0x14f600588088243 0x12dc28986670242 0x2cc408f84988243 0x201c25b86670826) (w 0x47e09084b70a26 0x3022090c043100d 0x1f4a2cec61d0466 0x17a640285e7826e))) (q (q (w 0x1a2a334c04d04f5 0x201a34ac599057e 0x1a8600588131c56 0x1142090c00b0241) (w 0xe6c1c2470b8692 0x3c04007471d877a 0x13bc232870a8ebb 0x324477d83c88e17)) (q (w 0x13bc23283e50692 0x11942778cca87cb 0x1d963208e7c8ec7 0x47a3c3cb0d0709) (w 0x11a440f87ab89d6 0x1f1e36681510ec6 0x11620a7c641029d 0x1a723e4c7631722)))))))) (q (q (q (q (q (q (q (w 0x151a40dc4df0b62 0xd546f948218666 0x426c22348238b9e 0xa6475f482591ea) (w 0x2f9c39c48a98542 0x13c47d548af97c6 0xbc5f848b38c82 0x22d665f80f701fa)) (q (w 0x1a2c34486650dbd 0x236649a84349187 0x2dca46ec49f06f9 0x10ac212802f002e) (w 0x156a475c0f701fa 0x39bc07d80310066 0x25160628d0c927f 0x20ba4a3cbe1060d))) (q (q (w 0x210a4b3c8310016 0x1eec2c74975800e 0xf645c2497b8e7e 0x26960b0819a9337) (w 0x3c24e2cf550bd5 0x12342a340f1813a 0x94412681530c2e 0x3a4c550448d853e)) (q (w 0x272633181890342 0x2736005804310a9 0x244a125c29f0495 0x29ac40049fd94ba) (w 0x28b627b8b9c9447 0x36842368d650791 0x53a51ec34f0c8a 0xc02527c4f11172)))) (q (q (q (w 0x11a428b4a57853e 0x237e46f84e494f3 0x2bf23b2c4f10ec9 0x35fa54fc6650d62) (w 0x10242124aa98992 0x1d663ac82a69583 0x2a52566c4c115b9 0x13c453c4ad18da2)) (q (w 0x1d0c1064a798d82 0x30d41a24ad98e6a 0x1564652855695bb 0x2bce24f8c7e95c3) (w 0x2bde30b86750499 0x29160ac8a451cf5 0x10ea586c6d31675 0x13144a24b31898a))) (q (q (w 0x2ce601880f8928b 0x15e46c490e90cf5 0x2d2614a81d29677 0x159c2b081f50bb9) (w 0x2d2e3b88ae08ac3 0x11dc2194b4f8ef6 0x2cc623a8b3096ab 0x35725adc4ef1ab9)) (q (w 0x28546f94b6189d6 0x170c314866b0cda 0x47a336c6bd1a62 0x39044ea4a158d66) (w 0x18a41ce813096d3 0x25fe072897e8263 0x2dc628e8f9d193d 0x2c5b9c4a5112d))))) (q (q (q (q (w 0x2e165d886dc96eb 0xc525c8c4a70a19 0xf0c044431586aa 0x1b4432740938126) (w 0x2e5e2c9853e8787 0x2ac2572c61715c9 0xc22558c64506aa 0x3f525cec1c10376)) (q (w 0x2e860c491170482 0x2e9e04e80a10259 0x92a5d4c4151911 0x11c4288424b845e) (w 0x2ed65e482689763 0x22125e4c4eb1b6d 0xc8c128848d0a5e 0xa7c44a800711fa))) (q (q (w 0x2f86113819c97a7 0x10d25f6c34f1f6d 0x2e421a4bfb897a 0x2cc605c8b3097ff) (w 0x33925d8c4c51761 0x6dc1284c0788d6 0x8c5414c098372 0x2cc46778113086a)) (q (w 0x2fda011c145098a 0x30c42864a838d7a 0x166c85f4b31894a 0xefe1df84008b37) (w 0x188c70a833313a9 0x2d408544018c4a 0x1fe0fd807e8217 0x6ca0fdc5b12169)))) (q (q (q (w 0x197c54c49d583f2 0x1dbc3b8874f18d2 0x2edc5f98b4e9817 0x2d2e5a58738969f) (w 0xc1a609c37f0b45 0x275261ac69d0a02 0xa2c308860f03a2 0x2c940db8d1293ab)) (q (w 0x15b45fc457f8afe 0xc4418c4c478af6 0x2af418e43118d4a 0x50c5b390ce98a3) (w 0xb5c16c8bc096cf 0x31862d488f498b3 0xc9a632c3f119c1 0x29a193c2191666))) (q (q (w 0x191418a40a7848a 0x1fe1e6807e848b 0x22b218ac6bf1a61 0xb4c62c48b99172) (w 0xf041de88b898b3 0x11842088450877b 0x71441348b98c76 0x322628e8e7098ff)) (q (w 0x32ba45bc5ab116d 0x17d43434c9197d6 0x34d431585f58d12 0x1b2c193462b8c5e) (w 0x19046a390ee864f 0x3a64fc6b5192b 0x7d42b34ca5a232 0x1774322834f0a42)))))) (q (q (q (q (q (w 0x22ec7e945d78bae 0x32be01d8ee49177 0x2d3a27cc4f109f1 0x19045ed4b4f972a) (w 0x32d61fe8d6697b7 0x2f6e2e484f717b5 0xc222dec5bd0d35 0x376c47a4cb78276)) (q (w 0x227c4d9827f0cf2 0x39c7d04ccb8cb2 0x33663208c4c99af 0x331a66dc3591a71) (w 0x3ac13b4cdf8276 0x2662670c6490486 0x10e24ccc05f069a 0x10e619984150162))) (q (q (w 0x1152672cf431e99 0x30c45f44558c8a 0x357c5888d5099d7 0x14e60de85389623) (w 0xb6a679cf9d0d31 0x79c80c870d0542 0x1d7c32c869b11ea 0x2af418b4cfb8eee)) (q (w 0x322e3358c8a9a1b 0x1a9c70581f913a1 0x2c446354d218cca 0x118620884611a36) (w 0x1772495c92b1e29 0x2ae460f4b1183f2 0xea42484335866a 0xa2c0e38e5a8923)))) (q (q (q (w 0x3ba0cdc19b18d7 0x11445878d2b8832 0x245a69cc64109e2 0xcaa6a8c0fd002a) (w 0x18648264d5b802e 0x162a6aec44d088e 0x12b22c5c6ed0f66 0x4002256c4b306f2)) (q (w 0x2542259c64706a6 0x29458f4d5f8516 0x2c7a04fc09f1abe 0xa341488951013a) (w 0x1484323809f0c6a 0x744520409f8476 0x6340d9816d0a82 0x43ea052c09f0a42))) (q (q (w 0x63632380a50476 0x5b42a081d104b5 0xa3458d81b2851b 0x27c0528563031a) (w 0x27e11d85210c8e 0x148432381911409 0x442c04f800f0476 0x2a14007409f8a42)) (q (w 0x282a052c00f02de 0x394589418d882e 0x29ac46d8b168323 0x2c3f8428d8476) (w 0xbb472142918fde 0x2174005886a8c6b 0x1fdc0c4882490d7 0x101422388f50a96))))) (q (q (q (q (w 0x12244e3454b800e 0x1a640ee85e5076a 0x33041c983010d36 0x254614f89b30cb2) (w 0x25560d1824112a9 0x281619783f106e9 0x19fc0ed838d0e19 0x2f8c5f383090606)) (q (w 0x29ae13f8d9c9417 0x294e1a38a5320a9 0x9740b78a4304ad 0x2ca46e188ce82df) (w 0x9a482a826a9487 0x3c445d78a36950b 0xc040dd867a946f 0x79c47a43018542))) (q (q (w 0x1ad45c64b13913e 0x11be363846e962f 0x2852549c63b1525 0x91c1294a1589da) (w 0x174e26085d2963f 0x38524c6c6d51319 0x54453c4b8d88e2 0x2d8620b8b6094f3)) (q (w 0xef25f6c46517d9 0x134c2d043bd89ee 0x16863658da689a7 0x294a4eacc6b13a9) (w 0x235c43b4a538076 0x100623b840090ef 0x251a6afc6cb1b99 0x11b4086494785a2)))) (q (q (q (w 0x24fe2b7893e9acb 0x38ca339c673101d 0x48c1719003122a 0x3e041b841238312) (w 0x44c05a800f0096 0x11fc03681111e46 0x2fd447e4d6782a2 0x3c02f830b193a)) (q (w 0x62c4c385650426 0x17c32e848506a6 0xc5a5fac007001e 0x35413682cb0296) (w 0x61452e825d032a 0x12140918b5702e6 0x1f3c88e4c9d800e 0x1f3e5fa800d000e))) (q (q (w 0x1f3a6bfc5711115 0x32723e7cbf5015e 0x68432e895d13ee 0x1f3c004816500ce) (w 0x1d7232ecd67000e 0x309c846809d2176 0xe8c5ab81890c8e 0x12145a985490f9a)) (q (w 0xdba3aec30b12ba 0x1db41f78d031dc6 0x19c84f832d13b2 0x1494191800b0022) (w 0x3e47eb8df087df 0x23f42028425071e 0x2996532880e8f9f 0x430c5fac30b219a))))))) (q (q (q (q (q (w 0x32404a809d0f9e 0x1014212838f07de 0x107c3ae852511fa 0x3260038d670cba) (w 0x8bc62280d721a9 0x101406590cd0fd6 0x35e00387bf0a4a 0xebc4f080011e41)) (q (w 0x152406b8df11142 0x1ff43df87e90942 0xe3c3ae85250192 0x1c18588fd084a) (w 0x19746b384050016 0x35e86187ce8193 0x2c3fe8fcf1079 0xc1d789e08617))) (q (q (w 0xfbe6f887cf1142 0x3f3c5ab85252186 0x1284213838f000e 0x10142128d670616) (w 0x19d459d85468ebb 0x52c48b88ab02a6 0x1d744ae87e90fd6 0x1094191849b0616)) (q (w 0x359c003800b084e 0xc2e202865d0192 0x12cc00780a31bd9 0x148486681891252) (w 0x1d760658bf48ceb 0xc1d78d1913c1 0x1d746f887cf1142 0x109c212838f000e)))) (q (q (q (w 0x2bea3aec525080a 0x19d4259800f0146 0x19d6290895f0312 0xc2c33a875d0f7d) (w 0x4ba33ac0071ace 0x37b40a5908d061a 0x62400780a10146 0x19d424287cd12be)) (q (w 0x32418584250936 0x28e20280070cba 0x2e84097c1612005 0x19c01584851b76) (w 0x1c005830b0146 0x3e04246402b8192 0x3266bf888e8147 0x25c4d484850146))) (q (q (w 0x3c191837106a6 0x2a8c05480b511fa 0x2c0158007040e 0x81e0a2806d08fe) (w 0x2012185c00b1029 0xc36015830b0146 0x14bc2ce80d307dd 0x94412688fd071e)) (q (w 0x257414f8a291f82 0xc2c003830d0512 0x2d5a015c02b040e 0x121406580d5057a) (w 0x128484980f8857b 0x101447e8425071e 0xebc24285490616 0x2d4c15e8df11142))))) (q (q (q (w 0x1c103895d0056 0xaf42928fdc857b 0x74c8058dde861b 0xfbe4d4889b02ce) (w 0x3541f7809f2185 0x27e15e80070056 0x200215ec2431949 0xae015830d013e)) (q (w 0xae01582070fcd 0x111c27190231029 0x40e419f83230846 0xac202800b20ca) (w 0x1fa432c8d7c813f 0x2c04f87fd0fd6 0x138c3a74207880a 0x152c74f8487061b))) (q (q (w 0x1ff41a58659070a 0x2c10389c91bfa 0x15d43d7878d0f4e 0x106c2a485250bc2) (w 0xfbe015908f000e 0x16763368d2d1d55 0x3e0481c465d8ffe 0x423c1f7865d0cdb)) (q (w 0x21421f7c02b0a42 0x20ac44b883f0496 0x2c4c68663013e 0x3a7c186409f8056) (w 0x1ffc32c82070a96 0x32ec00b0ffa 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,66527433515093),(5,16979255381),(9,1139537711398584407),(15,103366240837765),(17,1013428677709602964),(19,8412688191692588884104),(20,108312969494662),(21,1080987613747929173),(33,139102516093015),(34,13825794191),(39,999917325045055623),(44,1085486270740832391),(46,7969817686545534173316),(48,4132331908230449299472),(52,99516071157893),(59,139103590523025),(60,1216014784571498502),(61,15369281588),(63,16040190086),(65,5476443726140886613743508215889926),(69,103916332499109),(71,1013429777422909576),(72,9445818463004812238984),(73,7637744768020833730696),(75,8855473088856117289024),(79,539049476877426443073471611542143901540388),(81,8449171783546856546357),(82,8449626716384896630918),(83,7748474768760792842387),(94,9335115475618426691620),(95,1040432131183263807),(100,9298240003512342618217),(107,6715065250627474104338),(108,797206957395509303),(109,1040437629076947080),(120,963853893275656326),(121,103914653884478),(133,7969714099905612546181),(139,216060075130907),(141,1126021967399051411),(143,9445872500154973249752),(144,16979533911),(145,127006546518197),(146,69825297080375),(151,869299743725232261),(152,1139535514053419196),(153,1013431976714764433),(166,1040449725516931225),(167,1148541614467727558),(181,12148121733),(183,1031427680908771462),(189,9408852905718818807991),(191,140754200477909),(198,9335160511064878801074),(199,77077544364577448055324822),(200,1040432131183157383),(203,1139543209829449916),(205,860291443818004616),(211,14905541230836763238432),(213,220455974060076),(214,105565935550637),(215,139650863194285),(225,69822218338743175975985174),(233,125906699346101),(240,30239925592079),(247,1031441424804364421),(253,2576175538829833489089161882615852),(259,65801349784178737982362900150606274584),(266,563017030140862524),(269,72845455265533976401526924),(278,1148522370865455127),(284,15089697890763104739346),(290,1085494519158989007),(293,562985691240636452),(297,57180443811892),(304,136904701304982),(305,14905541237437054328885),(312,104465886920854),(316,1107989974220185750),(322,9372031488361724780718),(323,572024230469156911),(324,8855464081656862548032),(326,9076662876011016405140),(328,1139528367697231896),(329,572007736318550042),(338,14905541237436853002284),(340,4575067281746565644332),(341,633901773564598946090261651632),(342,7423676388582859890083266424193084),(343,1139543209829392565),(346,31435797993665150559920133),(350,1040457420286353542),(353,12685058222),(354,1148557005885464757),(356,609136323133165828765366542398),(368,139103321989303),(374,140200551833772),(377,9371810785588281720979),(382,1315106070464995332),(384,563017027993190445),(386,53330676228104),(389,8322211925),(390,14499712851321226453068),(391,8522967767039405907993),(392,42540468498610616544949466179386720444),(394,9408965510005369061569),(403,1139543212245393585),(410,1040449725718372535),(413,1031445275444158597),(427,8892344075504718577857),(430,8117526774614909821076),(431,468430990323638319),(446,224306412503116),(459,131406270963909),(465,459414994439020569),(466,77380661434348274332565664),(473,38387453479846891496267846),(477,125908847091925),(478,9445881502405955821775),(479,8855446084306689687696),(481,136905708413121),(484,972891882010067078),(493,563003284902903825),(498,123709488226487),(501,77380144799411771899838671),(502,123709689569425),(503,571997517454792114558126956568),(507,1022438075987951764),(512,76171514226791410088812757),(519,14757800630218742456338),(525,1040457420151382101),(526,76473413554725100279308469),(528,4501446957881608413234),(536,8449626718586067517589),(539,50583239622709),(540,125908847075475),(544,463922444504342535),(545,51682885181459),(553,999917878962077846),(554,8523395679932775022742),(556,123709488226454),(560,1121518367771648213),(567,1139547609352380569),(577,5192923331761425220952177470046368),(578,1080990369707925609),(582,1031432075196506165),(584,468430991934496847),(587,3557064723),(598,1567320846489067604),(600,4575211414528975290444),(601,127008761110663),(614,4058752127208975163439),(617,1153060606586601646),(627,4649011904371877331020),(628,4649007398023202455628),(636,77078356133924276428005582),(650,8522967772538641768473),(655,10773348928149529075716),(659,9445872508401713119451),(668,3984965149812410785837),(670,16980295765),(674,1031448570488528965),(677,3712057329628205446956057801433112),(679,16980287540),(687,1121527164602982497),(688,76775866424604137023455430),(690,130857387475110),(692,17114800369),(693,9445746397716005167311),(703,4686017992406457950253),(708,132506252222647),(709,37480832969673354212917292),(717,1153054009516753069),(718,9408924972110829068492),(720,1139543212245393596),(734,110621398517234025747955790),(745,1153045214564884685),(747,9372026984762030350542),(751,140750441865376),(755,79169199546393),(756,105562780213273),(762,9335178533711067709628),(764,9408979023553701093557),(766,130857387352164),(768,77682782100701648134906037),(770,4685909891720541642777),(774,1153060608063275196),(789,76473450461721297935818940),(794,9408947465916823994534),(808,17181909207),(814,4416082515397415951324895021844243570632597528),(820,74356280566225577106915463),(822,1085491215522783317),(825,126459139006569),(832,936862535100989575),(839,76775866424604137023193254),(840,1157557610485874752),(841,4169428086951154196532),(842,9445872508950931841197),(848,139103321391191),(852,1153061708313116862),(853,35737685041184),(860,140204444664033),(881,213856219611140),(882,391858252256043033),(883,216055242866692),(884,218254266122244),(885,68726725247061),(886,213858904293420),(887,222652312633348),(888,3318039),(889,224851335888900),(890,7748447747163028619411),(893,3252489),(894,3318025),(895,8486515684436188381248),(896,3219725),(897,3318029),(898,3318031),(900,3252503),(901,1108009217821393103),(902,3320765255823988736044),(903,3350807),(904,47830903496723),(905,3219739),(906,3318043),(907,15100813376),(909,3318049),(910,130306759336135),(912,3219749),(913,3252517),(915,1107991623890297013),(916,3186983),(918,3252519),(919,3285287),(921,3350823),(922,216057927548972),(923,14646976032994075500562),(924,217707194990636),(925,14905230450026009223186),(926,222105241501740),(927,224854020571180),(931,3285297),(933,572024227247915055),(934,213861052039244),(935,216060075294796),(936,220458121805900),(940,15089995133836673368108),(944,3350847),(945,1153045214095073440),(946,1148557009174143191),(947,3219781),(948,3252549),(949,3318085),(952,3252551),(953,3318087),(955,222657145061452),(956,14942268070955837972498),(957,217709342736460),(958,14647120165776485146642),(959,218259904036963),(960,224307217989731),(963,68010047315149916877668502),(964,3318097),(966,216060880781411),(967,77078356129421226556498138),(968,3219821),(971,139100905013300),(972,3318109),(976,3318111),(977,1148541615004664012),(979,3252585),(980,1085494518890045575),(981,9445872500154771898583),(982,2213848004917117108228),(984,1040455772025577638),(986,127008761233591),(987,3285357),(988,2990417),(991,8855473066865884733464),(992,140202833862860),(993,508942495712141344),(995,1139534415212847257),(996,1153045214095073305),(997,1139548161390158012),(999,3689740674640413638674),(1008,9150233644883486449689),(1037,572019281593229374),(1038,140754200305817),(1039,77380587521267341637304480),(1040,129757741752484),(1041,1148544913740849359),(1042,69821590973803184872153170),(1043,140203236188332),(1077,1139547059529613432),(1083,77078356169914583492591640),(1100,463924093772251215),(1101,8855473083358559150134),(1102,12617949317),(1103,69827377741886),(1104,51682885672982),(1105,563009333223923780),(1106,140200686117036),(1107,69825297276990),(1108,314474552415622775944287592494),(1109,4026982453),(1110,9408812373322977894598),(1111,14610384306913283522592),(1112,1108016365720461478),(1113,1148557008301646014),(1114,3726656680789526446105),(1115,4685981958661636407358),(1116,1121518367436087494),(1117,4685968426419525967894),(1118,51682885394454),(1119,117107988676740),(1120,34088551882774),(1121,626472622134718654160500687036),(1122,6174728277),(1123,9408839395470833500310),(1124,99516071190662),(1125,118211795656837),(1126,76171182104325591295041700),(1127,495453140528439366),(1128,977386680309416000),(1129,119305065365528),(1130,4169459613796068098093),(1131,119305065463832),(1132,8117540287063797440646),(1133,1148518522240204950),(1134,15053106167432971141196),(1135,3542202753600629358668),(1136,1085473625350406279),(1137,1148557009375428796),(1138,1148557007965921461),(1139,1157565304919687264),(1140,140204713124056),(1141,3394583758416938008601),(1142,977386682524008512),(1143,8338793068526037368886),(1144,1108012517094514854),(1145,1040450275608510614),(1146,69827377872990),(1147,572017632124526614),(1148,1153054008711561404),(1149,990910679573217485),(1150,5839167556),(1151,1144033612632408160),(1152,8486529200182671515712),(1153,69827377872958),(1154,9445881522749269713084),(1155,572024229194113079),(1156,572025878461554743),(1157,1148557008301686972),(1158,8486529217774857560160),(1159,10805780544),(1160,972861642218995776),(1161,103366241140884),(1162,12953534641),(1163,3691421732),(1164,990910679573176468),(1165,1153054008711544992),(1166,139104395993241),(1167,105007722922016),(1168,1139548159443697773),(1169,37783101322570959925256240),(1170,136905774579798),(1171,16711876791),(1172,9372026980363983642807),(1173,77078245457959033134047404),(1174,136904298913985),(1175,118209782366343),(1176,12617949331),(1177,117110606307475),(1178,117110136283270),(1179,118210855846020),(1180,1148522920622334100),(1181,9445872513898734166197),(1182,990910129817165977),(1183,36573806527539157284364295),(1184,1148524020133937302),(1185,680113367083835445),(1186,123709488275637),(1187,292764215503224854),(1188,572019281996005438),(1189,1139529467276443796),(1190,121510666346702),(1191,14832804046),(1192,4686036000755103023157),(1193,118761014739080),(1194,7047480493306289627272),(1195,9445872508950931939516),(1196,1153060609002676412),(1197,118761551667347),(1198,8855464059666629992472),(1200,130857387475127),(1201,9371909813096862621718),(1202,104465886994582),(1203,1139528367697477686),(1204,8449599694787602456724),(1205,17114833145),(1206,9297843613625530097688),(1207,7895931627206777421888),(1208,132504104501384),(1209,10805780576),(1210,7896071221203576725568),(1211,69825498669118),(1212,116010759012502),(1213,37480722248663321169739820),(1214,77380587521269540660576461),(1215,1148518522441375879),(1216,16980353230),(1217,5704810547),(1218,140204444418241),(1219,15503589511),(1220,126451958292585),(1221,1144045712428294318),(1223,8523287566048020906046),(1224,132502762324104),(1225,106115020202120),(1226,1153054008711561376),(1227,1153054011597389997),(1228,1031441426616541319),(1229,4169459613798752854093),(1230,118207768879236),(1231,16980582625),(1232,968374537145335958),(1233,100615582834820),(1234,792728653314195589),(1235,132504104517768),(1237,846776247694598291),(1238,118761551667348),(1239,125352715100269),(1240,118761216049161),(1241,69827377725500),(1242,571992890495352870),(1243,869298093920936096),(1244,141294224203861),(1245,10268876934),(1246,972865490711019653),(1247,37783101295547713162223684),(1248,125909249728676),(1249,16712122581),(1250,2292179711696996144672912345350188),(1251,33854018585810625662386222),(1253,4685909891719199383577),(1254,1139533859148005463),(1255,16711999704),(1256,9445881522749001547998),(1257,139103590695085),(1258,1153054009718202557),(1259,15906218120),(1260,1135039063399170184),(1261,139100905971886),(1262,959382182505381981),(1263,32989040255012),(1264,3689754181594427990020),(1265,125906363785390),(1266,572010484829143110),(1267,139103590695117),(1268,571992890495336480),(1269,9335160511064274591891),(1270,468430989786751023),(1271,34088551882790),(1272,16980091054),(1273,17181909175),(1274,99515802632324),(1275,12147925126),(1276,9224412492627606724791),(1277,27203708975711215707078700),(1278,106115020210324),(1279,4685981960860726591535),(1280,100617327837351),(1281,139100503318661),(1282,1085486271747956872),(1283,69827377856604),(1284,571992890495377446),(1285,309512818435974972918651650080),(1286,17181909223),(1287,2361467000100808409132),(1288,38085258954455229361668140),(1289,8855464076159572877366),(1290,1148557008301678808),(1291,1153054011731607725),(1292,140204578291884),(1293,30240126844950),(1294,4685909891719534927897),(1295,563017031214440493),(1296,508960090515308561),(1297,97868145918004),(1298,8449626689443103457372),(1299,68723839262773),(1300,68725651284021),(1301,4686035998007666155573),(1302,140202699579596),(1303,68726725288021),(1304,508960090381033489),(1305,1153027620096827559),(1306,50583239565348),(1307,2576143351784017050432535127269420),(1308,10133700633),(1309,563017029805252677),(1310,8523364151436378431641),(1311,572019281996062758),(1312,103366375415972),(1313,7423673912400549873440004898406470),(1314,486445941139087365),(1315,127006076666023),(1316,495453140528291910),(1317,105011884277870),(1318,563017031214735452),(1319,9445881514501254865094),(1320,8254881845),(1321,459410047710519335),(1322,563012082607071317),(1323,562985691710398512),(1324,37783101313563761207640132),(1325,141303956250688),(1326,106115557138606),(1327,68725651431484),(1328,563000536661000252),(1329,105559626096665),(1330,131956831363177),(1331,572010484829044787),(1332,114362498449417),(1333,4021678473083544305710),(1334,139104933036273),(1335,139104933036225),(1336,139103590326408),(1337,13221142610),(1338,69825297104947),(1339,16711999701),(1340,9408852905719489896601),(1341,8522967772538641825847),(1342,572025879736918108),(1343,68725987008597),(1344,391859901523484697),(1345,9408924972110761820336),(1346,10847144912743133528070),(1347,68725651243061),(1348,9224480046622218576019),(1349,572010485164728352),(1350,1040437078246555702),(1351,5152252032179510946872818144542867),(1352,136905708183705),(1353,16711868569),(1354,17181909145),(1355,1153060604975915181),(1356,572024230469492830),(1357,33854018585804027250196524),(1358,563017031214342189),(1359,1148557009375502524),(1360,84122438541446),(1362,68725986992210),(1363,1153058410315129045),(1364,1013431976446238880),(1365,136905372786913),(1366,117657945956485),(1367,508960088569397265),(1368,8523409190731657134287),(1369,127008694296791),(1370,9076770979995400183955),(1371,972895730301067411),(1372,118209782145156),(1373,9408965501208202059959),(1374,12953559214),(1375,495453140528439334),(1376,6174711827),(1377,1153045212618424494),(1378,9076694401208206639236),(1379,54709354136824269641654364),(1380,1144046262788087982),(1381,38387490413869084560539692),(1382,9445746394417000456352),(1383,9445872508951536083121),(1384,136905372475545),(1385,136904567431349),(1386,7969808689242353901701),(1387,1148550409084117152),(1388,2361444477154332344336),(1389,140204712886465),(1390,3320801285721727492102),(1391,9445872500154570481824),(1392,98531513050719486512644174),(1393,118757994471557),(1394,563012082606768179),(1395,423386197420032007),(1396,105011884302430),(1397,4612194982366663966756),(1398,9445872508951536099516),(1399,136905372737752),(1400,139100368961689),(1401,68726725288027),(1402,62871374171527409349951513),(1403,68727731888181),(1404,1040435979809603759),(1405,1148524020133937318),(1406,9445872513900143747260),(1407,8855473099851636269140),(1408,1108012517093875847),(1409,968391031027835033),(1410,124807187701924),(1411,14905541204448148553760),(1412,124806717800596),(1413,1153054011731746992),(1414,16711950529),(1415,9408852906269715513494),(1416,1144046262788145343),(1417,69827377741871),(1418,127006882062515),(1419,1148557007093506231),(1420,1031423832416747653),(1421,1108016912255041711),(1422,1107986125795221654),(1423,99512782348373),(1424,1040450275138142343),(1425,55313042229327946379411543),(1426,4686017992406793510960),(1427,1148518522441531542),(1428,544992186539229222),(1429,1148550411634352305),(1430,1085491219751551112),(1431,9445881510650816422063),(1432,563003285440143392),(1433,139101174472878),(1434,9445881516151260635312),(1435,9445881518900173586611),(1436,21442154643463),(1438,8892371098751481217159),(1439,9445881516150320717996),(1440,16712081633),(1441,135802303979668),(1442,16711999713),(1443,77380661434346623454322867),(1444,125906363785277),(1445,2231322579063310909998977780138028),(1446,7969817686545534091396),(1447,21103786617748996635670169237431427104),(1448,100617461858437),(1450,1121517267790217412),(1451,8855464076159304409142),(1452,9298240002412830990441),(1453,74357239914028594649227399),(1454,100616522317956),(1455,9408924968811891458255),(1456,9076811514592278274183),(1457,139102718173331),(1458,1148550411634647223),(1459,1153061705292841113),(1460,9298240002969432629444),(1461,9261305965378909757502),(1462,103366241173637),(1463,1747442840008957956),(1464,3837386693622905561120),(1465,9372080965826292457557),(1466,9371513496330056687701),(1467,1080994217999442085),(1468,77380587620358628872519861),(1469,46733808074805),(1470,127008962683013),(1471,1787959290313760772),(1472,1837530776884428881),(1473,633901773121827541580049457358),(1474,636377955837677057513123856532),(1475,3173083187703512612868),(1476,37480722248671019093557292),(1477,59929558425677),(1478,123709354033357),(1479,34088551653395),(1480,563003285104599072),(1481,53332421550148),(1482,572010485097603104),(1483,1085493419445952708),(1484,106115690905654),(1485,1080994217999442092),(1486,59927746158624),(1487,391851654649405465),(1489,4575080794195117850668),(1490,990910679573217461),(1491,846764701010518156),(1492,972894630655205523),(1493,1148536666665402575),(1494,572019281996062790),(1495,69822679752751),(1496,1013431976244936864),(1497,1067415241476603984),(1498,38083524775852071021019158),(1499,508960089911697440),(1500,4685981960860727042128),(1501,12953329680),(1502,563003285440167968),(1503,572025879736918076),(1504,2361457992901419450412),(1505,37783101295547713162223652),(1506,175375997321260),(1507,4648867771589467684908),(1508,9076811514592278274198),(1509,120960709206197),(1510,68725651243067),(1511,9408965508355497582782),(1512,69827176046639),(1513,628948498006931791020275802165),(1514,1148557009039663292),(1515,4132476041012858945552),(1516,1040453574210543826),(1517,1148557009375387855),(1518,4685968442362645880865),(1519,10773348928149529133060),(1520,132504104517796),(1521,563000535318634528),(1522,563007134804648013),(1523,68725651284027),(1524,563007134804615245),(1525,468430992672219143),(1526,1085494518890553540),(1527,544994935452770340),(1528,3726656680789526233092),(1529,3837386691975785865248),(1531,9445881516150924902576),(1532,486445941273698372),(1533,986407079945846932),(1534,117108257234996),(1535,990910679573217433),(1536,468429892825489444),(1537,787368252881775604444546121774),(1538,33853944789819433645621292),(1539,139104932995287),(1540,3557171245),(1541,98834371735454046510235724),(1542,130857387729111),(1543,1148550411634622679),(1544,468430992873545735),(1545,1080994217999327404),(1546,1139543212715278529),(1547,572024229395554336),(1548,572025876515348512),(1549,4501496501875354517541),(1550,5172638446277990141194655717916862),(1551,127008023158934),(1552,968378385771700374),(1553,436884902144081945),(1554,972895727079120967),(1556,572024229395554366),(1557,69826370846779),(1558,77380661434357071432392917),(1559,140204712829121),(1560,68725181653069),(1561,33853944789827131569438764),(1562,38387453493360987906490416),(1563,1148550411634647206),(1564,571992890025566240),(1565,1085494518957400239),(1566,1148557008704340161),(1567,4648863265240792809516),(1568,9408947493957323702462),(1569,972895731106373767),(1571,563012082741321796),(1572,68725584339012),(1573,1040401339421220918),(1574,9408947495606255362220),(1575,117110941868213),(1576,9445602264932790157472),(1577,127008492937429),(1578,118760544960647),(1579,8522967767039607234585),(1580,4685756755037546512428),(1581,77378373691230085932556313),(1582,1040450275608494216),(1583,16175022289),(1584,131400163369054),(1585,53332488609824),(1586,1153054011127603376),(1587,1824027674583752780),(1588,1783495277937418316),(1589,12819341489),(1590,563003286044188704),(1591,436895898266763281),(1592,132504104681649),(1593,138000857333908),(1594,8523395679381877997718),(1595,9297978721614351212598),(1596,106115020128404),(1597,119861197504711),(1598,3984965149814424215629),(1599,1148544910854856869),(1600,563012080190726176),(1601,8412688191692588777604),(1602,118761216065669),(1603,8412688191693260423366),(1604,4612231016111619743812),(1605,633902378211994207992644591822),(1606,7969930297429825085575),(1607,9445818460257039810735),(1608,3837386691972967055367),(1609,8523395679932774531204),(1610,77380661434350473288736961),(1611,117110136520878),(1612,140204444623064),(1613,1121517267991568565),(1615,9408979014206107541697),(1616,549493036985049138),(1617,8522967772538641850423),(1618,127008962134150),(1619,33853944789819434383802372),(1620,68726255427661),(1621,9445881522748665733303),(1622,463906499438460975),(1623,2619698896935045136423),(1624,2089231806845254059076751080964100),(1625,468430992672694351),(1626,140753663541393),(1627,436884902009765913),(1628,1107989974220161199),(1629,130300517253180),(1630,1148538315999994054),(1631,55531511914501),(1632,563017030878896181),(1633,136905372664001),(1634,17181909205),(1635,571992890830938144),(1636,103366241173657),(1637,4686035996358868467764),(1638,572025879736934494),(1639,139104932864215),(1640,140204444491992),(1641,15503491207),(1642,972877036053012613),(1643,118208238657671),(1644,9408924967162288283820),(1645,8523368657784918950023),(1646,9445872513900143747292),(1647,4685909879624235933721),(1648,118209782268051),(1649,51683154124822),(1650,2109620692288642715478819879559172),(1651,7969961822626344386713),(1652,4169450606599229415441),(1653,14295408774),(1654,1031445275242807444),(1655,972865490711117959),(1656,4095650118955552137298),(1657,38387896273771601955930159),(1658,9335178527112722612397),(1659,9076653868810755031091),(1660,69825095983126),(1661,314474552378742799696000426038),(1662,129757876101316),(1663,9076770979996407218326),(1664,572019281391935567),(1665,1842020078028251140),(1666,77380661434330680401559725),(1667,2040023),(1668,9445881505702342967468),(1669,1031448024491663570),(1670,869299193499730080),(1671,140754200207513),(1672,1153054011597529264),(1673,508966138433806372),(1674,563003285842878496),(1675,9445818456959444770976),(1676,6376087637),(1677,990910679573217413),(1678,887312492832915590),(1679,53330676228118),(1680,9445881522749001416924),(1681,1139547609687924917),(1682,9445818456959444811991),(1683,120960776315013),(1684,51682885427219),(1685,7933050311282242281606),(1686,140203236540623),(1687,1157564208629399648),(1688,9445881521099398504670),(1689,125906229526694),(1690,130857387704535),(1691,8449581677640984625285),(1692,631417430082859085715907739782),(1693,14905478154053499658272),(1694,97311141625888),(1695,118757524684948),(1696,1031443076219551892),(1697,4169432591651232735311),(1698,76473450434696951191093424),(1699,1148557008569901247),(1700,3689610048812018343940),(1701,1139543211976687769),(1702,127008962683044),(1703,9076770979996205965462),(1704,247727118711201797),(1705,720660063086346385),(1706,74770079342629),(1707,4612122903329531928601),(1708,136902150922336),(1709,1459212463857246217),(1710,88859885128365020432351286),(1711,9335137983169392246967),(1712,136905372737751),(1713,1139543212245663908),(1714,968361891083763860),(1716,4686035998007800373303),(1717,96768164569223),(1718,508960090515251217),(1719,1139529467276443801),(1720,139102651064473),(1721,1085486271345229960),(1722,12483657775),(1723,1108016365720846471),(1724,1148557006153941085),(1725,77379554481078466382405785),(1728,572025879736934462),(1729,1153054011597390017),(1730,990910679572709523),(1731,77380144857966262831538351),(1733,1031443076219043987),(1734,117108257235078),(1735,571992890830938160),(1736,118761216065689),(1737,9445872513899338350798),(1739,130857387614374),(1740,571992890495377430),(1741,4685864843627626668057),(1743,1135039063399170237),(1744,127008022667411),(1745,1148557009375502517),(1746,1153061708514320560),(1748,6936696432327499325573),(1749,11812503591),(1750,129757741613093),(1752,572025878663061566),(1753,563003285440184388),(1754,1085497816351277192),(1755,9076798003793396162710),(1756,1085491219751534728),(1757,127005875273864),(1758,125908376821907),(1760,1148557009375502556),(1762,1148524020133838998),(1763,125908377272473),(1765,1148557009039925461),(1767,959366238378950809),(1769,136903493345433),(1771,1139548160517439581),(1772,118757994471574),(1775,125906363785364),(1776,743156068171702373),(1777,5192893614550836907584111668412592),(1778,423386197419933718),(1779,1144046262788145329),(1780,508963937866588197),(1781,132506654728328),(1782,1040435979809603750),(1783,16711999641),(1784,47834460635158),(1786,1837528577726980174),(1787,1148550411634393254),(1788,38386715538020300621275180),(1789,88859885128367218314625030),(1790,127008962560183),(1791,4612194982366798454852),(1792,79171347292193),(1793,83569393803297),(1794,2555821323262962288069097571147801),(1795,15101280465),(1799,4686035998007800537120),(1800,9408852905718818726041),(1801,1153060608667312321),(1803,563000534513369133),(1805,68010268698602297355346016),(1807,77380587498748243787415740),(1808,17114800353),(1809,132502896541832),(1810,1067478468093411494),(1811,423386199433338905),(1812,990912329042010308),(1813,139104932864213),(1814,125908511531156),(1815,1148557009375518910),(1816,76473781971626089083576337),(1817,99517614891174),(1818,572025879535558743),(1819,17114800321),(1820,960679253549839124742575448108),(1821,140754200305877),(1823,140204444393665),(1825,1107989974488637606),(1826,131957302001805),(1827,7969714099904673005700),(1828,139104396026081),(1829,140754199298102),(1831,9408979023553701093565),(1832,972865490711134356),(1833,9445746396616225054880),(1835,4685909894469454929945),(1839,122609573044256),(1840,563003285440004149),(1841,972865490711117957),(1842,1139543211977056432),(1844,139104395829441),(1845,140204444623079),(1846,544996034964398118),(1847,544992186538844167),(1848,4612231016111485501508),(1849,572024227046481959),(1850,1837521980522930254),(1853,55528894382085),(1855,140754468692149),(1857,33539064520742),(1858,1315106069726666765),(1860,8486529178192438960152),(1861,14905541203348301398060),(1862,139103322218702),(1863,9445818456959444811989),(1866,31133160660864922755940356),(1867,16712130686),(1868,4169432590551519699012),(1869,1148538315932745878),(1870,47832447107091),(1871,563017029469773901),(1872,7969961813278951940243),(1874,139652338819167),(1875,53332421533776),(1876,508963937866604583),(1877,1148541615004565708),(1878,1148544911525994674),(1879,14757823148216879308818),(1880,292766964148019217),(1881,84023517582450822507331602),(1882,999917878961823879),(1883,999917878961578119),(1885,572017629976780822),(1886,139104932913345),(1887,38386900045993434027507756),(1888,4027015221),(1891,124807321936022),(1892,9482747966750479745108),(1893,1031441426750316692),(1894,3763342978061292322820),(1895,8486529194685113376822),(1896,110621398472192531379150926),(1897,7896165820435117408342),(1899,139104932995255),(1901,68916594074382001775902852),(1902,16980279383),(1903,81073589989720068),(1906,2140065532221906542598),(1907,572019281995980887),(1908,16711868599),(1909,972878135564640392),(1910,572017632325853246),(1911,116011228913830),(1912,1153060609002946765),(1913,131406606581964),(1914,9445881516150052454576),(1915,495453140528029734),(1916,572013781216305199),(1917,999917878961954963),(1918,869299194305052817),(1919,139101174472756),(1920,11812520069),(1921,67103352950413652806238343),(1922,3542193746401240399948),(1923,9445800424966601416864),(1924,314474552341826793549437788213),(1925,4686022496006420889679),(1927,563017030409134125),(1928,13503521126143398363185),(1929,140200014872726),(1930,9408965508355497320620),(1932,120960574496901),(1933,391847256133115929),(1934,130857387729079),(1935,9371909829592087273534),(1938,4686036006804967432240),(1939,37783101318059662709833774),(1940,4685972946511357853718),(1941,7969952794534355206277),(1943,9445881521099197178046),(1945,423386197419933721),(1947,549493036447842323),(1948,14647264289761727758386),(1951,572008833883758630),(1953,468429893160902701),(1954,1842007985816510510),(1955,240188478282967622498522669102),(1956,563003285440045109),(1957,436884902143983641),(1959,68726725238869),(1960,135802303979684),(1961,1062975419295604903),(1962,34156250045217882449068076),(1963,69827377856572),(1964,563012082741321764),(1965,4686036006804967137335),(1966,2576175538225075449395465706487852),(1968,572010485164728400),(1969,972894628239057046),(1970,34156176249234388490338350),(1971,549493033964593171),(1972,68723436593188),(1973,572024229798355023),(1975,69826370871355),(1976,1842033274382549031),(1978,68726725271643),(1979,15053106176229332729888),(1980,68726724976693),(1981,27203708975711765798461486),(1983,508967238012370989),(1985,10268852361),(1986,3763397025106856566790),(1988,4612235519711716900941),(1989,1819524072808636460),(1990,792723704639537286),(1991,139104060448961),(1992,1062975419496824969),(1994,1153054011261837488),(1995,554003234286264358),(1997,14295498905),(1998,468430992672546863),(1999,1148557009375428781),(2000,118208238657686),(2002,508963938873499696),(2004,99517480599705),(2006,14905478154053365456928),(2007,122103906101030099490308114),(2008,30831076793430702073430092),(2009,572025878461669447),(2010,572025877991931983),(2011,1085491219751551172),(2012,9371981942711529709673),(2013,4685981958111276572727),(2017,5192925800084979504328948749828302),(2018,14905252968024146075666),(2019,15101305038),(2021,450407797197561881),(2022,105011884302446),(2023,47834460512281),(2024,12953329760),(2025,572024230267854903),(2026,127006345191602),(2032,563009883046584356),(2033,6752310062980900307046),(2035,127004801384580),(2036,4686036006804967399511),(2037,436899746759057433),(2038,55529699713069),(2039,4685909891720541560857),(2041,139100503318681),(2042,68726725025851),(2043,1153027620096893088),(2044,441397847553171511),(2045,4686022496006420889647),(2046,139104932995288),(2047,819706815067103257),(2049,106115691372716),(2050,9076667379610442629270),(2051,1148518522441482390),(2052,8993669139),(2054,1837538475210555468),(2055,42207857236280210738079268007993999492),(2057,572019281391763503),(2060,69825297096763),(2061,1157557610888708228),(2062,1148550411634647238),(2065,1783494178157273166),(2066,1139543212245418148),(2067,68726725247027),(2068,138544975372373),(2070,1157564208629153856),(2072,1319609671501783044),(2074,1153060609002799278),(2075,1819489987813892140),(2076,132506252247193),(2077,869298644213735591),(2078,1153061705292939424),(2079,132506520928429),(2080,132506520682669),(2081,16174760113),(2083,127006882062486),(2084,125905893957768),(2085,4169432591651031146543),(2087,130857387548838),(2088,563009333223759925),(2089,67623992074276),(2091,1013397887357468820),(2093,1819489987679658030),(2094,118760544960665),(2095,436896996973273113),(2097,3689691126249694732292),(2098,132506252263577),(2100,76775054254375360639983641),(2101,468430992873914404),(2102,76775054506598381725949977),(2103,127007486148753),(2105,10805780496),(2107,725163660230271068),(2109,562985691710447648),(2110,127006882062436),(2111,127008962543797),(2112,508966138500735024),(2113,1196169),(2116,3579096243397382823961),(2117,136905372737689),(2118,140752589430967),(2119,132506520756388),(2120,1139543212379906212),(2122,68726725025845),(2123,4685981960860726730799),(2124,8486475169086804394118),(2126,27204041026120535947534340),(2128,382838957232398341),(2129,100063947268149),(2130,135805055565988),(2131,831929559901757939104627564577),(2133,16711606425),(2135,1035927980860309638),(2137,797199263834374224),(2138,37782363340203724858834988),(2139,454917993894920229),(2140,20937105661722705870220209271324483606),(2141,9482734445510197125286),(2142,508942496047505425),(2144,136905372737560),(2145,100061396803607),(2148,140754602696857),(2149,9224371956933029675195),(2152,1040455773300646064),(2153,4169459613798484017169),(2154,30226281806182569849536518),(2157,10773348934746800275460),(2158,102266461061265),(2165,15089828479207433445385),(2168,4575080794195117850661),(2169,4575080795294830805029),(2171,11812503697),(2174,17181909046),(2179,472933491916029989),(2180,1148557009375518913),(2181,125909249466501),(2182,1153027620096893103),(2183,9372026980363983659191),(2184,11812520089),(2186,30226281806182569916547076),(2189,125352446664809),(2191,8855464099249048592480),(2192,1148557009375174839),(2199,19647295310230786880356356),(2200,38387564205351728073662512),(2202,69826370822199),(2203,16980025491),(2204,139104932995303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720998 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x81a331c7a9001d 0x198c3ff800f0966 0x13842a546638056 0x1ff43ff865d040e) (w 0x27e0058663013e 0x81e5418195186d 0xfbc0a98169013e 0x1e343d3852107f2)) (q (w 0xac2f085750f5e 0x106c2a48525000e 0x20ac1d1883e813f 0x35e29280d687df) (w 0x389c74f84e10619 0x2c41488190cb2 0x62480480d6861b 0x35e0b4809f0316))) (q (q (w 0x28d481184e31049 0x2c1868917107a 0x185c525454b880a 0x32c06990d504f6) (w 0x3f5232ec4051be2 0x19744004663a006 0x3c2d48241012a 0x3c7425981b3067e)) (q (w 0x152c61d8dfd0c8e 0x15d43d387af0a42 0x152400385250bc2 0x6cc1208662812b) (w 0xfbc5e98c3b10a2 0x35c04a882b112e 0x54c0b18169040e 0xac1fc800b0c96)))) (q (q (q (w 0x27c20d85210a92 0x2f4c5f08850812b 0x2d940c4882b112e 0x16741f740d78016) (w 0x14842a4864b01ae 0x254847809f0836 0x89c56140958056 0x20f4051882d0daa)) (q (w 0x106c18681850016 0x15d43d7809f012a 0x1c292802b0bc2 0x25418683a30a92) (w 0x17842ba87af0836 0x152400385250056 0x7419640d7813e 0x20f432c88fd1d3e))) (q (q (w 0xc3406b854b0746 0x1ebc3b387a70016 0x149401585e10aea 0x27c20d8549000e) (w 0x33dc30f409f812a 0x240c6f882cb0196 0x16a418584050cb2 0x6243238f1d067e)) (q (w 0x1e3404a809f1bfa 0x178400385750f5e 0x2562a485250056 0x1354212849b06ad) (w 0x278447e409f880a 0xa0415640d78006 0x11fc70d42079f8a 0x128421242ad89fa))))) (q (q (q (q (w 0x12a4212430d880a 0x389c6f883af09ce 0x2c44b840509fa 0xaa1f7c83f01aa) (w 0x200a20dc7e70cda 0x1f3a273c41b1f9e 0x37c4003854d1d3a 0x884688454b81aa)) (q (w 0x1a9c176859d8b2a 0x1af4321866b09da 0xab624d82ac89db 0x28c06b82070471) (w 0x1dfc3de88490c3e 0x1dec3a78777013e 0x3a7c7da8fb106fa 0x1784202888d0cb2))) (q (q (w 0x254292802b07f2 0x81e273825f090e 0x1d3456588a91c71 0x8e63bb82a50b6e) (w 0xa960b38a730a8d 0xa847ab85791002 0x14942f080a30472 0x10147da86591d3e)) (q (w 0xa542bc8f568cbb 0x2012152c1d3054a 0xac1fc809f0cba 0x23d2243c487040e) (w 0x1c243865d99e2 0x205440b8207080a 0xac27384ed0016 0x1fa412587ec840f)))) (q (q (q (w 0x28c41644879502 0xdbc19f84871032 0x54c19882270332 0x1ffa0b3d08f02ce) (w 0xac35e830d07de 0x3f3c41f43ef8616 0x31941038ef5090f 0x3bd43ff44e78056)) (q (w 0x81c0158c6509ce 0x3f3c41644e787de 0x251c81188ae89db 0x1f7c2ba81370f4e) (w 0x389c372854b075e 0x152e202800701aa 0x13cc09b891f0d51 0x152c1c287d50b92))) (q (q (w 0x81c04a848709da 0xac2f085250616 0x89c11481670fce 0xac1fc84e703fe) (w 0x3ac20b3c3ef0616 0x318458543ef8542 0xfe436a8227013e 0x14947e58802890f)) (q (w 0xb4c180823889cf 0x1fdc24387ed1212 0x3a7c7da84e70fd6 0x10140b38659061a) (w 0x254292802b0bc2 0x167459f40958616 0xc245a4882a82cf 0x1f94428813717a6)))))) (q (q (q (q (q (w 0x2c2c65a81ff044e 0x8e6185802b0c96 0x192c5e989e31055 0x121c8468850890f) (w 0x31941c244e78616 0x139c11c82170b9a 0x254103802b0ffe 0x65472190428473)) (q (w 0x190c3d1908f18ca 0x8e42ce82ed02ce 0x59e04a82070056 0x20ac10b81811a65) (w 0x1b544288bd3090e 0xac32581670d7a 0x20020b3c0950616 0x59c04a82a50146))) (q (q (w 0x25640284050616 0x25404f865d1f61 0x19641868e9f1f6a 0xfe4202800702ce) (w 0x419204ac30b0056 0xac2028447067e 0xfe4156409f812a 0x28e26a80950056)) (q (w 0x28c21183232071 0x2540158405013e 0x15bc04fc80d012b 0x29a2051c007101e) (w 0xcfc47e80f90646 0x2cac54141679be2 0x89c5418816832b 0x81e051802b07f2)))) (q (q (q (w 0xe841c084fb06ad 0x240c41e42398c22 0x3fdc78382cb061e 0x8e42d341d183a2) (w 0x254005843d03a2 0x3e541fc86110d1a 0x2c2c2d48fd10146 0x106c01586d5044e)) (q (w 0xa6439d41d189fa 0x8e632c8f571982 0x6ec0df82511f5d 0x35c11c86770b1a) (w 0x1ddc3bf87b30c3e 0x211c7e590230e9a 0x3ed432c8e9f084a 0x23f206bc405061a))) (q (q (w 0xdf40b38d030652 0x10141868fb51952 0x205420d802b07f2 0x35c44141678016) (w 0x178400581d102ce 0x28c2a480950056 0x7ac2b140958836 0x35e31f86291432)) (q (w 0x3cbc26a82ed1ffd 0x1af454180d71a62 0x106c01583f90b86 0x35e04a88170146) (w 0x13f441f8e051c4d 0x32a4186841b080a 0x27c0058095112e 0x59e04a8206813f))))) (q (q (q (q (w 0x21445e98e331055 0x27c110818902ce 0xac005864b112e 0x25606b80950146) (w 0x2542e186bd142d 0xac1fc80a301ae 0x25608a82928057 0x1f141be84e10b79)) (q (w 0x6fc4ef409fa01a 0x281a051c2a31eae 0x1d343c98f270956 0x2acc198838481af) (w 0x19f20b3cbed048a 0x215a0e8c65b0912 0x400c13942078016 0x210401588428473))) (q (q (w 0x229447c4245909a 0x9fc13442938d7e 0x148447842818502 0x2c46c242a58c8a) (w 0xc3e2a686e4855b 0xd5e41f8bad1069 0x216210dc3ff0435 0x20da1c0c00b0086)) (q (w 0x25ec2f543ff8c92 0x108e68c88de8837 0x23d2243c3af1f65 0x6ca1d6c3ad0756) (w 0x9047638965207e 0x89487b44e784ea 0x77c0f3855c89db 0x4dc10589e889e7)))) (q (q (q (w 0x196032810a8a97 0x42e1b5839d190d 0x31ea1cec4c51a4d 0x12d4685454d9552) (w 0x4e43f1459d8826 0x68c4c98a468b7b 0x19d61128efc8cdb 0x2fda353c1690349)) (q (w 0x381c642473b8d7e 0x2b123b3cab30ebb 0x1e4e11d80bb0156 0x44ba3d1c23b1341) (w 0xd2c1c247a99aa2 0x126c343866716d6 0x17845c086df0a1a 0x1d3c3e283871e22))) (q (q (w 0x5cc0be872b0e66 0xa0c7418f6f1852 0x192c27e88150552 0x25dc14a868d05ee) (w 0x347c06887a90372 0xb4c5c789e9175e 0xa0e2a4813b19be 0x1c3479384a70cf1)) (q (w 0x240c14c8c29146e 0x2ebc2a482830cb2 0x27a40dc82d312ee 0xa0e4078cdf0276) (w 0x2fe21a5c34d06e5 0xafc682474f8ade 0x36e0c480da857f 0x135c1be8b811721))))))) (q (q (q (q (q (q (w 0x44a3d4cf7709b6 0x3d0c7ab47af8172 0x137458945878b0e 0x1f367b887c48f67) (w 0x2dba3e7c6bd1d1d 0x4ec5de47e58e9a 0x20661018f4a8fd3 0x354202830f04d9)) (q (w 0x32f41c2430f85a6 0xdf42c68f4e904b 0x2e747ab47bb8f76 0x281c535867c9053) (w 0xd64823482b8cb2 0x3384780800f01da 0x1bb2478c189044e 0x7247c848fd85aa))) (q (q (w 0x209c0b1819d1b76 0x63a48fc1891bfa 0x28644fc418f869e 0x282c28649478366) (w 0x7640ee855c92bf 0x19e24b2c4f3060e 0x26362538507071a 0x2672353c0670d4d)) (q (w 0x26862368fa115c6 0x3aaa4d4c2270e75 0x16a47e649c996be 0xe0e1c18c8a93c7) (w 0x2b622a6c4650a99 0x27e62f585f10376 0x282e06a8f291e65 0xe924d5c23f1355)))) (q (q (q (w 0x28541c243a595be 0x11c428c8e530736 0x200250bc4c31b96 0xebc2ab4a3795ae) (w 0x6561fc8194948f 0x205251dc38f1475 0x3346584a4b8086 0x2d845ad838494d3)) (q (w 0x2c14218825c94d7 0x19046a383108863 0x25f2539c665192a 0x1894146497d8d92) (w 0x81e02182069503 0x2a0e4538d011bf1 0x6246f6891f1251 0x24a619a8370923f))) (q (q (w 0x373a551c0e719b5 0x3ed47d84aa98476 0x2b444084ac589ba 0x246e15d891a9597) (w 0xe0a568c5551439 0x7c40454ad789ea 0x27541b489a712e2 0x195418f83210516)) (q (w 0x22e40886d1044e 0x20244038a7f1fa1 0x1844142860893ab 0x194466289d4850b) (w 0x5c44b849d58da2 0x28ca4b8c00900be 0x16644b881930582 0x3af411382471c4a))))) (q (q (q (q (w 0x2424b8ced70da2 0x89c308828506d2 0x2442c889708123 0x1a344ea88151d7a) (w 0x24636886550116 0x25ac492800b10c1 0x29fc43d492594da 0x2054586886f10c2)) (q (w 0x1b443288cc5124a 0x2052048c0910ad2 0xa4446b87ff1c1e 0x330c71b87f10fde) (w 0x1b443258651198a 0x4d47078fd091af 0x1b446628807102a 0x20fc06a8962924b))) (q (q (w 0x235c492886110f6 0x2d04662843d026a 0x235e36889f31c6e 0x126c4308a8b10a9) (w 0x188446b893b0016 0x33145a08e370c9e 0x24409a88010da2 0x95a46bcacb0116)) (q (w 0x205415d8d230252 0x218c3138ea518da 0x2d0471b864f10a6 0x200446b8651198a) (w 0x22c09a86d10122 0x27b40f4408b9022 0xb640f085b702ee 0x235e6a88b7e8123)))) (q (q (q (w 0x5dc0f4cbaf03d1 0x249616c81e10b6e 0x258e021800b10b5 0x19ac27a811b126d) (w 0x275614d88aa92e3 0x26343bb875f05be 0x113430a840b0682 0x9ac0bb8f1b0892)) (q (w 0x2f3216fc22f01aa 0x77c878475f8536 0x27b613582690502 0x329a519c391194d) (w 0x1bac215801d0a62 0x3dac3864ad9922e 0x13d46db4b3b924a 0x130448c4b498c82))) (q (q (w 0x3a8466b800e8983 0x318c45a491999aa 0x24662368918916b 0x2f544728b7704b9) (w 0x3a47d042bb8576 0x48e091848496a7 0x169a5adc2331e6d 0x13bc1e745a78742)) (q (w 0x88c2cd43cf8692 0x7e00f88008447 0x166e437802b10c1 0x36b25b0c02b100d) (w 0x9c25b2c5790646 0x20425b5c03f007a 0x2f2463d45898b12 0x192423280eb156e)))))) (q (q (q (q (q (w 0x130623884c096df 0x20025bbcf790e19 0x51c2ef4b91989e 0x137c2dd88f48bbf) (w 0x2e860df82508b77 0x3a5e6c2a31eae 0x24bc61080eb113a 0x1ee42c64bd38476)) (q (w 0x116a2c6c38d07c2 0x1064075899306ca 0x2f4c00790031df6 0x192449782b9113a) (w 0x1a3426a823b1d4a 0x1ee417b8cca8f73 0x313c40347b99002 0x117c62188d89327))) (q (q (w 0x17c47048d98822 0x1ee4252899291c3 0x162440588151002 0x40ec57d88168f73) (w 0x1afc47c49938476 0x1ee44c9881705d2 0x200415788011022 0x31ec22d42af9022)) (q (w 0xd8c70987b08f73 0x357c14280db0312 0x1b2c8018c710b32 0x2ccc17382e31022) (w 0xe0443340db85ce 0xb8e4e68862850b 0x204436580db11f1 0xb9e10c831881b7)))) (q (q (q (w 0x36a1b1c20710c9 0x129c7ae40db8582 0x1b4435d85dc8703 0x1484300907e8f63) (w 0x264e14b8ec08c03 0x14844f985fb21a1 0x12cc15e45fb924e 0x200c78e85fb123e)) (q (w 0x31fc6dd42bd8a42 0x43441e383651bce 0x62431c87b50ac6 0x18c40d78fd48bf7) (w 0x2ab419e906e923f 0x62485d891f0456 0x3f5434f85dd06fe 0x5c2115c6311636))) (q (q (w 0x2e9a331c663170a 0x6bc0e681cb0626 0x261c007809d0cc6 0x1a7c1158f01033a) (w 0x18e44e181891636 0x9844f98b451bde 0x17ec3188fd51dd2 0x209c33141af924e)) (q (w 0x68c04e81c503da 0xd94556800f1b76 0x3f540d7896106a6 0x3ba413085fb0c62) (w 0x249c4f98def168a 0x6be40182bd0312 0x27720e2c6bb1419 0xa8439f422b8646))))) (q (q (q (q (w 0xaf617482be84c3 0xafe4058aab035d 0xc4e2e283550ac9 0xd560d78a5b21f9) (w 0x20521b2c1891005 0x380c28445c58d86 0x205440384a51d4a 0xafc6838a771bde)) (q (w 0x6bc87e86b70d86 0x85440341af86aa 0x2c81442bf853e 0x17ee513881486ab) (w 0x30c438646638016 0xf0e31c83c28d3f 0x672413c4d719c5 0x296248fc1850426))) (q (q (w 0x31463c49618af6 0xb4440c49cd9002 0x206609d87a90e7e 0xc224eece6b1021) (w 0x4ec15089dd0412 0x2064166907a93bb 0x20444ee81af0276 0x20144b588151cd6)) (q (w 0x206640b81c5102e 0xdc42b2839706e5 0x25ae54e8b76872f 0x20524eed08b1021) (w 0x37bc3f34a598a7a 0x2ab60b98c749557 0x2bee6cc8a090196 0x2dde16982d11421)))) (q (q (q (w 0x2fea5c2c4a514f9 0x2c045904ba78826 0x2f4e12b88009643 0x12c628584890961) (w 0x2022588cb110ac9 0x1241cb4be181aa 0x197c46f4397807a 0x2104005884297db)) (q (w 0x18e4300864e97eb 0x202a300c9cf1002 0x13dc4e84b45968a 0xb0c4004bf78b9e) (w 0x31c0598fe68587 0x297458289fd0d1e 0x2c04336468f923e 0x3c0d882130c62))) (q (q (w 0x31449889fd04ae 0x71434781650572 0x216a0d8c6390786 0x35a442941c588ee) (w 0x205c53b885f1a0e 0x6bc31c8e6b14da 0x22c46881c5168a 0x21a20e2c9cf0c96)) (q (w 0x2c89c825788d6 0x406a1e1c1c5139e 0x26cc14a889d1262 0x95c3278e6b102e) (w 0x205425288010c72 0x273c5a281c50786 0x6bc7f7881884af 0x95c5a281c51556)))))))) (q (q (q (q (q (q (q (w 0x84c80787b0838b 0x261c02f83530aca 0x6c444e800f0316 0x7142f082b91262) (w 0x6c631c88010c9e 0x1b7212bc5b11e4d 0x2064300868d0362 0x13f455586390c9e)) (q (w 0x2d140e286710bc2 0x273c23588088363 0x11ac42941b18362 0x11ac4e743c388ee) (w 0xc9426f88ea8c03 0x29c4432842b0a12 0xb4c55787d900d6 0x6bc0e286af102e))) (q (q (w 0x200453788430276 0x6c440a800b0c72 0x28345558b450c02 0x19b623b885e8c03) (w 0xf0c5a288191555 0x2342347c9cf0c02 0x19b43478e571d7a 0x2aac32586010786)) (q (w 0xf0e0d88b45139e 0x1806538836720fd 0x18a46f38c130d11 0xd4c0af85670aca) (w 0x3c0c58cd3130e 0x18e41639137113a 0xf0c24d81c50bc2 0x1a3440089cf0c02)))) (q (q (q (w 0x205c3578a0c838b 0x6c60d88815038a 0x20220e2cf851369 0x2aac07a846b0026) (w 0xf0e4e781b1048e 0x9a228cce8d0a31 0x112c22483af14a6 0x3540d8822f0a92)) (q (w 0x214a225c1af1556 0x11dc23e8863154a 0xf0c4e7881508d6 0x354225826a8c03) (w 0x6bc0d8822f0c02 0x2934045444b9556 0x214c2528f491086 0x11dc23e81b110c6))) (q (q (w 0xf0c4e7881508d6 0x201a300c44b0c2a 0x11dc2258601080a 0x16a471a444b939e) (w 0x215442b855f1032 0x273c40a847708fa 0x157e555844b0786 0x193c3d385771371)) (q (w 0x22ac151829b0e72 0x157c78d826b03be 0x18e42a4864b01aa 0x205455581af045e) (w 0x202422581b10786 0x23020d7c9cf08d6 0xf0e6fc81b196fe 0x331a225c7170a25))))) (q (q (q (q (w 0x333441f446b853e 0x6bc49388371072 0x388426a881508fa 0x6bc7ad880e8abf) (w 0x15dc66688488aef 0x135440a8b0d035e 0x15de71088170abe 0x15dc42589091121)) (q (w 0x13547108b0d0abe 0x764772455f902a 0x201201dc5ed0076 0xe2c7aa4577961a) (w 0x205a1c5c5ed0be6 0x267c2af46019c42 0x1dc4811455f9682 0x14ca31cc3af15c2))) (q (q (w 0x193e03683710646 0xcfc3278f5b0fd5 0x14742bd856d175a 0x20d2327c47d124e) (w 0x11f4493866d9eb6 0x193e0d7880f0c9e 0x19c432784010ca5 0xe12200c5e108fa)) (q (w 0x130c08f85d30ad6 0x10042b5c8150d8a 0xa42200c47d0abe 0x1b1440e864d0c76) (w 0x11f449388028523 0x205432c85ab1fa6 0x193e0d7880e8ba7 0x11f420082910ba6)))) (q (q (q (w 0x2bbc3fc42918aee 0x205c23e829113ba 0x12d471442919c42 0x118425a8c7a8803) (w 0x174e26282ac88c3 0x21fa347cae50499 0x200a336c87d0cda 0x22ac41b46af9eb6)) (q (w 0x1abe14f81af0d5e 0xa7c35788ab1071 0x20544938b410c02 0x3cc28946af88fa) (w 0x259c16984cb0f96 0x249c32686210c76 0x11f42af86af0d8a 0x212a079c5770c02))) (q (q (w 0x212442388430d26 0x1a4e2b68b1e8c9b 0x20d4129c30f04a5 0x1a4c1298838861f) (w 0x94e4078801061e 0x16ac5d6856d0c71 0x21a4666851d14fa 0x1934129886510ce)) (q (w 0x249c577899f102a 0x3cc4008ad31a0e 0xa4423e8b0d035e 0x1182079c8070c02) (w 0x94e20888b9171a 0xc3e41c90bd0fa9 0x23a230c4c501e5 0x1002047c3330b3a)))))) (q (q (q (q (q (w 0x2ec470385330646 0x15ec28e856d0e2e 0x6bc424884b108e 0x366c434440188fa) (w 0x3d6c6cd88668c73 0x35547ac46398c72 0x20e441b8a3f1e4a 0x2004200866d0c72)) (q (w 0x3c02f808f1936 0x6bc230839d055a 0x249c3008291161a 0x157c079825308fa) (w 0x3cc2b5847d15de 0xd2a047c47d0abe 0x36ca079c3851c0e 0x13446934253880a))) (q (q (w 0xd2e32083828523 0x95215cc2b91001 0x149a0b6c16d056e 0xf1c4e842b78976) (w 0xe0e32084f7115a 0x26b2200c4db0a0d 0x90c4a044618172 0x149e5b688008977)) (q (w 0x33ea2afc5310855 0x3c122b5c89f1bf2 0x381c288463989c6 0x93a326c59d08e2) (w 0x19b630d8619216e 0x15a349c8291f15 0xb4c45d46af8dfa 0x1ec64a288008e2f)))) (q (q (q (w 0x25f2062c0c51001 0x361c35243f587ea 0x2dc40046a58b96 0x1f2e2c0867e816f) (w 0x27ea11fc23f1001 0xc0c18481db0d56 0x207624f85089033 0x20a62d98bd10be1)) (q (w 0xc1a456c29b1d81 0x1b2c34a48b9a262 0x229c2aa89e48d2b 0x45c37c48bb9dda) (w 0x1be60df8b24822f 0xc2466081b720a5 0xef2468c29d173a 0x200248fca790d82))) (q (q (w 0x954400415f82be 0x96612c880084ab 0x20020b5c16b1001 0x96c400427984f2) (w 0x97612e880084b7 0x200244ec89d1001 0x2bc40040c18182 0x2ae0558800815f)) (q (w 0x2002059c0b31001 0x31c40040bb8176 0x5960b28800818f 0x200211dc23b1001) (w 0xac4400423d847a 0xace15988008563 0x20020b8c24702e1 0x25a440042c7858e))))) (q (q (q (q (w 0x25065208800924f 0x20024a2ca031001 0x2a5c40049699606 0x267e4ed8800930f) (w 0x20024dccb271001 0x2b5440049cf963a 0x276e58c880093a3 0x20024eecb051001)) (q (w 0x2d4440049e59612 0x27f65bc880093f7 0x2002472c8e51001 0x24d44004a03992e) (w 0x17e62fc8800926b 0x2002506cbcb1001 0x24ec4004a419a3a 0x232646488009277))) (q (q (w 0x2002526cda31001 0x232c40046f58dea 0x29766ef88009197 0x200249ec93d1001) (w 0x39fc4004a6d9686 0x29de664880094e3 0x200253ccea11001 0x3fcc4004a979ea2)) (q (w 0x2b4e80388009557 0x2002563cac71001 0x1c9c4004ad5968e 0x27de4fb88008e4f) (w 0x2002572d07f1001 0x24e440041d383a6 0x2bbe7d488009273 0x2002578caf11001)))) (q (q (q (w 0x24c440049f593ea 0x244e48988009263 0x2002580d1371001 0x91c7124b03a216) (w 0xb161628800960b 0x200220ec41d1001 0x91c009406980d2 0x91e4bf88008027)) (q (w 0x20024bfcba91001 0xa3440049339266 0x2960528800851b 0x20020b7c16f1001) (w 0x1e8c40041ef83de 0x2c2663988008f47 0x20023c9c7931001 0x24644004aa99552))) (q (q (w 0x246e48d88009233 0x200246cc8d91001 0x2a0440041238246 0x10c621888009503) (w 0x20024d5c9ab1001 0x2e9440042bb8576 0x5b60b688009633 0x200619489831cf5)) (q (w 0x260e213861d049d 0x216258ec017002a 0x25aa58fc85d035e 0x15ec7858f4f1ff6) (w 0x25ae2b98ca90cb2 0x1a6444f83b511bd 0x2dfc07c4b258cb2 0x2d0e8508250964f))))))) (q (q (q (q (q (q (w 0x3dd413f8bd11ef5 0x240c7ab8f0b0bda 0x2d1632c8f8911ea 0x201a5a3c08f0ff5) (w 0x2c4334b518a7a 0x3adc0794b6d963e 0xdfc3d584f11a72 0x1acc23284f9078e)) (q (w 0xc944b043c78eca 0x15ec7a790b50e1a 0x284024800e89f3 0x8ec13c8273113a) (w 0x176a024c6431272 0x119462e40a19636 0x8f4158825a92c3 0x381c559834a96f3))) (q (q (w 0xd2e27885171a2e 0x24d4052862f1a81 0x25fc1b583750082 0x2964f285428083) (w 0x982011c4750045 0x18bc69642618532 0x24d61a7864508a2 0x1f2a0abc1571eb1)) (q (w 0x349c45f47cb894e 0x104422f8baa92ff 0x2ea62bd8b44974b 0x3a5d8c4111719) (w 0x11942088c431a36 0x2f2c5d88b6e9797 0x119420888fa96df 0x2ec6559880e91f7)))) (q (q (q (w 0x10442328ab1101d 0x2ac45d883849563 0x33fa558c411171a 0x322444b4b8d991a) (w 0x2f2463d84569763 0x29ae2328a6b01de 0xd4423284590f0d 0x2b400780e708b3)) (q (w 0x2e8a056c8fb1e32 0x6f44068811188e 0x24448b8d990502 0x1524242822f1156) (w 0x20b414a830e8f0f 0x15e441e8f8f0d12 0x20d441c874f188e 0x2ec4490874e8d13))) (q (q (w 0x1e1c14a88851122 0x188440986891156 0x32c3f3844f0266 0x10cc19188fb08b2) (w 0x1ec431d86410822 0xeec5b78ab1015a 0x116401e8b2d08ca 0x3c47d846506a2)) (q (w 0x29ac05884651a4e 0x2dbc20880ad0162 0x1044232843511f6 0x1b541138d10815b) (w 0x2b626280ac889f 0x116625b84c718f5 0x1a8a25bcedd10a5 0x1886320866b09ea))))) (q (q (q (q (w 0x2012335c49b0265 0x2054405880305c2 0x2b7c08f83848d13 0x1a2208fc4650ec6) (w 0x3032344c2d505b2 0x189c12c46a38bae 0x10ac51d8ad88f0f 0x2b6247dc659094a)) (q (w 0xaf2490c6eb1716 0xcc45cb42bd8d6a 0xf74700850c94d7 0x21b2558c8051016) (w 0x1c3256cc29f09a2 0x1ec2a34b2d982e 0xb9e35f82e696df 0x29da5c5cc5f06e9))) (q (q (w 0x79c4f74a77858e 0x2dc08941e783c6 0x2ec60af88a4972f 0x210a5e4c0b91d95) (w 0x185c33d4ad995b2 0x14fc38e83708cf7 0x104c31784790666 0x2f246e38dbd1f06)) (q (w 0x2f2626182e28e3b 0xe125e5cdb50a8d 0x29ac5fdc05f1ae6 0xab43178413001e) (w 0xcee19984330676 0xe1400783e71331 0x22fc6a04415882a 0x133c25e8bfb082a)))) (q (q (q (w 0x2e2a219c3330676 0xcec25e843300ce 0x245c546433b8666 0x3d5c66082950642) (w 0x10ce6a681530cb2 0x21b43fe85151079 0x137448b88309333 0x266421981350a16)) (q (w 0x180c2fb85ff0aca 0x54c40b85790b22 0x353480e8cfd1bfa 0x117c38e833315ca) (w 0x10ce19d836107a2 0x1f7c2ffcbcd0701 0x137471a850b0272 0x180e7b488091ec2))) (q (q (w 0x1fdc7b085ff1c69 0x1c747b486030fe2 0x10cc1fe83d108be 0x10ce03d81530676) (w 0x20122ffc3330919 0x17fc12882950526 0x1ec0a983332082 0xda45e58433102e)) (q (w 0x1ff2149c33b0666 0x4e43ec44338b7a 0x10ce21980430fe2 0x2dbc29f81530179) (w 0x20541998591204a 0x10cc1e8850d0936 0xcec22f83fd0526 0x104c1c242938e3a)))))) (q (q (q (q (q (w 0x245c0c388328867 0x6943538153001e 0x12344228227134e 0xb8c43c83690666) (w 0xcec238845f0526 0x1ec6da8b6e8527 0xcec1b483330526 0x12f40588cec8527)) (q (w 0xf9c21983850526 0x17c340429387e2 0x42ba2dec00f06d3 0xda41b783c51e2a) (w 0x11c440543698b92 0x1afc63243c58676 0x13546264603844e 0xfc01e827a8d03))) (q (q (w 0x12c33446a786de 0x121c2aa89c68cd3 0x127c7998a1d11ee 0x36c450382d9094e) (w 0x3124ccc0d509ba 0xe9c2198ced122e 0x149476989c702a6 0x2b9619d845f0bc2)) (q (w 0x8bc0518f791675 0x281c24f84a70cb2 0x249e06289269677 0x31a42808d510785) (w 0x16ec57243c389be 0x2cec1e1856b11ea 0x3d5c14a89270146 0x281c24d84a7093e)))) (q (q (q (w 0x117c38e87f110da 0x164c2bc83c50676 0x26643f343c38b22 0xf0c2bc85e10e3a) (w 0x155444545bb878a 0x14547998a1d11ee 0x13742dd87fd01aa 0xf1438e85910786)) (q (w 0x54c48b8b6e8787 0xf0e19983c30a8e 0x409c372850115e9 0x354799826b0c3a) (w 0x14563118c4084d7 0x92e0a9824b00f5 0x16ee19d845f1011 0x67a493cbe10fcd))) (q (q (w 0x347c4028051044e 0x2054135817301f2 0x151c2bc89270fce 0xf142dd80430526) (w 0xccc38e833b08be 0x201434082de84d7 0x188c40a880f0496 0x9ac3f3807b0a42)) (q (w 0x41041e183c50e3a 0x92e2dd80430666 0x92e12583c3102d 0x245a135c4130829) (w 0x92c4e0807b02a6 0xf0e65d85468497 0x2022209c71d0fcd 0x15e430585a91c6a))))) (q (q (q (q (w 0x205c40a8227140e 0xf14149833b08be 0x16ee25e8384882b 0x105435f86031b4a) (w 0x305220ac2270936 0x105614984150b22 0x66410b898b06dd 0x66636d86110c0e)) (q (w 0x180e41e85ff1059 0x2532303cf5304e5 0x12f4303860b0b92 0x18c40cc860305da) (w 0x14fc67e85470c46 0x4104125829308e2 0x11dc20a84d10666 0x19e440a41998676))) (q (q (w 0x16ea303c49b0cae 0x181c29d8a890b7a 0x164c0b4824b0c06 0x134420a81990af2) (w 0x213a2ddc3330526 0x205c503886d1cae 0x117c30185bb0c86 0x104c19d849b0496)) (q (w 0x15e420a83c509a2 0x17a428445bb8332 0x17240358f1509aa 0x126c25e838506d2) (w 0x298c28443698c52 0x126c22f83691d4a 0x20f4828882c86d3 0x16ec6a689c106d2)))) (q (q (q (w 0x13440cc85790b26 0xccc8208413082a 0x92c1e282930676 0x10bc52e41998936) (w 0x92c401833b0332 0x92e12588028333 0x1a9a1b4c3332081 0x11c1b744158cd2)) (q (w 0x85c0c0805f03fa 0x105412081b30b96 0xbb432182930666 0x139a0fec24b06d2) (w 0x92c1b482ed0c86 0xcec22f81fd01e2 0x299c12741fd8e3a 0x270401288be86d3))) (q (q (w 0x17fc4d38842885f 0xdbc19f836910da 0x1644217818700be 0x270429f8153102e) (w 0x92c1e282930666 0xda619d845f03fa 0x3c20a82cb1e3d 0x92c149886d0162)) (q (w 0x2f401286310c46 0x117c0fe83c5102e 0x66419981530676 0x3b1a012c3690a76) (w 0x1a6c45e82cb0196 0x93c30b802509ba 0x205c0a983690496 0x2142012c3c503fa))))))))) (q (q (q (q (q (q (q (q (w 0x2f616590031e3e 0x123405e8415117d 0x151c2ca80c3102a 0x188c3188025204a) (w 0x117c19981fd06d2 0x92c1e282930676 0x29ac0b4826a804b 0x941fb8ced1382)) (q (w 0x2974012c1990666 0x204c01280c50496 0x3a012c33b08ee 0x2cc12c40bd8166) (w 0x6662e6860a82d3 0x2f20fec0b11b15 0x10205ece2d1196 0xccc238859d1c0e))) (q (q (w 0xd0452484468083 0x23da125c4db0b5a 0x16ac47b426b89ba 0x1a4c181429389ba) (w 0x112406a82da8677 0x271c04f840b0ec2 0x6ec60c8b2c813f 0x1d2c18484a7093e)) (q (w 0xa7c4d98cc10276 0x136440e41bb8cb2 0xda60ff808c8613 0x3f21e2ce070a1d) (w 0xb548094415826a 0x6de0db89de885f 0x260a246cfe11469 0x14fc2a0832302a6)))) (q (q (q (w 0x14ee2a2842a89cf 0x16ac4148ea91f2d 0x184c3b78ae08a7f 0x151661586990e6a) (w 0x164e5e881d91f2d 0xa0413681751781 0x5d44f745ad81a2 0xdc460417585b2)) (q (w 0xe24475403793de 0x35a418543898856 0x256435289f08b77 0x2b822dec3f10b2e) (w 0x8047a545bf8b7e 0x17a62d58b4e8b9b 0x3fd484b8f0b09f1 0x13e62bd8659143e))) (q (q (w 0x10aa29cc1c10a71 0x28541e245ff8cee 0xf1623284f10d66 0xf1a263c4c712ad) (w 0x180e1e287650f1e 0x11943d58763103d 0x2f6c4be83848c0f 0xfe440b84f10c23)) (q (w 0x19a636684650f56 0x205a340c08f1129 0x11943d586690c06 0x19a607a86cd04be) (w 0x2c43080430d01 0x21aa340c66910de 0x12da349ce21185e 0x202425bc53d0086))))) (q (q (q (q (w 0x19a633486810d26 0x1fbc23f81510749 0x25bc50b46818d9a 0x14f434080430fe2) (w 0x14f636682f709fa 0x1eac30183f90c21 0x1b343e3846509e2 0x184629e8b468c07)) (q (w 0x18440a88e2110ed 0x14f627e86030a7a 0x35ec6a582b70709 0x2c43084c30e3a) (w 0x1f1c0a8886f15be 0x19a429e87ff11fe 0x54636684fd04be 0x1b34232814b15bd))) (q (q (w 0x11943d583848a7b 0x52c3b146038d9a 0x1b3429e86030c23 0x2c2a334cb510a7b) (w 0x10741138e8f1de6 0x387c333832f0666 0x130c3668eff1276 0x2c2a20ec66908e2)) (q (w 0x52c7294681844e 0x19a423884c30d9a 0x11c42ce8b828d27 0xadc7038fc28b3b) (w 0xade23884c30d9a 0x1a1c59981f51609 0x89c34084fb0cce 0x167415b8e8f089e)))) (q (q (q (w 0x54434686cd0d26 0x107433484c30a7a 0xade021880882a3 0x97220ec0431025) (w 0x594007444f82ca 0x202425b86a089f7 0x14f601b8f84896f 0x34fa2cec0371d99)) (q (w 0x2e6c343466797fa 0x39cc4f746698d0a 0x2ae446d468185b2 0xb144a0852702be) (w 0x24e413942c58476 0x3afa342c23b0c86 0x33347c48f6f05aa 0x196450f85ab1b02))) (q (q (w 0x16d427183b28d0f 0x119409943b3875a 0x1a8616989508d27 0x1a9e06680d10dc5) (w 0x286c07c80311509 0xbf438f87290d4e 0xb640518e8a85fb 0x1ca663b882e8db7)) (q (w 0x1d86430800b10dd 0x20cc417802b1061 0x53e1a7814e8ec7 0x20c23c7c22f05f9) (w 0x15a3e3c15105c2 0x268a40fc0df0006 0x2f4461c486b80c6 0x1ddc1be833b04c2)))))) (q (q (q (q (q (w 0x196409e83db0612 0xaee2fc82ba8613 0x2f5219dc0bb089d 0xe8677f88e50742) (w 0xdb61cf839b06d9 0xc8243bc63117a5 0x96210cc6d50432 0x246a190c0ab047e)) (q (w 0x24dc64148bd8d96 0x18ee31d8652917f 0x115a465c0e9139d 0x13540924457926e) (w 0x94e129830a91b7 0x35aa475c143062d 0x244c48a800f136e 0x8f44d58143089e))) (q (q (w 0x84007444f97a6 0x113a010ccef0226 0x15c4003444f8572 0x113e05b844e91ef) (w 0x43220c8c23b0321 0x3fa440b46bb8d76 0x2b2c0d7880f0d76 0x2a4c40446bb9ab2)) (q (w 0x391a35dc6bb11ff 0x2022489cae319ae 0x11bc40a49159a0e 0x11be35d830b1012) (w 0x201c40a86c71a1d 0x11bc40346bb88de 0x356426e88fe88df 0x2b2c32786bb199a)))) (q (q (q (w 0x8e05c80228d77 0x11bc23d8985102d 0x3684007446f8d76 0x208c314831488f7) (w 0x26a41cd838509ee 0x1afc3108b2b166a 0x30412d439b8b86 0x9fe13f8c2a84b7)) (q (w 0xe1235dc5c71b2d 0x34476f482392a6 0x23fe07b80fd019a 0x2a6a48dc469123d) (w 0x185c53a8fd3076a 0x249e3448286923f 0x2ee249dc38d17d9 0x604161494d8b02))) (q (q (w 0x255e11d827312a3 0x256625084a91649 0x205c40a802b1366 0x11c41ce496f9016) (w 0x174e23885d2873b 0x3a4bec15f0349 0x2ec4fd406980d2 0x2ac321828c9307)) (q (w 0xbdc4c1800f01c2 0x27d2123c7e7048e 0x26e449c818702d6 0x190c11d827904ee) (w 0x280c0c086849273 0x204c0158807018a 0x1a1611d88091c42 0xf3a349c4f10d25))))) (q (q (q (q (w 0x4b203ec07d0baa 0xfb403e82c30092 0x1cc34984b91f8e 0x3ac076800f0182) (w 0x24e440585e70d0a 0x12609a82470276 0x202203ece031015 0x4b640380ed8056)) (q (w 0x91e09a80b720ad 0x41411d89d1001d 0x4d412380e501c2 0x424074812c820b) (w 0x4d4082811308ea 0x44c2408813016e 0x41609a80b7020a 0x1a4084ce011015))) (q (q (w 0x1a608280e501c2 0x4d405b8d530211 0x2d42034c069020a 0x25142a7800f125e) (w 0x41611d88151602 0x1bd2084c23b125d 0x227400780af0832 0x36a2057c02b1012)) (q (w 0x2bc075800f0182 0x4d417b82f5051e 0xa5401588090bce 0xb2c33884fd12de) (w 0x12403487e7020a 0x1cc00f8088815f 0x7dc0f680eb001e 0x25bc14a80af139e)))) (q (q (q (w 0x179c27e81350596 0xac40481090ce2 0x12403487e7020a 0x86c27c88108113) (w 0x203457c81f30ce6 0x2bc161889c815f 0x3c06089db00e6 0x22413c827301d6)) (q (w 0x8ec01588090212 0x1f9c08285e7026a 0x1ce024881700d2 0x31411d895717a5) (w 0x18e2044c073100e 0x224165889f09c2 0xa544d98f570726 0x3143d88bd31012))) (q (q (w 0x13f411d8073100e 0x1260248817020a 0x131406284710869 0x1924404802b100e) (w 0x1f6a024c0490c4a 0x1fca039c7d10276 0x1f2044c137027a 0x1f2024c0690092)) (q (w 0x23c409406980d2 0x1392024c0690092 0x2b440340699a32 0x2be31e89c2811f) (w 0x131a060c4030f71 0x199448241138d92 0x20c4021896683db 0x7de7f587ea83e7))))))) (q (q (q (q (q (q (w 0x2db210dc44f0fcd 0x2240394247850a 0x2262b68d4280e7 0xc2a147c64115ad) (w 0x113c54043cf9c1e 0x10d62388acc87db 0x24d223ac63f17ed 0x11941a5448189ee)) (q (w 0xb9e17582e68697 0xc2a263cc6d0615 0x8ec11c44f99d3e 0x18e65c2830a8bab) (w 0x3072342c0ad1a89 0x16dc2664693835e 0xc36186830a899b 0x95a0eec1dd0b25))) (q (q (w 0x15bc52142578b66 0x1bd632c874a8b27 0xeca179c2f3151d 0x15c459143b38682) (w 0x1ec628e893e8e97 0xdaa3dcc0cd01ed 0x150a3e8c4651c0e 0x11b482e489d80f6)) (q (w 0x24be2db8cf2920b 0x3432083c1070349 0x23e249ac1432006 0x2cdc13948f985d2) (w 0x17fc5bd49398c86 0x14d22ffc48d0a62 0x93c128861b0cee 0x24fe0c08abc8a6b)))) (q (q (q (w 0x251609b83ef160d 0x1824abcbcd141d 0x78c48f406197a2 0x8d6134826d046a) (w 0x14341d581d112bd 0x2bcc50384e883a3 0x25be0e88508923f 0x263409283b1013d)) (q (w 0x36c43d98e35143a 0x27e32c84dd1ad2 0xb4c7e98f0f0469 0x12dc17142358cb2) (w 0x3e400a824e8763 0x26160c4819e9307 0x262e0318ce1001d 0xcb24ccc61d2229))) (q (q (w 0x2ae24d4c427071e 0xfe44b049b780ce 0x1ce03980fc9383 0x4be0d0812f1bd9) (w 0x9724e3ce6f1671 0x2a245ae49db93ee 0x277e31e8ec704e2 0x1c324facac10ddd)) (q (w 0x129c26f84ff1052 0xc0ae44ff8cb2 0x1bc437680dd0e3e 0x93c82d8297053a) (w 0x99c1348179049a 0x129482840dd845e 0xd440c38ce682f3 0x11b4074810f1376))))) (q (q (q (q (w 0x310c4bf426980da 0x1044268845f1296 0x26ee3588caa9297 0x35437285531435) (w 0x10c3f745538c32 0x10c12346e58ffa 0xb224fdc43d0026 0x9c413b82cb0c62)) (q (w 0x191c0c481c30196 0xf0459083c88387 0x191460685210bae 0xe407c42c9869e) (w 0x27421d40338066 0x19c1c2800f092a 0xdc41f883e700be 0x253c693403986d6))) (q (q (w 0x32f425e8970813b 0x34fa1b5cba5013a 0x32f441143c181d2 0x46405343c98902) (w 0x4661658692814f 0xd4e1a9818b0ac9 0x115a1f8c1651551 0x95405d80ff0c66)) (q (w 0x371222bc9ab04ba 0x24a2240c0e5030e 0x9040974495869e 0x87410981710366) (w 0x4be0c481a30342 0x3a40a6818912f1 0x252461288b6829b 0x12f67958b4c8483)))) (q (q (q (w 0x5c2349c419126d 0x1340cf808d039a 0xff402c8229008e 0x6244c540478012) (w 0x9c44aa827680b3 0x5c60c481a2811b 0x3c10e80631349 0x18c43198243128e)) (q (w 0x73675684810312 0x22c21fec01d122d 0x73475681890ba2 0x38425d41cd8c7e) (w 0x12ee32186348903 0x67231ac08d0341 0x240a411c27318d6 0x21d2458c2d50b6e))) (q (q (w 0x21cc4868571004a 0x24a63208e4e916f 0x1a0c4cf83990d49 0x7b6332859703da) (w 0x190427a84bf1a41 0x2f6c4c08dc08d07 0x1a2c1cc8d828d4b 0xe6640289290b2e)) (q (w 0xd865a483611d35 0x13d466c84bf0d29 0x2f6c4028399070a 0xf42ca8eda8733) (w 0xe1427a8e9b19b2 0x17dc0068009126e 0xfc4be81b28013 0x18841c2400d8306)))))) (q (q (q (q (q (w 0x172c0c08938897f 0x40e0818f128b2f 0xc9c2c882ab0b41 0x6b414586688557) (w 0x34dc00741ad85e2 0x13e20c804f1f06 0x20ba145c4ef07d5 0xbc6420815105c2)) (q (w 0x246c708804f0359 0xe0c1de81f90cca 0x13c43b28e8d079a 0x22cc1e2845908ca) (w 0x6b65768d62809f 0x293a0fcc595132d 0x12e41c28c7b0b92 0xc9e2788d250992))) (q (q (w 0x2ca446787cd0b25 0xef60a58c508707 0x10da006c00d0339 0x381a1e6c2950936) (w 0x11c428b8513096a 0x2821f5c4350f82 0x2aec354834f0c5a 0x190427882e902f6)) (q (w 0x240c9819c8143 0x13c466c8223039e 0x172c6d28d11032a 0x261fc82270c1e) (w 0x58c03a821f03a9 0x2340b08b5c832b 0x384055828c811b 0x8ec4e8805c8157)))) (q (q (q (w 0x2b4c05d8b5c80bb 0x2ee32180ab051a 0x2bba0b0c9751081 0x1c41841cf82be) (w 0x27dc52e41d5905e 0x88e7a48814843f 0x1c3421ac3af119d 0x17ac7bf839312f6)) (q (w 0xb3416886ad0b52 0x122624484d50596 0x12d614f84a512dd 0x2ac08080ff00b9) (w 0x1763218a5d0176 0x32b405dc6ab14d1 0x222c4c980f71aa2 0x40611784b50ffa))) (q (q (w 0x40409d8f490ff9 0x74c4a888228203 0x409a264c07b0476 0x8040ec82670b1a) (w 0x1eec39f82d1060e 0x2cc45f1850d0756 0x8062528be70a12 0x2de410b800d1f19)) (q (w 0x1ec19080b715de 0x28bc5b2842a84cf 0x129428bca350a27 0xb765e282dc8b27) (w 0x87a25bc4b71029 0xb04188421f8212 0xba435a8665162e 0x165632088150623))))) (q (q (q (q (w 0x1686789808d0349 0xba447c85971579 0x40f22cbc6bf0fd6 0x1726360814b0572) (w 0x127c25386771389 0x17de0a189bc8b97 0x244a310c0071011 0x16f41c2466988da)) (q (w 0x19943588bdb0d06 0x1a0e13488028b7b 0x226c7a486a51079 0x1a5641688331d9e) (w 0x13dc1c2836d1185 0x4a45a4893708a6 0x3fc05480b5024e 0x122428540b588da))) (q (q (w 0x23048398ab107ba 0x199405a810f0196 0x4d423686410c96 0x204440a86690282) (w 0x203c3348135096a 0x202c341806d100a 0x3fe32085bc816b 0xdb61178e171241)) (q (w 0x88c4278489894a 0x1a0c111c5e101fe 0x299205ac80b016a 0x202c34180b50446) (w 0x17c41d489e0816b 0x30fc17c8b7112ca 0x2abc3578d3a8447 0x109c24e8f550446)))) (q (q (q (w 0x8cc2048ac1049a 0x2edc58e802f170e 0x264c07b80fd0d56 0x1f440787e71022) (w 0xea610590d28447 0x201421e868d0445 0x2cfa111c80b016a 0xe1434584f50b32)) (q (w 0x44843588bdb1302 0x1fac3fe85999376 0x126408e892a8b7b 0xe147cf84f5082e) (w 0x26ec3328bdb0936 0x2e1c40188151582 0x3dc07e8b1d005e 0x1f425a843d0b7a))) (q (q (w 0x126681890da823b 0x88c405811d1009 0x7424c411d816a 0x88e21284270946) (w 0x29947a485991029 0x1a9442744998d2a 0x126448080970b26 0x2fc208ec11d1016)) (q (w 0x14746488bf31cea 0x221a24cc22f21b6 0x1aac39c84990f86 0x3345bf871f0de6) (w 0x3f407b86a7005e 0x1f9c09d8d511326 0x126407f81008933 0x7fc81b83068203)))))))) (q (q (q (q (q (q (q (w 0xbc06681a50dde 0x3dc355815300a2 0x4ec6a8891701fa 0x3d2407f87fc8933) (w 0x3fe24c81010f7e 0x39d41da843502b9 0x1bcc5188d6d0e3e 0xbc06688ff0d4e)) (q (w 0x6f407e80f71aa2 0x2012080c8ab122e 0x235c07b40ff81fe 0x47407f880a886b) (w 0x1acc02740b5816a 0x3fe26583c4809f 0x12a40df853120c5 0x42545a1825116f6))) (q (q (w 0x3fc40a829f1452 0x4761f28fc681ff 0x2d20dfc6bd064d 0x2d6403880501fe) (w 0x21d44348f490615 0xc9e7a4888a81ff 0x15c44398247848e 0x16fa07fc62101fe)) (q (w 0xe444f043c58f8a 0xc3412981791132 0x2d0c404830b080a 0x205454f886482f3) (w 0x5e414a829f0616 0x188440582470ade 0x3baa07fc0b501fe 0x5e623f814500da)))) (q (q (q (w 0x201405a80ed01fd 0x3fe2cf8194816b 0x30fa05ac0b5100d 0x656456824d06be) (w 0x7c40fa8a2d179d 0x67c03b80ff0366 0x7c6035866500f6 0x14743d883451bf5)) (q (w 0x2d4162880283eb 0x5043ea4247902a 0x20cc394850d07ba 0xf02129c1350ce2) (w 0x246412981091192 0xeac1c4425388da 0xe465de835f98da 0x20cc39484998276))) (q (q (w 0x276a25ac6710fd6 0x744684829502be 0x8ec252850909aa 0x12d4084880b0092) (w 0x91c33886e104a6 0x91e2f080b50c96 0x94e44782c51071 0xe1427a8ad50319)) (q (w 0x1ac452681ed0a46 0x20540c6c64117b6 0x91e12380b504a6 0x39c07184fb215d) (w 0x94c05b810e84a7 0x132e036846d096b 0x1fac0fb813b06bd 0x19c441987290996))))) (q (q (q (q (w 0xf043c9802683ef 0x1904036846d00ba 0xeac1c487e6804f 0x124252850d0a12) (w 0xd7e0af899080bb 0x7dc013805d1015 0x17640280b5048e 0x202c71890731231)) (q (w 0x7de05a88150cca 0x91e835832911fd 0xca607e801511fd 0xb1c07f90dd03e1) (w 0xe1427b80c081ff 0x32c00b8e9b084e 0x3f407b88ff06a2 0x1dc07f8b7913ee))) (q (q (w 0x1f43f3880d00f6 0x199471886410fa6 0x1f9c194824680ef 0x38c40fb807700fa) (w 0x205402e80b50cca 0x30600b906a80ef 0x1de40780771015 0x3fe25290771231)) (q (w 0x14341d58d190e19 0x1f0c5db85091902 0x3fc03e84a517ce 0x748258ce481ff) (w 0x202a0f8c51d1ce2 0x17405a807701fe 0x20540c6881080ef 0x4d414a8d3c81ff)))) (q (q (q (w 0x11b448c8457034a 0x346461941f780da 0x14345f18a2f0756 0x44409a8b310a12) (w 0x97c036846d04a6 0x129424c87e7094a 0x114c34988c6848f 0x1b423682530676)) (q (w 0x1cfc3b883c48653 0x1fdc28e8b71115e 0xeac0e882950652 0x14242868be309aa) (w 0x1a342528be7000e 0x94c08841d184be 0x4d403e806d08da 0x446123825f03a2))) (q (q (w 0x91c088813b1169 0x1dc40580ff094a 0x230a02ec05d016a 0x127427483b51766) (w 0xc9474c40778936 0x44626587ec81ff 0x176310805d1009 0x13e02782c5078d)) (q (w 0x74627e89731231 0x5241b984b90a99 0x11941fd806b0266 0x5260e887e68267) (w 0x2c0c1f285db0a29 0x1904139818109e2 0x52402e41d18476 0x31ac0d24149816a)))))) (q (q (q (q (q (w 0x59403381d303a2 0x128433b838a83a3 0x420434f85f2848f 0xc8c21542539e9e) (w 0x16bc12942c58a8e 0x91c16285790bda 0x1f5415082990416 0x178410f8133061e)) (q (w 0x744007421f80f6 0x119427881091df6 0x74410f883683a3 0x74640a85e109e2) (w 0x97478a8b1b0585 0x8ec4fb816b1612 0xca6335867e843f 0xec2ac430f861e))) (q (q (w 0xc3c1508f550aae 0x32a428e8f4f1fea 0x178441b88351426 0x3c0b2821e8077) (w 0x74401d81091df6 0x11942788641102a 0x7462bc82c48077 0xfbc14c824704a6)) (q (w 0x1f0c3e990bd0416 0x1ec099880f0bce 0x1f4c2bd8328843f 0x119427890bd101a) (w 0x15ec0f88bee848f 0x91c14c880f101a 0x52401d8815043e 0x1742f0804f09e2)))) (q (q (q (w 0x204201dc805016a 0xee02e803b037e 0x2762027c145172d 0x22742a0833106ce) (w 0xec310405d80f6 0x25c32081f68077 0x2d401d848500f6 0x5264c4803a812f)) (q (w 0x25e01d80970f7d 0x1b423680270969 0x1fac03e820083e3 0x3a242b784c903ef) (w 0xec0f887f30fee 0x63440a81490c82 0x44204bc0b5012e 0x2d404b87ed004e))) (q (q (w 0x1f4100880a804f 0x14b4624409781ea 0x1fa41d584e9123e 0x243409d84a50a12) (w 0x200c04b85251952 0x25e21e868d102a 0x63404b84c90ce5 0xec0a48a650c82)) (q (w 0x2a92013c027016a 0x201204bc4a514be 0x6fc5324027804e 0x42ba013c0270076) (w 0x1b457781a10306 0xa142b888688223 0x29fc43341498016 0x21a20dfc873031b))))) (q (q (q (q (w 0x1efc0df85711f9e 0x121403d889b0222 0x6fc32184c8837f 0xc8c1e141bf890a) (w 0x6fc40a41f194c2 0x9c01d80b50292 0x87e2b78864837f 0x91e0058285149a)) (q (w 0x149413381f70fe5 0x87c43341f78bc2 0x20c210fc90d06aa 0x802129c83314fe) (w 0x3f3c43142018276 0x14940fb82530402 0x26e20fbc5e1043e 0x73e32189cf039e))) (q (q (w 0x3c0b28e2315dd 0x1b40e780e501c2 0x3841c88e8881c3 0x124264890d094a) (w 0x91c40a81f70c86 0x6fc013803b016a 0x201c01380ed100a 0x11fc036804e804f)) (q (w 0x2d6137819a8077 0x1360d0804d215d 0x50c2fb899d1bb1 0x9c070c46d00da) (w 0x39640888f71012 0x3844338a65000d 0x145a070c02701ca 0x2b6a072c83d0e52)))) (q (q (q (w 0x3960728c9f1302 0x1f9c08081390fa5 0x327c1478d928203 0x245a0cdc6b50cca) (w 0x66c40a84a50a26 0x6fe405802701ca 0x24a0e7c6b514e5 0x1d4269838500d6)) (q (w 0xc7445282e505d6 0xb0435a8225028e 0x204435a828f0202 0x295440a4075890a) (w 0x1fd2049c811101a 0x24a080c7fd14aa 0x200c405880f00ea 0x1d60708027037e))) (q (q (w 0x63406440e18c42 0x204407085710292 0x23dc43140e180ea 0x1d4070814790e6) (w 0x52c1a540759022 0x1d4360802b1012 0x8740834075804e 0x2d4c1e08f13011a)) (q (w 0x1b4240846d01d2 0x12ec6ba408d8c86 0x151c0b98caf02c6 0x3d542bc85590aae) (w 0x18642038a3b0cf2 0xa6c15183230c2a 0x97c04b842b154a 0x1f7a04bc595094a))))))) (q (q (q (q (q (w 0x398451882950cea 0x1f9c04b888b094a 0x25e0cd82e91022 0x1ac33a893f0345) (w 0x25c40540e1844a 0x25e0138075011a 0x3243ef84a51461 0x15c4174819b01c2)) (q (w 0x21cc04687bf1022 0x9c40880970ae2 0x19d43ee408d80ea 0x28bc51882950bfe) (w 0xba42ca84a51cc2 0x25e32183110202 0x1a3c1248af70841 0x15ec7388bef0dd6))) (q (q (w 0x21cc43c88710a3a 0x9a43218311012e 0x1d40138811011a 0x5ec1a480a0811b) (w 0x1d4013808d0d82 0x219a046c62100eb 0x51c046857106aa 0x1d407680751022)) (q (w 0x23677f81ce80eb 0xcc449b8bab1049 0x2274581805d0c66 0xae44ee893104aa) (w 0x1d4046809780f6 0x4a4241408d804e 0xe844728eff0576 0x28632086b50cca)))) (q (q (q (w 0x32625289af0dd5 0x3860af88a50ce9 0x23405080931015 0x1d42e4802700ea) (w 0x35e440a408d804e 0x2ef428680938572 0x1fc43ec813907ba 0x13b44c4844f000e)) (q (w 0x2340a3807500f6 0x23407680271022 0x1d4242862080eb 0x3da03ac807011a) (w 0x3f2046c24d045a 0x3522050c0f721d6 0x22ac48b88ad0546 0x89c5b387e6820f))) (q (q (w 0x4a601380750d7e 0x6940ce805f0325 0xe620a3c22705ce 0x20520a4c6bf05ee) (w 0x202c2f081490912 0x52601380751006 0x20241aa8fcf0ec5 0x1682094c1290292)) (q (w 0x190c036848101d2 0x52612f82270b2e 0xa40e5810320b9 0x23840368481034a) (w 0x89c35f82e9063e 0xf440fc8c4c8207 0x1afc2638bbd09aa 0x1c0818e890fe6))))) (q (q (q (w 0x524404835b102a 0x23e472788e11b4a 0xba418f81350c86 0x4a403a82270d7e) (w 0xa5409a808d004e 0x4a417488f9063e 0x9c03a86bf044e 0x3b42c48008811b)) (q (w 0x1d435f85e1011a 0x51a004c807004e 0x1afc11383191762 0x2415c85e1055e) (w 0x1432004c02700ea 0x192c5db850b00ee 0x159c1ac807e804f 0x2962022c0450ac6))) (q (q (w 0xcdc23d40759e92 0xa940c5834f120a 0x105c4f58ca480ef 0x279c4e983850366) (w 0xa940c2818b0a42 0x1b423683c880ff 0x40e3f3808d869e 0x1ce028806b00e5)) (q (w 0xbec094c4350e71 0x6840b989ef05a2 0x245c0de815300e6 0x40c4c988031156) (w 0x73811a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,66527433515093),(4,140203169316985),(5,16979255381),(6,837766298721116212),(9,1139537709519003701),(15,103363288014900),(16,7969736621752241520786),(17,15101239449),(18,16175112405),(19,189339001115800634288844430526396122253256653701513248),(20,108312969494662),(21,123703179010133),(25,4764934151),(27,34088551882759),(28,72846008852532913025613975),(29,15100747828),(32,125909182619700),(33,139102516093015),(34,9076838540038266011791),(35,72846193319936262564536373),(36,100609676443681),(38,1035937327917334664),(39,1013428673682931764),(44,8523364136589280223366),(46,9298240002969432694836),(48,38387896282753508818911248),(50,972865490711134341),(52,12913153249393488076878),(57,77077544405119189945688117),(58,963823652276019253),(59,127008962699417),(60,1216014784571498502),(61,15369281588),(62,123155503390753),(63,9335160513814328959182),(65,5476443726140886613743508215889926),(68,508963389520404559),(69,16711688304),(70,140203236450457),(71,15101255764),(72,4685941425712012869679),(73,1148524016173817908),(74,85233956170207278378991634),(75,77078319240435578581819444),(78,118761551675525),(79,314474553042879639991171342361),(80,1842020078498029585),(81,572025875844210733),(82,1031432077814431796),(83,945858736152543379),(85,9076662876009137332276),(86,15101255893),(87,16711852215),(89,117107988783156),(90,7047507517102942773384),(91,10268876852),(93,140207136325408345824607949597817002188804),(94,1031442526463115316),(95,1040432131183263807),(96,3837386693620959092741),(98,14295408692),(99,117107988668468),(100,1026889442101305429),(107,21104030014089462360109902238228889646),(108,797206957395509303),(109,1144053406526529648),(110,2089335803178282607419073229078552),(112,9408708775685120991284),(114,42373787569821726763751948435950321717),(118,123709420413013),(120,963853893275656326),(121,8302016736649012117639),(127,4169432590551519764557),(128,76170739035628521839566872),(130,12281937972),(131,4612136408630251864068),(132,118209782014004),(133,8412710711890688999622),(136,1035927980860448820),(137,1139543211977056444),(139,145691330953243),(140,631425591586592153365460287551),(141,1126021967399051411),(142,123709890945207),(143,9445872500154973216928),(144,16979533911),(145,72543961761470703555387444),(146,69825297080375),(148,17531453764976303055044633),(150,123709421158521),(151,8523422688884007436341),(152,1139535514053419196),(153,123709958054033),(166,127008022913177),(167,1148544913673740498),(168,139103321989175),(171,4612194981816908029997),(175,11611185204),(176,7896161332229927927872),(178,11074052148),(179,1085494519159070935),(180,959364588171845684),(181,11610923060),(182,1031430429486719028),(183,1031427678694064180),(184,127005875372168),(186,571987392802971655),(188,15100993689),(191,140754200477909),(199,9408879927316113047702),(200,1040432129505288244),(202,2555893126505803441505386650574892),(203,1139543209829449916),(204,8892393607403165581487),(211,14905541230836763238432),(213,220455974060076),(214,9445872508951535780004),(215,2040039),(216,14646994047942407692292),(219,270246217769164845),(221,4686035998006323879961),(225,1040432127760121943),(226,2576118579078961000193125115068422),(230,1148544911525994649),(232,1031414481936941141),(233,125906699345972),(234,7896161326732369788982),(238,572014334193311791),(240,30239925592079),(243,61026586763311),(244,38387453335714109019439118),(246,77380661434359820882386996),(247,1031441424602669108),(248,8449347444823514849340),(249,1139528365683712054),(250,443777058048177936718159668127330583445529),(253,2576175538829833489089161882615852),(254,125908578640019),(259,1139536058171293783),(266,563017030140862524),(268,8892344059559652221088),(269,12952436760),(273,247617327444517533175064707109),(277,959382179283705925),(282,314474553042879642188718202902),(284,9076667379610442629286),(285,12282388532),(286,12550823988),(287,12013690932),(288,534855082268683806469490794558),(290,9150598488138068787264),(293,4169432591650964299855),(298,103366039732276),(299,38388006967750691788636218),(300,97867541938228),(301,846774597487468596),(302,103365100077108),(304,1842040971433844782),(305,14905541237437054328885),(307,132506520330292),(308,14429905049),(309,572017632325853206),(312,104465886920854),(316,1107989974219931700),(319,69826370838587),(320,33539064520726),(321,38387859344250806676676633),(322,1139537163924217958),(323,572024230469156911),(324,8855464081656862548032),(325,77380144799410672119767247),(326,9076662876008936013876),(328,139102718173317),(329,4685981958111478079510),(338,127008962699430),(340,4575067281746565644332),(341,9445872508951670333633),(342,120960776315027),(343,106115153920052),(344,12685107252),(345,139100906020916),(346,31435797993665150559920133),(347,139102583955577),(348,12953559092),(350,1148557006153900205),(351,7821982504282990583861),(353,12685000756),(354,1062975417147424853),(355,16980090932),(356,76775645023141755679858834),(366,38083524784860919811653676),(367,20937876489857849469331680205572841497),(368,139103321989303),(369,1139533865389334624),(374,140200551833772),(376,1139534415010627648),(377,628937015646912955181301923987),(382,30831297996714905784492036),(384,563017027993190445),(386,53330676228104),(388,4686035998007196393489),(389,8322211925),(390,6107619413),(393,1085494518219399334),(394,9408965510005369061569),(400,90170222338100),(403,76170812597416038410756149),(410,1040449725718372535),(413,103364361756724),(425,15973802119),(426,6510272597),(427,76775202080543825650565174),(430,8117526774614909821076),(431,132502762094644),(432,1148538315932835990),(433,1139536064412590180),(434,15503515702),(436,7674498634683864121393),(437,1148538315999994069),(438,4612190472168892981301),(446,224306412503116),(448,314474553005990655443782287404),(449,20937795382504471522075606384950853676),(452,3394583760066339667993),(459,8523377665533124206727),(461,1148550411634532545),(462,15101239429),(464,1148557006959288372),(465,459414994439020569),(466,9445881522747592081568),(468,4169459613798484156433),(470,69827377635407),(472,139102583201888),(473,572025879065714767),(477,125908847091925),(478,9445746381771072995502),(479,8855446084306689687696),(486,121508719140917),(487,572010484829167648),(493,563003284902903825),(498,123709488226487),(501,1153061707440627872),(502,7785350241959946649652),(504,959367336212602932),(506,9335137992517187469517),(507,1022438075987951764),(510,37936842579973),(511,1112515566226948150),(512,436899747228942415),(519,14757800630218742456338),(521,15369674776),(522,10804731912),(525,20605326119329653072569700807524859948),(526,139104865656919),(529,3542202751401538994252),(535,572019281391788079),(536,8449586183988720205876),(537,117112150016204),(538,1787959292192882713),(539,50583239622709),(540,125908847075475),(544,463922444504342535),(545,51682885181459),(549,9445746397716005191744),(551,12953264180),(554,8523395679932775022742),(556,1139534415615680711),(560,118761551667353),(565,4686035980413466746912),(567,16711688345),(570,9445881522747994726607),(577,5192923331761425220952177470046368),(578,1080990369707925609),(579,69827377619015),(582,563009882509713444),(584,468430991934496847),(586,8523368657785120546952),(587,3557064723),(598,1567320846489067604),(600,307038449625372706996845379616),(601,127008761110663),(603,15101247612),(606,7969952807179208827016),(607,9445881514500583702732),(608,123709353992340),(611,436900846740611104),(614,4685941425715099918383),(627,1062975421308117045),(628,4649007398023202455628),(630,12953354385),(633,468430990793498671),(636,67076048461901),(639,21104030014091880470053096371689832492),(652,77380587521266241588805792),(655,10773348928149529075716),(659,103366039478324),(666,4612154448320213196836),(668,468429891147636781),(669,8449626689442029469781),(670,252558508504491642501588156455),(671,4685981958661636489263),(674,2576138397908276654113774499119148),(677,4685981937217938071569),(679,16980287540),(681,3800475183379724541977),(687,490947890895298597),(688,76775866424604137023455430),(690,130857387475110),(692,17114800369),(693,314474552378742799696000426028),(699,16711950400),(703,4686017992406457950253),(707,4686036001857030864941),(708,123708011634800),(709,37480832969673354212917292),(710,33853944789822183766851600),(717,9371959417022582866041),(718,252558508393802167011315433476),(723,1135037413527888044),(726,158475065629483205501621837831),(733,4685909891720541642807),(738,141303956250748),(741,20771479603947184743181294286099922988),(742,3578961118363446878225),(745,15101239443),(746,9076667379610039926836),(747,9372026984762030350542),(751,140750441865361),(755,79169199546393),(756,2576145825548512420449066393706528),(762,9335178533711067709628),(763,972883632652877957),(764,9408979023553701093428),(765,138542827626549),(766,130857387352164),(768,16711950462),(769,9335065929424517562561),(770,4685909891720541642777),(771,1153060607929016480),(774,1153060608063275196),(776,1153045214095073473),(789,76473450461721297935818940),(794,1107986124788383880),(796,4685981957011966451797),(797,16711876823),(806,8449622217735689380000),(807,2039910),(808,17181909207),(814,38388006931717495716503634),(817,391859901187940405),(819,972894627769270324),(822,55531981676597),(825,126459139006569),(826,106115624304785),(829,68726724984883),(832,572024226576769071),(833,14429659190),(834,9335137992516717559984),(835,38388006967746843095261249),(836,572025328839942191),(840,1157557610485874752),(848,4686036000755102965813),(849,9372026980363983839438),(851,1751930493294796804),(853,35737685041184),(860,140204444664033),(861,1085494518219137190),(877,14905541237433698803765),(881,213856219611140),(882,5608368711287790272536),(883,216055242866692),(884,218254266122244),(886,213858904293420),(887,222652312633348),(888,3318039),(889,224851335888900),(890,572025876515356719),(892,38387859393793699971702821),(893,3252489),(894,3318025),(895,8486515684436188381248),(896,3219725),(897,3318029),(898,3318031),(900,3252503),(901,1108009217821393103),(902,3320765255823988736044),(903,3350807),(904,47830903496723),(905,3219739),(906,3318043),(907,572017630178107414),(909,3318049),(910,15369674905),(912,3219749),(913,3252517),(915,1107991623890296884),(918,3252519),(919,3285287),(921,3350823),(922,216057927548972),(923,14646976032994075500562),(924,217707194990636),(925,9408924972109620846768),(926,222105241501740),(927,224854020571180),(931,3285297),(933,55313042265361691200700503),(934,213861052039244),(935,544994935452770372),(936,220458121805900),(940,15089995133836673368108),(942,1013429777422925957),(943,68725651234869),(944,1144053407936053374),(947,8523409190731657035909),(948,3252549),(949,3318085),(952,3252551),(953,3318087),(955,222657145061452),(956,14942268070955837972498),(957,217709342736460),(958,14647120165776485146642),(959,218259904036963),(960,224307217989731),(963,135800693096500),(964,3318097),(966,216060880781411),(967,3763586181239612317700),(968,3219821),(971,139100905013300),(972,3318109),(976,3318111),(977,968374536339898420),(979,3252585),(980,15053106176229332672544),(981,9445872500154771898583),(982,2213848004917117108228),(983,972894628239057032),(984,4464575992126815543303),(985,572025878663061551),(986,127008761233591),(987,3285357),(988,30238717452307),(992,140202833862860),(995,1139534415145738326),(996,1153045214095073305),(997,563012082338471996),(999,9408924968812025708757),(1000,1013429777355817156),(1008,9150233644883486449689),(1010,3320792278522472734724),(1012,4612122914325856264217),(1024,55531041890309),(1036,27203708975713964955967520),(1037,572019281593229374),(1038,563003286044237856),(1039,688374454119849186072822095878),(1040,129757741752484),(1041,9076649365211933098148),(1042,9408812373322709434566),(1043,53332421566486),(1044,4686022496006152257583),(1045,38388006873149258003284014),(1077,100615582834825),(1083,124807187431476),(1100,463924093772251215),(1101,8855473083358559150134),(1102,125909249589300),(1103,69827377741886),(1104,51682885672982),(1105,563009333223923780),(1106,140200686117036),(1107,69825297276990),(1108,314474552415622775944287592494),(1109,4026982453),(1110,8389091381),(1112,572025879065534511),(1115,8486511197329034125408),(1116,314470925970241356379577516064),(1117,38387195238944507204976679),(1118,1139543209829204020),(1119,68916741679864183400759428),(1120,34088551882774),(1121,626472622134718654160500687036),(1122,6174728277),(1125,9076766458802043297844),(1126,76171182104325591295041700),(1128,562985691106353184),(1129,119305065365528),(1130,4169459613796068098093),(1132,990910129817182260),(1133,122604069806135),(1134,15053106167432971141196),(1135,3542202753600629358668),(1137,1148557009375428796),(1138,1148557007965921332),(1139,1157565304919687264),(1140,140204713124056),(1141,869299194305052825),(1142,977386682524008512),(1143,8338793068526037368886),(1144,1085494518219284663),(1145,1040450275608510614),(1146,69827377872990),(1147,544997684231725141),(1149,314474553042857115393817223212),(1150,14352138882237063446572),(1152,8486529200182671515712),(1153,69827377872958),(1155,572024229194113079),(1156,572025878461554743),(1157,1148557008301686972),(1159,10805780544),(1160,972861642218995776),(1162,2039894),(1163,3691421732),(1164,118208238657588),(1166,139104395993241),(1169,37783101322570959925256240),(1170,572013781216280623),(1171,4686031508153813434415),(1174,136904298913985),(1175,4686022491058282971183),(1176,12617670708),(1177,117110606028852),(1178,7121267467952397320345),(1179,118210855846020),(1181,314473948469262345536983933006),(1182,990910129816936500),(1183,106115557154983),(1184,103366375276596),(1185,680113367083835445),(1186,122106193817057960447385617),(1187,77077544414123640489361580),(1189,139102651064503),(1190,38388006967746843095203917),(1191,14832804046),(1193,118761014739080),(1195,314474551271816547086895587374),(1196,38388006891179600975142974),(1197,118761551667347),(1198,8855464059666629992472),(1199,309514329667076999896604573728),(1200,1040455223410819208),(1201,1139542655241158743),(1203,1139528367697477686),(1204,968391031027605556),(1205,38388007003780587782316085),(1206,9297843613625530097688),(1211,69825498669118),(1213,37480722248663321169739820),(1215,990910679572717702),(1216,16980353230),(1217,238718269719232517),(1218,1040432131049029768),(1219,1153060604707446836),(1222,563017030140936269),(1223,8523287566048020906046),(1225,4362559541),(1226,1153054008711561376),(1228,3689731649850717552644),(1229,4169459613798752854093),(1230,118207768879236),(1231,139100905914420),(1232,14429716633),(1233,100615582834820),(1235,132504104517768),(1236,11953940570859522113540),(1237,103364361871412),(1238,118761551667348),(1240,118761216049161),(1241,69827377725500),(1242,571992890495352870),(1243,118209782145161),(1247,37783101295547713162223684),(1248,1085494518890553480),(1249,16712122581),(1251,4464575992127285305351),(1252,77077913344508664361976012),(1253,4685909891719199383577),(1254,117110941712436),(1258,68723436609589),(1259,15906218120),(1261,103365099962420),(1262,124807187562548),(1263,75567051163834217292546180),(1264,3689754181594427990020),(1265,131404458352765),(1266,124805576818740),(1268,571992890495336480),(1270,37479061866044756433608726),(1271,34088551882790),(1272,16980091054),(1273,17181909175),(1274,1824008432324231172),(1275,10000318516),(1276,279807698175818434919547650064),(1277,9334737114967692730421),(1278,77380587620358628872519732),(1279,4685981960860726591535),(1280,100617327837351),(1281,117109935161396),(1282,1085486271747956872),(1283,69827377856604),(1284,571992890495377446),(1285,4685972942113311342617),(1286,120960709206068),(1287,2361467000100808409132),(1288,38085258954455229361668140),(1289,8855464076159572877366),(1290,1148557008301678808),(1292,140204578291884),(1293,30240126844950),(1294,4685909891719534927897),(1295,563017031214440493),(1296,508960090515308561),(1297,97868145918004),(1298,8449626689443103457372),(1299,68723839262773),(1300,68725651284021),(1301,4686035998007666155573),(1303,68726725288021),(1304,508960090381033489),(1305,4132561619850535206916),(1306,50583239565348),(1307,1148550409083945012),(1308,10133700633),(1309,68727664648261),(1310,8523364151436378431641),(1311,572019281996062758),(1312,887312490618208308),(1314,486445941139087365),(1315,4058752127208774164559),(1317,117106310848599),(1318,1148557009375502388),(1320,8254881845),(1321,459410047710519335),(1322,563012082607071317),(1323,562985691710398512),(1324,14362312789),(1325,141303956250688),(1326,125906363514932),(1334,135802303709236),(1335,139104933036225),(1336,140754468692020),(1338,69825297104947),(1339,139100167544884),(1340,7969961801733610037300),(1341,8522967772538641825847),(1342,572025879736918108),(1345,314470925601283958557255327788),(1347,68725651243061),(1349,572010485164728352),(1350,1040437078246555702),(1352,136905708183705),(1354,17181909145),(1355,135802303840308),(1356,572024230469492830),(1358,563017031214342189),(1360,84122438541446),(1361,8523368657784918974599),(1362,68725986992210),(1363,1153058410315129045),(1365,139100503089204),(1366,8523395679381877866535),(1367,508960088569397265),(1369,127008694296791),(1370,9076770979995400183955),(1371,972895730301067411),(1372,118209782145156),(1375,495453140528439334),(1376,6174711827),(1377,1153045212618424494),(1378,314474552673922236670552981580),(1379,44734867556757390949580852),(1380,1144046262788087982),(1383,9445872508951536083121),(1384,314470321470447071964445335577),(1388,66801047699544089108652085),(1390,3320801285721727492102),(1391,9445872500154570481824),(1392,98531513050719486512644174),(1395,423386197420032007),(1396,105011884302430),(1397,4612194982366663966756),(1399,95668518723636),(1400,139099228020788),(1401,68726725288027),(1405,571995401465826033167269027893),(1406,9445872513900143747260),(1407,8855473099851636269140),(1408,16979746868),(1414,16711950529),(1415,9408852906269715513494),(1416,76775645023129110087983270),(1417,69827377741871),(1418,127006882062515),(1420,990910679573217332),(1422,46732801024005),(1423,116556286443604),(1425,55313042229327946379411543),(1426,38388006891177951707627582),(1427,1787959290313637892),(1428,544992186539229222),(1431,9445881510650816422063),(1432,563003285440143392),(1436,21442154643463),(1438,8892371098751481217159),(1440,16712081633),(1441,46733271146501),(1442,4686036006805437251688),(1445,2231322579063310909998977780138028),(1448,16980295892),(1450,1121517267790217412),(1451,8855464076159304409142),(1452,9298240002412830990441),(1453,549493036447866899),(1455,9408924968811891458255),(1456,123709286195287),(1457,139102718173331),(1460,9298240002969432629444),(1461,104465886683271),(1464,3837386693622905561120),(1465,9372080965826292457557),(1466,9371513496330056687701),(1467,274853519207739438184538759212),(1468,102815344263220),(1469,46733808074805),(1470,127008962683013),(1471,1787959290313760772),(1472,1837530776884428881),(1475,3173083187703512612868),(1476,37480722248671019093557292),(1478,609131789255725618004038811783),(1479,34088551653395),(1480,117110941868084),(1481,53332421550148),(1482,572010485097603104),(1484,106115690905654),(1486,59927746158624),(1487,391851654649405465),(1488,59927410679853),(1489,4575080794195117850668),(1490,140202162692303),(1491,120411020501140),(1492,4686036006805437218917),(1494,572019281996062790),(1495,69822679752751),(1498,38083524775852071021019158),(1501,12953329680),(1502,563003285440167968),(1503,572025879736918076),(1504,2361457992901419450412),(1505,37783101295547713162223652),(1507,4648867771589467684908),(1508,9335047914476721348704),(1510,69827377405997),(1512,69827176046639),(1513,103366039601204),(1515,4132476041012858945552),(1516,1040453574210543826),(1517,1148557009375387855),(1518,4685968442362645880865),(1519,10773348928149529133060),(1522,563007134804648013),(1523,68725651284027),(1524,563007134804615245),(1525,468430992672219143),(1529,3837386691975785865248),(1530,1139528367697559616),(1532,486445941273698372),(1534,117108257234996),(1535,990910679573217433),(1536,468429892825489444),(1537,787368252881775604444546121774),(1538,33853944789819433645621292),(1539,139104932995287),(1540,3557171245),(1541,98834371735454046510235724),(1542,130857387729111),(1543,1148550411634622679),(1544,468430992873545735),(1547,572024229395554336),(1548,572025876515348512),(1549,4501496501875354517541),(1551,127008023158934),(1553,436884902144081945),(1556,572024229395554366),(1558,77380661434357071432392917),(1561,33853944789827131569438764),(1562,38387453493360987906490416),(1566,1148557008704340161),(1567,4648863265240792809516),(1569,972895731106373767),(1573,1040401339421220918),(1577,127008492937429),(1578,118760544960647),(1579,8522967767039607234585),(1580,4685756755037546512428),(1581,77378373691230085932556313),(1582,1040450275608494216),(1583,16175022289),(1587,1824027674583752780),(1588,1783495277937418316),(1589,12819341489),(1590,563003286044188704),(1591,436895898266763281),(1597,119861197504711),(1598,3984965149814424215629),(1601,8412688191692588777604),(1607,9445818460257039810735),(1608,3837386691972967055367),(1609,8523395679932774531204),(1612,140204444623064),(1616,549493036985049138),(1617,8522967772538641850423),(1620,68726255427661),(1622,463906499438460975),(1623,2619698896935045136423),(1624,2089231806845254059076751080964100),(1625,468430992672694351),(1627,436884902009765913),(1628,1107989974220161199),(1630,1148538315999994054),(1631,55531511914501),(1634,17181909205),(1638,572025879736934494),(1639,139104932864215),(1640,140204444491992),(1646,9445872513900143747292),(1648,118209782268051),(1652,4169450606599229415441),(1653,14295408774),(1658,9335178527112722612397),(1660,69825095983126),(1661,314474552378742799696000426038),(1664,572019281391935567),(1665,1842020078028251140),(1667,2040023),(1673,508966138433806372),(1674,563003285842878496),(1675,9445818456959444770976),(1676,6376087637),(1679,53330676228118),(1682,9445818456959444811991),(1683,120960776315013),(1684,51682885427219),(1685,7933050311282242281606),(1686,140203236540623),(1687,1157564208629399648),(1690,130857387704535),(1700,3689610048812018343940),(1703,9076770979996205965462),(1704,247727118711201797),(1707,4612122903329531928601),(1709,1459212463857246217),(1710,88859885128365020432351286),(1712,136905372737751),(1713,1139543212245663908),(1714,968361891083763860),(1716,4686035998007800373303),(1718,508960090515251217),(1719,1139529467276443801),(1720,139102651064473),(1723,1108016365720846471),(1728,572025879736934462),(1734,117108257235078),(1735,571992890830938160),(1736,118761216065689),(1739,130857387614374),(1740,571992890495377430),(1741,4685864843627626668057),(1743,1135039063399170237),(1749,11812503591),(1752,572025878663061566),(1756,1085491219751534728),(1769,136903493345433),(1771,1139548160517439581),(1772,118757994471574),(1776,743156068171702373),(1777,5192893614550836907584111668412592),(1778,423386197419933718),(1780,508963937866588197),(1781,132506654728328),(1782,1040435979809603750),(1786,1837528577726980174),(1787,1148550411634393254),(1789,88859885128367218314625030),(1790,127008962560183),(1791,4612194982366798454852),(1795,15101280465),(1799,4686035998007800537120),(1803,563000534513369133),(1808,17114800353),(1811,423386199433338905),(1813,139104932864213),(1815,1148557009375518910),(1816,76473781971626089083576337),(1818,572025879535558743),(1819,17114800321),(1821,140754200305877),(1823,140204444393665),(1826,131957302001805),(1828,139104396026081),(1829,140754199298102),(1832,972865490711134356),(1835,4685909894469454929945),(1839,122609573044256),(1841,972865490711117957),(1842,1139543211977056432),(1844,139104395829441),(1846,544996034964398118),(1848,4612231016111485501508),(1853,55528894382085),(1857,33539064520742),(1858,1315106069726666765),(1866,31133160660864922755940356),(1867,16712130686),(1869,1148538315932745878),(1874,139652338819167),(1875,53332421533776),(1876,508963937866604583),(1878,1148544911525994674),(1879,14757823148216879308818),(1880,292766964148019217),(1881,84023517582450822507331602),(1882,999917878961823879),(1883,999917878961578119),(1885,572017629976780822),(1887,38386900045993434027507756),(1888,4027015221),(1892,9482747966750479745108),(1894,3763342978061292322820),(1896,110621398472192531379150926),(1897,7896165820435117408342),(1899,139104932995255),(1903,81073589989720068),(1907,572019281995980887),(1911,116011228913830),(1912,1153060609002946765),(1915,495453140528029734),(1916,572013781216305199),(1919,139101174472756),(1921,67103352950413652806238343),(1922,3542193746401240399948),(1924,314474552341826793549437788213),(1925,4686022496006420889679),(1927,563017030409134125),(1932,120960574496901),(1933,391847256133115929),(1934,130857387729079),(1938,4686036006804967432240),(1939,37783101318059662709833774),(1945,423386197419933721),(1948,14647264289761727758386),(1951,572008833883758630),(1953,468429893160902701),(1954,1842007985816510510),(1955,240188478282967622498522669102),(1956,563003285440045109),(1957,436884902143983641),(1959,68726725238869),(1963,69827377856572),(1964,563012082741321764),(1965,4686036006804967137335),(1969,972894628239057046),(1970,34156176249234388490338350),(1971,549493033964593171),(1973,572024229798355023),(1985,10268852361),(1986,3763397025106856566790),(1988,4612235519711716900941),(1989,1819524072808636460),(1994,1153054011261837488),(1997,14295498905),(1998,468430992672546863),(2002,508963938873499696),(2006,14905478154053365456928),(2010,572025877991931983),(2011,1085491219751551172),(2012,9371981942711529709673),(2013,4685981958111276572727),(2024,12953329760),(2025,572024230267854903),(2033,6752310062980900307046),(2036,4686036006804967399511),(2038,55529699713069),(2039,4685909891720541560857),(2042,68726725025851),(2044,441397847553171511),(2045,4686022496006420889647),(2046,139104932995288),(2050,9076667379610442629270),(2060,69825297096763),(2067,68726725247027),(2068,138544975372373),(2070,1157564208629153856),(2074,1153060609002799278),(2081,16174760113),(2084,125905893957768),(2085,4169432591651031146543),(2087,130857387548838),(2093,1819489987679658030),(2095,436896996973273113),(2097,3689691126249694732292),(2100,76775054254375360639983641),(2102,76775054506598381725949977),(2105,10805780496),(2110,127006882062436),(2112,508966138500735024),(2113,1196169),(2116,3579096243397382823961),(2117,136905372737689),(2120,1139543212379906212),(2122,68726725025845),(2123,4685981960860726730799),(2124,8486475169086804394118),(2126,27204041026120535947534340),(2129,100063947268149),(2130,135805055565988),(2131,831929559901757939104627564577),(2133,16711606425),(2135,1035927980860309638),(2137,797199263834374224),(2138,37782363340203724858834988),(2140,20937105661722705870220209271324483606),(2144,136905372737560),(2145,100061396803607),(2149,9224371956933029675195),(2157,10773348934746800275460),(2168,4575080794195117850661),(2169,4575080795294830805029),(2179,472933491916029989),(2180,1148557009375518913),(2182,1153027620096893103),(2183,9372026980363983659191),(2184,11812520089),(2189,125352446664809),(2191,8855464099249048592480),(2202,69826370822199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720998 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40e31f818f04f5 0x40a0a3d1070445 0x18c403e87e71472 0xd3c03981890f6a) (w 0x1ce0048805011a 0x40e03980751015 0x40c42283551085 0xe5c007407380e6)) (q (w 0x53c587875d0832 0x3b42328ab3069e 0x1cc081c00901db 0x28f465e8c5e80e7) (w 0xd3c2e18d9708da 0x30f20a4cc0f0c5e 0x53e35a84751302 0x20520b1cb151d59))) (q (q (w 0x5ee0048073029e 0x58c51780e51425 0x3960048073069e 0x10ac0b1c3fd05f9) (w 0x1524292822f0fce 0x15ec0b1418d894a 0x8bc2528a2f0856 0x19c4072818d0202)) (q (w 0x234408854902f6 0x251a072c80b0012 0x2cbc7778631057a 0x1ad417481891d5a) (w 0x58e10e81a28203 0x202c0bdc3551011 0x135418a40e581ca 0x129433c85070cae)))) (q (q (q (w 0x44241e88579102a 0x170c405873b0c12 0x2407282270d7e 0x1ce00480ed00e6) (w 0x3c0d985d11aed 0xcec43b823d02be 0x2dc53b8b0115e2 0x1fa072c63f058e)) (q (w 0x1fe31f85211a5a 0x17b402283d106d1 0x230c2bc8e450bd6 0x34d469685a91302) (w 0x1ac163863f0c96 0x5ac176404580fe 0x33840848ded001e 0x24401823b0312))) (q (q (w 0xc8c45140ed80e6 0x1ec2a085430af2 0x7b425f416b8a42 0x9520c6cbdb0d62) (w 0x267c0d9818f847a 0x2407288148327 0x62c0cf40e580e6 0x168c0e480ef02be)) (q (w 0x230c27a83610236 0xfa41f98981070a 0x3be03582c70cca 0x14dc19e815304b5) (w 0x3bc1b783230262 0x1ac02286310a36 0x394076825f0c96 0xb1c004807f069e))))) (q (q (q (q (w 0x20343e9804580e6 0x2403f86651c62 0x2044004807f2236 0x4e41ee802681db) (w 0xa243cb80450fae 0x3b442587e7108e 0x1cc072843d0d1a 0x2054405800900fe)) (q (w 0x1bb41019080804f 0x3d0c0ad871f0e9a 0x14ac00e8f4f0cfe 0x2f945e189bf0af6) (w 0x12945f387f512ba 0x1fa41e98388808b 0x204425280450276 0x1cc004816b011a))) (q (q (w 0x29544234045894a 0x1294022884b02d6 0x202c01380730012 0x170c0c68814804f) (w 0x286408c40458c7e 0x7fc11082171e96 0x13a47a785790c16 0x2cc41e884d50756)) (q (w 0x1a3409d87e90a12 0x1f9a03fc4a50b86 0x63421e807f0292 0x2014022863f0b86) (w 0x202c004802700e6 0x1165a88814804f 0x9e405802702f5 0x9c004814f012d)))) (q (q (q (w 0x384276407f80e6 0x25e3f1808d8572 0xe1409a8a391d35 0xe8477f848308ea) (w 0x28c404b86b50cca 0x1cc10d807f0126 0x9c4088009069e 0x34b41cf882480ff)) (q (w 0x1ec2a0854300ba 0x19c4064834f0a42 0x24039881100fe 0x24013839b1016) (w 0x23451887d880bb 0xc2c10d88e50936 0x8fc841407f902a 0xe7c2d2816d13ae))) (q (q (w 0x148403d85410a86 0x19c452a880d011b 0x1cc013881100fe 0x447a03fc05d0012) (w 0x218c1718007011a 0x9c039800900fe 0xf445de405d80ba 0x17e439d8135102a)) (q (w 0x174113880b146e 0x1cc004863f004e 0x2dda013c8070206 0x142c7d282cd173a) (w 0xf745578ce90752 0x28ba02ec13d0416 0x5ba039c4a50a76 0x187a03fc2b913ee)))))) (q (q (q (q (q (w 0xe92046c2370812 0x263474a40938d66 0x11340088615081a 0x32c4d188270892) (w 0x3261ec858e812f 0x3a413c40e18bda 0x12942af8a2e81cb 0x19f40e0867881db)) (q (w 0x211c22787f481df 0x46659387388207 0x8bc65680bb1a3d 0x354445582970276) (w 0x12c428640bb8276 0x24dc4ad8c7a8237 0x2e9422f809d06d6 0x190422f8451013b))) (q (q (w 0x286a098c0270822 0x118c5ff413d96fe 0xe1426784110fce 0x9c09884f709ea) (w 0x53e0368a048293 0x142c1e889b101f9 0xcbc22f814909aa 0x4c427b84f5070a)) (q (w 0xfcc5c6416d804e 0x133c04e89ad12fe 0x4e43e9845f065e 0x13dc27a83850c82) (w 0x4c4013814902da 0x27609884f11016 0x43c44554131902e 0xc240304149922e)))) (q (q (q (w 0x79c34e40619832 0xff4373416d85b2 0xdc75987070856 0x139a0b7cac1045e) (w 0x2e8a0bdc5910a42 0x43cc127418d84fe 0x6d4500419b849a 0x27820dfc27504e2)) (q (w 0x2dec1288fed003a 0x72668388128383 0x6fe16581bf1f15 0x72e16989430481) (w 0x20520e7c4670c75 0xa2c1c241ed999e 0x7de36483f50f56 0x7e642284a5109d))) (q (q (w 0x25b43f742019082 0x81610285f0843b 0x420a10fcb7310c1 0x624110c12f19c2) (w 0x544170883a845b 0x7ee2d981fa846f 0x7a2123c92d1025 0x78616c81e11d52)) (q (w 0x1ce20f4d04b1695 0x36e2124c29b0546 0x3c03381a50052 0x399463d86848053) (w 0x19e23286c90f56 0x1d9a085c4590215 0x3e0c2fb4253869e 0x96e6ec80e3133a))))) (q (q (q (q (w 0x11b41f383491b21 0x2e3c4c98cb084bf 0x11bc402426f845e 0x319c5c0894c84f3) (w 0xc9c42c427b89b2 0xa3e2718a988517 0xa7c6c081c11f15 0x2c4c50741c18eee)) (q (w 0x42e215dc4e1113e 0x4ba15ec0d5045e 0xb3675682432106 0x15ec6ff8a450fc9) (w 0xb9e5ad8cb085cb 0xba636a8c8f0779 0xb04268910d2069 0x340c00b84268583))) (q (q (w 0xdf420280fd01ee 0x1f3a00bca290952 0x15437742eb898a 0x154377894485fb) (w 0xd741fb430f853e 0x6246fb85630c5e 0x1eba188c6430b86 0x1b041f5431588f2)) (q (w 0xc9e2e7904e863f 0x8de44982371099 0x204a194c1c91011 0x2efc446432f9c76) (w 0x197c3bb433190fa 0x205c8618292866f 0x202c23b88e9015e 0xd2640981c91012)))) (q (q (q (w 0xdd45aa862f16d1 0x20521a5c4770666 0xd26409864f0692 0x1f9c6b786251521) (w 0x204c404830b11a6 0xd2640a81c90692 0x1121acc30b100d 0x12dc40883490392)) (q (w 0x209c74a43498392 0x8bc06a8a1d1306 0x202a1adc4dd0886 0x204c1a4864f1fd2) (w 0x38fc40b435d8652 0x42641a6894e86c3 0x7f4841834b06e2 0x7f623b81af0666))) (q (q (w 0x204c1ae83611009 0xd7614f8fac8697 0xd860e48a271061 0xd7441a856d05c9) (w 0xa7c09d87cb0eee 0x4272172c4db09ae 0x3d6412580f702b2 0x207451388350ada)) (q (w 0xd843e5880f05ca 0x72409d80af03fa 0x107c3388813035e 0x202c1a4834b053e) (w 0x9e43f342e59022 0x1f9c74b8a9084f3 0x202440584dd0697 0xd7640981c905ca))))))) (q (q (q (q (q (q (w 0x193c1ae8ccd0695 0x20441a4881305ca 0xb541678cae85cb 0xcc47ad88168697) (w 0x3344402829f035e 0x19c40fe8b0d08e6 0xd2440982e50392 0x28fc0ab834a8663)) (q (w 0x20d441f83571b02 0x33444028331106e 0x72405781fd161a 0x11cc1a48671035e) (w 0x55e408881305ca 0x1f4a0fec28b10e5 0xd544034225844a 0xa2e405832902ae))) (q (q (w 0x204a0abc157100d 0x200a172c28b0aee 0x12a40e043318cc6 0x19641478a290942) (w 0x18f435c88168383 0x55c198864f0382 0xd24172828b1026 0x37920abc8110652)) (q (w 0x70626e826b15a2 0x17840458cc51081 0x204c52d881302ae 0x316c401426b82ae) (w 0x27cc1948157044e 0x1092145c8051026 0xa2c36786d103f2 0x204c135800b080a)))) (q (q (q (w 0xca2135c32902ae 0xca2145c26b1b36 0x18dc0bf428fa0d2 0x201c409826b051e) (w 0x1c44187417f8516 0x5fe0bf88028517 0x27cc0bf832f100d 0x198c419417f9026)) (q (w 0xca4135830b1e92 0x9ac1988328851f 0x5fe40989f302fe 0x11c3ea828b0609) (w 0xab4841800f005a 0x126c23b80251a4e 0x11ac41788331516 0x1b0c3678815051e))) (q (q (w 0x204c194815702fe 0x366c419402d84d6 0x1b3c135802d0276 0x204c194815702fe) (w 0x1b3c35b826b20da 0xca40ab881302fe 0x55c2e2817e805b 0x444ef40479026)) (q (w 0x6fc13a86ef0c5a 0x6bc05781fc8023 0x33c0698010837f 0xb431e8d1f0196) (w 0x11c6ab82cb1026 0x3d24403832904d6 0x5a008c26b008e 0x215451484a10766))))) (q (q (q (q (w 0x9ac0df8011015e 0x204c0bf86cf0d86 0x11c194802d02ae 0x1b3c13580f500fa) (w 0x46409815702fe 0x205a00bc1c91d49 0x204c0bf86b70022 0x204c13c801182ae)) (q (w 0x11e00887e6805b 0x20544098ffd02ad 0x5fe05787ea80fb 0x1f40168909102d) (w 0x5e00888d3002e 0x5c0bf8dd31005 0x326440380111026 0x4446981571026))) (q (q (w 0x202c8608156802f 0x4600b88130022 0x5e28490a70a0d 0xb400881c900e9) (w 0x204c023908b1016 0x5f4741401182ae 0x1b9c153872b0352 0x27b435380cd0ea6)) (q (w 0x3e1409e402d837a 0x79c0f040478e72 0x3c2c3bb4075845e 0x15ec39e84a7093e) (w 0x1f632c829b14fa 0x28244f48baf0a79 0x235209ec13b05a6 0x9ec66641578372)))) (q (q (q (w 0x16c426f869682ff 0x726142888a837f 0x385c39c8bc70361 0xffa0d8c22f0ebe) (w 0x1f1c42141e18c8a 0x466456811883fb 0x4460486f904a1 0x9ee178885e84d7)) (q (w 0xa167608d4904a1 0x185c1188a0f0d31 0x1562145c18d049a 0x8c4147c557195e) (w 0xa6e0c6824d0c36 0x9aa0fec1fd10d9 0xb8441f426b82ae 0x294454e42e582a2))) (q (q (w 0x16ac13542f18546 0x80c2f2828e84d7 0x65630d819514ae 0x36045e684f3141d) (w 0x19ec1264305915a 0x20240988010861f 0x20c404e883e8653 0x223404e8866865f)) (q (w 0x21e40bd88708663 0x225c04e886c8693 0xd5e4fd88148697 0x1df4757837b1da1) (w 0x183c4f182e886bb 0x4c440442e98daa 0x214404e884286c3 0x54c8218daa86d3)))))) (q (q (q (q (q (w 0x93448b827d1d06 0xb021b5c22f0292 0xb0640a88030d96 0x7de22e84c303ed) (w 0x227c3d085b500d1 0x1a6507873d1206 0xdc60ee82d51e95 0xc3a0f9c1f31079)) (q (w 0x245a187c2a31742 0xaaa1c5c8ab037a 0x6dc6c742ab8d96 0x90c80241b7853a) (w 0x20d21c8c64901d6 0xe5e41b8831181a 0x1f643ef8c0d0fb9 0xe6e5d188aa8733))) (q (q (w 0x17cc5c08977141e 0x25ec6338d6d041a 0x1cd43a1873f0e7a 0x17ac6fa8a30873f) (w 0xe5a1d0c9f90d3a 0xea62d483a58bfa 0x22ac507880f0742 0xe7c1bb83d91746)) (q (w 0x1de47fc439f8e7e 0x1cc4280878d0856 0x5f46a883fd0e56 0x2e3c4f780371d9a) (w 0x49416b88ab09b2 0x6341d4880e8743 0xe7e1cf83a11d82 0xea643882e11105)))) (q (q (q (w 0xe5c1d48f1d101d 0x1c3432f8c02877b 0x17ac2f6820d07ae 0x1cd43ad874312f6) (w 0xb6c272869c8783 0x180c36686108787 0xf1641e88331062 0xf041bb83790785)) (q (w 0x1d6c1cd83bd0b52 0xe7c39f87350f4a 0x13942038eae8737 0x1cbc3c687a10c3e) (w 0xdc0be872b0e62 0x44d41da8b8f13de 0x1984118812505ae 0x16a413f824c8783))) (q (q (w 0xe6c11883c1077a 0xf645c4427f873e 0x1d432f84df0bda 0x16cc340816d175e) (w 0x2b2483e88028737 0x17841cd880f074a 0xe6e13f81d70d1a 0x17b47d2838d11bd)) (q (w 0x1d62d98baf00ea 0xea21cfc0df1305 0x2b241bf83c51bfa 0x1d41de85d90bba) (w 0x249c344865f0d3a 0x9fc0eb85b30736 0xb203ac68d0bc2 0x22ac73d819b006e))))) (q (q (q (q (w 0x27ba13fc22f122e 0x2e042f9437f8b3a 0x28c21decf650737 0xef4299820d071e) (w 0x1d0c39f870d1eca 0xb6c4bb43bd8e6a 0x1d6c126861b077a 0x187a16dc7351746)) (q (w 0xf7404c811b0cda 0x3f4017805701be 0x3e208dce7b01ee 0x103c002809900ae) (w 0x14a421580058c3e 0x140c10685f30a62 0x1d0408d81390a02 0x1d343a886fb0e12))) (q (q (w 0x46e1278e7b0ef6 0x26141decd351061 0x1441c785330a36 0x121e0c0fd0a1a) (w 0x1bc1ca83250a56 0x1d243a387010dfa 0x4e4280820d0e86 0x15f42f981ff0782)) (q (w 0x54c4bb811b07b2 0x93c0cd880f2032 0x8c43308e7b049a 0x16a403a827f05b6) (w 0x6fc16d40058b62 0x63412686170462 0x1603a827f000a 0x1be2f185e50109)))) (q (q (q (w 0x93a08dc02f01f9 0x2e8c12841bf9836 0xb6e73d81590462 0xf0639f87a509c9) (w 0x21208dc11b01ed 0x4fc02980f9006a 0x14cc2f185e50236 0xde468c80710656)) (q (w 0x1eb430d8a750782 0x1db4381871b049a 0x16c439f873d1746 0x365c431403585b6) (w 0xf140c4881505c2 0x202a029c8df070e 0x187c28d83bd05c2 0x1a6c029848f102a))) (q (q (w 0x16a401a82310cc2 0x8c450740358b62 0x218a01ac0350336 0xd4407405383fa) (w 0x16002807504fe 0xa2a01ac27b10a9 0x1603a827f000a 0x37a038c3dd0409)) (q (w 0xa9c12642058006 0x25dc3bb86170eae 0xa2e0d4881b050e 0x186c34b85030569) (w 0x15a15ace7b0c2e 0x140c37d80fd0236 0x1d645c042db98d2 0x1a5c30b865f049a)))))))) (q (q (q (q (q (q (q (w 0x76c2f882b505b6 0x1c44cd81a90516 0x314c40742b58b66 0x17ac2988427006a) (w 0xb8626a80530756 0xde62be8c7d0bd5 0x1d412782e111bd 0x185432f869d06f2)) (q (w 0x249c34486170c26 0x1d400285b3056a 0x5f44f783a4800b 0x1ccc127815d0002) (w 0x1ef43e282310e42 0x4419885c11422 0x83484040758b52 0x1cb43c887450b1e))) (q (q (w 0x27bc01b817d0e56 0xddc1da8d6d074a 0x16a4008833100ea 0x8c411782dc80eb) (w 0x221203ac0750336 0x4040c4886f054a 0x17b406485f08463 0x1e443a2820d0193)) (q (w 0x3544395872d0272 0x3a0c068837f02fa 0x22ac4f680cd0336 0x8bc03a8149122e) (w 0xcc41a58231065e 0x88443740758022 0xcba080c1010312 0x1d4292810104fe)))) (q (q (q (w 0x1d6008834b0662 0x14c04e82e510f5 0x76407042218696 0x76c06440e19d52) (w 0x1d543db80e113de 0xcbc0f388ab054e 0x6a41a583310462 0x1d6008822100ea)) (q (w 0x39ec5da80d10059 0xcbc11789171156 0xcc403a85250202 0x1600280110696) (w 0x201203ac5a90319 0xf7445c4005800a 0x207a064c20b1442 0x38607b80fd0236))) (q (q (w 0x203c1b28d971011 0x32407041018b52 0xa0c0d386fd0de2 0x2822064c0110276) (w 0x25820d4c2d30a7a 0x21c40f3cab31c0e 0x8c61cb8f1d10ca 0x8c6118806b0731)) (q (w 0x15f40df83d7066d 0x2642f685f121b6 0x37c10580550466 0x3dc37886fd01c2) (w 0x6fe391811b01fa 0x21944318bc90c99 0xa9e40a880718a6 0x13941bb83ab0835))))) (q (q (q (q (w 0x135400882a71a32 0x201c6298808854f 0x3e9417f8436856b 0x3fc68c8777095e) (w 0x135415382b50cda 0x4040df813517ba 0x1ce43cd87a50352 0x203c4c9873f0e7a)) (q (w 0x264c09440c98192 0xbec29e89ee81ff 0x3fe4c988ab01fe 0xca2080c003073d) (w 0x10e400740c98192 0x3d2c49d412996fa 0xb542f88fa5050e 0x80c84b85b3085e))) (q (q (w 0x4400280c906c2 0x9fc1d08148800b 0xb40ac880c8193 0x54c84880c902ea) (w 0x52611789171156 0x27ba0bac2c11009 0xd3c06584d5155a 0x21b44f6816d05b2)) (q (w 0x52445589170192 0x36c40240c9845e 0x32434681499006 0x23c441e41bf9022) (w 0x3240df886d109e 0x3260028811101e 0x21c20dfc0ad1015 0xb4400884702a2)))) (q (q (q (w 0x245c0bd89ed01a2 0x8bc0df80351156 0x20da101c815101e 0x9fe445884901b6) (w 0xa9e42288f11065 0x59c11386911bc5 0x119405683f9100a 0x80c13f834f054e)) (q (w 0x204434680c900a6 0x3260088361000a 0x116a0b3ca39183d 0xc8c315836f1cbe) (w 0x934213849b052a 0x2e1c11980991582 0x46c0288b1d0196 0x59c40380fd01ee))) (q (q (w 0x20240f08815069e 0x4ec1418811101e 0x179c07e41e18022 0x381c4b0805100d6) (w 0x80e43488751566 0x1f643ed86c9023d 0x54c0ce82290fc6 0xc1c09a8137122e)) (q (w 0x6a40b68baf09aa 0x28241268173052e 0x420a08fc22f05a6 0x202c23289c1156e) (w 0x17d20b6c34f1006 0x5b410142299302 0x3bc42e389f082db 0x202213fc6c90226)))))) (q (q (q (q (q (w 0x203c101811f02da 0x47e064800503c2 0x5b6434809d1121 0x1ee416885cd1dbd) (w 0x354407e80ff0236 0x27c411440ff8276 0x1aec6cb81e18c52 0xcbc0c487b50626)) (q (w 0x44198834f01fe 0xa5456c88e281ff 0x9c71782cb1846 0xcc417b80ff10de) (w 0x14420a40ff8022 0x34bc40589c10c0e 0x9a101c0110696 0x34bc101886f185a))) (q (q (w 0xd2c0b680ff1016 0x44064811f0662 0x2b442d4005800a 0x128c2808a828193) (w 0x35445c984270856 0x51a07fc78f07fa 0x2e1c11984970132 0x203208fc02f163a)) (q (w 0x51e50d8173054a 0xa441dd8ab916ad 0x117c065814709a2 0x442b985e1183e) (w 0x5b66fe882e828f 0x15cc101c0ff100d 0x200a0a3c1470022 0x2d5a114c34f1bfa)))) (q (q (q (w 0x51c1148289045a 0x217a0a3c0110bc2 0x20f41e580ff18a6 0xd3c6068dfd0bae) (w 0x17842b9814716b2 0x66a0a3c011013a 0x5d411788c105b2 0x21020bacc1f0196)) (q (w 0xe120cdc2ab02f6 0x200440642299f2a 0x245c4f680d1005a 0x66c11788071156) (w 0x27406d8802805b 0x1aec0f0422d8022 0x2a3447785650626 0x20440ba802d045a))) (q (q (w 0x140a38815069e 0xa5c455402d901e 0x5b442b413d827a 0x3dc08f80fc828f) (w 0x5b6403811f8276 0xb409d813d02ce 0x2e8a016c80f000a 0x100c493845b11b6)) (q (w 0x260c21380cb0c2a 0xd4455878f07fa 0xd3c322822f037e 0x447c55b82c8827b) (w 0x274056845f1066 0xea45ab4167869e 0x1b343e441758512 0x175c6fe88ef1066))))) (q (q (q (q (w 0x4f40ba8521181a 0x4404e85e10ae6 0x544423413d869e 0x1d469a41758692) (w 0x185424d86810c1a 0x5d429784270856 0x66c4558917052a 0x1d681681bf006a)) (q (w 0xa9c34282271009 0xd3c09e881100ea 0x3e406588f280eb 0x258421380510806) (w 0xd43e88e070646 0x21e423280ad1566 0x263a03ac34f00ea 0x282457d817309aa))) (q (q (w 0x23f4183413d85a6 0x266486d820b0e3e 0x1bf40178b1d00ae 0x264c0d380f701fa) (w 0x20cc09987d482eb 0x16a45ee84d520fa 0x51c0ba81370462 0x4f42f0857302ce)) (q (w 0xe2099c011069e 0x117c0b38833066a 0xd3c60f80ad18a6 0xf9413f83848073) (w 0x215441781679566 0x21c40b3883482eb 0x125c04c910682cf 0x3dc07e802f170e)))) (q (q (q (w 0x1d7419e419b9002 0x2acc7db86c915be 0x66c09a880b08ca 0x20440ba817b02ce) (w 0x20540088039069e 0xd3c03a813d0266 0xd84002880f005a 0x4a2002c8090022)) (q (w 0x12016c5210966 0x253a002c01106ae 0xe6290802d1a5a 0x200a03ac38b0009) (w 0x117c07c8051092a 0x2012094cc1f0196 0x6243da86310472 0xd3c32281b51006))) (q (q (w 0x1da43ca4133901e 0xe3c1968d19095e 0x10dc5bd85a90d2e 0x51c118861702aa) (w 0x3fb412682510276 0x3ac421e880f0d56 0xd3c0948133053a 0xd8403a8005101e)) (q (w 0x2022002c011087a 0x4400281c90026 0x36c4234005902a 0x55c0c64013906a) (w 0x8bc04885ab1156 0x4ce04e814880eb 0x1d6008857100e9 0x249403a836b1021))))))) (q (q (q (q (q (q (w 0x441b08005045e 0x15c4135829a80eb 0xd120a3c5ab0022 0xa2c60584f30066) (w 0x51c29f83d907a6 0x14008857104d6 0xd8403a80110266 0x4409088090022)) (q (w 0x14745f981f480eb 0x37c02a823321b6 0x1dcc391872d01c2 0x1cf439c86fd0de2) (w 0x1aac07b80fd0236 0x38609d80111326 0x4ce05d843d06e2 0xeec0078c431069))) (q (q (w 0x117c268829116c6 0x44099856f0822 0x55e00280750176 0x5b4002813300e9) (w 0x1d405d843d02ae 0x2dc41114133800a 0x3841198099092e 0x2c74017811f170e)) (q (w 0x252c43080f701fa 0x27405d8133065e 0x4ec0088005087a 0xadc008407580ea) (w 0x1d8203ac07516a2 0x200443840e1804e 0x19c3ce81ad0dce 0x410c68c84e5205a)))) (q (q (q (w 0x16d413e81251022 0x43c406880cd0b56 0xa540a989ed031a 0x22ac48b838b124a) (w 0x6fc01a843d045e 0x266428f824e819b 0x2bf41e68cdc823f 0x40b42c884e70c52)) (q (w 0x15bc2b888110026 0x2644d440138022 0x1c94371876b13ea 0x108a04cc11f0e3e) (w 0x1a743098cb3071a 0x1a24493853f13fe 0x5242d5814703ba 0x2ca208fc43d0d1a))) (q (q (w 0x4ce0088033138e 0x1a340668013023d 0x9ea009c1bf006a 0xb8c029802b0086) (w 0x4e008801300a7 0x10f4009822106d1 0x241a009c01100a6 0xe541be865f1942)) (q (w 0x8bc2da855107c6 0x184c52340539412 0xb4c7e985450d3a 0x14c09b8d50819b) (w 0x12b406685ab0b16 0x1e641fe8e7b0032 0x416c7a286ef0f12 0x2445c780371326))))) (q (q (q (q (w 0xb4c0db89171156 0x14e009843d045e 0xa3c6fd85b50689 0x37c4c1861b023f) (w 0x1dcc37880030002 0x264c39a872b0e7a 0x2fac59c855a828f 0x8cc37781498066)) (q (w 0x1c7c0a390db0c36 0x51e4c9873d0dda 0x5245c38edf01f1 0x94430d823302aa) (w 0x1aac14e8137049a 0x1dcc08f4137828e 0x47e39a872b0e7a 0x4c21e8053026d))) (q (q (w 0x3e40188b28828f 0x52608f8c110066 0x4c21e89931fda 0x14c0a3851d0022) (w 0x1e7a029c00500ea 0xebc57084e50ee2 0x1a74309865f0aae 0x51e2db82d50d32)) (q (w 0x109c20384e5114d 0x1cf400e85b50f42 0x6dc48b826f019a 0x5564c9814705a6) (w 0x14740998fed023d 0x14c4c98155026e 0x1d4009843d028e 0xec40084013800a)))) (q (q (q (w 0x46c06782fc80a7 0x14a08fc0f701fa 0x2152009c0750026 0x2b3c0334053916e) (w 0x32436480ad10ae 0x15bc03a854900a6 0x1400880130ae2 0x2c74017809880a7)) (q (w 0x1462033c0f701fa 0x204436483f90f92 0x19c09a880b08ca 0x15c42b7807500a6) (w 0x14e00280110026 0xd8c4048e4912c5 0x15bc2b8805305c6 0x1403a80110026))) (q (q (w 0x21ec0568860800b 0x49c2604013813a 0x24c703850f0f82 0x21bc4858a150d66) (w 0xb8c0218bc908e2 0x4e008801301c2 0x4c008830b06c1 0x1640a8075000a)) (q (w 0x3a9c47a85e3140d 0x187c3be8eaf093e 0x1c8c0ae877f0006 0x22b412481ab00fa) (w 0x22ac48b822f179a 0x286a009c6590d02 0x11c08c8b7f0062 0xc64558249115a)))))) (q (q (q (q (q (w 0xc73d835d1e71 0x6ac00987bd0062 0x2f3445682490e6a 0x196434088ab045e) (w 0x3b4c60f880e8027 0xc44c18e7b0196 0x1964340822f179a 0x11e48b8153000a)) (q (w 0x2f34009807d01fd 0x23ec32c86811156 0x15d2009cbcd0026 0x1e9c0098e7b0406) (w 0x1a0402382490062 0x2f3432c822f1156 0x4a44044013800a 0x4e0098047901e))) (q (q (w 0x25dc12b84ff140d 0x812029c903113e 0xb6c08d80f70e12 0x23d4038850318d2) (w 0x283c2d988291f12 0x2f34456865900a6 0x28cc26f8d0080a7 0x3b451d801d13c2)) (q (w 0x28bc24684070856 0x4c4038aa5094a 0x4e0028659179a 0x117c60f89b70929) (w 0x1c640788091006 0x227c03ac8ad12ad 0x4c1d184dd0f66 0x4e00281bb000a)))) (q (q (q (w 0xb3203ec01106c2 0x201440180398072 0x1f440783a3102e 0x9c43040938026) (w 0x1f41aa80930133 0x2042049c0110026 0x22b461f409d8622 0x23440ed83a3015b)) (q (w 0xa7c09d8d57196e 0x14009807d0126 0x324402b81188027 0x5fa03ec51d1cf6) (w 0x1f2049c0110ae2 0x28c11789250ade 0x94403407d8022 0x204447d807d101a))) (q (q (w 0x1bdc21a80930272 0x1bb439c873f0e7a 0x2754051822f124a 0x14a03ec01106c2) (w 0x14e03e80110ae2 0x19cc28e892f0291 0x20440128549101a 0x445e688ad00a6)) (q (w 0x14009865900fa 0x101c51d8c3280fb 0x28bc24680ed0856 0x14c4038aa5094a) (w 0x1432c8f6b179a 0x441b0801300fa 0x76c0dd80ac80a7 0x355c65b88d10176))))) (q (q (q (q (w 0x14029829f0276 0xd6c03a40538026 0x13740dd889f131a 0x6c203ec6590f66) (w 0x8bc4c182df2112 0x1f406a8a1b02ee 0x14240ec89228127 0x37ec2d784450ab2)) (q (w 0x93c151861b0e7e 0x1ccc681801504a2 0x1ea407b80fd0236 0x32600888ad0ae2) (w 0x452076c4a711b9 0x102c32d84930886 0x3c9c1cd40ff89ae 0x1d0410680ed01fe))) (q (q (w 0x1cfc39e86ed0e2a 0x3aa477b824c822b 0x22b42b885050b96 0x1f4a08cc5af0022) (w 0x4e44028b990cea 0x464543829500fa 0x92c4568139022a 0x4404980c90ae2)) (q (w 0xbc4002801300a6 0x124428540c9800a 0x186c6fd411589b6 0x54285824f088a) (w 0x284681878307c2 0x127c076874d0e66 0x3dc06980fd094e 0x409c12740a1822a)))) (q (q (q (w 0x46602a80150b1a 0x340c76f83db06f9 0x135c22283830232 0x45405085090a1a) (w 0x34c07e88ad00fa 0x28600880f7019e 0x204408ac0251019 0x264050856f0233)) (q (w 0x44049835500fa 0x4640ac85348143 0x1cd2076c0ed0de6 0x186439585570b72) (w 0x3b41a088991aba 0x26428084410886 0x22b4049835500fa 0x24e008830f0142))) (q (q (w 0x26a060c1590181 0x3b7c02b8233022e 0x111421f80f90182 0x1e1202bc34309ae) (w 0x2f5c1f080ff0e26 0xe0c02b850717d2 0x4418788ad00fa 0x15c659840080af)) (q (w 0x26404981150a3a 0x4e4408835500fa 0x15e008830f0142 0x26402b856f0229) (w 0x2044008835500fa 0x4c02980050192 0x2ec0ed80ac80af 0x4ec6ab8cb711a2))))))))) (q (q (q (q (q (q (q (q (w 0x14c03e8057053e 0xc2009c0050026 0xc3c32c80318d02 0x19646a8803080a7) (w 0x8cc7b34031861e 0x19c58e866d170e 0xbc0188047100e 0x1432c80f701fa)) (q (w 0x281a017c01106c2 0x122c47a807900de 0x27bc3be8eaf06f6 0x1cb40be861f027e) (w 0x643c087050e36 0x6ac0018001002a 0x39ec39f873d0e72 0x8bc48b868100a6))) (q (q (w 0xc6456830f0cb2 0x441b0841f00e2 0x11e0028013005e 0x203c40686a31011) (w 0x39ec2158f09074e 0x22ac02983fd0062 0x441b0868d045e 0x3a1424640318bc2)) (q (w 0x13941d685ef010a 0x4fc47a81e51a32 0x1c645e885b3050e 0x1c2439087350f4a) (w 0x3e406f87070e1e 0xc0008801163a 0x15e456830f0cb2 0xe92037c96b0021)))) (q (q (q (w 0x1d41d381d70bba 0x12a448188f511be 0xc3c34684a103f6 0x441b0806f115a) (w 0x418a038c5e1101e 0x281c51a842b0b02 0x201c02b806f00e2 0x1418780470062)) (q (w 0xbc008801306c2 0xedc1dc88f48063 0xdb478483ad010a 0x187c09f820f06ba) (w 0x1f143c0871b0e82 0x6ac00180150032 0x1cfc39e87390dda 0x245c34080531cf6))) (q (q (w 0xc3c32c822f1156 0xe0088361115a 0xfe4402822705d1 0x203c4048003054e) (w 0x1401780311022 0xe008801306c2 0xd1200ac08f1011 0x1dcc132855d090e)) (q (w 0x41c36d80011306 0x57200cc22f124a 0x93c390870f0202 0xd1430d876f0eea) (w 0x1d424380331f3a 0x36041878019060a 0x15c42d58b450af6 0x6600883610022))))) (q (q (q (q (w 0xc72017c08f1015 0x202c40282270daa 0x10d459281350596 0x1ce414a84a10952) (w 0x8bc49288ab06da 0x202401788ad061e 0x20b2018c0191022 0x345c28886d5023a)) (q (w 0x4d440583f908ca 0x77c26a8e6d00ce 0x1a42db890311ea 0xc3c456802f0062) (w 0x6440880111012 0x14001801106c2 0x131401640038026 0xe8c4078803101a))) (q (q (w 0x34c06786e88033 0x83408f808101f2 0x1bb45f487410be6 0x3fec782873d0e72) (w 0x15cc53e8a451e16 0x44456830f0af6 0x64403402d8cb2 0x22b41d182bb005a)) (q (w 0x202c008802b061e 0x20cc01c80268033 0x44439884510f6 0x3f4418f8816805b) (w 0xac04c802f900a 0x441d18019005a 0x20142c488028033 0xe8c018c80b005b)))) (q (q (q (w 0xc00980050032 0xb5c4c182e68033 0x3542a98ef90146 0xce32c822f1e36) (w 0x111430d898317bd 0x1c8c39f83051f3a 0x15ec3bd837d115a 0x333454e8b451f12)) (q (w 0x15c46c08ee70b56 0xcc00883b30cb2 0x28ec2c28bf88073 0xcc01c8030808f) (w 0xc3c15e88aa8063 0x264017880a8067 0xbe018801111ee 0x2e647e888e71329))) (q (q (w 0x2044016884510f6 0x640188033005e 0xe00980050006 0x33e422380d3068d) (w 0x661bd84e10816 0x642558b430509 0x2a742c087730f32 0x26cc5df8f5704c6)) (q (w 0xb614f86590dea 0x15ec0a988211019 0xa7c84a82510af2 0x202c008802b0132) (w 0x15c4343402d805a 0x654126402f8022 0xa7c84a8993061e 0xb401780110ae2)))))) (q (q (q (q (q (w 0x64255402d944e 0xc3c39f87750f36 0xe4c37a802b1326 0x4414f89b31eae) (w 0x27440b40199016 0xbe40184c5101e 0x3c4088b3d101d 0xbc06180b12106)) (q (w 0xac04c83a308e2 0xb400c880b0022 0x6600280130006 0x1c3427084410f59) (w 0xc3c1288c0502b2 0xe4c1d988b11326 0xb414f89b31eae 0x205c4e482ea805f))) (q (q (w 0x20442608471098a 0x135433790ca8063 0x67c22383852086 0x61c216833f069a) (w 0x3c5028db906e6 0x204405883f92106 0xc44018471073a 0x94424d861d02a6)) (q (w 0x2645138a29049a 0x202c008829f0056 0x4c0168019005e 0xa1200cc0050006) (w 0x2dec12885310dea 0xa7c5a1830f212a 0x140018019002a 0x6419480131016)))) (q (q (q (w 0x1601388168007 0x4e2718d011f69 0x332001c0030fcd 0x101432e4019836e) (w 0xbe1858007005b 0x1c2a019c30b0dc9 0x191435182c90832 0x8c001403988ca)) (q (w 0x15e03681e680a7 0x44c732829501b1 0xc02b880e80cf 0xa02bc80b1012) (w 0x2e4001406984b6 0x14e029880a80df 0x159a038cf630005 0x42025c18b0096))) (q (q (w 0x14c403407596c2 0x4402b880b0056 0x1e60a6880280a7 0x200c0748059021d) (w 0x118c2088aa31b1a 0x253a02cc0031012 0x268c40b8f19064e 0x200c0c486470c6a)) (q (w 0x164625800300da 0x17ea02cc54900a6 0xd8402c80110086 0x104422a407d8022) (w 0x1a7426a8ea508c6 0x93414b81a903c6 0x230406581b7136a 0x8bc2a480530006))))) (q (q (q (q (w 0x1f402c82d30d1a 0x2024231806880b3 0x20602c880480fb 0xc5da80cb1221) (w 0x50c18a4085845e 0x22ac15180848127 0x2054001806d08f2 0x16400883290086)) (q (w 0x200c0e68816810b 0x21600180850102 0x379406588ed1ca1 0x1ecc0518f85121e) (w 0x107c001884f00de 0x4941178ae70086 0x1be008805309ba 0xc5c18d82270dad))) (q (q (w 0x22ac0a182cb052a 0x1a3427e864b113e 0x26e001801109ba 0x21402c806f102a) (w 0x44021854900a6 0x13740e1882c80df 0x1bc2a48053010a 0x4bc401405980b2)) (q (w 0xc037871d00da 0x50c034405980b2 0x50c03e800280d3 0x166001808100b2) (w 0x9c4308f4910a1 0x13e4562406f8022 0x21044218405061a 0x1be03786590d42)))) (q (q (q (w 0x6a40ff81e31869 0x5bc0a98993033e 0x29ec0b98853122e 0x1d8416981b7136a) (w 0x1b4037881517ea 0x1524029800301ea 0x441178059004e 0x1f6008813100df)) (q (w 0x1bc1a7813d1009 0x14008406f80fa 0x26c029407d80b2 0x26c03740818ce2) (w 0x1f42a480530ce2 0x21602c80451012 0x1b41a785f71905 0x1bc042846d00ee))) (q (q (w 0x20ba037c0590006 0x1bc0e1882d1456 0x152402984dd00b2 0x2d44404807d102a) (w 0x269c887407d80b2 0x1640138189025e 0x216001806d0022 0x14c0428355105d)) (q (w 0x1f403780590a92 0xc03780791012 0x1be513884880b3 0x222a03cca271009) (w 0x2052037c05900de 0x24c008804300f2 0x1e6404800300da 0xc25e886b00e1))))))) (q (q (q (q (q (q (w 0x1f6525801080e3 0x206203cc0791005 0x21614f895f094e 0x136c28583d520e5) (w 0x1c409a8d15010a 0x202a038c00308f2 0x1e4402807102f2 0x24a038c07d0006)) (q (w 0x2024001807100da 0x15ac38a809480e3 0x49436d8f6b0702 0x1bc0518d291156) (w 0x137432c869b1c6a 0x23ac49f827080df 0x1c4004881680f3 0x212203ec01100b2))) (q (q (w 0x20ba042c8370d42 0x2634042802f00de 0x44038805909ba 0xbe03e86590ce2) (w 0xbc037cb611015 0x3cfa017c01100e2 0xb4c26e80859176 0x24c03a82e28127)) (q (w 0x7240f98bf50022 0x4402c802f102a 0x20da017c07d00e2 0xbc03e80590102) (w 0x206338809a80eb 0x204417802d03a9 0x1c400884dd00ea 0x44037807d005e)))) (q (q (q (w 0xbe038804500e2 0x89c0c090491269 0x22447a48851134e 0x23dc405806d1f72) (w 0x166c44680070616 0x164038800910c2 0x1d6001802f0022 0x58203ec35510b1)) (q (w 0x13740088841005a 0x1c402c807d057e 0x4403780750cb2 0xb6038804500e2) (w 0x1c402c807d00a5 0xb2c04b8078808b 0x1d2c40882271b62 0x44001802f09ba))) (q (q (w 0x1bc016804500ea 0x36a022c0710022 0xc2c01a84dd0e96 0xbdc02288150392) (w 0x240178075005a 0x2024008805900e2 0xb600881310013 0xa017d0a31009)) (q (w 0xbc00488151ae2 0x5bc7a388aa808b 0x249400c85b5100e 0x10f4117800301ea) (w 0x114407800905a6 0x10f41b0880300b2 0x6640280110012 0x1946c880a9126d))))) (q (q (q (q (w 0x223c0a283f91aca 0x216a029c0090006 0x14c43c4065923a 0x14e004800308da) (w 0x1d3a032c06510a9 0x1c3419284290726 0x1bbc204808d0cbe 0x264c06e905b1cf6)) (q (w 0x154402980651156 0x11b406681cb0b6a 0x28240db804501ea 0xdc02b822f0122) (w 0x646cc80cb05a6 0xc004843d0022 0x441b088051006 0x660178009087a))) (q (q (w 0x3d42b7892501b9 0xb4c11780110006 0x1644078009087a 0xb440288030032) (w 0xc23680688023 0xc13480110012 0x60417a40038012 0x106467080a704ea)) (q (w 0x3152004c6490486 0xccc05e845f06a2 0x32c12040118006 0x662d582d30e2e) (w 0xb6001854f1029 0x6ca017c0030a9d 0x54440240378426 0x14e0018266808b)))) (q (q (q (w 0x15e402bc9dd0a81 0xc10d4059852a 0x106001804080cb 0x1a6012801110d1) (w 0x16ac41085791689 0x1be001807b005a 0x1bc008c0111da5 0xc034807b0a4a)) (q (w 0x1bc2b8801080df 0xc034807b0a4a 0x8fc0b4401186c2 0x30a40308f4a80d3) (w 0x1964169813b0602 0x1be00189cc80c3 0x1c606a81c1013d 0x36c450e8a531e65))) (q (q (w 0x35400984dd0526 0x417c03788048027 0xc209801100f6 0x4640980411016) (w 0x200a020c00300d1 0x31ac5b540118022 0x1a60c3819d0342 0x74c02081ef001e)) (q (w 0x44001823b00f6 0x194c06287868023 0x46001801100f6 0x279419c8d9f0a81) (w 0xc0168671014a 0x442188025018a 0x2c62008c00300f6 0xb12012c003098a)))))) (q (q (q (q (q (w 0x74450340419bae 0x85c00689f680eb 0x27744f2899f0566 0x1e6001807b1ac6) (w 0x1f60078063215d 0x874503805903e1 0x4402987ef0ffe 0xc03c881500f6)) (q (w 0x9c02987fa80b3 0xefa02cc01100b2 0x60c0c94079810e 0x16c0d281a1130e) (w 0x6144cf405b8006 0x1f4031833b0342 0xc190805b001e 0x1e202dc07b102a))) (q (q (w 0x13475a837312a6 0x246403e81a50342 0x1ec190807700da 0x442026c46d0006) (w 0x164026407780f6 0x204a026c4fd1012 0x1343f34059804e 0x1e602987e6809b)) (q (w 0x44420820100e9 0x113c426407d89fa 0xc02d40818ff6 0x2bbc0c281a080b7) (w 0x35a40ea806d1136 0x1ec21e801100b6 0x5ac446405b8006 0x22445ba881511ee)))) (q (q (q (w 0x10f402d80e110c2 0x1b7c0018011004e 0xbdc02684fd00a6 0xca029c011004e) (w 0x14c3f587ff1ad2 0x204c0268011004e 0x71c4eb805680a7 0x15e001807b034a)) (q (w 0x10f45fa807b00f9 0x2104185802710a2 0x1f9c0018011089e 0x14c0408053009a) (w 0x18a4020404d8006 0x1ec2c88d63058e 0x272c43040418006 0x3fbc10f4053804e))) (q (q (w 0x9c029800b118a 0x20bc302883e8017 0x201a005c0270016 0x16ac10840538022) (w 0x1d2407e817d00aa 0x31a4633872d0dd2 0xaa409291351d06 0xc0dc84a50946)) (q (w 0x143426f838880ab 0x2ebc06880550a12 0x27a407b8303171e 0xd8402ac13b05a6) (w 0x44005880300a6 0xae44ed400b809a 0x6740d2803f0006 0xfe001807b044e))))) (q (q (q (q (w 0x2052026c0111082 0x134252805b8082 0x1d402d407d8016 0x2c026807b00fa) (w 0x2774039405b8006 0x225c039c00300f6 0xc00880270572 0x13402d88510082)) (q (w 0x1060058011004e 0x31646c0816b1091 0x212c4d98a070b06 0x13f442881f9109e) (w 0x1360018011004e 0xc15c80731029 0x2c0208053009a 0xc03d800c8083))) (q (q (w 0x33d40d9821313ee 0x97412a862d047a 0x1ec24d8797100a 0xc8c44e400d8006) (w 0x201477f89dd0856 0x104001807b001a 0xda005c00b00a6 0x17c11e81a500ae)) (q (w 0x1ec15c807f04aa 0x2c401400d8006 0xc4ee8a248017 0x2e0058812806f) (w 0x2042020c5bb04f1 0x272c3b0404d80f2 0x217c3288a4d1012 0x22c00888411d92)))) (q (q (q (w 0xc2c48a405b8006 0x259a02dc05b00e7 0x4402d883d180e 0x63a026c04d0016) (w 0xda02dc0030562 0x205c32c89b3052a 0x14c252807b0ad2 0x2044005804d0006)) (q (w 0xd9c4fb80a4806f 0x136001807b00be 0xc00581af00ed 0x2bc405b802080ef) (w 0x1dc3f340218006 0x1e67f7880880ef 0x443b0902910dd 0x6840f581b280fb))) (q (q (w 0x16c02681a500ae 0x18dc329800300f6 0x14c03c807d009b 0x14e00580771a0e) (w 0x29647f4804d107d 0x20dc01b8d071062 0x44029882f035e 0xc12a400b8016)) (q (w 0x1360018258806f 0x972029c00317a5 0xc06240578006 0x1de00180b280b7) (w 0x56a03cc003018d 0xc11d407d8006 0x206001823c80ff 0xb1a043c0031dfd)))))))) (q (q (q (q (q (q (w 0xc4a0408d8006 0x24e00182c28123 0x25a200fc003003d 0xc51140958006) (w 0x26e00189dc812f 0x1cda04ec00313f9 0xc501409f8006 0x28e00185268143)) (q (w 0x2902052c0031419 0xc49e40a78006 0x2b60018a6c8153 0x29e2058c00314e1) (w 0xc54b40b38006 0x2ee0018aaa8173 0x27da05ec003158d 0xc5e040c18006))) (q (q (w 0x31600189308187 0x3162063c0031601 0xc49940c98006 0x33e001828c819b) (w 0x1e8a068c0030ba9 0xc41540d38006 0x36e00188bc81b3 0x48a06ec00311b1)) (q (w 0xc15740df8006 0x3b600183ec81c3 0x2c6207ac0031721 0xc05b40f78006) (w 0x3e60018bfc816f 0x2de207ec0030571 0xc2d640ff8006 0x1ee001807a8203)))) (q (q (q (w 0x412083c003089d 0xc4d541058006 0x4460018876821f 0x592089c0030321) (w 0xc02441158006 0x45e00186668093 0x232a08cc00302bd 0xc0e9411b8006)) (q (w 0x47e0018a5c823b 0xea091c0030675 0xc027403b8006 0x2ae00180aa809f) (w 0x422092c00306bd 0xc39341098006 0x4a600183f0824f 0x392081c0030205))) (q (q (w 0x233485240038006 0x202a072c6230172 0x392440a412f8016 0x256403a4133825e) (w 0xb4c0058011100e 0x10f403d81330017 0x4cc09888128267 0x2d42098c12f1ac2)) (q (w 0x1ec00541338022 0x4cc40a88070056 0x4bc00880270b36 0x2d0440941318262) (w 0x2012098c12f0262 0x205201fc131007e 0x440964045808a 0x21240d78244825b))))) (q (q (q (q (w 0x200c01f88108263 0x4ce07e8052807f 0x119440785710031 0xfc09780450033) (w 0x1d424d844a826f 0x1a3400886d91082 0x23d426a800d0ce2 0x73c01f85e10b56)) (q (w 0x4dc005812f08ca 0x212203ac43d00f6 0x4dc0058075001a 0x204a005c07b087a) (w 0x2e005812f039e 0x2a006c0810365 0x1a3401f85e10072 0x4b4097400b825e))) (q (q (w 0x1b1446640398016 0x195431190a50172 0x4442e847d0ca6 0x394329407580f6) (w 0xe440940e580f6 0x4b423e80e4825b 0xe403a8a590ce2 0x2c097803f0bc2)) (q (w 0xe604c885c8017 0x204c00580110009 0x44300812e8023 0x302005c8030016) (w 0x47c08e807b00d2 0x97c4a7400b8016 0x202440887e70152 0x1844014011900e)))) (q (q (q (w 0x205426880a4807f 0x20144048807007e 0x3a008c80b0022 0x37201fc0cd0146) (w 0xa5408289b30936 0xfe03f8109007e 0x201a030c123001d 0x454026403f807e)) (q (w 0x1dc067406980f2 0x4240348ab9001e 0x202401f801080d3 0x192403f80688023) (w 0x353c09580ac807f 0x4ac7314069821a 0x39c07180a7001e 0x3e4208894f00d2))) (q (q (w 0x1f9c23180950152 0x117c120828280d3 0x2034401857305a6 0x1a409d8a390016) (w 0x202440388130022 0x201c01f88051016 0x43c45f40119012 0x2c036846d0246)) (q (w 0x268201fc41f011a 0x1964614830920e6 0xb4c3f3803f102a 0xfe40580111006) (w 0xfc40580551005 0x1ba201fc8050022 0x3bc0648c690202 0x32fc32c89b31952)))))) (q (q (q (q (w 0x1540648b8e80ab 0x15632c89b301de 0x3b4179809300c1 0x3a4001811b016e) (w 0x424324868d0fce 0x12463681048007 0xc2453e8bd680c3 0x203425287e91662)) (q (w 0x2e5403084df020a 0x44001800b0092 0x2024402880b007e 0x4604381968007) (w 0xfe007811500ad 0x269a030c0cd19d6 0xfa034c05f0306 0xb440340758182))) (q (q (w 0x126c05e881080ef 0x6cc40680a500d2 0x16c02980810232 0x3140378115001e) (w 0xfa03cc00b01fa 0xe44007403f819a 0x1ee0848119022a 0xc03b8079100d)) (q (w 0x1e602d813280ef 0x2362da8add1651 0x24e0f48cb313f1 0x62c2d490b30345) (w 0x194001409586a6 0x3bc064889e8133 0x1964252821500aa 0x31bc0468e6c80ab)))) (q (w 0x2eec0b989770f62 0x36c4d382cb026a 0x4606390830022 0x15fc89a81390125) (w 0x20442d585e92096 0x203417b851d0022 0x2c411440118016 0x23611386cb1cd2))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1117015865776136278),(2,14228111481),(3,66527433515093),(4,76774722510272391537655955),(5,229),(6,12013912236),(8,344397825525553668709509889090096464322585),(9,38388006967742993730560025),(10,15100198996),(11,831929559901816493596499083329),(12,569520428081300224720494927927),(15,12617588869),(16,1139529463719207058),(17,15101239449),(18,123709555384530),(19,17114497145),(20,8892344072203230396550),(21,123703179010133),(22,1745020),(23,2072789),(24,1013427024079863920),(25,684615321202122776),(26,954831297166606400),(27,12617924772),(28,136353669955668),(29,1843353),(31,117110606037126),(32,75260318180902386667020312),(33,139102516093015),(34,123703380148279),(35,4612235514763444789325),(36,12281454625),(37,1108012517093990535),(38,11946721428),(39,123709554892936),(41,12617924756),(42,314474552637028745772811083801),(43,12617810068),(44,17114792148),(45,1745045),(46,34155991786301098440450065),(48,14295728262),(50,1581080),(51,76473450434691447927611447),(52,132504104591495),(55,14295769252),(56,38388006963239394103189529),(57,16711123029),(58,12617662598),(59,74961665925795777704804436),(60,14295769266),(61,118210453495973),(62,160531650748420),(63,1499315),(64,1532083),(65,5476443726140886613743508215889926),(66,38387195238944507204976695),(67,16980123837),(68,508963389520404559),(69,16711688304),(70,139104396042433),(71,15101255764),(72,12617965732),(74,8523008325827754262608),(75,11946795156),(76,1117015861413724184),(77,15235252388),(78,9445872512250809188540),(79,1787960941527588882),(80,14295646382),(83,108314513014918),(85,1107991073731584147),(86,16577429652),(87,16711852215),(89,972895727750684819),(90,7047507517102942773384),(91,1253525),(92,16577429668),(93,16980041881),(94,5460799262299486199900),(95,1040432131183263807),(96,1220742),(97,288263915149049900),(99,2072723),(104,1107991623487553702),(105,118209782268054),(107,21104030014089462360109902238228889646),(108,4686035995257477783598),(111,8855464082210779242601),(112,12953510000),(120,963853893275656326),(121,8302016736649012117639),(122,14295769271),(123,120960776315090),(126,1581245),(127,12550701204),(129,125351036977176),(130,1499260),(131,1581209),(132,14429905031),(133,626466576952150700410548158672),(136,15235252372),(137,127005875183751),(138,1351813),(139,118761551241366),(140,1417381),(144,16979533911),(145,12617719941),(146,16174653576),(147,135252883775671),(148,117110270533765),(152,8301998720050673795136),(167,1085486271747956889),(168,139103321989175),(176,7896161332229927927872),(177,106114483273864),(184,127005875372168),(204,8892393607403165581487),(215,2040039),(225,1040432127760121943),(226,2576118579078961000193125115068422),(228,1035945570361876582),(234,7896161326732369788982),(243,127008694263944),(246,136904298913916),(249,963870384137904182),(251,9335137992517187461333),(254,1013427572224737344),(259,1139536058171293783),(268,8892344059559652221088),(270,9298113859840010592280),(274,12953460752),(277,959382179283705925),(282,314474553042879642188718202902),(283,1117016410968490048),(291,123709488111736),(297,1040455223477985413),(304,1842040971433844782),(312,104465886920854),(320,33539064520726),(342,120960776315027),(374,140200551833772),(388,4686035998007196393489),(389,8322211925),(425,15973802119),(428,14228095063),(432,8456708182),(448,314474553005990655443782287404),(462,15101239429),(468,8412584592953274302560),(473,572025879065714767),(487,572010484829167648),(498,123709488226487),(526,139104865656919),(529,3542202751401538994252),(537,117112150016204),(545,51682885181459),(560,118761551667353),(578,1080990369707925609),(603,15101247612),(608,123709353992340),(611,436900846740611104),(614,4685941425715099918383),(668,468429891147636781),(677,4685981937217938071569),(688,76775866424604137023455430),(707,4686036001857030864941),(708,123708011634800),(723,1135037413527888044),(733,4685909891720541642807),(745,15101239443),(751,140750441865361),(796,4685981957011966451797),(825,126459139006569),(833,14429659190),(886,213858904293420),(895,8486515684436188381248),(898,3318031),(902,3320765255823988736044),(907,572017630178107414),(924,217707194990636),(926,222105241501740),(964,3318097),(1008,9150233644883486449689),(1010,3320792278522472734724),(1041,9076649365211933098148),(1103,69827377741886),(1104,51682885672982),(1106,140200686117036),(1108,314474552415622775944287592494),(1112,572025879065534511),(1122,6174728277),(1129,119305065365528),(1142,977386682524008512),(1146,69827377872990),(1147,544997684231725141),(1152,8486529200182671515712),(1153,69827377872958),(1191,14832804046),(1222,563017030140936269),(1233,100615582834820),(1238,118761551667348),(1249,16712122581),(1253,4685909891719199383577),(1283,69827377856604),(1285,4685972942113311342617),(1295,563017031214440493),(1309,68727664648261),(1311,572019281996062758),(1317,117106310848599),(1324,14362312789),(1335,139104933036225),(1342,572025879736918108),(1354,17181909145),(1360,84122438541446),(1363,1153058410315129045),(1370,9076770979995400183955),(1372,118209782145156),(1375,495453140528439334),(1377,1153045212618424494),(1396,105011884302430),(1397,4612194982366663966756),(1401,68726725288027),(1407,8855473099851636269140),(1414,16711950529),(1416,76775645023129110087983270),(1423,116556286443604),(1425,55313042229327946379411543),(1440,16712081633),(1442,4686036006805437251688),(1455,9408924968811891458255),(1487,391851654649405465),(1491,120411020501140),(1492,4686036006805437218917),(1494,572019281996062790),(1503,572025879736918076),(1515,4132476041012858945552),(1516,1040453574210543826),(1524,563007134804615245),(1530,1139528367697559616),(1535,990910679573217433),(1536,468429892825489444),(1547,572024229395554336),(1548,572025876515348512),(1579,8522967767039607234585),(1582,1040450275608494216),(1590,563003286044188704),(1609,8523395679932774531204),(1617,8522967772538641850423),(1620,68726255427661),(1623,2619698896935045136423),(1628,1107989974220161199),(1634,17181909205),(1638,572025879736934494),(1653,14295408774),(1660,69825095983126),(1661,314474552378742799696000426038),(1667,2040023),(1673,508966138433806372),(1682,9445818456959444811991),(1685,7933050311282242281606),(1709,1459212463857246217),(1716,4686035998007800373303),(1728,572025879736934462),(1736,118761216065689),(1776,743156068171702373),(1780,508963937866588197),(1781,132506654728328),(1782,1040435979809603750),(1799,4686035998007800537120),(1808,17114800353),(1811,423386199433338905),(1813,139104932864213),(1819,17114800321),(1829,140754199298102),(1835,4685909894469454929945),(1846,544996034964398118),(1848,4612231016111485501508),(1883,999917878961578119),(1885,572017629976780822),(1887,38386900045993434027507756),(1899,139104932995255),(1921,67103352950413652806238343),(1922,3542193746401240399948),(1925,4686022496006420889679),(1927,563017030409134125),(1932,120960574496901),(1938,4686036006804967432240),(1963,69827377856572),(1965,4686036006804967137335),(1989,1819524072808636460),(1997,14295498905),(2012,9371981942711529709673),(2013,4685981958111276572727),(2033,6752310062980900307046),(2036,4686036006804967399511),(2042,68726725025851),(2045,4686022496006420889647),(2046,139104932995288),(2081,16174760113),(2085,4169432591651031146543),(2095,436896996973273113),(2113,1196169),(2123,4685981960860726730799),(2133,16711606425),(2138,37782363340203724858834988),(2145,100061396803607),(2184,11812520089),(2202,69826370822199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720998 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2540d183dd0449 0x23440880750316 0x420c07e8011101e 0x2344084011818e) (w 0x205400885730ce6 0x2c17b880d00aa 0x4603b80990006 0x15603d80c100ad)) (q (w 0x1d607e88030212 0x1d203bc0e11005 0x202440580030022 0x20403481b28007) (w 0x3f403c803f0232 0x204a008c05b00de 0x2c40640038006 0x20246838002807f))) (q (q (w 0x81c6b488148007 0x1a60058881108e 0xab4219834d001d 0x53c78c8d9117fe) (w 0x1074001407588f2 0x2fd4169808480f7 0x1ec00184dd087a 0x35a4001407b902a)) (q (w 0x161c1c080d88103 0x227c47a84cd05ae 0xc26e884d1202 0x204005851d0a92) (w 0x1ee001806900f6 0x10f45fa8ca310b1 0x205403d802f0006 0x28203dc0030616)))) (q (q (q (w 0x366f58125001a 0x1ec0018d691009 0x10f405d81f280f7 0xc40988150066) (w 0x85c888403380f6 0x20603f80a10302 0x5a042c00b106a 0x26347c583810f12)) (q (w 0x23d416785b50b0e 0x13742b7851d113e 0x21442b40178cb2 0x20d40248e0f0fea) (w 0x5e005801710fe 0x191c09480ab001d 0x1b400640858226 0x20e2006c081106e))) (q (q (w 0x360068887010a 0x137443e81c31069 0x131c42c40818016 0x137402481c309ba) (w 0x5c3f3800d1006 0x4a44d18116801b 0x15bc003816111da 0x5e0058847087a)) (q (w 0x20b400b81c31091 0x3626e800d0fda 0x13740c08ae904e1 0x1fc09489a30142) (w 0x5c1e7885c802f 0x213441d80490ff6 0x1ec0018033001a 0x10f408281f2801b))))) (q (q (q (q (w 0x5e001807b1026 0x142c184849f17ad 0x4ec4c68c171cae 0x201432c800309ba) (w 0x234a006c017001a 0x210442d8ffd1396 0x2964325802d102a 0xce001843d001a)) (q (w 0xcc01781051079 0x216c76b882e805f 0x2964019802f102a 0xbe0068003087a) (w 0x253c2d383e70331 0x28407b8097042e 0x1894313800b00b6 0x212c019c4771386))) (q (q (w 0x19c400680031ad2 0x16ec3f74085805e 0x35a40208840811b 0x228442040418006) (w 0xc26e80d51ad2 0x3404280410127 0x19c40194041805e 0xcc05788388067)) (q (w 0xce020802f001a 0x137440180490a11 0x20b2042c807094a 0x21604287ed2156) (w 0x21409d83cf100d 0x10401988050006 0x2052006c00d005e 0x2042017c003083a)))) (q (q (q (w 0x2052008c00d0022 0xc2c42e80338242 0x1da008c0110006 0xc008806500e2) (w 0x36006808b001a 0x2efc579898d19f5 0x196426e85731e16 0x2fc44440118af6)) (q (w 0x2840c08ccd113e 0xfc008883b00fe 0x3400184dd00f6 0x35a44204041802e) (w 0x1c431c806880e3 0x215c47b808080d3 0x2bfa038c00b1102 0x1c0ea88f50386))) (q (q (w 0x178426e843d0ae6 0x20ec0248c6c80ef 0x1c403b884d10ba 0x5c020806909ba) (w 0x331400bc00d0006 0x178401686710dba 0x3eea016c68d001a 0x296458f884109ba)) (q (w 0x10f400680170c96 0x20ba020c02d0006 0x15b426e80411646 0x192c52c8b1f10ae) (w 0xc21e800d002e 0x1fb2020c00b005a 0xc0498a95011a 0x19c436e802d002e)))))) (q (q (q (q (q (w 0x1a3400685e10082 0xb47f48e4a805b 0x19c436e80170006 0x1a3400685e10082) (w 0x1b1c04e89c2802f 0x2c2f08815010e 0xb600b800d005e 0x34016801300c9)) (q (w 0x20d2009c0170006 0x20ea017c00b01ea 0x4c017801101ea 0xb400b800d0006) (w 0x16c05689c28027 0x4e00b801301fa 0x2174363809d14dd 0xc2c40a80870066))) (q (q (w 0x5c00685e10006 0x29f2016c00b0026 0x41c17b8103043a 0x215a017c00b0ce2) (w 0x201a020c00b1c4e 0x10626e80410c72 0x215c41a80df000d 0x1f82032c00b1102)) (q (w 0x217441d8c6d0bbe 0x1b5c02080650022 0x19c42f084dd0d1a 0x5c009802d005e) (w 0x21f2008c003001a 0x216200bc00b1fd2 0x5c26e8639199a 0x4c0168011035e)))) (q (q (q (w 0xe4058003001a 0x3492006c0670709 0x1b2423283f90216 0x11a008c00b03ee) (w 0x51401040138ade 0x1f9c0018469018e 0x2a8200bc809102a 0x5140278f030166)) (q (w 0x227c26a8469016e 0x5c34182d30006 0x201200bc7e71012 0x4440a4021820e) (w 0x13ac00688148023 0x36001801109de 0xc27e8ca90845 0xfc481889f076a))) (q (q (w 0x34001808f05a6 0x410c08a80fe801b 0x460608029001e 0x30400880eb0011) (w 0x42400184650d1a 0x201400682f71006 0x3f410c8ac28013 0xc11386d50296)) (q (w 0x264048009001b 0xc1c02881ff02e1 0x9dc065804901f6 0x191c0c482730596) (w 0x24408401180fe 0x324c75b8d2a8013 0x8c403402997b2 0x1f9c00480030056))))) (q (q (q (q (w 0x8601087e68047 0x2e7a011c0231025 0xb4c50582350aaa 0xfc401802d8e2e) (w 0x201401980092186 0x315c0e4402f8012 0x3aec1368b9f0aaa 0x10f40f980d505a6)) (q (w 0x2406a802c8083 0x414020402d807e 0x27c30f40418012 0x3afc39c840b0886) (w 0x4c45883b30e1a 0x4460c880f0a3a 0xb417b802f0092 0xfc00486591e1e))) (q (q (w 0x3401740098082 0xc2c48804801b 0x204c0118009001a 0x245a080028013) (w 0xb2c6c040099022 0x3655f817304e6 0x2441a8f5b10f9 0x1ac62e40118016)) (q (w 0xc232801907f6 0x242a587d30012 0x4e4098803002e 0x2c446f64017820a) (w 0x12141f28189069e 0x242f080030d1a 0x5200cc00b00fe 0x29f47859097216a)))) (q (q (q (w 0x306450f803f0af6 0x12400480030032 0x204c00980170cb2 0xb4c6c080088027) (w 0x341c0094015901e 0x54441a40139012 0x13f444188470752 0x4c02240178016)) (q (w 0x201200cc8030006 0x1c7c03e40238026 0x7c0b1402d8dda 0x2ae4402812701a2) (w 0x39b2017c64901a6 0x62437f80090b56 0x8dc00c802f02e6 0x4c00181fd002e))) (q (q (w 0xc00981fd03da 0x15c45d4803e802f 0x6600b80090b56 0x2ad427781110ac1) (w 0x79c12990830052 0x17843468645069e 0x203c00184650012 0x15ec7ab8295020e)) (q (w 0x64011803f0012 0x341c4264019802e 0xc00c82470026 0x42402a88048033) (w 0x242bd8f57052a 0x6400b8013007e 0x5e1a980608027 0xcc009c0131011))))))) (q (q (q (q (q (q (w 0x186c00081c48033 0x28ec6008533005a 0xa6415085b31d7e 0x281c7ab8903113e) (w 0x1964009857b0ae6 0xb4c00c80091eb6 0x20a011c803007e 0xcac6ad80010036)) (q (w 0x227c17c85f307be 0x22a43b6878b0e0a 0x2bac60082610e7a 0xa64001802b09fa) (w 0x15ec32c8ffb0542 0x242b980130032 0x40a980908003 0x281c7ab8f0b052a))) (q (q (w 0x2401f857b0ae6 0x8c02480190cb2 0x30c51d85388003 0xc01584fd01ae) (w 0x15ec32c8ffb1e16 0x242b980130032 0x406a8cf90502 0x64004857b1eae)) (q (w 0x5c41b401b8026 0x16a42d5801b03aa 0x3d5c14a8021168a 0x2401f857b0ae6) (w 0x400c8013087a 0x1fc02d80528003 0x15ec7ab8295100e 0xc0158009007e)))) (q (q (q (w 0x600080190026 0x189432940179026 0x5c0018473004a 0x6e1ac80128033) (w 0x32ba00ac1af002a 0x28fc16a82cf0412 0x20dc5d68d811e4a 0x5c0d78011002a)) (q (w 0x4600c80090036 0x4c21e84b70005 0x8dc7158034802b 0xc27e830b102a) (w 0x22000c0010026 0x444024019977e 0xa546f080b88037 0x2a9c01f857b0032))) (q (q (w 0x4004801b0da6 0x203c00880170006 0x344a00dc017035e 0x133489a80c3037a) (w 0x15ec2b680190b56 0x10f400188470262 0x2c3400580090026 0x6c40180010006)) (q (w 0x32000c011002e 0x18f403f85ab0ada 0x540048001002e 0x5c0d7803f101e) (w 0x292c001c3610003 0x164098001000a 0x29a004c0031025 0x36441ba812b069a))))) (q (q (q (q (w 0x2e9c1c283e700ea 0x11e42308f9b00da 0x20443f3800d80b6 0xb41ec8de88023) (w 0x2bcc7fa801d0fca 0x2247388d132096 0x1c28e80110af6 0x39c43fc40118ade)) (q (w 0xe143ff832316be 0x130401d8ba70876 0x444058471098a 0xe402d80050a3a) (w 0x2401f856f000e 0x202a008c8030002 0x482f805b0062 0x196c5f48f048027))) (q (q (w 0xa8450f8de90cfe 0x742bd8ff5005a 0x39c468980892096 0x1c28e80130af6) (w 0x44401905f0ade 0x142b780070072 0x204c0008009007e 0x1fc1778cb8800b)) (q (w 0x440b40098c86 0x4400480a08023 0xd82002c00500fe 0xe40138fb9000e) (w 0x2c0008549000a 0x2403f80a0800b 0x160028812800f 0xe7484180f3001d)))) (q (q (q (w 0x16c2e98ba7135a 0x20442b9805c8013 0x202c0a087d3101a 0x1401d8f9b001a) (w 0x200c01387e70016 0x11c4004400b8022 0x200c013905f1016 0x204c00580110006)) (q (w 0x223400380268013 0x208c00f40078002 0x191c03f81150342 0xf4675400b8312) (w 0x46401b804d016a 0x37b4008802705da 0x1400381891fc6 0x1e000800900fe))) (q (q (w 0x268c03180b50245 0x3f8c0058ab8801b 0x403f88890312 0x26c02580f08017) (w 0x34005864300ae 0x37b444a82ed0232 0x1fc44481891fc6 0x400280070012)) (q (w 0x37b417681191046 0x225444486430312 0x14004807f000e 0x18dc4e140058002) (w 0x1e40380050022 0x12004c00500e6 0x129446288091a0e 0x202a003c0070012)))))) (q (q (w 0x1400380111c42 0x4944524005900a 0x3f4030831900be 0x4400282270d7e) (w 0x1e00088110072 0x54c05e822b15d5 0x1e4037805b0c66 0x10c40a803f0ae6)) (q (w 0x1c01c80050006 0x162001c8130002 0xe0088003083e 0xc0028e37102d) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h20 h28 h44 h58 h59 h64 h79 h92 h100 h116 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720998 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3964 u15 15) u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1190,Z2061,Z2900⟩,⟨⟨Z370,Z4145,Z370,Z370⟩,(R u21 Z1452 21),Z2268,Z3199⟩,⟨Z595,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2439,Z3373⟩,⟨(R u84 Z967 84),(R u101 Z1891 101),Z2767,Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4042,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z1221 84),Z2122,(R u121 Z2935 121)⟩,⟨(R u65 Z443 65),Z1515,Z2335,Z3257⟩,⟨(R u78 Z700 78),(R Z1658 u92 92),(R u121 Z2516 121),Z3489⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),(R u101 Z1939 101),Z2799,Z3755⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4068,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1274 121),Z2183,(R u121 Z3037 121)⟩,⟨(R u78 Z502 78),(R u78 Z1542 78),Z2366,Z3300⟩,⟨(R u78 Z814 78),Z1782,(R (R Z2589 u116 116) u122 122),Z3545⟩,⟨(R u21 Z1085 21),(R u101 Z1987 101),(R Z2832 u53 53),Z3823⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4123,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1353,Z2252,(R u57 Z3118 57)⟩,⟨Z541,(R Z1579 u15 15),Z2394,Z3316⟩,⟨(R u84 Z921 84),(R u100 Z1849 100),(R Z2641 u116 116),Z3612⟩,⟨(R u21 Z1141 21),(R Z2034 u36 36),Z2859,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3971 u15 15) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1197,(R u57 Z2074 57),(R Z2907 u116 116)⟩,⟨⟨Z400,Z4151,Z400,Z400⟩,(R u21 Z1462 21),(R u37 Z2278 37),(R Z3209 u122 122)⟩,⟨(R Z612 u92 92),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3425⟩,⟨(R u84 Z971 84),(R u37 Z1906 37),(R Z2774 u53 53),Z3694⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4048,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1227 84),(R (R (R Z2142 u10 10) u58 58) u170 170),(R u121 Z2939 121)⟩,⟨(R u78 Z486 78),(R Z1525 u14 14),Z2346,Z3261⟩,⟨(R u78 Z710 78),Z1732,Z2548,Z3498⟩,⟨(R u21 Z1050 21),(R u37 Z1959 37),Z2806,Z3769⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4072,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1293,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3041 121)⟩,⟨Z509,(R u78 Z1546 78),(R u78 Z2370 78),Z3304⟩,⟨(R u78 Z818 78),(R u100 Z1796 100),Z2594,Z3550⟩,⟨(R u85 Z1106 85),(R u101 Z1997 101),Z2840,Z3866⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4129,(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2256,(R u121 Z3138 121)⟩,⟨Z548,Z1586,(R Z2408 u15 15),Z3321⟩,⟨(R u84 Z925 84),(R u100 Z1862 100),(R Z2645 u116 116),Z3635⟩,⟨(R Z1154 u151 151),(R u100 Z2044 100),Z2878,Z3923⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3977 u15 15) u79 79),Z35,Z35⟩,(R Z1205 u20 20),(R u121 Z2093 121),(R Z2911 u116 116)⟩,⟨⟨Z404,Z4164,Z404,Z404⟩,(R u85 Z1488 85),(R u37 Z2290 37),Z3226⟩,⟨(R Z616 u92 92),Z1641,Z2483,Z3441⟩,⟨Z982,(R u37 Z1911 37),Z2790,Z3704⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4055,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u57 Z1242 57),Z2158,(R u121 Z2943 121)⟩,⟨(R u78 Z492 78),(R u78 Z1532 78),(R Z2354 u14 14),Z3292⟩,⟨(R u78 Z721 78),(R u100 Z1750 100),Z2560,Z3505⟩,⟨(R u85 Z1066 85),(R u37 Z1970 37),Z2814,Z3795⟩⟩,⟨⟨⟨Z141,Z4078,Z141,Z141⟩,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2217,(R (R Z3101 u92 92) u122 122)⟩,⟨Z520,Z1558,(R u78 Z2374 78),Z3308⟩,⟨Z822,(R u100 Z1800 100),Z2607,Z3561⟩,⟨(R u85 Z1111 85),Z2011,Z2850,Z3895⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4133,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R Z1388 u92 92),(R u100 Z2260 100),Z3158⟩,⟨(R Z560 u79 79),(R Z1600 u79 79),Z2414,Z3326⟩,⟨(R Z934 u81 81),(R (R u100 Z1868 100) u116 116),Z2652,Z3645⟩,⟨(R u85 Z1166 85),(R u100 Z2049 100),(R (R Z2884 u64 64) u184 184),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4034,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1217,(R u121 Z2106 121),(R u57 Z2926 57)⟩,⟨(R u1 Z421 1),Z1504,Z2325,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z650 78),(R Z1654 u92 92),Z2487,Z3471⟩,⟨(R u84 Z1027 84),(R u101 Z1933 101),Z2794,Z3747⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4061,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1256 u17 17),(R Z2168 u122 122),(R u121 Z3027 121)⟩,⟨(R u78 Z498 78),(R u78 Z1538 78),(R u78 Z2359 78),Z3296⟩,⟨Z795,Z1755,(R (R Z2567 u58 58) u178 178),Z3521⟩,⟨(R u21 Z1078 21),(R u37 Z1974 37),Z2825,Z3816⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4117,(R u100 Z174 100),(R u100 Z174 100)⟩,(R (R Z1338 u92 92) u122 122),Z2221,(R u57 Z3106 57)⟩,⟨Z532,Z1571,Z2385,Z3312⟩,⟨Z903,Z1811,(R (R Z2616 u59 59) u179 179),Z3604⟩,⟨(R u21 Z1130 21),Z2025,(R Z2854 u117 117),Z3908⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u15 15),Z4139,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R Z1392 u92 92),(R u100 Z2264 100),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1608,(R Z2430 u79 79),Z3352⟩,⟨Z956,(R u37 Z1875 37),Z2753,Z3663⟩,⟨(R u85 Z1170 85),(R u100 Z2054 100),Z2889,Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3965 u15 15) u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1191,Z2064,Z2901⟩,⟨⟨(R Z374 u136 136),Z4146,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u21 Z1456 21),(R u100 Z2269 100),(R Z3205 u122 122)⟩,⟨Z598,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2444,Z3378⟩,⟨(R u84 Z968 84),(R u101 Z1895 101),Z2768,Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4043,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1223,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨(R u65 Z446 65),Z1518,Z2340,Z3258⟩,⟨(R u78 Z702 78),Z1712,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3491⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),(R u101 Z1941 101),(R Z2802 u117 117),Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4069,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u121 Z1277 121),Z2185,(R u121 Z3038 121)⟩,⟨(R u78 Z503 78),(R u78 Z1543 78),Z2367,Z3301⟩,⟨(R u78 Z815 78),Z1785,(R (R Z2591 u116 116) u122 122),Z3546⟩,⟨(R Z1102 u150 150),(R u101 Z1988 101),Z2837,Z3824⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4124,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1355,Z2253,(R Z3129 u53 53)⟩,⟨Z542,Z1580,Z2399,Z3317⟩,⟨(R u84 Z922 84),(R u100 Z1851 100),(R Z2642 u116 116),Z3613⟩,⟨(R u21 Z1142 21),(R Z2036 u36 36),Z2862,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3972 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1202,(R u57 Z2076 57),(R Z2908 u116 116)⟩,⟨⟨Z401,Z4152,Z401,Z401⟩,(R u85 Z1475 85),(R u37 Z2281 37),(R Z3210 u122 122)⟩,⟨Z613,Z1634,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3427⟩,⟨(R u84 Z972 84),(R u37 Z1907 37),(R Z2775 u53 53),Z3696⟩⟩,⟨⟨⟨Z87,Z4049,Z87,Z87⟩,Z1232,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u121 Z2940 121)⟩,⟨Z488,Z1527,(R Z2351 u14 14),Z3262⟩,⟨(R u78 Z713 78),(R (R Z1734 u33 33) u36 36),Z2551,Z3500⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1960 37),Z2811,Z3773⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4075,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3052⟩,⟨Z512,Z1553,(R u78 Z2371 78),Z3305⟩,⟨(R u78 Z819 78),(R u100 Z1797 100),Z2600,Z3553⟩,⟨(R u85 Z1107 85),(R u101 Z1998 101),Z2841,Z3868⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4130,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u100 Z2257 100),(R u121 Z3143 121)⟩,⟨Z554,Z1588,Z2409,Z3322⟩,⟨Z926,(R (R u100 Z1865 100) u116 116),Z2646,Z3639⟩,⟨(R u85 Z1156 85),Z2045,(R (R Z2880 u64 64) u184 184),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z3978 u15 15) u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z1213 84),(R u121 Z2096 121),(R u57 Z2923 57)⟩,⟨⟨Z405,Z4165,Z405,Z405⟩,Z1496,(R Z2299 u173 173),Z3227⟩,⟨(R Z617 u92 92),Z1642,Z2484,Z3443⟩,⟨(R Z988 u81 81),(R u37 Z1913 37),Z2791,Z3742⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4056,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 Z1245 57),(R Z2164 u122 122),(R u121 Z2944 121)⟩,⟨Z495,Z1533,(R Z2355 u14 14),Z3293⟩,⟨(R u78 Z723 78),(R u100 Z1752 100),(R (R Z2562 u58 58) u178 178),Z3506⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1971 37),Z2815,Z3810⟩⟩,⟨⟨⟨Z146,Z4114,Z146,Z146⟩,Z1331,Z2218,(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨Z521,Z1560,(R u78 Z2375 78),Z3309⟩,⟨Z883,(R u100 Z1801 100),Z2610,Z3598⟩,⟨(R u85 Z1112 85),Z2019,Z2851,(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4134,(R u78 Z284 78),(R u78 Z284 78)⟩,(R Z1389 u92 92),Z2261,Z3166⟩,⟨(R Z564 u79 79),Z1601,Z2416,Z3327⟩,⟨Z936,(R (R u100 Z1869 100) u116 116),Z2658,Z3649⟩,⟨(R u85 Z1167 85),(R u100 Z2050 100),(R (R Z2885 u64 64) u184 184),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4035,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1218,(R u121 Z2109 121),(R u57 Z2927 57)⟩,⟨(R (R Z429 u10 10) u137 137),Z1507,Z2329,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z651 78),(R Z1655 u92 92),Z2488,Z3473⟩,⟨(R (R u84 Z1036 84) u92 92),(R u101 Z1934 101),Z2795,Z3749⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4062,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 Z1265 121),(R Z2169 u122 122),(R u121 Z3028 121)⟩,⟨Z499,Z1539,Z2361,Z3297⟩,⟨Z796,Z1758,Z2574,Z3522⟩,⟨(R u21 Z1080 21),(R Z1983 u167 167),Z2826,Z3817⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4120,(R u84 Z175 84),(R u84 Z175 84)⟩,(R Z1339 u122 122),Z2222,(R u57 Z3111 57)⟩,⟨(R Z533 u15 15),(R Z1574 u15 15),Z2387,Z3313⟩,⟨(R (R Z904 u17 17) u20 20),(R Z1817 u97 97),(R (R Z2618 u59 59) u179 179),Z3608⟩,⟨(R u21 Z1131 21),Z2026,(R Z2855 u117 117),Z3909⟩⟩,⟨⟨⟨Z332,Z4140,Z332,Z332⟩,Z1393,Z2265,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1609,(R Z2434 u79 79),Z3353⟩,⟨(R (R Z957 u17 17) u20 20),(R u37 Z1879 37),Z2764,Z3665⟩,⟨(R u85 Z1171 85),(R u100 Z2055 100),Z2894,Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3966 u15 15) u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1192,(R u57 Z2067 57),Z2905⟩,⟨⟨(R Z376 u136 136),Z4147,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u21 Z1458 21),Z2272,(R Z3206 u122 122)⟩,⟨Z600,(R (R Z1630 u64 64) u160 160),Z2450,Z3388⟩,⟨(R u84 Z969 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2770,Z3690⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4046,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z1225 84),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨(R u65 Z447 65),(R Z1521 u14 14),Z2341,Z3259⟩,⟨(R u78 Z708 78),Z1729,Z2541,Z3495⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),Z1957,(R Z2803 u117 117),Z3757⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4070,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1280 121),Z2188,(R u121 Z3039 121)⟩,⟨(R u78 Z504 78),Z1544,(R u78 Z2368 78),Z3302⟩,⟨(R u78 Z816 78),(R (R Z1787 u33 33) u36 36),(R Z2592 u122 122),Z3547⟩,⟨(R u85 Z1103 85),(R u101 Z1995 101),Z2838,Z3825⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4125,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1358,(R u100 Z2254 100),(R u121 Z3132 121)⟩,⟨Z546,Z1583,(R Z2404 u15 15),Z3318⟩,⟨(R u84 Z923 84),(R u100 Z1853 100),(R Z2643 u116 116),Z3632⟩,⟨(R u21 Z1143 21),(R u100 Z2042 100),Z2863,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3973 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1203 u20 20),(R u57 Z2080 57),Z2909⟩,⟨⟨Z402,Z4153,Z402,Z402⟩,(R u85 Z1482 85),(R u37 Z2284 37),Z3211⟩,⟨(R Z614 u92 92),Z1636,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3428⟩,⟨Z980,(R u37 Z1908 37),(R Z2776 u53 53),Z3701⟩⟩,⟨⟨⟨Z88,Z4050,Z88,Z88⟩,Z1235,Z2152,(R u121 Z2941 121)⟩,⟨Z489,(R u78 Z1529 78),(R Z2352 u14 14),Z3263⟩,⟨(R u78 Z718 78),(R (R Z1735 u33 33) u36 36),Z2553,Z3501⟩,⟨(R u85 Z1060 85),(R u37 Z1961 37),Z2812,Z3774⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4076,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3099 u116 116) u122 122)⟩,⟨Z515,Z1554,Z2372,Z3306⟩,⟨Z820,(R u100 Z1798 100),Z2604,Z3557⟩,⟨(R u85 Z1108 85),(R u101 Z2000 101),Z2842,Z3871⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4131,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u100 Z2258 100),(R u121 Z3144 121)⟩,⟨Z558,Z1592,Z2411,Z3323⟩,⟨Z927,(R u100 Z1866 100),Z2648,Z3641⟩,⟨(R u85 Z1157 85),Z2046,(R (R Z2881 u64 64) u184 184),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z3979 u15 15) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z1214 84),(R u121 Z2100 121),(R u57 Z2924 57)⟩,⟨⟨Z406,Z4166,Z406,Z406⟩,Z1500,(R u101 Z2304 101),Z3231⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1647,Z2485,Z3447⟩,⟨(R u84 Z1016 84),(R Z1931 u166 166),Z2792,Z3745⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4057,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u57 Z1248 57),(R Z2166 u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u78 Z496 78),(R u78 Z1536 78),Z2356,Z3294⟩,⟨Z777,(R u100 Z1753 100),(R (R Z2563 u58 58) u178 178),Z3517⟩,⟨Z1076,(R u37 Z1972 37),Z2823,Z3811⟩⟩,⟨⟨⟨Z152,Z4115,Z152,Z152⟩,(R (R Z1336 u92 92) u122 122),Z2219,(R (R (R Z3104 u92 92) u116 116) u122 122)⟩,⟨Z522,Z1562,Z2382,Z3310⟩,⟨Z900,Z1808,Z2613,Z3602⟩,⟨Z1128,Z2020,Z2852,Z3902⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4137,(R u78 Z287 78),(R u78 Z287 78)⟩,(R Z1390 u92 92),Z2262,Z3168⟩,⟨Z565,(R Z1603 u79 79),Z2420,Z3328⟩,⟨Z953,(R (R u100 Z1870 100) u116 116),(R (R Z2670 u20 20) u36 36),Z3651⟩,⟨(R u85 Z1168 85),Z2051,Z2887,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4040,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z1219 84),(R Z2112 u97 97),(R u57 Z2928 57)⟩,⟨(R u65 Z434 65),Z1511,Z2330,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z654 78),Z1656,(R u57 Z2490 57),Z3475⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),(R u101 Z1936 101),Z2796,Z3752⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4063,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u121 Z1268 121),Z2170,(R u121 Z3029 121)⟩,⟨Z500,(R u78 Z1540 78),(R u78 Z2362 78),Z3298⟩,⟨Z797,(R Z1763 u97 97),Z2586,Z3524⟩,⟨(R u21 Z1081 21),(R u101 Z1985 101),(R Z2829 u53 53),Z3820⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4121,(R u100 Z176 100),(R u100 Z176 100)⟩,(R (R Z1340 u92 92) u122 122),Z2250,(R u57 Z3112 57)⟩,⟨(R Z534 u15 15),Z1575,Z2388,Z3314⟩,⟨(R (R Z906 u17 17) u20 20),(R u100 Z1846 100),(R (R Z2619 u59 59) u179 179),Z3610⟩,⟨(R u21 Z1133 21),Z2031,(R Z2856 u117 117),Z3910⟩⟩,⟨⟨⟨Z336,Z4141,Z336,Z336⟩,Z1447,(R u100 Z2266 100),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1614,Z2435,Z3357⟩,⟨(R (R Z959 u17 17) u20 20),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2765,Z3666⟩,⟨Z1180,(R u100 Z2056 100),Z2895,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z3970 u15 15) u79 79),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1196,(R u57 Z2070 57),(R Z2906 u116 116)⟩,⟨⟨Z399,Z4150,Z399,Z399⟩,(R u21 Z1461 21),Z2276,(R Z3207 u122 122)⟩,⟨Z602,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3424⟩,⟨(R u84 Z970 84),Z1905,Z2771,Z3692⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4047,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z1226 84),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u121 Z2938 121)⟩,⟨Z455,(R Z1524 u14 14),Z2343,Z3260⟩,⟨(R u78 Z709 78),Z1730,Z2547,Z3496⟩,⟨(R u21 Z1044 21),Z1958,(R Z2804 u117 117),Z3767⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4071,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1288,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3040 121)⟩,⟨Z505,(R u78 Z1545 78),Z2369,Z3303⟩,⟨(R u78 Z817 78),(R (R Z1788 u33 33) u36 36),(R (R Z2593 u116 116) u122 122),Z3548⟩,⟨(R u85 Z1104 85),(R u101 Z1996 101),Z2839,Z3854⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4126,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2255,(R u121 Z3137 121)⟩,⟨Z547,Z1584,(R Z2406 u15 15),Z3319⟩,⟨(R u84 Z924 84),(R u100 Z1859 100),(R Z2644 u116 116),Z3633⟩,⟨(R u21 Z1144 21),(R u100 Z2043 100),Z2869,(R (R Z3919 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z3974 u15 15) u79 79),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z1204 u20 20),(R Z2086 u33 33),(R Z2910 u116 116)⟩,⟨⟨Z403,Z4163,Z403,Z403⟩,(R u85 Z1487 85),(R u37 Z2287 37),Z3225⟩,⟨(R Z615 u92 92),Z1640,Z2482,Z3430⟩,⟨Z981,(R u37 Z1910 37),(R Z2778 u53 53),Z3703⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4054,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 Z1239 57),Z2156,(R u121 Z2942 121)⟩,⟨(R u78 Z491 78),Z1530,(R Z2353 u14 14),Z3291⟩,⟨(R u78 Z720 78),(R u100 Z1749 100),Z2557,Z3503⟩,⟨(R u85 Z1062 85),(R u37 Z1969 37),Z2813,Z3794⟩⟩,⟨⟨⟨Z139,Z4077,Z139,Z139⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2215,(R (R (R Z3100 u92 92) u116 116) u122 122)⟩,⟨Z516,Z1557,(R u78 Z2373 78),Z3307⟩,⟨Z821,(R u100 Z1799 100),Z2606,Z3560⟩,⟨(R u85 Z1109 85),Z2009,Z2849,Z3872⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),Z4132,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,Z1384,Z2259,(R u121 Z3150 121)⟩,⟨(R Z559 u79 79),Z1597,Z2413,Z3325⟩,⟨Z929,(R (R u100 Z1867 100) u116 116),Z2649,Z3644⟩,⟨(R u85 Z1159 85),(R u100 Z2048 100),(R (R Z2883 u64 64) u184 184),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3980 u15 15) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z1215 84),(R u121 Z2102 121),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z420 1),Z4167,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1501,(R u101 Z2313 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1653 u92 92),Z2486,Z3449⟩,⟨(R u84 Z1018 84),(R u101 Z1932 101),Z2793,Z3746⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4058,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1251 57),(R Z2167 u122 122),(R u121 Z3026 121)⟩,⟨(R u78 Z497 78),Z1537,Z2358,Z3295⟩,⟨Z794,(R u100 Z1754 100),(R (R Z2565 u58 58) u178 178),Z3519⟩,⟨(R u21 Z1077 21),(R u37 Z1973 37),Z2824,Z3814⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4116,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R (R Z1337 u92 92) u122 122),Z2220,Z3105⟩,⟨Z528,Z1566,Z2383,Z3311⟩,⟨Z901,Z1810,(R (R Z2615 u59 59) u179 179),Z3603⟩,⟨Z1129,Z2021,(R Z2853 u117 117),Z3903⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4138,(R u78 Z288 78),(R u78 Z288 78)⟩,(R Z1391 u92 92),(R u100 Z2263 100),Z3178⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1606,Z2425,Z3351⟩,⟨Z954,(R u37 Z1873 37),(R (R Z2671 u20 20) u36 36),Z3661⟩,⟨(R u85 Z1169 85),Z2052,Z2888,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4041,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z1220 84),Z2117,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u65 Z441 65),Z1513,Z2332,Z3246⟩,⟨(R u78 Z698 78),(R Z1657 u92 92),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3488⟩,⟨(R (R u84 Z1038 84) u116 116),(R u101 Z1937 101),Z2797,Z3753⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4064,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1271 121),Z2181,(R u121 Z3036 121)⟩,⟨Z501,Z1541,(R u78 Z2365 78),Z3299⟩,⟨(R (R Z801 u14 14) u15 15),Z1765,(R (R Z2588 u116 116) u122 122),Z3525⟩,⟨(R u21 Z1083 21),(R u101 Z1986 101),(R Z2830 u53 53),Z3821⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),Z4122,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,Z1341,(R u100 Z2251 100),(R u57 Z3117 57)⟩,⟨(R Z538 u15 15),(R Z1577 u15 15),Z2390,Z3315⟩,⟨(R u84 Z920 84),(R u100 Z1848 100),Z2636,Z3611⟩,⟨(R u21 Z1140 21),(R Z2033 u36 36),(R Z2858 u117 117),Z3911⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u79 79),Z4144,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u21 Z1449 21),(R u100 Z2267 100),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z592,Z1620,Z2437,Z3359⟩,⟨(R (R Z960 u17 17) u20 20),(R u101 Z1889 101),Z2766,Z3668⟩,⟨Z1182,Z2057,Z2899,Z3939⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
