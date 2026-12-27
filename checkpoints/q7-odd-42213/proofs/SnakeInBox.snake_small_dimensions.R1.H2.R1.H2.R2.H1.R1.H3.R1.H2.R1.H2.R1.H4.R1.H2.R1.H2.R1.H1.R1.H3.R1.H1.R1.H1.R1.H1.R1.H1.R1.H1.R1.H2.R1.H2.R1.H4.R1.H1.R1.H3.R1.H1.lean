import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s2724523 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 10469228572) (lf 286725) (lf 286725)) (lf 1925295) (lf 114362498449544) (lf 876643)) (node (node (lf 24740957921293) (lf 17046986878) (lf 24740957921293) (lf 24740957921293)) (lf 12953460905) (lf 15101206733) (lf 2023603)) (node (node (lf 119857237680274) (lf 16644595832) (lf 119857237680274) (lf 119857237680274)) (lf 68723839311917) (lf 12839366271999406604316) (lf 9445881521099197104318)) (node (lf 99517145063557) (lf 35738289143840) (lf 9445746397716005126304) (lf 3211583))) (node (node (node (lf 873787397950718084) (lf 138548935098396) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185293) (lf 1925327) (lf 16980484301)) (node (node (lf 7674566190327676371080) (lf 105565196386356) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1482805) (lf 14765670596) (lf 16577781943)) (node (node (lf 34636831121431) (lf 15772418144) (lf 34636831121431) (lf 34636831121431)) (lf 106115557138589) (lf 16980353181) (lf 17249050849)) (node (lf 56628540137479) (lf 1153027620231151776) (lf 128108474179749) (lf 3195211))) (node (node (node (lf 1543577607) (lf 16643981342) (lf 1543577607) (lf 1543577607)) (lf 11879702695) (lf 15906611405) (lf 16040714415)) (node (node (lf 1243008891726479364) (lf 123157516910646) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 34088551759894) (lf 118211661586583) (lf 16980599003)) (node (node (lf 53330676293649) (lf 16644923512) (lf 53330676293649) (lf 53330676293649)) (lf 35738356211759) (lf 52232641437727) (lf 3350935)) (node (lf 1384489) (lf 15369609413) (lf 9076870068535266394310) (lf 3178861))) (node (node (node (lf 1122313) (lf 14362632278) (lf 1122313) (lf 1122313)) (lf 26941055115281) (lf 16040845519) (lf 1153052362330144976)) (node (node (lf 14429905047) (lf 136352327729216) (lf 14429905047) (lf 14429905047)) (lf 16845873339) (lf 14832853203) (lf 1153060609606910140)) (node (lf 1351843) (lf 140200686117051) (lf 1843297) (lf 3227943)) (node (lf 8560081976655523119240) (lf 13893165191) (lf 15638257833) (lf 9663963152)))) (node (node (node (node (lf 286739) (lf 98966515908636) (lf 286739) (lf 286739)) (lf 1417261) (lf 127557309071496) (lf 1925347)) (node (node (lf 918820095555379332) (lf 11274838056) (lf 918820095555379332) (lf 918820095555379332)) (lf 1466419) (lf 1712273) (lf 1859795)) (node (node (lf 1286173) (lf 17047249022) (lf 1286173) (lf 1286173)) (lf 68723570810909) (lf 123709890977949) (lf 17249067261)) (node (lf 125906229436549) (lf 106115691421873) (lf 6913040483) (lf 3350935))) (node (node (node (lf 4630585349) (lf 11274616862) (lf 4630585349) (lf 4630585349)) (lf 15906218125) (lf 5436448837) (lf 139104127590573)) (node (node (lf 7674638256168252833928) (lf 123157382692916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32988905898004) (lf 1802436) (lf 140754200477928)) (node (node (lf 3468267126628559306766) (lf 126459138850916) (lf 3468267126628559306766) (lf 3468267126628559306766)) (lf 139101174472861) (lf 53332690034775) (lf 17249018049)) (node (lf 96218610196615) (lf 1597507) (lf 1044961022799544484) (lf 3342667))) (node (node (node (lf 4764917767) (lf 11275624488) (lf 4764917767) (lf 4764917767)) (lf 12819226791) (lf 6376005711) (lf 17248936173)) (node (node (lf 47830836371475) (lf 15772074038) (lf 47830836371475) (lf 47830836371475)) (lf 1107989974220161190) (lf 1108007568553951382) (lf 16846119099)) (node (node (lf 123705863938193) (lf 17047576702) (lf 123705863938193) (lf 123705863938193)) (lf 69823350956079) (lf 123710025195735) (lf 3277077)) (node (lf 468400752277372936) (lf 15369543813) (lf 9076870068535266164902) (lf 3162479))) (node (node (node (lf 11342520455) (lf 15302156388) (lf 11342520455) (lf 11342520455)) (lf 11215908654132681342992) (lf 1712209) (lf 1153052362061512880)) (node (node (lf 10805764233) (lf 14362894422) (lf 10805764233) (lf 10805764233)) (lf 9224227824150620029082) (lf 16846151899) (lf 2089087)) (node (lf 1351717) (lf 140200551866551) (lf 3579091739248066953248) (lf 3195179)) (node (lf 385069) (lf 127008023109831) (lf 16712016101) (lf 100065222246416)))) (node (node (node (node (lf 1204357) (lf 13087506460) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 745551) (lf 68726792429613)) (node (node (lf 1171471) (lf 125355600674856) (lf 1171471) (lf 1171471)) (lf 3959873587) (lf 5839151123) (lf 17114800375)) (node (node (lf 51131384602653) (lf 14362173526) (lf 51131384602653) (lf 51131384602653)) (lf 95509714830349899919622172) (lf 15101305037) (lf 141304358969569)) (node (lf 8412526040113556504708) (lf 141300197744817) (lf 59930162520101) (lf 3293509))) (node (node (node (lf 9463472261) (lf 548894) (lf 9463472261) (lf 9463472261)) (lf 4228259887) (lf 7315497029) (lf 69826438291503)) (node (node (lf 3422740499) (lf 15772057652) (lf 3422740499) (lf 3422740499)) (lf 12148162724) (lf 52232775720983) (lf 2056315)) (node (node (lf 35736342749213) (lf 138553766936676) (lf 35736342749213) (lf 35736342749213)) (lf 139100905906333) (lf 69825498701911) (lf 3162371)) (node (lf 127004935774343) (lf 811075) (lf 61029942616135) (lf 3277139))) (node (node (node (lf 11208302727) (lf 12215148598) (lf 11208302727) (lf 11208302727)) (lf 16040583343) (lf 7449731143) (lf 17248936145)) (node (node (lf 47832447049751) (lf 12885450816) (lf 47832447049751) (lf 47832447049751)) (lf 9076653868811560468630) (lf 66526963769431) (lf 68727664902204)) (node (lf 15101075617) (lf 69823216705567) (lf 140202833862863) (lf 3211543)) (node (lf 128104447402149) (lf 1630279) (lf 57731273498665) (lf 3309935))) (node (node (node (lf 9731907717) (lf 1925155) (lf 9731907717) (lf 9731907717)) (lf 12953460911) (lf 15101206735) (lf 1007667)) (node (node (lf 1228936) (lf 15302418532) (lf 1228936) (lf 1228936)) (lf 68723839311931) (lf 1810525) (lf 69827176546366)) (node (lf 55528894308389) (lf 1144019321196298414) (lf 436899747296051232) (lf 3326251)) (node (lf 483363) (lf 14027382981) (lf 15638241449) (lf 117657408552976)))) (node (node (node (node (lf 1335431) (lf 126454307012636) (lf 1335431) (lf 1335431)) (lf 11879686309) (lf 1794253) (lf 13429788191944845393964)) (node (node (lf 95667176464518) (lf 136350717116456) (lf 95667176464518) (lf 95667176464518)) (lf 12550840499) (lf 1728659) (lf 17114783975)) (node (node (lf 846764701413228684) (lf 139652339056726) (lf 846764701413228684) (lf 846764701413228684)) (lf 103916399665309) (lf 123709890863261) (lf 141304358772929)) (node (lf 30239321546759) (lf 141300197728417) (lf 486444291670442020) (lf 3227975))) (node (node (node (lf 13221601413) (lf 15301640222) (lf 13221601413) (lf 13221601413)) (lf 7449468967) (lf 15906513101) (lf 16040911055)) (node (node (lf 14161240211) (lf 105565330604086) (lf 14161240211) (lf 14161240211)) (lf 34638307581975) (lf 423386749323591702) (lf 8523833435)) (node (node (lf 53330676293663) (lf 136354877866086) (lf 53330676293663) (lf 53330676293663)) (lf 1564735) (lf 69825364451415) (lf 3252619)) (node (lf 6715398561535624495238) (lf 1859779) (lf 495453140528414758) (lf 3293533))) (node (node (node (lf 11208417415) (lf 1597475) (lf 11208417415) (lf 11208417415)) (lf 35737416622121) (lf 16040730831) (lf 17248886993)) (node (node (lf 12282159251) (lf 125357211287616) (lf 12282159251) (lf 12282159251)) (lf 4501284810151336230938) (lf 6376087635) (lf 139105067180221)) (node (lf 303139) (lf 69823216607263) (lf 1144037465621479638) (lf 3178789)) (node (lf 128104984289445) (lf 12027664488512300269574) (lf 15638257893) (lf 3219847))) (node (node (node (lf 11342585993) (lf 16644333688) (lf 11342585993) (lf 11342585993)) (lf 106114751766673) (lf 123709085573265) (lf 67076786634802)) (node (node (lf 50029859676187) (lf 1925187) (lf 50029859676187) (lf 50029859676187)) (lf 35738221977645) (lf 68725987057741) (lf 141304358756543)) (node (lf 88255274378863047984037892) (lf 35738356162593) (lf 141302345474209) (lf 3178813)) (node (lf 1532077) (lf 15638077637) (lf 16712016041) (lf 15771762704))))) (node (node (node (node (node (lf 548869) (lf 10469269532) (lf 548869) (lf 548869)) (lf 1532067) (lf 1044949476048404616) (lf 1007723)) (node (node (lf 86321394720901) (lf 98967321215016) (lf 86321394720901) (lf 86321394720901)) (lf 11879653521) (lf 14027432081) (lf 2056419)) (node (node (lf 119859250954395) (lf 16912449603) (lf 119859250954395) (lf 119859250954395)) (lf 68723839311901) (lf 12839492372788972978204) (lf 9445881518900173848766)) (node (lf 125906229469349) (lf 292768064666468384) (lf 1153045214564843680) (lf 3244351))) (node (node (node (lf 1089541) (lf 139648446742556) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 1794243) (lf 16980484269)) (node (node (lf 7674638247921714299016) (lf 12080144436) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 32988906012708) (lf 1802450) (lf 16577650871)) (node (node (lf 52229017165847) (lf 136354475212896) (lf 52229017165847) (lf 52229017165847)) (lf 139101174472885) (lf 139103053652125) (lf 17249050817)) (node (lf 88859811084653856798556166) (lf 9445602264933595480224) (lf 130307497435301) (lf 3244363))) (node (node (node (lf 2617319431) (lf 16912449566) (lf 2617319431) (lf 2617319431)) (lf 12819243183) (lf 15906480269) (lf 140203773452495)) (node (node (lf 1243022085866012676) (lf 125356540198966) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 105015642742935) (lf 122609976533143) (lf 16980598971)) (node (node (lf 10805813393) (lf 16912449643) (lf 10805813393) (lf 10805813393)) (lf 35738356211743) (lf 69825364418591) (lf 3178761)) (node (lf 26940786663461) (lf 13758931077) (lf 9076870068535266394278) (lf 3260781))) (node (node (node (lf 22541129293831) (lf 15033172003) (lf 22541129293831) (lf 22541129293831)) (lf 35737416605713) (lf 14966972559) (lf 1153052362330144944)) (node (node (lf 118209782145171) (lf 138551351017536) (lf 118209782145171) (lf 118209782145171)) (lf 12819325083) (lf 16846135515) (lf 1153060609606779068)) (node (lf 1368227) (lf 106115691372719) (lf 53332690051105) (lf 3309863)) (node (lf 1044928033423917192) (lf 15503909063) (lf 16712016103) (lf 10939924496)))) (node (node (node (node (lf 548883) (lf 100066027552796) (lf 548883) (lf 548883)) (lf 3288703013) (lf 647245) (lf 2056427)) (node (node (lf 918828891648401540) (lf 13087604776) (lf 918828891648401540) (lf 918828891648401540)) (lf 3691421747) (lf 15101206673) (lf 1859763)) (node (node (lf 33537319477275) (lf 123159664394326) (lf 33537319477275) (lf 33537319477275)) (lf 68723570745373) (lf 16980353243) (lf 141304359002337)) (node (lf 6641602578041397330052) (lf 106115691421857) (lf 15504023779) (lf 3178821))) (node (node (node (lf 2483200005) (lf 12080021534) (lf 2483200005) (lf 2483200005)) (lf 8707709976289488437388) (lf 6241787981) (lf 9298226494919463764140)) (node (node (lf 1204243) (lf 125356405981236) (lf 1204243) (lf 1204243)) (lf 103915996995749) (lf 1761367) (lf 17181909238)) (node (node (lf 3468267126628559273998) (lf 15301697636) (lf 3468267126628559273998) (lf 3468267126628559273998)) (lf 103915996946589) (lf 69825498701915) (lf 141303956119745)) (node (lf 127005338443943) (lf 565315) (lf 1062975421309026468) (lf 3178833))) (node (node (node (lf 4765048839) (lf 12080021539) (lf 4765048839) (lf 4765048839)) (lf 11745419407) (lf 7449747535) (lf 16040960209)) (node (node (lf 47832446984211) (lf 136351656640566) (lf 47832446984211) (lf 47832446984211)) (lf 1107989974220161174) (lf 1108003719927611542) (lf 2072701)) (node (node (lf 123708011454621) (lf 138555109113976) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956063) (lf 140202833862875) (lf 3293461)) (node (lf 468400752277356552) (lf 13758931077) (lf 9076870067985174806694) (lf 3211631))) (node (node (node (lf 1122439) (lf 15435874339) (lf 1122439) (lf 1122439)) (lf 106114751783081) (lf 53331750412305) (lf 1153051262549885104)) (node (node (lf 10738647176) (lf 15033172035) (lf 10738647176) (lf 10738647176)) (lf 1548349) (lf 14967070875) (lf 69827243663423)) (node (lf 29140078370853) (lf 140200551833775) (lf 436900847076180000) (lf 3244331)) (node (lf 368675) (lf 118211393151111) (lf 1908965) (lf 105562780467216)))) (node (node (node (node (lf 1335429) (lf 117658213859356) (lf 1335429) (lf 1335429)) (lf 7315234853) (lf 12175328519692063703106) (lf 68726792233005)) (node (node (lf 96216999387271) (lf 126455112319016) (lf 96216999387271) (lf 96216999387271)) (lf 3691405331) (lf 12470404365078690807826) (lf 16712130791)) (node (node (lf 51131384569877) (lf 15772336214) (lf 51131384569877) (lf 51131384569877)) (lf 106115557187765) (lf 16980386013) (lf 141304358969537)) (node (lf 1368103) (lf 141300197744801) (lf 486445941139456068) (lf 3342661))) (node (node (node (lf 11074084997) (lf 1597470) (lf 11074084997) (lf 11074084997)) (lf 7449485359) (lf 7315628109) (lf 13503516619794991923246)) (node (node (lf 10403111059) (lf 136351522422836) (lf 10403111059) (lf 10403111059)) (lf 103366241173668) (lf 48934106488855) (lf 8523849851)) (node (node (lf 53328528793629) (lf 139653278580836) (lf 53328528793629) (lf 53328528793629)) (lf 7084401006900703232156) (lf 53332690001951) (lf 3187075)) (node (lf 100617059360903) (lf 1614019) (lf 56631493189671) (lf 3293523))) (node (node (node (lf 13355786375) (lf 12885426211) (lf 13355786375) (lf 13355786375)) (lf 16040452239) (lf 7449862223) (lf 17248919785)) (node (node (lf 47832446984199) (lf 13087801408) (lf 47832446984199) (lf 47832446984199)) (lf 4228358203) (lf 6376104027) (lf 68727664771132)) (node (lf 123708011454609) (lf 34638307647519) (lf 140202699612375) (lf 3227927)) (node (lf 97318121824393) (lf 56630687948871) (lf 66527500754985) (lf 3342703))) (node (node (node (lf 11342520453) (lf 1335403) (lf 11342520453) (lf 11342520453)) (lf 11879702673) (lf 1712335) (lf 811091)) (node (node (lf 10738647176) (lf 15435874371) (lf 10738647176) (lf 10738647176)) (lf 33539064504349) (lf 68725987057755) (lf 69827176415294)) (node (lf 55528088969221) (lf 1581121) (lf 141302345490653) (lf 3178801)) (node (lf 10994736881380318609442) (lf 15637995717) (lf 2040041) (lf 123154966773776)))) (node (node (node (node (lf 1597575) (lf 10469859356) (lf 1597575) (lf 1597575)) (lf 12685025453) (lf 1925325) (lf 16980484325)) (node (node (lf 113259362508934) (lf 138549740404776) (lf 113259362508934) (lf 113259362508934)) (lf 12148170899) (lf 14698602707) (lf 17114783959)) (node (node (lf 990879889489084556) (lf 125359358771296) (lf 990879889489084556) (lf 990879889489084556)) (lf 139100906021045) (lf 139103322218653) (lf 17249050873)) (node (lf 56628540153895) (lf 141300197630113) (lf 486445941139210276) (lf 3293511))) (node (node (node (lf 13221798021) (lf 15435874334) (lf 13221798021) (lf 13221798021)) (lf 4228243471) (lf 14832738501) (lf 16040911023)) (node (node (lf 945853788618670227) (lf 12214362166) (lf 945853788618670227) (lf 945853788618670227)) (lf 34088551858214) (lf 396364601467912214) (lf 8523833403)) (node (node (lf 35736342732817) (lf 138553901154406) (lf 35736342732817) (lf 35736342732817)) (lf 35738356244535) (lf 52232909938719) (lf 3260675)) (node (lf 8486322024707362447522) (lf 1613893) (lf 468430992672604198) (lf 3342685))) (node (node (node (lf 13355901063) (lf 1335363) (lf 13355901063) (lf 13355901063)) (lf 26941189333009) (lf 14966972615) (lf 17248886961)) (node (node (lf 14429642899) (lf 126456722931776) (lf 14429642899) (lf 14429642899)) (lf 12819341499) (lf 8255168603) (lf 141304224522429)) (node (lf 319523) (lf 96111964126363120197550110) (lf 1144037465621479630) (lf 3227941)) (node (lf 128104447385737) (lf 12027736546106338197510) (lf 128108608659625) (lf 3277179))) (node (node (node (lf 1187977) (lf 16912449571) (lf 1187977) (lf 1187977)) (lf 12953460909) (lf 14027448465) (lf 2056439)) (node (node (lf 10404224882845128286226) (lf 1597547) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35738221977629) (lf 53332555702301) (lf 9445881521099734106334)) (node (lf 99517413531813) (lf 35738221944865) (lf 1153045214564942032) (lf 3244349)) (node (lf 1925293) (lf 14027366537) (lf 1925227) (lf 136349106503696))))) (node (node (node (node (node (lf 155655) (lf 10940022812) (lf 155655) (lf 155655)) (lf 1925307) (lf 127556637982856) (lf 1941739)) (node (node (lf 95118293082253) (lf 100066832859176) (lf 95118293082253) (lf 95118293082253)) (lf 12953460881) (lf 1843409) (lf 2056403)) (node (node (lf 981886983818403986) (lf 16913031292) (lf 981886983818403986) (lf 981886983818403986)) (lf 33538661785629) (lf 15101305051) (lf 9408965512754617893054)) (node (lf 125905424130181) (lf 35738289045536) (lf 1153045214430625952) (lf 3277119))) (node (node (node (lf 1409359877) (lf 286750) (lf 1409359877) (lf 1409359877)) (lf 12684992653) (lf 1925339) (lf 15906480301)) (node (node (lf 7674638256168252850316) (lf 13087703092) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 32988906012692) (lf 1720516) (lf 2039929)) (node (node (lf 52231030448159) (lf 138553498501216) (lf 52231030448159) (lf 52231030448159)) (lf 106115557073053) (lf 9298167940976811278492) (lf 141304224555201)) (node (lf 88859811120685952352403462) (lf 1153027620231053472) (lf 1062977070778040516) (lf 3260747))) (node (node (node (lf 4764803079) (lf 17046683678) (lf 4764803079) (lf 4764803079)) (lf 11879702671) (lf 1695823) (lf 140203773452463)) (node (node (lf 1237015) (lf 126456051843126) (lf 1237015) (lf 1237015)) (lf 135801968320663) (lf 1108007568553951430) (lf 17114816731)) (node (node (lf 12953329821) (lf 16913358972) (lf 12953329821) (lf 12953329821)) (lf 69823350956087) (lf 69825364353055) (lf 3178773)) (node (lf 468400752277372964) (lf 1876165) (lf 8781695141208057757862) (lf 3309933))) (node (node (node (lf 1188959098322862084) (lf 15033720928) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 35737416572945) (lf 16040714383) (lf 1071986469257216176)) (node (node (lf 118209782145159) (lf 139650862661696) (lf 118209782145159) (lf 118209782145159)) (lf 12550824091) (lf 14832853147) (lf 1139548160517701820)) (node (lf 1466531) (lf 140200686117047) (lf 53332555800609) (lf 3326247)) (node (lf 1044931881915957384) (lf 14430036103) (lf 136904835915945) (lf 92368640737296)))) (node (node (node (node (lf 9518817198302440767492) (lf 105563585773596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094042157) (lf 630851) (lf 1941613)) (node (node (lf 918828892453732493) (lf 117659019165736) (lf 918828892453732493) (lf 918828892453732493)) (lf 3959857203) (lf 1728595) (lf 1728691)) (node (node (lf 33537319477269) (lf 125358687682646) (lf 33537319477269) (lf 33537319477269)) (lf 95507501207548606221221916) (lf 14832853149) (lf 141304359002305)) (node (lf 8412490009117514285188) (lf 141300197744829) (lf 8634112179769926238370) (lf 3227973))) (node (node (node (lf 4630683653) (lf 12214255646) (lf 4630683653) (lf 4630683653)) (lf 1433647) (lf 7315529805) (lf 1957999)) (node (node (lf 1543675923) (lf 126455917625396) (lf 1543675923) (lf 1543675923)) (lf 103366241173668) (lf 48934106587207) (lf 16712122600)) (node (node (lf 1318945) (lf 15772450916) (lf 1318945) (lf 1318945)) (lf 139100905971885) (lf 53332690034719) (lf 17248821441)) (node (lf 100616656707719) (lf 581699) (lf 1062977070777794724) (lf 3211601))) (node (node (node (lf 9597689991) (lf 12080930868) (lf 9597689991) (lf 9597689991)) (lf 16040452263) (lf 5436465167) (lf 16040960177)) (node (node (lf 30238650327047) (lf 138550679928886) (lf 30238650327047) (lf 30238650327047)) (lf 1107986125593821334) (lf 1108007568553853078) (lf 68726792364093)) (node (node (lf 12953329809) (lf 139654620758136) (lf 12953329809) (lf 12953329809)) (lf 34638576148511) (lf 123710025162959) (lf 3326229)) (node (lf 97318121824421) (lf 125907840311429) (lf 1908841) (lf 3244399))) (node (node (node (lf 11342520455) (lf 15436374118) (lf 11342520455) (lf 11342520455)) (lf 11879702697) (lf 53331750395921) (lf 1007715)) (node (node (lf 10738647176) (lf 15033983072) (lf 10738647176) (lf 10738647176)) (lf 35738222026805) (lf 14698569883) (lf 69826438225983)) (node (lf 55528357437477) (lf 864796144299327662) (lf 436900847076114464) (lf 3260715)) (node (lf 385059) (lf 127008023044231) (lf 15638241449) (lf 9664225296)))) (node (node (node (node (lf 1597573) (lf 123155772080156) (lf 1597573) (lf 1597573)) (lf 7315365933) (lf 1695949) (lf 13429788191944845590604)) (node (node (lf 113809185431687) (lf 11275165736) (lf 113809185431687) (lf 113809185431687)) (lf 92484965266054652776169490) (lf 1761491) (lf 16712130775)) (node (node (lf 121506840682651) (lf 136353804124246) (lf 121506840682651) (lf 121506840682651)) (lf 106115557187741) (lf 15101304989) (lf 17249067233)) (node (lf 30239724216359) (lf 106115557105825) (lf 486445941139456036) (lf 3162439))) (node (node (node (lf 13221568645) (lf 14362001438) (lf 13221568645) (lf 13221568645)) (lf 4228243495) (lf 14027432133) (lf 13503584176538449985582)) (node (node (lf 12013723795) (lf 138550545711156) (lf 12013723795) (lf 12013723795)) (lf 12617949348) (lf 52232641372183) (lf 8389615707)) (node (node (lf 35736342749201) (lf 15435915366) (lf 35736342749201) (lf 35736342749201)) (lf 9298023808194401632412) (lf 69825498701903) (lf 3195139)) (node (lf 127005875364007) (lf 1630403) (lf 61029808136231) (lf 3178845))) (node (node (node (lf 10134610055) (lf 12886237248) (lf 10134610055) (lf 10134610055)) (lf 8781505959783715618958) (lf 14027448519) (lf 15906709681)) (node (node (lf 10256632915856606773254) (lf 117660629778496) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 4228341811) (lf 6241869907) (lf 563017030879117372)) (node (lf 1008911880453062800) (lf 69823216672815) (lf 140202699579599) (lf 3277079)) (node (lf 128104984289447) (lf 47834057990151) (lf 66527500738601) (lf 3252619))) (node (node (node (lf 1122437) (lf 1925283) (lf 1122437) (lf 1122437)) (lf 106114751766697) (lf 14027448465) (lf 811059)) (node (node (lf 1310856) (lf 15436636262) (lf 1310856) (lf 1310856)) (lf 68723570860085) (lf 53332555816989) (lf 69826371108926)) (node (lf 55528894341157) (lf 35738356260913) (lf 123710025212065) (lf 3227955)) (node (lf 1433773) (lf 13356277897) (lf 16712016041) (lf 125353990062096)))) (node (node (node (node (lf 1335443) (lf 15771861020) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 1695939) (lf 15906676941)) (node (node (lf 113261375774854) (lf 139649252048936) (lf 113261375774854) (lf 113261375774854)) (lf 12550856883) (lf 14430134419) (lf 17114783927)) (node (node (lf 990895282853224588) (lf 126458870415456) (lf 990895282853224588) (lf 990895282853224588)) (lf 139100906021021) (lf 16980353229) (lf 141304224751841)) (node (lf 56627600613383) (lf 869299194305052832) (lf 130307766132933) (lf 3342663))) (node (node (node (lf 882795696314450053) (lf 876574) (lf 882795696314450053) (lf 882795696314450053)) (lf 7449600047) (lf 15906480325) (lf 17114718415)) (node (node (lf 29139004465171) (lf 13087719478) (lf 29139004465171) (lf 29139004465171)) (lf 34088551858198) (lf 423386749323493398) (lf 114248139091603012690067514)) (node (node (lf 53328528777233) (lf 139653412798566) (lf 53328528777233) (lf 53328528777233)) (lf 35738356244511) (lf 69825364451359) (lf 3293443)) (node (lf 8486285992611741450374) (lf 1459208065340948484) (lf 131407277777063) (lf 3211615))) (node (node (node (lf 13356032135) (lf 1597603) (lf 13356032135) (lf 13356032135)) (lf 35737416622097) (lf 16040714439) (lf 15638077617)) (node (node (lf 12282159239) (lf 12885778496) (lf 12282159239) (lf 12282159239)) (lf 12685107379) (lf 4501428942933745877018) (lf 139104127525053)) (node (lf 417827) (lf 96114251527134608856825886) (lf 1144037465621446862) (lf 3309861)) (node (lf 792726454291169416) (lf 14430101703) (lf 16712016103) (lf 85771570872336))) (node (node (node (lf 11342585993) (lf 16912769148) (lf 11342585993) (lf 11342585993)) (lf 11879686289) (lf 15101206733) (lf 2023651)) (node (node (lf 10404369013426366930962) (lf 1925315) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723839311925) (lf 68725987057693) (lf 9445881521099734106302)) (node (lf 95119098552453) (lf 292768064666468384) (lf 1013431976714698912) (lf 3277117)) (node (lf 1433763) (lf 15637979273) (lf 893035) (lf 138548129792016))))) (node (node (node (node (node (lf 286727) (lf 92369446043676) (lf 286727) (lf 286727)) (lf 1053944579064430754) (lf 127557309087880) (lf 1958123)) (node (node (lf 112711552868493) (lf 105564391079976) (lf 112711552868493) (lf 112711552868493)) (lf 7084346957107568115856) (lf 15101206673) (lf 2056371)) (node (node (lf 119859250946194) (lf 17046683715) (lf 119859250946194) (lf 119859250946194)) (lf 68723570810925) (lf 139103322218715) (lf 141304359002361)) (node (lf 125906229502117) (lf 35738154827808) (lf 1859683) (lf 3309887))) (node (node (node (lf 2483101701) (lf 1335326) (lf 2483101701) (lf 2483101701)) (lf 15906349229) (lf 1053962173398220994) (lf 139104127590605)) (node (node (lf 7674638256168252850312) (lf 117659824472116) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 29140413874196) (lf 14765670596) (lf 140754200477928)) (node (node (lf 2287540397372235497486) (lf 139653010145376) (lf 2287540397372235497486) (lf 2287540397372235497486)) (lf 139101174472877) (lf 1826911) (lf 17249018081)) (node (lf 100617059377319) (lf 1153027620096835744) (lf 1062977070778040484) (lf 3293515))) (node (node (node (lf 2617434119) (lf 11274616867) (lf 2617434119) (lf 2617434119)) (lf 16040468655) (lf 5436465223) (lf 9372022478413690945710)) (node (node (lf 30238650327059) (lf 12214689846) (lf 30238650327059) (lf 30238650327059)) (lf 855784546461073558) (lf 999917328870719638) (lf 17114816699)) (node (node (lf 15100813469) (lf 17046683755) (lf 15100813469) (lf 15100813469)) (lf 35738356146207) (lf 105785658228184424664121374) (lf 3227925)) (node (lf 468396903785332744) (lf 1613957) (lf 9076843046387410583718) (lf 3342701))) (node (node (node (lf 9731907719) (lf 15301640227) (lf 9731907719) (lf 9731907719)) (lf 11215841098488869093392) (lf 8781650092566125265038) (lf 1153052362329948336)) (node (node (lf 963870385950048390) (lf 14362001475) (lf 963870385950048390) (lf 963870385950048390)) (lf 16845856923) (lf 14967070931) (lf 1153060608667254972)) (node (lf 1859747) (lf 140200686117039) (lf 436900847076180048) (lf 3162411)) (node (lf 1044931881915941000) (lf 15503777927) (lf 15638257833) (lf 98965710602256)))) (node (node (node (node (lf 1106053) (lf 10469531676) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 647235) (lf 68726792429645)) (node (node (lf 918828892453707908) (lf 123156577386536) (lf 918828892453707908) (lf 918828892453707908)) (lf 3557187603) (lf 6107619411) (lf 1126035161941164210)) (node (node (lf 51129505521685) (lf 126458199326806) (lf 51129505521685) (lf 51129505521685)) (lf 95509714830349899919687724) (lf 139103053766813) (lf 17249067257)) (node (lf 8412526037914533249156) (lf 106115691323553) (lf 1876069) (lf 3260741))) (node (node (node (lf 4630814725) (lf 12885426206) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 6241755205) (lf 69826438291535)) (node (node (lf 5570207763) (lf 12080472116) (lf 5570207763) (lf 5570207763)) (lf 12617949362) (lf 48934106587159) (lf 17181909224)) (node (node (lf 18144022470673) (lf 136354743648356) (lf 18144022470673) (lf 18144022470673)) (lf 139100905971869) (lf 53332690001999) (lf 9482770506747171569856)) (node (lf 127005875314855) (lf 680003) (lf 1892455) (lf 3293521))) (node (node (node (lf 10134560903) (lf 12214255651) (lf 10134560903) (lf 10134560903)) (lf 12819226767) (lf 6375989319) (lf 16040927441)) (node (node (lf 47830836371463) (lf 139650191573046) (lf 47830836371463) (lf 47830836371463)) (lf 1107989974220062870) (lf 9076798001593970114710) (lf 68727664902236)) (node (node (lf 15100813457) (lf 139654889193596) (lf 15100813457) (lf 15100813457)) (lf 69823216705591) (lf 140202833862871) (lf 3162391)) (node (lf 92919941079177) (lf 15369543813) (lf 66527500755045) (lf 3285391))) (node (node (node (lf 9731907717) (lf 876579) (lf 9731907717) (lf 9731907717)) (lf 106114751783057) (lf 1513254010252525584) (lf 1007699)) (node (node (lf 1310870) (lf 15301640259) (lf 1310870) (lf 1310870)) (lf 35738222026781) (lf 9224371956933029675162) (lf 69827176546398)) (node (lf 29139809902597) (lf 1144019871287689390) (lf 436900846807679008) (lf 3309867)) (node (lf 876591) (lf 8486466157489704943750) (lf 16712016101) (lf 13087408144)))) (node (node (node (node (lf 1204359) (lf 125354795368476) (lf 1204359) (lf 1204359)) (lf 3984766962290204639244) (lf 1679555) (lf 13429720636300764741676)) (node (node (lf 113811198713999) (lf 15771959336) (lf 113811198713999) (lf 113811198713999)) (lf 12282405043) (lf 1794259) (lf 16712130743)) (node (node (lf 121508719763613) (lf 138552827412566) (lf 121508719763613) (lf 121508719763613)) (lf 139101174472891) (lf 139103322218701) (lf 17249067201)) (node (lf 56628003282983) (lf 141300197728433) (lf 468429893160960036) (lf 3211591))) (node (node (node (lf 11074117765) (lf 15033171998) (lf 11074117765) (lf 11074117765)) (lf 3154436111) (lf 14832771277) (lf 17114718439)) (node (node (lf 12013756563) (lf 139650057355316) (lf 12013756563) (lf 12013756563)) (lf 1499191) (lf 423386749323591750) (lf 8389615675)) (node (node (lf 53328528793617) (lf 15772467302) (lf 53328528793617) (lf 53328528793617)) (lf 9298010295745849426076) (lf 69825498701855) (lf 3227907)) (node (lf 127005875298439) (lf 1728707) (lf 495453140528414790) (lf 3277149))) (node (node (node (lf 11208351879) (lf 548899) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 14966989007) (lf 17248919761)) (node (node (lf 10256777031044682629126) (lf 123158187999296) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 8254906427) (lf 8255152219) (lf 68726725247036)) (node (lf 1335331) (lf 69823216672799) (lf 1008928926708973774) (lf 3293467)) (node (lf 97318121808009) (lf 56630687883271) (lf 15638257893) (lf 3187075))) (node (node (node (lf 11342520453) (lf 16643981347) (lf 11342520453) (lf 11342520453)) (lf 11879686313) (lf 15101206735) (lf 679987)) (node (node (lf 32437673631771) (lf 876611) (lf 32437673631771) (lf 32437673631771)) (lf 68723570860061) (lf 68725718605853) (lf 572024230268092478)) (node (lf 55528894275589) (lf 35738356260897) (lf 123709890896033) (lf 3309875)) (node (lf 1417379) (lf 15637995657) (lf 1908905) (lf 126453501706256)))) (node (node (node (node (lf 1597587) (lf 136349911810076) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 1794255) (lf 15906676909)) (node (node (lf 1187857) (lf 100067638165556) (lf 1187857) (lf 1187857)) (lf 12282388627) (lf 14698569875) (lf 16577781975)) (node (node (lf 18144022454295) (lf 15033262176) (lf 18144022454295) (lf 18144022454295)) (lf 106115557138605) (lf 14832738461) (lf 141304224751809)) (node (lf 56628540203047) (lf 1153027620231151792) (lf 130307766132901) (lf 3162443))) (node (node (node (lf 1105927) (lf 1925150) (lf 1105927) (lf 1105927)) (lf 4058562945784431820814) (lf 13758931085) (lf 17114718383)) (node (node (lf 29139004465157) (lf 117659958689846) (lf 29139004465157) (lf 29139004465157)) (lf 30239925518358) (lf 423386199232135190) (lf 17114833147)) (node (node (lf 53330676293661) (lf 16643981419) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956091) (lf 69825364418639) (lf 3326211)) (node (lf 8486322024707295297670) (lf 1679557) (lf 128108608413863) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 14362001443) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416605737) (lf 13893165199) (lf 17248690353)) (node (node (lf 14429642887) (lf 15772155968) (lf 14429642887) (lf 14429642887)) (lf 12685107355) (lf 14967087323) (lf 1153060609606910172)) (node (lf 811043) (lf 106115691405495) (lf 1144036915530088654) (lf 3211559)) (node (lf 1044931881915957412) (lf 15503843527) (lf 1908967) (lf 9663922192))) (node (node (node (lf 1384585) (lf 17046683683) (lf 1384585) (lf 1384585)) (lf 106114751733905) (lf 1712333) (lf 2023635)) (node (node (lf 120407060603027) (lf 16643981379) (lf 120407060603027) (lf 120407060603027)) (lf 35738221912093) (lf 68725718491165) (lf 9445881521099733975230)) (node (lf 125905692598437) (lf 35738289143856) (lf 1153045214564941984) (lf 3309885)) (node (lf 1532079) (lf 127557309087940) (lf 909419) (lf 139647641436176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe0235ec6030d79 0x254e09889518686 0x255645f84d11181 0x255e1e9852f096d) (w 0xbec3728521103d 0x1a04167495985d6 0xa5c16542c7858e 0x256e35986f2859f)) (q (w 0x88408c495d86ae 0xd9c103495f843e 0x19bc379436186c2 0x258e21f808a92c3) (w 0x13124b2c321055d 0xafa4b3c69b0aaa 0x25724b4c5bb0cea 0x65415d496b8a6e))) (q (q (w 0x1dac0bc81f306aa 0x1cdc39987390eb2 0x170a3acc00d0e62 0x28a4b6c6810d16) (w 0x256213808f012a 0x25be33f86850df5 0x46c08e82df020d 0x25c633882bc8237)) (q (w 0x19dc25c49738de6 0x25de34284a292eb 0xa2c15e49798dbe 0x1b7a4bec0d112f7) (w 0x1a6c264497f8d7e 0x260e35986d29303 0x13324c2c0d10975 0xf74263c4c70cfe)))) (q (q (q (w 0xf1c25244cd8a9a 0x16da4c4c685130f 0x1c34371498b8b12 0x17cc357498d8d7e) (w 0x236430d897e931f 0x1e824c8c8e311ca 0x1f3c3e149938fb2 0x26560a888368f87)) (q (w 0x1b8a4cbc4850af5 0xc8c4c649998d7e 0x267634986ac9337 0x1c642bf499f8bc6) (w 0x268e268856e9343 0x17a4d2c7070d4d 0x17e4357405f87ca 0xf1430d85a4934f))) (q (q (w 0x26ae1f184ca9353 0x12824d6c66f0ddd 0x1afc37049af877e 0x26ce1f284c69363) (w 0x26624dac3450de5 0x173c48d49b78e16 0x26ee0a288009373 0x26fe07989bd905e)) (q (w 0x81a3a8c75101a9 0x1a0415749c182f6 0x271613a82069387 0x8de11d82370575) (w 0xe9a11dc3bf0951 0x12142c249c78502 0x272e14582a69393 0x17e44e6c6970d59))))) (q (q (q (q (w 0x274630d86e6939f 0x104c3b787bf0f4d 0x1a5435549d383e6 0x275e0d682cc93ab) (w 0xaba4ecc6970d55 0x17e435649db8536 0x277e140839e93bb 0x1b8a4f0c3e50041)) (q (w 0xbac37149e38646 0x7cc3a0877093cb 0x279e24a84a28ee3 0x12da4f4c69d0595) (w 0x6b416349eb92c2 0x27be33a859693db 0x1d4a4f8c32f0dc5 0x148425147538faa))) (q (q (w 0x27d614b82ae93e7 0x27de2028435080d 0x824fcc219040d 0x1b9a480c8791202) (w 0x12a2291c5230c42 0x27f61df89fb8a3e 0xaba4ffc29f0041 0x69c1634a01865e)) (q (w 0x28161b482069407 0x281e45481511141 0x23524f0c3b513c1 0x235a504c90b02a2) (w 0x20da505c147028a 0x58c0f14a0d828e 0x18343734a0f82c2 0x284e0a380ec9423)))) (q (q (q (w 0xb3250ac6b90de5 0x13ba50bc67f0d1a 0x186c3314a198d82 0x287634e82cc9437) (w 0x1aaa3b7c76f03e5 0x6c40f24a1f8d22 0x11743234a218bce 0xf9c4ff82cc9447)) (q (w 0x13ba4ffc1af0d42 0xe92512c49f01fe 0x9dc3354a278502 0x258425c4a298c46) (w 0x28b60a280f49457 0x20ce41388330041 0x28be41a80df01b6 0x59442886a30599))) (q (q (w 0xa5c5004a3182c6 0x37406c80209467 0x28de26884bc946b 0x28e62fb828103c9) (w 0x28d64848a35119d 0x28ee0a28329074d 0x13f451ec3090da5 0x290614582a4947f)) (q (w 0x3b2521c4fd0da5 0x13c43694a4580f6 0x29261e784a4948f 0xdfa525c3450575) (w 0x1f5c3b34a4d8686 0x293e06081f30e8a 0x1022528c3c50b51 0x29561df8a5388fe)))))) (q (q (q (q (q (w 0xa8a52bc28b0575 0x19c43694a598612 0x104c4c987ca94b7 0x26d252ec6331327) (w 0x29865258a5f8ce2 0xd2c1c24a638a62 0x1bea533c13914cb 0x1f5439b4a698d7e)) (q (w 0x81a535c00d0ed6 0x1b4a536c31b065a 0x27041584a6f8606 0x29c614582a29383) (w 0xac2539c66d0b29 0x14c425b4a75852e 0x189e31385a494ef 0x81a53cc2eb055d))) (q (q (w 0x1cfa18ec31d0662 0xa6c05d473f8e82 0x29ee14e868e8e83 0x1bca53ec0710811) (w 0x71253fc3390d62 0xa741034a8182e2 0x2a161a28a569507 0xe82543c6c10d1d)) (q (w 0x18942134a8986be 0xed4334866308aa 0x19a410e86609517 0x2a3e330862b151b) (w 0xe1a548c6c7040d 0x11a42b84a9385fa 0x1ce439b800c952b 0x924120839e8e6f)))) (q (q (q (w 0x19a421c862a8e73 0x1dc43e94a978cc6 0x2a6e21886ce9533 0x58c0da8a830595) (w 0x2a7e14b82ac953b 0x7ca550c1ab040d 0x18343674a6b94d6 0x1dae3b581f29547)) (q (w 0x164a552c6750575 0x1e8c2094aa78cda 0x2aa618982068f47 0x2aae1958319040d) (w 0x2702556c70f1291 0x2706305868705c2 0x2abe387871b129d 0xaca558c21f055d))) (q (q (w 0x18a42d34ab38512 0x2ade33886f2956b 0x1cc639987310019 0x12f2399c3650df9) (w 0x182c5484ab9818a 0xba614e82e89523 0x1bf255dc3430581 0xcfc54c4abd8d7e)) (q (w 0x1bbc379823d0c66 0x2b0614582be957f 0x2b0e25d8677057d 0xa92562c3cf0b51) (w 0x1acc51f4ac794b6 0x2b2e39488e29593 0x2b3644685311139 0x2b3e24c829f0d1d))))) (q (q (q (q (w 0x2b4645c81af110d 0x282569c70f116d 0x1c6c35340a180de 0x2b5e1a18a5695ab) (w 0x2b663df87af08dd 0x132256dc1330ad5 0xb943474add892a 0xd2c37942e585ce)) (q (w 0x2b7e2df899c85cf 0x3d2050c0830141 0x9941c34ae180fe 0x2b9633784b695c7) (w 0x2aa2573c96b1055 0x87c19a4aa9863e 0x2bae1dd84a895d3 0x12542524aed8b26))) (q (q (w 0x2bc62a182e695df 0xa9c579c6750b29 0x19a421c866295eb 0x2be6125809c95ef) (w 0x2bee07b80f913a5 0x131257ec645040d 0x52c19b4aff8a9a 0x15242624b01874a)) (q (w 0x12742654b038936 0x2402582c6a301c6 0x16f43354b0781c6 0x153c37f45bd8cce) (w 0x2aa2584c6a306ca 0x81a585c323128a 0xb3218ac315064a 0x472192c05b00ba)))) (q (q (q (w 0x18c44e94b0d8442 0x19cc2dd4b0f8c5e 0x2c4e2f186ac9623 0xb2c58ac2490379) (w 0x2c5258bc68d142e 0x132c16682cb064a 0xcc1584b1581c2 0x150c4ae4b1981ea)) (q (w 0x2c7613883a49637 0xe941d383630629 0x81c18a8a88963f 0x2a2658f827b04e2) (w 0x145c58fc47d0b09 0x1b5630886d49643 0x160a591c60d0dc1 0xc2c36a4b2588ee))) (q (q (w 0x28c60708a308dab 0x15342c14b15962a 0x14242bf4b2788ee 0x3740de45098a92) (w 0xb2416581630482 0x2cae03a80f49653 0x18b4596c3d10b95 0x2cc627884a8965f)) (q (w 0x2ba2599c5dd0d5d 0x2ba615882af05b6 0x81a59ac2410749 0xe9c1af836304f6) (w 0x6d41644b378742 0x2c4658884ba9673 0x81a59dc3d10b75 0xd941644b3d86be))))))) (q (q (q (q (q (q (w 0xeec2cb4b3f8d3a 0x2c2638c8b089683 0x92416180590371 0x2d1630d86e09687) (w 0x27e25a3c6e11289 0x14c2e349f98486 0xad414c89f89693 0x16a25a5c3a7055e)) (q (w 0x1a0c37e4b4d806a 0x2d4634c85cb169f 0xac25a9c68b0559 0x1a7c2e54b558d16) (w 0x91e12386fc96af 0x170a39fc73f0019 0x9443334b598d32 0x171a5adc271074a))) (q (q (w 0x2d762c585d70d3e 0x2aa25afc2711551 0x2d861d383a506c6 0x6f25b1c2db06dd) (w 0x1bf4164863f0c6e 0xdac5024b658d3a 0x2d9e0ff8334940b 0xb225b4c1890561)) (q (w 0xdac37e8b6b849a 0xb325b6c69d0d7e 0x2dbe14b82cf0492 0x2ce25b8c5890b71) (w 0x2dbc5b14b398d42 0xf9c2034b63859e 0x2ac655882b096e7 0x2dd6008800f01cd)))) (q (q (q (w 0xb3a5bbc57901e9 0x16242dd4b79940a 0xa5c5b182ae96f7 0x2de634e8b7896c7) (w 0xb3a5bec72d166d 0x29b25bfc3650d3a 0x1bf25c0c29716da 0xf140c64b839522)) (q (w 0x101a5c2c2b1094a 0x28c25c3c4850bbe 0x5941584a31856e 0x144c2514b8982c2) (w 0xc9c18b82069717 0x7d40ff8336971b 0x2e4634386fc971f 0x1bc25c9c0350949))) (q (q (w 0xf9c5c34b958d66 0x2e663598af0972f 0x2e6e46683031015 0x1c0c37f863f1521) (w 0x2d845af8b36973b 0xc7c13d83a696bf 0x1a1c30286e096c3 0xc8c1d082af1696)) (q (w 0x1c0433d87029697 0x20ec06888c48e03 0xa5c14d80e68e07 0x2e862a1895a973f) (w 0x2e8e01b82210319 0x2be201cc03912c5 0x58c5a1405780ae 0x2be60b08ba292c7))))) (q (q (q (q (w 0x191a0ddc1630375 0xed41f746478c0e 0x16361dc858c87df 0x6fa0dcc1630371) (w 0x58c0de41bf82c6 0x18ae302862a837b 0x62a0c6c1610319 0x5840c7418b82c2)) (q (w 0x6460b08190831f 0xb3a511c6071445 0x1a543534b438d2e 0x2e9634a86ac9747) (w 0x263a4fcc16113f1 0x17f430a4ba78e4e 0x18662fe86188c2b 0x69230bc5fd0c2d))) (q (q (w 0x56c0d141a582b6 0xa560ae82948347 0xf62249c3af0925 0xeb41ed43d9875a) (w 0x18d62ff863487b7 0x18ca1dec3ab0779 0x5640bc46338bfe 0x28860368a2082f3)) (q (w 0x28251ac8811469 0x34455d40a18286 0x2a763508a9c9577 0x2c5a545c1fb1515) (w 0xed44ff4b178cfe 0x2ea627e8ada93ff 0x2c52587c5ff161d 0x6c04a4b15856e)))) (q (q (q (w 0x1d660ac8758812b 0x3239ec73d0019 0x1cec00647358e6a 0x1cee3b381f2801b) (w 0x7ca3b3c76903e5 0x1dd414a41f38eda 0xa563bb82948ed3 0x104a3b6c79f0825)) (q (w 0x1e9420947758f42 0x1e7e3d384128eef 0x124a209c7a90825 0x1ec424947a18f66) (w 0x1af63ed86bc8927 0x1e523a7c7d70e9d 0x1f5c3e447958fae 0x1cee3eb873a8f4b))) (q (q (w 0x1cd23b6c7d70ed9 0x1f643b347358fb2 0x1dd63ec87748ecf 0x1d6a3a3c7d50e8d) (w 0x1f543b0475b8faa 0x1e363ea878c8ec3 0x1da23ccc7d50f31 0x1f3c3c747698faa)) (q (w 0x363e7800c8f1f 0x1dda0f9c7cf03e5 0x1efc3a547778f9e 0x1d5e3df87568e97) (w 0x1e6a3c8c7bf0f21 0x1efc3d7479b8f7e 0x1ea63df87b88f4f 0x1e7a39ec7bf0e79)))))) (q (q (q (q (q (w 0x1efc3d0479f8f7e 0x1d963c487648f43 0x823a6c7890e99 0x1074010478991fa) (w 0xede1db8020883b 0x821d9c3b30041 0x23ec01047af90b2 0xea61d480208f63)) (q (w 0x821dac3b50041 0x105c01043b98772 0x108e2118020882f 0x823d9c88b0041) (w 0x234c01047b991e2 0x1f2648280208f7f 0x823e7c9090041 0x22f401047d591d2))) (q (q (w 0x1f6647a80208faf 0x823edc8ed0041 0x1fbc0104859914a 0x8640880208fdf) (w 0x109a00fc01f084d 0x54213481190ba 0x6e00d8426802b 0x1e22213c8751021)) (q (w 0x59c2c6478990ea 0x1ebe0ab87ae8b1b 0xea23d8c8730f61 0x59c1dc43a990b6) (w 0x1ece42487b28773 0x1efa3dcc8690f71 0x21f43e447bf90aa 0x1f3e44087ce8f93)))) (q (q (q (w 0x1f5a3eac8610fa9 0x21b43ec47d790a2 0x1f6e43287da8fb3 0x1fba408c84d10b1) (w 0x201401047e38fc6 0x1fbe54e82c68043 0x25242cc6a31629 0x5c457a4095801e)) (q (w 0x6c00a83b690bb 0x12644b7863d1117 0x37406c87be914b 0x1b5c30685aa917b) (w 0x12a425284f10d12 0x23a61a1897c91a7 0xa8a476c1710b35 0x222a478c17113de))) (q (q (w 0x181431088a50aa2 0x128c4bc8499092e 0x1ac5cb488b8a26 0x12641e383b6914b) (w 0x144c25184a911eb 0xbec17e882091f7 0x17ac1e2840891fb 0x632484c485120b)) (q (w 0x27be1588ab10066 0x5400d801f1201 0xf242044a9d9282 0xeca57ac5eb090a) (w 0x240258ac0dd01b2 0xaf25d5c0dd01b2 0x2ebe1a18bad81a2 0x2ec60d786a10b8d))))) (q (q (q (q (w 0x169c14c861f0669 0x60c5aa82b50562 0x154400d4bb38bda 0x89c3714bb58a96) (w 0x78c10c8190976f 0x2ee60d885e71442 0xaba5ddc35712f9 0x1b1c5588bbd866a)) (q (w 0xa6c1584bbf8d0e 0x28144f44bc18306 0x2f161a583809787 0x101a5e3c2fb070d) (w 0x2f2e2428bc98bee 0x274a5e6c2fb1789 0x165c2fe820f0862 0x18dc3314bcf8b2a))) (q (q (w 0x9441b64bd18bc2 0x2f4e35f8a690dfe 0x15062a0853b0f3d 0x2f561a58343119d) (w 0x37458a83b50809 0x6041584bd781b2 0x20225edc29717b3 0xeda5eec2fd0606)) (q (w 0x15ea5efca17035a 0x2f8e2a88be188ee 0x128c5f2c4990765 0x3643d94be78952) (w 0xc0c4a94be981ba 0x37406c881097d7 0x2fbe17d895297db 0x170c30f81ab1521)))) (q (q (q (w 0x1a6431b8bd10dfa 0x170a5f8c5ed0b16 0xd9c1d24bf3835e 0x9bc13c8b3c97eb) (w 0xe9213cc3a70742 0xeec2534b3d86c6 0x165433686ce97ef 0x2fee0b4859697f3)) (q (w 0x2ff60cb819d14d5 0xaba5ffc6bf0dfd 0xaba600c6e30d0e 0x14ac50a4c038532) (w 0x30160cd8b70942b 0x712296c52d0ad5 0x172a603c15b02b2 0xa4c15e4c0987c6))) (q (q (w 0x14ae295856a9817 0xaca606c5531539 0x1b0c3714c0f82d2 0x14ae27a852a9823) (w 0x1624609c19b0b75 0x305e1ee8966982b 0x1efa60cc51d135d 0x306e00a801b003e)) (q (w 0xafa60ec6710575 0x6c3e74c1f8332 0x2a2610c949002a 0x2ffa041c08300e2) (w 0xd443794c238e1a 0x57c2ca8866984b 0x1b444a14c2782b2 0xc32614c5fd0c06)))))))) (q (q (q (q (q (q (q (w 0x7cc3c2430d8ef2 0x1b3a3bcc2d306ba 0x1adc36947858c06 0x1c12616c2f71857) (w 0x3945834c2f8d36 0x8c411986f0960f 0x8c411986f49863 0x30d638689b09867)) (q (w 0x30de3b687c10c31 0x30e62fe820f085a 0x30c261bc5fd186d 0x3076118822f183a) (w 0x1dca61dc6330ddd 0x1eaa134c2690e76 0x13123d5c46f0eda 0x186261ec69f07c6))) (q (q (w 0x1cfc3c94c3f841e 0x31061d5802d077a 0x29a2621c6a315b9 0x18042ca4c458e12) (w 0xb543b4876a988f 0xe7c18f8b9c85ab 0x16ea3b4c71706ca 0x8bc1604c498cea)) (q (w 0x8c415d4c4b8462 0x1e162fe8784989b 0x313e0ad8159038d 0x30aa628c20d0dad) (w 0x177c3324c5385e2 0x16462c8867898ab 0x16ea62bc69f15b9 0x8bc5b84c598092)))) (q (q (q (w 0x16242ca4c5b8466 0x113c22985b698bb 0x318619189f498bf 0xef262cc04718b1) (w 0x18dc3344c638852 0x319e2c4859298cb 0x166a634c323153d 0x2342635c42f0866)) (q (w 0x1b8a636c9030e46 0x1f1a637c2b30d0e 0x1f1e2fe8c3f0ee2 0x30fe30185ff0ddd) (w 0x1bca3c8c7910779 0x31ce19f8c718d76 0x31d6384872311c9 0x31d44718717129d))) (q (q (w 0x31de31b870098eb 0x177c63cc4890cc9 0x31f61f185c098f7 0x316263fc6370bbe) (w 0xbac1c04c818b12 0x15bc22586ee9907 0x17f46234c858a6a 0x321e19f8380988f)) (q (w 0xeca553caa70da1 0xcf41c04c898076 0x188c0c64c8b85e2 0x323e01581c6991b) (w 0x5400f801b0f71 0x31461078c509923 0x256a649c6370e09 0x21f45854c958a6e))))) (q (q (q (q (w 0x149c4ad4b0b8646 0x326624a84a6992f 0x322264dc3390de5 0x149c2634c8982c2) (w 0x306e46f8c1a993b 0x1bfa64fc1690b35 0xf4464e4ca18e2e 0x1fa2651c0c5193b)) (q (w 0xd1c1c24ca5850a 0x32a62908800994f 0x32ae252843b0a49 0x26c2656c63d14d1) (w 0x32c61968caf8c46 0x2662659cc03040d 0x7c1da49998e12 0x32de3e98632996b))) (q (q (w 0x170a65cc3610df9 0x321a65dc5df0c6e 0x97c3b74c8785e2 0x6d42e14cbd84b2) (w 0x1c246584cbf8c76 0x1da413d8b9c9983 0x1da638b869d06ca 0x7c00a801b0fa9)) (q (w 0x1a342514cc39226 0x331e4b58834998b 0xe02664c363073d 0x1c12665c2f10676) (w 0x2c1c2644ccd8d06 0x2ac45c24b078d46 0x132a5c2c9870536 0x333e35183e501ca)))) (q (q (q (w 0x1bfa668c6b31369 0x1afc3848cb1140a 0x335663989d299a7 0xaf2659ca6d1965) (w 0xd845ce4a5f94be 0xd845c14cd78e2e 0x2e0e38b827b04e2 0x27d266cc5890b2d)) (q (w 0x11442dd4cdb8642 0x66c2c485d1180a 0x177c31b8af699bb 0x337e38b86371706) (w 0x30f2670c3bf0949 0x18b43774c3d892a 0x33961f1840699c7 0x18b437b4ce78bbe))) (q (q (w 0x11cc23f8a9c8def 0x33ae36186e099d3 0x81c53686230dc1 0x33be29b856a99db) (w 0x29ba678c01b1911 0x1b342b54a6f89fa 0x18e41ef85c899e7 0x252400f8c2099eb)) (q (w 0x33de278856a9843 0x29ba5d1c70f1745 0x18b437a4a6f8d66 0x33ee2e88c1499f3) (w 0x15aa236c46d0ae1 0x9c41034cfd89fa 0x1bec4a44cff84f6 0x5841564d018c16)))))) (q (q (q (q (q (w 0x181c6804d0382ca 0x341665883609a03 0xe7a683c6870561 0x1a242e34d0999fe) (w 0xf9465a4d0b899e 0xc0c1c04cb587ba 0x164a687c3431a1b 0x12544c34d118852)) (q (w 0x34561e184089a27 0x297a68bc067080d 0x1c42034a5f868a 0x12242034d198912) (w 0x11cc2ad406780ce 0x18242c64d1b89be 0x101c01a83fe9a3b 0x34861a283849a3f))) (q (q (w 0x1a54691c5f30d59 0x349e0cd81c49a4b 0x34a624a83f30949 0x2c8a695c62d16e1) (w 0x17cc3534b2385d6 0xf9407284c69a5b 0x34c624e83b69a5f 0x1aaa699c6b30ddd)) (q (w 0x18f45474d358e52 0x34e631f86fc9a6f 0x34ee310851d12fd 0x1a9a69ecaab055d) (w 0x35063488d3f8e1e 0x34226a1c68d0565 0x9746534d099806 0x67c54c8634994f)))) (q (q (q (w 0x316e62d83849533 0xd0c15e4d458682 0x317e62f856e9a8f 0xaea6a4c04b07b1) (w 0xafa6a5c341033e 0x111c2db4d4d8342 0x317e62f8d4f8896 0xb226a8c263070d)) (q (w 0x154c2624d53834e 0x355e2ef85c09aab 0x1a6c63f4d598c6e 0x356e31685b898ff) (w 0x170a6aec66f0da5 0x1b4256fc5c115be 0x2cc0834d5f85fa 0x358e1e2818c9ac3))) (q (q (w 0x17cc6b2c7290d5d 0x35a622d83ee9acf 0x2c126b5c06b0f65 0x2d841b04d6d87c6) (w 0x1a7455e4d6f8e32 0x35ce39086de9ae3 0x1b7a6bac5130951 0x33fc59e4d778c36)) (q (w 0x35e659b8317171a 0x2e0a6bdc0e101dd 0x291a6bec6990c6e 0x1445a44a4785d6) (w 0x35fe0198ac49693 0x3c250fc713143d 0x360e1668d8180a2 0x361640384fd1135))))) (q (q (q (q (w 0x164a6c3c0db0f65 0x3842644d898c1a 0xe7c3268c349b17 0x193655e863f171a) (w 0x2ea26c6c3c70f65 0x6cc1634d8f8a6e 0x364e3868abc9b23 0x3d26bcc7231af1)) (q (w 0x1c6c3554d9580de 0x38450b84ca9b2f 0x366e03583b69b33 0xe826cec5ef0d59) (w 0x6326cfcb6106c2 0x3c22d0c03b0b42 0x13c07a4da181be 0xf1c6b14da381de))) (q (q (w 0xac4558818c9ac7 0x187c0c385a69b4b 0x4e4299856e9b4f 0x36ae2c585a69b53) (w 0x132a5b5c25116d5 0x358c2544dad892a 0x36c6682864c9b5f 0x6f26d9c4690ccd)) (q (w 0x14844c64db580b2 0x84c61b4db78652 0x36ee10e839e9b73 0x12826decab10b41) (w 0x36bc1584dbf878a 0x370e12081bc9b83 0x144c3734dc5858e 0x3726242866a9b8f)))) (q (q (q (w 0x15aa6e5c0e51b59 0xe1a6e6c4f30a52 0x160a6e7c30118a2 0x57415d4dd1890a) (w 0xf1c2504dd382b6 0x375e03980f49bab 0xad4157829b1911 0x139427684a29bb3)) (q (w 0x376e31f870089db 0x18dc47985cf0b6d 0x1acc48386fb0c5a 0xec41d783ad0cf2) (w 0x14cc56d4ddd91de 0x377e1848a4095b7 0x23ba6f0c3c70951 0xd0c4184de3878a))) (q (q (w 0x379e35986789bcb 0xebc2bd8715120e 0x26126f4c28b0762 0x261641883af075a) (w 0x37b64738deb89a2 0x1702649c6991925 0x1a643218def87be 0x37ce2ea85969be3)) (q (w 0x37d634c86370df5 0x37de1d783ad14ed 0x158c628822f149d 0xdfc15286b7027e) (w 0xbf452b86790702 0x23dc42b83af0516 0xe1d8800b0006 0x52005cdeb1175))))))) (q (q (q (q (q (q (w 0xea408083c713f6 0xbf44a949fb91f2 0x31461df8aee949f 0x23e460b89fb003e) (w 0xa2c33c49fb892a 0x2a3a6f5c3b1075e 0x1184076845707fa 0x2cc00f8115098e)) (q (w 0xf141d48525196a 0x1cbc25289870876 0x1a9447c885b0d96 0x1f1a21dc9fb092a) (w 0xe146a28593041a 0x215c2e78c730702 0xd1420683b10756 0x103434f88f2881b))) (q (q (w 0x2cc26584c70a4e 0x4fc47783a9196a 0x129440783c5078e 0x10ec48185210a3a) (w 0x241c24a88f910b6 0x128c46888eb13f6 0x23ac00588e7092a 0x402005c4ed1176)) (q (w 0x1a7c63e440d828e 0xebc1d684be8877 0x103405c84a293f7 0xea405980ee98fb) (w 0x2c63e84a9078e 0x7342e14c7d89da 0x18f42a887009a8b 0x40c00f82e31bf3)))) (q (q (q (w 0x541d442e38202 0x37f623b8dfb803e 0x1c54288851505c5 0xc0c4c142e391f2) (w 0x1454481880f1bff 0xb8c48384f10a26 0x2344276800b18fa 0xb7c19081048017)) (q (w 0xb8e34684a4820b 0x41463ec2af1bb2 0x380616f8102820b 0x41405b82af12ca) (w 0x14dc4c08906820b 0x15aa701c56b0a4e 0x380c4738e058a66 0x3bc096815111d6))) (q (q (w 0x5c466c4e0389e2 0x16b42e988ef1c0f 0xfd41fb844111e6 0x305c265801f07c6) (w 0x38261d588f90d36 0x5c42ea8cd911e5 0xf1426588ef0d3e 0x240c28e84a5196a)) (q (w 0x241c1ab853712b6 0x1fc444818b1c12 0x54447584d111ce 0x20c470180ef01e2) (w 0x23e442d810303f2 0x2cc05c80110756 0x5140774e039146 0x380e0598e031c13))))) (q (q (q (q (w 0x2cac705c1450201 0x2c0828e030752 0x132a701c8bb09da 0x5c46f94e0d8d3e) (w 0x12926f9c3b10756 0xf144694e0f878a 0x384e2db88f29c23 0x222470ac07f01e1)) (q (w 0xea46f980b31c2f 0x228c1e283c711de 0x26aa082c4a9020a 0xeb460949ab8d3e) (w 0xca43714e198762 0x2c27681049c37 0x12046fe400b9c06 0xa6c0c083a8820b))) (q (q (w 0x347a6fec2af056a 0x77a701c3e3090a 0x2dec4794e1d8bee 0x38861f184049c3f) (w 0x19e2711c5210dc9 0x144c6ea4e258d62 0x14cc4fd4e27892a 0x14846f04e2981a2)) (q (w 0x13b41d481011c57 0x3c41fe84a49c5b 0xf742654e2f8d5e 0x2e438f8e2e9c63) (w 0x1a542644e2f8166 0x38d628988ea9c67 0x350271bc2fb0701 0x38dc4514e398be6)))) (q (q (q (w 0x1484407813f055e 0x128c71a8de5016e 0x2de71788d10172 0x129436d83fd0d5d) (w 0x2cc05c80f10946 0x23fc45d8e2d016e 0x32ac25140b78016 0x239c71488309957)) (q (w 0xea44c388bb092a 0x23cc70c88889bcb 0x37966f288ea9c5b 0x241c47385551c65) (w 0x338400f896b1c52 0x379405c80b31062 0x23fc27688bb11f2 0x23ac05b89030016))) (q (q (w 0x2de09c856a8167 0x41205cc2650709 0x1c9c357410591f2 0x239c06884be9bcb) (w 0xeb42a78e299062 0x241a717c527075e 0x2e9c47f4e3399a2 0x2e059800b1c6b)) (q (w 0x2ce262805b0991 0x178c2c682e5020d 0x2cc27580170bde 0x2c47c84950d2a) (w 0xfae1f584c685cb 0x16361a181390709 0x1a9a2f1c69515a9 0x20c256ac6950e4e)))))) (q (q (q (q (q (w 0x1c6c483890312d6 0x23ac34a86a71a82 0x186c2d34ad595aa 0x22ec1728ad49c77) (w 0x38f602c84ca85cb 0x23424fdc0d113f5 0x1c6c394890319a2 0x20c429389fa9c7f)) (q (w 0x27ee47388eb132e 0x11c42c18527097d 0x40428c81150036 0x23e41d689fb09ca) (w 0x3444758017075e 0x234208ac8e71062 0x1cac48389031732 0x20c408a87110e3a))) (q (q (w 0xb9400588eb11ce 0x350448341159176 0x39061e285a493f7 0x3342721c19b1509) (w 0x14c471f4e458a62 0x38fc38789069c7f 0xb944738115131e 0x1b6c15741159176)) (q (w 0xb9625284a90d1a 0x306271fc2fb0549 0x12544f94e47892a 0x131c27581009c93) (w 0x382a725c01707ca 0x125425180ef09ca 0x37c4f98e4a9c9b 0x5c7264e4b892a)))) (q (q (q (w 0x1a6c7194e4d81be 0x131c26589030a4e 0x125406f83e51c96 0x1b8a725ce4d11a2) (w 0x392c0054e4d8d0a 0x4b42b54e4b9176 0x37b2728c4f11c9f 0x22ec08a88ff1c96)) (q (w 0x5c2068da2822b 0x2c08a88eb09da 0x126402983b68017 0x36fc528803307fe) (w 0x216c2428909078a 0x103624a8dbe822b 0x1c544688e331205 0x1614293872d0e42))) (q (q (w 0x6c0824e338afa 0x392e1e284a8820b 0x17ac08a86891b7d 0x177c2fb8e2c822b) (w 0x90c5a785c29ca7 0x2a3433482870482 0x241c38a86990c6e 0x23443f6826514ca)) (q (w 0x4b40a8814f1062 0x23cc7198b4f9112 0x128a719c8891c32 0x23d642d88a511ea) (w 0xf1c078805b17cd 0xa6c24e80ba9cab 0x39542034e5781b6 0x394c719807f0812))))) (q (q (q (q (w 0x38ce24288bb10b6 0x222403f88f50811 0x17342e785d511e6 0x45447784851c66) (w 0x23d624c84a2822b 0x2d3a719c4951355 0x2d3e70c88f30bbe 0x38b26fdc01b1bf5)) (q (w 0x38b62e685d70bda 0x412675c61b19d5 0x41621b847711f2 0x1b4c28a8303101d) (w 0x1c5448189070d66 0x260c4834e558e42 0xeb45938e289cb3 0x37ea714c527075e))) (q (q (w 0x38a42c14dfb91f2 0x38a628281051bf6 0x1cb445d81150a22 0x90c3334e5b82a2) (w 0x17542bb8b4e9cbb 0x38a25a7c8ef1112 0x14442788b4f1caa 0x45445d8e5b11a2)) (q (w 0x18f41818e58969f 0x240c5478dfb101e 0x144c28285150a22 0x37f2714c4f111f2) (w 0x11745548bcb00da 0x2a3c6fd88d10c82 0x144c28285111c52 0x15dc47c885b0bee)))) (q (q (q (w 0x4545a78ae10af2 0xfae06f83ea822b 0x383c24c8075076d 0x24241e283ff00a6) (w 0x2d3e2f5848510b6 0x4526fec07515e9 0x12647074115969e 0x38a62a88dfa969f)) (q (w 0xdfa13fc27f074d 0x12dc4734e55868a 0x152c36284ee9cb3 0x397e2fb88889cb7) (w 0x398622b84590e01 0x234417d89531061 0x39961ef83fe9cc7 0x379e1d883af1bcd))) (q (q (w 0x2342733c0c50579 0x160c0a8883112a6 0x379c48387150aa2 0x240c6fd880f0612) (w 0x144c28285150a22 0x14140824e698516 0x398c40741059cd2 0x15f4451814702a2)) (q (w 0x398e451810508ee 0x20c44838bbb11cd 0x228c73185510a9a 0x39a60a88b1e9cc7) (w 0x20c45dd8e2f120d 0x38be45d81151146 0x37ec4ae8e471205 0x153c2a48831120e))))))))) (q (q (q (q (q (q (q (q (w 0x398c2938e2f11ce 0x2862717c8bb022a 0x13ba50ccdfb092e 0xec41d784971c4a) (w 0x37ec2408de889df 0x4147318e2f09de 0x22ec08a88a30516 0x41411d44ef8016)) (q (w 0x38bc27789031432 0x228c082800b1cc6 0xaf2082c8bb022a 0x13be1458115868a) (w 0x128a082c1051c69 0x37a62828a19892e 0xa8a2f2c5e50d59 0x12744d54e2585fa))) (q (q (w 0x17cc56a88ba9c5f 0x41472288ea95ab 0x239c2f989fb1176 0x1fc4f749fb95aa) (w 0x38d638d898e95ab 0x23424fdc9fb1206 0x27ee2f989fb1aca 0x198a731c4730cd1)) (q (w 0x1dea735c66b08b2 0xf141ff477b8e8e 0x39b61ee84730bd6 0x37ea716ce2d1175) (w 0x39be28e850b1cda 0x228c68f8e570751 0x1ac03f88891be6 0x2c1ee8473080e)))) (q (q (q (w 0x394a738c9fb11fe 0x23bc7388e538b9a 0x142c6fd88bb1cde 0x394c45d4e6f8a3a) (w 0x1c2431e86609ca7 0x16943448e0e9ce3 0x101a73ac3c51ce7 0x23cc03f8e7787be)) (q (w 0x23fc2ea85cf1112 0x186c73a4e7993f6 0x183473889069ceb 0x23bc73c859314ee) (w 0xeb472984731cea 0x23ac1d883ab075e 0x4fc1c04e71820a 0x39bc73888e69ceb))) (q (q (w 0x39be28e850b1bf6 0x2ec738c06b0839 0x132c22b8681080e 0xea273cc3dd098e) (w 0x39e473dc0df01b6 0x12542528e53078e 0x37ec73784d111ce 0x2c42d850b0a3a)) (q (w 0x27ec47f810511d6 0x173c70c8e169ca7 0xf1c73d89ab11e6 0x22ec70784a511de) (w 0x23ac26888e7092a 0x385e4fd88ff020a 0x2dec2db81751531 0x379c33c85970d6e))))) (q (q (q (q (w 0xebc20783ad0b9e 0xec41d588f710ae 0x22ec14589fb11fe 0xce400188d0881f) (w 0x149c6ee87050e2e 0x1ac4145810511d6 0x23cc31b86990b1e 0x37ac3598907081e)) (q (w 0xe45d89fb11fe 0x203c38b851f151d 0x20c405b813311a2 0xc2b5856708d2) (w 0x23cc44485e10c6e 0x23e42c7840f1be6 0x241c278810511d6 0x23fc70b8deb0d66))) (q (q (w 0x394c48188bb13f6 0x37ec31e86688007 0x1c5c286851f050a 0x4dc468880f0fda) (w 0x11a441880b70266 0x414475856b0ace 0x39ea207ce1709e2 0x125434d84c91492)) (q (w 0x26164c288e691ef 0x38b4207852711ee 0x385c6f586b3120e 0x23bc72989031176) (w 0x1ac1d440038006 0x395c57780f5006a 0x12dc2b588e7025a 0x23ac00583af075a)))) (q (q (q (w 0x1ac076440f820a 0x39ec4d983a891ef 0x2c24a8e57130e 0x22ec4c2840f0a4e) (w 0x13c470b80031146 0x2e73086668007 0x1702207c495182d 0xc251498587ce)) (q (w 0x4144758ded092a 0xe45d89fb11fe 0x37ec5828e710809 0xc47c885b196a) (w 0x26ac03f8858820b 0xa7c05d48bb81c2 0x132466784eb0752 0x38435181050936))) (q (q (w 0x22ea082ca530006 0x1ac1d4829f093a 0x1322082c003020a 0x1d407848bb8936) (w 0xc07081051367 0x16a401983a8820b 0xb1c345829f00a2 0x10224fdc0030596)) (q (w 0x11c42044a49890a 0x2a6626888eb14a7 0xeb425b85331061 0x239c6eec4d1075e) (w 0x1a246bf4de7820a 0x13c06c84a50752 0x379c4754d7f8006 0x36457a83a89bcf)))))) (q (q (q (q (q (w 0x379c078800301ba 0x203c28a89b695eb 0xbac17e82fb1206 0xce441881230702) (w 0x27ee001869d13f6 0x241c6f5c5431061 0x12dc25d8de713f6 0xebc08288e7075a)) (q (w 0x9943f649fb95ea 0x4b40a783871112 0xac407782eb0306 0x27ec4518297055e) (w 0x3ba4fdcde70006 0x27ec4688ded82a2 0x1d41d449fb9bce 0x2bd44fd804f01b2))) (q (q (w 0x6bc0f143a98006 0x1ac5a7841c93f7 0x14442048dfb00ea 0x216c25485770a0a) (w 0x2a646bf80ee8aef 0x41447383a90aee 0x37447b41059bce 0x8ee288823a8753)) (q (w 0x379c0828de91bf6 0x4144e688fe820b 0x3746c141058006 0x4162f581048aef) (w 0x1afc30d87090dbd 0x64c0d78e1e9533 0x35fe34b8d2295eb 0x37746c1c8ff0006)))) (q (q (q (w 0x385e6f988889bcf 0x379e6f38aef11cd 0x222270cc365058d 0x173c2ea88f3035e) (w 0x1c9c3554e1f8006 0xc6f388eb0d2e 0x394e03f84089c5b 0x23bc2ea8889090a)) (q (w 0x23fc6f388eb020a 0x1fc70b4e6f9c5a 0x4144778e2d11fe 0x379c4758a491c2f) (w 0x39c634682ca9c5b 0x203c5e382651cbd 0x53c0a388d10fda 0x385c07a812d02a2))) (q (q (w 0x379e7168de711d6 0x128270bc5cd1cdd 0x1c2c4bf4e2d8a26 0x39be0d782cc9cbf) (w 0xa5c70b8bfb0561 0x4144778de71146 0x41600183b10756 0x2e2c27889831205)) (q (w 0x241c5b1867f0946 0x2c540778b7902a2 0x2ac4157803b05d6 0x41447c885b0562) (w 0x3c26f3c003052e 0x14c6cc4e17806a 0x2f1a6ccc6a300a2 0x23444078e7984ca))))) (q (q (q (q (w 0x5440a387ed1112 0x3bc03d807f025a 0x228c1e38b1501e2 0x414001885b1bce) (w 0x39ee1fa80f08fdb 0x1a8c07084950996 0x1fb447584d111ce 0x156a3f6c1050006)) (q (w 0x1fb46c14e7d8832 0xeb429984b68fdb 0x35fc47f4d83875e 0x2bd273fc0031be6) (w 0xdfa57ac003075a 0x77c740c33904ae 0x165c0b48af5058e 0x2bd600183b10756))) (q (q (w 0x1a845d8868b0599 0x173c47983c713fe 0x23fc2fb8af51c3e 0x216c73f8889139e) (w 0x23aa57ac1050006 0x23fc4738ddd1bce 0x6345b189cf0d46 0xac4558803b16f2)) (q (w 0x234457a88a3052e 0x41400188f910b6 0x149c6214af58b1e 0xc6ee856b11ce) (w 0x203c27e812d0fda 0x2bd40a888eb028a 0x34d634b8d349cff 0x34d447f8e7f01dd)))) (q (q (q (w 0x41257acaf50006 0xc35184cb1cf6 0x27d44514e7b892a 0x39fe175800305fa) (w 0x23e442d815116f9 0x39ec4734b7d8006 0x23ac47f8ddd1cf7 0x39fc4688b7d1a6a)) (q (w 0x378c0018af505d6 0x152c7144af5820a 0x1c2c4bf86ff087a 0x2f325bec5130d7e) (w 0x150c25b4ddd8262 0x37744078e4911ce 0x20c43f683af075a 0x39fe57a89031c53))) (q (q (w 0x89c502869d16f9 0x241c38589b712fe 0x144c6f388a31cfe 0x41400188f910b6) (w 0x39625becaf51206 0x118421e8dfb0aa6 0x2ffc37e86df0a4e 0x1fb408283af075a)) (q (w 0x1c2435f80030d3a 0x23ba6f3caf51206 0x1b9430686290b26 0x20c409c838105d6) (w 0x216c6f38339140a 0xc1d883ab11f2 0x240c35f8b7d11d6 0x190c70943ab95ea))))))) (q (q (q (q (q (q (w 0x149c19c87050c5a 0x4fc17d856b0702 0x142c2908dfb101e 0x1afc1d584f10a3a) (w 0xc1d883ad0d3a 0x2bd44818b7d11d6 0x38a448343ab8fda 0xeae57a89030756)) (q (w 0x2d8c53b86a311cd 0xa5c5588b79120e 0x2df447583ab1146 0xebc47c885b075a) (w 0xeae1b987ed0006 0xebc1d68deb096d 0x26c21d8ce7b0fda 0x9345c682071b76))) (q (q (w 0x1c3416582c7053a 0x241c34e83651b26 0x216c1d588d10762 0x2bd4481800311f2) (w 0xec634b8d968757 0x222434589ff0b8d 0x173c2ea82cd11e6 0xf141e388ef1c3e)) (q (w 0xc42d86ad11fe 0x18a61d585cd020a 0x23fc47985cf1bc5 0xc31486970d42) (w 0x2c521d5c3ab020a 0xc42d83ab078e 0x1a5c6ce4105820a 0x18a656a80f08757)))) (q (q (q (w 0x32b23f6c54f0df5 0x1d840d2480f8aa2 0x886110818a9063 0x3fe24f80ff0175) (w 0x78a24fc18314e9 0xe02468c5e700ee 0x1c420048f385fa 0x105423b8d3680e3)) (q (w 0x25d415f48ff8e2a 0x13241f68d309207 0x29aa56ac69f098e 0x352c15f833b015a) (w 0xa641564af58576 0x9ac4e24b7d8306 0x6ac13681e4938b 0x34c635082c8995b))) (q (q (w 0x102422e805307dd 0x1a642e04d3787fe 0x378e3508a7a9b77 0x379e31b86990b91) (w 0x37ae1a7835513a5 0x78a6fdc03b0315 0x1f7a709c1e70482 0x1d0270fc1410272)) (q (w 0x28146b847418932 0x38a64ba82bc9ae3 0x1b7c11382db040d 0x13442b54e598dc6) (w 0x1a6c24d8d549cf7 0x39fe18386d29aab 0x5e24d7c511135d 0x1cf43ad80d3183e))))) (q (q (q (q (w 0x1b5a741c76f0ed6 0x3a1618382a30426 0x34c15f804b0975 0x3a2622383da9d0f) (w 0x3a2e1a285311455 0x3892746ca4b10fd 0x3a3e425815902ba 0x219a748c34b1455)) (q (w 0x174c2e78847093e 0x3a561e884bc9d27 0x37406c8b690f5d 0xd8c6a94e97852e) (w 0x3a6e07084ca9d33 0xf6274ec4f11305 0x16ec317876d091e 0x177c3ca886b0b72))) (q (q (w 0x165c30783bd0f16 0x17ac33c8867184e 0x1c000815d02b6 0x21bc42b815f02b2) (w 0x275a3cac6b30b9a 0x4c41c049d781ca 0x18d2750c3031d3f 0xef41e9878b0f4a)) (q (w 0x165c3078b7b16e2 0x177c4338c2710d6 0x564000815b0bd6 0x1e2e2e681ed02be) (w 0x1eba3d2cd291609 0x217c24a87a5199e 0x1e2a3d2c7950f16 0x1e94689885f0f2a)))) (q (q (q (w 0xe041a588248f17 0x214c157813f05d6 0xa5c5008c611006 0x32ca3cac78b10f6) (w 0x55c3848b6d1962 0x1e5443f829710e2 0x30023cac78b10f6 0x21ec19187250a26)) (q (w 0x1e963ca88630f16 0x18344358d5b0ccd 0x17ac43385950bbe 0x17340af815902b6) (w 0x95c13287e10916 0x21ec2e68721180e 0x214c3ca88630f16 0x17dc423478b8f4a))) (q (q (w 0x3643d7478b8f16 0xa5c314479581ba 0x2f643ca449f893e 0x129a24fc297093e) (w 0x21ec4c184f11ac6 0x19fc24f862998c2 0xbac34e887f0562 0x2c623d2c297055e)) (q (w 0x1e544128bc5025a 0xb1c3d28853052e 0xbac34e887f03ea 0x2be23d2c297055e) (w 0x28c33284030b46 0x1841e887e10912 0x301c0e385bb04ca 0x211c0af815902b6)))))) (q (q (q (q (q (w 0x100c31488528807 0x3a4c175849f0f16 0x128a201cd7f10ee 0x90420145a389e2) (w 0x19fc0fa824d0496 0x21fc14b82b1055e 0x92e350886b0d3a 0x90c12782510805)) (q (w 0x21fc435824b0f4a 0x1a7435082af0562 0x92e0fa82970cfe 0xdac43f85431455) (w 0x150c748424f8672 0x2dbc4c387948807 0x149c25c46298496 0x150c25c47a58e0a))) (q (q (w 0x1a1424687a510fe 0xa5c5b5824f0c52 0x38442f8825018a 0x2ef2127c24b16de) (w 0x2cac47d8151028e 0x217c12784d110c6 0x55c06e879501c2 0x7d46bf8877052e)) (q (w 0x92e1258b6f03fe 0x1652127c4850cc9 0xf8c5ae46298c1a 0x23ee2ea88670f2b) (w 0x383a500c7990f99 0x26a443d4b5d892a 0x1274543801e96db 0x169c2d28c890782)))) (q (q (q (w 0x149c2624a878c36 0x1acc33c86ef091a 0x18b431c8a8710f6 0x31fc0db85c110fe) (w 0x21c40ae88fb07c6 0x219c2c586a102be 0x23ee2e9886b0baa 0x36fc2d284f11545)) (q (w 0x1acc33c848d078a 0x57c0ae863710fe 0x1b2400f4a878b16 0x61c30e87af040e) (w 0xf1452885a50312 0x6dc125887102ae 0x162c2e083df0b86 0x1a843c585d510ce))) (q (q (w 0x35fc43b85d310d6 0x2092364c49f108e 0x25bc38a88630a66 0x12dc359852710fe) (w 0x1b24347848d0cf2 0x57454385c107a2 0x21ac2c586a102be 0x219c47d885f0ba6)) (q (w 0x1e2c24f88470baa 0x2db414b8d7f10ee 0x1754433858b0f16 0x127c42385d310d6) (w 0x1eba364cd7f10ee 0xa5c6fe8577169e 0x21ac35085d510ce 0x211c6bf88770ba6))))) (q (q (q (q (w 0x38471948fb893e 0x218c268885f150f 0x21dc2e9886b11f6 0x1b2424f88471afe) (w 0x71c03080f08d93 0x1b2447dc15902b6 0x31e2551c49f108e 0x57c0ad85b90c5a)) (q (w 0x11a46d4886296db 0x18dc33186650e2a 0x1f8443f8b6d10d6 0x1f8612b82650806) (w 0x1f844298aa913e9 0x209442f85950c1a 0x31474b80e110ce 0x56443881571546))) (q (q (w 0x301c125878b02be 0x1b2624f88470d92 0x3c23f0c9ad0971 0x35b40de4aa381c2) (w 0x1d403582cd0f5e 0x92c24f829701c2 0x52125caa30d46 0x15dc3d7807514a6)) (q (w 0x1444252867f0932 0x2ac46e08d630a0a 0x217c26888630562 0x21dc14b88710496) (w 0x1b2424f878b1afe 0x127e00a87ae8497 0xac2364c71d131d 0x344412471d8d1a)))) (q (q (q (w 0x5740ad82be8f17 0x92c3c5884e94a7 0x92c529884e96db 0x1eba5b6c85f16da) (w 0x2ef600a801b003e 0x2af24b9c35712e5 0x2092600c6370d32 0x31fe6e988258686)) (q (w 0x20961258825109d 0x21c40ab83231a11 0x32c441288529963 0x92c4278dd30672) (w 0x37c06d87ae904b 0x32ce7198cb19a26 0x34260ae815b1495 0x213a249c7770925))) (q (q (w 0x342643f824b1a12 0x34226adc7231049 0x20946ad88530e12 0x34262938700904b) (w 0x127a69fc5f51a7d 0x5441d2449f8036 0x1ab434082b09ab7 0x1acc29886ee9adb)) (q (w 0x3504722887e9ba7 0x349442f824b109e 0x21ec5d388630be6 0x359c4294e91904a) (w 0x31fc4274e919d22 0x14542514c7f8496 0x2b8274bc4951d27 0x1e2c15f4ea382a2)))))))) (q (q (q (q (q (q (q (w 0x2db23c5c15d02b6 0x12645c24b6d9966 0x1c5c31b8a96970b 0x3a961898b7c9967) (w 0x2f045aa8b4d0f5d 0x17b40ef81e700a2 0x21c40ab8ea5138a 0x2d360c18c7f10a6)) (q (w 0x2db443585d311f5 0x294c0628e9110ee 0x2d34423824b109e 0x2aa41b08b1c8497) (w 0x18d247dcd9f16c2 0x7b435986b51326 0x309c307886f10ae 0x16e4228882510f6))) (q (q (w 0x219c2e7815f0b76 0x21dc5b6886b0496 0x12920f6c15b1d22 0xeec0f68679091a) (w 0x92c43385cf0b2e 0x3a4443b8b6d10d6 0x7b60af815902ba 0x165c2ca860f0779)) (q (w 0x92e0af81590002 0x1754435899d10ed 0x211a412c5cd0ba2 0x1e3c125882515c2) (w 0x51415380c10e92 0xbf418488531006 0x564004800102ba 0x219c15181ed1096)))) (q (q (q (w 0x212c0ac815d1c1e 0xd94513424b83da 0x19e4246824a8f1f 0x3a3a125c15d02be) (w 0x6c3d7482583da 0x147c2868bbc8f5f 0x11cc2cc8aeb10e2 0x18dc5e886690c1a)) (q (w 0x383c43385cf10d6 0x1c5c2e6815f02b2 0x200c359887f0502 0x5640ae82a30612) (w 0x209442981ed1096 0x21be31e8e6290af 0x294430e81850f5d 0x18dc43585cf10ce))) (q (q (w 0x1a2443886690cd6 0x17344378499092e 0x187423f849e8c3b 0x21c4140871710de) (w 0x215c24c84970b9a 0x1acc43f882510a6 0x127c6a08876893f 0x127e2e686b310fe)) (q (w 0x187634887130d4d 0x169430f87171971 0x1a6431b83c50b16 0x174c2ea886b10ce) (w 0x2094429861d10ee 0x21c40ab849f108e 0x1734359887f0d62 0x187606280ee893f))))) (q (q (q (q (w 0x211a389c853028a 0xe7412b8ae1180e 0x1c4c15f884f06ca 0x1acc43f815b028a) (w 0x200c175882510a6 0x5740ac82a30612 0x92c24f81ed1096 0x127e0be81e68497)) (q (w 0x2842389c29d0591 0x57415347af85d6 0x20960f6884b02b2 0x215e37185211005) (w 0x92c43d871f0d5d 0xbac17d88568e3f 0x1a44746884e90af 0x214c0ae815b0d2e))) (q (q (w 0x21ec38d86a70e3e 0x212a0adc5f30496 0x2e3238fc1ed10ae 0x39345c548578c7e) (w 0xd84326486b8a26 0x26c438f862310a6 0x21c40ab86bf0d3a 0x44c401499d85d6)) (q (w 0x2cdc09681450ad6 0x55e175887102ae 0xeec306859910cd 0x148425386e713a2) (w 0xbec38f88030d0a 0x21fc298815710a6 0x212c0af8159133a 0x21dc17584d103da)))) (q (q (q (w 0x55e125887b02b6 0x4188877b0181 0x7ae0f881eb0012 0x5741518157054d) (w 0x213c0f6884b02b2 0x115c2c241578f16 0x1666175886a83e3 0x5740ab88630546)) (q (w 0x212c125887b02b2 0x1c8443d415783da 0x15aa38fc1570496 0x43443f877b8a62) (w 0x214c0f5870d0226 0x21dc268824b10f6 0x1ae433c410d82b6 0x57e0af815d091e))) (q (q (w 0x3561bb80d51455 0x2400389a31b52 0x14c40ad887709a2 0x200e215850283d7) (w 0x200c73d813901a9 0x21fc298815f03d6 0x1d343a787bb0e12 0x43417d80c10e8a)) (q (w 0x218c26888250546 0x5743c581570e3e 0x56400480070002 0x56c43b824b10f6) (w 0x268a000c1ed1096 0x2cbc3f0400788d2 0xb24062868b146e 0x14c435084d1058e)))))) (q (q (q (q (q (w 0x35606d8e2e8013 0x4360008cb110bd 0x198c33584590c8d 0x1884240866a82af) (w 0x53c245858282b3 0x52c28a89c882bb 0x7ae0708e3082bf 0x3c20f6c10d1c29)) (q (w 0x434078424b80e6 0x7b44238c4f00c2 0x17545ae8866821b 0x21dc0f68847021a) (w 0x6000885f02b6 0x2f8a086c7091801 0x173c5bd415b8e2a 0x1c7e2e78b7083db))) (q (q (w 0x2b7a3a6c5cf1901 0x1a8c6e5474f8d26 0x1eee35189d68f17 0x2efa412c5e11959) (w 0x173c62e48478d7e 0x213e00e8b849097 0x23fa429c135194d 0x31d44c8485f8842)) (q (w 0x219e38a888a90c7 0x334a438c00f1771 0x1a6466f48778d3a 0x21fe38b88fa90f7) (w 0x3012445c7171a09 0x174466c48fb8ba2 0x264638b8db091ff 0x3702326c70d0c99)))) (q (q (q (w 0x107c2ae499d9562 0x19f42e445598ab2 0x1b4438455d8b8a 0x171620d887a80db) (w 0x17262e985d51251 0x33c2438c1711395 0x25dc4f8487b803e 0x173c70349d18a42)) (q (w 0x2b462c8a6a93af 0xa9c151823105a6 0xa2c52b82bf038a 0xa8a4f8c0010336) (w 0xa2c4f881c5041a 0x9415349f18336 0xadc001828b13e2 0xa421883bc93e3))) (q (q (w 0x27c64f881c69423 0x5c42c4819b0ba2 0xef2529c8fb0bfe 0xa9a535c7a30f1a) (w 0x1c2c5344adf82ee 0x2d360cd82be963b 0xac25b0c7a70f89 0x19fc34084a51b7a)) (q (w 0x66c48146ab8d56 0x121e243858496db 0x8cc1188aa50b71 0x2dee4968c90954b) (w 0x2e1635f869d0d1d 0x2ee6311832d0dcd 0x78a0afc72d02bd 0x1f3a5dec069035a))))) (q (q (q (q (w 0x22725dfc0df01b6 0xa4c15f4be38baa 0x36c0774c018196 0x301e0a880f4980b) (w 0x309e5ec868d130d 0x108c1d98525094d 0x14cc48c4417882e 0x14c44224c4f8a6e)) (q (w 0x313e627883518ff 0x3442a183571455 0x32460d481dc9903 0x3d2653c0d90fb5) (w 0x792656c39503ae 0x32b66568cb180fe 0x32e6103824d152d 0x1a44e28c91040d))) (q (q (w 0xa6c6558417084a 0xc4c19081650d1a 0xad4158831f0646 0xedc20b49c5984e) (w 0x32ac2128cb8882f 0xc4c1cc84170932 0x60c0b08c270646 0x28b40e881cd02f6)) (q (w 0x73c078805901ea 0x2bbc5cf41d1938a 0x1640e882af1bb2 0x73e4e281cf01e2) (w 0x12941d980691471 0x309c157868d0536 0x7460e789c502c2 0x19fc29386ff189d)))) (q (q (q (w 0x134425c44178d0a 0x32b40ed8a38984f 0x73e4e281cf03a2 0x7463ef813d1001) (w 0x74409981370fb9 0x172c3038afc83a3 0x7c42bf41db8d32 0x27163838a6883e3)) (q (w 0x1b4a57ec51b0dc9 0x11c06b4c918602 0x2c0a656c2bd0576 0xb02581c69f07c6) (w 0x1c265cc35701a2 0x14e43774071878e 0x25c43784cd38d72 0x14e429f89d292e3))) (q (q (w 0x10ac2b54cdf8002 0x455f442b8ade 0x2bee0008afa957f 0x2ff2587c001161d) (w 0x45e74bfd8002 0x1cc60008730979f 0x1cd2006c0010019 0x439f47358002)) (q (w 0x1cde00087368e7f 0x1dba39ec0010e79 0x43b8476f8002 0x1dae000876a8ee3) (w 0x1d9a39dc0010e75 0x40f947678002 0x33560008cd483e7 0xb524e9c00113a5))))))) (q (q (q (q (q (q (w 0x465e42d58002 0x9a60008268997b 0x1f1a620c0011881 0x43bc47c78002) (w 0x2bd60008af48ef3 0x3a0a678c0011bd5 0x137c2ab40018002 0x95c234866a9a0b)) (q (w 0x1eb4131846e9b3f 0x10123d6c77513a6 0x1d8c0d14db1878e 0x173c46247638e7a) (w 0x1ddc3db4dbd9186 0xe02401c8030eef 0x372e1a58dc18272 0x29426f5c4df0ab5))) (q (q (w 0x1cf43b74e2f8bd6 0x1f3639b87cc9cc7 0x10ac3d64e838c66 0x25b41664e8d8ade) (w 0x24340b8888c9d1f 0x3a9603f81e69d23 0x381c2ca84310c31 0x1d0a753c1710b12)) (q (w 0x1cf43ae47438e62 0x1a444e24ea982f2 0x1a44349893c938b 0x5400d87da9d57) (w 0x104a756c921003e 0x4fc67e4eaf8e7e 0x3ace2688a769d63 0x127435180e30991)))) (q (q (q (w 0x3ade0b882a69d6b 0x100242bc8571b25 0x183c4e94d93886e 0x1b5c35b8eb98d6a) (w 0xcc0ef46b78da6 0x1a1c36f4ebb83ca 0x8a4113811c9d7b 0x2a860b18aa09d7f)) (q (w 0x19fc760c0e10595 0x3846214ec38d1a 0x1db43da85009d8b 0xa940158ea88a03) (w 0xa9445b47b58546 0x3aa636986710d66 0x1e8a3a8c7350ea1 0x18ca763c52f0a52))) (q (q (w 0x69c5414ec98466 0x1c12541c2c71786 0x8a40464ecb940a 0x308434d8d008453) (w 0x1a847374ecd802a 0x3b3e0d785ca9cdf 0x1754768c281112d 0x181c24286609da7)) (q (w 0x182c3704ed58c0a 0x17647204ed78c0a 0x256a76cc6090c0a 0xd944a48edb989e) (w 0x256a76ec4ab0672 0x25f441f4edf8a62 0xce476e88c91dc3 0xaf40628e329dbb))))) (q (q (q (q (w 0x156c61e4ee38516 0x3b96212842106ca 0x330c7728ee31191 0x108475683391dba) (w 0x3b5c4a284250836 0x3b52771c3910712 0xe461c88ee30bbe 0x3b4c771ced91259)) (q (w 0x2fce3508bf29da7 0x170a772cba1107d 0x176c2d34ee78bae 0x31f66d18c7c8bb7) (w 0x182430381d91a89 0x1824303898483b3 0x35160c982ba930b 0x3ba61c4838f18f9))) (q (q (w 0xf6a1c8c3911162 0xb32775c7a30f32 0x66c15d4eed81c2 0xea44644eef8516) (w 0xe3c76883391dde 0x3ba44588391126e 0x3bc606c80ee9da3 0x225c7788eef1191)) (q (w 0xce476887890502 0x22c41c88937071e 0x3743c443919dd2 0x2cac1c84ed181b2) (w 0x18147204391871e 0x66c0e44ee98c12 0x256c29e8b0e9de7 0x17a43574ef58de2)))) (q (q (q (w 0x3be62f58ee89def 0x64c0cd82c91191 0x3be677c892c9df7 0x5a40b882b11161) (w 0x7b277ec257038a 0x66c77e4eff87a2 0x1bf4340869d1192 0x181c1c888970ba2)) (q (w 0x3bf638b8ef90c16 0x14dc762895d1191 0x3b5c41f855b128a 0x1094210839b072a) (w 0x1e221cdc9490ac2 0x3d403a806b180a 0xd5c160439b8736 0x38441f88c90336))) (q (q (w 0x3bf41cd4c05818a 0x106c21084251986 0x1a8c14b8efa8737 0x3bec77988c89df7) (w 0x72c0e481711162 0x1846034efb8ba2 0x95c1cd89211df6 0x109466188970722)) (q (w 0xe6e77c841b0842 0x3bee1648db50595 0xa5c1678db50591 0x66c65c883e9b6b) (w 0x23241cd8efd1292 0x261c6d24cb9912e 0x260c2788dd49e03 0x8044e182eb1616)))))) (q (q (q (q (q (w 0x27244904f038cfe 0x260c40e84f109fa 0xbac1cb83950642 0x63463482ad128a) (w 0x32e414b8db51e06 0x16bc1c8820103f6 0x3bf44a48ef90b1e 0xa9c2488c40872f)) (q (w 0x20fc2a189750972 0x64c0ce82c7018a 0x275c4258431038a 0x25242e8839104ae) (w 0x3be40b8839b1dfa 0x32e61cb88b1112e 0x3b4477ec075180d 0x5441d481bd058e))) (q (q (w 0x80465c84d11242 0xe6e1cd85af0722 0xe6e1cd8d351281 0x5c41cd8d271191) (w 0x174412b83971162 0x3ba21cbc8971df2 0x1a8c347439b8be2 0xa5c304860b092a)) (q (w 0x349e75181ce9973 0x1bf21cbc281072d 0x1acc3674d358d32 0xe5c2ef89369df3) (w 0x302634f8c089e07 0x2ae616883d11571 0x2072782c6a10b96 0x1692783c9451c46)))) (q (q (q (w 0x20fa6fdc5a71bf6 0x23244a48f099902 0x244c2e186a10d32 0x24dc30386090876) (w 0x169c4964f0b872e 0x64c0e2816902e2 0x225c30282571e16 0x250476986090502)) (q (w 0x18241cb89370e9e 0x124433c4ed38c0e 0x3b4e7818ed29e17 0x149c2a187051291) (w 0x32c25c4f0d897a 0x17041e88f0c9e1f 0x384489883f1e06 0x182c35082cf018a))) (q (q (w 0x24dc1c886090c0e 0x3c0e76988b1072e 0x1bf438287190aad 0x182c64089490d32) (w 0x12ac21284210c0e 0x3c461fb80f49e1b 0x544788872d1da9 0x13444cf89409e23)) (q (w 0xe5c49b8f111242 0x3c344644f119226 0xe444898f111e06 0xf8c41f8397126e) (w 0x26121c8c397126e 0x3c361cb89370bbe 0x25042688b971241 0x24dc0358f0d0d26))))) (q (q (q (q (w 0x177c2ae4b97872e 0x3d403f81b91e1b 0x2504268892102a2 0x80430386930d42) (w 0x2e5c1cb89370722 0x24dc30486071aae 0x6e25cbc391072e 0x7540708d5780b2)) (q (w 0x12542e585c10996 0x181c5cb89130d3e 0xe5c49b86090402 0x1646c04b978722) (w 0x172c2e081d50372 0x24dc30482010c0e 0x2e5c7818391072e 0x1acc2d186d28723))) (q (q (w 0xabc4a482eb1616 0xe4433f86810d32 0x8045cb8ed31162 0x25121c8c397126e) (w 0x29921cbc4f10dca 0x2e6441f4b0b8262 0x1c544a28949172f 0x13444908ed50e42)) (q (w 0x3c26c0c39111be 0xf8c4894ed381b6 0x177c2e08d811e07 0x3602788c6090c0e) (w 0x3c4434f89130bbe 0x17743a74d819282 0x177630486071b02 0x1d3e30486070e9d)))) (q (q (q (w 0x1a3a6c0c34b107d 0x3c46304860b091a 0x3ca789c5150af9 0x2e5c4894f1581c2) (w 0x237c390894507c6 0x122c33087151292 0xe4414386070c0a 0x244a78bc20103f6)) (q (w 0x1a8434f88c91e12 0x25242ee86090b82 0x181424586610e2a 0x7ec1c882870c0e) (w 0x20fa78bcf170402 0x3c6e1c28f198272 0x3c4278ec533107d 0x348278fc8b1052e))) (q (q (w 0x3486464883f0272 0x17046dd86a11292 0x248412b86090c0e 0x3c861c888df1e2e) (w 0x2524791ca67107d 0x237c78b892104ae 0x5c478f4f258722 0x3b6449685d5038a)) (q (w 0x1d3c4a08f1d096e 0x1a642e1819307a2 0x6e478186070c12 0x3c9434c85c3130a) (w 0x181c78b89211e42 0x225c2ee82570c12 0x3b5c4a2474f8402 0x95c1c382eb0606)))))))))) (q (q (q (q (q (w 0x36924c2c39111be 0x177c3a74ed9852e 0x3c0e1758e228e9f 0x3c5e302860b0dbd) (w 0x2fce304860717e5 0x95c2ef89491a42 0x1d3c1c888df1242 0x3c7e55b82ba9a43)) (q (w 0x295c17582b51161 0x170c19c819306fe 0x348434c870503b2 0x182c2ef8bf31192) (w 0x237c12b86090c0e 0xad20ecc74f0722 0xce4690c37f05d6 0x181c30586990e0a))) (q (q (w 0x7341c888df04ae 0x48c41f4f218e9e 0xd1478f83850582 0x95c0c98f211292) (w 0x2b82091c39111be 0xd141c28f21825a 0x48c2e186991292 0x1d3c12b86090c0e)) (q (w 0x2072091c39111be 0xbf417d894515fa 0x3c96305837f05d6 0xe4446f82570c0a) (w 0x252434c87049e4f 0x181c3058339068a 0x48c79388b09e53 0xe4446f8f2903b2)))) (q (q (q (w 0x1322091c74f0bce 0x179c5f941d9942e 0x48e3a781231192 0x1a644a4834513d5) (w 0x181c3508ece93d7 0x181c7864ecf8c12 0x36ec53089489e1b 0x2324786819303aa)) (q (w 0x237c30486071d9e 0x48c293874f0722 0x3b3e06280f094c3 0x74c48985271206) (w 0x177409183e30326 0x29842ef8bf31192 0x27ac2e14f0d8e9e 0x2fcc48988c91e1a))) (q (q (w 0x29841e885df07c6 0x17743a781230a4e 0xe4446f86090c0e 0x1b942b986e08247) (w 0xdfc4ad82eb128a 0x237c12b86050c16 0x1fe22b9c5270722 0x24840a085dd8506)) (q (w 0x22c23a7c39111be 0x2bf4157894505fa 0x1fe44f5c13b103a 0xe14175874f0506) (w 0x181430583451caa 0x1a041c888df04ae 0x181430589ea94c3 0x95c1c282eb0d02))))) (q (w 0xe5a4f5c39111be 0x1d3c2988e7b12b6 0x182c17589eb1242 0xdfc35189130c0a) (w 0xe4446f82570bba 0x237c6c08a611192 0x3978722 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1182075622925584638699248678375628351238979588),(1,1491011),(3,7711284011698127298592),(4,571985728878533380232142659671),(5,77380661366800326631866544),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(28,108313439240333),(43,13825794191),(47,7932847631706153353351),(51,127556637565063),(54,1040456870329131143),(56,114362498031749),(65,7674638256169058181253),(74,38884340957047103400135936313234882695),(80,936835043887792261),(89,1108007568553951367),(91,3579091739248066830367),(92,292768063391268881),(106,15503909011),(127,986386185466331283),(130,67),(134,140204712976574),(138,571992890495352854),(141,8117549265122436989068),(145,15772475569),(171,77380624464302782478155950),(172,9445872504003465158832),(173,140202833838287),(174,140752589668497),(175,15101075613),(188,10773348923201055662084),(197,810742502202318980),(198,1026915284316102788),(199,1026919682362613892),(200,1026919682631049348),(209,10847144907794660253702),(210,10847144912193109417990),(220,819750800968704134),(221,1035927981531660455),(222,1035923583082487942),(223,1035927981531652230),(231,123158255804585),(232,85771571437601),(236,9076798001592157913238),(237,631419243840446821342454792354),(245,1108003719927685303),(246,544992186539229222),(248,1153045214430617760),(249,1806001728584532012),(272,810740302977540228),(276,1067465272343003277),(283,30239925592079),(285,1843405),(291,77380661420849018577494191),(293,11342626949),(295,1071986469257355440),(308,32038895664264827462058000),(316,633896029395852146353091379345),(319,9445602263832808652945),(330,14905230450026009223186),(355,104465886920854),(359,1107989974220185750),(362,262462330902642123870004674578),(369,1605811),(370,141304224317621),(371,572024229194113055),(372,9224227824150620070042),(390,117268165960611931365933084),(394,8633945525139679756445),(398,9335106447525364908189),(402,1107994922022486151),(432,9408893426020367302818),(456,15772164273),(459,9113750015643072061561),(461,15772459177),(468,12282232967),(469,16711983287),(472,16980582583),(473,887298196832829572),(474,896305396087570564),(475,950348591616016516),(476,124804368744580),(478,178125984538628),(492,1468220762757849094),(493,1468229558850871302),(501,122060220784775),(503,1035945575865442438),(513,4685869359322552852502),(518,15369732311),(519,17114521807),(521,15053020595190753755202),(523,9445696852070775922783),(526,932334193106534532),(529,986377388634980484),(531,119860593524899),(533,436900846807654432),(541,1071984270166999255),(566,3579082729849050365969),(579,1153045214430232721),(585,262470492332655769768214151186),(591,8560081978854747472005),(611,122060220711062),(614,123709488226454),(630,1794203),(631,571992890495377430),(640,262472305979671133941301526556),(644,9445746396066401747101),(657,1153060606586618013),(661,4685909893919765954589),(662,3579082731499056005151),(672,122407650373614628820762655),(684,139653010940118),(686,1071984270166769830),(697,8670983147167073427518),(699,135252212596871),(710,436884901674221599),(712,4501496501875354517541),(716,140754468741181),(720,1049447026616762533),(721,1720413),(734,9445795942258902958247),(738,1148544912331382946),(740,1035953266741813289),(749,8707903660214080315556),(753,139104932921559),(754,136905708331177),(778,1639378441399468108),(779,1639370194458083372),(780,1639378441399271468),(782,1310743),(787,9335097462319832735940),(788,1067410293070250020),(789,1135037413527748780),(793,1648378493358686254),(794,1648386740299874350),(803,1144045712428351662),(806,77078356160948071067795618),(853,1153058409442353320),(859,2535563674273558801107693089439788),(862,14757962780698666025018),(868,16980582625),(874,4612235513113438691357),(891,1076430138117963838),(896,1153061708313116862),(897,1035927976699158551),(905,1107989974488637606),(910,14161453220),(911,544996034964398118),(920,1751936540138848260),(921,77380661420849021798850743),(922,1769950938648330244),(923,1787965337157812228),(924,1153027620096827559),(925,1751958533056086060),(926,1823994134176776196),(927,1842008532686258180),(928,99516138307731),(929,1193490186344906756),(931,3252501),(933,3318037),(934,544992186538844167),(936,19949268407121976427069444),(937,3252503),(939,3318043),(940,1416241616446957777358985134688689933623803908),(941,3252517),(944,3252519),(945,252559716987521837668862312452),(946,3350823),(947,1769972931565568044),(948,9408839382824302059682),(949,1783483730447679532),(950,14352044320389790793794),(951,1819512527466643500),(952,1842030525603495980),(954,14499618272979467206722),(955,12876304794493026664514),(956,311992928795602618697247981598),(957,4685909894469522219040),(962,8389484636),(964,129202415255684),(965,118210789040263),(966,3252549),(967,9445881489759424290976),(968,222656205463556),(970,127008962699430),(972,3252551),(973,3318087),(975,14942340130748496445506),(976,1824007332880343058),(977,14610298737421724516418),(978,5172633493308538060455092182204438),(979,3318097),(980,3318109),(981,32039854998555396720312336),(982,17614096561584327188230061121174118446),(983,1153060607592603709),(984,80273342496875),(985,756685010740740136),(986,2028404386586195586886435954900998),(988,1026900988382969956),(989,968374537145360519),(991,864771401797632064),(993,3285357),(995,37480722140567033904218156),(996,1134987379439861884),(998,1652857348336697348),(999,1143994578694602878),(1002,963850593599782998),(1003,819735405523927094),(1004,1035908187637710950),(1005,1008886589873487968),(1008,4685968442364189663254),(1009,657604719426961424),(1014,77380661420849021799112919),(1015,8634116662475879710870),(1025,2515281262251981717995589676318748),(1031,9445881522749001441487),(1032,810728206269186100),(1042,127005338443912),(1048,14647174191377277050886),(1049,80273342496798),(1059,1148555906575147164),(1061,544994935452770340),(1063,12148080787),(1065,35737282273297),(1067,631425893670486598187381924002),(1068,8486470663287281696936),(1070,3984965149811403989012),(1071,9408974512256620175567),(1073,8117432152838212714560),(1075,140204712927394),(1077,140754468741308),(1079,1153061707910340784),(1080,454893802491289620),(1083,77078356106898277798420642),(1085,8634058124478226407589),(1087,9408893426019696132256),(1093,77078356106882335416688802),(1106,15503990919),(1117,1108007568822427798),(1118,864791743903596608),(1128,1040424433796546693),(1129,1031432077814243388),(1140,391848905400557599),(1142,3984965149812410720297),(1144,3837377668281373466665),(1145,562985691710398496),(1146,1802387),(1147,10738647175),(1149,495452590638030889),(1150,1134992872366907445),(1151,463926291520102436),(1152,1116972980930379896),(1153,3468384250457051414550),(1154,15369633928),(1156,15369773192),(1192,292766964819165215),(1193,292766964819157021),(1194,8265105215405815439414),(1195,3800466176732373336143),(1196,626473226892776309469433274421),(1197,69827377741886),(1198,572025878461472799),(1199,779213455983091866),(1200,69825297276990),(1201,105014636109975),(1202,106115020243101),(1203,1148536116574019782),(1204,3837386676579804168214),(1205,572025878662799391),(1206,1071984270166614182),(1207,1153061708313116883),(1208,572017629976780822),(1209,572008833413799958),(1210,423386749323337750),(1211,2056412),(1212,140754468831452),(1213,34088551882774),(1214,391847256133115935),(1215,1153061709319864540),(1216,1148539965200285846),(1217,69827377725500),(1218,1153050709101641757),(1219,1720453),(1220,2056325),(1221,495453140528439366),(1222,1148557007965921468),(1223,2097401),(1224,77078356160948071067721890),(1225,13540387581146570522690),(1226,106113677393950),(1227,140752589668572),(1228,140204712886460),(1229,1148557007965921461),(1230,120958427218088),(1231,2040039),(1232,9408852909568585900192),(1233,4464548966684452061216),(1234,1148557009912512744),(1235,17181909161),(1236,139103792046306),(1237,127008023134358),(1238,69826371108947),(1239,15101214925),(1240,1153061709319864508),(1241,1228933),(1242,572024229194113079),(1243,1148557008301686972),(1244,8412724170455587283040),(1245,106113676853276),(1246,88514981249052),(1247,675614715191476252),(1248,9261116804849248575650),(1249,16577429685),(1250,1148557009912447198),(1251,1153027620096778400),(1252,140752589652128),(1253,30240126828564),(1254,16712007863),(1255,16711606441),(1256,140754468380829),(1257,262470492037476332793191841836),(1258,17181909207),(1259,4464575992129231691817),(1260,17181909175),(1261,12617949331),(1262,16712122537),(1263,1153027620231151785),(1264,968383332164452484),(1265,9445872513898734166197),(1266,1153060609606778941),(1267,1802455),(1268,1148522370866495638),(1270,855784545856962695),(1271,1026920232789541001),(1272,2150192940648704088677855290245156),(1273,16980263069),(1274,12617965749),(1275,127557107761288),(1276,1053947328648847525),(1277,8560329682331811217544),(1278,1679517),(1279,69822808711137822655037572),(1280,3006791),(1281,855784546259771542),(1282,9408893424920318804130),(1283,810736450055700532),(1284,963858837386477632),(1285,88521222914112),(1286,88521222914078),(1287,127554691555464),(1288,178128199131145),(1289,123705595445384),(1290,69825498669118),(1291,116010759012502),(1292,1802459),(1293,9445872507302470000816),(1294,1148518522240155798),(1295,17114800321),(1296,127005405552775),(1297,1144045712428294318),(1298,9224371956933029240979),(1299,1153027620230996128),(1300,9445872504002324045993),(1301,4685896381471549538326),(1302,12953297032),(1303,83021986971678),(1304,14429905059),(1305,139100503318685),(1306,1143997327339405366),(1307,4464548966684451979286),(1308,106114214838408),(1309,1153060605781213341),(1310,563017029805056029),(1311,563017030140600349),(1312,32989040254996),(1313,563017030140657693),(1314,10738647185),(1315,121508719468666),(1316,127558449922184),(1317,571992890495352870),(1318,292766964819296287),(1319,4611978782643293773853),(1320,127558718603428),(1321,463926290647785513),(1322,15570935944),(1323,34088551882790),(1324,562979093835186205),(1325,68725651243059),(1326,274854729019115366590001463342),(1327,572008834085085206),(1329,4685909891719199383590),(1330,571992890025443359),(1331,572010483352469535),(1332,9445881522749001547998),(1333,32039854985043497856811012),(1334,9335106447525834768546),(1335,572025878662881309),(1336,32989040255012),(1337,554002134774620196),(1338,12282405028),(1339,4685909892270431813702),(1340,12148162621),(1341,9224480046622017282231),(1342,1044949475913769093),(1343,138001528119390),(1344,3837377660034230853670),(1345,631420149206578397316054794390),(1346,571992890495377446),(1347,15503909047),(1348,77379886400858107520745629),(1349,77380034150470326601253037),(1350,1153052362061512877),(1351,633901471222454571343560704204),(1352,1148555905367113890),(1353,562985691106377760),(1354,941305654609117216),(1355,633901471222454571343560442028),(1356,140204712960220),(1357,563017029805252677),(1358,1117012568181407864),(1359,103366375415972),(1360,8634116660276118233255),(1361,14429905032),(1362,3837386668333064380454),(1363,4612172464368527114300),(1364,8633945525140149616802),(1365,8633927506343123763357),(1366,141303956201598),(1367,141303955308668),(1368,12148162733),(1369,103366241058867),(1370,9335097462319832473764),(1371,69825297104947),(1372,4989965520064675247398296608243799),(1373,391848905400434719),(1374,9445881522749001547966),(1375,314473646127153998484904353836),(1376,30240126844950),(1377,3247018808627060588566),(1378,1044961022799282309),(1379,563000534983155732),(1380,572025878662783005),(1381,1157563659410440256),(1382,9371909852130196578344),(1383,1126035161940942995),(1384,8523260544995784310824),(1385,1157562005512503348),(1386,8523395679379461947524),(1387,292764215905927199),(1388,1824002384541089808),(1389,3579082729849721446429),(1390,135254830145686),(1391,454892702778163205),(1392,1384608),(1393,292766963879641105),(1394,553994437119369286),(1395,6641399892414101381172),(1396,9298023809293577765020),(1397,1802309),(1398,990851298629558370),(1399,1761476),(1400,572024228724351007),(1401,486445941139071012),(1402,144296838723723621971026709771024144056324),(1403,1153052362061488304),(1404,125355601207437),(1405,2150128559605231334346751075393563),(1407,9076811512392852299974),(1408,42540407589468783513700220804445634732),(1409,127008694296791),(1410,118210789040275),(1411,74961592138865116760277112),(1412,9408965501208202059959),(1413,571992890025435165),(1414,8117414164280978440349),(1415,314470321470415540720478142508),(1416,31435871735624143372337174),(1417,16712122599),(1418,887309742778802308),(1419,69521019978091384634785926),(1420,99517749002373),(1421,572025877991710751),(1422,9408979023553500029150),(1423,1153045214430601376),(1424,1153060607928934560),(1425,1153060609605869629),(1426,1153045214564835488),(1427,1153045214095073440),(1428,74357424264358147099336872),(1429,1310853),(1430,9076870067985174544455),(1431,9076838540034976899143),(1432,1605725),(1433,17181909223),(1434,9445602264932722991264),(1435,77379886400860857709117600),(1436,1040435979809603759),(1437,896273507364388902),(1438,9445602261084499468448),(1439,1148524020133937318),(1440,887266307975430180),(1441,1121500773102297238),(1442,1153060609606852796),(1443,9445858995404277252220),(1444,9076843046387410083975),(1445,9445872482560035274912),(1446,463901001544704022),(1447,1876115),(1448,77380661366797577248817318),(1449,124807187701924),(1450,15235195044),(1451,8781690634858913120422),(1452,9408911461862038323366),(1453,9445795929613512597664),(1454,1876183),(1455,77379886400858108795830432),(1456,2990417),(1457,9372053980518184034454),(1458,5192928283519737485389627550613638),(1459,9298023808193663434908),(1460,125906229543045),(1461,1108016912255041711),(1462,31133308239327158300123158),(1463,1107986125795221654),(1464,495453140528439334),(1465,1044962121102721159),(1466,117659959222405),(1467,141302345474184),(1468,77077654900917355112841366),(1469,1026940575633997924),(1470,1031427681311695017),(1471,1148524020133961878),(1472,633902378470221580884208165026),(1473,77078097870502242115002530),(1474,9408979012556504359090),(1475,127008694124680),(1476,1482915),(1477,16980386002),(1478,9335106449725394895010),(1479,1135011022027219100),(1480,9445881518900173586611),(1481,14093983877),(1482,69827377872958),(1483,1058415739809751105),(1484,572025877991792671),(1485,9297978754048064987190),(1486,77380661402821425928437922),(1487,963869838073323654),(1488,572025877991768095),(1489,140204444549335),(1490,16712007895),(1491,2040033),(1492,4612122919274195181597),(1493,1116993323036344440),(1494,391847256133091359),(1495,391848905400533023),(1496,8560329705973257527465),(1497,9298190443029546213532),(1498,9408893443614701092999),(1499,9445872513899875238061),(1500,1153060607593193645),(1501,572004985123282975),(1502,1044935730206638215),(1503,1144032512986611838),(1504,125906229469331),(1505,77077654900915705845399702),(1506,571992890830749727),(1507,292763116058705949),(1508,114362498228360),(1509,123708347064456),(1510,4685765757837211066397),(1511,17282012711237326575327518455906025508),(1512,9445881513402145570985),(1513,633902378470275642222282490038),(1514,1144014365272825887),(1515,8560113498003617153156),(1516,99517749076101),(1517,100617462030469),(1518,810733703222796349),(1519,63777589254200074196631684),(1520,1153045214564942031),(1521,9371702663459204046949),(1522,950367834143244420),(1523,120957151789188),(1524,824251100920053800),(1525,562985691240456221),(1526,824257697989820468),(1527,292764215905869853),(1528,633902377658542324192136994978),(1529,1058473471284535465),(1530,9445881489758954578080),(1531,14765670469),(1532,4612172464368527310884),(1533,743151119899574340),(1534,2150190453584585897409895756611588),(1535,9445881522749001416894),(1536,47832447107091),(1537,12617998517),(1538,8670938071585025482793),(1539,15101075592),(1540,1071983720075550886),(1541,34088551628819),(1542,77078171589914098054824056),(1543,103366241173541),(1544,1153060607593251003),(1545,3837386691973973729321),(1546,3837386693623241170985),(1547,140202162667727),(1548,16980263117),(1549,981897982156210240),(1550,69822679752751),(1551,247725470047715335),(1552,1144034165945630846),(1553,9408979023552426025150),(1554,572024229194063903),(1555,4464548966684452077590),(1556,16912310332),(1557,68725651243067),(1558,68725651234845),(1559,9408965508355497582782),(1560,69827176046639),(1561,69825296998447),(1562,1148557009039663292),(1563,37480722203628425615786028),(1564,37480722203630075017445425),(1565,110621398517228527652814894),(1566,15503966423),(1567,8523702366),(1568,342311506240749574),(1569,122060220588182),(1570,1148557009711120606),(1571,58830852235300),(1572,468430990793400358),(1573,30239858483222),(1574,247725470584791078),(1575,139652338819167),(1576,1761485),(1577,68725651284027),(1578,1071986469190107312),(1579,127008492937366),(1580,468430992672219143),(1581,31435871794158843363450912),(1582,486445941273698340),(1583,31435871780665638412476448),(1584,139101174423733),(1585,178126320082948),(1586,9445881511203122577584),(1587,486445941273698372),(1588,1139516820879220900),(1589,468429892825489444),(1590,141295566217280),(1591,9445872497403912167588),(1592,69825297104955),(1593,69825297129531),(1594,141295700901952),(1595,1153061707843354814),(1596,1071986469256954001),(1597,1071986469189845137),(1598,12617949344),(1599,1143967638042107934),(1600,572005537026596895),(1601,103908211408928),(1602,4686022487208985485344),(1603,572025876515348512),(1604,108312969494662),(1605,562985691508899871),(1606,9335119979764321132676),(1607,3837107435808439205893),(1608,563017029805154349),(1609,1148555359436914878),(1610,572025878662856735),(1611,122604070346814),(1612,14765711556),(1613,105011884277854),(1614,118207567093831),(1615,743153319124181060),(1616,9408965512753543913662),(1617,118203875909655),(1618,869294795519344656),(1619,8264965586775809491040),(1620,139103052218396),(1621,1135030266031128732),(1622,84023517582450822507380754),(1623,1153061709319471277),(1624,127555161366694),(1625,5172638441441696566927977390407852),(1626,70730204196258027511496836),(1627,1837529677708247086),(1628,129207046168757),(1629,1148553160413692070),(1630,14905446628855839596585),(1631,9076843046387410460847),(1632,140204712566957),(1633,981902380337037398),(1634,1802419),(1635,7895778489426351145015),(1636,9445602263833748308143),(1637,562985691509088288),(1638,9408947493957323702462),(1639,118211594346631),(1640,572025878461554743),(1641,69826371084375),(1642,21103644601263457654040081686669410348),(1643,77078097852481246535712930),(1644,468430992873914404),(1645,106115154485405),(1646,463926292258414633),(1647,2576128491667288936085707345477676),(1648,1720525),(1649,131400163344478),(1650,1044962121573073032),(1651,127008023117960),(1652,136354073288824),(1653,1153060608197230779),(1654,633901773896631307477961785506),(1655,4685909894469521768479),(1656,2576128490155799620174094440783916),(1657,37782953690066077199343648),(1658,1108013067185807526),(1659,995348850271780896),(1660,131400163115070),(1661,463926291654434857),(1662,4612122919274195189789),(1663,1053948428160475298),(1664,1153056760309465214),(1665,12617949347),(1666,1008928926910300366),(1667,16845807780),(1668,1153061708312854623),(1669,609136625549340423124380074134),(1670,562985691710226461),(1671,4611978782641884487709),(1672,3984965149814424215629),(1673,1761413),(1674,1044949476517675141),(1675,1044949476047986823),(1676,127556637565061),(1677,1144037465621504209),(1678,15436906723),(1679,127557309087877),(1680,815241696870121520),(1681,2040054),(1682,2040023),(1683,12953493673),(1684,15638126791),(1685,1076417492459233318),(1686,17181909238),(1687,122060220588167),(1688,1040435979809603750),(1689,69827377872990),(1690,9445881521099197178046),(1691,8818588628804915822788),(1692,9445881521099733713071),(1693,140754603188429),(1694,8633891475896837357725),(1695,140204444663977),(1696,17114800360),(1697,116011094679716),(1698,91813382119474),(1699,292764215704543254),(1700,1468220762757849127),(1701,463906499438460975),(1702,463901001544548359),(1703,468430992672694351),(1704,292766964148076561),(1705,9076653868811560542377),(1706,140202431144134),(1707,819750800968704151),(1708,1148553160413692102),(1709,1153045212618539184),(1710,68725651431484),(1711,563017030878896181),(1712,119859250946199),(1713,108313439436965),(1714,16712007873),(1715,2040001),(1716,1035950524204638342),(1717,756685010942066728),(1718,136904768397476),(1719,631420150497895528918162882720),(1720,633902378470239620021729198242),(1721,1139548160517742812),(1722,16980385988),(1723,1153060609606852828),(1724,9335106449724992143520),(1725,14429905056),(1726,9408893446911222489250),(1727,2039991),(1728,129201139621951),(1729,436897548205580319),(1730,9297915703655429546024),(1731,7932856639454627004456),(1732,1067410293070250052),(1733,1108007568553951415),(1734,887301495367712808),(1735,4686035998007867203613),(1736,855784546259615879),(1737,995408230879887496),(1738,10738606213),(1739,16980582646),(1740,118209782030471),(1741,950348591616041092),(1742,16712122597),(1743,1153051262548844593),(1744,14429520007),(1745,1310855),(1746,1026920232789540996),(1747,1044961022799421613),(1748,3579064714900986667039),(1749,1062977070912282788),(1750,135254360244374),(1751,120957823156389),(1752,127556637491333),(1753,1153052362329686097),(1754,74357424264358147300638888),(1755,140204712665245),(1756,37480722203628425615786021),(1757,9408911461862038323398),(1758,8486529194685113376822),(1759,15369732306),(1760,436884902144081951),(1761,1035925232349929606),(1762,69520245214845237038596230),(1763,1153060608667295932),(1764,1153051262550024368),(1765,572010483352567839),(1766,4612122917624928198688),(1767,563000535318634528),(1768,140752589668512),(1769,572025879535558743),(1770,14765670533),(1771,11342708869),(1772,108314513285254),(1773,1153061707239112879),(1774,571992890360979485),(1775,562980193548083220),(1776,1802373),(1777,9224412492627606724791),(1778,16712007905),(1779,1148545463832068262),(1780,1843419),(1781,1144037465621504206),(1782,15101075606),(1783,9076870068535266394319),(1784,1148545463832297679),(1785,544991084745760809),(1786,1153061709118496990),(1787,572010484896292931),(1788,1153061707440578750),(1789,71335183677961894102401192),(1790,15369773189),(1791,572025878327336989),(1792,119859452280987),(1793,1044962122244219013),(1794,3579082729849721454623),(1795,3837386693623106936873),(1796,12953297046),(1797,981890832444645522),(1798,1040449725517054102),(1799,1876178),(1800,125905088258108),(1801,1044931332160127112),(1802,1384598),(1803,13221675141),(1804,1148524020133838998),(1805,9445872513898734166173),(1806,96768366002340),(1807,79171347292193),(1808,1044962121572974728),(1809,1139548160517439645),(1810,562985691106394148),(1811,139103322169477),(1812,3468384250457521315862),(1813,16979828869),(1814,139103322128580),(1815,15369781412),(1816,1108003719927685270),(1817,15503909014),(1818,2072825),(1819,292768064196575261),(1820,2089209),(1821,1139538264443338916),(1822,9076766473646993891463),(1823,292763116192899092),(1824,129757943210210),(1825,4685936901221664596009),(1826,4686035998007800373303),(1827,16980304077),(1828,16980304029),(1829,1876188),(1830,1153060607593439420),(1831,725132872629583960),(1832,995384034845245528),(1833,127557309071529),(1834,571992890830938160),(1835,118209647952019),(1836,633901773896631326170330546338),(1837,9408852908469007302810),(1838,9445804952206936891567),(1839,1148557009039925468),(1840,1153061706366836926),(1841,262463237744553761983627837444),(1842,1044962121103302852),(1843,83017289097266),(1844,1153045214430601409),(1845,1153051262549876912),(1846,15369691343),(1847,1040432131183288470),(1848,1108001519562055830),(1849,129757943210180),(1850,436884902144081949),(1851,1044962121103302792),(1852,2398315442904628437009),(1853,4464548966684787662880),(1854,1144037465621381325),(1855,563017029805056045),(1856,105015239254076),(1857,274853519207743932435632537604),(1858,563000534513369133),(1859,3247018815224130453511),(1860,1468229559052197894),(1861,38386973837479376276873238),(1862,1182071540700742935863330417728332142511243296),(1863,74357719601440899416244374),(1864,8412679160296561352741),(1865,15101214877),(1866,896268008799526934),(1867,15101255837),(1868,9076667379610442653865),(1869,1108003719927611575),(1870,121504558719036),(1871,292768064666329117),(1872,562985691710218269),(1873,15101075625),(1874,127555161366692),(1875,901257829137551587253078556713),(1876,9371756706103030153236),(1877,136905774579814),(1878,1008926177124515936),(1879,262470492037476332790507159556),(1880,4612122919274195460125),(1881,4686017983609291030598),(1882,122060220588179),(1883,454892702778335252),(1884,20771682440423528494610438377968091180),(1885,1044931881915957381),(1886,1153060608667254963),(1887,1067474069577007261),(1888,1108003718585311410),(1889,118211661512887),(1890,14899929271),(1891,119687567288493311217205314),(1892,1648378493358686257),(1893,5172633493308538258687149508755618),(1894,633892403540852115988185915518),(1895,1114135),(1896,129204898422916),(1897,14429610120),(1898,140753260839137),(1899,140754468823228),(1900,1026921332502495364),(1901,9371909829592087273534),(1902,71031513205828170715684917),(1903,572025878663061566),(1904,1058393745349074997),(1905,15772475492),(1906,1058415739809751102),(1907,9076870067985376362662),(1908,15772483813),(1909,262474119257666047147430658054),(1910,1108003718115508390),(1911,463904850171043881),(1912,12282232979),(1913,3837386668332997222408),(1914,21104030036374498170841165133007650847),(1915,17181909221),(1916,69827377856604),(1917,74357424264358147099312296),(1918,15101075589),(1919,896282853213249574),(1920,1026936175909552296),(1921,1139548160517185597),(1922,39549218670826019240489833975731912791),(1923,9224435015572068991004),(1924,1058415737326723127),(1925,549493036447842323),(1927,3468384250458863493139),(1928,135255702257747),(1929,1013431975908999325),(1930,118209782218888),(1931,140754468823260),(1932,129199126356001),(1933,1058399243108597808),(1934,129199126601815),(1935,572008833883758630),(1936,1384481),(1937,1058415737930522672),(1938,71335294340323419244372016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2724523,get4 s2724523 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2724523 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20fa2eecb41094d 0x1a74464874f8686 0x237c1cb894913d7 0x29e41bf4a618722) (w 0x1a0412b8a6115fb 0x3c1a530c39111be 0x182c17582fb05fa 0x158c35b4b418c0a)) (q (w 0xf4c26d86bd0a8e 0x124425d84b90cf2 0x23e415f81a10e6e 0x1ef40f9876b0b12) (w 0x2bd226dc5fb0ece 0x5dc26d80d30572 0xa8c152833b02ea 0x23e42fd837f070e))) (q (q (w 0xa2c6a58baf04ae 0xe4446f8123126e 0x136e1c888df1682 0x169c0b48b410545) (w 0x22c414584db125a 0x1a7448988c914c2 0x18141cb89490d36 0xe5e1c888df0c12)) (q (w 0x1e2226dc05b07dd 0x237a2a3c0df01b6 0x1c1235bc3911682 0x1af6303860b0a9e) (w 0x248435e8d811291 0xdfc1c383391e32 0x237c1cb82570d6e 0x360446f46b78722)))) (q (q (q (w 0x1c5437e47bd8722 0x182c19c87bd1292 0x95c3028f250c0e 0xdfa530c39111be) (w 0x237c12b8f079682 0x155c3824f0d8722 0xce43de89491e4b 0x182c35b8a611e1a)) (q (w 0xe5c21284210c0e 0x1ef60c087888d6f 0x1bf438287150aad 0x109421086070c16) (w 0xce41bf4a61872e 0xe4446f825714c2 0xe4474088de94c3 0x232414b82c89d03))) (q (q (w 0x29844a48e811caa 0xe5c1c888df04ae 0xb02530c6b71162 0x3c360f68e81896a) (w 0xa24793cbaf107d 0xbac4fa88c914f2 0x237c35b88b114c2 0x1652530c9130722)) (q (w 0x20fa108c211042a 0xe1414187f9026a 0xe4446f82570e9e 0x1eec3de81e29e53) (w 0xa5c16680e3052e 0x22c41cb8f291192 0x3bb23ddca610d6e 0x1d3c69047bd852e))))) (q (q (q (q (w 0x1eec0eb87bd1192 0xe5c35b88b114c2 0xe5e1c888df04ae 0x1ade7698da10f11) (w 0x248407884db1795 0x60435b891309a2 0x48c210807f03c6 0x36c43c44397872e)) (q (w 0x1eee09680f489b7 0x95c03f8b41070e 0xe4446f83971162 0x173c774892c872f) (w 0x182c34d87ec8f7b 0x35044a047ed8c0e 0x3c1c4584a61872e 0x3c1e39389209a43))) (q (q (w 0xabc36d81170669 0x35b425181d701ea 0x1abc1c8820503f6 0x348435686810cfe) (w 0x95c4e688c9068a 0xe5c4a0839111be 0x39520ebca611292 0xe4446f82571682)) (q (w 0x24845318912872f 0x1abc35687270d2a 0x24dc0cd839111be 0x2322530c8970246) (w 0x75c5308d21939a 0x66c6248a4a94c3 0x149c173883e9893 0x1cfc3ce42e79d8a)))) (q (q (q (w 0xa4c25a845107b2 0xb043788041004e 0x3bcc5258c49038a 0x1acc0cd834519a2) (w 0x19c1d944b58ba6 0x1e761ff8d19160a 0x38c14f836f05a1 0x346635182050402)) (q (w 0x29f41f283c70f11 0x1e741f28d190f12 0x12d446486e910ea 0x122c3308721128a) (w 0x7ec3038605050e 0x29844a089210402 0x48c49b81d7112e 0x23e412b839111be))) (q (q (w 0x244c578883e896b 0x1c844a286b3096a 0x181c490848b0cc2 0x8040fd82870c0a) (w 0x12d61c888df03ae 0xe4446f82571e45 0xce478d44b5896a 0x1e761c888df04ae)) (q (w 0x109421080e10aad 0x122c38a866094c3 0x291253ec6050c0e 0xe14160812d018a) (w 0xe4446f82570e9e 0x1963a180649a33 0x1d0e1eb80d31621 0x1e743828a61058d)))))) (q (q (q (q (q (w 0x3464530c8c90d3a 0x29f449086070c16 0x75c14384b51292 0x2c461c8820103f6) (w 0x182c588819b14c1 0x225c09189370c0e 0x12d44a48a7d1242 0x7ec1c881d7050e)) (q (w 0x66c68c41d78402 0x7ec143869d1192 0x70409189370402 0x1e7437e44b58722) (w 0x12d6303860b096a 0x12d444b85f703ad 0x207225ac1d70cb6 0x196c0eb479d8606))) (q (q (w 0xce44f586fc94c3 0x26124f5c6070c16 0x20fc28a881d0262 0xe4446f814f1392) (w 0xe4410081fb050e 0x29840eb85f7130b 0x298a25ac4b51242 0x3841634a618336)) (q (w 0x29f634082ac94c7 0x3c7a588c5271e3d 0x225c2938d198336 0x196c32e82830b06) (w 0x4b409a89210ff2 0x75c12b838514ce 0x25241a28123126e 0x20fc1c888df096a)))) (q (q (q (w 0x327664e8f1e8cbb 0x3842b986a303b1 0x95c41f8a671242 0x232425a894911be) (w 0x2d1a0ecc3910cba 0x181430582eb05fa 0x237c6c081d88ae7 0x76625a89490722)) (q (w 0xe4446f825715f9 0x25241c888df1b02 0xd2c1bf465d896a 0x237c12b883f1682) (w 0x22c425a89490722 0x3a0478f465d8cba 0x2bf60cd83451892 0x25125a3c5eb1259))) (q (q (w 0x1454289881d1bfe 0x24840a7858509e2 0x5c45a34d8189a2 0xa5c45885730546) (w 0x225c32d8afd1192 0x48c49b81d70b9a 0x12d44a4839111be 0x197414481d91226)) (q (w 0x244a0ebc1d70bee 0x19c32d8d810f16 0x237c0fd82870912 0x6f402e81bb0722) (w 0x19e0eb81230402 0x76624a89870d6d 0x24845e5805d07dd 0x48c210891309a2))))) (q (q (q (q (w 0x7640eb806703a6 0x19e0eb806703a6 0x153c35e8ec506d9 0x12d634d82050402) (w 0x74e02881d30379 0x6f40dd805d0f15 0x197602e8e3c8ae7 0x6fc77f8b0509b5)) (q (w 0x754774892d0cba 0x24dc34d84950ae6 0x48c0eb81d30326 0x136e03389490402) (w 0x1c5476a81d51309 0x136c48984d11242 0x19e033894903ae 0x18140ea81cd0b4d))) (q (q (w 0x22c226dc1d70c12 0xf1449689d71db2 0x6ec0e984010776 0x3c0fd82870912) (w 0x75c10081bd00ba 0x48c49b88970722 0x7b41e88bca8d6f 0x75c10081d30326)) (q (w 0x136c4968123126e 0x1dc43e946bd8d6e 0x8f44c2c6350f17 0xe1c1c282d30422) (w 0x95c2fd87f90282 0x7b45b884510b12 0xe4446f86bd1242 0x136c49681d50f7a)))) (q (q (q (w 0x64c09189370d6e 0x1af635b828303ae 0x2c3c61b82f10705 0x84c26984330dda) (w 0x165c2c985710ade 0x101420383bb08d2 0x74c12b88f90282 0x18bc2c480670402)) (q (w 0xa0c3fc81ed07a2 0x1ef41c888df16e2 0x24b40eb819303aa 0x48c49b86bd09b6) (w 0x2f2c49040678d6e 0x24b40f683d100ce 0x74c0c986b709b6 0x48c49b820103ae))) (q (q (w 0x74e47c8c3680cf 0x48c10089cd037d 0x75c0ea80671282 0x1ade12b838689b7) (w 0x1af603386af1281 0xe4446f8a4b1559 0x136c0d688c90326 0xac434086a90512)) (q (w 0x25040eb81d5039a 0xe5c4a441cd80ce 0x1ab44e686911192 0x75c0ea80671282) (w 0x27320e6c1cd1162 0x6ec03389410cb6 0x48c0eb8201039a 0x19c4a085f30d7a))))))) (q (q (q (q (q (q (w 0x48e35986d080cf 0x19c30286070cc5 0x1e220eac729039b 0x1c6c0e641d780d6) (w 0x14c46688d208723 0x75446f8ba51226 0x35044a48391128a 0x2c3a0e6c1cd1e0e)) (q (w 0x5c415141d589e6 0x7362f981cc8723 0x8140fd8b01073d 0x13f440e439780ce) (w 0x1a3436d84a289b7 0xf1c2d08da5056a 0xeec598465b85ca 0x182c34e87328d53))) (q (q (w 0x17dc33146bd8c0e 0x1cce29b883e8ddb 0xbac19084db1305 0x2ab614682a289b7) (w 0x1bba580c2910575 0x1f0229ac5350c5e 0x97c0e54b478e76 0xf5c0f64d2182da)) (q (w 0x1214333419d833a 0x1dac0cc87369b03 0x3a0619c87009c7b 0x1af276ac5131e2d) (w 0x155c68046bd8e32 0x252434e84250842 0x3ba63b3875e9a03 0x68a77fc3390701)))) (q (q (q (w 0xcfc3b74ee99dd2 0x4ec1c04f078692 0x25143908ed49e2f 0x2e5e5cb88de9e37) (w 0xdbc1674f239e36 0x3c8c48986a301c2 0x3c8e37482050402 0x72406980270e6d)) (q (w 0x20fa013cc01038a 0x3c6c79188c91636 0x30140cc8e829e53 0x8e415e829311f2) (w 0x8c1a280c50582 0x301606f80db0f12 0x1e246028dd7112d 0x114c07780df01b6))) (q (q (w 0x23241a286f119a2 0x3c6c35988df1e46 0x2f12602cf291226 0x301409681470f3a) (w 0x1e7678d88df107e 0x3602602c3391dc9 0x19c30286070e5a 0xd407a479d8f3a)) (q (w 0x3b9678d89209d07 0xb9c4894b97972e 0x3b9446f86b3172e 0x134c087850085cf) (w 0x2904378838108a6 0xb9c464834519a2 0xbf436889830866 0x17ec46f8ee50d66))))) (q (q (q (q (w 0x24843ce88b111f2 0x2e5e3928ed485cf 0x2514602872d072d 0x244a1cbc79d172e) (w 0xe5e0a883971af6 0x31415e8357107d 0x232414580ef172f 0x22c41738151072e)) (q (w 0x3b42173c9210f3a 0x16f21cbc29717b2 0x9943fc87150916 0x18402881c9037a) (w 0x64c03386050402 0x1c2c76a45bd912e 0x3c42de82cc8f3b 0x51c19a4bd98d3a))) (q (q (w 0x3b441578b19180b 0x1e7410281fb17b2 0xad25ecc29711be 0x1cc0c080f5180a) (w 0x7ec5ec8e151da2 0x170a5ecc79d040a 0x3bcc49b81db07ee 0x7ec03d87f904ca)) (q (w 0x182410288750c0e 0x303c0e34c0580c2 0x24dc28a819b066a 0x19fc34086990946) (w 0x7ec03085bd180a 0x232446f879d040a 0x20722dec89717b2 0x30160a3883f17d6)))) (q (q (q (w 0x232460285bd01d9 0x237c3ce894517b2 0x303e2ef85c28b7b 0x20fa76ac6090c0e) (w 0x3b5449b819b1576 0xafc1818a5a9dab 0x13c428a819b103a 0x19fc34c84a3126e)) (q (w 0x16f40628d571daa 0x1e744a28201112e 0x25245ec88c911be 0x3014570892105ce) (w 0x1e744a28bd91192 0x237c17389491242 0x39c693884e8b7b 0x54435e8da301de))) (q (q (w 0xb9c4a489210b7a 0xce477045bd8956 0x2f6624586668d7b 0x181c13287f90e2a) (w 0x27aa602c0670c0a 0x30141bf89eb8e2a 0x3b440774c0585fa 0x375e0a38dd71da3)) (q (w 0x207409889eb0701 0xbf460288971bae 0x237c41f879d128a 0xa2c793479d9162) (w 0x248446f879d1192 0x16f445882e71292 0x18143038d808b7b 0x24842de871900ce)))))) (q (q (q (q (q (w 0x12d22dec2e71292 0x16f448987ed0e32 0xb9e49082e71292 0x19c3028607049d) (w 0x93e17385cd1242 0xb9e3da820b0545 0x12244d181410ff1 0x93c0e6894108d2)) (q (w 0x19942f5865a896b 0x181430381fb096a 0x1cbc127853100ce 0x73412789490ac2) (w 0x12d433345bd86e6 0x181430385bd0cb7 0x93c4a4853100ce 0x1e7678488c88b7b))) (q (q (w 0x31844a284db13e9 0x16f446f879d049e 0x2504127894909a2 0x12d433244db839a) (w 0x30cc62f8e8c8b7b 0x299c09c8a150cda 0x23e42fd834b15e2 0x7344a084d118e6)) (q (w 0x24dc41f824f0a62 0x252414b83971cde 0x2524268879d09b6 0xe5e0e68941049e) (w 0x136c1cb81cf11bd 0x1921cbc24f0ac2 0xaa40e5828f005a 0x5041bb83790546)))) (q (q (q (w 0x1f1a26dc24f11f2 0x136c5a0838704be 0x10c40ce8c730692 0x24b44eb81711096) (w 0x19942ef89370bd6 0x181c0338531096a 0x7344a0824f0c0a 0xa8c17c81d289b7)) (q (w 0x258455b8a1512ae 0x275c425843109b6 0x17ac49b892d02e2 0x181c25a86650bbe) (w 0x250426880670c0a 0x1b2c1278531039a 0x225c1cb88b11292 0x74c397865a83a7))) (q (q (w 0x158403386050c0e 0x73412789490a62 0x19b42dc41d386e6 0x181c2fb85bc89b7) (w 0x14c42dec0670c0a 0x112c4e9465b849e 0x252432d81d28f3b 0x13c46f08ed083a7)) (q (w 0xbac39189451306 0x196e033839d074a 0x13f433387231289 0x15bc2b5881d08d2) (w 0x181c32d812d028a 0x93c4a480670c0a 0x20fc5dd88c90a62 0x7344a0824f09a2))))) (q (q (q (q (w 0x237c1cb88b11292 0x7442b7465b83a6 0x199c51d84690912 0x19c30286070e46) (w 0x196c76e8945049e 0x93c4a484d10a62 0xe5c45881cd1282 0x3020e9c1d311be)) (q (w 0x3c921cbc76b0e8e 0x181c305869d0672 0x15842558421084a 0x274a32dc24f03a6) (w 0x1c244a28c8b09e6 0x15ac215825f04b2 0x4e46d48447070a 0xa5c788883f096e))) (q (q (w 0x250426888f90bf6 0x340478e869d039a 0x93c2b086e90956 0xbf438489448f8f) (w 0x22c441f81390702 0x12ac68088970f8e 0x93c2b081d30dd2 0x237c2de865b11be)) (q (w 0x340438b824f1e3a 0x1ba412784ab0ac2 0x12d462a465b83a6 0x12d603386050c0e) (w 0x64c15c8e9503b5 0x1824102887503f6 0x7344a0824f09a2 0x18143038c7a8f8f)))) (q (q (q (w 0x25d45d747ed80ce 0x274a43ac53301a2 0x13e423648f98a52 0x237c43a883e88db) (w 0x7344a0824f09a2 0x24da490c65b1192 0x25d415e819b0f8e 0x134429980d11206)) (q (w 0x20fc0e68941049e 0x74c32d88c90f8f 0x27ac0e7889693d7 0x93c2b088b11242) (w 0x301619c8d0893d7 0x1daa62ac0d30e6d 0x1f1c44b4c7b8676 0x16f40e9865b1192))) (q (q (w 0x181c2ab87008b7b 0x93c2b084250842 0x16f446f86bd0e2e 0x196c46481d30956) (w 0x6843a145bd93d6 0x8d411e85b88e87 0x1af438b87008f8f 0x27ac2de85271242)) (q (w 0x181c0e9865b1192 0xa7c4c3878883a7 0xce424a8ccf0596 0x74c48986a301c2) (w 0x4b452287f88b7b 0x225c1bf838104ca 0x237c0e9891301c2 0x244c0708e150b7a)))))))) (q (q (q (q (q (q (q (w 0x70c151465b83a6 0x1d5235ec37f14ae 0xe02490ccad001a 0x196c464874f1e32) (w 0x6f232dc24f11be 0xb1c265865d07c6 0x80407086a31d86 0x172a4f5c1d31226)) (q (w 0x1a6c38289370986 0x2e5c15f89490336 0x181c30580c51aae 0x232444b86090402) (w 0x76442781d6972f 0x75e0e989131a26 0xa8c0b88b5d1259 0x23240eb88b10516))) (q (q (w 0x74c489833913d6 0x15840e741d9912e 0x32b632d81d9049e 0x1e240c9807303b9) (w 0x31406f80db057e 0xa8c0b48e1500ce 0x244c2de88c90516 0x32b445881d903a6)) (q (w 0x15840e781d683b3 0x395a0ebc65b049e 0x1d40a287890206 0x81407880ef00d6) (w 0x302449b45bd884a 0x295c77781931813 0x74c48986090c0e 0xe2c1c98ed6995b)))) (q (q (q (w 0x25244ad894501de 0x32b446489eb06ca 0x22c444b81d90cb6 0x32b4464465b83ae) (w 0x244c44b865b01c2 0x75c45881d903a6 0x25ec464465b9c2a 0x244c32d80c501c2)) (q (w 0x75c45881d903a6 0x64c0cd8c0883af 0x2aca0ecc6090c0e 0x76457782bb1ac6) (w 0x23243a7889703f6 0xbac0e989131972 0x385232dc8b103ae 0x244c15a81810a8e))) (q (q (w 0x196c0eb82eb03a6 0x11ac4e945479162 0x151a3a7c8530cb7 0x151e0eb88df1682) (w 0x151c0e985bd1225 0xad401d8aee8b7b 0x16f406f80db0f12 0x75c17581d31226)) (q (w 0x27ae23484008b7b 0x3b1416383650ab5 0x93c2b084250842 0x5c42c489f09567) (w 0x764707892d13e3 0x24dc2b98ab31192 0x151c2fd82011356 0x225c24a85bd1162))))) (q (q (q (q (w 0x2e5a0ecc1d31226 0x232406282bd0672 0x384464828b01c2 0x22c40e9891303b2) (w 0x15ce70a81d98b7a 0xc244a287231dad 0x1cc07a8145103a 0x15cc06f80db0f12)) (q (w 0x151c2de88b103b2 0x74c48981d705d6 0x7660a080b883af 0x244c303860b185d) (w 0x151e0eb852703a6 0x12544c087331291 0x149c0e98913049e 0x151c4a4457383ae))) (q (q (w 0x80441f836d0a6e 0x8060eb824f040a 0xc425481190a49 0x1c341c980f5006a) (w 0x25247668547071a 0x20fc10087890a6e 0x38406f80db1ac2 0x244c0eb85270ae6)) (q (w 0x108420d820503a6 0xc61278561084a 0x1ef449b85d51dc5 0xc42e681cd1282) (w 0x13c41f884a88233 0x5044a485711b76 0x12d423487f90a62 0x181430386650fda)))) (q (q (q (w 0x1ef449b80670c12 0x93c26880310b9a 0x74e48981cd1282 0x64400880e701e1) (w 0x1fc1cd8a2103ce 0x24dc5f9806703f6 0x17340e689410f7a 0x74c46f81cf0062)) (q (w 0x46444b824f0ac2 0x17343de89370876 0x18240e689410062 0x12c0e440118c0e) (w 0x3c1a018c3db008a 0x114431a406785fe 0x1144699411983da 0x74e29f84b7039b))) (q (q (w 0x1b420ebce89096d 0x12c0e341fb8c22 0x8160cd8aba8403 0x24f2127c5b51501) (w 0xe3616686a10d3a 0x7ce18881f30ef9 0x1cf414a4311841a 0x7ee18081fa852b)) (q (w 0xa5c1c6816316f1 0x12141ff438d8022 0x2ac41c6439b8bbe 0x1f221c6c927052e) (w 0x17ac335441b80d6 0x109667c855c8843 0x10ee1918725074d 0x238c4068a331171)))))) (q (q (q (q (q (w 0x151e418876a896b 0x171a2b9c3650595 0x326c16545bd836e 0x81a2fdc67b0d62) (w 0xb341af836302c6 0x327a302c0110596 0x181e3738c6f0c1a 0x72a304c025191d)) (q (w 0x2872012c0250056 0x177c6f3460b852e 0x1df612d876a8e67 0x250a21dc1510875) (w 0xaa23c4c5fd1df2 0x30923dec16b05f2 0x18ec2e547ed8d76 0xaa410a86188ff3))) (q (q (w 0x35e230cc17110ba 0x207600888c310d2 0x5c4145816b0eb1 0x12d625a88a08eb3) (w 0x20c635d82d30de5 0x36ea41fc20d0389 0x225e2eb86370b16 0x27222b9c69d0ae5)) (q (w 0xca445c48b1828e 0x37b449348c99016 0xd9442a48df91ca 0x4434e8abd1ae2) (w 0xd9442a8a049227 0x9843be492d8022 0x8bc03281c68efb 0x41439b876b0efa)))) (q (q (q (w 0x1df617a8aac80cb 0x24de19e83470ed5 0x4145fe80650389 0xaec16b867880cb) (w 0x250640e88d885af 0x22dc4558a991169 0x252628d88b0928b 0x71a100c0450401)) (q (w 0x80425d80470082 0x1c8439188d68403 0xde01b8220943b 0x88634e83651845) (w 0x28860b281630591 0x2ab6386870b11ad 0x34d2559c0610391 0x18dc7734b418c6e))) (q (q (w 0x1bfa5bcc6990b16 0x22a25cbc69d06ca 0x3743e44bf38e42 0x302e0658c0a9813) (w 0x440a88d6f0741 0xd8600883609847 0x252103c011040d 0x443f740958022)) (q (w 0x2a5e0088a968fdf 0x2aaa18ec0110639 0x445544aab8022 0xc5600883149553) (w 0x2d7a547c011151d 0x444fc4b5f8022 0x28160088a0493f3 0x2e3259bc011166d))))) (q (q (q (q (w 0x445364b8d8022 0x2e060088b8094db 0x525e1c0111785 0x4413c40158022) (w 0x6e008801a84f3 0x2ed200fc011003d 0x4443b4bb58022 0x2e0e0088b8290ef)) (q (w 0x335a612c01119d9 0x4469e4c2f8022 0x323e0088d6e98df 0x19324c8c0111321) (w 0x4467f464d8022 0x21fe008887e993f 0x35f2445c0111115 0x446bc4cad8022))) (q (q (w 0x2a260088a889973 0x396265ac0111969 0x446b84cd78022 0x21ee008887a99db) (w 0x3b2a659c0111965 0x445504cf98022 0x215e00888569543 0xb5a008c0111505)) (q (w 0x2b43a842d78522 0x54440a4a83820a 0x1cb45af4cff828a 0x340600a881096bf) (w 0x1f5a684c3410edd 0x1cec1864d3d967e 0x33e65b58cf8861b 0x2d2e1918d031695)))) (q (q (q (w 0x1f5a6b0ca331059 0x1f226b7c015003e 0x6c3ec4d71803e 0x3c326bcc015003e) (w 0x23ec0cd862d1d02 0x1fc2fb8a489afb 0x7c00d8d009b03 0xe9c13a83609baf)) (q (w 0x187c2d34de78742 0x34f26f6c5ed02fe 0x594009801902c6 0x24b45ce4d3d803a) (w 0x222c4ef4b9d8d3a 0x5400f87b29cb3 0xc9c1b08a269d03 0x3962746c70d1bce))) (q (q (w 0x39661918d030e1a 0x271c5c682811679 0x2e065c089f4967b 0xabc340829917a5) (w 0xbf436b4b819702 0x3a5633882a297a7 0x35c2765c637151d 0xdfa6b8c0150036)) (q (w 0x3b3615187b50416 0x3b4617682f90edd 0x2b8276ac303100d 0x3a543694ed7828e) (w 0x2f2e03f8bca9dbb 0x33e635f869d19f1 0x1f7a770ca0d1001 0x3d2771c8010286))))))) (q (q (q (q (q (q (w 0x17dc6e44ee580f2 0xa0c2fb81e49dcf 0x354e5028d529e13 0x81a4f6c0dd13d9) (w 0x2032786c26d04ee 0x1bea788c151028e 0xfbc22d8f1988ba 0x2af423085569e37)) (q (w 0x28140084f1d97fe 0x3c8e2fb84048023 0x5400f801b0041 0x3c9e546892c9e4b) (w 0x19a2794c6b509b9 0x2332795c4850bee 0x17dc4374c099812 0xbe40ba82a29e5b))) (q (q (w 0x3cc614f8e6e9e5f 0x35ba740c01b1d01 0xd7c1034d6f8036 0x3cd614b8e6e9e67) (w 0x179c737868b1761 0x3ce611a81a29e6f 0x34c279dcc011816 0x34dc7954f3d835e)) (q (w 0x3cca79fc2810bee 0x1a40ee4f3386c6 0x2f144144f418352 0x3d1610982a29e87) (w 0x3d1e3788ec906fd 0xdfa7a4c72d1511 0x27fc79b4f4b9862 0x3cde1b58cd693ff)))) (q (q (q (w 0x3d3623e83c30801 0x2d8a677c13319dd 0x181614b8ab10c0a 0x8f4186c2150619) (w 0x3a6674c8aa89e9f 0x2ba27a8c17b1409 0x3a627a9c2af14da 0x8c39e4e99852e)) (q (w 0x1f603e8f089eab 0x2a72784c63b0b85 0x3d5e2a8854b0a32 0x792709c5f71c25) (w 0x121a0d4c26d0352 0x19043334f598e42 0x186c2f685a69eb7 0x2ad655a82069ebb))) (q (q (w 0x2ad225fc3d1097d 0x9045368b7d16a6 0x3d255ac1e303ce 0x17d46f24b7d9c9e) (w 0x3d7e02e81be9bcb 0x2ad60c18a0f1569 0x3d862fa871b0d5d 0x81a2f2c6930bc9)) (q (w 0xabc15a829902f6 0x337a7b2caab1ec7 0x8e43784f678c22 0x1cc03483b89ed3) (w 0x2f042f68ab51eba 0x2dd470b4ab58306 0x190c34c8b1c9783 0x152c2a88a9c963b))))) (q (q (q (q (w 0x79412487009c2f 0xc6c5368f0d0c7e 0x1a4469f4b819702 0x141c28b8dd69a7f) (w 0x3d2e1a48f4a9ed7 0x1014204845507dd 0x3dbe316855c9edb 0xed27b8c14108dd)) (q (w 0x9040df4325864a 0x3dd60f381e31ee7 0x1de222fc45f0801 0x185a7bbc2bf046a) (w 0x75c2b34b47968e 0x3de623f866a83af 0xe9a6f3c3151bcd 0x379a7bdc145062a))) (q (q (w 0x9ac1d24de7828a 0x77a6f3cde706ce 0x379a7bec16102c6 0xf4c7574de7828a) (w 0x68473143d787ae 0x3dbe1e88f6e9eff 0x232a4fdc5e713f5 0x34227c0c84101a2)) (q (w 0x281478e4d098676 0x3c2678482069f07 0xa043118f33073d 0x3e1e18e86e29f0b) (w 0x1d627aec1611eb9 0x1834476475982de 0x16527c5c6e71f13 0x3e3e2c48f8d82e2)))) (q (q (q (w 0x1afc37e846117fd 0xb2439c8efa9f23 0xaa43d7885c9f27 0x3e5631c855c8f5f) (w 0x19a27cbc62306c1 0x31425c4f998c72 0x3e7603a80ea9f37 0x18dc0868f970cc5)) (q (w 0x1ac4804f9f995a 0xf240c485a89f43 0xf04735887a8b53 0x169c2d286c1193e) (w 0x223c2ea891a90f7 0x175471d88689f47 0x17340b081671092 0x32c60d78cb09c77))) (q (q (w 0x2d14675868310f5 0x2f8c499487b8c36 0x283e03f8a0e97c7 0x220a7d2c6450b85) (w 0x1fba7d3c8ab0baa 0x20e27d4cf3301b2 0x177c7cf4fab90f6 0x3ebe1ef855c9f5b)) (q (w 0x246c43dc5eb10f5 0x3ece6758c9e9f63 0x34c27cac3df1f29 0x3ed678682dd05b6) (w 0x1a641038aa11f49 0xf061e086269543 0x3082313c4731f31 0x81a7ccc6370c72)))))) (q (q (q (q (q (w 0x32fc3738fa58c46 0x3ede37186830d86 0x3ee6311821b0cc5 0x3e82747c6a11d1d) (w 0x18e46f74fa180ea 0x3eee12086629bdf 0x33b27dec4731bad 0xcc618e83310c7e)) (q (w 0x198262ec5d118b9 0x9347dd4fbf8c82 0x3f061a283809f77 0x15727e1c1931edd) (w 0x36aa7e2c62d0326 0x11ac2b74dab8bae 0x3f2639e8ed09f8f 0x37ea7e5c79f1e0d))) (q (q (w 0xa8a7e6c6df0d06 0x13c466b4fcf8eb2 0x279635889e49fa3 0x8a27e9c16b0545) (w 0xa5c5b442298886 0x26f608489bc8887 0x203a7cac5df1f29 0x1744703480f8e16)) (q (w 0x56639081589c0f 0x3d724a4c7211291 0x1a8465f4f5d82ce 0x37be2ef8dee997f) (w 0x342a779c5d31de5 0x4143a84d0b8d3e 0x3d260a58f488ea3 0x3d923c7c7170f1d)))) (q (q (q (w 0x1c5c7cf4f659712 0x3ea600e8fa89f3f 0xcc2681cd031ec5 0x17540e243318e12) (w 0x3bae1d68eea9ec7 0x33e2611c7191845 0xeb41eb4cf983ea 0xf5e3918f84875b)) (q (w 0x3a9a552c19f1549 0x1a1c2fd4ea78ba2 0x3d4e5c48f528bf7 0x3e3a79dc0051e75) (w 0x30fc55f4f858ba2 0x148466282ae957f 0x7f467c4cc5865e 0x2abe557898e99f3))) (q (q (w 0x1b8c37386c31f49 0x19a27d2c31d1f1f 0x24ca7eac4730c82 0x34dc33045ef8bde) (w 0x3f5e25985ba9a6f 0x18ca7ecc06b080d 0x11c400a4a019402 0x9040dc4fdb88fa)) (q (w 0x3f762ef8f950c4e 0x23ea592c5511649 0xc6c6014fdf8c5a 0x269634889a49fc3) (w 0x152c5da801f1a01 0x69c0f24d018aa2 0x27d418d8a6d1e1a 0x340e5368d029e1b))))) (q (q (q (q (w 0x224a01cc0390239 0x3f8e2e488910b9e 0x3f9644785d31239 0x3f9e6608a050219) (w 0x3fa644e85d31279 0x28143118fb90dc1 0x1afc384810d0c6e 0x3c7c7e186f49f73)) (q (w 0xb2a7e1c53114ee 0x37ea7f5c67d0d16 0x36ae2c58dab043e 0x3fb649985cf1279) (w 0x3fbe45585cf1159 0x1bd24dcc9b91239 0x1a2c31682d10672 0xf4406285c70aba))) (q (q (w 0x14c43508a770972 0x3fce58a89fe9fe3 0x209603f88251a05 0x30465368c11040d) (w 0x3fd643485cf10d9 0x59c440863716b1 0x17345074b5982c6 0x3fe634186e29fef)) (q (w 0x34c4345829d1541 0x1eba550c1af140a 0x135425b47af82e2 0x13563cd879f1d12) (w 0x1b7a0d2c0430349 0x17644d44ffb8d82 0x147474049a98b16 0x12644f94ffd8a16)))) (q (q (q (w 0x40061b28f909fff 0x2ede35f8bb712fd 0x3aca801c7091089 0x40162238c850cde) (w 0x1c8c44350078ade 0x402e3848926a013 0x1764528500d8e42 0x115c053500f8b16)) (q (w 0x3aec1118190a023 0x147454e4ebb83be 0x162c2ed50138a16 0x1b0460c8a9c8bb7) (w 0xf5c33550158d0a 0x147479250178502 0x2b12792c5210a16 0x2ae2562c58b030a))) (q (q (w 0xce4316855d12da 0x3fc433789610dde 0x272255cc6a10a62 0xed45d84ff18a26) (w 0x1c847f843b98772 0xbbc17f876e9fe3 0x123c35c84dca033 0xc143b7501b8a72)) (q (w 0xa42cb501d85e6 0x30643428d72a03f 0xa3415250218c42 0x172c3458d30a047) (w 0x25841e8862d0672 0x1a8425c84bd0fc2 0xa2c5d78840a04b 0x40a61ab8840a04f))))))))) (q (q (q (q (q (q (q (q (w 0x3f0e29889611f85 0x34c15f804b146d 0x3e1e2908f868097 0x3c12815c6890945) (w 0x1a0c34386b119c6 0x36fa64dc6b11936 0x3148124ce38d0a 0x3e92816c1b51e0b)) (q (w 0x2817c163036a 0xa2c0b8800182d6 0x155a818c2b70006 0x375a20cc4150832) (w 0x12e2819c50b0a3a 0x1d140605035891e 0x3c3a81bc1050e62 0x124425c4f0f8922))) (q (q (w 0x29da541d0371506 0x258437a81931ede 0x29de1a285311496 0x3dbe1aa819514ad) (w 0x12da81cc4031065 0x3647984b2f965e 0x31420188369e63 0x40ee05e873c8807)) (q (w 0x3746f090390f9d 0x2cbc37a5039818a 0x4c41c24b2f92c2 0x150c0688a5ea07b) (w 0x307e0698c1ea07f 0x41064038ddd1051 0x1b8c77086b115e1 0x32c2821c2eb05f6)))) (q (q (q (w 0x17840d78fb71f6a 0x3ed635087210a26 0xe42822c2eb11e1 0x18340b88af395e6) (w 0x411e6bb86df1236 0x246a824cbf711e1 0x3e36306861b1f1a 0x3e8c575caeb11e1)) (q (w 0x3ba825c88f1236 0x1dc465b504d8806 0x12dc6198451196f 0x150c53286f512c2) (w 0xbb417c8ee10696 0x20da827c12d05f6 0x4b48279051978a 0x413648f85af209a))) (q (q (w 0x178432a8963073d 0x3edc3738c9b0bf6 0x32c232ac6a10dc6 0x326e2f089638502) (w 0x188c658cf330fdd 0x32da7dbc5fb0dc2 0x31451587e106b2 0x147475684451f6e)) (q (w 0xbac18286550a16 0x1fb4432891f0b5e 0x40b43f746558a86 0x1f861c58327171a) (w 0x3144ba83911f61 0x223c32a87e11f6e 0x33fc4ca85431936 0x413450e88d71972))))) (q (q (q (q (w 0x2fc39e465590ca 0x2eec41b4c9b817a 0x195632a8fb79182 0xe4264dcc9b2039) (w 0xd94326501d8516 0x9245c6464d8d3a 0x3642816c3a5074e 0x3d6a6c8cb8d0716)) (q (w 0x41365c686dd072a 0x4002827c081042d 0x7d40c650018d3a 0x1a1c3468c25130e) (w 0x21ec15a82af1fc2 0x3f860e78c258646 0x3c0633f86811e01 0x186c1e285eb1ce5))) (q (q (w 0x414e0c682b29ce7 0x415633f8681130e 0x2b7a355c6ab0d5d 0x415e1d68adf817e) (w 0x4166154828f1881 0x416e28584970941 0x3ba282ec4570ccd 0xa2c5a6505f86a6)) (q (w 0x4186285898c969b 0x1c042318f410135 0xa8c31f825502d2 0xce41cf82eb171a) (w 0xa2c481897d0326 0x3a340a6828101a2 0x30d47cb839ea0c7 0x224468889d29f2f)))) (q (q (q (w 0xf4c2d9848f112a 0x12e40cd819f0ad2 0x3f8c3068903097a 0x26345a28c3509e2) (w 0x1afc175830505e6 0x2242688c2b70006 0x22543b781751ce6 0x66c0cf834d0e7a)) (q (w 0xc481897d0e86 0x3f8a3a1c0d1056e 0x2f405f87431ce6 0x418c6888a410546) (w 0xa2c299813301a2 0x128c36e86ec8e87 0xe2c42b863f0cfe 0xa047468f97171a))) (q (q (w 0x2d1452988388ddb 0x39cc41c4d1185d6 0x1bb44148d110722 0x1bb614586bf0e86) (w 0x326c5a28eb71251 0x23a1c93505d6 0xe4452082a3017e 0x3c3c0ca834d0e86)) (q (w 0x224c481897d183e 0x1c0c41d853320c6 0xa2c35f86ed126a 0x201a000c2b70006) (w 0x14cc068906316da 0x36dc00088191002 0x5841408e1c8003 0x2db442446ed82c6)))))) (q (q (q (q (q (w 0x209c29980d10dda 0x36e2000c00110da 0x15a42c9859709f6 0xeec1e2846911b2) (w 0x203420284070266 0x123c4f9807f0bee 0xf441e985b3091a 0x1b2c48184bd0972)) (q (w 0x34429982b70006 0x16ce73988d889f7 0x2db444347038b9e 0x14cc068870309f6) (w 0x1c0e239866689f7 0x446d84fb105d 0x3c7442b90608003 0x1b746d9856889f7))) (q (q (w 0xeec633456989e2 0x230c688c60d0e87 0x15a454c897f0942 0x173450d8dbc9b67) (w 0x1b7400585569437 0x128c6dcc7010a16 0x215c31f8e1d8cfe 0x3a347cb838b171a)) (q (w 0x19fc6d94e8d8502 0xd8464f863f10ae 0x36ce1938317171a 0x1834830c1711095) (w 0x36cc5a28c351186 0x4cc74688850ba6 0x1934416880b0a66 0x1afc2b084ab1a7a)))) (q (q (q (w 0xd9427d464d9b6e 0x1934462886d0d3a 0x13ee00085610956 0x2edc6ea8b150021) (w 0x46285849720b6 0x29a436e821b20b9 0x3c7431e8cd7125a 0x1a7442a86bf1836)) (q (w 0xeec4eb88868c9b 0x142c82d801110c6 0x4642a86e90d96 0xdac311864d1361) (w 0x12ac0088f1d125a 0x1a7446d8d3b0ac2 0x600084fb1172 0x25f2008c5df16b1))) (q (q (w 0x3eb4417810d0672 0x13ee00086e90022 0x36aa326c07f1471 0x15a2431c61b0bae) (w 0x142c28e8c210c82 0x12645e083b68ad3 0x3d042b484a30952 0xadc14582a302d2)) (q (w 0xbac2558c4f1102 0x19fc34682c8925b 0x36ae64484a51783 0x280c06c80e903ba) (w 0x2cf479981a713da 0x208c099892d119e 0x22041948327171a 0x405a496c281108a))))) (q (q (q (q (w 0x30846d9c5f708e6 0xf5c373850b0a3a 0x277c19c897d119e 0x24b47a0c8451102) (w 0x2db60688b6c925b 0x12e480bc48d0945 0x364458b84a2a0bb 0x15a482e80c5162f)) (q (w 0x208c64f81331972 0x22041948317171a 0x24b444e8b6d119e 0x12ac6278845127a) (w 0x1ba40088fac8ad3 0x417606884bc925b 0x177624686730bb9 0x30d43118e5920a5))) (q (q (w 0x414e0b28013109a 0x25fc2508fef1a21 0x36e433f8a99128a 0x81c1b0863f10ae) (w 0xc5c42688ad193e 0x24b43658323064e 0x2db474688829a23 0x270c25585611056)) (q (w 0x263428583611e3a 0x15846888c350c46 0x34445a290530956 0x36e635f84ab0ac2) (w 0x21b444589c31e39 0x142c4968db9115a 0x12ac2b08d11131a 0x20a47ef87009b73)))) (q (q (q (w 0x20ec41c8e591116 0x149c299882b104e 0x34445a2892d1b72 0x36e635f84ab0ac2) (w 0x396634e89c3113d 0x3c741b2885106c1 0x142c3118db91cb2 0x12ac688898d186a)) (q (w 0x19ec3fc4d118ac2 0x278c5dc8ff91822 0x73c44e47f98646 0x3e546104db996da) (w 0xf443fc850b0a3a 0x220448184bd0326 0x3446dc893d116e 0x2af23fcc8b70ac2))) (q (q (w 0x9b431f84ab1c3a 0x29b44178b6d110e 0xce47144db990aa 0x14cc2b08db91c3b) (w 0x36e6450882f01a2 0x432714c5eb0cc1 0x36e472cc8db1c3a 0x36e641780d10a66)) (q (w 0x29f6425816914f9 0x34453e8e1d1579 0x2d1446c89b10c1a 0x142c60d863d0d7e) (w 0x396469d88a11332 0x20bc29980d11b72 0x7d40fc837094fb 0xc9c1b088569b73))))))) (q (q (q (q (q (q (w 0x387624b868e90af 0x39660b28167084e 0x1a3a5c2c29d1709 0x2edc68e833305ba) (w 0x3c7428584971532 0x199a746c6bf021a 0x202a10dc6230436 0x3a327efc8b905f6)) (q (w 0x142c31f86e31f0e 0x3a3635f8f1d157a 0xdb210dc4570435 0x386a1b6c1f503f2) (w 0x418448e4e1b8a42 0x22a4491888f1236 0x414e0a88ff09f0f 0x411e8248685208d))) (q (q (w 0x129c830c3bb11d9 0x1b9c831c6850c1a 0x411c17590658dc6 0x272c60f8c9aa08f) (w 0x1c0a833c28b1ede 0x18a46b947038c82 0x41241c886850cea 0x1b8a314c1710a26)) (q (w 0x18a41758dc720c6 0x29c446046298a26 0x21941758cb92093 0x128634284a0a0c7) (w 0x219483184732099 0x32e47db504d82e2 0x2eec4604fb790ca 0x41a63508deea0c7)))) (q (q (q (w 0x3e4c33383390ded 0x1ac43618def193e 0x1b8433d86830d0e 0x161c834891c8def) (w 0x5c43068f8d18ba 0x3e8c43284730dee 0x3edc4ca90630a86 0x22a4447891b1246)) (q (w 0x35cc1dd8f888def 0x3e2628986c120b6 0x38ee71d862910d1 0xc9c30d85eb1f99) (w 0x14743818eac9f6f 0x2e3464f8fb70a16 0x3ec430d8865062e 0x199a381c58f10ca))) (q (q (w 0x327c7ad4fb788c2 0x3a3218bc317171a 0x21947adc69d140a 0x12ac5db90491f9b) (w 0x29a2824c8a902e2 0x18f434e8ced0436 0x418e47488368437 0x2274835c54b132d)) (q (w 0x41ac499506d8a26 0x3e26289906d1f12 0x3f8c835c54b1be9 0x3e2636c8f8917c6) (w 0x38b61d983b71c59 0x6c836c015003e 0x41c6289815aa0df 0x24cc5f186291139))))) (q (q (q (q (w 0x3e24837907120e7 0x25fc8394f898c42 0x38ec424506f8a26 0x413a71dd06f1f12) (w 0x270c7c84f8984c2 0x266c445850b1d5a 0x266e69d88650646 0x76c48e858915d9)) (q (w 0x2af4756845b0492 0x19fc344849712de 0x34ec4bf860d0946 0x3304536863f0636) (w 0x81441b41db90ca 0x19842ef891d15db 0x142c36e8ead08e6 0x18fc67688c103b6))) (q (q (w 0x330469d886514da 0x5a46a184a483b7 0x16242c985950776 0x3f7402884069a87) (w 0x350c48e87330bbe 0x183482a8a6908b6 0x18f467684731362 0x246c7d188651982)) (q (w 0x34ec4cc850b1d5a 0x223c4cd88d703b6 0x146491891b1f46 0x3ec20edc8651fc1) (w 0x266e2c788650646 0x994333847b0fe5 0x2fdc303447b84ae 0x181e4f186850646)))) (q (q (q (w 0x278e42488671139 0x144c433815b1cb1 0x9941a1837c97ef 0x2fdc47287ff108a) (w 0x19fc342843d05d6 0x21ac4bc812d029e 0x144c7f884a31aea 0xac24f1c9e31a87)) (q (w 0x2fdc4678ed90076 0x19fc342868d087a 0x144c2518d7512f2 0x2e2c346899c887b) (w 0x17dc7ea499d8a26 0x18847eecead1f63 0x25e614089791432 0x25e47c7cb8d1f1d))) (q (q (w 0x3204460497990ca 0xa047d84fe1906e 0x3ec628e850b1d5a 0x189c2038a230cd1) (w 0x3e5c2fb807f08e6 0x3ab44328fb1171a 0x3e5e140851d0a16 0x3f347d8d0631181)) (q (w 0x2edc46b84ab1152 0x128c24b8fdca09f 0x2edc8278c1104da 0x32ba7eecd3b10ca) (w 0x3f364328fcd0436 0x1fc827c473080d 0x41562e689b907be 0x12ac4548fcd1f61)))))) (q (q (q (q (q (w 0x3cb27d8c92711ae 0x3ab47d88d0304da 0x34ec4328fdd0a16 0x14747564f2d924e) (w 0xb7c72d4fb18a16 0x2edc6eb8333092e 0x3fc40a38d3b136e 0x21124dbc513116e)) (q (w 0x26dc43388e511d2 0x3ed45de83ee936f 0x28a40c88867119e 0x12142fb8bcb1bc2) (w 0x26de28984ab136e 0x56431f8a191841 0x304413685f71e56 0x157a0acc5131772))) (q (q (w 0x116c5e54a299432 0x36fa72dc513132e 0x123c7574f2b892e 0x11f623e857a9d5f) (w 0x1afc37182eb2091 0x2ace12b8ab29f6b 0x199a7eed05311b5 0x109c1db50498c8e)) (q (w 0x2c762a88b1ca0c7 0x27c25dccbb91821 0xd3c3b749f18336 0xbac82c83909823) (w 0x10c43068c3520df 0x5c40ce8e070b2a 0x14445450718b12 0x183483789b0a0e7)))) (q (q (q (w 0x6744eb884b0862 0x32a437149d782e2 0x20a41c882eb05f6 0xa2c5d788390d7e) (w 0x14846768fdea0df 0xbac4d886e30c46 0x80439e4fdf8d7e 0xa34147802d197a)) (q (w 0xe4447882a90cee 0x41d62ea8171188e 0x41de0b88c4713e1 0x326c2ee85211045) (w 0x25f40688353184e 0x41e662381051902 0xc4681b83110049 0x3dbc83388311e1e))) (q (q (w 0xa2c60f81050a62 0x41ee0a68cb8a0cf 0x202c1d18a7f1c35 0x32943f4814d1192) (w 0x208c290906494ff 0x2f8c1c882eb05f6 0x2f1a70dc28b113a 0x4fc832c2fb20ea)) (q (w 0x313c3fc8844a0eb 0x318446747f98956 0x41f647288b70ff2 0x181e3038e511695) (w 0xe1a5a5c2590709 0x1e7c65e838500ce 0x29e45e240678a56 0x46884e51852e))))) (q (q (q (q (w 0x2274840cfad20ff 0x366a841c8871092 0x421625180ed0932 0x2c5a843cc811051) (w 0x37841cf8be90fc2 0x3e3c1b182711972 0x13c444388851092 0x420c84385310ad6)) (q (w 0x2c5e0968cb88fc3 0x212484388850fc2 0x3e2a3f0d083110e 0x10ac2b58c4109e2) (w 0x13ec83c88449f17 0x41e643881710baa 0x307c83c84fb189d 0x41e6255828b0722))) (q (q (w 0x25fc175860d15e5 0x25fe35f81710dc6 0x43431b8f271171 0x11a400085df125a) (w 0x17544bf84f10ace 0x3e2c620904495e7 0x17746138201015a 0x10ac2b584f10f5e)) (q (w 0x2c5c3d7c1710baa 0x2bcc4728881119e 0x20bc11088c495e7 0x313c35f89d71bea) (w 0x41e457985270a66 0x344445049d78956 0x1f844eb8af3a0fa 0xa846888a7c93af)))) (q (q (q (w 0x18fc6828bb894fb 0x21dc50289131f22 0x215453e88b90d3a 0xa8483e8cc11a22) (w 0xe4243bc4ab13ae 0x1b2c145887120ce 0x5c429885d5187e 0x244e6f0908490e3)) (q (w 0x17542ee861d184d 0x20b24ebc12d02e2 0x4b465c8a7f0266 0x7dc009808e94ff) (w 0xa1403d8a7f0152 0x159c0e88469013e 0x275c27885210a3a 0x27e29887af025a))) (q (q (w 0x14844898de11179 0x21540968133101a 0x27c45c89d7905e 0x27e29887af10e2) (w 0x14c4438c6071055 0x320441785d51902 0x3e2258bc7e1013e 0x14ac4e9860d02da)) (q (w 0x202423582eb0dbe 0x5143f3839f0bf6 0x41ec116827106c6 0x2fb43f68f8f1972) (w 0x3784438884d113e 0x15bc2158c3f0c0e 0x17546fb856b09e2 0x213453f46df8a62)))))))) (q (q (q (q (q (q (q (w 0x1b7c43881370c0e 0x1f8404f85310baa 0x378476c4607962e 0x15ac438c4f10dbf) (w 0x2c5c45c853114ff 0x181c3f0809f1142 0x2c5c30388b913ae 0x4204499409f90ee)) (q (w 0x20e2303c8d910d2 0x185410b47e19902 0x5ac13080810f82 0xbac29589d30eda) (w 0xe7c40b87ed08d6 0x41ec0a288390fea 0x21a449586cb103a 0x230c2b7842b11de))) (q (q (w 0x9c43f088c306c6 0x15ac2788f8f045a 0x2502040c53110d2 0x2244040812d0fc2) (w 0x28aa040c60711b2 0x20e410bc35701a2 0x318446146158a62 0x181c04088ab0c2a)) (q (w 0x2472040c09f11b2 0x1a947d6907320e2 0x3e8c48d888f10ca 0x183418b86f6813f) (w 0x19547d88f8708e6 0x219435282a1208e 0x249c48d8fa3111e 0x181e04088d7013e)))) (q (q (q (w 0x235c30381db1151 0xce473a40818102 0x19568378e1a8c0f 0x14cc1b58fd11cf5) (w 0x12ac4148e8d0272 0x1a7435f884906e6 0x25fa3b6c89d110a 0x313c3f0c8010a42)) (q (w 0x211240ec4ab0a66 0x20743d781390fc2 0x1db42ea8df320ea 0x195604082a10caa) (w 0x1f2c47d8cdd0c69 0x97c08687671076 0xe041c383390676 0x26645dc82eb045a))) (q (q (w 0x1f864138845107a 0x149c6fa8d7d1075 0x4fc3f084f10ad6 0x21144e886bf1002) (w 0x21d441488751056 0x207670e8f1c8fc3 0xa5c7f38a051a3a 0x1db435f8cc10d3a)) (q (w 0x12ac424889d110a 0x21347ad889e8edb 0x1eac2c48c5e90ef 0x20724a0c8c7118a) (w 0x207635f869d052e 0x207440584f51281 0xce4132810d1a3a 0xe041c38e7b0856))))) (q (q (q (q (w 0x360c09c85331b52 0x25064e885d50956 0x3f9c5028d1d1039 0x21dc4a0882d104e) (w 0x12ac5db86e305d6 0x381240ec6bf06e6 0x33047c148778272 0x20b441588270d3a)) (q (w 0x2074278850b10ee 0x21c443b481d8956 0x20744678845116e 0x20432a87e10eda) (w 0xe1c3e390188cab 0x1e7c3d5826503b2 0x10b42c9476d827e 0x17542c4876d0852))) (q (q (w 0x114450083da8edb 0xaec75985b50472 0x34c4b086f5156e 0xf6e2988e8b068a) (w 0x372c578852113c9 0x3b23f0c8292082 0x1ec2908fff2072 0x4e470f882d1002)) (q (w 0x1f8483a87af025a 0x1ebe6fb85310dd2 0x2ae23f0cacf0f65 0x2a0a40ec5df205e) (w 0xf6c3d74871804a 0x201c09f8a7e8f5f 0x14c4442888313a2 0x5b480f8d209283)))) (q (q (q (w 0x19e405882d5052a 0x227c40e88ad0b12 0xd24024880113a2 0x28547598c2715e2) (w 0x19c401848f0d72 0x15ac21584f1200a 0x30fc6fb86cb1346 0x25042ea853118e6)) (q (w 0x202a16ac3db0f5e 0x20aa40ec8090dbe 0x4fc654881d13a2 0xf6c3d782d50272) (w 0x230a16ac0810caa 0x20e474688750d3a 0xce443483730956 0xa8416a82fb0702))) (q (q (w 0x41bc46146558102 0x205c29086e30662 0x1afc16a88690caa 0x4e441c46558102) (w 0x230c43a88388f5f 0x2ee431f894199da 0x25024bfccc110d2 0x25fc2858b7b0c7a)) (q (w 0x34ec32a88ab1982 0x20416a87af10d2 0xe1c13287aa8cab 0x20e24a0c2fb0a56) (w 0x200c35c89d795e2 0x268c21590051282 0x23bc49586cb1cf6 0x250629887af1122)))))) (q (q (q (q (q (w 0x22ac1ed86df1185 0x24cc2988cf71282 0x20416a87af0caa 0x41bc7e688c085ab) (w 0x1448398fb51f62 0xdcc35280518956 0x20416a891b111e 0x2bdc3608eac8cab)) (q (w 0x177c31d86e30c4e 0xe1448e82eb04ae 0x25061a28afd0702 0x23044f2ce51106d) (w 0x22a45dc89411403 0x3e8c4478865208e 0x195449380811236 0x177c313494185aa))) (q (q (w 0xe1448e82570c4f 0x2d2a515c34515fa 0x28ac5004a7f8692 0x3ec440a90651152) (w 0x223c47589410a42 0x249c040891b1f46 0x20da32ac2d50caa 0x280640a89418262)) (q (w 0x2b3e82388a913a2 0x280656785211401 0x223c48d8fa30caa 0x1bda040c08105aa) (w 0x22a48238fb1209a 0x3e8c44786a503b6 0x134404f89271236 0x144447409f8102)))) (q (q (q (w 0x3ab2028c8d71236 0x12a424b8a2b077e 0x22a476c84a31182 0x246c44790471bc2) (w 0xb5617d905083b7 0x230416a89e51151 0x14847d888151456 0x144493888f03b6)) (q (w 0x1a9404f88d71f46 0x235c500808109a2 0x223c48d8fa3013e 0x35da028c08109a2) (w 0x4cc414408199c6 0x37d4000409f8ad6 0x313c29384d10d7e 0x15ac299882b0956))) (q (q (w 0x76e268808109e2 0x186c4d888630001 0x4cc42242d589a2 0x20429082d51046) (w 0x76e2688af303b6 0x215460d821b1171 0x13446888a7d1362 0x61c10342d58542)) (q (w 0x33ac7d98c691992 0x22043fc8323119e 0x186c15082d511ca 0x142c28e81db09a2) (w 0xd3c7e741db8102 0xb561458c1f1e1e 0x1d6232ac4691c51 0xb541518c1f18e2))))) (q (q (q (q (w 0xb5661f828b1e1e 0x1bde0968b5b1719 0x1bdc4028133104d 0x4f43f146f78a42) (w 0x740098019100a 0x18b433382851f66 0x1bdc5a286b10dde 0x1bde29085310c36)) (q (w 0x20343f1c133105d 0x11a429086f70ff3 0x204278856b0ace 0x1440ed853109a2) (w 0x95c003866683b7 0x11a421046f7870e 0x20161c3857104ae 0x32a409f82eb09a2))) (q (q (w 0x20427888770c36 0xbec40249e589a2 0x27944d88823027e 0x20427885210c36) (w 0x4fc400480589a2 0x20142988e7b13cb 0x148427884d110ee 0xce400548058102)) (q (w 0x18f41c3838104ae 0xbac30d88b71bae 0xe0460286f68017 0x30842138a6d0c7e) (w 0x29b237bc2eb0c36 0x2806320863d1102 0xe1c12b8a950ccd 0x186c00586f71402)))) (q (q (q (w 0xbac28e850b09e2 0x2e2688081100a 0x148437bc13913c9 0x134432a857093cb) (w 0xacc0c382070c82 0x1a1c4408c21116e 0x2c5a28ceb1362 0x142c278861b13ca)) (q (w 0x2e40280810a3a 0x2c37b85311cf5 0x76c04084f10a42 0x266c381400b80a2) (w 0x20da0edc00b00a2 0x86c46082eb12a6 0x14847d8881510ca 0x14430d8a991362))) (q (q (w 0x195600581db11ae 0x142381c273040d 0x116421040818102 0x20545e3825708f6) (w 0x223c30d88a91282 0x20da210c81511ae 0x29b4320847b1616 0x14847d888150842)) (q (w 0x2194028861b0102 0x249c0ed88d7111e 0x20da040c00b0caa 0x2045a286b115e2) (w 0x76c46b8655124e 0x1d42005c0510016 0x25d401682010242 0xaa433b8ab7051e))))))) (q (q (q (q (w 0xb5447881710722 0x20603d80a880a3 0x10220edcf0f206d 0x5341d242d580f6) (w 0x2324799826f0843 0xc9c194813303a2 0x12347cd426f971a 0xb8e17182ae88b3)) (q (w 0x40c223dc4a10dc5 0x2b62250c0bd017e 0x15bc2158f07200a 0xe1c12f82650702) (w 0x2a32ac53109a2 0x22723a8c5612012 0x20162b0800b0e12 0x3d0a464c4d107b5))) (q (q (w 0x220c14b82af05d6 0x98c3d54941910a 0xbec1c383811e0e 0x40143cf88c91282) (w 0x14c4295842b1346 0x134444a8889100a 0x20a2402c751027e 0x200c35c894195e2)) (q (w 0x10ac73d89a3200a 0x134444a88890d96 0x2c3848acd113a 0x20a24cdc4ab0ac2) (w 0x20143a8899b0272 0x23c405f8c628ea3 0x5cc47f48058c32 0x3c3c759873f1d12)))) (q (q (w 0x22e41dd848d007e 0x1b7c25484a317ce 0x21546f088051142 0x15ac27887510baa) (w 0x1e343cf87c50826 0x15bc80287a30f32 0x10ac63688dd0a56 0x23643658c750a62)) (w 0x13442b0800b0e46 0x7f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,42540468506033416686459156140468469813),(1,1491011),(3,7711284011698127298592),(4,571985728878533380232142659671),(5,9445872499601592754263),(6,1805979735667294212),(8,15503483006),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(18,468400752277233669),(19,8052374130474456311964522525278231),(24,98531291680769657035685929),(27,98967322140813),(28,66498188942740944856522896),(31,42041460172072023846430871808932839453),(37,36573585135079029607907335),(40,172880724408538072641524476638706929049633),(43,13825794191),(47,7932847631706153353351),(50,17614380569782094230370428678681182212),(51,1416241615948943541474871041457674421975384093),(54,1040456870329131143),(56,114362498031749),(62,11342758033),(64,936845490254913676),(65,7674638256169058181253),(74,4422080338314117699579800034803847),(79,50778463515553673404284957),(80,936835043887792261),(89,1108007568553951367),(91,3579091739248066830367),(92,292768063391268881),(106,15503909011),(127,986386185466331283),(130,67),(134,140204712976574),(138,571992890495352854),(140,906210194384828244073138995238),(141,8117549265122436989068),(145,69827377856572),(171,77380624464302782478155950),(172,633901772974168000253333356670),(173,140202833838287),(174,140752589668497),(175,15101075613),(188,10773348923201055662084),(197,810742502202318980),(198,1026915284316102788),(199,1026919682362613892),(200,1026919682631049348),(206,4464575992130506661895),(209,10847144907794660253702),(210,10847144912193109417993),(212,1044931332159897735),(220,819750800968704134),(221,1035927981531660455),(222,1035923583082487942),(223,1035927981531652230),(230,572025878461669447),(231,123158255804585),(232,85771571437601),(233,4686035993059998187599),(234,21104030009139818081447655068085469228),(235,6612318099878378303703048291762182),(236,436884902143926289),(237,232759326963664195722418372612),(245,1108003719927685303),(246,544992186539229222),(248,1153045214430617760),(249,307041168638452088749129302044),(253,563017030409134125),(256,31435318328795581733175303),(258,3800421128089568092191),(259,102266259734690),(264,468429893160902701),(267,4685896381471549480991),(269,77380661434338376915804322),(272,1148557008100139191),(276,130302598054029),(283,30239925592079),(285,1843405),(291,77380661420849018577494191),(293,11342626949),(295,274854124593148583168899940393),(308,32038895664264827462058000),(311,42540427792649014691854626156859105311),(316,77378373745326065200660625),(319,9445602263832808652945),(330,163425616602537183589726994436),(355,104465886920854),(359,1107989974220185750),(362,127557309071505),(363,441397847418920998),(369,13154877621),(370,141304224317621),(371,2028404386586195586889184733970438),(372,9224227824150620070042),(390,269902967459890680502558244892),(392,1382790499313735283148478972880297312118784006),(394,869298643609600157),(395,633901773380005391369460228258),(398,1139514621251829917),(402,74356280534697629862477956),(408,9408978992213727133853),(432,1148524020670759074),(438,105565935550637),(454,67706598221984215862132832),(456,454896551270432809),(459,262460819450183658961102848004),(461,127008694124740),(468,12282232967),(469,16711983287),(470,262474421489161483201370275844),(472,16980582583),(473,887298196832829572),(474,896305396087570564),(475,950348591616016516),(476,574474000446768720772995268740),(478,178125984538628),(480,1139538264443338957),(491,76473302716614328085455010),(492,1468220762757849094),(493,38387859321727862213976119),(501,122060220784775),(503,1035945575865442438),(513,67705417387139429208612929),(518,15369732311),(519,17114521807),(521,15053020595190753755202),(523,9445696852070775922783),(524,123160269340877),(525,1134987379641188476),(526,932334193106534532),(528,1153027620231053457),(529,986377388634980484),(530,70126220825214540153864254),(531,119860593524899),(533,436900846807654432),(541,1139534413736353968),(542,633901773084934033088443301942),(545,125906363785349),(556,950342540812025943),(559,936862535101046920),(566,4612122915974922108945),(573,1153060607593316540),(574,1153045214564942029),(579,1153045214430232721),(585,262470492332655769768214151186),(591,8560081978854747472005),(592,17614035657403322253988199937570218005),(602,7084108205846258155548),(607,896268008732377110),(611,122060220711062),(614,123709488226454),(618,4516045199375589387113358942798791589291900934),(621,554003234286264358),(630,1794203),(631,571992890495377430),(637,42540468506000472572390409009453522997),(640,262472305979671133941301526556),(644,9445746396066401747101),(657,1153060606586618013),(661,4685909893919765954589),(662,3579082731499056005151),(666,572024229798355023),(672,122407650373614628820762655),(675,262474118076966323544475885574),(684,139653010940118),(686,1071984270166769830),(692,348491351847926298145048419242007880982581),(697,1148524020133937302),(699,135252212596871),(710,436884901674221599),(712,4501496501875354517541),(716,140754468741181),(720,1049447026616762533),(721,1720413),(724,1044961022799421573),(729,139101106634816),(734,74357498236005667501957255),(738,1148544912331382946),(740,1035953266741813289),(749,1062976521021759652),(750,990849099404828708),(753,139104932921559),(754,16711999657),(759,1144051210187161700),(765,1130504121851306078),(770,1144049557564727446),(771,860240859504279581),(772,468396903785209861),(773,1148518522441482390),(778,68913457641441880141652023),(779,1639370194458083372),(780,901257829137542566309928443924),(782,1310743),(787,140752992198832),(788,77380587521204661755748393),(789,1135037413527748780),(793,1648378493358686254),(794,1648386740299874350),(803,1144045712428351662),(806,12953395366),(810,2576165633193382485854705020117024),(813,17614238560735380151424580822902341649),(814,1108003719927357575),(852,761925),(853,140754199945384),(859,97311141625888),(862,19647332235249081842548777),(868,16980582625),(874,4612235513113438691357),(879,1026941673601933480),(886,12953395363),(891,85768417058849),(896,1153061708313116862),(897,837766849014022289),(905,1107989974488637606),(910,14161453220),(911,544996034964398118),(920,1751936540138848260),(921,140203236311206),(922,1769950938648330244),(923,1787965337157812228),(924,1153027620096827559),(925,1751958533056086060),(926,1823994134176776196),(928,99516138307731),(929,887268507200053349),(931,3252501),(933,3318037),(934,544992186538844167),(935,144295842289544234200470197633010444263441),(936,9334809172561395114024),(937,3252503),(939,3318043),(940,21103644531929143198848045331077283846),(941,3252517),(944,3252519),(945,252559716987521837668862312452),(946,3350823),(947,1769972931565568044),(948,9408839382824302059682),(949,1783483730447679532),(950,1349339381350536387259751549707071001312174109),(951,1819512527466643500),(952,1842030525603495980),(954,14499618272979467206722),(955,12876304794493026664514),(956,311992928795602618697247981598),(957,4685909894469522219040),(958,68723436593188),(962,8389484636),(964,138546988802140),(965,1652879341253935148),(966,3252549),(967,1148524020133863584),(968,222656205463556),(970,127008962699430),(973,3318087),(974,2251609936497483573855380341899308),(975,14942340130748496445506),(976,1824007332880343058),(977,14610298737421724516418),(978,5172633493308538060455092182204438),(979,3318097),(980,3318109),(981,32039854998555396720312336),(982,17614096561584327188230061121174118446),(983,1026875697131954209),(984,80273342496875),(985,756685010740740136),(986,2028404386586195586886435954900998),(988,1026900988382969956),(989,1114145),(990,292763115857453076),(991,864771401797632064),(993,3285357),(995,468430992672546863),(996,1134987379439861884),(998,1652857348336697348),(999,1143994578694602878),(1002,963850593599782998),(1003,819735405523927094),(1004,1035908187637710950),(1005,1008886589873487968),(1008,619044376919349009560303075368),(1009,864744459064320029),(1014,69825297080351),(1015,1040435979809554582),(1020,864776896872185889),(1025,2515281262251981717995589676318748),(1031,1148557009711014095),(1032,810728206269186100),(1038,68916889042116798090477596),(1042,1139537711465832610),(1048,69825297096763),(1049,80273342496798),(1055,3837197511650619736100),(1059,1148555906575147164),(1061,544994935452770340),(1063,12148080787),(1065,35737282273297),(1067,9408979023550479835298),(1068,8486470663287281696936),(1070,3984965149811403989012),(1071,9408974512256620175567),(1073,9335092958717722132648),(1075,140204712927394),(1077,140754468741308),(1079,1153061707910340784),(1080,141573084853128336572722746792413682114566),(1082,3579064714899979952159),(1083,3579082729849721724959),(1085,9445872502352050094242),(1087,1148524019999588512),(1093,9408978994413287415970),(1099,140203236565190),(1106,15503990919),(1112,140752589652125),(1117,1108007568822427798),(1118,864791743903596608),(1124,4686017983609290891319),(1128,1040424433796546693),(1129,1031432077814243388),(1135,1143996777180692544),(1140,391848905400557599),(1142,3984965149812410720297),(1144,3837377668281373466665),(1145,562985691710398496),(1146,1802387),(1147,10738647175),(1148,17614238573116594006839822205619388460),(1149,495452590638030889),(1150,1134992872366907445),(1151,463926291520102436),(1152,1116972980930379896),(1153,3468384250457051414550),(1154,15369633928),(1156,15369773192),(1161,120957152002198),(1168,1744450652739608897727085804568580),(1174,1153061709319823553),(1179,14610298723676822274079),(1184,6198678032995133693992),(1186,8117378109642684268596),(1188,16980385949),(1192,292766964819165215),(1193,292766964819157021),(1194,8265105215405815439414),(1195,3800466176732373336143),(1196,626473226892776309469433274421),(1197,69827377741886),(1198,572025878461472799),(1199,779213455983091866),(1200,69825297276990),(1201,1044962120096473257),(1202,106115020243101),(1203,1148536116574019782),(1204,3837386676579804168214),(1205,572025878662799391),(1206,1071984270166614182),(1207,1153061708313116883),(1208,572017629976780822),(1209,572008833413799958),(1210,423386749323337750),(1211,2056412),(1212,77380587516764839977754720),(1213,34088551882774),(1214,391847256133115935),(1215,348491518001420827659329408096768084336705),(1216,1148539965200285846),(1217,69827377725500),(1218,38085258972469627871150124),(1219,1720453),(1220,2056325),(1221,495453140528439366),(1222,1148557007965921468),(1223,2097401),(1224,9408979023550479769762),(1225,13540387581146570522690),(1226,106113677393950),(1227,140752589668572),(1228,140204712886460),(1230,139103321890984),(1231,2040039),(1232,9408852909568585900192),(1233,4464548966684452061216),(1234,140204713124072),(1235,17181909161),(1236,16980435173),(1237,127008023134358),(1238,69826371108947),(1239,15101214925),(1241,1228933),(1242,572024229194113079),(1243,348491185187354209467999529310649410633815),(1244,8486529217774857560160),(1245,106113676853276),(1246,88521222651934),(1247,675614715191476252),(1248,9261116804849248575650),(1249,16577429685),(1250,1148557009912447198),(1251,1153027620096778400),(1252,140752589652128),(1253,30240126828564),(1254,16712007863),(1255,16711606441),(1256,140754468380829),(1257,262470492037476332793191841836),(1258,17181909207),(1259,8412287321841152483393),(1260,17181909175),(1261,12617949331),(1262,16712122537),(1263,1153027620231151785),(1264,968383332164452484),(1265,77380587521253044764262455),(1267,1802455),(1268,1148522370866495638),(1269,108864805601361),(1270,104465886945415),(1271,1026920232789541001),(1272,32040371606481295364235305),(1273,16980263069),(1274,12617965749),(1275,127557107761288),(1276,105015844151461),(1277,1040432130579267720),(1278,1679517),(1279,8523220013705227059332),(1281,855784546259771542),(1282,1148522920622260386),(1283,810736450055700532),(1284,963858837386477632),(1285,88521222914112),(1286,88521222914078),(1287,15570641059),(1288,178128199131145),(1289,123705595445384),(1290,69825498669118),(1291,116010759012502),(1292,1802459),(1293,5192923328134278620045834900545590),(1294,141304223498304),(1295,17114800321),(1296,135252682399907),(1297,1144045712428294318),(1298,9224371956933029240979),(1299,1153027620230996128),(1300,1144036915664306382),(1302,12953297032),(1303,83021986971678),(1304,14429905059),(1305,139100503318685),(1306,1143997327339405366),(1307,4464548966684451979286),(1308,106114214838408),(1309,1153060605781213341),(1310,563017029805056029),(1311,563017030140600349),(1312,32989040254996),(1313,563017030140657693),(1314,10738647185),(1315,121508719468666),(1316,127558449922184),(1317,571992890495352870),(1318,292766964819296287),(1319,4611978782643293773853),(1320,127558718603428),(1321,463926290647785513),(1322,15570935944),(1323,34088551882790),(1324,562979093835186205),(1325,68725651243059),(1326,274854729019115366590001463342),(1327,572008834085085206),(1328,38387195238940657437827113),(1329,118210252169382),(1330,571992890025443359),(1331,572010483352469535),(1332,9445881522749001547998),(1333,32039854985043497856811012),(1334,1139514621721690274),(1335,572025878662881309),(1336,32989040255012),(1337,554002134774620196),(1338,12282405028),(1339,4706090994732311221522141970620466),(1340,12148162621),(1341,9224480046622017282231),(1343,571992889958408224),(1344,3837377660034230853670),(1345,1906764406486300206880952441421828),(1346,571992890495377446),(1347,15503909047),(1348,9445602261083559821469),(1349,77380034150470326601253037),(1350,1153052362061512877),(1351,77380550686333686760734924),(1352,1148555905367113890),(1353,562985691106377760),(1355,77380550686333686760472748),(1356,140204712960220),(1357,563017029805252677),(1358,1117012568181407864),(1359,103366375415972),(1360,77077581330114941900103842),(1361,14429905032),(1362,468430989786751023),(1363,4612172464368527114300),(1364,869298644079460514),(1365,851279847053607069),(1366,1157565308946088000),(1367,16711139452),(1368,12148162733),(1369,797212457570738214),(1370,139103590326441),(1372,574474000446755190729370959959),(1373,391848905400434719),(1374,9445881522749001547966),(1375,38387896237737305700835372),(1376,30240126844950),(1377,3247018808627060588566),(1378,1044962122512277637),(1379,563000534983155732),(1380,572025878662783005),(1381,1157563659410440256),(1382,9371909852130196578344),(1384,8523260544995784310824),(1385,1157562005512503348),(1386,8523395679379461947524),(1387,292764215905927199),(1389,3579082729849721446429),(1390,135254830145686),(1391,454892702778236933),(1392,1384608),(1393,292766963879641105),(1394,553994437119369286),(1395,6641399892414101381172),(1396,9298023809293577765020),(1397,8117035822322813411369),(1398,67703646360091815297081385),(1399,1761476),(1400,572024228724351007),(1402,144296838723723621971026709771024144056324),(1403,1153052362061488304),(1404,125355601207437),(1405,2150128559605231334346751075393563),(1406,38387232159450402621153321),(1407,9076811512392852299974),(1408,34088820334630),(1409,127008694296791),(1410,118210789040275),(1411,74961592138865116760277112),(1412,9408965501208202059959),(1414,8117414164280978440349),(1415,314470321470415540720478142508),(1416,1004372540053184550),(1417,16712122599),(1418,887309742778802308),(1420,99517749002373),(1421,572025877991710751),(1422,1148557008704381135),(1423,1153045214430601376),(1424,1153060607928934560),(1425,1153060609605869629),(1426,1153061707440578720),(1427,1153045214095073440),(1428,74357424264358147099336872),(1429,1310853),(1430,9076870067985174544455),(1431,4990044759106894469245882782638142),(1432,1605725),(1433,17181909223),(1434,9445602264932722991264),(1435,9445602263833748193440),(1436,1040435979809603759),(1437,896273507364388902),(1438,77380587377132908953485472),(1439,1148524020133937318),(1440,1153061709118496958),(1441,1121500773102297238),(1442,1153060609606852796),(1443,32947139744644019507281964),(1444,9076843046387410083975),(1445,292768063793995808),(1446,463901001746030614),(1447,1876115),(1448,77380661366797577248817318),(1449,124807187701924),(1450,15235195044),(1451,8781690634858913120422),(1452,127558852305022),(1454,1876183),(1455,8301904128514842706080),(1456,2990417),(1457,9372053980518184034454),(1458,5192928283519737485389627550613638),(1459,9298023808193663434908),(1460,125906229543045),(1461,1108016912255041711),(1462,31133308239327158300123167),(1463,1107986125795221654),(1464,495453140528439334),(1465,1044962121102721159),(1466,117659959222405),(1467,141302345474184),(1468,140203236565158),(1470,612542881945321560),(1471,1148524020133961878),(1472,42540468506034024876039159441779867784),(1473,9408947493955041632418),(1474,9408979012556504391863),(1475,127008694124680),(1476,1482915),(1477,16980386002),(1478,1139516821281816738),(1479,1135011022027219100),(1480,9445881518900173586611),(1481,14093983877),(1482,69827377872958),(1483,9445881521098123124919),(1484,572025877991792671),(1485,9297978754048064987190),(1486,77380661294713593186762816),(1487,963869838073323654),(1488,572025877991768095),(1489,140204444549335),(1490,16712007895),(1491,2040033),(1492,4612122919274195181597),(1493,1116993323036344440),(1494,391847256133091359),(1495,391848905400533023),(1496,8560329705973257527465),(1497,9298190443029546213532),(1498,1148541615004549255),(1499,1153061709319733421),(1500,9445872497403442348194),(1501,572004985123282975),(1502,1044935730206638215),(1503,1144032512986611838),(1504,116011228913830),(1505,9408663734191759048854),(1506,571992890830749727),(1507,292763116058705949),(1508,114362498228360),(1509,15101116585),(1510,4685765757837211066397),(1511,17282012711237326575327518455906025508),(1512,9445881513402145570985),(1513,563009333223759925),(1514,1144014365272825887),(1515,8560113498003617153156),(1516,9445804952208077619345),(1517,100617462030469),(1518,810733703222796349),(1519,63777589254200074196631684),(1520,1153045214564942031),(1521,9371972902526926135401),(1522,950367834143244420),(1523,120957151789188),(1524,824251100920053800),(1525,562985691240456221),(1526,824257697989820468),(1527,292764215905869853),(1528,633902377658542324192136994978),(1529,1157564204535513140),(1530,9445881489758954578080),(1531,9408979025753060155596),(1532,4612172464368527310884),(1533,743151119899574340),(1534,2150190453584585897409895756611588),(1535,9445881522749001416894),(1536,47832447107091),(1537,12617998517),(1539,15101075592),(1540,9297839136966555172918),(1541,47832917008403),(1542,77078171589914098054824056),(1543,1108016365720846502),(1544,122106193731488467680346156),(1545,3837386691973973729321),(1546,3837386693623241170985),(1547,140202162667727),(1548,16980263117),(1549,981897982156210240),(1550,69822679752751),(1551,391843407506776071),(1552,1144034165945630846),(1553,9408852893623519715490),(1554,9445872482560035324066),(1555,4464548966684452077590),(1556,16912310332),(1557,68725651243067),(1558,68725651234845),(1559,9408947485158948569250),(1560,69827176046639),(1561,69825296998447),(1562,1148557009039663292),(1563,37480722203628425615786028),(1564,37480722203630075017445425),(1565,110621398517228527652814894),(1566,15503966423),(1567,8523702366),(1569,122060220588182),(1570,1148557009711120606),(1571,58830852235300),(1572,38387232159441056772317225),(1573,30239858483222),(1574,247725470584791078),(1575,139652338819167),(1576,1761485),(1577,68725651284027),(1578,119989097627488584571437060),(1579,127008492937366),(1580,468430992672219143),(1581,31435871794158843363450912),(1582,486445391383175204),(1583,31435871780665638412476448),(1584,139101174423733),(1586,9445881511203122577584),(1587,486445941273698372),(1589,468429892825489444),(1590,141295566217280),(1591,815249400767201437),(1593,69825297129531),(1594,141295700901952),(1595,1153061707843354814),(1596,1071986469256954001),(1597,119687567144360528807575596),(1598,12617949344),(1599,1143967638042107934),(1600,572005537026596895),(1601,103908211408928),(1602,4686022487208985485344),(1603,572025876515348512),(1604,108312969494662),(1605,562985691508899871),(1606,9335119979764321132676),(1607,77077322904565522776735904),(1608,563017029805154349),(1609,1148555359436914878),(1610,572025878662856735),(1611,122604070346814),(1612,14765711556),(1613,262463237855265752723526688774),(1614,64985297399504620505980966),(1615,106115355779234),(1616,9408965512753543913662),(1617,118203875909655),(1618,869294795519344656),(1619,8264965586775809491040),(1621,1135030266031128732),(1622,1148544911525945506),(1623,1153061709319471277),(1624,8523265057398753345686),(1625,631425590922509368908993396908),(1626,8043748802220791185540),(1627,33551602663459632861003820),(1628,1139516820879065248),(1629,1148553160413692070),(1630,14905446628855839596585),(1631,1044962122311065775),(1633,981902380337037398),(1634,16980025501),(1635,7895778489426351145015),(1637,562985691509088288),(1638,9408947493957323702462),(1639,118211594346631),(1640,572025878461554743),(1641,69826371084375),(1642,21103644601263457654040081686669410348),(1643,77380587633858430155210914),(1644,468430992873914404),(1645,106115154485405),(1646,463926292258414633),(1647,2576128491667288936085707345477676),(1648,1720525),(1649,16846201052),(1650,1044962121573073032),(1651,127008023117960),(1652,136354073288824),(1655,4685909894469521760285),(1656,2576128490155799620174094440783916),(1657,37782953690066077199343648),(1658,1108013067185807526),(1659,995348850271780896),(1660,9408979010355669123247),(1661,463926291654434857),(1662,4612122919274195189789),(1663,106113677393948),(1664,9408852910117267865652),(1665,1139510223205376162),(1666,1008928926910300366),(1667,16845807780),(1668,14905446628856175190060),(1669,70126220933327874010955926),(1670,562985691710226461),(1671,4611978782641884487709),(1673,1761413),(1674,1044949476517675141),(1675,1044949476047986823),(1676,4685936917165052977193),(1677,1144037465621504209),(1678,15436906723),(1679,127557309087877),(1680,3837377666631099293704),(1681,2040054),(1682,2040023),(1683,12953493673),(1684,15638126791),(1685,1076417492459233318),(1686,17181909238),(1687,122060220588167),(1688,1040435979809603750),(1689,69827377872990),(1690,9445881521099197178046),(1691,77379960363500629839708356),(1692,9445881521099733713071),(1693,140754603188429),(1694,140200685887542),(1695,17114800297),(1696,17114800360),(1697,77380587521253041945108521),(1698,91813382119474),(1699,292764215704543254),(1700,1468220762757849127),(1701,463906499438460975),(1702,463901001544548359),(1703,468430992672694351),(1704,292766964148076561),(1705,631423775725760307822977163426),(1706,140202431144134),(1707,819750800968704151),(1708,1148553160413692102),(1709,1153045212618539184),(1710,68725651431484),(1711,563017030878896181),(1712,1139510222063583262),(1713,108313439436965),(1714,16712007873),(1715,2040001),(1716,1035950524204638342),(1717,756685010942066728),(1718,136904768397476),(1719,981897982156128310),(1720,1135026966690889852),(1721,1139548160517742812),(1722,16980385988),(1723,1153060609606852828),(1724,1035947774888738918),(1725,14429905056),(1727,2039991),(1728,15101100201),(1730,9297915703655429546024),(1731,7932856639454627004456),(1732,1067410293070250052),(1733,1108007568553951415),(1734,887301495367712808),(1735,4686035998007867203613),(1736,626455997522892332621903347847),(1737,995408230879887496),(1738,10738606213),(1739,16980582646),(1740,118209782030471),(1741,950348591616041092),(1742,16712122597),(1743,1153051262548844593),(1744,14429520007),(1745,1310855),(1746,1026920232789540996),(1747,1044961022799421613),(1748,3579064714900986667039),(1749,7010586998011977678982),(1750,135254360244374),(1751,120957823156389),(1752,127556637491333),(1753,633901772310026670653863960738),(1754,74357424264358147300638888),(1755,140204712665245),(1756,139650796011693),(1757,9408911461862038323398),(1758,8486529194685113376822),(1759,15369732306),(1760,436884902144081951),(1761,1035925232349929606),(1762,69520245214845237038596230),(1763,1153060608667295932),(1764,1153051262550024368),(1765,572010483352567839),(1766,4612122917624928198688),(1767,563000535318634528),(1768,140752589668512),(1769,572025879535558743),(1770,14765670533),(1771,981897982156111924),(1772,108314513285254),(1773,1153061707239112879),(1774,571992890360979485),(1775,562980193548083220),(1776,1802373),(1777,9224412492627606724791),(1778,16711950505),(1779,9445881489758484709533),(1780,1843419),(1781,1144037465621504206),(1782,125909249401001),(1783,135255434215631),(1784,1148545463832297679),(1786,1153061709118496990),(1788,1153061707440578750),(1789,71335183677961894102401192),(1790,15369773189),(1791,572025878327336989),(1792,119859452280987),(1793,1044962122244219013),(1794,3579082729849721454623),(1795,463926291520200745),(1796,12953297046),(1797,981890832444645522),(1798,1040449725517054102),(1799,1876178),(1800,125905088258108),(1801,96218610172040),(1802,1384598),(1803,9408956494009484279928),(1804,1148524020133838998),(1807,79171347292193),(1808,1044962121572974728),(1809,1139548160517439645),(1810,562985691106394148),(1811,139103322169477),(1813,16979828869),(1814,9335065900283432321156),(1815,15369781412),(1816,1108003719927685270),(1817,15503909014),(1818,2072825),(1819,292768064196575261),(1820,2089209),(1821,5192923325111779635089324549021749),(1822,17613609726801645310645872814238875652),(1823,292763116192899092),(1824,129757943210210),(1825,4685936901221664596009),(1826,4686035998007800373303),(1827,16980304077),(1828,16980304029),(1829,1876188),(1830,1153060607593439420),(1831,725132872629583960),(1832,6752323552333600653343),(1833,127557309071529),(1834,571992890830938160),(1835,118209647952019),(1836,1126035160598937763),(1837,1153060607928950953),(1838,9445804952206936891567),(1839,1148557009039925468),(1840,1153061706366836926),(1841,262463237744553761983627837444),(1842,1044962121103302852),(1843,83017289097266),(1844,1153045214430601409),(1845,1153051262549876912),(1846,15369691343),(1847,1040432131183288470),(1848,1108001519562055830),(1849,2072805),(1850,436884902144081949),(1851,1044962121103302792),(1852,2398315442904628437009),(1853,4464548966684787662880),(1854,1144037465621381325),(1855,563017029805056045),(1856,981897982156013608),(1857,13221757061),(1858,563000534513369133),(1859,3247018815224130453511),(1862,42540468506038256190293872179255083170),(1863,8781695141205171814550),(1864,8412679160296561352741),(1865,15101214877),(1866,67623992074276),(1867,15101255837),(1868,74356059200793093166407842),(1869,1108003719927611575),(1870,121504558719036),(1871,292768064666329117),(1872,562985691710218269),(1873,15101075625),(1874,127555161366692),(1875,110016824841387825380556841),(1876,9371756706103030153236),(1877,136905774579814),(1878,1008926177124515936),(1879,2150150844642001512495151921020932),(1880,4612122919274195460125),(1881,4686017983609291030598),(1882,122060220588179),(1883,454892702778335252),(1884,20771682440423528494610438377968091180),(1885,71637415128336662732808358),(1886,1153060608667254963),(1887,1067474069577007261),(1888,1108003718585311410),(1889,118211661512887),(1890,14899929271),(1891,119687567288493311217205314),(1892,1648378493358686257),(1893,633902378433319108630298624204),(1894,16616688747296235092697038377055305734),(1895,1114135),(1896,14905446628856040955950),(1897,14429610120),(1898,6198808639032118452264),(1899,15100879005),(1900,1026921332502495364),(1901,9371909829592087273534),(1902,563000534983155748),(1903,572025878663061566),(1904,88517128732700),(1905,88512699531280),(1906,11342708881),(1907,1153051262079860905),(1908,262474118076930293647676858374),(1909,32040297760945562395926534),(1910,1108003718115508390),(1911,463904850171043881),(1912,12282232979),(1913,4464575966839121977352),(1914,21104030036374498170841165133007650847),(1915,17181909221),(1916,69827377856604),(1917,74357424264358147099312296),(1918,15101075589),(1919,105007723020320),(1920,135804988334248),(1921,1139548160517185597),(1922,571983612631092202128739598423),(1923,14905541226988472623148),(1924,609136625549358421578226122914),(1925,549493036447842323),(1926,76473118204133745485955208),(1927,423386749323370515),(1928,123705863176220),(1929,1013431975908999325),(1930,118209782218888),(1931,292768064666312721),(1932,77380661420849020725223623),(1933,633902378359595182179548192902),(1935,572008833883758630),(1936,1384481),(1937,108864805871752),(1938,139103053660188),(1940,4612109407376003186714),(1941,15369732315),(1942,633901772937211455111175077975),(1943,454899300049502253),(1944,127005875314835),(1945,869299743725289634),(1946,1040432131384615062),(1947,633902378470293655521213210786),(1948,10847144917140509089798),(1949,10847144930335655264275),(1950,1040435979809603753),(1951,633894821650741259777816928425),(1952,5192925808546463982317539406045237),(1953,6198678001657240158240),(1954,490925348289396781),(1955,906210496653136089734894305340),(1956,1013416031312691357),(1957,572024227247915055),(1958,1013422629388877957),(1959,2251617368972795316747496375877660),(1960,77076068480927015890100386),(1961,7084410011351044702364),(1962,1824030971037630470),(1963,77078171598925696362324088),(1964,1139534415548121233),(1966,139103590228131),(1967,1035937327917416615),(1968,16980582569),(1969,4464566955791106752548),(1970,99517480640669),(1971,172884213794315999365151217887529065201710),(1972,572024227046481959),(1973,9335065932723052249140),(1974,8560325195776425787526),(1975,571987392802971689),(1976,101553347880813606199631905),(1977,1035927981732978822),(1978,70126183859670450447646854),(1979,20937491027505779936238007667455672342),(1980,1153051262549860528),(1981,9445602257236074447005),(1982,127555161366691),(1983,17614360195764928077432756408097587204),(1984,1116992771199787031),(1986,486445391383273513),(1990,626469296997824359143196500009),(1991,9445872497404247654562),(1992,9445881522749001294014),(1993,5192905994554511962466671706652840),(1994,15503843494),(1995,77380587516765389733568608),(1996,1076487319165960318),(1997,680095226685743186),(1998,10738647173),(1999,9408979015856448610466),(2000,136349240860792),(2001,8412724196295184293984),(2002,9445872497402972487837),(2003,8412526037911579992116),(2004,1040437629076996243),(2005,633901773232363874337931690014),(2006,9445881522747994546338),(2007,1071984270166843558),(2008,1139533865859792992),(2011,9445795937860856701104),(2012,9408979015856448528546),(2013,1153051262549614759),(2014,981899631423553588),(2015,9445795942808659026095),(2016,571992890830938144),(2017,574473998380409084658464571447),(2018,1044962120431427623),(2019,3579091737048439324689),(2020,2150098845719558045365482201071620),(2021,2576128490155799620174094575067180),(2025,270245118056177705),(2026,1153049061848645807),(2027,31435871780661240298520599),(2028,127557309087879),(2029,123709689569413),(2030,1139537164662259776),(2031,5192928284428202778055268920377397),(2032,8264961069979492089943),(2033,1035953269896061033),(2034,8486511172590022500448),(2036,9371981909726180876393),(2037,124807321936022),(2038,9371981942711529709673),(2039,8486529193585601749044),(2040,16980385952),(2041,8523283071797061501060),(2042,1035953269560516713),(2043,11342733417),(2044,1153060608063275196),(2045,1153060608667255003),(2046,1139532215585407016),(2047,16979828883),(2048,9445881522746383933623),(2049,141304223744030),(2050,314473343563594647257966305312),(2051,314473343563621669405888995360),(2052,1157564203729944616),(2053,1157564207488548960),(2054,141304223744096),(2055,15504023716),(2056,67405252188283597323616392),(2057,1139547059999326328),(2058,1139548711078707320),(2059,1802323),(2061,572007736318550042),(2062,454896551404675113),(2064,139103322210509),(2065,32989308690452),(2066,571983612630984097595338186774),(2067,9150125540348340396085),(2068,1116962534629826615),(2069,1859804),(2070,77380587377129060528570528),(2072,17614035657403322253988199937570127876),(2073,1139532215585505332),(2074,423388398658183190),(2075,126112335646474244),(2077,122406174444905658178387972),(2078,292768063861022749),(2079,572004985794387999),(2081,42540427859489313041251282483015032885),(2084,633902075611559374769184178350),(2085,564568365877355888284281569333),(2087,127557241979016),(2089,16980385985),(2090,68917036791716924556648544),(2091,144296839433669864773165352837227412168722),(2092,22972136493605244360753158),(2093,16980336836),(2094,3468384250458058186783),(2095,17614339905927684190041041413173665798),(2096,7268503610982702424105),(2097,65894242622850078675615876),(2100,127008761307319),(2101,9445881521098727366875),(2102,76472860107356446754357382),(2107,3837386693622234521641),(2111,348491518001425771257208219946604875669568)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2724523 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x844425866d1875 0xc3c0f4816d042a 0xfc41881130c32 0x1e7c3bf87c50fa2) (w 0x10ac2b5856f200a 0x14c446e8c6d0a56 0x1d442ea86cb18ea 0x1584005872311b2)) (q (w 0x2c39187e309a2 0x23c425a403f8ac2 0x12a44de83bb042e 0x215446c86cb1226) (w 0x7a640685210a62 0x1a147ec86531c45 0x37847ff89f30f7e 0xf4406281e905d6))) (q (q (w 0x200c2478eb30972 0x15ac2b78469200a 0x14c446e8c6d0856 0x1d442ea86cb18ea) (w 0x203429084d111b2 0x15840058723007e 0x12d4640882e83d3 0x1ddc281430f8d96)) (q (w 0x12e40628912896b 0x4b418781710bba 0xfc406852103d2 0x1b2c63a853110aa) (w 0x1c8c46c87510baa 0xfe26885610016 0x7a625184591225 0x5c41c8905911e1)))) (q (q (q (w 0x11662689006861f 0x177c5f383e71fb1 0x13c43b6893d1bc2 0x268c2348e7b09ea) (w 0x22044a38105027e 0x1cfe80b84b68a57 0x13c44d1852b088e 0x14ae268813f1cf6)) (q (w 0x30fc639845900cd 0x19e268813f0856 0x158400587090a55 0x1d4401f810500ce) (w 0x72c021887080cf 0x14ae0b886191502 0x39ec2b381410f55 0x134401f86cb096a))) (q (q (w 0x211230cc067020a 0x3c0c1c3476d9b52 0x1ffc7ec82650ca6 0x4b40a183b70d0a) (w 0x7a46f08fff13e6 0x2204290876d08d2 0x12dc1e887091046 0x6923bbc4d1091e)) (q (w 0x34843e981c50eca 0x26d455f863302da 0x2c40b98294834b 0x16242da8679038a) (w 0xde41bb8051034a 0x26d425c84b70092 0x93c26a40518692 0x175432a8ed106ea))))) (q (q (q (q (w 0x13444d18e7b0692 0x20ac6b0881c8163 0x14473d84f10162 0x28546698af1136a) (w 0x1243bb8c730d72 0x186424784b70972 0x175401f85610016 0x19c08284d10ea2)) (q (w 0x2c661f894680a3 0x69621581392005 0x5b43368589157d 0x31ac2178593049f) (w 0x93c2cd42958866 0x159c21684290b26 0xfc02881a5052a 0x1c2405887510baa))) (q (q (w 0x14626885610016 0x11ac3ff814303d1 0x208c44085210eda 0x28cc42881e8834b) (w 0xf6c295881d1056 0x1edc3d487c3197a 0x1b2c2b384f10a06 0x102c05887510baa)) (q (w 0x4e40968c730822 0x2c38481a508b2 0x134402880670ac2 0x26b475941e9807e) (w 0x6940f484470896 0x1584005870900a2 0x14603384d1007e 0x2c2558709189d)))) (q (q (q (w 0x159a028c0510ac2 0x1952033ce7b1ee2 0xb920d2c13f05f6 0x6944558ed9078e) (w 0x1d4426883db1186 0x1c24499892b007e 0x69602885610016 0x39ec25a84d713ad)) (q (w 0x24ac01f86cb08b2 0x1c24499853111de 0x1440d285610016 0x696028803f0f5e) (w 0x7a617f825f070d 0x14c40d287af0855 0x2c26887091266 0xfe028803f0ac2))) (q (q (w 0x146377823d0c65 0x3baa0d2c66f12c2 0x93e25b84b90092 0xfa14ac1451225) (w 0x1c8c005403f9ce6 0x14a427a8e7a86eb 0x19a431d8f8e86ef 0x15bc2b5846909e2)) (q (w 0x134400043798e46 0x3d02000c72306e6 0x1c8c00084d10ad2 0x43c5204001807e) (w 0x69c32641118222 0x9bc59e882c8823 0x742137c12d06e6 0x9be096826f04fe)))))) (q (q (q (q (q (w 0x9fe26884fb11c9 0x17dc6f081a917cd 0x20ac4138bb900fe 0x101c1e8873e896b) (w 0x11a401f807f0bee 0x13442b584f10ade 0x31d443a884489af 0xfa27dc6cb0e12)) (q (w 0x135e26b812d15c2 0x2114416869d1d19 0x14847d24503904e 0x20b4281880106d6) (w 0x140a295c709104e 0x3c2281c8450e12 0x166e2548569962a 0xa0451d872304dd))) (q (q (w 0xf14729426f8e46 0x73c46c45b58bda 0x18ce0658c548c33 0x340a32ac1cf1055) (w 0xe1a35cc82b104e 0x13c417585711b3e 0x1afc54c8709168a 0xcec3b3473f8c36)) (q (w 0x20b4110882e8ea3 0x1ae414b8cf88ecb 0x1cfa35cc82d1056 0x147460d476d8bda) (w 0x37d4000827e8eef 0x39da3bfc6bf0e12 0x149c3bf479988ea 0xf023d4c4d70a62)))) (q (q (q (w 0x195441743c18d12 0x14cc01f85610f52 0x3bfc20b465589ae 0x1c244cc84a305d6) (w 0x15c427884178956 0x1ea626b84d10caa 0x20042c98c39178d 0x102429085890776)) (q (w 0x37d42fb84171076 0x149c08286cb0e12 0x1fc35f85290a5e 0x11a401f84d70a66) (w 0x14cc32a88390f52 0x195401f876d09ae 0x24c419441789a2 0x29c2908fff1f4a))) (q (q (w 0x1fc14184890106 0x4b44138e1f1002 0x14cc3848083827e 0x195426b8417007e) (w 0x1fc2fb8b808127 0xdcc38488271056 0x135c2998527007e 0x12ac62780930caa)) (q (w 0xce471b409389ae 0x158425585030a56 0x1d9415083730a62 0x135c29385330126) (w 0x149c01f8f210d72 0x313c04984d70a66 0x29b2049c4ab09ae 0x1a7414b832d1aa6))))) (q (q (q (q (w 0x105e299882c865b 0x41fa26bc5f114a1 0x1c24281c6e909a2 0x445b452b8b5e) (w 0x134410b40018b5e 0x10141268f5e8cab 0x286c1e2807f1472 0x1c8c2d785cd1b7a)) (q (w 0x3eec51c424d8502 0x3eac30d8b8d00fe 0xfc12686551072 0x1c8c04985cf0b9a) (w 0xfc04985cd141e 0x173c2d9852b0002 0x14ac000424d8126 0x22e43bf88e48003))) (q (q (w 0x149c29880011142 0x24b42814001849a 0x85c49e424d8e1a 0x313c1bc88c51076) (w 0x134425582811efa 0x93401f80930b9a 0x1c2413f43798002 0xf44759427f8dd2)) (q (w 0x1fc3e88407034a 0x15ac215846909aa 0x14c422c804b0ade 0x22e4145827f11ca) (w 0x41bc88dd1142 0x24c2e6803f09a2 0xb9c1c340018006 0xbac1458f0f0096)))) (q (q (q (w 0x13c454c89991b7a 0x173c2d780031cf6 0x173c41c41a589a2 0x13440d285330e7e) (w 0x24c2e6803f0382 0x3ef42da41a58002 0x6947f789450a16 0x16bc374803f0d96)) (q (w 0x1c2469d80930b9e 0xb9e43a883a834b 0xde600084d1118a 0xe1412b80070cd1) (w 0x4346fa83390a4e 0x173438483790c6e 0x1e35f80010126 0xde621c84350b49))) (q (q (w 0x36f2003c1a5000d 0x16bc2688fed07b6 0x1c04980011ce6 0x23141ed893c834b) (w 0x29dc422443589a2 0x24c2e6828b10ea 0x28646b7445989a2 0x102420383bf07be)) (q (w 0x15bc73d846909e2 0x1164467853100fe 0x24c2e6803f086a 0x426881a5000e) (w 0x22b41a28fc2886b 0x134421a889f116e 0x1c00080930b9a 0x2ad430c4001834a))))))) (q (q (q (q (q (q (w 0x9b47ea8556800f 0x25fc6818b810a16 0x1344255886900fe 0x173c00383730b9a) (w 0x1c242b0803f0126 0x1c30a8932800f 0xfc2688ab51186 0x1e00080930b9e)) (q (w 0x20920d2c1cf11b5 0x15840d28435941e 0x404985cd007e 0x134417341a5800e) (w 0x173401f843505cf 0x69400380010126 0x69421a88c4834b 0x404985cd007e))) (q (q (w 0x40b43264001800e 0x2362003c2810e46 0x1c0d2c8db0b9e 0x1166049803f1fea) (w 0x306482d84731835 0xf147ae85b5000e 0x17341e285a50d12 0x4b422c861b0126)) (q (w 0x1a22cc001007e 0x85c4174007941e 0x228413f88e50a62 0x173401f84d1000e) (w 0x1e000812d0126 0x24c00385cd0869 0x22e2003c459007e 0xfc003885104de)))) (q (q (q (w 0x13ec04140078002 0x4e401f84d107b6 0x40038139105a 0x6c1e08c188003) (w 0x416c202845507de 0x1e1e2807f0b6a 0xf5c6d986470cc5 0x1c8c12681a7171a)) (q (w 0x69403f8a390502 0xfc04985cd1fea 0xfc25580070002 0x1dda041c0930b9a) (w 0x1efc6448de120b6 0x3e5432689fb00da 0x1734798807f086a 0x40418093035e))) (q (q (w 0x3fcc2d24217807e 0x186c2c58ac51eba 0xfc0418217049b 0x20e00080930b9a) (w 0x12ac1c083391d19 0x85e384869d06e6 0x3f7c371863d1e49 0x1c2410b82eb05f6)) (q (w 0x85e1b982b70d7e 0x13c4137cde10b35 0x85c7f685311cf6 0x3fd404185611fde) (w 0x40498f2100fe 0xfc03f8f0d007e 0x24c7fa80010b9a 0x17342558006842f))))) (q (q (q (q (w 0x85e01f82170126 0x3784570852102a9 0x3fdc036807d0772 0x24c2e685611e62) (w 0x85c0d7808306e6 0xee2041c03f0002 0x17347988ff701ba 0xf061fa84a484ff)) (q (w 0x20c5ed827f1e69 0xfc00082170126 0x173401f8217049a 0x2362000c0010126) (w 0x414c50388870c52 0x22a201fca1d1fe2 0x223c460891b13e2 0x3c7a041c91f123a))) (q (q (w 0x2fbc414409386ae 0x20e210bc883100e 0x1c84314828b175e 0x22b4102882a849b) (w 0x227a102c217049a 0x1c8444288c30c52 0x85c4a48204842f 0x20e7f180010106)) (q (w 0x2304102cafd2019 0x448e800b111e 0x40058a1d1fc6 0x20bc0cd8092842f) (w 0x3f7444388b91a86 0x144c4cb852720a6 0x278a049c2170e42 0x9361b987211f82)))) (q (q (q (w 0x93421e8bc51059 0x1c84096886b05d6 0x24c04185131392 0x2872041c2170e42) (w 0x223c7f288c1040a 0x24e000891d0016 0x24c2898ce31ae5 0x1bc2041c0830c36)) (q (w 0x1ac439d83490c62 0x20547538e230f82 0xbac17d82ed05f2 0x3e3462e8431061e) (w 0x16240b88e07033a 0x24e000891f0d96 0x22a40498e731235 0x2c50e900d111e))) (q (q (w 0x2ac46b140938002 0x24c14b82b105ca 0x448e800b1fca 0x38ec4cc40838106) (w 0x18a43fa4093913a 0xfa102c7210fce 0xfe04180011fc6 0x186c1e285eb1a6d)) (q (w 0x85c4ce803e842f 0x12ac0418721090a 0x1c842898092807f 0x410c7a140939106) (w 0x44418093025a 0x24e28987211392 0x8141328599070d 0x24c0968721029e)))))) (q (q (q (q (q (w 0x24e28987211392 0x24a102c5132041 0x85c7f1803f133a 0x12ac0418721090a) (w 0x102402983fe807f 0x28747cb89788107 0xfc049c00111ae 0x116c4338a28842f)) (q (w 0x414c42a89971796 0x450e85130956 0x249a10bc217007e 0x2304126c8371902) (w 0xf5e81f883684ff 0x1fc13743db8002 0x100c70a426f90ca 0x2f9a21ac0010807))) (q (q (w 0x6a47098fb10302 0x9b42fb807f1faa 0x398a21ec8651a06 0x3b847978adf18e6) (w 0x302c06284b101da 0x2eec145819f0342 0x247c1a28a8509de 0x10241e385688343)) (q (w 0x9bc22ccfb108e6 0x1fc45481a11182 0x3cb421a843d0bee 0x448d886506e6) (w 0x10d4201900c886b 0x2fec70944038002 0x22a41728d030776 0x40342c488650342)))) (q (q (q (w 0x11620d0c07f0002 0x684460826f10ca 0x10d420185f700fe 0x3a7a0d0c0011236) (w 0x4140d0426f85f6 0x44dc803f042e 0x1cf43198d4c8343 0x100e19d8d090ed6)) (q (w 0x10d63908e5b136d 0x10f63908e5b02b1 0x396c4138159136d 0x1c841b983450686) (w 0x10d621e843482b3 0x396c5e583ef0032 0x10f6390803f0956 0x116609690430701))) (q (q (w 0x10f422c903f0969 0x43908ff102b2 0x85c2898373007e 0x1a7472c41598342) (w 0x214444086bf1a76 0x10f63908e5b086a 0x11664cb8d691795 0x2f2c22c83e11451)) (q (w 0x11663908513132e 0x10f4374803f0956 0x68410b8373007e 0x11fc00a415982b2) (w 0x17c400341a188e6 0x56401f84ab000f 0x247421a803e82b3 0xdcc0ac886d0002))))) (q (q (q (q (w 0x1ba422c4217842e 0xfc000891d042e 0xfc00381590956 0x23d43ed40078956) (w 0x41ba88d6807f 0xd7c17440938126 0x4805800a82b3 0x85e03d87988017)) (q (w 0x404983d70015 0xeec2398e6485d3 0x246c82588f11f62 0x6a1bac5df111e) (w 0x125c1db83bf1bde 0x3ffc2548de10d12 0xbec40a852113e6 0x24c43288a906ea))) (q (q (w 0x417488c10d42 0x4c47284375800e 0x28cc41b8815086b 0x417488c106ea) (w 0x3cb2005c00b0126 0x2c000809306e6 0xba600089270e12 0x378420283df1f61)) (q (w 0x27ec03683b91912 0x1fc2f388651e62 0x1b41eb88c080db 0x2c049800705d2) (w 0xa2453c406d8002 0x20dc174cbaf12a6 0xdd603680930002 0xcb41568f511a61)))) (q (q (q (w 0xdd446081af052e 0x44328007124e 0x20da005c06d0016 0x2c1ed88c1086a) (w 0x2e03680010126 0x1b40058cc51029 0x192c7fd400b8002 0x101c2ae8ead0ca2)) (q (w 0xfc1f381b113ee 0x415403f8fb11bc2 0x40058fa30b9a 0x2fdc2af4001800e) (w 0x144c39089971bde 0x1a2424b8d75077e 0x12ac251867f0d0a 0x60008513000e))) (q (q (w 0x1a005c0ad206d 0x2382000c0011352 0xe42003c71b0e46 0x221201fceb71936) (w 0x1bca036c89d068a 0xa8a049c6bb069e 0x1d7c0bb876705da 0x34c79781a30ec6)) (q (w 0xa2c52b8c0b057a 0x68e07089aa82ef 0x32fc2e08a8b040d 0x34d434186c50d8e) (w 0xd9438b8637195a 0xcb60b88c46855b 0x2a1c49a43759256 0x34b21ebc911118e)))))))) (q (q (q (q (q (q (q (w 0x1be469743db8e1e 0x182c5b78b43037a 0x17444ea832d115e 0xeac49589cf112a) (w 0xcb607085af0d46 0x18042ff85d30b6d 0x1a8c07084cb07a2 0x10d470a8894886b)) (q (w 0x384196893f092a 0xf5c4a388c71222 0xf5e6af88dc865b 0x6c00a801f0f61) (w 0x10f624a84c4886b 0x13221ebc3d7115d 0x174c2dc44599ce2 0x263a25ac6010bfe))) (q (q (w 0x130425144d58e56 0x1bc419c845909e2 0x1a8c2ff86030f12 0x244419686a3087a) (w 0x389c3d84459918e 0x244462180e501c6 0x10d222cc459118e 0x347c1d944359c8e)) (q (w 0x10d469989428983 0x149c2a685490bfe 0x10d6488832d08b2 0x1ba405885371079) (w 0x2c61968435123e 0xb62196c1951c79 0x19cc25b40f781ee 0x2dc221acd4f0892)))) (q (q (q (w 0x1740dc4459833e 0x2cd227dc5c30b82 0x446a45038492 0x15a628389968a57) (w 0x233a2ccc13b1cf1 0x16ce472884512a2 0x1b9a2dac5490ad1 0x2e5a300c623064e)) (q (w 0x4430460b8a96 0x1c9428389c88c2b 0xf74262461982a2 0x19462a68be08c53) (w 0x18a232ac45d0ccd 0x175448646298a9a 0x3a6a35cc88d122a 0x109c83646c78d46))) (q (q (w 0xea4590851303e2 0x7c60a886190e4a 0x6c00f84271c59 0x2c9c2da8b21002a) (w 0x156a30cc72502a2 0x1c3e26384cb09ce 0x16b61e285f10b59 0x17c632183e91b75)) (q (w 0x1c9607280e30765 0x1cae244827d0151 0x12a425284e10a49 0x1cfe03d87e689c3) (w 0x3d43b2c07b0fbd 0x1dde1838fd28edb 0x33f23bfc68d19c1 0x76c541413d827a))))) (q (q (q (q (w 0x1ea616f83348f13 0x1eaa3d7c4f30825 0x38c05d47b784ba 0x13123e1c49d053e) (w 0x37023e2c6810d1a 0xbec6e547d18686 0x1f8e17e8dca8fa7 0xe94401c29d193d)) (q (w 0x1cc1dc48059df6 0x3cc40d781e3177a 0x58c0b385c68773 0x2076430869f07c6) (w 0x3541ff865d0981 0x229a260c3e30d3e 0x13c45be465d8002 0xa2c17e8390904b))) (q (q (w 0x317410781c490a3 0x58c5ab485582da 0xd14378486b82ce 0x23be2f989a490e3) (w 0x1f5c34b836f1441 0x7f400c8013003a 0x214443e41fd8406 0x263c507871b0f66)) (q (w 0x17cc00c8013003a 0x2e2440887bf03fa 0x38e400e80130032 0x192459941fd90f2) (w 0x169c0b186930b86 0x80e0b381610bd2 0x1f5c3d98e431101 0x741d589dd1a82)))) (q (q (q (w 0xdbe2f480190026 0xdbc34881231101 0x21f417e82030fb2 0x17a42d3860d0c36) (w 0x59c0b081fd10d2 0x21e45c488110f7e 0x7f600e80130032 0xbac17e82b31099)) (q (w 0x1402101c16102ca 0xd144b8436f8866 0x1b442198f668757 0x260c699833f0692) (w 0x1ee45ac8b950d66 0x177c40e8203201e 0x58400c8013003a 0x209a1a4c87310b6))) (q (q (w 0xd2443645e98696 0x741a487be8d27 0xd2643680190026 0x440ec5df1039) (w 0x21b4316834910fa 0x21461f1886a8693 0x1b44764860f1325 0x14e480787b906fe)) (q (w 0x5844ad82030a7e 0x17a4349887310b6 0x443e86b310da 0x2184009801d0032) (w 0x303a2f4c86d10a2 0xd242f487cf0d32 0x1efc0b3816310da 0xd2600c8013003a)))))) (q (q (q (q (q (w 0x21922f4c5f71091 0x30040ad83ad09e6 0x1a140cd8e590b76 0x3b6425187d70cfe) (w 0x1ecc0b98171109a 0xefc2c485970bee 0x392c25487b90776 0x1b44369843309e2)) (q (w 0x21cc00c8013003a 0xe442f446938b9a 0x2e244088e110f72 0x58410186930ce2) (w 0x1efc000887d0692 0x17a600c8013003a 0x19c45c483911021 0x1fc27887b30da6))) (q (q (w 0x80c2558f6d0952 0x59c0b08a510f72 0x21f41a487bf0b5e 0x4c00e80190002) (w 0x5c450788488d27 0x216e158884c90a3 0x1a4c1dd859710a2 0x29443dc8ff50b12)) (q (w 0x16bc0b3816102ca 0x64009801d0692 0x3b6442645e98bd2 0x2bf470387d70d27) (w 0x1ee41dd85f70f66 0x260c2788e110952 0x21f40b085cd0406 0x4c00e80190002)))) (q (q (q (w 0x1f5c187869290a3 0x1ee43d98afd033a 0x3fd436889830866 0x21f410186b30b5e) (w 0x4c00e80190002 0x59c0b08a51141e 0x1efc2f4888110a2 0x4c00e80190692)) (q (w 0x293441945e983fa 0x1fc2fb81e104ae 0x58c0b089f11092 0x4c2e7820310e6) (w 0x1f5a101c019003a 0x4c3ea82031462 0x209a101c019003a 0x109c60b88810fa6))) (q (q (w 0x279c5c5850b10ca 0x39240108e47092a 0x4c00e80190faa 0x1efc1a4820310fa) (w 0x80e00c801d0026 0x59c0b085cd14a1 0x80c71788688693 0x59442d816702c2)) (q (w 0x174c624420382c2 0x1a4e0cd8345193a 0x80a3dfc44f13a5 0x132a0fec1fd0bd2) (w 0xd247fa420387ee 0x58471743498b5e 0x1bb442445e982ce 0x21463dc9077104f))))) (q (q (q (q (w 0x4962b381250ae1 0x741a485e910a1 0xd260fe80190026 0x2722428c511163d) (w 0x7f2435c5110e5a 0xd2443c88739ace 0xce45d088328693 0x21f469e88811442)) (q (w 0x7f451888610002 0x4c00e80190fae 0x24b61dd84a49257 0x7400987b31c0e) (w 0x24ac33f86ed0032 0x7400988731202 0x21a2439c1fd0032 0xd261a488730bd2))) (q (q (w 0x216a434cb891099 0x5960b081650692 0xd262dc8d490b6d 0x15fa2dbc5150951) (w 0x109a42dc5490a0a 0xaf2439c5110a0a 0x20ca495c28b06ae 0xe9a4a2c52712ba)) (q (w 0x2b824b0c3a113f2 0x87c5864971828a 0x25fe2a480b292f3 0x15a24cdc1511341) (w 0x34241c245698e16 0x2dfc02c8b3e933b 0x3743ea49a1852e 0x1f1c62d49a581b2)))) (q (q (q (w 0x296c1c849a98b12 0x26c60a08ae2935b 0x26d61328135070d 0x24ca4dbcc4f0ad5) (w 0x5a444e81711c22 0xeb462784b693ab 0x24f42d689330c1e 0x19bc26884ab128e)) (q (w 0x18340b486d30d6a 0x2fc05e89d50dae 0xc2476e82a11d52 0x1e5c0eb45ad89fa) (w 0x3a1c39b87351d8e 0x183c2f083b9119e 0x5a448389471102 0x176c49941d78b5e))) (q (q (w 0x2f44ea85ad03ae 0x19bc0b4860d017e 0x3b7436b8ea90ce2 0xa8427e83090da6) (w 0x270c69141d789a2 0x129433f8d228b5b 0xaac6d285db8076 0x19fc6ce47358b5a)) (q (w 0x1cd639a89d59c1e 0x1f40ff8059037d 0x15e408b833502aa 0x128c5708e151a4e) (w 0x1ab44e6867f1386 0x5ec2fa85e50d5e 0x1f645b8e350e6a 0x253219ac4fd1045))))))) (q (q (q (q (q (q (w 0x88c0ab407d80fa 0x2c4a39ac1f50432 0x17ba4f1c93d1d56 0xec25445ef8b1e) (w 0x176c2f7818e93cb 0x19f472045ef8542 0x62c11185ef0d5a 0x176e15085db031e)) (q (w 0x27922f7c2fd14e1 0x25324f8c03316ee 0xcc07a45db8bb6 0x273c2f788ce93f7) (w 0x273c7b0894e939f 0x17d46b249cf82d2 0x176c4a689cf11ca 0x273e01d84a48bb7))) (q (q (w 0x3b7203ec5db00f9 0x176e0b489e509e2 0x280628f850d0029 0x286634f83e915fd) (w 0x3b7247fc3bb11fd 0x14142514a1b8612 0x3362515c4951453 0x26ac51cc93d1fda)) (q (w 0xeec499849502d2 0x28e651c89329477 0x2efc03e8b5d1475 0x308251dcaef0076) (w 0x216e593885110b6 0x293610a820f070d 0x129205ac0b50f9d 0x1f3431a4a5b8932)))) (q (q (q (w 0x29de28a8dae8f9b 0x15f628a81490af9 0x12da3d4c7a90e81 0x1dbc4e9854107a6) (w 0x24f4107843309ee 0x19dc79e86d10da6 0x241c4a382890ce2 0x28d43d487ce896f)) (q (w 0xa5c0bd8181055e 0x322c25b8e25116e 0x5a446789ed108a 0x8c419c810906e6) (w 0x253c18183870702 0x1f451d89190002 0xdcc15b85b2896f 0x1506000894f0606))) (q (q (w 0x12dc03e8a3b1232 0xec58a8e14896f 0x150446788811b02 0x246425b84d1124e) (w 0x1f3a25bc07d1476 0x37f4484854180d6 0x53c04045b3969e 0xe1c12b82650ffe)) (q (w 0x227424285b315f2 0x14bc21687aa8103 0x1ad436b8eb10ae2 0x13f41c386d304ca) (w 0x251c040892709a2 0x253c181889d120e 0x28ec48c84b70002 0x2d3c2a0408180fa))))) (q (q (q (q (w 0x227413281cb17c6 0x1ffc03f84b780c2 0x15060b4803300f6 0x14544938c4f1cf5) (w 0x27fa3d4c91909e2 0x28e443a88cf146a 0x249a4f6c88109a2 0xeec42289ed1dae)) (q (w 0x5a43d48e4b0952 0xe5c15447a99232 0xa34147826304ba 0x22dc17e8e25070e) (w 0x251c3d480230302 0x2464000894f02d2 0x204411807d1476 0x1ffc0a180f4872f))) (q (q (w 0x2044118541072e 0x51c4bc439780fa 0x1344493851514ee 0xc04279865a8f53) (w 0x21dc6d4842b10a6 0x313c3ff89b51916 0x51c0a18927108a 0x3d448c8907128e)) (q (w 0x15041cb889d0f52 0x44a780811046 0x20603e8a3b1232 0x145449381391089) (w 0x1ec3ff439793ca 0x5a41cb87bb096e 0x21121cbc08100fa 0x2041cb88230262)))) (q (q (q (w 0x1ffc09a8844872f 0x2041cb87bb00f2 0x20475188e48103 0x12de7bb82bc872f) (w 0x22dc0eb89711045 0x253c1cb8927039e 0x1f451d89190002 0x41a1cbc08111ca)) (q (w 0x257c08e84e5169e 0x62c41181f9043e 0xa840eb8037031e 0x208a01bc001129e) (w 0xe5c01b41079752 0x27ec03e8a3b1232 0xe7414c8c9e806f 0xce4083832112ca))) (q (q (w 0x21146278975057a 0xdc45b89fb146a 0x253c04088e51102 0x246403e84d10002) (w 0x249c07780c51476 0x208c6278cfc806f 0x134401b812d028a 0x2464000894f124e)) (q (w 0x204472807d1476 0x1f3c5a7818c806f 0x301c6d1821f0066 0x5441cb88b718fa) (w 0x20604088e5006e 0x41e15085b3031d 0x145441183090bb5 0x44a7810713ca)))))) (q (q (q (q (q (w 0xe5c01b80811232 0x28d201bc07d1476 0x24f446f80c5169a 0x30842308a8f0bbe) (w 0x12144e48dd10a0a 0x15842d9872d10a2 0x5441b98001113a 0x3bc6d180b480fb)) (q (w 0x54403e88b70562 0x254c411407d806e 0x2f9c159851505d6 0x28d401b8881173e) (w 0x9cc0534081908a 0x10fc0458c2108f2 0x128c25484970236 0x208c28a832b1556))) (q (q (w 0x239444082eb12a6 0xa245d7408b908a 0x13c02a808b0566 0x28d44228081002e) (w 0x1f447284ab006e 0x20609d8386809f 0x3804159408b8606 0x1d0414d85150a0a)) (q (w 0x13c47b87cf17ce 0x2b8a027c0371102 0x53c41187ff0606 0x253c44e812d028e) (w 0xdc70840b58002 0x22dc000894f05fa 0x1f447280b5009e 0x26b435488f0820f)))) (q (q (q (w 0x41c4998be30237 0x227402788b705fa 0x1f447280b5129e 0x254c422404f8002) (w 0x153476288cf00fb 0x338428a8c211046 0x2464515849513ce 0x3a5c41140b5809e)) (q (w 0x2e2c4a780b50606 0x2d60278919092a 0x23940a8872d10b5 0x13e0278919016a) (w 0x22ea05ac7271ded 0x1647ba41078a92 0x16bc03f8e1503c6 0x17d45388169056e))) (q (q (w 0xa2c17e8391113a 0x233c6b688b71266 0x19f434b88e514a2 0x2abc2f986ad0e52) (w 0x4764f18037131e 0x216414f89870f9d 0x385424a8ccf0346 0x2efc70a418b81c2)) (q (w 0xf1c7108f7483af 0x17dc03f81d7001e 0x2efc07841d78316 0x24cc0b881c68657) (w 0x1f3c4278b4f116e 0x66c195806100d6 0x2efc4d5893d1fd2 0x233c0eb889d130e))))) (q (q (q (q (w 0x134448c84950316 0x47601b811d129a 0x3aba0c5c50d0945 0x165c33c81730922) (w 0xcae2f985e283af 0x3a0a1cbc3031f81 0x10fe6ea84a50af2 0x3d4251803517c9)) (q (w 0x51c28a85b71b46 0x15e41fe80f48a83 0x12a21fec4a3094a 0xac46d185a10af2) (w 0x1a3424c83b71562 0x1c7421f43fd87fa 0x2e21fec3fd13e2 0x1c54632443f826a))) (q (q (w 0x16ce3128f788b43 0x176e28881511391 0x14922f1c0db0995 0x1b4a292c415083e) (w 0x123c35a84dd0216 0x13f476387a30ad6 0x32d41ee801489bb 0x115c21b8dd68cb7)) (q (w 0x14146eb46a989be 0x2723ddc4770f53 0x1c444c7425384a6 0x121e0a784868e23) (w 0x214e06f80db1021 0x1d423a845f0141 0x11d61f78d9288bf 0x375a42dce351169)))) (q (q (q (w 0x16d45938f6b163e 0x11dc2408dd691bf 0x15fc2c2854912bf 0x34cc293858292cb) (w 0x18b4255865d116a 0x13c44e449798cc2 0x12144bc860d1df2 0x12ac32e88b502a2)) (q (w 0x25e63968ba71166 0x259459388510f51 0x198413886468f53 0x144c3288dd692cb) (w 0x1cb40a887a8931f 0xcb23d4c979114e 0x39842c149e38522 0x27ee401839e93db))) (q (q (w 0x27fe0a28bf51ef5 0x19aa51ace391165 0x359c459496592ca 0x16dc28a80389473) (w 0x4d45324039862a 0x20245ee8080862b 0x28ee274868e8103 0x214a528c07f19cd)) (q (w 0x26ac52886a91bc2 0x2d747f78fa7187a 0x11941294a51892a 0xfee1fd84a884a7) (w 0x362a232c18509ad 0x10dc3dd44d78d46 0x29de02e8f228f77 0x37d253ec69f0879))))))))) (q (q (q (q (q (q (q (q (w 0x2f744a94a838e2e 0x12541f884a4950f 0x131c4c3885287e3 0x1344453849507e2) (w 0x1eec45443f18d52 0x15c21f8c3f10f77 0x12143f388a9026e 0x20ac545c4690912)) (q (w 0x1a9a1f8c4f107e2 0x22cc34886fb0c9e 0x193e27186a907e2 0x13c44c1850d17b9) (w 0x216c32788b7152b 0xfc451c88a11166 0x2abe34a843c8c9f 0x193e21b864f1f79))) (q (q (w 0x2ad645b8e45113d 0x22cc44f86591399 0x2b4a32cc64f07e2 0x22cc42d87bb1c8a) (w 0x193c1f88a391142 0x115455746598cb2 0x2b4c54a885a8f77 0x10dc3dd8dd70c9e)) (q (w 0x28e44508659114e 0x193e35483f11166 0x128a32cc5371055 0x1fc5e484950c9e) (w 0x22b468c88828d53 0x31646a647bb8bee 0x2abe42989aa952b 0x2ade3918b8d10f5)))) (q (q (q (w 0x192637286490dc5 0x2b1629b834b0de9 0x19744548bf30b69 0x2b3e365885b1166) (w 0x1012569c65b098d 0x1d46cd4ad99912 0x22cc723865c95e7 0x39f257ec6cb10b6)) (q (w 0x1a6c6224aff882a 0x22cc4f3865c9617 0x2c3681986cb10b6 0x216c459865d07ba) (w 0x2bf44c74b138d96 0x19744548bf3159e 0x263e365885b1166 0x1aa668c86a91105))) (q (q (w 0x19644c74acf915a 0x263e31e8b0a8cb3 0x2c344c78659116d 0x1b2c42d88b30cba) (w 0x1a7c3dd8d1e8cb3 0xd5c26384c510a6 0x263c45b84731626 0x216c459865d161a)) (q (w 0x196641586590d96 0x196444f86a30989 0x1b2c42d88b30cba 0x1a8c0f544c59626) (w 0x1b2c42d88b30cba 0x2c4c56741eb961a 0x7ac44f83570a4e 0x13144158555116e))))) (q (q (q (q (w 0x216c459865d161a 0x130467a41eb8d96 0x21340f5869f0bbe 0x1b2c42d88b30cba) (w 0x2c2a0f5cb0d08e6 0x7aa262c63d0aaa 0x216c459865d092a 0x14437941eb8d96)) (q (w 0x15a44af857a80a3 0x22cc32e8f6b0a9e 0x196638486cb10b6 0xb4c3678f4f1a65) (w 0x1eee359895b1306 0x2b6a4c7c1eb1169 0x193c2bf4acf89fa 0x2bc2494afd8b06))) (q (q (w 0x1a6c617449389b2 0xfb61f68e0c89b3 0x1a8c14f80e30599 0x2c363918f8e9617) (w 0x2c4e142872d17b1 0x22dc41583570d51 0x132c263869b0a4e 0x227c55780df115a)) (q (w 0x12540078ccf07ca 0x7ac64b88b48d53 0x7ac4ad88b4955f 0x141432d8400962f) (w 0x21346f083c707e2 0x131c515865a87e3 0x26bc42683f110a6 0x125458b85371152)))) (q (q (q (w 0x22a21f8c357155e 0x14dc45083f70f52 0x214c68c8693098e 0xfc403f80751106) (w 0xd5c5578c3d115a 0xfde1a5895a87e3 0x2cea349c07510a5 0x1a6c45584cb0b12)) (q (w 0x22b445b8b4f0336 0x26ac1f888831022 0x20ac354807f00ea 0x227c5288693092a) (w 0xfc414f885887e3 0x1fc03a89ab1022 0x2bba1f8c4950d52 0x22cc34a84cb07ea))) (q (q (w 0xfc6349849507e2 0x2022349cd1310a5 0xa1405446a9950e 0xfc407847a9829a) (w 0x13f44c143f18d26 0x214e2888dd68d27 0x20c44e9830106b5 0x1acc3798d33047a)) (q (w 0x31da3c3c79f0f0e 0x29344e948598e2e 0x34ea515cc671352 0x9445344a518e12) (w 0x94635f86ff19ae 0x14144294a878e12 0x29c0a1808e90a7 0x1c9471940a78146)))))) (q (q (q (q (q (w 0x37c47b4aaf878e 0x3541f18ad891ef 0x10d6223843495b3 0x144418823d0f15) (w 0x1acc29c8cd312b6 0xa601483bc80a3 0xef61a3833d0e75 0x16f635083e70b79)) (q (w 0x126434782e113e9 0x1e2e14b858b0d42 0x162c0da8da7040d 0xaca418c78b003a) (w 0x3c240c385a7044e 0x1a8400e878b1062 0xed23c5c2970b16 0x17040b181b70b52))) (q (q (w 0x1e2c2c586a10b86 0x169432583fe8b83 0x16f42d483c5076a 0x1e2c2c585e90b82) (w 0x6241e685aa8b4b 0x16962ec85a4879b 0x3ccc5548187153d 0x2ac45e18b628b53)) (q (w 0x4d441b45ab852e 0x134c52e45bd8fe6 0x1bcc378823308a6 0x10cc3658c2906fe) (w 0xbf44c186b31abe 0x14142888e808b83 0x192e14e89f88bb3 0x1fc73782c703ca)))) (q (q (q (w 0x22a1dcc5e70772 0x177c202478b84ca 0xee2418c3b50766 0x10b44e943b9835e) (w 0xe1c1c086d70462 0xc324fccdcf18a6 0x10c56142d385a6 0x10cc4c94045808a)) (q (w 0x1acc4c186d11e8e 0x114c35986d309a6 0x21b2186cb9512b6 0x1ba4008c1650022) (w 0x17ac2d3499386c2 0x59e0b381610c36 0x16846fa82431521 0xaf479c82be8b4f))) (q (q (w 0xdfc10786d09587 0x8f4699420f8602 0x144454e4b1792b6 0x1c348004b1f8a0a) (w 0x2cce2898fb09643 0x15a24d2c0e11349 0xd8c50145698a96 0x2cd6288847c9407)) (q (w 0x182a59dc709195d 0x126c4bf460b8d8a 0x127624e85e292ff 0x3eb22d4c3630b51) (w 0x1c8c43d45e38e1a 0x86e384821a90f7 0xab236fce4b0dbd 0x17f416942ad8d3a))))) (q (q (q (q (w 0x2cf62ff8cb685a7 0x364218bc723062d 0x58c2604b438032 0x21562e888548983) (w 0x1eda2d5cb890b55 0x52c01c41ef83de 0x7be0f787ac8073 0x27e23c3cc3f0f0d)) (q (w 0x5446e847858f0a 0xf5a3dbc72d0f5b 0x1b1483543d78bfa 0xa7c07f49f98e2a) (w 0x1c4e502871281ff 0x2d5e4c981fd1409 0x406a2d0ccad0b41 0x84c53840fb81f6))) (q (q (w 0x2d9a5adc3070246 0x1b1c3eb4b5d83ea 0x1b4a363c3b5076e 0xb22269c6b509a6) (w 0x31340e24b639e66 0x8f42258b3c96cf 0x256c6998567161e 0x36c06f87da96e3)) (q (w 0x2df63908dc696f7 0x52628d81491eb1 0x365a5bfc1351789 0x449c84a30cfe) (w 0x236a5c0c51b121e 0x148c175832916fe 0x1fdc2a7883b127a 0x146c23e8b810292)))) (q (q (q (w 0x5243288d788293 0x1c845c0851b0b6a 0x73622781cc8293 0xca622584491a65) (w 0x1a2c14e8ded040d 0x113e03d80f48897 0x3b9223ec0011135 0x23a447145b5829e)) (q (w 0x14546f04b7f9086 0x174c0cd89689703 0x177627885dc92d3 0x1caa24fc077093d) (w 0x6140f3472b810a 0x2fc430f89929713 0x2e2e140871717a2 0x106a201cd4b0805))) (q (q (w 0x2cac6044ba980ea 0x2ef606c8c089773 0xa0c3324bbf97b6 0x149432381550912) (w 0x33842518ae10c56 0x35b45ae867f02f6 0x34fc5d985ad0d5a 0x17945d381cf0bea)) (q (w 0x2ece5df88cc8bcb 0x20845d982e911c5 0x2efe70a8d271086 0x2da40358b4f0f91) (w 0x106a5b4c0f113de 0x2da4346829b1726 0x1aaa20dcbbf01e2 0x128a5b4c94b0e52))))))) (q (q (q (q (q (q (w 0x4b4157868d19ee 0x210c2998b6909a2 0x2f260a88925177e 0x3c0437f8c81129d) (w 0x383c26f84e31812 0x13442518cab130e 0x138e5df884f124a 0x12a25ecc5df07dd)) (q (w 0x1a341588d63104a 0xe6418f838b09c6 0x2da426880e91792 0x2efc20d88430a66) (w 0x2c6220dc151124a 0x2332271cb930d1a 0x368c3e44825977a 0x106c5b4c84f1656))) (q (q (w 0x104022441b977e 0x29c464d89ca8083 0x2ef638b8c64808b 0x2f2606f80db0f91) (w 0x210a5edc4d110e9 0x20945e4891705d2 0x2ac45df8d6285d3 0x12a443e85410562)) (q (w 0x279c48b84a30d1a 0x90c1434be1924a 0x19a42ce862a8487 0xdb425282430cce) (w 0x18f40ae870112de 0x90e23b87150aa2 0x131c2cec0c50581 0x90a5f1cc4907a2)))) (q (q (q (w 0x37a411d8d71056e 0xac44f88b648487 0xa5c41280dd15d2 0x90c466869d0b56) (w 0x2f8428a884710fa 0x323c4f64243924a 0x154412181510e32 0x37a411d8d7110fa)) (q (w 0xd2c21f4243924a 0x53c47187fd13db 0x90c4a78b6902a2 0x90e42189251136) (w 0x259a4f8cbc511c5 0x27c44a7869b1e32 0x5442bc8b5d1382 0x16d43fe812f10fa))) (q (q (w 0x2efc48b854d1042 0xfac6ec8ae105d6 0x245c57784950a9a 0x14544218243177e) (w 0x37a411d8d7117c2 0x2b845b44243924a 0x16d60d084008af3 0x3c470a884f1751)) (q (w 0x10dc35b80a29383 0x2d7427088e3013a 0x45c292841b02aa 0x32241758af913ca) (w 0x110c15789170562 0x38414b80d901ba 0x15844668bb3104a 0x2704074812d0486))))) (q (q (q (q (w 0xf1c5e4409d8af2 0x27c64e086b795de 0x20840a180b90ff9 0xd0c4f88b7505d2) (w 0x2704421812d11c6 0x226c04e82b70af2 0x106c35b89168173 0x270407480b9145a)) (q (w 0x2f6c48b40b98af2 0x73c47189c10d6e 0x210c12185610172 0x45c5f34243813a) (w 0x17e42d681a905d3 0x27c45ba85e51eca 0xadc05c82431296 0x21f44e080e9013a))) (q (q (w 0xcc38e409d8af2 0xd0c21f40b99726 0x90e2e78c668353 0x106e12f8301070d) (w 0x10fe426859b113d 0x378421f88751055 0x220c03f84d109e2 0x10fc43b882a887f)) (q (w 0x193c1fd443f89a2 0x1ac47a881087f7 0x134443b457980ea 0x99404085151152) (w 0xa7c41585731142 0x7ac45a889f17da 0x220c39f83f1114e 0x1fc03a806b1022)))) (q (q (q (w 0x2062bc84f1146a 0x22b40c983c10e65 0xf060308ef30392 0x23ec66e81730f99) (w 0x15e60cd81c7033a 0x15e445685df1779 0x95c132825b1142 0x1ba41f888a71146)) (q (w 0x3e9c1fd80810782 0x2ac24c8b4f1156 0x1ac39f88831022 0x28d4030807f00ea) (w 0x2c3c57d901a8103 0x34cc58b86d50c1e 0x154445b86b31df2 0x149c4158c2d088a))) (q (q (w 0x2bf440484f110a6 0x229c0a8815f1392 0x228c457872d07e2 0x177c45681eb116a) (w 0x15ac09987ba8783 0x1844108812287f7 0x260c08587ba8423 0x1344279901b0ad6)) (q (w 0x14c458b410b8a62 0x16b61f888a68af3 0x340457e45e589a2 0x220a2fcc71510a2) (w 0xefc6c086b795c6 0x19746eb88b517ba 0x22cc2a7854b0aa2 0x281c0a3812d174e)))))) (q (q (q (q (q (w 0x1b56454814f0fce 0x1c044af8a8d0b4d 0x1c54426863713f2 0x1eee04089088b4f) (w 0x291243ec715132d 0xf9c68b4909829a 0xf2e1e584a892bf 0x1c0a4e0cb6b1df5)) (q (w 0x1174547427d84fa 0x27c603b8d148e07 0x2b8e20a863d151d 0x17cc4e68a351569) (w 0x28e44508ba71152 0x216c1f888a70d4a 0x28d61a28e7490b7 0x1b4a468c17d11a1))) (q (q (w 0xb4e3598ef905a6 0x22dc51ccb991055 0x3ba55ac1eb116a 0x22845038efd17da) (w 0x22a41f888a7156a 0x6dc4d98810956b 0xce416582c7053e 0x229c29886a112b6)) (q (w 0xfc432e88b5156a 0x2be645b885b1166 0x28dc6e983d51679 0xd64248876b0e6e) (w 0x22bc4ad8c2706a2 0x216c45985311146 0x129c27883fa86a3 0x17944578c27091a)))) (q (q (q (w 0xf3c42d88b30a62 0xfc432e88b5114e 0x16521acc85b1166 0x309c308816d0ce6) (w 0xd644558fa706a2 0x3145f680231056 0x7042d7837315f2 0x22dc55a88a70a62)) (q (w 0x22cc1f8865d116a 0x2bc4415416d90b6 0x22d4359816d1142 0x22cc1f888a70cba) (w 0x256a0b6c8b710b6 0x16b429880090672 0x22dc0b68883035e 0x264c7885b1166))) (q (q (w 0x22821a8c84d0771 0x1cc4158c071732 0x197445a8af917da 0x2445483f1114e) (w 0x220c42d88b3116e 0x23445f6400982da 0x21341a885e71542 0x2a2a0b6c1af0012)) (q (w 0x36ec20386890b46 0xd4604085df0c6e 0x11a42428da91151 0x2ec275870486b3) (w 0x375c14f84990d8a 0xf1c1df8bed1022 0xf7c1f383590812 0x177c040882b06a2))))) (q (q (q (q (w 0x229c00486370d42 0x17e436a87008103 0x2021a8c8a90e2a 0x216c45983510bca) (w 0xab2040c0090c6e 0x20445083518bbe 0x378a040c009109a 0x2021acc2071522)) (q (w 0x177c2d3408187e2 0x154411d8dd68773 0x3f21dcc9f90772 0x113409581290192) (w 0x1dbc27987570f56 0x15ac6d48eb10856 0xe1413282591916 0x22a42f281390a66))) (q (q (w 0x229c32e88b50772 0x82445188af07e2 0x20ac42d88b31106 0xce41b28b571142) (w 0x26004816d0102 0x22cc32e8a391169 0x2061f888a710b6 0x22ac1dd8c8b1455)) (q (w 0x13cc21a8dbf0952 0x21dc6d4842b09e2 0x22d42f288a3115e 0x14cc42d88b30cba) (w 0x3f609c83f1114e 0x20ac07e85d3087d 0x216c45983f1114e 0x15c207ec009115a)))) (q (q (q (w 0x13f418181298f0a 0x3f607e88a88257 0x2f7442f85f70d6d 0x4b40a387e710a6) (w 0x17e40ae87bb10fa 0x17e20b6c8b50e2a 0x20445b85610daa 0x20445b816d01fa)) (q (w 0x22cc1f8865d01fa 0x92c5ef40fd90b6 0x3f424c884d1106 0xf1c32784008497) (w 0x20445b43b99bc2 0x1f9c0a785f90103 0x2bcc50988090f16 0x22d41258499109a))) (q (q (w 0x22cc07e84950cba 0x2134579424b90b6 0x5b445b43cf8932 0x13c45ee8d691306) (w 0xf3c6f08b810772 0x241258bed01ba 0x3f424a865d116a 0xeb20b6c85b1166)) (q (w 0x10ac25c84f30192 0x20ac09c853310ee 0x8c23288ab03da 0x22bc0c981ad1022) (w 0x1a242468009115a 0x197445a88a70932 0x22a42f280fd092a 0x92e42d88b302da)))))))) (q (q (q (q (q (q (w 0x14cc7cd8a1701f9 0x3f424a88a7091a 0x22cc0b688a90bca 0x92e125882b10b6) (w 0x22cc2f28b3110ed 0x28ac45543b990b6 0x10ac27983bb078a 0x14cc64588770772)) (q (w 0x174c4ab882b0272 0x22a42f2824b1106 0x229c32e88b502da 0x22bc07e848d092a) (w 0x22b442d88b31146 0x382440440fd8012 0x314064873709ba 0x228c45789570972))) (q (q (w 0x3f44508009115a 0x197445a85330bca 0x5b642d88b30956 0x47c5fe86cd05b1) (w 0x28dc0f685670242 0x75c1d6843518be 0x19dc337848f0922 0x183c308817302da)) (q (w 0x16240ce824319b2 0x22bc1dd83c51156 0x22d429985e51146 0x2445685d30cba) (w 0x2642d84ab1166 0x13e42b3842d0d9d 0x4dc39f80f4823f 0x22cc2f2856b025a)))) (q (q (q (w 0x2cc40b6c53310b6 0x25c440440098012 0x24441816d09fa 0x197445a80fd1142) (w 0x2642d88b30956 0xd940b6cec309ad 0x20ac00485ac83af 0x280c22582ca8013)) (q (w 0x1de03b8b8883db 0x3f445081510bf1 0x22aa125c0091152 0x22dc4bc83c10bd6) (w 0x22a407e88a10496 0x1cea004c5ad0012 0x64c39940fd8682 0x240c1e888ad0497))) (q (q (w 0x34429984bd16da 0x216c45985e5113e 0xfc4453882b0012 0xb6645b88831152) (w 0xeb60048ae7113d 0x7ac45a88a905b2 0x7ac1d688b485b3 0x1c5c51341eb9152)) (q (w 0xee638b8de6875b 0xee41e0c8751141 0x2444f884d1056 0x7ac45b82d90bca) (w 0x22d445484fd1012 0x216c45984ab0cba 0xf5609f812a879f 0x21341dc8adb1011))))) (q (q (q (q (w 0x7ac45b82d90bca 0x20ac1e7885b1166 0x227c41583c11152 0x216c45985e50012) (w 0x17845de41eb9152 0x7ac2d642d98502 0x19621dcc5f903d7 0x1aa445a865d098a)) (q (w 0x22cc1dc81471056 0x7ac004889f10b6 0x197439088de8783 0xf3e0f5885b1166) (w 0x20645083c10101 0xd140cd85d317c5 0x229c58d882a8783 0x22d4004889f07e2))) (q (q (w 0x281c1dc88b7079e 0x7ac2b0808106e6 0x2066018c9e8013 0x2020f5c3230876) (w 0x1c8c61240818646 0x21840f581cf10c2 0xee60a881ce83d7 0x140c32643cf938e)) (q (w 0x21841e78aa90772 0xee439681ce8773 0xf3e33f8e0e8773 0xfc622189a5059d) (w 0x10ac2b7820d0f39 0x2b146198a150fda 0xd2c09c8385178a 0x10ee0ca8b6687f7)))) (q (q (q (w 0x2218bc3170dc1 0x175c27d443f90fe 0x112e34c86370b16 0x11361d288031651) (w 0x1414232c54b1335 0x13765548008894f 0x140e24285df0b41 0x330a2c5c4851e7d)) (q (w 0x22283c5070a2e 0x10bc54d43238646 0x152c2a88cc2885f 0x168633f85aa8a2f) (w 0x304605834118f5 0x5e43ae875b0e96 0x12c3c445a78056 0xb8617082068b5b))) (q (q (w 0xf2a2ebc5551819 0x37c1f643cb8a22 0x1796423800887db 0x278a271c0e909c5) (w 0x74c12745e78526 0xe64157424f8a62 0x33c22fcc9d9052e 0x1acc5ad895b023e)) (q (w 0x67c552823e8c9f 0x19661aa82370c62 0x18c40cf8c1d047d 0x278211bc355046e) (w 0x8fe3628553144a 0x13c436690610951 0xafc11a8f7e8cbb 0x22ea354c28b12f6)))))) (q (q (q (q (q (w 0xffa35bc69b0aa6 0x376457746cf87c2 0xa3e1478f0a8dab 0x1dc4f8849f0c55) (w 0x7c414085f71b92 0x3bea24fc4850e5a 0x1cfe5c7833705ba 0x523aec9fb1f25)) (q (w 0x1e162a685490796 0x1cfa3c4c4410c55 0x199c2ef89c1052e 0x1cb40f883951b92) (w 0xf8c68f479d890a 0x153421e47bb8bbe 0x119a21ec6471446 0x15ea3f3c3dd0a9a))) (q (q (w 0x1f9c00a85490a0a 0x26421e86670c4a 0xe3c799836506c6 0x3c59b875d02a6) (w 0x1eec009872d0d46 0x199a04cc49f090a 0xd8c1c48227087a 0x1a8c242872d1e66)) (q (w 0x9c41ca88048713 0x1e740fa843c9007 0xe9435184850cce 0x1e144cb443d8e5a) (w 0x7c439682270f12 0xe24401843c8f0b 0x10f67a486a30e5a 0x2c2438086871381)))) (q (q (q (w 0x1e7635183650a9e 0x89c3c284430e7d 0x1a8c0f8875d087a 0x1eec3ce80131e92) (w 0x10f6396849f090a 0x1e7421e83890131 0x1eec24f80130e5a 0xc240914099890a)) (q (w 0x10f613d85b28713 0x1d45248bd91e99 0xf0e1e18415001e 0x127e00a85051bc1) (w 0x37121cdc3df0735 0x35a43db473f871e 0xf1c24f839b001e 0xe6c03a84008737))) (q (q (w 0x16121cdc485078e 0xe6a24fc58309be 0x113204cc0990796 0x140c1d9858b02a2) (w 0x37e4213801b003e 0x1cb434e83650c16 0x1b4c17583a08737 0xe86359895b0672)) (q (w 0x149c1d0882501dd 0x5444e4858309e2 0x1cb40f882b7009e 0x13e1cd8ea3090a) (w 0x2e520f8c1f50c55 0x264027439b8c5a 0x2c14083865a809f 0x6a083c6a301c6))))) (q (q (q (w 0x1a8c072897f099a 0xadc08386c681cb 0x15244cb40e581ca 0x1254314842710e6) (w 0x1cb402786a301ca 0x1894824404f8132 0xd7c7998363193e 0x176c0274099882a)) (q (w 0x336c004404f8e5a 0x41e10982a881cb 0x10b42378b610c2d 0x23d44f283b68427) (w 0x47c5b843a18946 0x260c18582f70216 0x42e27e86b309a2 0xaba17bc12d01dd))) (q (w 0x3845188b6f1552 0x3b62185c2970d46 0xee44d98605079e 0xc2c374856b09a2) (w 0x1fc36f43cb8012 0xbdc1e584f101e2 0x1ba4004830b189e 0x797)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979533911),(1,1491011),(3,141304223694912),(4,1474612),(5,126113435359428612),(6,1805979735667294212),(8,1335422),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(18,468400752277233669),(19,8052374130474456311964522525278231),(20,178125984538633),(24,98531291680769657035685929),(27,17047003262),(28,68009198580256246999523472),(31,2150185501824244315472405742198790),(32,396364599655473159),(34,262463237633904823839481896966),(37,36573585135079029607907335),(39,123708011634809),(40,2576175536713881254364135654137900),(43,13825794191),(47,7932847631706153353351),(50,17614380569782094230370428678681182212),(51,55830030234717289286803185428972798017),(54,9371765736939972976680),(56,114362498031749),(59,1044961019443880069),(62,9371513478735655788573),(64,1139516820744970402),(65,127557309071495),(69,562985690770677777),(73,69825297080375),(74,4422080338314117699579800034803847),(76,5192925801595693998430025105727650),(78,16912916604),(79,50778463515553673404284957),(80,936835043887792261),(83,515044718053547153251739172996),(88,7181353014),(89,1108007568553951367),(90,16711983329),(91,3579091739248066830367),(92,12147826821),(106,15503909011),(114,106115154288692),(123,36874525164759746403885085),(125,5719953972808401096545890828779538),(126,117571946960034927953240108),(127,986388934245400723),(130,67),(131,490925348289355796),(133,172884214037704913400008549866621794418717),(134,140204712976574),(136,418865005472260125),(138,571992890495352854),(140,906210194384828244073138995238),(141,4612154448317998604329),(142,139646433239129),(143,4612235510914550005837),(145,69827377856572),(146,3579082729849251946527),(148,20771155055679036032582681970187141152),(149,2535541388028158086369925333778461),(158,4612122919274195165201),(164,1139537164662710374),(171,77380624464302782478155950),(172,9224241334949502181530),(173,140202833838287),(174,140752589668497),(175,15101075613),(178,1335399),(179,16980418723),(182,122060220645559),(187,144296673280162957671179105701973771796520),(188,10773348923201055662084),(197,14698561693),(198,1026915284316102788),(199,1026919682362613892),(200,1026919682631049348),(206,4464575992130506661895),(208,14631444613),(209,127008023134391),(210,8486529200182671515712),(212,292764215100563473),(220,819750800968704134),(221,1035927981531660455),(222,1035923583082487942),(223,1035927981531652230),(230,69827377619015),(231,123158255804585),(232,85771571437601),(233,4686035993059998187599),(234,21104030009139818081447655068085469228),(235,1148539965200146615),(236,436884902143926289),(237,232759326963664195722418372612),(244,292758717542432797),(245,1139528366422401110),(246,609135717452879029768365031574),(247,2150158271677774314969489882955825),(248,1135037413527748783),(249,307041168638452088749129302044),(253,563017030409134125),(254,1573027),(256,31435318328795581733175303),(257,9076847541189870796937),(258,16980385997),(259,102266259734690),(263,563017027993190445),(264,4686036001857030864941),(265,4021840612566875078672),(267,127558852665489),(269,9408979002109734609058),(272,1148557008100139191),(276,130302598054029),(283,572013781216280623),(285,1843405),(287,631415919036265032420110344324),(289,544994935452770372),(291,77380661420849018577494191),(293,140203236311079),(294,9371954848543447638071),(295,21104029996760115457125444461397688396),(296,77380661434359819607441570),(297,16040190086),(308,32038895664264827462058000),(311,292768064196567069),(316,77378373745326065200660625),(318,102266460979345),(319,9371954895822984511575),(327,549493036447866899),(330,990898031766511766),(342,9408884439711967797410),(355,104465886920854),(359,1107989974220185750),(361,314474552304838721562902642716),(362,127557309071505),(363,441397847418920998),(364,1148544912532709545),(368,1130507421997170850),(369,13154877621),(370,141304224317621),(371,69517699199327509401837623),(372,6973598931523067756676),(379,1228833),(389,118210453495989),(390,314474552821518694062750154812),(391,31435797894589808457883654),(392,1382790499313735283148478972880297312118784006),(394,571992890025435153),(395,633901773896640326773589418146),(398,1139514621251829917),(401,139101174472756),(402,74356280534697629862477956),(404,69827377635407),(405,16980582615),(406,2150098843603716459575852614696964),(408,9408978992213727133853),(410,9371648620263943970909),(420,98531513050719486512644174),(424,1148544911525994658),(428,631419243840500862888850063522),(432,1148524020670759074),(438,105565935550637),(439,269902968640626434001976442908),(442,1026879545892315177),(443,4464548965035184226333),(444,1044961022799651021),(452,572025879400980509),(454,67706598221984215862132832),(456,454896551270432809),(459,4686035980413466574877),(461,131400163369022),(464,120957353345158),(468,12282232967),(469,572017630178107414),(470,1148524020603625632),(472,16980582583),(473,887298196832829572),(474,896305396087570564),(475,950348591616016516),(476,963876435277455446),(478,14352044306644888551455),(480,549710361891531115279700910121),(481,123709421101189),(485,58337422980346606590369844),(486,8707894651364148945029),(487,2023653),(490,309514329593281016402578776093),(491,864790092891242603),(492,1468220762757849094),(493,17114800374),(501,122060220784775),(502,127008023134343),(503,1035945575865442438),(504,9076829513045654282326),(507,572025878461554719),(509,314468810091798114545074446367),(510,9482675916307093061794),(513,144296839149656702550584573363150118862852),(518,15369732311),(519,17114521807),(520,106115154436265),(521,15053020595190753755202),(523,819708464871432246),(524,123160269340877),(525,562985690569449504),(526,932334193106534532),(528,1153027620231053457),(529,986377388634980484),(530,70126220825214540153864254),(531,119860593524899),(533,436900846807654432),(535,68727664648261),(538,3837386686477556654159),(541,3837170492802037260324),(542,1153049061714567341),(543,1148524018724503604),(545,125906363785349),(549,9408879935012090527912),(550,5192905994554511962463921920819360),(551,1310865),(556,4058752127208975163439),(559,932352885542494341),(562,1148541614803345601),(566,4612122915974922108945),(570,569519219118942952499522371718),(573,1153060607593316540),(574,756672915240050728),(579,140752589652113),(585,262472003489930288054682533909),(590,135254360244371),(591,1153045214363517088),(592,17614035657403322253988199937570218005),(595,140202833830081),(602,544994385696464934),(603,2555846072693502838372161886076950),(607,896268008732377110),(608,8560329699926749085863),(610,140204712845519),(611,122060220711062),(614,123709488226454),(617,68725852823612),(618,16711950529),(619,122060220809399),(620,9408839394919600980130),(621,554003234286264358),(622,869298643609600052),(624,1135030265091489948),(625,99515936874629),(630,1794203),(631,571992890495377430),(637,609138438975003871658447847592),(640,262472305979671133941301526556),(643,9335065932723589333078),(644,9445746396066401747101),(651,9408852910117939150934),(657,1153060606586618013),(658,1135030266232430748),(661,1139528366354800704),(662,3579082731499056005151),(666,572024229798355023),(672,15100821661),(675,262474118076966323544475885574),(684,139653010940118),(686,1071984270166769830),(692,140204712927451),(697,1148524020133937302),(699,135252212596871),(700,572025878663061551),(702,1013431975908974737),(710,436884901674221599),(712,4501496501875354517541),(716,292763115588919313),(717,990892534208200836),(718,83017289097254),(720,950365086773846166),(721,1720413),(722,127008962437301),(723,17614299400531714392582772314750550037),(724,8449478085502700003490),(725,1107991073731813526),(726,164712784385947514907569459099774102970372),(729,1153049061714428077),(730,981893583572369541),(731,15101100189),(734,1008885487811174433),(736,38388006918186353922916405),(738,1148544912331382946),(740,1035953266741813289),(747,9408956492909435781240),(748,1013431426019033128),(750,468429892825538596),(753,1148557008704118946),(754,1148555906574942260),(755,262463237633895815541051154436),(756,1876131),(759,562985691240636452),(760,9408884439714182652111),(764,1121502422369738913),(765,1130504121851306078),(768,1153060607593291949),(770,1144049557564727446),(771,860240859504279581),(772,468396903785209861),(778,139102583545977),(779,1639370194458083372),(780,139103322169537),(782,1310743),(787,140752992198832),(788,1108009217821393103),(789,1135037413527748780),(793,14647106643980540108804),(794,1648386740299874350),(803,1144045712428351662),(804,1139548160719028412),(805,860288146155643045),(806,12953395366),(807,172884213733446485517684422509100114829365),(808,1153045214430683343),(810,9445795929614452318384),(812,4685941425712012869679),(813,981902929958592674),(814,37782769240639187045490729),(841,572025878662840349),(852,17614360195764928077464281604348329988),(853,140754199945384),(859,140202431144086),(860,9150611998933997396054),(862,19647332235249081842548777),(867,7932829615108083712054),(868,16980582625),(871,1044949476652384391),(874,118210117935238),(879,120958561460392),(886,12953395363),(891,85768417058849),(896,1153061708313116862),(897,633901471001066607665733009607),(903,76775866352537745550262422),(904,17114800353),(905,77078097640790622163222690),(910,14161453220),(911,544996034964398118),(914,7932987261437885997188),(917,779210707002597512),(920,1751936540138848260),(921,140203236311206),(922,9445877007603427811493),(923,1787965337157812228),(924,1153027620096827559),(925,1751958533056086060),(926,1823994134176776196),(927,569510755494376892792799674502),(928,99516138307731),(929,887268507200053349),(931,3252501),(933,3318037),(934,544992186538844167),(935,144295842289544234200470197633010444263441),(936,118780872779649556926545964),(937,3252503),(939,3318043),(940,21103644531929143198848045331077283846),(941,3252517),(942,5192905994554511962466671706570914),(944,3252519),(945,252559716987521837668862312452),(946,9194160144),(947,1769972931565568044),(948,9408839382824302059682),(949,1783483730447679532),(950,10737664016),(951,1819512527466643500),(952,1842030525603495980),(954,14499618272979467206722),(955,562979093835259945),(956,311992928795602618697247981598),(957,4685909894469522219040),(958,68723436593188),(959,1679539),(963,21104029967045927035778136684175474718),(964,1135037413527888044),(965,562985690300915729),(966,3252549),(967,1148524020133863584),(968,222656205463556),(970,127008962699430),(972,1044962121035686024),(973,3318087),(975,14942340130748496445506),(976,1824007332880343058),(977,14610298737421724516418),(978,5172633493308538060455092182204438),(979,3318097),(980,936854835097075848),(981,32039854998555396720312336),(982,140752589668545),(983,1010196854899879905402200621122),(984,80273342496875),(985,756685010740740136),(986,2028404386586195586886435954900998),(987,15101313217),(988,1026900988382969956),(989,127008023117957),(990,292763115857453076),(991,2150170653798176453410861072367660),(993,118209782169747),(994,122060220711091),(995,468430992672546863),(996,1134987379439861884),(998,311994440469399473598249353220),(999,1143994578694602878),(1000,436884902009823263),(1001,4685909879623765975069),(1002,963850593599782998),(1003,819735405523927094),(1004,1035908187637710950),(1005,1008886589873487968),(1008,619044376919349009560303075368),(1009,4686035998006323879967),(1011,8781663607213365256334),(1014,69825297080351),(1015,1040435979809554582),(1020,864776896872185889),(1031,1148557009711014095),(1038,15503482966),(1043,12953346088),(1048,8523125425466923597956),(1049,80273342496798),(1055,3837197511650619736100),(1061,544994935452770340),(1063,12148080787),(1064,140752589529248),(1066,463926289976598566),(1067,9408979023550479835298),(1068,1148544913472233662),(1070,3984965149811403989012),(1071,9408974512256620175567),(1073,9335092958717722132648),(1075,140204712927394),(1076,1335348),(1077,123708817023136),(1079,1153061707910340784),(1080,572024230267854903),(1081,123709890871459),(1082,3579064714899979952159),(1085,1139536612759666850),(1086,140202833854684),(1087,1148524019999588512),(1093,9408978994413287415970),(1099,140203236565190),(1106,15503990919),(1112,140752589652125),(1117,1108007568822427798),(1118,864791743903596608),(1124,4686017983609290891319),(1129,1031432077814243388),(1140,391848905400557599),(1142,3984965149812410720297),(1143,17114833145),(1144,3837377668281373466665),(1145,562985691710398496),(1146,1802387),(1147,14429716615),(1148,17614238573116594006839822205619388460),(1149,495452590638030889),(1150,1134992872366907445),(1151,887265758219149348),(1152,1116972980930379896),(1153,3468384250457051414550),(1154,15369633928),(1156,12953239697),(1161,120957152002198),(1168,1744450652739608897727085804568580),(1173,571987392802840598),(1174,1720389),(1179,14610298723676822274079),(1184,6198678032995133693992),(1186,67403001496340026037870647),(1188,16980385949),(1192,292766964819165215),(1193,292766964819157021),(1194,8265105215405815439414),(1196,626473226892776309469433274421),(1197,69827377741886),(1198,572025878461472799),(1199,1044962121102794887),(1200,9445602263833949544608),(1201,1044962120096473257),(1202,633902075611568394063201288385),(1203,1148536116574019782),(1204,4464575975085928947734),(1205,572025878662799391),(1206,1071984270166614182),(1207,1153061708313116883),(1209,572008833413799958),(1210,423386749323337750),(1211,2056412),(1213,34088551882774),(1214,391847256133115935),(1216,1148539965200285846),(1217,69827377725500),(1218,38085258972469627871150124),(1219,1720453),(1220,2056325),(1221,495453140528439366),(1222,1148557007965921468),(1224,9408979023550479769762),(1225,140200686117036),(1226,106113677393950),(1227,140752589668572),(1228,140204712886460),(1230,122105418783585388640698400),(1231,2040039),(1232,1148524020133961863),(1233,4464548966684452061216),(1234,100615448461398),(1235,17181909161),(1236,3837386693622905561120),(1237,127008023134358),(1238,4612140932571314167849),(1239,15101214925),(1240,436884902009708561),(1241,1228933),(1242,292766963879632913),(1243,9371909813097198190624),(1244,8486529217774857560160),(1245,106113676853276),(1246,88521222651934),(1247,675614715191476252),(1248,74357756485899307592335528),(1249,16577429685),(1250,1148557009912447198),(1252,140752589652128),(1253,30240126828564),(1254,16712007863),(1255,14094213253),(1256,140754468380829),(1257,262470492037476332793191841836),(1258,2040037),(1259,8412287321841152483393),(1260,17181909175),(1261,12617949331),(1262,16712122537),(1263,1153027620231151785),(1264,968383332164452484),(1266,14765301893),(1267,1802455),(1268,1148522370866495638),(1269,108864805601361),(1270,571992889555673105),(1271,1026920232789541001),(1273,16980263069),(1274,12617965749),(1275,127557107761288),(1276,140203236532443),(1278,1679517),(1279,9445881489758954471581),(1280,121509860581509),(1282,1148522920622260386),(1284,963858837386477632),(1285,88521222914112),(1286,88521222914078),(1287,15570641059),(1288,178128199131145),(1290,69825498669118),(1291,116010759012502),(1292,1040455223410835663),(1293,563000534513254429),(1294,141304223498304),(1295,17114800321),(1296,135252682399907),(1300,15101288658),(1302,12953297032),(1303,83021986971678),(1304,14429905059),(1305,139100503318685),(1306,4685909879624235933725),(1307,4464548966684451979286),(1309,9076816020391130185906),(1310,563017029805056029),(1311,563017030140600349),(1312,32989040254996),(1313,563017030140657693),(1314,10738647185),(1315,121508719468666),(1316,127558449922184),(1317,571992890495352870),(1318,59927746158624),(1319,4611978782643293773853),(1320,17114833101),(1321,463926290647785513),(1322,15570935944),(1323,34088551882790),(1324,562979093835186205),(1325,1605779),(1326,274854729019115366590001463342),(1327,572008834085085206),(1328,38387195238940657437827113),(1329,118210252169382),(1330,571992890025443359),(1331,572010483352469535),(1332,9445881522749001547998),(1333,32039854985043497856811012),(1334,1139514621721690274),(1335,572025878662881309),(1336,32989040255012),(1337,554002134774620196),(1338,12282405028),(1339,882798446905458823),(1340,12148162621),(1341,9224480046622017282231),(1342,127008492937414),(1343,571992889958408224),(1344,3837377660034230853670),(1345,1148555359436914881),(1346,571992890495377446),(1347,9408979023552426246306),(1348,9445602261083559821469),(1350,1153052362061512877),(1351,77380550686333686760734924),(1353,562985691106377760),(1354,3837386691972967055367),(1355,77380550686333686760472748),(1356,140204712960220),(1358,1117012568181407864),(1359,103366375415972),(1361,14429905032),(1363,4612172464368527114300),(1364,869298644079460514),(1365,851279847053607069),(1366,1157565308946088000),(1367,1040449724644516002),(1368,12148162733),(1369,797212457570738214),(1371,1139536612759552162),(1372,574474000446755190729370959959),(1373,391848905400434719),(1374,9445881522749001547966),(1375,38387896237737305700835372),(1376,30240126844950),(1377,88859811125191751070040070),(1378,572017632325672991),(1379,563000534983155732),(1380,572025878662783005),(1381,1157563659410440256),(1382,9371909852130196578344),(1383,4612122915975593189405),(1384,8523260544995784310824),(1385,8191336271656999207062),(1386,8523395679379461947524),(1387,292764215905927199),(1388,8560329699923728597126),(1389,3579082729849721446429),(1390,135254830145686),(1391,454892702778236933),(1392,1384608),(1393,77380661429848523801231567),(1394,553994437119369286),(1396,9298023809293577765020),(1397,8117035822322813411369),(1398,67703646360091815297081385),(1399,1761476),(1400,572024228724351007),(1401,116009349562505),(1402,144296838723723621971026709771024144056324),(1403,1153052362061488304),(1405,2150128559605231334346751075393563),(1407,139653010940109),(1408,34088820334630),(1409,127008694296791),(1411,74961592138865116760277112),(1413,118209782268051),(1414,1139531664957227170),(1415,314470321470415540720478142508),(1416,1004372540053184550),(1417,1071986468787331217),(1418,887309742778802308),(1419,69827377741871),(1420,99517749002373),(1421,572025877991710751),(1422,1148557008704381135),(1423,1117016417478754424),(1424,1148557007093506231),(1425,1153060609605869629),(1426,1153061707440578720),(1427,1153045214095073440),(1429,1310853),(1430,9076870067985174544455),(1431,4990044759106894469245882782638142),(1432,1605725),(1433,139103053660256),(1434,140752589668557),(1435,9445602263833748193440),(1436,1040435979809603759),(1437,140204712624301),(1438,4095636594410358423596),(1439,1148524020133937318),(1440,1153061709118496958),(1441,76471679385118692879810695),(1442,1153060609606852796),(1443,32947139744644019507281964),(1444,9076843046387410083975),(1445,292768063793995808),(1446,463901001746030614),(1447,1876115),(1448,77380661366797577248817318),(1449,124807187701924),(1450,15235195044),(1451,140200551833772),(1452,127558852305022),(1453,572025875844210733),(1454,1135012671898640540),(1455,8301904128514842706080),(1457,74356059173768746019111074),(1458,5192928283519737485389627550613638),(1461,1108016912255041711),(1465,1044962121102721159),(1466,117659959222405),(1467,141302345474184),(1468,140203236565158),(1469,1008924524165496928),(1470,139104060448956),(1471,9298023772453628993589),(1473,9408947493955041632418),(1474,9408979012556504391863),(1475,127008694124680),(1477,9408879935012828684450),(1478,1139516821281816738),(1479,1135011022027219100),(1480,9445881518900173586611),(1482,69827377872958),(1483,9445881521098123124919),(1484,572025877991792671),(1485,9297978754048064987190),(1486,77380661294713593186762816),(1487,963869838073323654),(1488,572025877991768095),(1489,140204444549335),(1490,16712007895),(1491,2040033),(1493,1116993323036344440),(1494,391847256133091359),(1495,391848905400533023),(1496,8560329705973257527465),(1498,1148541615004549255),(1499,1153061709319733421),(1500,9297879672112920100918),(1501,572004985123282975),(1502,9408884439712974512304),(1504,116011228913830),(1505,9408663734191759048854),(1506,571992890830749727),(1507,292763116058705949),(1509,15101116585),(1510,4685765757837211066397),(1511,17282012711237326575327518455906025508),(1512,9445881513402145570985),(1513,563009333223759925),(1514,1144014365272825887),(1515,8560113498003617153156),(1516,1049456374747553926),(1517,4464548962834684764191),(1523,120957151789188),(1524,824251100920053800),(1525,562985691240456221),(1527,292764215905869853),(1532,4612172464368527310884),(1535,9445881522749001416894),(1536,47832447107091),(1537,12617998517),(1539,15101075592),(1540,9297839136966555172918),(1541,47832917008403),(1543,1108016365720846502),(1544,122106193731488467680346156),(1545,3837386691973973729321),(1546,3837386693623241170985),(1547,140202162667727),(1549,981897982156210240),(1550,69822679752751),(1551,391843407506776071),(1553,9408852893623519715490),(1555,4464548966684452077590),(1556,16912310332),(1557,68725651243067),(1558,68725651234845),(1560,69827176046639),(1562,1148557009039663292),(1563,37480722203628425615786028),(1564,37480722203630075017445425),(1566,15503966423),(1567,8523702366),(1573,30239858483222),(1575,139652338819167),(1576,1761485),(1577,68725651284027),(1579,127008492937366),(1582,486445391383175204),(1583,31435871780665638412476448),(1584,139101174423733),(1589,468429892825489444),(1591,815249400767201437),(1593,69825297129531),(1596,1071986469256954001),(1598,12617949344),(1599,1143967638042107934),(1600,572005537026596895),(1601,103908211408928),(1602,4686022487208985485344),(1603,572025876515348512),(1604,108312969494662),(1605,562985691508899871),(1606,9335119979764321132676),(1608,563017029805154349),(1609,1148555359436914878),(1610,572025878662856735),(1611,122604070346814),(1612,14765711556),(1613,262463237855265752723526688774),(1615,106115355779234),(1616,9408965512753543913662),(1617,118203875909655),(1618,869294795519344656),(1619,8264965586775809491040),(1621,1135030266031128732),(1622,1148544911525945506),(1624,8523265057398753345686),(1625,631425590922509368908993396908),(1628,1139516820879065248),(1629,1148553160413692070),(1630,14905446628855839596585),(1631,1044962122311065775),(1633,981902380337037398),(1634,16980025501),(1635,7895778489426351145015),(1637,562985691509088288),(1638,9408947493957323702462),(1639,118211594346631),(1640,572025878461554743),(1642,21103644601263457654040081686669410348),(1644,468430992873914404),(1646,463926292258414633),(1647,2576128491667288936085707345477676),(1648,1720525),(1650,1044962121573073032),(1651,127008023117960),(1652,136354073288824),(1655,4685909894469521760285),(1656,2576128490155799620174094440783916),(1657,37782953690066077199343648),(1658,1108013067185807526),(1661,463926291654434857),(1662,4612122919274195189789),(1663,106113677393948),(1666,1008928926910300366),(1667,16845807780),(1668,14905446628856175190060),(1669,70126220933327874010955926),(1670,562985691710226461),(1671,4611978782641884487709),(1673,1761413),(1676,4685936917165052977193),(1677,1144037465621504209),(1678,15436906723),(1679,127557309087877),(1680,3837377666631099293704),(1681,2040054),(1682,2040023),(1683,12953493673),(1684,15638126791),(1685,1076417492459233318),(1688,1040435979809603750),(1689,69827377872990),(1690,9445881521099197178046),(1692,9445881521099733713071),(1695,17114800297),(1696,17114800360),(1698,91813382119474),(1699,292764215704543254),(1701,463906499438460975),(1704,292766964148076561),(1706,140202431144134),(1707,819750800968704151),(1708,1148553160413692102),(1709,1153045212618539184),(1710,68725651431484),(1711,563017030878896181),(1713,108313439436965),(1715,2040001),(1716,1035950524204638342),(1717,756685010942066728),(1718,136904768397476),(1719,981897982156128310),(1723,1153060609606852828),(1725,14429905056),(1727,2039991),(1728,15101100201),(1730,9297915703655429546024),(1731,7932856639454627004456),(1732,1067410293070250052),(1734,887301495367712808),(1735,4686035998007867203613),(1737,995408230879887496),(1738,10738606213),(1739,16980582646),(1740,118209782030471),(1744,14429520007),(1745,1310855),(1746,1026920232789540996),(1748,3579064714900986667039),(1749,7010586998011977678982),(1750,135254360244374),(1752,127556637491333),(1754,74357424264358147300638888),(1755,140204712665245),(1756,139650796011693),(1758,8486529194685113376822),(1759,15369732306),(1761,1035925232349929606),(1765,572010483352567839),(1766,4612122917624928198688),(1767,563000535318634528),(1768,140752589668512),(1769,572025879535558743),(1772,108314513285254),(1773,1153061707239112879),(1774,571992890360979485),(1775,562980193548083220),(1776,1802373),(1778,16711950505),(1780,1843419),(1781,1144037465621504206),(1783,135255434215631),(1784,1148545463832297679),(1788,1153061707440578750),(1789,71335183677961894102401192),(1791,572025878327336989),(1793,1044962122244219013),(1794,3579082729849721454623),(1795,463926291520200745),(1796,12953297046),(1797,981890832444645522),(1799,1876178),(1803,9408956494009484279928),(1804,1148524020133838998),(1807,79171347292193),(1809,1139548160517439645),(1810,562985691106394148),(1813,16979828869),(1816,1108003719927685270),(1817,15503909014),(1818,2072825),(1819,292768064196575261),(1820,2089209),(1823,292763116192899092),(1825,4685936901221664596009),(1826,4686035998007800373303),(1827,16980304077),(1828,16980304029),(1829,1876188),(1830,1153060607593439420),(1831,725132872629583960),(1834,571992890830938160),(1835,118209647952019),(1838,9445804952206936891567),(1839,1148557009039925468),(1840,1153061706366836926),(1843,83017289097266),(1844,1153045214430601409),(1845,1153051262549876912),(1846,15369691343),(1850,436884902144081949),(1851,1044962121103302792),(1853,4464548966684787662880),(1855,563017029805056045),(1856,981897982156013608),(1858,563000534513369133),(1859,3247018815224130453511),(1863,8781695141205171814550),(1864,8412679160296561352741),(1865,15101214877),(1866,67623992074276),(1867,15101255837),(1868,74356059200793093166407842),(1870,121504558719036),(1872,562985691710218269),(1874,127555161366692),(1878,1008926177124515936),(1880,4612122919274195460125),(1882,122060220588179),(1883,454892702778335252),(1884,20771682440423528494610438377968091180),(1885,71637415128336662732808358),(1886,1153060608667254963),(1887,1067474069577007261),(1888,1108003718585311410),(1889,118211661512887),(1890,14899929271),(1891,119687567288493311217205314),(1893,633902378433319108630298624204),(1894,16616688747296235092697038377055305734),(1895,1114135),(1897,14429610120),(1898,6198808639032118452264),(1900,1026921332502495364),(1901,9371909829592087273534),(1902,563000534983155748),(1903,572025878663061566),(1904,88517128732700),(1905,88512699531280),(1907,1153051262079860905),(1908,262474118076930293647676858374),(1910,1108003718115508390),(1911,463904850171043881),(1912,12282232979),(1913,4464575966839121977352),(1914,21104030036374498170841165133007650847),(1916,69827377856604),(1920,135804988334248),(1922,571983612631092202128739598423),(1923,14905541226988472623148),(1927,423386749323370515),(1928,123705863176220),(1929,1013431975908999325),(1930,118209782218888),(1931,292768064666312721),(1933,633902378359595182179548192902),(1935,572008833883758630),(1940,4612109407376003186714),(1941,15369732315),(1943,454899300049502253),(1945,869299743725289634),(1947,633902378470293655521213210786),(1949,10847144930335655264275),(1954,490925348289396781),(1957,572024227247915055),(1961,7084410011351044702364),(1962,1824030971037630470),(1963,77078171598925696362324088),(1968,16980582569),(1969,4464566955791106752548),(1972,572024227046481959),(1974,8560325195776425787526),(1975,571987392802971689),(1977,1035927981732978822),(1981,9445602257236074447005),(1984,1116992771199787031),(1986,486445391383273513),(1992,9445881522749001294014),(1994,15503843494),(1996,1076487319165960318),(1998,10738647173),(1999,9408979015856448610466),(2000,136349240860792),(2004,1040437629076996243),(2007,1071984270166843558),(2011,9445795937860856701104),(2012,9408979015856448528546),(2015,9445795942808659026095),(2017,574473998380409084658464571447),(2018,1044962120431427623),(2019,3579091737048439324689),(2020,2150098845719558045365482201071620),(2021,2576128490155799620174094575067180),(2027,31435871780661240298520599),(2028,127557309087879),(2029,123709689569413),(2032,8264961069979492089943),(2033,1035953269896061033),(2036,9371981909726180876393),(2037,124807321936022),(2040,16980385952),(2044,1153060608063275196),(2046,1139532215585407016),(2047,16979828883),(2052,1157564203729944616),(2056,67405252188283597323616392),(2057,1139547059999326328),(2058,1139548711078707320),(2062,454896551404675113),(2065,32989308690452),(2066,571983612630984097595338186774),(2067,9150125540348340396085),(2068,1116962534629826615),(2069,1859804),(2072,17614035657403322253988199937570127876),(2074,423388398658183190),(2075,126112335646474244),(2077,122406174444905658178387972),(2078,292768063861022749),(2079,572004985794387999),(2087,127557241979016),(2089,16980385985),(2091,144296839433669864773165352837227412168722),(2093,16980336836),(2094,3468384250458058186783),(2095,17614339905927684190041041413173665798),(2097,65894242622850078675615876),(2100,127008761307319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2724523 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc0f3818117ad 0x10b614085f70dda 0x125c281c1a10ccd 0xfc436f89870f12) (w 0x13c436f43f18faa 0xfc22c5c4d10ef6 0xa5c16282c316d6 0xb2455480d901ba)) (q (w 0xe2c2218f0110c2 0xe642c583950faa 0xa5c09689f5063e 0xb0e06c80dd0616) (w 0x742162cb2b0fa9 0xc84162858b089e 0xb0c15780d901ba 0xa5c18583cb085a))) (q (q (w 0x26cc76c42c38012 0x16a41e782ce858b 0xb166938865058a 0x125c3c48b6b0a05) (w 0x2ac41cc83951552 0x1b7c78089871656 0x10b43ed8443055e 0xa5c16280dd01b2)) (q (w 0x2402782c310ca 0x277c6568dc28587 0x13a465542c5873e 0x3a64167cb650d0a) (w 0x268459f82c50642 0x1a741b287170ed2 0xc2e14b8865124e 0xa5c38b82cf0ed1)))) (q (q (q (w 0x69c18f8f330642 0xb3e0b18aa90366 0x1f2c3ba86130ecd 0x16e42dd84510c6a) (w 0x1b4c616866d0d6a 0x208c49e84fd0dae 0x251c4838fe9129e 0x8b459c81a7059e)) (q (w 0x64c0b18aa91e66 0xc84175830b052e 0x2b6c42242cf863e 0x2d8c27e86a31232) (w 0x22044a7811d1046 0xc8418f82cf167e 0x2a7a167c30b052e 0xc2e02782cf006e))) (q (q (w 0x268459f8a210589 0xc2c34e83650e2e 0xa5c02782c3059e 0x177c04c42c38012) (w 0x2661b2847f0b66 0xb0e0048c610585 0x222162c9cf031d 0xb141158987029a)) (q (w 0xd7c64f8f330132 0xd8c55b8cb90d0a 0x188c37385210dc2 0x3eda04cc7231e66) (w 0x262162c55b08e6 0x55a04cc2c30542 0x188c04c85f712c6 0xd7c3918f33193e))))) (q (q (q (q (w 0x28c4430409986c6 0x2e3404c41578002 0x243a04cc36302ae 0x448542cf8002) (w 0x5c06c873e8617 0x56458684e51c16 0xe7c3ae8c9f0cf6 0x1c8c04c89df1972)) (q (w 0x2f5c2728de0802f 0x1fbc0ac810101d2 0xe7c13d8c9f1f52 0x177c3918cb9028a) (w 0x1b0c64f839e8203 0x1c8c04c80170202 0x154244809a802f 0x1a2c12a866905a2))) (q (q (w 0x32fc31d81b50c4e 0xe7a04dc5df0d42 0x1c8c00b810184e2 0x1c8c04d40178132) (w 0x3a4462e409b84e2 0xb3c000888d121a 0x196c4d9842282b3 0x188436c868f053e)) (q (w 0x1a8c07084cb1a3a 0xb2c26f8ebc836b 0x2d0c0da8255858a 0x1a8c0b68ec301c2) (w 0x9c43918cb902b2 0x95204dcb8d0136 0x9c4391816d01c2 0x416c66141598d46)))) (q (q (q (w 0x11fc1fc856f09a2 0x198c333846908e6 0x448641b58616 0x1bbc338839084ab) (w 0x9540008919111a 0xc2c62781b50c5a 0x183465c8159025a 0x264391804f0136)) (q (w 0x5c5c6827105d6 0x1a2c4e0409b8586 0x218c6fd86630cfa 0xa8404d85eb0c36) (w 0xc9c04c87230586 0x104400b8b8d04e2 0x5e0ab8017171a 0x2664258a1119b1))) (q (q (w 0xd6a04dc4f903a9 0x35ba0abc7670f02 0x19c46af4159888a 0x7565d38924836b) (w 0xb160b8865d17f1 0x1dc2168c51b0dcd 0x6d4152435b8602 0xe661b58b38836b)) (q (w 0x20da1e5c3631671 0x3ac440543cf9732 0x7c60f8866487e3 0x104631c83e90ab9) (w 0x37843448def1401 0x114459e4423930e 0x11463f18834885b 0x18aa095c4d30255)))))) (q (q (q (q (q (w 0xa6c15944d3844e 0x140e294903489d3 0x30228dc2fd1481 0x8bc0bb458b9e76) (w 0x3140c98d0a82ef 0xb022d4c4ef150a 0xadc00182bd0bce 0x16ee14586bc8b67)) (q (w 0x307c01f45db85fa 0xa2c15b80030876 0x1b54004403f82e2 0x182e4b5882e8bcf) (w 0x176a0c5c4970315 0x2d245b94613868a 0x19760b482a28c77 0x204a347ca731abd))) (q (q (w 0x3f6c68f46bd8a42 0x1b5600a90628d87 0x1b664438ed51135 0x1b7e46a83031025) (w 0x1b52373c3d116a1 0x13d42b546d58036 0xd0c47946ed8a52 0xc1c7a286d08ddf)) (q (w 0x260c08782a48e7f 0xe5e181828b072e 0x3f23b4c51511e9 0xf1c7b640fd8676) (w 0x15262a48e808eeb 0x223c0cffd0dc5 0x1aac00443218642 0x1e1663e80088d57)))) (q (q (q (w 0x15544b3845d14d1 0x215c3c047898d36 0x1a6c24a87890f03 0x1c3435f8001111a) (w 0x1e766b388991092 0x15842a984951955 0x36323f7c89d0212 0x125426480b301b6)) (q (w 0x1e743f78aef0d36 0x183c3d147ef913a 0x2fc74387370f6a 0x1b5c33786b5017a) (w 0xc2474286d31482 0x134456747a38516 0x1e7444d88290f6b 0x2b923cecd671132))) (q (q (w 0xc243d186d3088e 0x1fbc3ce888c888f 0x1c5c4ff479d913a 0x201c42484d904f6) (w 0x154c4fe8e808fdf 0x201c3f788038aaa 0x20165008de08fdf 0x1fbe44e879d0fdd)) (q (w 0x241e9873f13a5 0x514399887f1126 0x64c1a68353023e 0x240c15e866f07a2) (w 0x25d425c8503146e 0x2254444853301a2 0x36dc44d84d11092 0x22344148d671132))))) (q (q (q (q (w 0x1e74403889d0fde 0x1c3442487808e7f 0x1c3634e8b210d7e 0x37843c0cbe901dd) (w 0x201c3cec885028a 0x2214386889b09fa 0x1dfc2b9470d89e2 0x155474047ef81c2)) (q (w 0x22143f781d70aa6 0x27e293809e83af 0x1fbe1b2869d1941 0xc24157c2af0011) (w 0x1a1c35886d305d6 0x27c110889b0fde 0x2234268870d110a 0x27e6b3889903ae))) (q (q (w 0x3ac7ce829f1ad5 0x1f92110c1450ae6 0x14cc2b581371b2a 0x8842688be91052) (w 0x22343868885028a 0x27c4038d671132 0x27e44e873f03ae 0x160c2c285510bb1)) (q (w 0x3a042a5857e83af 0x21440eb84770bb2 0x223c44e871902a2 0x2c6c414409f813e) (w 0x221404f888d08fa 0x75e6b38899009e 0x81459a8c971135 0x13c442809f06ae)))) (q (q (q (w 0x1cb44148d671132 0x8842a489968443 0x8860eb872d0bb2 0x1f9c57d8091024d) (w 0x18b4318860f0c22 0x224c44d8b951df2 0x39b461e85131122 0x20a41ab88951112)) (q (w 0x13c442809f090a 0x15342228d671132 0x31432884f1025a 0x2c9c0a58807099a) (w 0x2460eb872d0442 0x28dc28185b114b9 0x13f4403412789a2 0x1344090856b1c12))) (q (q (w 0x359c44c888d12b6 0x31404f86e9159a 0x15e408f81271052 0x222423e86b31ba6) (w 0x1ba45668445112a 0x223c04f888d09a2 0x4866b388990122 0xfac2638d1f1b0d)) (q (w 0x1734239812107ba 0x3547368fe28243 0x347c203806b0f66 0x17342398d671132) (w 0x4842ac812108b6 0x48604f80910dd2 0x256c23e89e71119 0x49e04f8d671132))))))) (q (q (q (q (q (q (w 0x22143ce80171b09 0x2264278812706ae 0x223c29b86e91ace 0x1f920a5c09f0122) (w 0x15ac0968137089e 0x24444785370296 0x10a453541d7813e 0x15b42ca8593005e)) (q (w 0x201c18b81330c1a 0x1ac433690090a42 0x1bcc50a81271136 0x212444a888912b6) (w 0x14dc239844506e6 0x27c048888f0242 0x3843518dac8243 0x52c0908357110a))) (q (q (w 0x22341ee8e6d1122 0x24444781d709a2 0x20a404f8d671132 0x35406f87b28243) (w 0x17ec3f0414b9c66 0x22143518ccf17d2 0x52c68e812706ae 0x24444785371bc2)) (q (w 0x49e2068495013e 0x37ac26b896b1109 0x12540938ffd1136 0x24444781210dd2) (w 0x13440eb4121813e 0x359c44c8121111a 0x1e1a048c091111e 0x20a2090c95b19e2)))) (q (q (q (w 0x14dc1fd40918122 0x221c36c8952824f 0x24444341d7900e 0xc5e388889c8443) (w 0xfee31f8e5d0df9 0x20a21edc69507b5 0xd2c64a440d8fc6 0x226c1ed889d1052)) (q (w 0x2b1a1edcd67110e 0x38e444e442989fa 0xa6e14d800888b7 0x15aa2a4c2fd1305) (w 0x3c04691455989e6 0x116a2bfc00913aa 0x15fc6b388870fc6 0x250a22dc89b1052))) (q (q (w 0x1c8c300457f8002 0x357c1058e948b63 0x17ee17c8a4d070e 0x22300c0df1c65) (w 0xac4004417b82f6 0xc4e18980088563 0x2218fc31f0011 0xad400442b38566)) (q (w 0x6060c08008856b 0xcda14bc2970011 0xa8419943378542 0xaae15580088667) (w 0x2214cc2990011 0xc6c00443198632 0x60e0c180088637 0x220c3c1870011))))) (q (q (q (q (w 0xa840c741898312 0x6461508190831f 0x22197c32f0011 0x2ac400446519556) (w 0x1c4657480088e1b 0x2239fca6d0011 0x2d4c00447879632 0x1f865aa80088f3b)) (q (w 0x223f7c2a1171d 0x2e7c00448099806 0x20964f780089023 0x22415cc610011) (w 0x31bc0044847909e 0x21364c880089097 0x22427c88b0011 0x376400442e585ca))) (q (q (w 0x216e72b800890a7 0x223a0c7410011 0x35b4004486394ea 0x73e0e7800890ef) (w 0x2243fc9d10011 0x36d400448819b4a 0x110e22180089107 0x22445ca330011)) (q (w 0x308c004438d871a 0x18163028008913f 0x22450cf530011 0x270c00448a396be) (w 0x22a66628008914f 0x22455c2a11d75 0xb8c00448ad9e02 0x22be53c800885c7)))) (q (q (q (w 0x22459c9db0011 0xa841eb43fd87fa 0xf5e2d580088543 0x221e6c3cd0011) (w 0x27400445a58b4a 0x16ae6838008813b 0x2238ec71d0011 0x17e400440b98172)) (q (w 0x7ae0f580088bf3 0x221dcc3b90011 0x13a400445a18b42 0x138e271800889d3) (w 0x243a004c0810011 0x2acc07540818896 0xd4c3b740eb874a 0x1cf43aa80d7069a))) (q (q (w 0x13c4854755801a 0x22d426a8914916b 0x368c3ea44d59216 0x13f426887a2916b) (w 0x14bc22385668f47 0x13f436986030f46 0xc2415b800309a2 0x1e8e1a18384888f)) (q (w 0xc6614c83190565 0xd6a081c4e50205 0x1acc77a435b85e2 0x1cb41408ee689cb) (w 0x7c06d84cc916f 0x23464f385110a0a 0x20ec3f383570735 0x12941e387d900aa)))))) (q (q (q (q (q (w 0x144c49d893d118a 0x103c24288d113ce 0x18a43518a19099a 0x261c20e439b892a) (w 0xe6c1f58165092a 0x2bba1cdc8d10a9a 0x21cc00a841d8766 0x1444468839b0036)) (q (w 0x304a1cdc9e70a0a 0x1c12266c2bb0cea 0x232314c6fb0726 0x53418f8229079a) (w 0xad401e87e1028a 0x62459580750792 0x1b142a986fa807b 0xbac74e408d8d36))) (q (q (w 0x14442828c1a8453 0x1c1634082b0879b 0xafa266c19b0999 0x26923f3c199019a) (w 0x372c41a48739656 0x245a468ce391232 0x1af617e82fb0d7a 0x185a46fc2fd0235)) (q (w 0xbf43698d5f0866 0x40638b81008c2f 0x241e157868d1c1d 0x301c02d8d9309c1) (w 0x383c3ea8af301e2 0xf147258b4f007a 0x218448383210646 0x359c46a403d91aa)))) (q (q (q (w 0x204c168891692af 0x407417582fb05fa 0x22fa168cf850c1a 0x223439382d113b2) (w 0x3794486899f121e 0x22b435642d1922a 0x21846f286ab07fa 0x24544ab891505a2)) (q (w 0x245205ac915016a 0x22bc4c142d193ba 0x19fc2d182d10d02 0xbf446842d185a2) (w 0x245405a890b05a2 0x34fc48a42d191aa 0x245a168c2d11232 0x1ca448a82d11ec2))) (q (q (w 0xb4648a89a7122a 0xff648b8e351229 0x255a468ce391229 0x24641fe891508a2) (w 0x258e05a890b11a2 0x313c2fc83f711a9 0x2d448588d11232 0xfde48a896307fa)) (q (w 0xfdc2fcc96b117d 0x242c1fe88d11232 0x24621fbc835016a 0xec448a43fd91a2) (w 0x66c54283fc92c7 0x267c4878963117e 0x258e168888d122a 0x258c48b845107f9))))) (q (q (q (q (w 0x1aaa1fec0b51216 0xff416889170e36 0x17e451742d1922a 0x3bc5958919134a) (w 0x2d448582d111a2 0x2d648a895707ee 0x25ea168c861087d 0xb4616883390c3a)) (q (w 0x1a942e980810d71 0x8f452b4081911a 0xb441d643f78472 0x31407543ad9232) (w 0x204487819b1582 0x1c5c1d28271195a 0x223416882b710c2 0x10fc1d68919016a))) (q (q (w 0x383a040c91910c2 0x2d3c45a40eb8e3a 0x22fa168c0eb0312 0x1f521d6c57712a6) (w 0x19fc40983ad0312 0x2d3c7258e0f022e 0xf417580eb0556 0xf6483883505a2)) (q (w 0xb04024829301ad 0x66c2e984cd1496 0xd143b58b3d0ea6 0x35e43083508093) (w 0x17dc2f58e911435 0x16240c985b881d7 0x18b448682939c32 0x378437e8dbf134a)))) (q (q (q (w 0x155c68286c509ce 0x1a7406b890f06ca 0x330a155c71710de 0x2e5c5ce86c5087a) (w 0xb0c075886f0556 0xe5442b891709fa 0x13c26a871710c2 0x51440980b50d3a)) (q (w 0x277c3ae40eb91aa 0x7b403b89a48557 0x174c2e7888d121a 0x2d41ca80eb0b9a) (w 0x1a7406b82ab121e 0x218446a871706ca 0x1dc3c7844c80ef 0x21841b2869d01ae))) (q (q (w 0x20203bc8d50e2e 0x112040c8bf0dd2 0xaec22581951d22 0x239c488833906ce) (w 0x35e45f828b111a 0x34d448b86b1147d 0xa2c3f380d7021a 0x18dc45f888d0e2e)) (q (w 0x7d43ce84fa81af 0x198c54b84d30446 0x7ac01e85c50bbe 0x32b434c863701ae) (w 0x282441a871710c2 0x235404081451026 0xaec14482ae81af 0x327a075c39f0672)))))))) (q (q (q (q (q (q (q (w 0x1c5c43080eb1012 0x1b5c1168eb881d7 0x3ac17584dd0da6 0x13f442a8c2d19ba) (w 0x7ac01e8917121a 0x66c47388611222 0x5bc3aa40eb911a 0xd4c063804502d6)) (q (w 0xa2c7778ac10fce 0x35c487819b01d6 0x282441a88e71222 0x235404081451026) (w 0x3a9206bc8bf111a 0x2bdc7cf862b0446 0x18dc5c58bd10bc2 0x3ae140871710c2))) (q (q (w 0x295c56080c70ea9 0x22ac2ca819302ea 0x2a542fb86630c1a 0x24342e7858915be) (w 0x20d438b88e71222 0x2d41dc828b0502 0x51440980eb121e 0x341479541ed91aa)) (q (w 0x264c3808e611986 0x198c3348af70c3e 0x54438b81ed0bda 0x3db20f6c8d50502) (w 0xf14326807f14ee 0x1932168c0eb0bda 0xb44486871f0326 0x3ac48781ed0c5a)))) (q (q (q (w 0x1dc45f808101ae 0x4aa03bc8d5016a 0x201c73d84d10a5e 0x206446888f0db2) (w 0x233206bc6710da1 0x2412075c80b0612 0x4ae5a785e915e6 0x7b621b84730da9)) (q (w 0x392a168c3090851 0x2d3c24b812b03da 0x144c185412b9c1e 0x207c564894c83db) (w 0x6c23986ce86a3 0xe5423f8082872b 0x126424b86d4872b 0xee633e8ccc875b))) (q (q (w 0xda1fec7171a71 0x10a619c8a051db6 0x2d8a21bca050df9 0x112e14b88830366) (w 0x113636d8fbf0e7d 0x114635f86f91e6d 0x226c22d80811131 0x221c403813f1112)) (q (w 0x42444d84fd111e 0x14c408540818ac2 0x13ee2428f128217 0x20a458d809f03ad) (w 0x3bc23e8be9110a 0xe6c6ca888d0002 0x1e0444241d7829e 0x20a444e80a11636))))) (q (q (q (q (w 0x75c2be855108c6 0xe6c446847d029e 0x56c44e40a188f2 0x11e638a8df883af) (w 0x260c27f84f71f95 0x98c19c8479113a 0x1b6409d808b0702 0x11144448895110e)) (q (w 0x11f40008091100e 0x2843f2839b111a 0x221c35989408117 0x22c28a809103ae) (w 0x22e1cd888d08fa 0x1acc0488941110d 0x2861cd888d08fa 0x75e2a5823b1d01))) (q (q (w 0x1764050889d10fa 0x49c414408b8116 0x222444a8bc3113a 0x22c447870d09a2) (w 0x28644282971092 0x14cc05b85dd184d 0x110c41488911fc6 0x2ce405080c517d2)) (q (w 0xdcc04088071096 0x10a40b484d10002 0x221443182970e1a 0x12ac23e808b111e) (w 0x290c40340819092 0x221c04f80e50d66 0xa5c15782eb0102 0x22c447847d110a)))) (q (q (q (w 0x2861ad8d508103 0x20411088751051 0x206045888f09a2 0x2de4e9846b04cd) (w 0x322c1de82310ee6 0x2a4c1c0842b0ab2 0x4e4072cda90bf6 0x88429984d105fa)) (q (w 0x11f444488951052 0x206040808b111e 0x149c30780b70ad9 0x1d6c3b98ec502f2) (w 0xd1c49b83bd110a 0x225473a838712a6 0x13f4040888d1112 0x2fc045888f027e))) (q (q (w 0xbf41688edd1d0a 0x20a4045888f09fa 0x30b436986710d6a 0x22c44784fd17a6) (w 0x2de04f888705fa 0xd0c442880309ad 0x223c41481390702 0x20444684950116)) (q (w 0x221c17e80b7100e 0x1fb204fc89d013e 0x103444340b78a6e 0x22c447809f0122) (w 0x1a8c07083d6813f 0x22744b5882882f3 0x261c3d942218d36 0x223424a80df01b6)))))) (q (q (q (q (q (w 0x88471842638102 0x3a040bc888504c6 0x3384045888f0316 0x27c040888d092a) (w 0x20a40628d46813f 0x22747628981110a 0x1b4c4c184df0ce2 0x221c04f86d91956)) (q (w 0x22c2d189e70d96 0x244040888d092a 0xf542248eb0813f 0x13f436986b50ae2) (w 0x285461c856c82f3 0x224c1dd824314ca 0x14dc689814b15de 0x4ac44888290696))) (q (q (w 0x1114207813f113a 0x13c42908ffd100e 0x2234045888f1112 0x221c04f889b0102) (w 0x20444689e70122 0x20419588988103 0xf6c1cd888e8117 0x22e04088990116)) (q (w 0x20444c8727132d 0x226c5cc83168123 0x221c41480910a26 0x223404088991ace) (w 0x18f47fe408b8116 0x1a4438389c504a2 0x22c447845b1092 0x116a048c0811132)))) (q (q (q (w 0x223c04088990762 0x38dc355409f8116 0x24404f806d0e36 0x116c6b38887027e) (w 0x20444c808b111e 0x365c33f89f28123 0x223c22d8091100e 0x22e04088990116)) (q (w 0x2460408e351131 0x149c44e806d12b5 0x22646b388870116 0x1b6048889b0102) (w 0x22c036855103ad 0x2264048845b111e 0x20444c89d90102 0x24422d888f0e4e))) (q (q (w 0x29c2036c0811132 0x151420940818416 0x11c4bd408b8a7a 0x19c4742404794ae) (w 0x148c1fd831c8123 0xd2204fc47f0c42 0x52e3cb87cb0c6a 0x1ac43368d890dc9)) (q (w 0x8861b9807683af 0x98e5a28c8d0dc1 0x25ec3af83410ea1 0xa2c00280ad1586) (w 0x12a458a85a0800b 0x2b643184a313ca 0x295a168c34d12f9 0x170218bc3551ed2))))) (q (q (q (q (w 0x2d6c608431d868a 0x13c451e434986aa 0xec66f2806c86ab 0x21f21eac6a50169) (w 0xf6e2898a510a2e 0x414c46a83451905 0x90c6f782ce87f7 0x19ec36083bb1986)) (q (w 0x3fe4371847b0c1a 0x81409683fb16fa 0x1c84289890d1392 0x4ac45f83db1232) (w 0x198422e8bca840b 0xf6e2fb84770e42 0x18342c983bb1b01 0xf6e095890d07b6))) (q (q (w 0x2ec40c98a4b117d 0xf7c31c855d1232 0x161c2c482cf163a 0x24342fb83db0cea) (w 0x245482988d50256 0x188472f43db87aa 0xfee2b485071986 0x173c0d483db00d9)) (q (w 0x57416788bf0fe2 0x203c2a88b1d0d3a 0x2434390883507f6 0x2f121edc0b50256) (w 0x2b21fdc835025a 0x4c40f68205179a 0x204c1ed8919106a 0xdcc43085611292)))) (q (q (q (w 0x34145cb43db816a 0x10a603b8918881b 0x22fc48c8cc7122d 0x2354161807703d6) (w 0x220203bc373016a 0x368c05c881115c2 0x242c5048c0701de 0xf61b9803d00ee)) (q (w 0xc84189810310b5 0x279c43488530766 0x79c036407795de 0x7ae19182ae83cf) (w 0x1b2161c5ab0df9 0x257441141838306 0x1da221c8011016 0x1a3415744498172))) (q (q (w 0x11760b2886c88b7 0x112601e806b0891 0x37c03b8d130079 0x2074418403d807a) (w 0x112401e80f080ef 0x1126095892e807b 0x3c4029845b0995 0x1a1c157405381be)) (q (w 0x81c123839e88b7 0x23ec49c424786c2 0x128a23dc62d0c6e 0x18a433384571a0a) (w 0x5ec497806d08f6 0x327c12381870446 0x12ac465843f0e2e 0x227c22d88a7007a))))))) (q (q (q (q (q (q (w 0xa6434682b502c2 0x11ee50f82af052e 0x15ac2998cd91075 0x23ec48e447d89a2) (w 0x11f623e84cb9182 0x246c40b87b51071 0x11f41dd82e28a0f 0x3f8c316812d02d2)) (q (w 0x5ec03685070c6e 0xa6438b8247030e 0xa5c21f814508b6 0x11ec01e889f055e) (w 0x584453884d013a 0x2eb4400447d856a 0xa2423e84fd1016 0x1c5c64f839f0672))) (q (q (w 0x27421f81450532 0xabc14b88a7109a 0x132c01e82b502c2 0x1b4283862d0c6e) (w 0x1c5c123818702f6 0x10fc0a2845b0532 0xa5c453884d013a 0x58444f847b055e)) (q (w 0xb8a21fc03d056a 0x10fc331866707f2 0x1c5c64f82470446 0xad40b0845b114e) (w 0x20da123c2af0532 0xfe646082e39636 0x393a21fc27f0079 0xabc34687850b46)))) (q (q (q (w 0x12ac123843f189e 0xa5c157443f807a 0x232a21fc43f08f7 0x134408e88411636) (w 0x11f66b3847b007a 0x11ec23e83f9124d 0x10fe123803d087e 0x1ce4326898704c5)) (q (w 0xe7c346829906e2 0x1c8c004882b03d6 0x58422d843f013a 0x2582004c247056a) (w 0x240a8872d1012 0x211c0734009856a 0x368c077803d0956 0x2a5a0f5c15115c2))) (q (q (w 0xc7c26e863f0256 0x21b2123c0090646 0x91a131c16516b2 0x241898263193e) (w 0x139c25142478dd2 0x98e7308d050aae 0x18ac2cf87050585 0x376c20c82630cce)) (q (w 0x12ac26e83610c7e 0x24191831f007a 0xc4c64f824703d6 0x1c72123c8690012) (w 0x98e25484a31ac6 0x20dc40a812f0fe5 0x53422742c383a2 0xcd619a856a86e3))))) (q (q (q (q (w 0x12ac62784d11dbe 0x73c27882628833 0x113e493843f9306 0xc7c175803d0832) (w 0xb0c1238323013a 0x2419081eb06e2 0x21a464f83a50672 0x202a189c0090626)) (q (w 0x1dec27e89bb1902 0x1344191809d0642 0x313c2688335007a 0x274190803d0956) (w 0xbac189844f0646 0x91c191809d063e 0xc840f583710586 0x1a4c4a642c38012))) (q (q (w 0xb0c4918313903e 0xc8c04e832105d6 0x359c12381eb0012 0xc7c175843e848f) (w 0x7ac0048323013a 0xb0c38b89268587 0x91a0f5c24703d6 0x1ca418942c38e2e)) (q (w 0xc8c04e832105d6 0xb0c0f582470012 0x320427e8800848f 0x20b2189c4d11306) (w 0xc4c19ac80b1b1e 0x1ed4422431389a2 0xb0c12383131046 0xc84175803d03d6)))) (q (q (q (w 0x7ae0048323013a 0x2094225852508e9 0x22b41318d6309c2 0xc8c01e84ab0256) (w 0x3ccc43181cf0642 0x21a426e83cb063e 0x260f582970012 0x240a888691145)) (q (w 0x1a4036400983d6 0x1a628c8e68807b 0x1b5a0e7c12b1185 0x1b1a0f5c30909fa) (w 0x91e769845d1b42 0x98e3eb8a310d8d 0x3b4c13183ed048d 0x78e0f1806c848f))) (q (q (w 0x1072131cddf1249 0x3b4c6d0807708ba 0x35403b42c38956 0x1a0c54140778956) (w 0x10e475685550be2 0x32b45e882d90bc2 0x18dc38b808d10ca 0x133c6ab85ca85b3)) (q (w 0x25bc1b383650d06 0x15541f488591506 0xc4e38b86990c6e 0x23418985c51d59) (w 0x219438b863705b2 0xce44bd8008811b 0x234485883701a2 0x3ab2046c3651182)))))) (q (q (q (q (q (w 0x32b457b8bbd1cc2 0x23437e86c510ca 0x23638b86370d32 0x23216cc0d11205) (w 0x5dc52b408d8bbe 0xc4e0b8868e82ef 0x26e218fc12b1235 0x27dc75643218256)) (q (w 0x1a242738af31bde 0x8aa1b8c5df10ca 0xd841d1422b84f6 0x405437143618e2e) (w 0x114c59e43cba026 0x330a20ec8710833 0x2a21cc4df0a3a 0x10fe023800b8056))) (q (q (w 0x2c542db444b92f6 0x138c06c80dd0042 0x4ec03787de889f 0x1f7223ac8011066) (w 0x4c409a802100de 0x368c07a80d908ea 0xbda037c12d01de 0x4241b981fd089e)) (q (w 0x1be09680f500de 0x4d63ed81391065 0x3654227ce1f0b79 0x4b406e80d9026a) (w 0x204a037c2f700de 0x10bc12141358002 0xe6c41a42f78c1e 0x11f61cd892688eb)))) (q (q (q (w 0x36e2265c001117d 0x1292232c50508ca 0x133e1d983b7876e 0x13c3eb803f0011) (w 0x8403689010baa 0x18ac0af88b71ace 0x1ec482983c50f72 0xe6c3ea83b303ee)) (q (w 0xfe1d981fd077e 0x7de22e85e1141d 0x13761d9881d08b9 0x4412781d300a1) (w 0x165c10a860f0ce6 0x13443e488f111da 0x24042ea81710002 0x7dc4348d6700da))) (q (q (w 0xeec3d8816503fa 0x1ee401f87db0766 0x1172008c3c509ba 0x416c213403f8bbe) (w 0x359c48086150822 0x1460b1801108ba 0x240428e8c990c29 0x4401f8d6700a2)) (q (w 0xfe26781fd0f92 0x145a028c5f700d9 0x59c43d41d38a9e 0x7de30182a082cf) (w 0x40210ac0090b41 0xd9c1fe410186ce 0x5860b083a0849f 0x2d1a150c69d086d))))) (q (q (q (q (w 0xbf445743a18bfa 0xf1631884588767 0x29721d7c3af0925 0xbf40da43fd8bfe) (w 0x2b600480ac836b 0x1132208c6b31e95 0x5bc81844378dba 0x11660828754889b)) (q (w 0x46a249c945007d 0xb8422d44dd858a 0x1b2170c6870e1a 0x9d4036445b8bea) (w 0x9de13b806c84eb 0x1b20bec17d00d9 0x9ac036417b82f6 0xa06140806c84d7))) (q (q (w 0x1b2273c5ed00d9 0xa0c03645078bc2 0x9b6136806c8507 0x1b203cc07900d9) (w 0x1cc036407f80fe 0x6060c0806c80e7 0x1b20d3c1a700d9 0x6c403641ab8356)) (q (w 0x6be0d7806c8363 0x1b20bfc17f00d9 0x6b40364185830a 0x77e0ef806c835b) (w 0x1b20eec1dd00d9 0x78403641e583ca 0x6ee0e081ba80db 0x6f20dcc1c10371)))) (q (q (q (w 0x7040c641bd8382 0x63e0e0818e831b 0x4820e0c1c1050d 0xa440244121987e) (w 0x786279852c8093 0x1012143c28103c9 0x4ac46c451780fe 0x1fc02884048a33)) (q (w 0x148e34c8d58880b 0xaaa296c12b0f71 0x2e4459f42ab86ca 0x155e34e871706ca) (w 0x2bc6ae84fd206d 0xfdc0cf85b8815f 0x5960b284ce87ef 0x10122acc82703f9))) (q (q (w 0xed60088559076a 0xfa202c5d50a59 0x3e54213452d8236 0x27f428684cf02c6) (w 0x5943ec80110952 0xfc29683090042 0xed409587b9080a 0x240fe83b68043)) (q (w 0x1f3a008c0110042 0x133a010c4930a9e 0x44480899f08ba 0xc3c33b82008023) (w 0x174408d403f8546 0x596386818c82c7 0x7f6140805103cd 0x3d4500828302a9))))))))) (q (q (q (q (q (q (q (q (w 0xf1c6f081e51492 0x1fc0f24201850e 0xede03f81e2876b 0x3cca202c48519c9) (w 0x109e0f18d3102fa 0x4222ec6a31dd9 0x359c46d4493835a 0x9b410344cf933e)) (q (w 0x21e4569452d84ee 0x2a8a2a7c41f082a 0x6bc0f2456980fe 0x15f600787748adb) (w 0x167e03f8051080d 0x2922d0c1af167d 0x301a026c0a9009a 0x1a2c59740a980e6))) (q (q (w 0x31416382cd0672 0x16ae35081af204a 0x16e607a803d0021 0x7722dec1451af5) (w 0x1e4079417d82fa 0x38449588c083bb 0x11cc38785c5818a 0xf8c34f86e90f76)) (q (w 0x26ac1b88ad48b97 0xf8c06a85cb16f6 0x1f6a1b8c8650d3e 0x196a2e5cd1314b6) (w 0x36b468e829f1476 0x1c9455784c90fb6 0x1a8c43283c7077e 0x3ab22ecc495199e)))) (q (q (q (w 0x8fa2f0c9fd0316 0x103c4028d550a1a 0x8fc2078eac847f 0x23446b45e990ca) (w 0x17b650580f48bd7 0x17c606e80d90021 0x4b450686ef1182 0x1fc2f680f501e2)) (q (w 0x1441ef8f6c8bdb 0x17b400783c70b6a 0x107c185892500fe 0x107e2ea88de801f) (w 0x2cdc46045ed8bd6 0x219408d8a5305d6 0x1c5c20f88d70baa 0x235c50585ed123a))) (q (q (w 0x4ac48d800f083e 0x27f42f4830b124a 0x1f1c4c2400f8bc2 0x12cc25682c105ae) (w 0x66c60988fb10aa 0x2aec41b42d78b12 0x1ccc259c193095b 0x175416b891d07be)) (q (w 0x4ac48d86e9123e 0x27f42f484451216 0x3c00488d70bc2 0xf1c17488528bd3) (w 0x167c20480f507c2 0xba6239807f00a2 0x6340b081170f0d 0x11ec14b821f0aee))))) (q (q (q (q (w 0x17a4460869d10c6 0x1784095886505d2 0xdac0de42e9801e 0x35414f8b0b13d2) (w 0x1d403f806b0022 0x23021b5c0e101e2 0x314070891d12d2 0x355435b83d107c6)) (q (w 0x3ab42aa84c68bc3 0x17a635b88650cb6 0xba42face391245 0x26343c48b3285d3) (w 0xbec49288d7155a 0x17de24a82eb0612 0x230407086b71955 0x17ac24a8925149e))) (q (q (w 0x3ab22f5c837102a 0x103c2f085eb1c8e 0x24922f5c99f1246 0x248c2f5830b0bda) (w 0x17ae095891b133e 0x11fc1ca83ef07fd 0xffa1cacead077e 0x17b648e891b11fe)) (q (w 0x1b145cb84df15d5 0x1c5c18485d1072a 0x249448e841f11ae 0x2b8a1cac12b1236) (w 0x23041b283951cc2 0x107c46b8717203a 0xc242f5812b1236 0xc2c1748815124a)))) (q (q (q (w 0x23021cacd411246 0x130c3bf857319f6 0x10f42f684d907a2 0x107c46b871708fe) (w 0x17847568e47124a 0x35044918395081e 0x246c0b885eb123a 0xe5617488650256)) (q (w 0x38410189b3048d 0xc7c24a901d1182 0x20542fb869b072a 0x2bac48d420385d2) (w 0x1b1465544c38256 0x149420645eb8d0a 0x407446084c30bd6 0x246c20f88d70e2e))) (q (q (w 0xc2c492812b0612 0x173417488150406 0x3552101c5f5072a 0xe5624a8cab1a52) (w 0x1c445ae81bd0591 0x1a7414b847b0aee 0x337416b440d8012 0x177c48e840d1182)) (q (w 0x242c185812b1236 0x38e449186e9123e 0xb5e2e6820305d2 0xe54261c40f1665) (w 0xb5e17482d713ce 0x130c24a85e11955 0xe5671c892313ce 0x10342c48c131181)))))) (q (q (q (q (q (w 0x17541ca830b123a 0x324a261ce391246 0x1b1426f837f0672 0x3ab41d684a304ae) (w 0x130c31b87990cca 0xefc1e88aa70c1a 0x122420484070776 0x17543c587f300f6)) (q (w 0x249409583031236 0x248c16b83950616 0x80c00488d71c72 0x3502101c2e9102a) (w 0x6c42ae42d788b6 0xa0c63c439587ce 0x3d4429815509a6 0x1fc52a812b09c2))) (q (q (w 0x80406c83248987 0x1ccc7ca896d1d1e 0x130c5f788c1035e 0x1a642838637072a) (w 0x1fc1b9881510ca 0x2f5c07843258616 0x1fc43284c38afa 0x13860c0886289a7)) (q (w 0x2304269c05109a5 0x2494181832512a6 0x2492192c8150616 0xd0c6f08ea11666) (w 0xdac07888c116f6 0x2054192807f081e 0xc9416b8922864b 0x3bc03c8154864b)))) (q (q (q (w 0x1cc078436b81e2 0x120e24180a28abb 0xba441b82030649 0x3740d68e18864b) (w 0x88c69586628aef 0x7940f381910326 0x14448e89b90afa 0x246c04687170502)) (q (w 0x80c004812b00fe 0xc9446b8d671246 0x10f406f85e88bc3 0xd944c98367037e) (w 0x6fa1b3c717011a 0x3ab476089f707ca 0x136419b855305ba 0xe7c42b821f0fde))) (q (q (w 0x21bc0f281e706ce 0x24432807f00a2 0x1c5c140808d0d36 0xc9446b820305d2) (w 0x291c15742038bc2 0x17642e542dd8946 0x18941c9866685d3 0x3cc323827b08fe)) (q (w 0x2bcc1b18f330cb6 0x135c0b688bb1d6a 0xf741f180e10d46 0x4ac2ec84a881e7) (w 0x235c07983dd1bd6 0x1a8c6d688650406 0x36646d040f381c2 0xc962e2883682db))))) (q (q (q (q (w 0x80c4938371106d 0x79a1b1c8d70012 0x1d46d843678502 0x346403f82c28727) (w 0x2304101892706ae 0x149c1b1891d01e6 0x20dc1c98b7b098e 0xf961ab8eee8727)) (q (w 0x249c028843d906e 0x2407988c10406 0x135e1b1891d11ae 0x3bbc1408d4503c9) (w 0x3cc46080090516 0x135c1b1891d11ae 0x1fc2e984cc89b3 0x248c07988c109b2))) (q (q (w 0xd8c48e88d71ace 0xd8e26b839307a2 0xd8c1c9c357106d 0x80c49380f31182) (w 0x256c1c988c081e7 0x183c67f8cdf1de2 0x46c26e877d0612 0x1f6c0e5826104b6)) (q (w 0x1d42ea81710fe6 0x18403f807b00d6 0x249c004891f11d6 0x246c101830b124a) (w 0x248c079890b0256 0x249a12dc8d71ace 0xc2c492820305c6 0x359c49180f31216)))) (q (q (q (w 0x6bc143426191ae 0x246c2e685d51372 0x81c14e8426850f 0x78c13a826b0322) (w 0x9ae28381af03ca 0x9ac171c0510985 0x984460800910ca 0x235c079812b04b6)) (q (w 0xc2467f80f486c7 0x230414383630236 0x249448d825b04c2 0x248c079830b0256) (w 0x3ce46b80091ace 0x3840d181af142d 0x79414e852c84b7 0x2e64492426188ba))) (q (q (w 0x242c143c30b106e 0x3cc101892701c2 0x38dc770436381e2 0x196c8274393825a) (w 0xad2213c8651d5a 0x113c5e2837105d6 0x126c1f68ad9106e 0x339c244847f084e)) (q (w 0x80c49385cd1372 0xb021b8c12b01e6 0xeae1a283ab1f8a 0x131c24d84571d59) (w 0x101c1d580c51356 0x3cc101892713ee 0xd8c46085df07c6 0xad40968c828757))))))) (q (q (q (q (q (q (w 0x3f22213c18101ea 0x4b41c98381018e 0x11c32c80c501da 0x247c475828b09de) (w 0x3cc1b188c1068a 0xf021c9c203124e 0x109c22ec19b1622 0x8c1d5891d0726)) (q (w 0xd8c4608371068a 0xdc6101892701e6 0xdc61b88b7b01e1 0x337c307842f0b25) (w 0x83c33a82910472 0x2e5425881150582 0x83e359834512b6 0x3e544c183ad0b45))) (q (q (w 0xb0414481930766 0x3c40628345022a 0x83c2e689b914aa 0xdc4485830b124a) (w 0xd8c460812b1236 0x80c493891f11d6 0x22cc008411581e6 0xdfc2cf82eb00b6)) (q (w 0x78c12b865f0302 0x2492148c19303ca 0xd8e08a89231c6a 0x1c6c1b8c45b0d5d) (w 0x31414882c08727 0x23041a286af01e2 0x3cc1018927139a 0xa4608a892308b6)))) (q (q (q (w 0xa2c27784af0cf1 0x4ac48d85890522 0x1ab446086951216 0x3cc4cf891d139a) (w 0x116c10189270d66 0xa4608a892306c6 0x17cc08a89cd1245 0x3c21b1c1151246)) (q (w 0x80c49383450b3a 0xd8c460819b01e6 0x454491899f123a 0x60415a41158522) (w 0xd8e22d86ac8523 0x1254667812b05d1 0xeae01a8aee85d3 0x2dec34a83f51b59))) (q (q (w 0xeae08a83ab15de 0x99406a8ef31239 0x1ec03a87f30fb6 0x45403080f300fe) (w 0x23021d5c3ab1246 0x452174c3ab05d2 0x6f2174c2e900d6 0x2c2c124c2cb0492)) (q (w 0x248a071c29f01c6 0xba448580011c6a 0xa7c12482cc8757 0x1ac03a87db01b2) (w 0x92608a8697133e 0x1d414b816510c5 0x3cc1248923083e 0x249418f858f022a))))) (q (q (q (q (w 0x175410741658756 0x66c2e881c8841f 0x99403d87f28393 0x248c4cf891d0392) (w 0x24940b288c1041e 0x247c475831f0756 0x1840798203124e 0x3ce174890b022a)) (q (w 0x1fa0b2c69706c5 0x78a079c11501e6 0x79208ac1e71ee6 0x72616382cd0c96) (w 0xa7416381a7040d 0x79a101cbc3140a 0x1a44126420f84ee 0x116c07988c10d5a))) (q (q (w 0x1a5c13f424982ca 0x17cc07986ad0d22 0x9fe529831e849b 0x12ac12682871245) (w 0xc2c1fc8924850f 0xb3612689230956 0x2194166807f05c5 0x42166c4ab0b5e)) (q (w 0x33fc01183a91de2 0xa3c3be830900ca 0x6740b8811b0422 0x247c095891b0b12) (w 0x12ac18589250d66 0x241268923059a 0x2302032c28711ae 0xb34032827f84fe)))) (q (q (q (w 0xc8414388d70012 0x1962d7824d1246 0x16aa0c1c18310c5 0x247407988370a86) (w 0x2e8441b428780ca 0xc2c49282c70672 0xf3c46b428f8956 0x12ac18589250012)) (q (w 0xa3a166c24d1246 0xa3e48e80f31e0a 0x25d425e87770859 0x2c5c69982cd01e6) (w 0x19414385430fda 0x248c255830b124a 0x3d543ed4287849a 0xb2c104829f0ede))) (q (q (w 0x31406780c91962 0xce414781b7050e 0x2e8458b87ed11ae 0x2194475854315e2) (w 0x247435086b3123e 0x12ac185892500ca 0x19641b824d1246 0x3f8201fc171007d)) (q (w 0x246a032c0f300ca 0x61c12c81951ec6 0x81a064c16902f6 0x219415a80c91012) (w 0x3261268923045a 0x9643f980c503b9 0xdfc096813b1896 0x32446040cf8702)))))) (q (q (q (q (q (w 0x1e42b640c988f6 0x1c7c3f9891d0a0e 0x95c119822f04ba 0x248c0c1891b0706) (w 0x1bc06482eb049a 0xd1c5a58837068e 0x33a0c1c06f106e 0x20540c188c10682)) (q (w 0x219406482eb0ca2 0x5dc76640c9845a 0x11c1bf8c0b1a96 0x33e1a0828b0b76) (w 0x5de0d7850703c9 0x6140d68ca70405 0x139c0f381e502fe 0x5dc48e871f1236))) (q (q (w 0x8bc12e87f300f2 0x1e643282570466 0x1e41bf8347106d 0x1754540407985fa) (w 0xdfc11a831f02ff 0x33c460807904b2 0x23ac46b80c905fa 0x12ac1858925123e)) (q (w 0x194493824d1246 0x194046892680f3 0xc7a067c0790193 0x60e12689230e3e) (w 0x934491871f1235 0x8f411a812b123a 0x1e40328927011a 0x1a1c06e8572830b)))) (q (q (q (w 0x1c5c2ab86fd037a 0x1a741b281830c5a 0x24740cb8a571182 0x8b40328927019e) (w 0x33e0c280790012 0xa0437e8f7b0bd5 0x8b4432862d0e2e 0x261c00841878d3a)) (q (w 0x38645e080d9032f 0xc2c0c381830326 0x15dc12689230956 0x33c03c8065124e) (w 0x67c52b40cf923a 0x33a0c3c91d0012 0x249c0c388c106ca 0x33e0c2807900ca))) (q (q (w 0x5f20c2c29f0ae5 0xd64008827500e6 0x6bc345868d053e 0x33a0bec5a10aee) (w 0x1944938079011a 0xbc01689ca80f3 0x290417a844c805f 0xbd4811408d9396)) (q (w 0x1a2c28385c2819f 0x5f42d081af0c8a 0x1c5c37e417d8d32 0x1a1c0c981830c5a) (w 0x1a741b285731c32 0x32448e8065124e 0x24062827f030f 0x17aa0cfc0c9123a))))) (q (q (q (q (w 0x1c5c5c186fd13fe 0x1a7443281830c5a 0x2304032892706ca 0x12ac185819f169a) (w 0x248c00480c9123a 0x2f044c34183849a 0x3643ed81830326 0x23041b2818701ba)) (q (w 0x194493819f169a 0x60e064891d0012 0x79c14583090cb9 0xa0402888c1102a) (w 0x249403f84d3001e 0x93449184ab0616 0x3240048065124e 0x3640c2400f8306))) (q (q (w 0x1440bb84c28193 0x60e255886500fe 0x235a0c2c0510769 0x6140c3c00f0966) (w 0x13820c1c1831182 0x364008844f1526 0x61c4608203035a 0x248c185892510ca)) (q (w 0x19449384ab049a 0x61e12b800f11ae 0x1e8a0cfc69d0e25 0x67c4608837089e) (w 0x3c46b8065124e 0x14b4141818704ae 0x60e0c1827710ca 0x2494007841f11ad)))) (q (q (q (w 0x12ac12689230616 0x23020c3c183063e 0x2de42d28193095a 0x17542e9891b123a) (w 0x235c0c18065124e 0x67e1268923001e 0x36061800d0e91 0x32f4011860f0f21)) (q (w 0xe1c0c68c5d19b2 0x322c1d9870d02d2 0x20dc037829710c6 0x3c46b891f1182) (w 0x248c255830b124a 0x1f320d6c91b049a 0x23ec66e8c010c12 0x23ac0ce81ad0336))) (q (q (w 0x248c0c1807900ca 0x246c0c3819f049a 0x348468441b78256 0x1cc406980410582) (w 0x300406187450e96 0xce41dc8b2c8083 0x32c60585270976 0x6640068f0f0922)) (q (w 0x3634c80410326 0x64c2cb8587181d 0xb60b98609005a 0x1e943a584910185) (w 0xe1c50282e1197a 0xecc3868399018a 0x1bc14b838d1916 0xb400688c1106e)))))))) (q (q (q (q (q (q (w 0x6dc48e86990c6e 0x61c0cf812b1236 0x249c48f886511d6 0x3c46b818300ca) (w 0x248c255830b124a 0x3572006c0f3049a 0xe6417087a50bba 0x246c0d6891d0c6e)) (q (w 0x36450287db0312 0x1c340b480c501ba 0xa5c43183d70766 0x249c43288c10d3a) (w 0xc2c492818300ca 0x3c46b80f30956 0xb61268923033e 0xcb40b9892d0b2d))) (q (q (w 0xafc15e81fb0676 0x19bc24686730922 0x235c48f88eb0cee 0x12ac1858925001e) (w 0x148a020c24d1246 0x30e03289270d06 0x324c19c824b0581 0x12e41e885270186)) (q (w 0x19449380410976 0xb40cf80f30306 0x32f46848b008083 0x34441b40c384be) (w 0x2bb4016891d0082 0xb400788d70306 0x10cc1d0402d863e 0x6d456380cf02e2)))) (q (q (q (w 0xb417e82a90f7a 0x235c03c8183001a 0x248c1858925001e 0x78a006c4ab049a) (w 0x1f1c3df400f8392 0x2c3c378898b1a66 0x1652016c6b30b12 0x1952020c61102ea)) (q (w 0x18c134407988aa 0x2f41968a81038e 0x10ec18282f3008a 0x2b7c80e81711d6e) (w 0x18244e540638516 0x942065c45902de 0x3ce34d85530a1e 0x60e02886370729))) (q (q (w 0x24c20c3c53305b1 0x18dc0de41898256 0x15cc343824f0dfa 0x1a6c1b28a6301c2) (w 0x4063f781008333 0x67e1938db9073d 0x7940ef80730321 0x261c16141ad8326)) (q (w 0x24ca0dbc49500fe 0x99477941c98256 0x70612281c083bf 0x42104c151074d) (w 0x5600a801f0036 0xb6c19b8465164a 0x27fc1048d5b10a2 0xa0400481510ab2))))) (q (q (q (q (w 0x214425380148037 0x152c2c0401f82a2 0x11dc00a42098a0a 0x141c1408bbd15ee) (w 0x199a116c63713f2 0x210a117c4810c4a 0x253c49d88cd07ca 0x3bc405485b8848b)) (q (w 0x1a400a40a982a2 0x1a60a88b270a12 0x52125c551003d 0x37442a8824d8a96) (w 0x110400a424f90a2 0x946593849f0b0a 0x127c54784610abd 0x4212ec86b0b06))) (q (q (w 0x79a039c03d00e6 0x242a10ec21d0446 0x7dc4a14223801a 0x3cc04f801484eb) (w 0x1a6c35f8709098a 0x3ce06286a8813f 0x6d606783a10369 0x51c13fc07f01e9)) (q (w 0x2b7c81d8d08850f 0xa3e17d8e751c7e 0xaa62fd85631d09 0x99a15ac60f17a5) (w 0xaa42d642678ee6 0x17bc015828b0b4e 0x5ec10742a98a36 0x83e09f837682f7)))) (q (q (q (w 0x1760f1805d0229 0x1da08ac07f180d 0x141c03f85170792 0xb0e3ca81b107c6) (w 0xda4039852d02ed 0x25b47478d3101b2 0xb2e31b8507035e 0xa840e98277045d)) (q (w 0x6bc2e186830df6 0x1c5428386370d32 0x9b40d581e4845f 0x3f43a241ab8a0e) (w 0x1401580c10896 0x4c45e3400582ea 0xa2c21d80448183 0x66c06380ca81fb))) (q (q (w 0xa2c3f38eef169a 0x307c81b808c8197 0xd9421041318516 0x9e15c80268543) (w 0x1dda166c0091171 0xbd461542db8516 0xb8e00488d885c3 0x3f1a061c0c31339)) (q (w 0x9c281879f0a5e 0xbc41a08d090ed6 0x9944d881d908da 0x333a013c1410836) (w 0x1c5c1b281991d86 0x1b6c02985e68333 0x112c2f7405393ce 0x142c00a42e98a36)))))) (q (q (q (q (q (w 0x5e61818178863f 0x7400980190021 0x6609f81788027 0x2b7405980db032d) (w 0x99a00ec4950d36 0x1fc52a40b3877a 0x65e00a817980a2 0x1fe2133c2db0195)) (q (w 0x314400a43218dee 0x7600e85550aa6 0x180c2ff88710161 0x19041bc80148163) (w 0xc9e33586630d06 0x1a6c5438a510bad 0x8cc59e43378026 0xd6627889e68467))) (q (q (w 0x25341b1c7d31081 0x8fc4fe8a9c86d3 0x8fe0098495182e 0x27a1bbc45b1749) (w 0x50c522409f8026 0xe0e12081ba86f3 0x7720a4c1491239 0x186c19341dd829e)) (q (w 0x35dc27386c11aee 0x4c0038b0d0502 0xe362319010864f 0x38c426484eb1539) (w 0x1a63968068872b 0x404a1ccc9d91171 0xc9c273861b1cd6 0xc9e1b980070502)))) (q (q (q (w 0xe9e28f850d0029 0xea617a83070ed5 0x105457f8805160d 0x404c19b43ab892a) (w 0x1f0c0084337898a 0x1a8c7188395100a 0xe5624a8ccf0756 0x1cfa103c013040d)) (q (w 0x4c5eb43ab8026 0xee60098866876b 0x2c5213cc01304f1 0x4c42543bd8026) (w 0xf3e0098c9e8793 0x32b21fac013109d 0x4c54443f98026 0x10860098f32882b))) (q (q (w 0x178a213c0131971 0x4c198442d8026 0x10be00988568663 0x86a220c0131619) (w 0x4c658421b8026 0x113e009859a8897 0x244a14ac0130529 0x4c15644558026)) (q (w 0xe60098038855b 0x2bca22cc01313fd 0x4c54344618026 0x9f6009827c88cb) (w 0x150223bc01317cd 0x4c228447f8026 0x10de009843688a3 0xd82240c01313c1))))) (q (q (q (q (w 0x4c05643618026 0xaae00982aa815b 0x3ee2165c0130595 0x4c13044918026) (w 0x9ae009826a84c3 0x80a117c013045d 0x4c0be42038026 0x2941298b128027)) (q (w 0x10841128227009a 0x122c0a98279074a 0x15542a7404d8e5a 0x54e80985b0814b) (w 0xa2c05e80bf1241 0xbec4a98840817f 0x21c241417d903e 0x3c54101815504ee))) (q (q (w 0x40a4777408781c2 0x6dc49c894d1196 0x89680e84488407 0x5b44d980e31201) (w 0x6dc10186a301c2 0x183c3f3830e8407 0x252c7c285d10612 0x4ac19b892f1082)) (q (w 0x664465828b103e 0x24e447081b70406 0x24bc4d6894a8333 0x89e1b4881e8407) (w 0x1adc02b80871539 0x232c0708261014a 0xdcc028807f02fa 0x15e4918199044e)))) (q (q (q (w 0xd6409583370405 0x89c02b881f05f6 0x240202bc9230332 0x3543008495130e) (w 0x1a246f7405780ae 0x1a7c07081a30e1e 0x33a4260408787c6 0x148c3998d550d12)) (q (w 0x15e1cd8056814b 0x252a0bec71708b1 0x68e02b81999c92 0x68c101c96b1081) (w 0x16f44658923129a 0x15c11f805711c2 0x11cc1ee859e8347 0x3340638736844f))) (q (w 0x21043f18198819b 0x94e491894d00ae 0xd0c04f88f31295 0x232c420813904a6) (w 0x27e49180570ad2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979533911),(1,1491011),(2,17614340000013242795954800303074934805),(3,141304223694912),(4,1581108),(5,166648580919173126),(6,15033172055),(7,74357498019799896817729576),(8,9798992004),(9,1148544911525994536),(10,14631420108),(11,1144053406526529657),(12,4612122915974184181789),(13,77380661429844673161510952),(14,2089175),(15,1153061707440570561),(16,68010305569533958764396599),(18,468400752277233669),(19,170158797841024167613976429287257915334673),(20,178125984538633),(22,172884213733463819398723349341585698930732),(23,37936842579973),(24,98531291680769657035685929),(27,17047003262),(28,8301904123566436360336),(30,9195020328),(31,257522056795323178491610308649),(32,4612154448320548741165),(34,262463237633904823839481896966),(35,34088551882759),(36,11602018592501537944263003390941408914696606916638),(37,36573585135079029607907335),(38,1013416031312806033),(39,123708011634809),(40,1908776),(41,1157564208965673012),(43,1117010915557834805),(46,70126183936238790938525736),(47,7932847631706153353351),(49,2150192940043060627783320254881821),(50,123153825923159),(51,55830030234717289286803185428972798017),(52,123709488111773),(54,8560081975006121230376),(55,100609676443681),(56,114362498031749),(57,9799016488),(59,1040449720550473860),(60,1153051260872089776),(62,9371513478735655788573),(63,1122344),(64,270246217769164845),(65,127557309071495),(67,1144041313979261111),(69,123315119551120690450546719),(70,2535563670040953260794049395326994),(72,563017579560869933),(73,69825297080375),(74,4422080338314117699579800034803847),(76,97927455969281793736343561),(77,2576175538225075449395465035399212),(78,16912449588),(79,74961665925791925655740456),(80,1012672734978306524923184807953),(82,77078171630455291398111352),(83,515044718053547153251739172996),(84,123708011634728),(86,14765449268),(87,37782510905139217192501252),(88,69826169716801),(89,2150096369234573811413553359609872),(90,14362280022),(91,69825498406943),(92,9195003956),(95,1744450652739608911237885425000454),(96,292763116058697757),(97,1000287590675131501545376759840),(100,140200686051475),(101,2150192940648261366820086462357535),(102,14647012062339440762884),(103,68723436593172),(106,15503909011),(107,68726724984883),(113,74357424376948135702872105),(114,11419163613188379750834852371817402961977720176671),(117,9297978754047796494389),(121,25091328610893871687006314351854501892),(123,36874525164759746403885085),(125,5719953972808401096545890828779538),(126,2150192929464553828238399742648326),(127,986388934245400723),(128,9408974490812586098741),(129,121508518396059),(130,67),(131,490925348289355796),(133,21104030033899525561492944442492354589),(134,140204712976574),(136,418865005472260125),(138,15101075496),(140,906210194384828244073138995238),(141,4612154448317998604329),(142,139646433239129),(143,4612235510914550005837),(144,21104029967045927035778136684175392798),(145,69827377856572),(146,3579082729849251946527),(147,38387305919405649518141471),(148,20771155055679036032582681970187141152),(149,229),(152,20771337584975489112424852647055605764),(154,1139528363938881564),(158,4612122919274195165201),(164,1139537160098857056),(165,970583075800442688314964295726),(169,9335169507267272089720),(171,262462633466165444101101944862),(172,981896881167261750),(173,140202833838287),(174,140752589668497),(175,15101075613),(176,14765301894),(177,4612149944718371233833),(178,16711606312),(179,139103590424764),(182,14429905031),(187,1040432131048800296),(188,1679400),(189,1044930230432989224),(190,140200685994141),(191,4464566958540355608614),(192,90718635196456),(193,140203235794984),(194,11812519976),(195,3579064714899308724255),(196,16912449636),(197,1794205),(198,1026915284114505769),(199,1026911433608568873),(200,1026915284114505781),(203,14631419944),(204,1117010915624976504),(206,4464575992130506661895),(207,77380624540842532445487277),(208,14631444613),(209,9150593985082022166581),(210,8486529200182671515712),(211,100617059360808),(212,292764215100563473),(213,127005338173480),(214,70126110045674199662788647),(215,127005875298344),(216,127004801294376),(218,309515235771033296773925142548),(219,1761320),(220,819750800901324841),(221,1035927981531652137),(222,1035923583015108649),(223,1035927981531652230),(224,7084346956006177234985),(228,17046683748),(230,69827377619015),(231,12214632502),(232,85771571437601),(233,1148541615004549206),(234,138555176222816),(235,76472675504762084393787460),(236,436884902143926289),(237,232759326963664195722418372612),(238,123705125642280),(239,36573806365385931802943496),(240,4612122917624927748127),(241,1044926384022028328),(242,1044931881714384936),(243,1044931881580167208),(244,292758717542432797),(245,563009333559205917),(246,1139532216121892960),(247,2150158271677774314969489882955825),(248,623993719446414914264226988207),(249,307041168638452088749129302044),(251,105561505751093),(253,563017030409134125),(254,106113879048232),(256,8560217082993063272488),(257,9150157086440144248887),(258,9335065928873150455894),(259,12483674284),(260,9445881507354026573984),(263,4464548965035184496669),(264,4686036001857030864941),(265,4021840612566875078672),(266,116010758881332),(267,127558852665489),(269,1148557007093473463),(270,1067480666646577192),(272,140202095419478),(273,15034138720),(274,9150125525504262316073),(275,14430101544),(276,121508719485053),(277,8707732500884695056524),(278,9445881510652963987496),(279,9408879932813133660200),(281,4095636594410358448172),(283,572013781216280623),(285,1843405),(287,1148554258851012728),(289,544994935452770372),(290,76776087740470080383131689),(291,968389377733460022),(292,1121519458960728104),(293,1153061707440709825),(294,1148541615004565708),(295,140754602959008),(296,9445800442560465469600),(298,1139536064412590180),(301,127008022913064),(302,42540448221148541367307540761507537056),(305,76170591209442464239951892),(307,2535563675180659030211035815813151),(308,32038895664264827462058000),(309,69823878667337788918505512),(310,11879702568),(311,292768064196567069),(314,138551350878261),(318,12483698833),(319,1310760),(320,12953460776),(321,11879456808),(323,15100780584),(327,144296507045481852357837894738478954160134),(328,103363018915880),(329,631407757458524277458154086501),(330,120959232352406),(331,12282388532),(332,12550823988),(333,12013690932),(336,9445881489759424348305),(340,11419330881028531043203205921094746582407971061788),(341,77380661402825824176406711),(342,1148545463832027319),(343,12617924660),(344,11946721332),(345,103366039732276),(346,4612140932572455116853),(353,127008962699304),(354,37782916828106973650526249),(355,104465886920854),(357,140203236188200),(358,100059853537332),(359,1139537163924217958),(360,391845606865674271),(361,314474552304838721562902642716),(362,127557309071505),(363,17114800168),(364,3468384250457051414559),(365,562980193548214313),(366,945853786672283700),(368,68725651234869),(369,125351036977204),(370,141304224317492),(371,69517699199327509401837623),(372,4611978786491718869020),(379,4612235524109293625421),(389,1139533865389334624),(390,314474552821518694062750154812),(392,1382790499313735283148478972880297312118784006),(393,37782916828106973918961705),(394,571992890025435153),(395,572024226576769071),(396,102815344336948),(397,139100906020916),(398,38388006918186353922859061),(399,139103053660364),(400,105563586043937),(401,139101174472756),(402,8265109701963415289909),(403,9335169519911655374888),(404,69827377635407),(405,16980582615),(406,2150098843603716459575852614696964),(407,139100905775156),(408,1148557005885464733),(409,7084401006900166230069),(410,55011880748642503492304950),(411,1148557009845149816),(420,122106193817080500637327413),(424,76775939833219781931835445),(426,995364245313331229),(428,1761373),(429,15089999660526313381934),(432,9408708775685859410080),(433,74958086829587017018810397),(435,1044941227429003304),(437,1008911880117469224),(438,105565935550637),(439,269902968640626434001976442908),(440,17181909032),(442,1026879545892315177),(443,16711868456),(444,10537320593),(449,1035927981732978729),(452,572025879400980509),(454,8228180198765087563912),(456,454896551270432809),(457,16980582440),(458,628948501622899006215201931384),(459,4686035980413466746909),(460,1153058406689931318),(461,1843415),(464,4021840609816753848364),(467,14832746653),(468,14610384314609596538926),(469,139100905914420),(470,14161658060),(471,32040039488516880866050069),(472,16711950376),(473,97864924012605),(474,1044935728998449284),(475,127554490236968),(476,17114833121),(478,108314177495172),(480,549710361891531115279700910121),(481,123709421101189),(482,4685941425715099918383),(484,97868213100596),(485,9445872512798282973304),(486,1013431426019229760),(487,12953534641),(490,16711860310),(491,1107991073731559476),(492,1468220762757849094),(493,1139534415144861761),(498,4685936895723972141087),(501,122060220784775),(502,127008023134343),(503,1035945575865442438),(504,450657327018966309875290218550),(506,1148557006153965620),(507,3837386691972967079983),(508,140203236270257),(509,7895931612912455000124),(510,33551455035463848864268334),(513,144296839149656702550584573363150118862852),(514,1044962122244219016),(518,77078319195374289580097577),(519,17114521807),(520,572025876515356719),(521,15053020595190753755202),(522,1153027619761160349),(523,819708464871432246),(524,4095636603756207259692),(525,562985690569449504),(526,2576168107864461350941290377101356),(527,4612231009511999447081),(528,106115691372716),(529,135255433650309),(530,70126220825214540153864254),(531,139101174423712),(532,117656200593472),(533,436900846807654432),(534,140204712976577),(535,1148557009710751933),(538,3837386686477556654159),(539,76473118375285377283366964),(540,9335056925524334592086),(541,3837170492802037260324),(542,67704531835337497878372393),(543,18740379584585983353610261),(544,139102986444974),(545,9371765730346929995804),(547,309521583406448604964677025821),(549,1040437629076996246),(550,2150150837085366486082543937691666),(551,120958561091716),(552,9408979010907908071607),(554,14765260950),(556,1153061705292841117),(557,16712015912),(558,532352604752062255020540092457),(559,932352885542494341),(560,14161166473),(562,1148557009710989532),(566,4612122915974922108945),(570,15100198942),(571,14765047940),(572,140202833731774),(573,12617965620),(574,139652406165600),(575,1843357),(576,118210855846020),(579,140752589652113),(584,1148557008771539127),(585,824250550828695592),(590,135254360244371),(592,17614035657403322253988199937570218005),(602,544994385696464934),(603,2555846072693502838372161886076950),(607,896268008732377110),(613,1139528365683712054),(614,3837386676580274069545),(615,16710942784),(618,963876435411075158),(621,554003234286264358),(622,4612172464368526991401),(624,100614239846440),(625,83022322901044),(626,2576175535806227546357594954498079),(628,103365100068916),(630,1794203),(631,571992890495377430),(637,123709957603485),(640,262472305979671133941301526556),(641,436899197540294678),(643,15638257704),(651,127556637982760),(652,12885721152),(653,562985691240636436),(657,140203236540614),(658,1135030266232430748),(661,1139528366354800704),(666,572024229798355023),(675,262474118076966323544475885574),(676,572025878327337013),(686,10067419176),(697,1148524020133937302),(699,1148524020133584936),(700,572025878663061551),(702,1044961571749560453),(703,68177841971287),(709,5963711797206095015914077228802052),(710,436884901674221599),(712,4501496501875354517541),(716,292763115588919313),(719,13960265768),(724,4706091023448653364388929567383605),(725,69822218163084648164024360),(728,139102986444973),(729,32038821863774984626946052),(730,981893583572369541),(731,15101100189),(733,2398355985748178935849),(736,38388006918186353922916405),(740,1035953266741813289),(749,4611978786491718869033),(754,1148555906574942260),(755,118210117550132),(757,1148556460290736284),(759,562985691240636452),(760,12282159236),(765,562985691106353184),(768,15503908999),(770,1144049557564473396),(771,860240859504279581),(772,468396903785209861),(773,7084121750183130693687),(777,4686035980413466746921),(779,110016861820443816769265708),(780,139103322169537),(782,1310743),(787,140752992198832),(789,1135037413527748780),(793,14647106643980540108804),(794,1648386740299874350),(797,9076843046387410665607),(804,1139548160719028412),(807,172884213733446485517684422509100114829365),(852,17614360195764928077464281604348329988),(862,8154424698183241670709),(865,1044958823239434373),(868,16980582625),(879,7896071240446439505981),(883,77380661366797576711749703),(886,3579078226250094084125),(887,4611978782643293782047),(891,85768417058849),(897,633901471001066607665733009607),(898,16577232948),(902,11946795060),(904,9298023809293376258100),(910,14161313844),(911,544996034964398118),(917,779210707002597512),(922,9445877007603427811493),(923,1787965337157812228),(925,1751958533056086060),(926,1823994134176776196),(928,84672462872628),(929,887268507200053349),(931,3252501),(934,544992186538844167),(935,144295842289544234200470197633010444263441),(939,3318043),(940,21103644531929143198848045331077283846),(944,3252519),(945,252559716987521837668862312452),(946,9194160144),(947,1769972931565568044),(948,15100780691),(949,1783483730447679532),(950,10737664016),(951,1819512527466643500),(952,1842030525603495980),(956,311992928795602618697247981598),(957,4685909894469522219040),(958,68723436593188),(963,97867273379892),(966,3252549),(973,3318087),(975,14942340130748496445506),(976,1824007332880343058),(979,3318097),(980,936854835097075848),(981,32039854998555396720312336),(982,140752589668545),(983,1010196854899879905402200621122),(986,4612231007314452406301),(987,15101313217),(988,1026900988382969956),(989,127008023117957),(993,118209782169747),(994,122060220711091),(1000,436884902009823263),(1001,4685909879623765975069),(1008,15235055668),(1009,4686035998006323879967),(1011,247725470047789063),(1014,69825297080351),(1026,13825712261),(1032,963868736682508340),(1055,3837197511650619736100),(1064,140752589529248),(1065,108314512900148),(1066,463926289976598566),(1069,118207835955252),(1070,3984965149811403989012),(1071,9408974512256620175567),(1073,12282265652),(1079,1153061707910340784),(1081,100616052596822),(1082,3579064714899979952159),(1083,136904768258100),(1086,140202833854684),(1087,140754468184116),(1093,139100503121972),(1099,140203236565190),(1104,7084410009701508677684),(1106,15503990919),(1107,16577429556),(1108,16979828788),(1112,140752589652125),(1113,12617670708),(1118,864791743903596608),(1124,4686017983609290891319),(1129,1031432077814243388),(1140,391848905400557599),(1143,17114833145),(1145,562985691710398496),(1146,1802387),(1147,14429716615),(1148,17614238573116594006839822205619388460),(1149,495452590638030889),(1150,1134992872366907445),(1152,1116972980930379896),(1153,3468384250457051414550),(1156,12953239697),(1188,16980385949),(1192,292766964819165215),(1193,292766964819157021),(1194,8265105215405815439414),(1196,626473226892776309469433274421),(1197,69827377741886),(1198,572025878461472799),(1199,1044962121102794887),(1202,633902075611568394063201288385),(1205,572025878662799391),(1207,1153061708313116883),(1209,572008833413799958),(1211,2056412),(1213,34088551882774),(1214,391847256133115935),(1217,69827377725500),(1219,1720453),(1220,2056325),(1226,106113677393950),(1228,140204712886460),(1231,2040039),(1233,4464548966684452061216),(1234,100615448461398),(1236,3837386693622905561120),(1238,4612140932571314167849),(1239,15101214925),(1240,436884902009708561),(1241,1228933),(1242,292766963879632913),(1243,9371909813097198190624),(1245,106113676853276),(1246,88521222651934),(1247,675614715191476252),(1252,140752589652128),(1253,30240126828564),(1254,16712007863),(1257,262470492037476332793191841836),(1259,8412287321841152483393),(1260,17181909175),(1267,1802455),(1268,1148522370866495638),(1269,108864805601361),(1270,571992889555673105),(1273,16980263069),(1276,140203236532443),(1278,1679517),(1280,121509860581509),(1290,69825498669118),(1294,141304223498304),(1300,15101288658),(1302,12953297032),(1303,83021986971678),(1306,4685909879624235933725),(1307,4464548966684451979286),(1311,563017030140600349),(1312,32989040254996),(1316,127558449922184),(1317,571992890495352870),(1320,17114833101),(1321,463926290647785513),(1322,15570935944),(1323,34088551882790),(1324,562979093835186205),(1327,572008834085085206),(1328,38387195238940657437827113),(1330,571992890025443359),(1331,572010483352469535),(1335,572025878662881309),(1336,32989040255012),(1341,9224480046622017282231),(1342,127008492937414),(1343,571992889958408224),(1344,3837377660034230853670),(1346,571992890495377446),(1350,1153052362061512877),(1351,77380550686333686760734924),(1353,562985691106377760),(1354,3837386691972967055367),(1356,140204712960220),(1358,1117012568181407864),(1372,574474000446755190729370959959),(1373,391848905400434719),(1374,9445881522749001547966),(1375,38387896237737305700835372),(1376,30240126844950),(1378,572017632325672991),(1380,572025878662783005),(1381,1157563659410440256),(1383,4612122915975593189405),(1384,8523260544995784310824),(1387,292764215905927199),(1391,454892702778236933),(1397,8117035822322813411369),(1399,1761476),(1402,144296838723723621971026709771024144056324),(1409,127008694296791),(1419,69827377741871),(1421,572025877991710751),(1423,1117016417478754424),(1425,1153060609605869629),(1426,1153061707440578720),(1429,1310853),(1432,1605725),(1433,139103053660256),(1437,140204712624301),(1440,1153061709118496958),(1446,463901001746030614),(1451,140200551833772),(1453,572025875844210733),(1466,117659959222405),(1467,141302345474184),(1471,9298023772453628993589),(1474,9408979012556504391863),(1475,127008694124680),(1482,69827377872958),(1484,572025877991792671),(1485,9297978754048064987190),(1489,140204444549335),(1491,2040033),(1493,1116993323036344440),(1495,391848905400533023),(1498,1148541615004549255),(1499,1153061709319733421),(1500,9297879672112920100918),(1501,572004985123282975),(1506,571992890830749727),(1507,292763116058705949),(1510,4685765757837211066397),(1511,17282012711237326575327518455906025508),(1514,1144014365272825887),(1516,1049456374747553926),(1517,4464548962834684764191),(1525,562985691240456221),(1527,292764215905869853),(1535,9445881522749001416894),(1536,47832447107091),(1540,9297839136966555172918),(1546,3837386693623241170985),(1550,69822679752751),(1551,391843407506776071),(1555,4464548966684452077590),(1556,16912310332),(1560,69827176046639),(1562,1148557009039663292),(1563,37480722203628425615786028),(1566,15503966423),(1567,8523702366),(1575,139652338819167),(1576,1761485),(1577,68725651284027),(1579,127008492937366),(1582,486445391383175204),(1583,31435871780665638412476448),(1589,468429892825489444),(1593,69825297129531),(1599,1143967638042107934),(1600,572005537026596895),(1602,4686022487208985485344),(1603,572025876515348512),(1604,108312969494662),(1605,562985691508899871),(1608,563017029805154349),(1609,1148555359436914878),(1610,572025878662856735),(1612,14765711556),(1613,262463237855265752723526688774),(1617,118203875909655),(1618,869294795519344656),(1621,1135030266031128732),(1625,631425590922509368908993396908),(1629,1148553160413692070),(1633,981902380337037398),(1637,562985691509088288),(1640,572025878461554743),(1642,21103644601263457654040081686669410348),(1644,468430992873914404),(1646,463926292258414633),(1652,136354073288824),(1655,4685909894469521760285),(1657,37782953690066077199343648),(1658,1108013067185807526),(1662,4612122919274195189789),(1663,106113677393948),(1666,1008928926910300366),(1668,14905446628856175190060),(1670,562985691710226461),(1671,4611978782641884487709),(1673,1761413),(1677,1144037465621504209),(1678,15436906723),(1679,127557309087877),(1682,2040023),(1688,1040435979809603750),(1689,69827377872990),(1696,17114800360),(1701,463906499438460975),(1715,2040001),(1716,1035950524204638342),(1727,2039991),(1745,1310855),(1748,3579064714900986667039),(1749,7010586998011977678982),(1750,135254360244374),(1758,8486529194685113376822),(1765,572010483352567839),(1766,4612122917624928198688),(1767,563000535318634528),(1768,140752589668512),(1769,572025879535558743),(1774,571992890360979485),(1775,562980193548083220),(1776,1802373),(1780,1843419),(1781,1144037465621504206),(1783,135255434215631),(1784,1148545463832297679),(1791,572025878327336989),(1793,1044962122244219013),(1794,3579082729849721454623),(1795,463926291520200745),(1796,12953297046),(1803,9408956494009484279928),(1809,1139548160517439645),(1810,562985691106394148),(1813,16979828869),(1816,1108003719927685270),(1817,15503909014),(1818,2072825),(1820,2089209),(1823,292763116192899092),(1825,4685936901221664596009),(1826,4686035998007800373303),(1828,16980304029),(1830,1153060607593439420),(1834,571992890830938160),(1843,83017289097266),(1850,436884902144081949),(1851,1044962121103302792),(1853,4464548966684787662880),(1855,563017029805056045),(1865,15101214877),(1867,15101255837),(1870,121504558719036),(1872,562985691710218269),(1880,4612122919274195460125),(1887,1067474069577007261),(1890,14899929271),(1891,119687567288493311217205314),(1893,633902378433319108630298624204),(1895,1114135),(1902,563000534983155748),(1903,572025878663061566),(1904,88517128732700),(1905,88512699531280),(1908,262474118076930293647676858374),(1911,463904850171043881),(1912,12282232979),(1916,69827377856604),(1923,14905541226988472623148),(1927,423386749323370515),(1928,123705863176220),(1931,292768064666312721),(1933,633902378359595182179548192902),(1935,572008833883758630),(1940,4612109407376003186714),(1943,454899300049502253),(1963,77078171598925696362324088),(1975,571987392802971689),(1984,1116992771199787031),(1986,486445391383273513),(1992,9445881522749001294014),(1994,15503843494),(1996,1076487319165960318),(2000,136349240860792),(2007,1071984270166843558),(2017,574473998380409084658464571447),(2019,3579091737048439324689),(2027,31435871780661240298520599),(2028,127557309087879),(2037,124807321936022),(2040,16980385952),(2047,16979828883),(2057,1139547059999326328),(2062,454896551404675113),(2067,9150125540348340396085),(2069,1859804),(2078,292768063861022749),(2079,572004985794387999),(2089,16980385985),(2091,144296839433669864773165352837227412168722),(2093,16980336836),(2094,3468384250458058186783),(2095,17614339905927684190041041413173665798),(2100,127008761307319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2724523 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x390c46580e10729 0x24e404f8057129a 0x66c56b409f8346 0x15c11f809e8347) (w 0x25ac0cc409f8736 0x15c4a680871196 0x15e491809f1082 0x21e2ef83e30149)) (q (w 0x2c0c45286c31201 0xf8c2ef808700ae 0x5202bc09f01aa 0xbec51a40878a22) (w 0x29621889d2813f 0x236a0ccc7e31059 0x24ea11fc99f07ca 0x1f4c40c42538c26))) (q (q (w 0x8fc41742619076 0x22e46b388e506ee 0x253a11fcd7f1ace 0x211213bc93b1c86) (w 0x9dc309893d0346 0xddc11f832b133e 0x233c2a488cc8347 0xcac6bf823f0346)) (q (w 0xd6402b85f31746 0x4ac127825c80af 0x26620d1c72d090a 0xdbc368423f8662) (w 0x21f212ec6b31306 0x2e6442042778a2a 0xc3e6f0844e84f3 0x67c0c88b750ab9)))) (q (q (q (w 0x15f439a81908657 0x1440f3832b02ee 0xa0400386e900fe 0x5de02b88e1064e) (w 0x79c2be81530321 0x10b403f805110de 0xa041938177129a 0x54e003805711c2)) (q (w 0x123424b84bf0b69 0x3c20bbc987078e 0x24540bb83279756 0x6f4163417780ae) (w 0x128c08181ff06be 0x240414f84990176 0x5dc03a806b01d2 0x39da0bbc427028a))) (q (q (w 0x177c187901308e6 0x7e408185b0837b 0x112c14f84990176 0x1d403580e91202) (w 0x109c0a28177037a 0x245429882251196 0x10bc15540bb80ae 0x2d3446541ff8d3a)) (q (w 0x2534216893903fe 0x252c00381530176 0xa040be40bb91c2 0x1fc516835082fb) (w 0x32cc10e8662844b 0x87638b82810c6e 0xd940df805901e1 0x15f40c8821f073e))))) (q (q (q (q (w 0x79402b812b043a 0x144140807f03ce 0x8940be81010e2e 0x40605d86cb11c2) (w 0xa820c8ce09103d 0x2eac70441bf850a 0x89640f81451656 0xa4a14fc1450829)) (q (w 0x18f46828de11756 0x174437e86ff0c5a 0x24e4095892f0bd6 0xa4e1b2869d00ae) (w 0x892150d01d1195 0x253480e88cb1592 0xa4a112c12b125e 0x24bc80e88cb053e))) (q (q (w 0xa8214fc7170256 0x89414f85df055a 0x1b2c080812b125e 0x2ee47085610176) (w 0x40605d807f1d9d 0x642112c8f51201 0x6cc112419189fa 0x16c42208421058e)) (q (w 0xe2c311822a8367 0x3f5c4db42258842 0x24e2115c5890ba2 0xb1c0c9822b20d2) (w 0x147404482251fd6 0x109c0d984f12026 0x74442080d11196 0x2424704892f031e)))) (q (q (q (w 0x3144a5812b1366 0x1b4a044c057122a 0x253435980c50322 0x40405d88e10112) (w 0x10b40ff8f80831f 0x64638b89151296 0x2d041e784590525 0x15cc1b28687053a)) (q (w 0x1b2c42080d11196 0x4040c787170322 0x15c48a80bb018a 0x252a05dc8e10ac2) (w 0x2eec420410182a6 0x15c48a894d02a7 0xe3c0748fea831f 0x1a8431381bd1bde))) (q (q (w 0x232c213808902ee 0xf2c4a68531031e 0x245408080bb05d6 0x23844a58057000e) (w 0x18347c28938800f 0x4040038c35085a 0x23844a58167125e 0x80c003c0bb05d6)) (q (w 0x3e8407a4089929a 0x22446580e99de2 0x1c184881f028a 0x3afa044c8e10176) (w 0x32cc331886f074e 0x24e42ef863707f2 0x5f4095892f14a6 0x51438b84151196)))))) (q (q (q (q (q (w 0x1b2c184881f0112 0x1e47080bb000e 0x5e41d683e11fb1 0x38ac227408980a2) (w 0x194c7ec40bb8a42 0x25341b180068203 0xf84674810082cf 0x25dc1d6890112b2)) (q (w 0x3ffc7158e4d0316 0x252c175852113e6 0x27f442087e31b96 0x1c4a68167103e) (w 0x1bec31e90128203 0x59e38486bf08ca 0x2edc68e8a7b040d 0x404c1d6863f1532))) (q (q (w 0x1a740868f91157a 0x5de52887090d7e 0x266417589511081 0x148411f417d8a42) (w 0x207c0be894a831f 0x4044208bef0dde 0x21020bec0071196 0x5f6003817d0272)) (q (w 0xb2c028857d064d 0x4040be805700fe 0x2cec10d90128323 0x59c0bb8b5708a2) (w 0x2f6416a41678d3a 0x37841e380710a4a 0x13f476e40718912 0x5c4003881f05f6)))) (q (q (q (w 0x252c095892f0322 0x5de080817d02ce 0xf9c54e80ff0021 0x40ac29140ff87be) (w 0x378449c8bab01fe 0x26b408d84f10ba2 0xbf40c8812b125e 0x4040be81671296)) (q (w 0x1e0bb89fd000e 0x3ca207fc719049d 0x248a07cc53b01f2 0x4064708007022a) (w 0x4020b3c6431f5d 0x15c48a88cb204e 0x5de06c80728203 0x2eaa0bec07f01e1))) (q (q (w 0x144524817d078e 0x1c491810100fe 0x15c0a989148203 0x136142804c82fb) (w 0x1c544288e1702b9 0x2f34470415d829e 0x2534003892320a6 0x1fec40f8841025e)) (q (w 0x3a40be88ca8323 0x252c5cc88e102a2 0x1c49188410322 0x3a602b8915129a) (w 0x21045cc815f11c1 0x248c07489491296 0x15c48a894d000e 0x25340a988ca81d3))))) (q (q (q (q (w 0x23820a9c057122a 0x24540a9804d04f2 0x3a40a78ff11296 0x253402b80071246) (w 0x3a60a880fe809b 0x245446588e911c2 0x134003892300ae 0x11e419c837c82a7)) (q (w 0x121438a857b163e 0x238413282fb025e 0x207c420810102a2 0x5f60038923009a) (w 0xce44f4868d135d 0x2eac17d812f06fa 0x15c0be8e170786 0x544470826502a6))) (q (q (w 0x248c02688410202 0x1c54127881f000e 0x4060038923009a 0x134080815d0ff5) (w 0x3742080c0071246 0x4040a388b11eae 0x1c491804d0e2a 0xa8c64d82a6800f)) (q (w 0x4066b388e4809b 0x24a2097cd6711c5 0x359c41741538256 0x5f6095890c82bb) (w 0x20b20c8c71b1595 0x38d40ea41b39732 0x18f45468b56837b 0x320446641d188f2)))) (q (q (q (w 0x273446741d59086 0x1c6c2908e4c83ff 0x372c49d82eb13e6 0x267c41d82610fc6) (w 0x39344f94203800e 0x372c40582eb0a42 0x1c6c4ec882d0fa6 0x25ac0ae421b800e)) (q (w 0xdc40b281911172 0x1c6b3810102bb 0x2d42998c7e82cb 0xe4c003422580ae) (w 0x8fe0ea894e8457 0x15c05a82b70456 0x27341c988cc8457 0x8ae003845b0456))) (q (q (w 0x79c02e865f0b3d 0x1abc668803700fe 0x1c22d899f056e 0x176112822b02ca) (w 0x7fc3f189cd1059 0x116c0b2822b00ba 0x1c22d8d41000e 0x19ec591901c80bb)) (q (w 0x5962f986a71f0a 0x133c0c8812f0a32 0x24f2097c0071ace 0x7fe003899f0406) (w 0x15c05a8a610391 0x7fc38d816500ba 0x8fc02e8007025e 0x4be02b80b5056e))))))) (q (q (q (q (q (q (w 0x233a0b2c1910731 0x59438d89d90436 0x596003812f1ace 0x4bc0b28d7f1199) (w 0x294c28c412f800e 0x5960038d67099e 0x1c4cf82531279 0x390c80e81c88323)) (q (w 0x1b2c0b282fd0322 0x359c6bf88b88407 0x267c6bf88c4844b 0x58c6bf81ce8457) (w 0x8940b1c2fd0456 0x174003812f0406 0x88a02ec0071c72 0x4be02b80070762))) (q (q (w 0x66c1458a4b0391 0x407409786cb0322 0x1745d38222825f 0x92202ec00700ae) (w 0x15c05a83b102ba 0x40600381011ace 0x40400381650449 0xe02080c0071c72)) (q (w 0x57617e89830aca 0x1c1c9897d1085 0x4041a28057016a 0x40402e834502ba) (w 0x2d400383b10492 0x664466415d80ae 0xe4c08e815d139a 0x1c22d83b10492)))) (q (q (q (w 0x40402e8057016a 0x57477781fe82bb 0x17408e8101068a 0x273410d88cc82cb) (w 0x17408e81650be6 0x58a02ec0070202 0x574003805d0406 0x1c0de805d8202)) (q (w 0x174097815c82c7 0x4be080816305fa 0x58c09781b3119d 0x174111872713b2) (w 0x40402b80b5000e 0xffc04183ee80af 0x1c71c805680bb 0x15e0238ee8800f))) (q (q (w 0x2082041c2cf1275 0x414c46a4101826a 0x44a7412f922e 0x35e06b82a4826b) (w 0x55c4ad84191729 0x22fc00e88ce82bb 0x24f400e890e82c7 0xc1c308812282cb)) (q (w 0x17fc6e9891e8323 0x20d400e8844837b 0x239400e88d483ff 0x242c00e89268407) (w 0x244400e89468437 0x8ae26588cc844b 0x35a11fc52b11c5 0x395206bc307020e))))) (q (q (q (q (w 0xaf2040c2f90102 0xa2c1a7877d087e 0x146c21f8a70820f 0xbf41a284ef072e) (w 0x8e411a8b948493 0x1acc0038c3102fe 0x94e28e831e82ff 0x52649d81491031)) (q (w 0x98652b80470ec5 0x242a149c5910545 0x15c542412f825e 0x744864057868a) (w 0x5c45f429d9266 0x149c212401791aa 0xd1454285a90326 0xa862ef8490853f))) (q (q (w 0x4ba153c57f1221 0x7423e42ab8002 0x15ec52881d28597 0x7b448c870b090a) (w 0x1c165830b0002 0x208c00e881283a7 0xb2e27c87ae83db 0xc2e29784350add)) (q (w 0x932048c0911cfd 0x1454422827702b6 0x9de400824d8476 0x21f442f8505010d) (w 0x204a043c0510256 0x2854052431f82be 0x55c29a8e0718ba 0x5fc0c8877d02ba)))) (q (q (q (w 0x6d2052c6b302e2 0x10cc01f40d781ae 0x1c2ea8313135a 0x31ac01f415785fa) (w 0x1c2ea8171135a 0x5fe066876a82bb 0x2ae20d1c9950345 0x33d410041b5835e)) (q (w 0x1a8403f800f134a 0xf6c0974201835e 0x101a189c223122e 0x20d2193c3df08e2) (w 0x204c48c83319bba 0x45446a8287045e 0x24644fc8196845f 0x235411788bf063a))) (q (q (w 0x41403f8115064e 0x88c189890f0a0e 0x141c03f8404832f 0x377405f8e3e845f) (w 0xd14023828b020a 0x233430c88b8817f 0x8be117819686a3 0x3c5a1a5c34b1075)) (q (w 0xd2c2e0814905f6 0x41407081dd0fee 0x92405f814883bb 0x5260b281dd118a) (w 0x8bc0a4811511b5 0xf8c14f4149832e 0x96c460821b0a0e 0x1e841a441dd923a)))))) (q (q (q (q (q (w 0x260c149826109ee 0xc2456f8389017a 0xa2c48f810504c6 0x86c35983170d96) (w 0x8bc67f827e845f 0x235c48e825b1182 0x6b452b422f83ba 0x28740cf883706ae)) (q (w 0x235c140822f124a 0x96c28388c103ba 0x52410d891d1236 0x24720cbc197003a) (w 0x65c0a482230586 0x541d68a288293 0x1fc5c3817907be 0x6a0cbc149001a))) (q (q (w 0x16c2e3401b8e32 0x2ed41f7405b8362 0x1c54043840703a2 0x1fc242805102f2) (w 0x20ec5cc893d033f 0x65c041800d059e 0x6b600381490956 0x1c0418b1b1075)) (q (w 0x35a20d8c8c50956 0x6c449e8087176a 0x12140288179080e 0x12ac0038197059e) (w 0x6b403f8149001a 0x2c6c00d893c835b 0x236c05488c51076 0x65c1678083035a)))) (q (q (q (w 0x1c0a484ab001a 0x141c10088be8037 0x145c1e380768107 0x141c03f83e30c02) (w 0x392041c0830293 0xbf441681390a66 0x134425581050456 0x42d7801b04ea)) (q (w 0x39600383730106 0x59c1c38a0111f9 0xed401b82571bc2 0x3c1db81e5025a) (w 0x3940d786a101ea 0x1fc00380830002 0x6d441640e58a0e 0x9d428380e5024e))) (q (q (w 0x41404184d10002 0x1c1b985af0036 0x21d422382a88107 0x146c002800709a2) (w 0x1c00d85ef088e 0xa8c00582a4800b 0x149c62b8c4e81cb 0xbb402b82390dea)) (q (w 0x292c02380b101ca 0x25ec062809f0102 0x1ba414585af0036 0x246202bc083068a) (w 0x6c17d8607021a 0xeb2040c1490b5e 0x27f44f986891be2 0x2464283808103da))))) (q (q (q (q (w 0x1f440ff40818292 0x6c040891705fa 0x2060a480830b5e 0x21d413a80051085) (w 0x6c04084d10002 0x20c00383730b5e 0x3f0a02bc0570103 0x2041a2805709a2)) (q (w 0x6c00380830a0e 0x52421440578b5e 0x1d842c5408180ae 0x34c07240838e8e) (w 0x12c0ed409f8516 0xa2c15282a30056 0xb82058c00709a2 0x14cc763835d09f2))) (q (q (w 0x25ec56082350162 0xac0418783013e 0x41415182a51852 0x6c00384470516) (w 0x25f482f8ac08107 0xa2c299804b01a2 0x187204fc0070036 0x203404f84b7137a)) (q (w 0x6c223828b11ba 0x404182f5060e 0xdc0f340d3800e 0x436140821d01cb) (w 0x27c25b80c5137d 0x28b440d409f8516 0xc1c17a80d3013e 0x400d84470106)))) (q (q (q (w 0x238a041c07f000e 0x1fc2838083021a 0x1c04080010256 0x36aa040c0570b5e) (w 0x86406c80dd16ae 0x1a640f281e3001e 0x1fc4728ad11172 0x1fc283810d0a0e)) (q (w 0x402b80810256 0x96c48c400f800e 0x3c0b182030026 0x240a007c0570102) (w 0x203477489bd0c3a 0x238c223857916b6 0xa2c0258c810002 0x14c42688093187e))) (q (q (w 0xe72009c0070036 0x26ec19c82eb0502 0x14c4223895b0162 0x12e00384d11902) (w 0x15c15b801303aa 0x16bc00d84d1001e 0x22e2009c0070002 0x14c400384d10b56)) (q (w 0x4c2d7801b001e 0x28b419a408180ae 0x1344095807f04d6 0x16bc00d800f000e) (w 0x2332040c0810026 0x14c400980810b56 0x16bc00d84d10002 0x2352009c007001e)))))))) (q (q (q (q (q (q (q (w 0x6e00980570292 0x204c52c816906cd 0x52403f8507145a 0x20614580130036) (w 0xa04391832b03cd 0x52403f8507122e 0xadc040801b0256 0x3e009800f0dd2)) (q (w 0x6e46a825b1171 0x52403f826b117d 0x4c007801b0256 0xb2c15a400f80ae) (w 0x14bc29487710f3e 0xba4058833b1a12 0x352c1548f2f05fa 0x1c223828b020a))) (q (q (w 0x6e299905c8027 0x24ec46d89350009 0x19bc08f4005801e 0x309c28183d30826) (w 0x14cc068801b0ee2 0xfdc020882f05a2 0x4140d285190b12 0x413a84d10256)) (q (w 0x23a40094057800e 0x3c268827500ae 0x4e0038001000a 0x15e7888715049d) (w 0x377c56f80bd0d51 0x20bc16880d100ae 0x69428c85890082 0x1c08288dd11ca)))) (q (q (q (w 0x3ca02bc12b0516 0x444077809118a6 0x290405e8105025a 0x82c201408185fa) (w 0x2f4040838711e6 0x29c413a802b04ee 0xa2c0828a4111d2 0x4002805705fa)) (q (w 0x4c111800f000e 0x4e003800116fe 0x400780831275 0x47c4e94057800e) (w 0xd341e980410cde 0x6c1a98c270a06 0x162429980d112fa 0x205c400881b0b9e))) (q (q (w 0x1c08284d1088e 0x20608a82228083 0x10ac82b40838026 0x6c0998f0f0dda) (w 0x62442188210a66 0x20c2688041054e 0x4c1b98a2d00ae 0x4ac14580070002)) (q (w 0x28bc077401380fe 0xe1c1bf812d0686 0x15f40c9806d04ae 0x5a4015805115ea) (w 0x41417e851b14e2 0x162454a891100fe 0x173c14588d51e5e 0x4c0b2812b053a))))) (q (q (q (q (w 0xa3a015c007001e 0x1061458f2f020a 0x19e41c082eb03ad 0x12341dd81390686) (w 0x14844f984a9106a 0x245c0e980410202 0x2a5448888d50056 0x4ac14e85cf0b12)) (q (w 0x3c00981650516 0xdcc214402b800e 0x3ba009c0130056 0x7ba015c0f502ee) (w 0xc3a020ca930616 0x14cc2b5805789e2 0x3d4096800709a2 0x1b40cf822280db))) (q (q (w 0x3c47288b9105e 0x1fc00380010026 0x322c215804080db 0x14cc09c8da903c2) (w 0x231c08284d1105a 0x35a42034041800e 0x88c0438485176a 0x233c02881790082)) (q (w 0x4c00788c51b7a 0x1fc09580070002 0x15c094404180da 0x3b8a02bc2fd020a) (w 0x14bc4d1846b0166 0x17ec13a823100ae 0x646e68a930702 0x1fc000810509a2)))) (q (q (q (w 0xac09682fd000e 0x1440cf80e480af 0x41c3825700fe 0x88c015812d05fa) (w 0x1c007806d00ae 0xed407840418082 0x14403f857d00af 0x104041c22b00db)) (q (w 0x1060038013001e 0x1c1118955159d 0x233c416880b01d2 0x15c41f789ea813f) (w 0xf1c6f084f10a4a 0x3c2bb80c90022 0x2a4111807f145a 0x1ffa059c02b025a))) (q (q (w 0x2cc6278823027a 0x1344015814d0002 0x28b404f80a90446 0x1c020801300fe) (w 0x4c00780070106 0xccc68e8b848083 0x19241d68a99176e 0x2ffc55e8f910872)) (q (w 0x204c17d8e750672 0x1a745288709031e 0x1b2041c6bf11aa 0x10445f806d801e) (w 0x44428040138026 0x17f4219853f0a72 0x48c4c1895b0702 0x1061a282fd020a)))))) (q (q (q (q (q (w 0x26c090875701f5 0x2c404983490a6a 0x1458d8b5b1e1e 0x1bcc6e984d1020a) (w 0x1629886b3000e 0x31cc0c8809b1305 0x231445c81cf05fa 0x9d46e9811f000a)) (q (w 0x4142688531147e 0x1c3598001001e 0x14020882e800b 0x22e2002c0131636) (w 0x1600980050366 0x1c268804b0669 0x4c0028a2d0102 0x2eec421400580fe))) (q (q (w 0x400980050456 0xeba002c06d000e 0x2e54307829308a6 0x24340918a4112b6) (w 0x244414583450256 0x20d2020c2fd0d66 0xfec015404b978a 0x4c17e8041117e)) (q (w 0xebc149402b800a 0x25742a28a410c1e 0x204c41a83090712 0x4ac03f8a2d121a) (w 0x4c35989110516 0x106002802b11aa 0x1fc5168ac91025 0x235402088bf09aa)))) (q (q (q (w 0xae00280130056 0x4466184730111 0x27f47ff89f30316 0x4c05f81011c56) (w 0x1c002802b122e 0x25cc0ba817e8083 0x313c0228adf016e 0x4bc5168813106a)) (q (w 0x8dc54a804111aa 0x1fc48685cf0b12 0x1c082828b0256 0x243c48880130dd2) (w 0x3e002802b001e 0x2ec40983310025 0x3c115807f122e 0x5c00280070056))) (q (q (w 0x140158917001e 0x1600380130dd2 0x414462831d11b5 0x4e30588b8801f) (w 0x22e2002c1b70009 0xae00288db169a 0x1f8c4058e2b0489 0x74277882d1bba)) (q (w 0x37c00880c5000a 0x2d340b1404181b6 0x12ac0158041127a 0x1060628005003a) (w 0xf1c6f08d1b0801 0x104022c3e3187a 0x3c406d80df0022 0x390c0cc4041803a))))) (q (q (q (q (w 0x3ffc122800f0026 0x55406a801d000a 0x4403d80db01de 0x3e020807500d6) (w 0x58c10181df0ffd 0x4406a800f127a 0x18403d807500d6 0x1400e84ab0082)) (q (w 0x38cc48e400f800e 0x86c46b8e43064a 0x14255800f1182 0x37843e18480801f) (w 0x3b142ad8deb09d6 0x12547188dad003a 0xe6c00786a301c2 0x1062cc8004801f))) (q (q (w 0x1d6435d82f301ed 0x1f9c15e80fd018e 0x14082828b06ae 0x4406a80e280db) (w 0x206351800500ea 0x1d603a80d50021 0x1de03a8e0300ed 0x24e2e985d502a5)) (q (w 0x86c48e843d1181 0xd5c41c409f800a 0x2a60028eef14a6 0x230c70383bb15dd) (w 0x2a6002812b0152 0x66c0b5883f14e1 0x251c0ff81630196 0x1400e84ab0152)))) (q (q (q (w 0x83403081ca8153 0x1d6453881f301da 0x11c06280c7028a 0xd5c7b789731032) (w 0x14dc05b896b00da 0x20ec49e88c5126a 0x12ac082809f0152 0x1400e800f06e6)) (q (w 0x1d40228010808f 0x11c022c0d50c02 0xd542214047803a 0x1edc39685271392) (w 0x11c0a8801d00d2 0x914030c6b3001e 0x11c30c8005003a 0x99c0b14069801e))) (q (q (w 0x1a44a381ff127a 0x1400e84ab048a 0x1a600780470c32 0x1edc45287bb0041) (w 0x8624280d5001e 0xd4203ac04700d2 0x3c1b9807500c2 0x840b14061808e)) (q (w 0x12ac023806900c2 0x26cc04082468043 0x38415b849502da 0x1404980218042) (w 0x11600e8045000e 0x9444b288a500ed 0x1edc39684850a9a 0x842e6804502a2))))))) (q (q (q (q (q (q (w 0x2002007c00f003a 0x4421402180c6 0x1160078007106a 0x11e007823f000d) (w 0x404062814308a9 0x9bc4bd87f10d7a 0xd0c0d485bb175e 0xa2c003800f000a)) (q (w 0x3c1158047008a 0x31414a4047800e 0x245c4bd81010a42 0xa9c5dd835700da) (w 0xc42030c007001e 0x113453889cb009a 0xb4429983531e1e 0x14082897d09a2))) (q (q (w 0xa2c003800f054e 0x3c3f380610852 0x1361b9828b000a 0x112030c12b04a9) (w 0x1c1158047009a 0x2eec022404d801e 0x1a60078373025e 0x4bc03480e90269)) (q (w 0x11c1b9804d0446 0x11e003800f0456 0x25ac41a8e45105d 0x1a6023800f009b) (w 0x235417e901d02f9 0x12ea036c005001e 0x2b0405781c30062 0x5bc3cd852f169a)))) (q (q (q (w 0x6468480b10016 0x176c17e851b1c4a 0xa2c60f82db020a 0x2e00384d1000a) (w 0x19cc46c802f0b2d 0x309c44b8131089a 0xd4c01583d11e1e 0x6c16885330f6a)) (q (w 0x2394268897d01a2 0x140fb806d0016 0x20bc0348007008e 0x11c0fb806d0016) (w 0x140ab81ce8017 0x255445c800f117e 0x11c00785610016 0x234c40b400b800e))) (q (q (w 0x3d400880350b6e 0x2ac05e8ee11b46 0xcec5388169089a 0xbf428d841f0682) (w 0x1c00285db175e 0x6e145800f0446 0x3c111847f1019 0x377c25080fc8057)) (q (w 0x25f416883530056 0x6c1458c1f020a 0x140fb800b00da 0x1b400d882f008e) (w 0x2e005804703ee 0x2c45c841f039d 0x2e0238007000a 0x6e007896b0851))))) (q (q (q (q (w 0x20d2015c107019d 0x6e1b9800f0036 0x140c51b81cd0c9d 0x23439b86090572) (w 0x6f40158f0f0ed6 0x3dbc5648edf0a62 0x13442b082db020a 0x1c002828b183e)) (q (w 0x274c09b8fc68057 0x234012811f04d2 0x12e4787832d0cde 0x14cc1a98ac10a06) (w 0x4144be80d105a2 0x1c268800505b6 0xc60958838804b 0x211441d86991975))) (q (q (w 0xbc0c985970b0e 0x12dc3bc863314ae 0x294c80e843b0752 0xa2c082803102e2) (w 0x94015800505b6 0xdd200dc3730036 0x6e002801b0256 0x4ac4868063063d)) (q (w 0x88c1b98005020a 0x9600789110036 0x414018815f0041 0x6c1118373000a) (w 0x20f40128bbb001e 0x722010c0251776 0xae39687ad0496 0x9c401c80ff1045)))) (q (q (q (w 0xbac1d1828504f6 0xac396901d00c6 0x14082897d0672 0x6c111815106e6) (w 0x11c0058021004a 0x2c9400f4025801e 0x5443968845003f 0x9407f89468057)) (q (w 0x6c11181510056 0x3c023800b0042 0xca409b846e8037 0x1dbc09289b70f4e) (w 0x1374052877d0d9a 0x73c0b8815d0322 0x15e476f8531023e 0x14082822312aa))) (q (q (w 0x231c0058373000e 0x1ba4007801b117e 0x46a010c0470d66 0x840e7815f01d6) (w 0x2c02386cb000a 0x6c0e740218036 0xd8404287a8804b 0x4dc3f48ca500f6)) (q (w 0x14cc2b3856b08d2 0x3ac3668145105a 0x140ae84dd05d6 0x22fc00580470d96) (w 0x25541118021119e 0x94007801b000e 0x940a8801e804b 0x2c01088cf0e2e)))))) (q (q (q (q (q (w 0x3c189400b8036 0x111470382328037 0x2b1453382f90776 0x2bac25483ad016e) (w 0x14844f989fd008a 0x3774022401f800a 0x5c00f88130043 0x3c48b800b056e)) (q (w 0x4ac12a80070dd2 0x3c1118917000e 0x8841508082802f 0x2c00b8919001e) (w 0x5e0078223122e 0x5e00b85610035 0x5c17e89b10009 0xf1c22f88048037))) (q (q (w 0x1ec07689a5003f 0x2c00d87f10286 0x3ba00dc00f1026 0x2354005814510e6) (w 0x88c007801b1026 0x107c002401b801e 0x5c012c17d000e 0x6c2b084d511aa)) (q (w 0x9200dc00f0016 0x10a2012c017001e 0x135400d80171592 0x94007800b11aa) (w 0x42c78188802f 0x26200dc007002e 0x10c3b585470f1a 0x72c17c82ed046a)))) (q (q (q (w 0x9944d881d91502 0xdcc13a800b056e 0x960028171000e 0x3b406c801f1811) (w 0xae0a182b700f6 0x6c49880250ffa 0x5c000800b0446 0x6e003800f0202)) (q (w 0x11438a83150269 0x51c00380171392 0x1ff400282650a2a 0xac00380170002) (w 0x5c000800b0036 0x6e003800f0202 0x134409581570fe9 0x1400b82fd1362))) (q (q (w 0x3c111801b000e 0x37400f87b8804b 0x55c03d80ed01b2 0x50c00b800b000a) (w 0x88c00d84d10256 0x940038017001e 0x5c0ab8004804b 0x9409588168057)) (q (w 0x3c11184d10056 0x9600d8007002e 0x2c9442882090029 0x26d4018402b8e2a) (w 0x107c09582fd0fea 0xbe00d8005000e 0x24cc01ac6b313ad 0x51c017848b0056))))) (q (q (q (q (w 0x9420f812b102e 0x6c0028007002e 0x3bc7788bb88037 0x9615b88e3028a) (w 0x57409b8cf30589 0x134400285190fd6 0xbe00b8533000e 0x3bc46d18b2b0021)) (q (w 0xbc021c1450073 0x1c00b8001004a 0x10c41740258016 0x9600d800b004a) (w 0x1ec076801f1179 0x9400580430286 0x7e00782230036 0xe40968e051375))) (q (q (w 0x205c0ae84dd0d9a 0x1344002800b0256 0x3c08080170446 0x6c00f880d000e) (w 0x7c7888038803f 0x2f3a00dc00b0036 0xe442058675051a 0x62412c8171007e)) (q (w 0xbec09f8019178e 0x40028105041e 0x1c00b84d10036 0x44c61b885c803f) (w 0x13d4235803f060a 0x14cc2b5856f0856 0x4b40a680450ffa 0x41447181890072)))) (q (q (q (w 0x6c00080050016 0x7c003801709a2 0x1fdc21a8212804b 0x2d04293813d0ace) (w 0x1c5c1b281bf0dfe 0x72435885190d3a 0x2b2451f815d0122 0x9418484fd03d6)) (q (w 0x134400d80050016 0x88c00f8007002e 0x8409a401f801e 0x12143fe814f0056) (w 0x5c00088e30082 0x2c003804f0036 0x321c1d04021803e 0x13fc06b810f03d2))) (q (q (w 0x141c489830822 0x8ec00a40258612 0x185c35886ff0a96 0x97c39d84790f82) (w 0x30419e8339068e 0x9d438a80311d42 0x940e4869d0002 0x7c08d804f0a32)) (q (w 0x5c00d80210612 0x2e0058007000a 0x5e0a7848b0055 0x2c2ea800f00c1) (w 0x5f200dc005000e 0x1c00585d5001e 0x3204018401f800a 0x2c2ea801f09a2))))))))) (q (q (q (q (q (q (q (q (w 0xc2010c005000e 0x73c02185191732 0x7c56488170042 0x4ac2ea801b0312) (w 0x860058005000e 0xce40c987170dcd 0x14cc16c8519097a 0x13445d780d112fa)) (q (w 0x840e48637003e 0x2c09585c90baa 0x961458007000a 0xc2015cee30ed9) (w 0x1c2ea81cf004a 0x3b2012c00b000a 0xb540a183c7077a 0x205c3fa807b0912))) (q (q (w 0x146417e80191362 0x840e48025055a 0x414268812b0b92 0x175400d81890b9a) (w 0x7c00280070016 0x9638a8eca8043 0x184c58d81a30a31 0x121411d80250392)) (q (w 0x6242e6812b0b92 0x1c00585d50036 0x84111801f000a 0x2e640e4402f801e) (w 0x1214018823b004a 0x13c28c812b0b92 0x84111802f039e 0x3c00d8189003e)))) (q (q (q (w 0x1c00585d50b9a 0x149c1e04005800a 0xfa424e8010800f 0x1812005c69f07da) (w 0xcbc711400f81c2 0x1a34159401b800a 0x7e002832f13e6 0x6e29089770035)) (q (w 0x8624784f701f1 0x96002829b0561 0x29fc643841d19a1 0x13fc77c402f8d66) (w 0x128c5cd8e9c8063 0x1436582cd02c6 0x14351800e8073 0xd14003895a801f))) (q (q (w 0xfe1a2845c800f 0x19c426d86eb0575 0x1400488d48083 0x11600282b08087) (w 0xa5a023c0050565 0x1414c4061800a 0x1a6002831a80c7 0x1c32036c0050645)) (q (w 0x143884075800a 0x20600283aa80ef 0x1f82041c0050f0d 0x144084085800a) (w 0x24600285e4811b 0xfd2049c0050791 0x141724099800a 0x2960028852813f))))) (q (q (q (q (w 0x1d02054c00510b5 0x1443b40ab800a 0x2c6002887e815f 0x222a004c0050011) (w 0x1445040b3800a 0x2ee00288a6816f 0x22ca05ec005055d 0x141eb40bf800a)) (q (w 0x31e00282d28183 0x2e2064c0050e39 0x1443140b9800a 0x33e00285e68197) (w 0x85204ec0050139 0x1427440d1800a 0x35600284e281a7 0x22a206bc0050215))) (q (q (w 0x1418c40d9800a 0x38e002843681b7 0x602072c0050e09 0x1403740e9800a) (w 0x2b600280ac80df 0xa42075c00508f5 0x140bd40ef800a 0x3de00282dc81e7)) (q (w 0x138207cc0050819 0x1417140fb800a 0x3fe00282cc81fb 0x1062002c00500a5) (w 0x256c5ca82f10602 0x3342d94053861a 0xb0465184cc820f 0x1060cd80410de6)))) (q (q (q (w 0x86a085c063040d 0xd0c81e400d801a 0x243c121890c821b 0x195c1dd863b016a) (w 0x1a2424a860d0ca6 0x6c25481610cfe 0x1484058801f13e6 0x7d404a401b8256)) (q (w 0x17c0aa81bb0706 0x34a02fc8f700d6 0x40c0fc82df031a 0x1ae09589e70152) (w 0x37c1f5846300bd 0x344c239806b0022 0x279c285825318a2 0x279c113825280bf))) (q (q (w 0x1cc0f240d380be 0x1ba45ea8c9481bf 0x20b400388408207 0xd5c02040078206) (w 0x3fc470882f034a 0x20ea003c0070256 0x1e00388c512d6 0xe9a020c11701e9)) (q (w 0xeca081c9e7044e 0x2f1468984810f8a 0x43c6ff8800821f 0x137c05489e709e2) (w 0x12541908cab09da 0x2e402040a993ce 0x1c1f6800b019e 0x279c24a83a70206)))))) (q (q (q (q (q (w 0x1c0548012800f 0x9f40aa4007813a 0x1b7407a84570cce 0x33c05c8a7d00d2) (w 0x2c31c83e9000a 0x94c069869f07da 0x12544f3800713e6 0x1e6f78014800b)) (q (w 0x3e54011825308ed 0x243c06685df12be 0x66c2448a5f0ed6 0xbfc17782590326) (w 0x2f145328f1f0fe2 0x244409c83450352 0x15405f8c888027 0x28c17581e705aa))) (q (q (w 0x23c5e282830912 0x3d40798b7502aa 0x1fc028817901e2 0x27400d81010026) (w 0x313c1a2813912b6 0x22fc46a80b5106a 0x1600186e9000a 0xe9c48e83e914f9)) (q (w 0x149c307881509ca 0x3be45f58c531922 0x13c41a286b312b6 0x4e095891b13ce) (w 0x41c48e80230015 0x89c1a2891f007e 0xbfc1778c1d0ed6 0x2ccc40a8953021a)))) (q (q (q (w 0x279c009809d1c92 0x235c41b891f092a 0x1446089231216 0x1ba400780058006) (w 0xbac037804a8017 0x2e002800b01d6 0x14005800f11a9 0x1c8c1cf40058dd2)) (q (w 0x42005c06d0502 0x12007c0bf01de 0x4e1ea80058012 0x160098d250009) (w 0x4ac49788c911b1 0x39c67480888027 0xdac25188f5092e 0xf84008401b8956))) (q (q (w 0x167c25188f5075a 0x252011c1791bc2 0x38c0aa800f0506 0x142c07980f508e6) (w 0x14403f817904a6 0x406c82b70036 0x5201fc09d000a 0x33a420380418e06)) (q (w 0x4ac028807f02f2 0x29bc40f404b8316 0x12025c04b00ab 0x26c06340699c8a) (w 0x34cc1e2834f0422 0x23840d2895b01ae 0xc002853111ba 0x4ac2c485af056e))))) (q (q (q (q (w 0x14009803f00d2 0x81c03180bc8027 0x141c0d580f30102 0x3cc085809280c7) (w 0x1a603f85070356 0x203427e8cef105d 0x134472288db00d2 0x1b402588e080db)) (q (w 0x1ba4365872f000a 0x272009c013007e 0x17c41b5403f8002 0xfc46580b301f6) (w 0xfe0098005013a 0x12e0d3826d0309 0x230c036c0610126 0x1e9c03340898256))) (q (q (w 0x84408f8f070136 0x34cc19f85ff0c5e 0x14c42e7858912b6 0x205a033c4d10d66) (w 0x3ac408280670112 0x22609584d10a62 0x1b603680691189 0x1840d780771a61)) (q (w 0x1b2c036880b1032 0x22426885311d62 0x14403f805680db 0x15e03688b901f6) (w 0xb7c16380ab0925 0x12c1038093016e 0x3ec07580750be2 0x15c465804b80c2)))) (q (q (q (w 0x4e0098005007e 0xfe00983930139 0x1ab433f868101ed 0xfc009845b0d66) (w 0x11c0fa818c8027 0xfe7ec80e30372 0x94c7ca83df08e6 0x19fc34084a3130e)) (q (w 0xefc00340578256 0x128c2548689092e 0x1a2c68f803e800f 0x3e541ef8def08e6) (w 0x4ac02b800704a6 0x15e49c803f8bbe 0xadc002800114c2 0x554139807880db))) (q (q (w 0x27c2da82530dba 0x184254808320b6 0xec07580810166 0x1d40c680cb0066) (w 0x1b446580610196 0x4c04e800111c2 0x238a019c12b000a 0x3782036c8e10002)) (q (w 0x1d40c68b2b022e 0x232c03080eb0196 0x134402a812b1c8a 0x56455f4055800a) (w 0x19c0fd818b13fa 0x41435985311186 0x3352033c12b1c8a 0x106c6428e7b09e6))))))) (q (q (q (q (q (q (w 0x14c4359811f0af2 0x1bc03383f080f3 0x14c472281bd00f2 0x2cc2033c105000a) (w 0x1d40c6877b0076 0x232c030806f0196 0x1402a80671c8a 0x12ac02640558256)) (q (w 0x632026c033000a 0x18406580751bc2 0x31c278804d1172 0x256c06b8d33047a) (w 0x41402a88dd11c2 0xcc00280130a62 0x1d40c640338256 0x15605d86ac809b))) (q (q (w 0x19fc10f89870319 0x4ac35680af00aa 0xcc00980558be6 0xce11588ca8027) (w 0x24c2009c0090025 0x19e095892f04aa 0x1600980650009 0x4ac48680138736)) (q (w 0x12ac364806680cb 0x4ac002893100ca 0x4ac01a80fc80df 0x81201ac06f00ca) (w 0xd6c12e40658736 0x1584750853d0116 0x2e542ff895b000a 0x2fac1cd881280df)))) (q (q (q (w 0x1203cc005050e 0x19404e807908ea 0x12203cc005056e 0xf1417b8a4b00de) (w 0x114c2ff81050336 0x7ec1a2895b172a 0x12601a86b30baa 0x292c0b48289008d)) (q (w 0xdec1758195038a 0x124017830d00a6 0x17545ca85ff03f6 0x19404e86b300f2) (w 0x41400282b7068a 0xe6c189402f806a 0x125401c40478ac2 0xe645f8e97117e))) (q (q (w 0x18405683b31d39 0x1401780470072 0xbc00980b4805f 0xbc0098042805f) (w 0xbe14380048027 0xe04096813b0ed9 0x440088430606 0xe60098345207e)) (q (w 0x12ac4168b990455 0x3ac114809c8087 0xe40218001015a 0xbe01780398026) (w 0x3ec07b88bd01a1 0x20bc58d80ff00c2 0x24295809d0d66 0xbe009802f0956))))) (q (q (q (q (w 0x8a021cb990139 0x10c023c513090a 0x2447080051082 0x4a017c013005e) (w 0x11fc01c404384f2 0xaac04e4039800a 0x4c00284ab0ac2 0x2441740498072)) (q (w 0x71c0148cd880a7 0x1dbc3c9873d02e6 0x2440640298ee2 0xc6307803080df) (w 0x14a03cc00911b9 0x12400980ff1636 0x84401640818072 0xf34056402d8b12))) (q (q (w 0xb41fe8445009e 0x2c5c3f68d330042 0x1e408280050a86 0xd400985d50062) (w 0x20423f806f00a6 0x12401c802f000a 0x21044f687fa8027 0x143908513090e)) (q (w 0x272010c00911c2 0x238401780210086 0x112009c0130012 0x4a010c12b009a) (w 0x167a002c005174e 0x2ddc01140138082 0x8ec009848500fe 0x4ac02884851bd2)))) (q (q (q (w 0xb600488e08027 0x246a017c3bf00b9 0xa740008bdb0026 0x24bc41c80050256) (w 0xc609588c30256 0xd600281190e3d 0xd40c9805101bd 0x26a412b87670f96)) (q (w 0xbbc17f80bf0b1a 0x173c0f6895305d6 0xd60028163044a 0x1405a83371299) (w 0x7fc37b80348073 0x19410d4035800a 0xc406c8039006a 0x404c0114035800a))) (q (q (w 0x554141848910de 0x1c24028807f01ea 0x44a6804701b2 0x1404e8373006a) (w 0xa2473380f0806b 0x3c0b1803d017a 0x25c053400f800a 0x3a406489868073)) (q (w 0xf603f80f1145e 0x3a020c0050295 0xd0c09c838105d6 0x3e0028163007a) (w 0xc0c021c95303fd 0x86c002828703da 0x1401a8163001e 0x8ec0ad83ac801f)))))) (q (q (q (q (q (w 0x10a022c5151d26 0x279a021c1ed0dbe 0x1d9c0204049874e 0x314c4d48c5f0083) (w 0x1d0c64c404d8b12 0x199a027c4f10d9a 0xf8405240538c56 0x8c2cf8409022e)) (q (w 0x1fc0c5801508e6 0x8e02889fd04fe 0x13cc16580a113a5 0x39ec6e788f880bb) (w 0x26a462f846d00ba 0x5042e785891996 0x134400c881b0056 0x1b2c009402b97b6))) (q (q (w 0xc011802b001a 0x14018800f006a 0xc626880188057 0xc402ec0130019) (w 0xc01580231016 0x1400780350d96 0x167c02c83ee8057 0xa0c244852503ca)) (q (w 0x3c4255801b00a2 0x158403f80f502aa 0x3c36585af06e6 0x17401580350046) (w 0x3e00280350d96 0x3c00dc3730095 0x3c402d8010801f 0x21403f8507130e)))) (q (q (q (w 0xdc01280e50192 0xae002800f127a 0x3c0b2807f00c5 0x34340f64035800a) (w 0xd0c07a812d0046 0x1448b803d00fe 0xac00e88bf006a 0xa1c173800c8057)) (q (w 0xd60348005001e 0xd402e8bdb1001 0x4a01ac0050002 0xc4006403d8002) (w 0x404e8035007a 0x105c2b54035800a 0x3d409684d109fa 0xc9c00a403d80fe))) (q (q (w 0xf4006823b1bd2 0x141c03f80691016 0xc0078035118a 0x140158001013a) (w 0xd620780488007 0x341404680771925 0xdac04880630a4a 0x1a403f8183000e)) (q (w 0x12ac002894d0d32 0xdcc001800f1272 0x4a003c02b0ac2 0xc0038923008e) (w 0xdc05740038036 0xb5c001845b000a 0x1cc0fe40038006 0xc4728037004a))))) (q (q (q (q (w 0x14cc67e4007800a 0x8c4178321101a 0xc036800309a2 0x1c00e84290012) (w 0xc01680050006 0x2e04c800a801f 0x5447a807314a9 0x93c2a8854b0aea)) (q (w 0x235c38a808700a2 0x400780090006 0xc003801d0852 0x15440174013800a) (w 0x21c02884851c2e 0xc470800b0736 0x248c38b822d000e 0x1c001801311c2))) (q (q (w 0xb5c4724007801e 0xe0028003000e 0xe0018d67000d 0x1ac008860100bd) (w 0x400f89191a26 0x1544a680cb0012 0x132003c0050006 0x26c40a08919009e)) (q (w 0x21542ea8947004e 0x14499811d0336 0x14a005c12b0006 0x50c03d827d0e56) (w 0x23ec316800b0ffe 0x253400c882313fa 0x239408e80551266 0xc002812b0012)))) (q (q (q (w 0x177c7cc8a8e8017 0x54239800b127a 0x208c4fe80db0316 0x1c04e872f0032) (w 0x47402a88e5119e 0x249c01b80090196 0xc002812b020a 0x38d400e8066800f)) (q (w 0x1c24058400b813a 0xb043a683d8801f 0xd0c60a8cdd0f36 0x4fc42a88350186) (w 0x80c48a891103da 0x14001819b0ba2 0x1b455d88408023 0x240cd80110002))) (q (q (w 0xc04e801d001a 0xfc4874011800a 0x402b40138006 0x3c00e80110026) (w 0xc003800b013a 0x2e477809c8003 0x2c00e80010065 0x2f6c41c4001800e)) (q (w 0x4ac46c892f053a 0xcec020400b800a 0xde43f8400f8682 0x3c16081d9018a) (w 0x24442c4819b10aa 0x7c2007c0030baa 0xf7c7ec81b90482 0x3c0b285df1f2a)))))))) (q (q (q (q (q (w 0x5422284730c7a 0x80c48a818b13fa 0xc09580350d96 0x1d94076400f800a) (w 0xa2008c1091dc6 0xd0419d867105ee 0x4406282c1057e 0x215425a882f004e)) (q (w 0x66c60084d1030e 0x4600185d1033a 0x1d9c3e5863511f5 0xe1466583410836) (w 0x140018265127e 0x9f401c40138282 0x2dd40c680db040e 0x50c03d872b01da))) (q (q (w 0x5422280130ff6 0xb40c589fd19d2 0x3c01a81050022 0x4609580030016) (w 0x13445ed883d004d 0x61c41740138006 0x4c46d8f950326 0x13440c589fd002a)) (q (w 0x1d942ef8e768027 0x542398bdb1076 0x85a00cc9fd0316 0x6446d87eb0bbe) (w 0x4c0c589fd002a 0x82009c0030baa 0x542118def0d16 0x24e40c589fd0d32)))) (q (q (q (w 0x41400780110026 0x10a005c0030016 0x80c0038005003a 0xc4400400f800a) (w 0x1ed4417401197b6 0x460828011101a 0x207c420813f1a1d 0x3c0068011005a)) (q (w 0x1c000800b000a 0x2e0048005001a 0x11b46d481e10e9d 0xc4d882f10282) (w 0x231c0a0841b105a 0x3e001800502c6 0x36a40f0842b0f55 0x3c41681390a66))) (q (q (w 0x62c4fe8015088a 0x744aa80311016 0x232c46380ff02c6 0x4082800d0016) (w 0x1c71c8005000e 0x1c404f8f1a8003 0x16d40aa84090b7e 0x262424b81170342)) (q (w 0xb244c38b2b1bc2 0x37407080d516ae 0x30401080750076 0x18400480eb0196) (w 0x400380030d3a 0x1ffc13e838c8003 0x36c0d4846109f6 0x9343b48e93028e))))) (q (q (w 0x8ec00a800911ca 0x1406588cf1bd2 0xc0c03e40078006 0x253409a80071046) (w 0x1544728919119e 0xdc004839b0196 0x1600180050002 0xfcc33381c108cd)) (q (w 0x25bc1b684a50c56 0x5c23c863d10be 0x154424280090e2a 0xc6f4823b002a) (w 0x3e2003c3b90256 0xee442f80070bbe 0x37a4022823b002a 0x4ac00180050002))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h36 h42 h56 h58 h59 h64 h74 h76 h79 h92 h100 h106 h108 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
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
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2724523 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3940 u79 79),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1068 85),(R (R u100 Z1866 100) u108 108),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z261,Z4016,Z261,Z261⟩,(R u120 Z1226 120),(R u120 Z2051 120),(R u121 Z2938 121)⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4098,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1515,(R Z2351 u42 42),Z3261⟩,⟨Z923,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2485,Z3608⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3959,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1108 85),(R u101 Z1896 101),(R u120 Z2793 120)⟩,⟨⟨Z401,Z4035,Z401,Z401⟩,Z1288,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z3040 121)⟩,⟨⟨Z730,Z4136,Z730,Z730⟩,Z1538,(R u106 Z2374 106),(R u120 Z3304 120)⟩,⟨Z956,(R Z1655 u92 92),Z2583,Z3663⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3978 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1156 85),(R u101 Z1939 101),(R u120 Z2842 120)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4056,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2211,(R u121 Z3137 121)⟩,⟨⟨Z797,Z4157,Z797,Z797⟩,Z1558,Z2400,Z3328⟩,⟨Z989,(R u100 Z1750 100),Z2641,Z3810⟩⟩,⟨⟨⟨Z141,Z3998,Z141,Z141⟩,Z1194,(R u101 Z1998 101),(R u120 Z2906 120)⟩,⟨⟨(R u76 Z548 76),Z4076,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u85 Z1482 85),(R u101 Z2307 101),(R Z3206 u122 122)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1583,Z2435,Z3501⟩,⟨Z1038,(R u100 Z1798 100),(R u120 Z2680 120),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3944,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1076,(R (R u100 Z1870 100) u108 108),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z295 u69 69),Z4020,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1235,(R u120 (R u100 Z2056 100) 120),(R u121 Z2942 121)⟩,⟨⟨Z671,Z4102,Z671,Z671⟩,Z1519,Z2359,(R u120 Z3292 120)⟩,⟨Z929,Z1634,(R u57 Z2490 57),Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3963 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1112 85),(R u37 Z1906 37),Z2797⟩,⟨⟨Z405,Z4041,Z405,Z405⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨(R Z748 u143 143),Z4141,(R Z748 u143 143),(R Z748 u143 143)⟩,Z1542,Z2383,(R u120 Z3308 120)⟩,⟨Z968,Z1659,(R Z2591 u122 122),Z3670⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3982,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1166 85),(R u37 Z1960 37),(R u120 Z2887 120)⟩,⟨⟨Z525,Z4060,Z525,Z525⟩,(R Z1389 u92 92),(R Z2219 u108 108),(R u121 Z3150 121)⟩,⟨⟨Z818,Z4161,Z818,Z818⟩,Z1562,Z2409,Z3417⟩,⟨(R (R Z1014 u28 28) u148 148),(R u100 Z1754 100),Z2645,Z3818⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4002,(R u76 Z175 76),(R u76 Z175 76)⟩,(R Z1206 u56 56),Z2011,(R u120 Z2910 120)⟩,⟨⟨(R u76 Z596 76),Z4084,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1496,(R u101 Z2316 101),Z3211⟩,⟨Z883,Z1592,(R Z2457 u176 176),Z3519⟩,⟨(R u21 Z1044 21),Z1808,(R u120 Z2684 120),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3948,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1081 21),(R u37 Z1879 37),Z2771⟩,⟨⟨Z300,Z4026,Z300,Z300⟩,(R u57 Z1248 57),(R u57 Z2080 57),(R u121 Z3026 121)⟩,⟨⟨Z687,Z4127,Z687,Z687⟩,Z1524,(R u106 Z2366 106),Z3296⟩,⟨Z934,Z1641,Z2548,Z3639⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3967 u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1131 21),(R u37 Z1911 37),Z2824⟩,⟨⟨(R u1 Z420 1),Z4045,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),Z2177,Z3105⟩,⟨⟨Z780,Z4146,Z780,Z780⟩,Z1546,Z2388,Z3317⟩,⟨Z972,(R u37 (R u1 Z1678 1) 37),Z2600,Z3703⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3986,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1170 85),(R u37 Z1970 37),(R u120 Z2893 120)⟩,⟨⟨Z531,Z4065,Z531,Z531⟩,Z1393,Z2229,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z822 76),Z1569,Z2416,Z3424⟩,⟨Z1019,Z1765,Z2651,Z3824⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4006,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u120 Z1217 120),(R u100 Z2042 100),(R u57 Z2925 57)⟩,⟨⟨(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),Z4088,(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108)⟩,Z1504,Z2329,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z898,(R Z1605 u79 79),(R (R Z2461 u64 64) u176 176),Z3525⟩,⟨(R u21 Z1053 21),(R u100 Z1845 100),(R u100 Z2689 100),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3954,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1103 85),(R u101 Z1891 101),(R Z2777 u56 56)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4031,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u121 Z1268 121),(R u121 (R u106 Z2100 106) 121),(R u121 Z3036 121)⟩,⟨⟨(R Z718 u74 74),Z4132,(R Z718 u74 74),(R Z718 u74 74)⟩,Z1532,Z2370,Z3300⟩,⟨Z944,Z1648,(R (R Z2566 u58 58) u178 178),Z3645⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3973 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1142 21),(R u101 Z1934 101),(R u120 Z2838 120)⟩,⟨⟨(R u65 Z450 65),Z4050,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1358,(R (R Z2193 u59 59) u171 171),(R u57 Z3117 57)⟩,⟨⟨Z787,Z4151,Z787,Z787⟩,Z1553,Z2394,Z3322⟩,⟨Z983,(R u101 (R u65 Z1704 65) 101),(R (R Z2616 u59 59) u179 179),Z3747⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3990,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1187,(R u101 Z1987 101),(R u120 Z2902 120)⟩,⟨⟨(R u76 Z541 76),Z4071,(R u76 Z541 76),(R u76 Z541 76)⟩,(R Z1470 u157 157),(R u37 Z2287 37),Z3193⟩,⟨(R u21 (R u1 Z836 1) 21),Z1573,(R Z2431 u79 79),Z3488⟩,⟨Z1028,(R Z1787 u36 36),(R u100 Z2676 100),Z3868⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4012,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1222,Z2046,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z622,Z4092,Z622,Z622⟩,Z1511,Z2343,Z3247⟩,⟨Z906,Z1614,Z2477,Z3598⟩,⟨(R u85 Z1062 85),(R u100 Z1856 100),(R u100 Z2693 100),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3941,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1069 85),(R u100 Z1867 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z284,Z4017,Z284,Z284⟩,(R u120 Z1227 120),(R u120 Z2053 120),(R u121 Z2939 121)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4099,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1516,(R Z2354 u42 42),Z3262⟩,⟨Z924,(R (R Z1630 u64 64) u160 160),(R Z2486 u108 108),Z3609⟩⟩,⟨⟨⟨Z35,Z3960,Z35,Z35⟩,(R u85 Z1109 85),(R u101 Z1898 101),(R u120 Z2794 120)⟩,⟨⟨Z402,Z4036,Z402,Z402⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),(R u121 Z3041 121)⟩,⟨⟨Z731,Z4138,Z731,Z731⟩,Z1539,Z2375,(R u120 Z3305 120)⟩,⟨Z959,Z1656,Z2586,Z3665⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3979 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1157 85),(R u101 Z1941 101),Z2849⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4057,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,Z1384,Z2214,(R u121 Z3138 121)⟩,⟨⟨(R u76 Z814 76),Z4158,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1559,Z2401,Z3351⟩,⟨Z990,(R u100 Z1751 100),Z2642,Z3814⟩⟩,⟨⟨⟨Z147,Z3999,Z147,Z147⟩,Z1196,(R u101 Z1999 101),(R u120 Z2907 120)⟩,⟨⟨Z554,Z4077,Z554,Z554⟩,(R u85 Z1487 85),(R u101 Z2310 101),(R Z3207 u122 122)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1584,Z2439,Z3505⟩,⟨(R Z1039 u92 92),(R u100 Z1799 100),(R u100 Z2681 100),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3945,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1077 21),(R u37 Z1873 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z296 u69 69),Z4021,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1239 57),(R u120 Z2057 120),(R u121 Z2943 121)⟩,⟨⟨Z674,Z4124,Z674,Z674⟩,Z1520,(R u106 Z2361 106),Z3293⟩,⟨Z930,Z1635,(R u121 Z2516 121),Z3632⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3964 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1128,(R u37 Z1907 37),Z2804⟩,⟨⟨Z406,Z4042,Z406,Z406⟩,Z1319,Z2170,(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨(R Z749 u143 143),Z4142,(R Z749 u143 143),(R Z749 u143 143)⟩,Z1543,Z2385,Z3309⟩,⟨Z969,(R u37 (R u1 Z1666 1) 37),(R Z2592 u122 122),Z3689⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3983,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1167 85),(R u37 Z1961 37),(R u120 Z2888 120)⟩,⟨⟨Z528,Z4062,Z528,Z528⟩,(R Z1390 u92 92),(R Z2220 u108 108),Z3158⟩,⟨⟨Z819,Z4165,Z819,Z819⟩,Z1563,Z2411,Z3418⟩,⟨(R (R Z1015 u28 28) u148 148),(R u106 Z1756 106),Z2646,Z3820⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4003,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1213,Z2020,(R u120 Z2911 120)⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),Z4085,(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,Z1500,(R u101 Z2317 101),Z3226⟩,⟨Z894,Z1597,(R (R Z2458 u64 64) u176 176),Z3521⟩,⟨(R u21 Z1045 21),Z1809,(R u120 (R u100 Z2685 100) 120),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3951,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1083 21),(R u37 (R Z1888 u5 5) 37),Z2773⟩,⟨⟨Z332,Z4027,Z332,Z332⟩,(R u57 Z1251 57),(R Z2086 u42 42),(R u121 Z3027 121)⟩,⟨⟨Z690,Z4128,Z690,Z690⟩,Z1527,(R u106 Z2367 106),Z3297⟩,⟨Z936,Z1642,(R (R Z2562 u58 58) u178 178),Z3641⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3968 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1133 21),(R u37 Z1913 37),(R Z2829 u56 56)⟩,⟨⟨(R u65 Z443 65),Z4047,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1339 u74 74) u122 122),Z2179,(R u57 Z3106 57)⟩,⟨⟨Z781,Z4147,Z781,Z781⟩,Z1547,Z2389,Z3318⟩,⟨Z979,(R u101 (R u65 Z1692 65) 101),Z2610,Z3704⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3987,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1171 85),(R u37 Z1972 37),(R u120 Z2896 120)⟩,⟨⟨Z532,Z4066,Z532,Z532⟩,(R u21 Z1449 21),(R u37 Z2278 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z823,Z1570,Z2420,Z3425⟩,⟨Z1021,Z1782,Z2656,Z3825⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4007,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u120 Z1218 120),(R u120 (R u100 Z2043 100) 120),(R u57 Z2926 57)⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z4089,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,Z1506,Z2332,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z899,Z1606,Z2464,Z3545⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z1847 100),(R u120 (R u100 Z2690 100) 120),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3955,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1104 85),(R u101 Z1892 101),(R u120 Z2790 120)⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4032,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R u121 Z1271 121),(R u121 Z2102 121),(R u121 Z3037 121)⟩,⟨⟨(R Z719 u74 74),Z4133,(R Z719 u74 74),(R Z719 u74 74)⟩,Z1533,Z2371,(R u120 Z3301 120)⟩,⟨Z945,Z1652,(R (R Z2567 u58 58) u178 178),Z3649⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3974 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1143 21),(R u101 Z1936 101),(R u120 Z2839 120)⟩,⟨⟨(R Z455 u74 74),Z4051,(R Z455 u74 74),(R Z455 u74 74)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2194 u59 59) u171 171),(R u57 Z3118 57)⟩,⟨⟨Z791,Z4152,Z791,Z791⟩,Z1554,Z2395,Z3323⟩,⟨Z984,Z1712,(R (R Z2618 u59 59) u179 179),Z3749⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3991,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1188,(R u101 Z1995 101),(R u120 Z2903 120)⟩,⟨⟨(R u76 Z542 76),Z4072,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u85 Z1475 85),(R u37 Z2290 37),Z3200⟩,⟨(R u21 (R u1 Z842 1) 21),Z1574,(R Z2432 u79 79),Z3491⟩,⟨Z1031,(R Z1788 u36 36),Z2677,Z3870⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4013,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u120 Z1223 120),(R u120 Z2047 120),(R u121 Z2935 121)⟩,⟨⟨(R Z639 u5 5),Z4093,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1512,Z2344,Z3258⟩,⟨Z920,Z1620,(R Z2482 u108 108),Z3601⟩,⟨(R u85 Z1064 85),(R u100 Z1857 100),Z2700,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3942,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1073 85),(R (R u100 Z1868 100) u108 108),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z287,Z4018,Z287,Z287⟩,(R u120 Z1228 120),(R u120 (R u100 Z2054 100) 120),(R u121 Z2940 121)⟩,⟨⟨(R Z669 u69 69),Z4100,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1517,(R u106 Z2356 106),Z3263⟩,⟨Z925,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2487 u108 108),Z3610⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3961 u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1110 85),(R u101 Z1901 101),(R u120 Z2795 120)⟩,⟨⟨Z403,Z4037,Z403,Z403⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),Z3052⟩,⟨⟨Z734,Z4139,Z734,Z734⟩,Z1540,Z2379,Z3306⟩,⟨Z962,(R Z1657 u92 92),(R Z2588 u122 122),Z3666⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3980 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1158 85),Z1958,Z2850⟩,⟨⟨Z512,Z4058,Z512,Z512⟩,Z1387,(R Z2217 u108 108),(R u121 Z3143 121)⟩,⟨⟨(R u76 Z815 76),Z4159,(R u76 Z815 76),(R u76 Z815 76)⟩,Z1560,Z2402,Z3412⟩,⟨(R (R Z1011 u28 28) u148 148),(R u106 (R u100 Z1752 100) 106),Z2643,Z3816⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4000,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1199,(R u101 Z2000 101),(R u120 Z2908 120)⟩,⟨⟨Z558,Z4078,Z558,Z558⟩,(R u85 Z1490 85),(R u101 Z2311 101),(R Z3209 u122 122)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1586,Z2448,Z3506⟩,⟨(R Z1040 u92 92),(R u100 Z1800 100),Z2682,Z3900⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3946,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1078 21),(R u37 Z1874 37),Z2753⟩,⟨⟨(R Z297 u69 69),Z4024,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u57 Z1242 57),Z2064,(R u121 Z2944 121)⟩,⟨⟨Z683,Z4125,Z683,Z683⟩,Z1521,(R u106 Z2362 106),Z3294⟩,⟨Z932,Z1636,Z2537,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3965 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1129,(R u37 Z1908 37),Z2806⟩,⟨⟨(R u1 Z408 1),Z4043,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1336 u92 92) u122 122),Z2172,(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z777,Z4143,Z777,Z777⟩,Z1544,Z2386,(R u120 Z3310 120)⟩,⟨Z970,(R u37 (R u1 Z1672 1) 37),(R Z2593 u122 122),Z3690⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3984,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1168 85),(R u37 Z1962 37),(R u120 Z2889 120)⟩,⟨⟨Z529,Z4063,Z529,Z529⟩,(R Z1391 u92 92),(R Z2221 u108 108),Z3178⟩,⟨⟨(R u76 Z820 76),Z4166,(R u76 Z820 76),(R u76 Z820 76)⟩,Z1565,Z2413,Z3420⟩,⟨Z1016,Z1757,Z2647,Z3821⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4004,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u120 Z1215 120),Z2026,(R u57 Z2923 57)⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4086,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,Z1501,(R u101 Z2320 101),Z3231⟩,⟨Z896,(R Z1600 u79 79),(R (R Z2459 u64 64) u176 176),Z3522⟩,⟨(R u21 Z1049 21),Z1811,(R u120 Z2686 120),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3952,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1085 21),(R u101 Z1889 101),(R Z2774 u56 56)⟩,⟨⟨Z333,Z4028,Z333,Z333⟩,Z1256,(R u121 (R u106 Z2093 106) 121),(R u121 Z3028 121)⟩,⟨⟨Z701,Z4130,Z701,Z701⟩,Z1529,(R u106 Z2368 106),(R u120 Z3298 120)⟩,⟨Z941,Z1646,(R (R Z2563 u58 58) u178 178),Z3642⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3971 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1140 21),(R u101 Z1932 101),(R Z2830 u56 56)⟩,⟨⟨(R u65 Z446 65),Z4048,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2188,(R u57 Z3111 57)⟩,⟨⟨Z785,Z4148,Z785,Z785⟩,Z1550,Z2390,Z3319⟩,⟨Z980,(R u101 (R u65 Z1698 65) 101),Z2613,Z3742⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3988,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1180,(R u101 Z1985 101),(R u120 Z2898 120)⟩,⟨⟨(R Z533 u12 12),Z4069,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u21 Z1458 21),(R u37 Z2281 37),(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z827 u79 79),Z1571,Z2425,Z3427⟩,⟨Z1022,Z1783,Z2662,Z3854⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4008,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1219,(R u100 Z2044 100),(R u57 Z2927 57)⟩,⟨⟨(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),Z4090,(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108)⟩,Z1507,Z2333,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z901,Z1608,Z2465,Z3557⟩,⟨(R u85 Z1060 85),(R u100 Z1848 100),(R u120 Z2691 120),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3956,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1106 85),(R u101 Z1894 101),(R u120 Z2791 120)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4033,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u121 Z1274 121),(R u121 Z2106 121),(R u121 Z3038 121)⟩,⟨⟨(R Z723 u74 74),Z4134,(R Z723 u74 74),(R Z723 u74 74)⟩,Z1536,(R u106 Z2372 106),Z3302⟩,⟨Z946,(R Z1653 u92 92),Z2579,Z3651⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z3975 u79 79),(R Z87 u74 74),(R Z87 u74 74)⟩,(R u21 Z1144 21),(R u101 Z1937 101),(R u120 Z2840 120)⟩,⟨⟨Z465,Z4052,Z465,Z465⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2195 u59 59) u171 171),Z3129⟩,⟨⟨Z792,Z4153,Z792,Z792⟩,Z1556,Z2398,Z3325⟩,⟨Z985,(R (R Z1734 u36 36) u42 42),Z2627,Z3752⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3992,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1190,(R u101 Z1996 101),(R u120 Z2904 120)⟩,⟨⟨(R u76 Z546 76),Z4073,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u85 Z1478 85),(R Z2299 u173 173),Z3204⟩,⟨(R u21 (R u1 Z847 1) 21),Z1577,(R Z2433 u79 79),Z3495⟩,⟨(R Z1036 u92 92),(R u100 Z1796 100),(R u120 Z2678 120),Z3896⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4014,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u120 Z1224 120),(R u100 Z2048 100),(R u121 Z2936 121)⟩,⟨⟨(R Z643 u5 5),Z4094,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1513,Z2345,Z3259⟩,⟨Z921,(R (R Z1627 u28 28) u160 160),(R Z2483 u108 108),Z3602⟩,⟨(R u85 Z1065 85),(R u100 Z1860 100),(R u37 (R u21 Z2710 21) 37),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3943,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 (R Z1075 u69 69) 85),(R (R u100 Z1869 100) u108 108),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z289,Z4019,Z289,Z289⟩,Z1229,(R u100 Z2055 100),(R u121 Z2941 121)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4101,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1518,Z2358,Z3291⟩,⟨Z927,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2488,Z3611⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3962 u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1111 85),(R u101 (R Z1904 u69 69) 101),Z2796⟩,⟨⟨Z404,Z4040,Z404,Z404⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R u106 (R Z2168 u74 74) 106) u122 122),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨(R Z745 u143 143),Z4140,(R Z745 u143 143),(R Z745 u143 143)⟩,Z1541,Z2382,(R u120 Z3307 120)⟩,⟨Z967,(R Z1658 u92 92),(R Z2589 u122 122),Z3668⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3981,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1159 85),(R u37 Z1959 37),Z2858⟩,⟨⟨Z524,Z4059,Z524,Z524⟩,(R Z1388 u92 92),(R Z2218 u108 108),(R u121 Z3144 121)⟩,⟨⟨(R u76 Z816 76),Z4160,(R u76 Z816 76),(R u76 Z816 76)⟩,Z1561,Z2406,Z3415⟩,⟨(R (R Z1013 u28 28) u148 148),(R u106 (R u100 Z1753 100) 106),Z2644,Z3817⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4001,(R u100 Z174 100),(R u100 Z174 100)⟩,(R Z1205 u56 56),Z2009,(R u120 Z2909 120)⟩,⟨⟨(R Z564 u79 79),Z4083,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u85 Z1493 85),(R u101 Z2313 101),(R Z3210 u122 122)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1588,(R (R Z2456 u64 64) u176 176),Z3517⟩,⟨(R Z1041 u92 92),(R u100 Z1801 100),(R u100 Z2683 100),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3947,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),(R u37 Z1878 37),Z2770⟩,⟨⟨(R Z298 u69 69),Z4025,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1245 57),(R u57 Z2076 57),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z684,Z4126,Z684,Z684⟩,Z1522,Z2365,(R u120 Z3295 120)⟩,⟨Z933,Z1640,Z2541,Z3637⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3966 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1130 21),(R u37 Z1910 37),Z2823⟩,⟨⟨(R u1 Z415 1),Z4044,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),Z2174,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z779,Z4145,Z779,Z779⟩,Z1545,Z2387,Z3313⟩,⟨Z971,(R u37 (R u1 Z1677 1) 37),Z2594,Z3694⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3985,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1169 85),(R u37 Z1969 37),(R u120 Z2891 120)⟩,⟨⟨Z530,Z4064,Z530,Z530⟩,(R Z1392 u92 92),Z2222,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u76 Z821 76),Z4167,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1566,Z2414,Z3422⟩,⟨Z1018,(R u106 Z1758 106),Z2649,Z3823⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4005,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1216,(R (R Z2034 u36 36) u56 56),(R u57 Z2924 57)⟩,⟨⟨(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),Z4087,(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108)⟩,Z1503,Z2325,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z897,(R Z1603 u79 79),(R (R Z2460 u64 64) u176 176),Z3524⟩,⟨(R u21 Z1052 21),Z1817,(R u100 Z2687 100),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3953,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1102 u150 150),(R u101 Z1890 101),(R Z2776 u56 56)⟩,⟨⟨Z336,Z4029,Z336,Z336⟩,(R u121 Z1265 121),(R u121 (R u106 Z2096 106) 121),(R u121 Z3029 121)⟩,⟨⟨Z713,Z4131,Z713,Z713⟩,Z1530,Z2369,(R u120 Z3299 120)⟩,⟨Z943,Z1647,(R (R Z2565 u58 58) u178 178),Z3644⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3972 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1141 21),(R u101 Z1933 101),(R u120 Z2837 120)⟩,⟨⟨(R u65 Z449 65),Z4049,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1341,(R (R Z2191 u59 59) u171 171),(R u57 Z3112 57)⟩,⟨⟨Z786,Z4149,Z786,Z786⟩,Z1551,Z2392,Z3321⟩,⟨Z982,(R u101 (R u65 Z1703 65) 101),(R (R Z2615 u59 59) u179 179),Z3746⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3989,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,(R u101 Z1986 101),(R u120 Z2899 120)⟩,⟨⟨(R Z534 u12 12),Z4070,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u21 Z1462 21),(R u37 Z2284 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z830,Z1572,(R Z2430 u79 79),Z3447⟩,⟨Z1027,Z1785,(R u120 Z2674 120),Z3866⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4011,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u120 Z1221 120),(R u120 Z2045 120),(R u57 Z2928 57)⟩,⟨⟨Z621,Z4091,Z621,Z621⟩,Z1510,Z2339,(R (R Z3237 u59 59) u191 191)⟩,⟨Z903,Z1609,Z2476,Z3560⟩,⟨(R u85 Z1061 85),(R u100 Z1854 100),(R u120 (R u100 Z2692 100) 120),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3958,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),(R u101 Z1895 101),(R u120 Z2792 120)⟩,⟨⟨Z353,Z4034,Z353,Z353⟩,(R u121 Z1277 121),(R u121 Z2109 121),(R u121 Z3039 121)⟩,⟨⟨Z725,Z4135,Z725,Z725⟩,Z1537,(R u106 Z2373 106),Z3303⟩,⟨Z954,(R Z1654 u92 92),Z2580,Z3661⟩⟩,⟨⟨⟨Z88,(R Z3976 u79 79),Z88,Z88⟩,(R Z1154 u151 151),(R u101 Z1938 101),(R u120 Z2841 120)⟩,⟨⟨Z476,Z4055,Z476,Z476⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2196 u59 59) u171 171),(R u121 Z3132 121)⟩,⟨⟨Z793,Z4156,Z793,Z793⟩,Z1557,Z2399,Z3327⟩,⟨Z988,(R u106 (R u100 Z1749 100) 106),Z2630,Z3756⟩⟩,⟨⟨⟨Z139,Z3997,Z139,Z139⟩,Z1193,(R u101 Z1997 101),(R u120 Z2905 120)⟩,⟨⟨(R u76 Z547 76),Z4074,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u85 Z1481 85),(R u101 Z2304 101),(R Z3205 u122 122)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1580,(R Z2434 u79 79),Z3500⟩,⟨(R Z1037 u92 92),(R u100 Z1797 100),(R u120 (R u100 Z2679 100) 120),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4015,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1225,(R u120 (R u100 Z2049 100) 120),(R u121 Z2937 121)⟩,⟨⟨Z651,Z4097,Z651,Z651⟩,Z1514,Z2349,Z3260⟩,⟨Z922,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2484 u108 108),Z3603⟩,⟨(R u85 Z1066 85),(R (R u100 Z1865 100) u108 108),(R u37 (R u21 Z2716 21) 37),Z3917⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
