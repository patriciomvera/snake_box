import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s2598906 : Store4 := (node (node (node (node (node (lf 57349) (lf 1387141674136125460) (lf 17114587343) (lf 3375457)) (node (lf 6493974569610265067656) (lf 17114325179) (lf 140203773452463) (lf 1835104)) (node (lf 10403094669) (lf 15906611405) (lf 16846119099) (lf 10403094669)) (node (lf 101716168319113) (lf 1108007568553951430) (lf 3473689) (lf 101716168319113))) (node (node (lf 11074183301) (lf 12953526441) (lf 1153045214430625952) (lf 3285391)) (node (lf 46730922074117) (lf 9445602263833815416992) (lf 13577312605488242360368) (lf 131956831289446)) (node (lf 1318945) (lf 8781650092566125265038) (lf 2089087) (lf 1318945)) (node (lf 11611185293) (lf 1810525) (lf 3326251) (lf 11611185293))) (node (node (lf 13355901063) (lf 35738221977645) (lf 1108016365720846534) (lf 3441021)) (node (lf 14295408773) (lf 14430101703) (lf 2056439) (lf 14295408773)) (node (lf 15100813465) (lf 5839167571) (lf 17249067201) (lf 15100813465)) (node (lf 8781505959783715618958) (lf 139103322218709) (lf 3440961) (lf 8781505959783715618958))) (node (node (lf 9731907717) (lf 16980123837) (lf 15906480301) (lf 139647641436176)) (node (lf 1261025489527685140) (lf 181425459019852) (lf 2097398) (lf 1261025489527685140)) (node (lf 1324083581899038726) (lf 12544200348022960848916) (lf 3318163) (lf 1324083581899038726)) (node (lf 132504104607919) (lf 69825364451415) (lf 3293521) (lf 132504104607919)))) (node (node (node (lf 1204357) (lf 103916265447589) (lf 53332689952801) (lf 3490145)) (node (lf 7674638256168252833928) (lf 35738356260913) (lf 1144046262788145326) (lf 2080894)) (node (lf 990895282853200020) (lf 6376005711) (lf 1711436586065690716) (lf 990895282853200020)) (node (lf 385069) (lf 1108007568553853078) (lf 3309863) (lf 385069))) (node (node (lf 1105927) (lf 4228358203) (lf 15839543492) (lf 3441009)) (node (lf 10268876947) (lf 1679557) (lf 141303419347153) (lf 10268876947)) (node (lf 53330676293649) (lf 62128917192721) (lf 1720444884026638398) (lf 53330676293649)) (node (lf 15906218125) (lf 53332555767885) (lf 3424565) (lf 15906218125))) (node (node (lf 13745036271623) (lf 11658630518499585720364) (lf 1108016365720617126) (lf 3359103)) (node (lf 47830433718291) (lf 14430036103) (lf 2056419) (lf 47830433718291)) (node (lf 29139809902597) (lf 5839151123) (lf 141304224686273) (lf 29139809902597)) (node (lf 35737416622097) (lf 16980386013) (lf 3547567) (lf 35737416622097))) (node (node (lf 92919001391241) (lf 16980091053) (lf 62129856897103) (lf 131951596797976)) (node (lf 101715631349911) (lf 14631420108) (lf 2097336) (lf 101715631349911)) (node (lf 127004935774343) (lf 120960574963860) (lf 3449251) (lf 127004935774343)) (node (lf 132504104607917) (lf 140202833862875) (lf 3490133) (lf 132504104607917)))) (node (node (node (lf 4630585349) (lf 828761849185206420) (lf 1585320401457250336) (lf 3408231)) (node (lf 12013756563) (lf 11806208975238779502624) (lf 62129856946225) (lf 131954281152576)) (node (lf 10805797015) (lf 14027448519) (lf 141304224768237) (lf 10805797015)) (node (lf 12483674284) (lf 104576584825608357357961242) (lf 3457321) (lf 12483674284))) (node (node (lf 4764917767) (lf 12819325083) (lf 15839297700) (lf 3506547)) (node (lf 14295408787) (lf 14295867589) (lf 1153054011731607728) (lf 14295408787)) (node (lf 1843361) (lf 14027448465) (lf 9445881521099734106302) (lf 1843361)) (node (lf 12819243183) (lf 12839492372788973043788) (lf 3277117) (lf 12819243183))) (node (node (lf 22541666230281) (lf 12685107381) (lf 68727060930605) (lf 3473791)) (node (lf 10268893331) (lf 1035945575865442438) (lf 1859763) (lf 10268893331)) (node (lf 12148088997) (lf 14698602707) (lf 9482770506746634698944) (lf 12148088997)) (node (lf 35737416572945) (lf 16980353229) (lf 3293511) (lf 35737416572945))) (node (node (lf 9731940485) (lf 69823350956079) (lf 69826438291535) (lf 123156577386536)) (node (lf 828750302635278472) (lf 7315497029) (lf 8389615675) (lf 828750302635278472)) (node (lf 10920688686960707141640) (lf 1761367) (lf 3293449) (lf 10920688686960707141640)) (node (lf 3557187603) (lf 15101321423) (lf 3424599) (lf 3557187603)))) (node (node (node (lf 11074084997) (lf 106115288703129) (lf 1153045214564942032) (lf 3539303)) (node (lf 29138736029715) (lf 141300197695649) (lf 62129454063665) (lf 138552693194836)) (node (lf 999887088542466190) (lf 14966972615) (lf 1153060609606910140) (lf 999887088542466190)) (node (lf 11879686309) (lf 16846151899) (lf 3195179) (lf 11879686309))) (node (node (lf 13355786375) (lf 1548349) (lf 13208364209916567371814) (lf 3219847)) (node (lf 14295441557) (lf 56630687948871) (lf 1007667) (lf 14295441557)) (node (lf 12953329809) (lf 16175079633) (lf 141304359002353) (lf 12953329809)) (node (lf 16040452263) (lf 139103053766869) (lf 3326271) (lf 16040452263))) (node (node (lf 92919001325703) (lf 12953559221) (lf 16175177901) (lf 1179664)) (node (lf 14429642887) (lf 114362498449544) (lf 2023655) (lf 14429642887)) (node (lf 810742502202318980) (lf 1744981) (lf 3227907) (lf 810742502202318980)) (node (lf 106114751783081) (lf 69825498701915) (lf 3244363) (lf 106114751783081))) (node (node (lf 113809185431687) (lf 140200686117051) (lf 132507192058031) (lf 123157382692916)) (node (lf 1532059) (lf 15906513101) (lf 16980599003) (lf 1532059)) (node (lf 10920940892388331913224) (lf 1540278906820018198) (lf 3293463) (lf 10920940892388331913224)) (node (lf 12550824083) (lf 17114587355) (lf 3391835) (lf 12550824083))))) (node (node (node (node (lf 155653) (lf 1387137825643986964) (lf 9371954918371161194702) (lf 3408225)) (node (lf 7674566190327676371080) (lf 17114325167) (lf 131407143362735) (lf 1884262)) (node (lf 12684845205) (lf 15906480269) (lf 1144052860663316666) (lf 12684845205)) (node (lf 792726454291169416) (lf 999917328870719638) (lf 3490073) (lf 792726454291169416))) (node (node (lf 13221666949) (lf 12953526425) (lf 1859683) (lf 3342703)) (node (lf 46732801155093) (lf 1613893) (lf 13577312604388730732592) (lf 139654083887216)) (node (lf 35736342700049) (lf 1712209) (lf 1720444884832075870) (lf 35736342700049)) (node (lf 15906218149) (lf 53332555817045) (lf 3227955) (lf 15906218149))) (node (node (lf 13356032135) (lf 68723839311925) (lf 1108016365720846502) (lf 3473789)) (node (lf 14295670933) (lf 15503843527) (lf 2023651) (lf 14295670933)) (node (lf 15100813457) (lf 6107603027) (lf 17249050865) (lf 15100813457)) (node (lf 1450033) (lf 15101305045) (lf 3473729) (lf 1450033))) (node (node (lf 92919001325701) (lf 12685058221) (lf 1135039063399170220) (lf 1245208)) (node (lf 1261021641035644936) (lf 1695949) (lf 17181884600) (lf 1261021641035644936)) (node (lf 1324114368627269638) (lf 1531274456545656852) (lf 3326211) (lf 1324114368627269638)) (node (lf 106114751766697) (lf 69825364418639) (lf 3375445) (lf 106114751766697)))) (node (node (node (lf 9798992004) (lf 101716973625493) (lf 53332555735073) (lf 3514795)) (node (lf 5570224147) (lf 35738356260897) (lf 1144045712428351662) (lf 116561118134336)) (node (lf 990895282853200012) (lf 7449747535) (lf 1711436586065690684) (lf 990895282853200012)) (node (lf 163831125229612) (lf 6376104027) (lf 3326247) (lf 163831125229612))) (node (node (lf 1543577607) (lf 4228341811) (lf 15839543460) (lf 3457393)) (node (lf 99516071190675) (lf 1745093) (lf 141303419347121) (lf 99516071190675)) (node (lf 1319065) (lf 12396644407632502292496) (lf 141304358985967) (lf 1319065)) (node (lf 4228243495) (lf 68725987057749) (lf 3506485) (lf 4228243495))) (node (node (lf 22541666164743) (lf 11658900734477227950124) (lf 62129454243881) (lf 3383707)) (node (lf 47830433718279) (lf 15503777927) (lf 2056403) (lf 47830433718279)) (node (lf 29140078338053) (lf 14430150867) (lf 17248952545) (lf 29140078338053)) (node (lf 62126769446959) (lf 139103053717709) (lf 3178821) (lf 62126769446959))) (node (node (lf 10268844169) (lf 9298023808194401697964) (lf 62129856897071) (lf 138548666662936)) (node (lf 720660063086346376) (lf 5436448837) (lf 2056315) (lf 720660063086346376)) (node (lf 95668787273862) (lf 117112082825364) (lf 3514795) (lf 95668787273862)) (node (lf 132504104607889) (lf 15101321435) (lf 3539285) (lf 132504104607889)))) (node (node (node (lf 4630683653) (lf 846776247694688404) (lf 1585320401323032608) (lf 3424615)) (node (lf 14161240211) (lf 1441187619047604256) (lf 62129856716849) (lf 138551351017536)) (node (lf 10403111055) (lf 14966989007) (lf 141304224653533) (lf 10403111055)) (node (lf 1417261) (lf 14967087323) (lf 3506473) (lf 1417261))) (node (node (lf 4765048839) (lf 12550824091) (lf 1892455) (lf 3252619)) (node (lf 117110136283283) (lf 13758931077) (lf 1153054011597390000) (lf 117110136283283)) (node (lf 10805780625) (lf 15101206733) (lf 9445881521099733975230) (lf 10805780625)) (node (lf 16040468655) (lf 123709890978005) (lf 3211583) (lf 16040468655))) (node (node (lf 9740061023700435124228) (lf 139100906021045) (lf 1639378441399271468) (lf 3506559)) (node (lf 10268893319) (lf 13356277897) (lf 1728691) (lf 10268893319)) (node (lf 11342749829) (lf 14430134419) (lf 3162371) (lf 11342749829)) (node (lf 62126769446953) (lf 9298167940976811344076) (lf 3342663) (lf 62126769446953))) (node (node (lf 11611021453) (lf 1432179870104240174) (lf 69826438291503) (lf 138549740404776)) (node (lf 828750302635262088) (lf 7315628109) (lf 8523833435) (lf 828750302635262088)) (node (lf 10920940892388331929636) (lf 52232641372183) (lf 3178773) (lf 10920940892388331929636)) (node (lf 1378133375302656018) (lf 17114603743) (lf 3473751) (lf 1378133375302656018)))) (node (node (node (lf 13221568645) (lf 12953526453) (lf 1013431976714698912) (lf 3178861)) (node (lf 46730922074131) (lf 9445602264933595545760) (lf 13577312605488510992464) (lf 139652204838996)) (node (lf 999903581619568790) (lf 16040714439) (lf 1153060609606779068) (lf 999903581619568790)) (node (lf 12685025453) (lf 14967070875) (lf 3244331) (lf 12685025453))) (node (node (lf 11208351879) (lf 35738222026805) (lf 13208364209916567142438) (lf 3375485)) (node (lf 99516071190661) (lf 56630151012359) (lf 811059) (lf 99516071190661)) (node (lf 15100813457) (lf 15101206673) (lf 141304359002305) (lf 15100813457)) (node (lf 12819226767) (lf 14832853205) (lf 3350935) (lf 12819226767))) (node (node (lf 10268778631) (lf 139101174472885) (lf 139104396091565) (lf 117657408552976)) (node (lf 1253401) (lf 13289160840) (lf 2023639) (lf 1253401)) (node (lf 1368103) (lf 1531274456545771588) (lf 3252619) (lf 1368103)) (node (lf 97318524493969) (lf 53332690001999) (lf 3260747) (lf 97318524493969))) (node (node (lf 11745239183) (lf 12953575599) (lf 140203907735727) (lf 1572928)) (node (lf 1794203) (lf 14832738501) (lf 16980598971) (lf 1794203)) (node (lf 101716168335525) (lf 1540282755446259734) (lf 3375385) (lf 101716168335525)) (node (lf 102266662445202) (lf 140202699579599) (lf 3277149) (lf 102266662445202))))) (node (node (node (node (lf 141838207991812) (lf 1387141674136010772) (lf 1843297) (lf 3440993)) (node (lf 7674638256168252850316) (lf 1144019871287689390) (lf 1144046262788341966) (lf 1966192)) (node (lf 846764701211852940) (lf 1695823) (lf 2072701) (lf 846764701211852940)) (node (lf 828755251310133384) (lf 1108007568553951382) (lf 3522841) (lf 828755251310133384))) (node (node (lf 13221798021) (lf 12416524441) (lf 1892579) (lf 3375473)) (node (lf 46732801122309) (lf 178125984538628) (lf 141303419363565) (lf 46732801122309)) (node (lf 53328528744465) (lf 62128917192783) (lf 1720444884832075838) (lf 53328528744465)) (node (lf 12684992653) (lf 68725987057755) (lf 3375413) (lf 12684992653))) (node (node (lf 7305658333200028598407) (lf 68723839311917) (lf 1071983720075411622) (lf 3506557)) (node (lf 117110136283269) (lf 13893165191) (lf 2023635) (lf 117110136283269)) (node (lf 1351717) (lf 5704933395) (lf 17249050849) (lf 1351717)) (node (lf 35737416622121) (lf 139103322218701) (lf 3506497) (lf 35737416622121))) (node (node (lf 10268778629) (lf 139100905971885) (lf 1957999) (lf 105563317338136)) (node (lf 1261025489527685128) (lf 1794253) (lf 17181884600) (lf 1261025489527685128)) (node (lf 96218610196615) (lf 117112149942421) (lf 3350935) (lf 96218610196615)) (node (lf 97318390276241) (lf 12913288357382577635406) (lf 3391829) (lf 97318390276241)))) (node (node (node (lf 1089541) (lf 846777897163571364) (lf 1585320401457348688) (lf 3539297)) (node (lf 10134659219) (lf 1441187619047702576) (lf 1974385) (lf 117660629778496)) (node (lf 990895282450497676) (lf 6375989319) (lf 1711436586065559612) (lf 990895282450497676)) (node (lf 1433773) (lf 6241869907) (lf 3408169) (lf 1433773))) (node (node (lf 4764803079) (lf 12819341499) (lf 15168209060) (lf 3482023)) (node (lf 117108257235091) (lf 14295801989) (lf 1153054011731837104) (lf 117108257235091)) (node (lf 1319057) (lf 15101206735) (lf 141304358985951) (lf 1319057)) (node (lf 7449600047) (lf 68725987057741) (lf 3522869) (lf 7449600047))) (node (node (lf 13745036271621) (lf 106115557187765) (lf 1941613) (lf 3408255)) (node (lf 1252013892092182534) (lf 127007486173319) (lf 2056371) (lf 1252013892092182534)) (node (lf 11611218085) (lf 14698586323) (lf 17248952513) (lf 11611218085)) (node (lf 35737416605737) (lf 14832804045) (lf 3293509) (lf 35737416605737))) (node (node (lf 11342585993) (lf 1564735) (lf 69826572574799) (lf 139648178307096)) (node (lf 828750302635278484) (lf 6241787981) (lf 8523849851) (lf 828750302635278484)) (node (lf 126455515504774) (lf 990909030104334484) (lf 3547567) (lf 126455515504774)) (node (lf 1466419) (lf 15101321431) (lf 3359063) (lf 1466419)))) (node (node (node (lf 4630814725) (lf 846777897163456660) (lf 141302345490653) (lf 3457383)) (node (lf 7748434236364146507923) (lf 1441187618913386528) (lf 62129722695761) (lf 123159530176596)) (node (lf 14966841499) (lf 16040730831) (lf 141304224653501) (lf 14966841499)) (node (lf 4094009381) (lf 14832853147) (lf 3522857) (lf 4094009381))) (node (node (lf 10134560903) (lf 16845856923) (lf 61029808365639) (lf 3449251)) (node (lf 10268876933) (lf 14295801989) (lf 1007715) (lf 10268876933)) (node (lf 12953329817) (lf 16174948557) (lf 9408965512754617893054) (lf 12953329817)) (node (lf 12819226791) (lf 139103322218715) (lf 3277119) (lf 12819226791))) (node (node (lf 84122371432583) (lf 16980091067) (lf 16980517101) (lf 3539327)) (node (lf 14429659287) (lf 13960265924) (lf 1126035161941164210) (lf 14429659287)) (node (lf 12148121765) (lf 14698569875) (lf 3187075) (lf 12148121765)) (node (lf 62125695639569) (lf 1826911) (lf 3162443) (lf 62125695639569))) (node (node (lf 13758505101) (lf 1432213954964701230) (lf 13503521126143398363182) (lf 1474612)) (node (lf 155035032051730) (lf 14027432133) (lf 8523833403) (lf 155035032051730)) (node (lf 10920940888539839889416) (lf 1540282755446358086) (lf 3211543) (lf 10920940888539839889416)) (node (lf 12550840499) (lf 140202699612375) (lf 3490135) (lf 12550840499)))) (node (node (node (lf 11074117765) (lf 12416622761) (lf 1153045214564941984) (lf 3309933)) (node (lf 46732801122323) (lf 9445602264933595480224) (lf 13577312605488510992432) (lf 131955757547606)) (node (lf 999903581619568782) (lf 16040845519) (lf 1139548160517701820) (lf 999903581619568782)) (node (lf 15906250925) (lf 14698569883) (lf 3260715) (lf 15906250925))) (node (node (lf 13355835527) (lf 68723839311931) (lf 127008828350631) (lf 3391869)) (node (lf 117108257235077) (lf 56630687883271) (lf 679987) (lf 117108257235077)) (node (lf 15101075617) (lf 16174948497) (lf 17249067249) (lf 15101075617)) (node (lf 16040583343) (lf 16980353243) (lf 3375425) (lf 16040583343))) (node (node (lf 11342520455) (lf 12953559213) (lf 16980484301) (lf 123154966773776)) (node (lf 18143619768341) (lf 13960265864) (lf 17114783959) (lf 18143619768341)) (node (lf 56628003282983) (lf 1531274456545771540) (lf 3260675) (lf 56628003282983)) (node (lf 132503030849705) (lf 69825498701911) (lf 3293515) (lf 132503030849705))) (node (node (lf 13892722831) (lf 140200686117039) (lf 132507191861423) (lf 1736788)) (node (lf 12550627475) (lf 15906480325) (lf 17114816731) (lf 12550627475)) (node (lf 101716705222823) (lf 122609976631495) (lf 3408153) (lf 101716705222823)) (node (lf 1482805) (lf 14967038159) (lf 3211615) (lf 1482805))))) (node (node (node (node (lf 1106053) (lf 101716973740181) (lf 53332690051153) (lf 3473761)) (node (lf 7674638256168252850312) (lf 1581121) (lf 1080995317645164718) (lf 2064508)) (node (lf 990879889287708812) (lf 5436465223) (lf 68726792364093) (lf 990879889287708812)) (node (lf 828759099802157192) (lf 1108003719927611542) (lf 3293467) (lf 828759099802157192))) (node (node (lf 7231862348606289805445) (lf 864792845361676440) (lf 15906414757) (lf 3408241)) (node (lf 10182981044251920580612) (lf 14295867589) (lf 141303419363505) (lf 10182981044251920580612)) (node (lf 53330676293657) (lf 62128917192781) (lf 1720444884831944766) (lf 53330676293657)) (node (lf 15906349229) (lf 68725718605909) (lf 3391797) (lf 15906349229))) (node (node (lf 1122313) (lf 68723570810925) (lf 1108012517094375590) (lf 3539325)) (node (lf 1237015) (lf 15503909063) (lf 2023603) (lf 1237015)) (node (lf 29140078370853) (lf 6107619411) (lf 17249050817) (lf 29140078370853)) (node (lf 62125695688745) (lf 15101305037) (lf 3522881) (lf 62125695688745))) (node (node (lf 11342520453) (lf 16980091061) (lf 69826572574823) (lf 123155503644696)) (node (lf 1261025489527668744) (lf 1794255) (lf 2015416) (lf 1261025489527668744)) (node (lf 127005338443943) (lf 120960574963908) (lf 3416479) (lf 127005338443943)) (node (lf 106114751766673) (lf 123710025195735) (lf 3424597) (lf 106114751766673)))) (node (node (node (lf 2483101701) (lf 846777897163571348) (lf 1585320401457348640) (lf 3359079)) (node (lf 12013707411) (lf 1441187619047702560) (lf 62129856946257) (lf 123158187999296)) (node (lf 990895282853150860) (lf 7449731143) (lf 1711436585126035516) (lf 990895282853150860)) (node (lf 1532079) (lf 6376087635) (lf 3424553) (lf 1532079))) (node (node (lf 2617434119) (lf 12685107355) (lf 129757540286628) (lf 3539313)) (node (lf 12147925139) (lf 1613957) (lf 1085498367919390896) (lf 12147925139)) (node (lf 1581217) (lf 16174948559) (lf 9445881521099734106334) (lf 1581217)) (node (lf 11879702695) (lf 68725718556749) (lf 3178813) (lf 11879702695))) (node (node (lf 22541666164741) (lf 12953559227) (lf 68727060930637) (lf 3441023)) (node (lf 1252047976952643590) (lf 127008023044231) (lf 1859795) (lf 1252047976952643590)) (node (lf 99517145063557) (lf 14295916691) (lf 17248821441) (lf 99517145063557)) (node (lf 62126769446957) (lf 16980353237) (lf 3227975) (lf 62126769446957))) (node (node (lf 11342651529) (lf 69823350956091) (lf 69826572574767) (lf 1376296)) (node (lf 828746454143238280) (lf 6241755205) (lf 8389615707) (lf 828746454143238280)) (node (lf 1384489) (lf 120960574849172) (lf 3383707) (lf 1384489)) (node (lf 3959857203) (lf 140202833862863) (lf 3408215) (lf 3959857203)))) (node (node (node (lf 10000343173) (lf 106115288703145) (lf 141302345474257) (lf 3506535)) (node (lf 1220629) (lf 141300197695665) (lf 62129722499121) (lf 126458065109076)) (node (lf 855771900466610318) (lf 14027448463) (lf 1153060609606910172) (lf 855771900466610318)) (node (lf 7315365933) (lf 14967070931) (lf 3162411) (lf 7315365933))) (node (node (lf 11208302727) (lf 9224227824150620029082) (lf 13208364209916567371846) (lf 3187075)) (node (lf 12147957909) (lf 1630279) (lf 1007699) (lf 12147957909)) (node (lf 15100813465) (lf 14027432081) (lf 17249067261) (lf 15100813465)) (node (lf 11745419407) (lf 15101305051) (lf 3309887) (lf 11745419407))) (node (node (lf 9731907719) (lf 106115557138605) (lf 16175177933) (lf 83572547584016)) (node (lf 14429642899) (lf 114362498449544) (lf 2089207) (lf 14429642899)) (node (lf 12148056197) (lf 981902380739747986) (lf 3195139) (lf 12148056197)) (node (lf 62126769446929) (lf 53332690034775) (lf 3195211) (lf 62126769446929))) (node (node (lf 9731956871) (lf 12953575611) (lf 132507192058063) (lf 116560312827956)) (node (lf 1269907) (lf 14832771277) (lf 17114833147) (lf 1269907)) (node (lf 10920940892388331929608) (lf 1540282755446358038) (lf 3277079) (lf 10920940892388331929608)) (node (lf 12148170899) (lf 14967070935) (lf 3539287) (lf 12148170899)))) (node (node (node (lf 13221601413) (lf 12416622745) (lf 1153045214564843680) (lf 3162479)) (node (lf 29138736029701) (lf 9445602264933327044768) (lf 13577312605488510795824) (lf 131956428636256)) (node (lf 999903581619536014) (lf 16040714383) (lf 1153060608667254972) (lf 999903581619536014)) (node (lf 12684992677) (lf 9224371956933029675162) (lf 3309867) (lf 12684992677))) (node (node (lf 11208417415) (lf 68723570860085) (lf 131407143297191) (lf 3416479)) (node (lf 12147925125) (lf 1468229558850871302) (lf 1666398938913718322) (lf 12147925125)) (node (lf 10805780625) (lf 1728595) (lf 17249067233) (lf 10805780625)) (node (lf 16040452239) (lf 123709890928845) (lf 3408193) (lf 16040452239))) (node (node (lf 84122371432581) (lf 139101174472877) (lf 16980484269) (lf 126453501706256)) (node (lf 13745439023113) (lf 13960249480) (lf 16577781975) (lf 13745439023113)) (node (lf 56627600613383) (lf 1531270608053633044) (lf 3293443) (lf 56627600613383)) (node (lf 106114751783057) (lf 69825498701903) (lf 3342667) (lf 106114751783057))) (node (node (lf 11745222791) (lf 17114341567) (lf 140203773452495) (lf 1753174)) (node (lf 14698111123) (lf 13758931085) (lf 17114816699) (lf 14698111123)) (node (lf 101716168335497) (lf 122609976533143) (lf 3424537) (lf 101716168335497)) (node (lf 1387141674136125476) (lf 17114587351) (lf 3318163) (lf 1387141674136125476))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a9615c83db06e9 0x103c19383d705c1 0xf3c28e46a78826 0x15fc31a86048d53) (w 0x2fc0a782148c0b 0x1aae2768526829f 0x412356c34106ed 0x642357c19f0342)) (q (w 0x149a13cc27904fa 0x194005427d896e 0x17b41bd46b180b6 0x1ace072857b0ade) (w 0xe0235ac0a30401 0x17b235bc4dd07f6 0x18fc31e46b98c96 0xba235ec6030d77))) (q (q (w 0x119c29246bf8726 0x1b0e22a85168d83 0xddc362c6b90af5 0x1b261f582e88d8f) (w 0x2a365c4bd06ed 0xda401186cd8162 0x132c1b446cf86ce 0x1b4e1a0835c8da3)) (q (w 0x1b5606a84dd0709 0x2a36bc64b0c91 0x1c436cc0d101a6 0xe0c26283888db7) (w 0x142435d86268707 0x4dc07846dd8936 0x9dc13d81908dbf 0x1b8609a80f084f7)))) (q (q (q (w 0x178a371c22509d1 0x16fa372c5ed0c96 0x88427446e78c7e 0x175e31c85d68dd3) (w 0x1924375c64b0c01 0x1382377c4110ddb 0x18d42d446f18a6e 0x185431685f28de7)) (q (w 0x1bd631f85e48c2b 0x1bac2f646f78c06 0x111a37cc3750dd7 0x182c30446fb858e) (w 0x1bfe20885c50dfb 0x179a380c6e70b4d 0x12dc29147038c6a 0x16be31b85ae8e0b))) (q (q (w 0x1462383c2a706cd 0xb241c4470989ee 0xe0a1c4c4dd07fe 0x192c2de470b8592) (w 0x1c3e09580f08e1b 0x45a066c5750199 0x131c10745758256 0x1c4e0f181908e23)) (q (w 0x46238ac2a706dd 0xce421047178256 0x7bc29182748e33 0x192c312471b8972) (w 0x147a38fc60f0e3b 0x15842bc472188aa 0x167c2ff85dc8ac3 0x13922bcc18b05c2))))) (q (q (q (q (w 0x7dc107472389b6 0x1c9e164800a8e4b 0x16860c585650b41 0xda2394c4db09cd) (w 0x99c28d472b8696 0x1b561ff86d48e5b 0xda2397c12b01d5 0xf341744731879e)) (q (w 0xbd416e47338776 0x18fc2d3473585b6 0x17a430585aa8e6f 0xe1a39dc2030e73) (w 0x2c41b7473d8592 0x192239fc2a7079a 0x182c2f4470d8e1a 0x1d0e1f683828e83))) (q (q (w 0xba23a2c64b0c1d 0x12f41af4747877a 0x167e2cf818a8e93 0x1922272c4d709c9) (w 0xe5420e46498e3a 0x1c761e4872c872b 0x1d2e1c982fb05d1 0x3fe1aa80ff073d)) (q (w 0xd562b7860f086d 0x1902307c70d0d81 0x1ccc36746f38de6 0xa9c060836e8d9f) (w 0xd3c174800b079a 0x1c52367c6cf069a 0xbdc1b74715879a 0xba435882a705be)))) (q (q (q (w 0xdaa3a6c34d069e 0x1d363a6874f8556 0x2f605e80ad0015 0x1ac075474d8e9a) (w 0x484094865b0db2 0x1d4e02382de8ea3 0x2f41b5874b06d1 0xe642968502817b)) (q (w 0x2f41c2474b831e 0x132c29a47558696 0x10a21ffc3ff0daa 0x1d5e17a84cb85f2) (w 0x198c3acc21f0ce9 0x2d4054800a8eb7 0x1b9e373863c8ebb 0x118a3afc0b501e5))) (q (q (w 0xe6c201476185fa 0x1d8e08f81170632 0x1d3602182c30e99 0x1b3a3b2c2ab0859) (w 0x1c1a367c0430586 0x18d42f847078796 0x1da61ba864f0ecf 0x1562297c4f70a5d)) (q (w 0x142cd876b8c66 0x1dbe15184288edb 0x10a421681a308c5 0x6740d181868ee3) (w 0x9940c8477388c6 0x18a431a858e84cb 0x94e12982648b1f 0xb84002876b0bb1)))))) (q (q (q (q (q (w 0x18a635e850c84cb 0xe7a35ec3dd06e9 0x10a23b5c0fb077a 0x1174215477588ba) (w 0x95413481908eef 0x1d1e1e8874684ab 0x47c08c82310509 0x8c62b285628233)) (q (w 0x10b40ce84ab0ec1 0x8740a8842b030e 0x12ae057800a850b 0x158e32986fd0819) (w 0x18ea2b2c76f06b5 0x182c2fa47618d72 0x15542e582a48edf 0x175617085d50b97))) (q (q (w 0x2c392c0af0e49 0xa2c3554779829e 0x18ec327840f0a1a 0x17c42b785690c02) (w 0x13b41a083750bda 0x13e426a477b8756 0x1dfe26c84e08efb 0x103a3c0c4ed0a19)) (q (w 0x190428446f98df2 0x1e0e1ae85e70ad2 0x1c061008701051d 0x5aa314c629081d) (w 0x6420bec1af02fa 0x114428544ff89fe 0x16162b685848f0b 0xa8414f825d04f5)))) (q (q (q (w 0x31c0724787825e 0x1e2e19484108f13 0x19023c6c4d909c5 0x14241b1878f8e06) (w 0x10ac216844d0546 0x143425b835c8f23 0x15a42b586410bd2 0x122b5c5a90b56)) (q (w 0xd722d4c55b0ab2 0x12f43c9c5690bce 0x15ac28682010c82 0x1e5e0a284308f2b) (w 0xd041ae86e50d79 0x1e6e02880e48f33 0x1e52012c02502b1 0x188a3cec0a30486))) (q (q (w 0xbc428446238b42 0x16562b6859485e3 0x16b20b3c1670321 0x1db40c5456d8ada) (w 0x12e42b582008b5b 0x1e7412180a30ad7 0x166e2cd818a8edb 0x6423cec5d905c1)) (q (w 0x9440c8479f849a 0x1b9c287425184c6 0xd6c25b850c84c7 0x1e862b385e50c7a) (w 0x181c315c62d0c55 0x1e9605182028f47 0x43a048c09103f5 0x117c21547a780e2))))) (q (q (q (q (w 0x1eae25c85268f53 0x15562aa85530009 0xd723bcc21d0ef1 0x16423d6c5670bca) (w 0x154a2c0c5810c5a 0x1dea2a9c0050b96 0x1504344459187ba 0x1db43cc85cb8cf6)) (q (w 0x104a316c3ab0146 0x16343018173092a 0x19bc2f281d30ace 0xa8c0a2815106b6) (w 0xeac22684290856 0x1d4c07241738d0a 0x156c2ac80050196 0x26c05086a70bb2))) (q (q (w 0xc8c151835d064a 0x180c2f3841306b6 0x19042b385690afa 0x1be224ac3410c7a) (w 0x5ac0da853507aa 0x142411c84eb0ef2 0x1a140b984950a1e 0x10fc02184d90cea)) (q (w 0x49c1a083ab087a 0x1a2429e82b702b6 0x16bc30f415b8b96 0xc2c24784750492) (w 0x148c0cb8229035a 0x103428685090d56 0x15a4300863b0c9e 0x1af42f685f10ade)))) (q (q (q (w 0x56c27683dd0b22 0xd041d58433056e 0x13f41fc853482b7 0xadc316815a82e7) (w 0xb1c343877f0cfe 0x12dc2b2415b8cc6 0x1794287850d089a 0x151c33d42498c7a)) (q (w 0x19fa25bc15b092b 0x1a2405182b70f32 0x14dc34445598a6e 0x32406585528ab7) (w 0x39c00883a901c2 0x178c1af81270af6 0x17b42b783410146 0xadc1a0855b0d7a))) (q (q (w 0x18d42bf45598ab2 0x3842b4c5c10acb 0x15662ac867e8aff 0x21c3b180470f11) (w 0xc8c1948659025a 0x15bc2bd86010822 0xf7435e86850bda 0x1a240938405056e)) (q (w 0x5ac0db81b5035e 0x19d402182670ef2 0x14dc2a184b70ab2 0xd0433182c702b6) (w 0x1af20adc2c70cfe 0x56c27044b78682 0x10a20adc67d09b2 0xad421645598552))))))) (q (q (q (q (q (q (w 0x16be26c84e68adf 0x56a2e5c09f01cd 0x4b432c415b8d9e 0x179603980848bb3) (w 0x187e10084b90a19 0x159e2b385a70c7a 0x10422d3c5bf051d 0xdba316c37b0dd6)) (q (w 0xaac16f463d856a 0x14b41cc84028d4f 0xaac1b343998632 0x1b3e07b80948a5b) (w 0x187e32285ab0c3d 0x139c3a9c75902b5 0xd5c26a477989b2 0x1e2601284288ef7))) (q (q (w 0x19623bbc45d0eee 0x192c09f86010f16 0xf7433e84b70bda 0x19fa3d7c67f0242) (w 0x1b6c04047b1858e 0x4a432c876300d6 0x3ec08446db880a 0xba436d82950472)) (q (w 0x16f43bb87470eba 0x19f425b85ed0c96 0x1a140e987af0f62 0x7f421e82b70cde) (w 0x1d3434485430586 0x6dc0da817d031a 0x89429b804302d6 0xb1c26c84e109ce)))) (q (q (q (w 0x88c33d815b0ef2 0x1a1c0ad84d909ce 0x6d4095811e8db7 0x139c112816b036e) (w 0x13641ea87778086 0x2442ba477982b6 0x1ddc1be874b09aa 0x5ac0c781b7036a)) (q (w 0x141402184e7044a 0x11d21bec67f03fa 0x8fc18581ad0c46 0x148c3558197091e) (w 0x193c284850d081a 0x192c31a863b0c02 0x13b425b85ed0be2 0x10cc3bc837d0756))) (q (q (w 0x56c21e82b709b2 0x1d5433e41ad8db6 0xe5c05e867c8617 0x1014021830b0806) (w 0x89427340bd8632 0x136405e87768617 0x56a05ec1ad02b6 0x140c3bd41ad8e9a)) (q (w 0x34408e81fb01f6 0x63c0db81b501aa 0x141411280e902d6 0x8cc26a40e983fa) (w 0x3a42734235846a 0x10f402184d9035a 0x3a605e86db02b6 0x7ec112818f02d5))))) (q (q (q (q (w 0xe5c06884d509ce 0xdfc18c83990806 0x136405e80e90086 0x7f40ad8405087a) (w 0x1144123850a817b 0x2f605e868881d3 0x6b62f4860b0c3d 0xdf628784970529)) (q (w 0xf9417085d70bf9 0xa8c2f3835b0686 0x1ac32082df0c6a 0xc9c194865b06fa) (w 0x103c20983230612 0x6dc04043098756 0x3cc112817d02d6 0x4843a8806b00e2))) (q (q (w 0xc243ae81290cb6 0x92431f85bf0c06 0x10c34e868d0486 0x8bc135417d8756) (w 0x89403780f2845f 0xc2609486588493 0x21c19b817305d1 0x1ac0d781b7036a)) (q (w 0xdf6124816a82e7 0xdf404b81ad06b9 0x10c26c82c302e6 0x1b6c1d5815b087e) (w 0x5f41a0830902e7 0x2f4290853d0a82 0x1b6c121843d02b6 0xd040b941ad8242)))) (q (q (q (w 0x15040be815b0266 0x56c05e85210a7a 0x4ce36d8243087a 0x19620b9c1d10529) (w 0xeac30484130652 0xa440eb865883a3 0x1be41ea853504da 0x1714322850d09d6)) (q (w 0x4cc34281d10c16 0x10fc15b8243035a 0x15040be83410756 0x1b6c05e85210a7a) (w 0x19ec26c843d02b6 0x19f2099c0bd0a82 0x4ce099815b0e9a 0x8940b581b507fd))) (q (q (w 0x2f4099804309ce 0x2f60ad843f09b2 0x1d4a099c21f09cd 0x2f626c84e7017a) (w 0x12720adc2570f3d 0x11bc0e385230c92 0x136405e84e082fb 0x6b61f6841a817b)) (q (w 0x139a0dac46102b1 0x5da0e8c4d9044e 0x15fc14a42918b1e 0x1a2429f86808613) (w 0x9221bec0bd0efe 0x77c0ad42498256 0x21a1bfc29f0536 0x119c291439780f6)))))) (q (q (q (q (q (w 0xf9632484a08733 0x18d432743ff8a46 0x136421284468807 0xd441f38380887b) (w 0x1ab4372835c87cf 0x10ec3058616887f 0x9740c8443b8bea 0xc6c244424f849e)) (q (w 0x11c4239857884bb 0x127438f843688eb 0x119c21d83748a6b 0xf1419984208877) (w 0x100e2018612878b 0x10821ffc4ed07fd 0x1943af4575878e 0x163e2a584e88aff))) (q (q (w 0xa7a2ebc0b70429 0x95c0ad827b035e 0xa840f3827a8bcf 0x1ec0e045e98536) (w 0x56c2f3827b03be 0x8da0e0c5e904ae 0x115428c423781f2 0x17b601c84468bcf)) (q (w 0x8322f8c3d5023d 0x8c400245f589a2 0x17f638685288463 0x1272304c2cb05b9) (w 0x17242e3461f88ce 0x1f603e83208b8f 0x15622e4c6350c25 0x1094220455988ae)))) (q (q (q (w 0x10fe1a0843e8c27 0xa82311c44f0ba9 0x10ba12bc25703d2 0xa0429942a18992) (w 0x1382217c4ff0322 0x8cc048463589b6 0x8ce06c83888123 0x7021c4c1390bd1)) (q (w 0x157c00241c18272 0x155e2ab80048abf 0x62a002c55d0009 0x16640c5455d8b2e) (w 0x62e2ce818a8b2f 0xb820f9c5a303e5 0x177417045998bb6 0xb862ef82e08b3b))) (q (q (w 0x12fa1c8c5f90721 0x18fc1c844bf8c62 0x160e30585828723 0x155a2aec6370ab9) (w 0x18e42cb45578c72 0x168e31985ce8b2f 0x120f9c63303e5 0x18840c540058c42)) (q (w 0x166631085988317 0x161a2b8c5ff0ae1 0x17fc2e645878bfe 0x173e2ff85d08b9b) (w 0x157a2e8c5ff0bc1 0x17fc2ce455f8bfe 0x16e62dd85b88b3b 0x2a2c5c5bb0b15))))) (q (q (q (q (w 0x7bc2d645bb855a 0x814100814903e2 0x17762b385be8bb7 0x177e0a881f70421) (w 0x17860d881bb0101 0xd161a2834304c9 0x1cdc37a87490401 0x15ae2b587948bd3)) (q (w 0x6422fcc4f70a65 0xb822ffc1e703be 0x8da305c325064e 0x74c14a423783ea) (w 0xfdc1a8876a8c43 0x35c04a463189f2 0x2bc07b81f706a6 0x18ce2ff8658812b))) (q (q (w 0x1606780050aed 0x103a2bbc6ed081d 0x1a2231bc3a307b2 0x62c2d8463984fe) (w 0xb1416b424b8496 0x16c6180851a85af 0x22231fc2c10d6d 0xa72322c07100c2)) (q (w 0xc9c209427f84fe 0x196e06c870a8c97 0x1cf2346c3ab0825 0xff41c146b781b2) (w 0x1b96278850c8db7 0x166a13fc12f04fd 0x1b920f9c22b03e6 0x284073422b847a)))) (q (q (q (w 0x26c1d846f9809e 0x1e742cc85a90bf6 0x9bc27a85268e17 0x1cf616384408e3f) (w 0x22e04d808b06b9 0x1606073858102f1 0x7ae34281eb0cb1 0x9d22d6c2450b59)) (q (w 0x1c7c2bc42758b6a 0x17f62fe82928b6b 0x146238fc4650a45 0x15dc355474989f6) (w 0x1d3627686288aef 0x1d461ef83d90b39 0x56a3a9c5370e11 0xe240e0837f037a))) (q (q (w 0xeac20741398272 0x7a40f0819082b7 0x7861d586868383 0x2a0f4c2c105d1) (w 0x98c14a437f8166 0xe02131c24508a2 0xb721c4c2c107fa 0x5aa164c2c900ae)) (q (w 0x1d5622384410372 0xb523b5c31305b9 0xdaa3bbc2dd0036 0x1bdc1ae40b38166) (w 0x16c43a946f7881e 0x1de637e840e8b63 0x183e276860f0525 0x2a3cac3a10e59)))))))) (q (q (q (q (q (q (q (w 0x1bb4291479f86a6 0x13b429146ed881e 0x1ec60cc80808f5f 0x1ece26b853d09c1) (w 0xe023dac3150911 0xdf422147b787ea 0xdf626b85210882 0x107a3dcc2430a15)) (q (w 0x1ef61f887bb865a 0x1b7623384ed0db9 0x14a218cc31905a1 0x18ac25047bf8ca6) (w 0x17b601b85ec8f83 0xdda3e1c4570861 0x3c2375c40f0dd6 0x119c29447c581a6))) (q (q (w 0x12843d184128f8f 0x1f2e2a384e88f93 0xd6076803501e5 0x15e23e6c4c30859) (w 0x149c187846f09ea 0x1ae436b83750a52 0x110405e84428f9f 0x1efe3b787be817b)) (q (w 0x10a23e8c53d09c5 0xaac1b747d3884a 0x136421280bc8fab 0xdec30a84368faf) (w 0xe64324849a8c2b 0xd2c1b3464988ce 0x1f6e26b85f88fb3 0xd723eec0bf0955)))) (q (q (q (w 0x13521c5c38b071e 0x8c1b4438f884a 0x18c3af47df86ce 0x1f8639c82008ebf) (w 0xdb231ec0c10c79 0x54410a436d8556 0x109426f873c8fc7 0x107c18b811e8e7b)) (q (w 0x1f9e0d181588fcb 0x117c27b825f0a31 0x1fae26b84e08fd3 0x151438e47ed8a6e) (w 0x1fbe26d83848e3b 0x1f6a3f8c21b041d 0x17a42f747db8a6e 0x5140e181828fe7))) (q (q (w 0x135c29f84e08307 0x100e20184368387 0xe121dfc3bf06dd 0x136c1a583810082) (w 0xc4c1a882e88feb 0xb7439a83870706 0xde01b803f09b6 0x1cd626d854b09c1)) (q (w 0x138a3fbc1310839 0x130438e47f9843e 0x31c397471d89c2 0x1ff61a587068ff7) (w 0x1cc23ffc1250f15 0xcbc16f48018172 0x20161fe865a9007 0xe52403c3ed0cb5))))) (q (q (q (q (w 0xccc20d43958736 0x1d2622a87488737 0xe7a404c1a908c5 0xd3c3a7480b876a) (w 0x203e212842c901b 0xd7a408c3f10835 0x9143c247e18fc2 0x204e0d384628f0b)) (q (w 0x138240ac3b7073d 0x74c25048178a8a 0x206e11184e89033 0x1a9a40ec62b093d) (w 0xdc3aa46a780da 0x109416384db087a 0x1bbe3778528806f 0x179a271c21b09c5))) (q (q (w 0x12b240fc4f704ce 0x1f62410c4b3062a 0xfdc1c247d98556 0xd441c2482386a2) (w 0x10b43f38428904b 0x2032413c4cf0fcf 0x1bc07840ad815a 0x20ae0d081589053)) (q (w 0x1e7a11bc281046d 0x137c1c18385059e 0x5440fa820c8503 0x1c4e0ec871283eb) (w 0x95423c81dd0959 0x67c012482d8a3e 0x1f2417c42b0852 0x13b4376407d8662)))) (q (q (q (w 0xeac3d048318756 0x20ce19982e88f43 0x8b40c84835865a 0x146c28b81a7106f) (w 0x23c10381fa9073 0x13741a887b683f7 0x1376069872e840f 0x9ae0c6818f04d5)) (q (w 0x3aa397c307057d 0x1c141bb47b78242 0x20ee02880e68e0b 0x1e4241ec34b0e9d) (w 0xf742914791812e 0x1504271483f89da 0x1b4e1d586d289c7 0x10ac21682fd0ee5))) (q (q (w 0x85c12681f48ee7 0x210605c874e842f 0x210e26b854109c1 0x192a422c2f905bd) (w 0x76c1cb464b8752 0x211e1898420872f 0x145a424c3ab0ad5 0x140c26a43d187a2)) (q (w 0x8d611a809101f6 0x1fba281c3031011 0x14ec3f447ef8696 0x138e26b84e28a77) (w 0x207a05ec4d90179 0x13dc2d845398a72 0x98e0e782628b63 0x111622284c30891)))))) (q (q (q (q (q (w 0x16c2224c4d70fa1 0xea417045b18a6e 0x1ce410247d18746 0x14641d0823906ba) (w 0xef439645198a2e 0x130427043bd89f2 0x1ce613385430bce 0x1b1607086c50d59)) (q (w 0x9923f4c0c906ed 0xdd406482658572 0x3141bf48098d5a 0xb841d3835a818b) (w 0xd6a1bfc2310aa6 0x1aec37a83af05e2 0x143400985ac85e3 0x1aec37a835d06b6))) (q (q (w 0x207e423841c8b5b 0x4240dd81a5106d 0x46e08d8717020e 0x241f680d70501) (w 0x6961f285288013 0x6ee27983e10a45 0x15e21f2c5d3057d 0x1ad2279c3e107c6)) (q (w 0xbb4207452983de 0x150c27045d38822 0x11c4350483789b6 0x16642fd447188da) (w 0x14b6262852c8b33 0x6660d18199095d 0x1bda257c4d70d11 0x43a2fdc3d70746)))) (q (q (q (w 0x332423c1a9034e 0x62c13a40cd8aae 0x5a416784468317 0x168c15f427589be) (w 0x13b436042bf8f3a 0x168e15584288aaf 0x15e2425c58501c5 0x135c298445188a2)) (q (w 0x1440bb484d8a82 0x5de11883e480a3 0x5aa1f2c7890855 0xf408c4789807e) (w 0x135c27340418082 0x8ec12085a0909f 0x214e1d5876c90a3 0x332106c4c70419))) (q (q (w 0x11ac2bc4855813a 0x2006262880090af 0xa323b4c7690731 0x7fa2abc5570e1a) (w 0x22c002485983de 0x217619d841a90b7 0x182a42fc3a10fb1 0x21862078411074a)) (q (w 0x218e06480cb0461 0x13c6278823f0a15 0x21961d283250af1 0x1042433c4ed0731) (w 0x9bc2cf48698c16 0xd04178486b84e2 0xe6425a843885e3 0xc943e8443988ce))))) (q (q (q (q (w 0x1b8603786e090db 0x218c11882bd06f1 0x21c61e382e890df 0xcc0ba4873876e) (w 0x147427585228067 0x21de177855290eb 0x175243cc0110aa5 0xde4071830d0022)) (q (w 0x21ee07c8116861b 0xbbc356838b0619 0xbbe1a0835d06be 0x9ca186c28b0f55) (w 0x4dc38c42738b72 0x16e601880cc8717 0x21f60a382410409 0x104242ac0a510a9))) (q (q (w 0x21dc1af487f860e 0x98433d487786ba 0x220e17984529103 0x1e761d783a70f39) (w 0x2162442c3c90d01 0x179c3424859847e 0x222610c8214910f 0x5d2016c02d0065)) (q (w 0xb41bc802f0056 0xce00e882a805b 0x5620bac4c90851 0x74c251437988be) (w 0x53422c842a9057 0x222e315849c88b3 0x1f8e04b82670fc5 0x198a384c45f0e11)))) (q (q (q (w 0x223e33a888d8146 0x143a448c071004d 0x12e40ff48938486 0x8ec120859e912b) (w 0x225644a850c912f 0x44c12a81db0101 0x1c60388107021e 0x42403980f90321)) (q (w 0x1c3a089c255021e 0x5443b470f80de 0xfe420082e89133 0x59403f80449137) (w 0x596094878a80ff 0xb6208dc0f70235 0x13bc1c8489d85f2 0xd7c44c82028723))) (q (q (w 0x2286134851c913f 0x227a44cc8990409 0x11ac250489f8dea 0x20b622a882c9147) (w 0x174c431830705c1 0x37405084110c6e 0x4f434048a587ba 0x85c3898186914f)) (q (w 0x34408d421782a2 0x26c05082308237 0x1b7e03786de8e27 0x21ac29284910519) (w 0x13b4121850b01d2 0x5860d581608923 0x9e2188503004d 0xdd20d5c7a30941))))))) (q (q (q (q (q (q (w 0x1dbc37e86ad114a 0x5343d448a58682 0x11e623c84429153 0x8de0c884ff046d) (w 0x175a455c1dd030d 0x6422ebc15104ce 0x94c0fa85f50f52 0x7d60c28187035e)) (q (w 0x1bc27484c30509 0x5440fa42858616 0xa162eb828483eb 0x1aaa2ebc84b0bed) (w 0x8f436b85ad04e2 0x180c30080cb0192 0x49c0ad86eb0c52 0xf7427683ab0682))) (q (q (w 0xc9415c862c8b5b 0xaa4409462987b6 0x834216862d8856 0x544273858f0986) (w 0x114622784508b1f 0x54410884c709cd 0x16b442786888423 0x198c2c786810d0e)) (q (w 0x17403384aa8b5b 0x84433286ab842e 0x1a3e355868e8ccb 0x53c392805d0015) (w 0xeac3498259042e 0x180c092815a829f 0x1a2437a865907ba 0x85c271835d00da)))) (q (q (q (w 0x25c1a086870cf6 0x163c108868f029e 0x53e14285ad0cca 0x2a108c54509d1) (w 0x17403384ab0bbe 0x53e0a781f583ea 0x19d210bc4d70615 0x1fda0a7c21d029e)) (q (w 0x53c33a42858792 0x115c1548430829f 0x6440b3847888af 0xb7c18882d082cf) (w 0xae430a42d185b6 0x1d04177447987c6 0x16942d586b90b06 0x12ae267877085df))) (q (q (w 0x34c068875f0015 0x1ee22c7c131044a 0xa8c226835f0f1e 0x38a2d6c42d0856) (w 0x5400785e90afa 0x21bc2ea87f281c7 0x119c23c82e101c6 0x5142d684250d06)) (q (w 0x80410284bb03e2 0x1db417783af074e 0x163c071c663111e 0x7f41a084ed0d0a) (w 0x1a24063814f0486 0x11e611286de85df 0x90c0fe834101c5 0x17c41ba40e389da))))) (q (q (q (q (w 0xadc35c81bd037e 0x110c22385a504ba 0x16b40a2817b040a 0xd0426c84250b5e) (w 0xf8c2ce458f8486 0x16fc32388670922 0x169439b856d0dae 0x16a400a85e88923)) (q (w 0x10dc3ce86110b5b 0x1e721b9c37307c6 0x219c15c864d0b5a 0x81425d83730ed2) (w 0x1a0c23384910402 0xebc1d381310b1e 0x198c3b680c90196 0x11e434280e3111a))) (q (q (w 0x53c121834109da 0x14fc071c2ef0d12 0x1f32177c6870a96 0x1ab21b9c153055e) (w 0xeac1ee87810ec2 0x190442a879288f3 0xd042c887810062 0x15aa248c3ab0486)) (q (w 0x90c03780ef012e 0x124423c40ef844a 0x89438744798486 0x163e17786808923) (w 0x22ac25387d702d9 0x18c0a98187030a 0x154406980d10016 0x5b2253c225050e)))) (q (q (q (w 0x5b60c38185035e 0x163c1778217094d 0x53c2c788530cc6 0x61e23c8688830b) (w 0x198c0a783ab01dd 0x53c2c78853030a 0x10943b940ef8d0e 0x6be2368578830b)) (q (w 0x85e1d783a70af1 0x1a04077854f0cf5 0x54c0c2816c85df 0x3be077867a82db) (w 0x13b441f848f0f05 0x5b20c2c3ab0682 0x34c068800b00c6 0x3bc2a686630442))) (q (q (w 0x5b611086e081a7 0x1b5c30181850819 0xd041ae85e30dea 0x5b407741858756) (w 0x612069c0d30cc6 0xca4209416d87ba 0x5b43444185824a 0x34c34380a30d0a)) (q (w 0x53c07785410a9a 0xfac43840d385de 0xce43de841f0842 0xbbe09880d301df) (w 0x41a1f9c3f30fed 0x70c071447981f6 0x38e34382ef0cf6 0x1392177c6e30ccd)))))) (q (q (q (q (q (w 0xbbc3318187044a 0x1a020c3c14f01a6 0x53c0c382ef90a6 0x38e343867b01c6) (w 0x38c11080d309d1 0x38e15e826481a7 0xa4a0c3c737113d 0x642132c12903ae)) (q (w 0x9920edc1e503b6 0x79619481290dfe 0xa2c2d085fb10d1 0x21aa132c3410482) (w 0x7242fe44a78abe 0x32c06488788393 0x1bd444c85e889cb 0xa542df858f8e6e))) (q (q (w 0xaa40ba85168b5b 0xe8437b417588ba 0x34c2a286808bbf 0x17c41ee855a8be3) (w 0x25c124461581a6 0x19960a781fd111e 0x1a3e06985430d09 0x1a436c80b500e1)) (q (w 0x1964112812b1052 0x34c34781650cc6 0x18042f8843f0742 0x199430a86ad0d72) (w 0x1a606985470cf6 0xca40eb81ab02c9 0x31c248866280e3 0x5843e3406980d2)))) (q (q (q (w 0xc942c582bf0872 0x12dc20885d30c16 0x1ae43a286d70c06 0x9920b0c5e30dea) (w 0x183411d87ab04e2 0x16142c781870dae 0x44073857d0af6 0x5bc0b0835f10ee)) (q (w 0x32c34783410bf6 0x28c09386c50192 0x53c2f8861500d2 0x125406985370d12) (w 0x4c438c406981a6 0x24407b877a81a7 0x126c3d18410829f 0x61e38f80bc82c3))) (q (q (w 0x19ea034c06909d1 0xd72034c0690442 0xc7c08c44918e76 0x10f208cc483063a) (w 0x6e40de81bf0ec6 0x1dfc34141bf8912 0x130444088868937 0x19ec40d86628b17)) (q (w 0x14c418e85f88be3 0x87c274453189ee 0x6fe08c81be8c2b 0x16ba24ac4950be1) (w 0x4943cd45f1843e 0x1a3e2a384e08ccb 0x1814349c1251075 0x182a355c1250f16))))) (q (q (q (q (w 0x10340ae84f504e6 0x10e41cc87c70376 0x1bd43a286d70c06 0xf741a0835d0bc6) (w 0x9ec14e427388ce 0x147c27d845f0c66 0x1aac13983a10a36 0xf74051812f1102)) (q (w 0x10e62eb86ac84e7 0x10743de83b505d1 0x13d645383c5076b 0x10a4215825f0049) (w 0x1a12012c4550bce 0x12342c5425f84e6 0x1a4341866f04be 0x1a3c26c8547092a))) (q (q (w 0x1aac09c865884bf 0x1fc404b85e70d0a 0x151c33a821b04b6 0x12541ee84c70982) (w 0x1a4337825f0d1e 0x4e645387bc80d3 0xf1409c86c909e9 0x1a42a38681114e)) (q (w 0x146c2d886be80d3 0x17e4298888109ee 0x151c344853b04f2 0x1a603484af00d2) (w 0x19ea09cc21b0ce9 0x1c24217406980d2 0x94e2fc828304a6 0x18dc02583250e15)))) (q (q (q (w 0x39437584110c96 0x17dc2c280a10682 0xf7435686b90c02 0xfac1ca880a84b7) (w 0x9ce09e841c84bf 0xe5a13cc68f0cf5 0x1364341439580da 0x13040128684872f)) (q (w 0x88410d85470986 0x88433783970896 0x9603482790f96 0x19ea034c82f0bcd) (w 0x144c0874025804a 0x2d42168429003a 0xde4216401d855e 0x55c21642798852))) (q (q (w 0xfc2234379855e 0xaa441082e8807f 0x132421484f90382 0xe5e22a85e70e92) (w 0x1f921e2c6030819 0xaa43ba440d87e2 0x116e22d8190892b 0x12be05181270ded)) (q (w 0x1a227ac70d0f55 0x150c22a84c10986 0x11d2034c54309c2 0x11d6293852304de) (w 0x1b5c1ee830d0ded 0x12441a0835d0bc6 0xd742f5856d040a 0x6a4082430d8682))))))))) (q (q (q (q (q (q (q (q (w 0x1bd437c88768353 0x124632a864d0b0a 0x61e26484eb030d 0x51c018856d0bb5) (w 0xc343cc843f0bd6 0x14ee1ee834106ba 0xfc619683f10831 0xb62c685ef0059)) (q (w 0x146220cc46f035d 0x5d422e82fb0f2e 0x117c12a875285f7 0x117e3ed8283085e) (w 0x16b228cc7eb0d11 0xd0418480cb0192 0x14662ad85188613 0x1a821e8c45d07a1))) (q (q (w 0x146c275818708ea 0x1af22adc2390482 0x17bc30185b510fe 0xc242c781c5039a) (w 0xe842fd84910ab6 0x32c1a084af0752 0x9409386c50192 0x167443541c587ba)) (q (w 0x61c291852708e2 0x146c27581270922 0x74c18482390482 0xe841d480cb0192) (w 0x12bc36281c50bf6 0x941ee8341024e 0x7360a485b8838b 0x163c2058627093d)))) (q (q (q (w 0x102c24f44718b5a 0x17cc2e3862b052a 0x11c401886bd0bee 0x73421f40318682) (w 0xe840e6c30d0f32 0x941ee82390a36 0x7361ee81cc861b 0xc601884670d05)) (q (w 0x17cc22584671115 0x113401883770936 0xc340e683a10a2e 0x940e983dd0682) (w 0x1b5c3e3849a8063 0xd7437b85e30516 0xd0411c851b0742 0x1fea0e6c02507ba))) (q (q (w 0x9e435680650042 0x169415186b90f9a 0x7c40e682010fc2 0x138426084c30062) (w 0x714342877f0cc6 0xc633783dd0682 0x74c14986f9094d 0x10e20e2c5850b8e)) (q (w 0x146a0e6c0cb0096 0x13a2186c4c1110a 0x8e41864439844e 0x97e12f82e8861b) (w 0x9b40638681081a 0x17bc090828d0d5a 0xd042c785ad0b7e 0xaf421d440d804a))))) (q (q (q (q (w 0x1a0c0afc44b02be 0x8406387b68877 0x9e435682950032 0xa8c35c85bf0f9a) (w 0x8043f085a50e6e 0x74c21d840d03e2 0xbec26284c30d0a 0xa1c11383410982)) (q (w 0x1dfc18684e9004a 0xed2186c03109c2 0xc341ea8681026e 0x13a426082fb044e) (w 0x94143834109c2 0xc3603485190062 0xbec09b87bd04bd 0x138421c84c1098a))) (q (q (w 0xd04018830d0ce2 0x14640128069050e 0xddc43587be8063 0x2941a088550abe) (w 0x4de1ee80a3013a 0xd0424d846702be 0x97e012824107ba 0x194c146871b03fd)) (q (w 0x17dc3b785c70ada 0xddc2db8189028e 0xd0442a855f026e 0xf74051809d014a) (w 0x126c233815f051b 0x97c0e983dd0682 0x97e33780250d0a 0xf4420e881f0d91)))) (q (q (q (w 0x130434083c90282 0x138414384e9044e 0x1a4018825f004a 0x112c15f40318a32) (w 0x13940a483250b02 0xd7c43b86bd0822 0x7142f585f70c1a 0xc241d480c90482)) (q (w 0x12bc0e685fb0d8a 0x74c1ee8341024e 0x181c441881c838b 0x17ec37b861b0c16) (w 0xa2c2ae85a104ca 0xf74282834104e2 0x97e012823b0482 0x1eb20dfc1bf0fad))) (q (q (w 0x6942fe864d0816 0x74c22584670f8e 0x99636c81be834b 0x1a0c21282bf803a) (w 0x79432c813f034a 0x1484143834106e2 0x79601283dd0a8a 0x168423687d10ded)) (q (w 0x794138825f0516 0xd0411c82410476 0xa2e01281d307ba 0x1454134842507c9) (w 0xd040d281e50d06 0xb6a0d2c3dd004a 0xadc151865900d6 0x1bf435e835f02ca)))))) (q (q (q (q (q (w 0x16942d586b90e82 0x19320f2c3dd0682 0x11b4152871b0bd2 0x15e400085cd0b66) (w 0x8042ed886b0b2e 0xea41d181e510fa 0x69413782710a76 0x7141ee86630516)) (q (w 0xd7a000c0250d0a 0x15ec2f180e709ca 0x1c020d2c6c50682 0x1b5c3e787ab0482) (w 0xa240d7825e838b 0x94138826f0482 0x180c2d08868835f 0x6bc184858f039e))) (q (q (w 0x6940e2826f04e2 0x1b141d480cb0192 0xd0409384af0bf6 0x19ba0d2c3dd004a) (w 0x62a286810002 0x157c44b846f026d 0x4de120809d014a 0x10942a2812b057d)) (q (w 0xa1c1b8815f0d06 0x8e409b83dd0a42 0x28c33180250682 0x119c3eb8682826f) (w 0x145421441af88ca 0x1094132801d055e 0x6bc146815f0d06 0xdc4331812b026e)))) (q (q (q (w 0x151429082870682 0x940e983dd0146 0x1a0400086850cde 0x1a428c80310a8a) (w 0x1044431886c8003 0x1bf407086f9081e 0x762e085c50aca 0x58a018c04b01c9)) (q (w 0x6540b881790896 0x157c138858910d6 0x32c06f8293052a 0x28412d85c50b26) (w 0x141409388a50136 0x1a61ee802503a6 0x225a000c0010ce9 0x11a442b40df8396))) (q (q (w 0x4a437f829481cb 0x57e05a87a6826f 0xd5a0b1c4f50e01 0x8da049c093073a) (w 0x11fc08c417184a2 0x5e61a2837e8233 0x202208dc0a90235 0x15143bf41c58682)) (q (w 0x99c05b871083cb 0xd0437b42378266 0x17141ea877884b7 0xc1c0bb425384a6) (w 0x1bf437c84b70822 0x193c32985850ece 0x17620bbc3dd0caa 0x150c34281bf0d56))))) (q (q (q (q (w 0x5dc0c386f70f2a 0x73436280c70192 0x1a0433183dd024e 0xdc421981e50be2) (w 0x148401282870682 0x150c2ef872082ef 0x1ae40e2418784ce 0x12742c08625009e)) (q (w 0x9c41258197032a 0xa541d483a304de 0x119c00e86f70bfa 0x61c342844b03a6) (w 0x49c0e683410a0a 0x1a0c0fe802507ba 0x4fc079401d82ee 0x198c3ad823682ef))) (q (q (w 0x1c7200ec1fd003a 0x7434081878a8a 0x185200ec0010a32 0x7433741978a86) (w 0xbec44d845e803b 0x1a2426b84f70a6e 0x116a0dfc3410cea 0x95428d851f09f6)) (q (w 0xcbc23e84b0838b 0x5d427c82e8839b 0x7140ee81cd0d86 0xe840d286850a86) (w 0x941a083dd095e 0xa141f886c882eb 0x138426082fb0792 0x19d40ba86810a8a)))) (q (q (q (w 0x6961a082250cc6 0x84433a81750d01 0x1b640784175834a 0xc2c03783730256) (w 0x740ba81a50cc6 0x8740fa406f837e 0x198a00ec01d00de 0x70c336406f844a)) (q (w 0x53e07d814e82eb 0x12220d2c4c90a39 0x1fc16e8445062e 0x1161658169008a) (w 0x1eea03fc05b05b9 0x58c147416987de 0x19bc034868482c7 0x1a0433187390d12))) (q (q (w 0x5da034c01d0002 0x119c038865900d6 0x19bc34186850896 0x87c04b868907ba) (w 0x1a0401281970be2 0x1a6034801d0002 0x14c413682530525 0x135c34282e903a6)) (q (w 0x1cb41d083d1077a 0x198c093853709ee 0x429c8001004a 0x135c00087f900d2) (w 0x9633780690a6e 0xdf202fc05f01d5 0x1a02034c42508fe 0x60008187004a))))))) (q (q (q (q (q (q (w 0x332012c46f0bf9 0x223c00e406b857a 0x25c124800080e3 0x72038c071003a) (w 0x4038821d0fc6 0x73c0e585a08003 0x1c61968810803b 0x167a066c6c701c1)) (q (w 0x332012c86b004a 0x92066c3490192 0xdd20bbc23b0482 0x173c2ce872f071a) (w 0x5de06f8176830f 0x61c1c680cb06ed 0x843ea41878b3a 0x138421482790a26))) (q (q (w 0x433e82ab0eca 0x10420cbc4d9084a 0xd3c39841ab8356 0x841b741bf8162) (w 0xa4a0e5c2b50ade 0x37e435828f01be 0x6420e6c4250ec9 0x5ec0e641b18362)) (q (w 0x19620fac4d909ce 0x10443c583230d4e 0x3400542118d0a 0x360bb855f037e) (w 0x3414a81830409 0x15b40738047008a 0x84430685c70b0a 0x19f406380cb03ea)))) (q (q (q (w 0x49c06686850002 0x92006c68907ba 0x61c1008229032a 0xc3c13e82030926) (w 0xdec2e98411081e 0x183438283770d96 0x161439b86b90dae 0x34070857d0af6)) (q (w 0x150c344868507ba 0x19ec093877f0a6e 0x65c21986750d02 0x151c3c6400d83ca) (w 0x65c00680258442 0x1160e7886a801b 0x11e21281530add 0x11614780450529))) (q (q (w 0x37c0228189112d 0x198a066c55f008b 0xcec16f400d801a 0x60e29b877e81bf) (w 0xba20c3c5470efd 0x37406641958562 0x33604c809f0196 0x1a02018c0cb0061)) (q (w 0x6bc342419783ca 0x1ae40cb83dd0e0a 0xe5408941cf8dae 0x104432c8323025a) (w 0xf742e286fd02ca 0x19ec3408685019a 0x9404b81cf01ba 0x16ec1b740cd83ca))))) (q (q (q (q (w 0x157c01481bf0227 0x19ec3428127008a 0x25c06685bd032e 0x940068099013e) (w 0x942a1882c804b 0x96000867d079e 0xb2c156834f0015 0x33616e82df06d2)) (q (w 0x133c1a785ed0015 0x3341b4836f0036 0x940e8401b89b2 0xc541744025830e) (w 0x133c1a682a7017a 0x19e4398836f0036 0x433b83cf03ca 0x1a24012800d012e))) (q (q (w 0xd1c1bb400d8306 0x15cc053401b87c2 0x3433140258aaa 0x20e03b8082801b) (w 0x29e1dc834d06cd 0x33604b833f0e61 0xec20b2c4871099 0x13c43141838b32)) (q (w 0xcdc19882e8830f 0x73e23381ba832f 0x26604f80990461 0x157a04fc2ab05b1) (w 0xe416a41d18b96 0xcd417441e585be 0xaf41bd41f5865e 0xd243f442038196)))) (q (q (q (w 0x50e0a1885c8423 0x1aca10fc4270425 0x32e065804b057a 0x184a114c34b0701) (w 0x112c29a423788ee 0x28c070424983a6 0xcd424581988497 0x920ccc18d05c6)) (q (w 0x5aa012c5a90f3a 0x10e22184410086 0xf920e0c24d0381 0x2a0d0c42b0342) (w 0x441b1424d8eee 0x18342c280a101ce 0xd12129c6030dea 0xd8c1ae802b0022))) (q (q (w 0xe0212fc0e101ce 0x19f2132c4c709a6 0x155a134c67f0002 0x48c0b9426d83a6) (w 0x9f61e3839a84f3 0x10f422181c304b9 0x48c14a428589b2 0x48c41d428983ae)) (q (w 0xa3626f86fa8517 0x1d0a147c3c30fb1 0xe9c286429581aa 0x26c050855e854b) (w 0xad60398104855b 0xfca15fc4cb0ee1 0xfa441942d98a7e 0x14fc20e881f0842)))))) (q (q (q (q (q (w 0xbee02b808285bb 0xc1e28786e70c41 0x22520b9c12902e5 0x104a184c7370d76) (w 0xaac3b8430b875a 0xc3e2a684e0861b 0xc5e18d831d0705 0x2ca01fc03f0ea9)) (q (w 0x4ac08d40b3869e 0xc7603b87b08237 0x8be083822f021d 0x1d32196c3bb06d1) (w 0x12642fe433f87ba 0xac41df43478dde 0xd5e05a80ea8693 0x13821b9c4db0d1d))) (q (q (w 0xdf62a283c10a5a 0xa0406c80d70015 0x1604d800481b3 0x14212dc3ab04b5) (w 0x24c11a405183aa 0x136c06a88248127 0x8a626d822883ab 0x8d63a782ab0955)) (q (w 0xb9c188822907a5 0x4c2ea428185ee 0xaac0f482d48027 0x4c1ae42e78ffa) (w 0x6e4223401386b6 0x122426f82c7084a 0xd141ad41b9890a 0x1cc13d42f78142)))) (q (q (q (w 0xdb21a2c081023e 0x27a1b6c34f0162 0x1b3204fc05d058a 0x23400540c18182) (w 0x11e2046c7f50fde 0x1dc042437f8776 0x20e40de852e810b 0x1caa0dec4f70a66)) (q (w 0x2361a587df011a 0xe3633982250cd5 0x60422382d3101d 0xb4e26c842502fe) (w 0xf8c43582f30b39 0x1ebc292850b0a1a 0x15b436b86470376 0x6c2179c4ed0b4a))) (q (q (w 0xbea0cdc22d0336 0x9dc43d41b1866e 0x2a116c12d0bfe 0x55c00542778ade) (w 0xd443be427784ee 0xcde0ca842885f7 0x65419b81b5101d 0xbfc3e94195884a)) (q (w 0x22743e941b58606 0x13642f682cb0552 0xe9c1c842cb884a 0xcd416f42ff8686) (w 0xbde17b83628607 0xc8401d81b702d5 0xfdc0ea403b888a 0x57e09f815e836f))))) (q (q (q (q (w 0xa020eac549072d 0x109414242818626 0x8bc0cf810e850b 0x211c11740338066) (w 0xbc4009419f8a06 0x3743b383768027 0x119c1cc86ed0c9e 0x1ed416a42f187ba)) (q (w 0xc8605e82c30906 0x8da19ac2af0859 0x2c1748771059a 0xdac0598301069a) (w 0x6c211bc42506de 0x72c0ca41b180ea 0x1941ab4195884a 0xfe01f8118859b))) (q (q (w 0x7a21a1c44b0c3d 0x3ec40a435784fa 0x8c60a4823086c7 0x3621c8c4d70aa1) (w 0x61c07340d987da 0x182c185418781c2 0x21841ed83d705c2 0xe56093868c8617)) (q (w 0x1ca21cbc1310ae9 0x1d921ccc0db0eb6 0xe6e26788270032 0xe761d5834106b5) (w 0x17a1d8c461066d 0x11640b3405f816a 0xa7a1dac4250a02 0x7062a6829b0382)))) (q (q (q (w 0x1e0c37a848f0789 0x1f1214fc3ab06ba 0x344367405b80b6 0x15fc02d800b0152) (w 0x4d427384c5098e 0x9ec0e0405b8446 0x1a1410d854d04ae 0x153437441c18cea)) (q (w 0xef6051884884af 0x11ec12786390539 0x12c4232883f0d12 0x1a4c32c81eb067a) (w 0x178c2c286d70cde 0x19fc05186d30bd6 0x7520f5c2570a9a 0x19f40f5868704c2))) (q (q (w 0x1d9401087e683ab 0x130c26282ab0e9e 0x15340fe81d509c2 0x860e0868504ae) (w 0x1a1401084db061d 0xba2010c05b0cc6 0x3bc34041c18f7a 0x4bc34280210a9a)) (q (w 0x7561ee825a8043 0xd8a0f5c8070015 0x3fc393425787d6 0xb5207fc4fd07ea) (w 0xe4c210425b858a 0xcec044429d883e 0x171c14486590276 0xa143dc817f0c8e)))))))) (q (q (q (q (q (q (q (w 0x1dfc344855109da 0x140c342818d00de 0x10ac0ce844d08b2 0x22a43438243029a) (w 0x19ec10e8675084a 0x19f2044c5af0442 0x70c34088530eca 0x53445486870112)) (q (w 0x87433a806f084a 0x2262d782210cf6 0x203c21582b108c5 0x2114231413b884a) (w 0x4ec0c085a3084e 0x1a0434388530cfa 0x1bc21281c30fda 0x88433d821d0cea))) (q (q (w 0x19fa0a6c0890b5e 0x191c046878505e6 0x8141c7856d0e96 0xd341b4809703f6) (w 0x11940a286850766 0x1364221825d031e 0x15440bd843d084a 0x87433a82430efe)) (q (w 0x13b42d782210cf6 0x2360a686890d0e 0x25c3dc86f30409 0xba419b8349089a) (w 0x154412184ed011a 0x87433a877f0d0e 0x53434482210cf6 0x110c21e831b028a)))) (q (q (q (w 0x109426c85af02f6 0x9d40df800a811b 0x1094046800d0cfe 0x11c2d7821d044a) (w 0x2c04784d4811b 0x19fc13a834b0e56 0x4ec2888513001a 0x1364023808d0856)) (q (w 0x874112877f084a 0xe02006c0890b5e 0xb1c0dc83530ed6 0x16bc26c800b05a6) (w 0xc5a046c42504ea 0x24417d82e90222 0x8c00f810d021e 0x144c34080bd011a))) (q (q (w 0x118c2a282690a2a 0x1364407842b05fa 0x534044877f084a 0x7e2d7821d001a) (w 0x5ec006828d04d1 0x8e21285af003e 0x1e1417980d90cfd 0x13b4102856d0c8e)) (q (w 0x8c34385510486 0x54c0bd844308ca 0x19f4447801f028a 0x1a140a68689001a) (w 0x8943bf842509b2 0x88433d821d0cea 0x20fc33f400d8b5e 0x2c2d282cf0dae))))) (q (q (q (q (w 0x13540f681f903fe 0x5ec1da834d087a 0x10ac19b8047028a 0x119425284770cfa) (w 0x1a0412180bd10a6 0x152c0b386890d0e 0x224006853d0a86 0x88403786750cf6)) (q (w 0x1dfc21284d9043a 0x56409d400d8b5e 0x122418f85e4803f 0x19f2011c18d0f6a) (w 0xb9418083ab032a 0x1134231850905c6 0x1ffc32c802307ca 0x193432986bb0dfa))) (q (q (w 0x1a2427683dd107e 0x150414b82990d0a 0x16bc06d82270a9a 0x1194343800d0efe) (w 0x8ba011c425017a 0x118c18383010242 0x90c1f2844d0a06 0x69c0d440478cea)) (q (w 0x11c09586af0856 0x53c1d5856b012e 0x1a1c33a82430cfa 0x11e337867b0d0a) (w 0xc32037c3b105d1 0x1be212806f05ca 0x7c23183010395 0x14ac023806f07ca)))) (q (q (q (w 0x1dfc26c855100d2 0x88c21280bd001a 0x19fc34080230cc6 0xdfc19b401f8b5e) (w 0x25c1d5867d0256 0x193417982050612 0x10ac41f8193028a 0x11dc34481a107ca)) (q (w 0x90c00f853d094a 0x8c33182230cf6 0x109434080bd08ca 0x19fc00685af0efe) (w 0x10aa00fc6870cea 0xf0c05c819f0066 0x1fc0b540238282 0x10c142825d0f6a))) (q (q (w 0x14fc2a5842509b2 0x24c08540338efe 0xf9428184630602 0x8c019818d04d6) (w 0x153c29f82270282 0x109426c801f0a96 0x7e00685af0efe 0x203c1058209021d)) (q (w 0x140c231830105fa 0x3ec03882e88047 0x4c40878109036a 0xb0c01f803a8067) (w 0xf1c1db841705d2 0x82c1048033082a 0x1dfc21284d90856 0x4c42d7821b001a)))))) (q (q (q (q (q (w 0x12243c481188067 0x8c0c68043050a 0x109426c81310066 0x14fc2d7821b001a) (w 0x2a011c01f0efe 0xb2c086819101fa 0x1dc428181550602 0x25c15187d3101e)) (q (w 0xeac1a086d306b6 0xce128842506f2 0xc41858713030d 0x17ac37a85850c06) (w 0x2f409384810066 0x19f401186810aa2 0x34337877f084a 0x7f43ad867f0d0e))) (q (q (w 0x16bc00f821b0cf6 0x8dc3e940238d0a 0x73415583790416 0x8c2d7842509b2) (w 0xd3419b4023803e 0xe8433e820b06d2 0x11dc37688310856 0x2f40938465094a)) (q (w 0x1a2434084ed07ba 0x19ec011853d0a96 0x7c0fe821b0eb6 0x1dfc2d784250cfe) (w 0x7e00680370d0e 0x341ac803704d1 0x29c174400d803e 0x109415584950642)))) (q (q (q (w 0x151434087ed0a86 0x3433e877f003e 0x7e4298662801b 0x1b4a011c23b0a51) (w 0x1b5c41f40338146 0xee15982e8806f 0x2a01fc7510089 0xc2a021c63d06da)) (q (w 0xa7c01b4047830e 0xd0401980a30bc6 0x2a019c4ed07ba 0xde075805f00aa) (w 0x1062034c1d7026d 0x4cc33a406f8482 0x22606a86da80ff 0x1822046c34d0659))) (q (q (w 0x14dc0de408f8bda 0x1ec141811c8123 0x5c412882b480f7 0x24e05780f700f6) (w 0x1ec082807302e1 0x2f641a8776815f 0x3662698365043d 0xba2075c23b0e01)) (q (w 0x61207ec3b90796 0x21ca082c6930c0a 0x42629f82dd02d2 0x392086c21d0ce9) (w 0x39624e84a305da 0x43e1a980d70709 0xeac1a082f102d9 0x136c1f3411189da))))) (q (q (q (q (w 0x4761e7863c8233 0x82090c2590ce9 0x21cc20e4133891a 0x4de2a7813d0f7a) (w 0xfac1748333072d 0x153c09e87bd026e 0x4ee2b18866826f 0x4e1a086f50025)) (q (w 0x19d2044c2c10111 0x2dc33a40c38186 0x516121856a816f 0x19d20a6c3f705d1) (w 0x66c08b414f83ee 0x86433a41038206 0x59e107867482ab 0x19d20b4c2130ce9))) (q (q (w 0x2fc33a416b842a 0x2ae0558674817f 0x19d205dc0bb0ce9 0x55c33a415182a2) (w 0x5b60fe822682af 0x19d20acc1fd02b1 0x94433a417b84ce 0x6062fa867482ff)) (q (w 0x209a04ac0950ce9 0x31433a418d83fa 0x63e2718674818b 0x19d20c8c20d0ce9) (w 0xde433a417182e2 0x65644486748327 0x19d2059c0b30ce9 0x1f7433a419b84ee)))) (q (q (q (w 0x67e0fe839a833b 0x19d2049c0930ce9 0x36433a40af815e 0xd7c25e87a481b3) (w 0x1882007c011001e 0x2540f540118bba 0x66c267874e8343 0xb5416f8039018a)) (q (w 0x1ec0bf40398166 0xd2c31f407b815e 0x3160108690815f 0xb7a000c0010d0d) (w 0x1ac416f417f83ea 0x228a0cdc2ab015a 0xc4417441a7838e 0xaac21482db05f2))) (q (q (w 0x2b4358834d099e 0xcc416b40ad8336 0x2b605688408337 0x19c00b819f0e9d) (w 0x200c17440178556 0x634005855900ba 0x18f41b684cf069a 0x27a0cfc2ab06ce)) (q (w 0xba40c6800b065e 0x96a04fc2ab069e 0x1d3a0c6c2e9065e 0xeec0c6809f0d9a) (w 0x27e155819f079a 0xeec04f801702fd 0x2a00bc2ab033e 0x234267818d0326))))))) (q (q (q (q (q (q (w 0x2cc06187150e9e 0x203200bc2ab002e 0x15c0cd408d8162 0x1ae436b8704813f) (w 0x4612180108163 0xc2c0c380310131 0x194c0dd81828133 0x1bac300876f0ba6)) (q (w 0xf7423380b106ee 0x119c05840b38c52 0x191c07440b187ba 0x5fe276856d05e6) (w 0x5ea048c4d70121 0x21d425c82390d6a 0x2842ea41838a46 0x61e1ad835d05d6))) (q (q (w 0x205a009c0130001 0xc740ac418d89b6 0xc9c432419b80ea 0x192428484f102fa) (w 0xa920bec44b09da 0x78433e419f89de 0xba401d87c28353 0x5460a8866e8077)) (q (w 0x2ee05d81570329 0x2ae055814f02cd 0x2a0a7c39d0001 0x2ac0aa8135006a) (w 0xd609080bb02aa 0xd202cc0590cdd 0xeb436e4035816e 0x49c32e40ab889e)))) (q (q (q (w 0x4a433340bb8cae 0xfec17441298246 0x8b41a2413587ea 0x57c005805500ee) (w 0x55608d813f04c2 0x1c5c08f81010bc1 0x10401e803700aa 0x2441c1805f0016)) (q (w 0x55408d80d5027e 0x1542f0403781aa 0x42c08382550eba 0xf603a813f022a) (w 0x40c0cd82a10a39 0x1dc0408007016e 0x4fc04182f505f2 0x76c26e805500ea))) (q (q (w 0x1dc040811701f2 0x1d406a813f00aa 0x18c41fe82e9007a 0x35409f805e800f) (w 0xf407b800a807b 0x4fc003875d020e 0x18c41fe82e900ea 0x2e41348007806e)) (q (w 0x44a01bc05509ba 0xdc13480b906da 0x2ea003c747000e 0x164400040378252) (w 0x10609681b0807b 0x202ac1d50001 0x5c11a405f82b6 0xce019800080ef))))) (q (q (q (q (w 0x2292040c44b034d 0xca4034409187ba 0x1ee096807a80d3 0x19ba007c0a1001d) (w 0x2ee27480a1844a 0x19ba07bc1e30cdd 0x88433740f983b2 0x40e0ee866e8203)) (q (w 0x19ba036c06d0cdd 0x174337406380c6 0x41e0a9866e80bb 0x19ba033c0670cdd) (w 0x5bc0ac410b821a 0x44e0b7816c821b 0x432059c0010165 0x456214842d0346))) (q (q (w 0x136c08bc0a109cd 0x47e056868a8237 0x932094c3ab1125 0x10940dc8315011e) (w 0x23e16384df0e7a 0x3fa09fc7330c79 0x2bc09f82070776 0x8cc166879e81ff)) (q (w 0x54e06a812b0daa 0x2a0aac1130e51 0x45a02ec06700ba 0x404394406789ae) (w 0x56e08084e682b3 0xc0a0afc1990219 0x133c08a41678552 0x5be233817e82db)))) (q (q (q (w 0x113c42c823105c1 0x5b41b3417f88a2 0x18c005416d8556 0x74170405980b2) (w 0x1e0038658803b 0xba2031c2bb086d 0x214043807500f2 0x1e641a81ac80eb)) (q (w 0x392042c2af1121 0x18a043c3a70a0e 0x188c25a855308d2 0x67c287850d089e) (w 0x18e35d83ab0f42 0x16200fc01f0d01 0x34607680f301a2 0x212072c09b02f1))) (q (q (w 0x1ea042c15700c2 0x198a03dc3f901f6 0x1b9201ac67b006a 0x1cfc0f440f3847e) (w 0x2bc09f80ff0e4e 0x4fe211843681ff 0x72075c1ef01d5 0x5e637785fd064a)) (q (w 0xfc00e87c10b85 0x5e20cac3df080e 0x1be075816300de 0x58e34484db0de1) (w 0xe8c075819500dd 0x1b5c0c1406f8752 0x180422681798ada 0xc9420881610c1a)))))) (q (q (q (q (q (w 0x17520b0c46707be 0x1cdc2f48205002a 0x214402285bf002b 0x5840c1c7d10b3a) (w 0x1a0c233806f04e2 0x28c1d483a30742 0x198a037c00d024e 0x1bc26d8117822e)) (q (w 0x169a037c68502c6 0xe8c3e88851002a 0x20dc03741618752 0x11f43ab82e880df) (w 0x18c425984ad0992 0x71408184550d86 0x69424a41038a86 0x114c40e419588ba))) (q (q (w 0x7430e85c30312 0x101c3a8803f02c2 0xe8c075834707be 0xe8c0c1403f8752) (w 0x5e430040eb8752 0xba4208845d0c1a 0x3ac18283df064a 0x119c01f82710c62)) (q (w 0x1a243418117111a 0x1fb427380a10d0a 0x40c26d800d0a0a 0x45a01fc3a100de) (w 0xfe26d803f024e 0xfc037c85f0cf9 0xa9c09a8550807f 0x6a2075c4db09c2)))) (q (q (q (w 0xfe01f83a10fb2 0x1a0a081c28702a9 0x22840864135801a 0x117424a84310992) (w 0x22416682e90552 0x40c318812b01aa 0xfc03783a103c2 0x1be39a8694807f)) (q (w 0x9e201fc03f0d01 0x139a086c28b0ad2 0x6dc1ab41618226 0x5e60a083ed052a) (w 0xcd20c1c03f0206 0x95c083c4c9020e 0x201c41a800b06a2 0xfb420d84db021e))) (q (q (w 0xe8401f81830262 0x60e08084e8807f 0xfc0c4c3730cf5 0x217c0d486808333) (w 0x41c1cf41998332 0x43c07d800b06a2 0x136c098880700f2 0x6641f683a100f3)) (q (w 0xe842a7827281f7 0x41e0cc83ed0332 0x10b422684230a69 0xb7c15b80190862) (w 0xd5200cc2af0eee 0x4642118625056e 0xc8c41a82bf0942 0x55208cc2af0032))))) (q (q (q (q (w 0x19ea07dc0fb020e 0xfc07d810780b6 0x192c3a8840e807f 0x16142e2860d008a) (w 0x180c0c240fb8b06 0xc04580530dea 0xac2b88561019e 0x1bd4007885a8007)) (q (w 0xc02285bf0e6e 0x3ec073824b0056 0x57a001c0a3024e 0x3e0b3845700ca) (w 0x162015c27b0535 0x11607880ed0152 0xaa029c0970acd 0xae3c3812f01ee))) (q (q (w 0x2040e3815d0521 0x1bd431182f680b3 0x164313804b009e 0xf7c1ec85790102) (w 0x12e09d80ab0dba 0x136c31a815b0aa1 0x1660ac867a809f 0xedc00581e90179)) (q (w 0x201c13e8079021e 0x19626d813107da 0xb9c0f483130451 0xaac3ec80a701fa) (w 0x19f203cc34b0e0e 0x58c34080790006 0xdc426d803f022e 0x37a001c059009e)))) (q (q (w 0xd84151865900da 0xa240518201097a 0x1c0c323856d0b8e 0x1a1c12187810c82) (w 0x198c344867d102e 0xfc02c8003051e 0xd9a001c68509b6 0x3fc399822901d6)) (w 0x4042a08722809f 0xb3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8322211925),(1,9372026971562722107432),(2,25995041180809694357274628),(3,139102046593040),(4,127008694263955),(6,231),(7,76775681912113105102872617),(8,309519165370242854677112946708),(9,126035018114759726174216270),(10,1032469196731246293509327986708),(11,1974485),(12,62869049962851561838010416),(13,1540300897656692758),(14,34155475169369098644045873),(15,8264825960890420961333),(16,1581168),(17,11363577191111498047513),(18,309513120224451282288920018948),(19,76171181955672715442585733),(21,1153027620096901160),(22,125732122554547016065908743),(24,10330568516987066195975),(25,38387564173822132971020313),(26,4295393304),(27,1008889889078911009),(28,117111948607540),(29,1085487370789486725),(30,4685909891720541683777),(31,14429167669),(32,13758505095),(33,14765695110),(34,828750302635278376),(35,58491711198744486430295583891032055828),(37,11602063196713861978725861086044184430813898940441),(39,5172638443254790076378902565601472),(40,89464680084040121072164881),(41,15385255662543895494709),(42,4685909891720541372436),(44,140202162528296),(45,1581209),(46,9799016488),(47,12986944728738264948768),(49,567650473512517738383430365653110370746372),(50,15101255720),(51,17114013736),(52,4169401061503622676497),(53,31133049908314295937155076),(55,1085485721924141140),(56,123709823770784),(58,65894131807253458274287751),(59,138552760959124),(61,1148538311436017716),(62,1071978770998018193),(63,16510033972),(64,13577312601638340780073),(65,7674566190327542120583),(66,81373592330292),(67,500916415587225365402682993442016649936940),(68,14430101657),(70,1745043),(71,1144046262251348114),(72,129661980063560699528552469),(73,9408839364679943987252),(74,14429610036),(76,58491711198744486430295590488705859609),(79,113812608000135),(80,12416393256),(83,139102919499972),(86,1745049),(87,140202162692303),(88,124826276857168573766492182),(89,2576173062949459788438932363149334),(91,10268876852),(93,17181122600),(95,10000310324),(96,14295408774),(97,14295408692),(98,16107044928),(101,31133308234798268361678855),(102,139102515781653),(104,828750302635261992),(105,140753663434972),(108,8744716073670656098356),(113,31133160660864922755940356),(114,6896328775943940990384475855699972),(116,14020088513050473570349),(119,140753663434912),(121,1711436584052023349),(124,106114751782952),(128,12953526312),(129,968357487130877993),(130,34155733486817281222803473),(131,1253440),(132,17114603680),(133,12415565864),(134,2398346968101550194705),(135,135254830145683),(136,314474553079777631738218061849),(137,864792843481686057),(138,1017921276784058409),(139,16509108248),(140,41875550202667728745939970606639145008),(141,14429659176),(142,16980287621),(143,105563384610880),(144,12953559092),(148,114852565035850290759737397),(153,1974465),(154,102),(155,1843393),(156,12953526324),(157,314474553079777631738687881296),(159,13208891134371571753030),(161,123709958094993),(162,4612100396326712680468),(166,122609976590540),(167,1531277205459083332),(168,11073388584),(169,17114521753),(171,11074052148),(176,1107991071650390057),(178,631424986754742951079503708334),(180,846774597487591476),(181,846777896022474804),(182,990909024868671529),(183,6267579042081445938625939830702133),(184,140199410892852),(185,11806353092076122742801),(186,123705259704344),(187,1000293939306747561356342763552),(188,15101255833),(189,16980090932),(190,517250301749840557553946645943919587983401),(191,419248647526212509642303481267949611925510),(192,1022420481855488052),(193,17181450280),(195,841827035328706507723881693209),(196,16980303936),(197,567488191557648428),(198,16980386007),(199,17114341428),(200,1112492474402897972),(201,15167692852),(202,139102986543292),(203,14631444625),(206,10000318516),(207,1711436583985127484),(208,123709487611956),(212,138552692973661),(213,279807698175895012607363776544),(215,69826572574817),(219,14698602649),(224,1153045214296375456),(225,2089185),(228,314470018906806646047871598609),(231,14093884491596093415511),(232,1002816058584030047456911753222),(242,13960249479),(249,2324523968508660645906),(257,12618036868861837647879),(264,1540282755445891091),(267,37782363340203724858834988),(277,1711436584052072507),(281,17114521735),(292,279807698323495988993156718633),(295,12953559214),(297,13023815693936053395461),(299,137454054760658),(303,6896712539471997906047565113270292),(305,4612194975767178092576),(306,122060220711091),(308,16980295892),(310,314474553079777614144354091049),(316,11806208974137992618001),(319,1153061705292939440),(320,9298167940976609992911),(325,10330469437794794242065),(334,1153045214363517088),(342,1824004580007124998),(351,1135039062661013700),(356,118211459817607),(360,1035945575193837702),(364,17114603740),(368,224306412503116),(375,8264704341708907126809),(383,15385147559110341468186),(396,1035950524204638342),(415,38388006895682650913603616),(417,111225861386506744732450857),(427,8302034752147771941024),(446,16980386005),(452,135254360342735),(453,1153054010859290777),(454,1135008819244761112),(456,9482761496798600888512),(458,106390084249001693230407705),(460,14429659188),(478,4612122914324513988633),(511,314474553079809160784370073648),(513,14130701413602044952646),(535,9445881518899099713708),(548,17114734776),(552,37783101318059662709833774),(570,7748194942240954539450896461865004),(586,16980394189),(607,1927607717301207090),(633,38386900045993434027507756),(639,140204578291884),(683,314474553079777614144354091056),(684,16175087821),(687,222652312633348),(690,3449113),(692,2629913),(694,3547445),(699,38388006895683750760792096),(706,3547417),(707,3318043),(714,3547433),(717,217707194990636),(718,222657145061452),(724,218254266122244),(739,3547457),(740,3449191),(744,3318097),(749,762589200042650530363560067078),(775,314474553079777614144353992736),(784,11806425149670160670752),(785,37783101318059662709923844),(789,3481969),(790,9298240001318218866852),(794,2097367),(796,12953575550),(798,14765695109),(802,936845490254913669),(813,14899929223),(818,10330613552982870114321),(841,10330613552982870097937),(850,12618036870511105556559),(852,1139548160517644476),(859,135254360342663),(861,3416445),(864,14093884496544566927422),(872,138003474981012),(875,3383679),(876,10268893316),(890,3416405),(892,10330559509787811454981),(894,3514721),(916,1761464),(920,139102516822164),(921,14832804046),(931,16980353230),(940,12416393268),(941,12415565848),(944,3121495),(947,3449175),(948,314473646385412919117069566022),(950,4612100396326712680473),(951,3514711),(960,1711437685778513980),(962,14020088513050473668653),(963,140750441873584),(967,3121493),(968,68310360011387797246804053),(976,15385147560759206117436),(985,2089201),(996,279807698175895011507852148768),(998,16577495204),(1004,14765711573),(1014,2089213),(1023,12987016787982039588881),(1024,139104798548121),(1026,14430101639),(1027,15101255815),(1036,111225344864159681416273961),(1041,135254628819094),(1045,111225344855152482161532969),(1048,38388006954232195318456352),(1051,16980517079),(1054,14430150804),(1057,2089153),(1065,4612122914324849532953),(1075,14093884498193834369118),(1077,1819524072808636460),(1079,1012738319093439253095324467204),(1086,11363487112520941248532),(1094,83568588398613)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598906,get4 s2598906 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598906 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x1643f681c3009d 0x19ea027c34b015e 0x1fb4343405980b2 0x214c027867c80db) (w 0x198c0e1868100da 0x792001c00300b2 0x13e39980c10502 0x44a02cc10f0015)) (q (w 0x136c39484e10a9e 0x1e60c4868680db 0x1f64155804f1079 0x452027c505080a) (w 0x193c15485c9027e 0xe1c43382e9056e 0x43c06b83d507ee 0x112c35b83890016))) (q (q (w 0x2014174408b88ce 0xd4c08a800b0552 0x191404584cf06a2 0x91c32c804b0646) (w 0x22341de8105047e 0x154414c82970cfa 0x101426d872909c2 0x31409a85050896)) (q (w 0x198c3448079009e 0x12c03686808097 0xa025c003007e 0x44a025c04b0206) (w 0x136c39484e10a82 0x1a001c0030096 0x10dc30c85c702e6 0x133c2118387056e)))) (q (q (q (w 0x2240db82e9092a 0x136c34481af01aa 0x1d1c0ca40078896 0x8e404481b705d2) (w 0x13842028551000e 0x1a02003c05b09b6 0x1a140038687031a 0x16c0bc8550800f)) (q (w 0x136c27080070a0a 0x54c083811b026a 0x7c34340038006 0x8433d40078cfa) (w 0x1ba00fc003091a 0x20dc003404b8eda 0x12a027c405002e 0x7c0278687002e))) (q (q (w 0x198c0018837007e 0x6dc00782e8803f 0x1ecc006811b0112 0x1a92001c003003e) (w 0xf8c3b4400f8ede 0x17bc437401f8572 0x155c43580150296 0x804102801d03e2)) (q (w 0x28c121816f0046 0x56170859d0682 0x166c43584730391 0x12402685a90abe) (w 0x9e42b48664803b 0xac07c824e8047 0x2c42bd402b8f0e 0x2b4334403f81c2))))) (q (q (q (q (w 0x159437e80988093 0x12e31085c10b8a 0x19fa026c3e308a1 0x16c08f404f8006) (w 0x60c2a3868680db 0x29c04f82e880df 0x1bc33d40798556 0xf3c08e816c80df)) (q (w 0x1be03786870113 0x1bc045c2690d31 0x1be001867f0002 0xfe01f80cd0165) (w 0x5dc2c2801d03a1 0x1a430682410476 0x1e200ec1270ffe 0x32400e86590082))) (q (q (w 0x49c01483dd007e 0xf3c02187ed0d12 0x76001867f0d02 0xb7c1b384cf057d) (w 0x7434340298556 0x45a00ec06f026a 0xfe00e86631002 0x2e4021c12b01a1)) (q (w 0x7401f866b071a 0x18f40b6401d8112 0x7600e8686807f 0xc33f80010115) (w 0x1a1a00ec685003a 0x433e801d06fa 0xaa00ec0030cfe 0xb14399402b8a82)))) (q (q (q (w 0x17401482db05a2 0xc00682ab011a 0xdea014c01d0a0a 0x5fc2ed82b901ba) (w 0x2641d2840b0102 0x142c28682110406 0x1d9c31586fd01d2 0x194c2c2856d0d76)) (q (w 0x1954326864f0ca2 0x1a2202ec4ed10ce 0xf74034c67b1086 0x794005406f809e) (w 0x112c00c82ab011a 0x4ec191849708ce 0x91c35d817d0a0e 0x4d4433805d0c9a))) (q (q (w 0xa4027806f00d2 0x49c025405d803a 0x74027805d0486 0x582025c6810052) (w 0xf7435184d701b6 0x17601080030d3a 0x103c03b80530c05 0x141401f83a1079a)) (q (w 0x314121812700ba 0x74014804b0d3e 0xd6403686628097 0x27c01b40538096) (w 0x1dc04b80c10022 0xfc1d08733079a 0x14c05685050556 0x12c024801d0052)))))) (q (q (q (q (q (w 0xf0c01f80288023 0xac34440118022 0x19f4019867b0202 0x592014c04f0022) (w 0x79c21784ff0802 0x135c2a0827f03be 0x18e400686890cb2 0xef408282390cf6)) (q (w 0x19f401980a30756 0x13c008801d0052 0x13cc15c87688053 0x13b41a083af042e) (w 0xa601486808057 0xa433d805b0cc5 0xce008867c8053 0xde00e802910a6))) (q (q (w 0xd04276801f0029 0x563b683a7075e 0x154201bc0370d01 0x1a01fc0bb00ce) (w 0xa400e80110a0a 0x741438505007e 0x1ac1ba40078052 0x1e3c079403f86ee)) (q (w 0x2043118451029e 0xfc1eb84091056 0x17bc31386210d4a 0x112c1a082430b7e) (w 0xeac0a280a5013a 0x185c00786228093 0x18c3d08129033e 0x1241a082430d76)))) (q (q (q (w 0x112c0a2809d014a 0xcc1d58135000e 0xa401b86810cfe 0x1e342801d0006) (w 0x1c007c1370cf5 0x10c05a86d88053 0x198c0a080a1008a 0xde0e1869a8067)) (q (w 0x1a22021c0150269 0x10c3b683a105b2 0x4402780330cfa 0xce00e8029000e) (w 0xaa4020831905a9 0xcec0a183eb05d2 0x434038865f0087 0x1db405181310742))) (q (q (w 0x4400680030d2e 0xa401980070486 0x5433e4045803a 0x74008804f008a) (w 0x10c33040158052 0x3409882d900e2 0x1db405183a1021a 0x440018015006e)) (q (w 0xa400e80330486 0x38c2014015800e 0x7c427984750292 0x80443e82050976) (w 0x119c22584ed02de 0x74c2ab826f04e2 0x13cc17f40378486 0x3d42278611006e))))) (q (q (q (q (w 0xaf42c38249086e 0x12ec0f885db10d6 0x119c225820110fa 0x74c2ab826f04e2) (w 0xb201bc24302de 0x940a387850d76 0xd04276801f0056 0x155c13782710896)) (q (w 0x29404e824303a6 0x73c0268342804b 0x190c36b862b10ce 0x9401b402b8c76) (w 0x9c4137802b0f02 0x90c33e81350aae 0x424344402583a6 0x19fc01281750282))) (q (q (w 0xc0148033002a 0x1a140038011003a 0x1a008c017000f 0x19f200ac67b0266) (w 0xbbc00040118022 0x34a00ec04f002a 0x4003876d0742 0x4400e8015009e)) (q (w 0x7400b867c804b 0x7600380250a96 0x1d8401f40258cc6 0xd0434483dd0f02) (w 0x514052809d0486 0x7433f80010756 0x1ecc09a80110006 0xe0038681002a)))) (q (q (q (w 0xe2c14e83c70381 0xc2a583390282 0x1d2001c025000e 0x1e322800b00ae) (w 0x1a004c009011d 0x5ec3544007832e 0x42c27340118006 0x3641b740158006)) (q (w 0x30c0bd87310022 0x30c3688003079e 0xdaa008c003079e 0xe415f84cf0186) (w 0x4400b80030556 0x1be401780048023 0x49402886930cca 0x5ac0c08790800b))) (q (q (w 0x1b6407640178006 0xc3ac80b70256 0xc03f84c30326 0x196c402814c803b) (w 0xc2ac81930016 0x7600e8662804b 0x44343883704d1 0xcfc11c80168053)) (q (w 0x1ca4344867f09da 0x6a40a8810b0892 0xc008867d0a0a 0xb7c0308658802f) (w 0x8e425480c70046 0xec0b484311046 0x2c0ab80bf055e 0x134426786b70712))))))) (q (q (q (q (q (w 0x18d426d8095004a 0x19ec09380170006 0x5e00e80210052 0x10d413881f3097d) (w 0x20c404d8091048a 0x15419f803d0aee 0xd0409384ed07ba 0x1ecc34440238006)) (q (w 0x19ec00b867f0046 0x8433e86830352 0x141400e800d0022 0x5200bc6850052) (w 0xe44273402189ae 0x184013402389d2 0x2c0ce8157055e 0x18d404a85510466))) (q (q (w 0x9a401140258006 0x123420280110732 0xa1c331875b002e 0x212011c003006a) (w 0x433f40278006 0x15c030800a8053 0x1f40d98170805b 0x20c1748073058a)) (q (w 0x4b4049802d0082 0x9c005402d8006 0x24c003802d033a 0x1a22003c003025a) (w 0x19fc01481110042 0x1a0c00b810b0e52 0x8c008867d001a 0x9c32c40218006)))) (q (q (q (w 0x196c002819d0016 0x18bc1ea85850b2a 0x112c09388190356 0x25434481af0002) (w 0x1fb4008867d0052 0x74c00686830d0e 0xc00b80230042 0x1964164800a8003)) (q (w 0x419183290032 0x19f4014844b012a 0x6bc01081d30022 0x1a1c3f68689002e) (w 0x6001800d0d06 0x154408886350cfd 0x5c24684050d12 0x4433e82870046))) (q (q (w 0x4282800d0d06 0xa4c115818a800b 0x180c23585c70d76 0x74c1ca87c90c1a) (w 0x49c1d582630896 0x25c2c280468017 0x1c0c3807b0bd6 0xeac02f83d507ae)) (q (w 0xc1a083250646 0xc4072825e800f 0x180c12985850dea 0x9433f80070c1a) (w 0x49c143848d080a 0xc9c19283ab0a0a 0x148400583290cb2 0x40068683000a))))) (q (q (q (q (w 0x8c008867d0042 0x4440144001802e 0x1ca400686830cfe 0x4e400b80110cfa) (w 0xc01180010cf6 0x40c7867a800b 0x600180050d12 0x55a002c00302d1)) (q (w 0xc09040078006 0x5e00181908017 0x68200cc0030339 0xc08540218006) (w 0xe00181508047 0x130c00b862d0f99 0x4c42a580ee802f 0x9600086850d02))) (q (q (w 0x134c132825706ad 0x640038005099a 0xfb409e800b0042 0x5c00a4005900e) (w 0x1a02001c0030046 0x1a22003c00100ca 0x2e00086810386 0x136c0c6811900b1)) (q (w 0x112c0e983ed100e 0x243418467000e 0x123400086810a42 0x19ea003c0250016) (w 0x43408007000a 0x942468002800b 0xe008800504d2 0x195415685850515)))) (q (q (q (w 0x114427981cf0196 0x21ac10b8509089e 0x9c4137802b0f0a 0x7c0e981230c1e) (w 0x6a003c34109da 0x21c009835d01ba 0x8f437a87670c56 0x19343278651048a)) (q (w 0x112c30786c104da 0xd04276801f03a6 0x13cc19583fe8013 0x85c2e88509089e) (w 0x9bc015878510d6 0x7c003800904e2 0x70c344846709da 0x112c34080290682))) (q (w 0x19fc00e800d0d06 0x400880050cfa 0x3c001802503a6 0x10d02) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h64 h78 h79 h91 h100 h108 h114 h116 h122 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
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
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u124 := (R (R (R Z4062 u27 27) u60 60) u91 91)
  have good : Claims4 f s2598906 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1311 u28 28) u58 58),(R u79 Z2428 79),Z3758⟩,⟨Z400,(R u79 Z1595 79),Z2850,(R (R Z4056 u27 27) u91 91)⟩,⟨(R u78 Z702 78),(R u101 Z1939 101),(R u121 Z3150 121),(R u78 Z702 78)⟩,⟨Z1029,(R Z2217 u108 108),Z3436,Z1029⟩⟩,⟨⟨(R u65 Z69 65),(R u124 Z1438 124),(R Z2487 u108 108),Z3823⟩,⟨Z474,Z1658,(R Z2884 u64 64),Z4150⟩,⟨Z777,Z2009,Z3211,Z777⟩,⟨(R u85 Z1108 85),Z2329,Z3525,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1511,(R Z2641 u116 116),Z3876⟩,⟨(R u78 Z503 78),(R u100 Z1796 100),(R u121 Z2935 121),(R u78 Z503 78)⟩,⟨(R u78 Z816 78),(R u57 Z2067 57),(R u124 Z3297 124),(R u78 Z816 78)⟩,⟨Z1180,Z2367,Z3616,Z1180⟩⟩,⟨⟨(R u100 Z180 100),(R u78 Z1542 78),(R u114 Z2798 114),Z3917⟩,⟨(R (R Z588 u28 28) u44 44),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u124 (R (R (R Z3099 u108 108) u116 116) u122 122) 124),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R Z957 u17 17) u27 27),(R Z2142 u58 58),Z3326,(R (R Z957 u17 17) u27 27)⟩,⟨Z1217,Z2394,Z3694,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1325,Z2444,Z3762⟩,⟨Z405,Z1608,(R Z2856 u117 117),(R (R Z4064 u27 27) u91 91)⟩,⟨(R u78 Z720 78),(R u37 Z1960 37),(R (R Z3179 u58 58) u64 64),(R u78 Z720 78)⟩,⟨(R u21 Z1044 21),(R Z2221 u108 108),Z3505,(R u21 Z1044 21)⟩⟩,⟨⟨Z88,(R u21 Z1449 21),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3828⟩,⟨(R u78 Z486 78),(R u114 (R u100 Z1750 100) 114),Z2899,(R u78 Z486 78)⟩,⟨Z797,Z2031,(R (R Z3236 u59 59) u64 64),Z797⟩,⟨(R u85 Z1112 85),Z2340,Z3566,(R u85 Z1112 85)⟩⟩,⟨⟨Z146,(R Z1521 u14 14),(R Z2645 u116 116),Z3880⟩,⟨Z516,(R u100 Z1800 100),(R u121 Z2939 121),Z516⟩,⟨Z897,(R u57 Z2080 57),Z3305,Z897⟩,⟨Z1190,(R u78 Z2371 78),Z3620,Z1190⟩⟩,⟨⟨Z184,(R u78 Z1546 78),Z2812,Z3936⟩,⟨Z597,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u124 (R (R (R Z3104 u108 108) u116 116) u122 122) 124),Z597⟩,⟨Z972,(R (R Z2166 u108 108) u122 122),Z3333,Z972⟩,⟨Z1223,Z2411,Z3713,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1338 u122 122),(R (R Z2460 u44 44) u64 64),Z3786⟩,⟨(R u65 Z449 65),(R Z1630 u64 64),Z2863,Z4075⟩,⟨(R u79 Z751 79),(R u101 Z1985 101),Z3186,(R u79 Z751 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2299,Z3512,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1487 85),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3840⟩,⟨(R u78 Z492 78),(R u114 Z1755 114),(R Z2910 u116 116),(R u78 Z492 78)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u100 Z2044 100),Z3259,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u85 Z1157 85),(R Z2354 u14 14),Z3602,(R u85 Z1157 85)⟩⟩,⟨⟨Z158,(R u78 Z1532 78),Z2768,Z3884⟩,⟨(R u79 Z539 79),(R Z1817 u97 97),(R u121 Z2943 121),(R u79 Z539 79)⟩,⟨(R u114 Z924 114),(R u121 Z2102 121),Z3314,(R u114 Z924 114)⟩,⟨Z1199,(R u78 Z2375 78),Z3649,Z1199⟩⟩,⟨⟨(R u78 Z284 78),Z1562,Z2823,Z4025⟩,⟨(R Z616 u108 108),(R u37 Z1911 37),(R u57 Z3112 57),(R Z616 u108 108)⟩,⟨(R Z1010 u28 28),Z2170,Z3357,(R Z1010 u28 28)⟩,⟨(R u57 Z1245 57),(R u79 Z2417 79),Z3719,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1432,(R Z2482 u108 108),Z3792⟩,⟨Z462,Z1651,Z2878,Z4122⟩,⟨(R u79 Z772 79),(R u101 Z1995 101),(R Z3206 u122 122),(R u79 Z772 79)⟩,⟨(R u85 Z1103 85),(R u101 Z2316 101),Z3519,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1500,(R Z2616 u59 59),Z3868⟩,⟨(R u78 Z498 78),Z1782,(R u57 Z2925 57),(R u78 Z498 78)⟩,⟨(R u79 Z811 79),(R u100 Z2054 100),Z3292,(R u79 Z811 79)⟩,⟨(R u85 Z1168 85),Z2361,Z3612,(R u85 Z1168 85)⟩⟩,⟨⟨Z175,(R u78 Z1538 78),(R u114 Z2792 114),(R (R Z3902 u27 27) u91 91)⟩,⟨(R u79 Z556 79),(R (R u100 Z1867 100) u116 116),(R u124 (R u121 Z3027 121) 124),(R u79 Z556 79)⟩,⟨(R Z930 u81 81),Z2117,Z3321,(R Z930 u81 81)⟩,⟨Z1213,Z2385,Z3665,Z1213⟩⟩,⟨⟨Z333,Z1583,Z2839,Z4041⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1934 101),(R u121 Z3137 121),(R u79 (R u78 Z647 78) 79)⟩,⟨(R Z1015 u28 28),(R (R Z2194 u44 44) u59 59),Z3428,(R Z1015 u28 28)⟩,⟨(R u121 Z1280 121),(R u79 Z2424 79),Z3735,(R u121 Z1280 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1312 u28 28) u58 58),Z2429,Z3759⟩,⟨Z401,(R u79 Z1599 79),Z2851,(R (R Z4058 u27 27) u91 91)⟩,⟨(R u78 Z703 78),(R u101 Z1941 101),(R Z3155 u117 117),(R u78 Z703 78)⟩,⟨(R Z1038 u116 116),(R Z2218 u108 108),Z3437,(R Z1038 u116 116)⟩⟩,⟨⟨(R u65 Z70 65),(R u124 Z1439 124),Z2488,Z3825⟩,⟨Z475,Z1712,(R Z2885 u64 64),Z4164⟩,⟨Z794,Z2011,(R (R Z3232 u59 59) u64 64),Z794⟩,⟨(R u85 Z1109 85),Z2330,Z3557,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1513,(R Z2642 u116 116),Z3877⟩,⟨(R u78 Z504 78),(R u100 Z1797 100),(R u121 Z2936 121),(R u78 Z504 78)⟩,⟨(R u78 Z818 78),(R u57 Z2070 57),(R u124 Z3301 124),(R u78 Z818 78)⟩,⟨Z1182,(R u78 Z2368 78),Z3617,Z1182⟩⟩,⟨⟨Z181,(R u78 Z1543 78),(R Z2803 u117 117),(R (R Z3924 u27 27) u91 91)⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1889 101),(R u124 (R (R Z3100 u116 116) u122 122) 124),(R (R Z589 u28 28) u44 44)⟩,⟨(R (R Z962 u17 17) u27 27),(R (R Z2143 u44 44) u58 58),Z3327,(R (R Z962 u17 17) u27 27)⟩,⟨Z1219,Z2399,Z3707,Z1219⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1328,Z2450,Z3763⟩,⟨(R u1 Z421 1),Z1609,(R Z2858 u117 117),Z4068⟩,⟨(R u78 Z721 78),(R u37 Z1961 37),(R (R Z3180 u58 58) u64 64),(R u78 Z721 78)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z2278 37),Z3506,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1458 21),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3829⟩,⟨Z488,(R u114 (R u100 Z1752 100) 114),Z2900,Z488⟩,⟨(R u79 (R u78 Z804 78) 79),(R Z2033 u36 36),Z3239,(R u79 (R u78 Z804 78) 79)⟩,⟨(R u21 Z1140 21),Z2341,Z3569,(R u21 Z1140 21)⟩⟩,⟨⟨Z149,(R Z1525 u14 14),Z2654,Z3881⟩,⟨Z521,(R u100 Z1801 100),(R u121 Z2940 121),Z521⟩,⟨Z900,(R u121 Z2093 121),(R u124 Z3307 124),Z900⟩,⟨Z1191,Z2372,Z3632,Z1191⟩⟩,⟨⟨(R u100 Z185 100),Z1548,Z2813,Z3938⟩,⟨(R Z613 u108 108),(R u37 Z1906 37),Z3105,(R Z613 u108 108)⟩,⟨(R (R Z983 u81 81) u91 91),(R (R Z2167 u108 108) u122 122),Z3337,(R (R Z983 u81 81) u91 91)⟩,⟨Z1228,(R u79 Z2412 79),Z3715,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1339 u122 122),(R (R Z2461 u44 44) u64 64),Z3787⟩,⟨(R u65 Z450 65),(R (R Z1631 u28 28) u64 64),Z2869,Z4077⟩,⟨(R u79 Z761 79),(R u101 Z1986 101),Z3198,(R u79 Z761 79)⟩,⟨Z1076,(R u101 Z2304 101),Z3514,Z1076⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1490 85),Z2594,Z3854⟩,⟨Z495,(R u114 Z1757 114),(R Z2911 u116 116),Z495⟩,⟨(R u79 Z808 79),(R u100 Z2048 100),Z3260,(R u79 Z808 79)⟩,⟨(R u85 Z1159 85),Z2356,Z3608,(R u85 Z1159 85)⟩⟩,⟨⟨(R Z164 u36 36),Z1533,(R (R Z2778 u50 50) u53 53),Z3885⟩,⟨(R u79 Z543 79),(R u100 Z1848 100),(R u121 Z2944 121),(R u79 Z543 79)⟩,⟨(R u114 Z925 114),(R u121 Z2106 121),Z3317,(R u114 Z925 114)⟩,⟨Z1200,Z2376,Z3651,Z1200⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z1574 u15 15) u27 27),Z2824,Z4032⟩,⟨(R Z617 u108 108),(R u37 Z1913 37),(R u57 Z3117 57),(R Z617 u108 108)⟩,⟨(R Z1011 u28 28),Z2188,Z3412,(R Z1011 u28 28)⟩,⟨(R (R Z1256 u17 17) u27 27),(R u79 Z2418 79),Z3721,(R (R Z1256 u17 17) u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 Z1433 124),(R Z2483 u108 108),Z3810⟩,⟨Z463,Z1655,(R Z2880 u64 64),Z4123⟩,⟨(R u79 Z773 79),(R u101 Z1996 101),(R Z3207 u122 122),(R u79 Z773 79)⟩,⟨(R u85 Z1104 85),(R u101 Z2317 101),Z3521,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1501,(R Z2619 u59 59),Z3873⟩,⟨Z499,Z1784,(R u57 Z2927 57),Z499⟩,⟨(R u79 Z812 79),(R u100 Z2055 100),Z3294,(R u79 Z812 79)⟩,⟨(R u85 Z1169 85),(R u78 Z2362 78),Z3613,(R u85 Z1169 85)⟩⟩,⟨⟨(R u100 Z176 100),Z1539,Z2794,Z3908⟩,⟨Z565,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u124 (R u121 Z3028 121) 124),Z565⟩,⟨Z936,(R (R Z2138 u44 44) u58 58),Z3322,Z936⟩,⟨Z1214,Z2387,Z3666,Z1214⟩⟩,⟨⟨(R u79 Z334 79),(R u79 Z1587 79),Z2841,(R (R Z4050 u27 27) u91 91)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1936 101),(R u121 Z3138 121),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1017,(R (R Z2195 u44 44) u59 59),Z3432,Z1017⟩,⟨(R (R Z1282 u81 81) u91 91),Z2425,Z3746,(R (R Z1282 u81 81) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1314 u28 28) u58 58),Z2435,Z3760⟩,⟨Z403,(R Z1601 u91 91),(R Z2853 u117 117),(R (R Z4061 u27 27) u91 91)⟩,⟨(R u78 Z718 78),Z1958,Z3158,(R u78 Z718 78)⟩,⟨(R Z1039 u116 116),(R Z2219 u108 108),Z3439,(R Z1039 u116 116)⟩⟩,⟨⟨(R u65 Z71 65),(R u124 Z1440 124),(R u121 (R u114 Z2516 114) 121),Z3826⟩,⟨Z479,(R (R (R Z1735 u33 33) u36 36) u50 50),Z2887,Z479⟩,⟨Z795,Z2019,(R (R Z3233 u59 59) u64 64),Z795⟩,⟨(R u85 Z1110 85),Z2332,Z3563,(R u85 Z1110 85)⟩⟩,⟨⟨Z139,Z1515,(R Z2643 u116 116),Z3878⟩,⟨Z505,(R u100 Z1798 100),(R u121 Z2937 121),Z505⟩,⟨Z883,(R u57 Z2074 57),(R u124 Z3302 124),Z883⟩,⟨Z1187,Z2369,Z3618,Z1187⟩⟩,⟨⟨(R u100 Z182 100),Z1544,Z2806,Z3925⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1891 101),(R u124 (R (R Z3101 u108 108) u122 122) 124),(R (R Z590 u28 28) u44 44)⟩,⟨Z968,Z2152,Z3328,Z968⟩,⟨Z1220,(R Z2408 u15 15),Z3708,Z1220⟩⟩⟩,⟨⟨⟨Z35,(R Z1336 u122 122),(R (R Z2456 u44 44) u64 64),Z3764⟩,⟨(R u65 Z434 65),(R (R Z1628 u28 28) u64 64),Z2859,Z4069⟩,⟨(R u78 Z722 78),(R u37 Z1969 37),(R (R Z3181 u58 58) u64 64),(R u78 Z722 78)⟩,⟨(R u85 Z1060 85),(R u37 Z2281 37),Z3509,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1475 85),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3830⟩,⟨Z489,(R u100 Z1753 100),(R Z2907 u116 116),Z489⟩,⟨(R u79 (R u78 Z805 78) 79),(R u100 Z2042 100),Z3240,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u21 Z1144 21),Z2343,Z3570,(R u21 Z1144 21)⟩⟩,⟨⟨Z152,Z1527,Z2753,Z3882⟩,⟨(R (R Z533 u15 15) u27 27),Z1810,(R u121 Z2941 121),(R (R Z533 u15 15) u27 27)⟩,⟨(R u114 Z922 114),(R u121 Z2096 121),(R u124 Z3308 124),(R u114 Z922 114)⟩,⟨Z1193,(R u78 Z2373 78),Z3639,Z1193⟩⟩,⟨⟨(R u100 Z186 100),Z1553,Z2814,Z3939⟩,⟨(R Z614 u108 108),(R u37 Z1907 37),(R u57 Z3106 57),(R Z614 u108 108)⟩,⟨(R (R Z988 u81 81) u91 91),(R Z2168 u122 122),Z3339,(R (R Z988 u81 81) u91 91)⟩,⟨Z1235,(R u79 Z2415 79),Z3716,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1340 u122 122),Z2464,Z3789⟩,⟨Z455,(R (R Z1632 u28 28) u64 64),Z2871,Z4115⟩,⟨(R u79 Z766 79),(R u101 Z1987 101),Z3199,(R u79 Z766 79)⟩,⟨(R u21 Z1081 21),(R u101 Z2311 101),Z3515,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1493 85),Z2606,Z3861⟩,⟨(R u78 Z496 78),(R u114 Z1758 114),(R u57 Z2923 57),(R u78 Z496 78)⟩,⟨(R u79 Z809 79),(R u100 Z2049 100),Z3263,(R u79 Z809 79)⟩,⟨(R u85 Z1166 85),Z2358,Z3610,(R u85 Z1166 85)⟩⟩,⟨⟨Z172,(R u78 Z1536 78),(R u114 Z2790 114),Z3886⟩,⟨(R u79 Z545 79),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R u121 Z2945 121) u122 122),(R u79 Z545 79)⟩,⟨(R u114 Z927 114),(R u121 Z2109 121),Z3318,(R u114 Z927 114)⟩,⟨Z1201,Z2382,Z3661,Z1201⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z1579 u15 15) u27 27),(R Z2829 u53 53),(R (R Z4034 u27 27) u91 91)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u101 Z1932 101),(R u57 Z3118 57),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R Z1013 u28 28),(R (R Z2191 u44 44) u59 59),Z3424,(R Z1013 u28 28)⟩,⟨(R u121 Z1268 121),Z2420,Z3722,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 Z1435 124),(R Z2484 u108 108),Z3816⟩,⟨Z469,Z1656,(R Z2881 u64 64),Z4129⟩,⟨(R u79 Z774 79),(R u101 Z1998 101),(R Z3209 u122 122),(R u79 Z774 79)⟩,⟨(R u85 Z1106 85),(R u101 Z2320 101),Z3522,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1504,Z2636,Z3874⟩,⟨Z500,Z1785,(R u57 Z2928 57),Z500⟩,⟨(R u79 Z813 79),(R u100 Z2056 100),(R u124 Z3295 124),(R u79 Z813 79)⟩,⟨(R u85 Z1170 85),(R u78 Z2365 78),Z3614,(R u85 Z1170 85)⟩⟩,⟨⟨(R u100 Z177 100),(R u78 Z1540 78),(R u114 Z2796 114),Z3909⟩,⟨Z566,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u121 Z3037 121),Z566⟩,⟨Z943,(R (R Z2140 u44 44) u58 58),Z3323,Z943⟩,⟨Z1215,Z2388,Z3668,Z1215⟩⟩,⟨⟨(R u79 Z335 79),Z1588,Z2842,(R (R Z4054 u27 27) u91 91)⟩,⟨(R u78 Z650 78),(R u101 Z1937 101),(R u121 Z3143 121),(R u78 Z650 78)⟩,⟨Z1020,Z2207,Z3433,Z1020⟩,⟨Z1288,(R u79 Z2426 79),Z3752,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1317,Z2437,Z3761⟩,⟨Z404,Z1606,(R Z2855 u117 117),(R (R Z4063 u27 27) u91 91)⟩,⟨(R u78 Z719 78),(R u37 Z1959 37),Z3178,(R u78 Z719 78)⟩,⟨(R Z1041 u116 116),(R Z2220 u108 108),Z3447,(R Z1041 u116 116)⟩⟩,⟨⟨Z87,(R Z1441 u91 91),(R u114 Z2586 114),Z3827⟩,⟨(R Z481 u14 14),(R u100 Z1749 100),Z2894,(R Z481 u14 14)⟩,⟨Z796,Z2025,(R (R Z3234 u59 59) u64 64),Z796⟩,⟨(R u85 Z1111 85),Z2335,Z3564,(R u85 Z1111 85)⟩⟩,⟨⟨Z141,Z1518,(R Z2644 u116 116),Z3879⟩,⟨Z512,(R u100 Z1799 100),(R u121 Z2938 121),Z512⟩,⟨Z894,(R u57 Z2076 57),(R u124 Z3303 124),Z894⟩,⟨Z1189,(R u78 Z2370 78),Z3619,Z1189⟩⟩,⟨⟨(R u100 Z183 100),(R u78 Z1545 78),Z2811,Z3931⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1895 101),(R u124 (R (R (R Z3102 u108 108) u116 116) u122 122) 124),(R (R Z591 u28 28) u44 44)⟩,⟨Z969,(R (R Z2164 u108 108) u122 122),Z3331,Z969⟩,⟨Z1222,Z2409,Z3710,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1337 u122 122),(R (R Z2458 u44 44) u64 64),Z3784⟩,⟨(R u65 Z440 65),(R (R Z1629 u28 28) u64 64),Z2862,Z4070⟩,⟨(R u78 Z723 78),(R u37 Z1970 37),(R (R Z3184 u58 58) u64 64),(R u78 Z723 78)⟩,⟨(R u85 Z1066 85),(R u37 Z2287 37),Z3510,(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1481 85),(R (R u114 Z2592 114) u122 122),Z3832⟩,⟨(R u78 Z491 78),(R u114 (R u100 Z1754 100) 114),(R Z2908 u116 116),(R u78 Z491 78)⟩,⟨(R u79 (R u78 Z806 78) 79),(R u100 Z2043 100),Z3258,(R u79 (R u78 Z806 78) 79)⟩,⟨(R u85 Z1156 85),Z2346,Z3598,(R u85 Z1156 85)⟩⟩,⟨⟨Z155,(R u78 Z1529 78),Z2767,Z3883⟩,⟨(R (R Z538 u15 15) u27 27),Z1811,(R u121 Z2942 121),(R (R Z538 u15 15) u27 27)⟩,⟨Z923,(R u121 Z2100 121),(R u124 Z3309 124),Z923⟩,⟨Z1197,(R u78 Z2374 78),Z3645,Z1197⟩⟩,⟨⟨(R u100 Z187 100),Z1557,Z2815,(R (R Z4018 u27 27) u91 91)⟩,⟨(R Z615 u108 108),(R u37 Z1910 37),(R u57 Z3111 57),(R Z615 u108 108)⟩,⟨Z989,(R (R Z2169 u108 108) u122 122),Z3341,Z989⟩,⟨(R u57 Z1242 57),Z2416,Z3718,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1431,Z2475,Z3791⟩,⟨Z459,Z1650,Z2875,Z4117⟩,⟨(R u79 Z771 79),(R u101 Z1988 101),(R Z3205 u122 122),(R u79 Z771 79)⟩,⟨(R u21 Z1085 21),(R u101 Z2313 101),Z3517,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1496,(R Z2615 u59 59),Z3866⟩,⟨(R u78 Z497 78),Z1765,(R u57 Z2924 57),(R u78 Z497 78)⟩,⟨(R u79 Z810 79),(R u100 Z2050 100),(R u124 Z3291 124),(R u79 Z810 79)⟩,⟨(R u85 Z1167 85),(R u78 Z2359 78),Z3611,(R u85 Z1167 85)⟩⟩,⟨⟨(R u100 Z174 100),Z1537,(R u114 Z2791 114),Z3895⟩,⟨(R u79 Z551 79),(R (R u100 Z1866 100) u108 108),(R u124 (R u121 Z3026 121) 124),(R u79 Z551 79)⟩,⟨(R u114 Z929 114),(R Z2112 u97 97),Z3319,(R u114 Z929 114)⟩,⟨Z1202,Z2383,Z3663,Z1202⟩⟩,⟨⟨(R u79 Z331 79),(R u79 Z1582 79),Z2838,Z4039⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 Z1933 101),(R u121 Z3132 121),(R u79 (R u78 Z645 78) 79)⟩,⟨(R Z1014 u28 28),(R (R Z2193 u44 44) u59 59),Z3427,(R Z1014 u28 28)⟩,⟨(R u121 Z1271 121),(R u79 Z2421 79),Z3724,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 Z1436 124),(R Z2486 u108 108),Z3818⟩,⟨Z473,Z1657,(R Z2883 u64 64),Z4137⟩,⟨(R u79 Z775 79),(R u101 Z2000 101),(R Z3210 u122 122),(R u79 Z775 79)⟩,⟨(R u85 Z1107 85),Z2325,Z3524,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1507,Z2639,Z3875⟩,⟨(R u78 Z502 78),(R (R Z1788 u33 33) u36 36),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u78 Z502 78)⟩,⟨(R u78 Z814 78),Z2064,(R u124 Z3296 124),(R u78 Z814 78)⟩,⟨(R u85 Z1171 85),Z2366,Z3615,(R u85 Z1171 85)⟩⟩,⟨⟨Z178,Z1541,(R u114 Z2797 114),Z3911⟩,⟨Z567,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u121 Z3039 121),Z567⟩,⟨Z946,(R (R Z2141 u44 44) u58 58),Z3325,Z946⟩,⟨Z1216,Z2390,Z3670,Z1216⟩⟩,⟨⟨(R u79 Z343 79),(R u79 Z1589 79),Z2849,(R (R Z4055 u27 27) u91 91)⟩,⟨(R u78 Z651 78),(R u101 Z1938 101),(R u121 Z3144 121),(R u78 Z651 78)⟩,⟨Z1023,Z2214,Z3434,Z1023⟩,⟨(R (R Z1310 u28 28) u58 58),(R u79 Z2427 79),Z3756,(R (R Z1310 u28 28) u58 58)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
