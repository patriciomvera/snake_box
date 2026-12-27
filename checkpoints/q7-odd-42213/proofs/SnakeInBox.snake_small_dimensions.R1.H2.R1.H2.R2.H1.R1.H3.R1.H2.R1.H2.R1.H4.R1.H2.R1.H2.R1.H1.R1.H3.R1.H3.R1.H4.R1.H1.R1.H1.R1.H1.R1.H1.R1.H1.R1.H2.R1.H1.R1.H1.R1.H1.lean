import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2742961 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109961632350236) (lf 57349) (lf 57349)) (lf 22542605918217) (lf 3984911095072614285324) (lf 62129722662989)) (node (node (lf 110511187370117) (lf 136354743648356) (lf 110511187370117) (lf 110511187370117)) (lf 62125695672361) (lf 132506252353681) (lf 9445818464106941382832)) (node (lf 100615582834835) (lf 136901614297241) (lf 16980386013) (lf 141304358985967)) (node (lf 2214830105) (lf 125907840344261) (lf 15504023779) (lf 3293509))) (node (node (node (lf 11074117765) (lf 126455112319016) (lf 11074117765) (lf 11074117765)) (lf 483373) (lf 6375989319) (lf 139104127590605)) (node (lf 113809185431687) (lf 1080961228892078224) (lf 1720516) (lf 2039929)) (node (lf 17593863946260) (lf 12819341499) (lf 6510338135) (lf 141304224751857)) (node (lf 1351717) (lf 56630687883271) (lf 1062977070777794724) (lf 3178845))) (node (node (node (lf 11208351879) (lf 138550679928886) (lf 11208351879) (lf 11208351879)) (lf 12685025453) (lf 8781650092566125265038) (lf 13503584176538181550126)) (node (lf 3422740499) (lf 32988906012708) (lf 999917328870719638) (lf 16980598971)) (node (lf 102814874558611) (lf 11658617006051033448476) (lf 140202699612375) (lf 3350935)) (node (lf 125905424130181) (lf 1035945575865442438) (lf 1071984270166999238) (lf 3342703))) (node (node (node (lf 22541666230281) (lf 136352864600136) (lf 22541666230281) (lf 22541666230281)) (lf 7449600047) (lf 101553901350691461298487312) (lf 62129856716849)) (node (lf 1677910035) (lf 30239925518358) (lf 1810525) (lf 141304224522429)) (node (lf 103914654638235) (lf 69823216705591) (lf 53332488618016) (lf 3260715)) (node (lf 10847144907794660253702) (lf 1044945627757707400) (lf 132506789388489) (lf 138548129792016)))) (node (node (node (node (lf 1204357) (lf 126454307012636) (lf 1204357) (lf 1204357)) (lf 22542538801160) (lf 14027432077) (lf 62129722466349)) (node (node (lf 110512261243017) (lf 136354877866086) (lf 110512261243017) (lf 110512261243017)) (lf 11216124826914795126800) (lf 6107619411) (lf 1007667)) (node (lf 118209782161559) (lf 136901614182553) (lf 139103322218653) (lf 140204578824415)) (node (lf 6509830161) (lf 125907571875973) (lf 59930162274341) (lf 3293511))) (node (node (node (lf 1105927) (lf 100067638165556) (lf 1105927) (lf 1105927)) (lf 1532077) (lf 7449731087) (lf 1135039063399170220)) (node (lf 44533509529617) (lf 3557187603) (lf 52232641470487) (lf 17181909176)) (node (lf 88520954929289) (lf 16845889723) (lf 69825364451415) (lf 1157564759124410592)) (node (lf 55528894308389) (lf 118211393167559) (lf 61029808136231) (lf 3162467))) (node (node (node (lf 13356032135) (lf 1835104) (lf 13356032135) (lf 13356032135)) (lf 15906218149) (lf 62128917192783) (lf 140203907735759)) (node (lf 14161207443) (lf 101716973740197) (lf 8255152219) (lf 1144052860663316666)) (node (lf 119859250946194) (lf 103916399665309) (lf 1144037465621479630) (lf 3277077)) (node (lf 810742502202318980) (lf 44535120437257) (lf 1071983720075411622) (lf 83572547584016))) (node (node (node (lf 79790579942186610048679940) (lf 125358687682646) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879702671) (lf 132506252353743) (lf 508967238280806448)) (node (lf 3691192343) (lf 101717107859607) (lf 68725987057741) (lf 1153060609606779068)) (node (lf 846764701413228684) (lf 8523341879) (lf 141302345490593) (lf 3211569)) (node (lf 127005338443943) (lf 181425459019852) (lf 128108474212521) (lf 1245208)))) (node (node (node (node (lf 1409359877) (lf 139648446742556) (lf 1409359877) (lf 1409359877)) (lf 101716168335497) (lf 15906611405) (lf 13429788193594314162220)) (node (node (lf 24740957888517) (lf 138554572243056) (lf 24740957888517) (lf 24740957888517)) (lf 97318390276241) (lf 1794259) (lf 67076786634802)) (node (lf 963853893275631750) (lf 1116994424628641944) (lf 139103053652125) (lf 1153061708313116862)) (node (lf 53328528744465) (lf 1026932878649892996) (lf 59380406452260) (lf 3244363))) (node (node (node (lf 2617434119) (lf 126455917625396) (lf 2617434119) (lf 2617434119)) (lf 3288703013) (lf 16040730831) (lf 62129856897103)) (node (lf 7674638247921714299016) (lf 12550840499) (lf 47834259308566) (lf 8523849851)) (node (lf 87971199107208) (lf 1548349) (lf 6376054863) (lf 3162371)) (node (lf 55528894275589) (lf 118210990497927) (lf 60480052314150) (lf 3178861))) (node (node (node (lf 40133315338247) (lf 2031736) (lf 40133315338247) (lf 40133315338247)) (lf 1433647) (lf 62128917192781) (lf 140203773452463)) (node (lf 29139004465171) (lf 101167217918116) (lf 14832853203) (lf 68727664902236)) (node (lf 51129237069845) (lf 139100905971885) (lf 53332690051153) (lf 3162407)) (node (lf 30239724216359) (lf 43985364615176) (lf 128108608659625) (lf 100065222246416))) (node (node (node (lf 110510650499207) (lf 139652339056726) (lf 110510650499207) (lf 110510650499207)) (lf 16040452263) (lf 132505178579145) (lf 141303419363537)) (node (lf 47832447000599) (lf 828762948696850582) (lf 12839366271999406604316) (lf 69827243663455)) (node (lf 990895282853224588) (lf 105015844192430) (lf 1013431976714698912) (lf 3244349)) (node (lf 127005875364007) (lf 14631420108) (lf 136904835670185) (lf 125354526933016)))) (node (node (node (node (lf 4630683653) (lf 109962437656616) (lf 4630683653) (lf 4630683653)) (lf 8560118005452542083208) (lf 1695823) (lf 132507057823917)) (node (node (lf 112710479126669) (lf 139654889193596) (lf 112710479126669) (lf 112710479126669)) (lf 797232803100295312) (lf 14698569875) (lf 1859795)) (node (lf 1253401) (lf 4094124083) (lf 69825498701915) (lf 141304359002337)) (node (lf 123705863905425) (lf 56630687899719) (lf 1062977070778040516) (lf 3178833))) (node (node (node (lf 10134560903) (lf 123157516910646) (lf 10134560903) (lf 10134560903)) (lf 7315234853) (lf 13893165199) (lf 69826438291535)) (node (lf 1204243) (lf 837769598330101906) (lf 122060220809414) (lf 8523833403)) (node (lf 101165808427144) (lf 33538661785629) (lf 140202833862875) (lf 3252619)) (node (lf 99517413531813) (lf 127007486173319) (lf 128108608413863) (lf 3244399))) (node (node (node (lf 40133315338245) (lf 123158724870216) (lf 40133315338245) (lf 40133315338245)) (lf 4228243495) (lf 62127843385361) (lf 1080995317645164718)) (node (lf 29139004465157) (lf 30239992635415) (lf 14967070875) (lf 141304224768221)) (node (lf 51131384602653) (lf 1135011022429913260) (lf 436900847076114464) (lf 3326247)) (node (lf 56627600613383) (lf 128106595131529) (lf 136904835915977) (lf 123154966773776))) (node (node (node (lf 84122371432581) (lf 136354475212896) (lf 84122371432581) (lf 84122371432581)) (lf 1450033) (lf 132505178579089) (lf 9445818464107210014928)) (node (lf 3691175943) (lf 101717107974297) (lf 123709890977949) (lf 69827176546398)) (node (lf 4228079639) (lf 55530236715013) (lf 1153045214430625952) (lf 3350935)) (node (lf 1035927981531660455) (lf 7315529805) (lf 9150666052579047833768) (lf 138548666662936))))) (node (node (node (node (node (lf 155655) (lf 117658213859356) (lf 155655) (lf 155655)) (lf 26940786663433) (lf 14027432133) (lf 62129722662957)) (node (node (lf 110512261111941) (lf 138553766936676) (lf 110512261111941) (lf 110512261111941)) (lf 62125695672337) (lf 8855446076609906966728) (lf 9445818463007429755056)) (node (lf 118207768879251) (lf 101716973658265) (lf 15101304989) (lf 141304358887647)) (node (lf 6509830173) (lf 112713432342661) (lf 15436906723) (lf 3342661))) (node (node (node (lf 13221601413) (lf 131952670539816) (lf 13221601413) (lf 13221601413)) (lf 483375) (lf 7449731143) (lf 139104127590573)) (node (lf 95667176464518) (lf 1466419) (lf 14765670596) (lf 141303956185273)) (node (lf 13745371906056) (lf 12685107379) (lf 69825498701903) (lf 141304224751841)) (node (lf 29140078370853) (lf 12027664488512367419398) (lf 1892455) (lf 3277149))) (node (node (node (lf 13355835527) (lf 139650191573046) (lf 13355835527) (lf 13355835527)) (lf 15906250925) (lf 1712209) (lf 140203907735783)) (node (lf 3025491222364862709779) (lf 32988906012692) (lf 1794139) (lf 17114816731)) (node (lf 120407060603027) (lf 11658900734477227950124) (lf 140202699579599) (lf 3178761)) (node (lf 125906229502117) (lf 1646665) (lf 1071984270166999206) (lf 3252619))) (node (node (node (lf 40133852274697) (lf 138551887888456) (lf 40133852274697) (lf 40133852274697)) (lf 4058562945784431820814) (lf 123709085573321) (lf 62129722499121)) (node (lf 30238247673875) (lf 34088551759894) (lf 68725987057755) (lf 139104127525053)) (node (lf 121508719730843) (lf 8523341883) (lf 141302345490653) (lf 3309867)) (node (lf 10847144912193109417990) (lf 1044949476249747592) (lf 132506789388457) (lf 139647641436176)))) (node (node (node (node (lf 1204359) (lf 131951865233436) (lf 1204359) (lf 1204359)) (lf 26391030841352) (lf 14832738501) (lf 68726792429645)) (node (node (lf 6198790635083801870468) (lf 138553901154406) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318524493969) (lf 5839151123) (lf 811091)) (node (lf 118209782145171) (lf 833265998702641304) (lf 16980353229) (lf 1153061709118554334)) (node (lf 18143888220177) (lf 15369609413) (lf 59380406698052) (lf 3342663))) (node (node (node (lf 1543577607) (lf 1474612) (lf 1543577607) (lf 1543577607)) (lf 1532079) (lf 4058707078566841466894) (lf 1135037413527748780)) (node (lf 97317584773257) (lf 3959873587) (lf 47834326425623) (lf 16712007864)) (node (lf 101715631349911) (lf 12550824091) (lf 6376087639) (lf 1157564759124345056)) (node (lf 55528088969221) (lf 127007486189767) (lf 60480052543558) (lf 3195235))) (node (node (node (lf 7305658333200028598407) (lf 1867876) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992653) (lf 53331750395977) (lf 140203907735727)) (node (lf 945853788618670227) (lf 103916265447589) (lf 6376087635) (lf 2072701)) (node (lf 1286173) (lf 139100906021045) (lf 1144037465621446862) (lf 3178789)) (node (lf 1026915284316102788) (lf 43985364631620) (lf 132506789404901) (lf 85771570872336))) (node (node (node (lf 79791760605864921497911300) (lf 126458199326806) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040468655) (lf 123709085573265) (lf 62129789599792)) (node (lf 5838675991) (lf 105015642742935) (lf 53332555702301) (lf 1139548160517701820)) (node (lf 990879889489084556) (lf 8523341871) (lf 123709890896033) (lf 3326257)) (node (lf 100616656707719) (lf 1695949) (lf 136905372803273) (lf 109961363914776)))) (node (node (node (node (lf 2483101701) (lf 98967321215016) (lf 2483101701) (lf 2483101701)) (lf 6789194545579406164104) (lf 14832738445) (lf 13429788191944442740780)) (node (node (lf 86321394720901) (lf 139654083887216) (lf 86321394720901) (lf 86321394720901)) (lf 132503030833321) (lf 1728659) (lf 2056419)) (node (lf 963870386017198226) (lf 1116994424494424216) (lf 9298167940976811278492) (lf 1148555359906676926)) (node (lf 88521223381137) (lf 1630279) (lf 130307766132933) (lf 3260747))) (node (node (node (lf 4764917767) (lf 1490998) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 14027448463) (lf 62129856897071)) (node (lf 7674638256168252850316) (lf 12148170899) (lf 51682885550102) (lf 8389615707)) (node (lf 101165808427158) (lf 33539064504349) (lf 8523604055) (lf 3187075)) (node (lf 10773132750418941878276) (lf 127007083520135) (lf 128108608643271) (lf 3195245))) (node (node (node (lf 22541666164743) (lf 2064508) (lf 22541666164743) (lf 22541666164743)) (lf 3288719399) (lf 53331750395921) (lf 131407143362735)) (node (lf 15944596496389) (lf 103366241173668) (lf 16846135515) (lf 68727664902204)) (node (lf 18143888187405) (lf 139100905971869) (lf 53332689952801) (lf 3211559)) (node (lf 56628003282983) (lf 114912455614661) (lf 136905372803303) (lf 1179664))) (node (node (node (lf 92919001325703) (lf 125359358771296) (lf 92919001325703) (lf 92919001325703)) (lf 16040583343) (lf 114912724066449) (lf 141303419347177)) (node (lf 3691175955) (lf 855785096552431766) (lf 12839492372788972978204) (lf 69827243663423)) (node (lf 4228128791) (lf 139650796044462) (lf 1153045214564941984) (lf 3277117)) (node (lf 127005338427527) (lf 1679437) (lf 9150666052579048063144) (lf 126454038577176)))) (node (node (node (node (lf 4630814725) (lf 117659019165736) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034123400) (lf 5436465223) (lf 139104396091597)) (node (lf 112710479093893) (lf 1080961229026328744) (lf 14832787653) (lf 1859763)) (node (lf 18143619768341) (lf 8254890043) (lf 6510338139) (lf 141304358969585)) (node (lf 88521156264080) (lf 47833655336967) (lf 1062977070778040484) (lf 3211601))) (node (node (node (lf 11208302727) (lf 125356540198966) (lf 11208302727) (lf 11208302727)) (lf 7315365933) (lf 16040845519) (lf 69826438291503)) (node (lf 1543675923) (lf 1482805) (lf 122060220809366) (lf 8255135803)) (node (lf 1946378259) (lf 68723570810925) (lf 123710025162959) (lf 3260675)) (node (lf 125905692598437) (lf 127008023044231) (lf 131407143526567) (lf 3260783))) (node (node (node (lf 22541666164741) (lf 125357748158536) (lf 22541666164741) (lf 22541666164741)) (lf 3154436111) (lf 62128917192721) (lf 1144046262788145326)) (node (lf 10182728842672787832836) (lf 34638307581975) (lf 14698569883) (lf 139105067180253)) (node (lf 51129237020685) (lf 1135011022429847708) (lf 53332622934048) (lf 3162411)) (node (lf 56628540203047) (lf 1044949476249747652) (lf 136904835915945) (lf 125353990062096))) (node (node (node (lf 92918464454789) (lf 138553498501216) (lf 92918464454789) (lf 92918464454789)) (lf 26941189333009) (lf 132506252353737) (lf 9445818464107210014896)) (node (lf 5838659591) (lf 136901614297269) (lf 16980353243) (lf 69827176546366)) (node (lf 6375858199) (lf 1459208065542299652) (lf 1859683) (lf 3178821)) (node (lf 1035923583082487942) (lf 6241755205) (lf 9150666052578913616040) (lf 139648178307096))))) (node (node (node (node (node (lf 141838207991812) (lf 123155772080156) (lf 141838207991812) (lf 141838207991812)) (lf 26940786647049) (lf 14832771277) (lf 68727060930637)) (node (node (lf 92919001391241) (lf 139653278580836) (lf 92919001391241) (lf 92919001391241)) (lf 62125695639569) (lf 8855446076609906966672) (lf 1007715)) (node (lf 100615582834823) (lf 136901614280873) (lf 139103322218701) (lf 141304358887615)) (node (lf 2214797329) (lf 15369576645) (lf 1876069) (lf 3211591))) (node (node (node (lf 13221798021) (lf 136350717116456) (lf 13221798021) (lf 13221798021)) (lf 163831125229612) (lf 5302181903) (lf 130307497500845)) (node (lf 113261375774854) (lf 3691421747) (lf 1802436) (lf 17181909224)) (node (lf 17593863946248) (lf 12685107355) (lf 6510338127) (lf 141304224686305)) (node (lf 55528357437477) (lf 12027736546106405347334) (lf 61029808365639) (lf 3342685))) (node (node (node (lf 11208417415) (lf 1638472) (lf 11208417415) (lf 11208417415)) (lf 12684992677) (lf 53331750412361) (lf 132507192058063)) (node (lf 10403111059) (lf 29140413874196) (lf 6376104027) (lf 17114816699)) (node (lf 102265051635858) (lf 11658900734477227950108) (lf 1008928926708973774) (lf 3211529)) (node (lf 125905692565637) (lf 40136939708425) (lf 1044962122311188646) (lf 3187075))) (node (node (node (lf 40134926016521) (lf 139651399532616) (lf 40134926016521) (lf 40134926016521)) (lf 11879702695) (lf 132505178595529) (lf 62129789829200)) (node (lf 47830433718291) (lf 101717107957927) (lf 53332555816989) (lf 1153060609606910172)) (node (lf 121508719763613) (lf 4228309039) (lf 123710025212065) (lf 3326251)) (node (lf 100617059377319) (lf 1044949476249731208) (lf 136904835899593) (lf 85772107743256)))) (node (node (node (node (lf 9798992004) (lf 136349911810076) (lf 9798992004) (lf 9798992004)) (lf 26391030824968) (lf 15906480325) (lf 68726792429613)) (node (node (lf 7379454317793297612932) (lf 139653412798566) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 132503030849705) (lf 1522266157846519826) (lf 811059)) (node (lf 118209782145159) (lf 1116994424628740264) (lf 14832738461) (lf 1153061709118554302)) (node (lf 53328528777241) (lf 13758931077) (lf 59380406698020) (lf 3162443))) (node (node (node (lf 2617319431) (lf 109963242962996) (lf 2617319431) (lf 2617319431)) (lf 12483674284) (lf 14027448519) (lf 1957999)) (node (lf 6493974569610265067656) (lf 3691405331) (lf 51682885648454) (lf 140754200363192)) (node (lf 101715094462601) (lf 16845856923) (lf 8523604059) (lf 1157564758855909600)) (node (lf 29140078338053) (lf 113812943986823) (lf 60480052543526) (lf 3309923))) (node (node (node (lf 1122313) (lf 1884262) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 62127843418185) (lf 132507191861423)) (node (lf 15944596496403) (lf 846777897163571364) (lf 4501428942933745877018) (lf 68727732019293)) (node (lf 18143888236565) (lf 139100906021021) (lf 1144036915530088654) (lf 3227941)) (node (lf 1026919682631049348) (lf 40136872591368) (lf 136904835916005) (lf 92368640737296))) (node (node (node (lf 84122371432583) (lf 131955757547606) (lf 84122371432583) (lf 84122371432583)) (lf 12819226791) (lf 132505178595473) (lf 62129655382064)) (node (lf 30238247673863) (lf 855785096552530086) (lf 68725987057693) (lf 1153060608667254972)) (node (lf 990895282853224602) (lf 140200551866551) (lf 141302345474209) (lf 3178813)) (node (lf 127005875314855) (lf 1794253) (lf 136905372803241) (lf 117657945423896)))) (node (node (node (node (lf 4630585349) (lf 100066832859176) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034123428) (lf 15906480269) (lf 139104396091621)) (node (node (lf 95117487743109) (lf 138555109113976) (lf 95117487743109) (lf 95117487743109)) (lf 132503030833297) (lf 14698602707) (lf 2056403)) (node (lf 963870386017198214) (lf 1531963) (lf 1826911) (lf 141304359002361)) (node (lf 123705863938201) (lf 47834058006599) (lf 128108474179749) (lf 3293515))) (node (node (node (lf 4765048839) (lf 109963377180726) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 14966972615) (lf 69826572574799)) (node (lf 7674638256168252850312) (lf 12550856883) (lf 118211661586583) (lf 8389615675)) (node (lf 101165338640520) (lf 68723570860085) (lf 8523604047) (lf 3195139)) (node (lf 10773348923201055662084) (lf 127008023109831) (lf 131407277777095) (lf 3309933))) (node (node (node (lf 40133852209159) (lf 2080894) (lf 40133852209159) (lf 40133852209159)) (lf 4228259887) (lf 62128917192777) (lf 140203773255855)) (node (lf 29139004497941) (lf 103366442524836) (lf 14832853147) (lf 68727664771132)) (node (lf 33537319477269) (lf 139100905906333) (lf 53332555735073) (lf 3227943)) (node (lf 30239321546759) (lf 128106595147973) (lf 132506789404873) (lf 109960827043856))) (node (node (node (lf 110511187370119) (lf 126458870415456) (lf 110511187370119) (lf 110511187370119)) (lf 16040452239) (lf 132506252353741) (lf 132507057856689)) (node (lf 5838659603) (lf 855784546461073558) (lf 15101305051) (lf 69827243532351)) (node (lf 6375612439) (lf 1613893) (lf 9445746397716005126304) (lf 3309885)) (node (lf 127005875298439) (lf 5436448837) (lf 8855486620552901755048) (lf 131951596797976)))) (node (node (node (node (lf 11074084997) (lf 123156577386536) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034107016) (lf 6376005711) (lf 139104396091565)) (node (lf 918828891648401540) (lf 1080961229026328720) (lf 14765670596) (lf 1728691)) (node (lf 13745439023113) (lf 8254906427) (lf 53332690001999) (lf 141304358969569)) (node (lf 123156108116120) (lf 56629748359175) (lf 1044961022799544484) (lf 3293521))) (node (node (node (lf 13355786375) (lf 126456051843126) (lf 13355786375) (lf 13355786375)) (lf 3984766962290204639244) (lf 14966972559) (lf 13503521126143398363182)) (node (lf 3422724115) (lf 29140480991253) (lf 118211594469526) (lf 17114833147)) (node (lf 3959660571) (lf 68723570810909) (lf 140202833862871) (lf 3293443)) (node (lf 99517145063557) (lf 963883583378350214) (lf 127008828350631) (lf 3285391))) (node (node (node (lf 40133852209157) (lf 126457259802696) (lf 40133852209157) (lf 40133852209157)) (lf 7449468967) (lf 101553310987325458780586000) (lf 1974385)) (node (lf 10182836931262867980292) (lf 34088551858214) (lf 16846119067) (lf 139105067180221)) (node (lf 51131384569877) (lf 1564735) (lf 436900847076114464) (lf 3195179)) (node (lf 56628540137479) (lf 936859236700815496) (lf 128108608430249) (lf 126453501706256))) (node (node (node (lf 110510650499205) (lf 139653010145376) (lf 110510650499205) (lf 110510650499205)) (lf 62125695688745) (lf 123709085524113) (lf 8892402629997261095088)) (node (lf 5838921751) (lf 101717107875993) (lf 14832853149) (lf 69827176415294)) (node (lf 423372451980984342) (lf 1459221259950268420) (lf 6913040483) (lf 3195205)) (node (lf 1384489) (lf 7315497029) (lf 1941613) (lf 100066027552796))))) (node (node (node (node (node (lf 1106053) (lf 125354795368476) (lf 1106053) (lf 1106053)) (lf 26391030841380) (lf 15906513101) (lf 68727060930605)) (node (node (lf 110511187435657) (lf 131956831289446) (lf 110511187435657) (lf 110511187435657)) (lf 11215841098488869093392) (lf 1728595) (lf 1007699)) (node (lf 118207768879239) (lf 136901614280857) (lf 123709890863261) (lf 141304358756543)) (node (lf 6509830169) (lf 13490495621) (lf 59930162520101) (lf 3227975))) (node (node (node (lf 882795696314450053) (lf 139649252048936) (lf 882795696314450053) (lf 882795696314450053)) (lf 1433773) (lf 7449862223) (lf 1080994217999302828)) (node (lf 1187857) (lf 3959857203) (lf 1761367) (lf 140754200363192)) (node (lf 17593863929864) (lf 16845873339) (lf 8523620447) (lf 141303956250849)) (node (lf 29139809902597) (lf 12027736550504854511622) (lf 56631493189671) (lf 3318163))) (node (node (node (lf 13355901063) (lf 1753174) (lf 13355901063) (lf 13355901063)) (lf 11611185293) (lf 62127843434569) (lf 132507192058031)) (node (lf 12013723795) (lf 32988905898004) (lf 6241869907) (lf 16846119099)) (node (lf 119859250954395) (lf 11658900734477227884572) (lf 1144037465621479638) (lf 3178773)) (node (lf 125906229436549) (lf 44535120453641) (lf 1071984270166769830) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 123159664394326) (lf 40134926082057) (lf 40134926082057)) (lf 12819243183) (lf 114912858284177) (lf 62129789829168)) (node (lf 1677910023) (lf 105015777091735) (lf 68725718605853) (lf 1153060609606910140)) (node (lf 121508719730829) (lf 69823216672815) (lf 141302345490641) (lf 3178801)) (node (lf 96218610196615) (lf 745549) (lf 136904835899561) (lf 100065759117336)))) (node (node (node (node (lf 1089541) (lf 138548935098396) (lf 1089541) (lf 1089541)) (lf 101716705222823) (lf 13758931085) (lf 13429734148748914294828)) (node (node (lf 42333143965709) (lf 136355548954736) (lf 42333143965709) (lf 42333143965709)) (lf 132503030849681) (lf 1761491) (lf 679987)) (node (lf 819738705199775878) (lf 1116994424628740248) (lf 16980353181) (lf 1153061709118423230)) (node (lf 53328528777233) (lf 15369543813) (lf 55531914428452) (lf 3195211))) (node (node (node (lf 4764803079) (lf 123157382692916) (lf 4764803079) (lf 4764803079)) (lf 1417261) (lf 14966989007) (lf 69826572574823)) (node (lf 7674566190327676371080) (lf 12282405043) (lf 51682885648406) (lf 2056315)) (node (lf 828750302635278472) (lf 9224227824150620029082) (lf 69825364418639) (lf 1157563659344281824)) (node (lf 55528894341157) (lf 127008023060679) (lf 56631426072614) (lf 3342691))) (node (node (node (lf 13745036271623) (lf 1966192) (lf 13745036271623) (lf 13745036271623)) (lf 15906218125) (lf 44535388905489) (lf 140203773452495)) (node (lf 29138736029715) (lf 103366442524850) (lf 14967087323) (lf 68726792364093)) (node (lf 33537319477275) (lf 103915996946589) (lf 1843297) (lf 3309861)) (node (lf 1368103) (lf 43985364631560) (lf 128108608659657) (lf 98965710602256))) (node (node (node (lf 92918464454791) (lf 138552827412566) (lf 92918464454791) (lf 92918464454791)) (lf 11745419407) (lf 123709085556937) (lf 141303419363565)) (node (lf 47830433718279) (lf 855785096552530070) (lf 68725718491165) (lf 2089087)) (node (lf 990895282651873420) (lf 140200551833775) (lf 1153045214564942032) (lf 3195197)) (node (lf 127004935774343) (lf 1794255) (lf 132506789159081) (lf 123155503644696)))) (node (node (node (node (lf 2483200005) (lf 1376296) (lf 2483200005) (lf 2483200005)) (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 132507057823949)) (node (node (lf 95118293082253) (lf 139654620758136) (lf 95118293082253) (lf 95118293082253)) (lf 132503030800529) (lf 14430134419) (lf 2056371)) (node (lf 963870385950048390) (lf 4228358203) (lf 53332690034775) (lf 141304359002353)) (node (lf 123705863938193) (lf 56630151028807) (lf 130307497435301) (lf 3342667))) (node (node (node (lf 9597689991) (lf 117659958689846) (lf 9597689991) (lf 9597689991)) (lf 4094009381) (lf 16040714439) (lf 69826572574767)) (node (lf 7674638256168252833928) (lf 12282388627) (lf 122609976533143) (lf 8523833435)) (node (lf 828750302635278472) (lf 68723570860061) (lf 123710025195735) (lf 3227907)) (node (lf 10773348927599370608644) (lf 118211393151111) (lf 131407277777063) (lf 3211631))) (node (node (node (lf 40134925950983) (lf 117661166649416) (lf 40134925950983) (lf 40134925950983)) (lf 7449485359) (lf 53331750363153) (lf 1144046262788341966)) (node (lf 29138736029701) (lf 1499191) (lf 16846151899) (lf 68726725247036)) (node (lf 51129505521685) (lf 851282596235411612) (lf 53332622934096) (lf 3309863)) (node (lf 56628540153895) (lf 114912455614601) (lf 132506789404841) (lf 117657408552976))) (node (node (node (lf 110512261111943) (lf 131956428636256) (lf 110512261111943) (lf 110512261111943)) (lf 8781505959783715618958) (lf 123709085556881) (lf 141303419314353)) (node (lf 47832446984211) (lf 101717107974313) (lf 139103322218715) (lf 69826438225983)) (node (lf 6375858209) (lf 55530505183301) (lf 1153045214564843680) (lf 3326269)) (node (lf 819750800968704134) (lf 6241787981) (lf 9150634525732254580904) (lf 136349643374616)))) (node (node (node (node (lf 13221568645) (lf 125355600674856) (lf 13221568645) (lf 13221568645)) (lf 385069) (lf 7449747535) (lf 132507057627309)) (node (lf 918828892453707908) (lf 1080961229026295952) (lf 1802450) (lf 137454121795762)) (node (lf 18143619751945) (lf 4501284810151336230938) (lf 69825498701911) (lf 141304358904033)) (node (lf 123156108116112) (lf 56630687948871) (lf 1062975421309026468) (lf 3277139))) (node (node (node (lf 10134610055) (lf 131953610063926) (lf 10134610055) (lf 10134610055)) (lf 11879686309) (lf 16040714383) (lf 13503584177088541343790)) (node (lf 5570207763) (lf 33538661720085) (lf 122060220711062) (lf 16980599003)) (node (lf 6107144219) (lf 68723570745373) (lf 140202833862863) (lf 3326211)) (node (lf 125906229469349) (lf 1035941177416278150) (lf 131407143297191) (lf 3309935))) (node (node (node (lf 40134925950981) (lf 131954818023496) (lf 40134925950981) (lf 40134925950981)) (lf 4228243471) (lf 101553901283135817486237712) (lf 62129856946257)) (node (lf 1237015) (lf 34088551858198) (lf 9224371956933029675162) (lf 141304224653533)) (node (lf 2213753419977885646860) (lf 4228341815) (lf 53332622835744) (lf 3244331)) (node (lf 10846928735012546469894) (lf 8560226109437932765320) (lf 136905372803301) (lf 136349106503696))) (node (node (node (lf 92919001325701) (lf 131956697071716) (lf 92919001325701) (lf 92919001325701)) (lf 62125695688721) (lf 132505178546321) (lf 9445818464107209818288)) (node (lf 47832446984199) (lf 136901614297257) (lf 15101305037) (lf 69826371108926)) (node (lf 1318945) (lf 13758963909) (lf 194620404039779) (lf 3227973)) (node (lf 26940786663461) (lf 7315628109) (lf 68727060930661) (lf 1277980))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfc244dc3990959 0x12442a2489d8a82 0xbba44fc49f091e 0x1ac437e48a1855e) (w 0x1bf2452c3691147 0x20400648a78d0e 0x103c04e48a980ea 0x22ae29084b2813b)) (q (w 0xb82456c5430971 0x12ca457c5af0d1a 0x149c45248b18732 0x22d6274855a9167) (w 0x8941b381d105b9 0x1ce43a5875f036a 0x1439887370e66 0x22e634d85c2916f))) (q (q (w 0x2c245dc62f0df5 0x22f61f8809f0142 0x127a45fc6950e15 0xc940a448c18922) (w 0xb7a461c16b02e2 0x231e37e88c58d12 0x127a464c68f095d 0x233637288cb8d2a)) (q (w 0x3f4467c2a505bd 0x234e35e86e491a3 0x128246ac6b10da9 0x236634a88d7870e) (w 0x205a455c0eb1155 0x237642888db8612 0x214c46fc7231091 0x238e181881691c3)))) (q (q (q (w 0x214a472c57d0b55 0x23a642a88e78e2a 0x234a475c8dd0d59 0x2154427884b0c2a) (w 0x1f1c3c748ed90a6 0x23c635e86e891df 0x2144479c5d90d55 0x1ba247ac84d108a)) (q (w 0x23de38c86bd06a2 0x12a47cc7150d49 0x23a442848fb8762 0x21442f3884a91fb) (w 0x17a442548ff902e 0x1662480c817108a 0xbf441949038bd2 0x241e3f48905902e))) (q (q (w 0x1fa2484c3af0979 0x1a1c37c490b91ba 0x1fa2487c4ad121b 0xdfc24e491191c6) (w 0x245635e86e69227 0xb7248bc71911e1 0x129212dc25f04b6 0xa94162425f86fe)) (q (w 0x13842fe86ea9233 0x24762f886aa9237 0x20aa48fc6150dd9 0x1e9c3ca48e391c6) (w 0x248611283e90ec6 0xb3a491c64b0459 0x10a448749258566 0xec40064425884a))))) (q (q (q (q (w 0x8943a087648853 0x249e247849e8ecb 0x1ba2494c68d0b1d 0x1874116492b86a6) (w 0x24be287849e925b 0x13f4498c50d07e1 0x204c17e88289267 0xc0c17c88149027)) (q (w 0x100c1f148139026 0x8fc116481587c2 0xdfc28684a49053 0x24de28f855e926b) (w 0xb3a49cc1ed0b8d 0xdb4116493b86a6 0x24fe38a86a6927b 0x1bb24a0c1951091))) (q (q (w 0x65409849438bfa 0x251e35b86fc928b 0x15ba4a4c69d05e1 0x1d8c112494b8a0a) (w 0x253631786fe8ec7 0x133c4a7c40b07e1 0x12640a184de92a3 0x254e45384ae8287)) (q (w 0x255608381030019 0xb8249dc2af1275 0xcf436a49578546 0x24cc24f495989da) (w 0x257615282c292b7 0x10441f8495f867a 0xf9400e82d292c3 0x1294285840506b6)))) (q (q (q (w 0x124c1f8800d06fe 0x1a7a4b1c69d0922 0xfc4159896589a6 0x127c1c3837f001a) (w 0xfc24b1c9630942 0x259e4ad8491126a 0xf944b4c4050949 0x124c1f888a906fe)) (q (w 0x19f4395496b8922 0x134c389896d8c56 0xf4c1f884cf09f6 0x128424f837f070a) (w 0x1341f243d392d6 0x138436a496b8886 0xe34269851292df 0x25c6250849f12b6))) (q (q (w 0x127a4b9c48f0975 0x12ec4a8c4a112a2 0x25c44aa4975891e 0x1b6434f4955891e) (w 0x25d4081849f0572 0x25c60fb822b091e 0x127a4bbc1a90581 0xf4a4bcc69f0db2)) (q (w 0xf4e2df85b90756 0x258a4bdc3850b39 0x7dc113822b12ce 0x25f634486d492c7) (w 0x1aac18282fb12c5 0x25fe1ae82dc92c7 0x157a4c0c51f0959 0x261628f898388aa)))))) (q (q (q (q (q (w 0x261e24784d3093d 0x18f41f488ef0f6d 0xef4247895a91df 0xc2c35549898092) (w 0x263615282dc9317 0x1f224c7c6bd0e15 0x1f0c39b499180ca 0x2656002875f1327)) (q (w 0x16642ce82490c51 0x26661a8822c932f 0x26624cdc4e10945 0x264c3c849998696) (w 0x265a4c9c3e9000a 0x17fc336499d871e 0x268622a83ca933f 0x16324d1c2a50581))) (q (q (w 0xabc16849a58d0a 0x26a6158822c934f 0x8b24d5c6210b31 0x1cfa4d6c34d06aa) (w 0xacc065473f8e82 0x26be15a869e8e83 0x8b24d8c6af0df9 0x1afc34f49b3856a)) (q (w 0x26de0d082c4936b 0xfc24dcc4550ac1 0x1a0433d842d0c3e 0x1a0412186789377) (w 0x26fe33c862b137b 0x83e132820f03ed 0xf3a4e0c6c50459 0x271603389c388aa)))) (q (q (q (w 0x12ca4e3c067079d 0xa9417049c981e2 0x273628f89c89397 0x3ac09249cf907e) (w 0x19c4e9c18713a3 0x27424ebc81713ab 0x272441949d980ce 0x277606f812493b7)) (q (w 0x15824efc45b0abd 0x1cdc00249e18886 0x101c31547378e72 0x1b5239cc67b0d02) (w 0x18409249e38662 0x279e03383cc93cb 0xb324f4c3fd0da1 0x7a411649eb855e))) (q (q (w 0x26564ca822493db 0x269a4f7c5fd0da1 0x6442b049f185f6 0x1d7e3af822493e7) (w 0x162a4fac68d05b9 0x1e441f449f78d0a 0xd3c1a4822c8f23 0x1b5a4fdc7ff13f3)) (q (w 0x1c6c44849fd8bfe 0x271442749ff8e2a 0xb3a500c845102e 0xbec4f54a03848a) (w 0x19c03187cc940b 0x281e17d88a08f9b 0xb8a504c6230b35 0x6343ff4a0b81d2))))) (q (q (q (q (w 0x283e34486fc941b 0x1cc639987310009 0x12c2399c3691415 0x37c2594a0b81e2) (w 0x284e07681249423 0xb8a50ac6bd0e19 0x35c0934a1786ba 0x286e02e81269433)) (q (w 0x127a50ec5b90d49 0x13ec1f84a1f89c2 0x2802511c50b1443 0x1fa450e87210726) (w 0x244c1f84a2583da 0x121c34f86bf0db2 0xebc1d588471302 0xe4c35582e5144a))) (q (q (w 0x289650e85bd0b72 0xebc423839313b5 0x260c4224a278a4e 0x28ae5068a29909e) (w 0x211a516c5270e42 0x28b4287849f091e 0x149c1c989db144e 0x23a43f48a1d144a)) (q (w 0x258a4edca1d0d96 0x16f42dc80490756 0x2896249800c92c7 0x16e4513c3050d55) (w 0x28be28f84b2945b 0x28c6258868f05c1 0x22ac4234a3381e2 0x167251ac7e90726)))) (q (q (q (w 0x344b68a37871e 0x25b251cc2b30e26 0x12c24b6c00d038e 0x256c1ad4a3b8d1e) (w 0x276c51a83b5091e 0x43a51ec22b044e 0xfc4269869f0566 0x127c25084bb0816)) (q (w 0x16f41da848f12a2 0x3251fc1f10092 0x1c4c4b64a41804a 0xb3c16a86970566) (w 0xb2451c496d8d4e 0x1c4c3954a398d2e 0x128431586950cfa 0x2802521c025038e))) (q (q (w 0x124c25085970cfa 0xb4c521800d0396 0xe4c4b686a51472 0x1fa42de85bf0b72) (w 0x89c2a789db145a 0xfac51e826504da 0x28fc1de8435085a 0x4924b1c04912c6)) (q (w 0xbec355496d80ce 0x28b44b181f71403 0xd6a4b1c5b90092 0x822516c24d064e) (w 0x256c3ff4a398352 0x37c28a84ba947b 0x1244b383bc947f 0x291604b80b29487))))))) (q (q (q (q (q (q (w 0x2622523c97d0585 0x28ca4c4ca43075e 0x290e3f481cf0726 0x292606a833d0585) (w 0x211c1da848f147a 0x276c3f488531486 0x29224edc833054a 0x147c2ab4a43854a)) (q (w 0x293606781209497 0x49a527c2950165 0x19c528ca0d01aa 0x123c4228989147a) (w 0x205c51a83af076a 0x26264ed81ed0fd2 0x49a4edc38f0949 0x19c51c4a3580ce))) (q (q (w 0x206c28f8826947b 0x124c15b869e94a7 0x258c4c4882a94ab 0x26260f6881692c7) (w 0xc1c4154a579066 0x16e452dc6ab14b3 0x1e40574a5d92c6 0x298618086aa94bf)) (q (w 0x25c2531c9630b72 0xed435586a50612 0x258c2de85b90092 0x16f65318a5d0576) (w 0x28ba4b8c3090d55 0x124c4974a2f81fa 0x20cc1c98a2e94bb 0x28be2de8a63108e)))) (q (q (q (w 0x28bc474898f10a9 0x1242de83bd086a 0x9b41e945bd8b7e 0xc2410781f7044e) (w 0x1242de86ab0d4a 0x298c4b1854f0b72 0x60c2ad420f90a6 0x16f62ff86d087a7)) (q (w 0x1a7a4bac3b512e9 0x20ca195c32d0656 0x28be107832d9166 0x298e303833b0da5) (w 0x258c2dc8a61145d 0x24c52f4a2f90aa 0x2996192835894bf 0x1ffa533c0df0961))) (q (q (w 0x3f42594a69867a 0x20cc536c52114d7 0xe4c42386ab0602 0x12b2537c9630b72) (w 0x25543894a718d0e 0x7dc136897512a2 0x1aac24783010612 0x153c2df85b90092)) (q (w 0xed44b1820f0d96 0x1aaa107ca2f14de 0x9141ad4309860e 0x255617d86a692a3) (w 0x12924b1c0670415 0x123c250497586ea 0x29be38e8848945f 0x28761078a1d10aa))))) (q (q (q (q (w 0xb14539c68d0b19 0xe6429984b294eb 0x29e634585aa94ef 0x11641e74a7b8962) (w 0x29fe31786f894fb 0x2a0609e813f1241 0x2a0e113822906e5 0x1734542c5810b89)) (q (w 0x240038110950f 0x2a2e328822c9513 0x12e2546c32106b5 0xabc1674a8f8a76) (w 0x125429b84b89523 0x42c24b84bc9527 0x2a5e24784bc952b 0x1f5254cc10b0019))) (q (q (w 0x16b23eac06700c2 0x1f1c3be4a9b8afa 0x2a762f286aa8efb 0x2a7e023804905e1) (w 0x196a550c1a105a9 0x18ec4904aa3886e 0x1a2c2d74aa58c72 0x2aa62c085c2954f)) (q (w 0x2a6a555c1d70b61 0x741684aad8c5e 0x14cc4524aaf8272 0x2ace23785789563) (w 0x1be255ac5fd0dcd 0x11a42bb4ab78d62 0x11a429d85769573 0x2af604081389577)))) (q (q (q (w 0x172255fc5ff0da5 0xd744514ac18726 0x12f42dc82f09587 0x73c06f82f0958b) (w 0x2b2600f84a0958f 0x1aaa565c4e10949 0xc844a84acd8b9a 0xf424a8c2d1059e)) (q (w 0x2b460328acf88b2 0x12c2569c1f105d9 0x2a9c2584ad5890e 0x2b6628086ec95af) (w 0x7da56dc3750b1d 0x2b7613682eb008a 0x228a56fc6150dcd 0xe6442f4ae18a66))) (q (q (w 0x99c4144ae390da 0x2b9601e85c49053 0xb42573c62f156d 0x1cfc0024ae98d36) (w 0x2bae35886d08e7f 0x1712576c53d097d 0x167a577c5810b96 0x1941e84af18486)) (q (w 0x2bd60fa82f095e7 0x2bde44982850fc5 0x20fa57cc3990961 0xc841b94afb81fa) (w 0x24f61b7893c86e7 0xb4257ec22b06b5 0x9c41764aff838e 0x1af41b7870d1603)))))) (q (q (q (q (q (w 0x228413682f09607 0x18bc3354b05855e 0x22845828372960f 0x280e50182d086e7) (w 0x45a582c53d0975 0xbca584c009000e 0x2c360e78b0b86ba 0x2a82587c62f0ccd)) (q (w 0x6643e94aa18662 0x2c4e2b681389623 0x228258ac4590cd9 0x120405b48a1927a) (w 0x2c660108170962f 0xe6458dc57d0b5d 0xabc1b982ce963b 0xabc581899886e7))) (q (q (w 0x2c7e1c281ca9607 0xf8a590c2d10942 0x44a591c47b0baa 0xbb2089c1150016) (w 0x140424f4115808a 0x185c1c08598964b 0x2ca62c085c0964f 0x1f4c595c285109d)) (q (w 0x2cbe35886fa965b 0x1c44387864b1381 0xb7c1ae870e9663 0x72a599c6890d5e) (w 0x27259ac021048e 0x1b74516409d8046 0x28b617d8a908dbb 0x23aa52fc19314bd)))) (q (q (q (w 0xbfc48e48eb8d42 0x29de0758a76923b 0xf4a212c52f0849 0x1cf400243d389da) (w 0x1cd639a80048e7b 0x892002c73b0009 0x1d74112473b8eb6 0x8963b082248eb7)) (q (w 0xfa23aec78d07d1 0x1e4c1f447618f1e 0x1e3e3ca83e88f1b 0x12321f4c79707d1) (w 0x1ebc2bf448d8f3e 0x1e563d5857e8f27 0x15fa3cbc7ad0afd 0x1f143a8457f8f52))) (q (q (w 0x1cee3e2873a8ea3 0x15fa3aec7c50eb9 0x1f1c3b7457f8f8a 0x1e7e3e387b28edf) (w 0x1d6a39ac7c70e69 0x1f1c3b0475b8f8e 0x1e563e387948ec3 0x1d523a6c7c30e99)) (q (w 0x1f0c3bf47558f86 0x1e1e3e187868eff 0x123d4c7bd0f75 0x1ef411240058f7a) (w 0x1e363de878c844b 0x1e223c0c7a70f01 0x1e9c3ce47898f4e 0x1cf63d3873c8f3b))))) (q (q (q (q (w 0x1d623c7c7a70f1d 0x1de43bb47598ef2 0x1dae3bc876a8eef 0x29d23bcc0071179) (w 0x19241f847a78352 0x40400647ab917e 0x17f42cf47ad820a 0x128427086990dae)) (q (w 0x6a42c847af894a 0x6a449482c08f67 0x1ef629f83f08f77 0x2334248861b0f56) (w 0x323d5c501093e 0x1f1624987c3870e 0x14043e3c49f094a 0xaa41538994917b))) (q (q (w 0xb1c16181a714eb 0x17841c283e49523 0x740e54b3788f6 0xb0259cc2d11406) (w 0x7b42e24b3b94e6 0x185c23a8678967b 0x2d0629c87bc967f 0x189c5a1c24d0dd1)) (q (w 0x2d1e2068695168b 0x1404466849f094a 0xa76133829c9693 0xb3a5a5c36911a1) (w 0x1a5c3628a0306b6 0x2d3e49e82ee969b 0xf8a5a8c3750941 0x20c25a9c47b0bde)))) (q (q (q (w 0x1cda418c82d0732 0x12cc2458b558736 0x113c2004b57895e 0x182c2778377011e) (w 0x14c4295878e811f 0x2d66082800c889f 0x1b925adc1bd05a1 0x11a42b74b45968a)) (q (w 0x127a5afc53f16bb 0x10345a24b61944a 0x1841064b63893a 0xdd42514b65850a) (w 0x2afc344897696cf 0x2dae22180b696d3 0x1d740d5877b06f5 0x5c25b6c58d0b16))) (q (q (w 0x1a143684b6f966a 0x11541e84b718b1a 0x2dd6228856096e7 0x189a5bbc1a10b1d) (w 0x7644ca4b798492 0x1af43874b7b83a6 0x2dfe15882ce96fb 0x2cd4106804d016d)) (q (w 0x1cda5c0c1fd0342 0x75c2d64b8381c6 0x1d8a5c2c57d0c5e 0xb6c1b08207034a) (w 0x14644a34b8786ce 0x112422883e8928f 0x148c30083e89713 0x251c5c4855f0cda)))))))) (q (q (q (q (q (q (q (w 0x38c39f873d170e 0x49c090805b00a6 0x2e2e35b86f8970f 0xb4c31386970dd5) (w 0x5c459a80970132 0x2e3e3008664971b 0x2e2a5c8c6950979 0x2e2e3308b890a32)) (q (w 0x2e2437d86b90ec9 0x49a5c9c9470cc2 0x75c54d4b9581a6 0x158448d866c972f) (w 0x2e6628d855a9237 0x2e6e09282db0415 0x2e7631685150e15 0x1bf427086af0dd1))) (q (q (w 0x19ac37b855e973f 0x1e3c3da86129743 0x2e8e029873e8c27 0x38c16f4ba580b6) (w 0x7443b2873f0556 0x82c0d581a503aa 0xab416f4ba7841a 0x2e9a5d5c0e31753)) (q (w 0x156a5d2cbab174a 0x13844a14ba78a32 0xb7a5d6c5610cda 0x1b043744baf8d1e) (w 0x2e34127809c9763 0x143c37581710946 0x5c459a82d2813b 0x1a5c04e4b8d8a1e)))) (q (q (q (w 0x143a4409d971a 0x2e362728ba68e93 0x2e1c066873f1712 0x72a5c3c05300b6) (w 0x27a5c0cb81047e 0x3a4092409f881e 0x12741ba8590974f 0x1d942708603034a)) (q (w 0x149c1b583630ab6 0xdea5d9cb8d1712 0x2ed62c5858d0356 0x2e1e5cd8b871095) (w 0x2e245c38ba51095 0x2743ff4b87971a 0x212a04ec1fd091e 0x156a5cdc48f1766))) (q (q (w 0x2eb45cd8527173e 0x197404e8855030e 0x2e7e0128390813b 0x6745d6c48f125d) (w 0x464396809d1767 0x2e0204ec65d0a9e 0x211425082d5070e 0x46416b83110fa6)) (q (w 0x227a5c0c48f03fa 0x22b428a855b09c2 0x1a7c2c183af0972 0x153c4228833055e) (w 0x110c5c0889f891e 0x1af448d845b08aa 0x2eca04ec187013a 0x16ba48dc54f0232))))) (q (q (q (q (w 0x2ece2be8b8183ae 0xe4c1d78bb7909a 0x123c42588450972 0x27648d809c9773) (w 0x246e1b485270dfd 0x109c2628ba507d1 0x19b43358ba107fe 0x211a5d0c5610abe)) (q (w 0xea4456409d813a 0x2eee2858912974b 0x16aa5dec0cd0e79 0x2e825dfc57d0c5e) (w 0x2eec44e4b87970e 0x123c1e18bb9174a 0x8342c4866c9743 0x2ee6033845507a2))) (q (q (w 0x21145d08b8710a9 0x2d125c3c84b1772 0x156c37e84e10d5e 0x2eec32e8b9b0a4e) (w 0x123c4258bb9108a 0x149c2af4b9b908e 0x153c377872d1736 0xd4c50687ff0cba)) (q (w 0x1af444f4b9b813a 0x2e1c5cd889f90aa 0x212c42387ff1772 0x27604e8353141a) (w 0x19925c3c1d505c1 0xd8c37e4b9b8bfa 0x2e0e0768b829743 0x2e4c37c831d0ec9)))) (q (q (q (w 0x149c2af86611716 0x266a5e0c28104fa 0x11541e8856106ea 0x13844934bc380ce) (w 0x1d925e3c561178b 0x2f1c5c58b9306c2 0x227a5c5c28104fa 0x227e2478bc31782)) (q (w 0x21341d7889d0971 0x2e945e38661172e 0x2eec44f8b8b10aa 0x123c5e1884b108a) (w 0x2760c3809d108e 0x162a44fc0e905bd 0x1ac455f4b8b8bfe 0x1cec3b683409727))) (q (q (w 0x2e225e0c31b0edb 0x1584359831b0eca 0x157a18dc6d70da2 0x2e241f4866b084e) (w 0x1a143598b6c9793 0xebc472888a96db 0x287c2ad4bcb8726 0x2f2c25c8bcd8a2a)) (q (w 0x2f0c4318bc70cc2 0x2f0e2478883030e 0x2f0636b8bc10da1 0x2f3e20780230721) (w 0x15825e8c1710946 0x61c50f831b0cc6 0x27413e82811786 0x8042c6431b891e)))))) (q (q (q (q (q (w 0x197c092857d0b5e 0xebc5e580df1116 0x2f3425c84bb0726 0x2ee44318187178e) (w 0xdea5e1c48f1106 0x2f1e106859100b6 0x19043b283171145 0x2f2c11183409797)) (q (w 0x2ed42be8bc7034a 0x1d843bb877b0f6e 0x15542a88bc90eba 0x2afc36884e309da) (w 0x199c224845116da 0x88e2ff8bb90cda 0xcdc2aac6b50da9 0x2f0c111884a8eef))) (q (q (w 0x211c15d809d0636 0x88e0868a98813b 0x1bea18dc06716e5 0x264a54cc25504ae) (w 0xabc1884b6d81ce 0x18425dcc2d505a6 0x1be25e1c75d0f62 0x1cec3b34bc78c7a)) (q (w 0x16425e5c2891793 0x1d743cc4bcd8032 0xb725eac45f17a7 0x7fc16e4bd786c2) (w 0x2f662c585910d1a 0x18425edc3af0971 0xea41f84bdd846a 0x2f5e1558bd697bf)))) (q (q (q (w 0xdec5f0c73f0f05 0x24bc4084be38032 0x2f9e38b898e97cb 0x10745f4c51b17a9) (w 0x37c4b94beb8786 0x16441028bed824a 0x14545f583f507f2 0x49410182e0840b)) (q (w 0x164400c81268407 0x3b439a81ab00b6 0x2ed4346820301c6 0x1e6c3be879f17ba) (w 0x1845f6420388be 0x158404e82050efb 0x8160c3855b0a2a 0x160a3cdc4571089))) (q (q (w 0x263c157869f0c86 0x215424786bd0e2e 0x2743cfc84f1066 0x2f625dac5270a2a) (w 0xfd41fc870f06ba 0x219410187170d7a 0x2e5c426420390be 0x1c5c4c7862d0c86)) (q (w 0x2e9a5cbc84f10aa 0x2ed41018bd980ce 0x274102879b0a4e 0x15842ad841d0a2a) (w 0xb8a101c853030e 0xb72102c25504a6 0x8cc36b4bb584aa 0x146c3b04bdd8c1a))))) (q (q (q (q (w 0x1da435a86d10c16 0x10745ee82891796 0x6ac39b4bdd8ac2 0x49410480e101ce) (w 0x1e443cc845f00ce 0x158420e851b0eba 0xfd44fb86d088bf 0x94c22f47998c16)) (q (w 0x61c2b0879917ba 0x161e2c3869088bf 0x117a06ec74901b9 0x27428a81870efa) (w 0x61c2ad42038406 0x16ba101c20308bf 0x15f42c647498066 0x2f7621385aa8efb))) (q (q (w 0x1d223cfc79f10a5 0xfd41bd47498062 0x2fbe321868097d7 0x2f325f8c57d0b15) (w 0x26641694bcd8356 0x11143c84bf390a6 0xfec1ff859097eb 0x1e8c06684f297ef)) (q (w 0x2fe63c8878d0e6e 0x1ba2101cbc50405 0x1bf25fdc2d30d2e 0x1c5c4274bfd8d72) (w 0x30064298bff90aa 0x1d22601c3ff0b15 0x123c2514c058afa 0x157c20f86f8980f)))) (q (q (q (w 0x8cc3694c098a46 0x1b342c34c0b8c1a 0x1b364fb86d28b0f 0x372606c445079d) (w 0x26946054c0f8176 0x14c5094c0b8c1a 0x80e101884a9823 0x1cba609c0170411)) (q (w 0x305638787130c86 0x305e0d5805b0419 0xb8260cc48f1211 0x145445142018402) (w 0x307607481209837 0x1bf25b7cb6f1771 0x145425f4c1f86ba 0x308e0d085909843))) (q (q (w 0x308606f83931841 0x2fa2612c7b90c79 0x156c20e809d00c2 0x2fa65e285610f32) (w 0x49c05d851b16d9 0x156c20e8c17024a 0x2fa25b6c5610f32 0x2f141018b6d00ce)) (q (w 0x214c5cb879e8407 0x156c28a809d0a4e 0x1bea04ec203178a 0x3a417042038d72) (w 0x2db65d283f08f3f 0x2e5e250840b0a25 0xd445f4c61d1229 0x13f42868b6c984f))))))) (q (q (q (q (q (q (w 0x61c04e4b6d891e 0x30a603883dc813b 0xbd2615c71711e1 0x212a616c0df039e) (w 0x1ed4307409d813a 0x1f0431e4c2f8f1e 0x1c4c56e84c09863 0x30ce35986d495bb)) (q (w 0x30d632381f10b85 0x211a61bc717184d 0x11142af409d813a 0x30ee03389dc9873) (w 0x1c4a61ec06707a1 0x280c5904c3f8d26 0x12f2590c8d70566 0x1c3a620c3b1021a))) (q (q (w 0x1c5c6138c43927a 0x123c2604c278d7a 0x311e36086ea988b 0x163a624c3790799) (w 0x75c1044c4b8afa 0x2f6e2478bda989b 0x12fa627c62d0df1 0x11c41f84c518726)) (q (w 0xc9c5164c5388ca 0x1c6c34f89870d92 0xabc354848f0e42 0x2dfa62ac58305f6) (w 0x1a7c26b86c9064e 0x1c8438d85d30b06 0x2dfe354848f0d56 0x127c250840b0721)))) (q (q (q (w 0x43c62cc00918af 0x123c25d84b9008e 0x211262ec11918b7 0x174c62a4c5f80ce) (w 0x171a62ac2fb0d56 0x315462e4c618c8e 0x149c2ad4c55813a 0xbec1578b7e98bb)) (q (w 0x318e270855a96ff 0x13b42ad4c65893a 0x127c4a784a098cf 0x31545bf8832929f) (w 0x14643c74b7f813a 0x1b3c2ad4c558a46 0x148c28c879098d3 0x31962478c6498d7))) (q (q (w 0x2e9a636c71b0d49 0x2dfe5bf8ba798be 0xed434f8987129d 0x1aac25c85f50b66) (w 0x20d417d82af091e 0x4922d9c1fd00ce 0x16cc5f64c5f82f6 0x27c22d9c09d16fe)) (q (w 0x3194562810d1482 0xabc17d86ab0bea 0x123c62c8983107e 0x16cc28a884503fa) (w 0x199a2d9cb7f013a 0x2e9c2d94ac58c82 0x2dfe28a855e8b67 0x157a5d3c4370e25))))) (q (q (q (q (w 0x1a5c1684bed88ae 0x37c1c984c098cb 0x16ce0c385b298df 0x19f416982490c55) (w 0x5a2055c1650156 0x2ca638c2d3166a 0x31c44fc8167051e 0x3415980c50156)) (q (w 0x2ae21d843d00e2 0x2f7c25c84bd07c6 0x128420584fd07e2 0x204424788d7124e) (w 0x16cc0fe87e308fe 0x27438d87210d46 0xf8c055854882cf 0x14345ef84b9097a))) (q (q (w 0x1ff4055c92709fa 0x31c623f848f11ae 0x235c0fe854f0155 0x203a055c47f091e) (w 0x31c40558527114a 0x1f82055c1fd0a9e 0x59c05587d11166 0x1a8c17d87210e36)) (q (w 0x249a055c09d0b66 0x2db63ff816796da 0x153c5b68be50e55 0x24bc3ff4b6d891e) (w 0x2db4377872b17cb 0x16cc055854f091e 0x2db638d88548157 0x2db441988b310a5)))) (q (q (q (w 0x1c0c2e34c718e42 0x1a7a639c3af17b6 0xfcc15983f1130e 0x24842c18047001a) (w 0x14945ed89730972 0x123c46b85150a36 0xfc41bf84a098eb 0x31e65c484c318ef)) (q (w 0xa043b28c750aba 0x31d61b2835f091e 0x213263dc1a516e1 0x31f60e781d718e6) (w 0x19b463c8c7b0ec9 0x123c1af836518ea 0x31f4171884b0bfe 0x3a4429884f09da))) (q (q (w 0x1a8c38a8ba51066 0x31d617d848f18e2 0x2cd40e5823f0165 0x1c400682b305a6) (w 0x110c25c83e3087a 0x1b842ae83f117be 0x149c49384e109f6 0x1cac5dd87d310aa)) (q (w 0x123c46b8c7118ea 0x67435182fb03fa 0x2ac08c854f0296 0x235a055c09d0b66) (w 0x1acc3684b35891e 0x31d603883e298e3 0x17142e0827103ed 0x31ee01c808a98f3)))))) (q (q (q (q (q (w 0x27463ec2fb1065 0xf8c40a848498ff 0xebc5db884a9903 0x31ec6404bb78726) (w 0x1c6c5d28bb7097a 0x29c0fe854f0232 0x15225dbcb35091e 0x12e41f184cf08ca)) (q (w 0x202427e83f098f7 0x2ecc39988849907 0xebc1d48c8303ae 0x249c1bf8c7b0726) (w 0x153c08c808b0942 0x2cd424780a703fa 0xe463d89269907 0x320c642c3b1097a))) (q (q (w 0x1a7a641c48f0a9e 0x144c1d789870b06 0x1284493837f18f6 0x153c045800d0566) (w 0x32140a58b35091e 0x153c08c87211906 0x2edc24780a703fa 0x10bc1f149878d46)) (q (w 0x320625c8c7b9902 0x34159858312f1 0x2cd40458c81075e 0xe4640408b891e) (w 0x1cac04583b1097a 0x4642478bb7130e 0x29c35181fd0a9e 0xf8c00f83da8117)))) (q (q (q (w 0x16cc0458c7e8763 0x32045c0ab013a 0xf5425040ab952a 0x123c62080ab12f3) (w 0x22c3558833166a 0x32055c5b3013a 0x11cc1bf89879852 0x15043e983f11642)) (q (w 0x2e9459a81fd0972 0x123c3558979091e 0x23d45c2884e9643 0x2c8447ac84b10aa) (w 0x1aac2f583c30d42 0x17fc22d866c9643 0x2cac4258853109e 0x2c8447a85eb0e2a))) (q (q (w 0x17ac1e186a10156 0x16cc04e808b0d56 0x12e42a08c768117 0x25e2055c48f174a) (w 0x2ae35280ab091e 0xb8a32cc2730cb1 0x2aa47ac4bf01be 0x2ae2d9809d0116)) (q (w 0x1aa24bcc3311569 0x2740458ab598fa 0x2ede5c2884c9643 0x2c844258855109e) (w 0x1a942f585d90156 0x22e04e85b30116 0x199a04ec4d30d91 0x2ae2c68a9b03fe))))) (q (q (q (q (w 0x22a0ffc4970019 0x19244df408b830e 0x186c28588d28b67 0x2c0e5818a2c9643) (w 0x27e41674c2985f6 0x30a638a8c2898ef 0x211a63ec39307c5 0x18bc055408b8116)) (q (w 0x10c432d40ab8afa 0xf2c210855e98ff 0xe5c5ee4c81888a 0xddc305858a97bb) (w 0x321620683909907 0x1cf45c181dd05c1 0x16aa643c7630ebe 0x18fa644c41f0836))) (q (q (w 0xcc43664c8b8f6e 0x1496292855e991b 0x12e2647c1e505d9 0x8e40d94c918a82) (w 0x325634386d49927 0x1bbc2e08a1d0b85 0x325e21b83be943b 0x13d41f84c998b6a)) (q (w 0x14842ad4c9b89fe 0x319e0c68c66993b 0x128a64fc19117d9 0x1c8c3544ca18b2e) (w 0x329638e86a89947 0x1292653c5ff0ccd 0x1c943724ca98ada 0x32b628a84ac9957)))) (q (q (q (w 0x1b92657c5010949 0x164c5a24cb18c2a 0x32d627088d49967 0x2abc00f869d0941) (w 0x326664c870a996f 0x2b924b7c33112dd 0xec09a4ae58076 0x149c1e94cb985e2)) (q (w 0x32f61ca87909977 0xefa65fc0750019 0x12f425d8cc1886a 0x16aa662c4971987) (w 0x72a663c631072e 0x4e2664c0250b2a 0x2c7a665c1330072 0x280c0e54b1f870e))) (q (q (w 0x12442514ccd85a2 0x33462908556999f 0x73c553caa71135 0x22c41ae80df05e6) (w 0x33561cc88a319a7 0x166a66bc33111a9 0x2baa66cc6190386 0x174c3534cdb8bfe)) (q (w 0x170410785c299bb 0x3386290855e99bf 0x1662671c5810b35 0x2c02672c5cd0b02) (w 0x2c7c2524b0184e6 0x33a60fa8a8699cf 0x4561578115140d 0x281e2e6858119bd))))))))) (q (q (q (q (q (q (q (q (w 0x2f0a675c0f1095d 0x3bc39f4ced8472 0xfa45ab8cef81ca 0x10942154cf18f22) (w 0x10ae31a8395084b 0xf6a679c57d1715 0x2c044e04cf5875e 0x33de49e87110e1e)) (q (w 0x2b3a67cc3850939 0x339c1684cfb80c6 0x33f60318a7c99cf 0x156a67fc10d152d) (w 0x1a7a680c4e30a2e 0x6342b04d038b02 0xb3c1598a409a0b 0x3540904d0785aa))) (q (q (w 0x15ba685c18d1a13 0xe1c2524d0d88f6 0x344624085749a1f 0x193c689c3ab0b81) (w 0x345e321870a9a2b 0x1c4204dc09b1185 0x346e3248d198a7e 0x72268ec1a91895)) (q (w 0xe142504d1f8492 0x348e1d783e09a43 0x1682692c50f0dd5 0x10d425e4d27870a) (w 0x17ac6364d298976 0x34b6152889e9a57 0x1a92697c71516f9 0x102c2504d318bb2)))) (q (q (q (w 0x2e5c24f4d33893e 0x34d61da88ac972f 0x205269bc5430975 0x16aa69cc3af0bb2) (w 0x1c9c3544d3b8c5a 0x34fe2e986a49a7b 0x34b26a0c5cd0d49 0x13fc2524d4386d2)) (q (w 0x351e38e86a49a8b 0x12ea6a4c48f0971 0x12fa6a5c4b9008e 0x123c6a543b7876e) (w 0x7cc21d865a9a9b 0xfc26a7c5c50b82 0x12f425f842f092a 0xec02283e3102a))) (q (q (w 0x354639386a4902b 0x11457684bf1a9e 0x12f2576c3bb0b8a 0x164c3524d4f808a) (w 0x2b9a2c9c8cd195e 0x19643874d538a66 0x6843d74d558e16 0x1b841674d578582)) (q (w 0x356625084a50d3a 0x2eea6adc1f90095 0x11941f24d5d891e 0x358634a86e89abf) (w 0x136e26d84d5093d 0x230a6b1c6490e21 0x1a546a54d658132 0x35a6281849e9acf))))) (q (q (q (q (w 0x12926b5c5030ae9 0x125c0654d6d870a 0x127a065c1030566 0x41c1db4d6f8926) (w 0x34826b8c53b076f 0x16042ce4d738926 0x14e436184de9aeb 0x35de2478a8e89bf)) (q (w 0x13fc2bc4d79876a 0x35f612686289af7 0x1aaa6bfc4951a95 0xc1c3544d818bb6) (w 0x361624b89089b07 0xebc63c88150b89 0x37c16f48158bb2 0x36262c088149b0f))) (q (q (w 0x2da6c5c0891671 0x158223cc4790132 0x19ea4b5c12712d6 0x7f42fb4d8d8c9a) (w 0x36461d583e29b1f 0x4e26c9c3bf0971 0xd7417a4d958112 0x366624a84ba9b2f)) (q (w 0x16626cdc10912e5 0xadc1784d9d8d32 0x167468f85989b3f 0x41465c4d1f8d32) (w 0x36860e785ae9973 0x1b926d1c725123d 0x369635e86150e2e 0x1aa26d3c25d0c7d)))) (q (q (q (w 0xaf43484da98e2a 0x36b639086a69b57 0x234a6d7c5d30d55 0xbc26d8c5010e32) (w 0x2ddc1684db383da 0x36d600f813496ef 0x36b26dbc3ed0a91 0x1c1c2a44db98ba6)) (q (w 0x362e6c581348e0f 0x7226ddc75503c5 0xbdc1674dbd848e 0xbdc0df89a69b7f) (w 0x370e03e83dc9b83 0x1c7c1f584690b65 0x371646482e08b67 0x12fc25d83bb03fd))) (q (q (w 0x371e2ef8a6083ff 0x19ea6e4c26b0cb5 0x1bb44d68647051a 0x373632185c69b97) (w 0x9146e7c0250391 0xd4c3ff4dd18b32 0x16bc12e81de9ba7 0x160459e4dd58b56)) (q (w 0x1b441fd83ca9baf 0x311a6ecc605089a 0x1d02623c22d135a 0x11bc1f84ddb8926) (w 0x24f450a4ddd88c6 0x378646482de9bbf 0x1b9412683210459 0x6046844de38dd2)))))) (q (q (q (q (q (w 0x29d653a82c29a13 0x1b52648c4951921 0x6242af4de58676 0x18942cf4de788ae) (w 0x375e2e88dd69bd3 0x244e34c84ff1225 0x1d3407f8b870369 0x37ae3b1875f0e7a)) (q (w 0xcec16082390dad 0x89c11583589bdb 0xb8401a84b086b3 0x106c1d24def81fe) (w 0x37ce28f84ae9be3 0x2dc2450ca031141 0x2b6c2514df58bfe 0x37de28a84ae95b7))) (q (q (w 0x1632554c1f11551 0x24342574df98bfa 0x37ee0308126921b 0xb426fec501124d) (w 0x70c5044dff8d3a 0x380e2478d209c03 0xf2a702c6431429 0x1e342464e0787fa)) (q (w 0x382e38d86a69c13 0x1be2706c6950981 0x1582707c6b10a3e 0x7a46304e1189da) (w 0x384e0c5812698c3 0x2cf42e184370779 0x385e0c38c9c9c2b 0x371270cc4070b31)))) (q (q (q (w 0x190c50e4e1b81e2 0x387e17f86aa9c3b 0x328a4a1c3311285 0xe644e44e218602) (w 0x128a711c51f1393 0x2240984e258d2a 0x14046b08b249c4f 0x38a621785789ac3)) (q (w 0x2602715c3f709e5 0x3026604841b0d0e 0x387266ec71b19b9 0x40c6c24e1d8ba6) (w 0x186c23a86829b0b 0x66424085769c5b 0x38c628189269c5f 0x381208ac2fb0229))) (q (q (w 0x1c7c5af4e058e2e 0x34de2478d3696bf 0x2302630c5d718c1 0x1af45a64e3389f6) (w 0x33160058cc4969b 0x23b271ac7230d49 0x1c7c3d548ed9802 0x302e1188c0a8f57)) (q (w 0x339a215c52f0855 0x175c6e54ce79406 0xa7c11382a09b97 0x151c1f7854a853f) (w 0x151e2498c588543 0x10aa2a5c3f70f31 0x6a448c442b888e 0x2ef60698bbc8f33))))) (q (q (q (q (w 0x24ae28788cb1255 0x1f563ea89910fd5 0xc5c05d87491329 0x81c16282c104aa) (w 0x75c152898d05c2 0x81c11982c09323 0x26460eb82a51322 0xa944c880110589)) (q (w 0x6a42be81d70412 0x1e443bf837a9323 0x31663c9869086f7 0x82271bc1b10589) (w 0x263a71cc1d900a6 0x1c7c6884e3b8e32 0x38f60eb82e09a23 0x1fa40458b251091))) (q (q (w 0x38fe4238d83091e 0x1aa2720c1d71639 0x390455a4e4385f6 0x1c842ef8e3f1096) (w 0x17ac42285d3109a 0x371255ac5ed102e 0x2ad43524e3f83ae 0x11f42bc4ab58e42)) (q (w 0x122c07284b09c8b 0xb72724c3991c8f 0x16b2725c3170632 0x95c12a89f593ea) (w 0x942ca839084ab 0x39361cc85aa8b2b 0x121c5b34e4f8afa 0x48a728c4ad0796)))) (q (q (q (w 0xd443764e5381e2 0x2ec5f14e558c3a 0x12ba72bc127024a 0x7ac10c4e5981ca) (w 0x18042c54e5b80e6 0xb8272ec68b06ee 0x6da72fc0f7055a 0xe641e541b78462)) (q (w 0x115c0c785609cc3 0xe442514e6389da 0x149c29088709ccb 0x39a627686d69ccf) (w 0x171a735c68b095d 0x1c0434f4e6d8ca2 0x254e1b489529cdf 0x2afa738c0fd0a66))) (q (q (w 0x16424d2c5ff134a 0x5fc2ae4e738bfe 0x39de1b486fe9ceb 0x39e60c181890f95) (w 0x15ca545ca8b0b91 0x1c544c74e299c52 0x94c12e866a9cf7 0x19ac11a86129cfb)) (q (w 0x132c2464e7f8cca 0x132e1578dbe891b 0x24826dfc72b0d51 0x163c2c683fd0c06) (w 0x2a4e1d78a929d03 0x1be26e1c3871b85 0x2432741c6b70a52 0x12ba742c0eb0a66))))))) (q (q (q (q (q (q (w 0x1bea743c0eb0a56 0x1e2c1d24e89918a 0x11dc23583f09d17 0x3a3634c84a288d7) (w 0x3a3e2af83f70ab5 0x1512748c7210d49 0x11144904e93899e 0x387e2f38e1e9d2b)) (q (w 0x3a5e49083770b15 0x78274cc1af1549 0x1e8a74dc73d0eae 0x38ae7158e9d8f1a) (w 0x77a2a4c4cf0a91 0x2ec3a4873d0eae 0x3a8645c82f09d3f 0x16040f685d10b85))) (q (q (w 0x92411f867c9d47 0x1ac39887429d4b 0x6d439e874e9d4f 0x1d7c3aa81de9d53) (w 0x11141ca83ca9d57 0xb8434685ac9d5b 0x125c08584ba9d5f 0x3ace0d482c49d63)) (q (w 0x3ad610d801d0429 0x5c275bc6970dc9 0x171a75cc24f049a 0x1e842784ebb93da) (w 0x5c7544ebd8eba 0x1992754c2c10586 0x3afe31a86f9083a 0x12b2760c2bf0b21)))) (q (q (q (w 0xd5a761c52f072a 0x1712762c2270456 0x1e42763c1ef0776 0x26ca764c51d0a2e) (w 0x26ce1798b4f03ca 0x1c4a765c2f915fd 0x1ac445d4ecd927a 0x3b3e0e78ac09177)) (q (w 0x3b4615280f105bd 0x3b4e29980eb095d 0x228a76ac1a90419 0xf41de4ed79cce) (w 0x3b6e2e585c29db3 0x3b762e180490b81 0xe9276fc0671ca5 0xb72770c7910f0e))) (q (q (w 0x82a771c2a503ae 0x6140924ee583ae 0x3ba6032820c9dcf 0x364a775cbd308b9) (w 0x16c2776cd4d091e 0x181c4904c5198a2 0x3bc60eb89ca9ddf 0xb8a779c1d71c35)) (q (w 0x2efa77ac1d706d2 0x1841054ef78726 0x3bee0bf81249df3 0x3a2a77ec3930b8d) (w 0xe4c5084e8b8e7e 0x3bfe2e48a1185ea 0x3c06170868f1415 0x1662781c0651da9))))) (q (q (q (q (w 0x1a426e7c59b1b9e 0xe3c2cf4f058916 0x3c2607b84ae9e0f 0xb42785c1030269) (w 0x3332786c2af05f2 0xb72787c2af05f2 0x2ebc5054f11941e 0x252425d4f1381e2)) (q (w 0x8dc11d858c9e2b 0x3c66453889a9e2f 0x2dea78dc08707c5 0x2a9a78ec2a70552) (w 0x3fc56b4aa78732 0x75c5534ad78742 0x6cc3a6875e9e3f 0x3c8e07e88b09e43))) (q (q (w 0x2c2e06f8b0b114d 0x353a792c0670419 0x1d943e04d4f8092 0xefa794c63f1e4f) (w 0xc043544f2b8092 0x3cbe0d4877c9e5b 0x1ac43694f318bfe 0x18bc0788a7a9e67)) (q (w 0x1cf43ab4f358732 0x6340934f379baa 0x3cee1cc8bbe9e73 0x3cf644d868b1c99) (w 0x163a79fc4551495 0x1cdc7a0c1ab06f2 0x180c30089209e87 0x3d1e226866c9e8b)))) (q (q (q (w 0xefa7a4c3751595 0x18c1e74f4b8086 0x3d3e1ae8ed09e9b 0x35c643c0cf190d) (w 0x3d4e27185569ea3 0x33527aac0e30241 0x324c2c54cd58a3e 0x33c4c94c938b1e)) (q (w 0x3d6615382c09eaf 0x12ba5ebcbd71795 0x18e437c4f5b81be 0x1e0c1be4f5d8a46) (w 0x302c4ca4f5f8e7e 0x122429484ac9ec3 0x1cec3d84f638732 0x11865e984608f63))) (q (q (w 0x2f4e0ec83a11635 0x112c1e883fb0ac1 0xddc60185609ecb 0x11f42b84c038896) (w 0x3da612c820a9ecf 0x3dae3af81d50e6d 0x3db635984c50da1 0x2e227b7c8c90589)) (q (w 0x3dc62ad855f09c6 0x3dce35a83350da5 0x18dc3af4f759242 0x3de611989209eef) (w 0x3dee33582350cc9 0x3c027bec3ff0cc9 0x3dfe078802f005a 0x19927c0c75b0ea5)))))) (q (q (q (q (q (w 0x3e0e30286d107ee 0x4e27c0cf8103c1 0x73c1714f85803e 0x3e2634285ac9f0f) (w 0x19aa7c5c62f14fe 0x1d1c06d4f8d84c2 0x77456b40db8e62 0x96413085ac8e8f)) (q (w 0x3e3e11d866c95af 0x26327c8c4550aad 0x73410b4f93839e 0x14c07781229f2b) (w 0x3e6607581209f2f 0x12c27cdc0ff0e7d 0x3e76677873f0742 0x12b27cfc423156d))) (q (q (w 0x94c0f14fa19be2 0xfc27d1c209041a 0x8227d2c4f90a0e 0x1abc37c4fa7806a) (w 0x1ad43694fa98dd6 0xfa43ac8fa29f57 0x3ebe2d386909f5b 0x6de10481b70415)) (q (w 0x8961a382250ee5 0xaac3b143478466 0x16962d286908ee7 0x24ea7d8c53907e1) (w 0xabc450493b85f2 0x20ac42a883305f2 0x1ffc49d88329143 0x74c490493b90a6)))) (q (q (q (w 0x36ec3af4fb3873e 0x3e2c586894c9b77 0x3ed649d87e8961b 0x308a7dbc1f50b89) (w 0x2fee3768bfb0bfa 0x832609c0111825 0x3e8a611c011002e 0x108c3324fb98ea6)) (q (w 0x1ae45d04fbb8836 0x108c35b83e89743 0x8327dec6ff0dfa 0x8ec3084fbf846a) (w 0x18460d487a7058e 0x6a415281a3116d 0x3ed67da882a916f 0x3f0635c83170df9))) (q (q (w 0x9f4105825d0cd1 0x172c3218b288cd3 0x3f163c787969f87 0x1d7a3cbc7970d21) (w 0x16827e3c28104fa 0x3d627e4c6150bc2 0x1d640f14f59866a 0x3f2e1ca839907d2)) (q (w 0x1b4218ec31d0d21 0x2fcc4154fcd8d12 0x3f3e0178fa697e7 0x12c4018802b0411) (w 0x1c944244fcf9f9e 0x860108dbc9fa3 0x1c644244dbd8b3e 0xb1a7eac8551fa7))))) (q (q (q (q (w 0x1cfa7ebc1a30672 0x3dc2584fd98552 0x75c37a8c589fb7 0x1c3237ac2e105be) (w 0x190c76d4c598c86 0x15c1e64edb8b02 0x3d40614fdd8736 0x18bc3cb40c38276)) (q (w 0x1e043a7413b8de2 0x1e5e34985988de3 0x2ea27efc5cb0b31 0x541044ba981ee) (w 0x3f8672f873f0036 0x3f7a7f1c1d70749 0x9f43364fdf8b02 0x1b5a7f2c6650c82))) (q (q (w 0x2482550cb711542 0x3ae43134fe786be 0x30ac75cc6eb082a 0x3ae40b84fe982e2) (w 0xd4c35e8fe89d73 0x2a862ff8aa09fd3 0xf3a7f5c27f0ec5 0x248c389405180a2)) (q (w 0x3752491c6970562 0x1a241604fed8e92 0x35d62e88d749fdf 0x2d4a7f8cfef0da9) (w 0xe6c2584b538112 0x25c04c86269fe7 0x1c42313c1710dd6 0x3fc7f94ff58c5a)))) (q (q (q (w 0x323e49e8c8e9fef 0x23c638c89ad11e1 0x3fe614682930459 0x4827fdc0eb1a11) (w 0x1ffa7fec0eb0302 0x375c4264fff832a 0x400e26f83f0a003 0x37527f9c0fb1fe5)) (q (w 0x1c2a6eac7530afa 0xf0421a9005886e 0x285421d8544a00f 0x24f44d9500996fa) (w 0x157c22d87d29367 0x1bb2805c17f0326 0x26f449e4245848a 0x403e07587e8a01b))) (q (q (w 0x1a02808c6b30999 0x19ea809c47b0bde 0x40562eb86430526 0x405e6d9869b1679) (w 0x2ea480cc25903c1 0x18dc37d501b9cbe 0x407e1fb83d0a03b 0x40866eb8aa31d45)) (q (w 0x15d2811c2390581 0x1c94429502588d2 0x40a631b8666a04f 0x1e5a80bc5d7202d) (w 0x1e5e65885e30c2a 0xf2a815c7550f21 0x2a8c2e1502d87ee 0x40c60c18c5ca05f)))))))) (q (q (q (q (q (q (q (w 0x984819c23b0ed9 0xb3c4cc8950a06b 0x40e676c821aa06f 0x48281dc1bb1411) (w 0x12042bc503d81e2 0x4106326867ea07f 0x32c2567c04d159d 0x188c11650438e4a)) (q (w 0x411e4fb85bca08b 0x41262cd840d0c51 0x3b22825c9f905a9 0x2a64814504d8e6e) (w 0x413e34486faa053 0x414628e839f0965 0x18cc829c1db0b59 0x3bbe3028eeea0ab))) (q (q (w 0x3a6a82bc62d1735 0x107c33350599cfa 0x2c246da505b8cda 0x110c7a687cea0bb) (w 0xfc23e7c5751a22 0x40e227bc4f70a0a 0xad445c84371ff2 0x14160f68db3202e)) (q (w 0xf026d9c3930959 0x405e1f083e5085a 0xef281cc62d0b8d 0x2a7c006505f8c9e) (w 0x418e0e782e0a0c3 0x1aaa832c43907b9 0x1ec430750678bce 0x3e867d085568f63)))) (q (q (q (w 0xbc2834c4750af1 0x1d54764506b8202 0xe7c4c9506d9fda 0x7744ca506f8742) (w 0x40e61c99038a0e3 0x892478c50911e1 0xf3a839c317046e 0x26b4374507588ae)) (q (w 0x41e66278cdea0ef 0x1eca45bc1a7116d 0x2c3283dc6ed0bfa 0x2bca83ec4af01be) (w 0x179441d507f88ae 0x10ec5be5081906a 0x41ba841c6bd0e1a 0x12ba842c9811d06))) (q (q (w 0x1cdc7e3508781fa 0x422e6f387d2a113 0x37ea4f2c19113c9 0x1d547e34dfb8322) (w 0x2a42846cfa3041a 0x29fc4264fd79fae 0x424635f83f0a11f 0x250e16389430f4d)) (q (w 0x171a849c44917f1 0x2ad441550958c8a 0xe240e3859c956b 0x425e02285c48713) (w 0x86c04481290a09 0x19442e1450583da 0x426e1358aa8a133 0x4252817d02f0b89))))) (q (q (q (q (w 0xc8417650958756 0x4052191cff90646 0x27b484c50158c3a 0xe044d55099845a) (w 0xabc17c82ce9357 0x30d449686eca13b 0x427e37486930d82 0x428630e82410cf5)) (q (w 0x1bac62386931869 0x42963228d12a147 0xfc2853c2650cf5 0x192c6ef50a98c36) (w 0x19e2855c9ad06aa 0x9c485350ad8c9a 0x42be00381c8a14f 0x42c66e7823f0b35))) (q (q (w 0x338a81cc1cf2071 0x1abc83c4ce38b96 0x19446ef50798d26 0x41163609044a167) (w 0x144631085110dc9 0x49285ac8b70581 0x411437650b780a6 0x3f72822c9ad0dd2)) (q (w 0x9145044fdd86ea 0x64c09742458c46 0x142628490449413 0xb0285cc6511551) (w 0x193c45f50bb8346 0x42fe02b820aa17b 0x3b2a04fc023013d 0x175484a4ecb855e)))) (q (q (q (w 0x396e17e8e5aa12b 0x4292716c7251c59 0x122474350a58baa 0x30e24580c29d0f) (w 0x952855c7172155 0xc80d425583b6 0x3f2e1cd8fca8007 0x127a805d00b1281)) (q (w 0xd4c28782cf0d3a 0x43063918d30a037 0xf6a183c30711e5 0x264a861c3750726) (w 0x24b2862c44d00be 0x26b437486ed0d82 0x431e1ae8ee2925b 0x26ca864c69705e9))) (q (q (w 0x13463e50cb808e 0x433603a83e298fb 0xf32867c23b0ccd 0x1902862c3cb218a) (w 0x69c1624f279e4e 0x434e03c8130a1a3 0x16042e6864f1439 0x435e3908d3ea1ab)) (q (w 0x86a86cc93f10c9 0xd2c4cc8ff903ca 0x428437344cb8996 0x3814321893d0c3a) (w 0x1bfa373c6bd0e2e 0x147c4c08f112072 0x16046e88ce29e23 0x436e1d9800c9ba3)))))) (q (q (q (q (q (w 0x1c5c70290151279 0x3fe44dd9098a02b 0x26ce17e89b29377 0x18b417a835d0dfd) (w 0x37c2e285c70d36 0x147c4c084af0726 0x26645d8822ca133 0x437634986e89763)) (q (w 0x250a86fc3c70abd 0xaa416249438352 0x1e9e2fe87a6a1c3 0x32ba0f1c02d03c5) (w 0x37446d150e3870a 0xfc26d1c5cb0c2a 0x238435250e586fe 0x61c67050e78d96))) (q (q (w 0x213c422845521d3 0x43b63238680a1d7 0x2d0e35e8b4311a5 0xf1c67884891301) (w 0x157a877c05d088a 0xa9c16250f19812 0x12245c4508da11a 0x3e627d0c5571f42)) (q (w 0x7c411650f3830e 0x43de87987e8a1eb 0x3dba87cc1a71f45 0x212c2b881a90a2a) (w 0x1f4c28090e308fa 0x5c27b7c849108a 0x43dc7b750fb8126 0x1840338f9902fe)))) (q (q (q (w 0x205c41580eb0246 0x16042e7897a9edf 0x43f621780b4a1ef 0x43fe310838b0b3d) (w 0x440611c82310cd9 0x36027b7cf6f0fd1 0x9240e6510385fe 0x8b20e6c2151d6a)) (q (w 0x7b470a426784ce 0x37241138f949c2b 0x171c45c8a109b93 0x229c37c835d0c5a) (w 0x284628f90990d0e 0x42ca75ad0f31091 0x140438c88f11686 0x18b477e84b29f2b))) (q (q (w 0x3e5442a8e850a66 0x20ac0758ffb0ffe 0x426675a8f6f03da 0x12bc02e8e5d19e1) (w 0x3ac74385330246 0x1ffc7ca88550856 0x177442285d7109e 0x1002859c5d11096)) (q (w 0x10063008377089a 0x14a424486b70999 0xccc19c8762a1e7 0x38dc1bc8928a20b) (w 0x3fec85949298362 0x122472e8790a167 0xe4272ec4af16ae 0x42cc75a51078806))))) (q (q (q (q (w 0x3ad67b790991056 0x163a7b7c1871305 0x1a546555099802a 0x20ca859c61b1776) (w 0xad417a4eb59d6a 0xa9c1615109927a 0x3ad675a87e8a217 0xd742e4869b05d9)) (q (w 0x243445383930c5a 0x14cc886c4af0966 0x18b456084aca21f 0x3c4a888c6ff114e) (w 0x3c4744862d1dfa 0x3e02744c0f11f0e 0x9647bf8237062e 0x3b441708e5312ba))) (q (q (w 0x3bf607882a51232 0x27346e290391219 0x24641008efc9f0f 0x394c41580f1054a) (w 0x3e1a100ceb50b46 0x1fa275ac51f01e2 0x229c78842018402 0xd42594f118a3e)) (q (w 0x39fa7c3c0ff05c2 0x143c83b50399efa 0x7a449687fca0ef 0x3fe4716511383da) (w 0x1afc2e1864507e2 0x38b62eb86930d82 0x44563fe8ec52041 0x17142e1843707e1)))) (q (q (q (w 0x1afc25189ed0716 0x17442c086950d82 0x12945a388cca22f 0x3bfa5a3c50f125e) (w 0x1a4c34b86af189e 0x172260fc6af183e 0x12cc316839314ae 0x3ac0fe86931d0a)) (q (w 0x446624384ae989f 0x2d14206911b8946 0x3ac2808c4f0dca 0x445c3744c4f8b0a) (w 0x14042c08245222a 0x18b448751158ba2 0x243e6eb8ea30726 0x328288bc501222d))) (q (q (w 0x2b941f882170922 0x408470a843704d6 0x17442c08dd71d46 0xd344f68d6d1066) (w 0x445c37486e50a22 0x16042e88245222a 0x1bbc2538c4f1096 0x916280820101aa)) (q (w 0x12cc31683931d75 0xd541a680eb1d0a 0x175c2808e2d0dd2 0x140412291130ffe) (w 0x14cc424820101aa 0x9ae0d48b3a848b 0xfc2288c0d50ffd 0x7c428449ed8716))))))) (q (q (q (q (q (q (w 0x2d240758833221a 0x7c449645098a22 0x3ac419910d1677 0x14243ff8501189f) (w 0x80406a83130a66 0x2d1a122c2451092 0x20cc0f68a110ba2 0x7b450845098ffe)) (q (w 0x185414681cc9943 0x143c6e5892d2226 0x32842eb87fd061e 0x80406a85090bae) (w 0xbc77041cd848a 0x49474789830846 0x61c4558e871d0a 0x147c2d1884f01d6))) (q (q (w 0x1ffc2878c4e861f 0x734189830f0a3e 0x736122820101aa 0x3892122c5d71941) (w 0x108c612430f8722 0x1426259890d16ae 0x24bc1d986991679 0x212a59ec5dd117a)) (q (w 0x3ac215890f1cba 0x2cf406b884f108a 0x1cb441985110a66 0x2cf610081cd0dde) (w 0x2d5c0e78fc712c5 0x21140758ba1221a 0x35c2998817109e 0x3a2c5338948984b)))) (q (q (q (w 0x121c2d1802903ea 0x124445e83f10832 0xf0c2528b2506fe 0x140406780d7184a) (w 0xc4c10086ef0e5a 0x3f4459e81cd1066 0x9144194949839a 0x299e377854f0e5a)) (q (w 0xbbc747835d1f79 0x12bc06f811b19de 0x24bc34e84871302 0x147c06b80d50ffe) (w 0x252453383131066 0x3ee20e6c201039a 0x47c1e849498e6a 0x299e3bd837c823f))) (q (q (w 0x2cf6033897516e5 0x42da612c3f50799 0x12245ea4c4f81de 0x2794257890d0846) (w 0x20aa6e5c51f0966 0x7c460f41cd839a 0x12bc13088a69c4b 0x372716c509121a)) (q (w 0x2d2c4154ea383aa 0x68c6f541cd839a 0x176c8734ebb8352 0x3ee465088329f73) (w 0x1f0c2524fb98bb6 0x3ee40e64fbd94ba 0x1c8c6a08b489f73 0x42de0e688492043))))) (q (q (q (q (w 0x2f92873c1cd21ae 0x3545f2c4af090e 0x46c4c251138a3e 0x46c28f8a28a22b) (w 0x143c7de4a29a226 0x176450881f50ffe 0x1f12514c0d51452 0xf8c1f2849f0766)) (q (w 0x2b9400647c58bb2 0x129400f86990926 0x1f162ec87c5093e 0x444c88a88f31069) (w 0x804514883f0616 0x28a68738fb9039a 0x41e40f890770ffd 0xc2c28f80d51422))) (q (q (w 0x28a46dc87210ba6 0x3ee410081cd21ce 0x42dc07891129453 0x73486b8a290402) (w 0x28a686b9020839b 0x20aa6dcc43107e1 0x26418741cd839a 0x143c0b890fb0c4e)) (q (w 0x1ffc7ca8854861f 0x3540e688331092 0xa9475d46278402 0x3e561ae88d09d77) (w 0x1af447886510e1a 0x1ffc42488550e32 0x189c10080d5039a 0x14046b68b488c4f)))) (q (q (q (w 0x148425748f18e32 0x1444497848701d6 0x2b52100c2010c4e 0xbc84945118726) (w 0x385c092855f1d1e 0x61c29088ab1d0e 0x61c4b6462781d6 0x3e567ca8e0495ab)) (q (w 0x3ee61f583ed0a89 0x2ba7dec2011055 0x142810c023003e 0x1224257405188b2) (w 0x18b45cd86e4a0ef 0x19ac3048f769737 0x1e447e3844d0cda 0x1cdc07d8b568c13))) (q (q (w 0x3ef67de87e89eef 0x36c83cc0170581 0x32862ee8ca0a127 0x2fd2784c48b1e11) (w 0x2fd6747855f171a 0x42de1b381d11319 0x110c4f6843b0ae1 0xf41e885fb0b92)) (q (w 0x7d4098804d15ca 0x12941ba83c3020a 0x444e01188c2a1cf 0xee42e4843f0095) (w 0x2b4458890e68097 0x32e417e8905109e 0x2b443e94b1185ae 0x4c44828199109e)))))) (q (q (q (q (q (w 0x2c44006801f1b6a 0x1a6434e850105ae 0xdd459284910926 0x12c1f84ad1995e) (w 0x7d4422807506fe 0x3468788448097 0x32bc2808ad10096 0x2c9424884930d32)) (q (w 0x2b4629988548097 0x121c02580df095e 0x12e4248fbd164a 0x20cc588ce7110a9) (w 0x100e2018db89b6b 0x1d92025c04b1b69 0x2ea478486f504b2 0x22dc24580f71cbe))) (q (q (w 0x257411b82a50f32 0x3fc5c346f59232 0x1bd615286f501ff 0x754254873d0275) (w 0x80c7e082df1752 0x69c37a83611c96 0x4ee15289190f32 0x38cc254c47507e1)) (q (w 0x1c9428085791c52 0x427c1918504970f 0x175c0f682fd170e 0x1eea191c7250a02) (w 0x35841ba85058662 0x368c40b884b195e 0x129c39285010646 0x12e6da804b1f7a)))) (q (q (q (w 0x9aa539ca7312ed 0x32c437288730bfa 0x35865b387ba9753 0x30c24bac9750f75) (w 0x36439e4c318eca 0x12c4244da381a2 0x28a4424404b9056 0x368c882404b8096)) (q (w 0x36e615289769b47 0xe142f08d9d1a41 0x36471b4d9d8c2a 0xb1c1548be29c6f) (w 0x427e27d8cce9c97 0x19fa873c0d52079 0x3ac6855115885e 0x3e1c1b28f80a22f))) (q (q (w 0x14847fd8be4a23b 0x13ac676511f81fa 0x212c2ac858b0b1e 0x60c1ba83850886) (w 0x17bc3ff83e107c6 0x1224422892f0112 0xe7c1cc85a7090e 0x371425984af0726)) (q (w 0x3f4290865d0d96 0x156471f88168ab3 0x148407e911f0fd2 0x90488a4559909a) (w 0x378c49e898f0dc6 0x1af41f890090c92 0x24f41b7861d122a 0x153c2538e332012))))) (q (q (q (q (w 0x15662ac88331642 0x172c6e84ced9f2a 0x1a741764dd18c2a 0x290488ac4a11f2b) (w 0x448634584aca23f 0x1eca891c18d2079 0x5c74f512596ce 0x1a2c07e82c10586)) (q (w 0x2a9c44d84b30d1e 0x1a2c56d4e9f8732 0x6843be4adb890e 0x26643258a14a24f) (w 0x44ae1ae8de0a253 0x20ac07e85212252 0x44ac50a5129909e 0x13ec1f8864901fa))) (q (q (w 0x213c8948b211856 0x124434f4c2b8a42 0x1874120867ea253 0x8a41b8512b885e) (w 0x73c58e512d844e 0x17ac352512f85da 0x44ce1298bcaa263 0xa94797897912ed)) (q (w 0x1e5c35f89ec92f3 0x1a3c57c47979962 0x129289ac1d705c2 0x1af44698b45081a) (w 0x75c50b8d2ea26f 0x2d167dc8b449a5f 0x20744398f2f10e9 0x1a545d4482f905e)))) (q (q (q (w 0xdd43d94ba99ac2 0x1a542fe91249e5f 0xcc437486ed1f73 0x3fc6d14ba99752) (w 0x44e615290b71232 0x1a543468df91955 0x6a42808d6112ee 0x2b647dc86e89bf3)) (q (w 0x37e62808df90662 0x19246ef912b131d 0x44ae29c8d169f73 0x2fea4a9c0fd12a5) (w 0x1eac42a4bfb96ce 0x32bc01282d0a277 0x44f615782f91e1e 0xb4289fc4871da5))) (q (q (w 0x1a7430d8ce7173e 0x140459288cd195e 0x12cc5638b1c973f 0x122444d4ac78732) (w 0x2fa67dc8be899cf 0x40ec7fc8d8d0459 0x178c30a86930d82 0x3fe685488cc9b1b)) (q (w 0x450628090a99c66 0x15ba8a1cb2107e1 0x45161f8854d08ea 0x129c2808e332286) (w 0x192c7a78710a287 0x14e426f8325045a 0x1f3a8a3c3f10922 0xc94418835702c2)))))))))) (q (q (q (q (q (q (w 0x124429c84df1a2e 0x2d0c8a3882d07e2 0x140435e8b21122e 0xd5c855883282c3) (w 0x245c24884df064a 0x2c841f885011686 0x24732435790aa 0xfc424884df028a)) (q (w 0x2ec4115892b1642 0x51642a85011caa 0x514809864b10a9 0x140472a8bb1051a) (w 0x14047199144828b 0xe4c630892c89bf 0x1f3e25987ff109a 0x137a416ca771099))) (q (q (w 0x153226fc6ef094e 0x140446048319182 0x14045af8854922f 0x1a745ad8390925b) (w 0x140424f8303195e 0x3b1446586e88607 0x1a746f1912e96b7 0x21345ad8b250d2a)) (q (w 0x39c441989070646 0x129c08c8b87032a 0x212c422850103fa 0x3fec07587ce8647) (w 0xc8c3f4853314ee 0x211449685011056 0x1e5e6c687968647 0x28ca3e7c1d71465)))) (q (q (q (w 0x127a5adc1d70732 0x14fc2b78431117e 0x7cc1dc85c8970f 0x12244c94c618ca6) (w 0x363657c8e49198e 0x128c2438df716f9 0x3b160788ed106ba 0x310c07585152235)) (q (w 0x404e5a186bd1066 0x3c4c53d835d1fe9 0x118c2b750ab81e2 0x45160788124a237) (w 0x1fa48a3cf2d1065 0x7c21e80b0a293 0x321404f856f0336 0x32bc2348e290cea))) (q (q (w 0x395428090a9119a 0x19d6243889a813f 0x2f0a2c9c5010b25 0x25dc3be83771e2e) (w 0x2f0e2be81a91a3a 0x12ca72ace551761 0x42a607890ab0a2a 0x18b448a90a11bbd)) (q (w 0x393c2fb88330bfa 0x1a842d189910efa 0x205c422884b0352 0x15145f4893ca143) (w 0xd744688e331066 0x42844268d171c0a 0x18fa5f4c6bd094e 0x226c3db81d317ba))))) (q (q (q (q (w 0x2f8c39a8b1d1c9e 0xb1c34780bd0032 0x17f448a833112ee 0x2f4c68e877d07fa) (w 0x2f62be86ef0352 0x245430e8ddf1065 0x1974615461d8662 0x24f47199008a143)) (q (w 0x20ac61b90a11066 0x2fa65f48849094e 0x22c444d82db114d 0x20644138a53154e) (w 0x20664c8881d094e 0x2042413ce71104d 0x12bc6d18adb0a1e 0x39c446880fd06ca))) (q (q (w 0x6a43cc89772013 0x129c7338f87104e 0xd1c6114827854a 0x44e47e08f0901b6) (w 0xa9407f851f216e 0x209c0258874a157 0x2f0a40cc2bb1032 0x393c34784890c72)) (q (w 0x1b2c42288279136 0x129c733881710aa 0x3647bb51398cba 0x13844a1914b81a2) (w 0x45360c1855b17ea 0x17f407a8bcd01b5 0x2b6c3728fcf095e 0x143c59d8943183e)))) (q (q (q (w 0x45347de87ff0232 0x129c733884d1066 0x211415d88550352 0x2f0a59dd139102e) (w 0xde429483e91fb2 0x34745e9882707fa 0x12c20c8875105e 0x21645d48a2310fa)) (q (w 0x1b2c40c8b3b103a 0x212c15d8be90cba 0x209e5f48b109033 0x2d5c05d80c10185) (w 0x3c3c5fa800f1eee 0x4647da88330306 0x2762061c51f0d96 0x24ac3ff87e90306))) (q (q (w 0x209c40b882b0186 0x21145f4881910aa 0x13ac2b040c39092 0x33ba413c44b1033) (w 0x124c65f482f81a6 0x41ea59dc49f0262 0x3a3c2ad8be309c2 0x6a467690089753)) (q (w 0x25dc07f85210f32 0x17f45394bc3854a 0x6a437488d30662 0x40344194a738d7a) (w 0x21342ea8e050c86 0x29cc27085570886 0x141205ec65d017a 0x3f3c05d8ba917c6)))))) (q (q (q (q (q (w 0x13844a18adb095e 0x14160d48e8f0ab6 0x2f0c29080bd10a9 0x428205ec8171056) (w 0x3a4c72a49438576 0x24f46ef90830c96 0x30dc4a18833184e 0x30c25380bd10aa)) (q (w 0x4640e6884c817b 0x26443cc89772156 0x6a415d86cb054a 0x2cee6878b3a839b) (w 0x143c59d8d0f0f59 0x60c0c387ff0fd2 0x7344198ba982fe 0x73628f83c30a0a))) (q (q (w 0x3c3a282c82f1bf5 0x3ac6e5482f9a1e 0x156c270882f0fd2 0xf0c32e8e8f0abe) (w 0x20ac73888330a3e 0x20cc5d48817039a 0x212c06180bd1ce2 0x1b2c47640bd9092)) (q (w 0x3272061c5850cba 0x2f0e06181cd89c2 0x185448a8dd10ab1 0x2f8c0c1881097c7) (w 0x20ac5e180c30a1e 0xfc47dc88329787 0x185442a8943122a 0x30c27d850b1786)))) (q (q (q (w 0x3c241b090b48187 0x22c248ac2a501fe 0x21344228aa7185a 0x37441c289151066) (w 0x185475b82bb0946 0xd7448f83310d2a 0x147c65886af0dfa 0x11b44f649438186)) (q (w 0x1f4c14784a30cfe 0x1e6c3e94bc3831e 0x19fc33c828f0bc2 0x374c5e1855f0886) (w 0x18b44a1882b1caa 0x1a5435786bf0df2 0x147c30a8cb1123e 0x2ff445b479b8186))) (q (q (w 0x3c2448a82c101fe 0x60c3ff4915854a 0x156a4a1c50f123f 0x13842878bc3923e) (w 0x30c28f879b17c7 0x211205ec0bd102e 0x9e405a40c39a42 0x2fa6147822c8f37)) (q (w 0x212a05ec0bd1091 0x20ac2fe833104d6 0x78c103426b902e 0x694140877d041a) (w 0x78e4a98ba10eca 0x20ac1988d611095 0x9ac3728695102e 0x2ff689b885484d7))))) (q (q (q (w 0x157c5c4875903c5 0x78e28f8251171a 0x2ec442785fd0306 0xd4440b8bfd1096) (w 0x197c0f14c279ba6 0x1be40c1851f0abe 0x147c61386e50d5e 0x205c4278bb117fa)) (q (w 0x9ac6e983511096 0x14845e141e3817a 0x78c135c4e10a1e 0x1af413586e883c7) (w 0x63c3e4426b90aa 0x2fec41547c98fca 0x1ba42fe8695224a 0x147c5f1884b0dda))) (q (q (w 0x78e0f1881704d6 0x21c2438db307b9 0x2f4427426b9776 0x3fc06c873e9763) (w 0x2e2478482a512ba 0x2f8e49e90829787 0x2fee4c18d6d1089 0x2fea5fecdd31055)) (q (w 0x7340f18bb10a42 0x3b8c56b876297f7 0x13347d086850d76 0x155c22a8bc30912) (w 0x68c4ae814d02ae 0x1cd43c2873f0e7a 0x3fc16081a71e12 0x4cd854a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,10847144930335655264275),(2,220453289377796),(16,98967322140813),(37,9372085527155850346583),(40,508946894765039623),(69,8412530502476195242009),(71,4612140924325849178129),(77,66498963782546637051805829),(78,1144052860663341242),(79,348491185451045348006409484056716154994840),(85,4685981960860659916841),(94,77380587593328230988193879),(97,15369650248),(101,968373436022988947),(109,1033125766064871882756),(110,1918587496001439842308),(127,391843407506776071),(137,117659959230615),(138,1121500773102297223),(143,2951807851951936446485),(157,314470925342898921741421453332),(161,9224371956933029240979),(162,5192923329040899391451792621772926),(176,348491518001453015612430890111479809761305),(179,140202162593949),(219,88255274414892394825711620),(230,121502545141792),(241,633901773084929522338835996759),(255,1040453574142902404),(256,76473081297118850762317849),(257,69826370846779),(258,30239858483222),(263,1121523314164293729),(273,118209782145156),(274,4575067281746162974748),(290,72846303851795110653861975),(298,56628540219439),(301,30239925592079),(303,14765629641),(307,105015844151468),(309,5131964674745080064610038390177879),(334,1080968925809049744),(335,131953274978448),(336,139653010940118),(385,626466576952074130418507784345),(387,1121523314298626201),(388,136904768397465),(391,626470203840195417751300579473),(397,4169401049958951755801),(398,441397847687389234),(401,42540427911503047814777599203290194007),(405,124258908332187),(406,100064081977441),(419,4575067281746364317724),(427,633901773564549392749592297526),(428,138551150149807),(441,1144015472704266390),(445,3320765255824928448516),(452,8560320698774204096645),(472,1044949476249747589),(475,999917328669024391),(489,68725987065885),(500,224306412503116),(512,4169419074803425943564),(513,131406270963909),(530,38387453479846891496267846),(532,968384434159108228),(533,572019280922140745),(551,222657480679500),(559,53332622934041),(560,33853465129440271045066768),(565,123709689569425),(572,72845344589573134576918664),(582,1801492083522560018),(596,1085491219885859022),(613,626470506219152213656863056008),(614,18777313066952514652882523439881265181),(621,1794203),(623,77380587593328783294193751),(635,139103322218702),(642,1012664271796484851979750924305),(644,2576143349063638848935082510696452),(648,116011832107030),(658,53331683303456),(675,15302459539),(676,1144037465621504206),(677,68726255394893),(682,68725651243067),(684,633902378470253128615815995445),(703,213861857525859),(707,37782953708079925550268453),(713,1153060609539743969),(714,1049450876786745509),(722,4501505510174121058354),(729,77078319244940828349309135),(734,563017031214735452),(772,980486898678163469707078221865),(776,901257829432690471489281269780),(777,37480722248671019093557292),(782,77380661434357071900811318),(787,37480869809111157063196676),(812,1080995317645164735),(820,4169450593401734242312),(826,950316152532951113),(870,563009333827764284),(878,138004615635100),(883,9408979020804318355639),(888,2662693),(890,38386604767472320273260564),(899,9482635382813418438847),(920,213856219611140),(921,69822679662617),(922,216055242866692),(923,218254266122244),(924,633901471333153050184327233708),(925,213858904293420),(926,222652312633348),(927,224851335888900),(928,945855437886111891),(931,56630687752199),(932,56631425687559),(934,3252517),(936,3186983),(938,3252519),(940,3350823),(941,216057927548972),(942,213861052039244),(943,217707194990636),(944,216060075294796),(945,222105241501740),(946,224854020571180),(949,3350833),(950,2250764014361342476316),(951,3219773),(953,1819484489450373164),(955,68725651234845),(956,4422080338314117699579800034803847),(958,59380540940324),(959,3252549),(960,3318085),(963,3252551),(964,3318087),(966,220458121805900),(967,222657145061452),(968,217709342736460),(969,224307217989731),(970,216060880781411),(971,77380587638373577205186729),(972,454893802491289620),(973,7674566190327676338225),(974,3318097),(975,30239925518361),(979,1067408640581115924),(980,3285359),(981,140204713058529),(982,100615582834820),(983,1031432077814243388),(984,33853944789819433645621292),(985,486444289657053225),(989,454900949786730537),(990,1148541615004664012),(993,110514140233862),(994,1121523315573915849),(995,14765596806),(996,5756068777312087449624),(998,756683907134595081),(999,3800421130838347161625),(1002,900803498021822473),(1033,833250047327371304),(1034,75264155684704446714396840),(1036,436893149487693853),(1043,436891499951816733),(1044,105015844151461),(1046,1035897739122647065),(1047,68916889190750437724455065),(1048,1144036915664306382),(1101,463922444504809545),(1102,1148540514956067020),(1103,34088551858201),(1104,689133214815928372),(1105,69827377741886),(1106,69827377741879),(1107,69825297276990),(1108,110511187443849),(1109,53332152991769),(1110,1148536116574019782),(1111,463909248217432086),(1112,463922444504735766),(1113,69827377766455),(1114,563003286044123168),(1115,314454301432251563378183651334),(1116,1071984270166614182),(1117,572025879736934462),(1118,139103322054790),(1119,1153061708313116883),(1120,1802459),(1121,8117549265122436989068),(1122,67624126308374),(1123,572008833883758614),(1124,51682885394454),(1125,2056412),(1126,140754468831452),(1127,34088551882774),(1128,47832917008437),(1129,1153061709319864540),(1130,69827377725500),(1131,14094508165),(1132,16845971589),(1133,136901614051368),(1134,101715094208552),(1135,141304224751712),(1136,141303955292256),(1137,101715093651496),(1138,60480052568134),(1139,141304358969468),(1140,141303955308668),(1141,1153058409375014952),(1142,990861195576475748),(1143,33854018585810625662386222),(1144,1148557009308360905),(1145,136904701452472),(1146,8191322751502737924134),(1147,9408979012007419617453),(1148,140204713124072),(1149,64987179143083960426365063),(1150,141295700902008),(1151,128101158518824),(1152,128099816112168),(1153,8707894651363880632489),(1154,101715093667880),(1155,101708449775640),(1156,1040449725517078678),(1157,101712878960664),(1158,572017632124526614),(1159,69823915515782242878865495),(1160,101716972601368),(1161,124809670926537),(1162,38386863152496490314113065),(1163,16980386011),(1164,30240126828564),(1165,69826371133495),(1166,136902688039081),(1167,10469777441),(1168,3320765255823988736044),(1169,77077913330979720920457388),(1170,103366442524819),(1171,1802455),(1172,454903698095767557),(1173,140754468380829),(1174,1139543211977072766),(1175,16980263069),(1176,121510666289309),(1177,14832746653),(1178,13758963869),(1179,572010484829126688),(1180,8781695141206178586793),(1181,815235653515526172),(1182,140200551833772),(1183,1148557009912398008),(1184,88521223381088),(1185,139103052767265),(1186,1013396238090027144),(1187,69825498669118),(1188,252556090025577527100190015492),(1189,9445872500154973159629),(1190,572019281996005438),(1191,14631452878),(1192,9298019301845659697308),(1193,69825297309751),(1194,1153058409375260853),(1195,98409981984790),(1196,563017030140600349),(1197,14094549149),(1198,32989040254996),(1199,562980193548083220),(1200,130306960736462),(1201,328789163828887577),(1202,1017935026519163058),(1203,13826072733),(1204,14027432132),(1205,574464933982412659306904363028),(1206,328785314934104086),(1207,121508719468666),(1208,136904768299161),(1209,14899929238),(1210,990847447385677865),(1211,454896551270432809),(1212,633901773896041289189075361833),(1213,1044961022799585444),(1214,68725651243059),(1215,105007051849766),(1216,572010484829143110),(1217,508960090515644448),(1218,4685981954812271992864),(1219,62871559102898836482433156),(1220,127005875298344),(1221,9187523483888545759384),(1222,34088551882790),(1223,1153061709319880926),(1224,463926290647785513),(1225,3320765255821304053764),(1226,2140029502323630850052),(1227,76171182117838041390874820),(1228,139100905971886),(1229,14094467165),(1230,76171182117838041390874757),(1231,563012082606932016),(1232,508960089106333764),(1233,32989040255012),(1234,563012082606768164),(1235,101167352160420),(1236,99517816225964),(1237,9335097462319832735945),(1238,139100905914525),(1239,1126024165750956215),(1240,137997232881726),(1241,9408663730893022765206),(1242,1139534965237235890),(1243,90713266470932),(1244,508960090381426720),(1245,348491517758056674844917771386238482727081),(1246,9445818464106941382829),(1247,633901471333153050184327495884),(1248,140204578291884),(1249,508960089106333704),(1250,4169401049959085973529),(1251,360328107062009881),(1252,3800452665382795665433),(1253,30240126844950),(1254,4685909891719534927897),(1255,594266229667752448791673356313),(1256,47830903496712),(1257,53332152623112),(1258,436896997510029337),(1259,756658069551259673),(1260,391853302507372569),(1261,15369732229),(1262,83015275585544),(1263,508960090515308561),(1264,114905475416096),(1265,103912238432348),(1266,436871705521209361),(1267,328801260268757017),(1268,563017029805252677),(1269,846777897297813668),(1270,125908712800453),(1271,130300517498972),(1272,136901480063140),(1273,436899746758729745),(1274,495452588020785190),(1275,67627213692996),(1276,103915996954781),(1277,103915996954652),(1278,563012082607030332),(1279,1157565308677881968),(1280,136904768413877),(1281,101167217918125),(1282,1121499673590669476),(1283,1121527164602982497),(1284,6789108968389319205000),(1285,391858252256043033),(1286,85768416796697),(1287,69825297104947),(1288,70126220757660545743331415),(1289,247715573369208839),(1290,1153061709319880894),(1291,105007051751446),(1292,238708374114467845),(1293,328780366661976069),(1294,9408961004756541432034),(1295,1720413),(1296,139103053660364),(1297,16980353230),(1298,14161068164),(1299,136904768397481),(1300,139104932913377),(1301,8855337961074476171289),(1302,136901815623861),(1303,1761476),(1304,391851654179504150),(1305,391851654179504153),(1306,328785314934104084),(1307,1044961022799282309),(1308,454892702174330888),(1309,47833453846550),(1310,3726571094801937383449),(1311,118211593625623),(1312,108312969494662),(1313,562980193548083225),(1314,62870636653085369849487502),(1315,563000534983155732),(1316,562979093835128857),(1317,572010485164728400),(1318,238708374114582547),(1319,72845455256526777146785932),(1320,5755821029300239540232),(1321,9371909852130196578344),(1322,137454121574547),(1323,127004800630824),(1324,136901614051380),(1325,136904768167988),(1326,16979828883),(1327,7674552683927042113669),(1328,136904768413849),(1329,563017031214342189),(1330,1135011022027194523),(1331,1747451636101980164),(1332,85770296074293),(1333,51682885550135),(1334,53332152991799),(1335,141304358969440),(1336,67626274054214),(1337,77380661434345517834739753),(1338,18135842856281024290144260),(1339,572013783363952665),(1340,60480052420678),(1341,495452589698629654),(1342,508946894765039624),(1343,572024230469492830),(1344,2878034374362090676251),(1345,17047216301),(1346,1044962122512515238),(1347,1121523316177813670),(1348,117657945956485),(1349,77077544414117043620905126),(1350,1135012122142802076),(1351,1013428127752904902),(1352,18135842856281025699545094),(1353,1040455223679312073),(1354,118210789040275),(1355,14430027926),(1356,69827176046639),(1357,60480052568102),(1358,136904567234744),(1359,896317493198864519),(1360,6789217039384729919580),(1361,1144046262788087982),(1362,38387490413869084560539692),(1363,463922444504735782),(1364,8781695141208258961583),(1365,495452588557656105),(1366,572019281996062758),(1367,6789217068524942598277),(1368,69827377684535),(1369,9445746396615486808224),(1370,139104932995124),(1371,69827377872990),(1372,9445818456959444705440),(1373,9445818456958974943392),(1374,905324690909896837),(1375,563017031214735420),(1376,1071983720075149383),(1377,105011884302430),(1378,906210194089666827543604756526),(1379,455617249380772126981486207049),(1380,14093983877),(1381,1605725),(1382,136904701681848),(1383,617055276256231441),(1384,17046429783),(1385,8523251547150365376687),(1386,436889298781020182),(1387,56631426015279),(1388,1153060608667295932),(1389,120953057730596),(1390,5172633490890096238072543470485671),(1391,9445872513900143747260),(1392,69827377684542),(1393,8855401035659521876039),(1394,1044962122310688903),(1395,572025879736934494),(1396,124806919266468),(1397,69827377856604),(1398,75264192600716641195188359),(1399,1085494519158849702),(1400,8449626707038779580580),(1401,360328106927792145),(1402,8523224525002509566087),(1403,9372026932528314458153),(1404,463918595878494230),(1405,1080963973643952151),(1406,1135011021691650204),(1407,1031425481885761669),(1408,1076461478293684399),(1409,77380661434361466324443317),(1410,1148541614467727510),(1411,572019281995890736),(1412,117659959222405),(1413,55617339958271283173154839),(1414,55617339886213690410459230),(1415,572019282331623472),(1416,17046364215),(1417,9482639885311252045960),(1418,508966136420106257),(1419,72846082459336082153635976),(1420,8117414159882596360325),(1421,56631627399206),(1422,463926292795432998),(1423,905331838540906661),(1424,1153061709319905485),(1425,8892371098750475092104),(1426,16980386002),(1427,8892375604550803497161),(1428,1071984270167023814),(1429,131944684003345),(1430,131951059410985),(1431,69827377872958),(1432,9445881516150320775340),(1433,9445881505698315427862),(1434,14430052485),(1435,1085493419378811016),(1436,8412544059460740776073),(1437,990902429678772374),(1438,8117076352521308807193),(1439,77380144857964065217847501),(1440,140202833862860),(1441,1153061709319733421),(1442,5192923331761425220963174599852246),(1443,1153060608935755933),(1444,1153060608935756001),(1445,69824827285557),(1446,1148555906038276252),(1447,9408668240540568223894),(1448,1720389),(1449,8892344063958369771673),(1450,14647106647829904506884),(1451,14647138180724011745284),(1452,824242854582960260),(1453,3800421132487614603289),(1454,9445818456959444811983),(1455,1148550411231920335),(1456,14765047940),(1457,633901773896658357116427010258),(1458,508929300297359377),(1459,14765670469),(1460,4612194980714644938793),(1461,6493974569610130817105),(1462,141303956250750),(1463,5030602148861385268364493989322904),(1464,563009333827960868),(1465,508960089106317320),(1466,508960090381459488),(1467,6789217068520982724676),(1468,1080994217999302821),(1469,31131979875570177766735876),(1470,1153061709319749822),(1471,122602056712224),(1472,463924642386993193),(1473,1787959290313760772),(1474,4685981958111746252841),(1475,1153061707440685263),(1476,1837530776884428881),(1477,563012082607079492),(1478,572010485097168925),(1479,508967237811044429),(1480,138003139313814),(1481,572025879736918076),(1482,144131132672245765),(1483,1135030266031128732),(1484,53332488708128),(1485,77380587633868877461332048),(1486,1153061709117513823),(1487,633901773564562913994103759016),(1488,8523595835),(1489,15089621313624238792708),(1490,1148536116574019785),(1491,9408965499558397796542),(1492,1139521218925043745),(1493,34088551653395),(1494,16980304029),(1495,45633893752854),(1496,77380587516736247843127383),(1497,463926291654434857),(1498,247725470584791078),(1499,8486074293188255211561),(1500,9150431836806961201304),(1501,139102315454665),(1502,1823973793681547270),(1503,572019281996062790),(1504,37782916774036839080493084),(1506,1761373),(1507,906210496653181138927253831726),(1508,167679415926828),(1509,4132331908230449299472),(1510,486444287844851717),(1511,125357748953229),(1512,68916889231292180689322141),(1513,463926292795170823),(1514,33853243727977340482420752),(1515,314470621930798349222781698064),(1516,328793012119535641),(1517,127008492937417),(1518,463924644064911433),(1519,981902929958609095),(1520,178671847522308),(1521,9445881522746383851692),(1522,1139462388609941526),(1523,1148557009375576286),(1524,1085469776657350801),(1525,1459210814321369092),(1526,436900845800652817),(1527,77380661380308928101482672),(1528,59380540940356),(1529,801736402190434356),(1530,119688342051743856322674717),(1531,55531578957860),(1532,2515249074903823188992562502352900),(1533,633901772937103342329892888608),(1534,139100904914972),(1535,141304223744112),(1536,141295700902000),(1537,3726683708984293662752),(1538,56631627014151),(1539,14765711556),(1540,4685909891720273322016),(1541,68726255132717),(1542,436892599463755784),(1543,1918587497101152796676),(1544,247720521641435143),(1545,22542538678277),(1546,631425591586668718407550746814),(1547,454889953395154949),(1548,127008023060630),(1549,122604070346814),(1550,30238717452308),(1551,75868618400830034323161175),(1552,118203875909655),(1553,26391030702085),(1554,364833905914200072),(1556,1148557009911996597),(1557,633902378469672091145690603572),(1559,33853944789827131569438764),(1560,33854018585804027250196524),(1561,68725651497020),(1562,8892375605650314944687),(1563,1148557009375109293),(1564,436900846203641888),(1565,680083678659084313),(1566,360328106927792153),(1567,1148548762098712766),(1568,968389382095954055),(1569,9445881521098123042988),(1570,122060220711062),(1571,9335115471767049961629),(1572,454903699236519941),(1573,56631627382820),(1574,463901000940683272),(1575,391835709717291015),(1576,8191322725117680476198),(1577,132505782591689),(1578,1824027674583752780),(1579,125358420066436),(1580,9445881521099398504638),(1581,8412715214939755036824),(1582,69825498677280),(1583,427876601364160520),(1584,1040455772629491847),(1585,121502545199136),(1586,138001058799780),(1587,563003286043729945),(1588,4612176964119393968160),(1589,1783495277937418316),(1590,140204444623080),(1591,999917328869679127),(1592,68726725247067),(1593,77682892794679637919211686),(1594,8560226109437932347527),(1595,828761849185288349),(1596,70126220951332925597876358),(1597,594281344819665938696702656648),(1598,1044949476248707081),(1599,1144046262788169902),(1600,436892599463739424),(1601,563005485335814217),(1602,1067478469435760772),(1603,17114986961677228093904426061900455940),(1604,56631426162767),(1605,14462814868921438027822),(1606,851249056298344516),(1607,77075810226508335091646633),(1608,140202431144134),(1609,88255311515560969450618884),(1610,68725651431484),(1611,1076486768202145926),(1612,633902378359536630985406341254),(1613,15101305038),(1615,436900845800595473),(1616,69822882498114115143999575),(1617,139104932864184),(1618,140204444491960),(1619,563012083211083824),(1620,141302345269409),(1621,9335178533710866424028),(1622,122601385640006),(1623,16980385988),(1625,5192923331761425261500518847054021),(1626,121504558719036),(1627,6789217058628868055173),(1628,828762948696744071),(1629,69827377766429),(1630,14610226678178284904519),(1632,1035950523265114246),(1633,8486470663288422318214),(1634,1035946125218201747),(1635,508963389319012425),(1636,1049447026616762533),(1637,101165808427143),(1638,8412544059460740776068),(1639,14765744324),(1640,53332488675408),(1641,455617246613719975830416310335),(1642,455617247499303311754627047497),(1643,103912372674652),(1644,8892375604550803300525),(1645,572025879736918108),(1646,1148554810352263352),(1647,9187550532977523703905),(1648,53332153073696),(1649,1085497268072390820),(1650,1121526065091354820),(1651,463922444773285961),(1652,9187519006128649724039),(1653,423386199232012313),(1654,633902378470253055497621397557),(1655,1842020078028251140),(1656,232759931426677612220204130308),(1657,563012082741321796),(1658,8560329699926614810820),(1659,77380661294714143680905388),(1660,125908847050953),(1661,508946894630887441),(1662,508946894765105169),(1663,118210789040263),(1664,563003285842878496),(1665,1126026915805282482),(1666,436899746758762521),(1667,887312493034512518),(1668,29139004497942),(1669,436878302859436054),(1670,9445818456959444811977),(1671,14765596805),(1672,77077913344508114605703313),(1673,8781695141208057831625),(1674,9408884439714182586569),(1675,9445881521099398504670),(1676,9445881514501254799550),(1677,9445881516150522241214),(1678,463926291520200745),(1679,70126147096801536703266948),(1680,15369650377),(1681,8560329699926145007752),(1682,1139548160517439645),(1683,1062977070777835684),(1684,118211594543254),(1685,140204444623049),(1686,34088551882777),(1687,631425893781112969947026628630),(1688,140754200355017),(1689,1720525),(1690,1148544913002610895),(1691,140202162643094),(1692,9187518998432538239112),(1693,131398552535110),(1694,136905372737720),(1695,140754200436967),(1696,140754200355045),(1697,69822679785497),(1698,15101173956),(1699,140204444549345),(1700,14899929286),(1701,122060220809351),(1702,14899929223),(1703,118211594215559),(1704,136905372795105),(1705,572025879736934487),(1706,77380661420845722727334094),(1707,8449491560009442959410),(1708,1157564205609975989),(1709,4665444488107986224187216522969223),(1710,139102650998985),(1711,8892375592454497796232),(1713,9445881516150320914622),(1714,66498963782546637051805841),(1715,138003609215111),(1716,15101214877),(1717,9445746397715199426717),(1718,15369732297),(1719,1802387),(1720,1013428127551135879),(1721,15369576595),(1722,1040457421158686884),(1723,123709488226502),(1724,127008694264015),(1725,1153045213625295008),(1726,1135039063399170237),(1727,122060489285767),(1728,136904701313193),(1729,140754199945369),(1730,1040449724912705683),(1731,83017289097266),(1732,75264155698215245596508328),(1733,68916188137913343383117974),(1734,18777434771313657467564969080142217220),(1735,9150634525732254580777),(1736,8560329696078257004680),(1737,69521425950599287018160262),(1738,905324691513933977),(1739,824256599484973119),(1740,122060489285782),(1741,122060220588185),(1742,139104396026057),(1743,828762947891413139),(1744,91816133935174),(1745,2250741493063529701382),(1746,1148557009375502556),(1747,13503584177088541343783),(1748,140204713124024),(1749,4501446951832146714645),(1750,1139547611097530552),(1751,136905372786872),(1752,140204713017569),(1754,17047142487),(1755,1144037465621381325),(1756,454896551404675113),(1757,30829748465705265861550086),(1758,71335072983970160288530573),(1759,9372081033455855206584),(1760,125906363785385),(1761,936859236700397701),(1762,423386197419933718),(1763,1121528813735829657),(1764,2832521351001025697565294186248716243516326020),(1765,21103766303147813216090663786872250390),(1766,9408924972660920205478),(1767,71335183677961894102401192),(1768,76473450461726243993059496),(1770,118478530806414892184436742),(1771,1040457421293019305),(1772,4612235519709502054470),(1773,99516138307731),(1774,123709689569481),(1775,9445881522748464226476),(1776,423386197889835030),(1777,9445872513898734149806),(1778,563017029805056045),(1779,53332622778385),(1780,8449626711987856973988),(1781,16617114660564635238629881849370001412),(1782,563000534513369133),(1783,391858251249369095),(1784,12027736547755672788998),(1785,572010484829143062),(1786,563012082607030308),(1787,122601385639958),(1788,77380587593328776247156777),(1790,16980386007),(1791,116010826244260),(1792,9335097462319832539309),(1793,15369691337),(1794,1148557009375518910),(1795,490936345016475718),(1796,3320801288470640820242),(1797,1148554810352271544),(1798,1130525566690705558),(1799,572025879535558743),(1800,563003285104230429),(1801,130618134431408136),(1802,574474002033391393988452622470),(1803,53332488675353),(1804,8560320698774741164228),(1805,423386197419933721),(1806,1148554810352263394),(1807,136904567087273),(1808,1139547610023387289),(1809,38387195238940657974698009),(1810,75868618400834982125486167),(1811,905316444572688534),(1812,1153045214430617760),(1813,37480131907819716311875612),(1814,314470623664994976676645617668),(1815,9445818456959444263057),(1816,15101255837),(1817,2072795),(1818,139104932921569),(1819,454892702778236933),(1820,463893304023654407),(1821,1148557009174143198),(1822,463901001544704022),(1823,3800452665381587591190),(1824,3800484190580187258921),(1825,140754199961781),(1826,9445746396615218036881),(1827,47833453633555),(1828,463918595274121235),(1829,188188649182051792399852929030),(1830,495452590436966473),(1831,495452590638293065),(1832,8116990778631300653126),(1833,391843405828882440),(1834,9445872508950931742894),(1835,22972247214590536647245830),(1836,423386199231766547),(1837,8560113501852780404871),(1838,279804977723820953424692953092),(1839,47832447107091),(1840,463918595744276548),(1841,563003284634443793),(1842,8412706204991989809284),(1843,139652338819167),(1844,563009333559263261),(1845,54432134520854),(1846,9408884439712303276198),(1847,9482775003198496850098),(1848,8523538487),(1849,563012082606833700),(1850,725132872629583952),(1851,69826371108919),(1852,85771571437601),(1853,1148557009912447198),(1854,62127776063527),(1855,307043285955912527111399260236),(1856,279804977871408416812245041188),(1857,69826371084375),(1858,69826371051545),(1859,6107619353),(1860,70126220505415531538866201),(1861,30830486416546749686530052),(1862,15235514564),(1863,53332622811168),(1864,139104932995304),(1865,1008928926910300366),(1866,240187571441019956135555612716),(1867,2190750330704319398414422263578668),(1868,2576140873486050001007670894960677),(1869,30829305680793252013326340),(1870,191870819483724),(1871,255044061059611545001991192616),(1872,71939646596753318401589398),(1873,136189121869855490242397749252),(1874,8892402627796626940069),(1875,21762140573662811898560516),(1876,247606143699950350403966746630),(1877,17531416839961858464342022),(1878,436896997912944708),(1879,495452587550883862),(1880,122060220588179),(1881,454892702778335252),(1882,70126220505421030774726681),(1884,626473226597592430476898074781),(1885,1764713253186938012756388855562244),(1886,3542193746400837730332),(1887,572024230469533775),(1888,3984951620871116988437),(1889,572004986935435337),(1890,5192928284427538713241781797298201),(1891,8560329705974398263431),(1892,1783478785128718412),(1893,1031424932129742981),(1894,9408965508355497320620),(1895,1071983720074371111),(1896,391847256133115929),(1897,69824827506713),(1898,454892702644117512),(1899,9371909829592087273534),(1900,963883583378350217),(1901,1148550411634647206),(1902,1071984270166999175),(1903,3210062261837581459476),(1904,30830929165428868883472390),(1905,463904850171043881),(1906,463901001410486280),(1907,13745371881480),(1908,328789163828871185),(1909,29017540449518823783596048),(1910,1035949974515990728),(1911,37783101318059662709833774),(1912,463901001746030614),(1913,3800452665381587591193),(1914,572013781216206870),(1915,896286152419237989),(1916,216195324652494865),(1917,88512363937800),(1918,30830818381368988665061396),(1919,4827785482278566801817606686490711),(1920,3210048751038498021398),(1921,3726571094802407170065),(1922,549493036447842323),(1923,1062975421308764293),(1924,51682885427219),(1925,968375085223272584),(1926,100617461989529),(1927,8412539555860442194052),(1928,70126220505421030774784055),(1929,391851654649405465),(1930,8191322743814277611670),(1931,55531914371117),(1932,4685936917166730846270),(1933,8560226109437932413073),(1934,31131795439656287464644612),(1935,3800452665382795665449),(1936,17531343052985563626119172),(1937,463922444504735799),(1938,328789163828871193),(1939,38085258954455229361668140),(1940,38085295888475773427105836),(1941,1035941177416278183),(1942,140754199961753),(1943,887268506998317097),(1944,4612194981816908029993),(1945,69827377856572),(1946,38387564200843729929953305),(1947,255045269358156281734655688708),(1948,436865108451426312),(1949,4685981958111746515017),(1950,495452590168531017),(1951,4685981954812607651913),(1952,454917443333464069),(1953,119989614280447733327347718),(1954,34156176249234388490338350),(1955,508966136688746544),(1956,761925),(1957,1035941177416278159),(1958,360328107061878801),(1959,860235361274994713),(1960,2089231806845364757556692634509333),(1961,563003286044237904),(1962,247715573369307155),(1963,222852783928994738480156295172),(1964,68723436593188),(1965,83019436843090),(1966,572024229798355023),(1967,3689691126247949647876),(1968,309515537338333352333466976260),(1969,572013783632502857),(1970,436891499951816712),(1971,8302034753246343725201),(1972,283753167957860360),(1973,143617668984422448746939432964),(1974,68726725271643),(1975,508960090515644441),(1976,15053106176229332729888),(1977,68726724976693),(1978,309517654139239919536151314476),(1979,14647138180724011712516),(1980,27203708975711765798461486),(1981,62129789599789),(1982,508967237274173517),(1983,391843405828792327),(1984,30829748429675369062522886),(1985,563017031214809165),(1986,887310292400414853),(1987,423386197420032007),(1988,67627347927078),(1989,572019281996005414),(1990,508950742586228783),(1991,508950742452011053),(1992,508960090515800137),(1993,91813382119477),(1994,950363987329343654),(1995,391835709247488007),(1996,47830903496724),(1997,15089828495700107870212),(1998,123616465476733266517180420),(1999,572025878461669447),(2001,88859811120683203371794438),(2002,123709890871453),(2003,319778115947659271),(2004,76473265944723366846775390),(2005,68726724984891),(2006,2069028632356399382493496514510854),(2007,4501469469831491633191),(2008,1148541615004565708),(2009,2089311044680134223620899460161575),(2010,558476044097781784),(2011,8560329705973257527431),(2013,62129655373895),(2014,1139537711398584407),(2015,490917101146767368),(2016,69825297096763),(2017,1148550411634647238),(2018,3763586205431351590988),(2019,1783487578738401321),(2020,9335137994714801275044),(2021,222855504012178968679329153063),(2022,68726725247027),(2023,391858250309730311),(2024,141304224686176),(2025,141304359002208),(2026,141304223744096),(2027,18135842856279375626797062),(2029,391858252256043027),(2030,887256960247078919),(2031,1085497268072390852),(2032,123615875099843272185790470),(2033,807160482324201356930176049158),(2034,906210194089666827543739220009),(2035,27203708975712865108738092),(2036,77078356079875580388180125),(2037,14905478150204336472081),(2038,88859848212345678522023959),(2039,67623992074276),(2040,563000534983155748),(2041,47834259333127),(2042,1153061707239112815),(2043,391858252457369607),(2044,9445872508950932046030),(2045,47832312815641),(2046,47830702170132),(2047,123705863905308),(2048,1031433178601300070),(2049,77077323026173159754268826),(2050,9445881521098123239623),(2051,77380661420840224095264902),(2053,725165861938012254),(2054,633902378027517761154866208951),(2055,10201260055),(2056,4612109407376003186714),(2057,633902378470158534331272183833),(2058,9408979020804250853545),(2059,70126184003803232857030790),(2060,10847144917140509089798),(2061,139100570427549),(2062,572024230469156911),(2063,418877101442629640),(2064,7674732831760427630725),(2065,490925348289396781),(2066,77380144799411771899764896),(2067,141303419248764),(2068,572024230469533743),(2069,162184005533772),(2070,418877101442646084),(2071,76775645027646455489609894),(2072,69825498677277),(2073,4021664959535279095836),(2074,33551713168274343802077212),(2075,7047484998006234005660),(2076,307043285955912528761337806926),(2077,9335097462319832473769),(2078,391843406298685460),(2079,9445818456959310102673),(2080,77380144848943670346776751),(2081,9335178533710396661980),(2082,9445872502353861918877),(2083,4612194984565687418948),(2084,623994323909329235073576566948),(2085,828761848916770973),(2086,29319956398883712532529156),(2087,69826370846771),(2088,463924093772226582),(2089,495452590436704303),(2090,508963389318815791),(2091,131407545245776),(2092,279805279438555332391464910852),(2093,62129655373872),(2094,7896093773841564901509),(2095,77077839584549018143350918),(2096,7342632904285098229892),(2097,91812912316438),(2098,7674777890300112265352),(2099,136904567095465),(2100,9445818456959310471328),(2101,6789226075724599992467),(2102,17115798362061032546993464388738154519),(2103,31133160660864922755940356),(2104,255033179546521786635035754500),(2105,4575076290594685100060),(2106,436889300727111688),(2107,51683154124822),(2108,270245118055981061),(2110,455617247499249268558897274962),(2111,436889300593090577),(2112,9187527987482803634230),(2113,1153061709319626942),(2114,2576138397605823842787032280743940),(2115,51682885648439),(2116,34154294447124747430969348),(2117,79171347529801),(2118,2292164841303107079818803161399302),(2119,1035897741471785054),(2120,139105066926284),(2121,148568824826156048180530266118),(2122,1085494517682479270),(2123,8560329705973257265287),(2124,454917440850173957),(2125,8560329707621518287023),(2126,103366375415961),(2127,16980336836),(2129,42041724011790269296778865151655116957),(2130,1085494518957596873),(2131,9445818463007429484711),(2132,77380660758732454125559833),(2133,172884047397380557194620126560014039187477),(2134,77380144848956864553672879),(2135,810742502202318983),(2136,71335183677961894102442152),(2137,9335137992517053161673),(2139,571987392802971689),(2140,9408884439714383716527),(2141,270245118056177705),(2142,9445881510652762808527),(2143,328789163828887559),(2144,1139547610426384585),(2145,1044949476248707141),(2146,2292135137996457148764911801876486),(2147,860244157368016937),(2148,1130507972356915350),(2149,77076363633336894583283847),(2150,8560226109437932413063),(2151,508967235126427693),(2152,238718270792957957),(2153,720660063086321797),(2154,1148554809681158351),(2155,139104932995303),(2156,76473745614119079718666312),(2157,1040442028197036164),(2158,1153060608063275196),(2159,3579091728801565245449),(2160,29139474219027),(2161,139103590686921),(2162,119860593500357),(2163,3209981195944173215769),(2164,53332153073689),(2165,1080973868241969177),(2166,77380144830941916288123055),(2167,2576106208444350366860598569017353),(2168,4685909895568966672416),(2169,572007736318550042),(2170,1040433780786299047),(2171,127008962584740),(2172,727939572700690847966047551493),(2173,8117414157133615865989),(2174,67405252188283597323616392),(2175,1139536614974398628),(2176,62127776047141),(2177,136904701305001),(2178,1819487788119474205),(2179,1026935627428962436),(2180,9408681751339047633046),(2181,32989308690452),(2182,571983915489803958286568579094),(2183,69822255308813959751720982),(2184,69823804758733514997424190),(2185,66498963746517840032841861),(2186,882809992918786214),(2187,436896996167753753),(2188,116004785676310),(2189,9445746397716005118153),(2190,16949563708181030193928527322701692967),(2191,57430765657764013261602950),(2192,54432134520902),(2193,3579060193705750372372),(2195,90716957892709),(2196,137454121869490),(2197,77380661420846272550281435),(2198,12819284141),(2199,470472832268456805746699067465),(2200,140754200436937),(2201,4132331908230315040784),(2202,3800421132487614603286),(2203,9445881522748598812892),(2205,139104395993214),(2206,76472970819333440476086425),(2207,116007000268825),(2208,1153060609002840270),(2209,9445872508951267491927),(2210,391843406298685448),(2211,140754199715894),(2212,140754198904856),(2213,119989355976491106297946133)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742961,get4 s2742961 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742961 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95c32090c70e21 0x1efc332866d0c5a 0x1cf428a851d0aa6 0x3fc4ae80d1099a) (w 0x133615282c1034e 0x61c35dcf0901b5 0x3fc0d384cd0a42 0xcc4152895d0582)) (q (w 0x2112266c8d30bfa 0x18b43328ba908aa 0x2d0c26688331bbe 0x2ff2266c8d30bfa) (w 0x215426688d38306 0xa6e120829a899b 0x2ec45fd89430999 0x73437444cd902e))) (q (q (w 0x143c48f84cd0d7a 0x215426686bd0dd2 0x133604383e4839b 0xf7400683ad07e1) (w 0x35cc1358d0f213e 0x9ae4228385010e 0x2ec653f868720f9 0x20cc7de8313109a)) (q (w 0x2f0e35082bb122a 0x2ff47cc80d30c4d 0x1f4c13587e91786 0x157c4ef84e10886) (w 0x147c36589830ab6 0x2e6c2e446278662 0x21342c081f1183e 0x115472883930732)))) (q (q (q (w 0x1ffc422850f208a 0x20cc28f81831752 0x189c198851f122a 0x78c0e68817109e) (w 0x73c2e449df817a 0x160402f83d11fc2 0xe6c316884d0e6e 0x1e441f483930732)) (q (w 0x21142158e511cfe 0x138427584e51ada 0x147c78485850aae 0x2ea62438f5a9737) (w 0x213c31389df11a5 0x78c0e680bd102e 0x29fc343889a8c4f 0x4ec15f90aa91a7))) (q (q (w 0x42aa09dc51f122a 0x3c247e086f5116e 0x147c48a82a51f0e 0x245663083f08deb) (w 0x344a4efc1d71f15 0xfc4426862d0b9e 0x1abc35f8a7f0df2 0x1bb437490dd0c42)) (q (w 0x260c2ad884509c2 0x30c22a8b9a9787 0x4ec415892b0ffe 0x8b44268e251066) (w 0x1a5435786c114fe 0x1b2c37686e90c46 0x2f0c4a181190a3e 0x1abc84740c38a3e))))) (q (q (q (q (w 0x143c49586e91f7a 0x2f0c06187e9141a 0x189c40b884f0a3e 0x30e0f180bd039a) (w 0x4ee06880d91d75 0x21220e6c1d71d5d 0x18bc74240c38186 0x43bc5ca8cf083c7)) (q (w 0x1ba622888188c4f 0x1842376c50f1fd1 0x1e3c3da87912296 0x147c747855f1812) (w 0x3d47bb4943971a 0x3c3c0078b9b96ae 0x250c41589531066 0x157c6048791102e))) (q (q (w 0x212c5c6851f1d1e 0x30c365865d1802 0x3645f549438a9e 0x2fee30887bb1787) (w 0x1cfc6f881ab1895 0x121c0148f091302 0x127c5b0883306ea 0x2fec415882f094a)) (q (w 0x205c4a188451a1e 0x1ed41f4855b09c2 0x1e443c3877f0f1e 0x3a3c5c6855f1812) (w 0x1b2c32e8c010a3e 0x250e2a780c31096 0x3c5c3be8685178d 0xd0c10f81a50476)))) (q (q (q (w 0x250c7e0815d0c22 0x1e3c3ba87b50f7e 0x3a3c2ad855f1812 0x1974600851f171a) (w 0x30c42588170d96 0x3ed21a1c1830a9e 0x12941ba89530f76 0x46428f884b0d96)) (q (w 0x3e8a308c7ff0a1e 0x1d641a281af0dea 0x1edc3e0876f0eb6 0xcc44d83c70c7a) (w 0x147c7e084af1302 0x43343398d24868b 0x2974497800d0d2a 0xcc41a288451a1e))) (q (q (w 0x260413083930c22 0x38ac24489471d06 0x156c2af84431812 0x1974600851f1d1e) (w 0x46442588170d96 0x30c1a187ff0a1e 0x39c47da43458a9e 0x13ca308c1190d96)) (q (w 0x5cc4a346739d3a 0x1dd65fb86728edf 0x155c22583c71f59 0x226c761876f0eea) (w 0x12bc06f8b3b108a 0x1bd456d8fcf1302 0xd140bf86110352 0x4641a187ff0a1e)))))) (q (q (q (q (q (w 0x1b2c32e8c010a3e 0x153c061884b102e 0x372c2828bd48687 0x157c604862707d2) (w 0x147c0c68b8d1d1e 0x30247438672868b 0x147c747855b0abe 0x30041a187e9068a)) (q (w 0x30c40b865d0d96 0x2dbc41545058a9e 0x18463ff850f17fa 0xd0c3f481870a09) (w 0x1eec5e182c68687 0x2ea459d45058352 0x1e9c3754627893e 0x1384282833102ba))) (q (q (w 0x20cc24390868a0b 0x1414415882f093e 0x1af442287910efe 0x213c39689830892) (w 0x157c27084e51096 0x30c3508e8f0ab6 0x14161a188170a9e 0x1bd60ac8157058d)) (q (w 0x6a44bb8e4b0f75 0x14840c185048edf 0x17c1bc8b728a0b 0x20be35d87988f4f) (w 0x3ae24a1c1f11cd9 0x20bc4198943135a 0xe6c1cc884d0f4e 0x20ac22a8e510726)))) (q (q (q (w 0x189c37688450bf6 0x1ffc35e850f2016 0x30c350884f0e5a 0x4641a188170a9e) (w 0x141642585210a0a 0x189e60083450fe9 0x24823d3c05b19dd 0x3c247cd482f8502)) (q (w 0x2b6c4648f8695b7 0x155a56dcf090e7e 0x2fe259dc45109d6 0x33bc090812500a6) (w 0x2dbe02d8b9496c3 0x11245c48b6196c2 0x6342ad855f09ca 0x1b2c3138b3b0fd2))) (q (q (w 0x16e02d8a18972b 0x48409280cd1745 0x1ba41f48b6f19de 0x1b2c60087e9031a) (w 0x147c28e85171747 0x23925cacb951753 0x305a5e1c631073e 0x34743be8beb0cc6)) (q (w 0x18447de81a9109a 0x1dec0bf84550dda 0x19cc3ae855b0aae 0x1a84396884f0d96) (w 0x205c1a18b950ffe 0x14143f4854f0186 0x5fc3768fbc8cc7 0x11245e1855f109a))))) (q (q (q (q (w 0x1fa474386628ddb 0x205c5ca87ff0dda 0x153c06186a10e5a 0x198e1a18505109e) (w 0x5fc3ba81a90c21 0xf9c2288e8f0aae 0x1cb43ff86ed0cc6 0x2e5435086cb109e)) (q (w 0x153c06188170a0a 0xd0e290884b0686 0x441439b90791fad 0x74c018868f0916) (w 0xf9e553889b1162 0x3ea4282c62d0cf9 0x172c2c08dd12162 0x347c24e46118c2a))) (q (q (w 0x21141c285e11a1e 0x20ac308884d07ce 0x1974600851f0686 0x198e2a780c30d96) (w 0xd7406f82f905e5 0x75c45384b31066 0x2a9c44d8399039e 0x2432376cc010a3e)) (q (w 0x17c31e820905b6 0x147c7888adb06ce 0x427461a89988eeb 0x338c0d087751066) (w 0x1bb442685cb0b02 0x1edc3318d6d108a 0x1d843c883e90f1e 0xd0c30a8817171a)))) (q (q (q (w 0x110c2ad84e121e2 0x1974600851f0abe 0x198e2a780c30d96 0x311a3bacd9d1089) (w 0x338c33e8ea5051e 0x226c3e9884d0b96 0x3a0c316877508ae 0x198c3ff8e2b0912)) (q (w 0x138487883430c2a 0x147c2af84430ab6 0x30c365865d1802 0x3a1c715428f8a9e) (w 0x157c14787e9068a 0x300428f90f10ab6 0x153c06186cb0cba 0x98431e428f902e))) (q (q (w 0x1a1c45383458df2 0x9ae13587d28cc7 0x2c3c611823b02bd 0x42143b182810122) (w 0x1a1c35c80f502f2 0x253453f890d03a6 0x11243c7862f1f16 0x2462ad84e50abe)) (q (w 0x12b425780331dc1 0x260c22d826a81eb 0x157c2708443109e 0x17c1be415f8ab6) (w 0x5e622a89c30796 0x3f94320821f0c25 0x1dec3db81790732 0x115473f875d0ec2))))))) (q (q (q (q (q (q (w 0x57e290815e8c27 0x2e8a3bac5cf07c9 0xfa25cac55b09ca 0x33e43f54b6196c2) (w 0x24407a848716c2 0x139422a8449172a 0x156c2af862709c2 0x57c5d4815f0d96)) (q (w 0x12bc135900e8123 0x112422d8e2b0912 0x13843658c011306 0x1bbc39640f58886) (w 0x1a842ad855f01ea 0xd0c40b828f0122 0x246290854f0186 0x24407ac5211d1d))) (q (q (w 0x17c5ab87b88123 0xdd41ff8b731fca 0x122425584a30c26 0x39441cc8395090e) (w 0x57e22a855709c2 0x167c2d085810bf1 0x8341ba85fd0342 0xa140328af30cda)) (q (w 0x1efc331426b8786 0x1bb472883950f1e 0x55c27582c31056 0x30042ab84e102b2) (w 0x20aa0acc4890d1e 0x1efc33186ed07ce 0x112c222878f0f22 0x566600848902b2)))) (q (q (q (w 0x2b6c41982f9025d 0x13402f83e91056 0xf4427284eb0dea 0x3c42147c17f0aae) (w 0x73c508883305b6 0xdd414783c70412 0x160467185990342 0x12bc42680df0b96)) (q (w 0x56476184ad1136 0x14220acc84f1802 0x394402f83990956 0x1a1c37c826107a2) (w 0x121c2518375114e 0x198c0b988b0851f 0xa3c225878f0f7e 0x229c25183751d5a))) (q (q (w 0x1702147c4870912 0x300449d86110ce2 0x160442785cb0d96 0x226c1c9884d12a6) (w 0x1ffc287828f095a 0x3004427861502b2 0xd0c2a780c30d96 0x2f820acc8170122)) (q (w 0x5e4245805f00ae 0x184c1ca84ad1386 0x11542ab8b3b09ca 0x15fc060869082f3) (w 0xa3e1be877b0e62 0xa3c00c801b2119 0x19cc26480fd1142 0xe6c1ca8b7307f6))))) (q (q (q (q (w 0x11542ab84e11ca2 0x57c25780df1136 0xa3e36586ef02f2 0x2a2a1f3cb9b0f71) (w 0xd541a689ad03e2 0xf9c7f285fd0dd6 0xa3c02f80fd1066 0xe4c1ca884d0b02)) (q (w 0x57c728889b095e 0x1af427081790ffe 0x115439685570dde 0x1a8436581590cba) (w 0xd0c2c2854f0186 0xf320acc521102e 0x226c1cc848716ce 0xd4c851883282bf))) (q (q (w 0x16047de8eb51c02 0x18540af884d0b96 0x1b2c600884f0a3e 0x143c59e850f0fd2) (w 0x205c3f48067141a 0xd0c2a780c302b2 0x119c1f841598122 0x143c252415f88e6)) (q (w 0x21141c281830ffe 0x2460ac80910686 0x12ca0acc1870fd1 0x226c1cc868b1fda) (w 0xa3e0fa8a1082f3 0x2e221a1c1cf142d 0xd362af855b09ca 0x1bfa1aac62f1d05)))) (q (q (q (w 0x424c4ae43e786d6 0x13ae61588548993 0x19742758ced10a9 0x13ac32e8bfe89d7) (w 0x187474f44eb92a6 0xabc316825d1056 0x21345538ac71c9e 0x21546008833202a)) (q (w 0x7f436589051096 0x1426275865d0122 0x226c45881cf1615 0x20cc122884d154e) (w 0x1424122c1fd120a 0x20aa284c4eb0122 0xfc42ac8be3186e 0x20cc5908e33202a))) (q (q (w 0x24436588551802 0x3a622acc4eb0cba 0x12b4472858f0912 0x21341c983750afa) (w 0x17bc65083e307ca 0x212c42288330112 0x2e842af84431d1e 0x2242f784ca8aff)) (q (w 0x204c42288331056 0x13ac048857f03fa 0x2112265c5590a12 0x15660fe89051b2a) (w 0x1424265857f82fe 0x213a265c09109d6 0x142626584eb9306 0x3f42578487093d)))))) (q (q (q (q (q (w 0x4d22d0c55b09c2 0x184668785f98f5a 0x241442288330112 0x13842d0850903fa) (w 0x3972284c0910ab6 0x3f44ae82a520f2 0x1eb40078e5c8b43 0x2414419812f01be)) (q (w 0xcc45fe83950b42 0x143c18780851ca2 0x213c3ff87d308aa 0x7f40c181891096) (w 0x14240bf84cb0122 0xe5472e430f8786 0x168607e8be48997 0xc3c2ac85090306))) (q (q (w 0xc3e048850902fe 0x260c365895311d9 0xc3c2c2855b09c2 0x143c47645098306) (w 0x197436589530ffe 0x1426284830f0b0a 0x213c22a90390aad 0x7843ac87c10c82)) (q (w 0x9642448399072a 0x232425982df006a 0x254c07e8dc5095e 0x14242c281fd0d96) (w 0x21320f0c30f0122 0x161441988ed121e 0x13941f4875902f2 0x156c747844509c2)))) (q (q (q (w 0x19740fe86cb0abe 0x78418780910306 0x40ec86588928a13 0x17444878dd71c2a) (w 0x1d640bc88870b02 0x139441f82fd07d2 0x156c7478983088a 0xf0c0fe84a70abe)) (q (w 0xc3c04885090306 0x91447642fd83c2 0x1b2c3ff850f0cba 0xc3c0f082fd0b0a) (w 0x20ca122c84f0122 0x39441c983992002 0x91422a855709c2 0x78604881e1061e))) (q (q (w 0x12bc2438cf91089 0x17a41f2424581fa 0x156c270824485fb 0xbf2122c1e1061e) (w 0x91217ec3850112 0x2112122c5a10306 0x2442af844305fa 0x9142bf81e1061e)) (q (w 0x1ffa0f0c09103c2 0x97464542458a1e 0xc3e7278b1d0ec2 0xf3c1e5801506f9) (w 0x78629081e08a13 0x1566284877f1d91 0x3f6a2bfc4a71ccd 0x1a43a287350916))))) (q (q (q (q (w 0x1d1c1e583cf002a 0x1a4c2e440698732 0x184e1cc90a88b43 0x187606b80cf0e7d) (w 0x3b242af83c70965 0x13945fc4627904e 0x156c74784b30836 0x114c40c46418abe)) (q (w 0x189c03586411d92 0x33439b87350e8a 0xa9426444538022 0x189e28f89528993) (w 0xf7a320c1e10fd1 0x2662331c5e9070a 0xabc17b8351191e 0x22ac1cf8e2a8ddb))) (q (q (w 0x156c7478ffb1d0e 0x20ac32086cb0abe 0x7860f08fbd109a 0xbc229848b01b9) (w 0x48425784b30022 0x6c484c4453824a 0x14840f041b19432 0xabc37682ce83c3)) (q (w 0x114a376c83305ee 0x7f40f082bb01d6 0x24632086cb0122 0x2420f0c5e912f5) (w 0x542c840918a42 0x61c04844538026 0xa3487640918c82 0x37e442546419caa)))) (q (q (q (w 0x3f4441588170deb 0x20cc5af8b108e8b 0x14040488fd12282 0x2f60488fd1017a) (w 0x1d664268b5b1089 0x343428a91191649 0x3f4406147bf8a02 0xe644f348198122)) (q (w 0x1d1430a88cc9143 0x206404887250a02 0x2e7c2cb88cc8e8b 0x140417c82d1195e) (w 0x2c92453c2af0e4a 0x23b63f4913b227e 0x206405e8745114e 0x1efe07587be8e8b))) (q (q (w 0x234a40cc5012165 0x30c7ea88a78a66 0x21d443b809110b2 0x2152061c7450122) (w 0x212c4158f3b14e6 0x21344228501109e 0x243e40b80c30e8a 0x18845c3891707e1)) (q (w 0x234a49dc5011b62 0x24ec4a9c85515a2 0x21344278845135b 0x243e0618745121e) (w 0x213442788a71089 0x1d14048890f1faa 0x18b447b8dde921f 0x390472788551066)))))))) (q (q (q (q (q (q (q (w 0x29dc42a48f79e76 0x23dc4d6884a9387 0x205c426884f108a 0x243c06185010e8a) (w 0x73c6cb86fa8187 0x39342d880df0d0a 0x2aac41982af14f6 0x213c422862f0732)) (q (w 0x30c7ea8817109a 0x30e3a28091121e 0x23de2808719226d 0x3f52487c0911091) (w 0x1dbc41549ad83c6 0x3ecc89e8203062e 0x2e1454d8e831066 0x180c3008bd3177e))) (q (q (w 0x1fa4425862f0156 0x2444278b491faa 0x30c48788170786 0x2d2448740ab8e8a) (w 0x213a50bc7450c03 0x1d140488a17135a 0xf41ed40ab8156 0x78c427474587ca)) (q (w 0x243c87180aa83c7 0xec17a40ab8186 0x2ae055884c8187 0x96475581af1d01) (w 0x3a0c4a68ba10742 0x14cc5a58bbf1536 0x450a50bc57d0c5e 0x29ce0488fd10646)))) (q (q (q (w 0x29cc18183eb2281 0x20c2539c0911fa2 0x34345a984351682 0x14042538a731032) (w 0x1fa440cc0911fa2 0x2152418c90f0156 0x2f0c50b4a739e76 0x2154425884f03fa)) (q (w 0x1a741ba8b76942f 0x238c415849f094a 0x212c47b857d142e 0x243c28080ab03fa) (w 0x2152418c7e91062 0xc8c26f835702c2 0x21520b0c0911fa2 0x3c4c85488b10dee))) (q (q (w 0x270a191c39901e2 0x393c0b083230dda 0x2447e880ab108a 0x5864258831121e) (w 0x5840488fd10f7d 0x404a0b0c831121e 0x24442485011d8a 0x213c4d686008647)) (q (w 0x586048883102c2 0x450a1abcbaf15f1 0x512376c725125a 0x31220a2c725125a) (w 0x641e647bf80ba 0x3bc1d084b29063 0x26b62458e58925b 0x270e1cc8e491e6d))))) (q (q (q (q (w 0x410a50bc1971ecd 0x21523cbc5010f2e 0x2447ea890f1276 0xb6c2d84ac782c2) (w 0x229c43b4adb94f6 0x2c2e7e8879695e7 0x2ec2588c369158d 0x1bbc427883315a2)) (q (w 0x24405581611616 0x2b1c0fe8b11120e 0x2532568c0ab121e 0x584585884f0a66) (w 0x243c56880910156 0x1c943cb4ad1958e 0x33e434c81e08f2f 0x2c2e854885483c3))) (q (q (w 0x20cc5f18fb11885 0x1af46d88b430c42 0x21540488fd50a02 0x243c0488fd51616) (w 0x2112310c39914ee 0x3f5442a8323070a 0x1e5c31081e30122 0x1bdc25941e3921e)) (q (w 0xc8e0788f1314f6 0x243c3cb88a7109d 0x21140df81e08c43 0x78c56386211056) (w 0x584568890f0a02 0x58642680ab8156 0x3ac0f0c1810249 0x170c02483bc83c7)))) (q (q (q (w 0x132c25946218b82 0x1bbc37688f68997 0x584048804b121e 0x2d247388fd48ddb) (w 0x44f44198091017a 0xb4a05ec90f0dda 0x266237bc6eb16f2 0x23b23cbc8bd122a)) (q (w 0x2d2245ec90f017a 0x23b648780911faa 0x248414081a50479 0x53487984011e8a) (w 0x1ffc0aa815702a6 0x406c1b38361024a 0x3a240338edf0856 0x2114427831101e2))) (q (q (w 0x23b43f488171096 0x17ec05e86ed02c2 0x53616b86a1117a 0x78a0a9c1e30ffd) (w 0x286c39e415580ce 0x29045f94401977a 0xe4c2e281f103ea 0x5344f385fb1066)) (q (w 0x1fa440b8845117a 0x32bc34e869906ea 0x58435086cb164a 0x151c48780bd0576) (w 0x1e5c37b40bd8dda 0x1a7434c849106fe 0x14045928caf0d2a 0x1bb40b088bd029b)))))) (q (q (q (q (q (w 0x36d205ec90f017a 0xe3400688f71972 0x20642a38caf0d3a 0x243c280849f0606) (w 0x2f40fe86ed1222 0x11a432043038fd2 0x175c376850109be 0x243c3928161017a)) (q (w 0x1bb40a280bc89bf 0x3f5430084df121e 0x137e73881458122 0x295c17b80eb221d) (w 0x58426f81fd1066 0x51418180bd0dda 0x1c9423d8640828b 0x5840a2814d0bba))) (q (q (w 0x2f4376890f0a02 0x51605d80da817b 0x28d20a6c59705a5 0x3f4c49d43038302) (w 0x2f40b080910096 0x2fcc2cb86ea8097 0x341f88c611332 0x124c248838b071e)) (q (w 0x127c65786950d3a 0xaec28085810d96 0x58405e890f0096 0x2460e38f068097) (w 0x213a05ec72110a1 0x3904444416191a6 0x137e0258881104a 0x2134300ce411095)))) (q (q (q (w 0x137e42284df11d6 0x147c42681611089 0x23f442888df02c3 0x137c05ec0bd0d96) (w 0x368c4bb44df8096 0x451c42846419d66 0x2f602580bd09be 0x21344258e411089)) (q (w 0x1c848a344df902e 0x2f42fb85f509be 0x2f44ea87e8817b 0x234a05ec849102e) (w 0x2f442244df8a3e 0x17de5ad8858817b 0x1bb644b8f3b111d 0x1c9437a47979102))) (q (q (w 0x214237ac0bd102e 0x22f635288198096 0x22f439187190f2d 0x2f402586f50bea) (w 0x1bd64158845109a 0x360c5a4809f1c69 0x140437a892b1032 0x1bb4444409f817a)) (q (w 0x1c9438c88611102 0x12c05e809f0e46 0x2f65bf8b7c813f 0x4512376c18d0abd) (w 0x103437b46f580ce 0x129434a869d1a4a 0x1bde2878353125e 0x444a38cc1831309))))) (q (q (q (q (w 0xc0465c800d2016 0x1a7424886271066 0x143c4978a5d094a 0x147c42787190ffe) (w 0x206442286cb11d2 0x1bdc506855e8c4f 0x11543138fbd0fd2 0x23a4422884f0a3e)) (q (w 0x189e40c809f0d96 0x1bde614893710a9 0x19c37b91451065 0x1ffc3f48455031a) (w 0x3ef440b8845109e 0x27c40c8627168e 0xb7c1ae80bc8def 0x60c07e82a508aa))) (q (q (w 0x213c3ff871910aa 0x3cb44158833108a 0x189c5a386f71b06 0x206486b88491032) (w 0x28a404f40bd813e 0x15d204fc819017a 0x17742e240bd832e 0x14f44b94627875e)) (q (w 0xbcc38286a68def 0x174c63647059172 0x1e5e0c381208e33 0x1bfa440c0810269) (w 0xbcc78a835d0a2a 0x22f63228b288dff 0x237e0bb817b0241 0x3daa476c5d90b81)))) (q (q (q (w 0x139c06d48f783a2 0xc7a487c7370f22 0x1074890413d827a 0x1240fb431f9912) (w 0x29d248ac5c30b82 0x12c4234937a20a 0x49463783ce9277 0x384073873e930b)) (q (w 0x6143e94a1b87d2 0x28e4129820c94eb 0x19fa53bc1a900ce 0x43d42e44ac7886e) (w 0xdac80e4ad18b02 0x2c460308ee69617 0x2c9625c86990b91 0x43a594c42d07e1))) (q (q (w 0xed42e04b3b800e 0x440904b3d8c9e 0xe845194b47824a 0x13ac4244b5383ba) (w 0x17342e044eb908a 0x12476d4b578b02 0x13fc24e4b619f86 0x42ea5b3c3f113da)) (q (w 0x1a746994b778676 0xb401785ae96f3 0x9aa5becc05024a 0x11445c7426b88b2) (w 0x2e1e2e6859c970b 0x1b545c7c6b31ddd 0x2e3a5cac4ed0eee 0x2e742594b8f8d6a))))))) (q (q (q (q (q (q (w 0x22c40d4b9d94f6 0x22762a1889c973f 0x338a5d1c7271a7d 0x13142564ba98c2a) (w 0xfec8164baf8912 0x129427086d6978f 0x366c66084bc97a7 0x2f4a5f0c48f0212)) (q (w 0x2b7a2c4c3750b12 0x248256fc6bd0e2e 0x389c1864bd38842 0x5dc2b04be38266) (w 0x10b41df4be58aae 0x2ace27f8ab297d7 0x157a5f9c3691175 0xcf45b44bfb830e))) (q (q (w 0x2f265e4828697fb 0x31c25ffc3610405 0x140c2524c0189c6 0x30261b48ee2980b) (w 0x2a1c2e18d471545 0x14544524c178b9a 0x128c7ee80dc984f 0xb7a615c4870916)) (q (w 0x25f2616c2a506d2 0x9c432d4c3789c2 0x3dba621c5c50b82 0x176463c4c478a4e) (w 0x31862f289969893 0x298c19d81af1fdd 0x3c45a98d8c98e3 0x15f42c5837906ee)))) (q (q (q (w 0x8fc578458b8bfe 0xcf406a8a4695e3 0xcfc81489209913 0x322e27784e7066e) (w 0x17ea647c0eb0245 0x7b62e485c103da 0x32762448f6d0959 0x328622a85170aad)) (q (w 0x1702658c5371a95 0x1a4c36186c51376 0x1c7c68b86430bae 0x32fe34384b09377) (w 0xed434f84dd07e1 0x172c6be4cc18b02 0x71c0488bb90b3a 0x2ee62c08dc1071e))) (q (q (w 0xb2e16586dd0b3d 0x1b766ed84930655 0x265a676c6c32251 0x35861ed8d139c32) (w 0x1d94777833f0da5 0x3afc6458abe9b1b 0x322e2ff86b115d6 0x210a39ac0cf0e69)) (q (w 0x16542504d9596b6 0x36c616a85959a66 0x2d226d9c97d12ed 0x32cc3524db58b26) (w 0x12944668695081a 0x1544e14cb3893e 0xe543c749c380ba 0x372e27485609b83))))) (q (q (q (q (w 0xcf41634dd18896 0x35479c4dd381aa 0x377e01284a49baf 0x2b26f8c3851a3d) (w 0x375a219c0b70866 0x185c2cc4dd780ce 0x3fc26fdc5df1bf3 0x37c46904e01867a)) (q (w 0x745898dde9be3 0x38660678e9a9c2b 0x123c712c0250941 0x133c21a89ec9c4f) (w 0x38ce24781ff097a 0x392e2e0843b0971 0x395621b843b097d 0x492626c0671899))) (q (q (w 0x261272cc0550062 0x399e28a8e5d80ce 0x2a3a736d09718f1 0x326c6ef4a8f876a) (w 0x239412e8f289cff 0x41a2740c57d0b5e 0x1545094e8389fe 0x3a661ae88ce9427)) (q (w 0x12ca74ec4930941 0xd40928e9f82ee 0xcd447b4ea59efe 0xecc03883de9d5b) (w 0xcfc30386d680e3 0x3abe2818d6c87bf 0x5ae0b58a6502e1 0x29963c8890f1865)))) (q (q (q (w 0x2d22619c3f506f9 0x2d2639186a50bda 0x15ba6ccc5371b31 0x2e1a75bc4690e4e) (w 0x13f424f4b878b02 0x348434c859c9d73 0x4ca762c3850bca 0x140c2b84f078602)) (q (w 0x3a462f58e909e23 0x3c561198231058d 0x1c04087750781 0x12842b68f848eeb) (w 0x7c5124f29893e 0x30146658139093e 0xb4279bc1950a06 0x341ec80c70b2a))) (q (q (w 0x15b40998ccb0272 0x32a279cc49f0942 0x280c1688ccb1992 0x3ce434e8493001a) (w 0x38546ff8f289953 0x1c7c5f74ca99952 0x385608184bc97df 0x3ca61f583ef0a25)) (q (w 0x351279cc42f0909 0x141c04d4d458716 0x9d4052409b87da 0x141e38e90bc84eb) (w 0x297a79dc4ff07e1 0x3d16040846720ca 0x8b27b3c5e50d49 0x11a42544f6b84e6)))))) (q (q (q (q (q (w 0x15cc2bc85371eef 0x3e1455d8f3a9f0b 0x3daa55dcf8509ea 0xc843418681049a) (w 0x3bbc27886d09ed7 0x1e8c1b583631b1a 0x1e3635883e90f1a 0x180c58782310ef9)) (q (w 0x1e8e15588f68c07 0x3b827c2c2851df1 0x75c3994ee19f76 0x3e6e22a86649f33) (w 0x2ada7d0c2810cd9 0x1a7a0bdcb2f02f6 0x31c34f44d789ae 0x127c25084d31c66))) (q (q (w 0x3f7a063c581091e 0x3eb64f68e338c2e 0x231a7d9c009018d 0x3ed607483690a4e) (w 0x3ee66488d7f077d 0x1cda13ac43f04e9 0x3f4602e843f80aa 0x3f4e7e18b610779)) (q (w 0xb8416f87532031 0x34ee69d87129fab 0x10b47ebc8bf1159 0x1a646304fd98862) (w 0x1422630cd21070a 0x14dc7764fdb8efe 0x149c5fd4fdd87de 0x173c13885c497f7)))) (q (q (q (w 0x195c32d83af0b02 0x36de1f58db68caf 0x2f9e324854317cd 0xf2a1a2c3450df9) (w 0x148c22286f90846 0x2c8638b8b209fc3 0xf2c1e8802f074d 0x1b4481a8ab69fcb)) (q (w 0x1ac445188d5062e 0x16042e88ec69fd3 0x3fb61dd84bc9d8f 0xbc27f7c73717e9) (w 0x198a7f8c2b70216 0x12ea331c077075a 0x146c4904b7f96fe 0x40062a4849e8a37))) (q (q (w 0x1642804c51515cd 0x6347f44591846e 0x117e293845ea017 0x13b4805d00b0ab5) (w 0x10fe21f8790a01f 0x35525facc6b17e9 0xe3c60350138d86 0x378c139898ea02b)) (q (w 0x15c26f1c6bd0e1e 0x11142925029832e 0x40d639b8791205b 0x1e4281cc7171bc5) (w 0x9cc32d503b9fa2 0xe1c1118c18a087 0x1cd606b8734a08b 0x99a18fc41b063d))))) (q (q (q (q (w 0x4312133c3210482 0x105a190c4890916 0x35440144179b7a 0x10d45d34dbd8fda) (w 0x39c39b4ba7877a 0x140c722506581c2 0xa943cf4e45832e 0xecc7db506983ae)) (q (w 0x126624c8964a0f3 0xabc16782e90e81 0x9ce13982f492cb 0xef2554c1f11552) (w 0x2a8c08583f1164e 0x17142e182f5086e 0x270419486c70016 0x160415784930d3e))) (q (q (w 0xc9c4b282290456 0x1604249869f0656 0x934169432b855e 0x8b4126c1c30b36) (w 0xcac157858103e2 0x26ae4d5909092cb 0x1a7c4d5809d093d 0x2aa408580c9077a)) (q (w 0x10dc126822d2172 0xcac4b285c50b86 0x32615785810016 0x12444f68df907e1) (w 0x11c17a83290d3e 0x8b415785bf077a 0x19142c08c3519b2 0x7d40e3800c8657)))) (q (q (q (w 0x259651b800c8b7f 0x17142dfc1f50b7e 0xcae2c080c90656 0x259600681c712c9) (w 0x3242c085bf0b85 0x2a8c126893c8b7f 0x17140238aa905ea 0xabc2c0896503ea)) (q (w 0x324d5c5bf0192 0x26ac19590790712 0xcae06485810b7e 0x3262c080c912c9) (w 0x3242dfc3bb1f6d 0x26d2064c5810656 0x1f34422432b892a 0x41ac83047cd824a))) (q (q (w 0x26ae1578ecb05f2 0x26d606485cb109d 0xdf4000801b1f45 0x1d843ae87530ef6) (w 0x271c22684471d0e 0x2114423806713ce 0xb5c4da87e9102e 0x17442e785a30b0a)) (q (w 0x3242dc89ab0726 0x24426989608ea7 0x14340a34961a02a 0x330426e838b0946) (w 0x340858ddb0dba 0xed4247869f12c2 0xabc2c087530776 0x35f24b0ca950ea7))))))))) (q (q (q (q (q (q (q (q (w 0x24416986db0822 0x410a36dd015038e 0x172417a843b0e12 0x1c2608681f50982) (w 0x1c2436d89610019 0xabc2c0848f0d3e 0x1b6e3a980c90b96 0xd460e1835105a5)) (q (w 0x8b456881f104e5 0x51a139c753055e 0x9cc0e182d3069e 0xabc6ed86dd09ba) (w 0x1f32139c58114aa 0x2b4226ec7e914ea 0x1b76193822d1602 0x1d4c15789251406))) (q (q (w 0x2152384c58114aa 0x25863f488471d0a 0xba42e4862d1516 0x1b6c13981010ea6) (w 0x1c242c08a55064e 0x6742b59002936b 0x2b41c58c7f0862 0x90412582cb0162)) (q (w 0x124c4da8227069e 0x2404680c514aa 0x1c2417485c904ea 0x137400587530b02) (w 0x174413980df0202 0x2b606485cf0b96 0x2b40cec59505a5 0x3242e78493055e)))) (q (q (q (w 0x92e3628a8a815b 0x70c16981e313f5 0x1b6c42382af044e 0x205c2e7884500ce) (w 0x92a139c0c90ba2 0x1b141398ad10b6e 0x92e3a980c90b02 0x2b440d0832705a5)) (q (w 0xabc0e785b70412 0x307a139c7530192 0x27425142758a66 0x9cc0068229071e) (w 0x92c42a827503ea 0x205c3f4884500ce 0x3242e885cf108e 0xabc34f80ad0db6))) (q (q (w 0xfbc32d424b8b02 0xbe412542738d92 0xfc428584a28497 0x2b44116865313da) (w 0x92c35f86c106a2 0x1604157869f0ea6 0x280c36e82ce8497 0xabc2c0869f0496)) (q (w 0xbe44b0424b8ea6 0x8b431686511602 0x1b6c3a982af15a2 0x1ffc7d28d6484eb) (w 0x61c53a81811092 0x3ac033812502fe 0x211c40b87e9108a 0x1b6c06485d10b9e))))) (q (q (q (q (w 0xfac1258491015a 0xb2e0e18de88497 0x24f417a81050495 0xabc0fa85c90cb6) (w 0xfac3a980c90b96 0xe2c16582750456 0x3b2c12542cb8b02 0x92e05682cb001a)) (q (w 0x16042e4862d12c1 0xb2e0fa86db0ea6 0xc9e3278ced07e1 0x1d4c0fa85c90596) (w 0xb2e2c082af0496 0xbe41a8c10515e9 0x9d2165c2af0596 0x2ee416986230696))) (q (q (w 0x3476581c70122 0xabc2c0824b0596 0x2b605680c90b9a 0xabc5018b4f06e5) (w 0x92e73c88488193 0x1ffc13ac52107a5 0x166226ec8490597 0x1afe312856b93da)) (q (w 0x6ec360d1090459 0x1b6e2e88d752172 0xc042e68705153d 0x396a36ec04703ea) (w 0x1c162e889b30376 0x160435fc6bf07e1 0x11c0fa90b90d82 0x103c25146c1801a)))) (q (q (q (w 0x15a42b38563015e 0x158c87f872e8ac7 0xad41168277053e 0xbd4389870d0d3a) (w 0x16040e4893d2192 0x10c01e83f1015a 0x7d402387050dba 0xa7e36085b5001a)) (q (w 0x3ba22b1c9690161 0x205c42287d31656 0x2bc40d080210ac6 0xf405685810b3e) (w 0x11c1d987050086 0x67a010c625001a 0xe2c01045638162 0x105a010c3f1053e))) (q (q (w 0x104c20a840f0812 0xc4c3128ce4853f 0x2de417a9061127a 0xfc40fa80ad13da) (w 0x86010800d008e 0x11c01089ed0db5 0x1282010c00d03ea 0x1c7472143138922)) (q (w 0x104e15a88288813 0xf9220ac7750391 0x40ca20bc37f08e2 0xb45184567862e) (w 0x354709402d805e 0x2dbc62787368ad3 0x1b063938d408b6b 0x205a36dc68f1fed)))))) (q (q (q (q (q (w 0x1b76424884f1376 0x1c1658d8da711c9 0x344205ec4810179 0x138c74a4709832e) (w 0x1d4e747855b0abe 0x20a616f901905c1 0x258635786851a75 0x381a4b4c57b1581)) (q (w 0x26ce5e38aeb07f2 0x26d64518261156d 0x164a055c5a30155 0x172c45e45938e46) (w 0x26ee24a8cb0917b 0x3852518c7231b69 0x14fc2834a9f892e 0x2aa62a18fd88a0f))) (q (q (w 0x26a560c7151605 0xed4725409b8012 0x2bd61338f6a95a3 0x305a580c5431fad) (w 0x33c8704b038b02 0xfde1fb8e2a9637 0x270a593c0631dcd 0x7f413549c380ce)) (q (w 0x2bc13480a484d7 0xe0471940af816e 0x170c13289149657 0x1b0c8954b798cfa) (w 0x24f45984bb98e3e 0x270413285c29663 0x11a42204c178d26 0x30d67e28690983f)))) (q (q (q (w 0x3bbc6c684f115d5 0x1d743d083e90d62 0x2bf61138afc8f43 0x32c635984c50da9) (w 0xf6a660c727207d 0x337c1d5865318fe 0x2ed41034ced8bb2 0x197c20f8c30976b)) (q (w 0x2adc2ab8aa504c2 0xc5c16f4d119146 0x17dc43a43198632 0x28bc5c38ec510ce) (w 0x22f22fbc1c7071e 0xfc44cb88bd8772 0x3a742088491001a 0x34ee2c084a50942))) (q (q (w 0x16046fd88bd07e1 0x359629e8d4a917b 0x354256cc72515b1 0xc146c04d758bbe) (w 0x36362108f9e9b03 0x107620f841d156d 0x107e22d818919c1 0x16c2055c0ab101d)) (q (w 0xf3222dc25904c2 0x20aa6d3c3cf1866 0x8441f14db59b06 0xb4c896835a9bd3) (w 0x37ee2818d0e9bf3 0x22ba703c3751a39 0xc745d54e1383ae 0x1cec39882ab017e))))) (q (q (q (q (w 0x5c11c8c930e96 0xc762be8c4b17e2 0x385624884f519f1 0x38ae34c85cd18f1) (w 0x38fa719c3bd18f1 0x9da71fc0f10a3e 0x172c0f985c70086 0x392e2ea83c084ef)) (q (w 0x2462015c02b0059 0x32016c9a31b46 0x3b241a6406d80da 0x37439b873f1b47) (w 0x315c34e8ccc9cb7 0x127a73cc8f3159a 0x37fa74ac49109ea 0x3c62762cac9003a))) (q (q (w 0x334e1cc851f19a6 0x231a764c2af05e1 0x125c58248c786d2 0x2ef47aa4b058206) (w 0x3ba61d683e29dcf 0x49a78cc369113d 0x372a3d3c1210f4e 0x145c1f48dcb9712)) (q (w 0x3cca7aacf710a3a 0x3fa27b5c60d1e2e 0x43cc2ad88d5029e 0x26d20a7c51f09c6) (w 0x30941e74f718a3e 0x1edc3dc87611fa2 0x1c7c6864c258c7e 0x31d61d98c749f3f)))) (q (q (q (w 0x39ca67ac5d919e9 0x152c1e84e7386ea 0xe546064fa386ee 0x28ee51d82de981b) (w 0x2fa27d2c38d0949 0x10dc4df4be9852a 0x32663518c98937f 0x25ea7dbc48f18ad)) (q (w 0x3f1634c8d1f003a 0x2e027ebc5df18d9 0x101c20a4fd98d1a 0x33944cb8d610492) (w 0x36bc6df4415970e 0x3fa63168e0e9b7f 0x1ac457585670da9 0x293e04b8a4e8acf))) (q (q (w 0x39ae07585331cd5 0x1a542438cad0e25 0x34162768d04995b 0x27044d74ff788aa) (w 0xc7c1f45003845a 0x40ce5a3906ea033 0x13a42ab83f90da1 0x3ac4d69032a07f)) (q (w 0x40ce29081871156 0x3e82821c0eb0965 0x14742ab506b8c0e 0x140c814507b8892) (w 0x404e1f79012a053 0x2f2283ec2ad1051 0x2f26332866b046a 0x2ed27a5c4391e95))))))) (q (q (q (q (q (q (w 0x14fc55c4bb583a2 0x321e1af8c869573 0x27a2812c53f2049 0x3d945fa49e987f6) (w 0x421e60980dca10b 0x3362846c6b70689 0x1c3a847c5810b96 0x1b6c07f50918d86)) (q (w 0x34c5c1896c8db7 0x19c0c69085146a 0x252e392894aa10b 0xc32849c2f90191) (w 0x425e0988133010a 0x1eca7d6cfad07e1 0x13fc7d2509d8bfe 0x3fb60838fec9f4b))) (q (q (w 0x32da850cb4d1055 0xab43d14cb78252 0x428e24883f08f47 0x127c252849121c9) (w 0x42ae2d489cca153 0x822858c5412025 0x3b445b8919023a 0x2634778836101c6)) (q (w 0x95413150b383ae 0xd9c12d863b03b6 0x15040a18428a16b 0xcd42aa41438d86) (w 0x42ee07487968aab 0x129285ec4e11b65 0x3cbe27086cf1e5e 0x41c22d0c5a10e25)))) (q (q (q (w 0xa9446782e104b2 0x97e27f825ea0e3 0x4132863c3ad07b5 0x341c517504d819a) (w 0xcf4276897ca197 0x3474443497d9492 0x40cc74550dd90fe 0x157c747841b005e)) (q (w 0x4942908d011156 0x2242680c187168e 0xaa47824e8b8096 0x12401d83dc9e0b) (w 0x40ce2818d6e8093 0x35da870c4110c55 0x14dc6864d778752 0x438e11c82c69a1b))) (q (q (w 0x32876c33b1e66 0xdca877cd6f1bbe 0x3442088c4930222 0xcdc0a78aeb207e) (w 0x13b435888d5067e 0x34460258866829f 0x17342c09049170d 0x34ec67250498392)) (q (w 0x17342c083850712 0x3d5e06b8f569a77 0x26741c7841119c9 0x26762e6858113b6) (w 0x43c62c08a55001a 0x340a879c6291b9d 0x16fc52082b7092e 0x290224bc5cd0b02))))) (q (q (q (q (w 0x383c42385bf018e 0x19bc2cc859b071e 0x435c7d688531a82 0x387442a86450c5a) (w 0x20cc2e6858119be 0xba617484bc9f5b 0x34c487887010e55 0x41e62e6858120f2)) (q (w 0x41e44228e1f13ad 0x337c05681191f7a 0x275e2a785cd0b02 0x1afe4e086c30d7d) (w 0x275c83cca610fd1 0x3e6c42249d78b9a 0x194c6e786570bfa 0x18b42c082270ca2))) (q (q (w 0x23e48784653909e 0x2b44329865b0d7e 0x211c2df848f1c3e 0x337c41980ad13ae) (w 0x194e7d685cd0b02 0x2e1c1248e270391 0x88a32bc0ad19ca 0x1caa35fc657071e)) (q (w 0xb944f6832b1b32 0x1afc32b8d41159a 0x17041da8a1d0b86 0x2a8a172c5810b9a) (w 0x125c1138b910e02 0x17342c0859b1b9e 0x2a8a195cd41015a 0x351c8798c43044e)))) (q (q (q (w 0xcac20688490e46 0x1afc1728d411caa 0x2b42e685810cae 0x43c2172c8330ca6) (w 0x8a4551827319d2 0x1c8c8798273844e 0x350405685cd0b02 0x219c7de872a8657)) (q (w 0xcae206832a892f 0x1c8c19582731b9d 0x29846a08581092e 0x350453780ad0b9a) (w 0x9244ce81c884e7 0xcae5c380ad19ca 0x125e7de872310cd 0x43cc11486c921e1))) (q (q (w 0x16041de83eb07de 0xcac1c285cd015a 0x170c2e08a1d03ea 0x350424b832b04e6) (w 0x2b42e6858114c2 0xcae4f3885884e7 0x9ca24bc5392121 0x9ce419865305ca)) (q (w 0xb9636384d11a05 0x9cc268cba31091 0x9ce4198e1f0ca6 0x2dc2329d1031065) (w 0x2da432bc1a91e5e 0x1b1e3e183e08d7f 0xebc6c28107025a 0x2c02364c5d91832)))))) (q (q (q (q (q (w 0x15e2380c64f076a 0x4b463d472388ee 0xebc34c84b9097a 0x1a6473647c3902a) (w 0xed429d8a8f097e 0x1aac65487e893af 0x20cc32982fb1c86 0x29be79b87fe943b)) (q (w 0x205c3f48b69067a 0x2c0618087e89547 0x20cc50e882b1546 0x2876139884b0ca6) (w 0x212c551c5ff0d7d 0x1f4a60cc2731723 0x306440b4c7b96ca 0x377c6664c198ca6))) (q (q (w 0xabc17d89f10a06 0x20cc1398c191056 0x2a345164ccd8ca6 0x44208ac1151506) (w 0x344f885951c4e 0x151c3558409022a 0xbec47981190d96 0x20cc6668a1d04e6)) (q (w 0x4565b4884a8223 0x4460888c191055 0x444204ca3110a5 0x25d685e89748223) (w 0x2b4a088c111109d 0x2a8c4294a1d86de 0x213c42588470402 0x20cc17d882b0602)))) (q (q (q (w 0x205c4198b0104e6 0x1a243694a2d8ca6 0x194c40b4a318586 0x2a3639f8f549507) (w 0x20ca60cc7a71ea9 0x36dc2424ccd9602 0x12e4006807d085e 0x31046918cf5152a)) (q (w 0x33b434c85d9075e 0x28d41f88845208a 0x35424f84fb0a16 0x44432988170ffe) (w 0x283424782fb1056 0x33344198a2d175a 0x211406a8a3480fb 0x34c450688170ffe))) (q (q (w 0x194c5d6807d0e2a 0x28b441982fb1056 0x6a46fa407d999a 0x205c5e2884b10a6) (w 0xbec4158a2d00fa 0x9cc3298833109e 0x121661d8b7e80fb 0x127c17984cf0e0d)) (q (w 0x25cc25e8d29041e 0x444419848f0d52 0x4243f4470780fa 0x20aa383c8330e0e) (w 0x123c2424a2d8116 0x213c4228455030e 0x2a0c03e88f30e0e 0x94c01a8dba890b))))) (q (q (q (q (w 0x19c1e78a3d041a 0x216a383c1a908aa 0x9cc242886913aa 0xcd419d870690b7) (w 0x1c1e42785a316d2 0x46415d820110a5 0x121442d8707108e 0x27c4234201908a)) (q (w 0x127c27089fc8e0f 0x4e403c87d290b7 0x14842af817f0312 0x1a742498351001a) (w 0x17fc32b845510b6 0x1c1c42387e910a6 0x194c03e8485108a 0x20cc100884f04e6))) (q (q (w 0x40403c800c8403 0x64c78381391996 0x9cc100884a80f3 0x194c40b807d11e6) (w 0x23cc04f8dbe8403 0x36fc37090ee90b7 0xd4478682cf1e5a 0x216c157808b0fda)) (q (w 0x1ffa1a8c82b102e 0x216e3f488451fee 0x3ca474985b70e25 0x40dc5a68ddf05da) (w 0x216c7868f0f14c2 0xabc50e88f318ee 0xd4461488531852 0x1f424282011056)))) (q (q (q (w 0x444419865304e6 0x444424407d909e 0x1a64484407d80fa 0x190c349870c8223) (w 0x5c2139ce1d0403 0x134403e435193f2 0x121410782e8890b 0x39644a4420f9066)) (q (w 0x134669f807c85d3 0x16de32283b50b8d 0x20ac4ad8a510ffd 0x1214033883305f6) (w 0x337c7f488468ca7 0x214c2e98699091e 0x1f426884850e42 0x211c10785b690d3))) (q (q (w 0x174c434865313aa 0x211a329c48500fa 0x36bc03e486993a6 0xbfc6d746538ca6) (w 0x20cc03e8653102e 0x341c18cf48ca7 0x16fc85283f10ce2 0x174c34c849519be)) (q (w 0x2a5403e84d1090a 0x171a1c1c833075e 0xec433886ab041e 0x2a541c18c41001a) (w 0x134441985d3075e 0x4294499420f80fa 0xe0e46b8d0f0d32 0x35ba1d8c4231861)))))))) (q (q (q (q (q (q (q (w 0x61c147800d18c6 0x147c63387ff0706 0x194c422820f108e 0x214c41984850ba6) (w 0x83e03e84d10e42 0x20cc1078b011b5d 0x2db4268420f80fa 0x31fa03ec20f00fa)) (q (w 0x9c401d83e30ce2 0x1f416b8a871892 0xacc169420f8b02 0x4c4869806c84e3) (w 0xa3e28b907680db 0x253a1c1c33d1cd1 0x411a211c4f5151e 0x418c2e344858bfe))) (q (q (w 0xfc41d5864f092b 0x43a2268c4fd0a1a 0xecc03b83e30886 0x134607884d10f8e) (w 0x16fe3ff8a0d21cd 0xa942df84d121d5 0x1f42ed8d811056 0xf8a268c8550e32)) (q (w 0xf842e385bf8806 0x1f1c1d9807703de 0x25c64b887e88ca7 0x298c7ba49d38bb6) (w 0x13a470786370c6a 0x1ac422a855709c6 0x324fec5ff0a3e 0x1e8c1714a51820e)))) (q (q (q (w 0x39cc6024a8385be 0x6a45b4833d0ffe 0x1f41b48854969b 0x360c76a882a96db) (w 0x21143e9828500ca 0x212c38e846f08ee 0x35041f88d7b102e 0x11be38c884f0e3a)) (q (w 0x296223bc64f1a31 0x34c435488451e06 0xa1438e8d411096 0x6643e98719109e) (w 0x11dc24b881708de 0x2db4424835d0e3a 0x27a237c7e913a6 0x3a5a24bc5d90b9a))) (q (q (w 0x29440ff4b6d9e2e 0xc246548d8294a3 0x274c5a6881696ff 0x2e8c4274b4d9092) (w 0x2c0a5a6c849169a 0x267482482271f26 0x1f45a6884b0d82 0x274c15d86cb08de)) (q (w 0x29645bf446f9092 0x1fa4424846f1056 0x28a4429446f93a6 0x1572237c84908de) (w 0xed46a485150306 0x13ec28583f10d83 0x32cc514c46f09c2 0x125c4238bad0ffe))))) (q (q (q (q (w 0x1a94698884508aa 0x214c427846f13a6 0x310c21890cc9607 0x124c66f800d0766) (w 0x125c687849f0d32 0x11bc4938847013e 0x2c0c429871513a6 0x2ed407f8640892f)) (q (w 0x1b2442381a9054a 0x23cc415850f0ffe 0x274c40b884b060e 0x432c415430780fa) (w 0xfc436088468c83 0x274c27d850b013e 0xc1c422845509c2 0x125c122884f08de))) (q (q (w 0x39c4423424590a6 0x214c03e8bad060f 0x9143508d4111fa 0x142e183807c892f) (w 0x211422a8a29124d 0x125c3ff850b1b12 0x214c1228d4111fa 0x274c03e82d70d42)) (q (w 0x22cc122c84f08de 0x105224bc07d08de 0x10562c085d90612 0xb04285c33b1d59) (w 0x43541c284148d83 0x1764184882b1722 0x91436589d3102e 0x105624b8855109e)))) (q (q (q (w 0x4274364ca5920b9 0xfac86a83911096 0xdd442a807d05ae 0x427436483909453) (w 0xdd403e82d70b0a 0x2c11482b88d93 0x340c71983092092 0x212c2c085cd133a)) (q (w 0xfc436184910d92 0x2154365807d05ae 0x91424b84151452 0xae64e98817109e) (w 0x42744158a591cf1 0xae41c5838d1096 0x213c12289d3102e 0x189485742b986ea))) (q (q (w 0x2e1c4cb8e330612 0x16042e690d519ca 0x205a312c07d05ae 0x4d235fc5ff0d7e) (w 0x1a7459c8007022e 0xb5c25085471cf2 0x1afc4158a5900fa 0x105415c86251096)) (q (w 0x213c12286cb13a6 0x28bc15cc49710aa 0x13f469a894e882b 0xcf4493848f0ffe) (w 0x1896425881716d2 0x29424185630271 0x2bf414d80070046 0x102c69a895b1592)))))) (q (q (q (q (q (w 0x249c2478db11cf2 0xc24237854f13a6 0x274c56686251056 0x215442782450d96) (w 0xf0c20a82b9092e 0x294408181fe8537 0x3504381899d03ff 0xa6c52c8625140e)) (q (w 0x213c12286cb13a6 0xae424b885508de 0x3c6c23983f0848b 0x1f0c34c88ad1922) (w 0x17644798815075e 0x215415c8245108a 0x274c03e82d7092e 0x11ba122c46f0a9e))) (q (q (w 0x215486b88531166 0x91603e82450e32 0xa6e29080fd0995 0x3ae2122c2450fd1) (w 0x16244d242b98922 0x20aa20ac5ff0d9a 0x26a4737446f9bb6 0x44440a44738ca2)) (q (w 0x2a2a088c07d05ae 0x1314339449783e6 0x1c546f145898abe 0x1afe0878d288c4b) (w 0x83e2ec820f16ad 0x2a4c4eb891307e1 0x176403e82d7102a 0x1f0e55888468d93)))) (q (q (q (w 0x20564278b8b1095 0x21546c086c90f85 0x176486088531a8e 0x212a364c07d1056) (w 0x2676427891399b6 0xf9402688691091 0x31241d583f1080a 0x3604122807d05ae)) (q (w 0x123c24886990bb2 0x2b941f048698936 0x126c43489a98766 0x44a434c5d90d32) (w 0x1f416b82450232 0xfc426a8ddb13a7 0xecc250837f001a 0x21a446b83ab075e))) (q (q (w 0x28a6045881693af 0x3a741c28d81048a 0x31fc40a88e694a3 0x1764092804d07c6) (w 0x2056122807d01e2 0x213a4e9c4a713a5 0x2a2e42588fd090a 0x7dc1388227163d)) (q (w 0x193c5cb85c702c6 0xfc475a88550e2a 0x29444e9874109b6 0x2c74e837f1092) (w 0x3604122807d05ae 0x275c43485d91a62 0xec4f083e282c7 0x1c4a26dc64f0b8e))))) (q (q (q (q (w 0x39ba1a1c5c70686 0x16ee0e785bb12ae 0x16ec2e2857b1029 0x133c26983430ca2) (w 0x1284699837507e2 0x3ad442a84db0e32 0x34c4270824501e2 0x3469d807d0bb2)) (q (w 0x1f475a88550e2a 0x21a446b8d31048a 0x1b240b185d913ae 0x353c63943439056) (w 0x3469d808b1036 0x34c46c082450e2a 0x348a269c8d70bb2 0xe426785c70b7e))) (q (q (w 0x340888bdb1a9e 0x134c107808b1036 0x235c6988d81048a 0x119c63a41118bb2) (w 0xae428687d307e2 0xd0c5068191001a 0x235c2ec82450222 0x1b240b189d710d2)) (q (w 0x44636488491056 0x171c3e981cf1f09 0x11942188467109e 0x42a440b85d9048a) (w 0x100c2e041639b02 0x127c25286990922 0x436c0b187c4841f 0x20ac0888d6f1a1e)))) (q (q (q (w 0x58e195881c8223 0x326442a89cd173d 0x10d421b816319be 0x37fc1de8375071e) (w 0x1a5434c848f094a 0xe4c006849f1bbe 0x35bc6c0824500fa 0x172413681f68657)) (q (w 0x37ca1a1c64f0e1a 0x205c1dec08b01e2 0x21dc5c988528807 0xd0c42a840310e6) (w 0x174c35183f11966 0x37fc63c838d0662 0x124471584a505a6 0x1a5434e84870d32))) (q (q (w 0x1f416b849f1bbe 0x341958d81048a 0x294c675432b9ade 0x123c42483bd1036) (w 0x17346c08245090e 0x1c62b807d10aa 0x214a1a1c5cd0656 0x4821dec84f10b6)) (q (w 0x1c62b4403941a 0x125a269c5cd0656 0x125e4fc834f0692 0xb4c66482290291) (w 0xe44207849702de 0x5be0038d6f094a 0x2e7a24bc1190779 0x5bc24bc497013e))))))) (q (q (w 0x1a74248848f1092 0x3604122834309a6 0x5be2e685d30656 0xd0e1c887031b6d) (w 0x17340b7869918ad 0x125a0b7c32b000e 0x2e7c75a88550e32 0x125e1228d8100fa)) (q (w 0x72c11f80b10f99 0x27e40b882d302fe 0x171457281f30082 0x1a7434c8391081e) (w 0x125c62b84a5041e 0x1f44248b9f01e2 0xcac0038d81048a 0x4182de))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,10847144930335655264275),(2,220453289377796),(16,42374010715946587046437488984683856004),(21,47832446869511),(22,2029380564179484909574),(32,5050891988524452631538332992061621),(36,936859236566360199),(37,16979533911),(40,508946894765039623),(45,238713322386694149),(52,255041945181172799619350069264),(54,720660063086330001),(56,70126220870269782511984775),(60,9187307311654644162705),(62,16711999542),(69,8412530502476195242009),(71,4612140924325849178129),(72,1062975421308903557),(77,1013422626838913157),(78,1144052860663341242),(79,1139536063473451095),(85,5755942663878540451868),(86,127008962437301),(87,62871743399174749788635270),(94,77380144799411771899355281),(97,7010587004608040738951),(99,8523427206779433541764),(100,101167352160406),(101,968373436022988947),(109,1033125766064871882756),(110,1918587496001439842308),(122,53332153049120),(127,391843407506776071),(136,136904701452340),(137,117659959230615),(138,8412278309691410784297),(143,2951807851951936446485),(157,1764713253186938012756388855652373),(158,4501284810151336230941),(161,631415919036265033522105000068),(162,1033125767164584837124),(166,8744788123567508594866),(167,38388006895683750425165853),(169,85767745642504),(170,391853302507347993),(172,10201341985),(175,119860794826897),(176,8855473093254566387799),(177,67707225352706236258746393),(179,140202162593949),(181,76170444013856571874582668),(183,616564568016516618379236786357),(188,88859848194340627136561192),(189,69827377872919),(206,8597128604234179584178),(216,3726683684792017559557),(219,88255274414892394825711620),(230,495452587550908438),(240,15944596504584),(241,47830702170120),(246,5030631864864080937448332884230327),(255,1040453574142926980),(256,9445881516150925058238),(257,69826370846779),(258,30239858483222),(273,118209782145156),(274,4575067281746162974748),(290,16711999512),(293,123155772473377),(294,8560320698772861894829),(298,56628540219439),(301,30239925592079),(303,15101173961),(307,12819341489),(309,74962256284648831390654481),(312,103366241058963),(313,9445881520549642690750),(314,68725987008541),(315,596759038545247553771170816135),(327,53332421566486),(333,34155881083313161025019908),(334,1080968925809049744),(335,8449626711986783191181),(336,139653010940118),(348,1794205),(357,85770296369239),(370,8523427207879213932722),(372,138847336004556071919163742092154506379268),(382,1031438677367398553),(385,328785314732777492),(387,14362337335),(388,136904768397465),(391,2555860939762476901350322098241609),(393,1794244),(396,33539064520726),(397,4169401049958951755801),(398,17115859137477230673849324351485288454),(399,56630687965263),(400,2292127711867563191954186176897030),(401,4685936913317299150873),(403,9408915964911574155442),(405,75264155675699996171608198),(406,100064081977441),(417,636373421923131661928394956932),(418,110621398517234025747955790),(419,4575067281746364317724),(422,15053052124237509427229),(424,8117382639633007091852),(426,572019281995980887),(427,3800421132488084480022),(428,138551150149807),(441,1144015472704266390),(445,3320765255824928448516),(449,563009333559205917),(452,8560320698774204096645),(472,33854018585800178959499308),(475,999917328669024391),(478,9298239987021815939169),(489,68725987065885),(495,563012082002665501),(499,69826371108911),(500,224306412503116),(507,4575211414528773963804),(512,122406432604747098205863942),(513,702614869861646356),(516,136905305628796),(521,860288146155643045),(522,68727060865084),(523,1085495067304075400),(526,69827377635407),(527,62128917241873),(529,1040455223813529810),(530,38387453479846891496267846),(532,968384434159108228),(533,572019280922140745),(537,7637744768020833730696),(543,222852783929084810472502403076),(551,222657480679500),(553,59380405968901),(557,56629546967087),(559,69825498677273),(560,33853465129440271045066768),(565,123709689569425),(567,84672462872628),(569,636378258032270016914033909932),(571,9445881510652964102334),(572,72845344589573134576918664),(578,563012082607030340),(582,1801492083522560018),(586,71939646596761006392098838),(588,1017935026518900883),(596,1085491219885859022),(612,18135916674773720695455750),(613,34155881069802362142638084),(614,8560226109437798195345),(616,75264155427950332706742297),(619,1017936126030790834),(622,123155772317783),(623,4685981958111478079561),(629,1080987069293772832),(635,139103322218702),(642,8892393620597372223599),(643,9408961000907780808911),(644,11953940563712092479558),(645,309503447969474753250602401796),(648,116011832107030),(653,29319956358351318570876972),(658,53331683303456),(675,15302459539),(676,1144037465621504206),(677,68726255394893),(682,68725651234869),(684,247617327813474940895273492550),(689,554660008236449403129098764424),(691,38388006873148707509223452),(692,238706724847099912),(693,8707908163813708087502),(703,139644487065687),(707,37782953708079925550268453),(708,307038449625354691498689691676),(709,309519165776233372579153764377),(712,486444289657118765),(713,139104932896993),(714,128107199135909),(720,77077802691065268636467366),(722,4501505510174121058354),(729,77078319244940828349309135),(730,119989097514885949906165778),(731,8892375605649576943782),(734,563017031214735452),(763,5050887035553782858534216700076057),(764,828762947018883204),(768,8412179216206829903913),(769,572019281996062765),(772,980486898678163469707078221865),(776,8117472717124656111752),(777,77380660758732454326886425),(782,1842001386330562566),(784,71939646596776410226475208),(786,1148557009912316124),(787,8523413693780588830886),(800,968377286326796340),(809,8560329702676064968873),(811,4612172462716575195177),(812,1080995317645164735),(817,8449545648294411444359),(820,4169450593401734242312),(825,4575211414528572620828),(826,950316152532951113),(861,232759023551496071958751133700),(863,64987511369142464777699462),(864,2535437389880892163793880449433604),(867,8560194582587783577734),(870,563009333827764284),(877,391853303446970375),(878,9408879931159101571112),(883,9408979020804318355639),(884,508960089374457885),(886,436900846270390297),(888,2662693),(890,3210062261837581516825),(891,140202833797270),(895,64986552030355444596727918),(896,1153061707843297487),(898,110621361578704934185582662),(899,1139536064413237416),(900,77077913344508114605678737),(908,140204444623079),(913,9445746396615486472337),(920,213856219611140),(921,69822679662617),(922,1769943792292634630),(923,218254266122244),(924,633901471333153050184327233708),(925,213858904293420),(926,222652312633348),(927,224851335888900),(930,1044949476249731207),(931,56630687752199),(932,56631425687559),(934,3252517),(936,3186983),(937,309514329740787404001386004512),(938,3252519),(940,8486403041664314974233),(941,216057927548972),(942,213861052039244),(943,217707194990636),(944,216060075294796),(945,222105241501740),(946,224854020571180),(949,3350833),(950,2250764014361342476316),(951,30528181174660752589791238),(953,1819484489450373164),(954,4645201700444790253693602452676741),(955,68725651234845),(956,4422080338314117699579800034803847),(958,59380540940324),(959,3252549),(960,3318085),(963,3252551),(964,3318087),(966,314474553079746102691931717695),(967,222657145061452),(968,217709342736460),(969,224307217989731),(970,216060880781411),(971,53327991848980),(972,454893802491289620),(973,7674566190327676338225),(974,3318097),(975,30239925518361),(976,2576175538829280073252304631316526),(977,2029371555881054167044),(979,15089828488004130512916),(980,3285359),(981,140204713058529),(982,100615582834820),(983,1031432077814243388),(984,33853944789819433645621292),(985,486444289657053225),(989,454900949786730537),(990,1148541615004664012),(991,454903699236659205),(993,117656268021815),(995,14765596806),(996,5756068777312087449624),(999,3800421130838347161625),(1002,900803498021822473),(1033,833250047327371304),(1036,16980574295),(1043,436891499951816733),(1044,88859811125191751070040070),(1046,1035897739122647065),(1047,279801652587471652243129090089),(1048,328801257114370053),(1088,905324690440110213),(1101,463922444504809545),(1102,140202699579596),(1103,34088551858201),(1104,3800421132488487018521),(1105,69827377741886),(1106,69827377741879),(1107,572019281995948105),(1108,110511187443849),(1109,53332152991769),(1110,1148536116574019782),(1111,463909248217432086),(1112,463922444504735766),(1113,69827377766455),(1114,563003286044123168),(1115,314454301432251563378183651334),(1116,1071984270166614182),(1117,572025879736934462),(1118,75264524642111616764641415),(1119,1153061708313116883),(1120,1802459),(1121,8117549265122436989068),(1122,67624126308374),(1123,69825297047574),(1124,51682885394454),(1125,2056412),(1126,140754468831452),(1127,34088551882774),(1128,47832917008437),(1129,4685981958111276752969),(1130,69827377725500),(1131,14094508165),(1132,16845971589),(1133,136901614051368),(1134,101715094208552),(1135,52231030382612),(1136,141303955292256),(1137,101715093651496),(1138,60480052568134),(1139,141304358969468),(1140,141303955308668),(1141,1153058409375014952),(1142,9187550532427432140998),(1143,33854018585810625662386222),(1144,1148557009308360905),(1145,136904701452472),(1146,8191322751502737924134),(1147,17531453724441157293981700),(1148,140204713124072),(1149,64987179143083960426365063),(1150,141295700902008),(1151,128101158518824),(1152,128099816112168),(1153,8707894651363880632489),(1154,101715093667880),(1155,101708449775640),(1156,1040449725517078678),(1157,101712878960664),(1158,572017632124526614),(1159,2535531480880623379406947543465988),(1160,101716972601368),(1161,1026890542418370652),(1162,71939646596776408078729384),(1163,16980386011),(1164,30240126828564),(1165,69826371133495),(1166,136902688039081),(1167,10469777441),(1168,3320765255823988736044),(1169,77077913330979720920457388),(1170,103366442524819),(1171,1802455),(1172,454903698095767557),(1173,140754468380829),(1174,463922444504342535),(1175,16980263069),(1176,121510666289309),(1177,14832746653),(1178,13758963869),(1179,1000271571706995785064201109508),(1180,8781695141206178586793),(1181,16980295801),(1182,140200551833772),(1183,1148557009912398008),(1184,88521223381088),(1185,9408884439712303341743),(1186,1013396238090027144),(1187,69825498669118),(1188,252556090025577527100190015492),(1189,9335137992517187403981),(1190,572019281996005438),(1191,14631452878),(1192,9298019301845659697308),(1193,1143976434672001097),(1194,1153058409375260853),(1196,563017030140600349),(1197,14094549149),(1198,32989040254996),(1199,562980193548083220),(1200,9408839381171007447110),(1201,328789163828887577),(1202,8560320698772861632646),(1203,13826072733),(1204,1071983716048068679),(1205,574464933982412659306904363028),(1206,328785314934104086),(1207,121508719468666),(1208,136904768299032),(1209,14899929238),(1210,563005482785480745),(1211,454896551270432809),(1212,633901773896041289189075361833),(1213,1044961022799585444),(1214,563003283292266521),(1215,105007051849766),(1216,572010484829143110),(1217,508960090515644448),(1218,549710364953505967435875033096),(1219,62871559102898836482433156),(1220,127005875298344),(1221,9187523483888545759384),(1222,34088551882790),(1223,1153061709319880926),(1224,463926290647785513),(1225,3320765255821304053764),(1226,2140029502323630850052),(1227,76171182117838041390874820),(1228,139100905971886),(1229,14094467165),(1230,1080989263418335324),(1231,563012082606932016),(1232,508960089106333764),(1233,32989040255012),(1234,563012082606768164),(1235,101167352160420),(1236,8560329705973458960519),(1237,8449505102702283374745),(1238,51682885181459),(1239,1126024165750956215),(1240,137997232881726),(1241,572025877320769606),(1242,69827377741871),(1243,90713266470932),(1244,508960090381426720),(1245,123709756727431),(1246,9445818464106941382829),(1247,5192920853160968408155732638793927),(1248,140204578291884),(1249,31133455808768451700531209),(1250,4169401049959085973529),(1251,360328107062009881),(1252,3800452665382795665433),(1253,30240126844950),(1255,594266229667752448791673356313),(1256,47830903496712),(1258,436896997510029337),(1260,391853302507372569),(1261,15369732229),(1262,83015275585544),(1263,4685981958111276490793),(1265,103912238432348),(1266,436871705521209361),(1267,328801260268757017),(1268,68727664648261),(1269,846777897297813668),(1270,125908712800453),(1271,130300517498972),(1272,136901480063140),(1273,436899746758729745),(1274,495452588020785190),(1275,67627213692996),(1276,103915996954781),(1277,103915996954652),(1278,314474553079768624538963222581),(1279,1157565308677881968),(1280,136904768413877),(1281,101167217918125),(1282,1121499673590669476),(1283,1121527164602982497),(1284,6789108968389319205000),(1285,391858252256043033),(1286,85768416796697),(1287,69825297104947),(1288,70126220757660545743331415),(1289,328793011515498503),(1290,1153061709319880894),(1291,8302034753246343700625),(1292,238708374114467845),(1293,3320765255821773955076),(1294,9408879910273146044591),(1295,1720413),(1296,139103053660364),(1297,16980353230),(1298,14161068164),(1299,136904768397481),(1300,8412530541509596594201),(1301,8855337961074476171289),(1302,8412152194057900466201),(1303,1761476),(1304,563009331076177940),(1305,391851654179504153),(1306,328785314934104084),(1307,1044961022799282309),(1308,454892702174330888),(1309,391851654649405462),(1310,3726571094801937383449),(1311,118211593625623),(1312,108312969494662),(1313,562980193548083225),(1314,62870636653085369849487502),(1315,563000534983155732),(1316,562979093835128857),(1317,572010485164728400),(1318,238708374114582547),(1319,72845455256526777952116878),(1322,137454121574547),(1323,127004800630824),(1324,136901614051380),(1325,136904768167988),(1326,16979828883),(1327,7674552683927042113669),(1328,136904768413849),(1329,563017031214342189),(1330,65799321285695410100350830511153790980),(1331,1747451636101980164),(1332,85770296074293),(1333,51682885550135),(1334,53332152991799),(1335,123707407409180),(1336,67626274054214),(1337,9371454952833972625481),(1338,9663946777),(1339,3726571094802340061209),(1340,60480052420678),(1341,495452589698629654),(1342,508946894765039624),(1343,572024230469492830),(1344,2878034374362090676251),(1345,2287643987311497232388),(1346,1044962122512515238),(1347,1121523316177813670),(1348,117657945956485),(1349,77682339374285297386487876),(1350,309519165554809363059594805252),(1351,1040455223410835663),(1352,18135842856281025699545094),(1354,118210789040275),(1355,14430027926),(1356,69827176046639),(1357,60480052568102),(1358,136904567234744),(1359,118210788794515),(1360,6789217039384729919580),(1361,563012082606710825),(1362,38387490413869084560539692),(1363,463922444504735782),(1364,1153061706769506511),(1365,495452588557656105),(1366,572019281996062758),(1367,6789217068524942598277),(1368,69827377684535),(1369,1153045213423935648),(1370,139104932995124),(1371,69827377872990),(1372,9445881516150522241184),(1373,1153054010859249824),(1374,905324690909896837),(1375,563017031214735420),(1376,9408979025199143248053),(1377,105011884302430),(1378,906210194089666827543604756526),(1379,77380144848943670346965168),(1381,1605725),(1382,136904701681848),(1383,617055276256231441),(1384,8560329705974398599375),(1385,8523251547150365376687),(1386,436889298781020182),(1387,56631426015279),(1388,1139543212715417788),(1389,4058747614811174461495),(1390,5172633490890096238072543470485671),(1391,1148557009375502524),(1392,69827377684542),(1393,8855401035659521876039),(1395,572025879736934494),(1396,124806919266468),(1397,69827377856604),(1398,75264192600716641195188359),(1399,1085494519158849702),(1400,1031448572636569773),(1401,72543813890236556329541705),(1402,9445818460806795747517),(1403,9372026932528314458153),(1404,463918595878494230),(1405,1080963973643952151),(1406,138551150108828),(1407,1031425481885761669),(1408,136901614297112),(1410,1148541614467260563),(1411,572019281995890736),(1412,117659959222405),(1413,69827176570927),(1414,55617339886213690410459230),(1415,572019282331623472),(1416,22541666271249),(1417,9482639885311252045960),(1418,508966136420106257),(1419,72846082459336082153635976),(1420,8117414159882596360325),(1421,29139474259987),(1422,463926292795432998),(1424,140204713058509),(1425,8892371098750475092104),(1426,8781690632659889864870),(1427,40133852315665),(1428,119860794851527),(1429,1085494519158907081),(1430,131951059410985),(1431,69827377872958),(1432,9445881516150320717996),(1433,9445881505698315427862),(1434,14430052485),(1435,1085493419378811016),(1437,819738705199775877),(1438,9408884439714182652111),(1439,77380144857964065217847501),(1440,140202833862860),(1441,1153061709319733421),(1442,5192923331761425220963174599852246),(1443,17593863946245),(1444,1139547610225057961),(1445,69824827285557),(1447,9408668240540568223894),(1448,1720389),(1449,463918594066161671),(1450,14647106647829904506884),(1451,1121527164602982598),(1452,824242854582960260),(1453,3800421132487614603289),(1454,9445818456959444811983),(1455,1148550411231920335),(1456,1148550411634647175),(1457,633901773896658357116427010258),(1458,508929300297359377),(1459,1031448024357421262),(1460,4612194980714644938793),(1461,6493974569610130817105),(1462,2190750330704319398414422465003566),(1463,184665178854596613),(1464,563009333827960868),(1465,508960089106317320),(1466,508960090381459488),(1467,562979093835259945),(1468,4888650045273936100151234779332776),(1469,31131979875570177766735876),(1470,3800484196624749502471),(1472,463924642386993193),(1473,1787959290313760772),(1474,508967237811183693),(1475,1121523316177797284),(1476,1837530776884428881),(1477,563012082607079492),(1478,572010485097168925),(1479,4612240023311276949550),(1481,572025879736918076),(1482,309519165997576282116484087837),(1483,1135030266031128732),(1484,53332488708128),(1485,1787980734951661572),(1486,77380661420770396583018518),(1487,68916667739741308687400985),(1488,8523595835),(1489,136905372786913),(1490,1148536116574019785),(1491,77078245336349749439611014),(1492,1139543212379906212),(1493,34088551653395),(1494,16980304029),(1495,51133398310982),(1496,55617339782623201728381015),(1497,463926291654434857),(1498,247725470450524196),(1499,8486074293188255211561),(1500,1148550411634614491),(1501,139102315454665),(1502,1823973793681547270),(1503,572019281996062790),(1504,37782916774036839080493084),(1505,508963389520404559),(1506,1761373),(1507,51132458672198),(1508,34156213048129349400985616),(1509,4132331908230449299472),(1510,486444287844851717),(1511,125357748953229),(1512,68916889231292180689322141),(1513,28715308972093318854197292),(1514,33853243727977340482420752),(1515,314470621930798349222781698064),(1516,328793012119535641),(1517,127008492937417),(1518,463924644064911433),(1519,981902929958609095),(1520,8486470657789723353222),(1521,74960817226978739038134422),(1522,53332488618047),(1523,1148557009375387855),(1524,132503634845841),(1525,1035942826683719814),(1526,436900845800652817),(1527,77077913376038260135559344),(1528,59380540940356),(1529,572025879736934455),(1530,119688342051733960718024733),(1531,55531578957860),(1532,2515249074903823188992562502352900),(1533,69825498578969),(1534,4612194980714175078429),(1535,69826370822199),(1536,68726725288027),(1537,3726683708984293662752),(1538,15101100189),(1539,14765711556),(1540,572013781216305193),(1541,68726255132717),(1542,436896997912944648),(1543,1918587497101152796676),(1544,247720521641435143),(1545,22542538678277),(1546,631425591586668718407550746814),(1547,77078282337941882249027756),(1548,309519165554809368008336810004),(1549,122604070346814),(1550,30238717452308),(1551,72846562295392469364818062),(1552,118203875909655),(1553,26391030702085),(1554,20937612838337926415639070233078210578),(1555,122604070346807),(1557,4462345539458107365284267191083012),(1558,69822679785494),(1559,33853944789827131569438764),(1560,33854018585804027250196524),(1561,1459221260285812740),(1562,302088200883787143912926838834),(1563,121504423968819),(1564,436900846203641888),(1566,360328106927792153),(1567,1148548762098712766),(1568,968389382095954055),(1569,76775645027646455489872070),(1570,122060220711062),(1571,572019281593180185),(1573,56631627382820),(1574,3800358072196287201305),(1575,391835709717291015),(1576,8191322725117680476198),(1577,132505782591689),(1578,1824027674583752780),(1579,125358420066436),(1580,9445881521099398504638),(1581,8412715214939755036824),(1582,69825498677280),(1583,427876601364160520),(1584,9298280541413594202313),(1585,121502545199136),(1586,138001058799780),(1587,563003286043729945),(1588,4612176964119393968160),(1589,1783495277937418316),(1590,140204444623080),(1591,999917328869679127),(1592,563012082606710829),(1595,828761849185288349),(1596,70126220951332925597876358),(1597,648580471500079129),(1598,1044949476248707081),(1600,436892599463739424),(1601,563005485335814217),(1602,1067478469435760772),(1603,17115088373725246352256545798156886020),(1604,563000534513197081),(1605,572025879736918045),(1606,851249056298344516),(1607,47830433693704),(1608,140202431144134),(1609,88255311515560969450618884),(1610,68725651431484),(1611,1076486768202145926),(1613,15101305038),(1614,563009333156831302),(1615,436900845800595473),(1616,4169401060405856100425),(1617,139104932864184),(1618,140204444491960),(1619,563012083211083824),(1621,9335178533710866424028),(1622,9408911450314413629510),(1623,16980385988),(1624,68725852823612),(1625,1153060609539834076),(1626,121504558719036),(1627,6789217054780443140229),(1628,828762948696744071),(1629,69827377766429),(1630,14610226678178284904519),(1631,67625804152854),(1632,9187564039927376380049),(1633,8486470663288422318214),(1634,1035946125218201747),(1635,508963389319012425),(1637,101165808427143),(1638,136901613240344),(1639,14765744324),(1640,53332488675408),(1641,55617339782617703767531593),(1642,455617247499303311754627047497),(1643,103912372674652),(1644,8892375604550803300525),(1645,572025879736918108),(1646,1148554810352263352),(1648,53332153073696),(1649,1085497268072390820),(1650,1121526065091354820),(1651,463922444773285961),(1655,1842020078028251140),(1656,232759931426677612220204130308),(1657,563012082741321796),(1659,77380661294714143680905388),(1660,125908847050953),(1661,508946894630887441),(1662,508946894765105169),(1663,118210789040263),(1664,37782510923160213040316434),(1665,1126026915805282482),(1666,563003285104205849),(1667,887312493034512518),(1668,29139004497942),(1669,436878302859436054),(1670,77380144799410672321093833),(1671,14765596805),(1672,1139533865389334624),(1673,76171182117838041390915780),(1674,9408884439714182586569),(1675,9445881521099398504670),(1677,9445881516150522241214),(1678,463926291520200745),(1679,70126147096801536703266948),(1680,15369650377),(1682,1139548160517439645),(1683,1062977070777835684),(1684,118211594543254),(1685,140204444623049),(1686,34088551882777),(1687,631425893781112969947026628630),(1688,140754200355017),(1689,1720525),(1690,1148544913002610895),(1691,140202162643094),(1692,9187518998432538239112),(1694,136905372737720),(1695,140754200436967),(1696,140754200355045),(1697,69822679785497),(1698,15369773261),(1699,140204444549345),(1700,14899929286),(1701,122060220809351),(1702,14899929223),(1703,118211594215559),(1704,136905372795105),(1705,572025879736934487),(1706,77380661420845722727334094),(1707,8449491560009442959410),(1708,1157564205609975989),(1709,4665444488107986224187216522969223),(1710,139102650998985),(1711,8892375592454497796232),(1712,623994323909329235073845215428),(1713,9445881516150320914622),(1714,1148541614467727495),(1715,138003609215111),(1716,15101214877),(1717,9445746397715199426717),(1718,15369732297),(1719,1802387),(1720,1013428127551135879),(1721,15369576595),(1722,136905372770529),(1723,123709488226505),(1724,127008694264015),(1726,1135039063399170237),(1727,122060489285767),(1728,136904701288617),(1729,140754199945369),(1730,1040449724912705683),(1731,83017289097266),(1733,68916188137913343383117974),(1734,69827377619015),(1735,9150634525732254580777),(1736,8560329696078257004680),(1737,69521425950599287018160262),(1738,628928550730809070446285496345),(1739,824256599484973119),(1740,123709756727446),(1741,122060220588185),(1742,139104396026057),(1743,828762947891413139),(1744,91816133935174),(1745,1010278759882413210262051225629),(1746,1148557009375502556),(1747,11953940559863398596612),(1748,140204713124024),(1749,4501446951832146714645),(1750,1139547611097530552),(1752,8597128604234179608757),(1753,4612140932571314167849),(1754,140754199715892),(1755,139653010940109),(1756,454896551404675113),(1757,30829748465705265861550086),(1758,7895909108658213396501),(1760,14942268071505056833607),(1761,936859236700397701),(1762,423386197419933718),(1763,1121528813735829657),(1764,2832521351001025697565294186248716243516326020),(1765,123315045795670693455175712),(1766,9408924972660920205478),(1768,563003284903239712),(1769,562979092895604761),(1770,118478530806414892184436742),(1771,3578997142212260896793),(1772,4612235519709502054470),(1774,123709689569481),(1775,14765301893),(1776,423386197889835030),(1777,1153061709319749852),(1778,563017029805056045),(1779,53332622778385),(1780,70125372288515544475574439),(1781,16617114660564635238629881849370001412),(1782,563000534513369133),(1783,391858251249369095),(1784,8560320685028899356804),(1787,122601385639958),(1788,623979512870726807162134495388),(1789,123708548292741),(1790,16980386007),(1791,116010826244260),(1792,563000534513254429),(1793,15369691337),(1794,1148557009375518910),(1795,887265758219247657),(1796,3320801288470640820242),(1797,1148554810352271544),(1798,1130525566690705558),(1799,572025879535558743),(1800,563003285104230429),(1801,463909248217456662),(1802,125909182669001),(1803,53332488675353),(1804,2068937015120757474300021983723524),(1805,423386197419933721),(1808,1139547610023387289),(1809,38387195238940657974698009),(1810,14094213253),(1811,14429757573),(1812,1153045214430617760),(1814,314470623664994976676645617668),(1815,9445818456959444263057),(1816,15101255837),(1818,139104932921569),(1819,454892702778236933),(1820,463893304023654407),(1821,1148557009174143198),(1822,463901001544704022),(1823,38387195238940656766623769),(1824,3800484190580187258921),(1825,140754199961781),(1826,1153045213155139729),(1827,47833453633555),(1828,463918595274121235),(1829,72846377778403339872559238),(1830,495452590436966473),(1831,495452590638293065),(1832,8116990778631300653126),(1833,391843405828882440),(1834,131406069620886),(1835,22972247214590536647245830),(1837,18777313049618029261631753796550967300),(1838,549710364953505967436479070233),(1839,47832447107091),(1840,463918595744276548),(1841,563003284634443793),(1842,8412706204991989809284),(1843,532377689003484988348226076697),(1845,69825632854041),(1848,8523538487),(1850,725132872629583952),(1851,69826371108919),(1853,1148557009912447198),(1854,62127776063527),(1855,123708883902597),(1856,311994743623349224523654709292),(1857,1153054010859167904),(1858,69826371051545),(1859,6107619353),(1860,70126220505415531538866201),(1861,1080932088410931287),(1862,15235514564),(1863,53332622811168),(1864,139104932995273),(1866,1843419),(1868,105007051874326),(1869,30829305680793252013326340),(1870,1605779),(1871,391851654716334102),(1872,71939646596753318401589398),(1873,136189121869855490242397749252),(1874,26296461114090893613383687),(1875,21762140573662811898560516),(1876,247606143699950350403966746630),(1877,17531416839961858464342022),(1879,125909182521501),(1880,122060220588179),(1881,454892702778335252),(1882,70126220505421030774726681),(1883,9187564039927511089359),(1885,1764713253186938012756388855562244),(1886,3542193746400837730332),(1887,572024230469533775),(1888,3984951620871116988437),(1889,572004986935435337),(1890,101167217582213),(1891,1040457422433755271),(1892,828762948898177174),(1893,1031424932129742981),(1894,9408965508355497320620),(1895,1071983720074371111),(1896,391847256133115929),(1897,69824827506713),(1898,454892702644117512),(1899,9371909829592087273534),(1900,963883583378350217),(1901,1148550411634647206),(1902,1071984270166999175),(1903,3210062261837581459476),(1904,279807093639166693904405291014),(1905,463904850171043881),(1906,463901001410486280),(1907,122405768521960444662013958),(1908,8560226112736668483719),(1909,29017540449518823783596048),(1910,1035949974515990728),(1911,37783101318059662709833774),(1912,463901001746030614),(1913,3800452665381587591193),(1914,572013781216206870),(1915,896286152419237989),(1916,216195324652494865),(1917,88512363937800),(1918,30830818381368988665061396),(1919,4827785482278566801817606686490711),(1920,3210048751038498021398),(1922,549493036447866899),(1924,51682885427219),(1925,968375085223272584),(1926,100617461989529),(1928,1013431975908999325),(1929,391851654649405465),(1930,29140346839060),(1932,69822679760921),(1934,31131795439656287464644612),(1935,3800452665382795665449),(1936,17531343052985563626119172),(1937,463922444504735799),(1938,328789163828871193),(1939,38085258954455229361668140),(1940,1135030266232430748),(1941,1035941177416278183),(1942,140754199961753),(1944,4612194981816908029993),(1945,69827377856572),(1946,38387564200843729929953305),(1947,123707407442073),(1948,8855446084306689687696),(1949,123709890969806),(1950,495452590168531017),(1951,4685981954812607651913),(1952,454917443333464069),(1953,119989614280447733327347718),(1954,62569327638966539927036037),(1955,508966136688746544),(1956,761925),(1957,126457260597391),(1958,360328107061878801),(1959,860235361274994713),(1960,2089231806845364757556692634509333),(1961,563003286044237904),(1962,15053106176229332672544),(1963,27203708975707365537128454),(1964,68723436593188),(1965,83019436843090),(1966,572024229798355023),(1967,3689691126247949647876),(1968,309515537338333352333466976260),(1969,572013783632502857),(1970,436891499951816712),(1971,140754200338633),(1972,283753167957860360),(1973,572025878931587117),(1974,68726725271643),(1975,508960090515644441),(1976,572025878663061551),(1977,68726724976693),(1979,132506252427473),(1980,27203708975711765798461486),(1981,62129789599789),(1982,508967237274173517),(1983,391843405828792327),(1984,30829748429675369062522886),(1985,563017031214809165),(1986,508929300431577105),(1987,423386197420032007),(1988,67627347927078),(1989,572019281996005414),(1990,508950742586228783),(1991,508950742452011053),(1992,508960090515800137),(1994,950363987329343654),(1995,391835709247488007),(1996,572013781216206873),(1998,123616465476733266517180420),(1999,9408924968812025708745),(2000,508966136889843753),(2001,563005483926495240),(2002,15101173893),(2003,319778115947659271),(2004,76473265944723366846775390),(2005,68726724984891),(2007,4501469469831491633191),(2008,1148541615004565708),(2009,1040457422702567571),(2010,69825498374169),(2011,125358755610756),(2012,77077507502626044510847176),(2013,62129655373895),(2015,490917101146767368),(2016,69825297096763),(2017,1148550411634647238),(2018,574473397017020715468198314121),(2019,1783487578738401321),(2020,9335137994714801275044),(2021,222855504012178968679329153063),(2022,68726725247027),(2023,391858250309730311),(2024,1787969185918369801),(2025,77077913371533560258347208),(2026,118478493705750165850341382),(2027,140204444623077),(2028,463909248217538601),(2029,14647165198473687015494),(2030,1035951624051941576),(2031,1085497268072390852),(2032,4686022487208381456452),(2033,807160482324201356930176049158),(2034,98531217821736868141146180),(2035,27203708975712865108738092),(2037,14905478150204336472081),(2038,1040449725516685447),(2039,2576106208443833637324310746021892),(2040,968375087236694163),(2041,47834259333127),(2042,1153061707239112815),(2043,4612194978516493901849),(2044,9445872508950932046030),(2045,47832312815641),(2046,47830702170132),(2047,123705863905308),(2048,1144037465621414094),(2049,9408857406568660320428),(2050,9445881521098123239623),(2051,77380661420840224095264902),(2052,1004372544281518183),(2053,38388006895683750760710169),(2054,633902378027517761154866208951),(2055,38388006895683748076167193),(2056,4612109407376003186714),(2057,9445881515601102094555),(2058,125908847091845),(2059,70126184003803232857030790),(2060,15053007084392475664460),(2061,139100570427549),(2062,572024230469156911),(2063,418877101442629640),(2064,7674732831760427630725),(2065,490925348289396781),(2066,77380661380305079072579744),(2067,141303419248764),(2068,1013431975908974737),(2069,162184005533772),(2070,53331616145440),(2071,76775645027646455489609894),(2072,69825498677277),(2073,15100780691),(2074,240187571256538982056904933380),(2076,1148557009375445212),(2077,27203708975718360653381641),(2078,391843406298685460),(2079,563017030140936269),(2080,77380144848943670346776751),(2081,51682885550105),(2082,1040449724913066167),(2085,828761848916770973),(2086,1967628966458616865710637108477956),(2087,69826370846771),(2088,463924093772226582),(2089,495452590436704303),(2090,508963389318815791),(2091,131407545245776),(2092,279805279438555332391464910852),(2093,62129655373872),(2095,77077839584549018143350918),(2096,7342632904285098229892),(2098,218254736023556),(2099,136904567095465),(2100,463901001746030617),(2101,563012081197359145),(2102,17115798362061032546993464388738154519),(2103,31133160660864922755940356),(2104,255033179546553311831286497284),(2105,4575076290594685100060),(2106,436889300727111688),(2108,136904768413720),(2109,508960090381541455),(2110,88859811125186252303917062),(2111,436889300593090577),(2112,9187527987482803634230),(2113,1153061709319626942),(2114,38386973769907788069445657),(2115,15717548459156403866714118),(2116,34154294447124747430969348),(2117,79171347529801),(2118,110621398472192531379216462),(2119,1085494519158710445),(2120,1153061707239350462),(2121,100617461899414),(2122,1085494517682479270),(2123,74960116241685743234367633),(2124,454917440850173957),(2125,8560329707621518287023),(2126,4612194980715181809705),(2127,16980336836),(2128,1148555906038071348),(2129,14161658060),(2130,1085494518957596873),(2131,9445818463007429484711),(2132,14765637833),(2133,314470321470447071964445335577),(2134,77380144848956864553672879),(2136,9445881515601102069975),(2137,4685936895723972141081),(2138,572013781216280623),(2139,571987392802971689),(2140,9408884439714383716527),(2141,53330005139476),(2143,328789163828887559),(2145,1044949476248707141),(2146,2292135137996457148764911801876486),(2147,8560226112736668975239),(2148,1130507972356915350),(2151,508967235126427693),(2152,238718270792957957),(2154,1148554809681158351),(2155,139104932995303),(2156,76473745614119079718666312),(2158,72544035706033949131579433),(2159,3579091728801565245449),(2160,1135037413527888044),(2161,490925348289355796),(2162,119860593500357),(2166,572025875709927444),(2171,127008962584740),(2172,727939572700690847966047551493),(2173,8117414157133615865989),(2174,67405252188283597323616392),(2176,62127776047141),(2178,1819487788119474205),(2179,1026935627428962436),(2181,32989308690452),(2182,571983915489803958286568579094),(2184,69823804758733514997424190),(2185,66498963746517840032841861),(2186,882809992918786214),(2187,436896996167753753),(2189,9445746397716005118153),(2190,16949563708181030193928527322701692967),(2191,57430765657764013261602950),(2193,3579060193705750372372),(2195,90716957892709),(2198,12819284141),(2199,470472832268456805746699067465),(2200,140754200436937),(2201,4132331908230315040784),(2202,3800421132487614603286),(2210,391843406298685448),(2212,140754198904856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742961 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x353c60383430b8d 0x1c020848f1a92 0x1060b786a50656 0x83e32289ed1179) (w 0x1bac0a6c69d0299 0xc9c116872b0696 0x83c252838b049a 0x127c34a869d0922)) (q (w 0x16045ab8a8703e6 0xcac0b786a50082 0x5be4f684a48083 0xdd40b18a0b173d) (w 0xeec1dc849102de 0x121c02083930656 0x1294122807d1b02 0xc1c42a4041893e))) (q (q (w 0x17344b28aed1a8e 0x1046b7807d0b02 0x127c247830682c7 0x127a0b7c07d10aa) (w 0x15e20f9c0410a0e 0x3e941f8420f9df6 0x1292126c49f0922 0x934033820f220e)) (q (w 0x211a107c84501e2 0x205c126820f1f6e 0x3604122816300fa 0x5bc0f980410e3a) (w 0x37fa020c82b0222 0x21520b1c49f1bbe 0x214c38e816f8f86 0x108a0f9c07d0a02)))) (q (q (q (w 0x21520f9c1f3091e 0x214c327820f933a 0x2840cd424d9a82 0x37e2183c5770882) (w 0x1c2c2ca83290d2e 0x1f416b850708ee 0x5bc5d1824d0d4a 0x5ba126c85300fa)) (q (w 0x138403e824d0a7e 0x7cc28088530a06 0x13fc27a83f11af2 0x7ce5cf886682df) (w 0x1bbc39586e11b61 0x1aac2e986a902de 0x4641de8848849b 0x36a435585d3048a))) (q (q (w 0x20ac088804102de 0x27c24781f28653 0xca442a872b049a 0x1040b78d81048a) (w 0x174c3548acd0222 0x451204fc82b0d56 0x2124033808b141a 0x205c122884500fa)) (q (w 0x2122045cd8102de 0xb24681424d82de 0x1b7c672859b0936 0xca62e685810db2) (w 0xc9c24884110ad5 0x16040e182c908e6 0x211418d884e864f 0x17341938b8706ea))))) (q (q (q (q (w 0x3ca41268245140e 0x3504194816f0e56 0x22e6c088170116 0x15ac11682c905c9) (w 0x174c323866f19c6 0x2122126d08f0b02 0xb26794824d140e 0xb244248eb51451)) (q (w 0x435c69f871b10aa 0x5bc04f808b0ba6 0x360412281110082 0x2de2045c07d1056) (w 0x2454216822721c2 0x315a04fc6450b82 0x1a6c34c82d31c4a 0xfc446a8331013e))) (q (q (w 0xb5c6c084e110a6 0x1c6c42a85d300fa 0x274681409f9a7e 0x3411582b30926) (w 0xfc43228edd122a 0x1f416b881d0bee 0x8ae2c085d3048a 0x8ac50386450499)) (q (w 0x34fc38d86ab013e 0x27e0b78d810ba6 0x265c39590d513d9 0x8ae2c085cd1a82) (w 0x138435083751515 0x27c39586ef0456 0x5bc28784fd0a1a 0x7cc70b8848849b)))) (q (q (q (w 0x3604122824d145e 0x13f4286809f0456 0x936270816f0a1e 0x205c0788ad51089) (w 0xfc4126870103e6 0x13f4286809f0456 0x1f46c0816f0a1e 0x1a5c0ce424d848a)) (q (w 0x21220cec70b117e 0x214a126c16f049a 0xb2643b887319b6 0xb244228f3f109d) (w 0x315a0f9c24503e6 0x7cc2478d291676 0x151c1f8824d10aa 0x13f4286809f0456))) (q (q (w 0x13840b7808b0a1e 0x46403e82d70082 0x4444158d81048a 0x22e0cb87228083) (w 0x211a04fc5171ea5 0x18d477741119d6a 0x1046a1807c82df 0x350c42a41f3848a)) (q (w 0x1aa42ed830a8457 0x46403e82d70d4a 0x93602082bb048a 0x1f412687150455) (w 0x2122126c2450082 0x2154122807d0222 0x17641d781118e32 0x84433883e28593)))))) (q (q (q (q (q (w 0xc2c16488ed0b8a 0x91408c807d05ae 0x1aac69880410576 0x134442342c98bb2) (w 0x1bbc648884905cb 0x1f416b8c4318f2 0xb2400585d9048a 0x21bc52488028637)) (q (w 0xca65248804864f 0xae419384d110a6 0xb5c185872b0dde 0x10415282bb0232) (w 0x1aac126824500fa 0x1764164831b075e 0x235a164c3f11a62 0xecc00683f10922))) (q (q (w 0x844363431b8592 0xc2c18d85c503de 0x46403e82d70592 0x1aac02082bb048a) (w 0x345439542c98bb2 0x93469882c9214a 0x10ec24a42c98bb2 0x176403e8041054a)) (q (w 0xebc25c890901be 0xfc4648822a8637 0x1f402083af0636 0xca218dc699048a) (w 0x104152832709a2 0xae4126824500fa 0x46403e82d70616 0xc9e02082bb048a)))) (q (q (q (w 0x1bbc12681110e55 0x17641f886ab064e 0x446164831b1a62 0x1bbc42482e50489) (w 0x46416b830b0e56 0x91403e80410576 0x34c42ec86ab049a 0xb2632e82c90636)) (q (w 0xeac84a84651bd1 0x1f416b830b109e 0x10415d82450232 0xb2408885d90d56) (w 0x214a088c24d10a6 0x84469c42c9849a 0x124c69942118c4e 0xdfc4d48083001a))) (q (q (w 0xb9218dc5d90222 0xf94238872b0dde 0x914108837f0636 0x23cc08885d9049a) (w 0x34cc08842119a62 0x262c42482110d32 0x10415d811905ae 0x4462ec824500fa)) (q (w 0x38542e38dc90cb5 0xecc0f7807707de 0x140c6fd87c70ca6 0x84452487fe8423) (w 0x23cc1858ba3054a 0x10415d807d05ae 0x17646a382450232 0x446126811110a6))))) (q (q (q (q (w 0xb82108c0d71d65 0x249a172c2a50d82 0xc6e2478a8f1936 0xa941268a4910a5) (w 0xc9e122804100fa 0x2400386bf12b5 0x91408c807d05ae 0x44462b4329891e)) (q (w 0x35ba195c329091e 0x3b1c00680c71262 0x17345668ad10616 0x123c194832b0b02) (w 0x46403e82d70ffe 0x31e02082bb048a 0xca609280cf1fa1 0x2b52063c327018d))) (q (q (w 0x73c6e6432781d2 0xd0e18d88488657 0x3f52063c0c7108d 0x49409080550e6a) (w 0x1bd41c5c0f1054a 0x1f412280c70b46 0x44442243918082 0x1ffa1c8c3910767)) (q (w 0x1d7453343b98a06 0x9140c383908777 0x39c46a388548723 0x1734063807d1092) (w 0x13421c8c3911096 0x31c020824513fa 0x351c5a58854877b 0x262a1dec3bd1092)))) (q (q (q (w 0x91415d811905ae 0x1f41de804100fa 0xef61c88041018e 0x22c2b98e291f61) (w 0x103e2ed88168117 0x33c47b43bd877a 0x2ddc1088eb3066a 0xe441de8b69147a)) (q (w 0x10403e8245054a 0x33c17243918766 0x84675982110352 0x936126839110a5) (w 0xb9619d90230da5 0x21fa0f9c1f310a9 0x174c2e6840f0422 0x1f40788041054a))) (q (q (w 0x91406382c9049a 0x134419388228423 0x91403e81f30dde 0x3372164c24d018e) (w 0xb5c26882c90616 0x1f402082bb0232 0x91406381f30dde 0x1c6c7a782728593)) (q (w 0x31c0f9807d0082 0x351c43b4041848a 0x93410882c90082 0x1c6442f404183e6) (w 0x44412681f30082 0x1f68028d548083 0x31e6a385f11089 0x25c2088c3051055))))))) (q (q (q (q (q (q (w 0x21520f9c8450be2 0x17c451340c7818e 0x9166a188328423 0x31c0f982111056) (w 0x3ba2063c845123a 0x37c2108c3f11bba 0x22a41849017000e 0x35cc1c285e50082)) (q (w 0x9ce1c39016849b 0x127a164c50f1a1d 0x2459d430589f6 0x10429c90128613) (w 0xece317891a8723 0x288c1dec9ed180d 0x22b421b898e881f 0x182c3c844238a86))) (q (q (w 0x3646f787371d52 0x1b5c34386b301a2 0xcf46f686d512ba 0x106c5384473854a) (w 0x125619e84730daa 0x1c2c33f86af13dd 0x2f940ba88ce892f 0x3e32268c5570ac2)) (q (w 0x3ac6804205840a 0x1a5425044d3935a 0x17406b812289b7 0x15ae0748b268a0f) (w 0x134a2bcc9111055 0x1c746c144d38a42 0x16fe29d8eb68b77 0x291a2e6c4751295)))) (q (q (q (w 0x3f4450c45d389c2 0x176e28e8c388bb3 0x1caa2fbc4ed148d 0x15047dc46278bd6) (w 0xacc415463587de 0x194e1808cb88567 0x2b6232dc68f05c9 0x2a64335466f8c36)) (q (w 0xe6419146718c6e 0x8e611c8b0e8647 0x24843d0845520d5 0x27a422683d08d47) (w 0x30d406084b08d7f 0xf2439b845b0642 0x18247c18ca7078e 0x18dc54c901d0ce2))) (q (q (w 0x17c02b842b0d62 0x1ecc3c98f048183 0x18bc7d0876d0eca 0x27a47c1844d09de) (w 0x2bac30486a30e6e 0x1ac40608eef1e66 0x30602f80570856 0xf1c8358b9b0ebd)) (q (w 0x122429484ad136a 0x98a060c05f0182 0xd3c415432184b6 0x6e60dc882a869f) (w 0x20aa166c2cd1055 0xb3c41542d185a2 0xbee17d882a859f 0x20aa169c2d31055))))) (q (q (q (q (w 0x6f441542d585aa 0xbde17b882a837b 0x20aa17cc2f91055 0xac441542af855e) (w 0xd261a4882a8563 0x20aa1a5c34b1055 0x70c41541bf837e 0x71e0e3882a8387)) (q (w 0xc32185c2bb0615 0xaec0e4430d8576 0xd4e1a9882a8393 0x20aa1e4c9eb1055) (w 0x27ec415442b940a 0x18264fc882a8a53 0x20aa351c9f11055 0x280c41546c192aa))) (q (q (w 0x1b264a8882a8d8f 0x20aa36cc9991055 0x2abc415437386e6 0x1bae574882a8dbf) (w 0x20aa37acc771055 0x341c41547019ab2 0x32e065882a8e07 0xd6238ccd8b1055)) (q (w 0xaec68f43598576 0x1d064d3882a8e47 0x20aa3aec92b1055 0x2a8441547a19d96) (w 0x1f0e491882a8f67 0x20aa3e2d04b1055 0xe2441547cda036 0x246048882a8713)))) (q (q (q (w 0x20aa40acac11055 0xaec5f1481b9c86 0x5ae15d816a90b7 0x20aa434cdb11055) (w 0x2b441548ad924a 0x326064882a815b 0xa7a45ec9651055 0x3364415429f8576)) (q (w 0x23ce4d5882a91db 0x20aa484caff1055 0x319441549119d92 0x247615d8fc4922b) (w 0x20aa491cdff1055 0x3c3441549259d8a 0x24c6500882a9257 0x425a4a5d0931055))) (q (q (w 0x9c441549518576 0x255665b882a84e3 0x20aa15dc2bb1be1 0x5344154957a11e) (w 0x58e0b1882a829b 0x20aa0cec19d1055 0xd4441545bb8b76 0x10746c683ce86a3)) (q (w 0x1974350826a9057 0x25c6031856892cb 0x3de24c5c0d721a1 0x199c7b683171532) (w 0x2adc5978f331d7e 0x1e3218bc6b11f06 0x171a3c6c52d0a6a 0x24e4349869915ba)))))) (q (q (q (q (q (w 0xed42a18b3d0c9e 0x11ce27684729273 0x11cc28e84950aad 0x23c444a447389da) (w 0x318442844958812 0x23c612f84950d96 0x266636282b10d3d 0xc1c05086551ab5)) (q (w 0x26640a3846f001a 0xe1c24d83d507b2 0x15dc88d85030336 0x261a183c53f08c6) (w 0x3a7445f84371b86 0x66c18383d98942 0x31c02081130616 0x35dc35286a90786))) (q (q (w 0x446c28184630aee 0x97c1c883f10a7e 0x44e02085830e3a 0x140c231819b0aed) (w 0xe441f8853f2236 0x207a183c71d04be 0x212a24dc82119e6 0x208a24dc49b213a)) (q (w 0xf641ba849b21ba 0x118c089881b060e 0x31c1c883f10a7e 0x23c442880410e3a) (w 0x31e24a83c304be 0xb4a089c3311349 0x51a183c2b10692 0x1a64690414789aa)))) (q (q (q (w 0xf9401e88bd0693 0x3e2a1c8ce9d07b6 0x13e438443d98a3e 0x123c5d244638a72) (w 0x126e19e8a46892b 0xfc226ac8d510a5 0x249c27f84f51aee 0x2fc42ff884e89f3)) (q (w 0x1c267ec82dc8cab 0x12143bb801b1e41 0x3cca40fc5ff16e2 0x68c19d8207046a) (w 0x1cdc7478790846b 0x2122410c0d70236 0x91442a482389f2 0xe4c2d488f491e3))) (q (q (w 0x1c260eb870891eb 0x1c241ae8ff51555 0x75407c82e0930f 0x26960d18fbe933b) (w 0xe0430b85e10b31 0x1d408381308703 0x183e1ff860e8c2f 0x269e2f08c5307c9)) (q (w 0xfbc1f68483015d 0x2400380931186 0x99c33d43ed8326 0x1c6c6da4483942a) (w 0x974130898c8cf7 0x19ae13e866b1353 0x183a4d5c6e30c51 0x8847ac8f730352))))) (q (q (q (q (w 0x2c2418681348c1f 0x167c1278026939b 0x3b344e64027838a 0x301470087fe838b) (w 0x167c0d0884910a6 0x211c02589810c52 0x121c428885509c2 0x35b41f583930bc2)) (q (w 0x3434c8027038a 0x179421b83ad086a 0xbf41c283dd07ca 0x1a542478d731152) (w 0x2444d582d2838b 0x35b401381c5038e 0x1a741f583ad001a 0xf942f083dd0d32))) (q (q (w 0x9e1c28d731152 0x2aac2b08661040d 0x2124427883303ae 0x5fc0d08901109a) (w 0x138420881310b3e 0x16144798d6d04be 0xe4c2f086990786 0x11c024849107e2)) (q (w 0x173c24780270782 0x22a41c283dd07ca 0x2bc42b140499ae6 0x1044098859f0392) (w 0x11c3ba850d09fe 0x173c24783c10086 0x22a41c283dd07ca 0x9c1f88049053e)))) (q (q (q (w 0xbf434c8d730922 0x75c07e89ca804f 0x9e0138d6c8087 0x17da024c4050a25) (w 0x101c5944091867a 0xe142f4890307c2 0x35cc45484910d32 0xa1458341c5804e)) (q (w 0x209444788890fbe 0x225c47e898e838f 0x225a0e3c6cb038e 0x71c397870b160e) (w 0x1f7c14288890886 0x2c1a0e3c825111e 0x21d443b887d165a 0x292c42a424f903a))) (q (q (w 0x211c2708443049e 0x211c025872e849f 0x173c0e3824f0e16 0x119c216842f07c2) (w 0x9341f884650862 0x37740e28d6d080a 0x124424788a9004e 0x34846b983850d2a)) (q (w 0x1f944f987ca804f 0x1f842b487f8838b 0x1f642b487ee838f 0x1f242b0424d900a) (w 0x9c0e3802712fa 0x13ec12681c5009a 0x11ec23f846507e2 0xf6c0268443080a)))))))) (q (q (q (q (q (q (q (w 0x1784013838507c2 0x124469041c589c2 0xf045958513038f 0x714253804b1e52) (w 0x6344b5424d8a9e 0x380c6de88030fda 0x17840138385049a 0x1404688424d89c2)) (q (w 0x43dc0d08dd2849f 0x20143f78f290782 0x93c0e2802710f6 0x35cc006424d849a) (w 0x20c48e8d20853f 0x2cdc14f82fd870a 0x93670185e1049a 0x20340138dd30fed))) (q (q (w 0x367412688950342 0xcf406a85d287d7 0x20341f58fc9112a 0x93401383850fee) (w 0xfae3939130849b 0x3ca430a87210cf1 0xf041eb843707d6 0x380c1268041202e)) (q (w 0x7162f08385038a 0x1dc1c08b370a25 0x34846ce82bb0d32 0xe140e280070626) (w 0x7161c284a50bc2 0xe0403b8d5f07e1 0x1a642488723001a 0xe1424e89db1ade)))) (q (q (q (w 0x1194331424d8bc2 0x124c1f88723001a 0x431a15dc5e1070a 0x34821c0c3f108ca) (w 0x93428684fd0576 0xbf44d342bb838a 0x71412684fd0576 0x320e2c5e1070a)) (q (w 0x11c43a2424d9d3a 0x1a6446b42bb8702 0xaec14f42fd8712 0x17840e282fd070a) (w 0x3ac0748836838b 0x7160e381c4853f 0x1fa20e3c0270fd1 0x3b5c42a42fd89a6))) (q (q (w 0x1b621c0c35d127a 0x41ba1c4c6e1215a 0x313c30e43d79316 0x101e7aa84058f4e) (w 0x18c41cf8a790959 0x2d1c54644318a3a 0x11c628f890c88cf 0x13fe28f862f1219)) (q (w 0x53a2b1c2fb1029 0x11ec788414f8a3e 0x174e16b89048b3f 0x10522f0c71f1a35) (w 0xa47c045f78662 0xbe017873e8053 0x2e82330c1c305a5 0x14544c246638a4e))))) (q (q (q (q (w 0x108c2074723993e 0x19c473e8f88881f 0x14d41f446718c5e 0x94c7c447758a5a) (w 0x1047ee42539532 0x263401888ce8f4f 0x1f2e3448dec8f93 0x21422c8c23b0b21)) (q (w 0x1c1a3efc93b1692 0x261a383c7df0786 0x1eb44a547df8732 0x1c62401c92b1bbe) (w 0x234238cc2af05f2 0x11847ed480d86be 0x14bc21248158f22 0x1b52212c41d0c72))) (q (q (w 0x40b428d452f943e 0x22fc25d451b8ea6 0x1c74652853d05ce 0xb9c72a8658903b) (w 0x19660208ca5103a 0xf441e58011005d 0xf4625a82f4805f 0x12d607180ed0e61)) (q (w 0x20762e1905f0b89 0x2fd21b8c65106e1 0x484413805d1706 0x314c1ee4825824e) (w 0x87610e88169113 0xb3a0dfc1bf102d 0xacc16848958d3a 0x36dc79c83dc912f)))) (q (q (q (w 0x325c38944b7896e 0xf444a84bc9153 0x205a44ac107026a 0x7400648f3a0ce) (w 0x2e5200ecccb0272 0x240e27686d720f6 0x3312039c073102d 0x1b92482c0410206)) (q (w 0x9c41a46e596c6 0x2da440b490d9076 0x86440b41f383e6 0x30cc25590c48433) (w 0x19ac3bd89cb088e 0x6a475d87310a16 0x122c15280ff034e 0xf32255c3350912))) (q (q (w 0x17c00c86bf1b82 0x24645da80db0ec6 0x122426483350956 0x2ddc07f86870916) (w 0x3f46e244ab854a 0xe4c0e78f008993 0x142e07885c10b86 0xb8c195c3930655)) (q (w 0x142c61f835d1e26 0x2f7a2e0c64301e2 0xc162478d5d060a 0x32920a2c0170289) (w 0xe3c3d7466b85f6 0x247617c83728f5f 0x25ae30589e917e1 0x263e43e84f910c9)))))) (q (q (q (q (q (w 0x33c241bc04b106d 0x3ac2908e87168e 0x17bc40b49a7830e 0x26ae020884c8bdf) (w 0x40924e6c0411dd9 0x4b44aa49d38e3e 0x25562818a16825b 0x1e213bc64704ed)) (q (w 0x10460a40798602 0x7b602081ec8c8f 0x94a045c1970115 0x18dc0b7425384ae) (w 0x18de013871882df 0x403a004c0092225 0x64c036471992fa 0x3d60c380f480db))) (q (q (w 0x120a063c6a1018d 0x1b8c1c444838e2e 0x10961cf84248713 0x3eda4ebc1a71d75) (w 0x15f45be49db89f2 0x17b62f6881693c3 0x205a148c291102d 0x6e440b42938526)) (q (w 0x179e2f388168373 0x205a2f8c5f1102d 0x174440b45e38bc6 0x17a62f488168ba3) (w 0x205a2ebc5d7102d 0xbfc40b45dd8bba 0xa5e14b881685ff 0x205a146c28d102d)))) (q (q (q (w 0x21440b428b8516 0x2260448816810b 0x205a03fc07f102d 0x1bc40b407b80f6) (w 0x1de03b881680df 0x205a0dec1bd102d 0x79440b42f785ee 0x79e0f3881683cb)) (q (w 0x205a0f4c1e9102d 0x6ec40b41ef83de 0x7060e088168377 0x205a041c083102d) (w 0x44440b41eb83d6 0x85610a88168223 0x205a109c213102d 0x85c40b421b8436))) (q (q (w 0x7e60fe81f8842f 0x7ea0fbc1fd03ed 0x7f40e541fb83fa 0x7260fe81c88397) (w 0xc4214cc1fd0531 0x7f42fd431183fa 0x17d60fe85f48bf7 0x2322f9c1fd0be5)) (q (w 0x7f4185408d83fa 0x7f60fe830c8617 0x9aa150c4b70541 0x2694799426b8cba) (w 0x138c5cc430d8676 0x40b48328791096f 0x205e02d81251eca 0x15ac3cf82ab1795))))) (q (q (q (q (w 0x82c12a8c4d0462 0x27be0df859c93d7 0x16642ce82490391 0x9260708fd08393) (w 0x21124f8c8db0d55 0x27e642589f3804e 0x7da4fdc9a920a5 0xbe416741f784da)) (q (w 0xc47b049fd855e 0x28f453b8ed51eb2 0x44ca500c0670352 0x83610682091816) (w 0x134c4d381872059 0x1dbc3478fce9407 0x13a4501476f8582 0x12247ce87c0940b))) (q (q (w 0x39241cc830f0e0a 0x308c751820a940f 0xa5c0cb8b16942f 0x141c74d40938126) (w 0xb1201ac0350732 0x286606b81230026 0x289e4c485d7042d 0x32514c1bb042d)) (q (w 0x292e2e9807f1fe2 0x862528c61919c5 0x19f2529c5d30112 0xa341164a678bc6) (w 0x1c1394a718526 0x2242f783e284e7 0x23604680ae87c7 0x142253cc7831b4d)))) (q (q (q (w 0x1cfc3c88783088e 0x2a1e02e80551fa2 0xde05b80370165 0x3c450585a71395) (w 0x18147a340b38d16 0x1e943b384f1050e 0x3205bc7650e76 0x7c40fa822d0282)) (q (w 0x406090f88283 0x28645cd88448183 0x26d43af80eb1192 0x14cc5d086b114c6) (w 0x12c42941f58fd2 0x44420fac1f5050f 0xbcc178835d0d36 0x13c64c4910d01be))) (q (q (w 0x2e6a39dc5d30a66 0x298c3af87550182 0x24ec42986b1136a 0x30625385331742) (w 0x2e6c000805f21f1 0x30439d47678eaa 0x2d2c41940c185ae 0x213442281f50182)) (q (w 0x234c02588628183 0x304299862f156e 0x7d603f81348183 0x1e3239dcaa30fe1) (w 0x18bc45d8ae71f06 0xc6c426478d8d62 0x3c7401889488fe3 0x3acc49481230552))))))) (q (q (q (q (q (q (w 0x218e51e80670352 0x2f7a126cb350499 0x2a5c2c182b709ae 0x88c82284bb001a) (w 0x123c620838706fe 0x25264998d0e89af 0x252464884fd0285 0x25040b64143892a)) (q (w 0x17d446d44fd8662 0x2a2e02086a90d4a 0x324f8c5e713e1 0x194e34e84930ca6) (w 0xbb2207c48f081d 0x32e43648afd03f6 0x2a3617c82af13fa 0x1c4a549c35d0c8d))) (q (q (w 0x2e04316868d12fe 0x24aa4bfc1d71556 0xa5c10e4a99837a 0x16040e08a369543) (w 0xe3c5174a378ba2 0x127c4b782ce9557 0xda4827889e92df 0x93626b824c955f)) (q (w 0x1bfc28a81cf18a1 0x3caa26bc62f161a 0x6f416a46ff886a 0x24ac32985949583) (w 0x2b263d085959262 0x2b368308cff0019 0x1aaa568ce270d45 0x380c1264ad58be2)))) (q (q (q (w 0x2b52126c48f1882 0x1a640e44ad985fe 0xaee18982ba8393 0x2a5a189c48f1985) (w 0x7c5174add807a 0x2b7601c8adc803f 0x151c15981bf05a1 0x9b40fd454791c6)) (q (w 0xadc0858ff105de 0x9b63958f6683f7 0xbcc17884130435 0xbcc0f2822c85df) (w 0xbce5a7893d056a 0x1182209c2930439 0x2bcc43a4ae587ea 0x1d060df874095d3))) (q (q (w 0x2bb64c485d70435 0x2bc600d80191231 0x24644ae833513ad 0x2bfe19a910a95e7) (w 0x2c0e2588421095d 0x2c1e8358f270cc9 0x2a12584cdd91fcd 0x36b2586c9890ba2)) (q (w 0xbbc10c4b0f8bda 0x2c5e2f68e0a85df 0x3f42550c07b1541 0x72424e4b1f9c92) (w 0x2f4a0e4c5e5070a 0x1bec4728ab715ae 0x2ca6358857d154a 0x6be30681af0b19))))) (q (q (q (q (w 0x2b1a2c6c51f1259 0x7144224ac7885a 0x8b40dc821c9657 0x132201dc1e70076) (w 0x2aa43404b2d8a42 0x1bfc75846818c92 0x1fc525800d152a 0x75c4fa46ff80e6)) (q (w 0x292e29d8b5c93eb 0xedc592826f0145 0x14ec1da8c1f1c5e 0x19fc6c78a708147) (w 0x23d44fa426f8cf2 0x3233cc3690e12 0x23d64718ac1115a 0x178c30c82930d05))) (q (q (w 0x14f46b28d928d07 0xf3c18f8a0693eb 0xe644e18c830f7e 0x9a414c47bf8afa) (w 0xa662e58b3e84d3 0x190c5f789bd182d 0x1c4421b89f4937b 0x281e29e848f1a92)) (q (w 0x21743f98b270fb9 0xee01d8214952b 0x85627a85390ae9 0x11d623a861f0cfd) (w 0x22644458c091081 0x12244c58cf08aeb 0x294230fc89b0d1e 0x13d46ee48998376)))) (q (q (q (w 0x2acc5a085770ae6 0x188c0dd859a8ae7 0x188e03f800c8aef 0x2aa615b8a5180e6) (w 0xb42559c1010191 0xe4c5e34b25837a 0x7ac0868910966f 0x25c219410d85ee)) (q (w 0x2cee1198f8e9673 0x12e259fc9150e15 0x1c4434a8d67192e 0x188c10e4b498e1e) (w 0x1f14183828d0076 0x6fc47188970bc6 0x26405083f08077 0x188e2358037016a))) (q (q (w 0x17fc3198c9d16d9 0xe647278bc30afa 0x2d3612e8eaa8f8b 0x2d5e2958531061d) (w 0xe7407c81dd115d 0x776316871281f3 0x2dcc00980111231 0x62c092401195e2)) (q (w 0x22be3168f7a8027 0x104a224c4490a49 0x13bc1bd44138372 0xbac13382128a4b) (w 0xbae0c387f884cf 0xa9444f8c872175 0x2d8e0c686e896bb 0x24f4801869d07a1)))))) (q (q (q (q (q (w 0x2a1485c85810aee 0x2bb21e8c9890ba2 0x4041b68a5114e2 0x22e42e98ea105da) (w 0x15de32185d71312 0x1a4c4de8b3d0951 0x2ee438f853d1a2e 0x4422a90588953)) (q (w 0xa340f4821a9173 0x142c41c4aed8bae 0x25a2285c581015a 0x2e145e38c030c5a) (w 0x2cf61488b3892d3 0x1cda028c39b00a1 0xbba1cdc7550006 0x2a1440e803d008e))) (q (q (w 0xf64c485810ba2 0x199c332827916d5 0x2dae2068d7c950b 0x1c3a5b6c1d9217d) (w 0xd7406f83931c1a 0x1c3e7718ef1130e 0x12fc34a839312fd 0x3bc425fc0df0976)) (q (w 0x9f41b283208d2b 0xc8615281d11352 0xb8c0e6835d03b9 0x266411641dd83ae) (w 0x266658c82d2930f 0xac432383710e15 0xd943af43718d2e 0x198234bca8306be)))) (q (q (q (w 0x12fc0ee434f869e 0x12fe6e8851a83bb 0x1cdc39f8dcb0f21 0x4940908053019e) (w 0x146e25b844900b6 0x146a330c4e916e9 0x16c22484b71436 0xb228dc1870cc2)) (q (w 0x6da541c2a5176a 0x304c25a811d0e96 0x19a63348b06896b 0xe9426886cf1f75) (w 0x12ac3c38b891346 0x12bc3af876513ae 0xa3c7788a6b1e12 0x1484190880d04ea))) (q (q (w 0xa945bb80ff01fa 0x3fc06d8af28643 0x3d450144ab854a 0x2e3c2458c3489a3) (w 0x30340e887a307fa 0x267c3368c2301ba 0x1b6c4b18c3d20d6 0xa3c22a8edf00ce)) (q (w 0x152c22e46cf81e2 0xab405d82e088bb 0x3b6c5b081f68f47 0x1b5411d86d083ef) (w 0x1dbe0d4876e8477 0x1c7c5dc829907e1 0x374450d42998c86 0x61c25b896d205a))))) (q (q (q (q (w 0x61c033881692c7 0x1b8444a8640902f 0x352c4544895924e 0x3a62454c48f1a92) (w 0x12ec4548a0381be 0x1af42478d33113a 0x286c47188949437 0x286e350872f1066)) (q (w 0x123c5a48a030975 0x4c408188c29407 0x1ffc04289330132 0x379c0bf81830fa6) (w 0x150c2758849108a 0x18d45018515113a 0x2cfa501c8331436 0x35246a584371482))) (q (q (w 0x102c2a3889d07e2 0x280c517892711c6 0x280e24786351436 0x357444e83051a91) (w 0xfc41bf8a2e9437 0x125450d872f2162 0x1c4a501c6a11406 0x8141ae8b5d115e)) (q (w 0x213435e80e91a5a 0x213c22a80110fd2 0x280c4198849108a 0x14540ac84ea8023) (w 0x4650188490022 0x1c4c5fc862d1ef9 0x1af4365835d11be 0x1e420acc515098a)))) (q (q (q (w 0x37c83284c1166e 0xf1c4ee8c44915f 0x209c06e49dd8726 0x4840ac8bf91756) (w 0x115436580e9205a 0x1740acc9b9098a 0x260c28a898500aa 0x1cbc4198011091e)) (q (w 0x213c42284550d42 0x61c50187e91092 0x4650188490fd2 0x1be037807b0019) (w 0x1e8c05f82ad1f5d 0x1e4460e8b331fa2 0xdd464083cb115e 0x378c4298dd1180e))) (q (q (w 0x1314270898500ba 0x123c4c189b90a2a 0x1154419884d0022 0x1fa44248845109e) (w 0x21243f481871406 0x1dc1ee40119406 0x24cc0248429001a 0x123c59a849d1d3a)) (q (w 0x1cbc85883f106fe 0x4424a8a1b0093 0x405411140118d42 0x280e3638cf6817f) (w 0x2fc426080bf1095 0xfec5e383ff0726 0x1124457812117f2 0x213c4dc84e1091e))))))))) (q (q (q (q (q (q (q (q (w 0x15402e8d9b0fd2 0x13ac4dc8985098a 0x213c4228455091e 0x366c3f4884d1092) (w 0x1fa442486cb030e 0x280a05fc0111b36 0x48406782af05ee 0x261402e8fd1115e)) (q (w 0x374422484b70f22 0x1cbc42981871372 0x1a846cd87e9017e 0x211422a8011091e) (w 0x13aa05fc849109e 0x42456e813702fe 0xb5c3f4890717c2 0xfec0c384ea87f7))) (q (q (w 0x4442480bf0a2a 0x12f478584288023 0x174c08480891102 0x1a8402440bf891e) (w 0x460088a1b092a 0x2c845f38a212071 0x59400f81388093 0x102c2898641001a)) (q (w 0x238c31a8d4b0a8e 0xfee2478a2f124e 0xb941c78e811095 0xd7c454896109b6) (w 0x34467841906ba 0xa9406f8103077e 0xfec25d8d4b0726 0x20cc42987e91a92)))) (q (q (q (w 0x197424786ef109a 0x85a1dfc0110092 0x20c21fdc1bf0bc6 0x49c4c28c0f13ba) (w 0x2c921ffc48f024a 0x102e11182af05ee 0x2c140068aab1095 0xdd442787e9090a)) (q (w 0x214c24f8a2f09c2 0x35946a484371c76 0x13ae247801113ea 0x2c9c3ff90290fa5) (w 0x13ac42280df1a12 0x27d46a4842d0dee 0x278a289c011091e 0x6fc54382d30d66))) (q (q (w 0x43c62b80b90566 0x113442984850612 0xdd408c83cb079a 0x123c24f84e1145e) (w 0x144c42788450816 0x35241c984371c76 0x4437b89f51aca 0x10fa087c4eb091e)) (q (w 0x11240928661019e 0x141c0c38797096e 0x40b46e88992887f 0x61c28380cf096e) (w 0x13ae07480f92176 0x26e44c2805d115d 0x123c0c3843f096e 0x13e4008451388aa))))) (q (q (q (q (w 0x342c3fc4011821e 0x288c24f410f901e 0x443cbc48f1a6a 0xdd426d86468ff3) (w 0x20cc46789a106ba 0x37c4248845109e 0x123c6a484bb0726 0x136e3fc801117b6)) (q (w 0x2eac4c687c91171 0xd740e785a09063 0x130406f88cf1396 0x1686247864f076a) (w 0x220675e8ded1241 0x136e26d831b0021 0xe4c4d08375180d 0x22a624782230982))) (q (q (w 0x1fa24c6c9690ce5 0x278e26d89939b36 0x342422484e5115d 0x22a442244e59372) (w 0x26344dc48a997b6 0xfc426181870892 0x288c0a58c07071a 0x1ffc50684e4871b)) (q (w 0x212c454800f071a 0x26245ed848f108a 0x4426d83d113c6 0x3f441e6438d9446) (w 0x214c1c6884887a3 0x1124289438d909e 0x445ed8845030e 0x1396424884f13c6)))) (q (q (q (w 0x213a289c5890ac1 0x3424601851308aa 0x2124422884b030e 0x13042e8857b01be) (w 0x193c1da89390b92 0x278c272838d0832 0x444c48bdb091e 0xe36008831b09b6)) (q (w 0x238c0ff83711649 0x1a843fc872f0fd2 0x5620ffc38d0022 0x2d1c092898300aa) (w 0x213c42480e9030e 0x445ed8833108a 0x3f420acc1ff071a 0x284c3c8875520fa))) (q (q (w 0x12dc0748661130a 0x115424781870892 0x2114427884910a6 0x2f6c2d181591066) (w 0x24420acc1ff0022 0x7fe4c482f70816 0xe340ff831b02b1 0x13ac42940118022)) (q (w 0xefc4198845109a 0x56642480110092 0x50e0a1893517bd 0x3446f6877720e1) (w 0x2134152895d01b2 0x1ffc19e84ed1066 0x37c0a188531092 0x123c0ac89730972)))))) (q (q (q (q (q (w 0x3f420acc0110092 0x13044c280df149a 0x170a0ffc39313ba 0x272c1ae81cf187e) (w 0x123c25d80df05be 0x175c3218833054a 0x214a0acc1590022 0xdc6008831b8092)) (q (w 0x212c18e83c511c9 0xd940e7863f07f6 0x1cdc3db8bab0f46 0xa5c02687910ec2) (w 0x49425b8dd1205a 0x61c85d87d3168e 0x211407c856b01d2 0x1bbc1df8833109a))) (q (q (w 0xdc40ac80110cba 0xc7624c8b9681f3 0x10a40a1849f0566 0x71459a84b90b06) (w 0x21221c6c049091e 0x440ac838d01f2 0x2a840cf813881f3 0x3452082b900fe)) (q (w 0x34d4699854707e2 0x123c7f68a2f11c6 0x2f6c00887e90bae 0xab43aa8828871b) (w 0x40b46e880dd0f22 0x12dc85d88451426 0xefe0c380e9168e 0x209c0668a132069)))) (q (q (q (w 0x12dc5a383bf108a 0xe340c380e92176 0x12442985a31066 0x440ac80f917b6) (w 0x3b9c20040f99092 0x255c0f4898682b3 0x16aa1c6cedb0b02 0x30bc7b943bf8af6)) (q (w 0x1a3417243c58442 0x102e4b085ab07f7 0x77c2d68f8907f5 0x8bc49e840b073a) (w 0xb5c37784bf0c7e 0x1d843db87910eaa 0x77e25b8dd1205a 0xefa0ffc48f03fd))) (q (q (w 0x3b3434f822f8c5a 0xefe11689c1056a 0x6ec33e822f0b35 0x110c1df82930c32) (w 0x77c12881ff0a12 0x12dc3c8877f078a 0x161432e848f205a 0x6ee6e880110bc6)) (q (w 0x6ec0ff87051095 0x1e44008865d0dde 0x374481687610f6e 0x21344228187096e) (w 0x3e46cd83710fd2 0x43c43d41bb9092 0x110c5658560821f 0xf9423f824b1092))))) (q (q (q (q (w 0x340a183870106 0x17bc6a584b91d62 0x3e4008848f0376 0x419419481208377) (w 0x12dc0d8902d0f22 0x21144258c83030e 0x15ec42987e91092 0x2f6c4c48edb0b86)) (q (w 0x1240dd86430bae 0x6c607c8d9b0022 0x32416881bd0445 0x3e40d882f7055e) (w 0x178c89690e081f3 0x1b145388681158e 0x281c3248b5f0e16 0x13e4024848f13ea))) (q (q (w 0x12a20d8c71f1a92 0x1ec05841bb8bae 0x1a0c0cd8c57012a 0xdb449e8d9b14e2) (w 0x1c7c5038abb0362 0x35246b28beb1e96 0x6ec4fa8b5f0a06 0x4407c84f9091e)) (q (w 0x3bc4637897e8023 0x123c35e8833109a 0x213203dc8530022 0x1cbc00888330e1e) (w 0x1ee03d86cb0d42 0x233c1ae9091129d 0x1e5c350872f1066 0x123c25d80df1a6a)))) (q (q (q (w 0x61c72e407b80f6 0x264c422809588aa 0x1ec4278011091e 0x37c0a1810e8163) (w 0x123c50d89730972 0x212207cc07b1b36 0x1cea07cc0f90162 0x202a0d8c7f51556)) (q (w 0x50c0d8897d0a36 0x2c44b984b90446 0x1ec6cd8011091e 0xc6c03dc84901f2) (w 0x191c361894e8163 0x233c1ae884d0b42 0x1ec02488330d2a 0x123c25d80df0022))) (q (q (w 0x2c440b87e881f3 0x211407c8d9b0022 0x1ffc4be87e88163 0x12e406f8143021e) (w 0x3e46cd80b112e6 0x212403d8049091e 0x20fc0ee88868093 0x28bc1c983751342)) (q (w 0x214c35e80111a92 0x1ec3cb885280f7 0x213a03dc8450636 0x366c24787e9012a) (w 0x1ec422831b0022 0x12e4182885280f7 0x3d7a03dc48f00f6 0x38c1ff89e716de))))))) (q (q (q (q (q (q (w 0x25b47b28c1113ba 0x1614033848f1cba 0x25600884a7145a 0xfc416f86c31525) (w 0x213439f83b5055a 0x34cc36584b707d2 0x3c03d80df1c26 0x12ec0818d4b001a)) (q (w 0xf2c2258445091e 0x28bc1ba83cd00ae 0x3e0088d490726 0x1f4c0bf83b5015d) (w 0x8c221800f109a 0xf2c709907f025a 0xdd406f8103001a 0x28bc25d8d4b0726))) (q (q (w 0x44024848f1a92 0x252007c8330fd2 0xffa02bc833030e 0x61c4b1800116de) (w 0x3a04ac01100ce 0x3e422804900ae 0x127c15985830639 0x12e42148e030286)) (q (w 0x15e2478bdb166a 0x1b2c02b8993001d 0x1ec04a807b0092 0x1b2c02b88450092) (w 0x3e424804900f6 0x782024ca1302b1 0x4084006405781d2 0x1fcc3ee8b050332)))) (q (q (q (w 0xf3403288331c26 0x10b421c86f701be 0xe4c517837513ce 0x13d469983f1151e) (w 0x123c6a48d65093e 0x13e44228011001e 0x279a03dc993001e 0x44247807b16a2)) (q (w 0x13e44228d490726 0x123c699400f801e 0x150c2a083f10023 0xf4c3ff400f801e) (w 0x33c073882080f7 0x2560c38127024a 0x105a057c9751095 0x283a058c5ef0112))) (q (q (w 0x2482071c2a31b2e 0xb1207ccaa507ce 0x3f82087c2c320e6 0x69c617878106fa) (w 0x183c7ac89770f6a 0x8841538f73066a 0x56627184e90d62 0x69e1d387350f09)) (q (w 0x299a0d8c5ed0d49 0x17442cd41bb8c2a 0xdfc44e872a83bb 0x1a9a0efc5f10d4a) (w 0x9940fc41e18bce 0x1c9c68687a683ff 0x42418084d68443 0x10400581fa845f))))) (q (q (q (q (w 0x245c52583f083f7 0x1aaa125c7250b9a 0x3dbc422426585fe 0xe5c1ce8f568527) (w 0xc1600d837c855b 0x48218dc43d21f9 0xc7607483e90c3a 0xca629b853b0779)) (q (w 0x3fe21b6cdfd10a5 0x88639385bf0442 0x20ca1b8c00b1185 0xcec3af437f9812) (w 0x2f1462e4397866a 0x34a451143a7830e 0xefe5e5820a877b 0x92a1e9c5431ac5))) (q (q (w 0x288a1f3c5010652 0x4d21fdc6e50846 0x191405143ff94a2 0x11941d483e28147) (w 0x74c129820a8753 0x3ca42a489cc84a7 0x179c352440b924e 0x2f140c389b88847)) (q (w 0xfea24cc7e9109e 0x3b321fdc6bd091e 0x1c5420744a99382 0x126624c8844881f) (w 0x126425ccdfd1091 0x23cc17f88f08977 0x212c66d8854897f 0x213c3f48853097e)))) (q (q (q (w 0x179c18489da897f 0xb5c42486f71a8e 0xbfc41944c190a2 0x12fc2608849194a) (w 0x21445e284990976 0x12fe55582228977 0x21d4429900912e6 0x20e443e88770082)) (q (w 0x130625c887d1a86 0x136e29d8f3b0651 0x8ac25f8c890ff9 0x136c49389730a06) (w 0x12e442984c10f4e 0x13064288499178a 0x21f44398cdb11c1 0x83c42944e590ee))) (q (q (w 0x17d435284e51c6a 0x12ec24c8bc50982 0x2352107c8510082 0x14043f28853067a) (w 0x1fec3f789270a06 0x83e24c8bc5041e 0xc2a24cc4991091 0x1c745a486a90cb2)) (q (w 0x83c24c80410a7a 0x4da107c8510976 0x3bdc6a441379cea 0x126428a8e768933) (w 0x1266317884b1066 0x4de4b98515026d 0x115409b81090931 0x2f144d58855109e)))))) (q (q (q (q (q (w 0x236c4828a5113e2 0x4de4248851041e 0x214c250837519e5 0x1044f8884b109a) (w 0x213c46d848f1b52 0x4de1078851026e 0x236c3548b13124d 0x214409b890514a2)) (q (w 0x34a209bc845041e 0x213224cc00d020e 0x8bc41944bb9812 0x2154020884d0976) (w 0x130626d8d9a845f 0x2144107822f026d 0x103c545422f909e 0x103e02086350e2a))) (q (q (w 0x346a68d331139 0x3cc4425848f1556 0x2134482840f10a6 0x83c117884f0082) (w 0x212209bc13710a2 0x10442a884d0766 0x8be56c8832841f 0x214409b84f9041e)) (q (w 0x77c24e420f909e 0x1ffc0a189331a92 0x1aac48588531492 0x23e46a38495091e) (w 0x214409b85f1041e 0x214409b822f054a 0x1046a1888c8287 0x30243fd41dfa0d2)))) (q (q (q (w 0x214402081df0fe6 0xe8a107c14303bf 0x370c15040ed81da 0x88c217801f070e) (w 0x288c5ef8d291a92 0x2eec419892709f6 0x7e429848f0a9e 0x9b2111ce07145d)) (q (w 0x213c48986cb0a9e 0x7e411801f10aa 0x7a117c4f910e9 0x4dc4288bc5041e) (w 0x12544b38a68803f 0x380c425885316d2 0x50c00f884f1436 0x236c56a401f826e))) (q (q (w 0x42426b884e8287 0x215460488330602 0x214a107c1431356 0x212c79888e707f6) (w 0x213c4d5820f004e 0x214409b801f0286 0x4de1328832803f 0x17b4355822b1215)) (q (w 0x17b409b8851003e 0x31b209bc851003e 0x7c42881370bda 0x1fa41d38854826f) (w 0x8862808220841f 0x1ffa115c3b9124d 0x256a132c7e91ba6 0x214c13285031496))))) (q (q (q (q (w 0x212c0d4848f0442 0x83c4248d750e4e 0x83e09b801f10a2 0x1aa41e982e71a6d) (w 0x18d4185894f0e36 0x83c38d848f0d52 0x7c4288041026e 0x886694894e826f)) (q (w 0x4dc2f58c6d041d 0x1aaa09bc01f10a2 0x12ea107c8db0bda 0x152473242658082) (w 0x366c69480071b6e 0x424020848f17c2 0x83c13288331b8e 0x882107c54f10aa))) (q (q (w 0x1c9c55d8d3d0256 0x83c424848f0f4e 0x104111884c841f 0x3f5c63685ed1096) (w 0x9940a1820f841e 0x17ac530414390aa 0x8840a188328443 0x83c2f58c6d041e)) (q (w 0x7e428801f026e 0x374c154830507a1 0x13bc3c8877f1492 0xe940298fa6826f) (w 0x83e00d837a8287 0x19943368257016d 0x31f409140b7964e 0x414418e42238966)))) (q (q (q (w 0x772132c0f1030e 0x17442e141dd8b02 0x3e7a136c5811312 0x24b475342a18a06) (w 0x170c34c849e85cf 0xc062f786431312 0x13c218ec0890271 0x2aa4177437b8ba6)) (q (w 0x174c2eb898905e2 0x160c4d7822c8747 0x428c3258da51686 0x38148418a151446) (w 0xe9659087170d7a 0x370c7948e4b0999 0xf4e23f8d0f070e 0x4fe295813f2021))) (q (q (w 0x11aa1fdc10114a1 0xdc052440f9182 0x90401bc097148a 0x2960b8816b06b2) (w 0x1c7c7418b411c5d 0x40cc036416b8332 0x6541f780090f5a 0x137c4004009980a)) (q (w 0x1b640588091022 0xd6643a8f351071 0x21521f7cbb110bd 0x7c423847f82c2) (w 0x125642488510082 0x7c423845519c1 0x12ec7fd87f48977 0x60e0c1801f108e)))))))) (q (q (q (q (q (q (q (w 0xe6435e87151739 0x20243f280eb0977 0x214400f88470082 0x60e42284950306) (w 0x38f2266c9ab10a1 0x1c5435488dd01fa 0xa94428801f108e 0x13344198183092a)) (q (w 0x125438a81831e5a 0x211a0c1c84910a2 0x38444294495803e 0x213c48f818308aa) (w 0x60e42488450ffe 0x48402d8cef0699 0xb6c4a6434d81aa 0x1ab447484ff07b2))) (q (q (w 0x133442885f11216 0xf644ef885487b3 0x445c419857f099a 0xf664278183092a) (w 0x23e42f889791095 0x239c4298f670d7a 0xf6441988511356 0x147c1a643d98306)) (q (w 0x21444278ad910aa 0x135e56c8850869b 0x39467787371b45 0x29fa072c6e901de) (w 0x13ae75984e58d12 0x13960d484e50581 0xccc19c8b7b1535 0x13ac06880d909ca)))) (q (q (q (w 0x2a74425862f0a3e 0x26ac580884f10aa 0xce6428834d15b2 0x3fec5808da910a5) (w 0xf6448f88510672 0x2b5219cc4950306 0x71c08a434d9216 0x21444279117069a)) (q (w 0x17c44754115867a 0xce408a818287b3 0x3cc44254115892a 0x212408a87fe8307) (w 0x21142118706822b 0x153c429801f11c2 0x4641858851022a 0x214408a88531946))) (q (q (w 0xc2c52188328617 0x329453988fe8617 0x10442682ff0d56 0x1254422833990a2) (w 0x13ae0338c8e89cb 0x35424a84e5108a 0xc2e08a830b109e 0x22ea272c40910a1)) (q (w 0x5f227ac62f15b6 0x235407e815702a2 0x21544ae853306d2 0x211c19e890b194a) (w 0x211c0218851003e 0x214418589ab003e 0x4542728833022a 0x38846a9885282a3))))) (q (q (q (q (w 0x211c652885510a2 0x2c0442789ab003e 0xc2c0a888510fd2 0x21409c4151822a) (w 0x139408a417d8332 0x1fa40f989f8822b 0x2144419833d1486 0x27e20f9c3c3109e)) (q (w 0x126a185c7e917fa 0x60c06a8d6d09c2 0xf0c1858041109a 0x213c0f984d710a2) (w 0x4563ff811502a2 0x211c020847f1091 0x20cc17f82f282a3 0x7ce25d80df01e2))) (q (q (w 0x2d0c0f9890b0d51 0x239c42288530a1e 0x211c08a89ab02a2 0x21520a8c01f10a2) (w 0x214c41988f90766 0x17c456c89ab1092 0x32ca0a8c85102a2 0x58442988e90a1e)) (q (w 0x211c08a80411092 0xf5a0f9c01f10a2 0xd5453f8689170a 0x18bc28f8b1b177e) (w 0x2d1431242f38352 0xbcc47488550d7a 0x1044268849108e 0xb240e4884b003e)))) (q (q (q (w 0x143c0a881f310a2 0x23a2179c11510a6 0x24bc659865306fe 0x143c16482f30fd2) (w 0x1040f9884d10a6 0x213c0a8811510a2 0x127434c8d1282a3 0x7220f9c38507ca)) (q (w 0x10240a841c99a1e 0xe6427a415190a2 0xa4c29084948593 0x20c03b800c8527) (w 0x405c1d6893280ef 0x35cc03b81f307c2 0x20e2f88041070a 0x30045a980f504c9))) (q (q (w 0x20c419884b0bfe 0x1b2c00f829315b2 0x214408a81511356 0x20e4278849092a) (w 0x20c24a8187080d 0x20e427884902a2 0x7c42385211091 0xdd433a84a081eb)) (q (w 0x27c4425857d1716 0x214442289ab0fd2 0x7c0418151108e 0x20c1a640f581ea) (w 0x1fa207ac85101ea 0x1e484541f38106 0x211429080431066 0x211c08a89ab03e6)))))) (q (q (q (q (q (w 0x214407a801f1092 0x26ac0e3818280f3 0x54404180f500f2 0x24343f3407990a2) (w 0x1e603c884e8107 0x15bc3e984431e99 0xb2442a871d0116 0x211c42688450732)) (q (w 0x21440a88041003e 0x3d608a80790a06 0x214424a89c91355 0x20cc07a8515108a) (w 0x211400f88470672 0x242c79b40f580f2 0x45403c80f50fd2 0x71e46d8f3681eb))) (q (q (w 0x1f4a0f9c8a71355 0x215438e808b14fa 0x140c033839903e6 0x7c42388451356) (w 0x214407a8079022a 0x7ce02189aa8117 0x20cc3f48b011e6d 0x3d4045884703e6)) (q (w 0x45403c8851003e 0x2b646a388f08117 0x22c42880790be2 0x5440c189aa81eb) (w 0x140c04580f50392 0x3d6428811500f2 0x60a0e3c1c70fd1 0x5444d581c70392)))) (q (q (q (w 0x45403c850310a2 0x1e642780f50116 0x22e5b882bf0dad 0x371207ac72110a5) (w 0x45628f84712156 0x3c408a415190aa 0x60e1cc88aa822b 0x71e0208849109a)) (q (w 0x21120e4c851092a 0x1e442881c92262 0x2144020882c8393 0x20ca132c49510aa) (w 0x211456c8115822a 0x2124426885504ca 0x214402081c90e36 0x17b46a8849500f2))) (q (q (w 0x28820e4c85100f2 0x2c8473d8de30c92 0x1f442818cc084cb 0x5fc0c081850ffa) (w 0x12544ea81c88527 0x6041dc8cc08593 0x21244ec817f14ea 0x72424a80790592)) (q (w 0x3bc72b42c990a2 0xaec80b804d024a 0x7c45a858f06ea 0x7240d485eb0082) (w 0x13340e2884b0afa 0x212428f8e9110a6 0xb2442291310e4e 0x61c24a885100f2))))) (q (q (q (q (w 0x211489887271092 0x72642880790592 0xb244228d2b10a9 0x7260e4885100f2) (w 0x16ba15dccef14f1 0x192480642c984ba 0x41e441942f38bc2 0x72442388551696)) (q (w 0x214403c85ed003e 0x7c458884685ff 0xce60e487e88617 0x5fc0c98bed0fa5) (w 0x1ffc18580df0266 0x2c0479680f51976 0x147c03c83391066 0x211c42889ab0086))) (q (q (w 0xbfc42a801f0392 0xbfe2a885588087 0x10c0e4890b162d 0x2142185c85100f2) (w 0x7ce00f884703e6 0x3cb47eb86011065 0x7c42389ab0672 0x214402180790e36)) (q (w 0x1474187401f8616 0xcb407a40438a2e 0x21543f483d915b2 0x214403c81c9108a) (w 0x21442f68c6d003e 0x26444fc40f580f2 0x77e42881df1356 0x21143f482211065)))) (q (q (q (w 0x7c03c885103be 0x211207ac0f50392 0x214403c80f51a56 0x1c9c0d8401f803e) (w 0x2144424807901eb 0x1c9c0f991488363 0x21240d8885100f2 0xf0200fc1c9003e)) (q (w 0x209203cc3db0e8a 0x8cc86741b1831a 0x77e143801e8393 0x7ce42a8c47109d) (w 0xe74110c055079d 0x49c070903a8617 0x3540c68d0b171a 0x1fa40f988488673))) (q (q (w 0x1154733898283e7 0x13142108672869b 0x260c4dc8f6501aa 0xd564e28067146a) (w 0x157c27984452119 0x1e943e08c6b0ab6 0x284c7b2861d1706 0x42140338a3512da)) (q (w 0x69a1bfc2a51316 0x205c44840338066 0x30f420d8032834f 0x143c603837513ce) (w 0x28d409280d5100a 0x7c688804b00ce 0x9f47b4901c8067 0x7c007893a8767))))))) (q (q (q (q (w 0x22e401a82208773 0x3c406782e1040a 0x21bc15288311dfa 0x115400783b91082) (w 0xbc3c54205803e 0x174072402f9fca 0x39606a8d0b024e 0x25a41c98b0d1105)) (q (w 0x176c0728513178e 0xbac4c484551372 0x8141dc888b10de 0x81600f81f3001e) (w 0x7c110c00f108d 0x8140f984d10783 0x37442ed89a6840b 0x22440f9800f10da))) (q (q (w 0x21b40258187003e 0x7c0f9800f040a 0xd541dc82ea840b 0x81440b820503e6) (w 0x21b402581a685d7 0x7cc007820505d6 0x2f1c28941a7803e 0x11541cc843101ca)) (q (w 0x69c0f983c11372 0x3a2c43640e5830e 0x7c0f9800f01ca 0x1e442ec873e81cb) (w 0x10fc22480e107d2 0xc2c4dc84e31ba2 0x816436818708aa 0x812175c51d1849)))) (q (q (w 0x7cc00780e50306 0x3a7a072c01f034e 0x33c4e58259006a 0xd677e80f11da2) (w 0x271a072c0e51091 0x2c220c1c395088e 0x2b5c663848914c6 0x3b440598a0b197e)) (w 0x4da0d3c39901e2 0x9bcc8909ce 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,10847144930335655264275),(2,220453289377796),(4,68010194853061061996912785),(7,17114521721),(8,1761485),(9,130618134565625864),(14,828753051884134546),(15,983093),(16,42374010715946587046437488984683856004),(19,15369576601),(20,40805009809018841502908455),(21,47832446869511),(22,2029380564179484909574),(23,252565762871169663307878670354),(25,5132004257692622971448918179840025),(26,252566064844266556144813875225),(27,515045322516465983159952187537),(29,8892362054164602585128),(30,631419243951199351076136869928),(32,2040039),(33,2555860939762476932879918140325961),(36,14942191492716252340249),(37,16979533911),(40,508954591547760647),(43,30238516125704),(45,238713322386694149),(52,255041945181172799619350069264),(54,628946083992553136999522557980),(55,80274080735272),(56,70126220870269782511984775),(57,84121834545192),(59,110510717607976),(60,70126184003807081819349188),(61,85770296369246),(62,77380661420845722727334087),(63,84121834528808),(65,819710112595099672),(66,84122371432488),(68,110511187370024),(69,4612172462718655569941),(70,34564106562010543295006309156171841577),(71,4612140924325849178129),(72,563003283292266516),(73,72846082373759442292351016),(74,29319919518907465856131080),(77,1013422626838913157),(78,1144052860663341242),(79,563003285842878544),(81,77380144826435018595885209),(82,5111711976609249913337010132713525),(85,5755942663878540451868),(86,127008962437172),(87,1026889438544175145),(88,1085480223628271656),(89,3800475183379724541977),(91,93546427848862360870547998787318889313287543787298838),(94,77380144799411771899355281),(95,968384433085423656),(96,7379269653164534194229),(97,7010587004608040738951),(99,9408961005855583051928),(100,101167351906356),(101,968358592548855860),(109,1033125766064871882756),(110,1918587496001439842308),(113,6752256010987735072819),(114,8855446045264898859033),(118,807162900397206027469699883031),(122,136905372737576),(124,314467903286734919235539517484),(127,391843407506776071),(134,968374534258720808),(135,37479024936525062947962900),(136,136901613223976),(137,851249056633888804),(138,6715186856614311944217),(143,2951807851951936446485),(150,689133765310586932),(155,309515235844856311212100788249),(157,1764713253186938012756388855652373),(158,4501284810151336230941),(159,4612100399626724196381),(160,69822218365786768201179268),(161,807167736100484485985459273753),(162,1365185175439756402694),(163,121508518396059),(166,8744788131264694026292),(167,4686035998007800266781),(168,76770590011705133063413782),(169,85767745642504),(170,391853302507347993),(172,2576175538527085525344843718893609),(175,119860794826897),(176,8855473093254566387799),(177,120958628175924),(179,140202162593949),(181,1148550411231371409),(183,38388006967750691788636218),(188,88859848194340627136561192),(189,69827377872919),(190,1013411081496961064),(193,4169356017261548478489),(206,633902377916814773216377012276),(211,309519165776170314486581207065),(215,563005485335617581),(216,38386973769907787264106516),(219,88255274414892394825711620),(220,95118829191208),(221,76473450493251442659688488),(222,90718635196456),(223,125905154768936),(224,125905155432488),(225,125905692565556),(226,16175112393),(227,1121519458356633625),(228,62129789444141),(229,1026915284114505769),(230,495452587550908438),(238,1062976521021718568),(239,8322211893),(240,1153058409173942312),(241,47830702170120),(242,100617059360808),(243,96218475716648),(244,127005338427432),(245,100616522227752),(246,594283158466672309414565298359),(247,127004801294376),(250,828746454143115304),(251,77077913371533558714646569),(252,1035927981531652137),(253,9187446923794593243177),(254,1116994424627699753),(255,1035927981732978729),(256,9445881516150925058238),(257,69826370846779),(262,309518863470797812551794163720),(263,3320765255824928448549),(264,70125999554378543873982599),(265,6789194543930004275240),(266,9445881507354026573984),(267,8560081975006121230376),(268,8560118003803140194344),(269,8560118009300832550952),(270,8560118009300698333224),(272,17113751638),(273,574467049787050912096924647444),(274,4575067281746162974748),(277,15101255708),(279,1035946125284917344),(282,4686035973815725793318),(284,4685981958108189401125),(285,68727664771117),(290,100064081387545),(292,1787969185918410761),(293,9335137992517187502295),(294,14430052535),(295,1139532216121892960),(297,572013780679335944),(298,56628540219439),(301,30239925592079),(303,15101173961),(306,9445881522749202899166),(307,472950223541218124266982146088),(308,797231701709414441),(309,9150616447001911697425),(310,1071983720276615208),(311,42540326499458052276906483848052277434),(312,103365100068916),(313,8560325195776761331845),(314,68725987008541),(315,72846304058972241673969799),(323,8322490455),(325,97318524297256),(326,132503030849576),(327,53332421566486),(328,97318390079528),(329,75264524615064169469976601),(331,132503030603816),(332,9408924972111030395086),(333,34155881083313161025019908),(334,1080968925809049744),(335,117659958190103),(336,9408924968812025553053),(342,255042851727963566798520131605),(343,12282388532),(344,12550823988),(345,12013690932),(348,1794205),(349,247614304687192573645324091396),(356,499956190064197679),(357,85770296369239),(358,846777896962129972),(359,103366442500148),(360,101167016476724),(361,103366039732276),(362,103366442385460),(370,563017027187785773),(371,17115717207656864096917723884449505284),(372,138847336004556071919163742092154506379268),(373,1405099412452815908831455296798273523318726674),(375,70124486763717618589302824),(377,633902378027490735708811419831),(379,101717106917416),(380,101717107744820),(381,136901614297140),(382,684615869347323976),(383,247617327813501966341328412742),(384,77077913371528611583418408),(385,328785314732777492),(386,1459221259950268453),(387,102815344336948),(388,100065759912069),(390,4686035973815725793288),(391,2555860939762476901350322098241609),(392,1116994424628510761),(393,1035946125218201734),(395,572025879736991852),(396,33539064520726),(397,8228180198765087563912),(398,905324690909896744),(399,56630687965263),(400,309519165554809375706327621656),(401,4685936913317500477465),(403,436889299720675353),(404,1031448024693047511),(405,9408924972660919164967),(406,100064081977441),(412,314466089307646633787965808665),(417,15503908960),(418,110621398517234025747955790),(419,4575067281746364317724),(420,15369789641),(421,139100906020916),(422,532377689667644336195435233305),(423,1031422182813835316),(424,8117351106738832638004),(425,139100905775156),(427,3800421132488084480022),(428,4665508860988294822290912568746009),(438,15101255804),(440,8117549265122436939911),(441,1144015472704012340),(445,69822218280196380820168744),(447,172884047701653850331570212659582558535705),(448,7896066751693373546593),(449,563009333559205917),(452,626470506219318860588716105780),(453,252566064844266556144813867033),(454,77077913371533559988650024),(456,8560320688878599569460),(459,1783494176009527342),(461,119989651124386389173518340),(465,8892371075657509290024),(466,1148557009375183031),(467,118206023606297),(468,8892299031260832145448),(472,33854018585800178959499308),(473,4686022496002326732808),(475,999917328669024391),(477,3689754181594427990020),(478,1139532216189730966),(479,277316099921608229407858753544),(480,17113464885),(482,309518863434048459936100737077),(484,846777897297674292),(488,14647043595785652609042),(489,41875570482601152596535602797526171781),(495,563012082002665501),(497,8892267502764704342056),(499,1139543212245655767),(500,224306412503116),(501,136905372737737),(502,4868332968512300235693847414374533),(503,4868273536509454836475003524538440),(507,4575211414528773963804),(509,824242854582886440),(511,828746454143221800),(512,122406432604747098205863942),(513,702614869861646356),(514,15089828494601804316697),(517,76776087826061569155465372),(519,123709823787153),(521,72846340749789057327202344),(522,68727060865084),(523,1085495067304075400),(526,69827377635407),(527,62128917241873),(529,140754200338472),(530,572025879065714767),(532,968384434159108228),(533,1121499673590530100),(536,508963389251969103),(537,7637744768020833730696),(548,62128917176352),(551,222657480679500),(553,59380405968901),(557,56629546967087),(558,831933489058313194882934046736),(559,69825498677273),(560,33853465129440271045066768),(561,9408924968811823866001),(563,2535581004224998302188050009178118),(565,123709689569425),(567,84672462872628),(569,37782510923150869070675997),(570,77380144857960215316136109),(571,9445881510652964102334),(572,72845344589573134576918664),(577,77078356138432274840223933),(578,563012082607030340),(582,1801492083522560018),(587,5192928280801425454344666702913628),(588,7933045821426577326212),(596,9408911456361258533036),(597,20770952139964252495235710563985276932),(602,247604632505741808273891450901),(603,68725987041312),(604,16980303968),(607,125908511285399),(608,8449622215536330334361),(612,51682885427238),(613,34155881069802362142638084),(616,68725987008537),(617,563003285574320153),(618,138546988679228),(621,1031448024693031127),(622,123155772317783),(623,4685981958111478079561),(626,131956495843448),(629,391853302507315220),(632,69822255308792517060386856),(635,139103322218702),(636,15101255881),(638,8117274542246363660349),(642,8892393620597372223599),(643,328791911534084101),(644,11953940563712092479558),(645,4827787959671241677736691741655065),(648,116011832107030),(658,309513120667416362478796513284),(660,103915526193180),(663,115457110523964),(675,900804047979053096),(676,1144037465621504206),(677,68726255394893),(682,68725651234869),(689,1148557009911996468),(691,38388006873148707509223452),(692,238706724847099912),(693,40135865606161),(697,1153061707440529568),(698,76776087740470080383131689),(699,9408924972107942797352),(700,101708315557912),(707,37782953708079925550268453),(709,309519165776233372579153764377),(710,4685936918815997894663),(712,55529901105197),(713,139104932896993),(714,9187379369248413483060),(719,8892344075503443116189),(722,4501505510174121058354),(729,77078319244940828349309135),(730,119989097514885949906165778),(731,8892375605649576943782),(733,1148554809277882420),(734,563017031214735452),(736,631422266376505425373113540633),(744,128108608659496),(745,101717107744808),(747,132506789404712),(750,128108608430120),(752,1148550411231813822),(753,132506789388328),(755,136904835899432),(756,128108474212392),(758,136905372803112),(759,132506789158952),(761,9150666052579048063017),(762,8855486620552901754921),(763,103912238358629),(764,828762947018883204),(765,9150666052578913615913),(769,572019281996062765),(772,103915527053364),(776,8117472717124656111752),(777,77380660758732454326886425),(779,968384431541919879),(782,1842001386330562566),(783,2089320948200522316165638569402393),(784,71939646596776410226475208),(785,557138910629564697202163515527),(787,77682855991273379860316361),(795,905324140684296244),(800,968377286326796340),(803,77078319285472674971369662),(810,1080932636958695492),(811,4612172462716575195177),(813,563017029201076269),(816,563012082338471968),(817,8523620411),(820,20937876514619975096159613612529623048),(821,1148554809278128180),(823,1139543211977056444),(824,572019281995890735),(828,8191322712472826601513),(829,1148554810351624244),(843,14610069028549477711876),(849,136901479923764),(861,232759023551496071958751133700),(863,4612235519709502054408),(864,1153058409375260724),(867,101167016550452),(868,9298019301845458190388),(870,563009333827764284),(871,1393950399487636765944331190157941149895196697),(876,139100905914420),(877,391853303446970375),(878,9408879931159101571112),(879,6789203547829985910836),(883,9408979020804318355639),(885,124806919127092),(886,436900846270390297),(888,2662693),(890,828760199649271860),(895,69521167628613413709619240),(896,1157564205609975860),(897,887312493034127412),(900,463909248687333417),(908,4686035998008269840409),(913,4361238028921011934351034335502344),(920,213856219611140),(921,69822679662617),(922,1769943792292634630),(923,218254266122244),(924,633901471333153050184327233708),(926,222652312633348),(928,1031425482018947112),(931,56630687752199),(932,56631425687559),(934,3252517),(936,3186983),(937,309514329740787404001386004512),(940,8486403041664314974233),(941,216057927548972),(942,140754468184116),(943,217707194990636),(944,216060075294796),(945,222105241501740),(946,224854020571180),(947,982955222269371850474635305001),(949,3350833),(950,2250764014361342476316),(951,30528587021051370249035817),(953,1819484489450373164),(954,224308895670348),(955,68725651234845),(956,4422080338314117699579800034803847),(958,59380540940324),(960,3318085),(963,3252551),(964,3318087),(966,572025879736934496),(967,222657145061452),(968,217709342736460),(969,224307217989731),(970,216060880781411),(972,454893802491289620),(973,7674566190327676338225),(974,3318097),(975,30239925518361),(976,1031424930250530868),(979,1121520016971981000),(980,3285359),(981,140204713058529),(982,100615582834820),(983,1031414483547824188),(984,33853944789819433645621292),(985,6788964831207722025012),(989,454900949786730537),(990,1148541615004664012),(991,2555893128923655251886275522117657),(993,77077913330979720786182196),(994,309519165776233372579153813562),(995,14765596806),(996,34088551882759),(997,563017579560869933),(998,139100570230836),(999,3800421130838347161625),(1002,900803498021822473),(1007,633902377325933420680554405929),(1016,15101255782),(1025,120958561230900),(1030,47832715681845),(1033,833250047327371304),(1034,2271877492634384599543997157392400),(1036,16980574295),(1037,140754199961652),(1038,631419546256495281921452195974),(1039,2535581005434108679326955175477277),(1040,16118796218247631296296920847959080966),(1041,14430052448),(1043,436891499951816733),(1044,88859811125191751070040070),(1045,572025877454987272),(1047,279801652587471652243129090089),(1051,1139528365683712054),(1069,74960817226967743452069941),(1073,250085952824341857444951171092),(1076,8597128604234179608628),(1088,20771134768314045003499956126406262812),(1092,8892312538760978399368),(1098,9482765982802283536436),(1099,101166076813364),(1100,1085494519158644776),(1101,463922444504809545),(1102,140202699579596),(1103,34088551858201),(1104,3800421132488487018521),(1105,69827377741886),(1106,69827377741879),(1109,53332152991769),(1110,103366442246196),(1112,463922444504735766),(1113,69827377766455),(1115,314454301432251563378183651334),(1117,572025879736934462),(1118,8560320698770512724020),(1119,1153061708313116883),(1122,67624126308374),(1123,69825297047574),(1124,51682885394454),(1125,2056412),(1126,140754468831452),(1127,34088551882774),(1128,47832917008437),(1129,4685981958111276752969),(1130,69827377725500),(1131,14094508165),(1132,16845971589),(1135,52231030382612),(1137,101715093651496),(1140,141303955308668),(1142,8892375604550803234868),(1143,33854018585810625662386222),(1145,136904567095336),(1146,846760851578191912),(1147,17531453724441157293981700),(1148,140204713124072),(1149,64987179143083960426365063),(1150,141295700902008),(1152,128099816112168),(1153,37783101264014816705888285),(1154,1121514518138265747),(1155,101708449775640),(1156,1031425481684066356),(1159,2535531480880623379406947543465988),(1162,138001058660404),(1163,16980386011),(1164,30240126828564),(1165,69826371133495),(1166,1144014920934932532),(1167,10469777441),(1168,3320765255823988736044),(1169,116010826104884),(1170,101164264759348),(1171,1802455),(1172,454903698095767557),(1173,100616321048628),(1175,16980263069),(1176,136904768413748),(1177,14832746653),(1178,13758963869),(1179,1000271571706995785064201109508),(1181,16980295801),(1182,140200551833772),(1183,1148557009912398008),(1184,88521223381088),(1185,9408884439712303341743),(1186,1013396238090027144),(1187,69825498669118),(1188,113263187828869),(1189,100615582826548),(1191,14631452878),(1192,74960116151609902194892853),(1193,1143976434672001097),(1194,1013431975439212689),(1195,1085494519158644788),(1196,563017030140600349),(1197,14094549149),(1198,32989040254996),(1199,562980193548083220),(1201,4612122907726168924164),(1202,8449153783441192722449),(1205,563017030543646797),(1206,328785314934104086),(1207,7748461271154372329524),(1208,328791911802544145),(1209,14899929238),(1210,563005482785480745),(1211,454896551270432809),(1213,1044961022799585444),(1216,572010484829143110),(1217,508960090515644448),(1220,127005875298344),(1223,1144032511308595272),(1226,2140029502323630850052),(1227,76171182117838041390874820),(1228,66497856856305024539598900),(1229,14094467165),(1230,30239925542919),(1231,563012082606932016),(1233,32989040255012),(1234,490921499461754888),(1236,61026586763311),(1237,2039910),(1238,51682885181459),(1240,137997232881726),(1241,572025877320769606),(1242,69827377741871),(1243,90713266470932),(1245,123709756727431),(1246,633902378396466153429483135184),(1247,5192920853160968408155732638793927),(1248,140204578291884),(1249,31133455808768451700531209),(1251,360328107062009881),(1253,30240126844950),(1254,1121518367436030152),(1255,594266229667752448791673356313),(1256,47830903496712),(1257,9408924968811891384480),(1258,436896997510029337),(1259,215419098289421144135301373970),(1264,463926289104052231),(1266,436871705521209361),(1267,328801260268757017),(1268,68727664648261),(1269,277329701333252613562291134472),(1270,125908712800453),(1271,8560320698773867495464),(1272,136904566841384),(1273,15369183304),(1275,67627213692996),(1276,10268475464),(1277,463924641380343855),(1278,103366375186484),(1279,1157565308677881968),(1280,2535551286409246197309061845893124),(1282,563003285977096217),(1283,77380661330765482835902654),(1284,6789108968389319205000),(1285,391858252256043033),(1286,85768416796697),(1288,70126220757660545743331415),(1289,328793011515498503),(1291,136189122128118914473586212872),(1292,238718269719232517),(1294,9408879910273146044591),(1295,1720413),(1297,16980353230),(1298,14161068164),(1299,72846303851798961427906600),(1300,70126146939162904421793832),(1301,8855337961074476171289),(1302,8412152194057900466201),(1303,1761476),(1304,563009331076177940),(1305,391851654179504153),(1306,328785314934104084),(1307,127008962027560),(1308,454892702174330888),(1309,391851654649405462),(1310,3726571094801937383449),(1311,118211593625623),(1312,108312969494662),(1315,563000534983155732),(1316,562979093835128857),(1317,9445818456959310553295),(1319,72845455256526777952116878),(1320,84122438541352),(1321,70125113953016125653721128),(1322,137454121574547),(1323,127004800630824),(1324,136901614051380),(1325,136904768167988),(1326,16979828883),(1327,7674552683927042113669),(1329,563017031214342189),(1330,65799321285695410100350830511153790980),(1332,85770296074293),(1333,51682885550135),(1334,53332152991799),(1335,123707407409180),(1336,132503634845736),(1338,9663946777),(1339,3726571094802340061209),(1341,495452589698629654),(1344,2878034374362090676251),(1345,2029380561430705840134),(1346,48362382970945264964976748),(1347,2292159900424131009190636885786633),(1348,117657945956485),(1350,76170812962240048384081961),(1351,1040455223410835663),(1352,18135842856281025699545094),(1354,8486403077404416065558),(1355,14430027926),(1356,824242853374230568),(1358,136904567234744),(1359,118210788794515),(1361,563012082606710825),(1362,38387490413869084560539692),(1363,463922444504735782),(1365,15369691269),(1366,572019281996062758),(1367,69826370789401),(1368,69827377684535),(1369,828762947018973236),(1370,139104932995124),(1371,69827377872990),(1372,9445881516150522241184),(1373,1153054010859249824),(1374,905324690909896837),(1375,563017031214735420),(1376,846777893941313576),(1377,105011884302430),(1378,906210194089666827543604756526),(1380,9187509982985469501492),(1382,7932928714643803881604),(1383,617055276256231441),(1384,1121514516997251124),(1385,8523251547150365376687),(1386,136902688047144),(1388,136902688038952),(1389,4058747614811174461495),(1391,1148557009375502524),(1392,69827377684542),(1393,8855401035659521876039),(1394,33853465129440271045009424),(1395,572025879736934494),(1396,72544035688027798838632521),(1397,69827377856604),(1398,8892371076208741384232),(1399,1085494519158849702),(1400,37936842579973),(1402,9445818460806795747517),(1403,9372026932528314458153),(1404,463918595878494230),(1405,1080963973643952151),(1406,138551150108828),(1407,68723436593172),(1409,47834259382294),(1411,20937876514619975096159613612529664041),(1413,69827176570927),(1414,1040457421293019176),(1415,1139547611097137192),(1416,22541666271249),(1417,9482639885311252045960),(1418,508966136420106257),(1419,1148554810351878184),(1421,29139474259987),(1422,463926292795432998),(1423,14647178713120658104329),(1425,8892371098750475092104),(1428,314474552710833739215743172652),(1429,16175112264),(1430,53332152868902),(1431,69827377872958),(1432,9445881516150320717996),(1434,14430052485),(1436,62568405198181712555810952),(1437,62127776178221),(1438,62568294459168825069862952),(1440,140202833862860),(1443,17593863946245),(1445,69824827285557),(1446,33549831559837081724575750),(1447,9408668240540568223894),(1448,1720389),(1450,14647106647829904506884),(1451,311994743623349233870644543561),(1452,824242854582960260),(1453,3800421132487614603289),(1455,1148550411231920335),(1456,1148550411634647175),(1457,508960089374433305),(1458,508929300297359377),(1459,1031448024357421262),(1460,4612194980714644938793),(1461,1135039063399112893),(1462,463910897015136263),(1463,184665178854596613),(1464,563009333827960868),(1465,508960089106317320),(1467,562979093835259945),(1469,31131979875570177766735876),(1477,563012082607079492),(1478,572010485097168925),(1481,572025879736918076),(1485,1787980734951661572),(1486,77380661420770396583018518),(1488,8523595835),(1491,77078245336349749439611014),(1492,1139543212379906212),(1493,34088551653395),(1494,16980304029),(1495,51133398310982),(1496,55617339782623201728381015),(1497,463926291654434857),(1499,8486074293188255211561),(1500,1148550411634614491),(1502,1823973793681547270),(1504,37782916774036839080493084),(1505,508963389520404559),(1507,51132458672198),(1508,34156213048129349400985616),(1509,4132331908230449299472),(1510,486444287844851717),(1511,125357748953229),(1512,68916889231292180689322141),(1514,33853243727977340482420752),(1515,314470621930798349222781698064),(1516,328793012119535641),(1517,127008492937417),(1518,463924644064911433),(1524,132503634845841),(1528,59380540940356),(1529,572025879736934455),(1531,55531578957860),(1533,69825498578969),(1535,69826370822199),(1536,68726725288027),(1538,15101100189),(1539,14765711556),(1541,68726255132717),(1544,247720521641435143),(1545,22542538678277),(1547,77078282337941882249027756),(1548,309519165554809368008336810004),(1549,122604070346814),(1552,118203875909655),(1554,20937612838337926415639070233078210578),(1555,122604070346807),(1557,4462345539458107365284267191083012),(1558,69822679785494),(1559,33853944789827131569438764),(1560,33854018585804027250196524),(1563,121504423968819),(1564,436900846203641888),(1566,360328106927792153),(1567,1148548762098712766),(1571,572019281593180185),(1573,56631627382820),(1574,3800358072196287201305),(1575,391835709717291015),(1577,132505782591689),(1578,1824027674583752780),(1579,125358420066436),(1580,9445881521099398504638),(1581,8412715214939755036824),(1583,427876601364160520),(1585,121502545199136),(1587,563003286043729945),(1588,4612176964119393968160),(1590,140204444623080),(1592,563012082606710829),(1597,648580471500079129),(1601,563005485335814217),(1602,1067478469435760772),(1605,572025879736918045),(1606,851249056298344516),(1609,88255311515560969450618884),(1610,68725651431484),(1613,15101305038),(1614,563009333156831302),(1615,436900845800595473),(1616,4169401060405856100425),(1618,140204444491960),(1619,563012083211083824),(1621,9335178533710866424028),(1622,9408911450314413629510),(1623,16980385988),(1624,68725852823612),(1626,121504558719036),(1629,69827377766429),(1630,14610226678178284904519),(1631,67625804152854),(1635,508963389319012425),(1638,136901613240344),(1639,14765744324),(1640,53332488675408),(1641,55617339782617703767531593),(1642,455617247499303311754627047497),(1643,103912372674652),(1645,572025879736918108),(1649,1085497268072390820),(1651,463922444773285961),(1655,1842020078028251140),(1656,232759931426677612220204130308),(1657,563012082741321796),(1660,125908847050953),(1661,508946894630887441),(1662,508946894765105169),(1666,563003285104205849),(1668,29139004497942),(1671,14765596805),(1673,76171182117838041390915780),(1674,9408884439714182586569),(1675,9445881521099398504670),(1678,463926291520200745),(1680,15369650377),(1682,1139548160517439645),(1683,1062977070777835684),(1684,118211594543254),(1685,140204444623049),(1687,631425893781112969947026628630),(1697,69822679785497),(1698,15369773261),(1700,14899929286),(1702,14899929223),(1707,8449491560009442959410),(1712,623994323909329235073845215428),(1716,15101214877),(1717,9445746397715199426717),(1718,15369732297),(1719,1802387),(1720,1013428127551135879),(1727,122060489285767),(1730,1040449724912705683),(1731,83017289097266),(1734,69827377619015),(1735,9150634525732254580777),(1736,8560329696078257004680),(1738,628928550730809070446285496345),(1740,123709756727446),(1741,122060220588185),(1743,828762947891413139),(1744,91816133935174),(1746,1148557009375502556),(1747,11953940559863398596612),(1749,4501446951832146714645),(1750,1139547611097530552),(1753,4612140932571314167849),(1754,140754199715892),(1756,454896551404675113),(1757,30829748465705265861550086),(1762,423386197419933718),(1768,563003284903239712),(1769,562979092895604761),(1770,118478530806414892184436742),(1771,3578997142212260896793),(1772,4612235519709502054470),(1774,123709689569481),(1775,14765301893),(1776,423386197889835030),(1778,563017029805056045),(1779,53332622778385),(1781,16617114660564635238629881849370001412),(1782,563000534513369133),(1787,122601385639958),(1789,123708548292741),(1790,16980386007),(1792,563000534513254429),(1793,15369691337),(1796,3320801288470640820242),(1799,572025879535558743),(1802,125909182669001),(1804,2068937015120757474300021983723524),(1805,423386197419933721),(1809,38387195238940657974698009),(1814,314470623664994976676645617668),(1816,15101255837),(1819,454892702778236933),(1820,463893304023654407),(1823,38387195238940656766623769),(1824,3800484190580187258921),(1826,1153045213155139729),(1827,47833453633555),(1828,463918595274121235),(1830,495452590436966473),(1832,8116990778631300653126),(1833,391843405828882440),(1837,18777313049618029261631753796550967300),(1839,47832447107091),(1840,463918595744276548),(1841,563003284634443793),(1845,69825632854041),(1848,8523538487),(1854,62127776063527),(1855,123708883902597),(1857,1153054010859167904),(1858,69826371051545),(1859,6107619353),(1860,70126220505415531538866201),(1862,15235514564),(1863,53332622811168),(1864,139104932995273),(1866,1843419),(1874,26296461114090893613383687),(1875,21762140573662811898560516),(1879,125909182521501),(1886,3542193746400837730332),(1887,572024230469533775),(1888,3984951620871116988437),(1889,572004986935435337),(1895,1071983720074371111),(1896,391847256133115929),(1897,69824827506713),(1898,454892702644117512),(1900,963883583378350217),(1901,1148550411634647206),(1903,3210062261837581459476),(1904,279807093639166693904405291014),(1906,463901001410486280),(1909,29017540449518823783596048),(1911,37783101318059662709833774),(1912,463901001746030614),(1913,3800452665381587591193),(1914,572013781216206870),(1916,216195324652494865),(1918,30830818381368988665061396),(1919,4827785482278566801817606686490711),(1924,51682885427219),(1928,1013431975908999325),(1930,29140346839060),(1932,69822679760921),(1935,3800452665382795665449),(1937,463922444504735799),(1938,328789163828871193),(1939,38085258954455229361668140),(1945,69827377856572),(1947,123707407442073),(1950,495452590168531017),(1952,454917443333464069),(1953,119989614280447733327347718),(1954,62569327638966539927036037),(1956,761925),(1960,2089231806845364757556692634509333),(1964,68723436593188),(1965,83019436843090),(1966,572024229798355023),(1969,572013783632502857),(1971,140754200338633),(1973,572025878931587117),(1976,572025878663061551),(1977,68726724976693),(1979,132506252427473),(1981,62129789599789),(1983,391843405828792327),(1985,563017031214809165),(1986,508929300431577105),(1987,423386197420032007),(1988,67627347927078),(1992,508960090515800137),(1994,950363987329343654),(1995,391835709247488007),(1996,572013781216206873),(1998,123616465476733266517180420),(1999,9408924968812025708745),(2001,563005483926495240),(2004,76473265944723366846775390),(2005,68726724984891),(2009,1040457422702567571),(2010,69825498374169),(2011,125358755610756),(2016,69825297096763),(2017,1148550411634647238),(2019,1783487578738401321),(2021,222855504012178968679329153063),(2022,68726725247027),(2023,391858250309730311),(2024,1787969185918369801),(2025,77077913371533560258347208),(2031,1085497268072390852),(2033,807160482324201356930176049158),(2035,27203708975712865108738092),(2037,14905478150204336472081),(2038,1040449725516685447),(2039,2576106208443833637324310746021892),(2040,968375087236694163),(2041,47834259333127),(2043,4612194978516493901849),(2045,47832312815641),(2046,47830702170132),(2047,123705863905308),(2048,1144037465621414094),(2049,9408857406568660320428),(2051,77380661420840224095264902),(2053,38388006895683750760710169),(2056,4612109407376003186714),(2060,15053007084392475664460),(2063,418877101442629640),(2067,141303419248764),(2068,1013431975908974737),(2069,162184005533772),(2070,53331616145440),(2071,76775645027646455489609894),(2072,69825498677277),(2073,15100780691),(2078,391843406298685460),(2079,563017030140936269),(2080,77380144848943670346776751),(2081,51682885550105),(2086,1967628966458616865710637108477956),(2090,508963389318815791),(2091,131407545245776),(2093,62129655373872),(2101,563012081197359145),(2102,17115798362061032546993464388738154519),(2103,31133160660864922755940356),(2104,255033179546553311831286497284),(2106,436889300727111688),(2109,508960090381541455),(2111,436889300593090577),(2112,9187527987482803634230),(2115,15717548459156403866714118),(2116,34154294447124747430969348),(2117,79171347529801),(2122,1085494517682479270),(2124,454917440850173957),(2125,8560329707621518287023),(2127,16980336836),(2128,1148555906038071348),(2129,14161658060),(2130,1085494518957596873),(2131,9445818463007429484711),(2132,14765637833),(2137,4685936895723972141081),(2138,572013781216280623),(2139,571987392802971689),(2140,9408884439714383716527),(2143,328789163828887559),(2145,1044949476248707141),(2148,1130507972356915350),(2156,76473745614119079718666312),(2159,3579091728801565245449),(2161,490925348289355796),(2162,119860593500357),(2166,572025875709927444),(2171,127008962584740),(2173,8117414157133615865989),(2176,62127776047141),(2178,1819487788119474205),(2186,882809992918786214),(2190,16949563708181030193928527322701692967),(2191,57430765657764013261602950),(2193,3579060193705750372372),(2195,90716957892709),(2198,12819284141),(2199,470472832268456805746699067465),(2202,3800421132487614603286),(2212,140754198904856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742961 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3282072c0e50fd1 0x35a440741f389c6 0x1fc407242059bfa 0x9b482b859884b3) (w 0x211a185c5810ba2 0x9243af425984b2 0x92657f81270242 0x24da1aac7f1108d)) (q (w 0x384073805d0802 0x81406a8d09024e 0x8e416340e1891e 0xca481442399e2a) (w 0x203c44187e10a06 0x116411c80d51bfa 0x3dec30181c90886 0xab409341c98c5e))) (q (q (w 0x1a1435b85ab078e 0x18bc3388b0b089a 0x39442381c901c2 0x79417640e184b2) (w 0x211c24782048393 0x215407280e10302 0x153c3c6885481c3 0x38612c80e501c2)) (q (w 0x2320f2cdfd108d 0xf04070408d86e2 0xf0c060885481c3 0xf32102c0e1003e) (w 0x8e61dd879116aa 0xf0c06042598d7e 0xd601a838a8653 0x3af41ca8447079d)))) (q (q (q (w 0x181433443719f46 0x96411c86b5089a 0x132a1c5c18300ce 0x2dc449083b9898a) (w 0xf065008fa3066a 0x14c434589c304b1 0x3ac8218af9197e 0x327475e42598732)) (q (w 0x17fc5e18c830116 0x3821ebc3990afa 0x212a1ecc01f050e 0x1b4c2fe884d03ba) (w 0xb1c34481a1157e 0xc2a1edca690586 0x212c22c8cfb06ea 0x9fc793430b8fa6))) (q (q (w 0x33f458a8665072a 0x17fc63887d308b2 0x2bfc42688330616 0xa4451443e19dfa) (w 0x2c01084912006 0x207485c864f1db2 0x28dc2e8826d161a 0xbd2005c9890b02)) (q (w 0x340b682b7018a 0x8b404b8a848043 0x1c4c15a862d0ca2 0x1e6a15bd0c905ea) (w 0xbd633286670886 0xbd43168c3f03d9 0x8415b8047007e 0x95c3364021a1f6))))) (q (q (q (q (w 0xdc54284431e4e 0xdbc1488097167a 0x14542988021127a 0x3ac09184cb009a) (w 0x31c44948a310662 0x2624005884b0bfe 0xf840cb884d1066 0x2bfc77e83db0a06)) (q (w 0x38425380e50786 0x861ec82050dde 0x1cf47b98feb1629 0xc2c02885ff18e2) (w 0xd4419884d0fa6 0xd601a8832806f 0x14c43c8844d016d 0x3ac1b884cb1fa2))) (q (q (w 0x31c47b9808b1d0e 0x35c2a7884b0bfe 0x129c00580cf01aa 0xdc01a884d0786) (w 0x39401080d7019e 0x2e1ec80e1040a 0x8604c809b0119 0x12bc3488cef0f25)) (q (w 0xe2c35984891962 0x3c9476a82bf057a 0xd606780d700ce 0x33c06b8e870715) (w 0x17fc1e0403789d6 0x9f401b8b690352 0x35c06780350502 0x2c033818309d6)))) (q (q (q (w 0xf6407082050dde 0xd66638ebc8017 0x32543188dd91d79 0x2be453d8cbf1962) (w 0xaea01bc3991162 0x331c09b403f823a 0x2924518868d0bfe 0x29a43ff839901aa)) (q (w 0x2ebc5e3803480a3 0xe641618a470d1a 0x141c3e28258806b 0x2bfc01a8e8701d6) (w 0x52c2a781a71c92 0x376419a8880806b 0x1a3c24486310c66 0x2be453d8cbf006e))) (q (q (w 0xf5c01f40378732 0x153c01b803501ae 0x394028814b0732 0x213c00583d901c2) (w 0x5cc0ba88a28017 0xde0938123006b 0x2a94490845b165d 0x10947b189b321da)) (q (w 0x2ca2028caff0732 0x8e434785551bda 0x35458f8f9d1d7a 0x1443c883e901ae) (w 0xe642128f631366 0x2c3f4408b9c92 0x64422b87228017 0x18c4248847091e)))))) (q (q (q (q (q (w 0x2234007886a811b 0x2de00788548137 0x39600f80e1908e 0x38c4db411d848a) (w 0x48402680df144e 0x141209bc989024e 0x1adc1f886f90c36 0x4dc06a83f70986)) (q (w 0x117c3e98443052e 0x61c5fd902d0a4e 0x26242db8849011a 0x2c429884d0bae) (w 0x211c3f88847023a 0x4de05b801e811b 0x4dc43786e710e1 0x23400f809b0bae))) (q (q (w 0x7c143800b023a 0x73c1c98aee811b 0x6841ba820913ce 0x19c30a8ba91fbe) (w 0x46c18c8346823b 0x212c3cc8db91daa 0x375c033865d06fe 0x265209bc833216e)) (q (w 0x35c08d83190466 0x36e476a81d51636 0x28f40d4879914ee 0x4dc01988731072) (w 0xce04680670016 0x28f4033805b05d1 0x212c0c381a91636 0x212416b800b023a)))) (q (q (q (w 0x234005811d0066 0x2dc42981e5109a 0x38b2019c847003e 0xa1c019405b8a0e) (w 0x9844774033803e 0x2adc45184e3083a 0x149c22f8bfb207e 0x38242c3408d8d62)) (q (w 0xcec3068f328237 0x212432e808c826f 0x15520b9c0330016 0xd540b9415982b2) (w 0x3ac299805a82e7 0x295c2eb8a1080b7 0x69e16b884d1092 0x2c32e805b02e5))) (q (q (w 0x5ce00f80e100b7 0x7b6433800f10f9 0x14840c390df0249 0x33c2102c0eb1156) (w 0x12cc1f8839507e6 0x2ee436e85150a7e 0x21541028849109a 0x197474380eb0a0e)) (q (w 0x8e60b9805b0016 0x32f2100c35d0401 0xfc45cd904307e6 0x118c05e89d30a2a) (w 0x202454a871f0a06 0x3a1c1e1888d10ea 0x26405240bd81d6 0x140c24089d307e2))))) (q (q (q (q (w 0x2ee40bf87ff14ea 0x5fc05e88551092 0x3ac1028507024a 0xcc365800b1ff6) (w 0x5cc11c806700b6 0x3a3c81683388067 0x38a02dc1870a4e 0x37c1e3868d1b42)) (q (w 0x2660908127021e 0x212c2be8dab1895 0x26460383750376 0x131c37c836b0c5a) (w 0x16c1fb86b7128e 0x214c41987d3052e 0x327c2708443108e 0x149c22f8bfb205a))) (q (q (w 0xcc6a1800b030e 0x794429405b9092 0x16e00f80e100b6 0x3e204cc2a51ea1) (w 0x61c29384b71ba2 0x47a052c6b11eba 0x2f62258dd113d2 0x1554271811b0789)) (q (w 0x38e1538f591ee6 0xab43c883bb07a1 0x3d7409b8de509c6 0x1ac405e80cf01ae) (w 0x33c7ae80e3014a 0x2cba05ec6b1017a 0x292071c63b06d6 0x2ca2052d0ed15fe)))) (q (q (q (w 0x15f464183f10986 0x2d400681b50142 0x24c05c8b1b08f2 0x3f443ff82970902) (w 0x5fc0c08a750e9a 0x9243af804d00ba 0x29442480e3006e 0x2122049caff21da)) (q (w 0x35405e87ff1c62 0x2c32e88470126 0x7c070805b0066 0xe744f08da680b7) (w 0x1d7c3c0873d1fa2 0x1cf41ce8da68127 0x24c3b140a18f02 0x296025887a8127))) (q (q (w 0x14600f8051050d 0x3cf445886391041 0x3d8c724851f0b1a 0x2d404581de816b) (w 0x20dc420405180a2 0x2e649d8852816b 0x1546d340bd803e 0x1d2c3a787310f02)) (q (w 0x2be40188b4c81ab 0x1a343478e4d0b5e 0xc61cc81b5058a 0x2574283823720e1) (w 0x2bfc72480f11232 0x39345a685ae81c7 0xb1c162833b0d1a 0x402e83cd0036))))))) (q (q (q (q (q (q (w 0x28c2000caff0732 0x354018833b21c6 0x2bfc07187bf0002 0x19740ef8e490732) (w 0x2f74612400180a2 0x22c453d845b0912 0x3c476880b31416 0x3092018ce490732)) (q (w 0x1a2c24484270592 0xe644588af914f6 0x1cd46ea40d59c92 0xc406a80ef007e) (w 0x1974028800101ae 0xcc005805b0732 0x68c78a8f248003 0x8940ba8fc08063))) (q (q (w 0x48c51a8303007f 0x94c018839d1522 0x1a343a4405180ce 0x3c9202dca910586) (w 0x44145e58781060a 0xc402d89710666 0x271c1fa80670246 0x218c51a803f13ce)) (q (w 0xc4859825300b6 0xdc02880670246 0x7c32e80e100ce 0xc600080330016) (w 0x19c12986630125 0x1465bd83be807f 0x1be402dc48d0d21 0xa2410585a90b4e)))) (q (q (q (w 0xe7439a80050ed2 0x94c02886b9054e 0x38e03380d7019e 0x1cc43b5828916d9) (w 0x25dc6d3877b0f06 0x38c4e385531f82 0xfc0c88051054e 0x19c12980cf01ae)) (q (w 0x80c24685a4807f 0xe7400283631742 0x1dd2002c6b9054e 0xfd40738ba10c3a) (w 0x24c00289c713ce 0x94c06780d7024a 0x28f4050400580ce 0x35c0338b7b0ec6))) (q (q (w 0x2b944f34051819e 0x38c2968535138e 0xfc00281851742 0x19c12980510cba) (w 0x1be40bb8c5e800b 0x1a246d385a90df6 0x8cc30e82c10f06 0x3c9471c82090efa)) (q (w 0x35c00281a3134a 0xc400f80e100ce 0x1600080330016 0x5fc8138d6b0155) (w 0x118420280a50ad2 0x3d8c28f83e90116 0x145422180670cba 0xc7c45083f50c3e))))) (q (q (q (q (w 0xc600f8399138e 0x197401880eb01a9 0x2c0198001000a 0x315461c878e8003) (w 0x2462002c827171a 0x1fa2005c95d046e 0x15f40d740018002 0x3934213889a8063)) (q (w 0x2f1c3428687121e 0x3dc6f682e5035a 0xa943a3800b1346 0x1b5a005c33b0732) (w 0x112c27483cb07fa 0x1ac432d89808067 0x2c65f82e4807f 0x12ca005c399054a))) (q (q (w 0x1d4c6188d8d006a 0x3dc428f8e0f02b2 0x11dc17981f6806b 0x1c7c7e985cb08d2) (w 0x3dc40ac876280a3 0x19412989208117 0x2864d98815078a 0x2840d48f591651)) (q (w 0x10944d9878f0116 0x4062045c3991ec6 0xe643d88509193a 0x3342050c7650f06) (w 0x286050844b09d2 0xbfc0a281d9154d 0x15547ac84e909da 0x2052052c39915fe)))) (q (q (q (w 0xc4186803f00ca 0x3d8c21289b30116 0x1e5402d40318732 0x22e1d3884680b7) (w 0x22c42388231089 0x7c070808b8002 0x33e27c885e8157 0x35600f82870155)) (q (w 0x16046b68d151265 0x24cc18040d78bba 0x263a071c989212a 0x12dc49040ef801e) (w 0x11245858a630cc2 0x1ac404681870cc6 0x3c432408d81aa 0x23407040f790ae))) (q (q (w 0x4269408d803e 0x349a046c08d01aa 0x714427410f8bd2 0x43b4027861c8237) (w 0x3e404a83e917aa 0x198c25b84e915ce 0x61c22f852717f6 0x35404686b11eba)) (q (w 0x13e00f80e10002 0x3792046c8c91431 0x134c02740958f96 0x211a027c00101aa) (w 0x348441d411f89f2 0x2134136884a824f 0xd145c580c1024e 0x1cf449083a113d2)))))) (q (q (q (q (q (w 0x1d943b18d8d0f82 0x410c046862d05ca 0x1a2c245836306d6 0x39c4742868f090e) (w 0x1ac47698ae10a66 0x49e00f8e8701d6 0x129420a83751d81 0x145411141378bfe)) (q (w 0x48453a847d12aa 0x35c281884b026e 0x213442a87ff0bba 0x212a06bc849108a) (w 0xb9a09bc1371ada 0x255428a89ad011a 0x484091818514ea 0x21143ff8503026e))) (q (q (w 0x35c42480eb1ff6 0x35e0938ffb01d6 0x3bf209bc0eb1d49 0x26b475341459c32) (w 0x40f472988df030a 0x20cc07187fe82b3 0x2114427884d10aa 0x1e429c90e481c7)) (q (w 0x21543ff85b30542 0x213c253847b038a 0x38c2d18849108a 0x1e642788450bde) (w 0x71442581af0131 0x5140ac80b3108a 0x1e7c50c8365026e 0x1e41528ed1101a)))) (q (q (q (w 0x3fec09380d7109e 0x1b2c00080ab01d6 0x326a027c04f01aa 0x17bc0e28f9f0b66) (w 0x50c15f8f3280f3 0xe847cb834502de 0x36343c4873d0f82 0x410c5bb87630eca)) (q (w 0x2324245836306d6 0x14cc7438e85011a 0x1ac40758ed315c2 0x22c02780d50002) (w 0x23638f8e448117 0x2c443e988550ffe 0x6a46e9884f01d6 0x201c04687da8133))) (q (q (w 0x2c4408d888510fe 0x211404c80eb1ff6 0x354027808b0156 0x3abc3ff408b8002) (w 0x3545518ffb1096 0x211404580ab009e 0x2fdc3b7404f8002 0x2122045c1a91b66)) (q (w 0x354000808d89a6 0x63f480ab009e 0x1484264911d11a1 0x26f468b404f854a) (w 0x229451f88ce8133 0xffa055c48f06d2 0x174c4c481091fe2 0x2ac41980010167))))) (q (q (q (q (w 0x384426884706da 0x262055c849003e 0xf204cc4690a7e 0x29a465a403d8ba6) (w 0x4e410c89411bbe 0xe8c3d6885300fe 0x12c08c89071312 0x20cc2eb8001003e)) (q (w 0x214a03fc0ab109e 0x2ac025807f1562 0xe1c88a407f803e 0x86c11f87ad053a) (w 0x26240be8a5305de 0x20cc06ac5dd0112 0x46400f89070182 0x2d2c32e80011092))) (q (q (w 0x215203fc07f0156 0x30641980010aee 0x14c41e583791735 0x19943af8f27072a) (w 0x2c5413f82831ee6 0x1f4c42285ff08b2 0x5f406a884b10a6 0x3044278119120e)) (q (w 0x212403f801f0096 0x30641980010156 0x21541d58bb907e1 0x3560448b230162) (w 0x16cc310820111a1 0x35442a871f0c86 0x12c25380010bae 0xa408b40d5803e)))) (q (q (q (w 0x234406289cb06ca 0x140c4a2816d01be 0xcc419e8a691ffe 0x17fc20a8c711ee6) (w 0x12c253884b10a6 0x7c05582d71092 0xa642780010112 0x3014062cbcf02e1)) (q (w 0xcf45348fff0a06 0x212c42984150662 0x354014884f0002 0x212403f804b0182) (w 0x86a014c01f0156 0x40bc21b8ed92136 0x174c4c4826d161a 0xa62060c5810ba2))) (q (q (w 0x30204cc71f0132 0x26442a403d807a 0x4cc00040c18ba2 0x7bc02385c481ab) (w 0x30401e8832808f 0xa4013884900fe 0x35e00080ab094e 0x5c06891011bd5)) (q (w 0x268c4ae835f06ca 0x213c19e845911a2 0x3ffc3e98853108a 0x38e15280010332) (w 0x25440988acf0fa5 0x45e00f80010d42 0x11c4e581cf1039 0x265c1ba811701be)))))))) (q (q (q (q (q (q (q (w 0x2154422884f1a8a 0x30401e85810ba2 0x35c0718001004e 0x12c013807f0182) (w 0x2ac0008849094e 0xa60148585003e 0xf60588b4100f1 0x1aea014c0291099)) (q (w 0x5c00081191f0e 0x148415282c30582 0xa200bc02908e6 0x5c19a833b009e) (w 0x7c072804b10a6 0xfb43d640178b46 0x2142ab84e1025e 0x260c3e9817f123e))) (q (q (w 0x213c22a8521083e 0x215442288330aee 0x46400b89070a9e 0x11e2d180290002) (w 0x404082893d223d 0x86c10c82ef047e 0x241c42a8a571066 0x11c2ee80890232)) (q (w 0x7c0708001002e 0x20ca023ce71002f 0xa400b851f09e2 0x46402389070b46) (w 0x22cc01440478002 0x40c2027c0170b46 0x123c3ff849f09c2 0x214c4238bad00ff)))) (q (q (q (w 0x11c00b85a30052 0x2cc4194017809e 0x40238017108e 0x1f4a023c84d002f) (w 0x4026808520ea 0x3f44588844809f 0x98a055c0470a42 0x96c12a89a908b6)) (q (w 0x18fa059c2a503b6 0x32fc7f387c11bb2 0x14c4295876514f6 0x2c40680fd11a2) (w 0xe6405980010232 0xa4422839914d6 0x2ac00f804b10a6 0x1a1c81f400b908e))) (q (q (w 0x12bc147839f07d2 0x148407e8a6d0eca 0x15f44fd81af101a 0x11c00083c313f2) (w 0x1c7c1ba86548157 0x3ffc3ff8573180a 0x41c2059c3c313f2 0x2cc4af8e3701a2)) (q (w 0x15f40d7880d01fa 0xf0c152885513f2 0x2ac42480470002 0x7c02588530016) (w 0x28243e9400b908e 0x14844588de701be 0x2ae00b884d0002 0x226c57c868520d9))))) (q (q (q (q (w 0x13b40198c950daa 0x13c05587ff14d2 0xe640008119120e 0x352027c017109a) (w 0x2ae000813907f6 0x452881291b3d 0x30609a80008167 0x37c458841516ad)) (q (w 0x2cc060857d1906 0x2ce0558b1d039e 0x29441e6849316a1 0x4d2060c001009a) (w 0x1eba06ac119120e 0x30406a87ad0382 0x250453480b31096 0x21141cc804f0156))) (q (q (w 0x46442689071066 0x214c00580170002 0x1842027c01f0096 0x5fc290855b09c2) (w 0x213a059c0010272 0x250401e8a69082a 0x27e409c80b31092 0x2154483883310a6)) (q (w 0x7c025800b0232 0x402780890786 0x20cc558800b908e 0xf45a580b4807b) (w 0x211201ec01f0016 0x13e00085d319aa 0x139c212902b02f1 0xe6429989b311aa)))) (q (q (q (w 0x29a416b88451ffe 0x42e980ab032a 0x2c023804f1092 0x2240594047807a) (w 0x17e2027c0010ba6 0x2b9c42785ef04e6 0xa404485d30a66 0x11c00b800b009e)) (q (w 0x12c429803d0002 0x63c002400b803e 0x2e0058846800b 0x22cc014c01f016e) (w 0x6b439b403d9066 0x2a94079802d0f22 0x2e3474787c90c72 0x149c48d8663118e))) (q (q (w 0x2eb43ff891f06d2 0xa9485a803d10a6 0x5c005884d1066 0x140c534402d8052) (w 0x123c358849f0a5e 0x2c016884906da 0x216c00040298052 0x2016c01f0d42)) (q (w 0xf60058029017e 0x5c0fa86ff0bf1 0x401481090ba6 0x4d2005c03d0016) (w 0x2c00f86a103fa 0x3bc441940178002 0x37c014c00b109a 0xf742178548807b)))))) (q (q (q (q (q (w 0xebc5ed83871a1e 0x40c083800d007a 0x7c0078001002e 0x29741968574802f) (w 0x361400f800f0016 0x40c016819f0002 0x1d400680870002 0x38400080170102)) (q (w 0x5e424801f094e 0x5fc2ad8f490799 0x4cc28a8393009a 0x44b98a97026a) (w 0xb406f8c2c805b 0x1a840fe8833108a 0x38400b801f0016 0x5e424801f094e))) (q (q (w 0x34a400f800f2001 0x46cd8109091e 0xb67188017802e 0x22dc35c83330279) (w 0x267416f8a8301e6 0xf600582a506d2 0x2c53484c1015d 0x5c0848d99005a)) (q (w 0x37f400b40478002 0xf4419804710a6 0x3c42a802d0ffe 0xb605e8017803e) (w 0x5c423403d9166 0x212c578858e808f 0x3f0c25589d70d16 0xe4c78484af109e)))) (q (q (q (w 0x9d419083650052 0x3f4536880d0a42 0x2154000811911a2 0xf4016800b008e) (w 0xde47e780da8053 0x1eec163868f0552 0x408c81a912ee 0xa4419403d8016)) (q (w 0x1a840fe8a6e8053 0x4424800b003e 0x257c09d8a82809f 0x23444068365009e) (w 0xa402382a501fe 0xa6419802d0016 0x2992027c33d1205 0x20600081190e6e))) (q (q (w 0x8d46f284e31f95 0x2c0188035007e 0x3b0a01acf710d62 0x1d7c31e8b770d1e) (w 0x26d401887670f72 0x2c4518363156e 0x1a3c5bb80a08063 0xfe553825d014a)) (q (w 0xe641ca87670f21 0x3e4427084e91ca2 0xe1c7a28948814b 0x2be15c89ec8157) (w 0x12a2004c5030011 0x7c421a8439149e 0x3f4c76d8fc308da 0x8541f840b38c86))))) (q (q (q (q (w 0x2d638f8ab91d06 0x3434e80c31289 0xe3c819849f0f5a 0x2de2818001180a) (w 0x422a05ec9f30001 0x30602380bf8a42 0x1ac428f903f0069 0xd6023802905ae)) (q (w 0x30642480c10179 0x3cf2061c03510a9 0x464458889b007e 0xfe023800b0002) (w 0x5c06180b31099 0xfc00081930052 0x2f4290884f0b0a 0x2124023802d0182))) (q (q (w 0x29201fc001004e 0x27c01482d70a42 0xb4052c0470016 0x212401f80bd08aa) (w 0x6246348656807f 0x44fc87d30116 0x214c02385210016 0x2ce00f80470096)) (q (w 0x28e483a827b1f95 0x1941bb809f1daa 0x1f4c425907f08ae 0x2c023802905ae) (w 0x11c02580b310a6 0x2ac3d6409f803e 0x64c42280870262 0x2ae0008029010f)))) (q (q (q (w 0x2ce205ec1d31639 0x1b0c4e0854517d2 0x190c62c87110d8a 0x5c421989328183) (w 0x171a061c097052a 0xc6c52f86770282 0x1514236843d086a 0xad4197864709b2)) (q (w 0x190c11689c10182 0xe5c12880bd109a 0xcc40c985211736 0x2c0238381007a) (w 0xa4000884910a6 0x13402f80c3002e 0x21547ac8331041a 0x212c01a81a9007a))) (q (q (w 0x11c0258853109e 0x64c053800b003e 0x212401f809f0156 0x21c05940358002) (w 0x214a01fc0290002 0xd401f8455014a 0x7c02388490096 0x13642a640358ffe)) (q (w 0x11ec2cf90a5016a 0x13f4427884d0af6 0x25d45518d1d0b1e 0x5c4fc88450352) (w 0x140c7ff854f0016 0x44298c0506ea 0x7c023804b006a 0x215460d8570807f))))))) (q (q (q (q (q (q (w 0x2bc1ae8b5f08d2 0x140c6028fff016e 0xd4014800110a6 0x17e00f80470096) (w 0x212c01e83310189 0x1f4a01ec0470786 0x17c004884f12ca 0x140c01f803d015e)) (q (w 0x7c014800b180a 0x1ffc00080351ffe 0xcf404589f88013 0x240058001005a) (w 0x74c2d74035808e 0x338c42683990142 0x155404a8035109e 0x256434283830bfa))) (q (q (w 0x36cc4258e010342 0x52c534884909da 0x12c429800b0012 0x20201ec01f008e) (w 0x181473e827d217e 0xf422a804f20f6 0x2441c180d901a2 0x2c4298a6909da)) (q (w 0x2124004814b0096 0xf601a801f008e 0xa416b85330061 0xa60168035008e) (w 0xf3434783751aad 0x11c01a83991136 0x2152018c009067a 0x30dc2b740298052)))) (q (q (q (w 0xdd422185151aae 0x1941e683cf0062 0x2c42687d30732 0xcf40238035007a) (w 0x5ac42580510012 0xf0c00b80290e3e 0x401e8975006a 0x2c004802d067a)) (q (w 0xca401a4017909e 0xa600f8047002e 0x103c2b88d451681 0x21543e980010332) (w 0x7c350826b0052 0xf401a800b002e 0x18147f980808003 0x325420c80d901a2))) (q (q (w 0x138464d8a470dae 0x24016833d0002 0xf400b8035008e 0xb419e89751096) (w 0x1ffa000c00b0012 0x2eb442a8009a062 0x3c429892709c2 0x9c2a384988017)) (q (w 0x5e0008aab091e 0x214c6fe800b1091 0xed454f800c8017 0x42448e401f9fda) (w 0x36d452c88948053 0x2c428802d8002 0xd4c692400b90a6 0x2c05c40318002))))) (q (q (q (q (w 0x43908db4806b 0x40138ac8807b 0x212426f88e8807f 0x164c6da89ab109e) (w 0x211c4288845156a 0x214c013800b006a 0x28941c6400b8002 0xd60008b61146e)) (q (w 0xe142e78d130721 0xf72023c0010b02 0x13e0268d210a22 0x3dec3b180051791) (w 0x1154317867117fe 0x2e00587e8800b 0x211202fc2f70e81 0x3ed442440659c06))) (q (q (w 0x20602580e107ce 0x33429183bb005d 0x145c6898301a6 0x1ffc5068b630362) (w 0x213c39684550eba 0x42a7804b0d42 0x2aba002c00f0b0a 0x21243f8884f0c5e)) (q (w 0x1944298081000a 0x214c02580e10016 0xbe000805e800b 0x214c49d80051066) (w 0x3ea42d48c12800b 0x40a5835301ba 0x1ffc5b78fee8103 0x301c1ba89e70102)))) (q (q (q (w 0x25b427080bb01ce 0x61c293845f146a 0x2c08e8615109a 0x3844298065000a) (w 0xd32040c8530096 0x1cb4427875d141a 0x153c007848f0d42 0x2c42980810002)) (q (w 0x214c25c800500ca 0x44447940058172 0x7ec56640818002 0x1600288508117) (w 0xef449340918102 0x2834032896d01be 0x2c25c848f125e 0x1292032c09110a6))) (q (q (w 0xd4c4978031029a 0x143c46580010a1e 0x408887408063 0x73c02682188123) (w 0x36b204aca33079e 0x27e00085e70222 0x994241843b1445 0x18542ef8adf1b4a)) (q (w 0x44456a40a18e2a 0xe644e740a58002 0x221a053c51f11a6 0x1b40c680a71306) (w 0x21da036c6ef0a3e 0x244422806d06b2 0x44404f87cd014a 0x194423800b0082)))))) (q (q (q (q (q (w 0x442980050b26 0x29e0008ab480db 0xc422186ed0ff9 0x441a83850722) (w 0x471f851f1262 0x179417d83ee8063 0x161471f80312102 0x1f72018c0010a3e)) (q (w 0x20f40af80f113ca 0x17941c88931213e 0x104018885d070a 0x3e143ec40318002) (w 0x427c41c815f03ae 0xe142f283911262 0xc443b885910ea 0xc600085930082))) (q (q (w 0x29c01889d515d1 0x211c005804100da 0x214c002859300ca 0x1b046ca888c8063) (w 0x177c04f80a110ca 0x402081c50e42 0x179c05290d880db 0x1f8a04fc0010222)) (q (w 0x23e40af8af71df2 0xe142f28391213e 0x1b40eb88450002 0x23e4421409f813e) (w 0x28600085e51262 0x28443285631069 0x1c547b340a18002 0x28404f885d111a)))) (q (q (q (w 0x115404a409f8082 0x179c49f8893012b 0x1b45ad81bf0222 0x210a036c0010732) (w 0x4442f3893f0122 0x27c03689d50002 0x211c429800b0062 0x782036c00500ca)) (q (w 0x158c41c8b5b0222 0x164c036887d0e2a 0x214c0058031013e 0x40028065108e) (w 0x1c544ea842280db 0x27c036888d10ea 0x214c2c9800b0062 0x1940028041108e))) (q (q (w 0x2e0b08848800b 0xfc400684cf1afd 0x5c4938aab112e 0x4400081bf11c6) (w 0xc642387e9002f 0x178c01d88ed06b5 0x11409a403b8002 0x90400680730426)) (q (w 0x1284158835b071e 0x248c1688f37112e 0x1436588e305aa 0xc2022c001037e) (w 0x40a740319ce2 0x38546ee839080cb 0x41c285e900db 0x246459800480e7))))) (q (q (q (q (w 0x347d9801f13d9 0x2aac517848f1fda 0x136c33c884c813f 0x211c424809f1d2a) (w 0x1fa473880310122 0x7745b5859c8063 0x6fc00286cb0ba2 0x2bec5ce40918002)) (q (w 0x2454449888715c6 0xb44158803b0122 0x6fc37582d50d96 0x5c423802711c6) (w 0xeea04fc001000a 0x1a401983cf00b2 0x11541cc84311cc2 0x27cc04f81f3109a))) (q (q (w 0xcc442382d70b0a 0x24400b80451092 0x1b2c16882b10076 0x6fc37582d5000a) (w 0xec397800111c6 0xb4437582d50562 0x1b2c0df804511c6 0x1660008031000a)) (q (w 0xb4a04fc5211e3d 0x1b44198899b0b2e 0x305c33e85fd0da6 0x2e9c65687c30d5e) (w 0x190c1c98435085a 0x3f4c7e18b6103ee 0x27c42689570b96 0x129c01382d710aa)))) (q (q (q (w 0x27e000800501c2 0x74427483951fcd 0x37147c884b31bc2 0x41ac0f980fd0a42) (w 0x9f458340a188aa 0x28442740ab8cda 0x38400289f3013e 0x213204fc03100b2)) (q (w 0x14fc028871f0fbe 0xfc4253802710aa 0xb8a013ce951a8a 0x4042050ca3b1d9e) (w 0x2a0422789210912 0x3c9c3b186af1f06 0x2841ae83650e26 0x44d442685810c9e))) (q (q (w 0xf7c42a841901fa 0x15c43ff84e10eee 0x1f4c0cc846b2052 0x2154427853f04d6) (w 0x35141f889f3004e 0x38404f88491d2a 0x214402c8031000a 0x75477040278fd2)) (q (w 0x1484596828f0966 0x14ac7f3403181fa 0x12cc1b289e90a62 0x3f451d83cb197e) (w 0x13bc3bb80aa80b3 0x7443b9409f8c0a 0x1d92055c2e305be 0x1e3c055835f06ca))))))))) (q (q (q (q (q (q (q (q (w 0x139c09f40ab87d2 0x27c05540af8912 0x3f48358059072a 0xa043038ac480b3) (w 0x1d8405587b7043e 0x2bc02c844d088e 0x3ed4013405981fa 0x213a04fc0e11092)) (q (w 0x116c17540b39656 0x39241ab88b115b6 0x213c01a884d0732 0x39c4078828f10aa) (w 0x2124013809f0166 0x3a342868628806b 0x1a6c00286cb069e 0x33423340b78002))) (q (q (w 0x2dc50687ff0806 0x43dc4bd884d0e8e 0x21144808385021e 0x197407881bf0b0a) (w 0x396a05bc001000a 0x34c09280cd1efe 0x3c40c68b632246 0x81401340b98002)) (q (w 0xd4013809f016e 0x33c43640359092 0x205205bcb2b013f 0x14d429685a91366) (w 0x229455787330ad6 0x38442387f1017b 0xd405b854f0b0a 0x217a05bc005004e)))) (q (q (q (w 0x8b2060cb2b00e6 0xb4a061ca7104ee 0x9c400680c30562 0x17f41ae8f330662) (w 0x77451b88991d12 0x6fc0028323109a 0x2132061c0010bc6 0x215404c871f0c26)) (q (w 0x213c06085e30186 0x26601a8027016e 0xd542a7878d0009 0x3af411d40b781c2) (w 0x116c24486311fce 0x2be456d8cbf1bb2 0x1f4a060c39906ae 0x90c0f7821700de))) (q (q (w 0xdd431488bd19f6 0x2444f7840d04e2 0x1b2c2c085d103ba 0x432e81bf000a) (w 0x30e060884c80df 0x37642448a8700ad 0xe647248af9197e 0x1bc061884d01e2)) (q (w 0x1cc05b80f1108a 0x161401a854f0132 0x225a01ac027000a 0xd4428406f8002) (w 0x1ce7188808806b 0x397c7238b031fc5 0x3c43c387370916 0x21f4321850a8133))))) (q (q (q (q (w 0x217205bc0010b96 0x1ea402d40c39dea 0x2cbc451863d0f6e 0x74404d86b11056) (w 0x12d416d82d903ae 0x19c51a81250176 0x8c45eb405b8002 0x75c6268ee504a6)) (q (w 0x2f443a40bb80ce 0x2f605980050b0a 0x27a40db86f106f9 0x2ec0548c3d0036) (w 0x19c0eb8c4d1dca 0x21aa054c0010d62 0x3ed405e80a900e6 0x161400280b300b6))) (q (q (w 0x26c0eb89ea80e7 0x1ce059806700e6 0x62c42680bb01c1 0x142c2805b00e6) (w 0xd0c423405b8166 0x16e02d80e11f6a 0x3a43c6822f0185 0x1ce002805b1f6a)) (q (w 0x1d6c170878501d9 0x16b43038d8d0d1a 0xd841b383170b62 0x21ac0eb88bb0c5e) (w 0x384002805b00e6 0x35bc4dd800c80e7 0x2a3c5558c9b16ce 0x123c7018fb510b2)))) (q (q (q (w 0x11c42b409b80e6 0x1402d865d0d96 0x26c013803500e6 0x33e204dc027006a) (w 0x1f5c03888bd0926 0x344c5b2800f0822 0x68442a89970b32 0x3dc1c290f70b9e)) (q (w 0x1b2c03985810136 0x14013805b0cba 0x20ba038c001006a 0x2eac50b82ab0a5a) (w 0x60444f88a5006e 0x435883b306d2 0x25cc6cc84da80e7 0x20ac0398bd88137))) (q (q (w 0x1403386b10d7e 0x9c01a805b00e2 0x27a480f405b81c2 0x27a461e40719d7a) (w 0x2bac11d8c2f07f2 0x13bc57540738d62 0x2ee738805a8153 0x9c02d82050165)) (q (w 0x2dc0288854817b 0x21341e1884f094e 0xd405e80b316b6 0x14605d802700b6) (w 0xb8c46f8001210d 0x75c3a38e1b1cbe 0x11c42240b381e2 0x1b2c0598047909a)))))) (q (q (q (q (q (w 0x3f32059c65d000a 0x2dbc777906f09de 0xaac1cf81811d0e 0x73472f82e10c66) (w 0x2de07881d70f9e 0x2dc32e86cb008d 0x9c02d80050166 0x2f02023c03500a2)) (q (w 0x9f41dd84e10c0a 0x1b3c1ba8019094a 0x2e422a8b7320d6 0x2d6c03380f1051e) (w 0x2ce0008edf0306 0x1afc038823b0155 0x23140bb84ae80e3 0x3a1c03880ab8d0e))) (q (q (w 0x1403381250306 0x14402380b301e2 0x14013803500b6 0x23dc0db40718b0a) (w 0x2ef41ef87770e9e 0x1c406680d302ae 0x19c36d8edf024a 0x16c0788051008e)) (q (w 0xd401380050b0a 0x37da013c8510002 0x5c3f34035890e 0x17c0414017805e) (w 0xeea023c0010b0a 0xf3c7308033002a 0x115421881f30732 0xec048883f107a)))) (q (q (q (w 0x1bac42482b10662 0x11449582d105aa 0x1436585851026 0x11c3f48001037e) (w 0xa200ac017108e 0x20cc3f480178002 0xa60138847001e 0x1fa2019c0271065)) (q (w 0x334c426403b93e6 0x2d62022c00105f2 0x11442a8b4f1566 0x24ac3d082f90386) (w 0x1fa400082af015a 0xa401988490076 0xbe479b8a8c8053 0x1fa4022c0010d96))) (q (q (w 0x1401980ad0052 0x560008027002a 0x304c00c85a913cd 0x25b451a817b12c6) (w 0x402c28c80728033 0x9e00080671056 0x2dbc627904d1831 0xa60c68c6716c6)) (q (w 0x211a023c4d30009 0x62028c8451c06 0x21347188849030e 0xbc0568005108e) (w 0xcc070800100a2 0x13e44224019802a 0x1443c6886a80a3 0x404f80ad000a))))) (q (q (q (q (w 0x38465d800480a3 0x934423405b8ffe 0x3dc028885880bf 0x146595805b00be) (w 0x1614276802701c1 0x212425f809a804f 0x3fdc013405b908e 0x6402887ff00b6)) (q (w 0x54019802f000a 0x2114757808c8033 0x9e0028019002a 0xe14075804f03c5) (w 0x21144248e151bba 0x5401380470ffe 0x6410280278032 0x3ac57c4047802a))) (q (q (w 0x140c1ba84a3090e 0x2b442688491142 0x11c03381530002 0x64019802f004e) (w 0x353200ac851002a 0x2414008800d113a 0x177c52d87e88033 0xda437d40278002)) (q (w 0x2fcc4d540338c5e 0x6600c87e8808f 0x213c00c804710a9 0x2aac0028833004e) (w 0x6642380151c06 0x44b40ce8afd1381 0x1c7450386a500fa 0x352421b80411c62)))) (q (q (q (w 0x52013c001139a 0x3e6442640478102 0x10463688551066 0x11c00a85df0032) (w 0x221c6238874809f 0x380c42280411f32 0xcc4274051802a 0x1435880510fe2)) (q (w 0x380c19388448067 0x136c013885480a3 0x380c00286cb0f4e 0x1444244027802a) (w 0x13c00c8033004e 0x664238833008e 0x541c285e500d9 0x27c43f440278002))) (q (q (w 0x3f489a4033802a 0x644d580330076 0x5444264033802a 0x3c40208111162e) (w 0x400a80190066 0x13e5ad884c8077 0x1040e287590075 0xee00c8033002a)) (q (w 0x14600a80a51089 0x1441cc8095109d 0x44401d80190066 0x400a81bf0bce) (w 0x3582028c0151356 0x1b2c1c285e50692 0xe4c4228015000a 0x640198b5b0f9e))))))) (q (q (q (q (q (q (w 0x52019c0510076 0xcc426403b953a 0x2152019c0150082 0x1fa452c8ca51562) (w 0x21240008015000a 0x21140138848800b 0x640028b5b004f 0x1044268033008e)) (q (w 0x1aaa002c833002a 0x5400282fb0bbe 0xabc04540198002 0xbc423800105f6) (w 0x1417d82af1212 0x2112019c001002a 0x400a82fb0076 0x5401f87e88077))) (q (q (w 0xbc019803b13aa 0x254c013402f800a 0x6442780331356 0x212200cc015005e) (w 0x1401780190cd6 0x12f2002c001002a 0x560068429020e 0x1a247c486f305b9)) (q (w 0x9e00082cc8033 0xb3a017c00105a1 0x416940338002 0xfe00082d48077) (w 0xd02023c0010565 0x40d940518002 0x17e00082ae80b7 0xd2a036c0010561)))) (q (q (q (w 0x42bc40718002 0x1f600083c880e7 0x14a2040c0010855 0x430440838002) (w 0x23600086a28117 0x1b1a048c00114b5 0x436440958002 0x27e00086d88137)) (q (w 0x4282056c0010dbd 0x406e40b38002 0x2e60008a2c816f 0x1c0205dc0010de9) (w 0x438140bd8002 0x31600080ca8187 0x11ba065c0011b69 0x43d940cf8002))) (q (q (w 0x356000837281a3 0x158a06bc0010ed9 0x440d40d98002 0x376000886881b7) (w 0x22b206fc0011855 0x406440e38002 0x3960008c928193 0x159a073c0012015)) (q (w 0x449240ed8002 0x3de000892a81e7 0x190207fc0011261 0x44a541018002) (w 0x43e00082708207 0x1f3208bc0010259 0x41a8411b8002 0x49e00082f8823b))))) (q (q (q (q (w 0x16ea094c00105f5 0x452c412d8002 0x4c60008162825f 0xc1a099c001103d) (w 0x41c441358002 0x4460008110826f 0x6f209dc00111c5 0x4335413d8002)) (q (w 0x5060008802827f 0x18da0a1c00105ed 0x40dc41458002 0x53e0008594829b) (w 0x27f20a8c0010cf5 0x456041538002 0x5660008ab282af 0x25ba0afc0010825))) (q (q (w 0x447a41618002 0x5b60008a8c82c7 0x2b42086c0010219 0x454c416f8002) (w 0x5d6000899882e7 0x19e2000c0011129 0x30843844177984e 0x75c00c86fd05c6)) (q (w 0x5e6151803a8033 0x1d8a0bdc06d0459 0x21e20bec28104fa 0x384428418383da) (w 0x7fc1138778830b 0x1d447d819f03f2 0x72c08740758c2e 0x3140a38229064a)))) (q (q (q (w 0x1d2062c005124e 0x3408383b7087a 0x4459a8465018a 0x315c00383128023) (w 0x249c27d8a230022 0x9ba003c005091e 0x1b8c0cf864d08da 0x4e404f80710dc2)) (q (w 0xea462b80f302ae 0x144938a23091e 0x4e4236819e80eb 0x363c08080f3026e) (w 0x1c008810718ae 0x249c27d8a2300ea 0x62003c005091e 0x20f2008c83306d2))) (q (q (w 0x5a2008c0111166 0x4ac09a814919ae 0x34a454f8a410046 0x447f6801f076a) (w 0x143c15c893310a6 0x138409d8a2f091e 0x8e3f4807f124e 0x55c03ac1650271)) (q (w 0x123c1d48c5701e6 0x1fe00289271266 0x7c08080f300e9 0x24cc03f80111fda) (w 0x214c0048927091e 0x67a004c92709c2 0x4e4217867f17d2 0x3cc6a480710dc6)))))) (q (q (q (q (q (w 0x19141da80010202 0x288c0038fed003e 0x123c4938009125e 0x211c42780230fd2) (w 0x3ed441940019092 0xba000c8490002 0x42c0644007827a 0x50c0868007001a)) (q (w 0x2e43f4400980be 0x211c00b80090023 0x1437780011092 0x157432f89f68003) (w 0x149c48d83690dfa 0x2eb4002884b123e 0x1384425848510a6 0x145178375124e))) (q (q (w 0x442388491066 0x2400888488003 0x1400086ef002e 0x55c0064001908e) (w 0x8e6418790803f 0x1aaa00fc0e3003d 0x4038c5ed0222 0x1cac08886a880eb)) (q (w 0x1d600086ef00ea 0x353449386e1003d 0x1fa203fc1110d52 0x2b5403f85151456) (w 0x211c587811b005a 0x2124000811100ea 0x1fe0028fb680eb 0x3ce002812f0021)))) (q (q (q (w 0x3cc35486270d55 0x3ce00080750dde 0xb474880b90fe9 0x14000807501e6) (w 0x4bc18440f3908a 0xcc426a41018002 0x34a408086ab01ba 0x1fc4ad84e102de)) (q (w 0x4247892f093e 0x2b3203fc0f30786 0x102a06ec05f02de 0x42080c0010dde) (w 0x1fc0808005005a 0x3cc1e1800100ea 0x7ec06e40119092 0x212a06ec7e700ff))) (q (q (w 0x26ac00281d7155a 0x32c016872a81e7 0x4008865d0dde 0x440798ccd01ba) (w 0x1d405c800100ea 0x64238849000a 0x32008c0051095 0x127c6b790a3075a)) (q (w 0xb60588d0f07c6 0x1d642988190001 0x2ea058c9bf07e1 0x175c576815f02f6) (w 0x1d4558800081bb 0x406143885081e7 0x21140b987ad0289 0xdec426410799aa))))) (q (q (q (q (w 0x1cc3f48833020e 0x3cc00080750a3e 0x2541468738820f 0x17bc3ff862d0176) (w 0x33544228719156e 0x50c02f86cb0a3e 0x213c00081a7000a 0x1ca408380f31066)) (q (w 0x41e37780750d96 0x41c42980a7109d 0x1fd439580ca814f 0x1b2c08386ef00e2) (w 0x388c4224071814e 0x4038884d014a 0x44ba038c1070082 0x17c56c88451586))) (q (q (w 0x147c4258833109a 0x1408880410002 0x1c603880a7020e 0x29e55e81650261) (w 0x363c2fe90a71f29 0x3ccc0128d0f0946 0x2ec19881cb15a6 0x49c0a980f7012a)) (q (w 0x1384079883300be 0xd7413087ff01da 0x1fa44518065156e 0x4038851f109e) (w 0x1bbc03a86cb0e52 0x28140734065800a 0x1d4000851f00ca 0x39e04a81ca80cb)))) (q (q (q (w 0xf642f803d0fd5 0x35404a8a890395 0x72c631813081ab 0x4a402f808d012a) (w 0x35404640ed800a 0x3562f58090811b 0x53c076817f0159 0x2114720883300be)) (q (w 0x213428f812f01aa 0x3b6002884b0082 0x21342f580ff0229 0x3fe07687e90082) (w 0x20cc02f81290119 0x1fa407f884516b6 0x1bbc427884d01da 0x1040388001094e))) (q (q (w 0x315a032c00500ca 0x21c3e940718d3a 0x107c41987e908aa 0x24846458b3b0ffe) (w 0x2e4c6008fc1207e 0x3afc4518ab704c2 0x21e2ff86b10a3e 0x40fc4908e6b1ed5)) (q (w 0x9845c98c011f82 0x147c75f88a3156e 0x23600885ff0d62 0x3cc04680870021) (w 0x1d603a80650002 0x197400080a50015 0x2e03a804100ca 0x1040328bb70021)))))))) (q (q (q (q (q (w 0x2ec2005c00b00ea 0x213428f88330252 0x194000800b0082 0xa2c10d400180ea) (w 0x600088488017 0x1e440d28bf70475 0x2d1c04c40658ebe 0x5a03ac0f11822)) (q (w 0x13e400040878dde 0x26609d8f36811b 0x38c1f88d710019 0x245c09d866f02ae) (w 0x38e4b58920814b 0x13dc37184692081 0x32aa076c09f0e4a 0xfc437e861b0d5e))) (q (q (w 0x3b41258a4b0a2a 0x245c052809f051a 0x26c4655409f8002 0xfc4125861b0a2a) (w 0x6442680a309ee 0x245c4198369013e 0x44299027010e 0xa8c6c38d288033)) (q (w 0x123c74a8161129e 0x1ac4000807306d2 0x5dc3f840878032 0x213c04380190002) (w 0x5c4194019908e 0x5e42386ef0032 0x1fa200cc00518b5 0xdd40724017802e)))) (q (q (q (w 0x19c39e8a2f0e9e 0x2d1c0928bab0d1a 0x284c07483691e32 0x48138abb02fe) (w 0x2340088017108a 0x3dac0718c30810f 0x14b412e868d0556 0x22943998f190a6a)) (q (w 0x5c3588011155e 0x244194087810e 0x27e1b68000811b 0x127c04983150139) (w 0x3d0401b8181019a 0x94c02f869f1ed6 0x20cc24785830afa 0x1bbc1a183550456))) (q (q (w 0x19c36580010a9e 0x47c422808d000a 0x21c00b8001013e 0x5e42788470022) (w 0x36a010c1970041 0x1eb408140378e4e 0x214c558883302e6 0x5c3f484a71276)) (q (w 0x321423d802c810f 0x140465788cd0262 0x236002813b0e4a 0x3e2043c08710a1) (w 0x5c2998e871742 0x15f44b584251ed6 0x24e00b80110d62 0x410c5d089b50761))))) (q (q (q (q (w 0x27600b85331d0a 0x3b4c04e868b1ed5 0x24e00880170126 0x21e04380170202) (w 0x5a04ec69d17a1 0x182c05440a38202 0x2a65588832814b 0x3cda06dc0a3002e)) (q (w 0x2ca2071c7e9024e 0x822072c57d1ed6 0x1cf46dd81ab2132 0x122c07d8f6b0ec6) (w 0x363425684b30d16 0x2adc05780e511de 0xb5c29989b51742 0x1ffc0088017014a))) (q (q (w 0x21c00080db01c6 0x91c0e540878146 0x140b881750076 0x28c0498086814b) (w 0x22c04e80ba810f 0x1a74052408b800a 0x39c017409397a2 0x3d4043402f800a)) (q (w 0x3543f4409d8002 0x28c58e88448147 0x26ac0eb80170022 0x28e419809d010e) (w 0x35600083eb010d 0x274206dc041009d 0x211403380db0526 0x4043801701aa)))) (q (q (q (w 0x21c01b80a3013a 0x2c41f140178002 0x224589802c806f 0x3a5412f803708f6) (w 0xde00285ef08f6 0x2200bc017109d 0x211a004c12900fe 0x322c115407f813e)) (q (w 0x1fc00b80011096 0xa1c03fc847000a 0x21c054807e810f 0x50c02f8032813b) (w 0x442ff8f330662 0x27e04e8087002e 0x31ea051c1530fd1 0x29401d81970342))) (w 0x1ffc02f80170002 0xcc404e8c8b0146 0x4466d84e11726 0xee00b8087013e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1835135),(1,10847144930335655264275),(2,229),(3,101167016222760),(4,16711868599),(5,70124486727688821234794536),(7,17114521721),(8,100),(9,130618134565625864),(10,7933045818128042442884),(11,1040496),(12,999917328199499928),(14,828753051884134546),(15,103366442139688),(16,306290688420809041223192648027478667960361),(17,119688268282784160158433353),(19,103366442500260),(20,37783101264014815430680601),(21,47832446869511),(22,8892321549808724811816),(23,101167016214569),(24,2292179711092311860423715069550633),(25,12617973938),(26,122609707180054),(27,76171218979785595436605480),(29,1040505),(30,9335174007562927931416),(31,12617973924),(32,2040039),(33,2555860939762476932879918140325961),(34,8486515684438134726697),(35,1466515),(36,14942191492716252340249),(37,16979533911),(39,8485894127209840713753),(40,1423171021246398492),(43,30238516125704),(44,2555893129225849750243692824043549),(45,1315075283132653572),(47,1499315),(50,8032143724931846978867766757802025),(52,255041945181172799619350069264),(54,1532083),(55,12349374611),(56,125357748805764),(57,12415467544),(58,119989097654510183543734297),(59,110510717607976),(60,77078319244936979655761960),(61,85770296369246),(62,103366442541220),(63,1040470),(64,136901815623844),(65,12685000732),(66,84122371432488),(68,110511187370024),(69,8117468213524424818845),(70,1139543211976630312),(71,4612140924325849178129),(72,16712007833),(73,68916889186249585466777641),(74,12349489325),(76,123705595469864),(77,1135012121807306908),(80,71939609680693838410604566),(81,12617965592),(83,7416442399126419873925),(85,553990586613637142),(86,828760198709715077),(87,68725584355357),(89,140204578373788),(90,1148550411231821984),(91,126112335646474244),(92,1026874047126118425),(93,101167016558749),(94,141304224317624),(95,79171347472457),(96,2535581006038719320727690542284822),(97,108314513309830),(98,7932802597359482601513),(99,9408961005855583051928),(100,12349530262),(101,17181909145),(103,10335994003),(104,828731058497036380),(107,274751466194173980),(108,140204713124023),(110,8892371076207533424680),(111,544719914484632240690615721988),(112,8456708182),(119,968343197238165576),(123,12282265753),(128,16644014167),(136,16711622696),(137,851249056633888804),(139,84122774085765),(142,990887586271830156),(147,12416639129),(148,16711622839),(150,140204444491929),(151,16711622809),(153,309519165702405841345734574109),(157,12416393256),(158,11074052136),(159,140204444491959),(160,14765449369),(161,12416639016),(166,11611185192),(168,140204444623001),(169,12617965721),(170,391853302507347993),(171,103366442131496),(172,101167351931027),(175,8892375579808234537000),(177,103364361764904),(179,140202162593949),(181,1148550411231371409),(182,9298194941679693406249),(188,12617809971),(190,1819516375757365289),(193,1117015861346697302),(194,16644030550),(227,1121519458356633625),(228,7010591510958326538280),(241,47830702170120),(243,96218475716648),(244,127005338427432),(245,100616522227752),(247,127004801294376),(258,53332153016345),(263,3320765255824928448549),(264,70125999554378543873982599),(265,6789194543930004275240),(269,8560118009300832550952),(270,8560118009300698333224),(272,17113751638),(295,1139532216121892960),(303,15101173961),(307,472950223541218124266982146088),(308,797231701709414441),(314,68725987008541),(325,97318524297256),(327,53332421566486),(331,132503030603816),(333,34155881083313161025019908),(335,117659958190103),(348,1794205),(357,85770296369239),(382,684615869347323976),(391,2555860939762476901350322098241609),(392,1116994424628510761),(396,33539064520726),(398,905324690909896744),(405,9408924972660919164967),(440,20771479596517428739697227496186675208),(461,119989651124386389173518340),(466,1148557009375183031),(476,279804977686945484623585656836),(489,41875570482601152596535602797526171781),(495,563012082002665501),(497,8892267502764704342056),(522,68727060865084),(523,1085495067304075400),(553,59380405968901),(558,831933489058313194882934046736),(570,77380144857960215316136109),(571,9445881510652964102334),(587,5192928280801425454344666702913628),(613,34155881069802362142638084),(616,68725987008537),(617,563003285574320153),(622,123155772317783),(626,131956495843448),(636,15101255881),(658,309513120667416362478796513284),(677,68726255394893),(697,1153061707440529568),(709,309519165776233372579153764377),(712,55529901105197),(729,77078319244940828349309135),(730,119989097514885949906165778),(734,563017031214735452),(736,631422266376505425373113540633),(747,132506789404712),(750,128108608430120),(752,1148550411231813822),(759,132506789158952),(761,9150666052579048063017),(762,8855486620552901754921),(763,103912238358629),(765,9150666052578913615913),(777,77380660758732454326886425),(785,557138910629564697202163515527),(843,14610069028549477711876),(870,563009333827764284),(877,391853303446970375),(920,213856219611140),(936,3186983),(958,59380540940324),(968,217709342736460),(974,3318097),(981,140204713058529),(990,1148541615004664012),(991,2555893128923655251886275522117657),(995,14765596806),(1002,900803498021822473),(1041,14430052448),(1044,88859811125191751070040070),(1092,8892312538760978399368),(1112,463922444504735766),(1119,1153061708313116883),(1131,14094508165),(1132,16845971589),(1140,141303955308668),(1150,141295700902008),(1178,13758963869),(1182,140200551833772),(1185,9408884439712303341743),(1191,14631452878),(1220,127005875298344),(1231,563012082606932016),(1279,1157565308677881968),(1289,328793011515498503),(1294,9408879910273146044591),(1295,1720413),(1322,137454121574547),(1338,9663946777),(1348,117657945956485),(1368,69827377684535),(1374,905324690909896837),(1398,8892371076208741384232),(1402,9445818460806795747517),(1404,463918595878494230),(1416,22541666271249),(1419,1148554810351878184),(1430,53332152868902),(1432,9445881516150320717996),(1434,14430052485),(1443,17593863946245),(1455,1148550411231920335),(1464,563009333827960868),(1465,508960089106317320),(1481,572025879736918076),(1497,463926291654434857),(1500,1148550411634614491),(1505,508963389520404559),(1510,486444287844851717),(1512,68916889231292180689322141),(1524,132503634845841),(1528,59380540940356),(1536,68726725288027),(1541,68726255132717),(1575,391835709717291015),(1577,132505782591689),(1580,9445881521099398504638),(1587,563003286043729945),(1601,563005485335814217),(1606,851249056298344516),(1610,68725651431484),(1613,15101305038),(1619,563012083211083824),(1639,14765744324),(1651,463922444773285961),(1657,563012082741321796),(1661,508946894630887441),(1666,563003285104205849),(1671,14765596805),(1675,9445881521099398504670),(1685,140204444623049),(1687,631425893781112969947026628630),(1716,15101214877),(1719,1802387),(1736,8560329696078257004680),(1774,123709689569481),(1776,423386197889835030),(1789,123708548292741),(1805,423386197419933721),(1824,3800484190580187258921),(1833,391843405828882440),(1841,563003284634443793),(1855,123708883902597),(1859,6107619353),(1864,139104932995273),(1866,1843419),(1875,21762140573662811898560516),(1903,3210062261837581459476),(1909,29017540449518823783596048),(1913,3800452665381587591193),(1919,4827785482278566801817606686490711),(1924,51682885427219),(1928,1013431975908999325),(1937,463922444504735799),(1939,38085258954455229361668140),(1953,119989614280447733327347718),(1965,83019436843090),(1979,132506252427473),(2005,68726724984891),(2019,1783487578738401321),(2024,1787969185918369801),(2046,47830702170132),(2047,123705863905308),(2051,77380661420840224095264902),(2068,1013431975908974737),(2073,15100780691),(2078,391843406298685460),(2090,508963389318815791),(2093,62129655373872),(2116,34154294447124747430969348),(2122,1085494517682479270),(2132,14765637833),(2145,1044949476248707141),(2195,90716957892709),(2198,12819284141),(2199,470472832268456805746699067465),(2202,3800421132487614603286),(2212,140754198904856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2742961 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x203fcab100fd 0xec00b865d09ca 0x1fe419807f0003 0x20201dc03b10a1) (w 0xec5c98331224e 0x5c42585ff00fe 0x10442680050002 0x4ec18e40018076)) (q (w 0x1fb400787fa802f 0x55c038403b8002 0x1c6002813b0066 0xf940b283ad0185) (w 0xfc4232802d07c6 0x24d400b80890572 0x339a00bc5ef0276 0xfc2016c30f0086))) (q (q (w 0x1fe12f82b916be 0x20600680b314a9 0x50c02f836f0391 0x534133807c810f) (w 0xbc41768039127a 0x1c05d808103d6 0x1f6043814300be 0x2061f88ddd1b21)) (q (w 0x97c03b82110f8d 0x21e81985030572 0x145470d832b0965 0x27607885d70b82) (w 0x333c5e883751919 0x1c204fc0050922 0x3ddc01b870d15ea 0x2342eb86430e3e)))) (q (q (q (w 0x97c04040379d2a 0x20674a85dd0112 0x9c006803904cd 0x9e0a1805f00de) (w 0x8b400681e70015 0x1b4023814d027a 0xe600088548017 0x33cc5e1820f0ef9)) (q (w 0x134c03940478bfe 0x211400b82ca80db 0x3c423810105fa 0x5e428884f0072) (w 0x1b6007806d108d 0x287c198869d0065 0x1442580d1082a 0x5c423810100da))) (q (q (w 0x5e4288039001e 0x2fa019c20500e5 0x3c8a036c0dd010a 0x21342be8c830086) (w 0x3c42387e900da 0x14000884b109e 0x4044198033040a 0xce01c800f108e)) (q (w 0x319c426844b0085 0x1cc021c09d1a0a 0x14000884b109e 0x320c222802c80db) (w 0xb6000857d00d2 0x325406785151eb5 0x26c19883250e26 0x4f40058163001a))))) (q (q (q (q (w 0x86c10e822d03de 0x2bb42eb864302be 0x214059802d109a 0x3c423804b0fd2) (w 0xa5c3ff84ed1096 0x10c002884f0fa6 0xcc3ff8e6300da 0x213c419884b0202)) (q (w 0x401c800f108e 0x2dca005c851000a 0x17fc14d837908a6 0x3c42388331096) (w 0x2c4238101000a 0x214401c800f002e 0x35bc03b84168017 0x14fc29c856507e2))) (q (q (w 0x1c7c03c85ef0ae6 0x2c4278849108a 0xe400788470096 0x184c04e884c801b) (w 0x22c200bc8330fd2 0x2bc426830f0a62 0x1f4c01b808f01fa 0x5ac04c87ff0166)) (q (w 0x40438f80170276 0x212442788331096 0x401c800f108e 0x2144005800d000a) (w 0xdd45f8884c801b 0x140c04384a50bba 0x4ca00bc0051096 0x139c292402d87be)))) (q (q (q (w 0x41543be801b005a 0x17fc2be8bc319e6 0x1d2c02d8b708037 0x1054398833f02ba) (w 0x4945a380cd0056 0x1cc07885ff207a 0x1442580730302 0xcc40d0803e805b)) (q (w 0xce2ff84150efa 0x212c0408037909a 0x57420a403f800a 0x1d44001404381a2) (w 0x114c0358ea70e86 0x40f4729818b0056 0xfc3f4801b0086 0x17fc00b87ff005a))) (q (q (w 0x20cc4258101108a 0x340058849108e 0xe0028039001e 0x16f200bc101108d) (w 0xd4814401b8d66 0xc64028402b9ad2 0x1e441bb86cd0b22 0x132c1cd85310ee2)) (q (w 0x3c42ff805d00aa 0x16f2016c0731d0e 0xb409283710156 0x212c0a580c11d0e) (w 0x3c423807301e2 0x1a34011402d800a 0x1d5c26588290a62 0x1245a380cd1fa2)))))) (q (q (q (q (q (w 0x3ff405780571426 0x1ffc2c580f10302 0x211c039802d0047 0xb6002884b001e) (w 0xdc201ac5f700e1 0x18c1bc803f8772 0x44c00f404399f6 0x13410986230342)) (q (w 0xa2c0f48e8706e2 0x1f4c0cb808b013e 0x52c28180d10086 0x211c01a87e90bfe) (w 0xf0c424884b001e 0x162c4268023000a 0xb401a87e901e2 0x211c419884b0202))) (q (q (w 0xf0c01c800f0016 0xe002800d0006 0x6a005c3371f55 0x14f400c400d89ce) (w 0xe00188508033 0xbc449e814d004d 0x17c003898905da 0x160c03e40078286)) (q (w 0x1401c8003000e 0x44447486a88007 0xda003c0010006 0x213c003884b0082) (w 0xc0888855162e 0x612001c0050002 0x6e08080078002 0xf474880cb0fe9)))) (q (q (q (w 0xe400d885313fe 0xc0eb8b2c8037 0x73c596401f800e 0x24d41f8884d212a) (w 0x1c00f88450572 0xec3fb401f909e 0x7c26e80068047 0x6e41988490036)) (q (w 0x7e3f5815110bd 0x59c59a80c50029 0x213a00ac003091e 0xe400d801f1a56) (w 0xf4c05e90068037 0x22240cf83e50b72 0x2364248816518a6 0xbb446b8abd1a1e))) (q (q (w 0x45c49e886d10ae 0x25401281050212 0x54c07b80c9005e 0x8c001805f024e) (w 0x67c1e9884e8047 0x12c42280ad014e 0x4140a98023094e 0x17c01c80c9005e)) (q (w 0x96001801b024e 0x2b405383d3033d 0x944478861074a 0xbc04a8105127a) (w 0x17c09381530192 0xe400d8023094e 0xba011c7e90006 0x960a9816d014e))))) (q (q (q (q (w 0x1aac00f85eb0fea 0x8c020812901b2 0xc01c801b00be 0x37743de8f108037) (w 0x7e0ca8e9504be 0x7c42f8f770169 0x1102011ce95032a 0x18ac1ea867f04d2)) (q (w 0x16cc45f912d0942 0x1c7c0b585e10c92 0x97c1f8853f1bba 0x9e00280031d2a) (w 0x6c110804b109e 0x11da016c8450072 0x24f40b680358ada 0x2541278e7f015a))) (q (q (w 0x49c07b8141005e 0x8c007802d00be 0xc00d80390a9e 0x9e3d58026805b) (w 0x16cc01385d502d9 0xfc4096888f0f56 0x8c016884504be 0xc01c801b1d2a)) (q (w 0x1a74017401b800a 0x35a46fd83110047 0x6c3f440278006 0x1a8426981008037) (w 0x6c00280030172 0x1405c402d9092 0x34ac42840378006 0xb6016884f0072)))) (q (q (q (w 0x17c0178a890191 0xb4422403b8006 0x8f40ad86d6805b 0x18340d2833f1816) (w 0x14001884b0d2e 0x1ffc06685b51066 0x9c14f8121168e 0x1c7c2b9817f0232)) (q (w 0xc27c8d2b0202 0xe400d884f108e 0x1fa013c02d09f2 0x326c854403d8a06) (w 0x138414a84968087 0x14fc3248b5f1662 0x4042b9819b0086 0x211c38f847b007a))) (q (q (w 0x13e4013813f109e 0xb401c801b0232 0x14049401b908a 0x3d0c03240278006) (w 0xd7c1ca86870d16 0x378425984af1e12 0x3f429081d1051e 0x214c00186db165a)) (q (w 0x2124423802d8096 0x144258833001e 0x21440a887e8807b 0xf601c801b007a) (w 0x3c42382051091 0xc02788328093 0x21241028036809b 0x213201ec01b007a))))))) (q (q (q (q (q (q (w 0x49c1b78a1d225e 0x52c05187e90106 0x1ec002884b00be 0x211c02588530a42) (w 0xf401c800f1092 0x1c6c8a4404f8036 0xf416b804f10a2 0x24428404f8072)) (q (w 0x211c0e388508013 0xf402780490012 0x26427801b0072 0x50459885650169) (w 0x3a5409380951eee 0x82a01ec71f00be 0x11d413c8be90faa 0x3bfc0e781f1045a))) (q (q (w 0xfc434986c50a2a 0x190c5dc8c590e22 0xc2f0871f00be 0x1a4c1ae80a08093) (w 0x13e3218d170e22 0x14fc2578487129d 0x44d4426804f0a2a 0x3a54096818501fa)) (q (w 0xc41980390e3e 0x145402740518002 0x1443f4404f9bc2 0x14401e87e880a3) (w 0xf6004801b0072 0x1ffc64d802107e1 0x3ddc08c85e114ea 0x20ca010c0031772)))) (q (q (q (w 0x1c7c010835d009e 0x78c08c8019053e 0x64033829f024a 0xc02683c30232) (w 0x4641e18019108e 0xf4004801b0072 0x4043df884c8033 0x8600280011096)) (q (w 0x5fc28180970239 0x2c4409287ff0fa6 0x24f41b780eb03c6 0x3c42380210092) (w 0xb5c03381190786 0x4fc4288003027e 0x6c01e80190072 0x17d435240098012))) (q (q (w 0xc00280410e3a 0x39fc49e80348033 0x2540178141003a 0x3dc0938159008a) (w 0x213a00dc00300be 0x49c01240098012 0x60a00ec00300be 0x1400080218172)) (q (w 0x11c01840258006 0x214c2ff88491802 0xe400788470096 0x2144419884b0012) (w 0x35a017c0050006 0x1b5c140827d0d6a 0x1144274899f0b7a 0x12c42985ff005e))))) (q (q (q (q (w 0x211c42580091092 0xc4288039001e 0x12c4298275000a 0x214401c800f108e) (w 0x17dc051402f9092 0xc6002884b0012 0x211c0258853005e 0xbe4288039001e)) (q (w 0x211c424802d1095 0xbc01c8851001e 0xc4419402d800a 0x211c0258853005a) (w 0xb64288039001e 0x7e01c801f0fd1 0x2fc45d985f32185 0x14001865d0b46))) (q (q (w 0x1e7422e8664805f 0x9f4142817d1e4e 0xc600180010bfe 0x81c16e81a102f1) (w 0x329c79381d104c2 0xcfc20c802f0062 0x10540218ddd0662 0x1ffc005854f1d2a)) (q (w 0x17fc0168845003e 0x12c429884b0012 0x214401c800f108e 0x7e00280010006) (w 0x10547ff8331004d 0x243ff85030fd2 0x390402c80051096 0x12c429801f0786)))) (q (q (q (w 0xe40078847005a 0xc42588510012 0x1fa200fc0050002 0xb400f88330036) (w 0x3c423804b10a6 0x92007c03910a2 0x3a00dc00f0202 0xc00280010042)) (q (w 0x19b42a58eea803f 0x4a010c5ff20b6 0x82009c00300c2 0x60400680751f8e) (w 0x3c400985ff0016 0x3c2405b40138006 0x3c46278b470242 0x960c385210006))) (q (q (w 0x3a014c0290005 0x7c00d884909a2 0x408080e08037 0x37ec0118d68803f) (w 0xc42283110ffe 0x8e007801b0232 0x6c2a780131065 0x1c00f8009001e)) (q (w 0x342009c0230022 0x3c476f8bcd007e 0x153c08c88330622 0x3c0098067000e) (w 0x2400d80110bfe 0x19c0f18003003e 0xc00780070026 0x2c4401587d28027)))))) (q (q (q (q (w 0xc15c8ddd01d6 0x3340299088803f 0x2c440f1802101a6 0x2c075800d1ffa) (w 0x7c3ff80030bfe 0x24007884b108a 0x6c2a780ef002e 0x2e0008005000e)) (q (w 0x3600380eb001d 0x20c42683931285 0x37c0138af90962 0x494091817f179a) (w 0x17fc3ff8503001a 0x17ec03380110072 0x3c005865d0786 0x4c25380170012))) (q (q (w 0x1400180070036 0x3c0aa800a801b 0x21440018007001a 0x24400a85f4800f) (w 0x197442a88470fd2 0x1400380410012 0x62005c0010006 0x211c01b88491046)) (q (w 0x1c004865d10aa 0x23f2005c0010016 0x1a8409780cb0066 0x10442680091096) (w 0x360028001000e 0xa007c0250015 0xa442940119de6 0x3c00885151a5e)))) (q (q (w 0x20cc00687e901e2 0x2124020884d10aa 0xc00580070012 0x742fa400d8002) (w 0x104004865d0122 0xc002800701b2 0x2c253803a8007 0x3400180070252)) (w 0x62001c00110aa 0x2154001812d018e 0x400380090cba 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h52 h58 h59 h64 h74 h79 h96 h106 h108 h122 h123 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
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
  have u15 := (R (R (R Z3966 u32 32) u79 79) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2742961 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3949,(R u1 Z3 1),(R u1 Z3 1)⟩,Z992,(R Z1931 u166 166),Z2765⟩,⟨⟨Z182,Z4145,Z182,Z182⟩,Z1195,Z2057,Z2910⟩,⟨Z541,Z1430,(R u106 Z2367 106),Z3239⟩,⟨(R u15 Z778 15),Z1750,(R u121 Z2516 121),Z3639⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4027,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1046 21),(R u37 Z1969 37),Z2796⟩,⟨Z333,(R Z1234 u96 96),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),Z3052⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u85 Z1475 85),(R u15 Z2389 15),Z3301⟩,⟨Z883,Z1785,(R Z2593 u122 122),Z3742⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4063,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1104 85),Z2009,(R Z2832 u53 53)⟩,⟨(R u1 Z420 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2222 u123 123),(R u121 Z3138 121)⟩,⟨Z650,(R Z1521 u32 32),Z2420,Z3328⟩,⟨Z925,(R Z1817 u97 97),(R Z2641 u123 123),Z3825⟩⟩,⟨⟨⟨Z158,Z4111,Z158,Z158⟩,(R u21 Z1144 21),Z2035,Z2869⟩,⟨(R u15 Z513 15),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2329,Z3200⟩,⟨Z700,Z1566,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3522⟩,⟨(R Z959 u17 17),(R Z1868 u108 108),Z2685,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3954,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1935 101),Z2769⟩,⟨⟨Z187,Z4151,Z187,Z187⟩,(R Z1206 u32 32),(R u57 Z2076 57),(R u57 Z2925 57)⟩,⟨Z548,Z1440,Z2371,Z3251⟩,⟨(R u15 Z786 15),Z1754,Z2560,Z3649⟩⟩,⟨⟨⟨Z88,Z4034,Z88,Z88⟩,(R u85 Z1062 85),(R u37 Z1974 37),(R Z2803 u117 117)⟩,⟨Z373,(R u57 Z1245 57),Z2183,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨Z596,(R u85 Z1488 85),Z2394,(R Z3313 u96 96)⟩,⟨Z898,Z1796,Z2613,Z3765⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4070 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1109 85),Z2019,Z2840⟩,⟨(R u65 Z447 65),Z1316,(R u37 Z2284 37),(R Z3155 u117 117)⟩,⟨(R (R Z670 u69 69) u79 79),Z1532,(R Z2432 u79 79),Z3417⟩,⟨(R Z930 u81 81),Z1831,(R Z2646 u123 123),Z3895⟩⟩,⟨⟨⟨Z162,Z4125,Z162,Z162⟩,(R u85 Z1158 85),Z2045,(R (R Z2882 u52 52) u184 184)⟩,⟨(R u15 Z518 15),Z1375,Z2343,(R Z3207 u122 122)⟩,⟨(R Z718 u74 74),(R u15 Z1572 15),Z2471,Z3546⟩,⟨Z969,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2689,(R (R Z3925 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3960,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1023,(R u101 Z1939 101),(R Z2777 u53 53)⟩,⟨⟨Z264,Z4163,Z264,Z264⟩,Z1220,(R u121 (R u106 Z2096 106) 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z560 u79 79),(R Z1445 u96 96),Z2375,(R Z3262 u123 123)⟩,⟨Z795,(R Z1761 u97 97),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3665⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4043,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1077 21),(R u101 Z1987 101),Z2812⟩,⟨Z402,(R u121 Z1268 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3106 57)⟩,⟨(R (R Z613 u74 74) u108 108),Z1500,(R u15 Z2400 15),Z3317⟩,⟨Z903,Z1800,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3810⟩⟩,⟨⟨⟨Z148,(R (R Z4076 u32 32) u96 96),Z148,Z148⟩,Z1129,Z2025,Z2850⟩,⟨Z465,(R (R Z1338 u74 74) u122 122),(R u101 Z2307 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z678,Z1544,Z2437,Z3498⟩,⟨Z941,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2677,Z3902⟩⟩,⟨⟨⟨Z174,Z4132,Z174,Z174⟩,(R u85 Z1168 85),Z2049,Z2893⟩,⟨Z522,(R Z1391 u123 123),(R Z2351 u42 42),Z3225⟩,⟨(R Z723 u74 74),(R (R Z1600 u79 79) u96 96),(R Z2483 u108 108),Z3601⟩,⟨Z980,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2693,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4022,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1039,Z1958,Z2792⟩,⟨⟨Z288,Z4167,Z288,Z288⟩,(R Z1229 u96 96),(R u121 Z2109 121),(R u121 Z2942 121)⟩,⟨Z565,(R u21 Z1452 21),Z2385,Z3293⟩,⟨Z821,Z1773,(R Z2588 u122 122),Z3689⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4056,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1083 21),(R u101 Z1997 101),Z2823⟩,⟨Z406,(R Z1282 u81 81),(R (R Z2217 u108 108) u123 123),(R u57 Z3118 57)⟩,⟨(R (R Z617 u74 74) u108 108),Z1517,Z2411,Z3322⟩,⟨Z920,Z1810,Z2630,Z3821⟩⟩,⟨⟨⟨Z154,Z4105,Z154,Z154⟩,(R u21 Z1140 21),Z2030,(R Z2855 u117 117)⟩,⟨Z476,Z1355,(R u101 Z2317 101),Z3187⟩,⟨Z687,(R Z1548 u96 96),(R (R Z2457 u44 44) u176 176),Z3506⟩,⟨Z946,Z1860,Z2681,Z3909⟩⟩,⟨⟨⟨Z178,Z4138,Z178,Z178⟩,Z1182,Z2053,Z2906⟩,⟨(R u15 Z529 15),Z1423,Z2359,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z736 15),Z1728,(R Z2487 u108 108),Z3613⟩,⟨(R Z984 u81 81),(R u37 Z1908 37),Z2698,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3951,(R u1 Z9 1),(R u1 Z9 1)⟩,Z995,(R u101 Z1932 101),Z2766⟩,⟨⟨Z183,Z4146,Z183,Z183⟩,Z1198,Z2058,Z2911⟩,⟨Z542,Z1434,(R u106 Z2368 106),Z3245⟩,⟨(R u15 Z781 15),Z1751,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4030,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1050 21),(R u37 Z1970 37),Z2797⟩,⟨(R (R Z347 u69 69) u79 79),Z1235,(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3096⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u85 Z1478 85),Z2390,Z3302⟩,⟨Z894,(R Z1787 u33 33),Z2594,Z3746⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4064,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1106 85),Z2011,Z2837⟩,⟨(R Z429 u137 137),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2276,(R u121 Z3143 121)⟩,⟨Z651,(R Z1522 u32 32),Z2425,Z3351⟩,⟨Z927,Z1818,(R Z2642 u123 123),Z3854⟩⟩,⟨⟨⟨Z159,Z4112,Z159,Z159⟩,(R Z1154 u151 151),Z2042,Z2875⟩,⟨Z515,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2332,Z3204⟩,⟨Z707,(R u15 Z1569 15),Z2464,Z3524⟩,⟨(R Z962 u17 17),(R Z1869 u108 108),Z2686,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3957,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1936 101),Z2770⟩,⟨⟨Z188,Z4152,Z188,Z188⟩,Z1214,(R u57 Z2080 57),(R u57 Z2926 57)⟩,⟨Z554,(R Z1441 u96 96),(R u106 Z2372 106),(R Z3258 u123 123)⟩,⟨Z788,(R u106 Z1755 106),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4035 u32 32) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1066 85),(R Z1983 u167 167),(R Z2804 u117 117)⟩,⟨Z396,(R u57 Z1248 57),Z2185,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨Z597,(R u85 Z1490 85),(R u15 Z2395 15),(R Z3314 u96 96)⟩,⟨Z899,Z1797,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3767⟩⟩,⟨⟨⟨Z139,(R (R Z4071 u32 32) u96 96),Z139,Z139⟩,(R u85 Z1110 85),Z2022,Z2841⟩,⟨(R Z455 u74 74),Z1325,(R u37 Z2287 37),Z3158⟩,⟨Z671,Z1533,(R Z2433 u79 79),Z3488⟩,⟨(R Z932 u81 81),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2674,Z3896⟩⟩,⟨⟨⟨Z164,Z4126,Z164,Z164⟩,(R u85 Z1159 85),Z2046,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u15 Z519 15),Z1384,Z2344,(R Z3209 u122 122)⟩,⟨(R Z719 u74 74),(R u15 Z1573 15),Z2476,Z3551⟩,⟨Z970,(R u101 Z1889 101),Z2690,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4017,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1036,(R u101 Z1940 101),(R Z2778 u53 53)⟩,⟨⟨Z284,Z4164,Z284,Z284⟩,Z1221,(R u121 (R u106 Z2100 106) 121),(R u121 Z2939 121)⟩,⟨(R Z561 u79 79),(R Z1446 u96 96),Z2379,(R Z3263 u123 123)⟩,⟨Z814,Z1765,Z2579,Z3666⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4050 u32 32) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1078 21),(R u101 Z1988 101),Z2813⟩,⟨Z403,(R u121 Z1271 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3111 57)⟩,⟨(R (R Z614 u74 74) u108 108),Z1506,(R u15 Z2401 15),Z3318⟩,⟨(R Z904 u17 17),Z1801,Z2623,Z3811⟩⟩,⟨⟨⟨Z149,(R (R Z4077 u32 32) u96 96),Z149,Z149⟩,(R u21 Z1130 21),Z2026,Z2851⟩,⟨Z470,(R (R Z1339 u74 74) u122 122),(R u101 Z2310 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z682,Z1545,Z2444,Z3500⟩,⟨Z943,Z1845,Z2678,(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨Z175,Z4133,Z175,Z175⟩,(R u85 Z1170 85),Z2050,Z2896⟩,⟨(R u15 Z524 15),(R Z1392 u123 123),(R Z2354 u42 42),Z3226⟩,⟨(R u15 Z730 15),(R (R Z1603 u79 79) u96 96),(R Z2484 u108 108),Z3602⟩,⟨Z981,Z1905,Z2695,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4024,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1040,(R u37 Z1959 37),Z2793⟩,⟨Z291,(R Z1230 u96 96),(R u106 Z2148 106),(R u121 Z2943 121)⟩,⟨Z566,(R u21 Z1456 21),(R u15 Z2386 15),Z3295⟩,⟨(R (R Z824 u79 79) u96 96),Z1774,(R Z2589 u122 122),Z3690⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4057,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1085 21),(R u101 Z1998 101),Z2824⟩,⟨(R u1 Z408 1),Z1288,(R (R Z2219 u108 108) u123 123),(R u57 Z3124 57)⟩,⟨(R u15 Z619 15),Z1518,Z2413,Z3323⟩,⟨Z922,Z1811,Z2633,Z3822⟩⟩,⟨⟨⟨Z155,Z4106,Z155,Z155⟩,(R u21 Z1141 21),Z2031,(R Z2856 u117 117)⟩,⟨(R Z481 u42 42),Z1358,(R u101 Z2320 101),Z3192⟩,⟨Z689,(R Z1550 u96 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3517⟩,⟨Z954,(R Z1865 u108 108),Z2682,Z3910⟩⟩,⟨⟨⟨Z179,Z4139,Z179,Z179⟩,Z1188,Z2054,Z2907⟩,⟨(R u15 Z530 15),Z1424,(R u106 Z2361 106),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z743 15),(R (R Z1734 u33 33) u42 42),Z2488,Z3632⟩,⟨(R Z985 u81 81),(R u37 Z1910 37),Z2699,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3952,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1001,(R u101 Z1933 101),Z2767⟩,⟨⟨Z184,Z4147,Z184,Z184⟩,Z1201,Z2061,(R u57 Z2923 57)⟩,⟨Z546,Z1435,Z2369,Z3246⟩,⟨(R u15 Z782 15),(R u106 Z1752 106),Z2541,Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4031,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1971 37),Z2798⟩,⟨(R (R Z352 u69 69) u79 79),(R u57 Z1239 57),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u85 Z1481 85),(R u15 Z2391 15),Z3304⟩,⟨Z896,(R Z1788 u33 33),Z2606,Z3749⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4067 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1107 85),Z2016,Z2838⟩,⟨(R u65 Z443 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2278 37),(R u121 Z3144 121)⟩,⟨(R (R Z665 u69 69) u79 79),(R Z1523 u32 32),(R Z2430 u79 79),Z3352⟩,⟨Z928,Z1822,(R Z2644 u123 123),Z3866⟩⟩,⟨⟨⟨Z160,Z4113,Z160,Z160⟩,(R u85 Z1156 85),Z2043,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z516,Z1369,Z2333,(R Z3205 u122 122)⟩,⟨Z713,(R u15 Z1570 15),Z2465,Z3525⟩,⟨Z967,(R Z1870 u108 108),Z2687,Z3918⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3958,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1937 101),Z2771⟩,⟨⟨Z191,Z4153,Z191,Z191⟩,Z1215,(R (R Z2086 u33 33) u42 42),(R u57 Z2927 57)⟩,⟨Z558,(R Z1442 u96 96),(R u106 Z2373 106),(R Z3259 u123 123)⟩,⟨Z790,(R u106 Z1756 106),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3661⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4038,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1985 101),Z2806⟩,⟨Z400,(R u57 Z1251 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3104 u108 108) u122 122)⟩,⟨Z599,(R u85 Z1493 85),(R u15 Z2398 15),(R Z3315 u96 96)⟩,⟨Z900,Z1798,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3773⟩⟩,⟨⟨⟨Z141,(R (R Z4072 u32 32) u96 96),Z141,Z141⟩,(R u85 Z1111 85),Z2023,Z2842⟩,⟨Z460,(R Z1336 u122 122),(R Z2299 u173 173),Z3166⟩,⟨Z672,Z1536,(R Z2434 u79 79),Z3491⟩,⟨(R Z934 u81 81),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2675,Z3900⟩⟩,⟨⟨⟨Z172,Z4129,Z172,Z172⟩,(R u85 Z1166 85),Z2047,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z520,(R Z1389 u123 123),Z2345,(R Z3210 u122 122)⟩,⟨(R Z720 u74 74),Z1592,Z2477,Z3598⟩,⟨Z971,(R u101 Z1891 101),Z2691,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4018,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1037,(R u101 Z1941 101),Z2790⟩,⟨⟨Z285,Z4165,Z285,Z285⟩,Z1224,(R u121 Z2102 121),(R u121 Z2940 121)⟩,⟨(R Z563 u79 79),Z1447,Z2382,Z3291⟩,⟨Z816,Z1770,Z2583,Z3668⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4053,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1080 21),(R u101 Z1995 101),Z2814⟩,⟨Z404,(R u121 Z1274 121),Z2211,(R u57 Z3112 57)⟩,⟨(R (R Z615 u74 74) u108 108),Z1507,(R u15 Z2402 15),Z3319⟩,⟨(R Z906 u17 17),Z1808,Z2626,Z3816⟩⟩,⟨⟨⟨Z150,(R (R Z4078 u32 32) u96 96),Z150,Z150⟩,(R u21 Z1131 21),Z2028,Z2852⟩,⟨Z471,(R (R Z1340 u74 74) u122 122),(R u101 Z2311 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z683,Z1546,Z2450,Z3501⟩,⟨Z944,Z1847,Z2679,Z3906⟩⟩,⟨⟨⟨Z176,Z4134,Z176,Z176⟩,(R u85 Z1171 85),Z2051,Z2898⟩,⟨(R u15 Z525 15),(R Z1393 u123 123),(R u106 Z2356 106),Z3227⟩,⟨(R u15 Z731 15),Z1712,Z2485,Z3603⟩,⟨Z982,(R u37 Z1906 37),Z2696,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4025,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1041,(R u37 Z1960 37),Z2794⟩,⟨(R Z296 u69 69),(R Z1232 u96 96),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z2944 121)⟩,⟨Z567,(R u21 Z1462 21),Z2387,Z3296⟩,⟨(R (R Z826 u79 79) u96 96),Z1775,(R Z2591 u122 122),Z3694⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4058,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1102 u150 150),(R u101 Z1999 101),(R Z2829 u53 53)⟩,⟨(R u1 Z414 1),Z1296,(R (R Z2220 u108 108) u123 123),(R u121 Z3132 121)⟩,⟨(R u15 Z621 15),Z1519,Z2414,Z3325⟩,⟨Z923,(R Z1813 u97 97),Z2636,Z3823⟩⟩,⟨⟨⟨Z156,Z4107,Z156,Z156⟩,(R u21 Z1142 21),Z2033,Z2859⟩,⟨(R Z484 u42 42),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2322 101),Z3193⟩,⟨Z690,Z1553,(R (R Z2459 u64 64) u176 176),Z3519⟩,⟨Z956,(R Z1866 u108 108),Z2683,Z3911⟩⟩,⟨⟨⟨Z180,Z4140,Z180,Z180⟩,Z1189,Z2055,Z2908⟩,⟨(R u15 Z531 15),Z1428,(R u106 Z2362 106),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R u15 Z747 15) u143 143),(R (R Z1737 u33 33) u42 42),(R u57 Z2490 57),Z3633⟩,⟨Z989,(R u37 Z1911 37),Z2753,Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3953,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1934 101),Z2768⟩,⟨⟨Z185,Z4150,Z185,Z185⟩,(R Z1203 u32 32),Z2064,(R u57 Z2924 57)⟩,⟨Z547,Z1436,Z2370,Z3247⟩,⟨(R u15 Z784 15),(R u106 Z1753 106),Z2548,Z3645⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4033,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1060 85),(R u37 Z1972 37),(R Z2802 u117 117)⟩,⟨Z353,(R u57 Z1242 57),Z2170,(R (R Z3100 u122 122) u123 123)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u85 Z1482 85),(R u15 Z2392 15),Z3307⟩,⟨Z897,(R Z1791 u33 33),Z2610,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4069 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1108 85),Z2017,Z2839⟩,⟨(R u65 Z446 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2281 37),(R u121 Z3150 121)⟩,⟨(R (R Z668 u69 69) u79 79),(R Z1524 u32 32),(R Z2431 u79 79),Z3412⟩,⟨Z929,Z1825,(R Z2645 u123 123),Z3868⟩⟩,⟨⟨⟨Z161,Z4124,Z161,Z161⟩,(R u85 Z1157 85),Z2044,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u15 Z517 15),Z1373,Z2339,(R Z3206 u122 122)⟩,⟨Z717,Z1571,Z2469,Z3545⟩,⟨Z968,(R u37 Z1875 37),Z2688,Z3924⟩⟩⟩,⟨⟨⟨⟨Z35,Z3959,Z35,Z35⟩,Z1020,(R u101 Z1938 101),(R Z2776 u53 53)⟩,⟨⟨Z262,Z4162,Z262,Z262⟩,Z1218,(R u121 (R u106 Z2093 106) 121),(R u57 Z2928 57)⟩,⟨(R Z559 u79 79),(R Z1443 u96 96),(R u106 Z2374 106),(R Z3260 u123 123)⟩,⟨Z792,(R u106 Z1758 106),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3663⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4041,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1076,(R u101 Z1986 101),Z2811⟩,⟨Z401,(R u121 Z1265 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3105⟩,⟨(R Z612 u74 74),Z1496,Z2399,(R Z3316 u96 96)⟩,⟨Z901,Z1799,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3774⟩⟩,⟨⟨⟨Z146,(R (R Z4075 u32 32) u96 96),Z146,Z146⟩,(R u85 Z1112 85),Z2024,Z2849⟩,⟨Z462,(R (R Z1337 u74 74) u122 122),(R u101 Z2304 101),Z3178⟩,⟨Z674,Z1543,Z2435,Z3495⟩,⟨Z936,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2676,Z3901⟩⟩,⟨⟨⟨Z173,Z4131,Z173,Z173⟩,(R u85 Z1167 85),Z2048,Z2887⟩,⟨Z521,(R Z1390 u123 123),Z2349,Z3211⟩,⟨(R Z722 u74 74),Z1597,(R Z2482 u108 108),Z3599⟩,⟨Z972,(R u101 Z1895 101),Z2692,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4019 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1038,Z1957,Z2791⟩,⟨⟨Z287,Z4166,Z287,Z287⟩,Z1227,(R u121 Z2106 121),(R u121 Z2941 121)⟩,⟨(R Z564 u79 79),(R u21 Z1449 21),Z2383,Z3292⟩,⟨Z818,Z1771,Z2586,Z3670⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4055,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1081 21),(R u101 Z1996 101),Z2815⟩,⟨Z405,(R u121 Z1277 121),Z2214,(R u57 Z3117 57)⟩,⟨(R Z616 u108 108),Z1510,Z2409,Z3321⟩,⟨(R Z908 u17 17),Z1809,Z2627,Z3820⟩⟩,⟨⟨⟨Z151,Z4104,Z151,Z151⟩,(R u21 Z1133 21),Z2029,(R Z2853 u117 117)⟩,⟨Z473,Z1341,(R u101 Z2316 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z684,(R Z1547 u96 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3505⟩,⟨Z945,Z1851,Z2680,Z3908⟩⟩,⟨⟨⟨Z177,Z4137,Z177,Z177⟩,Z1180,Z2052,Z2903⟩,⟨Z528,Z1422,Z2358,Z3231⟩,⟨(R u15 Z734 15),Z1724,(R Z2486 u108 108),Z3604⟩,⟨(R Z983 u81 81),(R u37 Z1907 37),Z2697,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4026,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1044 21),(R u37 Z1961 37),Z2795⟩,⟨(R Z298 u69 69),(R Z1233 u96 96),(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z576,(R Z1470 u157 157),Z2388,Z3298⟩,⟨(R (R Z827 u79 79) u96 96),Z1782,(R Z2592 u122 122),Z3703⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4061,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1103 85),(R u101 Z2000 101),(R Z2830 u53 53)⟩,⟨(R u1 Z415 1),Z1305,(R (R Z2221 u108 108) u123 123),(R u121 Z3137 121)⟩,⟨(R u15 Z622 15),Z1520,Z2416,Z3327⟩,⟨Z924,(R Z1814 u97 97),Z2639,Z3824⟩⟩,⟨⟨⟨Z157,Z4110,Z157,Z157⟩,(R u21 Z1143 21),Z2034,Z2862⟩,⟨Z512,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2325,Z3198⟩,⟨(R Z692 u142 142),(R u15 Z1565 15),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3521⟩,⟨(R Z957 u17 17),Z1867,Z2684,Z3915⟩⟩,⟨⟨⟨Z181,Z4144,Z181,Z181⟩,Z1192,Z2056,Z2909⟩,⟨Z532,Z1429,(R u106 Z2366 106),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z777,(R u106 Z1749 106),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3635⟩,⟨Z990,(R u37 Z1913 37),Z2764,(R (R Z3946 u32 32) u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
