import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2753257 : Store4 := (node (node (node (node (node (lf 57349) (lf 1044931881915941000) (lf 5839167571) (lf 16846119099)) (node (lf 918828891648401540) (lf 3959857203) (lf 53332555767885) (lf 3244331)) (node (lf 1253401) (lf 69823350956087) (lf 1013431976714764496) (lf 136349106503696)) (node (lf 1351717) (lf 5436399625) (lf 1639378441399271468) (lf 123157516910646))) (node (node (lf 11074117765) (lf 15906250925) (lf 6174711876) (lf 140204578824383)) (node (lf 1204243) (lf 12148056213) (lf 139103053766869) (lf 3326271)) (node (lf 7969714099905612644488) (lf 864796144299327662) (lf 130307766132901) (lf 139648178307096)) (node (lf 125905692565637) (lf 6241787981) (lf 1648386740299874350) (lf 125358553464916))) (node (node (lf 13355835527) (lf 11745419407) (lf 999917878962176150) (lf 3318163)) (node (lf 99516339658901) (lf 549473243359494170) (lf 53332690034775) (lf 3277149)) (node (lf 14832345243) (lf 5167947781) (lf 131407277777095) (lf 1490998)) (node (lf 10847144912193109417990) (lf 6376005711) (lf 129757943038128) (lf 126459138850916))) (node (node (lf 79790579942186610048679940) (lf 106114751783081) (lf 1117015867454554264) (lf 3178785)) (node (lf 47832446984211) (lf 16980123829) (lf 140202699579599) (lf 3285391)) (node (lf 53330676293649) (lf 6912925767) (lf 66527500738601) (lf 126455112319016)) (node (lf 468400752277372964) (lf 16040714383) (lf 16712007896) (lf 468400752277372964)))) (node (node (node (lf 1106053) (lf 163831125229612) (lf 5839151123) (lf 8389607516)) (node (lf 113811198697607) (lf 11289668611578937106450) (lf 53332555702301) (lf 3178801)) (node (lf 17593863946248) (lf 11732417495893935570990) (lf 1013430876934635680) (lf 1245208)) (node (lf 55528894308389) (lf 57179302821896) (lf 16980484301) (lf 138550679928886))) (node (node (lf 13221798021) (lf 1433647) (lf 972894631594852500) (lf 140204511707326)) (node (lf 10134659219) (lf 34638307581975) (lf 139103322218709) (lf 3293509)) (node (lf 972865490711117960) (lf 35738356162593) (lf 1062977070778040484) (lf 100066027552796)) (node (lf 1026919682631049348) (lf 7315628109) (lf 17114718415) (lf 139652204838996))) (node (node (lf 7305658333200028598407) (lf 16040452239) (lf 123709622509781) (lf 3178765)) (node (lf 117110136316053) (lf 2056379) (lf 69825498701903) (lf 3318163)) (node (lf 10537312397) (lf 55531042086981) (lf 1071984270166999206) (lf 1835104)) (node (lf 100616656707719) (lf 5302181903) (lf 811091) (lf 136354877866086))) (node (node (lf 84122371432581) (lf 12953460911) (lf 6376087635) (lf 3326241)) (node (lf 10256777044238889312262) (lf 12148121757) (lf 1843297) (lf 3187075)) (node (lf 88521223381137) (lf 56630687883271) (lf 128108608659625) (lf 105565196386356)) (node (lf 468400752277356552) (lf 53331750395921) (lf 16712007896) (lf 468400752277356552)))) (node (node (node (lf 872488965) (lf 12483674284) (lf 14698602707) (lf 2089087)) (node (lf 44533509529617) (lf 12550856883) (lf 68725718556701) (lf 3309873)) (node (lf 88520954929289) (lf 11732696719070832541742) (lf 15504023779) (lf 105563317338136)) (node (lf 10773348923201055662084) (lf 745551) (lf 139104127590573) (lf 123158187999296))) (node (node (lf 4764803079) (lf 4228243495) (lf 52232641470487) (lf 3162371)) (node (lf 7748434236364146507923) (lf 34088551759894) (lf 139103322218653) (lf 3195211)) (node (lf 120407060603027) (lf 4362469408) (lf 1892455) (lf 123155772080156)) (node (lf 56628003282983) (lf 14832738501) (lf 140203773452463) (lf 136353804124246))) (node (node (lf 2751537159) (lf 26941189333009) (lf 123709622509721) (lf 3277079)) (node (lf 6641530511650192507012) (lf 12953542837) (lf 12913288357932669026382) (lf 3342691)) (node (lf 35736342732825) (lf 117111747289221) (lf 1908841) (lf 2064508)) (node (lf 127005875298439) (lf 14027448519) (lf 2056419) (lf 139654620758136))) (node (node (lf 684626317392527492) (lf 106114751766673) (lf 9224371956933029675162) (lf 3309861)) (node (lf 100615582834823) (lf 864793395117523100) (lf 53332555735073) (lf 1179664)) (node (lf 123705863938193) (lf 127008023044231) (lf 15638241449) (lf 125356405981236)) (node (lf 97318121808009) (lf 123709085573265) (lf 8389615675) (lf 97318121808009)))) (node (node (node (lf 9463472261) (lf 3020201997) (lf 51132995625029) (lf 69827176546366)) (node (lf 7674638247921714299016) (lf 3557179428) (lf 105181121517887267174711324) (lf 3162431)) (node (lf 119307817394325) (lf 140200686117047) (lf 486445941139456068) (lf 125354526933016)) (node (lf 99517145063557) (lf 1794255) (lf 69826438291535) (lf 138551351017536))) (node (node (lf 9597689991) (lf 11879702695) (lf 47834259308566) (lf 3227907)) (node (lf 99516339626131) (lf 100617260679318) (lf 139103053652125) (lf 3342667)) (node (lf 119859250946194) (lf 106115624206496) (lf 495453140528414790) (lf 138548935098396)) (node (lf 56628540203047) (lf 14832738445) (lf 130857723297968) (lf 126458870415456))) (node (node (lf 22541666230281) (lf 35737416605713) (lf 136903762026649) (lf 3244315)) (node (lf 47830433718291) (lf 16980074677) (lf 123710025162959) (lf 3309933)) (node (lf 53330676293661) (lf 125358017388676) (lf 8121032807) (lf 105564391079976)) (node (lf 1384489) (lf 14966972615) (lf 1859763) (lf 1384489))) (node (node (lf 9887797121271134789636) (lf 11879653521) (lf 53332555816989) (lf 3309863)) (node (lf 118209782145159) (lf 1564735) (lf 53332488618016) (lf 116557896908816)) (node (lf 123708011454617) (lf 5436399685) (lf 1941613) (lf 139650057355316)) (node (lf 1044931881915957412) (lf 14027432081) (lf 16980599003) (lf 1044931881915957412))))) (node (node (node (node (lf 155653) (lf 385069) (lf 6107603027) (lf 2072701)) (node (lf 918828892453732493) (lf 3557187603) (lf 68725987057749) (lf 3260715)) (node (lf 17593863946248) (lf 69823350956079) (lf 1013431976714764448) (lf 138548129792016)) (node (lf 29140078370853) (lf 7047094341) (lf 16980484325) (lf 125356540198966))) (node (node (lf 13221601413) (lf 1417381) (lf 121510599237829) (lf 140204578693311)) (node (lf 1812127763) (lf 99517749035156) (lf 121510733455517) (lf 3350935)) (node (lf 972865490711134356) (lf 1144019871287689390) (lf 128108474179749) (lf 1277980)) (node (lf 125906229436549) (lf 7315529805) (lf 17114718439) (lf 126458065109076))) (node (node (lf 11208417415) (lf 16040452263) (lf 972895731106496662) (lf 3326211)) (node (lf 117108525703317) (lf 1564859) (lf 69825498701915) (lf 3342685)) (node (lf 10805813397) (lf 6778691653) (lf 131407277777063) (lf 1572928)) (node (lf 100617059377319) (lf 7449747535) (lf 1007715) (lf 136354743648356))) (node (node (lf 84122371432583) (lf 97318524493969) (lf 1794139) (lf 3211553)) (node (lf 47832446984199) (lf 12953428125) (lf 1008928926708973774) (lf 3309935)) (node (lf 10625612834976674545680) (lf 5839052807) (lf 7047258153) (lf 138549740404776)) (node (lf 3837138962656239321096) (lf 1712209) (lf 2040040) (lf 3837138962656239321096)))) (node (node (node (lf 1204357) (lf 1433773) (lf 14430150867) (lf 8389492828)) (node (lf 113261375774854) (lf 12282405043) (lf 68725987057693) (lf 3211569)) (node (lf 2147688456) (lf 11732696719620923932726) (lf 1859683) (lf 92369177608216)) (node (lf 55528088969221) (lf 57179973926920) (lf 16980484269) (lf 139650191573046))) (node (node (lf 7231862348606289805445) (lf 3288719399) (lf 990909030104334484) (lf 140204511576254)) (node (lf 10403111059) (lf 34088551858214) (lf 123709890928797) (lf 3342661)) (node (lf 1270064574820999186) (lf 4362584112) (lf 1044961022799544484) (lf 105563585773596)) (node (lf 1368103) (lf 14027432133) (lf 17114718383) (lf 123159664394326))) (node (node (lf 1122313) (lf 8781505959783715618958) (lf 136903762043093) (lf 3244301)) (node (lf 99516339626117) (lf 12819325083) (lf 69825364451415) (lf 3162467)) (node (lf 8117288054694580748428) (lf 55531042021381) (lf 1044962122311188646) (lf 1867876)) (node (lf 127005875314855) (lf 7449862223) (lf 811059) (lf 138553901154406))) (node (node (lf 92918464454789) (lf 11879702673) (lf 14967087323) (lf 3178789)) (node (lf 10256777044238822162438) (lf 16980025517) (lf 53332690051153) (lf 3219847)) (node (lf 106113677893785) (lf 12027736550504854511622) (lf 16712016103) (lf 116560312827956)) (node (lf 97318121824421) (lf 6510223377) (lf 2056315) (lf 97318121824421)))) (node (node (node (lf 2483101701) (lf 1417261) (lf 14430134419) (lf 69827243532351)) (node (lf 2951695233922430500872) (lf 12282388627) (lf 68725718491165) (lf 3326257)) (node (lf 119307817394327) (lf 106115691405495) (lf 15436906723) (lf 116558433779736)) (node (lf 10773348927599370608644) (lf 181425459019852) (lf 130307497500845) (lf 125357211287616))) (node (node (lf 2617434119) (lf 3154436111) (lf 52232641372183) (lf 3187075)) (node (lf 86321931657363) (lf 105015642742935) (lf 139103053717709) (lf 3244363)) (node (lf 120409073868947) (lf 12953575585) (lf 61029808365607) (lf 125354795368476)) (node (lf 30239321546759) (lf 15906480325) (lf 1144045712428351662) (lf 138552827412566))) (node (node (lf 22541666164741) (lf 35737416622097) (lf 136903762043033) (lf 3293463)) (node (lf 7822122132367603810436) (lf 12953542813) (lf 12913288357382577635406) (lf 3178861)) (node (lf 53328528777241) (lf 125907840311429) (lf 66527500755045) (lf 2080894)) (node (lf 819750800968704134) (lf 14966989007) (lf 2056403) (lf 139654889193596))) (node (node (lf 756683911430455428) (lf 12953460909) (lf 1810525) (lf 3326245)) (node (lf 118207768879239) (lf 1135012671697354924) (lf 53332622934096) (lf 98965710602256)) (node (lf 123708011454621) (lf 126458200178887) (lf 136904835899561) (lf 126455917625396)) (node (lf 128104447385737) (lf 14027448465) (lf 8523833435) (lf 128104447385737)))) (node (node (node (lf 10000343173) (lf 7315234853) (lf 50583239802948) (lf 69827176415294)) (node (lf 7674638256168252850316) (lf 434226) (lf 123709890978005) (lf 3211583)) (node (lf 119307280490633) (lf 140200686117039) (lf 486445941139456036) (lf 126454038577176)) (node (lf 125906229469349) (lf 14631420108) (lf 69826438291503) (lf 139650862661696))) (node (node (lf 10134560903) (lf 12819243183) (lf 51682885550102) (lf 3252619)) (node (lf 117108525670547) (lf 104465886920854) (lf 9298167940976811278492) (lf 3211601)) (node (lf 1286173) (lf 1613893) (lf 495453140528414758) (lf 139648446742556)) (node (lf 56628540137479) (lf 8707854109071898083468) (lf 1071986469257216176) (lf 136354475212896))) (node (node (lf 1677860873) (lf 35737416572945) (lf 136904298930329) (lf 3277083)) (node (lf 30238247673863) (lf 16980074653) (lf 140202833862871) (lf 3342701)) (node (lf 35736342700049) (lf 1630279) (lf 66527500754985) (lf 117659019165736)) (node (lf 26940786663461) (lf 16040714439) (lf 1728691) (lf 26940786663461))) (node (node (lf 86321394720901) (lf 12953460881) (lf 68725718605909) (lf 3326247)) (node (lf 819738705199775878) (lf 35738356244535) (lf 123710025179297) (lf 117657408552976)) (node (lf 123708011454609) (lf 7047012421) (lf 68726792429645) (lf 105565330604086)) (node (lf 8560081976655523119240) (lf 15101206673) (lf 16980598971) (lf 8560081976655523119240))))) (node (node (node (node (lf 155655) (lf 483373) (lf 5704933395) (lf 68727664902236)) (node (lf 918828892453707908) (lf 3959873587) (lf 53332555767837) (lf 3309867)) (node (lf 2147688470) (lf 69823216705591) (lf 1013431976714698912) (lf 139647641436176)) (node (lf 55528357437477) (lf 5436383241) (lf 15906676941) (lf 126456051843126))) (node (node (lf 11074183301) (lf 1417357) (lf 990910679573217476) (lf 140203773386943)) (node (lf 3422740499) (lf 1499191) (lf 139103053766813) (lf 3178821)) (node (lf 972861642219094152) (lf 1144019321196298414) (lf 130307497435301) (lf 92369446043676)) (node (lf 810742502202318980) (lf 6241755205) (lf 16040911055) (lf 136353669906516))) (node (node (lf 13355901063) (lf 12819226767) (lf 999917878962077846) (lf 3350935)) (node (lf 99516071190661) (lf 1532083) (lf 53332690001999) (lf 3211615)) (node (lf 10805813389) (lf 5704818693) (lf 131407143297191) (lf 1736788)) (node (lf 96218610196615) (lf 6375989319) (lf 1007699) (lf 138553766936676))) (node (node (lf 92918464454791) (lf 11879702697) (lf 6376104027) (lf 3277089)) (node (lf 10256632912558071889926) (lf 16980123821) (lf 1144037465621479630) (lf 3342703)) (node (lf 10625756950164750401552) (lf 6912794631) (lf 8121032745) (lf 139649252048936)) (node (lf 468396903785332744) (lf 6510223439) (lf 2040024) (lf 468396903785332744)))) (node (node (node (lf 1204359) (lf 1532077) (lf 14698586323) (lf 16980484317)) (node (lf 1187857) (lf 12550840499) (lf 68725718556749) (lf 3244337)) (node (lf 88520954929301) (lf 11732696719620923932718) (lf 6913040483) (lf 98966247473176)) (node (lf 55528894341157) (lf 57179973910536) (lf 15906480301) (lf 116561118134336))) (node (node (lf 1105927) (lf 4228259887) (lf 990910679573102740) (lf 140203706269886)) (node (lf 14161207443) (lf 34088551858198) (lf 139103322218701) (lf 3211591)) (node (lf 1270064576834273307) (lf 4362584096) (lf 1062975421309026468) (lf 116558702215196)) (node (lf 30239724216359) (lf 14832771277) (lf 16040714415) (lf 125358687682646))) (node (node (lf 22541666164743) (lf 1450033) (lf 119311441764505) (lf 3211543)) (node (lf 117110136348821) (lf 16845889723) (lf 69825364418639) (lf 3228003)) (node (lf 1318945) (lf 11953940565911115702276) (lf 1071984270166769830) (lf 1884262)) (node (lf 127004935774343) (lf 7449731087) (lf 679987) (lf 139653412798566))) (node (node (lf 92919001325701) (lf 106114751766697) (lf 14832853147) (lf 3195173)) (node (lf 100615582834835) (lf 16980025501) (lf 53332690051105) (lf 83572547584016)) (node (lf 123705863938201) (lf 127008023109831) (lf 15638257833) (lf 117659824472116)) (node (lf 92919941079177) (lf 12396644407632502292496) (lf 8523849851) (lf 92919941079177)))) (node (node (node (lf 4630585349) (lf 3288703013) (lf 14698569875) (lf 69826438225983)) (node (lf 6493974569610265067656) (lf 12550824083) (lf 105180088500219139439820828) (lf 3227955)) (node (lf 119307280507017) (lf 140200686117051) (lf 1876069) (lf 117657945423896)) (node (lf 99517413531813) (lf 1695949) (lf 1135037413527748780) (lf 126456722931776))) (node (node (lf 4764917767) (lf 7449468967) (lf 51682885648454) (lf 3195139)) (node (lf 99516071190675) (lf 104465887019174) (lf 121510330736797) (lf 3260747)) (node (lf 102265051635858) (lf 106115691323553) (lf 56631493189671) (lf 126454307012636)) (node (lf 56628540153895) (lf 13758931085) (lf 16040730801) (lf 139652339056726))) (node (node (lf 1677795333) (lf 35737416605737) (lf 136904298930389) (lf 3326231)) (node (lf 1237015) (lf 16980123835) (lf 123710025195735) (lf 3195245)) (node (lf 35736342732817) (lf 125908377182341) (lf 7047274597) (lf 98967321215016)) (node (lf 1035923583082487942) (lf 16040730831) (lf 2056371) (lf 1035923583082487942))) (node (node (lf 756688309476966532) (lf 11879686289) (lf 53332555817045) (lf 3211559)) (node (lf 118209782161559) (lf 1135012671697289372) (lf 53332622934048) (lf 100065222246416)) (node (lf 106113677861009) (lf 117661570228358) (lf 16712016041) (lf 136351522422836)) (node (lf 128104984289417) (lf 15101206733) (lf 8523833403) (lf 128104984289417)))) (node (node (node (lf 11074084997) (lf 11879686309) (lf 6174711890) (lf 69826371108926)) (node (lf 7674638256168252850312) (lf 3557179428) (lf 139103322218715) (lf 3277119)) (node (lf 119307817394313) (lf 140200551866551) (lf 468429893160960036) (lf 136349643374616)) (node (lf 125905424130181) (lf 1679437) (lf 69826438094895) (lf 117661971955796))) (node (node (lf 11208302727) (lf 11879702671) (lf 119311441649815) (lf 3260675)) (node (lf 117110136283283) (lf 855784546461073558) (lf 9298154428528259072156) (lf 3178845)) (node (lf 17594132414476) (lf 5704884293) (lf 468430992672604198) (lf 1376296)) (node (lf 10846928735012546469894) (lf 1695823) (lf 130857723101360) (lf 138553498501216))) (node (node (lf 2751602697) (lf 11215841098488869093392) (lf 1117012018962530456) (lf 3293467)) (node (lf 47830433718279) (lf 12953493677) (lf 140202833862863) (lf 3211631)) (node (lf 53328528744465) (lf 5839118407) (lf 7047274537) (lf 123156577386536)) (node (lf 22542605918217) (lf 13893165199) (lf 137454121795762) (lf 22542605918217))) (node (node (lf 95118293082253) (lf 1466419) (lf 51133398294557) (lf 3162411)) (node (lf 963853893275631750) (lf 69823350956091) (lf 123709890896033) (lf 125353990062096)) (node (lf 864779649611399312) (lf 4765294601) (lf 68726792429613) (lf 116560447045686)) (node (lf 1044928033423917192) (lf 1008921229322190992) (lf 17114816731) (lf 1044928033423917192))))) (node (node (node (node (lf 141838207991812) (lf 483375) (lf 6107619411) (lf 8389607532)) (node (lf 113811198713999) (lf 3691405331) (lf 68725987057741) (lf 3326251)) (node (lf 1677901832) (lf 69823216672815) (lf 1013431976446263456) (lf 85772107743256)) (node (lf 29139809902597) (lf 57179973926980) (lf 15906676909) (lf 136351656640566))) (node (node (lf 13221666949) (lf 1941677) (lf 990910679573217428) (lf 140204511707358)) (node (lf 369322658980085779) (lf 30239992635415) (lf 123709890928845) (lf 3227973)) (node (lf 972865490711134344) (lf 1581121) (lf 1062977070778040516) (lf 98966515908636)) (node (lf 1026915284316102788) (lf 7315497029) (lf 16040911023) (lf 138552693194836))) (node (node (lf 13356032135) (lf 16040583343) (lf 999917328870719638) (lf 3211529)) (node (lf 117108257235077) (lf 1532059) (lf 69825498701911) (lf 3293535)) (node (lf 14832378013) (lf 6778560517) (lf 1071984270166999238) (lf 1753174)) (node (lf 127005338443943) (lf 7449731143) (lf 1007667) (lf 139653278580836))) (node (node (lf 92919001325703) (lf 106114751783057) (lf 8255152219) (lf 3293473)) (node (lf 10256777027746147745798) (lf 16980123805) (lf 1144036915530088654) (lf 3252619)) (node (lf 10625756967207516209168) (lf 56630687948871) (lf 15638257893) (lf 100067638165556)) (node (lf 468400752277372936) (lf 6510223437) (lf 16712007896) (lf 468400752277372936)))) (node (node (node (lf 9798992004) (lf 1532079) (lf 14295916691) (lf 139105000063196)) (node (lf 44533509398537) (lf 12148170899) (lf 51132995575837) (lf 3260721)) (node (lf 119307280507029) (lf 11732696719620923899950) (lf 194620404039779) (lf 100065759117336)) (node (lf 55528894275589) (lf 647245) (lf 139104127590605) (lf 117660629778496))) (node (node (lf 1543577607) (lf 7449485359) (lf 1761367) (lf 1148555359906676926)) (node (lf 12013756563) (lf 30239925518358) (lf 123709890863261) (lf 3162443)) (node (lf 1270064576834265106) (lf 35738289045536) (lf 1062977070777794724) (lf 117658213859356)) (node (lf 25841275035655) (lf 15906513101) (lf 140203773452495) (lf 126458199326806))) (node (node (lf 1677795335) (lf 35737416622121) (lf 136904298930391) (lf 3227927)) (node (lf 117110136283269) (lf 16845856923) (lf 12913153249393756520526) (lf 3309923)) (node (lf 18143888220177) (lf 125908377247941) (lf 1071983720075411622) (lf 2031736)) (node (lf 127005875364007) (lf 4058707078566841466894) (lf 67076786634802) (lf 138555109113976))) (node (node (lf 92919001391241) (lf 11879686313) (lf 14967070875) (lf 3227941)) (node (lf 118207768879251) (lf 16979959965) (lf 53332689952801) (lf 85771570872336)) (node (lf 106113677893777) (lf 118211393151111) (lf 16712016101) (lf 123157382692916)) (node (lf 128104447402149) (lf 15101206735) (lf 8389615707) (lf 128104447402149)))) (node (node (node (lf 4630814725) (lf 7315267629) (lf 1744981) (lf 69827176546398)) (node (lf 7674566190327676371080) (lf 1482805) (lf 105181121531399715726917660) (lf 3309875)) (node (lf 88520954912905) (lf 106115691372719) (lf 59930162274341) (lf 123155503644696)) (node (lf 125905692598437) (lf 1794253) (lf 1957999) (lf 136352327729216))) (node (node (lf 4765048839) (lf 7449600047) (lf 51682885648406) (lf 3219847)) (node (lf 117108257235091) (lf 104465887019158) (lf 139103053717661) (lf 3293515)) (node (lf 119859250954395) (lf 12953460897) (lf 61029808136231) (lf 136349911810076)) (node (lf 56627600613383) (lf 15906611405) (lf 130857723298000) (lf 125359358771296))) (node (node (lf 2751537157) (lf 26941055115281) (lf 123709622493337) (lf 3162395)) (node (lf 30238247673875) (lf 12550840477) (lf 140202833862875) (lf 3244397)) (node (lf 53328528777233) (lf 116561924366468) (lf 57731273498665) (lf 100066832859176)) (node (lf 1035927981531652230) (lf 14027448463) (lf 1859795) (lf 1035927981531652230))) (node (node (lf 9887797121270329483268) (lf 12953460905) (lf 68725987057755) (lf 3227943)) (node (lf 118209782145171) (lf 1135009372759752860) (lf 53332622835744) (lf 105562780467216)) (node (lf 123705863905425) (lf 126457663250566) (lf 1117020816129425576) (lf 138550545711156)) (node (lf 792726454291169416) (lf 123709085556881) (lf 17114833147) (lf 792726454291169416)))) (node (node (node (lf 13221568645) (lf 1450157) (lf 5704925252) (lf 572024230268092478)) (node (lf 7674638256168252833928) (lf 434212) (lf 123709890977949) (lf 3309887)) (node (lf 720660063086346376) (lf 140200551833775) (lf 486445941139210276) (lf 138548666662936)) (node (lf 125906229502117) (lf 5436448837) (lf 1648378493358686254) (lf 123159530176596))) (node (node (lf 13355786375) (lf 12819226791) (lf 999917878962176198) (lf 3293443)) (node (lf 86321931657349) (lf 1531963) (lf 1826911) (lf 3195229)) (node (lf 10805813403) (lf 6778626117) (lf 495453140528185382) (lf 1474612)) (node (lf 10847144907794660253702) (lf 5436465223) (lf 130857454665904) (lf 139653010145376))) (node (node (lf 2751668233) (lf 11215908654132681342992) (lf 1117015867454570648) (lf 3326235)) (node (lf 47832447000599) (lf 12953493661) (lf 140202699612375) (lf 3244399)) (node (lf 53330676293657) (lf 6912860231) (lf 8121032805) (lf 125355600674856)) (node (lf 26940786663433) (lf 16040845519) (lf 2039929) (lf 26940786663433))) (node (node (lf 112710479126669) (lf 3691421747) (lf 68725718605853) (lf 3195179)) (node (lf 963870385950048390) (lf 35738356211759) (lf 123709622460577) (lf 126453501706256)) (node (lf 1008911880453062800) (lf 7047094343) (lf 1639370194458083372) (lf 117659958689846)) (node (lf 1044931881915957384) (lf 1728595) (lf 17114816699) (lf 1044931881915957384))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xada3eac3610869 0x17b430d47d78516 0x1f6e20084368fb3 0x1f7630285c50835) (w 0xc5618a831b0421 0x2023efc5c50c35 0x9fc14d4081876a 0x1f86270843e876b)) (q (w 0x1f8e29e85cb055d 0xaaa3f2c3610875 0x6441048307035a 0x18cc31d866b0d02) (w 0x1f9e00386310c72 0x4123f4c5d90a91 0x174c31347eb81be 0x160c01383588fdb))) (q (q (w 0x17e43078425084e 0xb1c09c47ef881a 0x171c15641398296 0x1fce2e684368fe3) (w 0x1fd630785d3084d 0x183a3fbc27f0559 0x100420e47f98bee 0x2d4062800e8ff7)) (q (w 0x1ffe2e6829a8ffb 0x20063bb85830ee1 0x109a401c50d0a71 0x160c3fc48058192) (w 0x1e643cd8793100f 0x1d8c403875e9013 0x1bac358480b8eca 0x203e0bc8748901b)))) (q (q (q (w 0x1d0a408c791024e 0x49c408881382f2 0x20562e4851c9023 0x10d440bc5c50c2d) (w 0x206e180861a9033 0x1c8a40ec5530f6d 0x20863a1881f82d6 0x1cb2411c64d01c9)) (q (w 0x1cfa412c7270192 0x193407348278182 0x9b613682109053 0x1e92415c27f0539) (w 0x194a416c7750192 0x1b2435b46418c82 0x194e10483930d0a 0x3a417c1c90571))) (q (q (w 0xf3440c4831817a 0x191434343c98792 0x102c21343cd8412 0x20663ef84348d0f) (w 0x1472419c1c90575 0xbe419748358b96 0x193e373864e906f 0x209406080c30ed5)) (q (w 0x209625b84268ed7 0x20e625184b50735 0x39432ac6450ca9 0x87610e82109077) (w 0x84241ec1c30575 0x120c38f483f863a 0x1dbc0bc87689083 0x211613b82009087))))) (q (q (q (q (w 0x211e0b6816b0f21 0x107a424c16d0e91 0x5b4090484b8802 0x213e2f9861a909b) (w 0x11c2428c5db0571 0x12b428048538bf2 0x215e252839a90ab 0x82242cc5cd083d)) (q (w 0x8fc19246858d0a 0xf6c2d9485b8586 0x21761d8839a8b67 0x4c620a813108e1) (w 0x3a42fc7df086d 0x4a2430c0f301de 0x1d1a431c16b0182 0x3b4007486590c2))) (q (q (w 0x21a63c5886781e2 0x20c2435c48b0c11 0x62414f4831819e 0x31c05b800e90db) (w 0x21c612d86f090df 0xaaa439c5ed0c11 0x2cc00748758602 0x177243cc0bf10ef)) (q (w 0x203436e46018c02 0x21f62cf887b8726 0x21d443fc5c71035 0x17dc3134881898e) (w 0x221602e86ec9107 0x842443c6e70c71 0x1aca444c2d905d6 0x221e1c98007110e)))) (q (q (q (w 0x1c31a86371045 0x208e14582a28c6f 0xaaa445c4c70869 0xbbc108488d84fe) (w 0x12e442b42db85b6 0x223e0c4851c90af 0x2c2321c6450c85 0x172428c4645851e)) (q (w 0x88c10848918836 0x32c05c800e9127 0x32e14882108173 0x177244ac4010869) (w 0x121420e48978bf2 0x226e1f185be9133 0x1e4a44ec5890735 0x1614293489f8686))) (q (q (w 0xf442c6839a9143 0x16da451c5bf0b72 0x1782452c5bf0442 0x22942ca48a78896) (w 0x228c10848a98b6e 0x22b62ff82109157 0x22be26380df0875 0x16fc458c24d0661)) (q (w 0x22d606a81089167 0x106a45bc56303c9 0xf8c27c48b98686 0x22f62f686049177) (w 0x182245fc5790c09 0x230e2f688c18906 0x18ec340c6810411 0x1082462c0070c72)))))) (q (q (q (q (q (w 0x18e400348c78686 0x173420e46398c76 0xebc2ca463b853a 0x1f72464c5b90b7e) (w 0x14a429585790676 0x23361a183889197 0xd5a467c05f0ac6 0x104430048d18756)) (q (w 0x235601481a491a7 0x1b9246bc3430ee1 0x35408248d9879a 0x23761a1878291b7) (w 0xada46fc3a70c09 0x79a470c1cf0196 0x71c10848e380be 0x239e1d9835691cb))) (q (q (w 0x13e2474c5eb0c09 0x171c14d48eb87d6 0x1772477c60911db 0x172c15548f1852a) (w 0x10742e2860491e7 0x23de2e1851891eb 0xe4a47cc05f0711 0xb4410846b38d66)) (q (w 0xba416b821091f7 0x23fe2e2860891fb 0x121421049018836 0x24162c185289207) (w 0x14a2483c8590539 0x54c39549098b22 0x171c30d490b82be 0x18cc3188006921b)))) (q (q (q (w 0x18ce24284f48c63 0x10e2487c15309e9 0x35421d491181be 0x245625f84f49227) (w 0x18a248bc0db0211 0x121439449198bee 0x247611382f09237 0x8dc2cf82fd11b1)) (q (w 0xaba48fc6170c36 0x62445b492184fe 0x248e207800e916f 0x249621c85cd055d) (w 0x10e2493c3550a55 0x17c08449298b9a 0x24b62e386089257 0x195a497c27d0535))) (q (q (w 0x37c49246578dd2 0x24c613e82b6924b 0x10b2499c2750135 0x17c085493586aa) (w 0x22de02f88b6926f 0x24e63ad84c70ec9 0x24ee20782930bb9 0x1d6249ec4c709e9)) (q (w 0x160249fc77b0396 0x1a404b49418da6 0x251606a811e9287 0x167a4a3c8730ea5) (w 0x102c22048d991b2 0xe4c40686c49293 0x252269c4d3101b 0x1ec4a1494b8482))))) (q (q (q (q (w 0xbce16382f29287 0xcc24a6c0d50871 0xb7447d494f84b6 0x254611182f491f7) (w 0x254e239814d0a09 0x10a24aac4db0e91 0x54419849578816 0x256e24887fa92b3)) (q (w 0xebe2df83af0b71 0x257621c85c90a71 0x257e19c826711f5 0x17924b0c56f0bc5) (w 0x9a419c4963889e 0x259e248841c92cb 0x178a4b4c4550bc9 0x834191456b8ad6))) (q (q (w 0xc5c108496b8416 0x2407e496d8626 0x136421f496f8016 0x3dc209844292e3) (w 0x25d607b800e92e7 0x25de18c84db0c55 0x13ee22384fb0885 0xb4e16982e30421)) (q (w 0xae24bcc89f083d 0x194a4bdc045008e 0x14f24bec5990b36 0x14442a4497f8b92) (w 0x260e01e81269303 0x314094801d0545 0xce418b82d2930b 0x261c13482d2930f)))) (q (q (q (w 0x262e13488fa9313 0x141a46bc8d7083d 0x140a4c6c3ef09b2 0x7524c7c4d5093e) (w 0xad415b823901e2 0x165c1ad854e9323 0x265617c87d89327 0xc6431485430569)) (q (w 0x6ac06a82b88a87 0x49c00d8122932f 0xa8c16189509333 0x266e11c833892a3) (w 0x10e24cec1cf0569 0x1244439499f92fe 0x268e1ad853c9343 0x25224d2c3190569))) (q (q (w 0x10c0e949a78892 0x10e24d4c23f0566 0x8ec10e49ab86c2 0x26b60648428843b) (w 0x25924d7c5d10c51 0x168c31349b1862a 0x26d62ec82a29367 0x1a4dbc40b1359)) (q (w 0x91c2de46438c86 0x152a4dcc2690672 0xe324ddc5110ace 0x266c15a49bd80ba) (w 0x74415c49bf862e 0x270e18b88fa9383 0xd8429f49c58672 0x27261618322938f))))))) (q (q (q (q (q (q (w 0xbd241fc31f107d 0x68c15149cb841e 0x273e12182b4939b 0x27462fb831f0c52) (w 0xa2c3eb823f0571 0x27562fd821113a7 0x27224ebc50d0a75 0xa8a4ecc7d713a6)) (q (w 0x136c22049db8446 0x2c00480fe93bb 0x278617c82ba93bf 0x1f5a4f1c2390575) (w 0x143429e49e5907e 0x1f5a4f4c36113cf 0x274444449eb8632 0x22b431449d18516))) (q (q (w 0x3400480d293db 0x27c602182b493df 0x25924f9c4a9084d 0xb9416a8211062e) (w 0xb9416a821092cb 0x82c10782f693eb 0x27e62ea862893ef 0xce24fdc5110a8d)) (q (w 0x10a24f1c31713c6 0x17b430c49fd803e 0x18ac2d588ac93ff 0x262c4e24a018c5a) (w 0x27162e8852c9317 0xd0c3e24a038c1e 0xa2c14780fe940b 0x2060118080940f)))) (q (q (q (w 0x250a4dbc44d136d 0x15544f4494382d2 0xf2626683c893d3 0x1a31fc63f000d) (w 0x18f400346358c6a 0x18f633e8208800f 0x82233ec67f0411 0x1a5414442098d06)) (q (w 0xa2634b82888cff 0xe4a341c6af0725 0x1ad41c946958d62 0x1abe35b83928d2f) (w 0x143a1c9c6b90725 0x1b4428746b18d9a 0x1ade367850e8d6b 0x1a62287c6cb0a1d))) (q (q (w 0x1ba431e46998dd2 0x1a0e37486828c7b 0x19b2287c6e90a1d 0x1bac35f466d8dd6) (w 0x1afe37586d48d73 0x19f231ac6eb0c69 0x1bac34a467d8dd6 0x19be373866e8d2b)) (q (w 0x1a9a33bc6e70ced 0x1b9c33f46a78dce 0x1ac637386b08cff 0x1a347c6e10d1d) (w 0x1b8410440078dc2 0x1a5e37086968413 0x199a32ec6c90cb9 0x1b2435446678d92))))) (q (q (q (q (w 0x1b1e36486c68d53 0x1aba31fc6c90c7d 0x1a8c35046af8d92 0x19ce35186728d43) (w 0x19ea32fc6a30cbd 0x1a8c334467b8d46 0x1a4e35186928cd3 0x1fba351c8e10575)) (q (w 0x172c14e46c9872e 0x1fb42d4839a8d97 0x62441a82988d9b 0x1b4626e839a8d9f) (w 0x1fd420685890d9a 0x2312366c4a9084e 0x61c36ac2830502 0x152a370c29f0536))) (q (q (w 0x9bc17846e78396 0x160c30785c10bf6 0xfd42db46e98ae2 0x135c36846eb8b0a) (w 0x17fc4ed82f48da3 0xa3c15147ef8baa 0x20fc15b48e18336 0x85c1d386529413)) (q (w 0x1dca505c51b0a3a 0x168c2dc4a0d86c2 0x91c1904a0f8ada 0x28462fb88830c56) (w 0x10ec20483630c71 0x3c40074a13886e 0x285e0cc82a2942b 0x157c3e34a198516)))) (q (q (q (w 0x28762af874a9437 0x140250fc55f0f05 0x288e26e8a2187de 0x99c512c3170671) (w 0xcec2154a2793ea 0x8ec12280949453 0x101420188869457 0x216642c829a945b)) (q (w 0x2312225c44b0bc9 0x18aa517c1b1036e 0x99c1084a318bee 0x35c31c426784e2) (w 0x213e261884e84e3 0x1942051c0a30255 0x412003c0eb000e 0xa1c156412b81ae))) (q (q (w 0x106a06bc0d70ca3 0x130c27a4a3388ea 0xc3a51bc475146b 0x1d4a185c30b040e) (w 0xe6a187c7410632 0x17341564a3989be 0x28d623c8a349477 0x14f251ec02906b1)) (q (w 0x3342134a3f836a 0x290e250839a9483 0xe32522c0cf084d 0xaba523c05f0686) (w 0x54c3914a498366 0x29360b786f09497 0x13e2138c0db04e1 0x82434e4a4f8906)))))) (q (q (q (q (q (w 0x17c4304430d861a 0x25d607c897494a3 0x294e116822f0c31 0x2956116822f0c39) (w 0x295e30c85970b79 0xc5252cc6950d75 0x1a0c4a04a5b8b16 0x1a2631e86889283)) (q (w 0xc141554a5d84be 0x160610b858094bf 0x1aaa52fc28514bd 0x168c4414a618c86) (w 0x299616e8a0094c7 0x172c29e4a678632 0x1a4e349839294d3 0x15ec1cf88f70c09))) (q (q (w 0x29ae01a853c91ef 0x29b6117822b13ad 0x29be31685a30f95 0x146a538c0530215) (w 0xf2c29c4a738a1a 0xcc5354a75878a 0x1a3631c868c94d7 0x16fa53bc2f90555)) (q (w 0x143428c4a798b46 0x29f61f286b294f7 0x1e2453fc2e10ef5 0x16041e686da9503) (w 0x2a0e1f286528b03 0x2a1617e85f50c35 0x18b2543c3a90a31 0x14345354a898b46)))) (q (q (q (w 0x2a360af89369517 0x185a547c05f0715 0x2a4626484f70786 0x3a549c2fd0659) (w 0xfac1c64a958052 0x2a660e782bc952f 0x182a54dc0530c7d 0x168c3174a9d842e)) (q (w 0x2a860d581e6953f 0x842551c3e509ed 0x3342154aa584d2 0x57c3a14aa78816) (w 0x2aae17c861a9553 0x22461cf83a31121 0x12ea556c4b70e45 0x220a557c4290762))) (q (q (w 0x9ac1084ab18b52 0x1bbc25b87029567 0x3540d582bc956b 0xe7c1d187dc956f) (w 0x1abc36c857e9573 0x2af6372859e9577 0x1a1255fc3a30ca5 0x1522560c24f04aa)) (q (w 0xcb2561c5a7039e 0x1a741884ac58622 0x2b262308440958f 0x1102565c5d10c5d) (w 0x20fc3154acd92ea 0x111a567c5f705d6 0xd40034ad18816 0x2b56542865295a7))))) (q (q (q (q (w 0x2b0256bc4030835 0x21fc1564ad98c7e 0x2b6e18a8a0090ff 0x9cc134831513d9) (w 0x2b761a3838893db 0x79256fc50d0a39 0xa141564ae1836a 0x2b961ff841a95c7)) (q (w 0x1112573c0fb088d 0xe6a574c0d506b6 0xec41ac4aeb8b4a 0x2f4576c4270852) (w 0xc043ec4aef8016 0x2bce2d3854c95e3 0x110421f804501f5 0x2bd619d838881f7))) (q (q (w 0x10a257bc47309e9 0x1aba42ec42710ba 0x1aca57cc4c90986 0x28ca57dc4c90986) (w 0xa141554a338806 0x12041f384f895fb 0x2c062e3887495ff 0x13d2581c3db0c5d)) (q (w 0xfa427c4b058906 0x2c1e24584f487d3 0x1be2552c2731549 0xbac18a4b0987d6) (w 0x2c362ea82a29617 0x354587c35b088d 0x2c4e24187889623 0x54c58ac2df0e45)))) (q (q (q (w 0x26a58bc9371552 0xc0443f4b1984d6 0x2c6e0da81e090ff 0x22a258ec5ed0c2d) (w 0x12cc3fc48a98b52 0x1a4c12e4b1f8b12 0x2a5e02d8a968d27 0xf941c383c509ed)) (q (w 0x2c8e2f586089643 0xcba592c3810211 0x15ec28c4a6d94da 0xecc1ac4b27867e) (w 0x29d653a84f69653 0xd262bd83490fb9 0xaba3eec04b03f5 0x18fc1388b2b8376))) (q (q (w 0x14e2596c6850d02 0x29d4597c3c3077e 0x2cc636e85a094eb 0x2cce04e80190135) (w 0xcc259ac5a30b75 0x70c15a425984b2 0x2ce62bc860a966f 0x10fa59dc5530e99)) (q (w 0x165c29d4b3d89be 0x18242f585c30c5e 0x2d061ed8376967f 0x2d0e253849b0735) (w 0x15fa5a2c4530bc9 0x13da5a3c63d0da6 0x2d2e0ae8b4987d6 0x26c04e80190109)))))))) (q (q (q (q (q (q (q (w 0x2160ac86328033 0xaea5a6c3010659 0xc525a7c1ab01aa 0xc8c15b4b5185ba) (w 0x2d5622d85e496a7 0x183a5abc4a90859 0x168c4f64b598b06 0x136401f837696b7)) (q (w 0xe6a5aec4410886 0xf40924b5f87ea 0x15e428c4b618572 0x2d9607a844096c7) (w 0x2d9e48c85ab13e9 0x110a5b4c0690251 0xdda428c0f510a2 0x2db62208b6b87b2))) (q (q (w 0x2dc62098b6f8886 0x1d825b9c56f0bd1 0xec0944b758ab2 0x276c0d34b778246) (w 0x2dee4bf87d496f3 0xbe406a82bb0356 0x15643ec8b7d8fca 0x67c2944b7f86c2)) (q (w 0x14442944b818b0e 0x2fc034811e9707 0x273e12389ce970b 0x1f5a5c3c40b0885) (w 0x2d9a4f8c28b13e2 0x27e44d24b0b9616 0x25025c4c1cf0b62 0x37432149418436)))) (q (q (q (w 0xe4c5098b8b81b2 0xf241e74a138d66 0xf3e33786b28793 0x18b431589cf1159) (w 0xd0c28e4b8d907e 0x1d8e1708762971f 0x289a5c8c4490d0d 0x3e45c34a2782f6)) (q (w 0x11dc26084f49727 0x2e5e54e8330972b 0x2e6623284690839 0x109a5cdc5110bb9) (w 0x140a5cec425004e 0x57c0824b9f82f2 0x2e8e26380849743 0x20125d2c5ab0c59))) (q (q (w 0xfec2824ba788ae 0x2eae1f7839a9753 0x16a45d6c4dd0c59 0x11041ec8442975f) (w 0x109c1d884289763 0x2abe55784269767 0xcba5dac36d0fc1 0xb2c3154bb784b6)) (q (w 0x129c21642cb859e 0x10fc0228440859f 0x113e22785e09773 0x14225ddc0430885) (w 0x6d44404bbd87ea 0x2efe13c85be9103 0x7fa5e0c4c715e1 0x30c4124bc380ce))))) (q (q (q (q (w 0x2f16205844d104b 0xcb25e3c5d31771 0x9dc2e04bc982a2 0xa3c20980b09797) (w 0x109a058c0ef016a 0x8fc19c4bcd881e 0x16f25e7c26503f2 0x14442954bd18476)) (q (w 0x214e26a885297a7 0x11c25eac3010655 0x18b2238c4d70bfa 0x183a5ebc3d307aa) (w 0x15d42f44bd98ba6 0x2f6e18082ac8bd3 0x27a5eec4111771 0x2f861fc8bdf80fe))) (q (q (w 0x15da5f1c5ad0b71 0x5641964be583b2 0x2fa62d485be97cf 0x11ac5f5c377087d) (w 0x2fb65d984bb0732 0x1a1e064844d0d0d 0x2d825f7c4110881 0x5b40914b6181e2)) (q (w 0x2fce2c3852e97e3 0xaea5fac2350b41 0x11642f24aab9556 0x2fe618c82ba97ef) (w 0x1fe25fdc4a90849 0x72c15c4bfd8952 0x300606482a297ff 0x214601e803f10a1)))) (q (q (q (w 0x16ea601c39709c9 0x2d41514c058756 0x13745584c078336 0x302633b81c09563) (w 0x22a2605c19b1045 0xaba454c39507de 0x1fc0a54c0d8fe6 0x114c2f34c0f895e)) (q (w 0x9841364c118ade 0x71c13281fe84db 0x305620084389827 0x194a60bc5a30a99) (w 0x178260cc305060e 0x17ec44945e188aa 0x306e176872a9127 0x14e429e82350379))) (q (q (w 0x307e28886e6983b 0x308614580cd0545 0x1c22611c1610de1 0x120c4804c2582be) (w 0x103c05e8644984f 0x127420888528c8b 0x30a641f891890a7 0x30ae06f87f30559)) (q (w 0x89c616c2c30421 0x1b5414d4c2f8c1e 0x2cf62088b3c8dab 0x18da618c5ed10d5) (w 0xa7c13f8283002e 0x11442224c338536 0x15a460f4c3581ea 0x30de10d860a983f)))))) (q (q (q (q (q (w 0xdc21c4c398532 0x26aa61dc0e3055e 0xc5c59b4c3d8802 0x31062398872987f) (w 0x285a621c0c90856 0x3e44174a17819e 0x30d626d8c34988b 0x10da623c0c51431)) (q (w 0x2602624c62f097e 0x205c21b4981839e 0x312e4288126902f 0xa8a626c4a90d0d) (w 0x168c48c4c4f8bb6 0x314e1d3838698a3 0x31562cb84bf0c59 0x111a2bac5750bc5))) (q (q (w 0x31663178c578ba6 0x185a62dc1790671 0x1fea62ec5ed098e 0x15fc3034c5f8906) (w 0x2bce0e38af298c3 0x42a631c0d5088d 0xde42794c65829e 0x31a60a6891498cf)) (q (w 0x26c616e89b111f5 0xdd243dc87b0b41 0x31ae373854907b6 0x173a636c3d30a11) (w 0xe8424c4c6f8be6 0xefc2e2888a98e3 0xf8c27b4c739522 0x31de24188ee98eb)))) (q (q (q (w 0x30a263cc02906ad 0x31f62c58c7b8b46 0x31fe2c483f50b81 0x32060bb83fb0a0d) (w 0x320e205844913e5 0x275a642c55313cd 0x154c5454c878aa6 0x304e2b68c129517)) (q (w 0x2bca607c171181d 0x12843644af38ada 0x1fbe2fb87ee8d93 0xd22539c55314e5) (w 0x345b84349891a 0x291e2b18a4696e3 0x301a644c3ef16bd 0x103c5774c07851e))) (q (q (w 0x22461d0889095df 0x23da5c4c31f1711 0x123455c48f78742 0x156c2b087c09573) (w 0x32360c4882a9917 0x323e23a84810725 0x2dd2447c50d111d 0x17c4424b758aca)) (q (w 0x32462af86ce910b 0x792649c18f0539 0x107264ac1b7009a 0x6d41574c9788e6) (w 0x326e06f87da9933 0x290a64ec4011171 0x165c44d4a438966 0x327e02f81069137))))) (q (q (q (q (w 0xec463c4ca181be 0x102406c84389947 0x11742814ca586c2 0x329e346825c88bb) (w 0x8b4479c8f30a75 0x148c1ac4ca9845e 0x26b45d98cab8052 0x19c0074cad8192)) (q (w 0x32c61b08538995f 0xffc5144cb38a1a 0x41a514c435070e 0x17dc2ee4cb581be) (w 0x32e6256839a996f 0x11446404cbb893a 0x36421b4cbd89b6 0x1a5436284d0997f))) (q (q (w 0x38414382ae9983 0x123446f841a9987 0x22541e0838a998b 0x8540c94cc786ba) (w 0x332e33581929993 0x48a5b4c0c516d1 0x3032666c0ef016a 0x2de46004ccf81be)) (q (w 0x5e40944b798192 0x71c5f64cd188ae 0xcdc4ef81f711f6 0x240948b9d024a) (w 0xb7c170828b00da 0x285c2ed80c90332 0xac1dc808297db 0xd841c340838846)))) (q (q (q (w 0x16f41f187470e9a 0x23ec2a881c70486 0xcec1aa83510b2a 0x7dc10080830856) (w 0xb740368175066e 0x3240cc82df05c2 0x20e2268a170bb6 0x122c1f5815709f1)) (q (w 0x285c14589de8773 0x2fb42268083023e 0x10aa041c0c900da 0x131c3a9442386b2) (w 0x251a669c74717db 0xb7c391848b1362 0x335608982e10ea2 0xcdc0fb81c511f5))) (q (q (w 0x66c0078067023e 0x335404180c9180e 0x13d4245872299af 0x334c170875105be) (w 0xdca66dc62919b3 0x924024854107b6 0x3c0e28bc319b6 0xdcc02445418ba6)) (q (w 0x108a024c2490b5a 0xdce271839708d6 0x2241b9862d19b1 0x304c0e280490496) (w 0x23ec2268541001e 0x335c168808304da 0x335408f8333029a 0x11b421140498192))))))) (q (q (q (q (q (q (w 0x103c3228137072e 0x20c06480490113 0x335c66a82df05a2 0x19c044800e8093) (w 0xb7c66a8cd70092 0x12604180c905a2 0x1d22044c1c503ed 0x2f0c00740498092)) (q (w 0x7c4094424b8106 0x2bbc1254337866e 0x32402483370336 0x84412188c88497) (w 0x9b40448210866f 0xb44147800f00ce 0x20c06482a305ba 0xb8416883368113))) (q (q (w 0x7bc0f581950336 0x18ac66941ef8112 0x1eca19bc5d3097e 0xcdc21b872f160e) (w 0x1d240798cad07fe 0xccc0a682e105be 0x7cc09280d50252 0x32404481ef0496)) (q (w 0x2bbc00741ef8092 0x124044819b03de 0x55c39140498106 0x31b428140838de2) (w 0x7be26d84468113 0x92e1fa84af0a09 0x96219bc44917f5 0x11c222437382b6)))) (q (q (q (w 0xfc22245418086 0x132c30b4c6d8076 0x1fc430c4cad8be6 0x132c266865299ab) (w 0x33662af838699af 0xe6a66dc2810535 0x10aa1fbc3f707e2 0xe8427a4cdd8bae)) (q (w 0x1a5c3604cdf89ee 0x338623584e48d83 0xae2671c3650a79 0x15a42a44ce58fd2) (w 0x6f2673c5110396 0x18720dec6810cee 0xbec5604ce9898e 0x2c1a675c32d0662))) (q (q (w 0x6d44f44b0782b2 0xabc2e5853a99db 0x104c07b844099df 0x33ce0c4829c99e3) (w 0x142267ac5d50c1d 0x153267bc17908a2 0x31b40904cf991ca 0x3d415b4cfb81e6)) (q (w 0x3d44a44cfd8bb6 0x1a0c35e849499ff 0x34061a1841e892b 0x340e266835d0869) (w 0x3416105820f05e1 0x37400982150da9 0x341e082810b053e 0xa62563c209158d))))) (q (q (q (q (w 0x13043594d09831a 0x70c0654d0b898a 0x23ba065c2bb1412 0x3144e64d0d8922) (w 0x344641f862e9a1f 0x10aa689c33d110d 0x37c1564d15819e 0x334c3ec4d1784fe)) (q (w 0x346e01f83749a33 0x7a268ec5670a91 0x3d415c4d1f8312 0x14ce29982aa9a43) (w 0x79a691c1b51119 0x18541584d25836a 0x34a60638cd09a4f 0x1422695c0c70251))) (q (q (w 0xd6c2a64d2d82f6 0xaf41ad89129a5f 0x2442698c54f1227 0x149a699c2af0b9a) (w 0x10da69ac52911aa 0x11cc27c4d3781c2 0x260e02189829a73 0x34ee07780b70249)) (q (w 0x21fa69ec0f5024d 0x2de269fc4c701be 0x18dc21c4b798516 0x350e1e088869a83) (w 0xaaa6a2c4ab0a09 0x28ec4884d47921a 0x102c19b4d4981be 0x12a42058b9c866f)))) (q (q (q (w 0x353621982b09a97 0x28ba6a7c7df0fa9 0xcba6a8c2810506 0x29a443a4d5382be) (w 0x18d44144d55836a 0xbe406a82bc9053 0x2dee1b08b7a9aaf 0x267e1b480e3133d)) (q (w 0x35662f7847b0c09 0x29a60da8a690555 0x278606a89e10fbd 0x351a6adc0f50575) (w 0x6d41584d5d897e 0x358602f81e89abf 0xc046aa8d4d1a8d 0x11c5dd4d4d836a))) (q (q (w 0x358e02383769777 0x19e26b2c5ed0c0d 0x35a660e8d678c7e 0xa7a6b5c47712f9) (w 0x17343ea4d6d8302 0x35c606181229adf 0x10726b9c063024d 0x1041bb4d7587fe)) (q (w 0x35de17c8d168083 0x231a6bcc0250349 0x131c5bf4d7b8906 0x35f6140829896ff) (w 0x185a52fca5f14b9 0x21626bfc4c90b32 0x11ec56b4d818686 0x10d26c1c34315af)))))) (q (q (q (q (q (w 0x36161b084070996 0x7a26c3c283000d 0xfb20c2c18504aa 0xd2c28e4a5994b2) (w 0xda46424d898316 0x2a1c27c4d8b836e 0x412543c3e7067e 0x13c3464d8d84e2)) (q (w 0xf32346c25d00aa 0x2a6c0854d8f846a 0x364602f838c9537 0x364e34081b30c71) (w 0x36562f784650c09 0xdd26cbc5f10c0d 0xcec4254d99808a 0x36760af832c9b37))) (q (q (w 0xe1a487c48b121d 0x19f433a4d9f867e 0xbf43424da1837e 0x2a2c60a4da38606) (w 0x369e2008cc49b4b 0x16f26d4c1ab0561 0x170c29d4dab87f6 0x36be02e838a9b5b)) (q (w 0x194a6d8c1b516f5 0x121c1f44db38982 0xcac0ed888c87d3 0x267e0dd899e9b6b) (w 0x36de11882370a75 0x338a6dcc0c70249 0x15c40d44ce3836e 0x36f61a284209b77)))) (q (q (q (w 0x20526b8c16b1ae1 0x5845db48158686 0xa6c2e68898976f 0x13406e81069b7f) (w 0x370e00b81e89b83 0x2e2c32183690871 0xe4c2658a849b8b 0x372623385ce9b8f)) (q (w 0x2c726e5c6c1092d 0x133421a8dcd878e 0x36961b48da49b9f 0x2e2c5cc86c3092d) (w 0x107c1d28439086a 0x34026e8c401083a 0xf143414dd38802 0x375e2f786089bab))) (q (q (w 0x15f43034dd988f6 0x306e1708c1a9bb7 0x1cec39489eb0e55 0x377e17087429bbb) (w 0x7940f4822b0381 0x127c257839a9bc3 0x1bdc5d487909bc7 0x37446ea86bc9bcb)) (q (w 0x107c1d28b99092e 0x323a6e8c401083a 0x13b426281051716 0x41a6eac401083a) (w 0x2e2c3218de7809a 0x37ae01b81e49bd3 0xa226f6c6bd092d 0x37842e78193040a))))) (q (q (q (q (w 0x284c33a867108ce 0x18fc35a805f06ba 0x36406f8b8b0c6a 0x37be1d2843501ba) (w 0x37ba6f8c2ed0e51 0x31826f9c361068a 0x194c3698c618be2 0x107a6fac47b0d06)) (q (w 0x10d414b841d1be6 0x7026f9c7db0802 0x33240c981e70406 0xbb439141c19bc2) (w 0x37ce6e98df29bef 0x37be21a83611bdd 0xe4a6fcc2df1bb9 0x10cc5c58a8f0782))) (q (q (w 0x1a0c6fa8dec9bf7 0x18f405182c09bdb 0x181c2bf86d30cae 0x14e43a885cb0b86) (w 0x9541948ded0796 0x13b42198df70e86 0x53c6f246578456 0x11cc25f865702a2)) (q (w 0x5400b81e903ca 0x37ec53884ed029a 0x374c20f8b99074a 0x53e6f98401083a) (w 0x54432bcdf70ea1 0x9542bf867d1b2e 0x378433a86bf0e86 0x8ac53880df029e)))) (q (q (q (w 0x5400b81e903ca 0x370420e83a51bf6 0x107c6e98df31732 0x95c6f6414f8802) (w 0x13b41c9866902ce 0x95e0f481e50456 0x95a6f2c3271bf1 0x95e1938de5099a)) (q (w 0x259c6f2c2e10ea1 0x5c538814f04ae 0x35406f8dfb002a 0xe946f98b991ba6) (w 0x327c200841d083e 0x95e1808618829f 0x2d6417685f70e75 0x19d433881c09be7))) (q (q (w 0xe4a6fcc6350c7e 0x33240f34dfd8996 0xdf40834cc983ca 0x540854dff8872) (w 0x107c20e8dd509da 0x53c39e4dd58802 0x10046ff841e829f 0x380e2c18a029c03)) (q (w 0x2b0447182310655 0x173c14086850e86 0x37a4361849708ce 0x60c31f86b70276) (w 0x18d433a83611bc2 0x10d406e80d906fa 0x10746f780df074a 0x37a620087db083e))))))))) (q (q (q (q (q (q (q (q (w 0xd746f4847b1425 0x107c1d284351ba6 0xcc26f4c401083a 0x11f45094e059582) (w 0x100421a835d1c0f 0x107c1d28de90e46 0x1cfa6f4c401083a 0x37a4704c017053e)) (q (w 0x37a60a78401083e 0x24a705c86d0e7d 0x1a1412881e70466 0x59c23385cf0502) (w 0x60c703849700f2 0xde41ae86b71bc2 0x37bc1be810b06c2 0x18fc19380df1c16))) (q (q (w 0x19d43318b8b0d86 0x36431886490c6a 0xe943ed80dd086a 0x1e6200841d083e) (w 0x1e423d835d1425 0x10d420e841f074a 0x382420f40798802 0x53c2008de900f2)) (q (w 0x2e646fd8dfe80f3 0x100420e841f074a 0x18fc144407980f2 0x17b46d383928127) (w 0x1cfa0b3c4cb099a 0x107c00b829f029e 0xe4a03cc40100f2 0xa7a119cb8b06ba)))) (q (q (q (w 0x12041198289802e 0x1cfc20e841f08ea 0x375420087db086a 0xa7a03cc14f00f2) (w 0x1e439e414f831a 0x702361c7090c93 0x1a0c359866b0cee 0x173c1538cc89bab)) (q (w 0x19ac33d81c09bd3 0x37520e0c50f0d6a 0x2940e085cf08ce 0x119c6f441c19bf2) (w 0x18fc1c986b50ce2 0xd840e080e10c86 0xe94200835d06fa 0x201c3b841c1806a))) (q (q (w 0x392287c7770ef2 0x37a633c8dd58c82 0x10d43ed83450381 0x11ec6f641c18802) (w 0x1afc630867c9bdb 0xd9c6f086750d7f 0x79411582551bda 0xe9400a801703d2)) (q (w 0xd141ae888698c3 0x10740e0841e910f 0xae20e0cdd30802 0x2d4419c4ded8516) (w 0x302660486809bdf 0x370a6fcc2ed0e75 0x2c2c3904dc3802a 0xada6fdc70d0e3e))))) (q (q (q (q (w 0x7442a54dff8632 0x38264b682b69c0f 0x1bc26eacdd51581 0x19d46f04e0d82ee) (w 0x384601a86369c1f 0x167c30f4e13886a 0x384a1c8c3910be6 0xa7a30fc7db0802)) (q (w 0x17cc1c94e138306 0x385e10b81e89c2b 0x18742f983c71b95 0xa0c14d4e198c36) (w 0xe4230fc61f1c37 0x1f9c4438207060a 0x6240c186e506c2 0x9fc070882b0c86))) (q (q (w 0xe943ed8435006a 0x187c200841d083e 0x187e0c3829e8723 0xe4632481c10722) (w 0x378270ec9650f05 0x324270fc37d06c2 0x60c3f34c918686 0x23723f3c18904fe)) (q (w 0x1fe2710c78b100e 0x380c3e387c118fa 0x27ea63ec33b1c42 0x18da701c5670b46) (w 0x7a2711c035030e 0xa0470880151baa 0x375601a8e23053a 0x1f4c3c48dff0f31)))) (q (q (q (w 0x11ec2e7827d18fa 0xd8444386b708ce 0x6040c381890c7e 0xa7c1d284730802) (w 0x107420f80d51baa 0x1f6c2008435006a 0x1af41ae868288cf 0x1ada24bc3a5092e)) (q (w 0x386c23346bd8d5e 0xe461c886490382 0xe9444386b71b91 0x20ac20e841f0312) (w 0x119e1b0840104fe 0x119a63ec1871055 0x3840718c7d0c7e 0x37261d3860a88cf))) (q (q (w 0x18126eac2e10e7d 0x119c0e04e118b8e 0x10041c887db086a 0x107c70d88868383) (w 0xe4620084750902 0x10d2233ce1d0f25 0x319e200841b18ce 0x1d2a393cddd0e4d)) (q (w 0xa045604ddd900e 0x11cc6ee87509c3b 0x280a711c401083a 0x1f1c712c5831ada) (w 0x11cc19d8e230fa6 0x388e200841d083e 0x389e19e8363110d 0x1b3a6f5c0311bd5)))))) (q (q (q (q (q (w 0x298c3a646cf8686 0xcc01781e494c7 0x388a6f5cdeb0872 0x38741954e298d9e) (w 0xe943578da30536 0x387620e841f1c26 0x3872715c16d0e45 0x38a40e084cb099a)) (q (w 0x5e43c94e1d8802 0x389438c84670f6e 0x107c239833b0ea2 0x100471184c7083a) (w 0x19240e08e1d0d9e 0x387618c8a308d9f 0x10e229dca2f0a75 0x185429f4e2381c2))) (q (q (w 0x18a2714c1b51a46 0xed43674e2d8b46 0xa0c4438d408d9f 0x1074246829b0802) (w 0x221e200841f1732 0xe2c0f3825107d9 0xd8c02886bb035e 0xe2a128c6950ca6)) (q (w 0xf0421c8d41805e 0xa041288e2f878a 0x221c14d8deb0306 0x2e6420e848d0906) (w 0x15fa128c61f0802 0x187e30583a7874e 0x221e28885a31a39 0x37d268ec3190c55)))) (q (q (q (w 0x13426f5c48d049e 0x1b146f5832b1b46 0x119424186af0d2a 0x5945624deb891a) (w 0x1a1410486670d3a 0x15fc35886d68413 0x94234ec5cf0c0e 0x94636781c10c92)) (q (w 0x942358c1b50a7d 0x117438b4251876a 0x2b161d28cc08d9f 0xbac5ac89d50f15) (w 0x1d4406a874b100e 0x2b141e284390e7e 0x34144494ac588e6 0x1dc4400860f1406))) (q (q (w 0x275470f894c9003 0xbac5ac8a030302 0x1d04239833b0b06 0xcec23988010e96) (w 0x19e46e5813b064e 0x100412883a50d5e 0x2b143a881c1099a 0x107c0e08b9904a2)) (q (w 0x19c233cc401083a 0xcc21c48018d52 0x19c41b180511992 0x224e0008e2f0d5e) (w 0x19e439f8ddf0ea1 0x107c5cc83a51126 0x9440e08401083a 0x25366ee8df88cf3))))) (q (q (q (q (w 0x107423984850a1e 0x19e426387510802 0x1d4a287c2510382 0x2ac41cd4679900e) (w 0x1d024eac49d095a 0x1da2562c73f159e 0x37d63bc87671c3a 0x173a70ec5d10a4d)) (q (w 0x16c44414e1f8c26 0x38c62b385269c5f 0x1f34719c5110b06 0xf2c3588ddd0f8e) (w 0x194271accc1078a 0xa1c70f865181c2 0x387c1a286429c3f 0x79270fc4010d6e))) (q (q (w 0x330c3218017002a 0x330c0da8e1e9987 0x224c35783931c3f 0x2e6471a84cd0802) (w 0x107c1d2833b08e6 0x38d63a88401083a 0x6ac0da88870f95 0x10e40188cc89c6f)) (q (w 0x19b431a80e30366 0x19b6128873e8367 0x165c2e58a770c59 0x38e60da86b10a7a) (w 0x94471ace350a1d 0x14447184e3b8382 0xe861d083869c63 0x38ea71ec2850b9d)))) (q (q (q (w 0x1cfa71fc1d90c06 0x10742398485129a 0x38fc26382510802 0x10e24a6c1d90382) (w 0x38f271fc0e306c6 0x299c3874e3d8be2 0x390e40787089c83 0x39160b581790e61)) (q (w 0x391e721898b0e81 0x391408f804b0715 0x3044d8873a9c93 0xf0421c80d51c92) (w 0x7045cc8cc1078a 0x107462f8e45091a 0x256c3a181d90802 0x1c1c0b986ce9c93))) (q (q (w 0x10bc20b8e490e2e 0x70425f80790bbe 0x256c62f874303b2 0x3926200841d08e6) (w 0x1d4472481d90cd9 0x391c39f466d929a 0x1abc4498e1e9c8f 0x132c128840102ce)) (q (w 0x12340ec81c1099a 0x1fec20f8e471c3f 0x1d0c12880790802 0x7640e0866d098e) (w 0x70433684c71c6a 0x1932336c1d904a2 0x2b02072c0e50d7e 0xcb42f881650cce))))))) (q (q (q (q (q (q (w 0x1afe15382a90d3a 0x826127825b0411 0x199c71ac05d02c9 0x7840f381930ce2) (w 0x64c1188c088327 0x17c4104832b0662 0x59419841938d3a 0x19a41c5805d03be)) (q (w 0x170c303857f0db6 0x64e0c985390a7e 0x1a7c3338daf02c9 0x95419583310622) (w 0x2940c982050406 0xf041e584390c6e 0x9444498cc1078a 0x317c0e08b9900f2))) (q (q (w 0x100420e848d12b6 0x3920c9c1d90cda 0x7a421c824f04aa 0xc00b801518c2) (w 0x107c449895b18be 0x19b45cc841d091a 0x76403c81c104a2 0x38d40f440e58802)) (q (w 0x181c12a821b0662 0x17b40b386691bd6 0x1e40728193099a 0x10744ad8c5f0382) (w 0x3960ec866d0802 0x33aa0b3c2ff0d09 0x331c331805d02ca 0x224c4ad81b30c7e)))) (q (q (q (w 0xf1421c80e104a2 0x2e6420f8e1f1982 0x1e420e848d18be 0x10040ec866d0382) (w 0x96c35f416581ca 0x540f481e504aa 0x10e43588165002e 0x387c66083c50796)) (q (w 0x256c62f8b99083e 0x394200841d091a 0x76403c81c10cda 0x1f4c71b87c480f3) (w 0x107c4498cc281cb 0x1fec2408c8f01ca 0x38ec26284c70982 0x10044a680790a1e))) (q (q (w 0x1e60ec82510382 0x39611a823113fd 0x181a03ccdd300f1 0x37d43bb41658b8e) (w 0x6ce03c873c8327 0x23ea0e0c27f1875 0xc520efcdef04c2 0x2fca101c33905c6)) (q (w 0x2802104c571032e 0x9b419c4251907e 0xc4617282d5062a 0xb544fa826d1449) (w 0x143e1468a1084db 0xaa333ca6b1839 0x22e43a5402b80f6 0x19b62e382988cd3))))) (q (q (q (q (w 0x1d0434ec9110e11 0x106a34fccc1078a 0xf1434e46bf86fa 0x15a45e9469d8802) (w 0x14d629a81be8eef 0x3212449c66d0c11 0x14ba4a6c80317ea 0x18b2512c5710b06)) (q (w 0x21243914bd38b2e 0x1c8c0b486f09093 0xc7c16d872297e7 0x195a604ca3117eb) (w 0x195e3fd84850906 0x123423284010d3d 0x330234fc7510ff6 0xbb4391848f0d3a))) (q (q (w 0x1a7c3fd84650e82 0xe9420f469d8cae 0x11942008cc10d3f 0x331a60ec6570ff6) (w 0x2124060811f0096 0x1c8c1e28c1501aa 0x307634e8657183a 0x30ee3a882d91421)) (q (w 0x1d8c3ac4c6182f2 0x377c0ef87988ec7 0x30ea3b1c0790ec6 0x1d246308763064e) (w 0x1fec25f8c1d0922 0x1dda34ec69d0cae 0xba45c647638336 0x1dde14580790e4a)))) (q (q (q (w 0x2ffc0d5853f0e99 0xf2c60a80d50572 0x12342328cc1078a 0x12443bb828b0ff6) (w 0x2cda3bbc4bf0ff6 0x1ddc34e4b37907e 0xc7c47e46578cae 0x195c56787508eef)) (q (w 0x195e39f869d097e 0x1a763fd84830e91 0x842419c0f11065 0x38025c6c26504de) (w 0x36945314c1d81be 0x386c31c4c3b9bba 0x100420f8ddd0696 0x1204359869d0ea2))) (q (q (w 0x11cc26284650cae 0x1d442398c3b0ff6 0x1d2425f869d0ff6 0x30ee0b987428697) (w 0x177c217841708ba 0x1fec1a58473097e 0x8b4683445d8e46 0x53419683310e12)) (q (w 0x13a425f86ce98c3 0x86c33581908d9f 0x5c30386310a2e 0x216414d829f0b8e) (w 0x330e03c80dd01b2 0x30546618c610d9d 0x105c66083c508ba 0x119423985df085e)))))) (q (q (q (q (q (w 0x12341a584e90cae 0xa2420f445d8ff6 0x13a432b84011ba2 0x117622e87090696) (w 0x17dc3a18d1d0e81 0xcc2630c7510d9f 0x86436a807704a6 0x192c32c812f027a)) (q (w 0x336c14f80170c72 0x37406c8c6102a2 0x107c66083c50872 0x119425f84010e12) (w 0x124432b834b09d2 0x1de3fd845d091e 0x94e0bc816d0e55 0x30ca22ecc1f0f29))) (q (q (w 0xf0421c841f1a82 0x11942008cc1078a 0xd2c03b810109d2 0x192e32b87fb091a) (w 0x19663c484731c41 0xd8416d8e2f0f09 0x14141f18659070e 0x11cc25f864b0f12)) (q (w 0x1fec1a580771c56 0x2ffc29c874c80ef 0x1cf414d827d0b96 0xf141e5843901aa) (w 0x119403c84011982 0x123403b834b09d2 0x1d42325c6570ff6 0x12fc03b864b1812)))) (q (q (q (w 0x14e453140778e46 0x1d4466083c50796 0xa6c2e584e9097e 0x124432b834b08ca) (w 0x1de3fd8077091e 0x1da1a5c5350b9d 0x1de3a98657076a 0x1c4229ac19b1449)) (q (w 0x27ac3a1464b9bf6 0x196664d87088caf 0x138a531c31916cd 0x3026518891907be) (w 0x1fe2065c83f0195 0x201c46b4c618b16 0x120c3a882ed0802 0x1c8c03b8c6708e6))) (q (q (w 0xe4403b8c67090a 0x1f6c21a803518ce 0x20fa1c8c0770802 0x35432b48d7914a) (w 0x2e438346578e7e 0x1f5c3bb87228173 0x1f6c06a84910e82 0x32c175875098cf)) (q (w 0x1f6c06a8c670e82 0x1cfc03b87fb0d86 0x20ba633c0770cb2 0x7b44da482f8516) (w 0x15b42d18547182e 0x47c1ad83610e9a 0x30439141ed81aa 0x124442481b303da))))) (q (q (q (q (w 0x20de126883683db 0x1f6c20081ed0869 0x1d2a0f6c73f0ff6 0x10045ac88499a02) (w 0x7b43a884730bee 0x1fec03b839118ce 0x1ee460f87b683db 0x281460f87ca8723)) (q (w 0x1d3460f874a940b 0xd6c36183610686 0x1d04200841f086a 0x196603b865900ee) (w 0x16e2361caf3185d 0x319e2b685a304de 0x30ca502ca050f11 0x100420f80350202))) (q (q (w 0x196403b87db086a 0x1de3a981ed0802 0x1b9a0f6c4850e75 0x19665ff85d90ada) (w 0x2ffa373c9e313e9 0xc1c1a549e38516 0xd2e15682af0c26 0x1c8a64dc04b03ed)) (q (w 0x379403b82df1342 0x21f2661c73f0e86 0x8dc439847b06c2 0x369c21a8b1d078e) (w 0x1dc20085ed0fb2 0x7dc6dd81fe998f 0x6fc33d8abc9a0f 0x14dc11a80371b4b)))) (q (q (q (w 0x100421c8cd50562 0x1e403b8301099a 0x36ee1a2841e9b5f 0x3692689c3451a25) (w 0x351c1e38537046a 0xd403c83010c3a 0x1dc3ed8401086a 0x1d0460588489ba3)) (q (w 0x1c22424c4010366 0x344c20f4c0b9c02 0x132c6f2c4011bbb 0x36406e8ddc9bd7) (w 0x132c2008c0b0e12 0x1c62605c077099a 0x1c8a6eec71b183e 0x8ec0fb495b92b6))) (q (q (w 0x19c41981c91112 0x1d443a5800f0336 0x1e22419c0c5016a 0xd0c41988dd0a6a) (w 0x256c200841f0676 0x3060d988490182 0x19446f245359816 0x38c66180770602)) (q (w 0x132c26685351b5e 0x167a29ac0771986 0x278c38d4833846e 0x1ad463748498e1e) (w 0x389c5c5809312b7 0x212c06c83450686 0x2a140d983611092 0x100421a803501aa)))))))) (q (q (q (q (q (q (q (w 0x1dc66185350fb6 0x20f444440938182 0x374404940c185f2 0x24e39f8cc30a6a) (w 0x1d443a1880f12c9 0x119e23387c48367 0x141229ac21b0531 0x86c0c8484987de)) (q (w 0xe2a605c29f0c0e 0x4f4017815507da 0x389c09782190872 0xa0c14081911a26) (w 0x1e4200829b053e 0x1a5435d84c70126 0xe4c33986970cb6 0x1dc26684cb074a))) (q (q (w 0x1d0a10cc343068a 0xd0c60543ed9312 0x17b40498079068a 0xe941c9867300ee) (w 0x196e03b84cd0996 0x13346e582190365 0x196c26384cb074a 0x294c19541b380ee)) (q (w 0x1fec0d9884a8433 0xa245c541b38e82 0xe941c980931c02 0x1c2403b84cd0996) (w 0x6ce3fd81b31096 0xb9c3e5465b998e 0x19ce0e587350f2a 0x2aaa34bc0351865)))) (q (q (q (w 0x13a424b86730be6 0x15c42c18e1c8ce7 0x2af465646bb96b2 0x1a5c24b83031716) (w 0xd841a283a51c32 0x11f41198c32892f 0x125c1a28035074a 0x100421a80771a06)) (q (w 0x13a404981b30fb6 0x117622e89788467 0x11f43738a131c85 0xd84502845d0ce6) (w 0x13a41d283451a06 0x100421a835b01aa 0x6cc03b87db0466 0x24a119c84b0cb6))) (q (q (w 0x10d43ed80351866 0x212c22ec1b30802 0x284c6ee44978202 0xd6c1b0839108ea) (w 0xd0c20084351a06 0x8cc03b83a5068a 0x1d040d9884b092e 0x117420f41b38ff6)) (q (w 0x6ce0d984010c92 0x184c2e78d010d69 0xd841a582ad0cf6 0x8ce13f84010866) (w 0x190c68983a10725 0x8cc21c8dbb01c2 0x6cc20081c100f2 0x1dc26684cb0126))))) (q (q (q (q (w 0x344c321895a80f3 0xd8442583450686 0x70413f80771a06 0x1f6c07088950802) (w 0x1de03c81b30126 0x1e626584cd1a25 0x1de20080770839 0xb4a049c1731311)) (q (w 0x48a0d9c98704c2 0x1d3a119c16d08b6 0x38244ec426180ee 0x6ca1a5c28b13b6) (w 0x30fc47d41b382e6 0x1176241893c8723 0x2a400480f101a5 0x125e444895081a7))) (q (q (w 0x7fa1c8c28b0721 0x65c48446139a36 0x196e26387da8c93 0xe6a339c5a70a91) (w 0x2c9427c4697893e 0x1ad606f815f1222 0x1422373c16111d5 0x16b42de489587f6)) (q (w 0x2224306826511d7 0x256e1d183869213 0x25e62c185710a51 0x7f410082391111) (w 0x2aae0a88104940b 0x1f5255ec45b0bd1 0x1b46574b25897e 0x30ce47385289817)))) (q (q (q (w 0x30fe16c82e11421 0x2816605819b1409 0x30f232dc0df0cb5 0x9c4734c0b81be) (w 0x1f62473c52b0a52 0x5c45d44c6f898e 0x330e1f78908995f 0x281660385711409)) (q (w 0x26ca603c51112f1 0x2e343094cc7897e 0x196414887e907b6 0x862309c1cb17fe) (w 0xd6c21a42198606 0x2ffe2cb854c8cb3 0xdd26d7cb8b0725 0xc043fb4dbb8b5e))) (q (q (w 0x374600b88589b97 0x14f26eec97b001d 0x8e40eb4de58866 0x123423d86529bdf) (w 0x16fc1f78d1a9beb 0x38061da87409a37 0x232270ccc770e91 0x12443834e1d848e)) (q (w 0x38864b0874a9c3f 0x38be1308e2b9ba6 0xe1a5ffc35b17fd 0xbec0b34e3587c6) (w 0x2d642e8897882cf 0x38de339821092f3 0x1d2a71dc013053d 0x61c3f34dd39ba6)))))) (q (q (q (q (q (w 0x38a671484348fcf 0x107c23a8e270869 0x100426380e1083a 0xe323edc4c70fb6) (w 0xfac4de4e2787ce 0x390e2b58760937b 0x391e172831516cd 0x1b82724c46b0735)) (q (w 0x37c4904e4b9c26 0x393e2d58c289c9b 0x3922728c2db05de 0xb9446a4e49876e) (w 0x160c2b385270a52 0x38ac3a748d58a22 0x314452d85b89c57 0x27d252dcb5b0b46))) (q (q (w 0x158439e4e538b4e 0x4443094e558e96 0x152272bc1cb03fe 0x15843aa4e598b62) (w 0x66c6034e5b8ee2 0x1d7c17088d4980f 0x2f0c1ba48d596ea 0x33e42c183d10e32)) (q (w 0x27d42d385bf0b72 0xb5417288e504ee 0x23543a6842f1787 0x38bc2a885650abe) (w 0x156403b4e2f9c56 0x38be7178e2b1cbb 0x1c2726c1b51c99 0x37c3a04e5f8076)))) (q (q (q (w 0xcec64b86ba9cc3 0x392a64bc4011096 0x394c2dc4e638452 0x1e0c3c28e658b06) (w 0x325c3e04e6784ee 0x53408280d50c26 0x15442178e6704da 0x159446a855900ee)) (q (w 0x38ac60e80770abe 0x88c69a48d59c5e 0x160c60ec5110a52 0x235646a8742992f) (w 0x2e3416282c30569 0x319e2c58c669c5f 0x239610888e51cb1 0x39662c5821f0b71))) (q (q (w 0x16da733c2390b71 0x90c7334e698b5a 0x39ae0a887309ccf 0x16e2736c1ab17fd) (w 0x2b0c1084b6396c6 0x2e0e2b38b829cdf 0x39c661485b105b5 0x12e62c784b90c1d)) (q (w 0x34d2739c6af1b45 0xa6269ac60f0ba2 0x13408447e78fce 0x39d64338126809b) (w 0xbc273bc2810ca5 0x88c2964e798586 0x26062d889809cf7 0x79a73ec1830531))))) (q (q (q (q (w 0x18c0074e7f80a2 0x285e1458a169d03 0x343a67fc44d19fd 0x11246a54d0f8516) (w 0x208609d88209a97 0x34ea447c557111d 0x85c2c04d3b889a 0x34962ad8d248b03)) (q (w 0x32a2287c28b0a1d 0x15b43094ca98372 0x32ce2aa8cb28c27 0x3a0e3dc8ba30e69) (w 0x3a165588cbb100d 0x56c743c05b0215 0x3a2e2ea82bc9d13 0x307c30983db1b31))) (q (q (w 0x61c14e4d9999ce 0x5640af87069d1b 0x3a460ac8b4c9d1f 0x482749c23f110d) (w 0x2ea43774e9580d2 0x52a74bc14d02b6 0x395403b446f88de 0x154c3b04e999c56)) (q (w 0x31ea645cc8b0ebe 0x39b430e4c7b85d6 0x3a6e263888b1a8e 0x196625f86590a8d) (w 0x19ca74ec3011d35 0x14444448e9f9cce 0x176415b4ea18b06 0x154460e8b749d47)))) (q (q (q (w 0x3a845ba4c1d8b06 0x1dc2a88e99183a 0x319c41f4c1d9c56 0x228c4724c6798a2) (w 0x19644d948a3971a 0x10043a985f70b46 0x196671580770aa2 0x30bc239837b0835)) (q (w 0x12fc21a835b15e6 0x17443a98c511366 0x307403b84010cb2 0x154c3e646599c56) (w 0x2cec03b48e58f8e 0x196671586590e96 0x187240ec81d0f71 0x17642cb82bd05f2))) (q (q (w 0xd6c06a854b0a9a 0x2bce263888b086e 0x157c03b4b3b8f6e 0x1edc74e87829d33) (w 0x1dc2a884011d32 0x72c74c8b3a9d3b 0x1dc2a884011d3a 0x38ac46a8659183a)) (q (w 0x2cee50e80768cb3 0x283a74cc5590f81 0x160c5c1888703d6 0x93445d85c083d7) (w 0x60451248bb8662 0x100420f833b053e 0x107e39f8dd3183a 0x21a2507c5590f09))))))) (q (q (q (q (q (q (w 0x1da434c2a5188e 0xd6c3614c479436 0x100420e843508e6 0x26cc25f8c51183a) (w 0x1b0e7158c470bee 0x1ad2623c4851bed 0x311c20e46b58802 0x1dc20086c3103a)) (q (w 0x222a361c41f1c56 0x57c425810b06fa 0x154c3994c478802 0x23545d182ed1d06) (w 0x107c7158077103a 0x289232cc6590d86 0x307432c819b1b36 0x157c74c4659883e))) (q (q (w 0x20762af87188d87 0x169c6098d1b19f1 0x2356444820f04ca 0x12742568cc30735) (w 0x19646e9819b12f2 0x20fa20fcc1d083e 0x12b662885a31cb2 0x41232cc2830539)) (q (w 0x63c36a497981b2 0x2bd2512c14f053e 0x159c64b4ba386b6 0x96012842c9827) (w 0x222a60ec41f0e89 0xf941c08a13080e 0x398c4fa4c9780aa 0x33e617387229987)))) (q (q (q (w 0xcb414d82f91261 0x346e13e82bc9263 0x27d414d896d039e 0x93c36a4d9b85ca) (w 0x61c15b82f90656 0x384c14d829f04fa 0x21b460987929ba7 0x61c6f04dd39ba6)) (q (w 0x3546e08dd29bc3 0x374e39e8c9f0e7e 0x1d9c4368c130f05 0x366a6e9cdd30eae) (w 0x1cfc64f8d9b81aa 0x330a715cdd30e7a 0x38ac3ab87671b82 0x304c38c4cc39ba6))) (q (q (w 0x1c2c386829f0312 0x8ec1084cc39986 0x31ae0e58c6a9ba7 0x5445558d570659) (w 0x42c12687dc9557 0x57c3a447dd8662 0x72c14f81810fba 0x1e6c3ff8af29aaf)) (q (w 0x1cfa715c7690f22 0x72c6338e2b1aae 0x1f766b687dc9aaf 0x244a497c92f1555) (w 0xbe42cb854d0fd2 0x2bcc2e287df0c2e 0x355c6614913898e 0x12a4258872c95e7))))) (q (q (q (q (w 0x1f760e587dc9aaf 0x1532715c5d1185d 0xd6c0fd85050b6a 0x1fcc21c804b097e) (w 0x1d2a21cc5cd020e 0x294c1238a2519ce 0xb0c3a983230656 0x35406e82bd05f2)) (q (w 0x9f42e381810872 0x24bc6ab829b053e 0x1f740a6841f0396 0x1c8c1138e708873) (w 0x355c21c85f70c1e 0x1cfc0e5841f125e 0x10e65798cc30e86 0x63c64983471069))) (q (q (w 0x16d614180a6831f 0x10e23eec3ab06b1 0x41221cccc30ada 0x1cfc136814d1b36) (w 0x10e63a08cc30872 0x20d65d481550dd9 0x244a21cc4390e11 0xad2497c1cb0ada)) (q (w 0x165c17c854f0bb2 0x10ec40b87df06b6 0x34bc6a44af3886e 0x36a406f8cd50b2e) (w 0x39b440b4ba981be 0x1cfa661c8af181a 0x10e621c8d2f876a 0x355e14f82150661)))) (q (q (q (w 0x330e26380df1985 0x3a6a6cdc2d51549 0x10ea6d4c4c70fbe 0x396607182af006e) (w 0x7a2731ce970659 0xd3c1cd4e6d84b6 0x383e31a8e0e9ce3 0x132741c39f0711)) (q (w 0xbf4560404d81ba 0xe6a74bc331065a 0xe5c27141318262 0xb1c17844e3872a) (w 0x3a6e20384369d33 0x53441a4e9d8996 0x34de2048d36906b 0x337c27b8a3514f9))) (q (q (w 0xa662e6829894fb 0x18740d58bff1115 0xc0426388750fbe 0xc1c0d6888c9d43) (w 0x264e4c984349d4b 0x2472753c0230271 0x3a2c15e860f0522 0x1f7c4c9861c923b)) (q (w 0x29260718a489327 0x142404486c916bd 0x395a754c4570952 0x15b4754814d1162) (w 0x1cf443883309d57 0x21c67548177029a 0x3aae21c842f1d56 0x72c7548e2f1cad)))))) (q (q (q (q (q (w 0x21b43c94e2f8ada 0x38bc6098e578eb2 0x3ab60bc89649c5f 0x10e42178eab1c5e) (w 0x204c5a687529c5f 0x3aa40a68e2f0e82 0x25b435148138872 0x1cfc40987488d47)) (q (w 0x109a717cc1d1027 0x9fc64c4eab816e 0x3abe646874a9933 0xed4308830f16cd) (w 0xad2758c74316cf 0x172421a4eb38bb6 0x1c141f985bc9d6b 0x3ae60ba83389d6f))) (q (q (w 0x32da75dc3eb0de1 0x318428982f1058a 0x32de250840d100e 0x302275ecb290855) (w 0x16f2604cc51196e 0x302265bc58b043e 0x302648c85ab05b6 0x27a275fc58f0735)) (q (w 0x24da760c2b50356 0x15ac3a64ec382a6 0x1aec2fc8e709d8b 0x17344d546bb96b2) (w 0x1c22763c1b5055e 0x3b1c39e4ec997ee 0x390a763cec901be 0x37c176890b1256)))) (q (q (q (w 0x2c2e7648ec71616 0x2c2e58589d10e81 0x3aa2721c3b30859 0x226c5474ec782f2) (w 0x15dc3b98a0d1966 0x1dd472d87710eaa 0x226e436874a8eeb 0xf7c2de4e5b8e7a)) (q (w 0x21261f7884907bf 0x14b62968d790855 0xfbc2de85ad13e9 0x23aa6bcc2d5154a) (w 0xb5616a89f5154a 0x26ca475c83f1811 0x5dc7544ecb89ae 0x17c02e87210e0a))) (q (q (w 0xd84712833b0712 0x201c3bc87650f9a 0x3b362548c1316ea 0x1d4a767cca10e81) (w 0x3b4606484570d9a 0x4d400580bd1d79 0x2ac41cd840d08e2 0xb6475ecb1f17fa)) (q (w 0x12a41768ed10e42 0x3b4e0148c009da3 0x176c366878b16f2 0x32422b8ba716ae) (w 0x393c44446cd8952 0xbac36687210e1e 0x2de47698b568d9b 0x393e06484570516))))) (q (q (q (q (w 0x12a41768ebd0ec9 0xe6c26b8c3e9d7b 0x24aa61fcb1f1562 0x30fc3cd873b02a2) (w 0xa9406f82d91d7a 0x274461f4ebd85da 0x28f41514ed38ea6 0x1fd45ab85db0b12)) (q (w 0x147251ec4a913e6 0x24da0c5c18b068e 0x202c390851d82a2 0x14543018df31012) (w 0x174c5d382e1100e 0x27a276ac4a916b2 0x265e1b0843b132e 0x84276bc4070fa9))) (q (q (w 0x17ec3248b8d17c6 0x19262b885830ba2 0x341a5f1ccb30e35 0x70c41e896f1cbe) (w 0x82c13b8a2712da 0x341c69787409a0f 0x397e2178ec713ea 0x2276364889d0fe9)) (q (w 0xbc420682c708e1 0x5b458f8c610736 0x12a438687791d52 0x2c7c1cd4ed9876a) (w 0x139c1fa85009db7 0x115c3648edb0736 0x135c51844e78952 0x2c7c630883f0736)))) (q (q (q (w 0x139c25487210e1e 0x18b2273c42f1db2 0xb1c10885ab1aee 0x35de20684d708e2) (w 0xb1c1788e510e81 0x12a4630840d08e2 0x1f3276ccb1f0736 0x16f42b685971966)) (q (w 0x3b643a94edb98fe 0x2c05e84229db3 0xe6c2068471026a 0x222410782ed163e) (w 0x32444e420f8952 0x42a211c4a908ae 0xd6421582a11936 0x1fac3c58a170386))) (q (q (w 0x9942548397081a 0x16241fa8eda913b 0x1c840a8889d0736 0x1f1c3cd873b0846) (w 0x222413282ed041e 0x227633b86de841f 0x1aea50bcab10ea5 0x31544ae46498c92)) (q (w 0x2e9c4128e989937 0x115c254840d08e2 0x6d41b089249d33 0x1fb45d38e78924b) (w 0x14040b683d517ae 0x3b6e26e84570112 0x35244ae82f917a5 0x2a40684bd381be)))))))))) (q (q (q (q (q (q (w 0x3b7e0a8810a9dbb 0x1e52770c86d0ed1 0x1782771c71b1d8e 0x2f645fd4ee58ade) (w 0x2f662548e711d7e 0x38a25fdc4bf0875 0x6d41b0856512fe 0x37c5fd8bd292ff)) (q (w 0x2fee723874297a7 0x1c8a714cced0e79 0xbb417c8ebf97ce 0x3b9e3a6873f18a2) (w 0x30a2714c74b1c52 0x1cfc1758cb30b2e 0x396c3a48e290e82 0x396c3a48ee717f6))) (q (q (w 0x27443b84c2997f6 0x2fec7148c290f06 0x2592614ce5b0e92 0x3aec27b4e2982ea) (w 0x3bae64687649dd3 0x1734776cd090379 0x1cd40a9871a9ddf 0x396c6ef873e9de3)) (q (w 0xf9c24484f89de7 0x3bde127832e9deb 0x3be651a86af1c09 0x146c1bc85c91115) (w 0xcc42c082150a3e 0xf9444482290ca6 0x56451a8ef509ee 0x1d9449c8725150a)))) (q (q (q (w 0xde62af842f0c06 0x13dc1f28ef90e45 0x147e26382ed19be 0x147c2c0c1590e45) (w 0xde43a984c7150a 0x396c779873f05da 0x15c0c243799852 0x167c36e86350cfa)) (q (w 0x18746a38d03046a 0xc0469b80e30fbe 0x147e5428ced10fe 0x1d22392c05d1cd9) (w 0x3a1bcc74b06f2 0x5344b24c299d56 0x3aae5fd87529cdb 0x321a475c8eb0ecd))) (q (q (w 0xbb439f41db83b6 0x1344bc8a9a990f 0x282a54dca851c0a 0xcb417e861503b6) (w 0x13340edc50d0662 0x3bda505ca9b0996 0xd8471a4a9b8606 0xcec738855105aa)) (q (w 0x304c2968d350ec2 0x174c2fc82e505c2 0x34d62c18b590ba2 0x292469b83050fcd) (w 0x20c27b47e784fe 0xb9c16a83e307e6 0x2dec55b87e49493 0x1f9c524877b0f2a))))) (q (q (q (q (w 0xa5c7128c131ce2 0xbe42fc858319ea 0x131c5ac85eb0c36 0x283471a47e79d56) (w 0x14b4552833b0b7a 0x160c17082e51826 0x2d642fd85d30ba2 0x16f41f98e709493)) (q (w 0x1bdc064826b0856 0x55e48581570e22 0x16f413583eb0ded 0x306c0ab84f707c6) (w 0x29243b482ed1112 0x17e430b85970fce 0x160c5ac85d30bd6 0x290a0abceab098e))) (q (q (w 0x623f3c58305aa 0x1d0a00cc09b044a 0x11cc27983e30fce 0x159475584c702ae) (w 0x3a2a0abc3790e7a 0xbe43ab80d50356 0x186c40d87e516f6 0x10bc40589390ec2)) (q (w 0xa623f3cb750bd6 0x334c5bd87d503ba 0x10bc3e683610712 0xf8c12685bc83bb) (w 0x1bc214cc4f70662 0x9ac378490b87e6 0x32dc2de82f105b6 0x165c14c81611216)))) (q (q (q (w 0x1f9c0ee84c70c2e 0x389419d8e7116ea 0x145430182971826 0x17ac2c18807064e) (w 0x7765ac85f90bf6 0x9ae50182a10855 0xcc4126825b1d6d 0x5641358e710b5a)) (q (w 0x202c3bc88891be6 0x201c2c185150c06 0xa865ac85f90ba6 0xa62178c1dd0e7d) (w 0x131c30b85970b02 0x77415082f105da 0x7762c18b590bd6 0x16f41cd85a90ea5))) (q (q (w 0xcc427c824d07c6 0x12842c18aad02b2 0xa660ee84730966 0xa64263858109e9) (w 0x55c0ee84b708e6 0x33ba0abc74906f2 0x32421541dd836a 0x13dc64b810a8533)) (q (w 0x4409e42a199be 0x1b0424c40118216 0x14e0298b8a827b 0xbc62638c7309ed) (w 0x185a1bcc2550661 0x17143ef842b9066 0x12ce35786e30933 0xd842e486670875)))))) (q (q (q (q (w 0x11e427a46c18faa 0x13a40ab47e78982 0x101c43d8cb09017 0x2dec3ea81b90b92) (w 0x242e72985be9067 0x202c27480491a5d 0x13dc1f1890a9273 0x29260a683389217)) (q (w 0x1d4a556cb670ea5 0xf9c1c94ab79c8e 0x1d04497874c9837 0x29f433b86c118e7) (w 0x38a43774cb783b2 0xb9c1f58cb70e52 0x243414d4cb789ee 0x32dc0a6833905f2))) (q (q (w 0x202c13b8939155a 0x202c27480490e7e 0xce412289f49273 0x9b43a04aad813a) (w 0x3b9c3a94cb7829a 0xf9441983b50e86 0x20ce27b8cdf1272 0x1c8c16d82291449)) (q (w 0x20cc3a1874b02b2 0x33be13f8e591272 0x1d0c39f81591bed 0x33bc41989391be7) (w 0x12ce20384b29067 0x8d43ea8d031b49 0x351c30e87df01c6 0x7643a1830110fe)))) (q (q (w 0x38e41989391016 0x1f9401984091bd1 0x20ce5bd87d50d82 0x1e6c3bd8c670f2a) (w 0x24e4080880b03b2 0x1ae4638487f81c6 0x1f5436084070cea 0x1ae660487528ceb)) (q (w 0x1ae2633c6c10f99 0x13a4217832d05f2 0x31c643f8939052e 0x1ae63a08bf50d71) (w 0x31c40ac8bf58ea6 0x24e4274842f052e 0x638c87f01c6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,3173083187703512612868),(8,144131132739493893),(12,62871669684264296399380622),(18,8117540287062857785477),(21,59243416400319521383055493),(32,126457663250575),(36,8265100717857529208985),(38,391835709717291015),(41,15089828488003660734473),(59,66527433515093),(60,38386900045998382567800838),(64,108313439240333),(65,85771571437601),(66,436900846606229533),(68,1013430876934627488),(73,123708011634845),(81,1270064574820999191),(88,968373436022988947),(92,6678405983748827086872),(96,9334876759545986859071),(101,1148518521837527190),(105,7822243731756700311687),(107,34088551653395),(113,42041460283496299674192308459199455287),(114,69827377356839),(125,67103352950441142543122578),(149,30238717452307),(152,75566055071188231870718099),(156,66498963579883003948712076),(158,37480131907821365579317276),(167,6778429485),(171,9335061424722827747415),(178,8389492787),(179,1819489987813892140),(194,3837377666631099293704),(197,468429893160738821),(199,57181383073797),(201,67102024384000181699788852),(217,1013416031312748701),(222,17531416839961858464342022),(224,391858251249393671),(237,1416262034054337587189520098054239030362841120),(238,4058752127205888040982),(239,1148524019999645856),(245,1148557008704413865),(246,9371648620262064889941),(247,9408852905719624155286),(257,1148524019664027805),(260,125907236135081),(263,42041460313224997640678509976753258583),(268,69827176177711),(270,105015844151461),(281,9187491944945446731924),(293,1013431975707672733),(296,140202632208556),(297,1013398437112578076),(299,572024230267854903),(300,35737148063761),(304,136346421878869),(307,106115355779217),(309,626468994951359377009343496373),(310,1139516820879122592),(312,1787959290313760772),(324,4630945797),(332,8117526774614708363417),(336,4685909895568966287385),(357,140202632241307),(359,8302007727800557535380),(361,12953436317),(362,1139540462057152705),(365,16979968157),(376,572010484829118496),(377,1135012671294636187),(389,1432213955031851062),(390,4648867771589467684908),(391,106115690905654),(392,1148557006153785504),(394,140200686117036),(411,1139534415213011140),(420,68726255427661),(421,1144014922813980820),(441,35737148006417),(444,35737148137504),(456,106115154485417),(457,224306412503116),(464,468425493705179204),(467,1639370194458026028),(471,130857454641328),(474,450613),(476,68725986533393),(484,38387453479846891496267846),(486,224854020571180),(487,161084493905996),(495,1062972121566273712),(500,563003284902903825),(502,100616052645952),(507,123709689569425),(527,16979255381),(529,9335065928325005746329),(533,110621398517228527652814911),(540,1139537711398584407),(549,16711868629),(551,136904768757975),(558,4686035998007800537120),(563,8412435941728367149110),(567,67405731997284298554245260),(568,9408852908469007302810),(586,29017651170518961356374044),(587,58035486812987758201766036),(588,13503588675189469765710),(598,1148557008771539127),(601,38387158331941712344760396),(604,1139548160047816861),(617,4649007398023202455628),(625,123160269340877),(627,5132006767124451856209824027697176),(637,8302003222551192674454),(647,9408979010356273127603),(654,35736879603737),(655,314468205776462259270340501545),(662,39216871107069651019518920144064970920),(665,4095641109555126394930),(666,59926940893229),(669,2231322579063310783879495375011844),(672,999917878961823879),(673,77078245421935184387170482),(693,2040039),(698,2039977),(704,85768417058849),(729,1144045712428294318),(730,369324308247527443),(752,136904768757973),(756,16711876777),(768,1017933926403367090),(777,1040449173949063318),(783,13429792690595730858028),(792,213856219611140),(793,436900846605959197),(794,216055242866692),(795,1992356458997280194564),(796,218254266122244),(797,50583239565348),(798,213858904293420),(799,222652312633348),(800,3318039),(801,224851335888900),(802,959366236768223379),(804,9335183030712350187689),(805,5608377720134768689176),(807,3252503),(808,47832917008403),(809,3320765255823988736044),(810,3350807),(811,1148518514588811287),(812,3557064723),(813,4685909891720541560857),(814,3318043),(815,3350811),(819,727940178971584252433408524311),(820,125350500278354),(822,8254824484),(823,3252517),(825,1044962122311000230),(826,168797336046051631798424677792044913328156),(827,3252519),(828,139103590645886),(829,3350823),(830,216057927548972),(831,14646976032994075500562),(832,217707194990636),(833,213861052039244),(834,222105241501740),(835,990910129817165977),(836,167679415926828),(838,121332028120386471392262094857),(839,3285297),(841,222852783928976735628062687248),(842,216060075294796),(843,1013431426019328157),(844,3187007),(846,123153691631701),(847,51132995616845),(848,3350847),(849,1040437629076996246),(851,3252549),(852,3318085),(855,222657145061452),(856,4058752127206894788649),(857,217709342736460),(858,29319845718424221232062489),(859,222108194734179),(860,42374274369935740311803620009892560924),(861,9335083946572275892393),(862,3763586205431351590988),(863,414377900465774601),(864,88859885128365020432220200),(865,126459139006569),(867,3318111),(868,139102919524565),(869,6644211748),(870,5132014198391723232206199909171224),(871,1148557008099082294),(872,140202833862860),(874,238716071970914308),(880,238716071971201030),(883,53332488495121),(884,626466878999079603339101806748),(885,1071984270032773325),(914,468410098126192657),(915,47153641555681391724101660),(945,1040457421158785193),(949,689132662241525788),(954,5030607103039098878691669545746457),(955,1148522920622334109),(1002,56631157776466),(1003,104465887043734),(1004,69827377741886),(1005,572010484829167671),(1006,125358352932996),(1007,69825297276990),(1008,9408812373322977894598),(1009,3837386676579804168214),(1010,56631157776406),(1011,436899197472735261),(1012,1071984270166614182),(1013,47832447057945),(1014,140203706269907),(1015,9408969986663605567636),(1016,67624126308374),(1017,51682885394454),(1018,9335115471769868869780),(1019,34088551882774),(1020,140204713017564),(1021,6174728277),(1022,99516071190662),(1023,679989),(1024,2662693),(1025,495453140528439366),(1026,8117540287063797440665),(1027,140204712960220),(1028,8117432152838212714560),(1029,9335011860384760733783),(1030,192970331111500),(1031,106113677860960),(1032,7969682573058013659200),(1033,76776124638478873618284631),(1034,468429892288667684),(1035,572017632124526614),(1036,572008835561603134),(1037,572024229194113079),(1038,1026904286045216792),(1039,106113677860892),(1040,88521223381056),(1041,100617461989524),(1042,9335025395928627650713),(1043,86321931657268),(1044,3172948079714691497988),(1045,3691421732),(1046,9150274193224595308596),(1047,824258248953741447),(1048,117110136283270),(1049,31435871762645740062834712),(1050,557140121178661710935707852824),(1051,105015239254048),(1052,121510330744989),(1053,15089679859869974413318),(1054,855784546259771542),(1055,140200551833772),(1056,9297843613625530097688),(1057,6641553030194527731764),(1058,1044941227764777096),(1059,725165861937872960),(1060,8707876633667238756512),(1061,5839167556),(1062,68010047053911997807755400),(1063,69825498669118),(1064,7969961814377993674887),(1065,1139534415481462938),(1066,9335065933273479381197),(1067,139103053660317),(1068,5704810549),(1069,139650796011687),(1070,8043753310768959438996),(1071,572008835561537558),(1072,118207768879236),(1073,7969862734086948462728),(1074,84122774044758),(1075,100615582834820),(1076,76773541869104381845233790),(1077,68727664812061),(1078,6778429481),(1079,117108257235078),(1080,9335065928322455380033),(1081,8523849820),(1082,571992890495352870),(1083,707149264137011332),(1084,86321931657350),(1085,4649079455616703496238),(1086,4095636601008770613294),(1087,344403642642401688442767886241401659908160),(1088,38387195238940657437827113),(1089,140204713033950),(1090,83572547723273),(1091,140203236565158),(1092,16980025518),(1093,572010484829143110),(1094,34088551882790),(1095,463926291520200745),(1096,468429892288651341),(1097,68725651185700),(1098,1013430876934242449),(1099,1139534965237235890),(1100,53332018872349),(1101,15301255209),(1102,3006759),(1103,1026926273861558336),(1104,1044961022799618244),(1105,5172603778516096750461322916217001),(1106,130857454665901),(1107,136904768676053),(1108,9408974512256620175567),(1109,71939646538214769784389806),(1110,140204578291884),(1111,4685909891719534927897),(1112,11878801440),(1113,1071984268622176288),(1114,83015275585544),(1115,454892702174330905),(1116,55531511914578),(1117,8707908091236946812960),(1118,69827377856604),(1119,130300517498972),(1120,68727664812117),(1121,69827377766485),(1122,2140029502323630850052),(1123,6778749013),(1124,9298230997419579277484),(1125,70126147164337935236169813),(1126,468429892288561160),(1127,454910296306556953),(1128,116562259910788),(1129,1017933926738911410),(1130,626467786099349257220953309353),(1131,9408911461860494532791),(1132,4095636594410358423596),(1133,10133700633),(1134,1026920776303419446),(1135,563017029805252677),(1136,1031423831812767891),(1137,468400752277372953),(1138,9371981942711529709673),(1139,8560320698774942154901),(1140,137997098778716),(1141,42374274369935740311803620012979568692),(1142,1007669),(1143,8389361717),(1144,1126024165750956179),(1145,4058752127206357917734),(1146,68726725247061),(1147,563007134804615245),(1148,468412848717242393),(1149,12953493678),(1150,12148129949),(1151,8389361747),(1152,68725651447876),(1153,53332018757661),(1154,1139538264443338916),(1155,46733808017444),(1156,9335047911177784303785),(1157,626467786099205121136518742048),(1158,69825297104947),(1159,563003286043729945),(1160,391858252256043033),(1161,70126220757660545743331415),(1162,122602056810528),(1163,247715573369208839),(1164,140204713033918),(1165,6715317457704702353462),(1166,5131994381376608113087519202181270),(1167,38387896237737305700835372),(1168,30240126844950),(1169,117112149426308),(1170,463918594066292761),(1171,8560320698775009263749),(1172,47833453846550),(1173,22542136057878),(1174,8389361715),(1175,8523220013702877814871),(1176,824241199543394336),(1177,7674624745369370738828),(1178,8449599696438547349637),(1179,2751725593),(1180,5131977050516924234340910431453271),(1181,1126024165952250003),(1182,572010485164728352),(1183,8523260544995784310824),(1184,4575283472122610548773),(1185,7674552683927042113669),(1186,720660062952030231),(1187,17046675548),(1188,999917878962200726),(1189,53199193175658590463164552),(1190,906210194384796718875747663942),(1191,35736879628305),(1192,76169411045732989051043988),(1193,1013431975908450337),(1194,140202699579488),(1195,972895731307806868),(1196,35737349365785),(1197,490949539155984452),(1198,4058752127208035762198),(1199,869299193835159697),(1200,2040037),(1201,16711950551),(1202,139101174423712),(1203,68725181661213),(1204,16711950549),(1205,139650863194285),(1206,106115691372716),(1207,117657945956485),(1208,8302007728900404797638),(1209,972895730301067411),(1210,118209782145156),(1211,9408965501208202059959),(1212,47830903496723),(1213,109413689344135),(1214,38387490413869084560539692),(1215,38387859348748908074803241),(1216,9408884439714383716527),(1217,972869339471618183),(1218,7969808689242353901701),(1219,869295345208918173),(1220,106115154313373),(1221,106115154485408),(1222,1013428677844263072),(1223,8302021240249377882269),(1224,69520245214845787398537369),(1225,69823804758733514997424190),(1226,105011884302430),(1227,6752310028342995435607),(1228,972865490711134341),(1229,869299193432563872),(1230,1040435979809603759),(1231,468430991934283783),(1232,69827377668125),(1233,896273507364388902),(1234,1148524020133937318),(1235,1013431976379195542),(1236,105014636109975),(1237,56630687973398),(1238,7969952822025031950489),(1239,140203706310846),(1240,140200686035104),(1241,140204511650014),(1242,124806717800596),(1243,968391031027835033),(1244,1062963874222170272),(1245,127008962560166),(1246,468427692124217361),(1247,869295345343258784),(1248,1040432131183132807),(1249,106115691372725),(1250,1130533264211607716),(1251,495453140528324646),(1252,139650863194286),(1253,1135012670959091868),(1254,1031423832416747653),(1255,131403921899695),(1256,140204712583349),(1257,100617462079638),(1258,140204712927453),(1259,495453140528439334),(1260,1144019870750777494),(1261,99517749108884),(1262,9408852906269715611798),(1263,117659959222405),(1264,6752255998341136670743),(1265,1040432131384615062),(1266,1148518522441531542),(1267,468430992873930790),(1268,56631627538470),(1269,1148524020133961878),(1270,140203706032305),(1271,954848893111279751),(1272,104465887043719),(1273,9335065929974743187604),(1274,16980123822),(1275,138550546129052),(1276,140203706007731),(1277,1071984270167023814),(1278,7969952822021810364549),(1279,69827377872958),(1280,140202632265900),(1281,9335115476717939490980),(1282,1139536611954204825),(1283,963869838073323654),(1284,1148518522240204950),(1285,172883549078898631248425454581747766525977),(1286,1035926876180766772),(1287,1035927977974374454),(1288,9408979010356273168566),(1289,28413077566733106960080900),(1290,824242854582960260),(1291,139103322103934),(1292,824258248953725061),(1293,1144039658134380649),(1294,15301812329),(1295,1026920778719633462),(1296,1013431976714764495),(1297,1148541614803321039),(1298,55528894349318),(1299,1139534413736370321),(1300,544757998046166471821327204422),(1301,7047444454062500708488),(1302,3136320334185749331972),(1303,31131979875570177766735876),(1304,140204712902846),(1305,53332421550148),(1306,572010485097168925),(1307,572010485097603104),(1308,1148540514956067020),(1309,45633893752854),(1310,76472970819351584565534868),(1311,3837386691973973729321),(1312,8117540287063797440669),(1313,139103053717710),(1314,8117540287063797440645),(1315,454910296977645593),(1316,106115624206369),(1317,85768416796697),(1318,106113677893648),(1319,563003285440167968),(1320,8389361723),(1321,69827176046639),(1322,69825296998447),(1323,8707800048278948495422),(1324,3542180230654153293840),(1325,1148557008771539137),(1326,2361444477154332344336),(1327,314456114820962973672685223952),(1328,178671847522308),(1329,140204712665271),(1330,1148539963723727029),(1331,1148539963723669685),(1332,3837386676580274069545),(1333,468430992672219143),(1334,31435871794158843363450912),(1335,9408974506756511072358),(1336,22542136057861),(1337,544994935452770340),(1338,3837386691975785865248),(1339,105007051849766),(1340,1148545463832150192),(1341,486445941273698372),(1342,14610393316863263375389),(1343,1139510773430091830),(1344,819754646305767478),(1345,29319771904421380357472300),(1346,69825297129531),(1347,3837377684776531107872),(1348,140203236507838),(1349,544992186538844167),(1350,53330676359193),(1351,468418346409599001),(1352,572024229395554336),(1353,69823350923296),(1354,108312969494662),(1355,468427692124086289),(1356,8523251546600273993878),(1357,571992889958408224),(1358,68725651152941),(1359,1148555359436914878),(1360,752158315597078536),(1361,53332622827552),(1362,12953534641),(1363,8117535783463230546077),(1364,105559626096665),(1365,6752310062975195258905),(1366,76472232805451454317994120),(1367,623989487689483388551901184148),(1368,140204712927439),(1369,102266461061265),(1370,8154420226473410658320),(1371,16980123774),(1372,68725181653069),(1373,4021840617514677665836),(1374,136904298537113),(1375,32946549363266367393218604),(1376,1819489987478298665),(1377,1044962122311065775),(1378,1148557008099000372),(1379,4648863265240792809516),(1380,614085967522769794793001386134),(1381,1148548762098712766),(1382,8191327264458147291268),(1383,1148557008100057269),(1384,999917329072046230),(1385,3173159765939943784452),(1386,314465183056012789434441646124),(1387,68725584339012),(1388,19647184611749197334495236),(1389,140202632290476),(1390,468429891281420293),(1391,468430992873914404),(1392,3837386668332527419400),(1393,34088820334614),(1394,116004651442244),(1395,549710364954037452123342520454),(1396,999917878961037335),(1397,131407143452876),(1398,8412688192243149996164),(1399,1026939476591943827),(1400,572025878461554743),(1401,69822218338743175975985174),(1402,108308875231240),(1403,121502545199136),(1404,1824027674583752780),(1405,1783495277937418316),(1406,34088820334630),(1407,53332018831392),(1408,572024777003687974),(1409,9408965499558397796542),(1410,563003286044188704),(1411,563003286044024861),(1412,954842292349993041),(1413,631425893781072480438917537879),(1414,138000857333908),(1415,999917328870326343),(1416,999917328869679127),(1417,9297978721614351212598),(1418,12953493532),(1419,99512312209433),(1420,7674633752568625479820),(1421,3837386668332997222436),(1422,69827377872990),(1423,140204712829133),(1424,468427692862636064),(1425,16845348956),(1426,122602459422802),(1427,563007134804754509),(1428,130307430326404),(1429,463901001544548359),(1430,2089231806845254059076751080964100),(1431,468430992672694351),(1432,1765480330611507246),(1433,7674638256168252850309),(1434,9408902454662783434928),(1435,9408663734191960457385),(1436,15905824860),(1437,125352446451797),(1438,1148538315999994054),(1439,631416522428858307262318084134),(1440,131407076188294),(1441,123709890928846),(1442,16711868569),(1443,4021840609816753848364),(1444,53332622442513),(1445,53332622385169),(1446,69823350890528),(1447,104465885880343),(1448,140200686117045),(1449,76773873933023405013319830),(1450,16711950489),(1451,9335065929974743072916),(1452,139105000005852),(1453,140203236270257),(1454,69521536635570077949935753),(1455,123709689569486),(1456,7969817696441138839687),(1457,71939646349011352927617092),(1458,8191327264458147291289),(1459,140204712665141),(1460,7969808679346279424133),(1461,126458804101254),(1462,69521204589670402033369222),(1463,8486475169637499846790),(1464,1035946675980648595),(1465,16711983320),(1466,126455112474729),(1467,972865490711117959),(1468,68916630855267512113897604),(1469,468430992404308006),(1470,55312193634059060834254911),(1471,55313042283380487756718167),(1472,1044961022799421613),(1473,129757876101284),(1474,5903665252851260727429),(1475,972895731307823254),(1476,1148544911525994671),(1477,1842020078028251140),(1478,12483698857),(1479,468429893161099300),(1480,1013430876867567764),(1481,7969961830873688367239),(1482,563003285842878496),(1483,563000535318634528),(1484,6376087637),(1485,1126026915805282482),(1486,990910679573217413),(1487,8302034753247350628505),(1488,53330676228118),(1489,109414628261896),(1490,140202632265903),(1491,8302025742199402438809),(1492,70126220505415531538866201),(1493,123709689569484),(1494,1148548761964372158),(1495,140202833731774),(1496,972895731106570390),(1497,972894631594926228),(1498,9408879927867479834831),(1499,436884902143926289),(1500,999917878962176135),(1501,972895731106242695),(1502,1013430876934611104),(1503,1071984268623028369),(1504,4686035998007800373303),(1505,626467786099299706079374245912),(1506,1139528917520195737),(1507,1130525566757953671),(1508,35738288889881),(1509,1062977069368484009),(1510,990910679572709523),(1511,8560158541147924627616),(1512,1071986467646464175),(1513,77072858387118536547295257),(1514,69823350890544),(1515,140201759989950),(1516,76473007712840831697854670),(1517,571992890495352854),(1518,999919528296767623),(1519,62871706577752443885592712),(1520,7563957791726800871560),(1521,8486186881529672294424),(1522,1117020816129425449),(1523,53330676531229),(1524,1148545462288638128),(1525,69521425955105635693084806),(1526,139644487065687),(1527,999919528296767638),(1528,8302007697010741919892),(1529,88520953921552),(1530,5132004291546862994769963456577564),(1531,16711852185),(1532,1148524020133838998),(1533,17114832960),(1534,1148557009039925461),(1535,1044962118283944007),(1536,959366238378950809),(1537,1144037465621381325),(1538,8781713156154913759408),(1539,1139537714687156393),(1540,631425892858739797946864746676),(1541,463918596079673369),(1542,423386197419933718),(1543,8301958157414907936913),(1544,136904567349401),(1545,1139537714687148200),(1546,47834460635158),(1547,1148545463832068262),(1548,38386715538020300621275180),(1549,1837521980321570894),(1550,16980279383),(1551,1040457421293019305),(1552,959367338091905181),(1553,79171347292193),(1554,83569393803297),(1555,68725986992196),(1556,66498890031626626754723972),(1557,423386197889835033),(1558,12819218604),(1559,1139548159443722414),(1560,69827377766429),(1561,70126147164364328347664516),(1562,9408852905718818726041),(1563,68725651120165),(1564,563000534513369133),(1565,123705863938112),(1566,56630687997974),(1567,9408979012006949863605),(1568,14832099453),(1569,64383048409795004600410237),(1570,968374537145360519),(1571,4685909891720541642777),(1572,77078245444430635421286422),(1573,65289927183388373549236359),(1574,9335065929424987136153),(1575,116010624778388),(1576,140204712976574),(1577,490949539357368390),(1578,140200484135007),(1579,1130525566690705558),(1580,77077802650529023699435670),(1581,1013416031782568089),(1582,572025879535558743),(1583,68725987008597),(1584,140204712886445),(1585,999917328870719511),(1586,15944596463624),(1587,5963657366531431753593937117757480),(1588,122606351818844),(1589,70126220951341721758015622),(1590,999917878961578119),(1591,572025878663061566),(1592,344403642642401688442767886241401659908149),(1593,6235571510148107788342),(1594,114905475432480),(1595,68725986992181),(1596,116561924366501),(1597,1148557008704037045),(1598,30240126869509),(1599,1139538264174731440),(1600,1013431976445812881),(1601,1139534415213011092),(1602,544992186539229222),(1603,16979828788),(1604,15101280465),(1605,1035953269896061033),(1606,55529028624425),(1607,1837521980522930254),(1608,544991085953720361),(1609,55528894382085),(1610,3837386660635610390535),(1611,314466089897991988142162518025),(1612,463901001746030614),(1613,631406847849362325410199158806),(1614,55531511930965),(1615,2751668246),(1616,47832447131673),(1617,121510263562405),(1618,56630687506451),(1619,121332028120386467543837097988),(1620,468430989786751023),(1621,128106796458149),(1622,69826371084375),(1623,1013431976714281105),(1624,495453140528414807),(1625,60480052568151),(1626,47832447000584),(1627,1139516819938656289),(1628,1139534415615705294),(1629,139103322218702),(1630,1148541614467260561),(1631,423386199231766547),(1632,4649011904371877331020),(1633,70126220505421030774726681),(1634,563017029335531597),(1635,140204511649887),(1636,722988418703555085364703068164),(1637,14315123789751604518916),(1638,7969961813278951940243),(1639,423386197419933721),(1640,8301994206003069091976),(1641,139652338819167),(1642,572017629976780822),(1643,38386900045993434027507756),(1644,544991085618315332),(1645,483381),(1646,1022438075987951764),(1647,53332622811168),(1648,1144037465621504206),(1649,468430992672366599),(1650,8781695141205171814550),(1651,1071983720276615337),(1652,572017632325853246),(1653,1819489987276906528),(1654,463926292795285545),(1656,999917878961954963),(1657,55528894382121),(1658,139104060407987),(1659,8302025743298779947161),(1660,16980123676),(1661,67103352950413652806238343),(1662,968389931113570457),(1663,999917329071923353),(1664,6778691666),(1665,69824827506767),(1666,105565197295772),(1667,5132006767426203655235171515703448),(1668,55528894382125),(1669,1783478785128718412),(1670,68725181423645),(1671,1031424932129742981),(1672,9408965508355497320620),(1673,3320796782121629925382),(1674,8117526774614708363397),(1675,391847256133115929),(1676,9371909829592087273534),(1677,855784545655636019),(1678,1148555358832697527),(1679,3837377660034230853640),(1680,968374537145335961),(1681,463904850171043881),(1682,4464575966839121977352),(1683,4685972946511357853718),(1684,8301994206003068993669),(1685,7969952794534355206277),(1686,8302025743848535761041),(1687,1474615),(1688,4827785482278566801817606686490711),(1689,3210048751038498021398),(1690,626466878999102121886188494888),(1691,51682885427219),(1692,121502545084448),(1693,968391028141875336),(1694,7969961814378463568008),(1695,4685909891719199383577),(1696,468418346409451527),(1697,28715308994614063085436932),(1698,8302034749398522790045),(1699,572008833883758630),(1700,391851654649405465),(1701,1139534415213011077),(1702,38387232159450402621153321),(1703,572013783833829438),(1704,31131795439656287464644612),(1705,436884902143983641),(1706,38387232159441056772317225),(1707,35737685041184),(1708,68726725238869),(1709,968378385771577497),(1710,1004372540053184550),(1711,463904850170945558),(1712,468400752277356569),(1713,126457663250599),(1714,8523849836),(1715,162179173105668),(1716,2109625644049131880372248789434372),(1717,2576175538225075449395465706487852),(1718,1351733),(1719,56631157776435),(1720,7969952812676565639318),(1721,7969714099905612619911),(1722,14160724053),(1723,42373706452564828907933102449529102361),(1724,1139540463198003393),(1725,68726255525973),(1726,3959857188),(1727,572024229798355023),(1728,6778691637),(1729,68726255476821),(1730,69825901322327),(1731,25993897608793307228454916),(1732,3837377684775725506565),(1733,4464575992130506661895),(1734,1787959290783539204),(1735,1842033274382549031),(1736,468418346275381273),(1737,143617668984422448746939432964),(1738,68726725271643),(1739,8389492795),(1740,1040457422366761129),(1741,16980123825),(1742,53330676531225),(1743,468429891953074246),(1744,30829748429675369062522886),(1745,1819524072808636460),(1747,563017029469773901),(1748,70126220505421030774784055),(1749,1071986468787191953),(1750,554003234286264358),(1751,27204041026120535947534340),(1752,3837386689776091324457),(1753,240189082819664412155060797484),(1754,2398355982999265550373),(1755,468430992672546863),(1756,7969952790685863182469),(1757,9408915964910768808070),(1758,6174711813),(1759,53332018634781),(1760,47831507476487),(1761,468412297619251205),(1762,123616465476733266517180420),(1763,123315119465542951681663035),(1764,68725651382341),(1765,571992890495377430),(1766,572025878461669447),(1767,572025877991931983),(1768,46732801253381),(1769,105015844151468),(1770,16980123700),(1771,8389361755),(1772,8389353557),(1773,68727664844845),(1774,896316943107244164),(1775,16980025408),(1776,5963285945831363350983996258435077),(1777,123709890871453),(1778,31435871780664538833403927),(1779,22541666271239),(1781,38386900045998383171780614),(1782,100617462005910),(1783,1035927981732978822),(1784,1139510773430009884),(1785,1139516265350987809),(1786,37782363340203724858834988),(1787,16980025372),(1788,1144053405720756252),(1789,7121127828872801714200),(1790,15053115173532311601228),(1791,1148524020133937302),(1792,1490997),(1793,140203236565190),(1795,8560329705973257527431),(1796,869295345343234198),(1797,12080422953),(1798,123705863905296),(1799,2109623154869799301617614323761156),(1800,68726725247027),(1801,3557138473),(1802,1837538475210555468),(1803,4021858607171692167176),(1804,123153691615285),(1805,434195),(1806,76170886951897569451958444),(1807,5756068766866458976280),(1808,2039908),(1809,391858252256043027),(1810,1139536614571671605),(1811,468427692728418312),(1812,1139516820878991505),(1813,1139535515060002990),(1814,140204511649982),(1815,9372085527155850346583),(1816,129757876101316),(1817,139103724937412),(1819,8560329705972452130982),(1820,77077211823232327721869353),(1821,3556843525),(1822,563003834994483255),(1823,47834259185671),(1824,77077212224095581014245400),(1825,8744747601617900642452),(1826,869283249036984348),(1827,17114833089),(1828,130307094978766),(1829,29140145479686),(1830,3800421122591875735577),(1831,626466576952114653469305274521),(1832,140204712583325),(1834,125355600846953),(1835,1026926279431553077),(1837,15302197301),(1838,66527366406229),(1839,76472860084831300181368919),(1840,100061396803607),(1841,557140121178679725336163483673),(1842,9335097463419545591984),(1843,129757942767783),(1844,1062977069368598703),(1845,8264843959344669401113),(1846,139101174423585),(1847,8560329705972452221100),(1848,1031444175731146949),(1849,38386715538020300755558444),(1850,7969817686545534091396),(1851,27203708975707367282163756),(1852,864796143896592540),(1853,1062975421309026477),(1854,29140413947945),(1855,468400752277372935),(1856,689131017068421252),(1857,468418896635412488),(1858,140204712960225),(1859,2147688465),(1860,4362280977),(1861,1130507972356915350),(1862,29140413915141),(1863,702645111263600673),(1864,572010483352526877),(1865,1148544913941979311),(1866,65287897906426778783719557),(1867,1819524072808456224),(1868,631425892895655804092420554905),(1869,51683154124822),(1870,69825095983126),(1871,1062977070912258223),(1872,574473998380409084107232305202),(1873,124807321936022),(1874,571987392802971689),(1875,544759511011474145549174849669),(1876,1139534415078359193),(1878,1139534413736370329),(1879,125348016988201),(1880,140204711608373),(1881,116011228913830),(1882,54432134520902),(1884,869299193499558033),(1885,9664471121),(1886,344403642885939176440792098138301699383321),(1887,85768417058878),(1888,7010587004604886327383),(1889,53329065648153),(1890,2039910),(1891,1139534415078629529),(1892,16711852056),(1893,1148555359436939483),(1894,5132016674271801798463150080598103),(1895,100061396934681),(1896,76472970819349933150158872),(1897,1139534415078531198),(1898,76473007712838080569606270),(1899,56631157809239),(1900,626465669814996564478738284598),(1901,631417430230424036054802989209),(1902,6641530511650326749316),(1903,35736074264584),(1904,864790091280154665),(1905,76473044606326222686257176),(1906,136904567431381),(1908,79171347529760),(1909,9371702663457861460021),(1910,2048666987335829961805140569939974),(1911,2048728885546756957432461002072070),(1912,8486204919017993150497),(1914,53331481591837)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x314433b86c10f09 0x274419682f90d66 0x33be2178c6111d6 0x21a433b89e318cd) (w 0x33bc3c587790d66 0x32c6f8486983b2 0x1de2065cc6111d6 0x10dc06a80cb1bf2)) (q (w 0x10bc434840708f2 0x337c1f2847309d2 0x31c46f984f709ea 0x38c49c880b10fe) (w 0x1f940d589e08197 0x24bc3ca8b7b0faa 0x3543f244798ef6 0x24bc061811f0e9a))) (q (q (w 0x308c3a0872300de 0x1aca434c159029a 0x171420386771afe 0x31ca43fc7d50d82) (w 0x202c0ec80cb1066 0x492065c0e30202 0xed43b440e390ce 0x15c42c18a051796)) (q (w 0x34ba419c4f707c6 0x23ae065880b140a 0x1cec1f985a9177d 0x19e425b8a43156a) (w 0x1ba233cc5710c06 0x13d41f184731796 0x160c2b8813b09ee 0x32dc3a146e9940a)))) (q (q (q (w 0x32c40586e902b2 0x11e440446e991d6 0x1e2c30987cc88f3 0x165c45885ba8c27) (w 0x35423c8613195a 0x201c09e8407086e 0xf9433a84731796 0x13dc27a8cdf07c6)) (q (w 0x76420f842f0c06 0x4f62c185710a2a 0x32dc39584b708f1 0x1ba409e85150c06) (w 0x11e640580cb11d6 0x11e40b088690cf1 0x23ac065880b027a 0x12439f40cb8dd2))) (q (q (w 0x1260248792827b 0xf8c1ea8d390d75 0x15c413b8bcb0b72 0x2a1c43d44798b06) (w 0x27a4659850d0372 0x1d2c2fb89b30e9a 0x131c25f842f19a6 0x184e06584c1098a)) (q (w 0x27a434a82351661 0x19e677a86759966 0x160c40384731175 0x11e43a18cd30d77) (w 0x32c405842f0ae2 0x541a644798c26 0x334a309c38b070e 0x32c25f842f0d9e))))) (q (q (q (q (w 0x2fd433c874c8dd3 0x26cc274842f0e96 0x131c25f82970bee 0xc9c06584c1098a) (w 0x1cfa33cc4790dd2 0x19e456246e9959e 0x334c06584bf08f2 0x1aea33cc0cb085e)) (q (w 0x1a9c68548098ae2 0x202436748698c26 0x11e406584bf1016 0x11e60658bed0cf2) (w 0x1d341b08d9f0ce9 0x1d0a33cc5f71366 0x19e43a543118622 0x130426284c7097e))) (q (q (w 0x19e6065847909de 0x201a367c4091c45 0xc440ac8723096e 0x19e423c814d1016) (w 0x191c36786348623 0xe1c1c5801500c2 0x2fb2030c361133e 0x33e2065c0cb0622)) (q (w 0xc46384874302a6 0x1faa23cc36117a5 0x180c758864b0622 0x1c22188c6110196) (w 0x37c5d046478196 0xc4618886470cf3 0x6fa367cdf70e7d 0xf1c29b8499113a)))) (q (q (q (w 0x202c0ec8753102e 0x37c21d8037086e 0xc446158c0d0462 0xc445f6864701be) (w 0xbac59b8888837f 0x298c3b443118516 0x1fae0df8eb10ece 0x1d4a43dc87f0f15)) (q (w 0x6fc40581d910fe 0x1e523f5c7eb19be 0x325c45a487f96ce 0x1e544fa8317107a) (w 0x337c0df87851016 0x21fc3e6864709ee 0x1fac06584390ee6 0x21fe0df87408fd7))) (q (q (w 0x10bc6ce82f91811 0x2276323832709d2 0x1faa458c7ff0fa9 0x22c439f47eb913a) (w 0xa8615087cc913b 0x10e4323889d0fd6 0x1b2c33347eb8196 0x42c2198b8b0026)) (q (w 0x342c1c98677020a 0x334a219c4c1098a 0x10bc30181931d62 0x1fac26384bf037e) (w 0x10cc24486b88327 0x202c0ec84e9085e 0xc9c3f584c7037e 0x329a219c6470326)))))) (q (q (q (q (q (w 0xa0c06e808f0026 0x4140858d57045a 0xcc46ce829f0536 0x202c0ec843309f2) (w 0x10bc66986470326 0x10e43a6873f0fd6 0xc4453f408f8196 0x29d400b8dae8197)) (q (w 0x1d2c2868a730a32 0x1fe42bc86cf0fce 0x23c06582971012 0x414323880b037e) (w 0x191c27a847319be 0x64e6ef808e8197 0x32c66f81bf10f5 0x3672065c80b03b2))) (q (q (w 0x41406a80cb0182 0x23c323880b0326 0x23c188887e8183 0x10bc0608cd31016) (w 0x3544f182a08183 0x3043238311020a 0x306405808f10fe 0x21fc060831119a5)) (q (w 0x23e047880b085e 0x23c0af8e6d0e85 0x1564047c87f0c8e 0x32e21c871a8183) (w 0x9dc669890b0e99 0x202c0478551085e 0x1e4a0c9c0c11c8e 0x202c0f581bf8abe)))) (q (q (q (w 0x20cc3c942a1811e 0x131c047880b0abe 0x1e543bd82a10f36 0x32e06080cb0326) (w 0x1e140c9c3b50ee5 0x32c08084390182 0xa862a9874a8197 0x32c04785510d76)) (q (w 0x93463a85be8623 0x26cc17c84bf065e 0x15443a685a318a2 0xc442fb80cb011e) (w 0x9fc75087528623 0x1b0c50f808f0aa2 0x10ce0658311011e 0xc0427b837f1031))) (q (q (w 0x12263c287cd098e 0x337c1bf84b30869 0x1e2c26382f109ee 0x12245c181811056) (w 0x32c04784330b06 0x36a2178c0c10622 0x1de43b9837f8602 0x23c2a882f10ece)) (q (w 0x32e06083110196 0x1c42024c0490e31 0x12450282f185c2 0x16a41e988828093) (w 0xc464038a431212 0x126274855f0091 0x10ce065808f1016 0x12ce04785511985))))) (q (q (q (q (w 0x1d342598ab70f35 0x9dc263890a8967 0x12cc3bd878b0f0a 0x15444058bfb0866) (w 0x2872219c0c1011e 0xc46047880b0622 0x23c2a8837f1435 0x202c1888489180e)) (q (w 0x10cc06080cb011e 0x1c3c5028a1e8623 0x32c047880b0622 0xbe425f8c2a8623) (w 0x10ce2fb8c511366 0x330c2af8c070f8d 0x1544405874d0866 0x32c1888741011e))) (q (q (w 0x3043a640cb8182 0x10ce50e808e8623 0x6045e1882b0ed1 0x10cc28a85831706) (w 0x23c0248551085e 0x1dea024c3111016 0x32c4058049196e 0x1d4c66187408093)) (q (w 0x1544188804917f6 0x15640c94049811e 0x281438d4193811e 0x1b0c50781930182) (w 0x1240af808f1016 0xdfc3bc40c18196 0x160c5c181811056 0x1544405843303d6)))) (q (q (q (w 0x3040248741011e 0xbb42af87328327 0x5640608193180e 0x32c047880b0092) (w 0x23e2ac87948093 0x1f32060c40d0735 0x156438d40cb8ab2 0x10ca0f5c15f0327)) (q (w 0x202c21783111b32 0x38ec08540498092 0x3b1c72b88428623 0x21b4386437f9d52) (w 0xdfe1bf870b0e32 0xbc4219cec70e85 0xbc6024815706fe 0x27d41348e5b0ee9))) (q (q (w 0x1e4a134c2f10bbe 0x9a613487591dc2 0x1d643bd89250f29 0x1226178826905c2) (w 0x1e043db8c8d0edd 0x3bac3e344b38eba 0x1dcc67687708a33 0x1c62323c7550ece)) (q (w 0x146235cc70b10da 0xd8406f8bd31b96 0x146664587610eae 0x21b43e08e4d0f05) (w 0x191c43886b90a32 0x22ca259c0490966 0x3aa41f785ad029a 0x33b438c45198846))))))) (q (q (q (q (q (q (w 0x191e385870f0e36 0x1ae61b083011a91 0x1cd2365c7610eae 0x1b3e6a683011792) (w 0x1ca40a88a0b0f05 0x3b4c36586cf0f0a 0x55c17685190c8e 0x222411484b31916)) (q (w 0x1cfa244c4890966 0x3b42259c73d1136 0x5340808741169a 0x177c2bb84888a33) (w 0x3b8c4bf87588913 0x4047638ea91086 0x55c2448ecd0092 0x3b8c4bf870a8aef))) (q (q (w 0x12242bb8ecd0e1a 0x34d43ac457782ae 0x1b2e492874c8c8f 0x122425485770c8e) (w 0x39c4296457782ae 0x1dec17286479af2 0x174c2fc85d10aee 0x12a424485830c1e)) (q (w 0x2494388457782ae 0x2e9c3ac877b0f2a 0x183c2e9857705c2 0x55c25484890b06) (w 0x1b3e0a6832c8aef 0x12fc4248b5f0a09 0x5345ea881b049a 0x17e42f58301065a)))) (q (q (q (w 0x1c3625485830c1e 0x1d023acc33b11f1 0x55c2448ecd0e1a 0x534424470d8aee) (w 0xc045ea832d049a 0x1dbe1b088f88ecf 0x1d9c3ab87850e1e 0x2e9c135833b1ce2)) (q (w 0x2dd42bb870d1daa 0x12a430785d30bf2 0x55e244858302ae 0x1f543f284090c6d) (w 0x15de02487488913 0x34142fd810d16a5 0x2d644038cf50fea 0x211c1bf85fb8b06))) (q (q (w 0x40476384571d52 0x17e432346378952 0x2d6417285d10ba6 0xdfc38885f98b06) (w 0x17e21bfc4a90092 0x2bd471245f98952 0x17e43b4836100be 0x18dc1bf873d04d2)) (q (w 0x15dc25481570092 0x14943fa437f96ea 0x115c6008b57147a 0x149614584a90192) (w 0x1d621bfcddf06fd 0x17e4134463786c2 0xb842bb837f0f2a 0x1bf2134c37f0f2a))))) (q (q (q (q (w 0x1cf44a786f310da 0x17ec7548177029a 0x12a422b8ea902da 0x39ec296437f864e) (w 0x14b431b874c8a5b 0x17442e9873d0e12 0xdfc259858316b2 0x2dd42bb84a902ae)) (q (w 0x20d40ed437f84d2 0x62c24484bf0996 0x362c5f182290b32 0x1b3438388890a1a) (w 0x12a4152871b0e32 0xdfc29282ed04d2 0x1cf45ba857702ae 0x28bc3218dc68317))) (q (q (w 0x27a40c28347165e 0x6161cf850d1b16 0x4241a680dd14c1 0x614399815114e2) (w 0x32943b78a8f073e 0x61620f836100be 0x6140edc51d0e69 0x9a439e818b1da6)) (q (w 0x2dd42bb837f05da 0x1c2431b81da830b 0x2d642e9826b0e7a 0xbb429281850b06) (w 0x55c5ba826906fe 0x280a0abc5770952 0xa5c72f41858676 0x76e5068bd28317)))) (q (q (q (w 0x15dc0ab818b1ba9 0x18543f2418b8e86 0x28ec4d542699966 0x285c211873e84d7) (w 0x3aa40a6832d0602 0xdfe2bb818b076a 0x83a211ca1709cd 0xdfc384420f942e)) (q (w 0x108e107842286ff 0x14341b0866704d1 0x27a45a782688913 0x139e17c87410e96) (w 0x353c25f8c890a01 0x139c22b84a90d92 0xc9c0ab84230e12 0xdfe1bf85770316))) (q (q (w 0x185c1b485c71dd9 0xc0c17e89d71006 0x10d45458eee89cf 0x6f2292c5370876) (w 0x275c4018369029e 0x53e18182fd0c2a 0x342454580d91189 0x2a14486885f0b36)) (q (w 0x14b64868c930c3a 0x3424652818f1659 0x1de22fcc37f04fe 0x17e40edc20f03b6) (w 0x55c2bb832705f6 0x62c1bf850d1b6e 0x285c14b8ed88bf3 0x17e41078ed88bf7)))))) (q (q (q (q (q (w 0x62c2bb8327142e 0x345c0ed45f982ae 0x62c1bf8577064e 0x1cfa0edc5f902ae) (w 0xc9c0ed820f0bf6 0x76e0ab818b0aee 0x1dc41cd8d770bf5 0x1f1c1078b1f18c2)) (q (w 0x12a41938a1703b6 0x55c0c5837f0aee 0x14f41b48a2483b7 0x143435c84e70a4a) (w 0x1ae40a7830305fa 0x1c8c65786f0829f 0x14b425f832d02b6 0x53e0a78bc90952))) (q (q (w 0x9a42448a8b1acd 0x15456e420f994a 0x7641b0820f04d3 0xbb45e48722841f) (w 0x7640a7820f0e7e 0x62c2bb81db0d72 0xa843a5815706fe 0x62e2048cbe829f)) (q (w 0x76e1b08ca51ad1 0x83e254864916b1 0x12a476d8e990735 0xa865fe85910b1e) (w 0xda64ae82a90a7d 0x15da1bfc5c31961 0x53e0a78157041e 0x35244ae86150875)))) (q (q (q (w 0x1541c4415781be 0x330436286350682 0x10ec20383cb09a2 0x37c4cf891112ba) (w 0x1d32244cca506c2 0x11c1ba44d1829e 0x2ea2273c5470a92 0xc0c19545258602)) (q (w 0x134421984388a5b 0x184421144338aee 0x12471785770202 0xc9c25984d10872) (w 0x40417844238866 0x393c28c8ea885e3 0xbc617885770846 0x1c82219cddf0845))) (q (q (w 0x20d228cc5771d7a 0x1c64383851f097e 0x12fc731451f8e16 0xcb428f8c2b02a2) (w 0xa9461f85190602 0x15dc17682f10952 0x146621983270846 0x1c3c3ab851d0e51)) (q (w 0xa2c55587228a3f 0x147c3848889039e 0x134417684330a32 0x2352178c2f10846) (w 0x134421782eb0ada 0xbc4211c4230aee 0xbc42118e5485e3 0xbc460984d085e3))))) (q (q (q (q (w 0xa8440944239bbe 0xbc426880490872 0x159c2c18e9e8093 0xbc426888890a22) (w 0x15dc21183270092 0x1261788577041e 0x11cc48a420f8e9e 0xbc6344825c8543)) (q (w 0x83a211c28b132d 0x2c2c3b244339d92 0x22bc211875689a3 0x1d743af84d1098e) (w 0x2a343a4442386c2 0x83c6ef84330846 0x3bc408544238966 0x1c6c02f82ed0f72))) (q (q (w 0x1d8402487c917ee 0x83a176c4230966 0x15ac176842392d2 0x58437742ed841e) (w 0xc1430d443382b2 0x252c0fb44b38bea 0x1ec0cc88fd04c6 0x151a268c06f02d2)) (q (w 0x17f42ff8ac31156 0x168c5ad86290ba2 0x158c5c745198632 0x358c15d451f8312) (w 0x164606789cc8aef 0x10fa29cc55b0a71 0x2d722fcc40b0892 0x273c2de45fb8826)))) (q (q (q (w 0x18de2d289fa8c3b 0x782323c7ff0839 0x6b46c946498026 0x1a262bc86068ccf) (w 0x1ae659783c11d69 0x275a362c16109ed 0x11c0e941b98372 0x266a366c5490a8e)) (q (w 0x4fc09a470b847e 0x29ea09fc0ab058e 0x2fba2aac3430aaa 0x12742818853027e) (w 0x1c5209fc41f0e8e 0x1d1224ec6fb1d0e 0x1e3a09fc13f0d92 0xe2a386c78d0092))) (q (q (w 0x361a3abc1091622 0xa6c017805504fe 0x41a3acc1050216 0x1243a2475d81aa) (w 0x1d9622b87448ec3 0x1bc23b3c155129d 0x1dc63a1876982b6 0x4d23b9c0470579)) (q (w 0x2a641084135858e 0x111c1bb82e512da 0x340558133015e 0x214c2088399026a) (w 0x1d82057c2e709aa 0x135c68e4133883e 0x534057849c826b 0x1be2057c17902f6)))))))) (q (q (q (q (q (q (q (w 0x25a43a2449d80b6 0x4cc057841f0e9e 0x27d2057c965015e 0x1d1237cc2e11a0e) (w 0xb9470444238846 0x1eb23bac29301ee 0x1d6e3b6875b10da 0x1db617084230eea)) (q (w 0x27ca3bac3330575 0x102c2248d4b01a2 0x1d14173875b01a3 0x1d6e17084230eda) (w 0x2f623b6c14d0215 0x11246a58acd09b2 0x1d1405787470816 0x1be4211c4230eb6))) (q (q (w 0x3dc19982b68df3 0x6cc13680d10526 0x34621186f905c2 0x289c136849d0ed9) (w 0x34621180d10e26 0x9b4199883d13e9 0x16c14d86f28367 0x70c15a827d0206)) (q (w 0x6cc06a833313ea 0x9b4513814d05c2 0x6ce1ed85bc8207 0x1d1a081c1030e11) (w 0xb84705426d883e 0x36043af44238e96 0xb8406884230eaa 0x160c16a41038206)))) (q (q (q (w 0x61216ac10307de 0x61614f88590302 0x612211c39b0b1e 0xb5421141858b06) (w 0x1cfc0688103015e 0x11cc32340af85c2 0x375406880af0207 0x263465d40af9d5a)) (q (w 0x33da068c45102f2 0x140c26a808916be 0x226228817901a2 0x33da068c4d90735) (w 0x135409f42d587ea 0x16bc1b68546827f 0x2c745ff843485c3 0x127626d8a308847))) (q (q (w 0x163e7018047110d 0x1bce0d189b5124d 0x28b237cc4770725 0x108420e802f002a) (w 0x2e423aac1050216 0x176c21f475b819a 0x1dfc20f877c8ebf 0x1de603b878e8edb)) (q (w 0x46608981190695 0x84445682c50a85 0xc645c48339043e 0x2a605480fc858b) (w 0x6042e386890a5d 0x1e7a07ec29f0536 0x34022a1c41f0092 0x2e0a28fc51f0b92))))) (q (q (q (q (w 0x114428347eb8b06 0x101c23284348feb 0xe861d283a08ff3 0x133a3ffc3a90929) (w 0x136c4414809901a 0x203615487e49017 0x3d467f8b6b0885 0xe1a409c44d0816)) (q (w 0x202240ccb2f06be 0xf14329481b8b32 0x20d6202841c9067 0xdda41ec377088d) (w 0x23fc20e484387a2 0x1fd626d87f4908f 0x269a424c4ab0859 0x126c281485389b6))) (q (q (w 0x15e445e485f89aa 0x1d6e255875a90e3 0x177243dc4731259 0x365421a487f8516) (w 0x115c424489b880e 0x17fc45185469093 0x168c2b685d10bfa 0xfec696489d9366)) (q (w 0x27ac02189a49147 0x3c441748ab8516 0x22ce24888c6905f 0x22ee2868db714d9) (w 0x23165d98cab0851 0x253a46ac92d19e5 0x120c3e948eb82c2 0x205640a841a91f3)))) (q (q (q (w 0x242623f84930ca5 0x76e02a804f03b5 0x13e2485c48b0e75 0x18da488c3e7090e) (w 0xa4012492f86da 0x27c1eb8094804b 0x24e6262843a87af 0x2b824a5c9bb0f99)) (q (w 0xdb44b8494f80be 0x25c62538bbc92bb 0x26344b8885f0735 0x265e10b833092ff) (w 0x152a48bc04f122d 0xbcc0a5499b8a22 0xbce1cf834c8297 0x2fba4ebc1550661))) (q (q (w 0x128c21349e189aa 0x27ce061842693c7 0x109a424c0c31091 0xa7a4fdc40f017a) (w 0x7c4914a03842a 0x21245bb8129084e 0x13e2502c16d0956 0x110a505c4831572)) (q (w 0x1dac2134a0d81de 0x1dae20b84730916 0x22a167c34f059d 0xb0c19242498492) (w 0x285e1ee8942864b 0x2bb250dc2470421 0x2ef41cd4a279dba 0x92c34b8502945b)))))) (q (q (q (q (q (w 0x16fc1138a1a8d2f 0x2e4a50dc2c30b82 0xa143334a3b86e2 0x29865eb8506947b) (w 0x38c2101c16b0405 0x2f741bb4a638b0a 0xf841244a6d967a 0x15402786388493)) (q (w 0x102c226843e87c3 0x380c2c7837494e7 0xf443f687e094ff 0x29ac59543d587aa) (w 0x1fc63f882568fc3 0x279a543c3951805 0x138444149e78356 0x159c4974a8b8b52))) (q (q (w 0x10ae215861a925f 0xf9430b83c7070d 0x57c1984a998992 0xe34018836a9557) (w 0xf94279436b870e 0xdc42214ab58992 0x2ade0af8b4c8887 0x2ae614980f70571)) (q (w 0x27f2562c27b1b55 0x12fc27b49fd818e 0x9ec04f4acd8882 0x30c4264acf82ea) (w 0x2b76253839a909b 0x342570cdb70c31 0x2bec53e40d189aa 0x4e6005813894fb)))) (q (q (q (w 0x220a1ddc5850775 0x17dc3158c2f048e 0x189c2ff8b8c848f 0xefc35c4af58b7e) (w 0xb0c10f8dd28d73 0x20aa595c1f71617 0x2c0a596c10b0026 0x1802581c37507b2)) (q (w 0x2b43eb4415882a 0xb242ee46018586 0x180614585110c02 0x14440e78b810421) (w 0x2e0471b4b2f8c02 0x18062888601165e 0x2cbe0d188e71399 0x152a598c5111701))) (q (q (w 0xa2c28881d112f6 0x14445978601001e 0x22841cd4b2f8516 0xb342ee840d1ce2) (w 0x15141ba8045057a 0x2b0c5c082110516 0xb362d28b2f0a22 0x3a2a2c1a3001d)) (q (w 0x7460e88545124e 0x144430082cd0a96 0x7442a442cd965e 0xb3459786010a22) (w 0x17c2b2838883a3 0x22861b88e06859b 0x2bae007835315d5 0x234c57585450a55))))) (q (q (q (q (w 0x151c0e78b310422 0x2284300828b0a96 0x39ba2a2c51103a2 0x14ac1a9839b11a6) (w 0xa2c598800f0346 0xdb428888a10c02 0x225a0e8c1d10a8a 0x159c0e845458822)) (q (w 0x180607889c083a3 0x276244bc0f91381 0x270614589db1412 0x2bae389841f0e29) (w 0x149a597c6db074d 0x119443e4b319ce2 0x186c30c822f0796 0x17b430383a90656))) (q (q (w 0xa4410e4b3790e6 0x182c1168abe843b 0x2e5c5288331065a 0x38c465187ea957f) (w 0x136c6574b3d8b06 0x1d6e3ad873e969b 0x13d427b84771505 0xd044ad4a8399be)) (q (w 0x1a141d0863f117a 0x181a1a0c59b12fa 0x38f24adc32b042e 0xd0421882850a66) (w 0x1f64328826b0996 0xd02218c99f06c2 0x185469b87d5080e 0xd844cf8431060a)))) (q (q (q (w 0x15fc1a383868683 0x314a218c6af0786 0x14ce1d088bd0746 0x10c41e18d410c71) (w 0x10d420384090ca6 0x335c36d8b1d0876 0x102634283cd0d02 0x10c63ec82371639)) (q (w 0x1bca0a7c531029d 0x5e43fa4615819e 0x4d62fe81348ca3 0x283231bc5670c6d) (w 0x13841ea46f38826 0x1fd622b884c87ab 0x1dba426c55f1199 0x2c2c50d476f8aba))) (q (q (w 0x267e0788c4a919b 0x253a49cc35d1271 0xd0c40a494f8aba 0x28360138ea6902b) (w 0x22a0edc05f03b5 0x22e04f8097047a 0x52a04bc5590f95 0x346c2e740818102)) (q (w 0x27fc60a82f901aa 0x1d420a5c4010bda 0x369c35e423d883e 0x133465685ed0296) (w 0x107c3a88401086a 0x10d62bc8e308297 0x16ec2a482390d99 0x286e2fe8eca8d9b))))))) (q (q (q (q (q (q (w 0x1d325a7c4910e45 0x8e42a44b538ab6 0x22925abc5d1115a 0x15442d18a1b1912) (w 0xd5c00f820096bb 0x8240cb85c107ea 0x2dd4361826f0b0e 0x1d32104c55116ba)) (q (w 0x29fc50e4b5d9cba 0x1dc21784dd16ba 0x395474988ac96bb 0x168c44e89b30c5a) (w 0xe6c2fe862696cf 0x2bd45ae83ef07ea 0x2d745b38b750aa2 0x2bd620b80770412))) (q (q (w 0x30b25b3c5590e69 0x105c1048af50b56 0x8245ae8a0100ee 0x173a104c077082e) (w 0x66c61946bd8d7a 0x37aa3b1c5110ec6 0x154420084231b9e 0xb411e828300ee)) (q (w 0x36643c54af5839a 0x165c0a54b5d885e 0x14c460f8ce706b6 0x132c357414b8a2a) (w 0x173c35b8d030846 0x1e24211c5ed1b4e 0x107c5ae8af50296 0x14c403b85510802)))) (q (q (q (w 0x108a0a5c1cd0a2a 0x14c403b85510802 0x9fc0e68515047a 0x8243a982090296) (w 0x154420b87630e7e 0x1da0a5c00900ee 0x52c39e84238aca 0x1b946fe842a8297)) (q (w 0x1dc0a58a1c8d6f 0x1af40528d128297 0x10741bd847b182a 0x157c6d384011096) (w 0x31ac3a0437b80ee 0x52c03b8551085e 0x159439e8b3b0a22 0x52e2008e3f00ee))) (q (q (w 0x10046e785ed06f5 0x1d4a0a5c14b0a62 0x1ada0a5c14b0412 0x52c3a842099c2a) (w 0x1dc2ac874d083e 0xdee10589ca8297 0x17be2f784650c11 0x190a35bc41f0f41)) (q (w 0x42c02a804f0256 0x1af610a851a8257 0x3600680f71079 0x1e3a3b1c96d0569) (w 0x20f63cb878d0296 0x2f32425c4db1771 0x234436640bb8176 0x2e0c28881a30336))))) (q (q (q (q (w 0x113a0d1c5671c62 0xfec58c444f8ade 0x107c02487a28d9b 0xe6c26c8a2091a3) (w 0xf161e28dcc9397 0xf0e1e183c11639 0x53e396814f0e71 0x288611882370a7d)) (q (w 0xbce1c582f30711 0x2bd628183ad0a0d 0x26922b1c5631a3d 0x3c416289bf03aa) (w 0x156c0da87e2858b 0x27ac08982c48fc7 0xb162f185e50516 0x26fe4fe85db1309))) (q (q (w 0x2c66206849b174d 0x3244fe801d189d 0x131c5be8d4e96bb 0x2d46ee4b6b86c2) (w 0x344a5bec28b018a 0x108420e8403080a 0x3bc20989dc9713 0x154c53d49dd88a2)) (q (w 0x11ec2468a5894f7 0x414029810a971b 0x2e4e2be8d6480a7 0x922218c4c70861) (w 0x2e8604d809f0072 0xe2a5d3cd8f0dc9 0x1b7c34a83e11d06 0x293a36fc5a10dba)))) (q (q (q (w 0x23dc1c64ba982be 0x24a4156433f867e 0xd461a8842c91ef 0x2cba13ac2751565) (w 0x15fc6ac4929879a 0x3592559c6db0726 0x15945474b2f932e 0x24ce03e8932977b)) (q (w 0x168c50d86eb0735 0x2cc62c98b308dd7 0xe4a5dfc0bf1d29 0x2afc27c4bc38d72) (w 0x2f2e5458a42957f 0x8bc29f4bcd848e 0x14fe510832f0456 0x121c27983a30c09))) (q (q (w 0x2f561e68ab297a7 0x17241578b110a79 0x18f2588c5cd07fe 0x16142dd4bd985fe) (w 0x20364068b7a97c7 0x156c6aa8ae90561 0x75a574c301036a 0x349c6674bed807a)) (q (w 0xf740204bf581be 0x26c64d8873e8083 0x2ff624d84d7173d 0x237a47dc8fb0e7d) (w 0x2c0430c43a5874a 0x1d4246fc301036a 0x159c5c04b018092 0x112442f4bff8a22)))))) (q (q (q (q (q (w 0xa1418282c090bf 0x12143d342c18bea 0x1ade02486b68beb 0x20aa601c2c90421) (w 0x129c1a84c079b6a 0x110e079844286a3 0x26fa253c7ef0e7d 0x28f23f7c1150222)) (q (w 0xa2c60049bf850e 0x30260608426947b 0x15d44c582c50231 0xb1629b88ae8233) (w 0x2d1a609c26d0ea1 0xe6a60fce7d19e6 0x107c3964c2b8bfa 0x137c5f74c2d8e8e))) (q (q (w 0xe7c06d8d4297df 0x42c2028403002a 0x240c319810509f2 0x22660a984851132) (w 0x24b614d848b1259 0x942617cdf50839 0xedc2ca4c3389b6 0x1c1c6868712987f)) (q (w 0x52c3a24c4b8e3e 0x1ea2630c74718a7 0x1cfa633c7b50296 0xec15d498b9316) (w 0x299c39f4c6b807a 0x25fe224897e94cf 0x1cfa16fc2df0e7d 0x1a6c18448899112)))) (q (q (q (w 0x31c610d829e8d37 0x940074c739aca 0x122c39649fb93f6 0x30743a34c758906) (w 0x322e46887ae983b 0x1eb2649c5430f55 0x121c6b54c978d6e 0x1a6e33e869a9947)) (q (w 0xe6a20ac4150735 0x2cc645685fd1662 0xa6a653c2d30e51 0x147c3c6416582ca) (w 0xc7c4ce4cab8f26 0x32de18b899c995b 0x26ba58bcb170e7d 0x2c1c39449af8b46))) (q (q (w 0x247c1ae8408997f 0x330e3578e968813 0x153266fc8391739 0x1d12673c5a506da) (w 0x317c3a84cef9182 0x89c2ca4c5f883e 0x4845df8e8099ef 0x340e2608e9a977f)) (q (w 0x1c42682c2fb0659 0x26fc1584d079782 0x16bc5d649bf855a 0x107c17687448b5f) (w 0x1cac1298696975b 0x103620689e284a7 0x313a34bc4830e89 0x278e52280cf004a))))) (q (q (q (q (w 0x95c522c3cb1011 0x1e3420f878e9a13 0x305e0d58c169a17 0x105268dca711b19) (w 0x122c3974415852a 0x347e28f87449a3b 0x42c02d8a4d0e45 0x14d43034a4d829a)) (q (w 0x141c0b684bc8a6b 0xe561cc83950a02 0x2f6205dc4ab0175 0x39c421244bd85f6) (w 0x16f42f588be97b3 0x9ec5ef48bf8c4e 0x1134091416f82de 0x1540834bdf8186))) (q (q (w 0x142426e8b429a4f 0x133424a4d2d8a0e 0x2745998074892b 0x2cbe5978da29667) (w 0x28e2697cbe10735 0x34d65458247163e 0x1cfa3f8c3010fe1 0xfd442a40cd819a)) (q (w 0x160c7388e3090ab 0x16ac5e886289a6f 0x34e62628aa297a3 0x29b23ebc7d70e7d) (w 0x1cfa536c39909be 0x39dc14d428f851e 0xcb4198822d1aae 0x350e23b84f49a83)))) (q (q (q (w 0xd4229ac5cd0a69 0x55a1a8c457018e 0x222a0abc3610ab2 0x33a667487df0a6e) (w 0x19b26b3c1511aad 0x265c1988607042a 0x265e1ea86508cdb 0x1cfa174c2e90e7d)) (q (w 0xa8c39f4195832a 0xb46168873e8547 0x1cfa16ec2dd0e7d 0x2d439f40c98192) (w 0x2f605e873e816b 0x1cfa062c0c50e7d 0x66439f40cf819e 0xa2e145873e8333))) (q (q (w 0x1cfa17bc29705ed 0xb5c39f428d851a 0xb6616c873e85af 0x1cfa0cdc19b0e7d) (w 0xa5c0d2419f833e 0x6a614b81a8834b 0x1cfa402c8050e7d 0x23f439f486390c6)) (q (w 0x208e411873e91fb 0x1cfa4f5c9eb0e7d 0x26dc39f49ad935a 0x276e4ed873e936f) (w 0x1cfa4a8c9510e7d 0x274439f49d993b2 0x27964f2873e93a3 0x1cfa4e9c9d30e7d))))))))) (q (q (q (q (q (q (q (q (w 0x273439f4985930a 0x257e4af873e939b 0x27da4dac9b50e7d 0x286439f49f7852e) (w 0x281e503873e9433 0x1cfa470c8e10e7d 0xbac39f4a819502 0x2a9e553873e85d7)) (q (w 0x1cfa577caef0e7d 0x2d4439f48319062 0x27c64f8873e96a3 0x1cfa58acb150e7d) (w 0x313439f40b18162 0x1ff63fe873e989b 0x1cfa621cc430e7d 0x191439f4c019802))) (q (q (w 0x1a1e343873e8c8b 0x1cfa610cc210e7d 0x2da439f4ccd999a 0x345668a873e96d3) (w 0x1cfa5bccb790e7d 0x37c439f4d0f9a1e 0x35ae6f6873e9ad3 0x1cfa1a5c34b0e7d)) (q (w 0x143c39f4a6594ca 0x35de720873e8a1f 0x1cfa1c8c3910e7d 0x125c39f40b98172) (w 0x77e0ef873e892f 0x1cfa3bbc7770e7d 0xa5c48e4c7b98f6 0x35e614b8e78923b)))) (q (q (q (w 0x1cfa268c4d10e7d 0xa5c21c46158c2a 0x21fe43f873e8873 0x1cfa14cc2990e7d) (w 0xa5c513482f905e 0x22ae455873e944f 0x1cfa0e8c1d10e7d 0x270439f49c39386)) (q (w 0x20614b80809383 0x1cfa14bcb810e7d 0x2c6439f45918b22 0x68e0d1873e9633) (w 0x1cfa586cb0d0e7d 0x2df439f4b81989e 0x2d765ae873e96fb 0x1cfa51eca3d0e7d))) (q (q (w 0x27ec39f47ef8fde 0x46608c873e93f7 0x1cfa5ffcbff0e7d 0x290439f49e393c6) (w 0x29061808bc88e7f 0x313e3d2856b0f45 0x379a6c3c45114d9 0x29143ec40db81b6)) (q (w 0xe2a522c5ed0c32 0x41a6c5c3c3078a 0x374414f4d8d84e2 0x2e665cc88089b1f) (w 0x211a015c0bf0055 0x16c6324d938922 0x17041d5852e9b33 0xc6453043ab8b0a))))) (q (q (q (q (w 0xebc1cd4a6189ba 0x313c20f87ae9b3f 0x17fc14685dc9b4b 0x4de23681368bbb) (w 0x11b6224840b17b1 0x28125ecc9b50a55 0x127c6574a0588ae 0x31c49a4da789ae)) (q (w 0x2f9c1bc8da2926b 0x18e26d5c1590d5e 0xbf4340804d12f2 0x2f9c1bc8a9b14e2) (w 0x9a42bf497982b2 0x1a146ca86d30c7e 0xa14299897d0c7a 0xac415685370376))) (q (q (w 0x1f6406b89ff0b36 0x11fc40d40d78ab2 0x6ee43989ff0fb2 0x6ee0dd849310e5) (w 0x26c231ec2170d79 0x137c31346bd82ea 0x2784738481b8bfa 0x102c22483371762)) (q (w 0x9d46f1817c9b5f 0xfd42de85010a0e 0x10f41b6839b0b1a 0x26a410685d10a9e) (w 0x227461989b30c5a 0x5f626d85a31436 0x2da2106c0f51381 0x1f84414489d82ee)))) (q (q (q (w 0x10162e68405055e 0x385a3f0c3fb1665 0xeb45cf48298306 0x15fa328c4db0ca2) (w 0x182430389a98752 0x2a0e57c8a82973f 0x27aa6daca910ca5 0x103c5764dc790ce)) (q (w 0x46608c85e49b9b 0x179648c8b0b0b71 0x39a48cc8270251 0x21d41588035050e) (w 0x193c0da855b14d2 0xa1e180868111b2 0x35f46cb81891351 0x1143b9464f840a))) (q (q (w 0x26a659c852e8ee7 0x18a259ccd190ea5 0x39a44444d19907e 0x205e26388169ba3) (w 0xcb26e9c4770d29 0x37c1844b2f965e 0x82420386a1086e 0xfac362420990fa)) (q (w 0x85c5498db48d43 0x864198848708ee 0x17b4439860702be 0x36d62618d428d8b) (w 0x375a5e5cbcb1a69 0x1baa69ac6531bea 0x7440d146eb8ace 0x2d962288b649baf)))))) (q (q (q (q (q (w 0x377619e83e7070d 0x8ae529822b1b59 0x111a6d6c59b13fd 0xf3a6efc41301ee) (w 0x5c0c88403067a 0xf3e31d841d0842 0x10d2201c5c71871 0xe7c3aa44358676)) (q (w 0x170c54c47558842 0xe341df884c9bcf 0x144c4698cb8877f 0x143c2d18a11048e) (w 0x136c558880b0dd2 0x202e2b28e7e8dd3 0x9b63a3826d0ec1 0x1bc2426cec50e9d))) (q (q (w 0x32e60a6817b1d0e 0x1d126f4c9710735 0xed46ea4deb8192 0x21e04382109bdb) (w 0x30743a784550bd1 0x9b63a38bad04da 0x27026f8c3611c71 0x28f4064802510ce)) (q (w 0xbb603782ec9be7 0x37de538863f1d2d 0x184a595cb2b0569 0x1a9e3598a590d4e) (w 0xf0c2cc84cd0791 0xf7e1e983de8793 0x23d26fcc01b12ad 0xc0459b48f58906)))) (q (q (q (w 0x2c4e589877c9bfb 0x17d663a85f50e71 0x152a48dc91b0ef9 0x1dfa6ddc5491b76) (w 0x38163c0877d0296 0x37da703c45104a5 0x9c453e4c95992a 0x42c0828ef500aa)) (q (w 0x37b4057877e94fb 0x36d43578b2e9c13 0x4a2597c16107d2 0x32457689fd101e) (w 0x27f63a3840b089a 0xb7c16881370161 0x2e1a058c687001e 0x3240798125007e))) (q (q (w 0xd544fe4137889a 0x1d1c4db81370162 0x806100873c93fb 0x2d4626d8b510c55) (w 0xb7c4a3cb4f128d 0x1d1400e8b0d16a2 0x375422881290ea2 0x1d1c062874902f2)) (q (w 0x31042814b4f93fa 0x2d460bc87d9097e 0x11440bc8ccd001d 0x2d3e3a38b4f0e92) (w 0x124443989b10f7d 0x33145ea4e0b8e62 0x2c36586862897ab 0x375416f8e0b0ea1))))) (q (q (q (q (w 0x9dc39e4e0b8f3e 0x38560cd873c84ef 0x27f64fe880f1c15 0x322428483b71371) (w 0x135426c839b11f6 0x1144079812718da 0x1d1c5a789fd02f2 0x21cc0488704876f)) (q (w 0x209c63a84f509e6 0x26e609b806316ee 0x24400780690e09 0x1a5c27a84f310e6) (w 0x2d3e5ae80b093fb 0x26e666689b913fa 0x31d443989470f51 0x12fc6368b4f05be))) (q (q (w 0xee439d49479372 0x31d44dcc8730e0a 0x2d3e03489fd85be 0x23ec528822914b9) (w 0xc9c3d48483153a 0x297434b887294bb 0x11345a78073011a 0x18c4fe408d928e)) (q (w 0x2364a3844d011a 0x5d440f83b90de1 0x102c2fa408d811a 0x180c75d8acd09f2) (w 0x5ac0ba8111023a 0x1d1c04689b1029a 0xa3c151408d876e 0x60434bc0b50223)))) (q (q (q (w 0xe8c69a8744928f 0x13e42f8821b0782 0x20c304860b09ea 0x1a416f89b718ea) (w 0x251c00743a3803e 0x7a40f381ad0746 0x2e020d6c73d0096 0x12fc63684470236)) (q (w 0x20c01f80f309ea 0x6b409b806318ea 0x1cf40f4818105be 0xedc3a3808d0096) (w 0x2342b2873c811b 0x1af4439878a811b 0x180c05880731626 0x1bd41dc87288163))) (q (q (w 0x2c4034811b85be 0x3d44e187d68163 0x46a058c0b1026f 0x3cc031803d1ad6) (w 0xedc3a3808d0162 0x31d44238dea811b 0x2c61db88270192 0x5d42358adb1371)) (q (w 0x218c09482dd155e 0x1a1c226840b0ed6 0x13e208dc60309d2 0x6b60a681751612) (w 0x252a08dc11b0e89 0xabc43981ab036a 0x26c43a589cd04fa 0x120c39e8d7b001e))))))) (q (q (q (q (q (q (w 0x35407780f3087a 0xabe08d811f0252 0x5340ba8ebb09f1 0x46e08d8483055e) (w 0x1d02157cd7b0e95 0x234058811b026e 0x1d42046c3b70e8e 0x23604680b19baa)) (q (w 0x13d425f833314c9 0xb7c63a89b1029a 0x23409e8dd50ea2 0x1ea208dc3b709d2) (w 0x21cc47f87c71172 0xb7c2b88c75026f 0x13a409e8199108a 0x21142b881368747))) (q (q (w 0x23409e8c750236 0x1d2a21ec3b709d2 0x211663a8745118e 0x13a409e843d0336) (w 0x47a21ec3b7011a 0x10f4413816b10c2 0x2341db811b0746 0x2112058c0b10e8e)) (q (w 0x2d447084e9027a 0x1b4033800f05be 0x1d441db808d0162 0x3d44e9408d9baa) (w 0x2d14046874e8163 0x5d46b9408d8e8e 0xe8e629874e8237 0xfc400c43b7811a)))) (q (q (q (w 0x69c2148bb31ce2 0x6644e8b191802 0xe8a214c14b0e9d 0x99c4af82450032) (w 0x3fc50380ad11f6 0xb7416f808d085e 0x48c5bb8b5505a2 0x115c1db401982f2)) (q (w 0x1ea200ccb550032 0x2ddc03940ff9362 0x5e4668845716ba 0x2345aa83a284cf) (w 0x23200cc01904ce 0x387419c42678852 0x66c0f981f111f6 0x23ea0cdc2dd1baa))) (q (q (w 0x2d443a941f1979e 0xce417c8dd50ea2 0x4a40cd81f103ea 0x99c3b2801902f2) (w 0x5e400c81df16aa 0x66e5eb83fc8033 0x1af42d583af0b7e 0x6416e88fb062a)) (q (w 0x66a0efc2d1154a 0x1484586419b89c6 0x138c0cd85bd0b2a 0xc5435e85ab174a) (w 0xb74046842f11f6 0x2a940ef80191baa 0x13143a4419b85a2 0x20e041874883bf))))) (q (q (q (q (w 0x257c3a482f91671 0x37543a8808d085e 0x7c60ba819b0032 0x334c637890b09e9) (w 0x1d440468749085e 0x7c4041819b1baa 0xce417c82df0032 0x207a0f9c2d1154a)) (q (w 0x37543a8893d0916 0x7cc3a48753011a 0x640f880830336 0xf0c514401985be) (w 0x32743db4083899a 0x27c4076800f1a1e 0x1e7c4b684910fae 0xb7416f808d0e62))) (q (q (w 0x66e00c8dd50ea2 0x1d3c08cc1190031 0x7ce1c8801883e3 0x31d443981ad01fd) (w 0x108c16f8dd50ea2 0x66c0f881f30e7a 0x273c62440ff811a 0x1d4c2f589eb01aa)) (q (w 0xa2c43988ff0c12 0x1a940ef86828337 0x23420b86131452 0x23ec65b813d16ea) (w 0x6b600c828b01fe 0x26947598c430f7d 0xb744b68dd50ea2 0x77e00c828b01fe)))) (q (q (q (w 0x2de43db802913ce 0xd8409e8b75147a 0x3fc47d8cb70f72 0x7c604680190516) (w 0xcec0f181ab03bd 0x17455d8389042e 0x20c0d68a591aca 0x21cc299847308fe)) (q (w 0x14546878dc70f7e 0x1cc43dc836103e2 0x28f40c0873d05be 0x4f45ba8dd50ea2) (w 0xa2c07f88fb196e 0x27ea0d6c08d0032 0x1c9c4d888ab0226 0x122c39a8b6b0ea6))) (q (q (w 0x2dd40d6819b08e6 0x1d4416f808d064e 0x28f409e82a51baa 0x23ec65b82dd12da) (w 0x1d3c00c828b01fe 0x5e44c540ff8232 0x23200cc01901fe 0x3fe00c80c918a6)) (q (w 0x2345aa84291059 0x1da07fc0ff0032 0x37ac00c41138ab6 0x8f463a87fa8233) (w 0x6406488270e92 0x6604680ff0232 0x2363e880cb00ed 0x1802033c0670e79)))))) (q (q (q (q (q (w 0x258433440ff8516 0x1d2208cc4830802 0x2af439e413d96aa 0x46608c813c8337) (w 0x4f61cd84af05a9 0x17a439e886d0031 0x1d2c08c874708a6 0x4643a3845316e6)) (q (w 0x15ac0778b708233 0x2d143a341ad88a6 0x2fdc3a28119047a 0x77e0618a048233) (w 0x1e220f1c48b0c15 0x1ca437a83b9163e 0x2ec41cd8bf90f02 0x3c0798bef1776))) (q (q (w 0xee4364878883e3 0x7ce3c087290dea 0x16cc0fac5870b79 0xaec4b68317066a) (w 0x5e408d8d7103e6 0xff42128359024e 0x2ec454384e519c2 0x7c45dc8bbb170e)) (q (w 0x49c0bc8d710236 0x110c69d800f01e6 0x1cf208dcd3b001e 0xed400c41f183fa) (w 0x17444d9411b8236 0x34ca0f9c4e105c2 0x151c2a4835b0356 0xd6c60b41fd81be)))) (q (q (q (w 0xbe46a482b1042f 0x168c06f81fd1596 0x18a441b83ae84cf 0xb5607a89e485a3) (w 0xcc417e82550799 0x265a18bca9b065a 0xf2c46c433588a2 0x24341dbc2570723)) (q (w 0x8b436a43fd8b8e 0xcc4017832d1ace 0x2caa21ec10b020a 0x286400d88890386) (w 0x2e2271c1990516 0x23f2290c7511b26 0x16ce14582b50386 0x17a623d848d1489))) (q (q (w 0x1d4c3a8814b10e6 0x1a404a46298e92 0x3b4120800f00f6 0x16cc4c882b501e2) (w 0x276c4e088fd107e 0xa2c39186f1104e 0x5340ac8161184a 0x13440074669864e)) (q (w 0x31450c44d18e46 0x3b405a89c08d07 0xc9c341800f0d4b 0x1d1a341c709105e) (w 0x115c22d83a38746 0x7540238983186a 0x1d1235ec9d31ad6 0x115c22d855704c2))))) (q (q (q (q (w 0x3c6878b690e96 0x3d407880ed0e8e 0x1d243a686f10d7a 0x1c24334814d02aa) (w 0x1d12130c6830e7a 0x115c393c9ab0802 0x96c0f347658e92 0x2da409486f10096)) (q (w 0x155c15a81ab0eca 0x343c174874b107e 0x3c40768747001e 0x1af441380d501ea) (w 0xa2c3a4874d0e46 0x1c2434182610e7a 0x1c8a130c14d0cd2 0x7ba2abc26102a2))) (q (q (w 0x1ddc3eb46838fda 0xfc428245578aae 0x303c238839b09ba 0x3c05480ab015a) (w 0x2a63bb89f112de 0x11cc25587fb0e89 0x378a054c7470152 0xba441f8b4d175e)) (q (w 0x155c3a487690152 0x534130810102be 0x2a613081510e46 0x2a41458cad11f9) (w 0x1c8c0a887088157 0x1d1422b8b68815b 0x3c0aa814b0de2 0x534391874f0e8e)))) (q (q (q (w 0x2b430080ed015a 0x2a42b5828b0156 0x23f42d8862c84c3 0x136c05682e9107e) (w 0x986054826101ea 0x1d221f8cc250e91 0x98605582610b02 0x155e7478e6b0e2d)) (q (w 0x1d22055c0ab0159 0x9844e046bd9846 0x2ac30087fd064e 0xe8a055c28b0152) (w 0x98622b845b08a2 0x3c0aa80690de1 0x2ddc09480ed0e46 0xae2300c14d0246))) (q (q (w 0x3243fe80d31306 0x53414582610c02 0x114422b83a281a7 0x209c0a682330246) (w 0x1fbc630423381a6 0x3d45aa874f10ce 0x3d463042338466 0x8cc0948457023e)) (q (w 0x1d3c0698827029a 0x209c119812908b6 0x1d32069c14d01a6 0x1d3c2b584590e4e) (w 0x8ce07a874701aa 0xffc51e8a951885 0x395403b84370e8a 0x334c09984d10ea2)))))))) (q (q (q (q (q (q (q (w 0x1d4c3a4874702b2 0x343c35e8b690466 0x3d407880ed001e 0x34c055814d01aa) (w 0x34e06987488467 0x34c4e088270b01 0x1b32069c233064e 0x321c3a842338482)) (q (w 0x111c6fa8d7484c3 0xafc25f83cb0b36 0xc8c3ec89ff12b6 0x1d343eb89d305f2) (w 0xa2c44b80f912f6 0xafe3a985ed064e 0x180c27482f90c51 0x23f21d1c0ab04c2))) (q (q (w 0x3dc007807b0466 0xafc1d187d7056a 0x534145814b0e8e 0x34c38482610ed2) (w 0x8e43f042338156 0x16cc02182398482 0x23f43b4814d056a 0x2ac19389d90516)) (q (w 0x125215fc0d30e12 0xafc17c87d90996 0x1d1c4398d650752 0x4ec11987450eb6) (w 0x2ac3a9826109d2 0xfc2119c0d307e2 0xec599426181a6 0x8ec2ba83fb013a)))) (q (q (q (w 0x8ee069814d048a 0x27c415a85b30471 0x1d3c14588fd0476 0x34c119814d04c2) (w 0x1da406987088467 0xc9c4ec42338466 0x34c05682330156 0x15ec1d28a7a8157)) (q (w 0x34e19d8ad6815b 0x1d22041c35d0105 0x2eb458b874712c6 0x8ce2ba89610e7a) (w 0x1cf411cc0ab126d 0x9864e988888477 0x3114271800f01ee 0x1d3c09987470476))) (q (q (w 0x8ce14587510466 0x8ee3bf80490ed9 0xafe2108e891719 0x2b521aec5ef1a85) (w 0x1cf21d1ca911b6a 0x646fd44378aea 0x13466458da4892b 0x2e120a7c23d029d)) (q (w 0x117411e44e382d2 0x15d600c89c088bb 0xaa0b7c3f902dd 0x1144328402b80d2) (w 0x1806582823c8b67 0x1d8a314c0191aed 0x104c00646518516 0x83600c820c801b))))) (q (q (q (q (w 0x36c20dcc59b0371 0x8bc11544138aba 0x8be00c8df28457 0x2532005c00b1419) (w 0x120c5c646cd8aa6 0x8662f682188e4f 0x37423b1c169177d 0x157c1df47658c1a)) (q (w 0xd9e1b383c8877f 0xcfa1a0c5590681 0x276c601433f8abe 0x9bc39e43c98baa) (w 0x6560ca873c84df 0x1cf22b9c5730e79 0x15a439e45718ae2 0x15b62b6873c8ad3))) (q (q (w 0x1cf213cc2790e79 0x98c39e426584ca 0x1be037873c84c7 0x1cf2036c06d0e79) (w 0x19439e406b80d6 0x6660cc873c80cb 0x1cf20e1c1c30e79 0x71c39e41c5838a)) (q (w 0x7360e6873c838f 0x1cf20e5c1cb0e79 0x67439e4197832e 0x7260e4873c833b) (w 0x1cf20fcc1f90e79 0x7fc39e41f783ee 0x7ee0fd873c83ff 0x7520e9c1d903a5)))) (q (q (q (w 0x7640d341d583b2 0x6960ec81a4834f 0x1d2039c1d900e5 0xa14143407583b2) (w 0x1cf64148d6483b3 0x7fa295ce150a55 0x72c2a5476d84ee 0x1dde2cd8ae08a97)) (q (w 0x8023f0c1c9001d 0x27e415a4117822e 0x20a613b82028ff7 0x74a17bc2c305ed) (w 0x15c4295482d847e 0xbc652982f0905f 0xac4142823507f9 0x17bc55f43fd855a))) (q (q (w 0x13d42f7c4f90782 0x101c6e286e4906f 0x32941b086750d9a 0x12cc1e38208908b) (w 0x10c462e88af17a6 0x17b42638bc118de 0x95c6ed83fc8413 0x4221fec5ed0602)) (q (w 0x15b40fd44b3829a 0x3a431c2790396 0x7600e889d9572 0xeea44ec06d1139) (w 0xc4421e43bb80fe 0x15b221ec1510623 0x17442a3854f03a6 0x18fa0e9c9b30b46)))))) (q (q (q (q (q (w 0x9941084547906a 0x72c4d2463f84de 0x16141a7852e9157 0x9dc2b885c0869f) (w 0x26a457c3f50b0a 0x1d201cc09f0072 0x2dc091409f8036 0x23660368d28816f)) (q (w 0x3a05bc0ed016d 0x1c4a470ce7518d6 0x134247fc71f0092 0x10e621784390092) (w 0xae417c85d91325 0x72c57980d50576 0x39d4033800e89a3 0x19f666d867c9217))) (q (q (w 0xaec67e8bbb16dd 0x19c08d490d81ea 0x72407c82ba928f 0x2e1c5d885769297) (w 0x2bc38745778816 0x257e5ce8c28929b 0xa0c6a880331c1d 0x624679818f020e)) (q (w 0x41a0c7c8b700be 0x752018c031006a 0x3d42bb45418a82 0x103c5b0800e8aef) (w 0x75415a48b78bb6 0xa2c5b0895106f6 0x18ba1bdc0c90032 0x28fc2cb85cb14ee)))) (q (q (q (w 0x28f2358c1b50d62 0x1b46dc49918332 0x265e13c82009327 0x269607881c917f1) (w 0x249a4dccb6d170d 0x249e2b48511033a 0x46a4e1c35512ad 0x46e205800910a2)) (q (w 0x2ee24e7cce1084d 0xf7c27249d98816 0xf7e2c18d9b13b2 0x26004840b128d) (w 0x18fa35ec2790d79 0x251e69081ff0522 0x36824ecc355136d 0x357457449e5846a))) (q (q (w 0x27ae6958e7493cf 0x23124fcc3d91ac5 0x179c0648a3d116e 0x22de20589b88bcf) (w 0x2272462c01f1bf1 0x385415149b98396 0x21ba4fdcaef051e 0x27f6091812700ce)) (q (w 0x28161008def03e1 0xaec15c821d03fd 0xaec0e18210843b 0x281e504883f0522) (w 0x7fa506ce151045 0x37fa50cc1cb0ada 0x3442514c0ed0526 0x59c57e4a3f915a))))) (q (q (q (q (w 0x2d1a52ec2551582 0x15a44cd4a658752 0x8740f8499b8396 0x1ae0358996843b) (w 0x1b524cbc3031b59 0x36dc4194005800a 0x25f430c8803163a 0x146a30cc5ed0a1a)) (q (w 0x1ee20c6c57d031a 0x164632451b8ab2 0x6ce1e881b280b3 0xb7447d81c30ca1) (w 0x22241d68bd08afb 0x183e2fb85890c1e 0x129626f84a5048d 0x22241cd85ab1035))) (q (q (w 0x1e32328ca8b0c1e 0x11cc25088338c8e 0x29de3288e47100e 0x29dc1cd8b1f1065) (w 0x391c545880708e6 0x16242f248338ca2 0x168c2b6881b0736 0x121431d4a779516)) (q (w 0x2abe3a58a7b8312 0x155456f88191281 0x18fc6cf45558a1a 0x39443958a7b0ada) (w 0x183c62885a3063a 0x29da4a0cb1f0f1a 0x25043bd827f19e6 0x168c40d8a8b0f26)))) (q (q (q (w 0x65410049418c1e 0x29de0e2803d0422 0xe6a53dc2230351 0xf542df4abd9036) (w 0x6540fc43d58b52 0x2b3616e8ada957f 0x70c3fd4ad789c2 0x27e467847fb8b56)) (q (w 0x2274007897392e6 0x476033806d023a 0x356a4fac1c313e9 0x27e64b289f50666) (w 0x2b7e6cd85671cc9 0x19ce2b681c70ce5 0x31e2479c1b511e5 0x18fc293890518fe))) (q (q (w 0x160c5ac82c90ba2 0x96c69242c98ae2 0x2df41064ae180ba 0x9942858b62841b) (w 0x2bce2b685a70ce6 0x1df257ec5c914d5 0x2c263c68ded015e 0x16dc2de8be50c7d)) (q (w 0x2cae6c08782961b 0x15c43b24185830a 0x107457e8b888ecb 0x2bf62ac805f020e) (w 0x375a0d2c0290349 0x9bc2e04b338b06 0x94459cc5710b0e 0xe561f7839484a3))))))) (q (q (q (q (q (q (w 0x2d362b88e150a5d 0x2d3e26d884b17d5 0x9a41c586b91089 0x15641b081db164e) (w 0x16145a641db8a1a 0x2e9c36642699ce2 0x2d5a366cc851006 0x200e2d18a79114a)) (q (w 0x164c0d083531389 0xd4e595877c8343 0x164e3968d810e65 0xe6a0b9c1730495) (w 0x216219ac3351b0e 0x65c2c3852f0676 0x1cb63be83530ae2 0x18aa422c5b30669))) (q (q (w 0x229626d8baf1856 0x16a42df81f517c9 0x35434141f587de 0x23cc158835b0b2e) (w 0x1a0e26d81b51c72 0x7e24e2c1c500e1 0x2ff41cd4a7794ee 0x2cae22b817912e2)) (q (w 0x9dc53c83af1755 0x2d462d18a1b0ada 0x74c2a7804303dd 0x26cc2e885a30fda) (w 0x16342de41d389b6 0xe6c5b1c3f516c3 0x7ba0e9c1d306da 0x68400780f90ee6)))) (q (q (q (w 0x30cc2c685c117ca 0x25dc00685d30baa 0x2ebc1cd83f509b6 0x242a006c1350632) (w 0x115c0bc80b711b2 0x8945d08b0c826b 0xc4c4b68571044e 0x5ec1fd8339119a)) (q (w 0x24c39c8d990e06 0x3a3450941a184ee 0x7be3ea85cd080e 0xad2189c3ab0735) (w 0x34a4148804b1542 0xce4470824d154a 0x4f205bc179016e 0x4f60bc898d131e))) (q (q (w 0x4d40fc885b18b5 0x2e0a2eac56d04ee 0x14a23b9c1970b0e 0x1b4007485b832e) (w 0xa4c4bbc06711c3 0x98607a82608527 0x242e14589851215 0x27046b580c50fc1)) (q (w 0x1940fb40c58d4a 0x3e46b5498f8392 0x172c14d40f98392 0x1de63bc878c9427) (w 0x2a863be80770efd 0x174c5e38b41087d 0x28425a0c62b0c5a 0x183c1cd84df05b2))))) (q (q (q (q (w 0x802130ca8b04c2 0x15c470a827900de 0x1552508c7830dea 0x1e0c46e8b6d9466) (w 0x1e143948857100e 0x2bdc67a48578c06 0x2dbe51882b7097e 0x2dbc5b8c2f90659)) (q (w 0x162e07a8a070b16 0x2a2c2c58aff10ad 0x8ec7288c2c8b17 0x20da2c5cdbf0b16) (w 0x2dbe3a888378906 0x274411d458b8b16 0x162e2c58b6f04c2 0x1602508cd7b1421))) (q (q (w 0x1b5a5bac7411ca2 0x1d425bcc1910cde 0x19a45084b7d98ee 0x5845ba8b7d0ea2) (w 0xf8c128458b8b16 0x2d9c04284f9097e 0x1b0c40384731ca2 0x4344854251941e)) (q (w 0x283406286a5021e 0x43663b8096818b 0x1b0c50780c504a2 0x43c5ba810c821f) (w 0x162c3618a0f018a 0x4362b886ba818b 0x2bfc087c34316d9 0xed413087af0f5a)))) (q (q (q (w 0x2dbc03b8603021a 0xb6c2c04251818a 0x15c42c185e50b56 0x129413c8d2e8b17) (w 0xe3439a86ff0096 0x53424084f10aaa 0x231c1a18a8b0c06 0x5843a583431466)) (q (w 0x1dc3a3858b02b2 0x9843a3438d84a2 0x12961c68b7c84c3 0x38545ec833b184d) (w 0x2d322aac74b0ae2 0x1ccc2c5c5790676 0x155441388f50842 0x12943a88d7b0906))) (q (q (w 0x9461288159071a 0x98620f83b504c1 0x31dc47a858b0841 0x1b0c13080970906) (w 0x1c8a062c0c504a2 0x2a2c42b82519ca2 0x2a2c536839b073a 0x36fc1da80770e8e)) (q (w 0x98606285df08c2 0x29b41c6c60f0735 0x43c64b44a59516 0x1ebc0af810d15fe) (w 0x180c13084a50e2a 0x31403b85df08c2 0x3141f88b6e821b 0x142c295410d821a)))))) (q (q (q (q (q (w 0x43e5908a750676 0x233404284bf1401 0x12e41d68b671672 0x17dc4038a8b0736) (w 0x21653686c30aa2 0x8f404285590f5d 0x20da042cc77012e 0x214252809707e2)) (q (w 0x322a042c5df08c2 0xe0c61342618ab2 0x25c0f5848309f2 0x314086808504c2) (w 0x29dc4708200810b 0x15c447e82d704ca 0x59a062ce150d2e 0x1abc198832d0c7a))) (q (q (w 0x2160428744821b 0x8b412e867d0d15 0x57c6ce83310cda 0x1d24042874282cf) (w 0x3e42908a0c810b 0xddc0988ae683d7 0xe641cb85fd0822 0x5c60b886f08263)) (q (w 0x1d44123c9d5048d 0x52c3a3808509b6 0x15c407e4261810a 0x98442c83530676) (w 0x23b45bc8b9e81fb 0x84c6c78d81053e 0x98604282611866 0x3f613083b501f9)))) (q (q (q (w 0x1d1a130c14b0e8d 0x3f6042814b01fa 0xe0e3c48e850dd1 0x1ba45458cbb0591) (w 0xe5e07e80850ea2 0x2bd21d6cd930e51 0xe5417c839b0d9e 0x136c2288d871682)) (q (w 0x12961cb8603010a 0x11c42d582cb0641 0x136c208849f1036 0xe6c1f78be88597) (w 0xeae2b88e150756 0x30cc6c982e90e45 0xe5c07e80850e82 0x16542d485bc8823))) (q (q (w 0x127e252870888e3 0xfec1d584710735 0x5343b4824d0496 0xbe4165832d0656) (w 0x1c8c17484db1402 0x180c04280fd1b26 0x127c1cb8411054a 0x11cc2d488be81fb)) (q (w 0x3f413042cb8736 0x91a042c745010a 0x8d40de40fd89b6 0x1bdc3b88e86848f) (w 0x3434081872b195e 0x2160428742872f 0x2141d5ce470ea1 0x11c668687228823))))) (q (q (q (w 0x21413b82030032 0x391c38f44118822 0x1d44419874a893f 0xc643fd82d2894b) (w 0x1c6225cc70f0e0e 0x1e0a0f5c70f03d6 0x2d0418a83191672 0x2c1452784bf07c6)) (q (w 0x14840a98b148a43 0x31dc3018d7b03d6 0xef42b8831283d7 0x20ac1e7874b0302) (w 0x9dc13f8c391af6 0xeac0f5848314da 0x21420885df08c2 0x15c470a8312879f))) (q (q (w 0x29b413b871915ae 0xc4c44c8b148627 0xeac0f583cf1af6 0x21420885df08c2) (w 0x253438f41eb8e92 0x127c68684b88627 0x6860d087888757 0x229416988af0b25)) (w 0x684686872d0632 0x2b6c10585df0756 0x7ac4228e4709b6 0xd0c3b5010a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,238716071971020804),(3,3173083187703512612868),(4,65289927318514504312086568),(5,8117549285463603519621),(6,5172628536712198137777280926482473),(8,144131132739493893),(12,12953264180),(14,7932924201697455186054),(18,990910679572848773),(21,7231862353554964619397),(24,4764934151),(28,7674638256168252833927),(32,15436669071),(36,139102516093015),(38,391835709717291015),(41,1842020079102066713),(44,22541934731281),(48,257522661221307960915172458512),(50,79723788034088),(51,84121834545192),(53,1044925283235307560),(54,84121834528808),(55,84122371432488),(57,648593671881523241),(58,684622468900487209),(59,66527433515093),(60,38386900045998382567800838),(64,41875144485144063628145144922815725621),(65,544757998046270071656327864399),(66,9408875422067284975656),(67,932347388990988431),(68,1139534415212847257),(69,62871743399174749788635270),(70,9372063008604333727829),(71,1035933475532513344),(73,123708011634845),(75,1135033558257049705),(79,684629066171596841),(81,1270064574820999191),(84,9408875406115842981921),(85,100609676443681),(86,4612235524109293625421),(87,139103321989303),(88,968374536943902772),(90,84122639949876),(91,4564077015301018323142888183889961),(92,5608481308422950846488),(93,1013428677709635731),(94,117107988783156),(96,117112150016204),(98,1031410636598706216),(100,117108257234996),(101,1144040757646008425),(102,117108525670452),(103,117107988668468),(104,123710025162956),(105,108310284689493),(107,2576175541247389840785158816604182),(109,30239321432071),(113,7969817682696907849860),(114,69827377356839),(124,968374534258720808),(125,67103352950441142543122578),(126,140204712927447),(127,1040432129505288244),(129,14831755317),(134,2109620692289712716720282995712032),(135,4706086036021052018673806861467680),(136,90169886793780),(137,544992185599828009),(139,70124191530241297738801192),(140,16711688345),(141,65289927318514506325500039),(142,69521167552040125416415272),(149,224853819129881),(152,42373807869564909776436282844815491206),(153,16979533911),(154,8301994206005082398760),(155,1144039663905775708),(156,66498963579883003948662917),(158,8302007728899263537305),(159,1139534415481471191),(165,123703179010133),(167,5755942663878540451868),(171,4686017986907825692697),(178,8389492789),(179,37782510824070576884359184),(183,923344037020311688),(184,123705863938064),(185,1013431975707943069),(190,631419243803629897687973953687),(194,9335043393276317450293),(197,51682885181459),(198,4612154448320548741165),(199,31435797795506767761055769),(201,1035911485299957784),(202,95118829191208),(203,125905692565544),(204,90718635196456),(205,136904298405928),(206,125905155432488),(207,125905692565556),(208,631418941203226562718366867496),(209,71939794170730649035915316),(210,887303695665373225),(211,1026915284114505769),(212,1026915284114505781),(214,136903627317395),(217,129756265242800),(220,4685941425715099918383),(221,38388006922706447633989661),(222,17531416839961858464342022),(223,1026926276277772352),(224,391858251249393671),(225,100617059360808),(226,96218475716648),(227,127005338427432),(228,100616522227752),(229,127005875298344),(230,127004801294376),(232,127008962437172),(233,42373970151126170817317549511334543533),(234,1035923583015108649),(236,1416262035217067225583749366279567945563971608),(237,311998673296354778566795640857),(238,4058752127205888040982),(239,123709353599129),(241,68726725287965),(245,631418941535281516874216153128),(246,9371648620262064889941),(247,255044061059634071796221026329),(248,1044926384022028328),(249,1148545463832207567),(250,631424381922875744841203294249),(251,792724804889280552),(252,1044931881714614312),(253,8560081975006121230376),(254,71939646596776401702412313),(255,1044931881714384936),(256,1044931881580167208),(257,1148524019664003225),(260,38388006918203397829484569),(262,968383333573795892),(263,139104865656919),(267,1148545463831027751),(268,69827377504303),(270,8560113500202573299752),(277,572014334193311791),(279,8117540287061985271860),(281,824226905892225049),(284,824194469426700313),(285,1139528365683712054),(286,8322211925),(291,33549831559837081724575750),(292,16040190086),(293,1013431975707672733),(296,140204712583196),(297,557140121031331022552951160860),(299,572024230267854903),(300,35737148063761),(304,123709420413013),(305,97318524297256),(306,11879702568),(307,77077581330136376671658009),(308,69219046912733641701752872),(309,463918594536169494),(310,139103523578070),(311,11879686184),(312,1787959290313760772),(314,12483698833),(315,12953460776),(316,11879456808),(323,1416262035217067225583749476978046786330763288),(324,4630945797),(325,12282388532),(326,12550823988),(327,12013690932),(329,824257148368265256),(331,1044961022799355956),(332,8117526774614708133940),(336,122610378350624),(337,97867541938228),(343,125352714969173),(351,309514027177327146810932207641),(352,69822948237338),(354,314470321470447071964445335577),(356,9335083949321524772904),(357,631416523572975331779039068285),(358,544974042382540825),(359,8449622214436684669076),(360,77078245444453733084176416),(361,12953436317),(362,9408807852128613900340),(363,12550643764),(364,16980074548),(365,16979968157),(366,12953428020),(367,12953296948),(368,9408884439714182652111),(372,11611119668),(373,16979959860),(374,76472970765273749857050711),(376,38387896039554180803002384),(377,97926828761958441661038596),(379,1135012121001820213),(389,1432213955031851062),(390,4648867771589467684908),(391,106115690905654),(392,292763114984939545),(393,8301904111468586385432),(394,140200686117036),(395,1842042070945308704),(402,139650796011694),(410,77077507516134643631399065),(411,1139534415213011140),(415,563016480653418504),(416,314474553374961569013124489260),(420,68726255427661),(421,1144014920733589556),(423,1044961021927202980),(424,1013427027905290373),(425,1026937275487273013),(430,68725987041312),(435,572025879065714767),(436,33249297426088228964261943),(437,98531291680774055686422596),(441,35737148006417),(444,35737148137504),(445,5111736737828145618171040608190505),(447,554003234286264407),(449,631417430045862005977072975924),(454,1148557007831810100),(456,4095636603756207259692),(457,224306412503116),(458,76170628670472686065541273),(459,557140120145522456615230808089),(464,57180846399558),(465,21104030036372685446239567487525290016),(466,68727664648261),(467,1639370194458026028),(470,819740902477701174),(471,130857454641328),(474,450613),(475,2576168107864461350941290377101356),(476,68725986533393),(477,69219120677191388044173457),(479,4464566976134622248968),(481,69827377635407),(482,69827377619015),(484,138000387440692),(486,224854020571180),(490,9408884431467107180720),(491,7637744768020833730696),(495,42208120882845048719669029824731029639),(496,218254735982601),(500,563003284902903825),(502,100616052645952),(504,123155503390753),(507,123709689569425),(510,38388006918205595376345110),(513,563017579560869933),(514,17282053276055325211179728296827092996),(516,11602063208964857975671800951727438177526618636332),(518,986407079945412756),(521,463922444504588329),(522,1017926779175133331),(527,16979255381),(529,66526292647977),(532,136354542051413),(533,13503588686185123004494),(536,572025878663061551),(537,702640713217089569),(538,127008961830981),(539,2039848),(540,9334737114967692730421),(542,35737684910105),(545,8523368657784918974599),(549,16711868629),(551,136904567431383),(558,572010484829167648),(563,8412435941728367149110),(566,69219305198682468769243342),(567,67405731997284298554245260),(568,85770296270901),(572,9408307908583805607961),(580,38085000704551694606196761),(586,869264005636980760),(587,58035486799474759088373812),(588,13503588675189469765710),(590,1148557008301646014),(594,1148536110801780800),(595,9408969986661927780404),(598,1148557008771539127),(601,88512363937800),(606,1751935993403334700),(616,8523219990610918957096),(617,4649007398023202455628),(625,707149264204210309),(627,8781695141208057888974),(637,8302003222551192674454),(647,9408979010356273111092),(652,1148545463832027319),(653,1035951067718557792),(654,35736879603737),(655,55531041890345),(658,70126220505415531740192793),(662,69823350833199),(665,572025879132741702),(666,563017029201076269),(668,4464607518428148318249),(669,2231322579063310783879495375011844),(671,3837386676580475330592),(672,69521425955105633276846121),(673,1139533859148005463),(674,1139534965237276850),(675,1824008432324231172),(677,8560329705973257527336),(683,1008892088639037473),(689,454892702644117512),(692,128108608659496),(693,2040039),(694,15638257704),(696,15638241320),(697,136904835899432),(698,824242854515867700),(699,69521204589672050697101465),(702,106115153428520),(704,85768417058849),(711,140203236565127),(712,1031441424602669108),(727,1148544913673674942),(729,9408852905719288570009),(730,369324308247527443),(746,628943363725050130487401717800),(750,1148542163887808564),(752,136904768757973),(755,75263602223817844864352308),(756,38388006891179600975142974),(759,4612122919824219709472),(762,1135023664799686749),(764,1013431976379195590),(765,69521536635570073923379337),(768,436900846740611104),(775,140204712763444),(777,97926828761958442332684358),(778,1044961021926613044),(780,2576175536109455283082613892792364),(782,8707800052130662187183),(783,13429792690595730858028),(788,9408839382815643959320),(792,213856219611140),(793,436900846605959197),(794,216055242866692),(795,127008962633926),(796,218254266122244),(797,50583239565348),(798,468429893160804397),(799,12483698728),(800,3318039),(801,224851335888900),(802,959351393092788276),(803,6174711861),(804,3837138962656239099909),(805,5608377720134768689176),(807,13429792686745225437225),(808,140204712845364),(809,3320765255823988736044),(810,3350807),(811,1148518514588811287),(812,3557064723),(813,4685909891720541560857),(814,3318043),(815,3350811),(819,17531453724441157293981700),(822,562985691106353184),(823,3252517),(825,127008761045032),(826,38084963802053049397657676),(827,3252519),(828,436896996973273113),(829,3350823),(830,216057592004652),(831,14646976032994075500562),(832,217707194990636),(833,631417430045465645774994333737),(834,222105241501740),(835,990910129816936500),(836,15905824890),(838,121332028120386471392262094857),(839,3285297),(841,222852783928976735628062687248),(842,216060075294796),(843,90170222338100),(844,3187007),(845,2361467000100808409132),(846,123153691631701),(847,51132995616845),(848,53332622712849),(849,1040437629076996246),(850,864791744037937204),(851,2109618215805171263175116624281616),(852,3318085),(855,222657145061452),(856,631424986090092654239806840873),(857,217709342736460),(858,29319845718424221232062489),(859,1139536058171293783),(860,468430991934496847),(862,1008903627672453153),(863,414377900465774601),(864,88859885128365020432220200),(865,126459139006569),(866,572025878662881305),(867,3318111),(868,139102919524565),(869,1035875746742345753),(870,2555883222985489329609869976092716),(871,10805059646),(872,140202833862860),(874,238716071970914308),(879,2555858464184223903071264458350610),(880,238716071971201030),(883,53332488495121),(885,1148544913942257870),(889,972895730300821651),(892,15053106167432971141196),(901,106114617499808),(902,9335016377178527531072),(914,468410098126192657),(915,4612104899927413997584),(926,38388006927186405009727496),(927,8117540287063797243956),(938,3394583760066339667993),(939,549710364953614057675222622216),(940,47282557026329),(941,1013428127953821748),(942,10133643272),(943,999917878962077875),(944,139096341798996),(945,65287787225962336526418065),(946,76473007694820935024934952),(947,35736879603729),(948,79169199546393),(949,534854480019500388186961190964),(950,1044941227563221032),(951,463918594938707993),(953,127008962355240),(954,869295344537837718),(955,4686022491058282971183),(956,7896161332229927927872),(1002,56631157776466),(1003,104465886789684),(1004,69827377741886),(1005,572010484829167671),(1006,125358352932996),(1007,69825297276990),(1008,824250550828695592),(1009,4464575975085928947734),(1010,56631157776406),(1011,436899197472735261),(1012,1071984270166614182),(1013,139103724937380),(1014,140203706269907),(1015,7859002109165579575348),(1016,572017630178107414),(1017,51682885394454),(1018,8301994186211859808392),(1019,34088551882774),(1020,51133398310982),(1021,1148522370866470952),(1022,84122639843380),(1023,32946770778245046251143196),(1024,2662693),(1025,1148555909259911376),(1026,8117540287063797211188),(1027,140204712960220),(1028,3542202753600629358668),(1029,544961945942671367),(1030,3837386689776091390007),(1031,106113677860960),(1032,7969682573058013659200),(1033,8486470664936548933766),(1034,468429892758446116),(1035,572017632325853206),(1036,468430992672677956),(1037,140203706245335),(1038,1026904286045216792),(1039,106113677860892),(1040,88521223381056),(1041,100616321007668),(1042,9335025395928627650713),(1043,86321931657268),(1044,1148524018388901928),(1045,3691421732),(1046,860287595594170409),(1047,1031448572635545640),(1048,117107988676660),(1049,1148557008570081344),(1050,6174711827),(1052,121510330744989),(1053,15089679859869974413318),(1054,9150598488138068787264),(1055,140200551833772),(1056,9297843613625530097688),(1057,126457864577158),(1059,8389361749),(1060,1013427027301343385),(1061,9408852906269715611783),(1062,983142),(1063,69825498669118),(1064,7969961814377993674887),(1065,1148541614467752086),(1066,1139534415682797773),(1068,5704810549),(1069,8707908163813707718696),(1070,8043753310768959438996),(1071,1013430327111753888),(1072,118207768879236),(1073,8523220010955307024424),(1074,84122774044758),(1075,100615582834820),(1076,2109618216107587199033608698953798),(1077,68727664812061),(1078,6778429481),(1079,117108257235078),(1080,130300651741276),(1081,8523849820),(1082,571992890495352870),(1083,707149264137011332),(1084,86321931657350),(1085,14832082995),(1086,4095636601008770613294),(1087,1126024165750923316),(1088,38387195238940657437827113),(1089,140204713033950),(1090,83572547723273),(1091,140203236565158),(1092,16979968052),(1093,572010484829143110),(1094,34088551882790),(1095,463926291520200745),(1096,468429892288651341),(1097,68725651185700),(1098,1013430876934242449),(1099,1040449723704950919),(1100,436895896790343705),(1101,563009333156831302),(1102,64986515060298955814387752),(1103,1026926273861558336),(1104,8560329705974398378119),(1105,1013430876934512785),(1106,1148541614467678398),(1107,136904768676053),(1108,9408974512256620175567),(1109,9408879915220948369448),(1110,140204578291884),(1111,1031448023484866600),(1112,56631157776437),(1113,68726255427613),(1114,83015275585544),(1115,8486475169637701173382),(1116,55531511914578),(1117,3837386693622905561120),(1118,69827377856604),(1120,68727664812117),(1121,69827377766485),(1122,972895731307323525),(1123,6778749013),(1124,9298230997419579277484),(1125,70126147164337935236169813),(1127,454910296306556953),(1128,1139537157682937943),(1129,1017933926738911410),(1130,563005484932964393),(1131,9408911461860494532791),(1132,8301994206003068969000),(1133,10133700633),(1134,1026920776303419446),(1135,4685968447310448222249),(1136,689131016531525672),(1137,468400752277372953),(1138,9371981942711529709673),(1139,8560320698774942154901),(1140,137997098778716),(1141,53330676359185),(1142,1007669),(1143,8389361717),(1144,1126024165750956179),(1145,4058752127206357917737),(1146,68726725288021),(1147,391851654649405462),(1148,9372080965826292457557),(1149,12953436212),(1150,11678228532),(1151,5608368711287790272536),(1152,68725651447876),(1153,53332018757661),(1154,1139538264443338916),(1155,46733808017444),(1156,37782363308667531545640989),(1158,8486475169636157939865),(1159,563003286043729945),(1160,68725986926624),(1161,70126220757660545743331415),(1162,122602056810528),(1163,30238717452295),(1164,7969714102104837128244),(1165,7822239228153448603702),(1166,5131994381376608113079821949648949),(1167,38387896237737305700835372),(1168,30240126844950),(1169,117112149426308),(1170,463918594066292761),(1171,1040457422299242536),(1172,4021840605968463151148),(1173,22542136057878),(1174,68725986730013),(1175,127008962699471),(1176,824241199543394336),(1177,7674624745370176069774),(1178,8449599696438547390597),(1179,2751725593),(1180,53332153065494),(1181,1126024165952250003),(1182,572010485164728352),(1183,8523260544995784310824),(1184,5172640916414933126954727141810240),(1185,7674552683927042113669),(1186,720660062952030231),(1187,70125630461850188782829608),(1188,999917878962200726),(1189,968378385771323432),(1191,463901000940683289),(1192,76169411045731338307141684),(1193,1013431975908450337),(1194,140202699579488),(1195,972895731307806868),(1196,35737349365785),(1197,563017027993190445),(1198,8523409190731657134287),(1199,8117540287063797211270),(1200,2040037),(1201,16711950551),(1202,139101174423712),(1203,68725181661213),(1204,16711950549),(1205,139650863194285),(1206,106115691372716),(1207,117657945956485),(1208,1013428677710028960),(1209,8486475169635688046739),(1210,118209782145156),(1211,84122438541352),(1212,38386973832963680410771481),(1213,109413689344135),(1214,38387490413869084560539692),(1215,123709488275616),(1216,9408884439714383716527),(1217,972869339471618183),(1218,7969795168547397214260),(1219,869295345208918173),(1220,106115154313373),(1221,106115154313268),(1222,1013428677844263072),(1223,6752301054681798467624),(1224,7859137218253643218984),(1225,7969952790685863157800),(1226,105011884302430),(1227,572025879065534511),(1228,972865490711134341),(1229,1040457421293019176),(1230,1040435979809603759),(1231,7969961814378463568007),(1232,69827377668125),(1233,896273507364388902),(1234,9408708772935536533544),(1235,1013431976379195542),(1236,8560320682279046193244),(1237,56630687973398),(1238,7969952822025031721012),(1239,140203236548798),(1240,140200685862964),(1241,140204511650014),(1242,124805576818740),(1243,968391031027605556),(1244,69823399006939383589814312),(1245,127008962560166),(1246,468427692124217361),(1247,2287643987311497232388),(1248,864791743836618804),(1249,8449581681490282053765),(1250,52896666505286962776145960),(1251,495453140528324646),(1252,139650863194286),(1253,8302025744948584440012),(1254,1031422181135917108),(1255,628941248031092350388593606804),(1256,140204712583220),(1257,100617059221556),(1259,35737349365777),(1260,8449577176787116400692),(1261,97868145918004),(1262,1148541614467260563),(1263,117659959222405),(1264,1013430327178879126),(1265,990910679572586548),(1266,33551454891329966674599942),(1267,35893516918730857462395918892006711334),(1268,56631627538470),(1269,7969952807179208827016),(1270,140203706032305),(1271,954848893111279751),(1272,104465886666804),(1273,8117540287063797244057),(1274,1139516820879106088),(1275,138550210428981),(1276,9335020881332072030248),(1277,7969952787936882098216),(1278,7969952794534355320872),(1279,69827377872958),(1280,140202632265900),(1281,3557171245),(1282,70126183859667699789512744),(1283,1148518521837371432),(1284,1148518522240204950),(1285,563003285440143392),(1286,1031424929914322984),(1287,1035927977974374454),(1289,811061),(1290,824242854582960260),(1291,62871780468309880617443461),(1292,1040432131048800296),(1293,140203236532443),(1294,15301812329),(1295,1026920778719633462),(1296,468430990793498671),(1297,1148541614803321039),(1298,55528894349318),(1299,4624924244112600370573806167687221),(1300,1148524020133732499),(1301,7047444454062500708488),(1302,8302025744948584366240),(1303,31131979875570177766735876),(1304,140204712902846),(1305,53332421550148),(1306,572010485097168925),(1307,572010485097603104),(1308,1148540514956067020),(1309,8523368657785120546951),(1310,959367336950964276),(1311,9408911456361258533036),(1312,571992890495180825),(1313,139103053717710),(1314,38388006891177951707627582),(1315,454910296977645593),(1316,106115624206369),(1317,85768416796697),(1318,106113676836889),(1320,8389361723),(1321,69827176046639),(1322,69825296998447),(1323,8707800048278948495422),(1324,3542180230654153293840),(1325,1148557008771539137),(1326,14905261975772955222054),(1327,314456114820962973672685223952),(1328,77077323008157111104757920),(1329,127008962617540),(1330,4021840619162602684460),(1331,1148539963723669556),(1332,3837386676580274069545),(1333,468430992672219143),(1334,1148544363515281623),(1335,9408974506756511072358),(1336,22542136057861),(1337,999917329072046233),(1338,3837386691975785865248),(1339,70124560519167615516966952),(1340,1148545463832150192),(1341,125355399610421),(1342,4685909874124798533657),(1343,1148544913942167758),(1344,819723306197762100),(1345,8214690364031415881901383115702304),(1346,69825297129531),(1347,139653010940109),(1348,140203236507838),(1349,140204712845519),(1350,53330676359193),(1351,468418346409599001),(1352,572024229395554336),(1353,69823350923296),(1354,108312969494662),(1355,468427692124086289),(1356,4686022491057880162372),(1357,571992889958408224),(1358,68725651152941),(1359,1148555359436914878),(1360,7896161326732369788982),(1361,53332622827552),(1362,12953534641),(1363,8117535783463230349364),(1364,105559626096665),(1365,53330676416537),(1366,76472232805451454317994120),(1367,8412152193508211761181),(1368,140204712927439),(1369,123315045737117300424278060),(1370,69825498677327),(1371,572010483352526873),(1372,118209782268051),(1373,4021840617514677665836),(1374,1148548761293275340),(1375,8560081978854545457192),(1376,1819489987478298665),(1377,1044962122311065775),(1378,1071986468787331217),(1379,4648863265240792809516),(1380,614085967522769794793001386134),(1381,1148548762098712766),(1382,140202632290356),(1383,7674714813513627435144),(1384,999917329072046230),(1385,3173159765939943784452),(1386,314465183056012789434441646124),(1388,19647184611749197334495236),(1389,140202632290476),(1390,1013431426824708302),(1391,139103724937409),(1392,4464575972337149878289),(1393,34088820334614),(1394,116004651442244),(1396,4503229787092090940668270696914985),(1397,1139528367697231896),(1398,8412688192243149996164),(1399,1026939476591665204),(1400,572025878461554743),(1401,8523183949169985880104),(1403,121502545199136),(1404,1824027674583752780),(1405,1783495277937418316),(1406,36573806486999616899588121),(1407,53332018831392),(1408,117106310848599),(1409,9408965495159814340742),(1410,563003286044188704),(1411,563003286044024861),(1412,1139534415010627648),(1413,1564849),(1414,74962182529262065777508538),(1415,999917328870326343),(1416,67103315556994605969236006),(1417,9298113876332685008950),(1419,53329803943961),(1420,1013430326977044532),(1421,3837386668332997222436),(1422,69827377872990),(1423,140204712829133),(1424,468427692862636064),(1425,16845348956),(1426,122602459422802),(1427,563007134804754509),(1428,130307430326404),(1429,9408852904619844051097),(1430,247727118711201797),(1431,4686035998007196393489),(1432,631425288691045456954275774638),(1433,9335124485017309970484),(1434,9408902454662783434928),(1435,572025878998425662),(1436,125908041441320),(1437,125352446451797),(1438,1139537714687484116),(1439,631416522428858307262318084134),(1441,123709890928846),(1442,16711868569),(1443,4021840609816753848364),(1444,53332622442513),(1445,53332622385169),(1446,1062975419294580776),(1447,77077507516135194125549774),(1448,1148544913673560104),(1449,126451958226985),(1450,16711950489),(1451,77078282337941882249027756),(1452,139105000005852),(1453,140203236270257),(1454,7969952790684990742580),(1455,123709689569486),(1456,1071971074282225837),(1457,1071980420131061933),(1458,8302034750498168823961),(1459,1035913684323213340),(1460,7969714099905276977204),(1461,6752080345311889596503),(1464,12818325536),(1465,16711983320),(1467,972865490711117959),(1469,468430992404308006),(1471,55313042283380487756718167),(1472,116009483796532),(1473,129757876101284),(1475,972895731307823254),(1476,50583239770118),(1477,1842020078028251140),(1479,468429893161099300),(1480,1013430876867567764),(1481,69827377799213),(1482,563003285842878496),(1483,563000535318634528),(1484,3542202751401538994252),(1485,1126026915805282482),(1489,109414628261896),(1492,4612122914325856264217),(1495,140202833731774),(1496,972895731106570390),(1497,972894631594926228),(1498,9408879927867479834831),(1499,436884902143926289),(1500,999917878962176135),(1502,544979540074897433),(1504,4686035998007800373303),(1505,123314270987379752888311884),(1506,1139528917520195737),(1508,35738288889881),(1509,140204712845525),(1510,1148557008100319445),(1513,563017030140936269),(1514,2535603288052326241976796079046700),(1517,571992890495352854),(1518,999919528296767623),(1519,7933059306387204677782),(1520,7563957791726800871560),(1521,8781695140107338227888),(1522,1117020816129425449),(1523,53330676531229),(1526,1035927981531652233),(1528,8302007697010741919892),(1529,88520953921552),(1530,4685972942113311342617),(1531,16711852185),(1532,1148524020133838998),(1533,17114832960),(1535,127008962355252),(1538,8781713156154913759408),(1539,292768064330965033),(1540,8117540287063529193620),(1541,463918596079673369),(1542,423386197419933718),(1544,136904567349401),(1545,14362312789),(1546,47834460635158),(1548,38386715538020300621275180),(1549,1837521980321570894),(1550,16980295892),(1551,32946032750835767664033833),(1552,959367336950997044),(1553,79171347292193),(1555,68725986992196),(1559,37782068178787746623897644),(1560,69827377766429),(1561,1148541614467506348),(1562,9408852905718818726041),(1563,68725651120165),(1564,563000534513369133),(1565,123705863938112),(1566,56630687997974),(1567,1135037413527888044),(1568,14832099453),(1571,4685909891720541642777),(1573,9298113862042724507672),(1574,9335065929424986906676),(1575,116556286443604),(1576,140204712976574),(1577,123709286195287),(1578,140200484135007),(1579,1130525566690705558),(1580,77077802650529023699435670),(1581,1013416031782568089),(1582,572025879535558743),(1583,6510272597),(1584,123709421158521),(1585,999917328870719511),(1586,15944596463624),(1587,9371959417022582866041),(1588,122606351818844),(1589,104465886683271),(1591,572025878663061566),(1592,7315300397),(1593,69827377405997),(1594,954848891298914397),(1595,68725986992181),(1597,1148557008704036916),(1598,30240126869509),(1600,1013431976445812881),(1601,1139534415213011092),(1603,16979828788),(1604,15101280465),(1605,1139537163924217958),(1606,55529028624425),(1607,1837521980522930254),(1608,544991085953720361),(1609,1139533865389334624),(1610,2576123542324171619412141500735506),(1612,463901001746030614),(1613,631406847849362325410199158806),(1614,55531511930965),(1615,2751668246),(1616,47832447131673),(1617,314474553005990655443782287404),(1618,56630687506451),(1619,869294795318018076),(1620,468430989786751023),(1621,8412670166289969750057),(1623,1013431976714281105),(1624,495453140528414807),(1625,60480052568151),(1626,47832447000584),(1628,123708011454489),(1629,139103322218702),(1630,1148541614467260561),(1631,55011880739619910873260086),(1632,4649011904371877331020),(1633,38386715538020300755378208),(1634,563017029335531597),(1635,140204511649887),(1636,722988418703555085364703068164),(1637,14315123789751604518916),(1638,7969961801733610037300),(1639,423386197419933721),(1642,572017629976780822),(1643,38386900045993434027507756),(1644,544991085618315332),(1645,483381),(1646,1022438075987951764),(1647,7969952822025702842501),(1648,1144037465621504206),(1649,468430992672366599),(1650,8781695141205171814550),(1651,1044962121573064870),(1652,38387195238944507204976679),(1653,1819489987276906528),(1654,463926292795285545),(1655,116556622151777),(1657,55528894382121),(1659,138554371768524),(1660,16980123676),(1661,67103352950413652806238343),(1663,999917329071923353),(1664,6778691666),(1665,53332421566486),(1666,35738087776288),(1667,475414918952767379477702828056),(1668,2576168106051072734124731871535159),(1669,1139528367697559616),(1670,68725181423645),(1671,1031424930250530868),(1673,3320796782121629925382),(1674,8117526774614707970100),(1675,391847256133115929),(1676,1148555359906357420),(1677,1787959291387576345),(1678,7895909093815544946774),(1679,116555010973737),(1681,463904850171043881),(1682,4464575966839121977352),(1683,1677901829),(1686,9408852906269581377696),(1688,4827785482278566801817606686490711),(1691,9335092958719668560078),(1692,53332153065504),(1694,7969961814378463568008),(1695,4685909891719199383577),(1696,3320765255824458555424),(1697,563003286044237856),(1698,8302034749398522790045),(1699,572008833883758630),(1700,391851654649405465),(1701,1139534415213011077),(1702,38387232159450402621153321),(1703,572013783833829438),(1704,31131795439656287464644612),(1705,436884902143983641),(1706,38387232159441056772317225),(1707,35737685041184),(1708,68726725238869),(1709,968378385771577497),(1711,463904850170945558),(1712,468400752277356569),(1713,126457663250599),(1714,8523849836),(1716,1139510764907167772),(1717,100616455241780),(1718,1351733),(1719,56631157776435),(1722,14160724053),(1724,864796143359590453),(1725,68726255525973),(1726,3959857188),(1727,572024229798355023),(1728,6778691637),(1729,68726255476821),(1730,69825901322327),(1732,3837377684775725506565),(1733,572025879132758024),(1734,1787959290313637892),(1735,5704687621),(1736,468418346275381273),(1737,8389304349),(1738,68726725271643),(1739,8389492795),(1740,1946361873),(1742,53330676531225),(1743,1071984269294420144),(1744,30829748429675369062522886),(1745,1819524072808636460),(1747,1148541614735728785),(1748,70126220505421030774784055),(1749,314466089750377500406322634781),(1751,9335083949321189236886),(1753,240189082819664412155060797484),(1755,468430992672546863),(1757,77077581330138584218648710),(1758,6174711813),(1759,53332018634781),(1760,47831507476487),(1761,468412297619251205),(1764,68725651382341),(1765,571992890495377430),(1766,8412688192238989238404),(1767,572025877991931983),(1769,14499703845221684592716),(1770,16980123700),(1772,8389353557),(1773,68727664844845),(1774,468427693265363014),(1775,999917328065290387),(1776,5963285945831363350983996258435077),(1777,123709890871453),(1778,31435871780664538833403927),(1779,4685941423515808424004),(1780,8302016736649616670880),(1782,16980123703),(1784,77077211823232328862720041),(1786,37782363340203724858834988),(1787,38385793034159237124734982),(1790,572025878998425655),(1792,1490997),(1793,140203236565190),(1794,7896161326732369723446),(1795,557140120994437534405532057628),(1796,1139534415145738326),(1798,123705863905296),(1800,68726725247027),(1801,3557138473),(1802,125905154768936),(1804,123153691615285),(1805,434195),(1807,5756068766866458976280),(1808,2039908),(1810,1139536614571671605),(1811,468427692728418312),(1812,1139516820878991505),(1813,1139535515060002990),(1814,140204511649982),(1816,129757876101316),(1817,139103724937412),(1820,77077211823232327721869353),(1825,8744747601617900642452),(1826,869283249036984348),(1827,17114833089),(1828,130307094978766),(1829,29140145479686),(1840,100061396803607),(1843,129757942767783),(1848,1031444175731146949),(1849,38386715538020300755558444),(1854,29140413947945),(1860,4362280977),(1861,1130507972356915350),(1862,29140413915141),(1863,702645111263600673),(1864,572010483352526877),(1870,69825095983126),(1873,124807321936022),(1874,571987392802971689),(1879,125348016988201),(1881,116011228913830),(1884,869299193499558033),(1887,85768417058878),(1888,7010587004604886327383),(1889,53329065648153),(1895,100061396934681),(1899,56631157809239),(1903,35736074264584),(1906,136904567431381),(1908,79171347529760),(1914,53331481591837)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b6c0d082dd0109 0x21604281eb09b6 0x10fa0d0c5970c5d 0x2143a241eb8ba6) (w 0x1dc62f851a810b 0x31843a280850e8e 0x1bcc0074085810a 0xf3e5458cba8757)) (q (w 0x104666d8b4702c9 0x19f4345825d07d2 0x19b4555832d045a 0x1dc3a3425d82be) (w 0x11862878544887f 0x1082106c20d1869 0x127e2bc852f0676 0x24621c1c3ad0705))) (q (q (w 0xcec4d443ad82da 0x5643f344b99202 0xacc58581f68a43 0x7c40238a048567) (w 0x3d44dc821c808f 0x15a428888a10396 0x14be59e88068a57 0xe6c1d786bd05a1)) (q (w 0x1d442fb8a8b1036 0x21470c856d0b46 0x2a2c4a08abc8aab 0x1d0a2c5c5a30f32) (w 0x38ac27345558aaa 0x16fc2dc83f31c92 0x2bcc35086fb04f2 0x12fc3d683430abe)))) (q (q (q (w 0x1eac62888830a5e 0x15b42d1823d0ea2 0x18fc50c44e7810a 0xad4076831d12ee) (w 0x15b40e587e919ca 0x31dc27345938b46 0x2aca273c5550e92 0xcf40708c390c86)) (q (w 0x70420d8c15068a 0xd6c49f83bd04fe 0x1e4c701888714fe 0x120c3c784010abe) (w 0x1e443bc8d0b0f32 0x386042855509ce 0x174440182e116bd 0x70650d84db1366))) (q (q (w 0x3464368826f16c5 0x72c2a485d10c4e 0x982170c56d0b46 0x2142b680e10382) (w 0x22ac2ec854a81c3 0xcf40228dba867b 0x17640e583190576 0x7cc1cd40459156)) (q (w 0x331a0f9c5a31036 0x120c30284f30bd6 0x296c1f185790ea2 0x15b43a48a790b72) (w 0x38404282770b46 0x38604280e116a2 0xcf62888e151195 0x139e545860f1579))))) (q (q (q (q (w 0x239c108828d0545 0x14445ff8e150ce6 0x15a419e454b8ada 0x15562738750867b) (w 0xcf415745958b46 0x21407085950906 0x9940e381fe8b57 0x16ac3a445b98ada)) (q (w 0x179660e87508b57 0x35ec3d645f78b56 0x384241833d1676 0x287c550433d810a) (w 0x17dc2d5833c8c0b 0x7440fe8780867b 0xcf43a445ab8a22 0x15b41d781f2867b))) (q (q (w 0xe320f9c2770b46 0xb0c716438d9562 0xfd41d788030c7e 0xe342a588a90736) (w 0x2142d1856d1436 0x2512070c33d01c2 0x6ac0e6892110f2 0x3860708744839b)) (q (w 0xc7441f863f157d 0x15b414581cb056a 0xc760db880a8587 0x3541ad8c570c55) (w 0x348c64c8e3905f2 0x174c1ad86b0867b 0xe3606a8441088a 0x6821d7c5f11181)))) (q (q (q (w 0x6d415881dd05f2 0x7762ee82108343 0x234a03ac0750115 0xe340d0408b851a) (w 0xd6c0f541a18ab6 0x6862ad8e390342 0xd0c52383bf057d 0x37d457e41eb80be)) (q (w 0x29a415583c7050a 0x95449b832911e6 0x156c0da88e3049e 0xe3618c8eb8857f) (w 0x241a2e9c64903cd 0x3822eec1871b86 0x9443a045f18aca 0xcc22fbc75104a3))) (q (q (w 0x18be3a485f702b2 0x1d4432582eb05a9 0x8f43a38b170c22 0x19443de42d581c2) (w 0x8f43a38a8105aa 0x20cc557825085ab 0xb543a4875101c2 0x18bc16ac74704a3)) (q (w 0x192663b862f847a 0xe14519464b8e92 0xf0411884d303ce 0x2e5c50584f5158e) (w 0x29443a080ab09f2 0x10bc24180e10c22 0x3842b2862f0c96 0x1d340e8874a8463)))))) (q (q (q (q (q (w 0x19f65a980e08cd3 0x10fc2ad85610cd1 0x192c07082310e82 0x2c8c71642318e92) (w 0x1dec00c870e8c97 0x299c634898a8cd3 0x1aee07a87d68d17 0x1d0435ec68b0e85)) (q (w 0x120c11886490dd3 0x1b52118c7490c5e 0x6d401781e10306 0x31f417f8d251932) (w 0x18be6288750805f 0x38401786498e9a 0x28e2017c23105f2 0x1bce5188a8b0c1e))) (q (q (w 0x17c401786fb8ea2 0x39f4494402f85f2 0x9fc6bd88f5184e 0x30dc25e8cca8be3) (w 0x34940da81e10026 0x120c30f8c268027 0x1d2a25ec4bd0da6 0x7840d5874d110e)) (q (w 0x4c25e860b0436 0xbfc01785f10906 0x35ec070823105f6 0x10fc0708565005e) (w 0x1d1a009c0e10aca 0xbe646823d094a 0x1bec07082310026 0x4e17c823d0e8e)))) (q (q (q (w 0x4e0098483108d 0x1824303848d168d 0x4e009874883c3 0x4c17c849d0ea1) (w 0x86e009814b0e8e 0x8c619889530c11 0xe6c1fa85eb0436 0x2ebc26d862b0bfa)) (q (w 0x4a10dc01305f2 0x3210dc21b04c2 0x177c3c4879904e6 0x5cc38344a581c2) (w 0x1a6418544bd8e22 0xe74303857f0da6 0x18a40b98c4a8617 0x1844185460b8e22))) (q (q (w 0x18ac2fe839b0bd6 0x18b42d184a5175e 0xbe424e84db1402 0x4c10d814b0e8e) (w 0x32ac174872a8617 0x12445f285c104e6 0x1454304858d07ea 0x3842ef830b0b1b)) (q (w 0x18ac2fe839b0bd6 0x18b42d184a5175e 0xbe424e84db1402 0x4c10d814b0e8e) (w 0x1d441fa82308437 0x18ac2f585fd0736 0x1d1c5d7849d09b6 0x346c25e423185f2))))) (q (q (q (q (w 0x141436b8451029a 0x11cc248857f0a02 0xfd41ce86090c0e 0x17f41cd85eb01c2) (w 0x1d1c26d8baf0c56 0x177c2c6430b8296 0x168c2f58a0101c2 0x18ac2fe839b0c5a)) (q (w 0x2ebc0a5874709b6 0x12743a884bd8616 0x52c10d82310e8e 0x280210dc2f90026) (w 0x84c3a3823189b6 0xbe4009814b0436 0x1d4210dc32b0027 0xdf429e449d97f6))) (q (q (w 0x79c20e84210b92 0x20d42ee83af145e 0x86c3a145058906 0x384282874c8b1b) (w 0x1a2c3a045059512 0x1d2424185050b83 0x141610d849d0b1a 0x1d042eec9890e45)) (q (w 0x120c27a814d1a1a 0x1d2424185c1097e 0x86c24e85050b1a 0x1416691874c893b) (w 0x165c1ad80d518b1 0x6d44798a690562 0x187e5188a6f0b83 0x1bec0708d230c91)))) (q (q (q (w 0xebc41a86668c53 0x1c6a315c483111a 0x3843ca8019162e 0x36f43158a890c93) (w 0x3842e087490906 0x4c24e821b0c52 0x31f431587488b83 0x34941c08a688ccf)) (q (w 0x1a2c325874c8d17 0x384009848309e6 0x18a42e08749097e 0x1e6224ec013093a) (w 0x1d0a2e0c7890632 0x344a325c611061e 0xcac325468b80a2 0x1b4e24e864b8026))) (q (q (w 0x1cb6443858f1059 0x1d42282c50501c1 0x141628285a31106 0x1e54441859711e5) (w 0x2c5c30884950ea2 0x1256282859501c2 0xc54172851f0f89 0x348c3a6872d0b16)) (q (w 0x18942aa80e1054a 0x2c4435f42e5892a 0x120c69281b514d2 0x643f68ac8892b) (w 0x141444f84208a0b 0x12543a685a30e5a 0xb9424182a50bbe 0x108606a80e10026))))))) (q (q (q (q (q (q (w 0xc544f683e316c1 0x18943a184f30736 0x108425f84e109be 0x120c3338dbd137e) (w 0x38424e801305ca 0x1d1c3a4821b0da6 0x1dc16a442180ee 0xb54241889285ab)) (q (w 0x1ba224ac0e10306 0x1d2416a84950906 0x1d0a24ac4210436 0xb94314449d862a) (w 0x39f2172c0770e8e 0x2a7c324450584fe 0x1274716874c8b17 0x171c2f582ab036a))) (q (q (w 0x4c17284830c12 0x38410d84210426 0x1292210c749092a 0x28c4118862d0b46) (w 0x32ac328449589b6 0xf3e72383cf100e 0x3841e785c10929 0x136c2d98e06892b)) (q (w 0x129626d8396893b 0x9cc0b9800d0e51 0x343424e860b094a 0x125407083cf0bbe) (w 0x168c4528231175e 0x8c2006c4db0c5a 0x172429d417385d2 0x259c5288dbd106a)))) (q (q (q (w 0x1e540b9872b0922 0x165c1188213092a 0x136c31685a3001a 0x86c07080770e8e) (w 0x8c400682dd0842 0x108403b821b0e8e 0x127419a825282e7 0x9ce26d8451072a)) (q (w 0xcd626d83970e21 0xe5e18c831b194d 0x3841e78273066a 0xe5c6554273892a) (w 0x343413981c10ace 0x5ca139c49501c2 0x84c25e41738c96 0x1d1c26d82310c3e))) (q (q (w 0x94a118c0e100ee 0x1e6422883951166 0x94e26d80e1079e 0xc545ad831b03a5) (w 0x1d342d18a1b0b1a 0x5cc15286830462 0x1dc210821b0e8e 0x3842b2801301c2)) (q (w 0x1d4463d877e8027 0x14643a14173847a 0x38446628b468437 0xc5600c87188463) (w 0xebc47a8929184d 0x28c415088068637 0xcd66df85f68543 0x170c67143958e92))))) (q (q (q (q (w 0x93c66d81e10daa 0x1ee41cbcd8f04aa 0x95412785150636 0xe560708013072a) (w 0x2f9c6b443cf8df6 0xbac3a844218f12 0xf3c17c8421107e 0x1d22175c3950e92)) (q (w 0x145412782550636 0xbae175801301c2 0x9442418c770dd1 0x1182175c74905d6) (w 0x183c273839b0c4a 0xe563a88a8b0de6 0xbac2898749066a 0x35ec18d42eb864e))) (q (q (w 0x1d2418dc255049e 0xbae00980e105d6 0x2c5c33484830d79 0x9443a480e118ee) (w 0x159403b874705d6 0xa843a8425181c2 0x4c69182f90652 0x1d42150c74d01c2)) (q (w 0x382150c2a10ca2 0xa8428983951d5e 0x9443a4843f064e 0x38401782508543) (w 0x94417282f90df6 0x1d2403b82a10e8e 0x18ac11685f0805f 0x120c54e8c7d075e)))) (q (q (q (w 0x38418d80128543 0x1734142823085d7 0xebc18642318b8e 0x6d465482310556) (w 0x22e2118c483153a 0x143458b8d89080a 0xbac3a681b50462 0x4c30884830542)) (q (w 0xbc3a4807701c2 0x742017c67d04a2 0xbc2978789066a 0xfe464886fc8463) (w 0x206c1cd85890b7a 0x4c12680e11516 0xbc12d87510b46 0x155400980e10462))) (q (q (w 0x1eb2128c02f0b46 0x8c412881731922 0x1d2403b802f01c2 0xbe4603417385aa) (w 0x1d442d18c5109ce 0x1d1c0708173005e 0xbe4317423180ee 0x5cc017823105ca)) (q (w 0x298c1cd41738e92 0xf8c5f142318bfa 0x12fc26f84f30736 0xe6c2c38c0484a3) (w 0x2a7c2fe88ad0462 0x24bc12887411302 0xbc2d184830ace 0x1cb2118c013049a)))))) (q (q (q (q (q (w 0xc6c3a382310436 0x1dc070801302e6 0x5ca10dc02f0ace 0x162a10dc21b055e) (w 0x68c128857911d2 0x9342b3892f0e5a 0x120c01785a30a62 0xa8418d8747054a)) (q (w 0x38400981730436 0xc543c9402f80ee 0xbc58b8d7b0463 0x38410d82a10636) (w 0xbe3a481730026 0x1a020b9c3431201 0x1594017421b9b1a 0x1d4407e802f81c2))) (q (q (w 0x946017814b0e8e 0x82c2d18a1b03a5 0x4c1cb878483a7 0x32ba150c0e104a2) (w 0xe5c37f87351bc6 0x96c12685df03ea 0x38401784db0026 0xa8461982511a1a)) (q (w 0x12bc16541f5805e 0xfec1c18caf1b4e 0x1c22150c4db0dea 0xa84054820d126e) (w 0x944193825b03ea 0x3840178013049a 0x1bd465e870e8153 0x1bb4657870683eb)))) (q (q (q (w 0x5cc0f584730922 0x944009825b09d2 0xa8410680e1005e 0x944126817390da) (w 0x4c070825b064e 0x2a6054802f09b6 0xc9c12881730e95 0x4c12680e104b6)) (q (w 0xbc0e0856709b6 0x2a607085650152 0x32f422881a10dfd 0x2cfa0b9c4db01c2) (w 0xbe417d835f1bea 0x1c6c0da86831c72 0x7ae26d8255049e 0x9440f582bf0e99))) (q (q (w 0x38412d80a902e6 0x16f20b9c02f0026 0xdb41cd83f50d12 0x17ac456823f0a9e) (w 0x26cc0e9862d0ba2 0x9340b985a31436 0xbc26d801304a2 0x3842b280a9054a)) (q (w 0x32054c02f04c2 0x299c3a1400d84e6 0x1d1c00684db0e82 0x3601780a90296) (w 0x136c07081a10e99 0x5ce017814b0e8e 0x92c34182f91149 0x3426d8c3b0e9a))))) (q (q (q (q (w 0x52c054874701c2 0x22e418541a1805e 0x2c44248821305f2 0x1c1c56d81b50d06) (w 0x136c12887110e36 0x384006817308a2 0xbc0a580a90e8e 0x85425e41738342)) (q (w 0x4c341894f05f2 0x52c054874704a2 0x5cc3a680e1005e 0x74c56d400d801a) (w 0x136c2d1862d0632 0x1c2458782cc82e7 0x1fb40708b6502fa 0x5cc44f84db0b46))) (q (q (w 0x7042b38013049a 0x2a4017814b0e8e 0x1c441ad82cc82fb 0x22b411f82530a9e) (w 0x1e4c44f817d03a6 0x18b42b385d102e6 0x9342d181c11366 0x1d1c26d80e10026)) (q (w 0x4e017814b0152 0x38400985650019 0x22d4568400d8e8a 0x1a32009c35b0702) (w 0x1aa4309402f80b6 0x38622685768153 0x244432982fb0e81 0x19b4196835d045a)))) (q (q (q (w 0x250c61141738662 0xef43a881730b02 0x210c0778377001e 0x29cc2208bb90082) (w 0x106006840b089a 0x1040bec3b50e1d 0x4a2020c00d179a 0x12ec0078147118a)) (q (w 0x29b45dc89fb0762 0x11344db86870192 0x122c2f741478816 0x51c38441a1960e) (w 0x1d240068bcd0082 0x1401740418e86 0xf945908757002a 0x561da8788800b))) (q (q (w 0x365c28b8a9702cd 0x283c563825d1afa 0xcc46ce822d0cda 0x184400a83b502be) (w 0x1040068bcd0e92 0x1d445e6800c805f 0x358c021844683a7 0x38542b881fa83d7)) (q (w 0x1942698ee8841b 0x18fc1cd820d08c6 0x15c408782d7069e 0x342ac86111c2a) (w 0x2e5c00986cc821f 0x43423b8a5109f2 0x34308850d14ea 0x4e2ac815f1222)))))))) (q (q (q (q (q (q (q (w 0x128c09881eb021d 0xd3c205842f0736 0x43e70a800d0ae2 0x111c021803b0419) (w 0x51404e413186de 0x75c12083f30132 0x12c02d820d0de2 0x18fc08781310216)) (q (w 0x2444009874b05ae 0x34080840b0e46 0x1d043a6815f0342 0xbc02081d30027) (w 0x33fc384402f8e92 0x80204cc00d0083 0xc443bd410f833a 0x5640d041318e52))) (q (q (w 0x14a411081f8828b 0x2e6c14a8211032e 0xdc42d88621001e 0x3540d584470a92) (w 0x249c20587f7111a 0x68617c8511001a 0x4c639481510261 0x2b6a017c02f0e85)) (q (w 0x24b439141d785c6 0x2f340eb875103d7 0x8860178749001a 0xbe40d58acb0a91) (w 0x110406a82ad1242 0x9fc006840b089a 0x19b417f8004847f 0x57c6ce833102e6)))) (q (q (q (w 0x1d0411f87090e86 0x168c5e6840b0ea2 0x1d2400681f30ada 0x9c449041738442) (w 0x5cc566802e847f 0x1ac0bf8128805f 0x3c54a840d00da 0x2ed45d989fb0736)) (q (w 0x113422189b70192 0x1ae0f9856d0816 0x2a7c56586731159 0x1c8c1748b710b46) (w 0x1d443a183f1028a 0xbc0358bcd03e6 0xbe3a4800d02e6 0x25c49682d316cd))) (q (q (w 0x82c006851b179a 0x2b34047406b95b6 0x8840a381930026 0xbc28d8bcd012e) (w 0x249c50e4013801a 0x110c22080ef001e 0x51e006840b089a 0x5f4017855f04b9)) (q (w 0xbc00981d3028e 0x71c5988a9e828f 0x221c288892f0342 0x51c3bd855f0f26) (w 0x4c0f9802f0aa2 0x7720a3c749001a 0x221c2888bff038e 0x342058a1d02e7))))) (q (q (q (q (w 0xbc009814702fb 0x134c35081668027 0x102c308842f000a 0xcc4196822d001a) (w 0x1c24488835d0cda 0x33fc1f8800d19fe 0x1600981d3001a 0xbe1028abb1b2d)) (q (w 0x24b43a181d70e45 0x163a481d3000a 0x23a0a3c58710b5 0x157c035819304ba) (w 0x33fc5e680970a36 0x1ae0028013001a 0x2b2c17c8d9d0e91 0x221c2a481bf103a))) (q (q (w 0x1ac2d181f30396 0x4c67f80050aa2 0x6644ba4005801a 0xa2c41889c10546) (w 0x4c0028a6701f2 0x89c61f4005801a 0x18fc1ea81b30ae2 0x16a451186270bfe)) (q (w 0x11245e6840b169e 0x15b40e040138bf2 0x1600680050026 0x1d32009c743151a) (w 0x15940028741067a 0x3abc3a0406b800a 0x140358a890e5a 0x33fc009870880d7)))) (q (q (q (w 0x1c8a009c00d00d6 0x4c56d892d05c6 0x12009c74903a6 0xf8c50b4167962e) (w 0x3c1c386f519be 0xcec373872901de 0x5142208bb906b6 0x113453989b70ed6)) (q (w 0x64e205870f0cd2 0x5141b688390e45 0x3543f187430e9a 0x29cc343844106b6) (w 0x4c006840b089a 0x64c384800503a6 0x15940e98013001a 0x643844193800a))) (q (q (w 0x2c5c00981930343 0x340208013000a 0x4e3a4801302ce 0x2ef40a683e30a0d) (w 0x7d2020c05f0212 0x1d6c39486690ece 0x27645f288a882cf 0x320c2ef89dd001e)) (q (w 0x126c5d9839b12ba 0x212c4188427000a 0x3420580130892 0x1c6c25386b08327) (w 0x25740b3875b0326 0xd6c4ab833b059a 0x109c24d8bb30736 0x11242fc884b1062)))))) (q (q (q (q (q (w 0x4c2b2806b0816 0x1c6a0c9c00d000a 0x59c0c980191c72 0xe6c19d895d059a) (w 0x109c5d989570936 0x142b2806b1062 0xd6c224840b1096 0x26400680130bf2)) (q (w 0x35422480050082 0x342fc835b10a6 0x2c7c00640058026 0x138426f839b0ea2) (w 0x72c15d4013800a 0x1c22020c0f501c2 0x12035c2770406 0x11344f9409992aa))) (q (q (w 0xe6c25a840b0e12 0x3400284e109be 0x1c2402082f91d7e 0x106700800d0e86) (w 0x350c11683e50d25 0x3674198866d09ee 0xe7426d874307e2 0x4c27084df0736)) (q (w 0x1425f8b4b0202 0x1426d87490082 0x1fec16981ea8083 0x380402083190132) (w 0x3245d940418026 0x2cd20b3c40b089a 0x5f436141938ada 0x138426f839b04d2)))) (q (q (q (w 0x4320bec00d000a 0xecc0c9874d0a1a 0xf8c1f28279154e 0x3ba4391847308ee) (w 0xfc40a284f509ee 0x5f43a187410e96 0x4c1ce84db097e 0xe6c020826902ce)) (q (w 0x3400284e109be 0xf24067800e821b 0x188c3eb87fb01ee 0x3e4161851310fe) (w 0xe6c2058269021a 0x10400284e109be 0x1426d8749001a 0x2934035870681ef))) (q (q (w 0x26c40a684f50916 0xe6c0b38013097e 0x3400284e109be 0x264020c04101ee) (w 0x7ac0618bb280d7 0xe6c006840b089a 0x1c2400284e109be 0x59c38440138026)) (q (w 0x137c1cd800d0026 0x4e2009c00509c2 0x12d401c8075013e 0xfe413d816f00fe) (w 0x54c55486f10e46 0x24dc080839b029a 0x12fc00680131696 0x1ac00284df09c2))))) (q (q (q (q (w 0x1600284db0e92 0x25da009c1ed0f51 0x15b40e589471572 0x1d6002875280d7) (w 0x1fe57f8a371a81 0x1d0c04cc2e70ea1 0x120c264807f013f 0x64431d407f89f2)) (q (w 0x47a07bc8c71aae 0x19bc07b410d81ea 0x2bfc57d8b890002 0x603f84eb0992) (w 0x10742e286090131 0x1fc27580010e86 0x2954197400180ea 0x355c3578ad51b46))) (q (q (w 0x2bfc51b84f707ca 0x251c2b881a880ff 0x21840a4811e81ef 0x1c0c0378acf00f6) (w 0xf8c3a1816b05ce 0xb9c38f413989ee 0x1fc09c81498e22 0x13d41f583e50e4e)) (q (w 0x1d1403a800109ee 0x4e621787588003 0x121439140018002 0x30c4391416f89f2) (w 0x13ac323417d8ea2 0x2ab20b7c00102de 0x1ce4037827902ea 0x1c9c38386ef0e56)))) (q (q (q (w 0x1fc1f183eb07ca 0x5bc27b863309ea 0x1d1409c800100ea 0x138c43b810c8003) (w 0x25ac07b410d80de 0x4344a581c9131e 0x1bc13c80f509c6 0xed400286f10e82)) (q (w 0xfc40b08327029a 0x27a07bc00109d2 0x27a086c0f70906 0x3dc086807510e6) (w 0x27d46ad409f8e8a 0x1f4c390879b061e 0x1e2c686815302b2 0x185a07bc0050e76))) (q (q (w 0x25943a1410d91da 0x16043a0814d02fa 0xed404f800101ee 0x230c3a840018e8a) (w 0x13b418b8c8e813f 0x384c4be40f78992 0x2a14086848108ea 0x13bc661413981ee)) (q (w 0xe2a0b7c4c307ce 0x2b920bac3870d16 0x4e4323417d9a26 0x159c56182da8327) (w 0x379c5c741a98a22 0x20520d9c1890686 0x23ac37841bf8312 0x38ca0e9c0010383))))))) (q (q (q (q (q (q (w 0x147c1b5874b0676 0x120423a86950d5a 0x75c0d9874a83af 0x29a0d9c42f0352) (w 0x171c4058d1301d2 0x12641b58653046a 0x4b4709810d0856 0x19543718ac10d5a)) (q (w 0x323c35786950cbe 0x13c4542848108ea 0x16d2053c0f700fe 0x197431c80e9025a) (w 0xd1420c80510c82 0xe1c1c586850d02 0x384c08683c70b3a 0x1fc54284f1014e))) (q (q (w 0xaa053c47501ee 0xdc00781e50302 0xcec689837d005a 0x111c6ef83ff0836) (w 0x130c0b7817506b6 0x2b52015c0f5097e 0x1440d781e90306 0x1abc5608b891016)) (q (w 0x60c0f44037950a 0x28cc48f8329070a 0xf9c01b85f3109e 0x2ad4015807f09e6) (w 0x64c0e980a7106a 0x1d409d842f0002 0x1c0a015c7410202 0x14e201bc6f712ca)))) (q (q (q (w 0x35fc2cc835f0b86 0x1bdc0b5803680ff 0x1440db81e481d3 0xd9470d864280a3) (w 0x1744de838b068a 0xc7436a40f787d6 0x814103825f1b1e 0x1d447148742825b)) (q (w 0x120c64780f701d2 0x1d403f802b0e82 0x5f422340f78002 0x97a0b5c35b06ca) (w 0xc7402882150456 0x2be41f586911712 0x130c0b58ddd02ea 0x5ae41a807f097e))) (q (q (w 0x4b41b28a210611 0x1a643478b89109e 0x198c33086650d2a 0x13d41f583e702c6) (w 0x1fc07b816b09e6 0x40403a813b0002 0x3de015874101ea 0x13ac3a681b30ea1)) (q (w 0x23b4215412d8906 0x11d435786e3025a 0x38a43ca412d8902 0xb8c35141638352) (w 0x3d40b187990f96 0xe2c1e3810c82d7 0x119c0b5803700ba 0xf9427b814d0a3e))))) (q (q (q (q (w 0x4241812d0992 0x3dc015874100ea 0xd6c6ba8446806f 0x130c25f8ab502ea) (w 0x3a40b18750821b 0x4341f5887308ce 0x1d0407a80751042 0x6fc41a80f70056)) (q (w 0x16ea086c001006e 0x22842c389330492 0x9ec28885670d46 0x119c0b187990f96) (w 0xf8c1f5814d01d2 0x43446184f309ea 0xac07b8037037e 0x1d0403a800101ea))) (q (q (w 0xd941418d128057 0x13c45478d910536 0x4e403f8149126e 0x29a01bc4750906) (w 0x386c00340a7951a 0x2a3c6c88031068a 0x52464f893709e2 0x4ec2418037014e)) (q (w 0x403a802b0c8e 0x36fc391402b885e 0xae3a283b50056 0x2aec354834d1531) (w 0x35f467986d9030e 0x8141408d970c9e 0xde23b84870bda 0x3aa053c0f50e11)))) (q (q (q (w 0x10dc3a740e994d6 0x4362b4852881ef 0x149a096c5730bc5 0x2d642e88905034a) (w 0x25fa09cc56f0b06 0x7ea0a1cc830286 0x2fdc3a24149833a 0x5ae4b58d7882c7)) (q (w 0x5be42a813f1395 0x5d63c884830f31 0x2104389417d8f1a 0x67647c87a88327) (w 0x69626a84d908d9 0x6a639184910e89 0x4f20d7ce1f0e25 0x924562413d88a2))) (q (q (w 0x89411380390136 0xfec0bd833912da 0x12a40d2816e8073 0x31c4e1409b8892) (w 0x6c411581e6818f 0x136456e81a482df 0x3c0798bb0834b 0x6960d28cfe8367)) (q (w 0x6de0fc8bed0401 0x6fe3e0851f0f45 0x1d2a0e9c44b0e9d 0x15bc0e981d79a3e) (w 0x75a0e9c74f01ee 0x3dc0e988a712c2 0x61c5c541d38e9e 0x4320c3c29f193e)))))) (q (q (q (q (q (w 0x15a42a4410d8a22 0x181a0ebc5110396 0x7762f688730ffe 0x2b620f4c87d1639) (w 0x9ec1c641eb85fa 0x7ce2ae8b7a83db 0x72c15c82930439 0x15c40a441f58ada)) (q (w 0x3b607689768293 0x140c28484d707ed 0x80e13d803883f7 0x115c4b886d11901) (w 0x2ec3b1417782ee 0x5b41cc800b10ce 0x2e061884908ae 0x13dc5ca80531835))) (q (q (w 0x81e0e98746840b 0x4663a181190e11 0x3032105cb550e11 0x8862638817058a) (w 0x8965ac85d11209 0x81c3a689250e81 0x92607b874f0ad6 0x1dd2125c6591929)) (q (w 0x3543a589e90356 0x25844b2814d0212 0x81c07b805f0492 0xbbc09c42518e9e) (w 0x1d0a09cc74f096e 0x812128c84d04a2 0x131c3a885ed1afe 0x5340a985dc840b)))) (q (q (q (w 0x81c07b8249040a 0x81642682510e86 0x1d3c10289690e91 0x29c40f5832c840b) (w 0x178439841eb92b2 0x1d3c07b856f0272 0x36406e81eb0e96 0x3dc1028a8d1256)) (q (w 0x6241254139840e 0x213407b855d0272 0x22543b44139840a 0x5343a484550952) (w 0x814546874f0272 0x3746fb413981ee 0x77206ec92b01b2 0x54445884cb099a))) (q (q (w 0x105c09c875101ba 0x3dc4268205151a 0x25840df40dd840e 0x4e607b874f0ad6) (w 0x10046e080790fa9 0x1d143b78c3d01b2 0x37410380f70272 0x4245528a4880f3)) (q (w 0xaec15a80d50522 0x6ac3a182a5061e 0x17c03c8e2113d2 0x3dc426874f0492) (w 0x3dc54680dd840e 0x1d24772874a8273 0x6fe3a2874f0272 0x96c378817103f5))))) (q (q (q (q (w 0x1c8c22a84ab0ac6 0x3dc02f80dd0e92 0x3b7c3a287530e9e 0x17c06e8079037e) (w 0x1d4a09cc0f70272 0x16a446b407980f2 0x12bc1dd4171975e 0xfec6d381710736)) (q (w 0x1d2c744856f0de2 0xcec03c87490e46 0x31dc686884d0ede 0x1d3c09c823d0a3e) (w 0x37412480f7040e 0x1d3a06ec70900f3 0x21a206ec0dd02c6 0x373400740f789d6))) (q (q (w 0x130426286748273 0x1d2c4b0874e82c7 0x100411e84831172 0x3760e9874701ba) (w 0x1d3c06e820b0e91 0x54c53e407980f2 0x1a046d0823e81bb 0x12fc3ab41bf922e)) (q (w 0x13c1c541d39696 0x322c3e541dd86ca 0x7ee26286de83d7 0xe00180eb1a4d) (w 0x3ae1b08c9b0fc9 0x2e1a102ce090f1d 0x41c16680d506b6 0x17c22483370676)))) (q (q (q (w 0x3a3466d821a840f 0x15436a420b84fe 0x1e9a10dc10b009e 0x70c15a423f9612) (w 0x81610287b28493 0x18e2001c0030321 0x1bd2125c6771bc2 0x1bfa128c7291b32)) (q (w 0x1dea129c7351b32 0x3a9410541318262 0x1f641c889fe84bb 0x92c36b425f8d36) (w 0x63c1d4857f01b2 0x23bc7098165020e 0x17c03c85651b82 0x28844ff424b9942))) (q (q (w 0x14cc639897d0ca6 0xd842ac83671b0a 0x1c7a130c07919b6 0x36ba134c3131bda) (w 0x74a138cd4b12ea 0x1e720e9c15d07d6 0x9ce03c879f0002 0x57602d815d0215)) (q (w 0x12a412888a30261 0x1eba098c4490286 0x1063dc87cd0082 0x1d1c128c07500f1) (w 0x9fe03a874684f7 0xa4e3bf80050f15 0x7445085d9112d 0x15b413b876d03f2))))))))) (q (q (q (q (q (q (q (q (w 0xa563a1801d8396 0x19640c088630de1 0x12c0278055000e 0xa940ae810b020a) (w 0x4245698388800f 0x1d240af8006820b 0x1d1c700874d052a 0x289c0b5891c800f)) (q (w 0x9c40a184a91a96 0x1d440aec40b0892 0x1d3400e81cb0c22 0x1d146c0874a82d7) (w 0x339c65d82c90543 0x5ac3a8856d0396 0x1d1c70080070e9a 0x1ecc25687b4800f))) (q (q (w 0x1e4020856d04a2 0x1f3400287ae8083 0x1ea46c087c682d7 0x339c0ae8cbb0592) (w 0x72c3da87d3003a 0x1040b5856d05c2 0x1e03c8e01000e 0x1eca020cb3d0591)) (q (w 0x244a0aec7d3000a 0x366438142ad8396 0xafe04987390072 0x10e43a842c584ee) (w 0x1e03c80070593 0xb340d5835b1375 0x38c40c0833b03ca 0x17c2b285830fd6)))) (q (q (q (w 0x33e464687928597 0xb363a08ec3151a 0xb343db8c8d0f01 0x33e43a142cd800e) (w 0xb565468ec305a7 0x1e42b28e13031d 0xb3415282d50f6e 0x1d3403c80070596)) (q (w 0x81c16582a0859b 0x1d34166874700f2 0x1e41648751000e 0x6fe59681be800f) (w 0x1b143a682950e8d 0x81e0038e010e92 0x159402f873d04b9 0x81c003874100f2))) (q (q (w 0x294c07281e684bb 0xebc01b40e58bda 0x1cf4362825f14a2 0x1e42b2805f01ca) (w 0x97400382a50e92 0xe41294207840e 0x1d0c13b8093003a 0x7670082070e8e)) (q (w 0xa0c15e83e10eb9 0x31cc14d868104fa 0x72c59b82f905fa 0xe22103c2190e9a) (w 0xf842af8a250062 0x1a045a382830a2e 0x864639829b053e 0x21cc2f686070752))))) (q (q (q (q (w 0x81c00e403180f2 0x97a00ec0071c02 0x1cf4105820799b6 0x1e42b2800701ca) (w 0x81a105c01d00be 0x159402f80e50e7a 0x158c1948936840f 0x21cc1d482fd168e)) (q (w 0x3941058607166e 0x742b2805f0e7a 0x7603c80070bda 0x1d243a684c709a1) (w 0x7e2072ce01003a 0x94c2b681cb1ada 0xe613b80930072 0x15242a68ba319b9))) (q (q (w 0x39401c87428417 0x328410340399c02 0x74003803900f2 0xe666d8030803b) (w 0x7459b82fd0061 0x143c7401d800e 0x16c0e940318f36 0x74e00e827a81cb)) (q (w 0x367417d82ff037d 0x57c4158aab042a 0x15b40228e00837f 0x743a687430ea6) (w 0x2b1a022c1d3085e 0x19b4116820799b6 0x57c0df8d9d1556 0x11400e80070e92)))) (q (q (q (w 0x7600e8752808b 0x345c0fe82f9135d 0x9bc68c41bf8b46 0x152445485d11b3e) (w 0x6fc3a081cb03ae 0x15b400e85a31436 0x74c30180450e9a 0x1c0e9824b000e)) (q (w 0x1c8c0a98758800f 0x763a487430132 0x4c411f81030309 0xb143c44045815e) (w 0x743a383b5008a 0x774001401d8e86 0x2be445e83e70af6 0x19bc4ff87d91946))) (q (q (w 0x1a14340869b0c82 0x1e46398cdb0ab2 0xf8407481068007 0x1ddc34286810c82) (w 0x156432c829d0b96 0x284c3bb404580f2 0x17b42ac80450006 0x1c6398cdb076a)) (q (w 0xe3a48079003a 0x36542bc8c8914ad 0x1b1c2cc84cf08c6 0x1a6c34289ff0fb2) (w 0x36da022c4e90bda 0x1142cd89ff1426 0x1e42ac8c7319b6 0x1c00183b504ee)))))) (q (q (q (q (q (w 0xe13d8743003a 0x7611583031aa5 0x740af8d570435 0x29aa00ec0790ab2) (w 0x50c3a840459426 0x389415040998e46 0x107419d84730ea2 0x1d2404c874510b2)) (q (w 0x10f43a3829b0b9a 0xe40038003003a 0x1ef2001c27b0006 0x8ec3c4401d8a86) (w 0x2663b087508073 0x1e42ac807704c2 0x40e386879881d3 0x18c4354804f05e5))) (q (q (w 0x91a027c66b0ce2 0x32c429e89ab0066 0x64414e85cb0b9a 0xce03c83610ab2) (w 0x156402a82890711 0x59202ac07906c2 0x13c019813198e2 0x336c1da81db00aa)) (q (w 0x32942ac807706c2 0x156403b809900f2 0x1c00180e900f2 0x1e42ac80448007) (w 0x280c6b040338dc2 0xcc08340458306 0x156402f816f008a 0x1c03c827f00f2)))) (q (q (q (w 0x35140a740338006 0x31940a6815b047e 0x98452c8053003a 0x17c6c284c70726) (w 0x7bc25f83e300ee 0x2ef435c876f073e 0x13e03c83610ab2 0x7600e8b01047d)) (q (w 0x226c1d381870db5 0x11403c8077003a 0x1d846a287a6803b 0x10f44778749029e) (w 0x63c66087f9003a 0x24dc022814d09de 0x12fc1f18077124a 0x1ae43b7839f03de))) (q (q (w 0x13c1b08559177a 0x1c001803300f2 0x2be455186ae8007 0x1c22003cef5146a) (w 0x56400340038006 0x24841e98c62800f 0x16941b681ab0b7e 0x157c204401d99ce)) (q (w 0xce2f68b4719ae 0x35ba022c50d0319 0xd84477829b01ee 0x13e03c855900ee) (w 0xf9c2438dc9070d 0x17b429a888a80a7 0x2664978d3680ab 0x1e42b2803714a1))))) (q (q (q (q (w 0xf141e18386806f 0x11fc7188abb0676 0x359443985790752 0xbf41d4803281d3) (w 0x2cdc6b288730432 0x16bc0b8872c81ef 0x41e53f856707de 0x1dc21880370d09)) (q (w 0x194a0a1c0790aca 0x1a9c017805d02de 0xbe03c85650a66 0xbc0c48d7d0c31) (w 0xd9c29986af0286 0x1e42b280771b0a 0x226c5e1402f86c2 0x1e403b8b470c26))) (q (q (w 0x50e1e686ab06c2 0xd8403c856500a6 0x271c62a81f2829f 0x1b6435c80a882b7) (w 0xe843fc864f1576 0x159403b8a511b2e 0x18b2054c36100f2 0x14f42cb85c9164a)) (q (w 0x1a9a0b2c361138e 0x11439e805500ba 0x36141b38533005e 0xd8403c856500ee) (w 0x93c510832a805f 0x18242d0837e808b 0xf341c783a10dca 0x1e42b280a90286)))) (q (q (q (w 0x354202ac02f06c2 0x223c4f48cf3068e 0x8143d5405580aa 0x50e11f879e8153) (w 0x2a40a58049047d 0x1439740a99926 0x343d441718e76 0x61624386f88307)) (q (w 0x16fa0c3c4030c11 0x343a9418984ee 0x4c60988410831f 0x23fa0c8cc5300f1) (w 0x3c41ba41bf847a 0x266c29583db03ea 0x316a0e9c00303ae 0xc13b81df05ee))) (q (q (w 0x77640189b283af 0x21bc00782cf0829 0x1dcc20582110886 0x19cc4978451124e) (w 0xc9462d41ef8a22 0x37f43a141f384ee 0x1e4002867303e6 0x10400a41fd8006)) (q (w 0x25fa00ac00303de 0x29ec2ea404182f2 0x37f43a041ef91b2 0x1d42102c00300d6) (w 0x102c221886f1906 0xd4a10dc00308a2 0x86c1da800300d6 0x7ca10dc251040a))))))) (q (q (q (q (q (q (w 0x1e4002813d13ee 0x1d0c0f9c00300d6 0x2243bd422b8c06 0xc03583b50f12) (w 0x1d343a3821b0456 0xf141e18cd880d7 0x1ae03587488437 0x7761f784dd03b9)) (q (w 0x7cc28881fd0ef5 0x74c00a8603040a 0x1d343a9874700d6 0x1d2403c8747000a) (w 0xc43381f4802b 0x3acc078895e80d7 0x3c600181cb03ea 0x1e0c07bcb9301ed))) (q (q (w 0x21cc17c847301e2 0xc3a48457166e 0x1243a88079002a 0x52c3a28079002a) (w 0x3c603c80150e92 0x1b40f88c410049 0x7d409a88670f32 0x115c03c80490396)) (q (w 0x962b680030e92 0x1d2401281ef0ef5 0x1db2012c0030c22 0x15b40e581f501da) (w 0x3c40128e05107a 0xc3a4842f0bbe 0x1d42012c079002a 0xed401240f19bfa)))) (q (q (q (w 0x74e0f78002804b 0x7be00185930ea5 0x25c4401814d05a1 0x168c454839b07ea) (w 0x15b40f7878b1436 0x1e4001818308ae 0x940c18049076a 0x1e400a87490296)) (q (w 0x74e0e9879a83e7 0x60c0e98b510e85 0x940f980790296 0x1aa012c0150e92) (w 0x3c43a0406b924e 0x9400a804900d6 0x75c3a1406b80f2 0x9403c80490ee6))) (q (q (w 0x1ae03580150e92 0x1d4c078c1dd0dd5 0x1ac3a480250ad2 0x1ae4fe8002804b) (w 0x543a480250321 0x26e409240158e9a 0x21bc3a0802581ea 0x113420584430323)) (q (w 0x920e9c0030e8e 0x962268a3b10de 0x844456840f11e1 0x163c3398773001e) (w 0x144449381ef0f16 0x75c156874083af 0x74c29880150ad2 0x7760f7874083af))))) (q (q (q (q (w 0x13443c180f70071 0x10bc0eb81dd098e 0x1e40e98531002a 0x11344a440f7876a) (w 0x75e2b68da883a7 0x7720f7c0f70e85 0x13443bd41dd876a 0x14c400a81dd098e)) (q (w 0x28620f9c0f7076a 0x9dc70081f501da 0x1d1a0f9c1f30006 0x7cc036886517be) (w 0x7340ff41f58006 0x9dc2b6800303ea 0x7bc40f872303de 0x14c400a886b0006))) (q (q (w 0x21720e6c1dd0bda 0x9dc2b686c9003a 0x1134004886f0816 0xc0f781f30e8e) (w 0x1dea00ec1cd0ea2 0x1d1a012c78f004a 0x240c841cd83e6 0x7401281cd089a)) (q (w 0x2600180f703e6 0xed426888c30ef9 0x14c400a84c70012 0x30743a381dd0ea2) (w 0x5400480010012 0x1aa004c0790a62 0x5600189eb01da 0x1f9200ec0090e99)))) (q (q (q (w 0xa040de402582c6 0x8d40128a6b0536 0x63465989e9164e 0x14c02740258a1a) (w 0x1e42ac802506c2 0x81a012c3b5003a 0x534336832d0a7e 0x115c1b08741002a)) (q (w 0x3a8c0a3404f8006 0x2d0c49a8867140e 0x3022076c457175e 0xd3c08b84fd07de) (w 0x20fc0cb826f1672 0x283c065801501da 0x115c02785510d86 0x1d0c00e80250e92))) (q (q (w 0xed403c80090006 0x5603c80490ea2 0x9639a83b90dfd 0xc645fc81ab02c9) (w 0x13c06a80ea809f 0x20a475c8025009f 0x9dc00180090632 0x380409a87490ea6)) (q (w 0x3a012c003002a 0x26945148977021e 0x154436180cb04ee 0x2403c8e01004a) (w 0x13a012c003002a 0x7ac01c87d30b82 0xed40048025012e 0x5419380790092)))))) (q (q (q (q (q (w 0x98400e40158e8e 0x1e40248751002a 0x2343d440158e8e 0x960998750803b) (w 0x351a027cc530e91 0x177c00e408d99d2 0x1e40048015010a 0x17b400a8cee803b)) (q (w 0x5403c804f003a 0x13e2ac8b6a803b 0x1d1c00a801d0bc9 0x4fc4c68a2c802b) (w 0x1d2200ec4b102da 0x148c4c7408588a2 0xc8c1ac817f04c6 0xa4454384250186))) (q (q (w 0x25ec67080e3043a 0x264c5d8811d0392 0x204c0708cff170e 0x4226840b00d6) (w 0x1e4002800909d2 0x540018e0101ea 0x242fd897680d7 0x540018e0101ea)) (q (w 0x34f40a68930812f 0x540018e0101ea 0x38603587488197 0x38404b80cb1021) (w 0x540018e0101ea 0xc035808500d6 0xccc69e406b802a 0x540018009121a)))) (q (q (q (w 0x2272042c06b1c02 0x214428897712e6 0x540018e010012 0x544fc80028013) (w 0x1cc2042c06b1c02 0x1ef46868e45130e 0x1ac7008277010a 0x113422882730002)) (q (w 0x54004842f0006 0x372c3a0400180f2 0x454d8e4a8013 0x1ae226802a802b) (w 0x52042c0c30819 0xc27280850b02 0x22dc0168079000a 0x33fc07a840b1762))) (q (q (w 0x21bc4e740158006 0x1400a8a3b010b 0x102c5d88cff00f2 0x1d0c700800301ea) (w 0x563a480790056 0x25e000824f0a59 0xc035801504a1 0xbf40f0401580f2)) (q (w 0x359443983a9148a 0x42f6886d1bb2 0x543a4406b812e 0x384c04b86e0802b) (w 0x2413f40978002 0x1e4217812301aa 0xc00a816d08a2 0x32e2558b908013))))) (q (q (q (q (w 0x1d143a8873d00d5 0x4025842f09d2 0x114407a81210196 0x54004800302da) (w 0x6ac7458b5880d7 0x158c0f382f90e96 0x32e000825b0656 0x12c406588950de1)) (q (w 0x3d4090804b00d6 0x540b684510012 0x25a004c2510006 0x2cc05f800f005a) (w 0x10bc13f80090006 0x27840d2400980f2 0x1d14436874b01ea 0x380439187511a1a))) (q (q (w 0x24001801508a2 0x1d9c000402d8002 0x191c239889480d7 0x21b43a582710e8a) (w 0x1c8c0358e0d0de2 0x1144000802d1c02 0x1d0c0048003002a 0x2603c80010aca)) (q (w 0x22da00aceaf0001 0x326400a80d507be 0x22403c80050002 0x1d3400486c90006) (w 0xb60158078802b 0x1d24016844d0029 0x2400187510112 0xcec7138b46802b)))) (q (q (q (w 0x4844ab88bd0096 0x32341e680d5030a 0x30c03f80371932 0x30c440f87230e9a) (w 0x3a9428280090006 0xde20b80790002 0xc01b80410e91 0x1d1201bc0150012)) (q (w 0x1d24020c13d08e2 0x540048003005a 0x542268036802b 0x1e4217827f0006) (w 0x273c0e940158e82 0x31c75740379762 0x113400080ef001e 0x1401b407f8006))) (q (q (w 0x102c221886f00f2 0x1fc001844d002a 0x113400a840b0886 0x37a201bc4e90006) (w 0x2ec4407874913c2 0x102c001844d0012 0x217c1cd407f806e 0x3c0bc895d06a2)) (q (w 0x2403f80ef0e92 0x113400a840b0886 0xb401bc0370006 0x22456f87b6805b) (w 0x400480031922 0x1d44016801500f2 0xc9c01b802d0286 0x10400440158012)))))))) (q (q (q (q (q (q (w 0xdc01680150e92 0x21200ac7410006 0x102c67f811b1762 0x13a401580f5089a) (w 0x2403c80050006 0x1ca015c749002a 0x2664093899f0406 0x4015817908a2)) (q (w 0xc00a80f50012 0x2603c80010aca 0x1e400acb010e8d 0x2f043a1402b8012) (w 0xd441d8184805b 0xa0c3f9888b1b9e 0x2f4c17e8c1f0b9a 0x31bc26388731aca))) (q (q (w 0xc08084310bda 0x21b400040358002 0x1060048746806f 0x1d22005c4ab0015) (w 0x4c2039c0010382 0x1041b0804500a6 0x24cc51f40458002 0xfcc0e783d907ba)) (q (w 0x168c53f88871c06 0x5a400487530e9a 0xd428a80450006 0x380415287490056) (w 0x1d2a01ac0730082 0xd63918035006e 0x93c02a86370dfd 0xaf417c832b04b6)))) (q (q (q (w 0x20401f803d0426 0x3c00585db0fea 0xd54738842710ce 0x212425580bb081a) (w 0xc9c70080c302da 0x1e402080490002 0xc01a84570056 0x4436874b0e46)) (q (w 0xc41083ec8017 0x2caa005c00b1c02 0x2c391403594c2 0x3bd469c8d408017) (w 0x1d24005852102b2 0x6c429e40378082 0x1e5401fc361029e 0x15e452881871706))) (q (q (w 0x60443585c303c6 0x122c46a87931126 0x1e64000800b0e92 0xdc03c80410092) (w 0x56c0d8814e806f 0x1c145c183190dfe 0x30c401b8e010dfa 0x29440c388d50772)) (q (w 0x224c0c081e30af2 0x401587490916 0x102022c0410016 0x1f3201fc001007e) (w 0x1140f687c71706 0x15e461880371c02 0xfc449818103c6 0x61c528886b0b86))))) (q (q (q (q (w 0x4005848b11aa 0xde00187490056 0x21cc10c84930261 0xac000886d0ea6) (w 0x1ac378403f8016 0xdc01f81770016 0x84c4b6403f8006 0x1d0c3a680b701d2)) (q (w 0xdc22b886d1c02 0xbc000800b0006 0xfc02080010056 0xbe45880408017) (w 0x21b43a5800b0ea5 0x21ec280400b8002 0xbc1f184bf0536 0x1bdc1b0805d0716))) (q (q (w 0xdc22b80010f2a 0xd2017c0410006 0xd6001845702f2 0xd43c98107005d) (w 0x2401f800b02ee 0xc01b886d1c02 0x25f2001c0010056 0x1d12004ccb31b0a)) (q (w 0x1e402080770006 0x42b280788007 0x26d448240018006 0xe0008e150ae2) (w 0x279a005c4bf15d1 0x1cd4015c301036a 0x28d46d5402f8e52 0xbc0ac84f907ce)))) (q (q (q (w 0xef42398bc5089a 0x43a886871486 0xc3a180050ea6 0x128400c80c90132) (w 0xe00087510d0e 0x113406489fb0365 0xbe00089d90816 0x1e043df802b0f71)) (q (w 0x113404c80030f22 0xbc00284a1189a 0x643a886871486 0xdb41d540038002) (w 0x3d41a540358886 0x3240028003006f 0x2d143a740038002 0x18d2001c003007f))) (q (q (w 0xa1c32682550ba6 0xd9414280a501ce 0x35542cd88750562 0x159446f8599036a) (w 0xc00a40418602 0x1160008c868007 0xc02acbf70e9d 0x176000808a8007)) (q (w 0x19cc4178e710422 0x42888bff125e 0x329468186de80d7 0xd846a482ff06d2) (w 0x1ce06f89390ab2 0x163c493892302e5 0x44400740798002 0x3754388407f9062)))))) (q (q (q (w 0x1143838e910103 0x14390809b0e2e 0x1d4400080490e2a 0x20c450640858006) (w 0x1c54042870f01f2 0x43a880490006 0xc042ab832c810b 0x3754022809b0e86)) (q (w 0xc024827f0002 0x25d44e940898ea2 0x194106408b8002 0x1960008265038a) (w 0xf8409780110209 0x28d41c986b30cbe 0x155c6ce82fd1dea 0x19400780a10ef6))) (q (q (w 0x283c07286f51032 0x1e1414987290f02 0x1146ea88890116 0x2d34285833b06aa) (w 0x160c2b8806b120a 0x102c70a80490136 0x1d4400180890002 0x1d440248747010a)) (w 0x23 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,125908376821884),(2,17114521721),(3,1824027674583506973),(4,38387195256955056685531180),(5,4381532826993512873844119693615145),(6,17114497145),(8,1031441420978692136),(9,9371900838335818244189),(10,117662039375993),(12,12953264180),(14,9335065929974876971161),(18,8322490455),(21,534855081420106551980911419433),(22,7084121750183130882103),(23,8449577176790740443176),(24,864760405808562240),(25,172884214037712342551143232709379664232492),(26,69823436044574059863941252),(27,9371914363979919687732),(28,963870384137904182),(31,14429659256),(32,314473343784946556846853136408),(34,2072733),(35,70126183936238790938525736),(36,139102516093015),(38,391835709717291015),(39,6752080354657738432599),(40,468430988847120391),(41,563007134536147014),(42,14295441528),(44,22541934731281),(46,124259512541371),(48,257522661221307960915172458512),(51,84121834545192),(53,1040457422434115624),(54,84121834528808),(55,84122371432488),(57,311997463706425347988255072281),(58,14429438073),(59,66527433515093),(60,1148544913942159400),(63,959356889577062452),(64,1139494272903839768),(65,544757998046270071656327864399),(67,932347388990988431),(69,118209782341764),(70,38387195238944507204976695),(71,1035933475532513344),(73,123708011634845),(77,1139536614907371733),(79,138546988720213),(81,1270064574820999191),(83,118209782145048),(84,9335016339795132284992),(85,100609676443681),(86,4612235524109293625421),(87,139103321989303),(88,968374536943902772),(90,84122639949876),(92,5608481308422950846488),(94,117107988783156),(96,117112150016204),(98,1031410636598706216),(100,117108257234996),(102,117108525670452),(103,117107988668468),(104,123710025162956),(105,108310284689493),(107,2576175541247389840785158816604182),(109,30239321432071),(110,572010482681225241),(120,1148545463832322273),(124,968374534258720808),(125,67103352950441142543122578),(126,140204712927447),(127,1040432129505288244),(129,7896071222853985009728),(131,9408879935014976536617),(134,1062976521021718568),(137,544992185599828009),(140,16710631448),(149,224853819129881),(150,16711983144),(153,16979533911),(155,1144039663905775708),(156,8412688192238989131908),(162,68725986828317),(164,8449401510561984847912),(165,123703179010133),(171,4686017986907825692697),(174,1134976383652405334),(177,38084963802056898225299532),(179,968391031631585332),(181,1035897191648772182),(183,4685941425711475925000),(184,702630819223224348),(186,9298167925025503092800),(187,1148541614333042833),(190,9298167936027263213632),(193,116556689252436),(194,1837537373954220110),(196,1071984268623224872),(197,51682885181459),(199,14228111481),(201,9298113859840010592280),(202,95118829191208),(204,90718635196456),(205,136904298405928),(206,9372081013107238641757),(207,125905692565556),(208,12952436760),(209,71939794170730649035915316),(211,1026915284114505769),(212,116558702551133),(214,136903627317395),(215,7822122132365992763416),(219,70126183859674299409661992),(220,4685941425715099918383),(221,38388006922706447633989661),(223,684615321202122776),(225,100617059360808),(226,96218475716648),(227,127005338427432),(228,100616522227752),(229,127005875298344),(232,127008962437172),(233,999917329071677590),(234,1035923583015108649),(235,69820151992636553837338664),(236,1416262035217067225583749366279567945563971608),(237,311998673296354778566795640857),(239,123709353599129),(240,37783433318917842714083372),(244,314474552673908725871066841134),(245,1035945570361876582),(248,1044926384022028328),(251,792724804889280552),(252,1044931881714614312),(253,171520758076205289155981451964781326180370),(256,1044931881580167208),(260,38388006918203397829484569),(261,4827787959670909586842256069689352),(263,139104865656919),(267,1148545463831027751),(268,69827377504303),(269,4686036011202879545412),(272,38387195238940656766492694),(274,1139538264443289764),(279,8117540287061985271860),(280,1026875694917255192),(281,824226905892225049),(284,824194469426700313),(286,8322211925),(292,855784546461147176),(299,572024230267854903),(300,35737148063761),(306,11879702568),(307,77077581330136376671658009),(308,1013416029232005144),(309,463918594536169494),(310,139103523578070),(314,12483698833),(315,12953460776),(316,11879456808),(319,8456708182),(325,12282388532),(326,12550823988),(327,12013690932),(329,819724409534857270),(331,1044961022799355956),(332,8117526774614708133940),(337,97867541938228),(343,125352714969173),(345,7047480485058945548328),(351,76170628539850152513339417),(352,69822948237338),(353,1148544910853832744),(359,8449622214436684669076),(361,16979066908),(362,139094730809369),(363,12550643764),(364,16980074548),(366,12953428020),(367,12953296948),(372,11611119668),(374,76472970765273749857050711),(376,38387896039554180803002384),(415,563016480653418504),(416,314474553374961569013124489260),(420,68726255427661),(421,1144014920733589556),(423,1044961021927202980),(435,572025879065714767),(436,33249297426088228964261943),(441,35737148006417),(444,35737148137504),(445,5111736737828145618171040608190505),(457,224306412503116),(465,21104030036372685446239567487525290016),(466,68727664648261),(470,8302007697010741805108),(475,2576168107864461350941290377101356),(479,4464566976134622248968),(482,69827377619015),(491,7637744768020833730696),(500,563003284902903825),(510,38388006918205595376345110),(521,463922444504588329),(527,16979255381),(529,66526292647977),(532,136354542051413),(536,572025878663061551),(537,702640713217089569),(538,127008961830981),(539,2039848),(549,16711868629),(551,136904567431383),(558,572010484829167648),(567,67405731997284298554245260),(572,9408307908583805607961),(580,38085000704551694606196761),(587,58035486799474759088373812),(591,8560320664683168890965),(595,9408969986661927780404),(601,88512363937800),(604,8560320664684242632789),(616,8523219990610918957096),(627,1148557009174061108),(637,8302003222551192674454),(647,9408979010356273111092),(653,1035951067718557792),(654,35736879603737),(658,70126220505415531740192793),(672,69521425955105633276846121),(674,1139534965237276850),(675,1824008432324231172),(677,1040457422231470120),(693,2040039),(694,15638257704),(696,15638241320),(698,824242854515867700),(702,106115153428520),(711,140203236565127),(712,1031441424602669108),(725,4827787959671241677736691741655065),(732,127005338173480),(754,14363033724),(755,75263602223817844864352308),(756,38388006891179600975142974),(762,1135023664799686749),(768,436900846740611104),(770,8412679184492260171830),(775,140204712763444),(778,1044961021926613044),(780,2576175536109455283082613892792364),(782,8707800052130662187183),(796,218254266122244),(798,468429893160804397),(799,12483698728),(802,959351393092788276),(808,140204712845364),(809,3320765255823988736044),(811,1148518514588811287),(813,4685909891720541560857),(815,3350811),(820,819690320177823768),(825,127008761045032),(826,38084963802053049397657676),(828,436896996973273113),(829,3350823),(831,14646976032994075500562),(832,217707194990636),(835,990910129816936500),(836,15905824890),(842,216060075294796),(843,90170222338100),(846,123153691631701),(847,51132995616845),(850,864791744037937204),(855,222657145061452),(858,29319845718424221232062489),(859,1139536058171293783),(861,968378385771470900),(864,88859885128365020432220200),(869,1035875746742345753),(870,2555883222985489329609869976092716),(871,10805059646),(883,53332488495121),(889,1148557007630352436),(901,106114617499808),(914,468410098126192657),(918,9408879935012694573097),(927,8117540287063797243956),(938,3394583760066339667993),(941,1013428127953821748),(943,999917878962077875),(946,76473007694820935024934952),(947,35736879603729),(951,463918594938707993),(956,7896161332229927927872),(1002,56631157776466),(1003,104465886789684),(1004,69827377741886),(1005,572010484829167671),(1006,125358352932996),(1007,69825297276990),(1008,824250550828695592),(1010,56631157776406),(1013,139103724937380),(1015,7859002109165579575348),(1016,572017630178107414),(1022,84122639843380),(1024,2662693),(1026,8117540287063797211188),(1028,3542202753600629358668),(1030,3837386689776091390007),(1038,1026904286045216792),(1041,100616321007668),(1042,9335025395928627650713),(1043,86321931657268),(1047,1031448572635545640),(1048,117107988676660),(1052,121510330744989),(1054,9150598488138068787264),(1055,140200551833772),(1057,126457864577158),(1062,983142),(1072,118207768879236),(1075,100615582834820),(1080,130300651741276),(1081,8523849820),(1082,571992890495352870),(1086,4095636601008770613294),(1088,38387195238940657437827113),(1090,83572547723273),(1092,16979968052),(1096,468429892288651341),(1100,436895896790343705),(1103,1026926273861558336),(1111,1031448023484866600),(1113,68726255427613),(1117,3837386693622905561120),(1118,69827377856604),(1123,6778749013),(1124,9298230997419579277484),(1127,454910296306556953),(1128,1139537157682937943),(1133,10133700633),(1134,1026920776303419446),(1135,4685968447310448222249),(1136,689131016531525672),(1138,9371981942711529709673),(1139,8560320698774942154901),(1141,53330676359185),(1147,391851654649405462),(1149,12953436212),(1150,11678228532),(1153,53332018757661),(1154,1139538264443338916),(1156,37782363308667531545640989),(1159,563003286043729945),(1160,68725986926624),(1162,122602056810528),(1165,7822239228153448603702),(1170,463918594066292761),(1173,22542136057878),(1175,127008962699471),(1179,2751725593),(1181,1126024165952250003),(1182,572010485164728352),(1191,463901000940683289),(1192,76169411045731338307141684),(1196,35737349365785),(1197,563017027993190445),(1200,2040037),(1201,16711950551),(1204,16711950549),(1207,117657945956485),(1210,118209782145156),(1212,38386973832963680410771481),(1215,123709488275616),(1217,972869339471618183),(1218,7969795168547397214260),(1221,106115154313268),(1224,7859137218253643218984),(1226,105011884302430),(1227,572025879065534511),(1230,1040435979809603759),(1232,69827377668125),(1233,896273507364388902),(1235,1013431976379195542),(1237,56630687973398),(1238,7969952822025031721012),(1242,124805576818740),(1248,864791743836618804),(1250,52896666505286962776145960),(1251,495453140528324646),(1252,139650863194286),(1254,1031422181135917108),(1256,140204712583220),(1257,100617059221556),(1259,35737349365777),(1260,8449577176787116400692),(1261,97868145918004),(1263,117659959222405),(1265,990910679572586548),(1266,33551454891329966674599942),(1268,56631627538470),(1271,954848893111279751),(1272,104465886666804),(1279,69827377872958),(1282,70126183859667699789512744),(1283,1148518521837371432),(1284,1148518522240204950),(1285,563003285440143392),(1286,1031424929914322984),(1290,824242854582960260),(1292,1040432131048800296),(1293,140203236532443),(1294,15301812329),(1296,468430990793498671),(1301,7047444454062500708488),(1310,959367336950964276),(1312,571992890495180825),(1313,139103053717710),(1314,38388006891177951707627582),(1315,454910296977645593),(1317,85768416796697),(1324,3542180230654153293840),(1326,14905261975772955222054),(1327,314456114820962973672685223952),(1329,127008962617540),(1330,4021840619162602684460),(1332,3837386676580274069545),(1336,22542136057861),(1337,999917329072046233),(1338,3837386691975785865248),(1339,70124560519167615516966952),(1343,1148544913942167758),(1345,8214690364031415881901383115702304),(1346,69825297129531),(1349,140204712845519),(1352,572024229395554336),(1353,69823350923296),(1357,571992889958408224),(1359,1148555359436914878),(1360,7896161326732369788982),(1369,123315045737117300424278060),(1371,572010483352526873),(1392,4464575972337149878289),(1393,34088820334614),(1397,1139528367697231896),(1398,8412688192243149996164),(1399,1026939476591665204),(1400,572025878461554743),(1403,121502545199136),(1409,9408965495159814340742),(1410,563003286044188704),(1411,563003286044024861),(1413,1564849),(1414,74962182529262065777508538),(1417,9298113876332685008950),(1419,53329803943961),(1420,1013430326977044532),(1421,3837386668332997222436),(1422,69827377872990),(1427,563007134804754509),(1428,130307430326404),(1431,4686035998007196393489),(1433,9335124485017309970484),(1435,572025878998425662),(1437,125352446451797),(1442,16711868569),(1444,53332622442513),(1446,1062975419294580776),(1450,16711950489),(1451,77078282337941882249027756),(1454,7969952790684990742580),(1457,1071980420131061933),(1460,7969714099905276977204),(1464,12818325536),(1465,16711983320),(1467,972865490711117959),(1471,55313042283380487756718167),(1472,116009483796532),(1473,129757876101284),(1476,50583239770118),(1481,69827377799213),(1482,563003285842878496),(1483,563000535318634528),(1484,3542202751401538994252),(1492,4612122914325856264217),(1495,140202833731774),(1499,436884902143926289),(1504,4686035998007800373303),(1508,35738288889881),(1509,140204712845525),(1513,563017030140936269),(1514,2535603288052326241976796079046700),(1517,571992890495352854),(1518,999919528296767623),(1520,7563957791726800871560),(1522,1117020816129425449),(1528,8302007697010741919892),(1529,88520953921552),(1530,4685972942113311342617),(1531,16711852185),(1535,127008962355252),(1541,463918596079673369),(1544,136904567349401),(1545,14362312789),(1548,38386715538020300621275180),(1550,16980295892),(1552,959367336950997044),(1559,37782068178787746623897644),(1560,69827377766429),(1566,56630687997974),(1567,1135037413527888044),(1568,14832099453),(1571,4685909891720541642777),(1574,9335065929424986906676),(1575,116556286443604),(1577,123709286195287),(1582,572025879535558743),(1584,123709421158521),(1587,9371959417022582866041),(1589,104465886683271),(1594,954848891298914397),(1603,16979828788),(1604,15101280465),(1614,55531511930965),(1616,47832447131673),(1617,314474553005990655443782287404),(1618,56630687506451),(1624,495453140528414807),(1626,47832447000584),(1628,123708011454489),(1629,139103322218702),(1631,55011880739619910873260086),(1636,722988418703555085364703068164),(1638,7969961801733610037300),(1639,423386197419933721),(1642,572017629976780822),(1643,38386900045993434027507756),(1653,1819489987276906528),(1654,463926292795285545),(1659,138554371768524),(1661,67103352950413652806238343),(1664,6778691666),(1665,53332421566486),(1666,35738087776288),(1667,475414918952767379477702828056),(1668,2576168106051072734124731871535159),(1669,1139528367697559616),(1671,1031424930250530868),(1674,8117526774614707970100),(1678,7895909093815544946774),(1682,4464575966839121977352),(1686,9408852906269581377696),(1688,4827785482278566801817606686490711),(1692,53332153065504),(1695,4685909891719199383577),(1699,572008833883758630),(1700,391851654649405465),(1701,1139534415213011077),(1702,38387232159450402621153321),(1703,572013783833829438),(1706,38387232159441056772317225),(1708,68726725238869),(1711,463904850170945558),(1714,8523849836),(1717,100616455241780),(1725,68726255525973),(1727,572024229798355023),(1729,68726255476821),(1733,572025879132758024),(1736,468418346275381273),(1737,8389304349),(1739,8389492795),(1742,53330676531225),(1745,1819524072808636460),(1748,70126220505421030774784055),(1753,240189082819664412155060797484),(1769,14499703845221684592716),(1770,16980123700),(1773,68727664844845),(1778,31435871780664538833403927),(1782,16980123703),(1784,77077211823232328862720041),(1790,572025878998425655),(1793,140203236565190),(1798,123705863905296),(1802,125905154768936),(1814,140204511649982),(1825,8744747601617900642452),(1840,100061396803607),(1843,129757942767783),(1849,38386715538020300755558444),(1863,702645111263600673),(1864,572010483352526877),(1870,69825095983126),(1881,116011228913830),(1888,7010587004604886327383),(1895,100061396934681),(1899,56631157809239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753257 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3672001c0030e11 0xa032c3791b46 0x2163a8801105aa 0x1cc2044c0011ba9) (w 0x25e0008a41190e 0x25c04ccdd50f21 0x411c40978002 0x25c3c080990143)) (q (w 0xc042809b0f7e 0x43a880050022 0x892001c74f002a 0x460008e150ae2) (w 0xa00ac00105b1 0x11ac5ee400392c2 0x276434b839b001e 0xbe017844d0d0e))) (q (q (w 0x38542b8834f0e12 0x385401740858002 0xbe00081670002 0x2712042c0850e8d) (w 0x7e40db820102f6 0x15c413b897f0c2a 0x40178e1500d6 0x31414b82f4805f)) (q (w 0xa8c14680010ae2 0xc30180c9136a 0x341c00080979c2a 0x49204cc0850006) (w 0x3c03381f70086 0xa3417a8355043e 0xa8c0ef8697135a 0x180c06484571702)))) (q (q (q (w 0x26e0008e150006 0x434052c5791ac9 0x256c1a0871b0167 0xc70a85ed13fe) (w 0x1c7438880010602 0x21404c87490136 0x26600081a0810b 0x21840e94085810a)) (q (w 0xc4ec87d9097e 0x1d0c3a383010002 0x11dc041887c8137 0x2f4c43980b788e6) (w 0xc046a68b368177 0x1d0c3a780030aca 0x21638480850136 0x1c1c43980cd016d))) (q (q (w 0x30c42188c5d17a6 0x26e00085ed098e 0x25a042c0990109 0x1a5204bc0010032) (w 0x14e2d086dd00a6 0x13142608a6905fe 0x6d42098361138e 0x1a242dd40b78aca)) (q (w 0xf4458185eb16ae 0x380c2c7872d0b46 0x2fe2b38bff14fe 0x2dc3a687530002) (w 0xc13f842f054a 0x29a451080528187 0xd844e384c50982 0x14e2b281b50826))))) (q (q (q (q (w 0x1e6c02980bf0f29 0x10bc00c82a50186 0x25c000800304fe 0x34b43a94053810a) (w 0xfbc22b8ae11c1a 0x1d4c083874c817f 0xb3c1cd842f017e 0x458c80c908ae)) (q (w 0x41c6f88794817f 0x6405f879b09ba 0x115c167839b085e 0x42b28b190192) (w 0x21413f80530e92 0x41c3e44053812e 0x1c24029874e810b 0x14c55b874280a7))) (q (q (w 0xa3c05e82a2817f 0x6dc0e2807e8187 0x2fc13b861503f2 0x470a82a50ae2) (w 0x2fe3a4853100ff 0x1ee203fc06b00fd 0x1ae05f807f00d6 0x15e416f8d1d1179)) (q (w 0x1ebc55b810d0f1e 0x385405f806b0f56 0x9fc000800300a6 0x1fe00082de80d7) (w 0x2fe06f82210411 0x7ea063c0030e92 0x9ac3f283691442 0x23c3ca8361194a)))) (q (q (q (w 0x37c681879b00f2 0x32d2065c0c70cf2 0x15c413b82010096 0x32c070c0011c2a) (w 0x1ee2065c05300d6 0x1efc03c851b0912 0x1ac02980c70196 0x43ad874680d7)) (q (w 0x1e44d3872e80f3 0x256c25f80d701aa 0xc2f6830115e2 0xc13f8301166e) (w 0x2f24180827e80f3 0x14c035874300f2 0x1e4017874680f3 0x2792017c06b054a))) (q (q (w 0x256c158828506c6 0xc0412b8bdb11ee 0x1e606f85ed02ae 0x1d32063c5590911) (w 0x15c4065c75301e2 0x13a40018079018e 0x55c059879480f3 0x2ce0008e150006)) (q (w 0x3c404784790f29 0x38403c80b30f36 0x1ac029802f0ae2 0x4061402f8e9e) (w 0x2a4c1db8af080d7 0x181a03cc5ed1536 0x171c142860914ca 0x85412783290556)))))) (q (q (q (q (q (w 0x17c0da894f1a4a 0x1ee43ad8734811f 0x5440af808f0f5e 0x37f413f408f8002) (w 0xc28a808f0a62 0x23e029802f126e 0x16aa059c0df1255 0x42b387bf0b46)) (q (w 0x1b2c2b385250196 0x23c49280b302be 0x297a047c02f00a6 0x253c692816f042a) (w 0x30e02f8565036a 0xe9466488010699 0x30c0488d91002e 0x15940da894f1a4a))) (q (q (w 0x5e00085ed00be 0x1d0c048c07f0e45 0x1d1c4bf87488187 0x24dc0a680c302a6) (w 0x5e00b89368187 0x23c01780c300a5 0x23c650802e811f 0x1b02017c74f00a6)) (q (w 0x11dc33d887d0ab2 0x13d469c8431030a 0x17b42638c5d17a6 0x23e04b870880a7) (w 0x1c3c1498c411009 0x32401b40978002 0x30e38480378002 0xbc3a380050e82)))) (q (q (q (w 0xbe01787408197 0x10c4263804f0175 0x3242b285ed18ba 0x1a9450a40bb8002) (w 0x67c05d87531412 0xc00c8a3d1a1e 0x1d2438480010516 0x2ee065802f011e)) (q (w 0x180c22b81df06f5 0x74405d87090002 0x40478003005e 0x7c45858c6a8007) (w 0x15c4047c1c903f2 0x1644035800f0177 0x32e0008e150516 0x3864398a651ac9))) (q (q (w 0x44c5814d126d 0x284072c74301c7 0x1d3c001802f0196 0xbe263890e8007) (w 0x357a065c26514ed 0x1abc03240e781be 0x57c6bf8b951222 0x258400140658bda)) (q (w 0x3a624f88bc8007 0x2d438989030171 0x9c1328a77001e 0x26d419d888905b2) (w 0xc2c18905169a 0x9e00085711c2a 0x239c2eb8915088d 0x18fc219828d0546))))) (q (q (q (q (w 0x3cc100804704f2 0x38542a58c7500ce 0x400180c50ae2 0x3c0368a04816b) (w 0x3ae25c87a88173 0x1a5c2a580b50171 0x42b88e150006 0x1c840c980e8816b)) (q (w 0x385400180b50e26 0x1d1c01387510ae2 0x1b9c38040b58002 0x2e4033820104f2) (w 0x1c7424186970a96 0x1d4405a800d0f4a 0x38540018571004e 0x2c3ec40278002))) (q (q (w 0x156c58d400b8602 0x1ea402087a2816b 0x120c439827e81db 0x3be001875101da) (w 0x1e40d184ed10e1 0x2bc412b895b0b2e 0x14c400185ed0602 0x1c67540798002)) (q (w 0x1d3a079c159000f 0x1e413f40f7801a 0xc006875101de 0x3be020827e80f3) (w 0x3bc0b580f30e69 0x42c18b83190e 0x14402b854681df 0x297402280410026)))) (q (q (q (w 0x3b40da80b503ca 0x4e3a68565001a 0x4c59985a71111 0xc03c80ef0302) (w 0x9c3a787410002 0x1e340be80e88027 0x2e2013c4e90006 0x14644482d90196)) (q (w 0x401880190e41 0x400c874280af 0x13a40be860880f3 0x2d600187510bda) (w 0x2d400c81930c11 0x400187510bda 0x2d403c8080816b 0x4001800d00ae))) (q (q (w 0x643cb40578026 0x4c02b80818e3a 0x1fac02840138002 0x470a86970ae2) (w 0x131c5e08cbe80a3 0x1443a885f501d6 0x3470a8571018a 0x15e00080130006)) (q (w 0xc046a68da911a1 0x22042b288d10ace 0x2a8205acbc10ea2 0x10bc00180b50aca) (w 0x2d421187a8816b 0x4c001800d00ae 0x1c845e081be80af 0xc00680570e1e))))))) (q (q (q (q (q (q (w 0x9a02bc74f0026 0x1de42a88d0b1c2a 0x8f4006879b085e 0x400180190f1a) (w 0x22f421a8794804f 0x1de4013855b0836 0x8f4200800d0f36 0x342c274878d02ea)) (q (w 0x4001842f0032 0x343ed8720804f 0x4c01380030e26 0x20400080570cd2) (w 0x1d12009c00100ae 0x4ac55940278006 0x2c145058b970782 0x1143e9819d1752))) (q (q (w 0x9c55b889902e2 0x57c001800d0a2a 0x246c0228b1280af 0x13243aa40818006) (w 0xa4c04084f509f2 0x57c00180570efa 0x34fc3d440578026 0x196c0ce4081801a)) (q (w 0x34040841f0d6a 0x1df4623878a8103 0xc02b800d0102 0x362c43e40138026) (w 0x20604f802680af 0x2046ea80130e85 0xc0c740138002 0x4e3a780130103)))) (q (q (q (w 0x8f43e786510f61 0x27e00080030f4a 0x3a009c9610025 0x209c0b48b7716d2) (w 0x36c5c440b58002 0x8442d38b32818b 0x2ffc0018751002a 0xfbc3b240cb8002)) (q (w 0x14438b80111976 0xa8a028c0010026 0x416e40db8002 0x33600080cc81d7) (w 0x33a05ec0010179 0x414740cf8002 0x3be000828a81db 0x1f5a079c0010519))) (q (q (w 0x447e41058002 0x4360008822820f 0x262a087c00111f5 0x44ed41118002) (w 0x46e0008950822f 0x274208ec0011111 0x44e941218002 0x49600089848247)) (q (w 0x129a093c0011399 0x433f412b8002 0x4c60008aee825f 0x27c209ac001162d) (w 0x4322413d8002 0x50e0008686827f 0x33320a3c0011841 0x468a414f8002))))) (q (q (q (q (w 0x55e0008d0e82a7 0x143a0adc0010695 0x432b41658002 0x5a6000849682cf) (w 0xa620b5c0010eb5 0x44e041738002 0x5e6000883082eb 0x68a0bdc00103a1)) (q (w 0x46b5417d8002 0x61e0008b5c830b 0x1ff20c6c0011479 0x42ba41918002) (w 0x65e00087ee8327 0x1cfa0cec00117fd 0x4626419f8002 0x68e0008b188343))) (q (q (w 0x3220d2c001104d 0x44f140c98002 0x6ce00082d68363 0x620dec0011c29) (w 0x411940198002 0x71600082e88383 0x66207fc00101fd 0x405541998002)) (q (w 0x736000822e8157 0x179a0cac0010329 0x405841d18002 0x74e00086968163) (w 0x2cca0eec0010c1d 0x450641e38002 0x7b600083ac83cb 0x1d920f7c001105d)))) (q (q (q (w 0x42be41f38002 0x3e600080f883eb 0x1bca0fbc0011321 0x432841fb8002) (w 0x7fe000823083fb 0x19a2101c00109cd 0x42a542058002 0x82600082c2840f)) (q (w 0x1d42000c0010d75 0x1043dd405180a2 0x1144015874e841b 0x8f43a38b45041a) (w 0x1d0c0288013004e 0x10438e420d8032 0x2bac134844f0e22 0x4c001820d0e2e))) (q (q (w 0x144013823d0ea2 0x7f413f87d08083 0x14611e8747168a 0x1c5c57580fd0e41) (w 0x1d44009800300a2 0x13ea020c041004e 0x11444c188e70bae 0x7c402180470006)) (q (w 0x6f40e980b900ce 0x10c21487468087 0x3cc06d87490336 0x2e403382010c7e) (w 0x6f4298801303a6 0x10e01387090ae2 0x1d2023c0130e91 0x1d3c03c84510056)))))) (q (q (q (q (q (w 0x256c0ec402b968a 0x237c2cd859910ea 0x319c41e85ed0602 0x6d42ef800d0296) (w 0x2e65b9874e80a3 0x2e605c845b0e9d 0xac001801900a2 0x9c0208043008e)) (q (w 0x17341428bd48057 0x21d44cb83c512b6 0x17b40da8d550602 0xac38440418ab6) (w 0x10e2ae8d4c8057 0xc0f185a70239 0x174114821080a3 0x32e065874c81e7))) (q (q (w 0x52c13f802b1bfa 0x643a18047004e 0x66e227874e81fb 0x2e607e80b9008d) (w 0xe6c24680f30ca5 0xf2c45e8d591b2e 0x256c57885790b0a 0xc044ff859702fa)) (q (w 0x17b40ce85110006 0x6bc30440f3925e 0x17b4079871100fe 0x3c40a587210e2a) (w 0x1c6c2b585670e3a 0x9c00180cb0172 0x1072015c0470056 0x38205ccb990d3e)))) (q (q (q (w 0xa1461740cb860a 0x5f2070c2ab0b9a 0x2912052c003014a 0x3c6246847b0602) (w 0x4465d83ef03e5 0x3f600187a70023 0x186a0bec0450ea1 0x1ce20d7c5f308ca)) (q (w 0x5740bec17d1482 0x443e7802b085e 0xe6a0ecc047089e 0x2e0c108858500ba) (w 0x14440ce892f0ce6 0x1d142f480e883c7 0x7c618080130006 0x10bc0de857103b2))) (q (q (w 0x7ce4d0873683b3 0x113c0ec80750e9d 0x78c3e441d9808e 0x2e43a241e3837a) (w 0x16646a388750b9a 0x10bc009800311be 0x5f205cc1b50602 0x14605c874d00a2)) (q (w 0x574022851d02e1 0x2e404f87d08173 0x146227842f00a2 0x1d1407980410e99) (w 0x76402880030a2a 0x11c0cd802b008e 0x11c227874f00ea 0x1460018c1c8083))))) (q (q (q (q (w 0x256c0da899701c1 0x27fc57883cb0bda 0x15c40f840758602 0x1d459b409f837a) (w 0x1d443a2814b013e 0x34633830100a2 0x14602080470006 0x107c07e8925189d)) (q (w 0x1d600187510e8e 0x84400f81c70291 0x16140d983570c7e 0x14440ce8b8303de) (w 0x1ec40f98c0b0f92 0xc0de812d0f4a 0x11c020805100ea 0x24943ce401f8056))) (q (q (w 0x4c0788872813f 0x39c001802b013e 0x15ac3a683010056 0x14403a801f0e9e) (w 0x7e01580470082 0x100410389ab0f91 0x4b43d287b101be 0x249404240758006)) (q (w 0x1d1a042c7b10fa2 0x1d4042856b0d96 0xac0208051003e 0x90c0fc401f808e) (w 0x10613b8189036e 0xc0d4807f0e85 0x9c2b881bd01d2 0x11c00f80110ea2)))) (q (q (q (w 0x1fc6c9817080a3 0x9c3a880510062 0x11c008842f003e 0x1d7c00d81268023) (w 0xfec421807109fe 0x344020803d0e16 0x14c40fc8201036e 0x1e5c0f18277115e)) (q (w 0x4040de85710022 0x11c227801f0056 0x1d446f687428023 0x5a018c01f0037) (w 0x32c07040178a2a 0x362c692816f042a 0x6d42ad805f129e 0x4400f8515002e))) (q (q (w 0x202200bc0310056 0xe6c1ce8a6301a6 0x169c58e821100ba 0x362c01ec0a50b2e) (w 0x674497805f0aca 0x10bc00987950a22 0x14603f87348083 0x362c02884910189)) (q (w 0xf2028c56500be 0x674288842f0026 0x14402f8d8b125e 0xc400b80270082) (w 0x1594015801f0022 0x1d3c217827f0022 0x3182008c047089e 0x4b43a740138006)))))))) (q (q (q (q (q (q (q (w 0x5c4928746802f 0xac02380110026 0x11c0088013109a 0x11ec40481e88023) (w 0x443a04013891a 0xdcc6c586528023 0x28c5ed401780b6 0xe4c14282c10cbe)) (q (w 0x3b4007401f8ca6 0xc60c187a48057 0xf63d8800d0f69 0x10638e800d0e41) (w 0xc38980bb0321 0x11e00881e5037a 0x6f40ab81d3001d 0x3e438480518022))) (q (q (w 0x144020405b8022 0x1d242a8845d011e 0xc2ef814b00ee 0x1063a38011037a) (w 0x6f438e80bb00a1 0x16c020812d0022 0x10600880ab008e 0x42c02585710401)) (q (w 0x2ac0de8331049a 0x1d0a020c0410022 0x104008804783ea 0x146058811c8083) (w 0x1d440e087090022 0x14540f0405b8022 0x2a6c54983790bda 0x10400880ab004e)))) (q (q (q (w 0x16e3a7805b0102 0x24dc02d8c110e11 0x16e02080110156 0x5ec3e681130fa1) (w 0xc01880410022 0x16e02d874680bb 0x2ac22e84290e91 0x3dc02e40718022)) (q (w 0x16c001802700e2 0x1c2403c800392c2 0x1040718010804f 0xe01380030e86) (w 0x5fc2d683f31619 0x4a408e80150c1a 0x3242058aed030e 0x4600181431486))) (q (q (w 0x9e3a88c410285 0xf4c2de827502fd 0x29cc00a860d0252 0xd42d2836d030e) (w 0x9c4128a430022 0x102c0648143089a 0x463a287470e12 0x443a18ab70e81)) (q (w 0x2a0c6d140118e92 0x2cbc178832f0606 0x24445498ddb1522 0x184406140158bda) (w 0x1d2c00a81c0804f 0xc0558027026a 0x66406d40158e8a 0x2f40ba4035819e))))) (q (q (q (q (w 0x3e401a8975001e 0x1d1c00a80108083 0x1060778040802b 0x1c4200ac0150e91) (w 0xdc020805b826a 0x543c687910f1e 0x1c8a008c6110022 0x1d4200ac0451d22)) (q (w 0xc3a580151af6 0x1f7a00ac0110e82 0x6bc68085c51a12 0x291201bc301091e) (w 0x1d2202ecd830692 0x64a00ac743002a 0x1c638480f5034a 0x4743a885f5026d))) (q (q (w 0x184403887090162 0x1d2a038c003082e 0xabc0e040758006 0x5400880710006) (w 0x463a387430e92 0x7d404880dd0e81 0x563a480110132 0x4600881350131)) (q (w 0x52038c1350e11 0x10dc008c7490022 0x2062258010802b 0x56a038c0710029) (w 0x2edc378408581ea 0xc0422981ad016a 0x18440d280850e82 0x1c400880150e86)))) (q (q (q (w 0x48c4f781d480e3 0x1c3c053818502b6 0x4d47478707000e 0x1c45a2805b0c22) (w 0x20400880150ad6 0x1d2400a81350132 0x2f043a840078e8e 0xc3e187930d6e)) (q (w 0x5610780068023 0x10bc68583010119 0x1d4400a8007098e 0x2e4c6518872802b) (w 0x131c3ec8b1d060a 0x1c0088015000e 0x562dc811c8023 0x541768b490e01))) (q (q (w 0x1cdc3cb87c902b2 0x4426380450092 0x75a00ac003000e 0x10bc68587a30602) (w 0x5438e405b800e 0x1d44008805b0092 0x41a008c007047a 0xb400340158b72)) (q (w 0x40a008c011005b 0x16e11e842f1a7e 0x16a038cd3f0f2d 0x1c0088071017e) (w 0x10bc02780388023 0x36c0cc8866809f 0x3fc0e581910572 0xe4077804f03d6)))))) (q (q (q (q (q (w 0x1c3a7842f037e 0x2dfc3c1404f8022 0x2f4c004405b8006 0x131c3ec82fd1726) (w 0x16e02d80098bda 0x1bc37a816100a5 0x14a037c785002a 0xad2037c06f0156)) (q (w 0x1cd407781cb0236 0x180c064806f0e52 0x1e8a037c4c7160e 0x2ac26884c70c02) (w 0x1c240378741098e 0x13443ca405b80b6 0x131c02d877b16fe 0x70c4ca82ba80b7))) (q (q (w 0x4fc3f0406f898e 0x41c0b482c70576 0x45c433806f0422 0x1be07780c903ee) (w 0x1c74037845d0f49 0x16c3cb87870156 0x13e0088007009e 0x1d1402481c10f31)) (q (w 0x1d3c2178039047a 0x16e003804f0022 0x1d0c003815f00a5 0x1be02d804f0022) (w 0x10b459487dd0c39 0x99449e847308be 0x10bc01a80cd020e 0x1c600180ef000e)))) (q (q (q (w 0x1cdc0388b050f49 0x1e5c3c3815f160e 0x13c080805b00de 0x4600384c70022) (w 0x42027c1c10f11 0x2ac27a4011886e 0x1d1424184c70e82 0x1c107875080b7)) (q (w 0x1c11e874500df 0x10c41bc83a280e3 0x20626385ed17a6 0x35940048ddb0065) (w 0x2f4c04080ab0f06 0x131c5e08431150a 0x1d3c00185ed000e 0xb601680708013))) (q (q (w 0x2f942bc8e671d65 0x26746b2802902a6 0x63408b8107034e 0x11cc016877b01de) (w 0x30c417c872b10e6 0x2438880c90fb2 0x1c40038011098e 0x20400340098006)) (q (w 0x243a1815f0053 0x2a82004c0710022 0xa405587830ac2 0xc003842f1782) (w 0x15843bc40298e9e 0xa400187930f2e 0x1c21780710012 0x45c0d340098022))))) (q (q (q (q (w 0x3b0417c8d4e8053 0x1c6c440870f01de 0x1c2638bf70e32 0xc004856b0022) (w 0x57c0598006805b 0x1c64bc87288067 0x56c08b896f034d 0x10bc308810d0103)) (q (w 0x21600180ef0202 0x2140bc8b710279 0x13c0af804500e2 0x44003802d0066) (w 0x1943c240338e86 0x2bdc0d8404f9782 0x3bc0868117034e 0x19439a40718006))) (q (q (w 0x51a032c4c7160e 0x194040c0cd0102 0xb4080804f01de 0x44003842f0c22) (w 0xc01980090ad6 0x1c40a68124805b 0x33b43bd80ef03a2 0x1e5426384590192)) (q (w 0x13e00187930ad6 0x1dec39580ef0101 0x13c3888925005e 0x1844019802d0f2a) (w 0x15ac0088007085e 0x1792004c0030012 0x2f0402d4011885e 0x1d0c00380090022)))) (q (q (q (w 0x26c40687d88013 0x64263871d103a 0x1bc00380bf0006 0x157c04d40118012) (w 0x1c740ff820516fe 0xb60018019064e 0x1a019c02f0e6d 0x1fc3a78a4b00a6)) (q (w 0x1c0048011005a 0x1f5443e404f80de 0x3340cf83ff0106 0x2dfc02f805680a7) (w 0x117c2b280530e52 0x2f4c439847308ee 0x10bc62e8431121e 0x13c2f68019098e))) (q (q (w 0x240378011005a 0x1fc019404f800e 0x1bc008802d009e 0x1e92008c0070012) (w 0x44003823d004a 0xc59d87a0805b 0x35ec26887a28067 0xce5bf84c70066)) (q (w 0x21cc36e833f1ba5 0x362c3d082370b3e 0x17c3ec8077163a 0x18145bf80330aca) (w 0x1d3c00184c7085e 0x440168099017e 0x10da008c009000e 0x264016c56b0d96))))))) (q (q (q (q (q (q (w 0xce0048011000e 0x13e00480890ea1 0xc03f802f0e65 0x3bc1998ec0805f) (w 0x243c39a40538222 0x131c3a0807f00a6 0x13c2b58099005e 0x1c00480110066)) (q (w 0x36449540078e92 0x6ac6f287d88013 0x35408282b905f2 0x1b3c4bf401181de) (w 0xbe00383010e8e 0x6846a5808b0e1d 0xce3a8811d0e8e 0x1dfc2058449012d))) (q (q (w 0x115c62081cc809f 0xcc02780270e2a 0x72013c007005e 0xdc463401d88a2) (w 0x7427487450e46 0x1c2403a8027000e 0x1d0200ec7470ea2 0x1d1c00e870900a2)) (q (w 0x53c470401d8ea2 0x6940b681ed19f6 0x22cc391402f88a2 0x1f6425f802f0e8a) (w 0xbe180800700ea 0x3bc15b82f900b9 0x13a43a080a70e8a 0x9c03a802f000e)))) (q (q (q (w 0x2cda013c747003a 0x2e00e83010016 0x2cdc25f85310a81 0x2c415c82f90fb2) (w 0x114407780f50002 0x11440058741000e 0x1d1c013801d000e 0x6945f8400b8e12)) (q (w 0x1d1c01f8708803b 0x3ea005c0790016 0x9e001840b0262 0x1c8a005c00b0e11) (w 0x2c5208751008a 0x13a41a48b98805f 0x27fc3ec83cb000e 0x268a019c30100ea))) (q (q (w 0x3542e78445054e 0x2b400f80d708d2 0x13a428681bb132e 0x27fc3ec83cb097e) (w 0x1d418085ed12b6 0x2c01987450892 0x3544d3401f800e 0xcc3a2801f07fa)) (q (w 0x1d400387d9097e 0x1d4017855f0602 0x7c0e08740803f 0x11fc00b402f8016) (w 0x86454982f10926 0x1c8c0a8895910e6 0x376c003877d02d6 0x1d1200bc0750bda))))) (q (q (q (q (w 0x5e19380170082 0x1746c1821b1ce5 0x376c00384e911ba 0xce00183490bda) (w 0x360c181821b0ca5 0x1c274805d0686 0x2a4c1a485ed1bb6 0x5c019c0330156)) (q (w 0x2c00f802f00ea 0x8645498908802f 0x362c391815110e6 0x1c3be805f02d6) (w 0x1d42f68ddb0142 0x1d400b80330016 0xc50e802f003e 0x25fa00dc01b002f))) (q (q (w 0x1c3a187451972 0x29141828618803f 0x17b4056800709d2 0x5c00f402f9726) (w 0x4c439401f8016 0x360c183821b005e 0x1c274805d0686 0x157c00d801f00ea)) (q (w 0x2243c4401380ea 0x6c05782be8037 0x2962017c74304ee 0xce02c88c708fa) (w 0x291c1df889105a6 0x13a43cc889f00be 0xc0038075005e 0x2bc0498738806f)))) (q (q (q (w 0xefc44880330036 0xdc1a1805f148e 0x5c00384e9005e 0x2c00f80750026) (w 0x4e00b87428017 0x1d400588b30121 0x1d42af801f0026 0x93450c400b8e8e)) (q (w 0x2ac084832f0096 0xad417c82b901aa 0x1d3a009c0ef0396 0x258c003400b8016) (w 0x2722005c7470016 0x600c80010162 0x256c4ff8341166d 0xc0409987510bda))) (q (q (w 0x31043a840178016 0x1c0248457039a 0x52c00b87410e8a 0x5e384800b000e) (w 0x5c00cc0790e11 0x14dc6a4401b8e9e 0x1fc41808bf507fa 0x398403a8741003f)) (q (w 0x2c3a180250016 0x7ac2b68524804b 0x33541588d490a6e 0x10bc01c80df0602) (w 0x2c06f801e805f 0x704017401f80ea 0x4bc2e7402f8016 0x335c34084070316)))))) (q (q (q (q (q (w 0x2b44cb83670ca6 0x4c549874d0a1a 0x7c19380250156 0x1d400585ed1bb6) (w 0x2a43a8401f805e 0x2b8a017c42f09d2 0x1d40dc86531832 0x2b41b38b930e82)) (q (w 0x2c03a8e9d0bda 0x12c2dc810e8067 0xcc3a0874d196a 0xce012800b1cc2) (w 0x23243a685a7021d 0x3ac01985510aa6 0x180c03a802504ee 0xbc00f80470006))) (q (q (w 0x6c0058007003e 0x124629401b8e9e 0x7e00580070ea2 0x1a040048a710c71) (w 0x2a6c549800b009a 0x1d42f68ddb0156 0x7c00b8327004a 0x5e00c80098036)) (q (w 0x39400fcecf0015 0x1d3c00d8009002e 0xc01480da8013 0x6e21b8008802f) (w 0x9600389690011 0x1d32014c00304d9 0x242b5800b0086 0x74394402f8036)))) (q (q (q (w 0x30f464e80d50922 0x1c3c3a2878508b6 0x940148751005e 0x2c2178075000e) (w 0x2200ec0090ad6 0x6a00ec01d0232 0x30f200ec01d003e 0x1d438d850d0022)) (q (w 0x46005823d0ad6 0x1d41a1876f0015 0x6c2b580110e9a 0x1d142f1855116aa) (w 0x74004800712d2 0x260cc82b2800f 0x2e38a80050e41 0x1c3a38bcb0fa1))) (q (q (w 0x1d44107800704fe 0x2e003800a8023 0x6e0038011031d 0x18941cd81650a89) (w 0x80c0fd8a8b03ba 0x1f442988513064e 0x304c00d80070006 0x1c3a880110062)) (q (w 0x6e003827e8023 0x1c3a9401d8e9e 0x11dc12c8652803f 0x13d45cb8db2804b) (w 0x22ec53a83e9004a 0x5842a9850d1a0a 0x19d40b18ed6804b 0x2c9c012806107ca))))) (q (q (q (q (w 0x9600385530a1a 0x943a481df0e11 0x7403b80310022 0xa600380750aa6) (w 0xaa436683cb0fc9 0x275c682832d0c7a 0x1d4c0bb86f102aa 0x143465889e90e46)) (q (w 0x1c24003855306c2 0x4401480250e92 0x154c00e80770062 0x463a0800700ea) (w 0x1c063800700e5 0x4600e80110e82 0x33dc1138c3f1c85 0x443a7401d8006))) (q (q (w 0x1ed44338a068023 0x1040648035022e 0xf2012c00701de 0x2c012800d0002) (w 0x24ea000c007064e 0x2e0bc800f0256 0x1c24064886702e9 0x1da012c0ef006a)) (q (w 0x94018800d11ca 0x4429883270002 0x922000c0070006 0xae2014c0ef063e) (w 0x41c00581c911b6 0xc9c01a801f0052 0x2ac07785310a26 0x600180010022)))) (q (q (q (w 0x2394008c07704fd 0x14c40008031001a 0xaca000c003000e 0xad401d883f032a) (w 0x41c00581c90572 0x2e01480ef006a 0x82a000c0010e9d 0x4fc0e38141143a)) (q (w 0x4e40078107022a 0x54025806d00ce 0x34064856d0b46 0x7c000874d0006) (w 0x16da00ac7090e46 0x1d342b685a31912 0x32422b81a3003a 0x1d24384800d0092))) (q (q (w 0x1d4400a8001028a 0x7c006801b0092 0x760028746802b 0x12fc66782170875) (w 0xa606f856d04ce 0x6c00f80010e9a 0x563a78741002a 0x1c3e680250019)) (q (w 0x219c0368008804b 0x72c15c82b50e12 0x32004c0ef004a 0x1c28987cd0016) (w 0x400480130006 0xaca004c015064e 0x36035800f0076 0x243e882090f91))))))))) (q (q (q (q (q (w 0x10dc0038001002a 0xa423c874c8003 0x1d42af80190e82 0x7c00080050e8e) (w 0x65400640018e9e 0x72c15a82b9107e 0x2a004c0ef006a 0x4004851303ea)) (q (w 0x1c001801f0062 0x7c20b80f68003 0x1c8a000c4370002 0x11bc54f4009828a) (w 0x5cc2fe83590046 0x32441c839b0182 0x1f4043400b8006 0x2c1f983d7013a))) (q (q (w 0x3a005c27517c2 0x36034806300d6 0xfcc41c80c102e5 0x91403d809d06b2) (w 0x2f8400583211456 0xc0d98275001a 0x18c01580168017 0x47a006c00100d2)) (q (w 0x7140d3400f8192 0x2c006800f13be 0x3244758bf30de2 0x2dc38487230e9a) (w 0x1d440a28005064e 0x43a4801d0092 0x7c3a080070006 0x2e02a8708800b)))) (q (q (q (w 0x2fcc04a4005800a 0xad412682410de2 0x20fc0cb80210662 0x5d400b81070e4a) (w 0xc9c0c681810446 0x4ec2b280ab01de 0x363848001019a 0x3409080090ea1)) (q (w 0x7c002800b0e92 0x1d2409a8000800b 0x1600c80050013 0x1d02005cecf0001) (w 0x12006c74f005a 0x1c4a002c7450012 0x26003803116aa 0x5b439187671c19))) (q (q (w 0x115c6448d2d0002 0x7c00487090346 0x22140f34009800a 0x8445b1824d04ea) (w 0x12fc69881ab039e 0x18b41cd85d10bfe 0x3bc2d18a1b1c5a 0x62007c001175e)) (q (w 0x2c00d40098012 0x112426d80268017 0x2c00681010e8e 0x1400f80090e8a) (w 0x1d340ed874a8017 0xc00382a50382 0x345b8800e801b 0x2408085650036))))) (q (q (q (w 0x14005801f0156 0x25a43a7400d8002 0x163a28005001a 0x1d0c08881670965) (w 0x2c00f800100be 0x105c002c009000a 0x1f1c2b080108013 0xc0008005000e)) (q (w 0x2407b80070fa2 0x1c2409a87488007 0x258c0018001168a 0x1a743a340078006) (w 0x2600280071826 0xa003c0070e8d 0x26384800916aa 0x2403a8361119d))) (q (w 0x1d340028001000e 0x30ad6 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h28 h36 h44 h58 h59 h64 h79 h92 h94 h120 h122 h123 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1041 u92 92),(R u57 Z2067 57),(R u121 Z3150 121)⟩,⟨(R Z296 u69 69),(R u57 Z1242 57),Z2340,Z3521⟩,⟨Z565,Z1560,(R Z2482 u128 128),Z3915⟩,⟨Z883,(R u36 Z1825 36),(R (R Z2777 u53 53) u56 56),Z4056⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1106 85),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3252⟩,⟨Z406,(R u94 Z1331 94),Z2361,Z3612⟩,⟨Z613,(R Z1600 u79 79),Z2580,Z3939⟩,⟨Z928,(R u37 Z1907 37),(R (R Z2830 u53 53) u56 56),Z4116⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1167 85),(R Z2219 u123 123),Z3326⟩,⟨Z497,(R (R Z1470 u30 30) u157 157),Z2383,Z3746⟩,⟨(R u94 Z707 94),(R u36 Z1725 36),Z2626,(R (R Z3965 u15 15) u79 79)⟩,⟨(R Z962 u17 17),(R u37 Z1960 37),(R (R u120 Z2911 120) u128 128),Z4141⟩⟩,⟨⟨Z162,Z1213,(R Z2275 u100 100),Z3469⟩,⟨Z528,(R u94 Z1539 94),Z2425,Z3823⟩,⟨Z797,(R u36 Z1773 36),Z2662,Z4027⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z2000 101),(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R Z1011 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2080 57),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z345,(R Z1256 u17 17),Z2344,Z3545⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1574 u15 15),(R Z2487 u128 128),(R (R Z3919 u15 15) u79 79)⟩,⟨Z898,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u120 Z2793 120),Z4063⟩⟩,⟨⟨(R u65 Z71 65),Z1129,(R Z2167 u122 122),(R (R Z3259 u123 123) u128 128)⟩,⟨(R u65 Z434 65),Z1358,Z2367,Z3639⟩,⟨(R Z617 u92 92),Z1614,(R Z2589 u122 122),Z3945⟩,⟨(R Z934 u81 81),(R u37 Z1913 37),(R u120 Z2840 120),Z4123⟩⟩,⟨⟨Z139,(R u85 Z1171 85),Z2250,Z3372⟩,⟨Z501,(R u94 (R u85 Z1482 85) 94),Z2390,Z3756⟩,⟨(R u94 Z714 94),Z1729,(R Z2642 u123 123),(R (R Z3972 u15 15) u79 79)⟩,⟨Z970,(R u37 Z1971 37),(R u57 Z2926 57),Z4151⟩⟩,⟨⟨Z178,(R u120 Z1217 120),(R u37 Z2287 37),Z3475⟩,⟨(R Z537 u15 15),(R u94 Z1543 94),Z2435,Z3866⟩,⟨Z814,Z1785,Z2677,Z4035⟩,⟨(R (R Z1015 u28 28) u148 148),Z2026,(R (R (R Z3104 u92 92) u122 122) u128 128),(R (R Z1015 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2102 121),Z3211⟩,⟨Z373,(R u121 Z1274 121),Z2348,Z3550⟩,⟨Z596,(R Z1579 u15 15),(R u121 Z2516 121),Z3925⟩,⟨(R Z906 u17 17),(R u37 Z1879 37),Z2797,Z4070⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1140 21),Z2183,Z3317⟩,⟨Z455,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2371,Z3663⟩,⟨Z651,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2594,Z3952⟩,⟨Z943,(R u101 Z1936 101),Z2850,Z4130⟩⟩,⟨⟨(R u36 Z151 36),Z1188,Z2256,Z3427⟩,⟨Z506,(R u94 Z1527 94),(R Z2406 u15 15),Z3774⟩,⟨Z789,Z1756,Z2647,(R (R Z3979 u15 15) u79 79)⟩,⟨Z982,(R u101 Z1985 101),(R u121 Z2939 121),Z4166⟩⟩,⟨⟨(R Z189 u100 100),Z1222,Z2325,Z3495⟩,⟨Z546,(R u94 Z1547 94),Z2450,(R (R Z3897 u15 15) u79 79)⟩,⟨Z818,Z1811,(R u120 Z2686 120),Z4042⟩,⟨Z1027,Z2046,(R u57 Z3112 57),Z1027⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1082 21),Z2122,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z402,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2354,Z3606⟩,⟨Z604,Z1586,(R (R Z2562 u58 58) u178 178),Z3932⟩,⟨Z923,(R u101 Z1895 101),Z2823,Z4077⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1156 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3321⟩,⟨Z491,(R (R Z1391 u92 92) u123 123),Z2375,Z3670⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z1657 u92 92) u128 128),(R (R Z2615 u59 59) u179 179),Z3959⟩,⟨Z954,(R u101 Z1940 101),(R (R u120 Z2907 120) u128 128),Z4134⟩⟩,⟨⟨Z158,Z1196,Z2265,Z3445⟩,⟨Z516,(R u94 Z1533 94),Z2413,Z3816⟩,⟨Z793,(R (R Z1761 u97 97) u100 100),(R u36 Z2655 36),Z4019⟩,⟨Z989,(R u101 Z1995 101),(R u121 Z2943 121),Z989⟩⟩,⟨⟨(R Z272 u5 5),(R u120 Z1227 120),Z2333,Z3505⟩,⟨Z558,Z1553,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3907⟩,⟨Z822,(R u36 Z1819 36),Z2753,Z4049⟩,⟨(R Z1037 u92 92),(R u120 Z2053 120),(R u121 Z3137 121),(R Z1037 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1044 21),(R u57 Z2070 57),Z3158⟩,⟨(R Z297 u69 69),(R u57 Z1245 57),Z2341,Z3522⟩,⟨(R (R (R Z587 u10 10) u44 44) u140 140),Z1562,(R Z2484 u128 128),Z3916⟩,⟨Z894,(R u36 Z1830 36),(R u120 Z2790 120),Z4057⟩⟩,⟨⟨(R u65 Z68 65),(R u94 (R u85 Z1107 85) 94),Z2154,Z3253⟩,⟨(R u1 Z417 1),(R (R Z1338 u92 92) u122 122),Z2362,Z3613⟩,⟨(R Z614 u92 92),(R Z1603 u79 79),Z2583,(R (R Z3940 u15 15) u79 79)⟩,⟨Z929,(R u37 Z1908 37),(R u120 Z2837 120),Z4117⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1168 85),(R Z2220 u123 123),Z3327⟩,⟨Z498,(R u94 (R u85 Z1475 85) 94),Z2385,Z3749⟩,⟨(R u94 Z709 94),(R u36 Z1726 36),Z2627,(R (R Z3966 u15 15) u79 79)⟩,⟨Z967,(R u37 Z1961 37),(R u57 Z2923 57),Z4145⟩⟩,⟨⟨Z172,Z1214,Z2276,Z3470⟩,⟨Z532,(R u94 Z1540 94),(R Z2430 u79 79),Z3824⟩,⟨(R Z798 u15 15),(R u36 Z1774 36),(R u36 Z2663 36),Z4032⟩,⟨(R Z1012 u148 148),Z2011,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R Z1012 u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1060 85),(R u121 Z2093 121),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R Z352 u69 69) u79 79),(R u121 Z1265 121),Z2345,Z3546⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R Z1576 u15 15),Z2488,Z3922⟩,⟨Z899,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u120 Z2794 120),Z4064⟩⟩,⟨⟨Z87,(R u21 Z1130 21),(R Z2168 u122 122),(R (R Z3260 u123 123) u128 128)⟩,⟨(R u65 Z443 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2368,Z3641⟩,⟨(R (R Z640 u5 5) u15 15),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2591 u122 122),Z3946⟩,⟨Z936,(R u101 Z1932 101),(R u120 Z2841 120),Z4124⟩⟩,⟨⟨Z141,Z1180,Z2252,Z3375⟩,⟨Z502,(R u85 Z1487 85),Z2394,Z3765⟩,⟨Z719,Z1732,(R Z2644 u123 123),(R (R Z3973 u15 15) u79 79)⟩,⟨Z971,(R u37 Z1972 37),(R u57 Z2927 57),Z4152⟩⟩,⟨⟨Z179,(R u120 Z1218 120),(R u101 Z2304 101),Z3488⟩,⟨(R Z538 u15 15),(R u94 Z1544 94),Z2437,Z3868⟩,⟨Z815,(R Z1791 u33 33),(R u120 Z2678 120),Z4039⟩,⟨Z1016,(R u36 Z2029 36),Z3105,Z1016⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1076,(R u121 Z2106 121),Z3227⟩,⟨(R Z376 u136 136),(R u121 Z1277 121),Z2349,Z3551⟩,⟨Z598,Z1580,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3929⟩,⟨(R Z908 u17 17),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2798,Z4071⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1141 21),Z2188,Z3318⟩,⟨Z486,Z1384,Z2372,Z3665⟩,⟨Z663,(R u94 Z1635 94),Z2607,Z3953⟩,⟨Z944,(R u101 Z1937 101),(R Z2858 u117 117),Z4131⟩⟩,⟨⟨Z155,Z1190,Z2259,Z3428⟩,⟨Z507,(R u94 Z1529 94),(R Z2408 u15 15),Z3810⟩,⟨Z790,Z1757,Z2649,(R (R Z3980 u15 15) u79 79)⟩,⟨(R Z983 u81 81),(R u101 Z1986 101),(R u121 Z2940 121),Z4167⟩⟩,⟨⟨(R Z190 u100 100),(R u120 Z1223 120),Z2329,Z3496⟩,⟨Z547,(R u94 Z1548 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3901⟩,⟨Z819,(R (R Z1812 u97 97) u100 100),Z2688,Z4043⟩,⟨Z1031,(R u120 Z2047 120),(R u57 Z3117 57),Z1031⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1083 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z403,(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),Z2356,Z3608⟩,⟨Z606,Z1588,(R (R Z2563 u58 58) u178 178),Z3933⟩,⟨Z924,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2824,Z4078⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1157 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3322⟩,⟨Z492,(R (R Z1392 u92 92) u123 123),Z2379,Z3690⟩,⟨Z671,Z1712,(R (R Z2616 u59 59) u179 179),Z3960⟩,⟨Z956,Z1957,(R u120 Z2908 120),Z4138⟩⟩,⟨⟨(R u36 Z159 36),Z1199,Z2268,Z3446⟩,⟨Z520,(R u94 Z1536 94),Z2414,Z3817⟩,⟨Z794,Z1765,Z2656,Z4024⟩,⟨Z990,(R u101 Z1996 101),(R u121 Z2944 121),Z990⟩⟩,⟨⟨Z284,(R u120 Z1228 120),Z2335,Z3506⟩,⟨(R Z559 u79 79),Z1554,Z2468,Z3908⟩,⟨Z823,(R u36 Z1821 36),Z2770,Z4050⟩,⟨Z1038,(R u120 Z2057 120),(R u121 Z3138 121),Z1038⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1046 21),(R u57 Z2074 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z298 u69 69),(R u57 Z1248 57),Z2342,Z3524⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1566,(R Z2485 u128 128),Z3917⟩,⟨Z896,(R u36 Z1831 36),(R u120 Z2791 120),Z4058⟩⟩,⟨⟨(R u65 Z69 65),(R u94 (R u85 Z1110 85) 94),(R Z2164 u122 122),Z3257⟩,⟨(R u1 Z420 1),Z1341,Z2365,Z3632⟩,⟨(R Z615 u92 92),(R Z1605 u79 79),Z2586,Z3943⟩,⟨(R Z930 u81 81),(R u37 Z1910 37),(R u120 Z2838 120),Z4121⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1169 85),(R Z2221 u123 123),Z3328⟩,⟨Z499,(R u94 (R u85 Z1478 85) 94),Z2387,Z3752⟩,⟨(R u94 Z711 94),(R u36 Z1727 36),Z2639,(R (R Z3970 u15 15) u79 79)⟩,⟨Z968,(R u37 Z1969 37),(R u57 Z2924 57),Z4146⟩⟩,⟨⟨Z173,(R u120 Z1215 120),(R u37 Z2278 37),Z3472⟩,⟨(R Z533 u15 15),(R u94 Z1541 94),(R Z2432 u79 79),Z3825⟩,⟨(R Z799 u15 15),(R u36 Z1775 36),(R u36 Z2667 36),Z4033⟩,⟨(R (R Z1013 u28 28) u148 148),(R u36 Z2016 36),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R (R Z1013 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1062 85),(R u121 Z2096 121),(R u94 Z3204 94)⟩,⟨Z353,(R u121 Z1268 121),Z2346,Z3547⟩,⟨Z592,(R Z1577 u15 15),(R u57 Z2490 57),Z3923⟩,⟨Z901,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u120 Z2795 120),Z4068⟩⟩,⟨⟨Z88,(R u21 Z1131 21),(R Z2169 u122 122),(R (R Z3262 u123 123) u128 128)⟩,⟨(R u65 Z447 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2369,Z3644⟩,⟨(R (R Z642 u5 5) u15 15),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2592 u122 122),Z3950⟩,⟨Z941,(R u101 Z1933 101),(R u120 Z2842 120),Z4125⟩⟩,⟨⟨Z149,Z1182,Z2253,Z3424⟩,⟨Z504,(R u85 Z1488 85),Z2399,Z3769⟩,⟨Z777,(R Z1737 u33 33),(R Z2645 u123 123),(R (R Z3974 u15 15) u79 79)⟩,⟨Z972,(R u37 Z1974 37),(R u57 Z2928 57),Z4153⟩⟩,⟨⟨Z181,Z1219,(R u101 Z2311 101),Z3489⟩,⟨Z541,(R u94 Z1545 94),Z2439,Z3895⟩,⟨Z816,Z1808,(R u120 Z2680 120),Z4040⟩,⟨Z1018,(R Z2035 u56 56),(R u57 Z3106 57),Z1018⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1077 21),(R u121 Z2109 121),Z3231⟩,⟨Z400,(R u121 Z1280 121),Z2351,Z3557⟩,⟨Z600,Z1583,Z2541,Z3930⟩,⟨Z920,(R u101 Z1889 101),(R Z2804 u117 117),Z4072⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1142 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3319⟩,⟨Z488,(R (R Z1389 u92 92) u123 123),Z2373,Z3666⟩,⟨(R (R Z665 u69 69) u79 79),Z1640,Z2610,Z3954⟩,⟨Z945,(R u101 Z1938 101),(R u120 Z2895 120),Z4132⟩⟩,⟨⟨(R u36 Z156 36),Z1193,Z2261,Z3430⟩,⟨Z512,(R u94 Z1530 94),Z2409,Z3811⟩,⟨Z791,Z1758,(R u36 Z2650 36),Z4017⟩,⟨(R Z985 u81 81),(R u101 Z1987 101),(R u121 Z2941 121),(R Z985 u81 81)⟩⟩,⟨⟨(R Z191 u100 100),(R u120 Z1224 120),Z2330,Z3500⟩,⟨Z548,(R u94 Z1550 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3902⟩,⟨Z820,(R (R Z1813 u97 97) u100 100),(R u120 Z2691 120),Z4047⟩,⟨Z1034,(R u120 Z2051 120),(R u57 Z3118 57),Z1034⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1103 85),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z404,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2358,Z3610⟩,⟨Z609,Z1592,(R (R Z2565 u58 58) u178 178),Z3937⟩,⟨Z925,Z1905,Z2826,Z4114⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1158 85),Z2205,Z3323⟩,⟨Z495,(R Z1393 u123 123),Z2380,Z3742⟩,⟨(R (R (R Z692 u10 10) u30 30) u142 142),(R u36 Z1723 36),(R (R Z2618 u59 59) u179 179),(R (R Z3963 u15 15) u79 79)⟩,⟨(R Z957 u17 17),Z1958,(R (R u120 Z2909 120) u128 128),Z4139⟩⟩,⟨⟨(R u36 Z160 36),(R Z1205 u56 56),(R Z2273 u100 100),Z3447⟩,⟨Z521,(R u94 Z1537 94),Z2416,Z3820⟩,⟨Z795,(R u36 Z1770 36),(R u36 Z2657 36),Z4025⟩,⟨Z992,(R u101 Z1997 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z992⟩⟩,⟨⟨Z287,Z1235,Z2336,Z3517⟩,⟨(R Z560 u79 79),Z1557,Z2476,Z3910⟩,⟨(R Z824 u79 79),(R u36 Z1822 36),Z2771,Z4054⟩,⟨(R Z1039 u92 92),(R Z2059 u100 100),(R u121 Z3143 121),(R Z1039 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1050 21),(R u57 Z2076 57),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z336,(R u57 Z1251 57),Z2343,Z3525⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1571,(R Z2486 u128 128),Z3918⟩,⟨Z897,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u120 Z2792 120),Z4062⟩⟩,⟨⟨(R u65 Z70 65),(R u94 (R u85 Z1111 85) 94),(R Z2166 u122 122),(R (R Z3258 u123 123) u128 128)⟩,⟨(R (R Z429 u10 10) u137 137),Z1355,Z2366,Z3635⟩,⟨(R Z616 u92 92),Z1606,(R Z2588 u122 122),Z3944⟩,⟨(R Z932 u81 81),(R u37 Z1911 37),(R u120 Z2839 120),Z4122⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1170 85),(R Z2222 u123 123),Z3352⟩,⟨Z500,(R u94 (R u85 Z1481 85) 94),Z2388,Z3755⟩,⟨(R u94 Z713 94),(R u36 Z1728 36),(R Z2641 u123 123),(R (R Z3971 u15 15) u79 79)⟩,⟨Z969,(R u37 Z1970 37),(R u57 Z2925 57),Z4147⟩⟩,⟨⟨Z175,Z1216,(R u37 Z2284 37),Z3473⟩,⟨(R Z534 u15 15),(R u94 Z1542 94),(R Z2434 u79 79),Z3854⟩,⟨(R Z801 u15 15),Z1782,(R u120 Z2674 120),Z4034⟩,⟨(R (R Z1014 u28 28) u148 148),(R u36 Z2022 36),(R (R (R Z3102 u92 92) u122 122) u123 123),(R (R Z1014 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1066 85),(R u121 Z2100 121),(R (R Z3205 u122 122) u128 128)⟩,⟨Z372,(R u121 Z1271 121),Z2347,Z3548⟩,⟨Z595,(R Z1578 u15 15),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3924⟩,⟨Z903,(R u37 Z1873 37),Z2796,Z4069⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1133 21),Z2170,(R Z3263 u123 123)⟩,⟨(R u65 Z449 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2370,Z3661⟩,⟨(R (R Z644 u5 5) u15 15),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2593 u122 122),Z3951⟩,⟨Z942,(R u101 Z1934 101),Z2849,Z4126⟩⟩,⟨⟨(R u36 Z150 36),Z1187,Z2255,Z3425⟩,⟨Z505,(R u85 Z1493 85),(R Z2404 u15 15),Z3773⟩,⟨Z788,Z1755,(R Z2646 u123 123),(R (R Z3978 u15 15) u79 79)⟩,⟨Z980,(R Z1983 u167 167),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4165⟩⟩,⟨⟨Z184,(R u120 Z1221 120),(R u101 Z2317 101),Z3491⟩,⟨Z542,(R u94 Z1546 94),Z2444,Z3896⟩,⟨Z817,Z1809,(R u120 Z2684 120),Z4041⟩,⟨Z1019,(R u120 Z2045 120),(R u57 Z3111 57),Z1019⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1080 21),Z2117,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z401,Z1288,Z2353,Z3560⟩,⟨Z602,Z1584,Z2560,Z3931⟩,⟨Z922,(R u101 Z1891 101),Z2806,Z4076⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1144 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3320⟩,⟨Z489,(R (R Z1390 u92 92) u123 123),Z2374,Z3668⟩,⟨(R (R Z668 u69 69) u79 79),(R u94 Z1646 94),Z2613,Z3958⟩,⟨Z946,(R u101 Z1939 101),(R (R u120 Z2906 120) u128 128),Z4133⟩⟩,⟨⟨(R u36 Z157 36),Z1194,Z2262,Z3441⟩,⟨Z515,(R u94 Z1532 94),Z2411,Z3813⟩,⟨Z792,(R (R Z1760 u97 97) u100 100),Z2651,Z4018⟩,⟨(R Z988 u81 81),(R u101 Z1988 101),(R u121 Z2942 121),(R Z988 u81 81)⟩⟩,⟨⟨(R Z270 u5 5),(R u120 Z1226 120),Z2332,Z3501⟩,⟨Z554,(R u94 Z1551 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3903⟩,⟨Z821,(R (R Z1814 u97 97) u100 100),(R Z2697 u100 100),Z4048⟩,⟨(R Z1036 u92 92),Z2052,(R u121 Z3132 121),(R Z1036 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u94 (R u85 Z1104 85) 94),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R Z3237 u59 59) u191 191)⟩,⟨Z405,(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),Z2359,Z3611⟩,⟨(R Z612 u92 92),Z1597,(R (R Z2567 u58 58) u178 178),Z3938⟩,⟨Z927,(R u37 Z1906 37),(R (R Z2829 u53 53) u56 56),Z4115⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1166 85),(R Z2217 u123 123),Z3325⟩,⟨Z496,Z1447,Z2382,Z3743⟩,⟨(R u94 Z700 94),(R u36 Z1724 36),(R (R Z2619 u59 59) u179 179),(R (R Z3964 u15 15) u79 79)⟩,⟨(R Z959 u17 17),(R u37 Z1959 37),(R (R u120 Z2910 120) u128 128),Z4140⟩⟩,⟨⟨(R u36 Z161 36),(R Z1206 u56 56),(R Z2274 u100 100),Z3449⟩,⟨Z522,(R u94 Z1538 94),Z2420,Z3821⟩,⟨Z796,(R u36 Z1771 36),(R u36 Z2661 36),Z4026⟩,⟨Z995,(R u101 Z1998 101),Z3052,Z995⟩⟩,⟨⟨Z288,(R u57 Z1239 57),Z2339,Z3519⟩,⟨(R Z564 u79 79),Z1558,Z2479,Z3911⟩,⟨(R Z827 u79 79),(R u36 Z1824 36),(R (R Z2776 u53 53) u56 56),Z4055⟩,⟨(R Z1040 u92 92),Z2064,(R u121 Z3144 121),(R Z1040 u92 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
