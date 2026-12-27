import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3342685) (lf 155655) (lf 155655)) (lf 11342766217) (lf 125908377182341) (lf 61029808136231)) (node (node (lf 112711552868493) (lf 125353990062096) (lf 112711552868493) (lf 112711552868493)) (lf 11879702697) (lf 7449731143) (lf 130857723101360)) (node (node (lf 14429642899) (lf 15771959336) (lf 14429642899) (lf 14429642899)) (lf 106115288703145) (lf 136904298930391) (lf 1720444884832075838)) (node (node (lf 417827) (lf 123159530176596) (lf 417827) (lf 417827)) (lf 69823350956079) (lf 53332690001999) (lf 3244331))) (node (node (node (lf 303109) (lf 3391845) (lf 303109) (lf 303109)) (lf 1053944579064430754) (lf 1035945575865442498) (lf 2039977)) (node (node (lf 927837190414786694) (lf 125354795368476) (lf 927837190414786694) (lf 927837190414786694)) (lf 3691421747) (lf 6510223377) (lf 1859763)) (node (node (lf 1270064574820999186) (lf 138550545711156) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 12685107355) (lf 14967070931) (lf 3260675)) (node (node (lf 88255274414894044026257412) (lf 125359358771296) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 17114325179) (lf 140202699612375) (lf 3473719))) (node (node (node (lf 4765048839) (lf 3244399) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 1695949) (lf 13429788191944845393964)) (node (node (lf 417811) (lf 1335363) (lf 417811) (lf 417811)) (lf 4094074917) (lf 14698586323) (lf 136905708208312)) (node (node (lf 121506572230797) (lf 13087801408) (lf 121506572230797) (lf 121506572230797)) (lf 68723839311901) (lf 68725987057693) (lf 3227925)) (node (node (lf 56628540153895) (lf 138553901154406) (lf 56628540153895) (lf 56628540153895)) (lf 1441187618913386528) (lf 1585320401457250336) (lf 3227973))) (node (node (node (lf 9740061023700435124228) (lf 3506557) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819226767) (lf 7315628109) (lf 17114718439)) (node (node (lf 1243039680132513810) (lf 2031779) (lf 1243039680132513810) (lf 1243039680132513810)) (lf 101717107859607) (lf 52232641372183) (lf 1711436586065690716)) (node (node (lf 14966841495) (lf 15033983072) (lf 14966841495) (lf 14966841495)) (lf 139101174472877) (lf 139103322218701) (lf 3178789)) (node (lf 127005875298439) (lf 1614019) (lf 8634112179769926238370) (lf 3342673)))) (node (node (node (node (lf 1335429) (lf 3342687) (lf 1335429) (lf 1335429)) (lf 11879653513) (lf 5839118407) (lf 1612349146650951718)) (node (node (lf 112711552966797) (lf 138548129792016) (lf 112711552966797) (lf 112711552966797)) (lf 106114751766697) (lf 16040730831) (lf 811091)) (node (node (lf 14429905047) (lf 100067638165556) (lf 14429905047) (lf 14429905047)) (lf 16711622837) (lf 15101272277) (lf 140203773386943)) (node (node (lf 1466531) (lf 15772319828) (lf 1466531) (lf 1466531)) (lf 11732696719070832541742) (lf 69825364418639) (lf 3178801))) (node (node (node (lf 11074084997) (lf 3539301) (lf 11074084997) (lf 11074084997)) (lf 7315267629) (lf 4765294601) (lf 909419)) (node (node (lf 82209907429036952849055752) (lf 16644276252) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3691405331) (lf 14027448465) (lf 16712130791)) (node (node (lf 102814874558611) (lf 13087719478) (lf 102814874558611) (lf 102814874558611)) (lf 1548349) (lf 1810525) (lf 3350935)) (node (node (lf 125906229469349) (lf 16644833376) (lf 125906229469349) (lf 125906229469349)) (lf 17114325167) (lf 14967038159) (lf 3391803))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (lf 4228259887) (lf 1695939) (lf 16980484301)) (node (node (lf 14161207443) (lf 14362001443) (lf 14161207443) (lf 14161207443)) (lf 103366442524850) (lf 14698569875) (lf 8389615675)) (node (node (lf 120956816408716) (lf 125357211287616) (lf 120956816408716) (lf 120956816408716)) (lf 68723570745373) (lf 68725718491165) (lf 3211543)) (node (node (lf 56628540137479) (lf 16912449643) (lf 56628540137479) (lf 56628540137479)) (lf 106115557171377) (lf 123710025179345) (lf 3408201))) (node (node (node (lf 9731907717) (lf 3408255) (lf 9731907717) (lf 9731907717)) (lf 1450033) (lf 15906513101) (lf 17114718383)) (node (node (lf 1252030384766599174) (lf 17046986878) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 9076626847213796245654) (lf 1540282755446259734) (lf 1711436585126035516)) (node (node (lf 122058542629014) (lf 15436636262) (lf 122058542629014) (lf 122058542629014)) (lf 139100905971869) (lf 121510330736797) (lf 3211559)) (node (lf 8486322021408760414342) (lf 1613893) (lf 1603340847750594628) (lf 3473749)))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 1597575) (lf 1597575)) (lf 483373) (lf 6912794631) (lf 16711999717)) (node (node (lf 9731956871) (lf 98966515908636) (lf 9731956871) (lf 9731956871)) (lf 12953460909) (lf 13893165199) (lf 2056439)) (node (node (lf 14564139145) (lf 116560312827956) (lf 14564139145) (lf 14564139145)) (lf 9150449853405433594024) (lf 6376104027) (lf 1148555359906676926)) (node (node (lf 55528357437477) (lf 123159664394326) (lf 55528357437477) (lf 55528357437477)) (lf 106115691372719) (lf 140202833862875) (lf 3391797))) (node (node (node (lf 13221798021) (lf 3457383) (lf 13221798021) (lf 13221798021)) (lf 12685025453) (lf 1477224662940811272) (lf 1958123)) (node (node (lf 792713258540826760) (lf 11275624488) (lf 792713258540826760) (lf 792713258540826760)) (lf 12148170899) (lf 15101206673) (lf 17114783959)) (node (node (lf 14698373275) (lf 125356540198966) (lf 14698373275) (lf 14698373275)) (lf 33539064504349) (lf 68725718605909) (lf 3514795)) (node (node (lf 125906229436549) (lf 15301697636) (lf 125906229436549) (lf 125906229436549)) (lf 35738356260897) (lf 1843297) (lf 3350935))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (lf 7449600047) (lf 1925339) (lf 130307497500845)) (node (node (lf 5704491027) (lf 15301640227) (lf 5704491027) (lf 5704491027)) (lf 1499191) (lf 1531274456545771588) (lf 16980599003)) (node (node (lf 10403111055) (lf 16644571200) (lf 10403111055) (lf 10403111055)) (lf 139101174472891) (lf 139103322218715) (lf 3326231)) (node (node (lf 96218610196615) (lf 16913465468) (lf 96218610196615) (lf 96218610196615)) (lf 106115624304816) (lf 123709958095064) (lf 3539273))) (node (node (node (lf 756683911430455428) (lf 3539327) (lf 756683911430455428) (lf 756683911430455428)) (lf 35737416605737) (lf 15906611405) (lf 140203773255855)) (node (node (lf 14429642899) (lf 11274838056) (lf 14429642899) (lf 14429642899)) (lf 101717107974313) (lf 8191327264458147414166) (lf 139105000063196)) (node (node (lf 53328528777233) (lf 1925315) (lf 53328528777233) (lf 53328528777233)) (lf 9298023808194401697948) (lf 8265136760400524181660) (lf 3375401)) (node (lf 26940786663433) (lf 5704818693) (lf 15906676963) (lf 3408215)))) (node (node (node (node (lf 1089541) (lf 3228003) (lf 1089541) (lf 1089541)) (lf 1925293) (lf 127008023109831) (lf 16711999657)) (node (node (lf 113811198713999) (lf 13087506460) (lf 113811198713999) (lf 113811198713999)) (lf 11879653521) (lf 1712209) (lf 2056419)) (node (node (lf 118759605059720) (lf 126455917625396) (lf 118759605059720) (lf 118759605059720)) (lf 4228341787) (lf 14967087323) (lf 3187075)) (node (node (lf 55528894341157) (lf 15772336214) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117039) (lf 15101321431) (lf 3522869))) (node (node (node (lf 2617319431) (lf 3244397) (lf 2617319431) (lf 2617319431)) (lf 11611185293) (lf 647245) (lf 68726792429645)) (node (node (lf 936845489248239752) (lf 12215148598) (lf 936845489248239752) (lf 936845489248239752)) (lf 6863008549520194945170) (lf 5704933395) (lf 16577650871)) (node (node (lf 6241394717) (lf 16644489270) (lf 6241394717) (lf 6241394717)) (lf 35738221977629) (lf 68725987057749) (lf 3408145)) (node (node (lf 1368103) (lf 139653278580836) (lf 1368103) (lf 1368103)) (lf 1441187619047702576) (lf 53332555735073) (lf 3473729))) (node (node (node (lf 2751537159) (lf 3391869) (lf 2751537159) (lf 2751537159)) (lf 16040468655) (lf 6241787981) (lf 69826438291503)) (node (node (lf 5704687645) (lf 1925155) (lf 5704687645) (lf 5704687645)) (lf 1396149973036711958) (lf 120960574963908) (lf 16846119099)) (node (node (lf 14966546575) (lf 14228676692) (lf 14966546575) (lf 14966546575)) (lf 106115557138605) (lf 139103053766813) (lf 3391773)) (node (lf 127004935774343) (lf 565315) (lf 1859683) (lf 3293515))) (node (node (node (lf 95117487743109) (lf 100065222246416) (lf 95117487743109) (lf 95117487743109)) (lf 11215841098488869093392) (lf 5436465223) (lf 1958065)) (node (node (lf 12282159239) (lf 123156577386536) (lf 12282159239) (lf 12282159239)) (lf 136902151184567) (lf 9076798001593970114710) (lf 139104060407996)) (node (node (lf 1297089471455658000) (lf 16913031292) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 35738356244535) (lf 9298167940976408625308) (lf 3506473)) (node (lf 1333091880732508168) (lf 97926681115943859833552900) (lf 15369543845) (lf 3539287))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211615) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879653541) (lf 954875284410613892) (lf 1612349146651181126)) (node (node (lf 95118293049477) (lf 126453501706256) (lf 95118293049477) (lf 95118293049477)) (lf 106114751783057) (lf 7449862223) (lf 1007715)) (node (node (lf 118209782145171) (lf 16644374568) (lf 118209782145171) (lf 118209782145171)) (lf 12953526453) (lf 15101272279) (lf 1720444884831944766)) (node (node (lf 811043) (lf 125358553464916) (lf 811043) (lf 811043)) (lf 69823216705591) (lf 69825498701911) (lf 3260715))) (node (node (node (lf 565253) (lf 3424613) (lf 565253) (lf 565253)) (lf 1417261) (lf 963883583311200390) (lf 136354878750888)) (node (node (lf 26940249612297) (lf 126454307012636) (lf 26940249612297) (lf 26940249612297)) (lf 3959857203) (lf 12396644407632502292496) (lf 1728691)) (node (node (lf 10537361555) (lf 139650057355316) (lf 10537361555) (lf 10537361555)) (lf 12819325107) (lf 14967070875) (lf 3293443)) (node (node (lf 99517413531813) (lf 126458870415456) (lf 99517413531813) (lf 99517413531813)) (lf 12819292335) (lf 14967070935) (lf 3506487))) (node (node (node (lf 9597689991) (lf 3285391) (lf 9597689991) (lf 9597689991)) (lf 8707709976289488437388) (lf 1679555) (lf 16980484325)) (node (node (lf 679955) (lf 1597603) (lf 679955) (lf 679955)) (lf 1387141674136125476) (lf 14295916691) (lf 2056315)) (node (node (lf 121508719730843) (lf 116561118134336) (lf 121508719730843) (lf 121508719730843)) (lf 33538661785629) (lf 68725718556749) (lf 3293461)) (node (node (lf 56627600613383) (lf 139653412798566) (lf 56627600613383) (lf 56627600613383)) (lf 106115691421881) (lf 1585320401323032608) (lf 3211591))) (node (node (node (lf 9731907719) (lf 3539325) (lf 9731907719) (lf 9731907719)) (lf 16040583343) (lf 100344827939109294114897932) (lf 16040911055)) (node (node (lf 1237015) (lf 16912449571) (lf 1237015) (lf 1237015)) (lf 7010591510958326464662) (lf 1540282755446358086) (lf 1711436586065690684)) (node (node (lf 14966841487) (lf 15301640259) (lf 14966841487) (lf 14966841487)) (lf 139101174472861) (lf 123709890863261) (lf 3227941)) (node (lf 6715398561535624495238) (lf 1630403) (lf 1876069) (lf 3375445)))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (lf 12416524425) (lf 6912860231) (lf 16040911047)) (node (node (lf 918828891648401540) (lf 10469269532) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318390276241) (lf 14027448463) (lf 811059)) (node (node (lf 12416376969) (lf 105565196386356) (lf 12416376969) (lf 12416376969)) (lf 12953526441) (lf 16711885013) (lf 1148555360443678942)) (node (node (lf 1859747) (lf 16644735060) (lf 1859747) (lf 1859747)) (lf 106115691405495) (lf 12913288357932669026382) (lf 3244337))) (node (node (node (lf 13221568645) (lf 3359079) (lf 13221568645) (lf 13221568645)) (lf 7315234853) (lf 5436399625) (lf 876643)) (node (node (lf 114908697059465) (lf 138548935098396) (lf 114908697059465) (lf 114908697059465)) (lf 92484965266054652776169490) (lf 15101206733) (lf 16712130775)) (node (node (lf 120407060603027) (lf 116560447045686) (lf 120407060603027) (lf 120407060603027)) (lf 35738222026805) (lf 53332555817045) (lf 3416479)) (node (node (lf 99517413499013) (lf 138553498501216) (lf 99517413499013) (lf 99517413499013)) (lf 9371810785588751548590) (lf 17114587351) (lf 3178813))) (node (node (node (lf 11208351879) (lf 3359091) (lf 11208351879) (lf 11208351879)) (lf 7449485359) (lf 1794255) (lf 16980484269)) (node (node (lf 14161240211) (lf 14362632278) (lf 14161240211) (lf 14161240211)) (lf 101167217918116) (lf 8043744303020015894674) (lf 8523833435)) (node (node (lf 120958896808090) (lf 126456722931776) (lf 120958896808090) (lf 120958896808090)) (lf 95509714830349899919622172) (lf 105180088500219139439820828) (lf 3227927)) (node (node (lf 88859811084653856798556166) (lf 16913358972) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 869299194305118384) (lf 123709890961617) (lf 3424585))) (node (node (node (lf 92918464454789) (lf 3441023) (lf 92918464454789) (lf 92918464454789)) (lf 35737416622121) (lf 14832738501) (lf 16040714415)) (node (node (lf 1252047976952643590) (lf 98967321215016) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 9076653869361651826838) (lf 135804653084887) (lf 139105067180253)) (node (node (lf 122058542629006) (lf 876611) (lf 122058542629006) (lf 122058542629006)) (lf 139100905906333) (lf 139103053717661) (lf 3227943)) (node (lf 1384489) (lf 5704884293) (lf 1603340847750594596) (lf 3490133)))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (lf 10994736881380318609442) (lf 56630687948871) (lf 15504023721)) (node (node (lf 96216999387271) (lf 100066027552796) (lf 96216999387271) (lf 96216999387271)) (lf 11879686289) (lf 16040845519) (lf 2023651)) (node (node (lf 12349259912) (lf 117659824472116) (lf 12349259912) (lf 12349259912)) (lf 4228358203) (lf 6241869851) (lf 1148553160883421374)) (node (node (lf 29139809902597) (lf 125358687682646) (lf 29139809902597) (lf 29139809902597)) (lf 12953575607) (lf 15101321435) (lf 3424565))) (node (node (node (lf 882795696314450053) (lf 3506535) (lf 882795696314450053) (lf 882795696314450053)) (lf 11879686285) (lf 180324605132808) (lf 1925347)) (node (node (lf 936828446616682632) (lf 12080021539) (lf 936828446616682632) (lf 936828446616682632)) (lf 12550856883) (lf 1728595) (lf 17114783927)) (node (node (lf 981886983818403986) (lf 126456051843126) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570860085) (lf 51133398294557) (lf 3547567)) (node (node (lf 6641602578041397330052) (lf 15772450916) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356162593) (lf 53332690051153) (lf 3375425))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (lf 11879702695) (lf 1053962173398220994) (lf 139104127393965)) (node (node (lf 5704687635) (lf 15302156388) (lf 5704687635) (lf 5704687635)) (lf 34638307680279) (lf 990910679573217476) (lf 16980598971)) (node (node (lf 12819062935) (lf 138551351017536) (lf 12819062935) (lf 12819062935)) (lf 103916399665309) (lf 123709890977949) (lf 3244315)) (node (node (lf 127005338443943) (lf 17047683198) (lf 127005338443943) (lf 127005338443943)) (lf 106115624272048) (lf 123709958095056) (lf 3162443))) (node (node (node (lf 1155085) (lf 10939924496) (lf 1155085) (lf 1155085)) (lf 26941055115281) (lf 14832738445) (lf 9372022478413690945710)) (node (node (lf 1237127) (lf 13087604776) (lf 1237127) (lf 1237127)) (lf 12416639157) (lf 9076798002144061571222) (lf 139105000063164)) (node (node (lf 53330676293661) (lf 2031683) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808194401632412) (lf 9298167940976811344028) (lf 3408169)) (node (lf 1333091880732508196) (lf 6778560517) (lf 15369789637) (lf 3424599)))) (node (node (node (node (lf 73733) (lf 3309923) (lf 73733) (lf 73733)) (lf 1433763) (lf 118211393151111) (lf 2040037)) (node (node (lf 11745222791) (lf 116558702215196) (lf 11745222791) (lf 11745222791)) (lf 12953460881) (lf 6510223439) (lf 2056403)) (node (node (lf 14497022088) (lf 12080472116) (lf 14497022088) (lf 14497022088)) (lf 94905178124558541550665754) (lf 14832853203) (lf 3195139)) (node (node (lf 55528894275589) (lf 16644751446) (lf 55528894275589) (lf 55528894275589)) (lf 17114341567) (lf 140202833862863) (lf 3359031))) (node (node (node (lf 4764803079) (lf 3309933) (lf 4764803079) (lf 4764803079)) (lf 15906218149) (lf 745549) (lf 68726792429613)) (node (node (lf 1204243) (lf 12885426211) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 6107619411) (lf 16712130777)) (node (node (lf 4093878285) (lf 138550679928886) (lf 4093878285) (lf 4093878285)) (lf 68723839311925) (lf 53332555767837) (lf 3457297)) (node (node (lf 30239724216359) (lf 15435915366) (lf 30239724216359) (lf 30239724216359)) (lf 1441187619047702560) (lf 1585320401457348688) (lf 3506497))) (node (node (node (lf 22541129293829) (lf 3416479) (lf 22541129293829) (lf 22541129293829)) (lf 12819226791) (lf 7315529805) (lf 69826438094895)) (node (node (lf 5704687621) (lf 1335403) (lf 5704687621) (lf 5704687621)) (lf 1396146124410372118) (lf 120960776315076) (lf 9372081034554964132026)) (node (node (lf 14966841499) (lf 14362001475) (lf 14966841499) (lf 14966841499)) (lf 106115557138589) (lf 123709890928845) (lf 3211553)) (node (lf 100617059360903) (lf 581699) (lf 6913040483) (lf 3342667))) (node (node (node (lf 112709673787525) (lf 13087408144) (lf 112709673787525) (lf 112709673787525)) (lf 11215908654132681342992) (lf 6376005711) (lf 1941713)) (node (node (lf 14429642887) (lf 125355600674856) (lf 14429642887) (lf 14429642887)) (lf 12416639145) (lf 123709622509781) (lf 2089087)) (node (node (lf 1335331) (lf 17046683715) (lf 1335331) (lf 1335331)) (lf 69823350956091) (lf 1826911) (lf 3522857)) (node (lf 1333091880732491784) (lf 125908377247941) (lf 130307497435301) (lf 3391835))))) (node (node (node (node (node (lf 1106053) (lf 3293535) (lf 1106053) (lf 1106053)) (lf 12416524453) (lf 1026932878448541828) (lf 1612349146651181094)) (node (node (lf 112710479093893) (lf 15771762704) (lf 112710479093893) (lf 112710479093893)) (lf 12953460911) (lf 14027448519) (lf 1007699)) (node (node (lf 12282159239) (lf 138549740404776) (lf 12282159239) (lf 12282159239)) (lf 136902151184565) (lf 16711885015) (lf 1720444884026638398)) (node (node (lf 1351843) (lf 126458065109076) (lf 1351843) (lf 1351843)) (lf 69823216672815) (lf 69825498701903) (lf 3309867))) (node (node (node (lf 4630814725) (lf 3457381) (lf 4630814725) (lf 4630814725)) (lf 3288703013) (lf 1035941177349128326) (lf 1925227)) (node (node (lf 82208726765350394861289480) (lf 10469859356) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 3557187603) (lf 15101206735) (lf 1126035161941164210)) (node (node (lf 12550643867) (lf 105565330604086) (lf 12550643867) (lf 12550643867)) (lf 12819325083) (lf 14698569883) (lf 3318163)) (node (node (lf 95119098552453) (lf 15033262176) (lf 95119098552453) (lf 95119098552453)) (lf 140200551833775) (lf 17114587355) (lf 3522871))) (node (node (node (lf 10134560903) (lf 3309935) (lf 10134560903) (lf 10134560903)) (lf 1433647) (lf 1794253) (lf 15906676941)) (node (node (lf 1812127763) (lf 14227767331) (lf 1812127763) (lf 1812127763)) (lf 103916265447589) (lf 14698602707) (lf 8523849851)) (node (node (lf 121508719730829) (lf 117660629778496) (lf 121508719730829) (lf 121508719730829)) (lf 68723570810925) (lf 51132995575837) (lf 3326229)) (node (node (lf 30239724199943) (lf 2031723) (lf 30239724199943) (lf 30239724199943)) (lf 106115691421873) (lf 123710025212121) (lf 3342663))) (node (node (node (lf 92918464454791) (lf 3359103) (lf 92918464454791) (lf 92918464454791)) (lf 16040452239) (lf 14027432133) (lf 16040911023)) (node (node (lf 47832446984211) (lf 16912769148) (lf 47832446984211) (lf 47832446984211)) (lf 9076653869361651925158) (lf 1540282755446358038) (lf 1711436586065559612)) (node (node (lf 104463940632718) (lf 15302418532) (lf 104463940632718) (lf 104463940632718)) (lf 103915996946589) (lf 139103322218653) (lf 3309861)) (node (lf 8486322024707362447522) (lf 1728707) (lf 59930162520101) (lf 3391829)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (lf 6789194545579406164104) (lf 6912925767) (lf 9076870067985174806694)) (node (node (lf 918828892453707908) (lf 10940022812) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879686313) (lf 14966972615) (lf 679987)) (node (node (lf 14563860617) (lf 12080144436) (lf 14563860617) (lf 14563860617)) (lf 16711688377) (lf 16711950553) (lf 1148555360443678910)) (node (node (lf 1351717) (lf 138552693194836) (lf 1351717) (lf 1351717)) (lf 12953575611) (lf 12913288357382577635406) (lf 3227955))) (node (node (node (lf 11074117765) (lf 3408231) (lf 11074117765) (lf 11074117765)) (lf 7315365933) (lf 5436383241) (lf 1007723)) (node (node (lf 114908697043081) (lf 139648446742556) (lf 114908697043081) (lf 114908697043081)) (lf 12282405043) (lf 123709085556881) (lf 16712130743)) (node (node (lf 12550627475) (lf 117659958689846) (lf 12550627475) (lf 12550627475)) (lf 35738222026781) (lf 68725987057755) (lf 3449251)) (node (node (lf 125906229502117) (lf 139653010145376) (lf 125906229502117) (lf 125906229502117)) (lf 1581121) (lf 17114587343) (lf 3326269))) (node (node (node (lf 13355835527) (lf 3391859) (lf 13355835527) (lf 13355835527)) (lf 4228243495) (lf 1925327) (lf 15906480301)) (node (node (lf 945853788618670227) (lf 15033172003) (lf 945853788618670227) (lf 945853788618670227)) (lf 103366241173668) (lf 1744981) (lf 8523833403)) (node (node (lf 990895282651873420) (lf 12885778496) (lf 990895282651873420) (lf 990895282651873420)) (lf 106115557187765) (lf 105181121531399715726917660) (lf 3277079)) (node (node (lf 88859811120685952352403462) (lf 17046683755) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 869299194305118384) (lf 1013431976714764496) (lf 3457353))) (node (node (node (lf 11342520453) (lf 3473791) (lf 11342520453) (lf 11342520453)) (lf 26941189333009) (lf 15906480325) (lf 140203773452463)) (node (node (lf 1237139) (lf 100066832859176) (lf 1237139) (lf 1237139)) (lf 9076653868811560468630) (lf 122609976533143) (lf 139105067049149)) (node (node (lf 122058542596238) (lf 1925187) (lf 122058542596238) (lf 122058542596238)) (lf 7084401006900703232156) (lf 139103053652125) (lf 3309863)) (node (lf 26940786663461) (lf 6778626117) (lf 1603336999258325028) (lf 3539285)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (lf 1433773) (lf 56630687883271) (lf 2040039)) (node (node (lf 11745239183) (lf 105563585773596) (lf 11745239183) (lf 11745239183)) (lf 106114751733905) (lf 14966972559) (lf 2023635)) (node (node (lf 14496743560) (lf 123157382692916) (lf 14496743560) (lf 14496743560)) (lf 4094124083) (lf 8255168603) (lf 9408965512754617893054)) (node (node (lf 55528894308389) (lf 126458199326806) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117047) (lf 123710025162959) (lf 3473717))) (node (node (node (lf 1105927) (lf 3539303) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 180325276237832) (lf 2056427)) (node (node (lf 936845489248256140) (lf 12080930868) (lf 936845489248256140) (lf 936845489248256140)) (lf 12282388627) (lf 5839167571) (lf 16577781975)) (node (node (lf 1286173) (lf 12214689846) (lf 1286173) (lf 1286173)) (lf 68723570860061) (lf 68725718605853) (lf 3383707)) (node (node (lf 8412490009117514285188) (lf 16644866148) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738221944865) (lf 53332690051105) (lf 3408193))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819243183) (lf 1679437) (lf 1957999)) (node (node (lf 3557007365) (lf 15435874339) (lf 3557007365) (lf 3557007365)) (lf 34638307581975) (lf 120960776315090) (lf 17114816731)) (node (node (lf 14966546583) (lf 139650862661696) (lf 14966546583) (lf 14966546583)) (lf 139100906021045) (lf 139103053766869) (lf 3293467)) (node (node (lf 100616656707719) (lf 139654889193596) (lf 100616656707719) (lf 100616656707719)) (lf 106115490054320) (lf 123709958062288) (lf 3195211))) (node (node (node (lf 42333143965709) (lf 92368640737296) (lf 42333143965709) (lf 42333143965709)) (lf 35737416605713) (lf 8707854109071898083468) (lf 1958125)) (node (node (lf 1499287) (lf 116559507521576) (lf 1499287) (lf 1499287)) (lf 136901614297269) (lf 9076770979996205891734) (lf 139104999932092)) (node (node (lf 53330676293649) (lf 2031811) (lf 53330676293649) (lf 53330676293649)) (lf 9298023808193998979228) (lf 9298167940976811278492) (lf 3424553)) (node (lf 10920688686960707141640) (lf 55531042086981) (lf 15369789605) (lf 3473751)))) (node (node (node (node (lf 2483101701) (lf 3342691) (lf 2483101701) (lf 2483101701)) (lf 1532079) (lf 127007486173319) (lf 1876137)) (node (node (lf 13892706439) (lf 117658213859356) (lf 13892706439) (lf 13892706439)) (lf 7084346957107568115856) (lf 6510223437) (lf 2056371)) (node (node (lf 1269787) (lf 15772057652) (lf 1269787) (lf 1269787)) (lf 12819341499) (lf 16846135515) (lf 3227907)) (node (node (lf 88253503491431971867082756) (lf 138552827412566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12819325111) (lf 15101321423) (lf 3408183))) (node (node (node (lf 2617434119) (lf 3342701) (lf 2617434119) (lf 2617434119)) (lf 12684992653) (lf 745551) (lf 13429788191944845590572)) (node (node (lf 188435) (lf 12886237248) (lf 188435) (lf 188435)) (lf 4094074931) (lf 5839151123) (lf 16712130745)) (node (node (lf 85837127663781805736280076) (lf 139650191573046) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35738221912093) (lf 68725987057741) (lf 3522833)) (node (node (lf 56628003282983) (lf 15772467302) (lf 56628003282983) (lf 56628003282983)) (lf 11806208975238779502624) (lf 12986944728738600452128) (lf 3522881))) (node (node (node (lf 2751537157) (lf 3441021) (lf 2751537157) (lf 2751537157)) (lf 11745419407) (lf 6241755205) (lf 13503516619794991923246)) (node (node (lf 1243022086335774724) (lf 1925283) (lf 1243022086335774724) (lf 1243022086335774724)) (lf 1396149973036613654) (lf 1761367) (lf 2072701)) (node (node (lf 12819030159) (lf 14362894422) (lf 12819030159) (lf 12819030159)) (lf 139101174472885) (lf 139103322218709) (lf 3244321)) (node (lf 127005875364007) (lf 680003) (lf 106993846205060452603936802) (lf 3391821))) (node (node (node (lf 95118293082253) (lf 116557896908816) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783081) (lf 7449747535) (lf 1941681)) (node (node (lf 14429905047) (lf 126455112319016) (lf 14429905047) (lf 14429905047)) (lf 136901614297257) (lf 136903762043093) (lf 69826438225983)) (node (node (lf 303139) (lf 17047249022) (lf 303139) (lf 303139)) (lf 35738356211759) (lf 53332690034775) (lf 3162411)) (node (lf 97318121824393) (lf 117111747289221) (lf 1062975421309026468) (lf 3490139))))) (node (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (lf 11342749833) (lf 1630279) (lf 1612345298024710182)) (node (node (lf 112711552835717) (lf 16644177936) (lf 112711552835717) (lf 112711552835717)) (lf 11879702673) (lf 14966989007) (lf 1007667)) (node (node (lf 14429642887) (lf 139649252048936) (lf 14429642887) (lf 14429642887)) (lf 12416622761) (lf 136904298930389) (lf 14093884496544365527102)) (node (node (lf 1368227) (lf 14227955796) (lf 1368227) (lf 1368227)) (lf 11732696719620923932718) (lf 69825364451415) (lf 3326251))) (node (node (node (lf 9463472261) (lf 3506533) (lf 9463472261) (lf 9463472261)) (lf 4094042157) (lf 5436399685) (lf 893035)) (node (node (lf 82209907429036952849072136) (lf 15771861020) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3959873587) (lf 123709085573265) (lf 17114800375)) (node (node (lf 14698127515) (lf 12214362166) (lf 14698127515) (lf 14698127515)) (lf 9224227824150620029082) (lf 9224371956933029675162) (lf 3326211)) (node (node (lf 99517145063557) (lf 15772418144) (lf 99517145063557) (lf 99517145063557)) (lf 17114325175) (lf 140202699579599) (lf 3359035))) (node (node (node (lf 11208302727) (lf 3342703) (lf 11208302727) (lf 11208302727)) (lf 3288719399) (lf 1925325) (lf 15906676909)) (node (node (lf 12013723795) (lf 14228414548) (lf 12013723795) (lf 12013723795)) (lf 846777897163571364) (lf 14430134419) (lf 8389615707)) (node (node (lf 103364630364300) (lf 123158187999296) (lf 103364630364300) (lf 103364630364300)) (lf 68723570810909) (lf 68725718556701) (lf 3162391)) (node (node (lf 56628540203047) (lf 2031851) (lf 56628540203047) (lf 56628540203047)) (lf 106115691389105) (lf 123710025212113) (lf 3375433))) (node (node (node (lf 11342520455) (lf 3383707) (lf 11342520455) (lf 11342520455)) (lf 8781505959783715618958) (lf 14832771277) (lf 17114718415)) (node (node (lf 47832446984199) (lf 17046683683) (lf 47832446984199) (lf 47832446984199)) (lf 9076653869361651925142) (lf 1540278906820018198) (lf 14020088513050138345532)) (node (node (lf 122056126677134) (lf 15435874371) (lf 122056126677134) (lf 122056126677134)) (lf 139100905971885) (lf 139103053717709) (lf 3326245)) (node (lf 8486285992611741450374) (lf 1859779) (lf 59930162274341) (lf 3424597)))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (lf 385069) (lf 5839052807) (lf 1892581)) (node (node (lf 1171471) (lf 92369446043676) (lf 1171471) (lf 1171471)) (lf 106114751766673) (lf 16040714439) (lf 1666398938913718322)) (node (node (lf 14564139159) (lf 13087703092) (lf 14564139159) (lf 14564139159)) (lf 16711622825) (lf 1117015867454570708) (lf 1148555360443547838)) (node (node (lf 29140078370853) (lf 139652204838996) (lf 29140078370853) (lf 29140078370853)) (lf 140200686117051) (lf 123710025195735) (lf 3375413))) (node (node (node (lf 13221601413) (lf 3424615) (lf 13221601413) (lf 13221601413)) (lf 11879686309) (lf 180325276237892) (lf 1941739)) (node (node (lf 114910844559501) (lf 11274616867) (lf 114910844559501) (lf 114910844559501)) (lf 12550840499) (lf 14027432081) (lf 17114783975)) (node (node (lf 14698111123) (lf 123157516910646) (lf 14698111123) (lf 14698111123)) (lf 68723839311931) (lf 53332555816989) (lf 3482023)) (node (node (lf 125905692565637) (lf 126459138850916) (lf 125905692565637) (lf 125905692565637)) (lf 35738356260913) (lf 9371954918371161194702) (lf 3277119))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (lf 7449468967) (lf 1794243) (lf 139104127590573)) (node (node (lf 3557007379) (lf 15033720928) (lf 3557007379) (lf 3557007379)) (lf 103366442524836) (lf 6241820741) (lf 17114833147)) (node (node (lf 120958896808076) (lf 15772155968) (lf 120958896808076) (lf 120958896808076)) (lf 106115557187741) (lf 123709890978005) (lf 3293463)) (node (node (lf 100617059377319) (lf 17047576702) (lf 100617059377319) (lf 100617059377319)) (lf 106115624304824) (lf 1013431976714764496) (lf 3490121))) (node (node (node (lf 11342585993) (lf 3506559) (lf 11342585993) (lf 11342585993)) (lf 35737416622097) (lf 13758931085) (lf 131407143362735)) (node (node (lf 12282159251) (lf 105564391079976) (lf 12282159251) (lf 12282159251)) (lf 106115288719541) (lf 9076798002144061571270) (lf 139104127525053)) (node (node (lf 35736342732817) (lf 1597547) (lf 35736342732817) (lf 35736342732817)) (lf 9298023808194401697964) (lf 9298167940976811344076) (lf 3326247)) (node (lf 22542605918217) (lf 6778691653) (lf 1603340847750348836) (lf 3359063)))) (node (node (node (node (lf 873787397950718084) (lf 3539297) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532077) (lf 98531217821735768159698950) (lf 1892521)) (node (node (lf 13892722831) (lf 10469531676) (lf 13892722831) (lf 13892722831)) (lf 12953460905) (lf 8781650092566125265038) (lf 2023603)) (node (node (lf 14497022102) (lf 125356405981236) (lf 14497022102) (lf 14497022102)) (lf 4228341811) (lf 104576584825608357357961242) (lf 3162371)) (node (node (lf 55528088969221) (lf 14362173526) (lf 55528088969221) (lf 55528088969221)) (lf 12953575599) (lf 140202833862871) (lf 3506485))) (node (node (node (lf 1543577607) (lf 3178861) (lf 1543577607) (lf 1543577607)) (lf 12684992677) (lf 180325276221448) (lf 1941613)) (node (node (lf 936845489248256136) (lf 12214255651) (lf 936845489248256136) (lf 936845489248256136)) (lf 12550824083) (lf 6107603027) (lf 16577781943)) (node (node (lf 4093878299) (lf 15772074038) (lf 4093878299) (lf 4093878299)) (lf 35738221977645) (lf 53332555767885) (lf 3211529)) (node (node (lf 8412526037914533249156) (lf 138553766936676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 11806208975238779502624) (lf 53332689952801) (lf 3440961))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (lf 11879702671) (lf 5436448837) (lf 69826438291535)) (node (node (lf 5704491013) (lf 15436374118) (lf 5704491013) (lf 5704491013)) (lf 1396149973036711974) (lf 118761551708356) (lf 17114816699)) (node (node (lf 12819062927) (lf 14227767363) (lf 12819062927) (lf 12819062927)) (lf 139100906021021) (lf 121510733455517) (lf 3326235)) (node (lf 127005875314855) (lf 1597507) (lf 123709823844560) (lf 3244363))) (node (node (node (lf 86321394720901) (lf 98965710602256) (lf 86321394720901) (lf 86321394720901)) (lf 35737416572945) (lf 1695823) (lf 16040960177)) (node (node (lf 1761431) (lf 117659019165736) (lf 1761431) (lf 1761431)) (lf 12953526455) (lf 9076798002144061472918) (lf 1139548160517701820)) (node (node (lf 1297071879269613584) (lf 16912449603) (lf 1297071879269613584) (lf 1297071879269613584)) (lf 1564735) (lf 9298154428528259072156) (lf 3457321)) (node (lf 1333088032240467976) (lf 55531042021381) (lf 15906676901) (lf 3490135)))) (node (node (node (node (lf 4630585349) (lf 3375461) (lf 4630585349) (lf 4630585349)) (lf 1925295) (lf 127008023044231) (lf 16711983273)) (node (node (lf 13892968591) (lf 123155772080156) (lf 13892968591) (lf 13892968591)) (lf 1466419) (lf 5436448785) (lf 1859795)) (node (node (lf 1270046982634954770) (lf 16644472884) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 12685107379) (lf 14832853147) (lf 3252619)) (node (node (lf 88255274378863047984037892) (lf 139652339056726) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866551) (lf 17114603743) (lf 3424567))) (node (node (node (lf 4764917767) (lf 3211631) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 12175328519692063703106) (lf 13429720636300764741676)) (node (node (lf 221203) (lf 548899) (lf 221203) (lf 221203)) (lf 3557187621) (lf 14430150867) (lf 16711884985)) (node (node (lf 103914386186381) (lf 12885450816) (lf 103914386186381) (lf 103914386186381)) (lf 68723839311917) (lf 53332555702301) (lf 3178773)) (node (node (lf 30239321546759) (lf 16644882534) (lf 30239321546759) (lf 30239321546759)) (lf 1441187619047604256) (lf 1585320401457348640) (lf 3547567))) (node (node (node (lf 2751602697) (lf 3473789) (lf 2751602697) (lf 2751602697)) (lf 16040452263) (lf 7315497029) (lf 13503584176538449985582)) (node (node (lf 1243039678521819140) (lf 2031651) (lf 1243039678521819140) (lf 1243039678521819140)) (lf 11437260579116744491030) (lf 47834326425623) (lf 68727732019293)) (node (node (lf 14966513807) (lf 15033172035) (lf 14966513807) (lf 14966513807)) (lf 106115557073053) (lf 123709890928797) (lf 3293473)) (node (lf 127005338427527) (lf 811075) (lf 15504023779) (lf 3178833))) (node (node (node (lf 112710479126669) (lf 117657408552976) (lf 112710479126669) (lf 112710479126669)) (lf 97318524493969) (lf 6375989319) (lf 1712305)) (node (node (lf 12282159251) (lf 11275165736) (lf 12282159251) (lf 12282159251)) (lf 16711622839) (lf 14564384981) (lf 1720444884832075870)) (node (node (lf 319523) (lf 117661971955796) (lf 319523) (lf 319523)) (lf 69823350956087) (lf 69825498701915) (lf 3195179)) (node (lf 11879653543) (lf 125907840311429) (lf 1892455) (lf 3178845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x138a4ebc40d09c5 0x22a24ecc4130b02 0x1a5c17549db8ad6 0x214440742e385c6) (w 0x6ac1b282ce85d7 0x277e15682e693bb 0x1c0a4f0c1a7059d 0x12d427249e38d8a)) (q (w 0x8dc11c814693cb 0x1b8434284d093cf 0xe3c1cc822093d3 0x27ae3428702871f) (w 0x16740b68051092d 0x208212cc25504b2 0x11bc04549ed90b6 0x27c618182c893df))) (q (q (w 0x169c27749f386b6 0x219c3f749f58d62 0x13a44fcc7c713ef 0xb6a4fdc40d0866) (w 0x20c43d186070d16 0x1fd43fb872f0e62 0x1cbe20681c109d2 0x21624fec8670f35)) (q (w 0x280640689ff90b6 0x28162df8a038dc2 0xb5a503c6390a7a 0x67c10983850376) (w 0x1c6438f87610f02 0x282600187170e3a 0x282e34a869b0e15 0xb62506c4c109a9)))) (q (q (q (w 0x1e8c507c7030d0e 0x1fdc396873110d6 0x9dc4814a118fe6 0x284e0318067110e) (w 0x28562ce859308a5 0x135250bc68d09c9 0x286e3788a198d36 0xeaa50ec6cf0de1)) (q (w 0x13ca50fc2b7056a 0x288e07b8a218d62 0x215c512c86710c9 0x28a60918146944f) (w 0x28ae07680f3002d 0x13c6278869509ed 0x13de15a82b30265 0x28b64a8830f11dd))) (q (q (w 0x28be4908a1d1245 0x28c64908643122d 0x28ce1c683970441 0x1d6251ac5db0c05) (w 0x1bd251bc80d10b6 0x219c3f14a398d9e 0x216c3da4a3b8fde 0x28b23acc759147b)) (q (w 0x21543ea4a3f861a 0x28fc18589029483 0x219c4054a2d945a 0x1704521c865147f) (w 0x1cd4425868e948b 0xc1c18489029097 0x1e4e4288792948f 0x292641888490fe9))))) (q (q (q (q (w 0xb8a525c9fd0f1d 0x1a242f64a4d874e 0x1acc1d382e6949f 0x294e42d87e494a3) (w 0x138c51fca3f0fdd 0x204e40a881294ab 0x29662e08a578f76 0xb9a52dca3d0f21)) (q (w 0x21443f34a5d8d72 0x297e34286fe8fcf 0x247a530c73110dd 0x291e52388eb061e) (w 0x1c0a531c6cf0de5 0x76402a4a6586fe 0x299e43387b283b3 0x1eca534c74901d1))) (q (q (w 0x1a5c1644a6b93fa 0x29be144822094db 0xb5a538c29707a9 0x190c37c4a738f36) (w 0x1c96392874e94eb 0x1f623a7c69d0de5 0x84c21f8785100e 0x29e635586c094ef)) (q (w 0xb2253dc6ad0d81 0x68c1674a7d8562 0x2a061cd83d294ff 0x1e1a541c3290de9) (w 0x13523c3c2130e52 0x1acc1734a85897e 0x2a264f584e2950f 0x1bd2545c68b0bd9)))) (q (q (q (w 0x16ac5114a8d86d2 0x1d2e427874a9447 0x1d42547c56b09a9 0x8bc11047518e52) (w 0x2a4e42d87909523 0x25d64708975002d 0x2a5617d830f1271 0x15b454bc6490df1)) (q (w 0x209442487e89533 0x2a761b482c89537 0x88254fc1cf05c5 0x299c432439f873e) (w 0xf02533c3bf10cb 0x20543f54aa194b6 0x2a9631b86f89547 0x20aa553c59909e1))) (q (q (w 0x2aae40f8aa990ce 0xba2556c6cb0e05 0x181a557c6950d46 0x1b442934ab19556) (w 0x2ad62b085cc9567 0x1b023c2c7850425 0x167c2ea4ab78d4e 0x2aee28f85d09573)) (q (w 0x2af6264812b0a4d 0x139255fc29707a5 0x25745154ac193d6 0xba2515c0f71196) (w 0x61c0c488b90d72 0x2a761568a9c9587 0x24f407c80ef002d 0xd8c1ea4ac592fa)))))) (q (q (q (q (q (w 0x2b2653583ba958f 0x21723c9c79310b9 0x1e4c3724acb90a2 0x2b3e2a086e4959b) (w 0x1b9416b89fd10ad 0x2422568c6c506fe 0x24aa569c2ff0612 0xdfc16b4ad585fe)) (q (w 0x2b663d983ba95af 0x2b6e1bf8ac905ad 0xeec51eca3d10b1 0x1e4442d877295bb) (w 0x1dd442887b68f23 0x2b8629185ae95bf 0x2b8e0b68165091a 0x1504572cacd0585))) (q (q (w 0x5cc56d4ae7868e 0x290441f4ae98672 0x2bb632e8aeb887e 0x1fdc5444aef8702) (w 0x1e8c396873110d6 0xdfc2c182d70f3e 0x2a2642887f28e63 0x2bce2718af190d6)) (q (w 0x1cc4343868d14ca 0x21443e547318b06 0x10d457ac80f0f97 0x1c2a57cc5c115ef) (w 0x21443cf4afb8d9e 0x1c0c16b879f90d6 0x2bfe427871c95fb 0x882580c0030f02)))) (q (q (q (w 0x21443ba4b0386ce 0x2c1e29484d8960b 0x1f5a581c3551605 0x2bfe21f800315fe) (w 0x1b92501ca030b75 0x1b92584c72b10b2 0x2c362e18b0b9402 0x17aa587c2a10585)) (q (w 0xab41654b118d06 0x2c562c184e29627 0x2c5e3f2885b0f91 0x2c6609385590a4d) (w 0x88258dc2a105ad 0x17b21abc35706d6 0x290c3814b1d832a 0x59c19283aa963f))) (q (q (w 0x27f43e34b2182da 0x1c9e39487269647 0x17a2394c2b10199 0x1f9441084d10d12) (w 0x8dc11048218e56 0x277c16582c9073a 0x204c2dd4b25855a 0x27dc42b4b2790de)) (q (w 0x2cae40a87f69653 0x6540f94b2d8f46 0x2cc61598220965f 0x16fc37283b113c5) (w 0x1cb4405885710d6 0x138c3f787f30e6a 0xec629c86c5096a 0x2c6a08fc0bf023d))))) (q (q (q (q (w 0x1b14372472d86fe 0x280650085c28fe7 0xeea599c38b079d 0x2cde2df8b3594ae) (w 0x134252aca550b7d 0xfbc4a44b398d1a 0x2cf625a84e29677 0xeea59fcadd0dc9)) (q (w 0x2c2c2df4b4194b6 0x2d1651f85be9687 0x8825a3c3a70e19 0x2cb416d4b498dae) (w 0x2d3640a87ce9697 0x7e421a8b4f8ef2 0x2d4e2d184f296a3 0xf541e9835f1465))) (q (q (w 0x2d5e1f784d096ab 0xa5acc7e710b9 0x29ca38ec71f0e3a 0x94c1e6471f8e6a) (w 0x94c1e8473584b6 0x4940b44a7384b6 0x2d7607182dc96b7 0x211a5afc3ef122d)) (q (w 0xfbc4984b618f0e 0x2d9622f86e096c7 0x61c0ee8b3105cd 0x2d9e15682c69663) (w 0x1dea175c2eb0ee9 0x1ccc3d247758e66 0x536092814c8ef7 0x84a399c7330f31)))) (q (q (q (w 0xbd458947999602 0x2c0657a85c28f4b 0xb5a3c0c7810425 0x1a0c2f44b698d16) (w 0x1f5e3eb843e96d7 0x8825b6c34d0441 0x1b925b7c36506a6 0x1f9442c84d10d0a)) (q (w 0x2bd4217472b8e56 0x49c29347e58b86 0x1f2242cc6d50b4a 0x27b43b94b7193da) (w 0x2dd611b82c896e7 0x53a3e6c8490f99 0xbd44ef4b7780ee 0x2dee343870296f3))) (q (q (w 0xa5bec53709a1 0x1dda38bc7190e2e 0x14ec2df47199092 0x2dfe5a584e68eef) (w 0x13a21d8c5830761 0x18d45a44b8181c6 0x1b542d287149693 0x160c5a28b149707)) (q (w 0x2e16367870c968b 0x224a5c3c4b51629 0xd8c5394b898a76 0x19741bd8b6094e7) (w 0x2d8637f870304a2 0x13525c5c2a105b5 0x202c2df4b8d8a52 0x1b141bf8b3e971f))))))) (q (q (q (q (q (q (w 0x2e4e0ca81f69723 0x52a564cac91635 0x1f405a4b958246 0x2e6634386e4972f) (w 0x2e6e2748a3f0b81 0x136a5cec2930169 0x160c4834b9f8802 0x48c0664ba191ee)) (q (w 0x2e961d087149747 0xefc5d3ca570b85 0x205441385ee9753 0x2eb607a81129757) (w 0x1dc25d7c0690165 0x1e6e3cd8bb190ce 0xb6a5d9c1270295 0x15c21a4bb581c6))) (q (q (w 0x2d065a082c2976f 0x16ea5dcc4bf09e5 0x29044014bbb893a 0x2eba520c58d087e) (w 0xc841b74bbd80ee 0x2f060a48231177f 0x2825d2c6d71749 0x9dc1e04bc384ba)) (q (w 0x2f1e1a38894978b 0xb7e16f8b2d09cd 0xdca596c35916d9 0x3242654b6d846e) (w 0xdc410b83748193 0xefc53582dc86e3 0x2d3e5a7843286eb 0x173a5e4c3e909b5)))) (q (q (q (w 0x2d642684bcb890a 0x135a5e6c3ef0dd2 0x219c40f4bcf897e 0xbfc07a82e697a3) (w 0x2f5634585ea97a7 0x2f5e30186830e0d 0x18cc4b880c90d49 0x180a064c63508a2)) (q (w 0x2cb24b8c4e70d12 0x2f661e983cf0506 0x2f6e37985f7058d 0x174a5eec50114f1) (w 0x8bc1634bdf8a52 0x8be11a86f30d3a 0xf4a5f0c28507a5 0x25405b4be38536))) (q (q (w 0x2f9e428886a97cb 0x278a5f4c5070d81 0x1f40a74a6194c2 0xf4c11883ce97d7) (w 0x2c5e58b843697db 0x1b8c565cacb1045 0x7d63ba81f497df 0x13ba5f8c2ad0591)) (q (w 0x2cb25f9c4c50b1e 0x20ca5fac35d1396 0xd7c1104bf7902a 0x167c387434f869e) (w 0x2fee1f485fc97f3 0xf525fec2910441 0x29242734bff8522 0x181c5fb87ce9803))))) (q (q (q (q (w 0x14c1744bf78866 0x2dc42194c0380a2 0x195c32c8a7696e3 0x301e3448606980b) (w 0x79a604c9f90865 0x1a8c55782e704b6 0x303602381189817 0x303e08d80290595)) (q (w 0x1a2c40a88330c0d 0xe441a74c118fee 0x2cca609c3d307aa 0xa441428221069e) (w 0x304416f4b339826 0xd645ff42df89ce 0x208e428882297ff 0x6443738acb0bd5))) (q (q (w 0x2a6c2f44c118c76 0x305631b86f29827 0x17525f3cbe7105d 0x24c260bc4990af6) (w 0x247450a4c198c36 0xa445194a15921e 0x20c260dc3cf07aa 0x12942ea48319092)) (q (w 0x307e2cc85d4983b 0x17521a4c3491821 0x175a608c4a50b2a 0x154c2e84c218ac6) (w 0x20aa612c58f1847 0x101c306482b9762 0x1fae5d587ea9763 0x2eae2f78acb0dcd)))) (q (q (q (w 0x2db2412c8491049 0x2db616582c9063a 0x2cb4519825307a5 0xa3c5194c2786b2) (w 0x99a614c3cf07aa 0x28cc1418c2b812a 0x30a41ac8b2d184e 0x1bd434e82c8984f)) (q (w 0x30be2688529185b 0x63434e8c150bdd 0x2ff2618c2cf0592 0xf3c1ea838b0722) (w 0x30ce0ee82e497fb 0x2ee261ac125064d 0xa41674c3789f6 0x30ee092814a9873))) (q (q (w 0x272a61ec6430de5 0x12d44ca4c3f8de6 0x2f443f74c41930a 0xfbc27385ed0fdf) (w 0x2a425e8c5db081a 0xb3c1578a9184aa 0x10d2621c3d50592 0x2f823e7c8150f9e)) (q (w 0x19843854c45871e 0x1c9e3938002988f 0xb7a624c05f086d 0x2540b64c4b881a) (w 0xe7e1d2839e989b 0xb2a627c21d06e5 0x19543864c518362 0x97c1724c5386ee)))))) (q (q (q (q (q (w 0x1b3c1d2870d18ab 0x96c1744c578d66 0x88462cc2ad13be 0x181262dc6910da6) (w 0x2dd41654c5d8bb6 0x317e2cb8a2096eb 0xef43dec7bf0f79 0xb8c12e816c98c3)) (q (w 0xe7c4ef4c638746 0x319e25880b898cb 0x181a634c02d029d 0x2c92635c40d0bb6) (w 0x9dc4434b2598b2 0x31963598c6498db 0x315e1568c571605 0x1fda637cb490e19))) (q (q (w 0x12c05847f794c2 0x28cc1e94a61808e 0x31ce02782e498e3 0x1352417c851105d) (w 0xe445f048518aba 0xd841a8822117c3 0x31de2bd85d098eb 0x31e61b083510441)) (q (w 0x135a63dc9f90869 0x1a5408d8c7d8056 0x320607a811698ff 0x1c023f5c7eb09a1) (w 0x19a45a44c838d8a 0x1c3a642c7130e1e 0x3d45284c8786ee 0x1a642fe4c89855a)))) (q (q (q (w 0xe843874c8b8de2 0x1bca646cb490442 0xb24621869d0c5e 0x1c4a621c35d079e) (w 0x26da388c7110d22 0x8e40da471387de 0xbc4f74c8f805a 0x2f0e0258bc293df)) (q (w 0x7a2647c185191d 0x61c0f241e9830e 0xae60c482b883cb 0x19ca36dc6350db5) (w 0xf8c21046738c62 0x10961f184248843 0x108a2f0c3e70bc1 0xf94265442387c6))) (q (q (w 0x100e1f084028997 0x78a202c3e10809 0x61c0f341e3830e 0x6d60c281b483cf) (w 0x6da0d9c1850365 0x1ab45bc41b7830a 0x32261798c8896f3 0x2a42648c4ff179d)) (q (w 0x189c3204a91830a 0x18fe313863e8c83 0x73231ec6270c79 0x5fc0e541cd82fe) (w 0xaae0c082aa8397 0x105a1fcc3d907f1 0x5f40ce441787b6 0x197e314865e833b))))) (q (q (q (q (w 0x177232ec6290cb9 0x5f40cf45dd8c56 0x6860be81a0833f 0x2fc2562c8e91589) (w 0x1ab45e94bf185ea 0x8be1b3822e97a7 0x302a598c6b71661 0x18a46024c0b8d2a)) (q (w 0x95e12b8258980b 0xa12cc17d1411 0x1c6c00147238e46 0xe39080028e37) (w 0x84a390c77d0425 0x1e0c109477d8efe 0xaae3c682aa8427 0xc6a3bfc7a70635))) (q (q (w 0x1f4c21f431b8f52 0x1e363ea843e8f07 0x10fa3d3c7d9087d 0x1f74231443f8fb6) (w 0x1ea63fd851688c7 0x177228bc7fd0a2d 0x20742ee47d39032 0x177640d85dc8fab)) (q (w 0x1dfa347c84d0d1d 0x216c18d477f90ce 0x118e42d84628637 0x1a3a3d4c85b0f51) (w 0x212439d468f90b6 0x145e40a85168e77 0x1d1a39ec7bf0e79 0x214c390474790a6)))) (q (q (q (w 0x1e0e42987828e43 0x1df238dc8550e35 0x21543c6477d90aa 0x1d0642787408f1b) (w 0x1daa3b1c84f0ec5 0x213c3e0476b909e 0xaae42782aa8f7f 0xa3e0c84f0fa5)) (q (w 0x210c10940039086 0x1d0e40387428427 0x1d7a3aac8070ea9 0x201c402475f900e) (w 0x1c8e40387228fa7 0x1d9a3d3c8070f4d 0x1ec43ab47678f62 0x1dbe3d8876e8eaf))) (q (q (w 0x1eb23a2c7b10e89 0x112400b47ad8f62 0xf961f280168893 0x5a1f0c3e1002d) (w 0xf5c00b47b192de 0xf8e1f1801687af 0x5a1f3c3e7002d 0x113c00b44438886)) (q (w 0x1f664798016889f 0x5a3edc965002d 0x250400b47dd92b2 0x1ff64bc80168ff7) (w 0x5a402c97d002d 0x24a400b480792ba 0x20664b48016902b 0x5a40dc961002d)))))))) (q (q (q (q (q (q (q (w 0x21ec00b481d921e 0x5e44c80169087 0x114a00ac01508a5 0x2c22948499186) (w 0x4600884528017 0x1782229c8dd1091 0x236c3d845e18316 0xf5e46083d68f63)) (q (w 0x1f521f3c18b07cd 0x60c2ee47d58306 0x1f060c187c08bbb 0x1f6a3ecc8b10fb1) (w 0x231c3ee47db91a6 0x1fee45e87fa8fbb 0x20123fec8e50ff9 0x232c403480591d2))) (q (q (w 0x205645c8814900f 0x206a40cc8d71031 0x22d440e481b919e 0x210e4398842903b) (w 0xb8a00bc88d002d 0x6542f748499662 0x65454582c2909b 0xce419d88aa909f)) (q (w 0x2dd401481b490a7 0x27b442748558596 0x544ba484f9526 0x216e4e3800b0022) (w 0x219e07c80ef12e9 0x21c4439c77b05b1 0x226611f86f490f7 0x1b5c5ba83730591)))) (q (q (q (w 0xe7c54346d78d3a 0x237620689189187 0x13a425e840f0e39 0x127c23148f389ca) (w 0x18e42a483ed00ea 0x243e1f789b880eb 0x24a615681a70595 0x250619d83411121)) (q (w 0x166c4acc4a50b99 0x258626183e092bb 0x1f624b2c4db09aa 0x27924b4c0f901de) (w 0xe641e9496f9422 0x25e655082c28733 0x2c24bec3e909b1 0x53a504c25504c2))) (q (q (w 0x2bfa543c2cf191e 0x10da545c4b9096e 0x6342f64aa19602 0x2bfe2688689059e) (w 0x1b02580ca5313da 0x1e62598c6ab09fa 0x1c3a0dec1bd0386 0xabc1644c938d9e)) (q (w 0xa3c1418220992b 0x2ab62bf8aac851f 0x13d2062c0c50241 0x70462e41218d36) (w 0x32661578c34992f 0x326e32a857b0e15 0x32760bf817d03e5 0x1b442d184c51631))))) (q (q (q (q (w 0x131c08080cc9633 0x48c650c2b1193f 0x3296295843e9947 0x2ab4653ca430b7d) (w 0xb62654c52b0afe 0x14ac2684cab8552 0x32be2bf85be995b 0x32c635885ab1925)) (q (w 0x216a659c6b11925 0x1b4c37a4cb58b42 0x32be2978cae996f 0x216a65cc1c10c0d) (w 0x298c37a84710aaa 0x168c42d44718d9e 0x543fd4cbb8b52 0xb5a65ec00b0022))) (q (q (w 0x6fc16d4cbf8d0e 0x2c00888049983 0xe6c1e84cc3939e 0x24403e80b0998b) (w 0xbbe17782e6998f 0x202c3bd8a25141d 0x1b8c4e44a0f902e 0x1eba664c6270c5a)) (q (w 0xe1e18983870426 0x1364237802f0809 0x18b43704ccb829e 0x333e2d484f0999b) (w 0xcd4668c6c90dc9 0x3356358871499a7 0x25d266bc56910b5 0x1c0266cc101020e)))) (q (q (q (w 0x134266dc2490496 0x1c1266ec3dd07b2 0x190266fc2490496 0x116c670c783106e) (w 0x3382671c6270452 0x33961148ce18c4e 0x9ec3c4c7210f11 0x1f7e3c187de84f7)) (q (w 0x30aa673c2290c81 0xe9c6494c2b8746 0x33ae31585ea99d3 0xaae18b82ab0f01) (w 0xb5a18bc68b0c0d 0x189c6664ced8492 0x5fc0be81f6999b 0x33c611386e899df))) (q (q (w 0x33ce31c83f51041 0x181a668c32f19a1 0x91c62e4cf5807e 0x120c3014cf78496) (w 0xf467a4cf988fe 0x33ee01185ec99eb 0xb5a3c5c71d0f15 0x176c2f44cfd86ee)) (q (w 0x340624d87d699ff 0x340e22e84610bdd 0x341635c810905d9 0x341e166869d0de9) (w 0x189c67387871079 0x18b431486fe9a13 0xdec36687029a17 0x343e23085e89a1b)))))) (q (q (q (q (q (w 0x33d2688c6610e21 0x18dc3784d138bb6 0x170423e86fe9a2b 0x189c6754d178b0a) (w 0x2dae5b586e299d7 0x10d2177c2ad05dd 0xc41f04d198936 0x347601081f69a37)) (q (w 0x2c00a80110fb5 0x33c61148cf09a3f 0xbba690c6610e29 0x23945fa42ef8d72) (w 0xddc3814bf586ba 0x346e0c28d1a9a47 0x17ba65ec94f1979 0x116c4104d25831a))) (q (q (w 0x210432e4d2788ae 0x189c31585e89a53 0x34b636687009a57 0x34be26b846b0ae9) (w 0x298a698c66715f5 0x34d61b38d338c96 0x34de04b84a90169 0x12a43318419092d)) (q (w 0x27a269cc5a9012e 0xf4222bc45708b6 0x27a61cd8c850522 0x34ee3d3883b0c7d) (w 0x90a69ec8470cb9 0x1e1269fc07d0c96 0x201a6a0c26b04e2 0x266400a800b0022)))) (q (q (q (w 0x351657a84369a87 0x351e3d98a250e05 0x7e21c4c7af0711 0x1c523d7c3bf15be) (w 0x1ef41dd4adf8d32 0x2bde57b85c29a93 0x29da6a3cd470775 0x12dc2684d0d9a1a)) (q (w 0x353651287049a97 0x353e1df88650e09 0x35462b6855910b5 0x13c26a9c6d30ded) (w 0x7e26aaccd91976 0xe3c6374d579056 0x7da637c291050a 0x176c0e085ed16e6))) (q (q (w 0x356e368885a9ab3 0x17aa6aec29b07a1 0xe143c24d5f8452 0x358e32a86fe9ac3) (w 0x27aa6b2c099016d 0x5640a34d6786ee 0x135c23584049ad3 0x35b60038d6b89aa)) (q (w 0x35be04b84a90165 0x1bca56ecadd0fe5 0x329c4f14d718da6 0x2bec1318c8c994f) (w 0x1bca659cd351966 0x35ce1108b030c96 0x64419f863b1755 0x35d652784d09757))))) (q (q (q (q (w 0x10126bbc6c51685 0x11ac26a4d798016 0x20d26bdc4d71af2 0xea46424d7d8ef6) (w 0x15041a08b3e9aff 0x16142bf87a6967f 0x360e30a89849b03 0x361636682a715f9)) (q (w 0x270a656c4b71959 0x1c7c3b84d878c2a 0x273c00a8cc29b13 0x362e30a89ba9987) (w 0x26ba6a6cd4d1015 0x212c3f14d8d8c2a 0x364630a894a9b1f 0x12fc6c9c4fd09ad))) (q (q (w 0x12fc27e84d49b2b 0x366643887049b2f 0x32f26cdca570b7d 0x181a6cec5a30b52) (w 0x355e2ed81c11aae 0x2cb26cfc1b905d1 0x30a46138bd904c6 0x309e29c85be97b3)) (q (w 0x882614c5410b7d 0xb1a148c291050a 0x24ea6d0c189030a 0x35142dd4da38a72) (w 0x2c04194872a9a8b 0x369e1ad82ce9b4b 0x36a63d989fd05b1 0x17826d5c127028d)))) (q (q (q (w 0xbac0fc45e18c66 0x30561948c149b5b 0x1bfa6d7c4c707c9 0x1bfa6d8c5bf1486) (w 0x1fc0a74db38d8a 0x19242b38a1c9b6b 0xa1c04a80b49b6f 0x19a41d4870c9b73)) (q (w 0xbd462b8bf09b77 0x30ce1d18c3297e3 0x2c262bcb6f0591 0x11fc2e04dbd8122) (w 0x17a26dfc49b085e 0x10126e0c3ed0c72 0x33e42e04dc388da 0x209c55184d09b8b))) (q (q (w 0x1e263c482789b8f 0x37261be81c705ad 0x180a6e5c1c905b5 0x37146e6c47d08f2) (w 0x373e41f865e9b8b 0x37461ed83d9085d 0x374e05b80270169 0x1f6a6eac5a109dd)) (q (w 0xcec3714dd78202 0x376e24784249bb3 0x1414360460b8c16 0x186c47d4ddd8d56) (w 0x15e422285729bbf 0x1c8441b863e8ae7 0x378625085c08af3 0x2d405b80270119))))))) (q (q (q (q (q (q (w 0x1dde0b987769bc7 0x5a40b382610141 0x37963598b848143 0x379e07680f30fb1) (w 0x29ea6f4c4cb0d49 0x157426d4deb8a1a 0x37be32186f09bdb 0x1bc25fecc7517f9)) (q (w 0x185447e4c758cf6 0x37ce28686c09be3 0x31ba6fac0fd022d 0x10926fbc6af0cc2) (w 0x2c0384df98092 0x37ee25884ab0022 0x2be26fec50d156d 0x30341744af9881a))) (q (q (w 0x16fc51f84e49bff 0x380631b85e8947f 0x298a701c0fd09e5 0x19a463c83cd0cee) (w 0x2c244344677970a 0xd1c4f18b098d8a 0x192c37c4e058a82 0x38263428b429c0f)) (q (w 0x25a2705c0690235 0x2abc27a4e0d80d2 0x12342124aaf81fa 0x131c27a8e0f89e6) (w 0x1a43ec4e118d56 0x462709c0ed01e6 0xf3a70ac06301e6 0x6d270bcbff071e)))) (q (q (q (w 0x46a70cc0310bf2 0x28fa70dc117008a 0x180a70ecb430d0a 0x326e20689d71936) (w 0x1ba270fc0f7022d 0x2dd40da4a019402 0x1f405c4e218596 0x389626084d89c47)) (q (w 0x275a713caa90c11 0xfbc3f54c07980e 0x38a633a870a8fd7 0x2d5a715c3a317a5) (w 0xec2716c9d71476 0x23f4717c907081a 0x181a718c6a90d4e 0x27fc41886e50d06))) (q (q (w 0x12d44eb87f10fea 0x1c3a719c40d0a72 0x1a40894e358d3a 0x31561318c549c6f) (w 0x2de271cc4bf09e9 0x31ce15686ad18e6 0x13a271dc4990d01 0x13c0f34e3d881a)) (q (w 0x39060dc82e29c7f 0x338258fcb1f0b7d 0x1a9c6494e438456 0x1c3c62a8b489c8b) (w 0x386262ac39f0e22 0xa3c1e54e1996ea 0x392627d8a849c8f 0x25c64fb8aa912e1))))) (q (q (q (q (w 0x6d2725c25303cd 0x1f1c21a4e4d8c36 0x39465f387009c9f 0x522729c2310161) (w 0x12ec51f415582aa 0xf0272ac52d0afa 0xb5a678c33f19e2 0x29c272bc17f0302)) (q (w 0x1f342194e598602 0x1e8441886069cb7 0x397e29c8cdc9cbb 0xb3c16482b11a35) (w 0x398631088f09a37 0x174a731cd1b09b1 0xdfc5084e658932 0x32e44784e678b06))) (q (q (w 0xf6c30a862112ce 0x16fa734c83107be 0x160c3bb4e6b82e6 0x39b62a38cdc8eef) (w 0x5b2737c6690e21 0x1352132c71104ca 0x12c42e94e718a12 0x34863578d209ce7)) (q (w 0xb3a73ac09f02d9 0x311a73bc3070352 0x13fc5114c478d5e 0x16545e54e79897e) (w 0x199c2cd87109797 0x5400583d69cf7 0x5b273fc4a51cfb 0x3a0e2ea8e818916)))) (q (q (q (w 0x13d2742c4a11541 0xd8c37c4e878d6a 0x3a2e14b8ac69d13 0x3a361ef83db1971) (w 0x39fa747c3630de9 0x17ec26c4e7f8956 0x3a4e20084d89d23 0x1c4273ac59d1ce9)) (q (w 0x16b43884e958b3e 0x15ac37b4e978cce 0x1b3c1b086f29d33 0x21cc3fc464f8c9e) (w 0x3a762948a389d37 0x20a274fc6cf1b75 0x1a5426b4ea18e66 0x13cc24684f49d47))) (q (q (w 0x3a9e28681169d4b 0x13f42794ea9861a 0xc241644eab8d56 0x3abe1868ddc9d5b) (w 0xf02758c68f0f39 0x1bc0894eb38f7a 0x135423584d69d6b 0x34be69784d49d6f)) (q (w 0x3aaa750cea10585 0x36a41dd4eb98b4e 0x3af613b83be9d77 0x299273fc96d1cfd) (w 0xc343604ebf8d8a 0x3b0e150868e9d83 0x136a762c61512cd 0x41c62f4ec78ab6)))))) (q (q (q (q (q (w 0x13bc02884f298bf 0x3a367468ec49d93 0x106c2784ecb9552 0x13f47644ecd820e) (w 0x13d2767c6ab097e 0x12ac2eb4ed1809e 0x20d43bd8ad69da7 0x148e2918aba9dab)) (q (w 0x3afa55dc1c10e61 0x23c0b64ed78b06 0x13fc5474ed986ee 0x28cc1e54edb897e) (w 0x1a4434d8ec89dbb 0x3b8625585ce9dbf 0x3962771c0f30225 0x4473f4e5986ba))) (q (q (w 0x3b962cb85cc9cff 0x39f2773c4c309a9 0x190c6b84e7d8022 0x12944b68e7e9ae3) (w 0x25b473e4e7f88ce 0x39f62ce85d492db 0x1a024b6ce7f12da 0x2ac0504e7f84aa)) (q (w 0x59c08a80430916 0x134c34d86f08087 0x39b2055c46508d2 0x2f744ad84e31476) (w 0x225c06c890d0612 0x15842b1895712ee 0x15ec1ee83db0ab6 0x11a64b985d70baa)))) (q (q (q (w 0x25b244bc37f05b1 0x11a42ea85d70b26 0x25b62628ec888d3 0x39b64938ecb12e5) (w 0x126473687c71ba1 0x18844b9446988d2 0x1eda234c46911e2 0x14342344e6d8f96)) (q (w 0xc3c6ee446992e6 0x3ba619d82c29d97 0x1c126ccc77b1b31 0x1b3c61e4a45948a) (w 0x25ec2c189d69dd7 0x2cac7578ab712b6 0x23c44b38e8d1066 0xf7418686210c2a))) (q (q (w 0x3bb6234895f124e 0x256c353873112f5 0x257c1ed8ddd0d82 0x704776893f08d2) (w 0x2434184861512ce 0x3a3441689ed163a 0x188447883df124e 0x24fe1ec861b12c6)) (q (w 0x2d5c5a685b31ba1 0x1fa43fa883313ae 0x39a4746896712c6 0x257c1ee86150c36) (w 0x256c285895708d2 0x3984493893f0a0a 0x249e03f80b888d3 0xda453a493f895e))))) (q (q (q (q (w 0x37463588e9e92cf 0x1e264b588bf0f11 0x188a234c46912e5 0x5cc1dd48bf83d6) (w 0x398607b811492d7 0x2a12734c42509dd 0x13145a94a8589fe 0x3a3626284f296a7)) (q (w 0x25ca776c2b505d1 0x3bc62348eef85fe 0x39926ffc0f91bfd 0x1ae41764e658af6) (w 0x3bd617b8bfc9de7 0x294277bc6cf1bdd 0x25ca71ac3a71c6a 0x6e45264ef98c36))) (q (q (w 0x1b0277dc97b01c6 0x14a468a4efd8a16 0x1b3c66e8eff8bd2 0x3bf44ab8e5f12ee) (w 0x11a435683df07b2 0x1a3a780c81f0fc6 0x24343618f03857e 0x18dc0c687a50de2)) (q (w 0x17a42f6852912ee 0x3bf44ab8cdd1cbe 0x1ab41ef83d907ba 0x25ec58a87f108d2) (w 0xf6c3f1881f1e02 0x3bec303497b87ba 0x27dc5548b1509ce 0xf7c1ee83db12f6)))) (q (q (q (w 0x258c4b98ec508d2 0x25ee2348eef1df2 0x1b0266ec39505c5 0x25cc28284690d72) (w 0x25ee4bd895b1de2 0x141407e8c0d03cd 0x37ac4af4e5f84b6 0x25ee23482ff12f6)) (q (w 0x25ca762c55d09a5 0x75c174497b92f6 0xddc13483b89ddf 0x2ee635c8bb89de3) (w 0x3bf2674c6b319d1 0x3bee3568ef985fe 0x332698c59b1a61 0xe9c1764f018256))) (q (q (w 0xbc41644f058d66 0xbc40d48b129e0f 0x3c2e19d83ba9e13 0x4400580150fb9) (w 0xe8464c4f0d9312 0x8845a48b6f1933 0x36ba787c293050e 0x1ad427884f3083e)) (q (w 0x107c04881d89e23 0x3c4e03f814883b3 0x16d457e4f158ac6 0xdfc3628adb15a2) (w 0x29be13e8a6e9e2f 0x31ac20681ef0865 0xe0c1c28a769e33 0x14e43628a049e37))))))))) (q (q (q (q (q (q (q (q (w 0x14e43628db09e3b 0x8841ab8d529e3f 0x34c06d87269aa7 0x3c8e29c872a9e43) (w 0x4ca792c4c30e51 0xe7c6f24f27864a 0x3ca618e82209bcb 0x3cae37a86f1047e)) (q (w 0x3752796c0f505c5 0x4526eac6b1098a 0x3c9c0b34f2f81e6 0x3cce28584d69e63) (w 0xd1c5674f358d2a 0x1e1c69e4acf8d8a 0x3ce61a286e49e6f 0x67a79dc50f022d))) (q (q (w 0x1c8c3b180e71982 0x1ba279ec7850f02 0x2a4c1a282c30456 0x8741b74f3f93fe) (w 0x1034398436f842a 0x1a9c35488e711aa 0x604774473182fe 0x12d45e84ee982fa)) (q (w 0x31ac52484e897a3 0xd045a14f41881a 0x2c0c1644f438a82 0xab40bd88d90746) (w 0x3d45bc417b85ea 0x181a0bdc17b11b3 0x10343034c019802 0x37aa7a2c18302fe)))) (q (q (q (w 0x3ccc4624f4785ea 0x17b425983e907de 0x5f40c089ed0d1e 0x397c5bc4f498306) (w 0x101c28280fd155e 0x20b47a286071192 0x188430d88d11e92 0xbd4356818302fe)) (q (w 0x23540bd88e30d8a 0x5ee30a8c8911ce 0x237a5bcc0fd09e9 0xfbc2f6417b82f6) (w 0x3d260c1817d1cbf 0x30ca7a5c3a305c5 0x12c405b4c338d6e 0x297e52f84e49e9b))) (q (q (w 0x2a127a7c64914c5 0x1a8c1654f518aba 0x3d5602b8cee9ea7 0x23525a5cb4b09c9) (w 0x20c47abc6151e8a 0x1abc5c24f598f42 0x7627aec6611eb7 0xc246ee41d980ca)) (q (w 0x3d863cf87009ebf 0x18127b1c621115d 0x9a41e94f659552 0x1dd472b8c9d06ee) (w 0x3d1445788350ef6 0x22dc30a88d50c42 0x395e7af88c902f6 0x143455b8ad711cd))))) (q (q (q (q (w 0x5ec45b818102fe 0x23247ac8e571176 0x44a473c3091ebe 0x5fc16d80e3060a) (w 0x3d540bd88b70302 0x3d1441a877b0eea 0x3d7c464861511aa 0x23141848efc9caf)) (q (w 0x3d1441689ed1e92 0x186c468861511aa 0x22dc72b88bb0e62 0x232447388cd02f6) (w 0x1bfa0bdcf631ebe 0x3ad2398c6c50b06 0x12842e148cd860e 0x2ffc6228b2c91cf))) (q (q (w 0x2bac32f4c459c2e 0x5ee0bd88de95d7 0x3e470bc0670225 0x3d163538efc9caf) (w 0x23546358aab1e91 0x5fc30d861511a2 0x3d6639982c29eab 0x2342552c3291549)) (q (w 0x2a6c5ab4f679e92 0x3dae1d782c29ed3 0x37aa7aacf5511bd 0x159437a4f6d85fe) (w 0x3dc619482c29edf 0x20d27b9c69b09b1 0x3be44624f758e66 0x3bf27bbc6ad1eaa)))) (q (q (q (w 0x17b41f48ea39d46 0x142c187882d13da 0x186446888d518d6 0x60c0be817f0c3e) (w 0x45230ccf55118a 0x33bc071861f80ae 0x5fc3bd877505b6 0x22bc7bb88b70302)) (q (w 0x3d54462850b0c32 0x186441a8f568c33 0x33be18583ce8c33 0x2f927aac66918f1) (w 0x121c2eb4f5784fe 0x3de6365868e9eef 0x2c5230cc61911bd 0x3dee68b84790d0a))) (q (q (w 0x1e54412861b1ecd 0x2c6c1d78c9c9ecf 0x3d24414877b0eea 0xbfc30d88b711a2) (w 0x5fc7b382c31bba 0x1864464817d0302 0x5ec4598621115e 0x17b42148606915f)) (q (w 0x2aa438c882503ee 0x5f40bf878f0f2a 0x2a3c445417f8306 0x3ba416188e30672) (w 0x185446888d502fe 0x22cc0be81810c36 0x231427e84bf02f6 0x3d8c30c88c9115e)))))) (q (q (q (q (q (w 0x5ec18688ba82f7 0x5ee30c88c91bba 0xc2c0bec06d0235 0x60602b81f682ff) (w 0x17520c1c269158d 0xd8c54c46198962 0x22be19483d49117 0x17720bdc17b11bd)) (q (w 0xf7c3e045dd87be 0x1f561ef87d48f83 0x3aaa459c2f518e5 0xbc449448b7897e) (w 0x231614d8cc49177 0x2aa464c4bf1d71 0x41c0ec40ab88ce 0x234617d8e5683b3))) (q (q (w 0x1b5a46ac5551419 0x150c67946d78d9e 0x238e35c8aae91bf 0x2cfa494c00d1c21) (w 0x12946fd4a0d82e6 0x2cfe3598c54955f 0x349a62ac4c31ad9 0x150c22b4c7388b2)) (q (w 0x32763588cb288af 0x2a2c7908ca509a1 0x10cc24e849b00b2 0x32960bd80db085e) (w 0x32ce2958537087d 0x259a679c5db1639 0x1a6c74849678aca 0x15ac37a86f91a0e)))) (q (q (q (w 0x8140da4d2786d2 0x8ec26c82c90062 0x341c37c869b0d3a 0x8162b58369151a) (w 0xc4c05e8cf50f31 0xb6c0f982c30492 0x1dec3ba87331636 0x1e660bd81c10542)) (q (w 0x1e640f982270585 0x70415087750e66 0x9446c481f28f33 0x2a3664b81c119ee) (w 0x8c67a80bd0e45 0x27b44fe85ed05b6 0x11a415087730ee2 0x7040ca85db05a2))) (q (q (w 0x6c3cc4d6d82f6 0x17b23ccc2d108d2 0x36263cc88290852 0x181c3c28d6d03ee) (w 0xa8454685db0382 0x5ec64b8629032a 0x325c3148d889bf7 0x176c0e0860703ee)) (q (w 0x1e0460287c09b13 0x1bfc11682510626 0x21bc66686e113c6 0x2cac4ff868f0f52) (w 0x39405f89e50fe2 0x12d416884690552 0xc4c3c04e1182f6 0x278c37f822d04a2))))) (q (q (q (q (w 0x27fc4378ccd0dc2 0x39c27387f11656 0x1cfc3a08717081e 0x395e0bd82d108d2) (w 0x278c11683131ac1 0x27fc4378ccd0dc2 0x35860bd87f11656 0x342c370822d0f01)) (q (w 0x1a3c425886910ae 0x5ec1698313070a 0x37409b85169d23 0x1a3c66682bd087e) (w 0x1c0c434886f13fe 0x102420687d51d22 0x1c8c3938d6109c6 0xb4423480e70e3a))) (q (q (w 0x15e209bc17b1cae 0x278c1168313070a 0x27fc4378ccd0dc2 0x4dc4f287f11656) (w 0xfc41f784b51c22 0x212a09bc17b07d6 0x39416987270faa 0x13944f1840f081a)) (q (w 0x11a44fb8a2509c6 0x1b92169c17b05a2 0xfc41698857026e 0x3cda09bc4b507de) (w 0x10341898385045a 0x342c37086e50812 0x218427189e30dfe 0x1f8c55189f7144a)))) (q (q (q (w 0x5ec25a813709a2 0xb4e58b84d0826f 0xb6a2bcc4b507de 0x215408d4b178382) (w 0x188430d8d618d2e 0x251c28683090d82 0x395e2b288949c23 0x3a461b483091859)) (q (w 0x31ac755cf5f1289 0x252447789250382 0x2cec580882d153a 0x185430d894b1292) (w 0x250c18483690c42 0x3a4674885290ad6 0x209475ccf190bd9 0x1f8c3f48aa90f9a))) (q (q (w 0x3ba62ed84b516ae 0x14ec7084eab9d56 0x22544a18b3b1d56 0x252c31088ef1d22) (w 0x2cee30d89490c2a 0x1a5c26b8e190595 0x142c18486c10d2a 0x2cee3108b3b1c23)) (q (w 0x5ec5ab8f211965 0x9e43c4878a9c33 0xc5416b427982f6 0x2da430243158626) (w 0xc42fc84048f13 0x180e20686028f17 0x26cc68f4b698bb6 0x192c1b386f89a3f))))))) (q (q (q (q (q (q (w 0x15442b08d1e9d23 0x8fc7958c849d57 0x347c2c88afb0cd2 0x3aac51c86f10c92) (w 0x1b3c46989b31a62 0x165c28186189d57 0x1e34401858a9e6f 0x3d2620684e69007)) (q (w 0x3d8e6358d7d05b5 0x3d9e35884c509f1 0x3df607282a905b5 0x294c2a18b6509a1) (w 0x1cfc06e4f7f93fe 0x3cea06ec17b0e2e 0x11ec21a4f81860e 0x6827c1c409167a))) (q (q (w 0x3c408b4f85844a 0x3e26284811a9f0f 0x28ca0bec30302f9 0xb3c1ac8abf138e) (w 0x5f42858009034e 0x15d426c417d8606 0x2afe221844f07c2 0x2afc02782970419)) (q (w 0xb2c0c486a30562 0x2afa7c5c35b06ba 0xd6c1ae80f301da 0x5f40868f8b030a) (w 0x3cc1f24f8d8606 0x3e2c0c28f8d0986 0x3e2e086817d0606 0x1a8c1588e17157d)))) (q (q (q (w 0x5f418182cb0312 0x271a70bc35b06ba 0x29bc6384f8d8a16 0x3e2c70b81851f1a) (w 0x385e1818359069a 0x3b727c5c66d0e29 0xb3c0d182971f1a 0x36861818e171b42)) (q (w 0x29bc11081d10419 0x34bc55f845100ce 0xd6c0c486a30562 0xb2c1ac835d069a) (w 0x36840be8303059e 0x2afe103811a82fb 0x5f66d0830302fa 0x34be150833b1e2d))) (q (q (w 0x4400580151085 0x3ddc2e84843910a 0x39407380dc9b43 0x12ac2b185d29c2f) (w 0x3c1e1568f069eef 0xee27c6c33f0dc9 0x8f47944da99b52 0x59c0a4814b04c2)) (q (w 0xf4075426182d2 0x13c2794c2d905ae 0x1bfa7c7c0450092 0x29da7c8c6cb0b0e) (w 0x3e4e0bd85870b12 0x12b625684a70015 0x3e562e084590b7d 0x30125b0c17b16c1))))) (q (q (q (q (w 0x5ec0de4c0582f6 0x1c5e0bd8716837b 0x1c6a001c17b0005 0x5ec545471b82f6) (w 0x1c9e0bd87269517 0x1c8a38ec17b0e39 0x5ec3c2472382f6 0x1e1e0bd87868f0b)) (q (w 0x1c823c0c17b0f01 0x5ec3be472182f6 0x84e0bd82128efb 0x3432479c17b11e5) (w 0x5ec53b4d0d82f6 0xaae0bd82aa94ef 0x9ea6a0c17b1a81 0x5ec684427b82f6))) (q (q (w 0xe1e0bd83869a13 0x3c8278dc17b1e35 0x5ec79e4f2182f6 0x142c27f899a82f7) (w 0x3e5e35489329e7b 0x3e6679e850512fd 0x3e6e4c9819511ed 0x1d927cecf21087d)) (q (w 0x2bea7cfc19f0e46 0x4440d4fa18d4e 0x3e8e4d380150016 0x11e47d2c727087d) (w 0x8c1fa80bd007e 0x134427189e50b76 0x21bc5298a891026 0x160c25a886910d6)))) (q (q (q (w 0x3ea61bc8d409f4f 0x10ba7d5c3bb0782 0x30a27d6c49b0812 0x3d8458d4c2982e6) (w 0x3d860e38659070a 0x175a7aacf551709 0x8fc0a74faf8a06 0x2dc42f442418482)) (q (w 0x32c292813296e3 0x3ec7c781148197 0x2ee607e8bb88a4b 0x3e3e788842509e1) (w 0x3e7e16180211f3d 0x10342078f210fa9 0x29a638d8a689f63 0x3ece10a821d06d9))) (q (q (w 0x372109c2130711 0x15f43eb4389817a 0x92c32e4fb58b02 0x3ede1798c508497) (w 0x3bba7dcc3eb1f49 0x6e45d84eef8d6e 0x3ef63458b1c9f77 0x1bca0f1c1e30c19)) (q (w 0x278a7dfc62f0c6a 0x6540fd4fc18b06 0x346c35184d69f87 0x273a68dce1b0592) (w 0x18544e34fc58736 0x142c5e889889f8f 0x3d8a7e5c9c71f93 0x6347e54fcd8382)))))) (q (q (q (q (q (w 0x111c22881b11a3e 0x350a7e5c2cf089a 0x46c0718fcb01ee 0x11342238c390226) (w 0x14144e34fcb88a2 0x1b142c181369f9f 0x160c3fb8b869fa3 0x26247d1840d1f8a)) (q (w 0x111c4e3850b0a1a 0x272c1bb8451089a 0x3f3c4cc83c51f7e 0x39323fbcfc7137a) (w 0x1b0434b82c70406 0x3f1c4de8fcb0432 0x271c3fb83c7078a 0x2c6c3cd81f88407))) (q (q (w 0x82448082198382 0xddc08d826900ae 0x80c48e8fc7137a 0x29ec49b4203878e) (w 0x80e1e389c70406 0x3e921e2c1c11635 0x1c023cdc0e501ce 0x1fdc1014fc5980a)) (q (w 0x1fde30d89b28407 0x39a27e5c61b138d 0x3b3e3558ecf097e 0x1c327e5cfcb1365) (w 0x18c410189c70d4e 0x79c1724fcf8c6a 0x8b419987849fa7 0xb0c2f58d6d151a)))) (q (q (q (w 0x1dc454989ed1552 0x272c0ca81f30ee6 0x3efc48e81c10542 0xbe41e48305126e) (w 0x3f2c2ed862504d2 0x8b46fd43c99202 0xa841e282c30706 0x1dc455489fd1526)) (q (w 0x6543b989ed0bd6 0xca41e746258bb6 0x38fc1734a8d8406 0xb0c14f8d6d85ca) (w 0x2a4c3128937151a 0x17fc101821f0ee6 0x350c3558fcf139e 0xf24223844d08a2))) (q (q (w 0x3f2c4808195138e 0x38fe07e82e2951b 0x7cc0dc81c1126e 0x80c1348195151a) (w 0x11446a189011f96 0x271c1e48447089a 0x11447af8d42951b 0x24727eac447089a)) (q (w 0x2a364e38fd5151a 0x1ab445982ad1fa5 0x3f4e52489d69167 0x3bf44c484b518d6) (w 0x3f5e1f78ee89fab 0x1bc44e586c5026d 0x3e8c2b885830a76 0x114422684470c6a))))) (q (q (q (q (w 0x3f6645389890c5e 0xd742bb867f0bad 0x38444f98fd9079e 0x1a5c5468451088e) (w 0x17fc45989370d82 0x3f3c4e7821f0406 0x272c5fa8fbe8aef 0x14e409b49f3843e)) (q (w 0x142c7d189890b06 0x27cc36285770a1a 0x111c10f88b3126e 0x17fc1018451089a) (w 0x271c5468fcf139e 0x6540718fc8826f 0x20d402f81f48aef 0x9a414d8c6b1086))) (q (q (w 0x3f2c228844d088e 0xb8c0dc8a8d1202 0x271c35686c10aee 0x24740ca8a8d0406) (w 0x7d67e58901026e 0x704101c62503e5 0x24740ca81f5126e 0x24047e58269026e)) (q (w 0x271a09bcfcf139e 0x4de14b81370792 0xa840fd87910585 0x18544de41f5832a) (w 0x1abc3864137826e 0x111e3c38d3c8793 0x183417684071701 0x3a64453444d8d6e)))) (q (q (q (w 0x4dc4e345779396 0x18bc31a86f0826f 0x210e01584048f23 0x1392453c4bd0d1d) (w 0x38c43948b381ca 0x27ce0278c0c90e7 0x385a546c2f71be9 0x38825c0c4d10046)) (q (w 0x1f5a5fac2ad05e6 0x1c7406e85330a8a 0x34f617d8f2c981b 0xca419c833b0aed) (w 0x6722bbc62f0c6a 0x3dc0894f2d8042 0xab406482e89f7f 0xcdc3c340c98d5a))) (q (q (w 0x27ac4eb4fc98656 0x1ecc7e5c9f7144a 0x296e52d83b89f9f 0x80a3c8c7911395) (w 0x29da101c1c1032a 0x33ca4e5c32f067e 0x10346034fd987de 0x301c2d58998980f)) (q (w 0x14a429c87909fb7 0x24dc0e08fda8f23 0x27dc7e389bd0af6 0x1a9c5a34fdb9552) (w 0x24725a3c6310c6a 0x6547ea8fdd8612 0x16ac3b881f31332 0x2d1c49b8fdb0382)))))))) (q (q (q (q (q (q (q (w 0x26cc7e389bd04d2 0x1a9c385857b0c36 0x2d1e4e386310c6a 0x2d1c4808621138d) (w 0x3ad60768eb4968f 0x3f5636385310dc1 0x2aa418bc31705ad 0x1fbc7ec4fdb8ef6)) (q (w 0x32425a891d09c6 0x26642068be91312 0x9a41018fdc8fdf 0x24da7eecfc7137a) (w 0x2d1c4e78fdd05fe 0x3f7630d89b31202 0x26241f78bdf1dd1 0x1ab43f78be90af6))) (q (q (w 0x2d7408c47ef89ba 0x15c41a877b0a1a 0x7041bf8d5718d6 0x9a47ee87ef126e) (w 0x24045a389cf129e 0x103430d89b30cfe 0x19fe7e389bd026e 0x27ac2bb8f5910e1)) (q (w 0x160c5c38b151312 0x3f642bb89888fdf 0x1fc43de89ed0772 0x24740ca87ef0ff2) (w 0xba41bb829f055a 0x2aec49b826905c6 0x26f45a389cf081a 0x3d409b894f1f8e)))) (q (q (q (w 0x273c2068abb126e 0x253c7e389bd168e 0x1ab430d89b3026e 0x19fc4d38abb126e) (w 0x2d1c4e78901081a 0x4dc4a78fc7137a 0x269c55d893705fe 0x26f44a7840d0cfe)) (q (w 0x24045a389cf1f8e 0xbfc6ee4137826e 0x19fe09b89990aef 0x24dc1018f5f1239) (w 0x3f1c4de82690cfe 0x266430d89b31202 0x4de5a389cf026e 0x4da33fc0f709e1))) (q (q (w 0x1a5c16341378c42 0xca419d8c3e8fdf 0x4525a3c62f0c6a 0x29a25aec4f51bf2) (w 0x4dc4e34bdf81a6 0x11c0fe81e6826f 0x30fe0298ed083fb 0x3b464fb8aa9180d)) (q (w 0xf02029c0530849 0x7fc09b4fdd8582 0x3f645b98b2e83ff 0x26f4134861b1366) (w 0x271c09b81b91f8e 0x132a5b9c1ff1202 0x18d415686a51ebe 0x24740f286ad0c66))))) (q (q (q (q (w 0x79c00689c716e6 0x3f1c09b821f03fe 0x2622228c4cd08a2 0x79435684511df2) (w 0x3f1c09b821f03fe 0x14b46024137938e 0x87e77e898883ff 0x273a228ced10f1d)) (q (w 0x27dc5548c9b170e 0x1e4425a8b570fc6 0x3bf44cc8989081a 0x26f42ed86351d5e) (w 0x37cc4d346338c2a 0x2edc08c46338c66 0x1cbc76880e30f8e 0x103448084990382))) (q (q (w 0x18bc31886210d02 0x1aa44de86bb026e 0x26642c186ad126e 0x18cc35389cf0d56) (w 0x17c3e788328d77 0x12c40e088850c0e 0x1a0420689010932 0x4dc31786310c42)) (q (w 0x266435d89a70bb6 0x1ab435589bd126e 0x180a319c6330d52 0x2a2441789d70d12) (w 0x1aee2c1873110d6 0x1e141bb8d8115f9 0x1cc619483330796 0x16ea319c6330fed)))) (q (q (q (w 0x12d426847cf8b06 0x2dce31089008fef 0xb5c5dbc68d13ad 0x20d4419877b1656) (w 0xe9c49b81c118d6 0x1c3438583770af6 0x2dcc31886350d4e 0x26f44cc861b1366)) (q (w 0x2e1c10f4c9b8c2a 0x87a5c3c80b13ee 0x1ab45c385bb0f22 0x273c55d8583126e) (w 0x2dcc319894f1936 0x18bc31886810932 0x26f44cc840d026e 0x32448e421f8c2a))) (q (q (w 0x27b40fc8fd90372 0x10bc3e887c90eea 0x1ab45f4898907de 0x17c13b8d57126e) (w 0x87c4d384b1110a 0x18cc4a78999081a 0x26cc30a89bd16e6 0x18c434084990c36)) (q (w 0x3266ee81370c5e 0x21ea09bcd9b0781 0x2d5a10fca11142e 0x18ce370862f96b2) (w 0xb0a3c8c30d0191 0xa841e2887b9496 0x24dc48e8195168e 0x1e444a782ff0612)))))) (q (q (q (q (q (w 0x186c48089bd1366 0x1c341bb86210c2a 0x18d406486bd139e 0x65416146318c62) (w 0x1af643283b88c6b 0x21ea3c8c04d0849 0x26f44d983c5032a 0xc3c48086150c36)) (q (w 0x253c5a3863106fe 0xc2448e82a1061a 0x32606482ff126e 0x1bfa318c2a705ad) (w 0x352a43dc5850cae 0x24061f788858a62 0x103425d858709c5 0x24de3908836923b))) (q (q (w 0x7ea4a7c7231a81 0x128a4c4c19104e2 0xddc78547df8fbe 0xad407f8ba29333) (w 0x17b24d9c4c3134f 0x34b21fbc19707ee 0x6fc38e49bd86f6 0x12f438e49cf8f02)) (q (w 0x1b1c28886e09423 0x1b2419986e2942f 0x2d1e1f6842e9497 0x1da25acc5370b85) (w 0xddc1dd4b738efa 0x2dce5b981ca970f 0x326e1c0837b0f09 0x1832696c4b51efd)))) (q (q (q (w 0xac26d4d9b8d6e 0x3f1e2b28e889df3 0xb4a7efc0631e5d 0x1a0c3024fe18932) (w 0x3f9602f84349fc7 0x44a7f3c1c11da1 0x39c38e4fe980da 0x3fb61bc87809fd7)) (q (w 0x7b61dc81ed1635 0x181612682510c09 0xe79480030e99 0x1d360dc818d0419) (w 0x17a438e88390c81 0x3fc615a8ba29fdf 0x3294267842d0b75 0x176c3cc81f6885b))) (q (q (w 0xfbc5274799832a 0x5d475e4a4f96ae 0x3fd606d871c9fe7 0x1e12064c0c9138d) (w 0x39c39349c78322 0xfd468784d09fef 0x10f621e854c9a1f 0x1b8a7fcc59f1ce5)) (q (w 0x91c0e64ffb8c76 0x7da7fec1f703f6 0xdfc3804fff8082 0x7dc7c281f8a003) (w 0x400e09281649f0b 0x3212802c24d0771 0x3fea4f4c9e906be 0xea45c24ffb867e))))) (q (q (q (q (w 0x2a1a803c6af0cda 0x2a72804c30306b6 0x1d2c0744a9d85e6 0x10247d2500b8fae) (w 0xbdc66e500d87e2 0x403e80488aa99bb 0x404617b839505cd 0xb9a62dc0c918b5)) (q (w 0x404e34886c31a46 0xe2c1c881870441 0x405606482e705d2 0x1be468386371a49) (w 0x14cc2a28fa49a4b 0x6c68e453381ae 0x6c01081fa9a3b 0x18b4315884aa02f))) (q (q (w 0x406e3b48ffca033 0x1e0280ec3eb087d 0x36c5ef426d84da 0x1b2c21f4bdf92f6) (w 0x407e38287030902 0x29a2810c22903f5 0x408e01f8a6992f6 0x17bc427822d0695)) (q (w 0x1b2c425502593da 0xfbc1f5900d1f62 0xf3a7d8c0d3096a 0x234c77a50278726) (w 0x96277ac0c91262 0x9660ca82a1031e 0x7ca814c09100a9 0xdfc16a834b044e)))) (q (q (q (w 0x40463599010844f 0x102420687a70bb9 0x40ae35982ec8bbb 0x40b644983631249) (w 0x40be2a185310fad 0x2282136c27304d9 0x251a139c9a10aca 0xcd43734e579cae)) (q (w 0x10e421e46e78d92 0x40c605e8a68887b 0x103421f876f0399 0x1bbc2fe476f8812) (w 0x407680e84d0a067 0x99a81ac45f0dd1 0x3bd44a45037850e 0x40e61cd8f5c9deb))) (q (q (w 0x79a81dc303059d 0x19a4330902b0096 0x1acc38787110d3a 0xfac207900ca057) (w 0xe9c815816ca01b 0x1b44661502b81ea 0x3ffe01d8ffe9987 0x139c01e803703ed)) (q (w 0x1c7441c4fff9ffe 0x1acc1ca8c92a07b 0xf1437e8608a07f 0x19841e450418382) (w 0x340c288854c8793 0x340e22f863e8a9b 0x16421950438dd2 0x7043045045881e))))))) (q (q (q (q (q (q (w 0x14ce0688532a08f 0x4126357866d15f5 0xe3a655c0e51955 0x324110438f8192) (w 0x28ce0648a328443 0x2c92424c0c91091 0x3245aa4b258192 0xd5e064835696ab)) (q (w 0x2cb25b7c0c916dd 0x3241a74b2d8192 0x306e0648c1a869f 0xe7a548c0c91521) (w 0x324638439f8192 0x31e60648c7898e3 0x3232581c0c91605 0x3246324c8d8192))) (q (q (w 0x230e06488c298cb 0xa3a005c0c90015 0x324008428f8192 0x5606480148023) (w 0x31ba64ec0c91939 0x3246b94c6f8192 0x35ee0648d7a9ae7 0x315a6bcc0c91af1)) (q (w 0x3245574c578192 0x19de0648676955f 0xa425ecc0c917b1 0x3245f842918192) (w 0x31160648c4497e3 0x2ff26fbc0c91bed 0x3245994bfd8192 0x2cfe0648b3e9667)))) (q (q (q (w 0x3caa723c0c91c8d 0x3246f24f2b8192 0x29be0648a6e9bcb 0x354a787c0c91e1d) (w 0x3242564d538192 0x9860648260895b 0x3d5276ec0c91db9 0xa9c42540c98192)) (q (w 0x9a40f94f558d92 0x39040fb504b831a 0x4136005881c9c83 0x2052827c37d0f09) (w 0x30aa828c00b002a 0x414e0ee82870cca 0xbcc15688551759 0x415e00a87fca0ab))) (q (q (w 0x2c00a80111031 0xf3c1a68a6ea0b3 0x2d5a82dc39b07a6 0x11ec217505d94a6) (w 0x2ffc638447b88fe 0x28ec7a4505f852e 0x418e0e78b2ca0c3 0x413600a80112099)) (q (w 0xf3c1ea8289071d 0x419e0718116a0cb 0x38d2834c0370869 0x200a71ac6b301ea) (w 0x1456341851519f2 0x200e5198a6f0795 0x41ae00580150fb1 0xd441c78a6f07a5))))) (q (q (q (q (w 0x3232832d06506c2 0xea4737506d9b76 0xb24837cb031cdf 0x1b3c69a906d0d2e) (w 0x41ce2ed85eaa0e3 0x5b283ac3a90441 0x3cc6079809d1e62 0x1ba283bc0770065)) (q (w 0x1a1c16150798676 0x2c0089056a0f7 0x3e7c11283b8a0af 0xcdc3c2507d8586) (w 0xd04447507f8656 0x41ee83d86e4a103 0x139a841c6691605 0x6141655085881e))) (q (q (w 0x4ec05250878312 0x42262ed85ec814b 0x1c42132c3a904c9 0xea47c5508b8752) (w 0x19543884f8b8d5e 0x42160739084a11b 0x28e2847c3570df1 0x994581506fa0de)) (q (w 0x424e13f80b0a123 0x5240a7815106ae 0x254058509580ee 0x42661ab8a38a12f) (w 0x1acc367870f074a 0xa041468220874b 0x42760928220a137 0xd5c0a7814b00fa)))) (q (q (q (w 0x162c7908808a13f 0x1d840cf458b8a22 0xe8c1ce8220a143 0x428e2ac8cbc873b) (w 0x42962d285ad1979 0x152853c09502c9 0x5a0e8c1d10136 0x42a600580150022)) (q (w 0xef2855c12304c1 0x167c83843bd99ee 0x42b636387a899ef 0x41ba67bd08719ed) (w 0x66416150af8b3e 0x99484c50b1866e 0x412484c50b38aca 0x42d622c84a2a093))) (q (q (w 0x4122859c59f2165 0x4483550498aca 0x41460089050a0d7 0x22b21c5c38b0441) (w 0xab477750b78a76 0x32ac12681caa173 0x494401424d9efa 0x22a85dc14b1007)) (q (w 0x51c1e58473052a 0x22e4018a332176 0x2a7a14ac37702d9 0x4052401cb03073a) (w 0xb3c53681a301ea 0x1c9c80e4a9f855a 0x19c77150158a66 0x407607690aa9dc7)))))) (q (q (q (q (q (w 0x405606b80d12029 0x33bc1ea82891465 0x29be5378c70a157 0x42ee855836106a2) (w 0x3ee21c5c3910715 0x41440d439187e2 0x3c1c5ba880301fe 0x200e15688cf1176)) (q (w 0x197245dc0132039 0x1f547bc4fb984a2 0x294c2ed8d0ea17b 0x8ac16150bf93da) (w 0x1c0412583b8a183 0x430e25285d28497 0x43161ce8b5b0441 0x40ba66dccdb0771))) (q (q (w 0x431e06980db0e3a 0x302427150c989a2 0x1c9c85e50cb881a 0x42f61f883ef0722) (w 0xe92866c29107a1 0x2dbc78343a58aca 0x318c08b850d123e 0x18bc4da4f0781ea)) (q (w 0x151c1a08f090fe6 0x320428688a9123e 0x22d43d288e0a19f 0x3c1c86750d1830a) (w 0x3d45924f07a1a2 0x26a448a86ad219f 0x31aa783d0d11e0e 0x3c1a869cf491492)))) (q (q (q (w 0x3c1e2c1857b096a 0x26aa86ac621123d 0x2c0a401c9151006 0xb244e8886718c6) (w 0xe740d38bd3055a 0x435e1568b750596 0x434486b8f6d123d 0x15ec2c18f071006)) (q (w 0x3c1e64489d29007 0x2cfc1688ac51649 0x1ab43d28b75034e 0x2b162bd82ad1e0e) (w 0x200c5628e351245 0x44a401d0d10af6 0x26fc1f790cb00ae 0x26d425a80f52172))) (q (q (w 0x435431088031e12 0x2b164338c649007 0xe4c69e9063153d 0x418c3fd4a9f92a2) (w 0x4141ce80ff05ca 0x2dd40d38b25055a 0x2a7c35687a50592 0x200c86a90d1055a)) (q (w 0xb245818b6c81ff 0xbf4178891e9007 0x26fa07fc0ff05e3 0x8340dc81d321a6) (w 0x27840368b6f0502 0x3b40798975034e 0x74e25a80e311c2 0x151c106c62f0fe5))))) (q (q (q (q (w 0xa9c7c942fd8682 0x3b40798974953f 0x2db682f8950967f 0x12d417e81d31151) (w 0x278453f808a98cb 0x31945b6408b86b6 0x81c1654a7f91c2 0x1b4103c9750562)) (q (w 0x216a5b6cee30226 0x3ddc2528c658aa6 0x2db269ec5d50ba2 0xbf44544a7f94fe) (w 0x3c1e02b843285fb 0x32661108b491931 0x2db2784c59f1a79 0x5d447341d383a6))) (q (q (w 0x103428a8b3c91cf 0x1b943618c47137e 0x18e43f8882d10c2 0x2d5c5e68da51546) (w 0x167c2d884b507de 0x22a41a0854713a6 0x145482d89508a2b 0x274c07f88e108d2)) (q (w 0x26fa28ac1d314fe 0x29dc30b837d077a 0x3eb46148cd30afa 0x1f24406882d10c2) (w 0x2a8c31d86390f6a 0xfbc5ab8bcd1b4a 0xd040b98547096a 0x11a445485151352)))) (q (q (q (w 0x3fe07f893903a6 0x3fc4a888e11889 0x175a07fca7f13a6 0x167442d41d38962) (w 0x2f443a690d2877b 0xa0425a8617137e 0x1b403382068a2b 0x81e4708b030a2a)) (q (w 0x216c28ac59d2185 0x1bd437c86d10c92 0x27444d48529040e 0x1d360718b6c840f) (w 0x185c4df4207840e 0x1f8c4fb8f4914ff 0x1a025b6c4b516ae 0x1d345b64cd38cd6))) (q (q (w 0x278459f4207840e 0x41c23a6c3691f02 0x160c4e9857b11c2 0x22a429d84b5147e) (w 0x133426e85b10e9a 0x16c43a688a902e6 0x216a3a6c4cd09ba 0x16c479d49e18b4a)) (q (w 0x407a5b6c4cd09ba 0x1c9c52989ed1a1e 0x1c0c06b880d0d06 0x32a42c18fa7168a) (w 0x14ec25a837f0eee 0x38c5b6477782e6 0x399c4f2474d8e9a 0x1d341034b6d8b06)))))))))) (q (q (q (q (q (q (w 0x41845ab420793a2 0xd74855474d896a 0x3fc4e8820712a2 0x1fc47a440ff91c2) (w 0x369630e89b4840f 0x3b8c089806d12e9 0x3fe07f8da49dc7 0xb3a663c065198d)) (q (w 0x9540b64f8186d2 0x407e07688149f4f 0x3fa317c62f0dc9 0x185449940ff8c42) (w 0x3f4629c8fd0a0b7 0x1f6a82fc0211c2d 0x2dbc167506381da 0x30c454d8c2ea0e3))) (q (q (w 0x11ec00d8c0c9537 0x2a8c59e843316ae 0x207c41389f7169a 0x2f442f680e501ce) (w 0xfbc25a85db081a 0x30366e385ec88f7 0x2a6a524ca4916d1 0x72416f4c2f86d2)) (q (w 0x91411042df882a 0x1ddc0738a3e9863 0x12d429d80d102e6 0x3c6c7e247778b06) (w 0x331e1458cc69b8f 0x5207fc0ff21a9 0x24627e2c5530ac6 0x304c26850ab8c2a)))) (q (q (q (w 0x2d5c7d68cb29827 0x1fd43938a530f9a 0x275c865801d0fe2 0x134285cc4b508f6) (w 0x93c3804eff9dfe 0x435e093885aa1a3 0x12d45ab8a3b2109 0x1a0c43086e09477)) (q (w 0xfd42688c131546 0x184c4df50d98c72 0x42142078c088c27 0x2bec1318f2a9813) (w 0x1a9c3678e4521b7 0x35fe6bf8c8ca1bb 0xd5a86fc3571a65 0x291c07f50e19d3e))) (q (q (w 0x21bc5eb40ff83d6 0x138c3fa8b2b1062 0x2f5e20985890cae 0x26fa871caa316ad) (w 0x439e2bd90e5988e 0x2792632c56318c9 0x1f8c4fb874d21ce 0x2782873c4b516ae)) (q (w 0xfbc60949e18b5a 0x43a63258a329827 0x43ae2a885612099 0x3d245e88f030fe1) (w 0x17b2876c5db096a 0x43be4f6868f057e 0x294c59590852191 0x25bc3ce87a30b12))))) (q (q (q (q (w 0x43c6150837f05b2 0x102475f8af11679 0x39c86390f38b12 0x43c625a90f0a18f) (w 0x3b8a66dc38119b5 0x25d2771c8e1203a 0x234403682011dda 0x3d243e0501d8226)) (q (w 0x161c3478b2b0fae 0x1e743d183eb0b12 0x12d416c90f112de 0x43c61bf86c50542) (w 0x5ea87ac40f1f49 0xb641618cd106fa 0x1dec39989ff1e7e 0xa8419d87f90fe2))) (q (q (w 0x1ef4399907ca1ef 0x1fcc2988390a0fb 0x41f43f688632192 0x43c407380e521e6) (w 0xa8419d84b506fe 0x407e079901ea0fb 0x3c843e48fad087d 0x18bc51d8f230d8e)) (q (w 0x12d429c90d907de 0x75c63589be9477 0x3c8c4168a4d0372 0x103457b50c987de) (w 0x221c4df81750942 0x45402b806f0c1e 0x26a426e84cd0a1e 0x1fcc59489e4a1b3)))) (q (q (q (w 0x43e629c8b298b06 0x43ee1d8803f17bd 0x1a3c16185e50dc5 0x18ba87eca9313fe) (w 0x295c1e050c7a18e 0x394462e50ff8b86 0xcec87d90f8a203 0x292652489d6a1f3)) (q (w 0x38b287dcc0307c5 0xe45bf4e2d896a 0x2792881c40f1812 0x32cc7da8fad13f2) (w 0x34c06d8f210e3a 0xa841f791030a6e 0x32cc2685105896a 0x54e0a9814aa20f))) (q (q (w 0x18fa884c2b512e9 0xbec0894937926e 0x33434a901ca217 0x19c4ba82b50246) (w 0x22a417d8fe92216 0x407607f80f501b2 0x43c416c90fd0f39 0xa84362833b096a)) (q (w 0x431c83e50f186fe 0x43c4362833b096a 0x25cc0f5901d1272 0x17a280ec0ff13a2) (w 0xfbc876874d0dbe 0x3d243f889ed0bb6 0x167c71a45e9896a 0x27442f48a7ea0fb)))))) (q (q (q (q (q (w 0x17a607f80e31b4a 0x216a53fc3a116b5 0x174c09390c7894a 0x43c67bb88e104c2) (w 0x185c4128cff137d 0x43f61f78b570fd2 0x18dc87e86471369 0x31942e586670d02)) (q (w 0x34f484d90f10a52 0x99453f8221096a 0x274c47089a90b3e 0x254406c88a9203a) (w 0x184a2f4c5e901fe 0x28ec4da90f71e92 0x2cfc49c801901a6 0x25cc25a80e301ea))) (q (q (w 0x184e29c80ff0676 0x34f64e98fd121f1 0x407617d90c91b49 0x24e451d90d91369) (w 0x3fc19d8973203a 0x34f430985390b62 0x289c76b461381fe 0x184c2f44a278fe6)) (q (w 0x216a2f4c9d112a2 0x36842c986138956 0x22a251dc5d70ba2 0x2d544544d3d81b2) (w 0x7ac51688e101b2 0x17a407f8297075a 0x407607a89388bd3 0x17422f4c6210bd1)))) (q (q (q (w 0x49c0a4509b8b3e 0x43661d38bd2a193 0x3ed287bc34f07a9 0x104c7d250f98ed6) (w 0x442477750fd882a 0x742194eef9fd2 0xe601c84349fd3 0xe2884c097016d)) (q (w 0x103c3fa8b7f0f9a 0xdf40e54039a10a 0x442e7bc88688397 0x5a274dce9b13c9) (w 0x3d4771510da1ae 0x3b8e2b2857b05f6 0x12d45ab843d0b15 0x41842f486dd01fe))) (q (q (w 0x12d44e99049137e 0x15ec47089730bd2 0x92a2c5c8a91352 0x343c2a686830582) (w 0x42fc3d9887116ae 0x27f43bd8a5313da 0xdfc21f82d90f3a 0x211c2c585890b0e)) (q (w 0xa8401c8f211002 0x174c24c8ee31272 0x12d406c88a90aca 0x25cc2f486dd01fe) (w 0x216a01cc9a90af6 0x42ea125c5510ac2 0x23840f58951145a 0x22a42b290f08b17))))) (q (q (q (q (w 0xe4071857b01b2 0x17a407f89a90b16 0x25cc88290e68073 0x72420a8b7e8b17) (w 0x33a42c589389dc7 0x274c2f486cf0af6 0x41922c5c0ff0b06 0x23840f58951145a)) (q (w 0x28d46e4865ea0c3 0x2aa44e98c47137e 0x13443f687e30ef6 0x211c659843f07ea) (w 0x39c79082a112e6 0x24e4830858b09c2 0x15f44e986cf19d2 0x15ec01c85830b02))) (q (q (w 0x25cc2f480ff096a 0xfd617d8bac8073 0x24e22c5c2a1112d 0x10dc02b858b07ea) (w 0x1fe43fa877b0f9a 0x126401c89d313ca 0x17a42b283ef0ba6 0x26a407f80d91152)) (q (w 0x1c740cc8fec975b 0xa848818bd11d36 0x412449c8245137e 0xfbc5d683a52132) (w 0xe44708973096a 0x17a42b280db01a6 0x26a407f80d91152 0x3bbc86589be874b)))) (q (q (q (w 0xfd407a8bad80ae 0x2a541f788d1096a 0x1fe43bd858b1272 0x167c07f89d313ca) (w 0xe964d48039074a 0x28b406c8e8b1151 0x7ac1d283f592a2 0x44a1d2c5e901fe)) (q (w 0x234617d88d1175a 0x2cf421f8f790fe1 0x26fc2ed840d17ae 0x164c42d84550c2e) (w 0x39c790851521e2 0x234449c82a106fe 0xe44b984b513a6 0x36445485e90aca))) (q (w 0x26a41d280e307de 0x238485948d181fe 0x23441fa4bad81c6 0x7ac06c88a9175a) (w 0xe944d485e901fe 0x74b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6287759922768338584462920419164164),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(28,74959636293041014874759253),(33,999917878559064214),(41,126457663250599),(58,15385147562957692182545),(69,7121271974300468134045),(80,8191282194922742087814),(82,673457819261027554848290226184),(85,1139529467276435661),(98,1270064574820999191),(100,77078356160925530878091426),(101,116010960257179),(110,2435204420304654876676),(127,761166616981053492),(143,155035032059931),(144,9261373529272213880982),(155,29319919527907518755242016),(166,990895284665163916),(169,990896933999714455),(170,1004423673720004748),(189,28317776298909169624835092882556359134184931999748),(190,1008923427472842921),(191,118760209195141),(192,1333140808999944228),(193,1139516820946133041),(206,10773132750418941878276),(207,10773348923201055662084),(208,10773348927599370608644),(217,810742502202318980),(218,1026915284316102788),(219,1026919682362613892),(222,2150190453584585897409895756611588),(229,727939573106564261282660540422),(230,10847144912193109417990),(232,7305698876042572267655),(233,123709823844497),(236,1040449722765156487),(241,4990062091780815668180820811907206),(242,1035927981531660455),(243,1035923583082487942),(244,1035927981128999046),(246,6491138615640223706682639711019045),(250,30527590802285351592599560),(254,1035925232752582793),(255,21104030009139818081447655068085469228),(257,38387195256937462955900969),(258,1139536064345972893),(259,1873554075674099734),(262,38388006913697049289048124),(265,38085074311363111413989420),(268,31132127499068961018159112),(271,115759333124481663594061846),(272,102266259734690),(275,3523920656794282455378659620871217677039009815),(279,1139511872942645421),(288,130306893258909),(293,1139547060267884750),(294,767611684168205080125381959686),(299,8301971695703124467847),(300,3456788386828252150479121295447848218536230916),(304,8191345249716041629846),(306,140202632142998),(310,14610298719827592028177),(313,9335079443514820132892),(316,1176501089039917271056484411686916),(317,32038895664264827462058000),(327,869296994543485073),(328,106115355779234),(330,122055858176063),(341,262462330902642123870004674578),(348,837769598330101906),(361,3394583760616229994504),(367,31133049957874784706674695),(369,855785096552431766),(373,2892073),(375,7932969250889076744342),(376,101717107875892),(382,614065412278549587094468706369),(394,1396149423549374502),(395,108210298300744259745538086),(397,126035017979635242799349786),(420,309521885785527021147976441885),(423,869298643609600157),(427,1139514621251829917),(439,1135012671898681519),(440,1135012671898681500),(442,19647332212727234408218646),(451,38085074315869460290191404),(452,2435204420304990420996),(453,869299743725289634),(455,1148524020670759074),(456,262470492295739758674184388614),(460,1148524020201029807),(462,105015642783906),(463,1148522920622260386),(466,74959636293041014941868117),(472,38388006895679902000398401),(478,1117016417613070540),(482,11437445230550093045801),(484,140204511649982),(491,80273342496835),(496,887298196832829572),(497,896305396087570564),(498,950348591616016516),(499,124804368744580),(506,76473708436840925802962984),(507,13134536697925339521029),(508,11953940565911115702276),(513,116561924366468),(514,125358017388676),(523,12027736550504854511622),(528,126458200178887),(529,117661570228358),(530,126457663250566),(534,3925393993460900152008914985959744617966805001),(542,12839492374438441771036),(543,15053020595190753755202),(545,923326993851793540),(547,33551602663459632861003820),(548,932334193106534532),(550,56829324605287432133439569433671221335),(551,986377388634980484),(552,1391668916015259686),(553,119860593524899),(555,14021056788617746849869),(561,126034501605920164077404172),(564,1491011),(568,9408979024651333779644),(573,2150190464163756914855505880842276),(598,1013429776952729733),(613,981902380739747986),(632,999917878962077846),(635,981885336094474395),(650,15101296847),(651,129661795582611912733114394),(657,123709756735643),(658,122060287959175),(665,32039965697034236815712262),(678,7221399462647764378350742264905756),(697,1135030266232471708),(699,16711868599),(700,3726656681889508229128),(709,11437553318590417379350),(750,262473515126851682402793218114),(752,15436906723),(756,1135000021944164437),(769,1612349146651181143),(770,1612345298024652847),(773,16040648838),(777,1117016417277452494),(780,123709958062225),(783,14496743433),(786,89767428043307229095829545),(791,37783433323425292444385340),(792,1396149973305188390),(793,37783433354955438108090450),(794,11363649245956354228265),(798,1639378441399468076),(799,1639370194458083372),(800,1639378441399271468),(807,1148557008569901229),(814,1648378493358686254),(815,1648386740299874350),(825,1144045712428351662),(827,77078356160925530878050466),(831,122060287959238),(839,1878068121400131634),(861,4686036005155699957847),(862,1724914395572043824),(875,9408969986663807099036),(877,1144052860663316666),(883,14020088505352482938909),(904,140203706269886),(905,1135032458745126981),(907,1751936540138848260),(908,3481897),(909,1769950938648330244),(910,1787965337157812228),(911,1860020734655873062),(912,1751958533056086060),(913,1823994134176776196),(914,3318039),(915,1842008532686258180),(916,945855437886111891),(917,15385147558010427047996),(918,11437553318590417379366),(919,3800452665381587591190),(920,79404835863474585599455221656684129098040165739833887381638184998),(921,3547445),(922,869298094524981415),(925,3481873),(926,3547409),(928,3252501),(929,3318037),(930,3350805),(931,3186967),(933,3252503),(934,3800484193329906098198),(935,139104060145843),(936,3350807),(938,3318043),(939,3350811),(940,2629917),(943,3318049),(945,3252517),(947,3350821),(949,3252519),(951,17614096576439003012277370320161398790),(954,3547433),(955,21103644618596734156301656859731222557),(957,3547447),(958,1769972931565568044),(959,124826092160020613624643610),(960,1783483730447679532),(961,14352044320389790793794),(962,1819512527466643500),(963,1842030525603495980),(964,108210298332287599078989862),(965,13691822245),(966,14499618272979467206722),(968,126457663250575),(969,3121461),(972,71951727107389222510579413653704220710),(973,2150158273491163044391432973639684),(975,3137847),(978,136901480063140),(979,14942340130748496445506),(980,126035018123768025208995866),(982,3350845),(983,19647332181198188725927944),(984,80273342496875),(990,3547457),(991,3252549),(992,218259904036963),(997,3449161),(998,3481929),(999,12987079838376689066064),(1001,3318111),(1002,224307217989731),(1003,14610298737421724516418),(1004,756685010740740136),(1005,1026900988382969956),(1006,954843394345042004),(1007,262472305868950137102397882384),(1010,3579082725450534387744),(1011,3449173),(1013,3984951634066867372068),(1015,1112492474403037348),(1017,1711437685778513980),(1019,1531274456680013892),(1021,864771401797632064),(1022,1134987379439861884),(1025,475426708082689692630238118044),(1026,1143994578694602878),(1027,963850593599782998),(1033,3514721),(1034,819735405523927094),(1036,1035908187637710950),(1037,1008886589873487968),(1038,810728206269186100),(1040,15385071001765033975876),(1041,3449189),(1042,3481957),(1045,2941225),(1047,3449191),(1048,3481959),(1057,125358017388681),(1060,8523251547150365327510),(1061,1860053722890649650),(1062,13134568224770857803817),(1063,15385039458423552778281),(1064,1139534415280120018),(1065,1134992872366907445),(1066,8412544059460740776073),(1068,1148538865957093533),(1069,136354073264332),(1074,3137857),(1075,136351724003460),(1081,1950141655940522034),(1085,14093884496543895789647),(1090,1531292598890307652),(1093,139101979811997),(1099,11437553318590417354774),(1100,1139548160584810669),(1107,15385134050510213890067),(1111,106115221553213),(1113,12617996332616565317651),(1115,1121518367436087446),(1117,122060555919507),(1119,136354878750761),(1121,77075810226508334890238102),(1122,140200686092433),(1124,9408960992110882447510),(1126,99517144940689),(1130,139102919524565),(1132,136901949841589),(1134,1035926876180766772),(1135,1878069770868924493),(1137,7969961822626411634854),(1139,1585320401322909713),(1145,119998505593084561080893444),(1152,1531292599561445461),(1159,1144039658134085701),(1166,1540300898462031959),(1171,7674768869354344947848),(1172,9187514495383337353363),(1179,32947139744644019507281964),(1183,923334691171475592),(1184,810733703222796349),(1191,2150098845719447346883892655210500),(1196,1013431976714764495),(1198,1148541614803321039),(1200,7859263343234412232836),(1202,8117540287060575830148),(1203,1139536614907093149),(1204,824251100920053800),(1205,11806353092076257116189),(1206,9076798003793396162695),(1207,38386863152510234679238678),(1208,15237506057473788264470),(1210,136349240836228),(1212,19647258416744840498020384),(1213,67),(1214,120960574963781),(1220,10920927390935567114248),(1228,11806776463426780045344),(1235,115461003124883),(1241,117110270566547),(1246,1720444884026400827),(1251,122105418945716624359235621),(1253,2535563670948496279326200072478766),(1255,17613609726801645310645872814238875652),(1259,1540287703718486098),(1260,12618036870511105556559),(1261,1139547059999383580),(1262,828761848849604741),(1263,9076653869361651949718),(1264,140204377366732),(1265,1720444885033271358),(1266,1540282755446382614),(1267,95118830051482),(1268,77078097798422107887255709),(1269,1720444882952806462),(1270,3416421),(1271,108313439240333),(1272,106115490029746),(1273,118759605198983),(1274,9408812373322977894598),(1275,3383639),(1276,2810185),(1277,3800452665382459850760),(1278,3383607),(1279,3416445),(1280,37782916796576829731733536),(1281,37783433354953239219109968),(1282,37783433354953239219109920),(1283,37783433323428041827393568),(1284,860283745827127432),(1285,140203706269907),(1286,4612235510912603635741),(1287,13023973324872827199510),(1288,14647106653327127003140),(1289,1116968033194614833),(1290,1013432525396541492),(1291,1711436585126060123),(1292,138003475005653),(1293,1139540462862532821),(1294,140204713017564),(1295,9371810785588281720979),(1296,9408839395470833500310),(1297,140202229817554),(1298,3383679),(1299,314474552489432276284576596023),(1300,103364630306956),(1301,10134519894),(1302,12415664168),(1303,8707854093673433104436),(1304,1067452076055625780),(1305,106115691282594),(1306,1612349146651205702),(1307,2892061),(1308,140204712886460),(1309,136354543141080),(1310,3121473),(1311,29319919527919614859411478),(1312,311992929939422362203222278210),(1313,3137889),(1314,38387453493361538668937248),(1315,12415565864),(1316,4058747622509366665298),(1317,1711436585125765173),(1318,1148519072331514006),(1319,13135613059886018633764),(1320,1148519072331612310),(1321,3416405),(1322,29319919527919614859722784),(1323,2892097),(1324,1445708813008764960),(1325,1391648023146627120),(1326,7932955736791659724950),(1327,115465033918161135642271766),(1328,792725353370058887),(1329,140204713017532),(1330,14093884496543291547703),(1331,1724914395571945504),(1332,243207025469734916),(1333,2629943),(1334,135802304004277),(1335,7121280983149191700642),(1336,106115490054313),(1337,1139516820342235293),(1338,139103590645948),(1339,262470492037476332793191841836),(1340,136903694934200),(1341,136903694680247),(1342,103366442524819),(1343,1148539963320803478),(1344,140200686059696),(1345,139104999931965),(1346,14765711573),(1347,68916889132204192324452509),(1348,3449175),(1349,262468981064678267941168398340),(1350,118761685786807),(1351,1139529467276443805),(1352,105015844151461),(1353,3416373),(1354,12416524342),(1355,139102986543292),(1356,139101979771037),(1357,626454486181141332858879230020),(1358,139100503318685),(1359,21103644603738430964414112925221240876),(1360,3579082725450399875080),(1361,3514709),(1362,139102985756733),(1363,1013428677844189334),(1364,3383655),(1365,2941285),(1366,1720444883154198590),(1367,1013429776952918153),(1368,1607841698397339686),(1369,9335052421375286984858),(1370,9335065933273479381197),(1371,140204444418232),(1372,140202833805520),(1373,314467903397401868480129982505),(1374,9224371956933029240979),(1375,118759605215397),(1376,115465033918152339079282710),(1377,968375085894385718),(1378,631424380225586124581655298180),(1379,1139516820946288797),(1380,19647332235249081842450464),(1381,3121509),(1382,1391681012522254396),(1383,14020097521897922011165),(1384,314474552304843223513463930918),(1385,136901613240372),(1386,1121512867863625782),(1387,11437553318590417354790),(1388,1855518784765788192),(1389,38385793119740276106379296),(1390,38388006873149807692054560),(1391,9408947493957323702462),(1392,9371954918370892693659),(1393,76775054650753708889129102),(1394,37783433282875301464260644),(1395,37783433305389451108974621),(1396,314466088827936701284025155613),(1397,311994441502525245713119985710),(1398,274854729019115366590001463342),(1399,21103746043025664075431042373938323519),(1400,3137879),(1401,1724930340168548422),(1402,2892105),(1403,3579082725450534092808),(1404,31133418946813199999303688),(1405,1148557009711120606),(1406,38387896201690914952200230),(1407,7221379674953011468425913254453316),(1408,1032498819066746063026261762116),(1409,1139514621721690274),(1410,3449129),(1411,117112082825309),(1412,1724948484660625468),(1413,1589839396126556220),(1414,37783433305410893599178784),(1415,1387141674270367780),(1416,1603349094557589540),(1417,101167352160420),(1418,12618144956902162448454),(1419,11437445226701466705942),(1420,139102919516317),(1421,1396149973036736550),(1422,13134536697924198768681),(1423,38387896215219308503482400),(1424,76774980764688875326193806),(1425,2695479),(1426,9076626847213997539478),(1427,1724931989905834064),(1428,314474552489432276285918773270),(1429,3514711),(1430,869298644079460514),(1431,10920927384338698674214),(1432,136903627808952),(1433,869295895434510493),(1434,1589806406750928928),(1435,29319919527907518889558048),(1436,1531274456545656883),(1437,1139547607808778304),(1438,1540282755446382662),(1439,16644235396),(1440,19647332235247982129479712),(1441,37783433305411993916112928),(1442,38386973855493775927328800),(1443,1477236208484065350),(1444,1148555905367113890),(1445,28412966863738020437475350),(1446,3514697),(1447,163282174902280),(1448,2951794330158475034632),(1449,1108005919353659542),(1450,869295894964748445),(1451,1531279404817883218),(1452,12986944723789992796192),(1453,999903583431532694),(1454,74357424381469331744735382),(1455,1026919676791791668),(1456,7748194942241065255946334895611948),(1457,1026920776303419446),(1458,14020088513049064480837),(1459,846777897297813668),(1460,1612349146651205719),(1461,114861087508179586625601596),(1462,38386973832974677137874966),(1463,851279847053607069),(1464,3984951637364395507720),(1465,262474118076930293647676858374),(1466,101167217918125),(1467,990895282651799685),(1468,9076770979996205891767),(1469,1720444882952634419),(1470,12544222866021097775172),(1471,26297162157928486757777430),(1472,56494056017969720086977077815275651095),(1473,1148553160883396798),(1474,1148557009711120574),(1475,1441256888481579040),(1476,6715317457704702353462),(1477,1396146124611698710),(1478,118761551708253),(1479,1855536379099578400),(1480,38388006873149807557795872),(1481,10920927384338228887560),(1482,120958896808083),(1483,7674638263315883761806),(1484,1711436584052031539),(1485,29319919505397767626555414),(1486,936843839980814476),(1487,1031445275444158597),(1488,9371909852130196578344),(1489,945853788819996819),(1490,1148553160883421371),(1491,1445708812874547232),(1492,29319845686888028522807328),(1493,309521885785499986357414895657),(1495,936828446616682629),(1496,9076870067985174544455),(1497,120960977436829),(1498,1396198901304148006),(1499,1540287703718486067),(1500,999917878962200759),(1501,1585320401457348685),(1502,936835043887792261),(1503,9298023808193998979227),(1504,623988277804311466755734347916),(1505,113260906021007),(1506,11806208974137992675345),(1507,7084252354570109820981),(1508,120960776314949),(1509,8302025743849005637831),(1510,37782916814591228576940092),(1511,118761685950660),(1512,3800484190580992409622),(1513,136901949841586),(1514,1603340847750209572),(1515,4685936913318104653886),(1516,869295895300292753),(1517,76473782494089831186342066),(1518,136904298913976),(1519,382835658697400326),(1520,106115221610671),(1521,106115624272017),(1522,936845491261546632),(1523,3137895),(1524,1121531562246709432),(1525,990895283725639825),(1526,106115624272045),(1527,1607853794636169276),(1528,9408979025199076122786),(1529,9076811514592278274246),(1530,1026921332502495364),(1531,3800470670435120627720),(1532,1148555360443572414),(1533,1062975421308764229),(1534,1139516820946346146),(1535,106115221594285),(1536,31133455808773400576704534),(1537,9076694401758298259591),(1538,314470321470415540720478142508),(1539,13209409044479757443110),(1540,3210102801381992759303),(1541,569516195697485668369336287366),(1542,30528992921485734199197732),(1543,972878686729945221),(1544,123709555400911),(1545,3984951637365872042066),(1546,139104999022653),(1547,123709554417745),(1548,136901412290614),(1549,106115490054306),(1550,123709958062287),(1551,123709555400912),(1552,1013428677374484637),(1553,1013431976647655581),(1554,1013430327178879133),(1555,12987070831177568526368),(1556,12987070831177568362525),(1557,8781474434586324025489),(1558,1139531664621764789),(1559,626453277144533167396390322244),(1560,102266125434927),(1561,1040432681274720431),(1562,9224227824150620029085),(1563,9076811516241478590614),(1564,846777897163235461),(1565,120958897053853),(1566,139105000005820),(1567,9076770979996205637767),(1568,1035945576267300947),(1569,1139516820946329762),(1570,1148524020201070754),(1571,140204511650014),(1572,1477224662806372369),(1573,31133049957874784706805782),(1574,999903582626168977),(1575,9298023808193663434908),(1576,1031425481885761669),(1577,1148555360442638399),(1578,125358822826131),(1579,6789217068525882196125),(1580,9076626847213997645974),(1581,626473526762809314453939830934),(1582,1612349146651205670),(1583,9408852906269715611783),(1584,15975173135897138167840),(1585,999900284628361366),(1586,1117016417478754461),(1587,1013406682913538184),(1588,990895283188768901),(1589,1612345298226176038),(1590,1116971876787560489),(1591,9408947493955041632418),(1592,869295894964830370),(1593,1878056575655616589),(1594,139104999932113),(1595,123709823844447),(1596,1139516821281816738),(1597,188571613446152),(1598,972894631594369157),(1599,1112507869512007813),(1600,14497022135),(1601,1720444885033402430),(1602,9408947485158747242658),(1603,1148555360443547711),(1604,17114259637),(1605,9335115476717939490980),(1606,9408947485157673500834),(1607,125355601207437),(1608,14430150852),(1609,1148557009710989502),(1610,103366643876021),(1611,13208364209366676987945),(1612,77075957791451526288654493),(1613,14905541226988472623148),(1614,9408979010357816631458),(1615,118209446625427),(1616,118209647952019),(1617,118209647976595),(1618,56498842713681530262198909688802091049),(1619,38388006895683750760792096),(1620,4685909893919564873760),(1621,1396163717401862163),(1622,1531277205727518788),(1623,12987079838376621506589),(1624,140204712845502),(1625,123314344747336099095494722),(1626,9408956492909435797708),(1627,139102986404027),(1628,13208332681418425950249),(1629,136354408882380),(1630,981897982156210240),(1631,1396183508611162150),(1632,11437229051169969717255),(1633,9372085538152712339582),(1634,140200686092464),(1635,779215654804922503),(1636,208924121587772),(1637,8412706206641659805853),(1638,208915598762076),(1639,972895730905170070),(1640,1711436584052072507),(1641,1062963875161702575),(1642,9408965508355497582782),(1643,9150580475938649784477),(1644,136353871487108),(1645,115464222261428487545389103),(1646,1148524020133838998),(1647,1720444882952527919),(1648,37480722203628425615786028),(1649,37480722203630075017445425),(1650,37480722203628425615786033),(1651,1639378441399271473),(1652,140204712902839),(1653,195720251220004),(1654,11437229051170506792998),(1655,106115624304809),(1656,114859759342597481028755488),(1657,13134545706772720951337),(1658,1612345298024325127),(1659,1148557008301392053),(1660,1612345298024915023),(1661,1603336999258062853),(1662,1396220891536703526),(1663,1603340847884836932),(1664,119687567288490562035482690),(1665,1639370194458026028),(1666,968378385771675814),(1667,1139531664621740196),(1668,37480722140567033904218156),(1669,210015244607582),(1670,519972560299795235629690440237428496515116),(1671,107606942186589563183054925),(1672,140203236507838),(1673,1612345298225651719),(1674,139104999932013),(1675,115465402853049207104331808),(1676,1477234009393643528),(1677,972894630118359221),(1678,162730472685573),(1679,1026940575633997924),(1680,1148555359436914878),(1681,1720480069539807326),(1682,107603732989098577844019268),(1683,1139536614101786781),(1684,1783486482179801134),(1685,195720251220036),(1686,15385147574503235821645),(1687,38388006895667805359087654),(1688,1148557009711014095),(1689,140204712624301),(1690,140204712566957),(1691,113811265822860),(1692,127008023109777),(1693,269902968788186869195566759980),(1694,136349911523381),(1695,76471494859125663271723153),(1696,14905446628855839596585),(1697,981902380337037398),(1698,3579091739247529984008),(1699,38387896201692564689485856),(1700,1950094376940568608),(1701,1531274456948449348),(1702,1589840494832894014),(1703,38387453479834795660148768),(1704,1139547059999326365),(1705,76473265944715673285705885),(1706,9150557956290641444996),(1707,31133566412661804285370376),(1708,31133566403654604560826376),(1709,1139548711078707404),(1710,106115624304785),(1711,13134536697922923634724),(1712,9113718511887164285096),(1713,1720506457818873950),(1714,7674777876554807648392),(1715,1720480069539577939),(1716,1004406081533894796),(1717,1026939476592181380),(1718,609136019573626447386241253544),(1719,113809185407112),(1720,139103590383803),(1721,9335178503470605254818),(1722,107606942186586264648056868),(1723,38388006895683750760775712),(1724,1026940575633998021),(1725,8412697201091874013390),(1726,2941239),(1727,1148553159809269922),(1728,122408425186410819356295234),(1729,136903425572948),(1730,4685896367176019271718),(1731,139654687866982),(1732,886454532439467932373360123940),(1733,16710983782),(1734,136904499314788),(1735,1535794549719973938),(1736,136902083395648),(1737,1121514519011147972),(1738,136903627808964),(1739,136903963369685),(1740,1400689310483333182),(1741,8781690634857772146854),(1742,1004420928095387712),(1743,9076626847213796114471),(1744,123709823844559),(1745,9297978721614351212598),(1746,16644382820),(1747,869295895300309149),(1748,19647332235249081641205782),(1749,120409140994188),(1750,1589797059492626440),(1751,968389929234120836),(1752,38387896273767753061204000),(1753,1720444885033402462),(1754,990904630581108881),(1755,140204712829133),(1756,114360954527884),(1757,140204511772847),(1758,792713258406576263),(1759,12987985061900917964832),(1760,1603350193599430733),(1761,130307430326404),(1762,108211847827261846859669536),(1763,4259615216634621982953567524988459607602421804),(1764,11437445232199360462895),(1765,11437445226701466550279),(1766,1612345298024800335),(1767,1765480330611507246),(1768,140204712845487),(1769,936845489248256133),(1770,1148538315999994054),(1771,8412683654553561759844),(1772,14020088513050138124341),(1773,131407076188294),(1774,16711868600),(1775,136900472766504),(1776,1585320401456857105),(1777,62871669684270893469147278),(1778,9408979019151762096290),(1779,92369111253032),(1780,619044376919506660841263349906),(1781,136904298660023),(1782,1139534415280120004),(1783,139105000005852),(1784,136900472782888),(1785,136905708282040),(1786,118761685713079),(1787,1148544911525945506),(1788,126457663250569),(1789,886396201694690895436865437737),(1790,140204444491960),(1791,9076770962951963558023),(1792,1603411766250586180),(1793,9076798002144061571255),(1794,38388006895683748747452445),(1795,139102986404013),(1796,37782510954696409440813088),(1797,118759605018757),(1798,6752265018737953939496),(1799,609136020532996765652402487430),(1800,136903493329064),(1801,756687760258048040),(1802,118759605018759),(1803,26296571794562482897608708),(1804,56494340006370119198565039343111938054),(1805,14497022087),(1806,309514329740872988338164072470),(1807,14497276088),(1808,8412544059460740776068),(1809,7674638263315883761800),(1810,120960977641668),(1811,1860047126156328998),(1812,1148555360443670750),(1813,136901480038575),(1814,3800484194429753286741),(1815,5152148024963456504588312125120552),(1816,5050931584468169460148516778680360),(1817,309516143240291881925116133414),(1818,140202632216759),(1819,101165137272965),(1820,9076770979996407218326),(1821,130857722839121),(1822,1540287703718486038),(1823,968378385838825638),(1824,732917934022602877949127720968),(1825,37480722203628425615786021),(1826,1148557009912316094),(1827,58337681405932864185581713),(1828,123709823836373),(1829,1035925232349929606),(1830,1121490876490883204),(1831,226504764604424),(1832,1616862093402554430),(1833,6973648462321869226120),(1834,4612122917624860639254),(1835,9335047902374241239068),(1836,139101174407337),(1837,233650919079944),(1838,1400676115538296870),(1839,1603336999258464292),(1840,14497276040),(1841,66498779337639293068157062),(1842,123709822853201),(1843,103670074941846170930438166),(1844,609136020754362200886062203014),(1845,12986944728738600329245),(1846,2695489),(1847,17114579119),(1848,123709823819986),(1849,123709958094993),(1850,1013423728363954326),(1851,125906699329705),(1852,17114521813),(1853,140202833731774),(1854,123709555343567),(1855,1071986467646464175),(1856,999914030134444182),(1857,8302034751047723368598),(1858,3579082718850914066440),(1859,8523368657784919343254),(1860,1139540462862344349),(1862,9076798003793396162710),(1863,1139548159443738781),(1864,139102986346669),(1865,1031445275242807429),(1866,140203706294462),(1867,17114456254),(1868,9335178530960543547549),(1869,28412966877252667945926678),(1870,140204712624221),(1871,140204713099439),(1872,1607818055877279780),(1873,1121515068766847160),(1874,9076770979996205965462),(1875,136904298659990),(1876,136904298733718),(1877,9408979023552828940388),(1878,136901815607474),(1879,16711868609),(1880,1400686560898859058),(1881,1950094376806252576),(1882,101166412357777),(1883,118761551708365),(1884,7261984150550986895125064903589929),(1885,19647332235249081641074710),(1886,11806208975237504303121),(1887,14093884498192558989367),(1888,136905708208321),(1889,15385134050509878386741),(1890,9335065929974743187652),(1891,1013428677710028996),(1892,9076798002144061571207),(1893,16711868585),(1894,999917878962151559),(1895,75264118773202451481403598),(1896,1860043277261791270),(1897,123709823844557),(1898,13245334237813953413158),(1899,115457101809195093984813111),(1900,122055857528847),(1901,139102651064477),(1902,7121289990348714901666),(1903,1130525566757953671),(1904,1013431976714764493),(1905,31133049957870936080433159),(1906,9408852908468806017232),(1907,120960776315027),(1908,31133566511758590756814889),(1909,140204712960188),(1910,9076626847212990808211),(1912,1441256895997812796),(1913,7932955736241568268438),(1914,1139536056761712694),(1915,140204712960220),(1916,990910679572619397),(1917,16711852215),(1918,136905708183736),(1919,7221379694600490647091747077374020),(1920,8080619758073603604627),(1921,15385134050509878370341),(1922,1148518522240155798),(1923,180329101443140),(1924,1148554259522584733),(1925,11806479192865823432736),(1926,981901280825409620),(1927,9408654726442077364369),(1928,69823657410009289765077124),(1929,990904628500709521),(1930,1013422626637562001),(1931,314474552489310664250559447078),(1932,886464203846024866999950450725),(1933,2576128490155799620174094440783916),(1934,38388006945224996063715360),(1935,38388006954232195318456352),(1936,1842018981268332550),(1937,15385147560759206117436),(1938,959366236768223379),(1939,981889732597473426),(1940,93702007797182400056147986),(1941,9335178522162974015650),(1942,1315079681447624741),(1943,14496628871),(1944,8191336267255731339399),(1945,136903493566660),(1946,136905775292612),(1947,140202833797265),(1948,14020088513049064284205),(1949,9150593984538441351318),(1950,14564368470),(1951,15385147558008279416877),(1952,3800484194429417340950),(1953,37783433305411992103944221),(1954,140204444393656),(1955,136904298651829),(1956,1540287703248683030),(1957,828762948495523990),(1958,1013406682913554568),(1959,140204712763580),(1960,139103322169557),(1961,116010826244260),(1962,15237573608719084118071),(1963,936844941103079560),(1964,1950091627557437476),(1965,1148557009174192318),(1966,140204712976574),(1967,16711868597),(1968,4686022490505305563183),(1969,31133566489222998084861974),(1970,1860047126156558374),(1971,9408839397120100843670),(1972,1607840598483181650),(1973,93089686470811945632407588),(1974,16711950519),(1975,1139548159779242141),(1976,1387212592636117028),(1977,138003474981060),(1978,2941237),(1979,123709957972125),(1981,7748752081750438496603893685411872),(1982,1396163716931960851),(1983,15385147574503101579341),(1984,1139511872942538909),(1985,12619050174929571536904),(1986,732948758531360015135107252228),(1987,118761685713043),(1988,123709353820296),(1989,1148555359436914863),(1990,14020088513049064382509),(1991,549710667369995814319500083332),(1992,1720444884026613847),(1993,2576128491667288936085707345477676),(1994,1585320401457225760),(1995,1121532109115932726),(1996,136903760986196),(1997,8412679160296561352741),(1998,262470492295739762522475372550),(1999,51177306242105847302383458256748167174),(2000,1148557009912447198),(2001,1008926177124515936),(2002,262470492037476332790507159556),(2003,999896435800588430),(2004,122105418783589787157012521),(2005,1000352269719158943043713048608),(2006,1477234009930588228),(2007,123709823836368),(2008,562167573797974272427183335774602568024070),(2009,864795044384989340),(2010,119687567288493311217205314),(2011,1031424932129947781),(2012,1648378493358686271),(2013,9076870067985173766183),(2014,13134536681430517702697),(2015,14429913224),(2016,14093884498192760496190),(2017,10920927384338698674184),(2018,1013431426018943123),(2019,1139540463197888669),(2020,15089914069593136472110),(2021,15237582618667923464254),(2022,31133566489222998084886550),(2023,11843381709105365966910),(2024,4686035998007800537143),(2025,1616848897383784530),(2026,1711436585126027349),(2027,3800484193329906098217),(2028,13134545706773861802025),(2029,130881457447797740938911782),(2030,11806208970290171781152),(2031,14496702599),(2032,7711153400711058325512),(2033,1612356293946564646),(2034,1477224662940590097),(2035,15237474527328594223145),(2036,1477219165248200709),(2037,119989097627488584571437060),(2038,119687567144360528807575596),(2039,484582695578117067356493724478569575399428),(2040,945856537599066259),(2041,11806353092076256960529),(2042,14647097636781151109126),(2043,123615875086332472095555588),(2044,140202833838225),(2045,14020088513049668362285),(2046,732949363068065805943653335046),(2047,103374078441400680801665031),(2048,14093884496544365289527),(2049,855786744074911886),(2050,11806208974138462560295),(2051,140204712976559),(2052,8412706195644597207197),(2053,2150158270771006118239627001348102),(2054,262470492369558261266127536146),(2055,623990696688986379089479696412),(2056,1148524020133937302),(2057,945862056898437423727169757278),(2058,6896281735733863701920085933531142),(2059,162730942472197),(2060,227056332455986),(2061,970634455073768626038872539142),(2062,16644235318),(2063,100065692647478),(2064,10920963408737201324040),(2065,319785261900906500),(2066,567643495045227736528731702888108222873628),(2067,106115490054327),(2068,7305658333200229924999),(2069,140202632208552),(2070,9334903781686459678748),(2071,119688268305299409180672066),(2072,29688357502980),(2073,76473007717346079250292900),(2074,14020088496555383365692),(2075,8781505959233355653262),(2076,140204712976577),(2077,106115490029732),(2078,1643850149081956356),(2079,1148557008100139191),(2080,7261870199318850177467665080557609),(2081,940944446718610369150523506732),(2082,1477228511097069575),(2083,13208364209364596613161),(2085,1333162807554023462),(2086,981897982156111924),(2087,122105418783589787358388268),(2088,981897982156128310),(2089,127005875363985),(2090,125356607971496),(2091,1135026966690889852),(2092,1035947774888738918),(2093,136901412306998),(2094,1878056576125411410),(2095,26296571794562483501629463),(2097,1026903737162039396),(2099,14497021975),(2100,1477224662940442631),(2101,981897982156013608),(2102,9408965512753543741602),(2103,9408979010358152175778),(2104,6789217066326187851933),(2105,1603340847884836900),(2106,1148522920823586978),(2107,7231862353554427674757),(2108,14020088505352482988085),(2109,114859316620739711664037924),(2110,140202833543351),(2111,14905446628856040955950),(2112,6198808639032118452264),(2113,9408979019701920637090),(2114,1540278906819895303),(2115,12349513891),(2116,1603338098971279396),(2117,140203706269871),(2118,140202632265839),(2119,9335115471767049879709),(2120,77078356052836940193742998),(2121,6457121613859492298888),(2122,5131994374424251515525739073044613),(2123,792729751416569992),(2125,140202833838296),(2126,783720904035377307),(2127,9335043388883439165585),(2128,14315123785353289572356),(2129,76472712479359561232523328),(2130,1148540514217754688),(2131,855780146803818641),(2132,981897982155915292),(2133,136901278089268),(2134,126035128804232467466305562),(2135,9408979012007419617442),(2136,11363649248705133297709),(2138,12396644414229773402128),(2139,9371648620262064889941),(2140,9683596973185151192461162452674113750462363746310),(2141,1139516820946231458),(2142,4649878254950370722153936976326051671744593926),(2143,15385048483766427336781),(2144,11363685274753373192237),(2145,123709958095055),(2146,67102135280663800927461526),(2147,1117016417277452492),(2148,120960977182860),(2150,869299194305134754),(2151,1107986675685302434),(2152,14093884496541143916583),(2153,3800484190580791099414),(2154,12080980020),(2155,1117005970977038491),(2156,140204444147890),(2157,631425893818114609917518667938),(2158,9408979025201693687970),(2159,9408978983966718836893),(2160,9408979023550211178653),(2161,1932099771653857362),(2162,1148555360577765478),(2164,1139541010806202530),(2165,9335065932723052249140),(2166,36876037982436770821087254),(2167,126035018155296520531378229),(2168,9150598492536651882646),(2169,38388006850642805812371511),(2170,2150158273491163044394182490865668),(2171,7121271971552024608925),(2172,89162190343223924555874370),(2173,609126650177158998776142250116),(2174,2150190460839210870385628521054212),(2175,29319845686888028388589600),(2176,38387896273771052065603622),(2179,8276064949556708862546436250173506),(2180,936862533758886024),(2181,14130777971496369930290),(2182,74961592098329422049026198)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cea468c64b0441 0x13742668bad81ea 0x24e454a8e8b8b62 0x27943fc877b0b16) (w 0x3a2a54ac0ff13a6 0x3d744df4e8b85f6 0x34c06d87231dc6 0x1e141508973096a)) (q (w 0xde41be87332162 0x279474d87f906ee 0x2a5474589390542 0x7ac1fa85e901fe) (w 0xe9401c85e901fe 0xfd61bc904e8073 0x3cec287820b0229 0x38c2d884dd099a))) (q (q (w 0xe66d283a50072 0x14546f784ab1ab5 0xe962b28d3c8417 0x15ec2c18ce913a5) (w 0x22e484a901e8bd3 0x188401c4a9580de 0x1fe43bd858a99d3 0x24cc7b689a29ab7)) (q (w 0x3a2e28685d49b4b 0x3bbe52989ed1dfd 0x3d2487687f10d86 0x3de62ed83ef096a) (w 0x27b487786c31dfd 0xd5c37a4eff94a6 0x15ec32a8afaa093 0x1fc44168b3d16d2)))) (q (q (q (w 0x12d42ed83ef1dfe 0x44a827c40d0d4e 0x3bfc07187c91e0e 0x12d42ed83ef1ef2) (w 0xfbc77f4f07881a 0x15b48514eff8bb6 0x419651983cea0c3 0x96284acaa91b11)) (q (w 0x39c77142598326 0x96421681f69dc7 0xf147be8ee30706 0x1f344058ddf0382) (w 0x1dec3ba8a531dfe 0x1fe43f887f513ee 0xa8425a8583162a 0x38c754442d881a))) (q (q (w 0x23e46ef8f792133 0x2aa482084e2a147 0x7e2820c9fd13ee 0x3aa402b889f0306) (w 0x41043b880d90226 0x428c0e08b7f01c6 0x188425a840d085a 0x3dba0c1c2a112f6)) (q (w 0x1a4435488a306c6 0x18544d1442d9be6 0x10b606c842d1d53 0x2c547c18fb1220d) (w 0x1e5c4fb87cd1546 0xa8425a878f0f2a 0x127421b50a39e42 0x3e0c3658fb1087e))))) (q (q (q (q (w 0x27dc42587cd162a 0xa8425a87e30fd2 0x18444504fb19e42 0x6ec32e50b39146) (w 0x21a436582d70e0e 0x134485e83910f3a 0x138a85ec8471966 0x42f4204849b18f6)) (q (w 0x15c7d883cf06ee 0x160c15084b50226 0x39c79080e301a6 0x3643ea90b306c6) (w 0x31ee4bd80e71e42 0x27dc5a68f831c31 0x1dcc3b8877914a6 0xca41ea826903f6))) (q (q (w 0x44c02b90a30586 0x31ec0ca82a1096a 0x31ee4bd80e301ce 0x1ccc1e782591ee1) (w 0xe0c3fc81bf0ef6 0x3a6c4f28b4b06ee 0x160c6f880d318f6 0x25ec31084b5085a)) (q (w 0x7ea0c1c1830542 0x18dc426442d85d6 0x31ee29484cf0df2 0x3dc60df840f16fd) (w 0xe0c12c82270585 0x1dec3ba8733078a 0xc340c142278542 0x1fc43d590248307)))) (q (q (q (w 0x3a6c4f287170706 0x36415084b51ee2 0xfbc0ca80d301b6 0x108e02684229f07) (w 0x2d2c11387f913ad 0x1eac06c81c10b06 0x3b8c4bd80db0e2e 0x34c25a82a111de)) (q (w 0x1fe42068b3c9f63 0x17442bd8b4b044e 0x3ec44a38e570a1a 0x36c06987170f56) (w 0xa8477186dd01b2 0x25ec6c881c1096a 0x60e310818311de 0xc3430a88d717f9))) (q (q (w 0x3122113c18320b6 0x186c4d747ab8942 0x3bfc3f84e578c2a 0x3bd27d8c4b513ae) (w 0x60c2c18fb10c36 0x40b47b74227844e 0x1a44356892f1126 0x227c1b190269deb)) (q (w 0x89c77a8df3125e 0x89e0c1830d01b2 0x252277ac61b1341 0x1fc477f8fb18c36) (w 0x36442c184b513ae 0x89c4928f6d128e 0x1dd484a41838306 0x6542f58829103e)))))) (q (q (q (q (q (w 0x193c1c742278bb6 0x31be33c8c6e9b23 0x3c1c812c61b1371 0x3c1e18686151386) (w 0x18dc2948f691099 0x3da61f78a631472 0x31e41c7866d0e19 0xd841b188a3111a)) (q (w 0x3da472b50278d9e 0x2b1a813d0271be2 0x416e450902d8cfa 0x37a600981891bd1) (w 0x1b3c2ac83cf071e 0x146464950959472 0x42544468571071e 0x28e482d864f0be2))) (q (q (w 0xc346f98a631e9e 0x193e30d88a08be3 0x409c82785f106c6 0x12d426e84cd1e0e) (w 0x41922f8c62101b2 0xd8c56386f3046a 0x1a4435388e9115a 0x17c618680d90be2)) (q (w 0x28e42b885191c51 0x15c63678a631e9e 0x15c2446c38f0ced 0xc346f98a63205a) (w 0x17c60c185f08ae3 0x1a9c33385ad15f5 0x36444a90611c53 0x1c342498c929e0f)))) (q (q (q (w 0x3c1c37a44938d9e 0x36444a90e10d9e 0x17c44aa86a7117a 0xfbc54d41838306) (w 0x185472b89190be3 0x1f344188eb89537 0x176c3f887f513da 0x245448b8b5f162a)) (q (w 0x3ae620684b511d6 0x2a6c75c90871885 0x3c1e1868df3096a 0xb3c75685f70e9d) (w 0x3c1e30d8f068bef 0x248c2f885f71371 0x17de18684b51e0e 0x248c30d8eb92155))) (q (q (w 0xc346f985f706ba 0x245c5af8ee88bef 0x37cc2f18a309be7 0x1bd447589190a52) (w 0xc3436e8a6d0de6 0x28c62fb86a90d22 0x245c75c909921a5 0x24240e0861b096a)) (q (w 0xd7447589231232 0x17dc35486ad1462 0x1b4c1578bda8bef 0x17da117c22f0442) (w 0x15c22fbc1830c42 0x22322b8c4cd0d4e 0x15c41b0835d116a 0x60c2fb86a7061a))))) (q (q (q (q (w 0x15ec7e990468bef 0x1b3c3868c930caa 0x2cec485488d881a 0x60e0c185f71463) (w 0xe422fbca3307a1 0x1cd46b6439187b2 0x180c6c542e585ca 0x160c4f287f51062)) (q (w 0xe3a1ecc62b0c52 0x2b1c53183cf046a 0x364452423586c6 0x236c4a6830d046a) (w 0xd742b842358306 0x8d64e682351236 0xf660c1894d07b2 0x1dd434782bf03f5))) (q (q (w 0x1c1c47f887110d2 0x9a41bb80570412 0xd8c56383cf0226 0x18a431680d9114a) (w 0x160c25a830d0c56 0xf640718183129a 0x186c2f889b08413 0x246c182835d096a)) (q (w 0x8d40c1894d0412 0x3b02104c183129a 0x253410489a50a1a 0x20b430142098306) (w 0x18a431684b51d86 0x8ec83242358c56 0xc141ae87ef0de6 0x26ec49a82351236)))) (q (q (q (w 0x82434886a90d5a 0x60e0c188db129a 0x1bd2104c64b071d 0x43a41e642358da2) (w 0x82453143058de6 0x10cc4fc8b3c8413 0x52c28a90d687b3 0x7ec673884c8ae3)) (q (w 0x1fa424e8775104a 0x32cc70c85790fda 0x15c41e83d90812 0x38c07381151e42) (w 0x16c42c1850f1f06 0xfbc0ca84dd099a 0x1aa625a80391206 0x3f1c33e864b0bed))) (q (q (w 0x274a2fbc36311c2 0x17dc4d486a92072 0x25ec36e80d91152 0xbdc49c8303123e) (w 0x17de0c189bf0306 0x216a354c09b0441 0x183c4df47358a32 0x17dc4fcc9b50fdf)) (q (w 0x183c4da45f78306 0x39c0df8b4a9677 0x2f6e4708c1a837f 0x60c06c88a906c6) (w 0x310c48f4d8b8bee 0x17dc0c188e11b16 0xf5412a822e8bef 0x8be1ae88e1079e))))))) (q (q (q (q (q (q (w 0x42ea6c5c3611465 0x19b47ad4f078616 0x60c4e285f68cdb 0x1c644188d888bef) (w 0x1ea27adc1950f42 0x1e744f38587023a 0x2c6c45485fd087e 0x3c841f483eb17ae)) (q (w 0x13441bb8a3301b2 0x14a434c86c307a2 0x35c453a8c3d0522 0x207c7ec89b50c86) (w 0xa848208ee30fc6 0x12d417b89390382 0x2f6c47089c5081a 0x221c02f8d568f53))) (q (q (w 0x1b3c61e88c5136a 0x24e41cd83d104d2 0x3da25edc40d05ee 0x36444da4f83896a) (w 0x274c5ed8f83079e 0x29c23d4c8e10f52 0x25ec3d48903145a 0x3ba23d4c1830bee)) (q (w 0x2f6e1f78c2d0a52 0x2f6c4da8303045d 0x3fc481422f8606 0x17dc3d4891f045e) (w 0x247a117c183138a 0xd742fbc8a901b2 0x8be0c1822f06c6 0x19b201cc9c50071)))) (q (q (q (w 0x19b663c8361071e 0x3a0a3d4ca332199 0x14a46924bdb8b3a 0xfbc52989ed16ae) (w 0x35c66b88290985b 0x60e117818312a1 0x882117c5590de9 0xa1c5f24d918742)) (q (w 0x49c044885a97cb 0xf12741c14b029e 0x3f1e1bf8f839eb6 0xd5c1b586691bc9) (w 0x6060c081129fa7 0x2b6c1dd886516f5 0x1cd4387502786fe 0x19246f2839f0cce))) (q (q (w 0x238453186f50c96 0x379239ac6b30d9e 0x156437b502d8cea 0x192c81650418da2) (w 0x1f245518ca4a05b 0x3f6477f840d104e 0x26e44e189cd121e 0x38b282dc97b096a)) (q (w 0x2bec46988d70af6 0x1bd433a902d0a52 0x1b3c30a86ad14c6 0x1a9429084caa0c3) (w 0x40b457d80130312 0x132e36786ad0cea 0x41964518fd71141 0x41947e985591bd1))))) (q (q (q (q (w 0x418426586f10a52 0x1ab406c905b0d9e 0x133426e86150bc2 0x1bfc1bd8c049bd3) (w 0x6543f550618e06 0xe7409181648fd7 0x18c04b87db11a6 0x5d4089888100d2)) (q (w 0x103417f8b4501ea 0x15643f58e571a3e 0x185425a852920ca 0x18dc0c18de901b2) (w 0x2f4a84ac6490c96 0x2f4a851c8d7073a 0x2cac437870306ee 0x1a7436190a313ae))) (q (q (w 0x12d432590950dea 0x42566f485830c2a 0x1f8c6b68a251a45 0x428c5ab82ff042a) (w 0x160c35684b5135e 0xbfc07a90129adb 0x35b44eb8b2b10de 0x1bcc294869d0d86)) (q (w 0x185425a90950df2 0x17ba6b6cde90b06 0x6541f7829f1d42 0x2202750c9af2146) (w 0x9740ba87db1ba6 0xb8c5a28047056a 0xe8c267811317a6 0x329417f835701ea)))) (q (q (q (w 0x1f344d888d31142 0x1fc43fa8a531dfe 0x19f4750840d13ae 0x12d431b864b0cf6) (w 0x25ec06c85830c2a 0x19f66f481830652 0x1dcc02b81b91725 0xe8c427811305c6)) (q (w 0xfbc17f835701ea 0xca44d788d71146 0x94c12f8e3a9d43 0xe8c26782e30b76) (w 0x329417f835701ea 0x202c4d888d31142 0x27dc5298eff0f9a 0x10344eb87f10fea))) (q (q (w 0x25ec6b6867d1d42 0x12d46f4858301b2 0x132c517425f8c2a 0x3ae46f989230a52) (w 0x18542f0825f1232 0x16c436e84dd099a 0x1fac74e905a84bf 0xe8483a44cb896a)) (q (w 0x26bc353888d0cfb 0x132c46989b91262 0x132e25a86370c96 0xb0c70c82a11269) (w 0x1ccc5518fad208a 0x213c41488270f92 0x12d40ca83ef0bde 0x4384450488d88d2)))))) (q (q (q (q (q (w 0xb0a6b6c8d31372 0x32cc3998c0d0d16 0x411470c87270fda 0x213c31387c91f5a) (w 0x12d40ca83ef111a 0x223606980db08d2 0x22344dc86a71ad9 0x298a6b6c0d90652)) (q (w 0x35b430a905b0996 0x275c7d68b608997 0x289480c8b4d0d86 0x207c41386f513ee) (w 0x12d43f585ef0a52 0xfbc0ca81830b06 0x37a65128a649adb 0x38b45ab89330fc6))) (q (q (w 0x1be437985290d86 0x2aea6b6cd6d0c6e 0xcdc6b64e3b881a 0x160c25a888d057a) (w 0x38ec72b42bd8306 0x185415e8c191adb 0x24c215ec4cb0306 0xaf4194888d1ada)) (q (w 0x434a15ec1830996 0x70423d853b20be 0x11a425a89191be6 0x185448b89091236) (w 0x2f7a12fc25f057a 0x3de477f87c9208a 0x12d41f786151b4a 0x3db44d042bd85a2)))) (q (q (q (w 0x17c85a42bd857a 0x3ba4219842f087a 0x368466144cb881a 0x14342b28f6f1532) (w 0x3aa2446c9ad115a 0x2234497837f1f06 0x12d40c180d91ed2 0x14a42b29064911b)) (q (w 0x35b633d85d69987 0x18542868cc30df2 0x223606c82bd111a 0x36964d6904f1d51) (w 0x65449e8d891385 0x1b3c6b686f09d3b 0x1854661850d1d3a 0x20b43b980d91b4a))) (q (q (w 0xfbc4468329109e 0x3aa26b6c25f057a 0x1dcc0ca892f1b12 0x3696194884f105a) (w 0x174408a8593155d 0x24cc2c580e30bae 0x1854661850d0996 0x1f844008d6d1b4a)) (q (w 0x1e743e490451e42 0x3644468329109e 0x11a40c186dd07de 0x3aaa265c25f057a) (w 0x9cc63b488d8d4e 0x1e8c59580d909c6 0x12d472b840d078a 0x268444689b906fe))))) (q (q (q (q (w 0x24c44d0850d0306 0x9ce12f82bd0996 0x3fba15ecf6d1229 0x39c072854513da) (w 0x31ac8698e17105a 0x176c0e08191032e 0x185448c8df308f6 0x245c5af82bd1212)) (q (w 0x97c139891b121a 0x5b212fc6dd096a 0x186c12f4273873a 0x1fc458a890684bf) (w 0x12d42068eff209e 0x15ec74542bd9be2 0x1fc421784e30932 0x23f42068eff0f92))) (q (q (w 0xfbc15e88f90c2a 0x97c6ef88eb096a 0x3eb48228e1884bf 0xfbc25a8b4d1546) (w 0x24e42038d9a857b 0x12740dc81bb085e 0x1e046a08641165e 0x3c8438e8723107a)) (q (w 0x27dc3e686631ffe 0x15643f187e910b6 0x2a6463d86f916ae 0x22a406980db0dba) (w 0x17643bc84b501b2 0x17bc31b8fd9137e 0xb0c19583292162 0xfbc4138b1d0d16)))) (q (q (q (w 0x27144b982bd0f2e 0x183215ec183032a 0x216c110848d03ba 0x1a6436886d30ba6) (w 0x1bd4325867b0cea 0x15944708a990df2 0x102432e447b8d6e 0x1b342bd870709c6)) (q (w 0x9c46a08e731936 0x73402f8b2f110e 0x1c8c423876d1ffa 0x1fc443490451e42) (w 0x9144e987730f92 0xca41ab8fd3109e 0x6544708973138a 0x159406980db07de))) (q (q (w 0x36445482bd1352 0x11ec16884b50306 0x36445482bd1352 0xdfc383447b8bfe) (w 0x274c2a6843d0cba 0x401c40088470d06 0x2a8c7908b1d16ae 0x1e543cb9045104a)) (q (w 0xb0c12287c910d2 0x1b741948357109e 0xfbc0ca88e112e6 0x12d40c180d91152) (w 0x15c2265c2a10bfe 0x11ec49c84cb1532 0x22a415e89a90aca 0x3994217447b81b2)))))))) (q (q (q (q (q (q (q (w 0x209c4fb8b4d09c6 0x26fc2068fd9103e 0xaf44d4856508f6 0x12d41f780d91152) (w 0xbb414381fc857b 0x12a432a83770d02 0x216c37f8703022a 0x2a6443780f5110e)) (q (w 0x22a449c8b2b02ea 0x36471d8b1514aa 0x1b4429489d30b06 0x298c348869d0d86) (w 0x60c25a8c3d14ea 0x26a415e89b50c86 0x103426e84cd0a1e 0x36e444341fd937e))) (q (q (w 0x29542dd81750932 0x45223dc529028a 0x322c0d9802901ea 0x294c65244cb8c86) (w 0x15163fa87cd0fe2 0x11ec2a283e90995 0x364454836b06ae 0x17a44eb89f71016)) (q (w 0x23844b989c5096a 0x137428789a90306 0x183c0fe89bf081a 0x240c26682bd136a) (w 0x2dfa0fec25f123e 0xc4415081c120ce 0x26fc20681fd1272 0x60c1d684b50c1e)))) (q (q (q (w 0x247c48182bd136a 0x137412f84cd0a1e 0x26d41d28a7483fb 0x11d442d43a5857a) (w 0x6cc016820b0a2a 0x37bc36886431916 0x15ec878420b8aca 0x10347a484e301c6)) (q (w 0x200421e84a288f7 0x3c8402f84590fc2 0x13448228433085e 0x1fc43fa8a530f9a) (w 0x103410583e908f6 0x15941b5860f137e 0x25cc36e84b5026a 0xe942d882bd136a))) (q (q (w 0x97c48f890303fa 0x1b020fec25f0bee 0x97e356820b85fe 0x3ffa15ec72320fd) (w 0x41aa1d2c7730fe2 0xddc5fc443d8b4a 0x11ee2d2905888b3 0xdb215ec0e50579)) (q (w 0x1b0c54144a3863a 0x88432986f88997 0x1b0c378451586ae 0x8841598bd28a8b) (w 0x1a2c777454d873a 0x12d44f28e9b0fe2 0x63c161457187de 0x17de02c81f88bd3))))) (q (q (q (q (w 0x3dc2329c06312e9 0x16847b3467b81ce 0x1f8627f8bb88ef3 0x407a400c2ad1f6d) (w 0xf74545488d81ea 0x2a0e2d58c9c94eb 0x372545c2291a11 0x13f476740dd92f6)) (q (w 0xe264bd8388955f 0x2c925dccb6f1931 0xf6c8064b25a10e 0xf7e1ef85dc98f7) (w 0x22a2eec00d1e61 0xf6c87e408b8602 0xb7e07382de9917 0x200a4f4c39b13d1))) (q (q (w 0x41264803a10e 0x9360ca8d888003 0x2d823b7c40f0edd 0xda453e4b619a16) (w 0x398c0028dc29933 0x1bdc35184d90bf6 0xb3c2b582c90d3a 0x1a5426a4c9d86d2)) (q (w 0x32965f4855d0a0e 0xf7a102cd270409 0x112c2ee43df8c56 0x1dbe1ed876e8bbb) (w 0x29b254ac0f51529 0xe846b94cc386d2 0x349e2948fd69a13 0x36ec5818c951ae5)))) (q (q (q (w 0x36260dc8ed09adb 0x2a6c2f88e3b1341 0xaec0c184b506d2 0x234254dc3090c36) (w 0x234637a86f90da6 0x246c07f4d9b86ae 0x37c63538ec09b4b 0x37ce55487190499)) (q (w 0x37c64778df1120d 0x366a1dec5930779 0x31348624e199cde 0x323c6834c4d873a) (w 0x398e2948d07829e 0x39963f68fdb0fc5 0x12642588c49110d 0x1cd48418de49893))) (q (q (w 0x3d7239acd3511c2 0x342636790071a12 0x2ff26f2c12702d1 0x213c3b94bfd85ee) (w 0x3a7607a8b249d37 0x3a8617f86ad03fa 0x26e47eb8c2f216d 0x185430d89c3121e)) (q (w 0x243e4838309096a 0x2d8c7eb8c2f1711 0x30be25a89331262 0x26ec4518777135d) (w 0x25ec6178a9b1c76 0xc2430d86150306 0x39c1f790b89d53 0x23fc47e88ed11f6)))))) (q (q (q (q (q (w 0xaec4bd80bd1d52 0x3aa630d86150b06 0x30be0c18b6d185d 0x3aa46178b6d11d9) (w 0xc240c186150c36 0x2f5c299490f921e 0x268444f8fd705be 0x185430d8a9b1346)) (q (w 0xdfc4d2897b096a 0x23e44d6892f0306 0x243e0fe8ea1121e 0x14ec5a29023147d) (w 0x22a406b80d102e6 0x160c25a82d1153a 0x1a0c6f44a9b8306 0xfbc5ab8c0d0fc6))) (q (q (w 0xe241b481971cc6 0x271425a87771152 0x25bc07382bb12e6 0x2a6c49c858306fe) (w 0x60c48189d303fa 0x1dde48789b51352 0x24e4617ce3b0fdd 0x7f43bb81831536)) (q (w 0x243c48189a913a6 0x19a42298c8c8eef 0x243e3538afb0cce 0xb3a1aac3551929) (w 0x2c0c1108a630476 0xc241aa8e9f210e 0x8ee3bb81fd0d4e 0x23845dc89e12115)))) (q (q (q (w 0x2a6451c8d510cce 0x1ddc0fe83691a6a 0x3f5c4df4a9b8476 0x22a429d88e11a12) (w 0x1ddc0fe89b51536 0x1a0254dc23b1206 0x119c3b890332096 0x15ec4f08ed108d6)) (q (w 0x3a7c1d486930e22 0x19a430789bf0382 0x30f46f789391606 0x238436787350c86) (w 0x20045ba8ac48e6b 0x2b1647082f3055a 0x2a6a646c0690229 0x7f411d89030e6a))) (q (q (w 0xc246b6423b8eee 0x26a446786a70d9e 0x8ee3bb81fd0476 0x1cd62b283691a0d) (w 0xc242868d610d81 0xa9c4e38c0c8eef 0x16460449c78d16 0x2f5c2998fd69537)) (q (w 0x7f43bb823a9813 0x30360e08c4a8eef 0x228a3bbc61b0eed 0x3644504c4b81b2) (w 0x7f439a823a992b 0x42bc69389be8e6b 0x240c470823b1a12 0x341e0fe8777136a))))) (q (q (q (q (w 0x5bc13b80a5076d 0x23c04b888700be 0x92c2e28663092e 0x2d5c3f488251a4a) (w 0x271420384090a66 0x60c1bf88a912e6 0x24e454d8d0713a6 0x312439c87b520aa)) (q (w 0x12d40fe8c2d0f92 0x8ec4da83ef1206 0x2c82052c7770e6a 0x25c7a687399f4e) (w 0x17c2e988870496 0x29459e84330af6 0x1fc4088810f1892 0x12d461685f10f92))) (q (q (w 0x240c6838183075a 0x8ec82a89b507de 0x3e9a052c77703fa 0x27c2b8868101c6) (w 0x1bb42e285cb0dde 0x24e41bf89b50496 0x274c0c1823b20aa 0x29458186651a0e)) (q (w 0x15c63bb88e103fa 0x221c3e8816f18c1 0x17c62e98e731892 0x221c203805f07b1) (w 0x1a6414382530c1a 0x192437886810d22 0x240c11d83bd0b92 0x17c21ecc6650eee)))) (q (q (q (w 0x15c41ec8e7318da 0x26d41f789031152 0x8ec82a893906fe 0x341c4e981830e6a) (w 0x7f40528b030652 0x17ba1ecc77711c2 0x10cc21781ef08b6 0x209456b82d909c2)) (q (w 0x1fb43f4877b0f9a 0x14cc80a87d7138e 0x9141ec85890b0e 0x23844e280a51606) (w 0x341c4e9818306fe 0x24e454d87230e3a 0x240c1f781fd20aa 0x34406b84b5136a))) (q (q (w 0x1ddc4b987351152 0x29460489be814b 0x415449c837f1536 0x7f44b989c5096a) (w 0x341c4e981831152 0x26d439a83ef1206 0xef460e40a58eee 0x28ec2b0824b07b3)) (q (w 0x1ddc11d80a50a67 0x15c61de85d2814b 0x33dc531810f2121 0x171463145c98b3e) (w 0xb2462d8b031bde 0xab4400886716ea 0xc5a2f8c8e105e6 0x1fe43fa877b1062))))))) (q (q (q (q (q (q (w 0x275c2c39014862f 0x2f5c16f8e65062e 0x17c449c837f0382 0x22a420685c913a6) (w 0x183c2998967137e 0x271425a81fd0c86 0x29448188e112e6 0x2963bb823b0306)) (q (w 0xdfc32c8d991b91 0x7f631080a48307 0xe60fe80390149 0x2965818cb70441) (w 0x2bba0fec32b1515 0x342c4f586ff1a2e 0x1a1440b88711f2a 0xa1c615423b87ba))) (q (q (w 0x17c68298d9a8b93 0xa8c54546ed8ad6 0x1dde2618ba28e6b 0x3a2217cc2f90d81) (w 0x226450e49678ad6 0xa141e848998d9e 0x6240c382e8938f 0x2a6e04b816c9517)) (q (w 0x15847864aef8b3a 0x13dc0b24c098aa2 0x5b424380b689ef 0x18844c54c2b812e) (w 0x15542b3885a985b 0x316e12a82209893 0x41fc09280831861 0x64391814b029e)))) (q (q (q (w 0x15542b390a89863 0xcb419e878498c3 0xcc41a1878498db 0x32de23284048663) (w 0x5aa67bc39b0925 0x12242438267213a 0x34261a882909a0f 0x113268bc56b2091)) (q (w 0x1a6434e86c31ac6 0x1b0c4fb8a251a46 0x348e13b81fa889b 0x114c008801507c1) (w 0x1362692c40107f6 0x2c6bc801507ca 0x366a6b0c4530022 0x43d26b1c18703ba))) (q (q (w 0x35b621b843507da 0xf6e1ed83dd09c5 0x297c47984811a51 0x1c6c80d43dd89d2) (w 0x2a439e881691e7 0x139412889ea8153 0x5ea1eec3dd14be 0x7ea0bdc195031e)) (q (w 0x1e7c5604d299fba 0x160c1bf858b1cce 0x27dc51283dc9af3 0xf1c5cb8a3287bb) (w 0xeec1bd8d40972f 0x13046924d998782 0x11a4150817a9bd3 0x3f4c54c417b85a2))))) (q (q (q (q (w 0x1ef43ba8d289cc7 0x15542b3904c9a53 0xbc01580b29ccf 0x3aa625d84e49d43) (w 0x1cfc06f4eab8b0e 0x22ca39fc97b0e2e 0x32bc68048b3897a 0xb0a680cf950b82)) (q (w 0x6ec58d4eb98d1a 0x12542e74ecf870a 0x10042568d61175e 0x130426d83fd005e) (w 0x2ca5d7c50909aa 0x39c6604ee98122 0xf941f08ec49983 0x44005801508a6))) (q (q (w 0x175c6d088d50956 0x18d2762c5090aba 0x213a5eac19517aa 0x2f24427497d92fa) (w 0x21261c588489793 0x1be4369864b0f51 0x35439147a98dea 0xcc619880cf1ddf)) (q (w 0x18d25fdc63717f5 0xa8431a4a5b94b6 0xce44ed86f49dff 0x1dec1e249db8652) (w 0x18dc4f690729e63 0x242a7b3c6f3105a 0x11c27b4c30d0612 0x2384357866d19ee)))) (q (q (q (w 0x1b3c4f08c468cdb 0x4c41b64cf79b6e 0x155429388990dea 0x3a5c3878cbd0d2a) (w 0x36dc8528e6f1a2e 0x5b21b6c8bd0d9e 0x19ac04f8681090e 0x26d2335cc490dde)) (q (w 0x23841348d710406 0x32f64708f06917b 0x3b4243813302d5 0x1bbc335809f0d02) (w 0x35b27b7c5551892 0x16f41f984090a5e 0x17c25087ab086a 0x135406581649adb))) (q (q (w 0x99c0dc82db01c6 0x221c0b88d6c9ee3 0x22cc7b880951adb 0x27f44fb87cd1026) (w 0x18d43c787950f2e 0xa847b7860f136a 0x32f44818bfd1272 0x22a414886651466)) (q (w 0xd8c1b0835118f2 0x23844e289730652 0x1ea265ec9d30b06 0x17740f14f6f8ad6) (w 0x1a4434c8487090a 0xe5c32586f30d02 0x198c5fe83d11466 0x7ec17585bc83c7)))))) (q (q (q (q (q (w 0x16f624e8b4685d7 0x34943d58c2b110d 0x1a6c36884d907d2 0x1f1c31a89b51bde) (w 0xa840e08ed10f1e 0x594570816c968f 0x35b4570c0951856 0x27dc3e688131166)) (q (w 0x18d43c787950f2e 0x2d1c4df860f136a 0xf4c08781110cd6 0x31e44548a330522) (w 0xca41b1836106a2 0x27144b985b109ba 0x3c1c48189d30b06 0x23845fe89390542))) (q (q (w 0x1e844188c068cd7 0xf441bb83c5062e 0x160c20688bd0382 0x17c0ca82ea917b) (w 0x221c4da81710942 0x78c134829b1ae2 0x14a462488bd137e 0x19ac7b787a91152)) (q (w 0x3c1c5fe89031272 0xbae4e9858311c2 0x19ae14b83010799 0x1a7418081a3058d) (w 0xc0433583051466 0x3a5a163c35d052e 0x12ec21f43018742 0x31241808220860b)))) (q (q (q (w 0x34d44f0906f1cde 0x310a180c8e11b6e 0x142c760466b8606 0xd841c780c8917b) (w 0x114c26086a48193 0x8220c5c1890316 0x1a92104c6a70192 0x8c4340438f863e)) (q (w 0xce44494b478c96 0xf941c74c07924a 0x5400580110442 0x3a5c2d285e108a6) (w 0x3a7c3678e451eba 0x16b4487438f8d4e 0xe3c795818b0896 0x1b3c77b88990dea))) (q (q (w 0x62e3538e9f1b6e 0x18d43c78aa90c05 0x347a1c7c6550bb6 0x1a9414f838f0c36) (w 0x41ac1f283e70672 0x2c0088c6120b2 0x2e141b68453002a 0x1a9c3678f5d1d2e)) (q (w 0x62c2aa856b1b6e 0xe841d382b886db 0xae4310836c8573 0x1a9c22983e50d4a) (w 0x1b3c005801107ce 0x62c2aa8e29002a 0xea4795418b9b6e 0x101479a42b98d9e))))) (q (q (q (q (w 0x13542b3836d98fe 0xc3445e86950c36 0x1a3458a438f8a16 0x207c39989f70c6a) (w 0x16c38e43a19052 0x8a41c1878104f6 0x7dc7be8cc11d9e 0x80c7ad82271636)) (q (w 0x11a415081c10c4a 0x3e5a02dc19505a2 0x305431a43e78d5a 0x2e4a2f0c2a1044e) (w 0x3a3a415cc6b1056 0x1a2472e490f8ad6 0x235a60acb7f05b6 0xa446694c618c2a))) (q (q (w 0x311a1a8c35118f2 0x70463545918b22 0x35b62d68e6e99a7 0x33ea299c5090a65) (w 0x31e44684def832e 0x39161b18f6e91a3 0x183272ec39b1d2d 0x77e33781df083a)) (q (w 0x4232337c4b31e91 0x1ab417c4e8f86ee 0x3cd677d892485f3 0x3d7641a87330bc1) (w 0x6e42284f6f99a6 0x3d414f8a4d0c6a 0x39f2228c2ff21b2 0x1a347a44e7d894a)))) (q (q (q (w 0x3de674880a49ee3 0xddc8238d7d0789 0x7043cc4f978caa 0x35b46c847998eea) (w 0x15ac4514d919d2e 0x18d419483390dea 0x16b423d46f591fa 0x127424d843e88f7)) (q (w 0x3ede24e878c9f4f 0x3f6e10a82871bc5 0x2947d5824518d9 0x14a429787a71d22) (w 0x17042df8f950936 0x31b47d540a582e6 0x127429f85c29d23 0x3fbe13583be9fbb))) (q (q (w 0x2072748ce9106fa 0x348a7ffc06900c6 0x338c0fd4d2380be 0x65c02e85ef086e) (w 0x1e9c1f690450e46 0x338e7b986f08bdf 0xf82803c0971bc5 0xe047f7500d81da)) (q (w 0x2d411e8de29fdf 0x22d41a8904c847b 0xa1c110435186ba 0x2f8617b8be09bc7) (w 0x3452809c2f707a5 0x27b44be8bd50d36 0x2f5617990ce92fb 0x44a337c0e30cdd))))))))) (q (q (q (q (q (q (q (q (w 0x22cc7fb4d1580c6 0x3dec2e043db87b6 0x3f6a7bdca2513ee 0x9c41e04fdb812a) (w 0x3ee437f4ff7867a 0x405634289eb1f73 0x2b8280cc3a711d9 0xbcc592501b850e)) (q (w 0x408e010873ea03f 0x6643458cfb2061 0x138c5b0803f2162 0x2d8625d86cb09ca) (w 0x26ea67dc0e51fd5 0x373a7f5c62916d2 0x2da4635878d049e 0x7c1fc4dcf9fd6))) (q (q (w 0x3ed200fc435085e 0x228a1fcc01f0f7e 0x252c46b81731a2e 0x246466989169a2f) (w 0x29a2819c8eb1212 0xdec0de5049897a 0x405e80b9030a097 0x372a42cc4c110b1)) (q (w 0xfd43c0872319f6 0xb54304504f86f2 0x180a829caa912e2 0x164c82c460397ce) (w 0x415605e873e97cf 0x25522fdc5fb0599 0x23ba82dc9d3071e 0x3dba82fc903071e)))) (q (q (q (w 0xcc431a50658d22 0x41d64708bfc8663 0xce459b50839272 0x241c447817306fe) (w 0x26e2845c8f91742 0x42367b789a11c76 0x13a4689805d2091 0x3f2c1d781fb13ae)) (q (w 0xe843ba89f71552 0x10340ca8829103e 0x339475941fb8b06 0x292429787f90cae) (w 0x160c2068b45162a 0x3dbc4a443a182e6 0x37c47608f691296 0x1bec36786a7156e))) (q (q (w 0x25244a6805a8a5f 0x417c1c7905b1296 0x16e311850b0a5e 0x16ec377849906a1) (w 0x135429485671836 0x20cc2c186951026 0x3da48198923117a 0x16c48a88b51216)) (q (w 0x142c12f88d50a5e 0xe3c492405b8c46 0x188c02d850b04be 0x62c714904c80b7) (w 0x188c28588d51b6e 0x2ab21a8c05b075a 0x1e6a297c4bb2216 0x41ac0cd83ed08ee))))) (q (q (q (q (w 0x18dc32485eb19fe 0x422a0cdc5db11fe 0x286c26e85290ad6 0x3f2c40f852f0336) (w 0x241c2ed837f1af2 0x23e447e8ba111f6 0x3a420cdc2a109ba 0x22b43de872302e6)) (q (w 0x20ac547883500ba 0x1a6c07380e519a6 0x423460a89b9139a 0x25ec20681c11c76) (w 0x2c44532452f8542 0x1e3c3ca8a25104a 0x1a6c37584d48ddf 0xa8431b86ef0dea))) (q (q (w 0x345c59b46eb832a 0x14a42b583291f66 0x1bd61d686f10de6 0x228c43883391eb1) (w 0x1a6c3618a8f14ca 0xdfc2c186eb0dea 0x14bc4d789c3032a 0x35f4396452f8542)) (q (w 0x26844d681c119a6 0x25ec0cd852f1346 0x237455d89228337 0x66c48c891511d6) (w 0x16c311850b11aa 0x12ec672419b86a2 0x5cc1d08477026e 0x159c603889320a2)))) (q (q (q (w 0x18dc67185290ad6 0x33cc83983e907da 0x62c49e858303f6 0x24cc48488ed032a) (w 0x1b740cd8c19125e 0x142c12f88d512f6 0x16e02d83ad0c46 0x10ca0c5c2090ced)) (q (w 0x3b1402d419b8f8e 0xd46470866a8413 0x8261048e110c45 0x5c402f842d0b81) (w 0x9a414d88870942 0x1ea44548c4903c6 0x274c65e85831c8a 0x654470866d05d6))) (q (q (w 0x25d20f1c903123e 0x2e546188d6103be 0x22a42b58d9b1532 0xce434886990da2) (w 0x27144b9832913b6 0x15ac2a241df91c2 0x289431b88a914ca 0x2d043c786ef02e6)) (q (w 0x39c07281df0586 0x26d4150837f1af2 0x1ccc4be41df8b06 0xe8640b880d05d7) (w 0x103c2138e9b1ff9 0xbac3f8442d832a 0x3d6411d42eb8ff2 0x10ac216452f8d1a)))))) (q (q (q (q (q (w 0x1dac175852f162a 0xe8465785c11a02 0xbae19c8583032a 0x28941f68b611a19) (w 0x1ccc4f6884f13ee 0x9c440b880d1016 0x4dc2df847704d6 0xce417585291892)) (q (w 0xbae2c189c512e6 0x202c1d0844d13b5 0x12842e488868743 0x366c33283a10b82) (w 0xbac454856b1ac6 0x24e42c188e10bfe 0x26d448f819503be 0x22a4376888685d7))) (q (q (w 0x24e4175817302ea 0x254467b89d303be 0x65410488e103c6 0x77e48189b5123e) (w 0x28941dd84cb14c9 0xdfc40b880b0f7a 0x3434215898883c7 0x27dc5128b05162a)) (q (w 0x1edc3de823b0936 0x32bc2e08f950f66 0x3de412281e3014a 0x17ba052c58302e6) (w 0x1f2c0728e91155a 0x1ef43ba89ed144a 0x2034405880f141e 0x31242df8477102e)))) (q (q (q (w 0x1b741bf80a50a52 0x5cc47089c512e6 0x2962c182051152 0x24e435b88e117a9) (w 0x254418089d3014a 0x240c4da85ff06a2 0x18544d4820903be 0xdfc47640a58412)) (q (w 0x185410441df920e 0x78c29980a483c7 0x1b341c18702814b 0x82628f856e840b) (w 0x53c0a384670b96 0x40b4531423b8172 0xc062828ab685d7 0x30da1a8c3ef1a55))) (q (q (w 0x2aac67543a18212 0x10b63148195146a 0x11362a083471685 0x1cfa265c1bb139d) (w 0x1c743eb902f0a6a 0x5ec161452f92f6 0x5ee150877b0e66 0x14ce2ce8e810b9d)) (q (w 0x3d3419282930441 0x2f94577809702ce 0x5d42e04325894a 0x13d42d484248a6b) (w 0xe140e391008a8b 0x1a4434b8c348b93 0x19b61a682908bdf 0x19de5ff8c1b18e2))))) (q (q (q (q (w 0x1734368855118e9 0x98c1d546eb8aa2 0xd861b08e068ddb 0x1bbe48880391225) (w 0x1a0237ac3ef19fd 0xe4463448f891e 0x1ae45bc473f9196 0x350c01c8f0c8f53)) (q (w 0x1a7e34f860c917b 0x25f624280110849 0x4400580711cc1 0x30442a885610a06) (w 0x3abc30949898a06 0x17442c78da11f5e 0x26264c486138a06 0x4422980f71f1d))) (q (q (w 0x140c25385c7095a 0x307a4e7c5510ac2 0x273c4c449db8a06 0x3eba309c9db0c26) (w 0x273e2b089898956 0x207442880d90fb9 0x386c07883e5002e 0x86c72c8503022e)) (q (w 0x184c185827d158e 0x5e309850302fe 0x29c20bfc58f0dd5 0x5c4e7845318f2) (w 0x140c309830b02fe 0x48200bc5031822 0x48632486f10d22 0x36a210dc55710b1)))) (q (q (q (w 0x3da448f430b87ea 0x184e1c98a5c88a7 0x17a2375c2f71665 0x157c79345e9868a) (w 0x3ada42cc5d10a46 0xc841b949cf8d46 0xf9427749db8286 0xe44954a0f87c6)) (q (w 0x3dac5974a35925a 0x65441a87750e66 0xa7c0dc891118d6 0xddc5e982e313be) (w 0x297607a82ff0d5a 0x2d0463583291ecd 0xb8c14f869d0372 0x65407a82ff17a6))) (q (q (w 0xefc7f781fc94e3 0x41cc3d983ed0776 0x160c0fd8fcb19e6 0x65453883a7131e) (w 0x2e3a538c6dd05a2 0x3de42c185291f96 0x24445f88c59131e 0x231c07a8a5d14e2)) (q (w 0x29c64c182ff0d5a 0x3a7255dc3290591 0xbaa577c6ad05fe 0xbfc59942eb9fa6) (w 0x2d1615982909667 0x367a5b0c8c717f9 0xed437981f30d3a 0x9ac39a4b798652))))))) (q (q (q (q (q (q (w 0x18dc5bc83b90c6a 0x1ecc3b8878f07da 0x7ec7e58cf320e6 0x5cc44d82eb131e) (w 0xb444638a5d14e2 0x186c4c1819501ea 0x18544c28b611286 0x29ec47a86ad1f32)) (q (w 0x244417f8f6d1302 0x7ee4c6862115de 0x15ec2c1902b131d 0x18844c08f9903f6) (w 0x7ee17f8f6d14f6 0x15ec2c18e35131d 0x18d45448bb687db 0x3f2c4f1878f10d6))) (q (q (w 0x244419d8451131e 0x18544c28a5d15de 0xfb617f83ec88a3 0x114439ac61b1305) (w 0x15320fdc3ed03f6 0x250c5f0839317da 0x7ee17f88c703f6 0x26040fd862111e9)) (q (w 0x15dc4bf41fb9eda 0x2f7439f41fb83f6 0x182c27843ed994a 0x182e30d88d288a3) (w 0x16ac34d84510e15 0x1aac26e8a2b1446 0x114600780090a0a 0x4c40a82ff1585)))) (q (q (q (w 0x205407e800f0012 0x1cfe00780090026 0x1f6a515c3090d81 0x185430d88191f06) (w 0x20746ee830f0fb2 0x23a439f837f1ebe 0x2400987fb08a2 0x35f46694451801e)) (q (w 0x1884458473f878a 0x2a2a52ec37f0e7e 0x205435682ff111a 0x29c600780090026) (w 0x6140c483090595 0x1f74310805a8313 0x24009803907da 0x2974538405b801e))) (q (q (w 0x114446587fb11d2 0x240078189103a 0x33e44eb43ed8026 0x14c43f8882d1b9e) (w 0x1f647eb884f0a86 0x231c1f784b519d2 0x16c472833b1dfa 0x3c40e88db1182)) (q (w 0x17fc2f180130012 0x16e35386fb0bb6 0x18ec5878f751bf5 0x3e0c47283790676) (w 0x207411381950072 0x23060098009001e 0x39402e833b02f5 0x23941be8379106a))))) (q (q (q (q (w 0x1cfc6698f631056 0x70446087dd03c6 0xbfc3ec88150542 0x236c1f6805b061e) (w 0x178c22888cb0ff6 0x240078189103a 0x182c4708c610026 0x3494202405b91c2)) (q (w 0x3f42a287e08313 0xfb627f84bf0d72 0x11466e6840b085d 0xa8406980db0005) (w 0x23060698ff48a8b 0x59a46dc49d14ed 0x28627880a10922 0x201c4708eaf00b5))) (q (q (w 0x23a6004800f0026 0x45a52ec1711bc1 0x23841868a718a16 0x3f343ec4a7b80b6) (w 0x4c30d86210fb6 0x25d4150800f0012 0x38c00780090026 0x2dfa53dc8e914f6)) (q (w 0x70425a82a1081a 0x14e47eb860a9517 0x2a2a305c03911ca 0x29ec46387d92132) (w 0x4c007800900b6 0x182c4674a8b91d2 0x3c00487d91516 0x23a453d88c70026)))) (q (q (q (w 0x1092305c8e10c42 0x223417148cf890a 0x182c40a82f70726 0x61c00780090026) (w 0xc0c843418780b6 0x61e02d8187116a 0x182e30d8fd70fb5 0x22363c78df30f29)) (q (w 0x1742474c55f09b5 0x153c2e84a7b88ce 0x2b0e0848f049517 0x61402d83031b4d) (w 0x2bbe2af8e48830b 0x2a9a5b0c1091899 0x13e2553c50301ee 0x14c43724b798b56))) (q (q (w 0xa8419d8eba96ff 0xf3c54883d4971f 0x2a4603e814687ab 0x23a25dbcc6303cd) (w 0x16742ee48e98a12 0x2f762c78ec88bbb 0x2f8634286831825 0x2fb66a083f5077d)) (q (w 0x201a5f8cbe10dc1 0x135a5fec06900c6 0xb3c3c5ceb70f16 0x304e4ff907a97ff) (w 0x2a4c4ff8b990c69 0x2f160ba8bc49733 0x22ca609ca931825 0x2752618c00121f2)))))) (q (q (q (q (q (w 0x35d261bc0390a72 0x384262cca5313da 0x3186491898f0c42 0x170a631c62113a5) (w 0x274a638c49d0a7a 0x186c0db4c6198c2 0x2e2e0e08b8a98eb 0x1e2a65ec03109b5)) (q (w 0xc47514ce38d2a 0x81e609820699cb 0xaec63a850b19c9 0x31d615d8c7499cb) (w 0x2d02674c6c315cd 0x2e9c5e24b418676 0x103460a4ba78942 0x38c6c38ceb8382))) (q (q (w 0x24f41508907022a 0x135c25f899f05fe 0x31d401480310a16 0xfd263ac9d319ca) (w 0x318c63a4ce584ea 0x160424d8b9a98c7 0x263c6318c6098eb 0x14642468d2498c3)) (q (w 0x1ad425f8f1109ea 0x15a42ab800a98c7 0x33e62ad8ed299ef 0x52268bc3330995) (w 0x2efc0a74d2b8246 0x5bc1e04bbf8292 0x163c7464d618682 0x35d62ab84d49ac7)))) (q (q (q (w 0x176c67981c11561 0xa8444686349563 0x2b8412990289b0f 0x29c26cfc09115c6) (w 0x120c3804a7185fe 0xf4512852f1d7e 0x15243d98021019e 0x2e441dd8b411d76)) (q (w 0xdfc36282a115b6 0x279c0d945498682 0x279e30d89b68367 0x46c26a802b12c1) (w 0x25862af88e91c36 0x40326d3c25f1275 0x1a5475384d71c36 0x329447286c118fe))) (q (q (w 0x186c48b4c7f8a1a 0x373607884f49b53 0x3786220844b0ae9 0x41326bbc5831aed) (w 0x37c628c848708ce 0x41326f9c3fb1d8d 0x3a2c2e884a50a9e 0x39162868cf9142a)) (q (w 0x17442eb84ab1429 0x245c2bc8912942b 0x3914488861b1bba 0x12642868a150a52) (w 0x23ac258887700be 0x389c3d94e498c42 0xedc32a840d0382 0x116438589131232))))) (q (q (q (q (w 0x248c3538a23188e 0x5bc13b89411722 0x22447248f6915a6 0x248428e851b0aa6) (w 0x12c4875904d10ee 0x23ac2558df1094a 0x143450a85290c42 0x11665848ebe876f)) (q (w 0x245c4a0cfd71231 0x244c511c61b0c2a 0x244429483b7183e 0x18847228a1511d6) (w 0x195474a43b78a1a 0x2c267288c96942b 0x23ac4a0c6151281 0x114c55b4df181fe))) (q (q (w 0x12f475844538a16 0x28ba713c2a91efa 0x399c5c286fb0cea 0x124e49086a70926) (w 0x399a15cc8b50571 0x124c49082b91c52 0x1c242d58fa08573 0x1c263468b568927)) (q (w 0x20b43bd8a5305ae 0x19540e08c97106a 0x124c30a8fa11232 0x186c48b89111212) (w 0x14a431088eb06ee 0x1bbc45a86cf1e56 0xc02249c2b91242 0x1bbc24982d115a6)))) (q (q (q (w 0x1bbc6e889210572 0x1bbc65889210572 0x209a15cc9210572 0x32fc58443019026) (w 0x325c41a877b0382 0x186c31081e28927 0x248426e86ef03c7 0x28be30d80a48ddf)) (q (w 0x283a584c4af1b71 0x283e78881070202 0x2e1637780f71225 0x2e147528e671b2d) (w 0x1aac4908505097e 0x2d5a5c2c6ef1226 0x2b4c48b837f13d6 0x294c51286c10c36))) (q (q (w 0x248c2df880d1016 0x3b0448581730572 0x1bbc48986ab0a0a 0x22445c289110a76) (w 0x7047328b5693d7 0x186c569891706fe 0x14ec760890b0d82 0x24644488b851222)) (q (w 0x13cc259862111d6 0x3dc27884070d56 0x27ac2bd82b91246 0x185437789130a0a) (w 0x1dec41787888573 0x1bbc28289128f13 0x41342b6812093d7 0x48658c84f10b52)))))))) (q (q (q (q (q (q (w 0x187c090840717ed 0x7044888b5f01ee 0x23ac15c8ad31db6 0x186c48b85db0c42) (w 0x27ac36086151232 0x248437789130d56 0xae61db89148243 0x188447541218242)) (q (w 0x1bbe6cb89108c3f 0x3ed21d0c6b90741 0x31bc5aa49eb99f6 0x2e1648f86a7116a) (w 0x14e4585cb0b0b75 0x32c61a783d097ef 0x2e1648f830d1709 0xf3265fc5ab13d1))) (q (q (w 0xe6487b43cd968a 0xc346ee891e8733 0x288c4754b45923e 0x4842a38a239b4a) (w 0x24445c28891123e 0xeb42298b451226 0xc3448f4453923e 0x14a429c86ee968b)) (q (w 0xc546e346ef8242 0x1b84372863b0c72 0x20c43bd89ff10da 0xc563628835105a) (w 0x1c04438878910d5 0x240443d83148f13 0x2444529886d0a72 0x3174598882d1062)))) (q (q (q (w 0x186c35d89171226 0x484362891b121a 0x114c4918b45123e 0xf6c18243158382) (w 0x2cac6f78dc113ae 0x3b447a08833103e 0x29e4489858319a6 0x195c30d89170bb6)) (q (w 0x246c48681c1062a 0x248c5a2891f0242 0xc1648f90ab08a6 0x247c18282f91211) (w 0x35da182c91f0c3e 0x142c18243158652 0x87c4f143db923e 0x306c142834e843f))) (q (q (w 0x2504489445396aa 0x14e430d89170a0a 0x4841ed89419222 0x43544758305123e) (w 0x35c215cc91f0572 0x332182c28518f2 0x31c35243db856e 0x135426b851d18c6)) (q (w 0x1c2ef86b5097e 0x37544b68424818f 0x42435c84f88a3b 0x25b635c8e028bbf) (w 0x27d25a2c0f71d19 0x27d624484851416 0x2d1635585051689 0x372a5c2c57b0cfd))))) (q (q (q (q (w 0x25411e4c6399ea 0x21423a4d718506 0x169c3588afa9b8f 0x42fc7214afb8cce) (w 0x372e4f68e5f0dea 0x1c0a5bec3eb16f9 0x12042174dd59f72 0x380e2c2849b0dfe)) (q (w 0x105a721c0631dd1 0x391621784370076 0x39262c2849b0b75 0x1342728ca7509a1) (w 0x107c7434e598722 0x275c50887d6883f 0x622508c5830cae 0x365c6ca8eb70a32))) (q (q (w 0x1aac45b8c7d1d4a 0x3dc27f84bf123e 0x365635a84f28313 0x62627f81891cc1) (w 0x59a733c0491dd1 0x24466381d1213a 0x155c86441d1820e 0x3a062578ee8998f)) (q (w 0xa0c147834f0299 0x32fe3588cbe829b 0x3a1e36790db0e1d 0x1132746c37f1fe5) (w 0x3cf426a444d8d8a 0x27b44ff8b6a9d2b 0xbc237840296d7 0x3ac618789049d3b)))) (q (q (q (w 0x162464d84610f4d 0x36cc38086e30dca 0x1ccc51288631f22 0x462759c6c50f1e) (w 0x160c7bd411981ee 0xc741188c5a9d83 0x3a946fc84f498b7 0xa3c1c690029d8f)) (q (w 0x373e2ff8dce871b 0x2842764c1731e85 0x13a41f984bb1a26 0x20bc6e085ed13ae) (w 0x21a443589ed1512 0x1aec20685db0b06 0x28441f98fe89a27 0x13a46e0803d0976))) (q (q (w 0x344c63589d716d2 0x21a44f68583081a 0x21ac41787cb1512 0x17fc7f58a118bb6) (w 0x20be435882f12f6 0x18f639088370c79 0x2da647a803911ed 0x344e4c580391335)) (q (w 0x2bc659e8af114c9 0x3b4e25b85312159 0x29da6b0c2771ac1 0xeec374824908b6) (w 0x3ba66788cd10782 0x3c9e22084450b5d 0x421268ac0f31a29 0x8a43714f418d1a)))))) (q (q (q (q (q (w 0x10ba7a1c33f0772 0x1e9c23e863f07e6 0x41a438e43f38c52 0x12f453b83f308fa) (w 0x36cc27484e30976 0x1e1c3c08f93107a 0xfce51289f70f0a 0x9464f182511b65)) (q (w 0x3d662a7855b10b5 0xd041dc8a3d0fe5 0x4940b54a3d86fe 0x30262ae8c089ecf) (w 0x2d121d0c5990741 0x4243094b458b46 0x2f762628bdc8c27 0x27d26e6c4c71b99))) (q (q (w 0x142408a49f58b4e 0x14562b685149ed3 0x18f2507c6b5141d 0x18a4223463d8c4e) (w 0x31d62048c74888f 0xc9262cc3ef18b1 0x3a945ae43258b3a 0x341e2458d0696bb)) (q (w 0x15125d3c175174d 0x3334774454592f6 0x164636a8590999b 0x3ba6359839f1909) (w 0x313a7b5c4a5092d 0x1ea440a4c4f842a 0x1b923d4c3e307ca 0x347a7b7c6c70a22)))) (q (q (q (w 0x260a7bac4ab094a 0x2d627bcc9930072 0xfd459b4b59893a 0x1c8c19d82a11e7e) (w 0x294c26880231c2e 0x28fc40680e701ca 0x3dee29c84b5184e 0x2efc0a782370065)) (q (w 0x7ca7c1c46708ca 0x141c84d4ced99da 0x5bc75e4f918abe 0x166453d8c1e9d7b) (w 0x36845f385d09f27 0x26144df85070aca 0x141c05589950072 0x265401c8985137e))) (q (q (w 0x26fc28385650bae 0x2ae4ca8039130a 0x41625f3c59512b1 0x2c642b284ab2186) (w 0x16642b285d30156 0x2e2c49d40ab8156 0x37927cac0e301ea 0x119c82b4faf8b4a)) (q (w 0x2ae45fc85d10daa 0x2f6c4ea86a70b3e 0x2fe6286837706fe 0x12141e2860d1381) (w 0x37f482b8eb10912 0x1a6635386990daa 0x122482b85230085 0x174423386990e16))))) (q (q (q (q (w 0x1434353859f1572 0x10e5fc8b1b0372 0x2a2a244ca2b0241 0x12ac82b45238b26) (w 0x1c03846999b42 0x17740b3811510b2 0x415c24584a717b6 0x148c34c85c708ce)) (q (w 0x122e63f830f0a1a 0x27022e3c4a520ad 0x2d1482b46998c2a 0x1744745846713ea) (w 0x241242cc5010b2e 0x6544f34a8b8c42 0x27d64fa85d497b7 0x2fe62e884670ba9))) (q (q (w 0x400427a887310e1 0xdfc34686850966 0xc24833896e90e7 0x27541bf857b0242) (w 0x26da4b7c50d0b3e 0x41fc3088eb183ea 0x17c4e489fd1d9e 0x18444db4fb984ee)) (q (w 0x9dc7dc87711f86 0x167c4ea8a8b00be 0x158c0e94fb992de 0x3ee444480d91156) (w 0x167482b850d1382 0x6fc07287230b26 0xa8406d89770af6 0x74e54584b512de)))) (q (q (w 0x704206831713ad 0x356c4f24fb9896a 0x2a2c4b78fb903a6 0x167c4ea837f0af6) (w 0x2a2c39f869883a7 0x37cc4db496f86fe 0x31fc184892112de 0x167482b81d3131a)) (w 0x167c4ea850d0b26 0x3a7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,93702598165064096694992915),(1,6287759922768338584462920419164164),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,139103322169537),(15,99143871148965503710101574),(28,16979255381),(33,51512757475111464984793740637712605237),(41,126457663250599),(45,1573027),(58,15385147562957692182545),(69,869294245227544733),(80,67103352950410354069995654),(82,1139536064345866327),(84,106690655276233193636855816),(85,1139537164662710374),(98,1270064574820999191),(99,571997517233665424539738456211),(100,9408979023550479835298),(101,116010960257179),(110,234202574994063364),(127,761166616981053492),(140,118761685713032),(143,155035032059931),(144,136901278269492),(155,29319919527907518755242016),(166,66498041319243261519470732),(169,990896933999714455),(170,1004423673720004748),(189,589386673542727774707744133008072867201028),(190,1008923427472842921),(191,1139534415481471191),(192,10921301236433614585892),(193,38387195225417763256680495),(194,12148039837),(195,1335399),(196,118211795648564),(197,77078356174465467019624610),(205,226504093499400),(206,10773132750418941878276),(207,10773348923201055662084),(208,10773348927599370608644),(217,6641584561993083469956),(218,1026915284316102788),(219,1026919682362613892),(222,2150190453584585897409895756611588),(223,28412966863738020437499911),(229,727939573106564261282660540422),(230,10847144912193109417990),(232,4503227306075627347725015414014087),(233,623997043734141873277045841975),(236,1040449722765156487),(239,9371765736939972976680),(241,139104932765783),(242,1035927981531660455),(243,1035923583082487942),(244,1035927981128999046),(246,6491138615640223706682639711019045),(250,30527590802285351592599560),(253,136903426236500),(254,307042075775556673538286297134),(255,21104030009139818081447655068085469228),(257,38387195256937462955900969),(258,1720444882952609847),(259,2535556243913055545263490460844054),(260,9298167940976408625307),(261,136905708208311),(262,38388006913697049289048124),(265,38085074311363111413989420),(268,31132127499068961018159112),(269,140202431127709),(271,38388006882169101574660118),(272,102266259734690),(275,3984960646211910934569),(279,1139548159376588957),(282,139102986657980),(285,5111704550177276009940930406744200),(286,62871669742819887648219278),(288,130306893258909),(293,1139547060267884750),(294,108209781791927237838544937),(296,1720444885033271343),(299,8301971695703124467847),(300,421971238626495623837783361260723659489286),(303,16711876791),(304,8191345249716041629846),(306,140202632142998),(310,14610298719827592028177),(313,8191178622027722571918),(316,1176501089039917271056484411686916),(317,32038895664264827462058000),(327,869296994543485073),(328,106115355779234),(330,122055858176063),(341,262462330902642123870004674578),(348,12953485364),(350,144294180267732053952854139556379268005892),(355,1139516820744904866),(361,3394583760616229994504),(367,3800421137435886804999),(369,855785096552431766),(370,4990042273254063605149242020479144),(373,1148557005482639517),(375,7932969250889076744342),(376,101717107875892),(380,136903694753975),(382,614065412278549587094468706369),(384,2924897),(386,1139536612759576738),(389,8194355942810861777645007886712854),(394,57126431012789236640964640),(395,12654930343813439741990),(397,126035017979635242799349786),(402,8301967167362673287304),(408,51177428023221085351112044226535464966),(420,309521885785527021147976441885),(423,869298643609600157),(424,195720251220053),(426,139100771778741),(427,1139514621251829917),(432,139102986444973),(438,75264745989522555236090040),(439,1135012671898681519),(440,1135012671898681500),(442,19647332212727234408218646),(451,38085074315869460290191404),(452,234202575329607684),(453,869299743725289634),(454,58337201673477412225163406),(455,139104932765889),(456,32039855016569794759639046),(460,9408708773486836072605),(462,105015642783906),(463,1148522920622260386),(464,123709488275639),(466,15348082927576656674823),(472,38388006895679902000398401),(475,136904298627124),(478,136354543165644),(482,11437445230550093045801),(484,140204511649982),(486,58337681405931764606984354),(490,869298094659272869),(491,80273342496835),(492,1117016417143218380),(493,945858736420995219),(494,1022576859608056048777880059908),(495,3689794720588882346055),(496,887298196832829572),(497,896305396087570564),(498,950348591616016516),(499,136905774383158),(502,1035946126090887302),(505,37728668508700704392643821735495566170989969915948),(506,14905446628856175190060),(507,13134536697925339521029),(508,446468079699696563647250194224706793029698),(513,116561924366468),(514,125358017388676),(523,12027736550504854511622),(527,8523368657784918950023),(528,126458200178887),(529,117661570228367),(530,126457663250566),(534,3948067158065498464297),(542,9408843893572164190248),(543,15053020595190753755202),(545,923326993851793540),(547,4095636594410358423596),(548,932334193106534532),(550,38388006895683748143300637),(551,986377388634980484),(552,13209345994085242626116),(553,106115221438621),(555,14021056788617746849869),(556,38388006882171850555097143),(561,126034501605920164077404172),(564,1491011),(568,9408979024651333779644),(573,1148544363783618662),(580,1121531561642000436),(581,623997043734096884014647525500),(583,1062963875161890992),(585,38387453520386983515840553),(593,7084410015749225414812),(598,1013429776952729733),(613,2150098843603716459575852614696964),(632,999917878962077846),(635,65893467756002448220799118),(650,9334975841486903722141),(651,129661795582611912733114394),(654,631423777459952433327488295118),(657,123709756735701),(658,122060287959175),(663,309517049787010576661472133124),(665,8302025743848468627606),(666,12986944728737795022865),(674,93694924242954495960981510),(676,314474552821352054828417941533),(678,1121496924207546530),(696,1117016417411662028),(697,1135030266232471708),(699,16711868599),(700,3726656681889508229128),(709,11437553318590417379350),(712,140203236532443),(734,1477236209624916038),(739,9298172442926567227516),(740,38387896273771052065546287),(750,123708950937735),(751,999917328870719671),(752,762647537981720837778584281129),(756,11363757328498919055401),(759,1112493574183149725),(760,76473081477279883321385105),(763,1333091880732508167),(765,8744788123567508594866),(769,1724939137335443543),(770,1612345298024652847),(773,5050681510304622628050017781981225),(777,968380035106267314),(780,123709958062225),(783,136901277679656),(786,89767428043307229095829545),(791,37783433323425292444385340),(792,1396149973305188390),(793,37783433354955438108090450),(794,11363649245956354228265),(798,4575283477618826264620),(799,1639370194458083372),(800,1639378441399271468),(807,136899667460124),(809,1116972981668618372),(814,1648378493358686254),(815,1648386740299874350),(821,139101174407330),(822,869298644079485090),(823,1540347081171722327),(825,1144045712428351662),(827,106115221594274),(829,3210102794234831904775),(830,140200551743650),(831,122060287959238),(839,1878068121400131634),(844,138555176222822),(847,9076870067984168173734),(852,837764099563708551),(861,4686036005155699957847),(862,1724914395572043824),(875,9408969986663807099036),(877,1144052860663316666),(883,14020088505352482938909),(885,106115154329757),(886,9372022455321329352886),(887,9187446921589798182964),(890,1603340847884836949),(900,1531279404817883187),(904,140203706269886),(905,1135032458745126981),(907,1751936540138848260),(908,3481897),(909,1769950938648330244),(910,1787965337157812228),(911,1860020734655873062),(912,1751958533056086060),(913,1823994134176776196),(914,3318039),(915,1842008532686258180),(916,945855437886111891),(917,15385147558010427047996),(918,11437553318590417379366),(919,3800452665381587591190),(920,79404835863474585599455221656684129098040165739833887381638184998),(921,3547445),(922,136903425556564),(924,76774980764688875527520398),(925,3481873),(926,3547409),(927,31133566489226846711226409),(928,3252501),(929,3318037),(930,3350805),(931,3186967),(933,3252503),(934,3800484193329906098198),(935,139104060145843),(936,3350807),(938,3318043),(939,3350811),(940,2629917),(943,3318049),(945,3252517),(947,3350821),(949,3252519),(951,262470492369517728868474404903),(954,3547433),(955,959364587702108307),(956,1148538315932745878),(957,3547447),(958,1769972931565568044),(959,124826092160020613624643610),(960,1783483730447679532),(961,14352044320389790793794),(962,1819512527466643500),(963,1842030525603495980),(964,38387896273771049448300582),(965,118761551708325),(966,14499618272979467206722),(968,126457663250575),(969,3121461),(972,1072164276793168497290850508841),(973,2150158273491163044391432973639684),(975,3137847),(978,136901480063140),(979,14942340130748496445506),(980,65289927088805083517845558),(981,1477234008655208465),(982,3350845),(983,19647332181198188725927944),(984,80273342496875),(990,3547457),(991,3252549),(992,218259904036963),(997,3449161),(998,3481929),(999,12987079838376689066064),(1001,3318111),(1002,224307217989731),(1003,14610298737421724516418),(1004,756685010740740136),(1005,1026900988382969956),(1006,954843394345042004),(1007,262472305868950137102397882384),(1008,122060220833975),(1010,3579082725450534387744),(1011,3449173),(1013,32644723786275777512120361),(1015,16644874342),(1017,1711437685778513980),(1019,1531274456680013892),(1021,864771401797632064),(1022,1134987379439861884),(1024,125906363785349),(1025,58035486826500206619902108),(1026,1143994578694602878),(1027,963850593599782998),(1033,3514721),(1034,819735405523927094),(1036,1035908187637710950),(1037,1008886589873487968),(1038,810728206269186100),(1040,15385071001765033975876),(1041,3449189),(1042,3481957),(1045,31133566489221897969254408),(1047,115759333264102050753159255),(1048,3481959),(1057,125358017388681),(1060,69822587354720235020370070),(1061,1860053722890649650),(1062,13134568224770857803817),(1063,15385039458423552778281),(1064,1139534415280120018),(1065,1134992872366907445),(1066,8412544059460740776073),(1068,9408974521602267603068),(1069,136354073264332),(1074,3137857),(1075,136351724003460),(1081,4990007617582350495526918747070519),(1085,14093884496543895789647),(1090,1531292598890307652),(1093,139101979811997),(1094,11400551763843150684201),(1099,11437553318590417354774),(1100,140204712886445),(1107,15385134050510213890067),(1111,106115221553213),(1113,1540282755446136851),(1115,1121518367436087446),(1117,122060555919507),(1118,9335034403677772824780),(1119,136354878750761),(1120,1787975785739886598),(1121,77075810226508334890238102),(1122,140200686092433),(1124,9408960992110882447510),(1126,99517144940689),(1127,126457864577158),(1128,1139531664957227170),(1130,139102919524565),(1132,136901949841589),(1133,2150175605558518093897895155974188),(1134,1035926876180766772),(1135,1878069770868924493),(1137,7969961822626411634854),(1139,1585320401322909713),(1140,123709353918621),(1145,49183504813245866964854251157456994308),(1152,1531292599561445461),(1159,1139548158973976733),(1166,1540300898462031959),(1171,7674768869354344947848),(1172,9187514495383337353363),(1179,32947139744644019507281964),(1183,923334691171475592),(1184,616559731612063674444254969897),(1191,2150098845719447346883892655210500),(1196,1013431976714764495),(1198,1148541614803321039),(1200,8302007727799147970717),(1202,8117540287060575830148),(1203,1139540462392582301),(1204,824251100920053800),(1205,11806353092076257116189),(1206,999917878962176183),(1207,5111783752647755086417758836416565),(1208,15237506057473788264470),(1210,136349240836228),(1212,19647258416744840498020384),(1213,67),(1214,1035947775090065607),(1220,123709823836365),(1228,11806776463426780045344),(1235,115461003124883),(1241,117110270566547),(1246,1720444884026400827),(1251,106115624304815),(1253,2535563670948496279326200072478766),(1255,118761551667379),(1259,1540287703718486098),(1260,12618036870511105556559),(1261,9298154414233064145051),(1262,828761848849604741),(1263,9076653869361651949718),(1264,140204377366732),(1265,1720444885033271358),(1266,1540282755446382614),(1267,138555176222820),(1268,9408947485158948487325),(1269,2150175607069896720337866682720260),(1270,3416421),(1271,108313439240333),(1272,106115490029746),(1273,118759605198983),(1274,9408852909568317645007),(1275,3383639),(1276,16643833956),(1277,3800452665382459850760),(1278,3383607),(1279,3416445),(1280,37782916796576829731733536),(1281,37783433354953239219109968),(1282,37783433354953239219109920),(1283,37783433323428041827393568),(1284,860283745827127432),(1285,140203706269907),(1286,4612235510912603635741),(1287,8523395679932774629508),(1288,7768477352751411295588703221243970),(1289,1116968033194614833),(1290,140202833592431),(1291,1711436585126060123),(1292,138003475005653),(1293,1139540462862532821),(1294,140204713017564),(1295,9371810785588281720979),(1296,9408839395470833500310),(1297,9187289247223657439284),(1298,3383679),(1299,314474552489432276284576596023),(1300,103364630306956),(1301,136905708208309),(1302,12415664168),(1303,1139547609217957975),(1304,1139547607807819828),(1305,106115691282594),(1306,1139528367697477686),(1307,2892061),(1308,140204712886460),(1309,136354543141080),(1310,38388006873149807222194205),(1311,29319919527919614859411478),(1312,311992929939422362203222278210),(1313,3137889),(1314,38387453493361538668937248),(1315,12415565864),(1316,4058747622509366665298),(1317,1711436585125765173),(1318,1148519072331514006),(1319,13135613059886018633764),(1320,1148519072331612310),(1321,3416405),(1322,29319919527919614859722784),(1323,2892097),(1324,1445708813008764960),(1325,250083535267882063511752671273),(1326,1585320401456832529),(1327,115465033918161135642271766),(1328,792725353370058887),(1329,140204713017532),(1330,14093884496543291547703),(1331,1724914395571945504),(1332,243207025469734916),(1333,2629943),(1334,135802304004277),(1335,7121280983149191700642),(1336,136903493345430),(1337,1139516820342235293),(1338,32039670540121858879045636),(1339,262470492037476332793191841836),(1340,136903694934200),(1341,1013431976446271693),(1342,103366442524819),(1343,1148539963320803478),(1344,140200686059696),(1345,1148557007630278818),(1346,14765711573),(1347,68916889132204192324452509),(1348,3449175),(1349,138555176222760),(1350,118761685786807),(1351,1139529467276443805),(1352,846771848238809233),(1353,3416373),(1354,76472675419212386325897270),(1355,139102986543292),(1356,139101979771037),(1357,999912929481638033),(1358,139100503318685),(1359,21103644603738430964414112925221240876),(1360,3579082725450399875080),(1361,3514709),(1362,139102985756733),(1363,15101255878),(1364,3383655),(1365,2941285),(1366,1720444883154198590),(1367,9187514498681872752846),(1368,31133566412668951580811305),(1369,9335052421375286984858),(1370,9335065933273479381197),(1371,140204444418232),(1372,140202833805520),(1373,101167217918013),(1374,9224371956933029240979),(1375,118759605215397),(1376,115465033918152339079282710),(1377,1148536114761842854),(1378,1148554259790749877),(1379,1139516820946288797),(1380,19647332235249081842450464),(1381,3121509),(1382,1391681012522254396),(1383,14020097521897922011165),(1384,314474552304843223513463930918),(1385,136901613240372),(1386,1121512867863625782),(1387,11437553318590417354790),(1388,1855518784765788192),(1389,38385793119740276106379296),(1390,38388006873149807692054560),(1391,9408947493957323702462),(1392,5152286701149666042906178862850184),(1393,76775054650753708889129102),(1394,37783433282875301464260644),(1395,37783433305389451108974621),(1396,314466088827936701284025155613),(1397,311994441502525245713119985710),(1398,274854729019115366590001463342),(1399,123709488275613),(1400,314473645684364581773125361719),(1401,1724930340168548422),(1402,2892105),(1403,3579082725450534092808),(1404,31133418946813199999303688),(1405,140204712845519),(1406,38387896201690914952200230),(1407,7221379674953011468425913254453316),(1408,1032498819066746063026261762116),(1409,1139514621721690274),(1410,3449129),(1411,117112082825309),(1412,112711687086220),(1413,37783433305411993916276796),(1414,37783433305410893599178784),(1415,1387141674270367780),(1416,1603349094557589540),(1417,101167352160420),(1418,12618144956902162448454),(1419,11437445226701466705942),(1420,139102919516317),(1421,1396149973036736550),(1422,13134536697924198768681),(1423,38387896215219308503482400),(1424,76774980764688875326193806),(1425,2695479),(1426,1107986675685302422),(1427,1724931989905834064),(1428,314474552489432276285918773270),(1429,3514711),(1430,869298644079460514),(1431,10920927384338698674214),(1432,136903627808952),(1433,1121502422369583261),(1434,1589806406750928928),(1435,29319919527907518889558048),(1436,1531274456545656883),(1437,16644890724),(1438,1540282755446382662),(1439,16644235396),(1440,37781330218939061262123040),(1441,37783433305411993916112928),(1442,16711901399),(1443,1139541561568633005),(1444,1148555905367113890),(1445,28412966863738020437475350),(1446,3514697),(1447,163282174902280),(1448,2951794330158475034632),(1449,1108005919353659542),(1450,869295894964748445),(1451,1531279404817883218),(1452,1585320400853245984),(1453,999903583431532694),(1454,9076834030941080535190),(1455,1026919676791791668),(1456,67103315912816914985099409),(1457,1026920776303419446),(1458,14020088513049064480837),(1459,846777897297813668),(1460,1139528367697362984),(1461,15385147566807593812028),(1462,38386973832974677137874966),(1463,851279847053607069),(1464,3984951637364395507720),(1465,262474118076930293647676858374),(1466,101167217918125),(1467,990895282651799685),(1468,9408947481311798935702),(1469,1720444882952634419),(1470,1531277205324841037),(1471,14020088513048997437500),(1472,56494056017969720086977077815275651095),(1473,1148553160883396798),(1474,118761685827679),(1475,1441256888481579040),(1476,6715317457704702353462),(1477,11437445226701668032534),(1478,118761551708253),(1479,37781330218940160975044630),(1480,38388006873149807557795872),(1481,10920927384338228887560),(1482,120958896808083),(1483,515041394061004091374806638734),(1484,126035128835757662777286697),(1485,29319919505397767626555414),(1486,936843839980814476),(1487,1031445275444158597),(1488,9371909852130196578344),(1489,945853788819996819),(1490,1148553160883421371),(1491,3579082717203525869585),(1492,29319845686888028522807328),(1493,309521885785499986357414895657),(1494,9150593984538441351351),(1495,1013430876732792965),(1496,9076870067985174544455),(1497,120960977436829),(1498,1396198901304148006),(1499,569519520243489608599902273670),(1500,9408654724793481052317),(1501,1585320401457348685),(1502,936835043887792261),(1503,76170444067904166254846092),(1504,623988277804311466755734347916),(1505,113260906021007),(1506,11806353092076122742801),(1507,7084252354570109820981),(1508,1032508491654038715962998825001),(1509,8302025743849005637831),(1510,37782916814591228576940092),(1511,118761685950660),(1512,3800484190580992409622),(1513,136901949841586),(1514,135252212621474),(1515,4685936913318104653886),(1516,869295895300292753),(1517,9298280477630107295781),(1518,9076811514592278274183),(1519,382835658697400326),(1520,554002134573219925),(1521,106115624272017),(1522,114360954527880),(1523,1013430876934693071),(1524,1121531562246709432),(1525,990895283725639825),(1526,8194885793539350052406898240856096),(1527,1607853794636169276),(1528,14020088505353087189077),(1529,9076811514592278274246),(1530,1026921332502495364),(1531,37783433305411993446514748),(1532,123709958062285),(1533,1031448570488528965),(1534,963850594338021462),(1535,7969952822024495104181),(1536,31133455808773400576704534),(1537,9076694401758298259591),(1538,314470321470415540720478142508),(1539,7084369465202650300469),(1540,1139534415615606868),(1541,569516195697485668369336287366),(1542,31133049957874784706830358),(1543,972878686729945221),(1544,123709555400911),(1545,15385147558008749203492),(1546,31133049903827740552118294),(1547,123709554417745),(1548,136901412290614),(1549,106115490054306),(1550,123709958062287),(1551,123709555400912),(1552,1013428677374484637),(1553,1013431976647655581),(1554,1013430327178879133),(1555,12987070831177568526368),(1556,12987070831177568362525),(1557,7637807827212045525128),(1558,14228463700),(1559,614087475174631445589416927273),(1560,465557787682868470582723969438175038078995),(1561,1040432681274720431),(1562,9224227824150620029085),(1563,9371513496330056687701),(1564,846777897163235461),(1565,120958897053853),(1566,139105000005820),(1567,9076770979996205637767),(1568,1035945576267300947),(1569,1139516820946329762),(1570,1148524020201070754),(1571,140204511650014),(1572,1139547059999383758),(1573,1035913683047981109),(1574,67102135271651103778979985),(1575,1135012671898640540),(1576,1031425481885761669),(1577,1148555360442638399),(1578,125358822826131),(1579,6789217068525882196125),(1580,1878056576125411364),(1581,105016045478050),(1582,1612349146651205670),(1583,9408852906269715611783),(1584,139649050722388),(1585,108210298300759652438523911),(1586,1117016417478754461),(1587,1013406682913538184),(1588,990895283188768901),(1589,1612345298226176038),(1590,14905446628856040898589),(1591,1148553157863153826),(1592,1585335794821341216),(1593,1878056575655616589),(1594,436896997912608790),(1595,123709823844447),(1596,1139516821281816738),(1597,32039855025580842439712786),(1598,972894631594369157),(1599,1121520016569073788),(1600,14497022135),(1601,1720444885033402430),(1602,9408947485158747242658),(1603,1148555360443547711),(1604,17114259637),(1605,262474421489161483201370275844),(1606,118757323317381),(1607,125355601207437),(1608,14430150852),(1609,1148557009710989502),(1610,1026906483659022389),(1611,13208364209366676987945),(1612,1139511872942481555),(1613,14905541226988472623148),(1614,1139527816062607517),(1615,118209446625427),(1616,118209647952019),(1617,118209647976595),(1618,1139547610023633080),(1619,38388006895683750760792096),(1620,4685909893919564873760),(1621,1396163717401862163),(1622,1531277205727518788),(1623,12987079838376621506589),(1624,7121298993149788831901),(1625,123314344747336099095494722),(1626,9408956492909435797708),(1627,125358352932996),(1628,13208332681418425950249),(1629,136354408882380),(1630,990910679572848773),(1631,1148536115432800413),(1632,11437373169107428777991),(1633,1139546507760279709),(1634,140200686092464),(1635,120410818715788),(1636,208924121587772),(1637,8412706206641659805853),(1638,517282369375186869726752533728843304239136),(1639,972895730905170070),(1640,1711436584052072507),(1641,13208332683068834242601),(1642,9408965508355497582782),(1643,9150580475938649784477),(1644,136353871487108),(1645,115464222261428487545389103),(1646,1148524020133838998),(1647,1720444882952527919),(1648,37480722203628425615786028),(1649,135804183290021),(1650,122105418783589787157012497),(1651,1639378441399271473),(1652,75864707303714712369528861),(1653,3800421122591674408982),(1654,767612286896954306927079505956),(1655,106115624304809),(1656,114859759342597481028755488),(1657,13134545706772720951337),(1658,1612345298024325127),(1659,995412629462950021),(1660,123709555384525),(1661,14647106643980540108804),(1662,1396220891536703526),(1663,1603340847884836932),(1664,8032705751221024315005588545470493),(1665,1639370194458026028),(1666,968378385771675814),(1667,517521505343009488080813179037),(1668,1139516821281841314),(1669,210015244607582),(1670,519972560299795235629690440237428496515116),(1671,107606942186589563183054925),(1672,140203236507838),(1673,139104865665236),(1674,12349218951),(1675,170158797070203461017491916287379673071620),(1676,1477234009393643528),(1677,972894630118359221),(1678,162730472685573),(1679,1026940575633997924),(1680,1148555359436914878),(1681,1333101226581327889),(1682,1031444175731146949),(1683,8153924806872417345577),(1684,130868618288730361685082120),(1685,120956816351372),(1686,15385147574503235821645),(1687,38388006895667805359087654),(1688,1148557009711014095),(1689,140204712624301),(1690,140204712566957),(1691,113811265822860),(1692,127008023109777),(1693,269902968788186869195566759980),(1694,136349911523381),(1695,76471494859125663271723153),(1696,14905446628855839596585),(1697,981902380337037398),(1698,3579091739247529984008),(1699,38387896201692564689485856),(1700,1950094376940568608),(1701,1531274456948449348),(1702,1589840494832894014),(1703,38387453479834795660148768),(1704,1139547059999326365),(1705,76473265944715673285705885),(1706,9150557956290641444996),(1707,31133566412661804285370376),(1708,31133566403654604560826376),(1710,106115624304785),(1711,13134536697922923634724),(1712,11806479192864413949969),(1713,9076811514592278274198),(1714,7674777876554807648392),(1715,1720480069539577939),(1716,1004406081533894796),(1717,1026939476592181380),(1718,17114456239),(1719,113809185407112),(1720,62871669760841434258440337),(1721,9335178503470605254818),(1722,986407079945846941),(1723,38388006895682650913603616),(1724,38386973832963681350492182),(1725,8412697201091874013390),(1726,2941239),(1727,1148553159809269922),(1728,122408425186410819356295234),(1729,136903425572948),(1730,4685896367176019271718),(1731,3800484175735572308009),(1732,1860078462237917271),(1733,1139516821416157346),(1734,136904499314788),(1735,1535794549719973938),(1736,140201625485474),(1737,1121514519011147972),(1738,8523395679932775022742),(1739,136903963369685),(1740,1000352270494106844473351020576),(1741,1139531663682060445),(1742,1004420928095387712),(1743,5152286701149666038388835004514439),(1744,123709823844559),(1745,9297978721614351212598),(1746,810740847498403892),(1747,1135044009791553590),(1748,136901278072884),(1749,120409140994188),(1750,1589797059492626440),(1751,968389929234120836),(1752,38387896273767753061204000),(1753,1720444885033402462),(1754,990904630581108881),(1755,140204712829133),(1756,114360954527884),(1757,140204511772847),(1758,792713258406576263),(1759,12987985061900917964832),(1760,1603350193599430733),(1761,130307430326404),(1762,108211847827261846859669536),(1763,71334740861516989099909253),(1764,11437445232199360462895),(1765,69288524554125769767944327640436555842),(1766,1108004270018969747),(1767,7261414630130764430353781572075586),(1768,140204712845487),(1769,936845489248256133),(1770,115465919361883271307444302),(1771,8412683654553561759844),(1772,14020088513050138124341),(1773,131407076188294),(1774,16711868600),(1775,136900472766504),(1776,1135030266232430748),(1777,837766849014022289),(1778,999919526551462038),(1779,92369111253032),(1780,1031441426817859781),(1781,136904298660023),(1782,1139534415280120004),(1783,1603336999258103813),(1784,616548545137166692984789049396),(1785,1031448024223228109),(1786,118761685713079),(1787,1148544911525945506),(1788,126457663250569),(1789,886396201694690895436865437737),(1790,140204444491960),(1791,9076770962951963558023),(1792,1603411766250586180),(1793,115464517409333669045854276),(1794,38388006895683748747452445),(1795,139102986404013),(1796,37782510954696409440813088),(1797,118759605018757),(1798,6752265018737953939496),(1799,609136020532996765652402487430),(1800,136903493329064),(1801,756687760258048040),(1802,118759605018759),(1803,26296571794562482897608708),(1804,9408979010358152020125),(1805,14497022087),(1806,309514329740872988338164072470),(1807,14497276088),(1808,8412544059460740776068),(1809,7674638263315883761800),(1810,120960977641668),(1811,4501446954581060010003),(1812,140204713124047),(1813,136901480038575),(1814,3800484194429753286741),(1815,5152148024963456504588312125120552),(1816,5050931584468169460148516778680360),(1817,309516143240291881925116133414),(1818,140202632216759),(1819,101165137272965),(1820,9076770979996407218326),(1821,38387195238940657437827113),(1822,1540287703718486038),(1823,968378385838825638),(1824,732917934022602877949127720968),(1825,114358941220999),(1826,99143944944950097314693188),(1827,58337681405932864185581713),(1828,1585336894333091919),(1829,1035925232349929606),(1830,1121490876490883204),(1831,226504764604424),(1832,6896281736338326593711902633803780),(1833,6973648462321869226120),(1834,4612122917624860639254),(1835,16710942820),(1836,6896281736338511092681136326983686),(1837,233650919079944),(1838,17114456257),(1839,1603336999258464292),(1840,14497276040),(1841,9408979001009820156061),(1842,12581143367518601535526),(1843,936858133631959175),(1844,609136020754362200886062203014),(1845,12986944728738600329245),(1846,2695489),(1847,17114579119),(1848,123709823819986),(1849,123709958094993),(1850,1013423728363954326),(1851,125906699329705),(1852,17114521813),(1853,140202833731774),(1854,15101264079),(1855,1071986467646464175),(1856,923317647600320647),(1857,9150575965740274655389),(1858,3579082718850914066440),(1859,9408979023552426246306),(1860,1139540462862344349),(1861,136904298971344),(1862,96718751479049957876768785),(1863,140202631618623),(1864,1000352269719158940293994381341),(1865,1031445275242807429),(1866,120960574963798),(1867,17114456254),(1868,9335178530960543547549),(1869,10957820880733260390441),(1870,14228693133),(1871,140204713099439),(1872,936857034120347781),(1873,1121515068766847160),(1874,9076770979996205965462),(1875,136904298659990),(1876,1540282755714834454),(1877,1540300897656692758),(1878,136901815607474),(1879,16711868609),(1880,5111731758257049345309530671882248),(1881,51344007512730298545539453113579569196),(1882,101166412357777),(1883,118761551708365),(1884,1387154318989631524),(1885,19647332235249081641074710),(1886,11806208975237504278545),(1887,14093884498192558989367),(1888,124834577955048838641868832),(1889,15385134050509878386741),(1890,16980386005),(1891,74357424381469331744276617),(1892,4612235510914549817373),(1893,16711868585),(1894,999917878962151559),(1895,11437553313092724973609),(1896,1860043277261791270),(1897,15385147559110341468186),(1898,13245334237813953413158),(1899,115457101809195093984813111),(1900,122055857528847),(1901,139102651064477),(1902,7121289990348714901666),(1903,1130525566757953671),(1904,1013431976714764493),(1905,3800421137435417001991),(1906,9408852908468806017232),(1907,120960776315027),(1908,1148539963052490914),(1909,140204712960188),(1910,9076626847212990808211),(1911,14942159966419147702278),(1912,1441256895997812796),(1913,7932955736241568268438),(1914,136904230862944),(1915,140204712960220),(1916,990910679572619397),(1917,16711852215),(1918,136905708183736),(1919,11363649245956488470569),(1920,8080619758073603604627),(1921,15385134050509878370341),(1922,1148518522240155798),(1923,139101174309026),(1924,1148554259522584733),(1925,11806479192865823432736),(1926,981901280825409620),(1927,9408654726442077364369),(1928,69823657410009289765077124),(1929,990904628500709521),(1930,1013422626637562001),(1931,314474552489310664250559447078),(1932,886464203846024866999950450725),(1933,2576128490155799620174094440783916),(1934,38388006945224996063715360),(1935,38388006954232195318456352),(1936,1842018981268332550),(1937,15385147560759206117436),(1938,959366236768223379),(1939,1144037465621446861),(1940,93702007797182400056147986),(1941,9335178522162974015650),(1942,1315079681447624741),(1943,14496628871),(1944,15975344272682642743337),(1945,136903493566660),(1946,1121513418089037878),(1947,140202833797265),(1948,14020088513049064284205),(1949,9150593984538441351318),(1950,14564368470),(1951,15385147558008279416877),(1952,1540278905007923207),(1953,114859759342613973703311405),(1954,140204444393656),(1955,136904298651829),(1956,1540287703248683030),(1957,828762948495523990),(1958,1013406682913554568),(1959,140204712763580),(1960,139103322169557),(1961,116010826244260),(1962,15237573608719084118071),(1963,936844941103079560),(1964,1117016417478811854),(1965,11474338740137988890665),(1966,888917421988829625818294951977),(1967,16711868597),(1968,4686022490505305563183),(1969,31133566489222998084861974),(1970,1860047126156558374),(1971,999903583431532686),(1972,123709353541768),(1973,8781663611061588770958),(1974,16711950519),(1975,1711436584253612092),(1976,1540287703248429078),(1977,138003474981060),(1978,1026944424730042468),(1979,123709957972125),(1980,1139536064413335652),(1981,170158797699039872445873782158025629630492),(1982,1396163716931960851),(1983,15385147574503101579341),(1984,1139511872942538909),(1985,5111684741021174851497918815338629),(1986,732948758531360015135107252228),(1987,118761685713043),(1988,123709353820296),(1989,1148555359436914863),(1990,14020088513049064382509),(1991,549710667369995814319500083332),(1992,1148554809278374045),(1993,123709555400909),(1994,93701048859258631020257321),(1995,72240364842119498454966313),(1996,136903760986196),(1997,8412679160296561352741),(1998,262470492295739762522475372550),(1999,51177306242105847302383458256748167174),(2000,1148557009912447198),(2001,1008926177124515936),(2002,262470492037476332790507159556),(2003,15053020599039849799746),(2004,122105418783589787157012521),(2005,1000352269719158943043713048608),(2006,1477234009930588228),(2007,1148538314254688406),(2008,136902083379264),(2009,864795044384989340),(2010,119687567288493311217205314),(2011,118780872923779590154469442),(2012,31133308234822459631001641),(2013,9076870067985173766183),(2014,13134536681430517702697),(2015,14429913224),(2016,14093884498192760496190),(2017,10920927384338698674184),(2018,1013431426018943123),(2019,38387195256942960648298537),(2020,15089914069593136472110),(2021,15237582618667923464254),(2023,11843381709105365966910),(2024,4686035998007800537143),(2025,9408978992213727133853),(2026,1711436585126027349),(2027,3800484193329906098217),(2028,13134545706773861802025),(2029,936860884424425617),(2030,1585320400316006429),(2031,14496702599),(2032,7711153400711058325512),(2033,1612356293946564646),(2034,1477224662940590097),(2035,15237474527328594223145),(2038,119687567144360528807575596),(2039,11806488200064071442464),(2040,945856537599066259),(2041,11806353092076256960529),(2043,11806208965891655467037),(2044,140202833838225),(2045,14020088513049668362285),(2047,810728207007424564),(2048,14093884496544365289527),(2049,855786744074911886),(2050,11806208974138462560295),(2051,62871780490838325389918353),(2052,8412706195644597207197),(2053,2150158270771006118239627001348102),(2055,623990696688986379089479696412),(2056,1148524020133937302),(2057,106115624263856),(2058,115465919361872275654205518),(2059,10920715712406963281926),(2060,1148522919614660648),(2061,628941247698933842576762085512),(2062,16644235318),(2063,135252212621462),(2064,10920963408737201324040),(2065,378322711543431174),(2066,139654687866980),(2067,38386863053417298511839264),(2068,7305658333200229924999),(2069,140202632208552),(2071,119688268305299409180672066),(2072,29688357502980),(2074,14020088496555383365692),(2075,8781505959233355653262),(2076,140204712976577),(2077,106115490029732),(2078,1643850149081956356),(2079,1148557008100139191),(2080,1139540462795194525),(2081,940944446718610369150523506732),(2082,1477228511097069575),(2083,13208364209364596613161),(2085,172881056756032506483387056553678235385860),(2086,981897982156111924),(2087,28317776302992558027903688022702974432708674076676),(2088,981897982156128310),(2089,124825649622825273462874167),(2090,378317763405463556),(2091,1135026966690889852),(2092,1035947774888738918),(2094,1878056576125411410),(2096,63473212966837899587181743815665393708),(2097,1026903737162039396),(2098,626472314848247813029474246697),(2099,14497021975),(2101,981897982156013608),(2102,9408965512753543741602),(2103,9408979010358152175778),(2104,6789217066326187851933),(2106,139104865493175),(2107,7231862353554427674757),(2108,14020088505352482988085),(2109,114859316620739711664037924),(2110,140202833543351),(2111,14905446628856040955950),(2112,6198808639032118452264),(2113,139104865493046),(2114,1540278906819895303),(2116,1603338098971279396),(2119,9335115471767049879709),(2121,6457121613859492298888),(2123,792729751416569992),(2124,136904298733591),(2125,140202833838296),(2127,9335043388883439165585),(2128,14315123785353289572356),(2131,855780146803818641),(2136,11363649248705133297709),(2139,9371648620262064889941),(2143,15385048483766427336781),(2144,11363685274753373192237),(2145,123709958095055),(2146,67102135280663800927461526),(2147,1117016417277452492),(2152,14093884496541143916583),(2153,3800484190580791099414),(2156,140204444147890),(2158,9408979025201693687970),(2159,9408978983966718836893),(2161,1932099771653857362),(2162,1148555360577765478),(2169,38388006850642805812371511),(2173,609126650177158998776142250116),(2175,29319845686888028388589600),(2180,936862533758886024),(2182,74961592098329422049026198)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17444e08d27136d 0x74c54586150c36 0x356e4c68d278a1a 0x171a63fc30918fe) (w 0x148c74585d10ab6 0x27020e9c98d03a6 0x3f3625a8c0d0c22 0x161c3e683910865)) (q (w 0xf147dc8bd70f42 0x15c30889c1081a 0xa8433d89c9022a 0x39407184b51242) (w 0x26dc7e689b71516 0x25bc63f837f1516 0x14340e98c7f1242 0x2a2c7ca804283a7))) (q (q (w 0x10e28686a70912 0x143455c8f910915 0x1954505448b9ab6 0x2634304840109ae) (w 0x9344db8d27081a 0x122c07980ed0ffa 0x143435384890b3e 0x20c438c8a8b0382)) (q (w 0x254a021c0430f42 0xbfc186893b1a4e 0x25be42c899d1bfa 0x184413b805f1d61) (w 0x10c25689c11112 0x3e444a987fd10a6 0x2ae407980ed0a46 0x3bec5f4893b061a)))) (q (q (q (w 0x1224545896f131a 0x21644ce850d0d4e 0x24ec24589528087 0x10c6fe82ff061a) (w 0x415a021c859133a 0x2d147c98c1f090a 0x254a245c50d154e 0xbfc186893b03a6)) (q (w 0x171e25585c6895b 0x17c30d8579136d 0x15e624c8a8b1112 0x2f64308c0d91241) (w 0x12b40e989530af2 0x267402189d511ca 0x263461188ab0916 0x164c2e885290a46))) (q (q (w 0x14346d3850d0b8e 0x156c308898c8af3 0x167482b85631156 0x15e42eb8e8b0b26) (w 0x19dc4a945798a1a 0x10c4ea88e503a6 0x3db449d848b133a 0x12b44ea41d38af2)) (q (w 0x74c245899d0086 0x161c2c483908087 0x49c2a9852683a7 0x1dec3de81ec8917) (w 0x1a5c34e870a83db 0x149e15a8bd2895b 0x413a2a9c04313a1 0x2f6c4e845799b92))))) (q (q (q (q (w 0x279a2e3c921120a 0x248448289d11eb6 0x214e1868c1a8c23 0x214c4a9833707e9) (w 0x216647289c90652 0x44c1868fa912a5 0x1c640fb81f300ae 0x1c8c42c8b0f0f2a)) (q (w 0x38c4bb89c901b6 0x274430883c505b6 0xa8477189050382 0x171e2e384b51242) (w 0x24142e380e519d5 0x274434c89210542 0x184634c89d08b8f 0x1a66294853b201d))) (q (q (w 0x6442f58ce703e5 0x1c8c16e86050f0a 0xaa4153877b1062 0x27945a587f90fea) (w 0x1dc40e089771392 0xfdc25a87e31a1e 0x18442ed8905103e 0x21660c88d5e8c0b)) (q (w 0x21641fa83d312a5 0x21661bb89c904d2 0xfd44a986991fad 0x272442c81f30322) (w 0x24140e085531356 0x176c2e389d10612 0x207c3b88611136e 0x25dc07287231f72)))) (q (q (q (w 0x176c482881f07ee 0x40f22e3c9b70c22 0x171c5a586050552 0xfdc0e084b512ee) (w 0x26dc2ed8905103e 0x39c60045c78c22 0x3b442e34605882a 0x7044db85db0c0a)) (q (w 0x171e25a8611120a 0x274234cc2770f5d 0x20b22e3c5c70c36 0x26dc2ed8c6b1b96) (w 0x70425a89770c36 0x16044e889050c22 0x154c4d585c70afa 0x38c0c68bd08b8f))) (q (q (w 0x26dc4e08b250f4a 0xbd4356861b0c2a 0x27442e3893b0242 0x195c2958dca8b8f) (w 0x275c5248fd70fe2 0x186c4e089b70bb6 0x274425a89770c2a 0x154c4d58583120a)) (q (w 0x1b542d2870e8c23 0x2aa44ec8dce8f4b 0x14ac29b885993ee 0x26dc7ec8fd7103e) (w 0x185430d86111382 0x26ac25a89770b8e 0x154e48289d10aa6 0x154c2e3c62113a1)))))) (q (q (q (q (q (w 0x18460868b248aa7 0x239663e86a3181d 0x248603480630ff9 0x25be260854f1ce1) (w 0x171e4e885c71c21 0x3fca4bbc5ad1b3d 0xc0c62249c98f7a 0x1414184811693ab)) (q (w 0x26342a9899d13a2 0x154c4ce80f70b8e 0x1f7a2e3c5c7131a 0x2d5a298c5310a86) (w 0x1f7e6e085430d12 0x12841f7805f1541 0x9424f3c1751326 0xe6c6884a498b06))) (q (q (w 0x2a8636186e49517 0x18ce31c85430c65 0x34625e8c6891bdd 0xa9c75d4bd78812) (w 0xff426d4bd9865e 0x2fa61498de297b7 0x28f22e6c5990b99 0x1bbc48a4c458a8e)) (q (w 0x3ffc08a46ef876e 0x3a3443b8dcd01ee 0x248c75f88710f7a 0x4841db89150b56) (w 0x23ac35582b91216 0x79a63fc57b0c42 0xb9c12d861513e6 0xbfc47184f50d46)))) (q (q (q (w 0x242431086ab01fa 0x47c76948e398fe 0xcfc64d8c050eaa 0x2c7c78f880d065e) (w 0x1b142df8b431d92 0x12e402c80dc823f 0x1f2c5ab81970866 0x20344078a5318b2)) (q (w 0x24545af85bf1d92 0x1bbc15c890b076e 0x188447585e30242 0x1b1447184070af6) (w 0x16ac49181891222 0xca40a347558242 0x20743e481230e56 0x45402b80690866))) (q (q (w 0x2d7c73384070242 0x21dc44884af00fe 0x2d140ba8173209a 0xae448585e30eaa) (w 0x123437783b7122a 0x62448888e309da 0x300c60544ed9b52 0x2aa465c890915a6)) (q (w 0x12cc2038b570fc6 0x3dc27984f10d46 0x24642ed81891222 0x22d430d8615122e) (w 0x188447586ef0d56 0x272440b418989da 0x1104225856e89db 0x1eec4098ec08adf))))) (q (q (q (q (w 0x288c48946ef8f66 0x245409085390312 0x38c08a4755876e 0x370438e8fb50e5e) (w 0x20b43bd89ed1efa 0x246c0e08cd3106a 0x244c02b8121121a 0x1741db89150312)) (q (w 0x2422448c5db00b2 0x246444888b59df6 0x244430d8615122e 0x43fa30fc61f0eaa) (w 0x1d560b983410a82 0x36a23fbc5390fed 0x244c3e38aa918d6 0x185448c81c10312))) (q (q (w 0x19ba448ca4715a6 0x20cc26b81151656 0x245c5af8cd31222 0x224421983e90c36) (w 0x244c30a891911ba 0x2b4c523861f0312 0x244426184d68cdf 0x18c30d881d16be)) (q (w 0x12841f4887700d2 0x224446e84350866 0xedc48a866f0c2a 0x187e30f81891226) (w 0x24645088ed71169 0x484486891b0c2a 0x62448982b91216 0xae648883b7122a)))) (q (q (q (w 0x244415c8f451245 0x14e46f842b98c3e 0x244c090891b0572 0x245c1db89150312) (w 0xdfc4b541898c36 0x62428589408573 0x4861db89150242 0x23aa1dbca531cb1)) (q (w 0x244c48881211b4a 0x4860c485050a16 0x3dfc0c4c80d16b1 0x62646f81888c3f) (w 0x19be24d840b0fc9 0x1f962be84bb14a9 0x18ec7fd8acb19fd 0x1b142c18a1120c2))) (q (q (w 0x21de03e8b9c903b 0x3f92448c49b0b81 0x33342e148b58942 0x1b8246ec5410682) (w 0x116e29e85bb08b6 0x1c82090c121123d 0x14f43c648df86fa 0x12f47a48c3091c7)) (q (w 0x2372475ccfb0e4e 0x24260b98c290afa 0x1e4246ec17311b9 0x19b41e947918922) (w 0x232c621466d879e 0x23944b2490b8606 0x24463628ae6921b 0x6ec3bd877519d9))))))) (q (q (q (q (q (q (w 0x24562cd8c1c9227 0x430a48bc9d50241 0x2cb4090459b8b36 0x243e7b9890e9233) (w 0x2d921aec35d0241 0xe0c18d445d88ba 0x3302366c6cd054e 0x14ec4c6491b9e82)) (q (w 0x248e34a901e923f 0x45408b806f0621 0x32ac1be8fec9283 0x1d943b1874301be) (w 0x425a3a1c021033e 0x418a0a6c34f029a 0x25dc3ed476381e6 0x49c09182211a3e))) (q (q (w 0x234c0b2816d024a 0x25de03f807d0ec6 0x25244988ed71371 0x234c519839d0cfa) (w 0x130418f80cc9393 0x24468f82210fb6 0x234c0b28097012a 0x275620284d8863f)) (q (w 0x1f403b8763063d 0x347a18fc07f027e 0x375a4f9c5930b3a 0x168c68f4a23820e) (w 0x18c05b4acb8b52 0x130c1f28d1f090e 0x25446989d50982 0x2cb63b1816693ab)))) (q (q (q (w 0xc741d5809513aa 0x28cc1ce867d18b6 0x234c09f8145063e 0xc7e03b807f00fa) (w 0x154056c0ad092d 0x5b420d825b04c6 0x1f6c09381070022 0xc7c03b8b950296)) (q (w 0xeae03f8acb012a 0xeac0a08a2302cd 0x25403b807f1596 0x27560a08b2c8757) (w 0x95e2538257016d 0x19c413380af092d 0x1dc3b140af9372 0x2b602480ac892f))) (q (q (w 0x2b402a8485016d 0x5b412d826304aa 0x1f6c0938011092e 0x1fc4ea8b950296) (w 0x98e04a831f00ee 0x25403b825512ed 0x129e2ab8bb2892f 0x2540318497016d)) (q (w 0x347c24389f30756 0x98c03f831f094e 0x26d42858d6a84c7 0x1dc13187db0986) (w 0xeae0928b2c84c7 0x18c6b584c30fb5 0x5844da850b022a 0x5843b1816482c3))))) (q (q (q (q (w 0x98c11081250756 0x25c03b807d11a6 0x1fc18f84a71a3e 0x13c68380b682c3) (w 0x25da131c7db008a 0x25417187db008e 0x26d42a682ff0a4e 0x27cc03e88d3073a)) (q (w 0x1dc3b1807f1596 0x48c03187da863f 0x2b2c4f9816512ee 0xeae03b876300fe) (w 0x8843ed852107b5 0x25404881591a3e 0x1fc03e88d3012e 0x385a24bc0770ec6))) (q (q (w 0x24c437289e50676 0x15ec09a8963063e 0x234c33e89b90d8a 0x8c4358a8913fe) (w 0x27244348a5309a2 0x14e403e84970756 0x268425a8039136e 0x264c0b0898313e6)) (q (w 0x252218fc07f1596 0x125c1d5831f1466 0x347a18fc07d11a6 0x49c091828f04c6) (w 0x1fc0b58f6702da 0x1f4519831f00ee 0xadc61a426391a6 0x8841a787db0db2)))) (q (q (q (w 0x25c04a80911a3e 0x1f44698a3304c6 0x30d2131c07700fe 0x1b6455e82b7028a) (w 0x24468f82210fb6 0x1f44698097012a 0xade18f807700fe 0x95c4d08b6d015d)) (q (w 0x14402789311326 0x1f6c0828107008a 0x48c11080e31a3e 0x5ac7b3816d024e) (w 0x1fc03e88d3056e 0xc7c0b0898300ee 0x152027c2631292 0x2b405b84850ec6))) (q (q (w 0x884376825b04aa 0x156469867d073a 0x15410e87631641 0x156469867d073a) (w 0x15468f81271659 0x98c18f807700fe 0x111a02ac07d009e 0x48c59640ad849e)) (q (w 0xc7c03b80550fb6 0x132419180cc80ab 0x55c68f82210fb6 0x57404b80950122) (w 0x1fc03b804f00aa 0x264a027c8d300fa 0x215c64f8a251f82 0xddc37d87f3143e)))))) (q (q (q (q (q (w 0x3ed47dc8d8c80ab 0x26c425a867b0e3a 0x3e3a057c2a112c6 0x26d405789930a0a) (w 0x2e403788fb01b6 0x11542b484671306 0x268405d800d11a6 0x2d144da41059f8a)) (q (w 0x1ccc0f68b0e820f 0x2bc5be87ed02af 0x3ad2057c0db096a 0x2bc47d415d861e) (w 0x41c4c989b502ba 0x41468f821b1306 0x1544dc83a71262 0x4844a489b71342))) (q (q (w 0x316c1ab85291f8a 0x5241948b6f069e 0x25c04a8163028e 0x48c05d804f11a6) (w 0x121c68f405586ee 0x316c28c80b508ce 0x59c46981470292 0x156091804f00aa)) (q (w 0x152057c397069d 0xde416c40558ec6 0x1fe40dd877b02f6 0x12d415089e51696) (w 0x63c3b981f2820b 0xecc1fa82d51e7e 0x41606d81050542 0x134459e84270b75)))) (q (q (q (w 0x12d43f687f9102e 0x6fc391810502ae 0x26d40ae80db11f6 0x258c4d884b51ef6) (w 0xa844d080bb026a 0x16ac22c89b8820b 0x4162bd81051326 0x41449885271369)) (q (w 0x3f1468f85691306 0x5a419485290a32 0x26dc5b78121012e 0x48c0b2809506ae) (w 0x13c3b1814911a6 0x347a082c0550246 0x121c0a4851908ce 0x254141816b016a))) (q (q (w 0x234c0828949069e 0x51c02a8123009e 0x32d2027c04f0246 0x156c5ed40558b4e) (w 0x41e07d841e820b 0xb2a086c10d11c9 0x278a0aec2ad05e6 0x22bc6c34161905e)) (q (w 0x1cc20b1c20304d2 0x3d8413482290c72 0x80c0e082271b0e 0x26320dfc6c50542) (w 0x3ce20f6c99d0aa6 0x122a10ec5e90f26 0x392c84b42298b26 0x12540b2425583ce))))) (q (q (q (q (w 0xa94453425782d2 0xa0e1e682e484c7 0x116023804505c5 0x48215bcbd50241) (w 0x24c13342e59ae6 0xad4780409383b6 0xa441a78c3a83b7 0x150444d431f850a)) (q (w 0x14f40ff43238a72 0x146028816c83ff 0xe5e7f7907f1b31 0xeae2df8c131019) (w 0x2a1e6c50102fd 0x10c4d543ff87fe 0x116601c8990883f 0x1f42245c5650df1))) (q (q (w 0x17c0ba87ab1a52 0x29c4706811a892f 0xcfc3c344c985fe 0x2f242948b988a43) (w 0x156e87187968a4f 0x1e544128539149d 0x11322d3c7971546 0x15b478646d982e2)) (q (w 0x21944f146ed8ab2 0x1cc606c88ac8df3 0x33c43b1c7a717d9 0x3344168846916b2) (w 0x82610481468f27 0x454646806307c9 0x2efc04b8e52914f 0x234e2be8ea8915f)))) (q (q (q (w 0x3aea4bbc6830dc9 0x33dc5ed49c987ea 0xde45ec49d58016 0x39c20784e893cb) (w 0x3aec0108cfa93e7 0xa8416884691682 0x843914a238676 0xb0c85883f501ce)) (q (w 0x1ccc58d82db1efa 0xa8416884690ef6 0x29c64608fb4949f 0x1cb42a2c03d0a89) (w 0x2af61bf877b0b16 0xcec5298b8116d9 0x11a476b8a2710d2 0x2b2e29c84b505a2))) (q (q (w 0x218c3bd85450b15 0xcec1bf8d2f0fe6 0xb642a282d6965b 0x2d7e3bd85458542) (w 0x26025b2c5bb102e 0x29ec745445988b2 0x296c31f4a7b8a1a 0x2bb441d820f04d6)) (q (w 0x144423084830f4e 0x14463718ebf0e02 0x14425b6cc951305 0x218c43887f31992) (w 0xb4423486c502ae 0xcc2288c33b0542 0x1dec39989131982 0x65415082d108d2)))))))) (q (q (q (q (q (q (q (w 0x11a41a28d168663 0x2e761618b8185a2 0x2ece3d58c590f91 0x333a34fc0470d3d) (w 0x2bfc0904bd581ee 0x2f662608d7495ff 0x482288c37f0a21 0x2c446ec4bdb9d5a)) (q (w 0x2fb61fa82d89623 0x3c8a288c6dd0a21 0x300e29c8b010652 0x30c601c80a51305) (w 0x5aa61ac3ef11e9 0x2a4261dc0950752 0x48c61d8bb916de 0x51c03e8bb89523))) (q (q (w 0x42044824c7f9876 0x17ee35185fa992b 0x327e26a8cbd1ea5 0x227265acc9511dd) (w 0x23265ec9450682 0x23605b80b30466 0x2b5a119cbe91a6d 0x1b145064cc98d1a)) (q (w 0x2e1e3de8b86999b 0x3e8a667cd4d0b7d 0x2e7416d4ce78b46 0x2e76150877b0e66) (w 0x1ccc41288631621 0x2c4619d82c30f2a 0x33b61a290c10dc5 0x13ca67bc55f1dcd)))) (q (q (q (w 0x2e3a080c4c70202 0xde446f4b8f86fe 0x2fce3558bf291bf 0x41aa67fc5931845) (w 0x2ae453d8d07894a 0x343e2868cff0b3e 0x22c44778a2d08a5 0x29ec6838e8a9a23)) (q (w 0x1b146888af10af6 0x143467f8d0f120e 0x10342d88039083e 0x23b253dc61511fa) (w 0x48253dca7b1eda 0x29ec515888f01b2 0x3d471b4af18a1a 0x341e5f48dd299ff))) (q (q (w 0x482541ca830241 0x37046e7435b86b6 0x2aa441285810afa 0x14e43f187e91c5a) (w 0x176c61a88f90fee 0x241447a88fb15e2 0x28b40c58efd0c36 0xeb445888f111ee)) (q (w 0x1a9c37d861511fa 0x3abc47b418b9d5e 0x28b45f1887495e3 0x3012687c3ad02e2) (w 0x281c3f2863b066a 0xddc6878a051686 0x103435d8a1113c6 0x23fc47888f71742))))) (q (q (q (q (w 0x15040c589070d8a 0x3abc6ef861511fa 0x2bc20c5c88f11f2 0xcd62f18905014a) (w 0x241419a8eaf16d1 0xeb451643359bbe 0x62c4588453140b 0x3044835418b866a)) (q (w 0x33e473e906a866b 0x62c503c5070a46 0x114c06c888e8317 0x62c47a86770242) (w 0x2c6a0c5ca051162 0x38440904a118ef6 0x343e68d812095e3 0x10f2493c29b124d))) (q (q (w 0xb24090443d8b5a 0x34461488cc48593 0x240a68bc5ad1535 0x34241e74d198316) (w 0x2e543ec4d0987a6 0x12bc05c4d1b96ee 0x2ad62558ab49a3f 0x349e3348e7f0e19)) (q (w 0x1b3c3868b470945 0x35366e487808947 0x29d421f86c70c5d 0x20b463184510e4e) (w 0x176c791879d0f92 0x186c15088fb186a 0x97c06d80d311da 0x23fc478833b0a0a)))) (q (q (q (w 0x62c477861511fa 0x4826adc8f50a72 0x11546ad8d5f9ebe 0x35ce2d58d7e9ab7) (w 0x18546ad85ab155d 0x12fc75b4aaf8882 0x24a43ec4d5b89fa 0x3234257807f1c86)) (q (w 0x5cc0ba888f10ea 0x14140c588ef0c2a 0x14c27a4d7581ee 0x2f4c17f86a305c6) (w 0x35d456e837703be 0x23d429c850501ee 0x23bc30a833b1ab6 0x241c35584410316))) (q (q (w 0x1092029c905155e 0x239c27888751c2a 0x300c08f880d0af6 0x23c447a8c350a72) (w 0x23bc30a88fd11fe 0x141422a84410316 0x35ea56ec0f70612 0x11142208bd3897e)) (q (w 0x356c6ba8adc9ab7 0x241c282861b11f6 0x24140298121155e 0x1b5c64383ba80a7) (w 0x1a9c0c588ef196a 0x1f9629687e48daf 0x1f62557c5811121 0x111422089d51e5e)))))) (q (q (q (q (q (w 0x2b762858eb70986 0x3ed4643c40d14a9 0x202c46e4d5b8e3a 0x1fc44fb87bd13fe) (w 0x295427385810ff2 0x356c20a80370fca 0x2b744478541019e 0x15c00d8eb70966)) (q (w 0x62c47788ff11e2 0x142c30a88fd08aa 0x23b41508ee2882b 0x29547da871d21b2) (w 0x185447e88ff11e2 0x23bc19d8d77120e 0x15f47644add8316 0x35456e8c8b0d8e))) (q (q (w 0x23f447f8541019e 0x2b760c588ef0c2a 0x207421988590f8d 0xfec20688fb0fca) (w 0x223c2b484db07d2 0x273c75b84b315ba 0x62c47788ff11e2 0x142c30a88fd08aa)) (q (w 0x229a20ac8f7082a 0x3adc773881d9bce 0x223c43a856913aa 0x142c20a817302ea) (w 0x23bc48288b115e2 0x14c22284410316 0x1a47c180b8882b 0x2efc09182310fb2)))) (q (q (q (w 0x3f7c03f8149029e 0x6340718206888b 0x1fc0348033191a 0x3ed47168dde840f) (w 0x23b41508ee31182 0x81c6f3811705fe 0x23fc478844508d6 0x12d422a861511fa)) (q (w 0x5d443a8173111e 0x62c477833b0576 0x241402988f70a72 0x23b2103c41511ea) (w 0x3e7c77186bf149a 0x2d5c37482bf0456 0x2a4c52989ff1826 0xcec06984b511e2))) (q (q (w 0x10341d889070a72 0x62c477861511fa 0x5a467d9018857f 0x275c7a4857b1f6a) (w 0xdbc0f382bf0fe2 0x23c43ec8123028e 0x1fc25a845511fe 0x5cc447817510ea)) (q (w 0xec448380db0576 0x23d430a88fd081a 0x14c47b8905082a 0x7921b7c18b11de) (w 0x40a417f80b104a6 0xdbc0318d150122 0x5d443a807f1bce 0x62c4778173111e))))) (q (q (q (q (w 0x185422082070842 0x27ac7a4425380a6 0xbfc3f888ed13ae 0x23fc4788e37057e) (w 0x21d425a861511fa 0x62c47780db02ea 0x38c3a68dde857f 0x140348255057e)) (q (w 0x185447e820704a6 0x14e402988f708aa 0x1fc482841511ea 0x5cc447817510ea) (w 0xca103c18b11de 0x2cc47d84650362 0x2ee407180950e9a 0x22c403489dd1c6e))) (q (q (w 0x186c42a425380fe 0x379c3ec81130562 0x10341d8890704a6 0x62c477861511fa) (w 0x291c129cd150a72 0x223c43a82070242 0x23bc482817302ea 0x23d402988f70316)) (q (w 0x3b8c4604207882a 0x28fc4768fb50542 0x23fc47880e301ea 0x3b8c5384255896a) (w 0xafe25a82a11ef6 0xd417f8bb71499 0xafc12a88c111da 0x23f447f88f101b2)))) (q (q (q (w 0x14e40c588ef0c2a 0xafe1f888ea84ab 0x1dec79189f71dc6 0x205c406880b0d0e) (w 0x3ed425088e7161a 0x14e452a8581087e 0xdbe20687e5096a 0x27dc7919085057d)) (q (w 0x1b5c3d987b513fa 0x10fc1b7887504a6 0x23b452387e50b02 0x3ed412a81211912) (w 0x11542bd88ff11e2 0x62c47783b1120e 0x185447e840d14aa 0x12d410389050a72))) (q (q (w 0x14c47b841511ea 0x1e8c40988e6857f 0xa7c1298dc910ea 0xcfc1978ead14ee) (w 0x23b415f8329196a 0x9540908a471912 0x241c2bd85811f6a 0x10341d887e514aa)) (q (w 0x23bc47f88f1040e 0x185447e84550316 0x23d44828539096a 0x14e02988f7082a) (w 0x141449488a716b9 0x22c40ba887501ee 0x1aac0c588ef0c2a 0x5b44cc8a46840f))))))) (q (q (q (q (q (q (w 0x239c40b87bd022e 0x1e443ec8c8d10ea 0x24a42d48bd51d9a 0x18545a280f720d6) (w 0x241429c818b11de 0x23d42828053040e 0xab45ba8ee884a7 0x1e9483542bf85ea)) (q (w 0x168428e42f59d2e 0x3dc464436f8896 0x14c30a836f20d6 0x105612984fd0d56) (w 0x484523832917fd 0x38c4768b8f1722 0x62c47788b712da 0x365c29484bf09fa))) (q (q (w 0x11962d4906a888b 0x81c48284450a32 0x241c1298d9700a6 0x35dc4834253882a) (w 0xac61588120882b 0x23b2222ce0914a9 0x16b44d98907144e 0x379c394451d8676)) (q (w 0x142c5ff46bf8246 0x12cc2228329148e 0x185447e840d14aa 0x291c68a46d78242) (w 0x23bc36b817510ea 0x142c7ef48598316 0xcec222817510ea 0x10340c588ef10b2)))) (q (q (q (w 0x21d242cc61511fa 0x11143ec8175177a 0x12542bd833b0a3a 0x379c08b451d890e) (w 0x21d4523850b177a 0x216428e86d702ea 0x15d424a8487081a 0x2414294851920d6)) (q (w 0x14c2d8818b11de 0x185447e825311ee 0x243408d45198af6 0x22c4523850b1c36) (w 0x17e4710451d8242 0x1a8c26d8c9f1ea6 0x176c131457589aa 0x89453b819f0d92))) (q (q (w 0x1d9c06f82a50586 0x37fa0cfc43f0e8a 0x2c3c476826385fe 0x67c00c80210fb2) (w 0x185447e88ff11e2 0x9240c588ef0676 0x1ef439983bb0782 0x150429e87f90fe2)) (q (w 0xcec72a8a3f09ca 0x2d0a0cfc18b11de 0x321a2fcc6c70a5a 0x1d9e30a88fd0a7a) (w 0x23b451185ad03bd 0x37c00c87d904c6 0x10fc3eb8add0e8a 0x67c2fc80bd0ece))))) (q (q (q (q (w 0x13342bd88ff11e2 0x1a540c588ef0676 0x12cc26184770d46 0x20720cfc8f709aa) (w 0x67c0ba88751d42 0x130c8358495090e 0x142c26d84d50982 0x241445885190a3a)) (q (w 0x94c029818b11de 0x23f421e8e2e833f 0x23d40c588ef0c2a 0x23dc0298905033e) (w 0x288c476419f84a6 0x199c3888377074e 0x86c83584770fae 0x62c47788ff11e2))) (q (q (w 0x14e447a853d0a5a 0x2b62131c541111e 0x1a34676443d9f96 0x27dc54989ff13ae) (w 0x25a224ac7b30f6a 0x25c2548c4d1ba6 0xf04134827510ea 0x1e9c64d8223092a)) (q (w 0x22c447f88f108ee 0x1504447853d0a5a 0x62c477843d0d8a 0x2f6224ac61511fa) (w 0x125483585198a16 0x241c5d0843d03be 0x223c0c588ef04c6 0x23f429c88f50a82)))) (q (q (q (w 0x14c28e88f70c2a 0x23d42948253033e 0x1472131c9050a72 0x62c47782630676) (w 0x241429c88f50a52 0x10f65e080b084c7 0x41ac77c802f115d 0x136c5ec87d91a36)) (q (w 0xaec28588bb1fbe 0x98c0ba851d10ea 0x14e42a088f5111e 0x14c0c588ef0a52) (w 0x10f2131c905033e 0xaec3ec8ef9005e 0x147445d84db1a36 0x223c0cf850b1fbe))) (q (q (w 0x23bc0ba887502e6 0x384c058443d8316 0x1f40a1823102ce 0x1f640348d6e892b) (w 0x1f424a81470246 0x10f40b9888f1fbe 0x21d4285819f012e 0x10f60c588ef02ea)) (q (w 0x3d9c1108671206d 0x289c483843d0cfa 0x25c13188b10676 0x67c7ef81e911da) (w 0x223c482825311ee 0x21d428584c902e6 0x18540c588ef02ea 0x45c7058de683d3)))))) (q (q (q (q (q (w 0x21d428581e9148e 0x7a60c588ef02ea 0x1f481484851c85 0x241c1d4867d03ca) (w 0x5b417f88ed1fa2 0x1f646f38d1500c6 0x5cc44786151162 0x23bc0ba8875012e)) (q (w 0x12a45de443d8316 0x23d42b788bb087a 0x67c2d8809703d2 0x223c482825311ee) (w 0x23bc0ba887502e6 0x316c05841e98316 0x1a9c3d2416b82d6 0x23b418e8acb120e))) (q (q (w 0x23bc458854d0442 0x372413c431d8316 0xe9c1dc88ed1dc6 0x1a1c35387a506ee) (w 0x16ec66886e51742 0x1ed43ce880d10c2 0x12643fb872b1546 0x8c401980b907d2)) (q (w 0x34c18e8223046e 0x5ac04a8b6f0242 0x1a403b81470652 0x185447e88b10032) (w 0x49c43a818b11de 0x5ae47b84b5111e 0x38b45e686391f69 0x8fc20185fd11f6)))) (q (q (q (w 0x19f4460807d028e 0x1a8450f8ee30676 0x23b409081b3053e 0x1f640ed86bf019a) (w 0x98404880950a36 0x5ac6f38de502ce 0x23fc47888f5096a 0x21d430a88fd1162)) (q (w 0x223c835812702ea 0x23dc0c588ef02e6 0x223c0f4906b0a32 0x62c477890502e6) (w 0x98c0cf825300a6 0x3d2401189ea82d7 0x294c4fb87f716fa 0x6ce25a880d1016))) (q (q (w 0x484836836518fd 0x2d6443a8fb504aa 0x22c447f88f111ce 0x241c25a8a551c62) (w 0x185447e840d0762 0x37920edc18b11de 0x6cc47683a701ea 0x295448386d503b6)) (q (w 0x23fc478840d0762 0x185447e818b11de 0x146447a84b5024e 0x1a020edd06b11ee) (w 0x126443a81211e1e 0x3ed42e188e704aa 0x9047bd861f0366 0x1c2c33e88ed0d86))))) (q (q (q (q (w 0x23c43338e972056 0x62c47788b111fe 0x4d425a861511fa 0x34b440641b38d4e) (w 0x2e84362811f0b7e 0x13342b781b3120e 0x185447e88ff11e2 0x23dc2d8818b11de)) (q (w 0x67c131816b03b6 0x47e482805304a6 0x1b5c206833b0889 0x185447e818b11de) (w 0x23946f341b391ea 0x484523811b022e 0x33c431c874283d3 0x1dec4ff8c1320f2))) (q (q (w 0x170c40b880d0f7a 0x23b447f849d0463 0x62c477833b04be 0x8de47a850b03d2) (w 0x288c11fc3771d2d 0x6cc5d082371f6a 0x62c47788ff11e2 0x7a412f88ed11ee)) (q (w 0x47c09a88f50a16 0x94c0cf805303b6 0x47e0b58263120a 0x23bc1bb88d903bd) (w 0x1be44b5419f8316 0x23bc4838ba1033e 0x1f946e7419f8316 0x624337872b105a)))) (q (q (q (w 0x23ec47a840d186a 0x67c37d861b1c22 0x185447e88f10242 0x27f46a6419f91ee) (w 0x1ecc34386c91446 0x25ac50688ed0446 0xbd41bb83a70cfa 0x23f445888ff0d4e)) (q (w 0x10540c588ef0c2a 0x32d444788f7033e 0x94c131816b023e 0x14e0c5890500a6) (w 0x1e92082c5090209 0xc0c090411f874e 0x67e1b2812082d7 0x4820d5c1ab0241))) (q (q (w 0xc2409041a38346 0x76e16581208367 0x4820f4c9dd0241 0xd34090423793be) (w 0x94e1ac81208483 0x48212ac2cd0241 0xc1c0904263859e 0x69e0d3812084f3)) (q (w 0x482165c2f30241 0xabc09042ad855a 0xb361a98120855f 0x4820d4c1a90241) (w 0x6c409041ad835a 0xb3e15d83108363 0xdc20dbc2bb036d 0xb1409042f38576))))))))) (q (q (q (q (q (q (q (q (w 0xbd61b48120858b 0x482181c3670241 0x2c94090430796ce 0xc465b781208613) (w 0x48218ecc390241 0x2dd4090434d9912 0xd66581812086a7 0x4821b2cc0f0241)) (q (w 0x328c090436798a2 0xdc6580812086d3 0x482201c8550241 0x34d409042ef85de) (w 0x10f662b8120882b 0x482222ca6d0241 0x39dc0904495950e 0x146665081208993))) (q (q (w 0x48228dc7290241 0x2c4c090451d9e4a 0x15be78781208a9b 0x48230fc8cd0241) (w 0x2fd4090417d82fa 0x1afe40081208ce3 0x48236bc2bb1f65 0x402409046f9953a)) (q (w 0x1d0e83781208e53 0x4823a2cbb90241 0x29f409047679006 0x22e04581208fb3) (w 0x482400d0710241 0x327409048039f02 0x21566618120903b 0x48242ccc990241)))) (q (q (q (w 0xd540904875958a 0x22be4f8812086ab 0x482163c2c70241 0x19dc09048c99576) (w 0x23367a381208cef 0x2efa46cd03b0241 0x61409048e58576 0x23ae7108120830b)) (q (w 0x4822e3c5c70241 0x57409046118c22 0x2416621812082bb 0x482335c66b0241) (w 0x242c090466d8cda 0x243649181209217 0x482491c2bb1281 0x28ac090410d821a))) (q (q (w 0x25a660181209283 0x4824ccca910241 0x17ec09049cf98fe 0xaee15d84a28bf7) (w 0x48215fc2bf0241 0x360c4c541218aea 0x15d6281836e8947 0x10d24eac8cb0ced)) (q (w 0x264a4eec1f91f76 0x3db44cd49df8c36 0xb3412a49eb9322 0x35c448c49f1855e) (w 0x288e5548cb8943f 0x14824b0c50912c1 0x16ac33f4521865e 0x273c61d83108cff))))) (q (q (q (q (w 0x29c76c83be939f 0x132c2fb87229457 0x29b63428ec88bef 0x25fc30d8cd31861) (w 0x29c631088f51abe 0x1b0430d90651861 0xdf415e4a7d91ea 0x3d8c6c3803700ba)) (q (w 0xa840e0882b0e7e 0x250c47a8957130e 0x18842868a7d061a 0x34c460442bd9316) (w 0x250c7e3898f143a 0x18dc4bf80170d56 0x186c4c18227057a 0xaf64c5862111ea))) (q (q (w 0x21f45bd857b0c31 0x21b41bf8ebd15ae 0x263c44d87bd0ef6 0x21544a188351062) (w 0x6cc3358a710d4e 0x23d40e082bd1282 0x231c4c586210a1a 0xb5c3458cb8857b)) (q (w 0x1684385466b9552 0x154a385c6b10daa 0x3f448645538072 0x1a5c0ed487d92da) (w 0x27d62cb89f4918f 0x4082394c7291151 0x1eb441e4a1d831e 0x3aea1a5c6410696)))) (q (q (q (w 0x34ba3d6c2a10672 0x18544cd4a718382 0x362c60d4a7d932a 0x6cc18e4a879a12) (w 0x53c2b2899d0676 0x2502013c0270652 0x46a2b2c1b3118e 0x2a462868945061a)) (q (w 0x267254ec50d0235 0xce419d889d0916 0x223431b8eff0652 0x6cc496848b844e) (w 0x18544ca8a9d05fe 0x277c31088f71522 0x3e6c1f78d589523 0x24b4751856512fe))) (q (q (w 0x143430a89951bd6 0x23dc015802900ae 0x2a4430d899300da 0x9c19c889c8057) (w 0x24b47cd888d161e 0xc3417f81b3128a 0x186c47b89930056 0x18544ca8a9100da)) (q (w 0x122c7b6892c804f 0x264c30a899511ee 0x2502015c99b0c42 0x1884475850d0d2e) (w 0x266c01581b3004e 0xae18689d4804f 0xac310816311ed 0xc344c98615132a)))))) (q (q (q (q (q (w 0x9c4a289eb125a 0x267a015c99b0b62 0x2514186802b156e 0x186c4cd850d004e) (w 0x3b547f140279336 0xae1bf87890d0e 0x1e843c488311fc5 0x7041bf878882c7)) (q (w 0x275629c8b2c8917 0x15924f5c6211335 0x130c6b54a9199c6 0x237e46f90a0953b) (w 0xf144efcf5b13bd 0x23dc30a89951216 0x2b22485c99b13d6 0x14ec4f34abb8676))) (q (q (w 0x1e9a562c99b1f32 0xe5c6e28cad16b2 0x1ef45548aa31026 0x3f64414881f104e) (w 0x264c7cc85db07de 0x256c4cb861b0d82 0x27ac47b80271322 0x18544ca86ad05fe)) (q (w 0x3fc440343979336 0x18544658d151816 0xbfc67f80f513d6 0x5d444e887f1336) (w 0x9c4c8839702e6 0x364175889c872f 0x267c55b8f991196 0xbae4cd82ff072e)))) (q (q (q (w 0x186c4c9888d0bc1 0x18544ca899f0d9e 0x24b44f588f71336 0x277c396439785d6) (w 0xbac49681c1072e 0x23dc4cd8615132a 0x2a8c38442eb93d6 0x3f642d388270586)) (q (w 0x265477d897f0a72 0x23dc01389910c2a 0x37ea1cbc99b13d6 0x27f45548b1b06f2) (w 0x89c77f863b0f1e 0x3e6c1cb892d0382 0x266c30a89951326 0xbac4ce833b11ee))) (q (q (w 0xbae4cd861b13d6 0x122434b836511d5 0xbac0d9861b13d6 0x1a3482e43979336) (w 0x14ec4b58adb0f6a 0x12260e0837f02e6 0x1114496889d0652 0x18544ca86ad10aa)) (q (w 0x2bc44bf81b311ee 0x264c4f582eb1336 0x76a222c0271322 0x1b0662c85e1831a) (w 0x2f946478359060d 0x20342e184990172 0x24b415686110d82 0x2b1443f8be90912))))) (q (q (q (q (w 0x25fc46581730a76 0x18544ca88f715e2 0x26444f583551326 0x186c4cf8445004e) (w 0x11164cd82eb0366 0x316414f879d15ad 0x6345ed81c10a52 0xbd4401892d092a)) (q (w 0x23dc17581b30df2 0x266c30a899513d6 0x2f8438044899326 0x1e9c6028ce11936) (w 0x20344348fdd195e 0xca419e832d06e2 0x5cc29d84450cde 0x267c1cb8489113a))) (q (q (w 0x9c4c8895b132e 0x264c1f78615132a 0x27ac578897f0c36 0x266c17581b3133a) (w 0x1b3c6dd82e4872f 0x26741aa83970d4e 0x266c17581b31196 0x25fc7cc812085cb)) (q (w 0x9c4c885290a72 0xd564cd81b313d6 0x43403882331a85 0x386c1668569028a) (w 0x2f6409081170236 0x232c4bf8f991a1e 0x4864cd81b313d6 0x51620182b117f9)))) (q (q (q (w 0xa7c1568b171259 0x217c550423391ee 0x19a450488250e1a 0x323c19483112112) (w 0x8cc0ed8bdb031a 0x1e740a2811301c6 0x279c1f7896910fe 0x232c353861b1326)) (q (w 0x27ac47b83550366 0x26444cd8615132a 0xbac1728121004e 0x9c45be8a76828b) (w 0x21ec0f9868d054e 0x7041bf8f17155a 0x24b43ba8a250fce 0x38ac431885710ba))) (q (q (w 0xca418887f3048a 0x265c0ed8bdb031a 0x23dc0d9895b1196 0xbac1aa86c513d6) (w 0x26444cd8615132a 0xed40f94233804e 0x1c64409818d16b2 0x1e843d18263180a)) (q (w 0xca419f832f0afe 0x3c5c57e878915ae 0xab449681c106fe 0x267c3628233053e) (w 0x6cc4ad8121028a 0x9c4c882e505d6 0x18544ca89eb11ee 0x314c62e41219336))))))) (q (q (q (q (q (q (w 0x1cac3da882d12d6 0x2bc44c9897f07de 0x70456d899f0c36 0xa7c34e82ad125a) (w 0x23dc17583550d2e 0x266c30a899513d6 0x5cc17283ad197a 0x9c4c88121113a)) (q (w 0x325c747896a828b 0x8cc15f892c8467 0x20344168c290af6 0x264c4bf86c10f6a) (w 0x6cc465861b15e2 0x27ac47b82eb06aa 0x32f44cd8615132a 0x48444e82e5075a))) (q (q (w 0x8ce0a280271322 0x19c215fc5e11cbd 0x208c15f8f9906ca 0x264c2ed87f310ba) (w 0x27ac17583550366 0x186c4cd8615132a 0xb941d68cbd1336 0x8cc4cf81450242)) (q (w 0x5145c8892c828b 0x32f40b98233133e 0x9c4c88121113a 0xbac1728355075a) (w 0x51617a82c88243 0x25144cd88cb10a5 0x232c51942338242 0x232c4cd830d0cda)))) (q (q (q (w 0x8ce4a2823304a6 0x6fc4c942bf8242 0x265c17c892d0c36 0x264430a899512b6) (w 0xafc4f588f7004e 0xc347cc8ab7133e 0x6fe4cd8121128a 0x232c48583771a11)) (q (w 0x267417c892d061a 0x3e640908945037e 0x58c1e241bf9336 0x3640df41638382) (w 0x232c22941bf857e 0x266c0908945061a 0x1dda090c1bf113a 0xaa407541bf8562))) (q (q (w 0xbdc677828281d7 0x224c1a3893a8507 0xb363498ade857f 0x297a172c1c10fdd) (w 0xbae51289f70b06 0x23e419fc0531205 0xd9601d872686ab 0x14d21cbc1ad04a9)) (q (w 0x103482943b58942 0x15bc03b8d368807 0x11962d18464888b 0x1192244c16b1c3d) (w 0x240c27e84bf1d6e 0x119407b84f288cb 0x240c35584fd097e 0x119451788f688cb))))) (q (q (q (q (w 0x186c48144659206 0x14c50388f8892b 0x23ba232c90308ca 0xd46d744fd9a32) (w 0x1374203841709f2 0x25b229ac6b50bfe 0x3ec08945e18a06 0x2f74212461180c6)) (q (w 0x19be355850117e6 0xfac338c49d085d 0x24dc24189bc8d27 0x112c33744839a76) (w 0x40c27c444b8c2a 0x2c6a081c6b9098e 0x822337c385038a 0x8262b98e9d08d6))) (q (q (w 0x154a235c2cb0611 0x179c60945739596 0x14e419d90791e46 0x437c6b945e793fe) (w 0x22c402986b11ba2 0x380437b40539206 0x23b2360c6c30d06 0x13746ee82ff157a)) (q (w 0x17b4414818b11de 0x23ec30a88fd0bb6 0x357c23288f5092a 0x125447d8465186a) (w 0x17b602989071206 0x1bce379869d04a9 0x21c2384cd5f1205 0x60c390820516be)))) (q (q (q (w 0x190441b883b1b02 0x101c5c241838542 0x14dc24e869316ca 0xbfc47681df0306) (w 0x23c447f85051bba 0x1b7423288f509ba 0x185447e818b11de 0x18044394777920e)) (q (w 0x3e743498b7d080e 0x23b4150872d18c6 0x23fc2828ddd05fe 0x1aac23288f511e2) (w 0x23f42ed818b11de 0x32b424a88fb0c2a 0x1dec5548aa308a2 0x1bd4414881f104e))) (q (q (w 0x17b438481990eee 0xcfc23288f5186a 0x23f424a88fb0bb6 0x14c48389030c2a) (w 0x60c1038b588bdb 0x377417f88ed03be 0x1bd4844822b0e12 0x1f243e689ed1022)) (q (w 0x62c47e88ef0bda 0xcfc36e89030c2a 0x23c447f8053120e 0x119461a84dd11ea) (w 0xcd2029c49511f6 0x140422585991eee 0x14e481805311f2 0x119447a8a7b1205)))))) (q (q (q (q (q (w 0x2da41aa805311ee 0x241a029c46500a6 0x3640d98dfd041a 0x325425a849511f6) (w 0x151c01c83551206 0x223c23288f50aa6 0x357a0c1c4fd00a6 0x223c23288f501b2)) (q (w 0x240c0c188f700a6 0x60e2b08a9680a7 0x128a0c5ce3d1335 0x185c02941df857a) (w 0x216c30a9058840f 0x77e01c81de841b 0x216a15ecec51a25 0xd444d843358b1e))) (q (q (w 0x11a42fb8784867f 0x1884689435185a2 0x2940ef43559d8a 0x2ef2013c355004e) (w 0x48c2d78975090e 0x77e0b2816d024e 0x36421aac06f0149 0x35ca232c64b11c2)) (q (w 0x312468984878d62 0x119632588e108ca 0x27f451290d11635 0x3f442a94495870a) (w 0x7e3df801e89fb 0x1a622c7c6c716fd 0x6c1b245ed80be 0x3721b2c437085e)))) (q (q (q (w 0x10dc217801b0076 0x17de6d1892a8077 0x18544e885390945 0x247c45546018bfe) (w 0x2e2449543238646 0x826104814e8c2f 0x254234cc1710b85 0x1c261a3834102d6)) (q (w 0x17942978ee30f81 0x37643f9858f0fae 0x27fc6968ec3161e 0x12d419d86c51526) (w 0x179606980db0542 0x5e424f80a30861 0x13843ae87d70722 0x42145328cfb0b0e))) (q (q (w 0x21a41dd83b90b16 0x1ed43ce87c90fe2 0xcec06d80d30bca 0x3f4436280d9096a) (w 0x2f0c0b240a3a1e6 0x1884029417984ae 0x162e0208432893f 0x25484945e580b2)) (q (w 0x1dde27f8e1e8ebb 0x14144d4478982d6 0x387a244c1210912 0x4840b584890a06) (w 0x1efe14b80528913 0x235a0d4c1a900a5 0xe2c1774187830e 0x22e0c2808a85df))))) (q (q (q (q (w 0x5ac76e81a304c5 0x128434c418591c2 0x1cac406861f110e 0x14ec1f781850652) (w 0x3dc2d8817d1316 0x238416385c682fb 0x22a430e89b502fa 0x48414b86210116)) (q (w 0x35f465c408b8912 0x23840b58c1a82fb 0x13ac2fa86a4830b 0x1b6c038809502da) (w 0x3e1c09781db0226 0x25d415884c70a32 0x5ac1ae89190482 0xa5e12988e11466))) (q (q (w 0x5b40b285a30265 0x28cc14b800d0136 0x2464120825301ee 0x2c3204dc8e106b6) (w 0x1a444381710942 0x5ac14bc5411f7e 0x171c454809b0d8a 0x614194835d06b6)) (q (w 0x22c2448121136a 0xa5c454409b93a6 0x1b140b5832906b6 0xa5e18e8fbe830b) (w 0x1224090816b030a 0x171c1ae8296830b 0x616090816b030a 0xa5e294853b0e51)))) (q (q (q (w 0x634163c3ef1765 0x262c14b805311b2 0x26c2f181210f12 0xc7644384890116) (w 0x21743e583ef0f55 0xd742e386c50dca 0x14c443831d0652 0x274c3c4898b052e)) (q (w 0x22c04d85e30242 0x15ec102431d8912 0xd246e0816d14ee 0x208c51980951c06) (w 0x1f244348689096e 0x3c8c317893910ba 0xbbc12286c50dca 0x94c48c85c71152))) (q (q (w 0x25ec194835d06b6 0xbbe1f788e1138a 0xd260b5829b1db9 0xe2e3f3882315fd) (w 0x14d421980571f7d 0x5ac66c88e1137e 0x17fc31144eb8242 0x18e43c687c309d6)) (q (w 0x171c4f1857b17e2 0x39243e489c512f6 0x2ab41c5885d101a 0xd2410b8e4706ee) (w 0xbbc1b8886911c2 0x178c14b805319b2 0x12240b5831d07de 0x26c0c287891316)))))))) (q (q (q (q (q (q (w 0x2414090808b13a6 0x4846af816b11c2 0x26e47089168117 0x22e090808b1abe) (w 0x3ec08a80490cfd 0x28e42328a62830b 0x61409042978b8e 0x26d40c68c58830b)) (q (w 0x9e613c84c904c6 0xb2c87d890d09f1 0x14006805b055a 0x1ecc3c9400581f6) (w 0x1e8c4fe89ff1026 0x3522006c5390f3a 0x170c45488170e12 0x2c433e849900fa))) (q (q (w 0x221c048816d016e 0x16fa177c26904ee 0x3ca218ecb591482 0x1a34061875107ea) (w 0x16345be88090fa6 0xea1a4c97b1482 0x2df41f580c314da 0x1d8c4ff8a5308ae)) (q (w 0x1f2c6788cd10692 0x203c3de8a5313fe 0x3418e8817101a 0x14e437d89c512f6) (w 0x2fc1f880dc801b 0x20345298ed3195a 0x1b1c29c85bf1d92 0xdf40dd8374817f)))) (q (q (q (w 0x24dc1a0838904d6 0x285c6688f8d07e2 0x27fc65689011ede 0x1b1c21d853914a6) (w 0xa4c33e40bf817e 0x221c048816d016e 0x30e2e188e70932 0xd44e280bf0019)) (q (w 0x2fe17783be801b 0x221c13b805f014d 0xddc0b6808f0122 0x1cf4006849b017e) (w 0x30c40b880d0f7a 0x14e409080fb00b6 0x36523808b12a2 0x49c05fc4a910b5))) (q (q (w 0x24fc4e78091016e 0x5d445488870ade 0x16c088800d02e6 0x262c28189a912a2) (w 0x1ac4002893909fe 0x28aa002c08b0242 0x9e4029827700be 0x205c40687bd0e7a)) (q (w 0x221c0ba84a111ce 0xa5c29c80051a2a 0x262c2d580fb12a2 0x61428189a909fe) (w 0x154a002c08b0242 0x388c3a2400d8fee 0x5b2061cbe50ade 0x287c6838f27167e))))) (q (q (q (q (w 0x9041ad808b09ba 0x6164708919012a 0x22a40b885410629 0xd744e8835b0116) (w 0x1264585427993a6 0x150413c8887030a 0x27444548a330d8a 0xca41ae835b04a6)) (q (w 0x22c2c185b111c2 0xabc1ea408b93a6 0x6160b588d9115e 0x46c2b280291c99) (w 0x614129816b0a1a 0x5ac470867684f3 0x2384537427984f2 0x906120825302d6))) (q (q (w 0x5ac2868abf0ac9 0x9060c282790482 0x2464142816b1501 0x61404d8615030e) (w 0x22e04589a88137 0x18540c38a330cd9 0x614129816b0116 0x262a045c09b0482)) (q (w 0x19c029409b83f6 0x5ae06c808a80cf 0x1a9c30a818718dd 0xa846758052830b) (w 0x94e229889e8483 0xc341cd818507a5 0x24bc599889e830b 0xa5e7b6889284f3)))) (q (q (q (w 0x18540c3830d08a5 0x61c13c8297055f 0x38b432742798c2a 0x185445188ad0b06) (w 0x9e429c8185055e 0xa5e7b6893c84f3 0x1cc20b5c16b04f1 0x61c18684fd08a6)) (q (w 0x22c0b581850c2a 0x9e60e08b50830b 0x18540c3830d04a5 0x61604580d9030a) (w 0x228c04590990481 0x18840c280d90c2a 0x5ae157808b02d6 0x4820c2c195058d))) (q (q (w 0x5ae0b582419d5e 0x189440f8aa90499 0x158c4c442539fb2 0x18540788928858f) (w 0x154c12042ef8a0a 0x3b1c08c416b82d6 0x1414186861501ee 0xca460d41198d56)) (q (w 0x186c02989b71b0e 0x270477d893b0c42 0x61c186808b03da 0xe3c18aceaf0c2a) (w 0x117c198834a863b 0x2ac441a8313045a 0x334c6c3873f044e 0x260c783840d00a6)))))) (q (q (w 0x128c0fd892b0c36 0x48418a831d130e 0x61c04583ad1d5e 0x30b2189c16b0c2a) (w 0x9ec1a8431582d6 0x17c19987751226 0x361c41a80e500ba 0xa846698f631056)) (q (w 0x89c31d81950382 0xeb418a8053063b 0x128c4c383130116 0x5ac12081fb1256) (w 0x4620b5c16b0e6a 0x33e41b64119897e 0x186c1868efd0483 0x18ac16b0a16))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,93702598165064096694992915),(1,6287759922768338584462920419164164),(2,9408956473662612619316),(5,119860593524869),(6,1531277205459083332),(8,119860593524871),(10,119860593524883),(11,139103322169537),(15,119997989111270446650196038),(19,1139536065151549495),(21,4685968447310448222246),(28,16979255381),(29,12101424437710540734482),(33,138555177050236),(34,855785096552194183),(39,8412422443576889213028),(40,999908531435061383),(41,1376296),(42,1148554259388358860),(45,1573027),(51,9195020328),(58,15385147562957692182545),(69,1581108),(70,62871669594184056575164548),(73,71938096854073946101915783),(77,14228578388),(80,67103352950410354069995654),(81,21104029996755581542471932795844747317),(82,1139536064345866327),(84,106690655276233193636855816),(85,1139537164662710374),(86,4095636594410358407207),(87,869299744127860893),(95,1117012568382734481),(97,77076695575636734089691188),(98,1270064574820999191),(99,571997517233665424539738456211),(100,9408979023550479835298),(101,116010960257179),(110,234202574994063364),(117,10256777044790457065478),(127,761166616981053492),(128,1108007568621101203),(129,999917328065290387),(130,123709353992325),(131,1040450275608510599),(134,7859141720754028060724),(140,136903627808961),(143,140204243116215),(144,1753174),(155,29319919527907518755242016),(162,1139511872741154868),(166,544751954929962656136533475464),(169,990896933999714455),(170,1004423673720004748),(171,130868618329269356340879401),(174,12282265652),(176,314474552710833743065242067006),(177,38387453520365542569320489),(181,16711844033),(188,855775748757307536),(189,589386673542727774707744133008072867201028),(190,11474338738489728098345),(191,1139534415481471191),(192,10921301236433614585892),(193,139103322087612),(194,30528956027997584833716241),(195,1884323),(196,4612140935321771155488),(197,12618689956779578343446),(205,226504093499400),(206,10773132750418941878276),(207,103915459944500),(208,10773348927599370608644),(209,95119098552372),(211,92919806599220),(212,125905154768936),(213,95118829854772),(214,125905692565556),(216,125905155432500),(217,16711622708),(218,1026915284316102788),(219,1026913085091250229),(222,2150190453584585897409895756611588),(223,959353042360229940),(229,727939573106564261282660540422),(230,10847144912193109417990),(232,4503227306075627347725015414014087),(233,314468810017979611403778146310),(236,1040449722765156487),(237,101167016476724),(239,42208019458414606720630654522105118854),(241,139104932765783),(242,1035927981531660455),(243,1035923583082487942),(244,828757449729155124),(246,138552828133500),(250,30527590802285351592599560),(253,136903426236500),(254,307042075775556673538286297134),(255,2576175538225075449395465035399212),(257,38387195256937462955900969),(258,1720444882952609847),(259,1892392),(260,76170591731938095401246860),(261,136905708208311),(262,119860593524838),(265,38085074311363111413989420),(268,31132127499068961018159112),(269,140202431127709),(270,37783433282871452972195881),(271,38388006882169101574660118),(272,102266259734690),(275,3984960646211910934569),(276,1126023616599310493),(279,1139548159376588957),(280,766327097911185280972303819458503318666281551347472138268),(281,117653516058676),(282,139102986657980),(283,9076653869361651695668),(285,5111704550177276009940930406744200),(286,62871669742819887648219278),(287,17114456127),(288,75264745989527503239815352),(293,1139547060267884750),(294,108209781791927237838544937),(296,1720444885033271343),(297,38387195256953955764576297),(298,103366039732276),(299,113812205420694),(300,421971238626495623837783361260723659489286),(303,16711876791),(304,8191345249716041629846),(305,103366442385460),(306,140202632142998),(310,14610298719827592028177),(313,8191178622027722571918),(316,31132791649410708484202504),(317,32038895664264827462058000),(321,74357424277872794943283362),(327,869296994543485073),(328,106115355779234),(330,122055858176063),(331,1144051209650290742),(341,262462330902642123870004674578),(342,12282388532),(343,16711688349),(344,12013690932),(347,135252212465716),(348,96718751479049958212427805),(349,5172640920948773853858716319973429),(350,139104865755350),(351,9297978754047796494389),(354,103916265316404),(355,123709488210077),(356,103366442500148),(357,12416639028),(358,1148548762098712766),(359,9150449853405433495605),(361,3394583760616229994504),(367,3800421137435886804999),(369,855785096552431766),(370,1117018605360586791),(373,15237582622516415488022),(375,16711868563),(376,101717107875892),(377,1135012671898484789),(378,139100905775156),(380,136903694753975),(382,614065412278549587094468706369),(384,2924897),(385,139100905906228),(386,1139536612759576738),(387,846777897297674292),(388,1107986675685048372),(389,8194355942810861777645007886712854),(392,851275997957562420),(393,16711688316),(394,16711950529),(395,12654930343813439741990),(397,126035017979635242799349786),(398,2535563674878353792839631247941673),(399,990898032773185693),(401,1135023664799686749),(402,8301967167362673287304),(408,1072088114281993252032808820765),(410,9150598493086072553676),(415,195728371441749),(422,17114259508),(423,869298643609600157),(425,101167016550452),(426,9335079439119793856599),(427,1139514621251829917),(428,1139514621251829812),(432,139102986444973),(434,15090913876957219799058),(435,1031425481684066356),(436,118208037281844),(439,9408947489558740271319),(442,19647332212727234408218646),(451,38085074315869460290191404),(454,58337201673477412225163406),(456,32039855016569794759639046),(459,1031427680707649588),(460,9408708773486836072605),(462,105015642783906),(463,1148522920622260386),(464,123709488275639),(466,15348082927576656674823),(469,309514329740872973494287368224),(472,38388006895679902000398401),(474,1585320401457127441),(475,8458027275819689715325074676006918),(478,136354543165644),(482,11437445230550093045801),(484,140204511649982),(486,1139547610023682263),(491,80273342496835),(492,1117016417143218380),(493,945858736420995219),(494,1022576859608056048777880059908),(495,3689794720588882346055),(496,887298196832829572),(497,896305396087570564),(498,950348591616016516),(499,136905774383158),(502,1035946126090887302),(505,37728668508700704392643821735495566170989969915948),(506,14905446628856175190060),(507,13134536697925339521029),(508,446468079699696563647250194224706793029698),(511,1031444175261311109),(513,15237506057473788207159),(514,125358017388676),(522,140204712501300),(523,12027736550504854511622),(527,138555176222816),(528,126458200178887),(529,117661570228367),(530,126457663250566),(534,3948067158065498464297),(542,6789203555527171481652),(543,15053020595190753755202),(545,923326993851793540),(546,77076658682148586670563380),(547,4095636594410358423596),(548,932334193106534532),(549,136904298946775),(550,38388006895683748143300637),(551,986377388634980484),(552,13209345994085242626116),(553,106115221438621),(556,1139533865390080096),(557,114860939934234693262360653),(558,1711436586065436741),(561,126034501605920164077404172),(564,1491011),(565,135252212367412),(568,9408979024651333779644),(573,1148544363783618662),(577,4259615214474626482376950595803867541219426348),(579,140202162356386),(581,38387896273771049649627177),(583,1062963875161890992),(585,38387453520386983515840553),(586,15237582629110666403887),(587,29318960175611898044424209),(591,2039848),(593,14227914836),(595,120410818969757),(598,140203706269875),(613,2150098843603716459575852614696964),(630,13023838200941087367185),(632,999917878962077846),(635,65893467756002448220799118),(638,572010484829167671),(648,38388006918185803495940137),(650,9334975841486903722141),(651,129661795582611912733114394),(653,945840594210676788),(654,959351393092788276),(656,15089999660526313381934),(657,123709756735701),(658,122060287959175),(659,1032507282617142320124358205481),(663,309517049787010576661472133124),(664,2535563672762438451610998977085456),(665,8302025743848468627606),(674,11437368682001281245237),(676,314474552821352054828417941533),(678,101167352021044),(681,8322211925),(685,1391667816369397842),(690,136903694516276),(695,9408636703796895031348),(696,1117016417411662028),(697,38386973832974677137874972),(698,9408947489559142949079),(699,16711868599),(700,3456759802611396243640586916833859183545827332),(709,1477218063790178311),(711,1711436583985127484),(712,140203236532443),(717,140202833838287),(723,11400650843037771669540),(734,1477236209624916038),(739,16912449588),(740,38387896273771052065546287),(742,1013430876934693072),(750,123708950937735),(751,999917328870719671),(752,1013431976379170999),(754,1477218063924649991),(755,126035128835760413234176053),(756,11363757328498919055401),(758,2398355975301677449233),(759,1112493574183149725),(760,76473081477279883321385105),(763,9298113876332685008950),(764,4612122919274396745760),(765,8744788131264694026292),(768,1135034113918247005),(769,1724939137335443543),(770,31133455808773399570071559),(773,5050681510304622628050017781981225),(776,118209849204871),(777,968380035106267314),(779,7822239228153448603702),(780,123709958062225),(791,37783433323425292444385340),(792,1396149973305188390),(793,4612235513112969232461),(794,11363649245956354228265),(798,4575283477618826264620),(799,1639370194458083372),(800,1639378441399271468),(809,1116972981668618372),(814,1648378493358686254),(815,1648386740299874350),(821,1022632168001088806074351689766),(823,11437553313092724973575),(824,1477234009259425860),(825,1144045712428351662),(829,3210102794234831904775),(830,140200551743650),(831,140202229817542),(839,1878068121400131634),(841,1477234009796354118),(847,74357719596926305678991495),(852,837764099563708551),(861,4686036005155699957847),(862,1724914395572043824),(863,125906363392052),(864,107603732989098573951705156),(870,15385156547615750807578),(875,864795044049289269),(876,38388006895683748143276049),(883,14020088505352482938909),(885,106115154329757),(886,9335047913376740253780),(887,11843381705806361255968),(889,1139540460714623028),(890,1603340847884836949),(892,139100503121972),(901,140203706245335),(904,140203706269886),(905,1135032458745126981),(907,1751936540138848260),(908,3481897),(909,1769950938648330244),(910,1787965337157812228),(911,1860020734655873062),(912,1751958533056086060),(913,1823994134176776196),(914,3318039),(915,1842008532686258180),(917,15385147558010427047996),(918,11437553318590417379366),(919,3800452665381587591190),(921,3547445),(922,136903425556564),(924,76774980764688875527520398),(925,3481873),(927,31133566489226846711226409),(928,3252501),(929,9408979010358152020020),(930,9408623198495906701364),(931,3186967),(933,3252503),(934,3800484193329906098198),(935,139104060145843),(938,4612122911576070422557),(939,3350811),(940,2629917),(942,788222853254316168),(943,3318049),(947,58035486826498557083877428),(949,3252519),(951,262470492369517728868474404903),(954,3547433),(955,14430150840),(956,1148538315932745878),(957,3547447),(958,1769972931565568044),(959,124826092160020613624643610),(960,1783483730447679532),(961,14352044320389790793794),(962,1819512527466643500),(963,1842030525603495980),(965,118761551708325),(966,14499618272979467206722),(968,15436669071),(972,1072164276793168497290850508841),(973,2150158273491163044391432973639684),(975,3137847),(978,140204243116222),(979,14942340130748496445506),(980,65289927088805083517845558),(981,1477234008655208465),(982,19647332212729982784610326),(983,19647332181198188725927944),(984,80273342496875),(990,3547457),(991,12953460776),(997,3449161),(998,3481929),(999,12987079838376689066064),(1002,224307217989731),(1003,14610298737421724516418),(1004,103366442246196),(1005,1026900988382969956),(1006,954843394345042004),(1007,13135613073080762146893),(1008,122060220833975),(1010,4612122917624860950560),(1011,3449173),(1013,32644723786275777512120361),(1015,16644874342),(1017,1711437685778513980),(1021,864771401797632064),(1022,1134987379439861884),(1024,6789185535631103860788),(1025,1139511871801630772),(1026,1143994578694602878),(1027,963850593599782998),(1033,3514721),(1034,819735405523927094),(1036,1035908187637710950),(1037,1008886589873487968),(1038,1139527816062410804),(1040,15385071001765033975876),(1042,3481957),(1045,31133566489221897969254408),(1047,115759333264102050753159255),(1048,3481959),(1057,125358017388681),(1060,69822587354720235020370070),(1061,1860053722890649650),(1062,13134568224770857803817),(1063,15385039458423552778281),(1064,1139534415280120018),(1065,136902151209122),(1068,1139511871331786804),(1069,136354073264332),(1074,3137857),(1075,136351724003460),(1082,1148554259790749748),(1083,936843840786145422),(1085,14093884496543895789647),(1086,999917878961954868),(1090,1531292598890307652),(1093,139101979811997),(1096,1585320401457242144),(1099,11437553318590417354774),(1100,140204712886445),(1107,7969943788434410848401),(1113,1540282755446136851),(1114,1477234008789426193),(1115,1121518367436087446),(1117,122060555919507),(1118,9335034403677772824780),(1119,136354878750761),(1120,1787975785739886598),(1121,77075810226508334890238102),(1122,140200686092433),(1123,135802035404852),(1124,101167015632948),(1126,136904298651700),(1127,126457864577158),(1128,1139531664957227170),(1129,1540284404982276118),(1130,139102919524565),(1133,2150175605558518093897895155974188),(1134,63145470000283397004500115044417675293),(1135,2150183025642303247206571399487492),(1137,973058653721318497156032217154),(1138,76170444067899767201562677),(1139,1585320401322909713),(1140,123709353918621),(1145,49183504813245866964854251157456994308),(1152,1531292599561445461),(1156,63145470000283397004486604245535563805),(1158,116010758881332),(1159,9335043410326197903517),(1160,38388006895661207953637405),(1161,15975128093302922223652),(1162,140202833805519),(1165,12618969110134265290759),(1166,1540300898462031959),(1168,1134987380178100348),(1169,74961370674338045438861365),(1171,7674768878700193783944),(1179,32947139744644019507281964),(1183,923334691171475592),(1184,136905708208180),(1191,2150098845719447346883892655210500),(1196,1013431976714764495),(1198,1148541614803321039),(1200,1013427026496077981),(1202,8117540287060575830148),(1203,1139540462392582301),(1204,1032497607963850357529677168692),(1205,11806353092076257116189),(1207,15101288661),(1208,15237506057473788264470),(1210,136349240836228),(1211,1711436584522055740),(1212,19647258416744840498020384),(1213,67),(1214,1035947775090065607),(1228,77077212084470798091427892),(1235,115461003124883),(1241,117110270566547),(1251,106115624304815),(1252,8194355942810861777645007618179094),(1253,2535563670948496279326200072478766),(1255,77077212084470798561189940),(1258,314474552489405253587300704309),(1259,1540287703718486098),(1260,12618036870511105556559),(1261,9298154414233064145051),(1262,54504352029562670621589363097424175112),(1264,140204377366732),(1265,1720444885033271358),(1266,4611978784842451255318),(1268,9408947485158948487325),(1270,3416421),(1271,108313439240333),(1272,102815344336948),(1273,1540282755446136839),(1274,1148541614534877391),(1275,3383639),(1276,16643833956),(1277,3800452665382459850760),(1278,3383607),(1279,3416445),(1280,37782916796576829731733536),(1281,37783433354953239219109968),(1282,12953526312),(1285,140203706269907),(1286,4612235510912603635741),(1287,8523395679932774629508),(1288,1950092727203307558),(1289,1116968033194614833),(1290,140202833592431),(1292,138003475005653),(1293,1139540462862532821),(1294,10920963413135516311560),(1296,9408839395470833500310),(1297,15237474529526476628009),(1298,3383679),(1299,314474552489432276284576596023),(1300,103364630306956),(1302,12415664168),(1304,1139547607807819828),(1305,106115691282594),(1306,1139528367697477686),(1307,2892061),(1308,140204712886460),(1309,136354543141080),(1310,38388006873149807222194205),(1311,29319919527919614859411478),(1313,3137889),(1314,38387453493361538668937248),(1315,12415565864),(1316,14093884498192760496175),(1317,1711436585125765173),(1318,1148519072331514006),(1319,8782545832198088765692615363829798),(1320,1148519072331612310),(1321,3416405),(1322,29319919527919614859722784),(1323,2892097),(1324,1445708813008764960),(1325,250083535267882063511752671273),(1326,1585320401456832529),(1328,792725353370058887),(1330,14093884496543291547703),(1331,1724914395571945504),(1332,243207025469734916),(1333,2629943),(1334,4612122919273859915805),(1336,314474552710815711071929016361),(1337,1139516820342235293),(1338,32039670540121858879045636),(1339,262470492037476332793191841836),(1340,136903694934200),(1342,14362132566),(1343,1148539963320803478),(1344,140200686059696),(1345,1148557007630123060),(1346,14765711573),(1347,139101174431906),(1348,3449175),(1349,140203236507841),(1350,118761685786807),(1351,1139529467276443805),(1352,1121532111398543412),(1353,3416373),(1354,76472675419212386325897270),(1356,139101979771037),(1357,999912929481638033),(1358,1026939476591665284),(1359,21103644603738430964414112925221240876),(1361,3514709),(1362,139102985756733),(1363,15101255878),(1364,3383655),(1365,2941285),(1366,1720444883154198590),(1367,1585320400987480096),(1369,9335052421375286984858),(1370,1139534415682797773),(1371,140204444418232),(1372,140202833805520),(1373,37781330218940160975093792),(1374,130870905833634631948623925),(1376,115465033918152339079282710),(1377,1148536114761842854),(1379,1139516820946288797),(1382,1391681012522254396),(1383,14020097521897922011165),(1384,314474552304843223513463930918),(1385,136901613240372),(1386,1121512867863625782),(1387,11437553318590417354790),(1389,38385793119740276106379296),(1392,5152286701149666042906178862850184),(1393,76775054650753708889129102),(1394,37783433282875301464260644),(1395,37783433305389451108974621),(1396,314466088827936701284025155613),(1397,311994441502525245713119985710),(1398,274854729019115366590001463342),(1399,123709488275613),(1401,1724930340168548422),(1402,2892105),(1403,3579082725450534092808),(1404,31133418946813199999303688),(1405,140204712845519),(1406,38387896201690914952200230),(1410,3449129),(1411,117112082825309),(1412,112711687086220),(1413,37783433305411993916276796),(1414,37783433305410893599178784),(1415,1387141674270367780),(1416,37782916814576383022219300),(1418,12618144956902162448454),(1420,139102919516317),(1422,13134536697924198768681),(1423,38387896215219308503482400),(1424,76774980764688875326193806),(1425,2695479),(1427,1724931989905834064),(1428,314474552489432276285918773270),(1429,3514711),(1431,10920927384338698674214),(1432,136903627808952),(1434,1589806406750928928),(1435,29319919527907518889558048),(1436,1531274456545656883),(1437,16644890724),(1438,1540282755446382662),(1439,16644235396),(1440,37781330218939061262123040),(1441,37783433305411993916112928),(1442,16711901399),(1443,1139541561568633005),(1444,1148555905367113890),(1445,28412966863738020437475350),(1446,3514697),(1447,163282174902280),(1449,1108005919353659542),(1450,869295894964748445),(1451,1531279404817883218),(1453,999903583431532694),(1454,9076834030941080535190),(1455,15975267724133830942773),(1456,67103315912816914985099409),(1457,1026920776303419446),(1461,15385147566807593812028),(1462,1026937273742819381),(1464,3984951637364395507720),(1465,262474118076930293647676858374),(1467,990895282651799685),(1468,9408947481311798935702),(1470,1531277205324841037),(1472,2535563662182935433296210846433284),(1473,1148553160883396798),(1475,1950163646374445088),(1477,11437445226701668032534),(1478,118761551708253),(1480,38388006873149807557795872),(1481,10920927384338228887560),(1482,120958896808083),(1483,515041394061004091374806638734),(1484,126035128835757662777286697),(1485,29319919505397767626555414),(1486,71947000835518941093781409164471451652),(1487,1031445275444158597),(1489,945853788819996819),(1490,1148553160883421371),(1491,3579082717203525869585),(1492,29319845686888028522807328),(1493,309521885785499986357414895657),(1494,9150593984538441351351),(1495,1013430876732792965),(1496,9076870067985174544455),(1498,1396198901304148006),(1501,1585320401457348685),(1502,936835043887792261),(1506,11806353092076122742801),(1507,7084252354570109820981),(1508,1032508491654038715962998825001),(1509,8302025743849005637831),(1510,37782916814591228576940092),(1511,118761685950660),(1512,1603336998251470853),(1513,8412697201092008255694),(1514,118761685901510),(1515,1477234009930588168),(1519,382835658697400326),(1520,554002134573219925),(1521,106115624272017),(1522,114360954527880),(1523,1013430876934693071),(1524,102266460979345),(1525,990895283725639825),(1526,1000349247404609903721661693974),(1527,1607853794636169276),(1531,37783433305411993446514748),(1532,123709958062285),(1533,1031448570488528965),(1536,31133455808773400576704534),(1539,7084369465202650300469),(1542,31133049957874784706830358),(1544,123709555400911),(1545,15385147558008749203492),(1546,31133049903827740552118294),(1547,123709554417745),(1548,136901412290614),(1549,106115490054306),(1550,123709958062287),(1551,123709555400912),(1552,1013428677374484637),(1553,1013431976647655581),(1554,1013430327178879133),(1555,12987070831177568526368),(1556,12987070831177568362525),(1557,7637807827212045525128),(1559,614087475174631445589416927273),(1561,1040432681274720431),(1563,9371513496330056687701),(1565,1148539962515472529),(1566,139105000005820),(1567,9076770979996205637767),(1568,1035945576267300947),(1570,38388006841624609830600733),(1571,140204511650014),(1572,1139547059999383758),(1573,1035913683047981109),(1574,67102135271651103778979985),(1575,1135012671898640540),(1578,125358822826131),(1580,1878056576125411364),(1583,9408852906269715611783),(1584,139649050722388),(1586,1117016417478754461),(1587,1013406682913538184),(1588,990895283188768901),(1589,1612345298226176038),(1590,14905446628856040898589),(1592,1585335794821341216),(1593,1878056575655616589),(1594,436896997912608790),(1595,123709823844447),(1596,1139516821281816738),(1597,32039855025580842439712786),(1598,972894631594369157),(1600,14497022135),(1601,1720444885033402430),(1602,9408947485158747242658),(1606,118757323317381),(1608,14430150852),(1609,1148557009710989502),(1611,13208364209366676987945),(1618,1139547610023633080),(1619,38388006895683750760792096),(1620,4685909893919564873760),(1621,1396163717401862163),(1623,12987079838376621506589),(1624,7121298993149788831901),(1625,123314344747336099095494722),(1627,125358352932996),(1628,13208332681418425950249),(1629,136354408882380),(1631,1148536115432800413),(1632,11437373169107428777991),(1634,140200686092464),(1635,120410818715788),(1636,11437553328486693134374),(1637,8412706206641659805853),(1638,4686035998006323953693),(1639,38387453493361539474243616),(1640,1711436584052072507),(1641,13208332683068834242601),(1642,9408965508355497582782),(1643,9150580475938649784477),(1644,136353871487108),(1645,115464222261428487545389103),(1646,1148524020133838998),(1647,1720444882952527919),(1648,37480722203628425615786028),(1650,122105418783589787157012497),(1651,8265145765950108827744),(1652,75864707303714712369528861),(1653,3800421122591674408982),(1657,13134545706772720951337),(1658,1612345298024325127),(1659,1013428677709635731),(1660,123709555384525),(1661,14647106643980540108804),(1662,1396220891536703526),(1663,101167351865477),(1664,8032705751221024315005588545470493),(1665,1639370194458026028),(1666,968378385771675814),(1667,7674683293264038183045),(1669,210015244607582),(1670,519972560299795235629690440237428496515116),(1672,1148524020469547170),(1673,139104865665236),(1674,12349218951),(1675,1148531717184864401),(1678,162730472685573),(1679,923334690366128264),(1680,1148555359436914878),(1681,1333101226581327889),(1682,1031444175731146949),(1683,9408965512754483560623),(1684,130868618288730361685082120),(1685,120956816351372),(1686,15385147574503235821645),(1688,1148557009711014095),(1689,140204712624301),(1691,113811265822860),(1692,127008023109777),(1693,269902968788186869195566759980),(1694,136349911523381),(1695,76471494859125663271723153),(1696,14905446628855839596585),(1698,3579091739247529984008),(1699,38387896201692564689485856),(1701,1531274456948449348),(1703,38387453479834795660148768),(1704,1139547059999326365),(1705,76473265944715673285705885),(1706,9150557956290641444996),(1707,31133566412661804285370376),(1710,106115624304785),(1711,16711868468),(1712,11806479192864413949969),(1713,9076811514592278274198),(1714,7674777876554807648392),(1715,1720480069539577939),(1716,1004406081533894796),(1717,1026939476592181380),(1718,17114456239),(1719,113809185407112),(1723,38388006895682650913603616),(1724,38386973832963681350492182),(1728,122408425186410819356295234),(1730,4685896367176019271718),(1731,3800484175735572308009),(1732,1860078462237917271),(1735,1535794549719973938),(1736,140201625485474),(1737,1121514519011147972),(1738,8523395679932775022742),(1739,136903963369685),(1741,1139531663682060445),(1742,1004420928095387712),(1743,5152286701149666038388835004514439),(1744,123709823844559),(1749,120409140994188),(1750,1589797059492626440),(1752,38387896273767753061204000),(1753,1720444885033402462),(1754,990904630581108881),(1755,140204712829133),(1756,114360954527884),(1758,792713258406576263),(1759,12987985061900917964832),(1760,1603350193599430733),(1761,130307430326404),(1763,71334740861516989099909253),(1764,11437445232199360462895),(1766,1108004270018969747),(1767,7261414630130764430353781572075586),(1769,936845489248256133),(1770,115465919361883271307444302),(1772,14020088513050138124341),(1773,131407076188294),(1774,16711868600),(1776,1135030266232430748),(1778,999919526551462038),(1780,1031441426817859781),(1782,1139534415280120004),(1783,1603336999258103813),(1785,1031448024223228109),(1786,118761685713079),(1787,1148544911525945506),(1788,126457663250569),(1794,38388006895683748747452445),(1795,139102986404013),(1799,609136020532996765652402487430),(1803,26296571794562482897608708),(1804,9408979010358152020125),(1805,14497022087),(1806,309514329740872988338164072470),(1807,14497276088),(1810,120960977641668),(1811,4501446954581060010003),(1812,140204713124047),(1813,136901480038575),(1814,3800484194429753286741),(1817,309516143240291881925116133414),(1818,140202632216759),(1819,101165137272965),(1820,9076770979996407218326),(1821,38387195238940657437827113),(1822,1540287703718486038),(1823,968378385838825638),(1824,732917934022602877949127720968),(1825,114358941220999),(1826,99143944944950097314693188),(1828,1585336894333091919),(1831,226504764604424),(1832,6896281736338326593711902633803780),(1835,16710942820),(1836,6896281736338511092681136326983686),(1837,233650919079944),(1838,17114456257),(1839,1603336999258464292),(1840,14497276040),(1841,9408979001009820156061),(1842,12581143367518601535526),(1844,609136020754362200886062203014),(1845,12986944728738600329245),(1846,2695489),(1847,17114579119),(1849,123709958094993),(1850,1013423728363954326),(1852,17114521813),(1853,140202833731774),(1856,923317647600320647),(1857,9150575965740274655389),(1858,3579082718850914066440),(1859,9408979023552426246306),(1860,1139540462862344349),(1862,96718751479049957876768785),(1864,1000352269719158940293994381341),(1865,1031445275242807429),(1866,120960574963798),(1867,17114456254),(1868,9335178530960543547549),(1869,10957820880733260390441),(1870,14228693133),(1871,140204713099439),(1874,9076770979996205965462),(1875,136904298659990),(1877,1540300897656692758),(1879,16711868609),(1881,51344007512730298545539453113579569196),(1883,118761551708365),(1884,1387154318989631524),(1885,19647332235249081641074710),(1887,14093884498192558989367),(1890,16980386005),(1892,4612235510914549817373),(1893,16711868585),(1894,999917878962151559),(1895,11437553313092724973609),(1896,1860043277261791270),(1899,115457101809195093984813111),(1901,139102651064477),(1902,7121289990348714901666),(1903,1130525566757953671),(1904,1013431976714764493),(1905,3800421137435417001991),(1906,9408852908468806017232),(1907,120960776315027),(1908,1148539963052490914),(1909,140204712960188),(1910,9076626847212990808211),(1911,14942159966419147702278),(1912,1441256895997812796),(1913,7932955736241568268438),(1914,136904230862944),(1915,140204712960220),(1916,990910679572619397),(1917,16711852215),(1918,136905708183736),(1919,11363649245956488470569),(1921,15385134050509878370341),(1922,1148518522240155798),(1924,1148554259522584733),(1925,11806479192865823432736),(1928,69823657410009289765077124),(1929,990904628500709521),(1930,1013422626637562001),(1932,886464203846024866999950450725),(1933,2576128490155799620174094440783916),(1934,38388006945224996063715360),(1935,38388006954232195318456352),(1936,1842018981268332550),(1937,15385147560759206117436),(1940,93702007797182400056147986),(1941,9335178522162974015650),(1942,1315079681447624741),(1943,14496628871),(1944,15975344272682642743337),(1945,136903493566660),(1946,1121513418089037878),(1947,140202833797265),(1949,9150593984538441351318),(1950,14564368470),(1951,15385147558008279416877),(1953,114859759342613973703311405),(1956,1540287703248683030),(1957,828762948495523990),(1958,1013406682913554568),(1959,140204712763580),(1960,139103322169557),(1962,15237573608719084118071),(1963,936844941103079560),(1964,1117016417478811854),(1965,11474338740137988890665),(1966,888917421988829625818294951977),(1968,4686022490505305563183),(1970,1860047126156558374),(1972,123709353541768),(1973,8781663611061588770958),(1974,16711950519),(1976,1540287703248429078),(1977,138003474981060),(1978,1026944424730042468),(1979,123709957972125),(1980,1139536064413335652),(1983,15385147574503101579341),(1986,732948758531360015135107252228),(1988,123709353820296),(1989,1148555359436914863),(1990,14020088513049064382509),(1993,123709555400909),(1995,72240364842119498454966313),(1996,136903760986196),(1998,262470492295739762522475372550),(1999,51177306242105847302383458256748167174),(2000,1148557009912447198),(2002,262470492037476332790507159556),(2003,15053020599039849799746),(2005,1000352269719158943043713048608),(2006,1477234009930588228),(2007,1148538314254688406),(2008,136902083379264),(2010,119687567288493311217205314),(2011,118780872923779590154469442),(2014,13134536681430517702697),(2015,14429913224),(2017,10920927384338698674184),(2019,38387195256942960648298537),(2020,15089914069593136472110),(2021,15237582618667923464254),(2023,11843381709105365966910),(2025,9408978992213727133853),(2026,1711436585126027349),(2027,3800484193329906098217),(2028,13134545706773861802025),(2029,936860884424425617),(2030,1585320400316006429),(2031,14496702599),(2032,7711153400711058325512),(2033,1612356293946564646),(2035,15237474527328594223145),(2039,11806488200064071442464),(2040,945856537599066259),(2043,11806208965891655467037),(2044,140202833838225),(2048,14093884496544365289527),(2049,855786744074911886),(2050,11806208974138462560295),(2051,62871780490838325389918353),(2053,2150158270771006118239627001348102),(2056,1148524020133937302),(2057,106115624263856),(2058,115465919361872275654205518),(2059,10920715712406963281926),(2061,628941247698933842576762085512),(2062,16644235318),(2065,378322711543431174),(2066,139654687866980),(2067,38386863053417298511839264),(2068,7305658333200229924999),(2071,119688268305299409180672066),(2072,29688357502980),(2074,14020088496555383365692),(2076,140204712976577),(2079,1148557008100139191),(2080,1139540462795194525),(2081,940944446718610369150523506732),(2082,1477228511097069575),(2083,13208364209364596613161),(2085,172881056756032506483387056553678235385860),(2088,981897982156128310),(2089,124825649622825273462874167),(2090,378317763405463556),(2094,1878056576125411410),(2096,63473212966837899587181743815665393708),(2099,14497021975),(2106,139104865493175),(2107,7231862353554427674757),(2108,14020088505352482988085),(2109,114859316620739711664037924),(2110,140202833543351),(2113,139104865493046),(2114,1540278906819895303),(2116,1603338098971279396),(2119,9335115471767049879709),(2123,792729751416569992),(2125,140202833838296),(2127,9335043388883439165585),(2131,855780146803818641),(2139,9371648620262064889941),(2143,15385048483766427336781),(2146,67102135280663800927461526),(2147,1117016417277452492),(2153,3800484190580791099414),(2156,140204444147890),(2158,9408979025201693687970),(2162,1148555360577765478),(2169,38388006850642805812371511),(2180,936862533758886024),(2182,74961592098329422049026198)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x268c57384531145 0x395c1508195062a 0x188417c80531266 0x18540c3830d0116) (w 0xc4c362816b0a16 0x224c6c388a0862b 0x21e419888808693 0x218c1bb8be300a6)) (q (w 0xd245678e050db2 0x160c35d86290c36 0xabc429832900a6 0x3abc09082f90c42) (w 0x18540c3830d0116 0xc540b5850b0626 0x24bc6c389a08697 0xd2c045824106a3))) (q (q (w 0x142c310805305f2 0x5ac186861b1dfa 0x229418e4241862a 0x9041a382bf1142) (w 0x2cc402981210c36 0xeb417c8621055e 0xc4c36e830d0116 0x90618a816b0a16)) (q (w 0x14c30d831d1371 0xeb417c8621127a 0x270c4e683130116 0x142c55b86150482) (w 0x482120c30d02d6 0x4660b582410232 0x420b5c6470d01 0x38fa120c5670aaa)))) (q (q (q (w 0x16a467342af85ee 0xda43088974857f 0x1e1a17cc0f71c6e 0xeec1e0837b04e2) (w 0x4152186cfef1f92 0x5bc44343138042 0x11c17486ad1152 0xb2c07a82ad00c6)) (q (w 0x11e07a82cb0226 0xc5607a82cb0225 0x4b43ec835306e5 0xeb44ba8d130a36) (w 0x1a428685030a12 0x6341ce8e40863b 0xd2e156854d06a6 0x22a40b7831d110d))) (q (q (w 0xc54640890d0a1a 0xb2c15680f5008e 0x1141a9839c808f 0x231c11b4315855a) (w 0x25d40f48029073a 0x44c4868ff1062a 0x16c16580f51d4e 0xc22023c047075a)) (q (w 0xb2c4d481e98d5a 0x22a211bc04701ea 0x3d411b81e902e6 0x2540ef431d8596) (w 0x10f444383150746 0xeb402d82ad09fe 0x45c0898175008e 0xb2c07a823703d2))))) (q (q (q (q (w 0x3cea0efc31d069a 0xc740ef888705f2 0xb2c11b817503d2 0x28ca023c0f5008e) (w 0xe340b680b100fa 0x2ddc40a80630122 0x77e45d88b906c6 0xb3c71b86111029)) (q (w 0x77e07b81df1176 0x141435588a709e5 0x40a20f4c8bb01ee 0x5b4828825b0836) (w 0x205404a807f00c6 0xbd45bb909f029e 0x22e445d81e903be 0x3a020efc0f71632))) (q (q (w 0x16a4828806300fe 0x1d7416741e99632 0x2ddc034850505ea 0x8de07b8e37191a) (w 0x52411b81231029 0x1fc45c81e9213e 0x7a658c85a920a2 0x1fc0f48363029d)) (q (w 0x7a658c85a920a2 0x1d747ab807f12f9 0x7a40ef81d903a2 0x22e484f80631632) (w 0x28d4285893883a3 0x7460318f2f03a2 0x20542008a950149 0x2a3c77384db114e)))) (q (q (q (w 0x24b451a89390a16 0x427a052c1d11172 0x205403780770eba 0x2940f488bb03be) (w 0x1bb2052c8b903a2 0x18844ba41d18ad6 0x16c08c897483b3 0x243a0efc3e100b7)) (q (w 0x76402941e98ad6 0x1ff40f1885a83b3 0x16c224844f0886 0x201c6c9897483c7) (w 0x77c02d83e503c6 0x1ac407b8b7883c7 0xa847ad8bb4846f 0x1ea427a81c10fb6))) (q (q (w 0x3b2c28280530c36 0x1aac10683e507c6 0x113c0f188bd10b6 0x16c22484430ffa) (w 0x113c6af88bc841b 0x16c22484430ffa 0x3b3202dc20d03c6 0x1acc08f41e38b52)) (q (w 0x8362cc82be823f 0x43212dc3b10aa5 0x1c027410b8216 0x436358836e809f) (w 0x249a15fc50d1281 0x1a483b42f9895e 0xc766138552862b 0x34fa1adcd2d0aa5)))))) (q (q (q (q (q (w 0x1ac42ba435d86d6 0xdbe0048d0686db 0x23221b8c627126d 0x19642e443738676) (w 0xe2e0e486048713 0x34ea1c6c62915d9 0x43cc2a9438f8c4e 0xf4e00989988763)) (q (w 0x14c21eace330aa5 0x1b1466d43e18a72 0x106e004844487e3 0x125a185c2a10615) (w 0xc3c029443b84ee 0x1bd436f8f02861f 0x14c07f85db0e9a 0x1fd441887cd1e32))) (q (q (w 0x27b484485e3067e 0x154c25a8f490fe2 0xa2402940ff87de 0xa2e14580528513) (w 0x14a146c28d00a5 0x68c02941a5834a 0x9f613e80528347 0x14a19fc61d00a5)) (q (w 0xa0402942998532 0x9fe13f80528503 0x14a037c06f00a5 0x1ac029406d80da) (w 0x196032805280d7 0x14a0d3c1a700a5 0xbc402942fb85f6 0x806100805285e3)))) (q (q (q (w 0x14a0e7c1cf00a5 0x75402941d783ae 0x7560f581e480a7 0x6d20f2c1eb03cd) (w 0x7ac0db41b583d6 0x79e0f5829c836f 0xb3a038c1eb00e1 0x16c4ba41eb83d6)) (q (w 0x31ac5558e5e80b7 0xe54141429d8bb6 0xb3e50283988507 0xb221ccc059129d) (w 0x373a221c2ad0596 0x14e430544458d26 0x142c403881b0fba 0x206402d85050a1a))) (q (q (w 0x113e0ec89750c2a 0x115e2b98341144d 0xf9435580f709e9 0x25d430a818707c6) (w 0x65c38e43e3889e 0xa74713838b205e 0xf8c40384b51fae 0xf5c362848b0cae)) (q (w 0x1f6c2ed805b0f62 0x77c79987dd0c36 0x4643fd818707ca 0x185440c81d90382) (w 0x1a9c4a0438b92ea 0x233429c881a87af 0xe2c40388151fae 0x1f741eb880507c6))))) (q (q (q (q (w 0x20640ef805b1e66 0x76430a818707ca 0x25d430d87db089e 0x213c1d28bde83bf) (w 0x6541f784b501fe 0x1f721c5c33b1b0e 0xbfc403838b1dfa 0x361c40a87a90d5a)) (q (w 0x113c30a81871032 0x16c19d861b0fb6 0x4643fd81d903be 0x13c440405b92ea) (w 0x1ac05c404f9142 0x16a0c3c0790516 0xa6468f405380a6 0x77e10389be83b3))) (q (q (w 0x8be3688363045d 0x170c2e085851965 0x185408c894a8517 0xa341408220874b) (w 0xa3647085f08503 0xe665c98399165d 0x36445485290519 0x27440ca8d23110e)) (q (w 0x26fc26589390676 0xcdc3b98399037a 0x36c4e280d30656 0x11dc6a8828c87c7) (w 0x221c06c88a90fae 0xcec4e881951a46 0x6f44df84cb1272 0xcac19b87730732)))) (q (q (q (w 0xa3606d89c501a6 0x1fa441286411099 0xfbc1f1828d1a96 0x230441c83370676) (w 0x10e424e8e44851b 0xfbc79087c5051a 0x1dcc1cc81bd0f92 0x2714069832b066e)) (q (w 0xcac1cc85e501b6 0x36c06983ef138a 0x7da146c7c90ee6 0x1f243b980590b16) (w 0x32cc2ad82c287c7 0x127423c82a314ea 0x3f0c21b84331a82 0x1c8c790819507de))) (q (q (w 0x190221bc0d301b6 0x3f6442684170872 0xb0c3ca85a7104a 0x6541f782110546) (w 0x1834332908e882f 0x21346a885d90c6e 0x169c41289d1163a 0x6541f788e10f2a)) (q (w 0x3bfc80281cc8873 0x102c4df86b50872 0x364454812108ee 0x101c38d87690f6a) (w 0xe640dc87231a82 0x20e479087c5082e 0xfbc0ca83e31182 0x34c06d8773051a))))))) (q (q (q (q (q (q (w 0x2d5a0e6c97b138a 0x20943f487951d72 0x7346598e4519e6 0x10dc79087c50856) (w 0xa341f7819507c6 0x25ec4e287730f92 0x20947de82c2839b 0x13443f687e90e66)) (q (w 0x1a4c24d8a751966 0xf8c79081cd085e 0x27144bd87c9051a 0x73606d819507de) (w 0x41ea146c53920f1 0x1fb4551873310c2 0x804776805a8817 0x80617d806d00ce))) (q (q (w 0x16a19ac5950669 0x2e00a80110016 0x79200ac50117cd 0x38f449944178122) (w 0x1b47c4442b925a 0x10e6033805a886f 0x16a227c3290295 0xf6a076c0f301da)) (q (w 0x33ec18540f38252 0xfec26d41298f4e 0x25dc65c430b8ad2 0x1e3c3998aa910c6) (w 0x1a2c67e8cd487b7 0x2aa48238cb90caa 0x572232c1c113fa 0x383c71c4479834e)))) (q (q (q (w 0x125e2008bce8913 0x1326278879102d9 0x32420bec17d0789 0x2a444a044018802) (w 0x98e0d3826289d7 0x122228cca670e01 0x6a40ed4489897e 0x14c65238c550562)) (q (w 0x26ac22ccefb08b1 0xb8c0e782208a6b 0xe7e461839f0566 0x294452682b500a5) (w 0xdfc05185528ab7 0x494354805a8147 0x15d60b4816d0246 0xebc41a8775165d))) (q (q (w 0x70439f8cd31b0e 0x1146228852e875f 0xf8c2c5caa9169a 0x150c40f882713da) (w 0x3f641f780db01a6 0x3bec4c085531fae 0x26940ca83af125e 0x176c24f8119128e)) (q (w 0xc222c6c6151346 0x3bec4c080ff01c6 0x6cc35386151346 0x151c70b45958b1a) (w 0x154c7eb80ff07ee 0x334c41689ed0bb6 0x260428583d687ef 0x16342ca892f07ee))))) (q (q (q (q (w 0x127c30a89a312be 0x3bc02d43f79dea 0x3d418440f981f2 0x34722c6c1b30d5a) (w 0x37400dc01b169e 0x3941c884d10a8e 0x12d41d88c0d05be 0xc5c48e8e650aa6)) (q (w 0x16560e0840d06fe 0x45c0718f7119d5 0xc5c2ca89810a16 0x163449781c106fe) (w 0x4644a389a50366 0x18544d1840d093e 0x3bd22c6c3f7135a 0x165630a89a3075e))) (q (q (w 0x127c2c686351de9 0x251c19d85348b47 0x24bc2d185358232 0x163408c89470b2a) (w 0x40c22d1c4dd093e 0x434c415803500ba 0x38ac17481b903ca 0x1ab430a89a301ea)) (q (w 0x16342ca892f05fe 0xa7c08c8947093e 0xba630d89a10d1a 0x165449784dd08b1) (w 0x4644a3849f0b1a 0x9c40e1901688b3 0x2aa4759860912e2 0x17263ca87190f1e)))) (q (q (q (w 0x152c26790451e41 0x1e0c18687ff0272 0x11842e48657087e 0x26ac36287f31bb2) (w 0x1ed4431891d08b2 0x2a4c39989f70f9a 0xba42d1878f0f2a 0x13744d2895f0a6a)) (q (w 0x24bc30a89a3081a 0xfdc4d6858d0b2a 0x4e608c8947093e 0x26a2174c1a90a99) (w 0x1bc08941398272 0x139c23f84e487ef 0x11fe33c870c88b3 0x139e1bb82cd1761))) (q (q (w 0x9c46a083f50c61 0x1960328dbc8a6b 0xe061c086591905 0x2fbc31d81990bd5) (w 0x123a0ccc3450c76 0x28145634485890a 0x119c693448f8f7e 0x19247a786f106b2)) (q (w 0x1ccc77f454b8d9e 0x370c017814e8a9b 0x259c2b581e90c86 0x154400541e986c6) (w 0x79c34045518ac2 0x3ba20f3c673168e 0x22fc14045619c0e 0x317c734458d8d02)))))) (q (q (q (q (q (w 0x27d22cac6b10b2e 0x5ac45f45a389f6 0x2a0b5c4a50cce 0x193434045c9894a) (w 0x14242ea45d98956 0x12942a7800a8bcb 0x14242f28cf90ba2 0x148c608800a8a9f)) (q (w 0x25420b45e59f26 0x13ee27d85e4882f 0x1796291859d0015 0x304461282c70015) (w 0x19c036805a858f 0xc0c0d183068beb 0x4e44c842f185e2 0x34c26783648607))) (q (q (w 0x68e0d18800860f 0x1a6c76f8ddb09dd 0x13be358870f0e22 0x121a302c93f0015) (w 0x822243ca9906d6 0xfa474e8f230652 0x3a1c69885508413 0x30745fc800a8aa3)) (q (w 0x165c281836d0c13 0x39ec3d2800a86db 0x183604b800a8c17 0x4c004800f00b5) (w 0x1ac42cb85508013 0x291c0d18744801f 0xddc50a90528027 0x16842ac85608347)))) (q (q (q (w 0x2bec7318fd30016 0x3ebc68b800a8aa3 0x15862cb887c8ab3 0x2a2d0c4ab0015) (w 0x152e57d854b0e16 0x13c434d840708c9 0x2e2c07186b109e6 0x97612e81e488cb)) (q (w 0x294c4428bfb1fa9 0x31a412a461d93fe 0xe5e0cf83968c3f 0x32322b0c5030ac1) (w 0x298402d462181ee 0xa3e03f8e37051e 0x273a0aac1551f15 0x972311c5a5024e))) (q (q (w 0xe54809425d8096 0x19a402581e48c4b 0x1a6c35187151586 0x1e4411b404b8d62) (w 0x6e4682404b8096 0x63c2f481f3053e 0x12e2d5804a8c4f 0xdc2318c08b1249)) (q (w 0x410c791445f88be 0xdc2320c53913fe 0x191e37286e30a86 0x17a2327c0590721) (w 0x334422f46658542 0x27fc29c828d1e46 0x12c0b6428d8676 0xd62025c5ab01fa))))) (q (q (q (q (w 0x1ac4775854b0cd2 0x152e045894888bf 0x16a336c33b15c9 0x24409180b900d2) (w 0x5a404484af17d2 0x156453f816d189a 0x3d42ac467781ea 0x106c03486048ab3)) (q (w 0x19e619d81568837 0x10922aac5550015 0x762028c79100a2 0x11dc005442580fe) (w 0x8441c78a4a8d33 0x12fc27f8eb68423 0x1aa619d8bc68d4b 0x40a368d0b7131d))) (q (q (w 0x15c2fa8435080e 0xbec07e81128db3 0x24fc30680b68db7 0x1b7e03782990c1b) (w 0x1bb60048a05150d 0x1834380c4a90015 0x2c64306c299127e 0x24ec05288788e13)) (q (w 0xad42fa86da814b 0x1c2e17d86b905ce 0x1c560a581230be9 0x1c2236cc6d90db5) (w 0x4940bc470980de 0x1cc650283ca8e53 0x1cf64e18fd91371 0x16a409f8b090015)))) (q (q (q (w 0xe8c04a8b6102ca 0x2c64084835706d6 0x16a4139413f8012 0x424254809710ee) (w 0xc1c65941098012 0xc3421f42738cae 0xdae2bf849d0b6e 0x10d6217864f0869)) (q (w 0xc52327c19518b1 0x1041f281f7031a 0xfa41c88429006a 0x13e408184b309a2) (w 0x15fc1b58435080e 0x2407e86b90af6 0x1640e181f68083 0x4fc6da800a8207))) (q (q (w 0x2a09fcb190212 0x2c64084813f0ada 0x17a431a83708213 0x1f433e8574827f) (w 0x29da18ac00900ee 0xca419b8a990d32 0x29ac2a24235846a 0x8d21f2c37f0776)) (q (w 0x366c12283290656 0x10a61f282358012 0x353c43882471421 0xdfc2c2865b0e0a) (w 0xfc72d87a0848f 0xa2a01bc66f006e 0x29dc55e849b102e 0xfe19583371f92)))))))) (q (q (q (q (q (q (q (w 0x21c418385b319bd 0x1e843bd83750f9a 0x3c8433781c5006e 0xf9401f82471966) (w 0x25cc4e284dd099e 0xdfc2958537093e 0x5d43848886806f 0xde24f8037007f)) (q (w 0x2bec58c848710b5 0x127c49c803713a6 0xcfc4da40378012 0x3f41bb870a838b) (w 0x26fc37a81c4848f 0xefc3da89ed040e 0x91c084888704de 0x1284183428b99c2))) (q (q (w 0x1edc08487cb110e 0x25cc4e28fc90776 0x126c32b8a44860f 0x83c14543758b0a) (w 0xdd465986dd060e 0x274c1238207137e 0x25cc4e280370aa2 0x242958537093e)) (q (w 0xa2e34e86f6806f 0xe8c1ab87150db5 0xc1e00480fd0e16 0xde24f803f006d) (w 0x126425086df110d 0x3a1c6db805486af 0x262a1f2c0090d62 0xde24f80371db6)))) (q (q (q (w 0x14ec243ca851315 0xde01b85291152 0x154600485ab21b9 0x262a01bc49f006d) (w 0x26cc02d457f9cf2 0x262c2948a848bd3 0xdc4e885390cb7 0x361c39a4037893e)) (q (w 0x365c251809b0bee 0x1b7429c833b090e 0x3a5204dc0370a52 0x16a243c98b097e) (w 0x32ea2fbcd151c6e 0x16c45d81231e26 0x4240f58d151c6e 0x14a421d888701ee))) (q (q (w 0x26c4e88037075a 0x196c267853b1152 0x229c21d88828cdf 0x141417780f716ba) (w 0x2430a86ab099e 0xdc2948d970946 0x248473044cf8cde 0x1414177843b1112)) (q (w 0x26342a8898e8d33 0x11840fe46df9b2e 0x2b5411382031b0e 0x366c12286df1bba) (w 0x242948d97131a 0x133c2948d970e6a 0x7f601b809b0cde 0x2ba2230cd970e69))))) (q (q (q (q (w 0x22844dc82a10382 0x154412f861b1832 0xce46c346df8a0a 0x29e46cb889b15aa) (w 0x14a40fe84610a0a 0x7f6267866f006e 0x55c2dc87d104e5 0xdfc2148163046a)) (q (w 0x14a44dc89311362 0x2920abc5370a56 0x9ce7e38b630876 0x24f411a854d1051) (w 0x55c13989cd0e7a 0x13742a8825f0c36 0x14dc29586150a52 0x1a620abc97b0a0a))) (q (q (w 0x55e0ab861b0e26 0x1b7c12f8fc70c2d 0xc8c2a886d10a0a 0x133c0fe84cd02ae) (w 0x14a401b809b0cde 0x26e05589a2806f 0x2ae00584ab1841 0x14040abc0150896)) (q (w 0x186c7e389a083fb 0x141412f849f125e 0x154430a809b135a 0x541e680aa8137) (w 0xdc294809b0a02 0x15dc30d83508137 0x2ae30a89a30676 0x2ac282830f1c3d)))) (q (q (q (w 0x26e01b809b083e 0x26c280852902ad 0x19cc5f485d88137 0x1b5c0f386d30442) (w 0x192425581830de2 0x154430a80150016 0x2602055c009079a 0x12ac2e641579b2e)) (q (w 0x5600a844b0016 0x227a0abc1570a0a 0x14a400a418381b2 0x26c0ab81830a0a) (w 0x2a00ac0370a52 0x8a204dc59b1eee 0x55e2628d630d22 0x3dc2e78bcb0b42))) (q (q (w 0x79e2818599154e 0x26a2114c06f0849 0x54294803703ce 0x9ce17d8df4846b) (w 0x2ad40bf8be70015 0x14a4187c5030b32 0xc8e01b80151352 0x5401b85991351)) (q (w 0x173c258888686a3 0x1f8449c854902de 0x140c4e2852906a2 0x151c4c580371352) (w 0x8d4454832313a2 0x16440864235802a 0x3b944ae84ab0016 0x26a4281823513a6)))))) (q (q (q (q (q (w 0x562948037002a 0xde4a3853912a5 0x29cc13342359286 0x8bc33a800b013e) (w 0x23441428e891116 0x27e00483611466 0x2ce3c888cf0165 0x361a117c27f212d)) (q (w 0x2612133c227154a 0x13e213fc9c10a72 0x1ac0a64285890a 0x1ae0048b7700ee) (w 0x27720a6c009197d 0x3362191c7190f9a 0x27c454435180da 0x14a44e8865b0a76))) (q (q (w 0x27e4d4801512a2 0x26a404f8539090d 0x262a04fc52909ba 0x5c4e8854709f6) (w 0x5e04f801512a2 0x22a4163c503058d 0x127c00bc09f002e 0x24941338948813f)) (q (w 0x365c11a825f0c36 0x4642828529013e 0x27e00a8017074a 0x151c6c38f351285) (w 0x2ac4a480430d52 0x14a41d288950c36 0x27c0fe849f0232 0x562948015002e)))) (q (q (q (w 0x5e2b485570015 0x27e19983450f01 0xf92055cd3710b5 0xdaa0fecafb1892) (w 0x2d0c431849b0f7a 0xcec36287f3161a 0xf363448f6486d7 0x177c351825d1de5)) (q (w 0x24110425d8f22 0xf960048a328443 0x2d22212c00916a9 0x2418844298012) (w 0xd3e004834e8623 0x31e221dc0091835 0x241ac444b8012 0x11860048c8486b3))) (q (q (w 0x2a0a224c0090891 0x2421e44858012 0xa460048290887b 0x3c42243c0091bed) (w 0x2479544c58012 0x1406004856e899f 0x982295c0091aa5 0x2476e42618012)) (q (w 0x153600489e88a6f 0xe722b7c0090e85 0x243a2439d8012 0x168600490c48b37) (w 0x366a28ac0090a29 0x2462645b98012 0x17660048fd28b9b 0x2342064c0090191))))) (q (q (q (q (w 0x2484f45df8012 0x19260048b968c2f 0x1baa32dc0091091 0x242f8466f8012) (w 0xc9600483248be3 0x31a339c009141d 0x2433e40c78012 0x19f60048e868ceb)) (q (w 0xada182c0090609 0x2477442b78012 0x1a660048be88d13 0xc7a229c00908a5) (w 0x24453431f8012 0x2be00480ae8d53 0x3442368c00912c9 0x2454346d38012))) (q (q (w 0x1b7e00489608daf 0x30a375c0091c31 0x246c840c38012 0xd2e004834a8de3) (w 0xa0a2bac0090ae9 0x2473142838012 0x4e00480128e0b 0x32c2007c009001d)) (q (w 0x2416747098012 0xa060048280859f 0xe7a2c6c0090b19 0x24147439f8012) (w 0x188e0048622851f 0x19da22fc00908bd 0x5344e940098012 0x97612e816c829b)))) (q (q (q (w 0x30f233bc6ed12a1 0x361c0b689b50786 0x13c427987910d22 0x137479e84bf137e) (w 0x26d2385c6d701ee 0x159c13384d307f6 0x45461e884284cf 0x1c2c3488329179e)) (q (w 0x12fc07b8cbb09e6 0x19dc13384dd1e7a 0x12fc4df893912a2 0x99e26e898b1e7a) (w 0x137479e8a2d1c3d 0x35546f08df889a7 0x125c75b8e95022a 0x3dc2698d87136a))) (q (q (w 0x3cf413389d1068e 0x22a426e898b097e 0x99e69e89bf1272 0x2f4a24bc0d91315) (w 0x2f52269c4dd1e7a 0x183c269870b8832 0x13744c58f3d11aa 0x274a389c8a901b2)) (q (w 0x65448887159cf2 0x26a4454860f136a 0x1c4c24b89d10542 0x22a449c8267040e) (w 0x1d0e624836084cf 0x125c26e8f3d1519 0x99e4a888a904ce 0x13ec3a2cd3d1315))))))) (q (q (q (q (q (q (w 0x354001426784ce 0x27f4001c2a1019e 0xae456d87b30392 0x13740fe89d306fe) (w 0x5cc150833912e6 0x152438a41fd9152 0x274227dc173138a 0x125c45484fb03fa)) (q (w 0xa0fec8a904ce 0x2b4443181c90ef6 0xa8419c837f0fe6 0xc3c608824a8007) (w 0x168c2ca41c98a06 0x3d444e8800313a6 0x25cc00a84dd097e 0x26a428182671152))) (q (q (w 0x22a424b89bf03fa 0x12fc1208e948007 0x13dc68241fd89ba 0x22a47028b5306ee) (w 0x15ec71c804d187e 0x3cf475281fd13a2 0x1ae407e84bf09ba 0xc49c83ed0fc2)) (q (w 0x22a424b89a90e2a 0x24e41d08744809b 0x132001c04d0006 0x3642bf41fd840e) (w 0x2a4c3da82b913a6 0xce430789b51dfe 0x7f402689a91152 0x123426941fd84ce)))) (q (q (q (w 0x1f843078e3916a6 0x22a406c898b09fe 0x24e407e804d0d6a 0x81c001404d83fa) (w 0x125c1d0804c83fb 0x1c4c00142419272 0x22a428882408497 0xc2ff826703fa)) (q (w 0x24e2120c24b13a2 0x17c13b89b503ea 0x282c443860f0bc2 0x274c33085971e6e) (w 0x1340fe80030482 0xe45482670672 0x48c27c879102cd 0x17d2026c0f7098e))) (q (q (w 0x1a5407b8fbf1746 0xf941e741fd8d2e 0x3c42fa811a8483 0x290c72440f1822e) (w 0x2c9c4f1424b90f6 0x134443857b0942 0x3efc0fe85f500de 0x54001848f13a2)) (q (w 0xc3e2508bf684cf 0x1bc02688870af6 0xca47df81fd0bea 0x1efc13383770796) (w 0x274436284ff1316 0x274a0fec003091e 0x1efc07881fd059e 0x3c64a88003145a))))) (q (q (q (q (w 0x216c348869b0509 0xc143218c3d1976 0x7f61b1888b1632 0xb0404f81031181) (w 0x1e844ff87190dca 0xf343e3409f8f3a 0x36041f587ab05a6 0x40e250805f0dfa)) (q (w 0x40c6a28d031405 0x40e362805f0942 0x30ac133ccbb2219 0x40c443829b127e) (w 0xe0c3c28721106e 0x3d8404f83c506ee 0x7f44e886c5043a 0x7041508253136a))) (q (q (w 0x5408882f71272 0x262c00189c512e6 0x15d2142c0f709fe 0xca41af8b430af6) (w 0x5dc14d8e370796 0x1d6c41b8103110e 0xe0c3be87850e42 0x3d8404f83c506ee)) (q (w 0x7041508253043a 0x1b1409a89c512e6 0xb064a886d713a2 0xf2c4438329061d) (w 0x15ec65d8291051e 0xabc12e82b3056a 0xb0449c83930c26 0xa1436b89d10d8a)))) (q (q (q (w 0x25444df801501ee 0x13fc4c580f10006 0x25f43248a9a84bb 0x2f540f180710f22) (w 0x15a442d8cbb18fa 0x387c54281150aae 0x18fa0f1c4bf01ee 0x15ec65d8f1d08aa)) (q (w 0x20dc08181770992 0x1df43c287210eb6 0x27c1e283770706 0x2744362821d1ec2) (w 0x25cc00a80f703fa 0x26d40e08135138a 0xa840f1898b04a6 0x2a3449c80f1137e))) (q (q (w 0x27e4a8800304ba 0x3c65ae84c70d51 0xc4a8809f0299 0x40e1bf8544813f) (w 0xc1c6a885a90db1 0x1dec3e581031272 0xd5c2e18817101e 0x5426e803f1632)) (q (w 0x13fc4c5809f13a6 0x1342fa41038006 0x28944f1857b0db6 0x24e442b86b9048e) (w 0x274419d89d50fe6 0xc00a84dd0206 0x13fc4c589d3013e 0x32ec22a8d0c8207)))))) (q (q (q (q (q (w 0x88404a81670af6 0x131c079812306ba 0x25d41348271031a 0x18c03481f903ee) (w 0x2ab4089888700ae 0x1c64409887111ce 0x1e8c3bd86570cb2 0x7ac56b81630f42)) (q (w 0xb440e082a106fe 0x274c1d680f70006 0x53600a8973138a 0x5d44738d29102d) (w 0x24e20b1c05f04ee 0x221c001814d0212 0x2302084c01502c6 0x6f43c081f900b2))) (q (q (w 0xddc1bd83b30c4e 0x1f2c1c080410e06 0x1dd43998a250fce 0x218c42b885d0f7a) (w 0x92c49c80d301b6 0x1b144ea836b0fe6 0x221c08489d10676 0x13fc4c5810302c6)) (q (w 0x27144b9801509ba 0x26fc4e9809f0006 0x32ec09180a08083 0x15a449185f500ce) (w 0x3dc5428273022a 0x205a033c3ad0006 0x2c641ab85c3157a 0x24e44ea89d1007e)))) (q (q (q (w 0x1374033898b04e6 0x2d7201fc003002a 0x29c449c80f70d72 0xc76d84bf13a2) (w 0x1ae40784067937e 0x274407b89d51272 0x262c0b18109110e 0x274c020803f00ce)) (q (w 0x27c4df801509ba 0x3a7c28a885a807f 0x1063588afb1632 0x3cfc60985e711bd) (w 0xcec40b880d16be 0x2ca033c0db0542 0x183418a877900ca 0x2862d58a7f0502))) (q (q (w 0x239c03386db1271 0x1044e880a1110e 0x16ac53f804d0bea 0x271400a84dd01ee) (w 0xfc358809f0006 0x25d2020c4ff1316 0x12a033cd151c6e 0x221c03381eb074e)) (q (w 0x3dc2d5804d02c6 0x1ac41d68003002a 0x27c020804b807e 0x304c0c786408083) (w 0x4042fa8114809b 0xfc35880f70b56 0x26a404f804b0082 0x26d43219040807f))))) (q (q (q (q (w 0xc163803e8083 0x1512025c207007f 0x3dc133409f8f3a 0xfc0c28b3a8143) (w 0x54025898b1352 0xf9403e8daa8167 0x28642d80a1015e 0x36e4033834f1451)) (q (w 0x24fc257807f0222 0x3dc69c829b0142 0x2ce0598886815f 0xc01f84ff015e) (w 0x2a147528cd6815f 0x40635a8b53097e 0x36e405a834f1ad1 0x28426284af00fe))) (q (q (w 0x3dc69c829b191a 0xc05781010166 0xfa050c0f7007e 0x193c0e640af9676) (w 0x26a4025801509ba 0x402025c98b015e 0x22057c0f709fe 0x2bc0254009874e)) (q (w 0xfc00180a112a2 0x2a9c20c8c648097 0x12c01f800303ce 0x109414482408007) (w 0x12e0fd892a807f 0x28622480fb1d49 0x2a9c60f8f9312f9 0x2ce19c82b8815f)))) (q (q (q (w 0x12fc45b8eb71b39 0x2d607b81190a0a 0x252c24f82531f61 0x46405a89430c2a) (w 0x2d412f8924816b 0x4644aa81190a0a 0x3a9475b8010816b 0x1aac30a84bf0912)) (q (w 0x465a280f70a0a 0x26140ca8c59013d 0x1a0c57e409f935e 0x15ec20380fb82fa) (w 0x70415084f309ea 0x3a3435488808203 0x1c6441887b3049a 0xf143d089fd0202))) (q (q (w 0x27e26e837f013e 0x27c0b180f110f1 0xbbc28286ab0c2a 0x20a44168798813f) (w 0x24f44dc873d0c9e 0x27c4e189cd131e 0x127c05a86150c36 0x2702008c01101ee)) (q (w 0x82c008409f8a22 0x24ca008c5050d56 0x185405740b5813e 0x832080cb450a0a) (w 0x141425f88b71d6e 0x2682081c01101ee 0x97c30d892f04a6 0x260430a89a30a0a))))))))) (q (q (q (q (q (q (q (q (w 0x4044d6849f0206 0x40e73c80118022 0x20b43cc85771249 0x25247ec864f1052) (w 0x18544a5894d1286 0x3dc07841098232 0x26bc0c28883029b 0x40c30a86ab130a)) (q (w 0x58e282849f0c36 0x19545b68f5d192d 0x119c2b68f4f0576 0x2bec36785510016) (w 0x1854086861b0d56 0x3dc0788880837b 0x7364db833b174e 0x13bc203837702f9))) (q (q (w 0x7342ed85ab0cfe 0x4643558615037a 0x127c30d81030212 0x4260b185050022) (w 0x24c40c2814d10f1 0x127c30d86150d56 0x40c084804b0a0a 0x3d6c232881e8207)) (q (w 0x25244928fd90b2e 0x4264a589471286 0x53630a836d1345 0x2c4c0856d0305) (w 0x43457d8551001e 0x43630a85051cf2 0x185430d836d1341 0x361c1b6892e82c7)))) (q (q (q (w 0x43420f833b02c6 0x40c73c8109029a 0x4430d849f0aee 0xc08c85050c2a) (w 0x105c0b64003802a 0x494110401185c2 0x2243288474802b 0x95c04980148113)) (q (w 0x21dc6e9886712ea 0x15c200ac4a9012e 0xf2a049c441094a 0x198c00a4103869e) (w 0x4267bb910c802b 0x4366db89e10dd5 0x39d20a6c5d91471 0x3ddc30541638746))) (q (q (w 0x4320bec6b3074e 0x1abc4df410d8ad6 0xe6c1508c9319d6 0x266c2bd903f1272) (w 0x124421141838006 0x25c046418595c6 0xf745e884e4811b 0xcc43c787f91052)) (q (w 0x22a430789b51dfe 0x25cc39789bf03d2 0xc4cd8d13138a 0xc4cd85832106) (w 0xa840e08c14837b 0x1acc0648282839b 0x2cac0c1818a8193 0x32449c8b8b0f46))))) (q (q (q (q (w 0x6f44e99039137e 0x254400189d10cee 0xfc13e834e8193 0x1ac59f403f884a) (w 0x12045dd838c80d7 0x62c2748eab04a2 0x27dc51282eb1026 0x1504567885710c2)) (q (w 0x266c4e9858312e6 0x18ec00f41838006 0x278c43d8f1b0fae 0x27fc3e6886f0dc6) (w 0x62c3f887f51656 0x160c4e28973081a 0x77c36280031336 0x14f403588870942))) (q (q (w 0x13344e985290a5a 0x22a408980f51272 0x7e3df8a810306 0x215c4fb818b07b9) (w 0x2cfc00c801f0dca 0x266c2c189730226 0x2a044e986c50006 0xd7c4f7401f8f7e)) (q (w 0x130c5ca84d90292 0x14a4585406b8246 0x1bc44384a100d6 0x266c2c1801f0bea) (w 0x22a44e986c50006 0x7e3df8a810306 0x143c27e901d022d 0x2a044e9801f1316)))) (q (q (q (w 0x1efc2d880031336 0x6f63df82ce803f 0x3244a88a2d003d 0x78e1e18bea803f) (w 0x274a0f3c1cd1271 0x274a0fec5391652 0x82e2bd85831516 0x26d4386819519d1)) (q (w 0x183c330839b0d5e 0xa8467589bf0306 0xc4cd82f71272 0x1b8c22d813e841b) (w 0x4fe42b878f1016 0xe34223853d0439 0xbac46984e90902 0xe141c1813f13ee))) (q (q (w 0x90615086c5043e 0xff42368cb70d01 0x86c00b885b1ee6 0x91c2d3898a848f) (w 0x1c344da81950c6a 0x19841cd84870d5e 0x9044e98e5d0c1e 0x82c4b9820d1152)) (q (w 0x24e41508ceb137e 0x836001899b05ee 0x26fc2068e3503cd 0x15ec2c1820b13a6) (w 0x9020f3c0031336 0x3d449c82418e5e 0x266c4b989d30226 0x5c470e424d8006)))))) (q (q (q (q (q (w 0xa6c45488870a82 0x79c1268a8108a6 0x5c6001899b041a 0x221a126c29b0c49) (w 0x24e43e6824d116a 0x10340c581cd0fea 0x393a0e6c0031336 0x26fc129c40d1da2)) (q (w 0x1284148810303ba 0x6e40bc8887024a 0xe4c4d982e300ce 0x262c120893901ea) (w 0x274c0c181fd1152 0x79c0b8805712e6 0x5c6001899b041a 0x2a040e68487137d))) (q (q (w 0x7c10681e702e2 0x44a00fc9510192 0x1bb44e840c98bea 0x1bc035417192a2) (w 0x262c45481130bea 0x1ae29485390a82 0x12840bcc3f7110d 0x1b9443088130b76)) (q (w 0x2a044e985830d8a 0x1ac001899b0f7e 0x7c0718a2d02e2 0x3bfc4fc417192a2) (w 0x205c40587331fce 0x112a0c1c0031336 0x73614d8d5d15c2 0xa8420681c101f5)))) (q (q (q (w 0x1d0c254910881f7 0xa6c68981cd07ca 0x3f9c1f4819a839b 0x130c4df84d7081a) (w 0x4441aa805b0c1e 0x734031806900ae 0x160c0c18a5d110e 0x266c17b893913a6)) (q (w 0x344c0f488a90b62 0x177a0c1c00313a2 0x39744f08c491cde 0x5c407181831b6e) (w 0x2744689801f12a2 0x3f9c72741838006 0x66e250805f081a 0x1a3c42288691ba9))) (q (q (w 0x102426f83df0f4e 0x1e3c5128dd483cf 0x79c3d38eff108a 0xf920f3c2a10812) (w 0x18ec1f941e383c6 0x1f3443182050dc6 0x1e543998a25092a 0x1fbc4da8eff0f1e)) (q (w 0x24e44e2897303ce 0x1b14001899b0b06 0xe0c09f41e793a6 0xa847f380fb1ec2) (w 0x79a106c6c50b06 0x274c106852d0a7a 0xc4cd82f71272 0x2c3c10282588483))))) (q (q (q (q (w 0x215c3bd8733144a 0x904102c6e510c6 0x25cc4e985830d8a 0x24e407380e5138a) (w 0x906001899b05ee 0x397430782470791 0x33141a786690736 0x221c088893e848f)) (q (w 0x26fc45f819b0616 0xd3c737857b048e 0x86c18f885b198a 0x14e42a0898b1152) (w 0x266c17b89390a52 0x340c33842479cba 0x1c9c3748837087e 0x64c4ff8b4d0e2e))) (q (q (w 0x1994587882d1066 0x361c32a83db208e 0x82c2708711137e 0x25cc2bd857d0b02) (w 0xe6c07380e5138a 0x3bfa105c0031336 0xf244da86c3159a 0x1c9c7d342578c1e)) (q (w 0x1b9468e85bb0d8e 0x3f9c42b87711016 0x82c12b89bf0382 0x25cc120839b048e) (w 0x24e407380e5138a 0x5c4001899b05ee 0x60e0c18951003e 0x79a105caf30dfd)))) (q (q (q (w 0x14f4296820d05a2 0x266c4e986d713a2 0x160c36282050006 0x3944e2897313a6) (w 0x266c36b89d101ce 0x15ec0cd41e78006 0x221c19089bf02d2 0x10ec14d8291090e)) (q (w 0x38c0f38a810736 0x27420f3c0031336 0x94a102c95120ea 0x221c4df820d8942) (w 0x40c03381b903ba 0xe4c4d9831f05c6 0x262c454811300ae 0x160c29485390a82))) (q (q (w 0x79c49c820513a6 0x38c0b8818312a2 0x40e001899b003e 0x20fc11183190ef9) (w 0x197432d84bb0a2e 0x6e476889bf071a 0x39241bb849d05c6 0x278c6d982510f9e)) (q (w 0x215c4308a251026 0x81436281030dca 0x27144b989d30b06 0x24e4001899b01c6) (w 0x7c0b8818303ce 0x17c106410392a2 0xf24443857b137e 0x93434e81b90e1e))))))) (q (q (q (q (q (q (w 0x404466e86b3072a 0x266c0f389390206 0x7c07189510006 0x271a00fc18302e2) (w 0x40e1b085df07ca 0x1f3c560849d1e35 0x1fe440b887111a6 0x26fc30789b50662)) (q (w 0x160c4e289730e5e 0x13f44c581e91152 0x5c6001899b13a6 0xddc30780fb137d) (w 0x266c0e68d5d06aa 0x26d20c1c9d30006 0x26fc40b860f0662 0x60c443819b14ba))) (q (q (w 0x312423b817101c6 0x22a41a181030a52 0x7c19489c503d2 0x24e427e898b0b06) (w 0x274c2d88a2d05ee 0x40e4a880031336 0x2140b8cb3f0ae9 0x11dc2d78e8310b6)) (q (w 0x27144b983771e36 0x10c20c1c14f13a6 0x174204849b0046 0x6ec5c087cb14ee) (w 0x278c57e80e510d6 0x14b429e8183043e 0x160c4e289730a52 0xd1419986c50542)))) (q (q (q (w 0xca41a388a9094e 0x274c2d884fd1316 0x3752011c0031336 0x203c51287cb17ae) (w 0x17c25087cf1016 0x36c20c1c5830e5e 0x60c0bb8c75088e 0x1e1c3c288470ebe)) (q (w 0x2714397821f070a 0x5de4e986c50b06 0x66c3e78a431ba9 0x8820c1c5830942) (w 0x78c03e80631b3e 0x6402d8183110e 0x1e1c3c288470e46 0x24e42d889c512e6))) (q (q (w 0x7364e9899b05ee 0x776524879f1d9d 0x16bc74183e50ae9 0x52c09281cd08ee) (w 0x129c2d88b95029e 0xbdc49c84fd1316 0x1c8c00c89d31336 0x7364b989c50f0a)) (q (w 0x25c0a083e502c9 0x221c14d8d3700fa 0x73400b84770306 0x39c0ee8787108e) (w 0x8c0bb80e301ca 0xd1c19983451152 0x262c08189d10d8a 0x28b417b893909fa))))) (q (q (q (q (w 0x7c1948951138a 0x40e001899b13a6 0x1f3c294815300d5 0xd1c45484a706ae) (w 0x278c43788131316 0x25443df83cb06ee 0x160c081801f0652 0x274c27e867713a2)) (q (w 0x1cc2035c0031336 0x1ac49c87bf0726 0x1ae00f832912a2 0x221c74184770305) (w 0x2e5418f80670a6e 0x50636b89d10d8a 0xa6c69b807d0a6d 0x5c23b8183110e))) (q (q (w 0x1e1c07188470282 0x8c0ee88a902ee 0x1b141a38333068a 0x13f44c586d713a2) (w 0x7c1948951138a 0x40c001899b13a6 0x1ca4148402380d6 0x3d417183cb0536)) (q (w 0x8141a388a90726 0x254408180231272 0x11c2011c01f0652 0xc4e88d131cba) (w 0x8c00f832912a2 0x1b4c2f7854c80d7 0x26fa081c57b0736 0x231424388870336)))) (q (q (q (w 0x19bc49c8103198a 0x1ac1a388a9037a 0x2544001899b0046 0x2ca00fc01f0652) (w 0x3e92011c17314b2 0x1bbc24e80d50d96 0xce405980231a8e 0x3941bf858302e6)) (q (w 0xed2011cd7901ce 0x1012035c175166a 0x1dc26084d9067e 0x8a4037822f0c1a) (w 0x160c03588870c2e 0x2744689856b06fe 0x25cc4e280231152 0x274c00f80031336))) (q (q (w 0x1cb41378b7280d7 0x1ef43bd8fcb077e 0x5d41da88171016 0x129c2fa860d110e) (w 0xca419b832b172a 0x39c1bf858300d6 0x2744689856b1af2 0x25cc4e280231152)) (q (w 0x274c00f80031336 0x2ce307835480d7 0x13b41da41038226 0x7ac4df8103110e) (w 0x35e4071806b1c76 0xb444cd8583075a 0x344c4e9801f06fe 0xc4a035c00313a2)))))) (q (q (q (q (q (w 0x35e4161810381ce 0x381443885730e66 0xdfc035833b1dae 0x274c2c1801f0542) (w 0x25aa035c0031336 0x5e20a0c5831f9e 0x3f2c0a9c80b076a 0xb8a0b2c9d30b06)) (q (w 0x54c07a82fb1b12 0x81c4df816506ee 0x274c2c1801f01ea 0x24e417d80031336) (w 0x26cc064415380d6 0x2be20b2c2fb01ea 0x25e20bbc05f0942 0x29a439281931a82))) (q (q (w 0x70c34684bd01d2 0x3b440c589d70307 0x1ac2c189c513ee 0xce40a0837b02e6) (w 0x7c001899b02a6 0x2abc21f418b93a6 0x202c1868fdd195e 0x2f120dec1730f66)) (q (w 0x3a20e6c3b514ae 0x2c54272840f019e 0x1e343a5883f202a 0x3f746808caf155e) (w 0x28944fb81730b06 0x3a4c4da40cf837a 0xf42718b930966 0xf74818840f00b2)))) (q (q (q (w 0x31244fb87750032 0x3d44b583771856 0x1ef41e082691272 0x6f40c580cf102e) (w 0x221c4b989c500d6 0x262c0a98339039a 0x5cc22689d101b2 0x266c4e98583003e)) (q (w 0x784814403d8006 0x34941cc89b483bb 0xbb409781b901aa 0x130c15a80cd09b2) (w 0xf40ee805b0176 0x27444c58c2b1892 0x26fc35b80d9089a 0xf04134837b0eea))) (q (q (w 0x25ac1bb818502e6 0x62c06788170f7a 0x3d44b989c5037a 0x734443806b1272) (w 0x266c2c181530672 0xc2d889d3003e 0x26fc0e688870166 0x262c4e881bd0316)) (q (w 0x5cc19c80d9089a 0x274c2c189c512e6 0x7c0a980031336 0x6146b384e2807b) (w 0x2ce51289f7080e 0x17c2067c0690ca5 0x5442d418b8ad6 0x35bc00b4015927e))))) (q (q (q (q (w 0x5414988e503c3 0x62c4e889e306ee 0x77402d8077198e 0x221c45489b3019e) (w 0x24e407a80b3144a 0xf40a981cd00d6 0x274c00f83ad0b06 0x56001899b0b62)) (q (w 0x7f412d840f17bd 0x266c035898b0aa6 0x2ce00f89d30006 0x2394149893f0155) (w 0x6140ee40ab998e 0x1dc03e8975073a 0x27443f985290156 0x540c580cf10ae))) (q (q (w 0x221c45480b31366 0x160c2d88153039a 0xf41d680031336 0x24e400f89d301ea) (w 0xe8c80d401580d6 0x6162b586168167 0x7c1d681e10155 0x88404890028157)) (q (w 0x1dc03e8975073a 0x33c05981850156 0x103412d898b1366 0x221c07a8015137e) (w 0x24e44e98583039a 0x16c4001899b00d6 0xf4454801f02a6 0xed413b80a8802b)))) (q (q (q (w 0x1cc02f84a102ea 0x160c2f8814f110e 0x54c035893913a6 0x344c2b5899b0652) (w 0x7c00a833b13a2 0x2a601e88a90006 0x2b82059c17502ed 0x61406786990746)) (q (w 0x3d45ca814b024a 0x2cc4438d130ad6 0xcec4e880a9137e 0xf445480150652) (w 0x160c00f85b102a6 0x24e4001899b13a6 0xc84559401580d6 0x1a5474b822110b6))) (q (q (w 0x28e433e84cf1132 0xf67378db70d9e 0x239c74b8b87102d 0x1ae01e85291892) (w 0x7c19c8173002a 0x35446f40a98af6 0x1ef460980751e16 0x205c40686c914ee)) (q (w 0x239c586827504de 0x2a44e885410eaa 0xce40b989c512e6 0x16042be801f1272) (w 0x1d625080031336 0x34ca054c0810171 0x12a404b8153847a 0x36dc01e8c490de2)))))))) (q (q (q (q (q (q (w 0x15ec09a80150532 0x3644c58075110e 0x61603d81d882ef 0x126412186371401) (w 0x61e0c38079034a 0x216c04a81310441 0x4c654d816d02d2 0x4f20c5c4a9200d)) (q (w 0x126403985c3146e 0x4740a88dd30162 0x54634b84608163 0x2c461d8221064e) (w 0x4c40c5885b0daa 0x4d40c281870cea 0xa644e8854100de 0x4f43ac83ba8163))) (q (q (w 0x59c0398377023a 0x196048806502da 0x88442d808103b1 0x5a404a812d025e) (w 0x1ce0378a9b02da 0x27b47da8dc11f3d 0x1ed406a871d1526 0xeec111868301ce)) (q (w 0xddc33a8a0d1d76 0x19402d80bb00e6 0x150414c80b1167e 0x221c0bb89d105e6) (w 0x27144b9857b00ea 0x5cc09a8015075a 0x3644c582a10672 0xc4cd801f1272)))) (q (q (q (w 0x312411f8b3680cb 0x36dc4f0803d0a52 0x1ccc5278f9e80e7 0x39407382d5044a) (w 0x2cdc09b83ab102e 0x27442a08c291c3a 0x27144b9806500e6 0xa8419c8173002a)) (q (w 0x7c49c80d91316 0x54a032c0031336 0x1bc425480970526 0x1ac01e88871892) (w 0x236a01ec98b1b6e 0x34843618b0d043a 0x27944df837706fa 0x27144b98ceb0f5a))) (q (q (w 0x5cc001899b002a 0x150400f82a10672 0x35467d406b93a2 0x4bc42d84551f6a) (w 0x2a6c0b48113019e 0x266c2bd89c512e6 0x132a03ac0e30006 0x2aec11186c90326)) (q (w 0xddc33a8a0d1682 0x221c03580e500ea 0xf44e88541174e 0x25cc2bd857d0b02) (w 0x5cc09a8015138a 0x24e406c82a10672 0x1940f580031336 0x5ea035c01f075a))))) (q (q (q (q (w 0x205c072837d0326 0x387459b83ab0d92 0x27442a08ec91852 0x262c032806b00e6) (w 0x544e2893901b2 0xce40b980031336 0xbec71a4065803e 0x262c1fe803280d7)) (q (w 0x15ec4f083d5010e 0x1b40d289bf00d6 0x156c1cf81b903ae 0x1ae07a82fb149a) (w 0x1a2410b811f0265 0xe9c07a8169000e 0x183c0db8242800f 0x216c00880810c9a))) (q (q (w 0x294478282210d32 0x16c15a812d025e 0x5a404a8091000e 0x2e9c4438d1702da) (w 0xf44e882f30a82 0xe9c0b98135075a 0x19403580d901ea 0x266c00f80150672)) (q (w 0x9c410940078006 0x2cdc09b86c90492 0x1cc4e885411d92 0x3644c580070af6) (w 0x271403282d100d6 0xc4cd80150df6 0x1e00f833902e6 0x5cc2a08a6d14a9)))) (q (q (q (w 0xf60348b3e8023 0x344a032cf3b0236 0x33941e04073821a 0x203ac33b1e16) (w 0x33ec06f84bd1e92 0x27dc5498b0f0042 0x1d43d987b513fa 0x3ed43d387410ed6)) (q (w 0x62c0857d0676 0x8619d853d0461 0x408a03ac06f0c19 0x27dc58788b313e6) (w 0x170440b880b0e66 0x8403a88870002 0x25cc266821b06ae 0x1c4548015138a))) (q (q (w 0x7c001899b0676 0x7c2f381c48003 0x23047da831c8043 0x1fc4406908518e2) (w 0x44c584b50042 0xc4cd89c512e6 0x64c0948fb48003 0x2e9c4bc853d031e)) (q (w 0x15f419d82a104ee 0xc4c4e440818b02 0x2a4c6608665161e 0x3eac3d987b513fa) (w 0x5c2043c33b0542 0x19e45de887706ee 0x216c40b84a9012e 0x221c3d3845518e2)))))) (q (w 0x15ec2be85810102 0x1334043821b12e6 0x22a403989d10002 0x7c0038939002a) (w 0x2064e280031336 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,74958012939004840201486368),(1,1761333),(2,9408956473662612619316),(3,136345951838237),(4,1148539963052368017),(5,14631420108),(6,1531277205459083332),(7,140204712927447),(8,37782510954693659789369373),(9,1148513573027610664),(10,139654620520501),(11,121510330744989),(13,315289360063053829),(15,136345951928373),(16,126039666842888936840667176),(17,2576128492271751800856475702042653),(19,1139536065151549495),(21,4685968447310448222246),(27,9298167925025503092800),(28,16979255381),(29,12101424437710540734482),(30,136349576470665),(31,106115221397544),(32,9335169514413761994852),(33,138555177050236),(34,855785096552194183),(35,100609676443681),(37,136903425425462),(38,69293392386899705629063422469372026921),(39,1026901535856230416),(40,1035949973911953598),(41,824250550828695592),(42,1148554259388358860),(45,9798992004),(50,74961665930347212195692689),(51,1116993872725164177),(53,77078171409705233786830888),(54,9195003944),(55,9731907624),(56,648593671881523241),(57,1148557009845141661),(58,119857304707112),(64,74961259948790873971925024),(67,549917076281821541211080745065209619808284),(68,69219120677191388044304541),(69,1581108),(70,62871780490827328461537412),(73,136354543141071),(77,9408852909568586104989),(79,623991297720391897348741439529),(80,74356907868128919269032068),(81,314468809722822688579541983285),(82,8117387133884368863248),(84,7674768869355418689672),(85,5111781302760799320668126552268853),(86,4095636594410358407207),(87,1035951623984840919),(89,31133418946813198992744465),(90,623991299749646355789112582185),(95,1117012568382734481),(97,9408776312635759067188),(98,1270064574820999191),(99,69823915677937673894011027),(100,101165137281064),(101,116010960257179),(103,136349240926345),(110,234202574994063364),(117,10256777044790457065478),(118,1237124),(120,9076834030941080043665),(121,945858736622321811),(124,12282159236),(125,314467903286721399639155056681),(127,463926292795531286),(128,16711950551),(129,3210111801433214124055),(130,123709353992325),(131,1040450275608510599),(132,74961702850852557855891606),(133,959349742952816692),(134,1148557009845133469),(140,2040001),(144,1753174),(152,74961592089314525004873873),(155,29319919527907518755242016),(156,15033172055),(159,560806112347834887523251261998315533090857),(160,314467903397401865731149627421),(162,1139511872741154868),(166,1148557007965839517),(168,1148539963522310316),(170,631424986422656504711611605132),(171,8302021240249377857686),(174,12282265652),(176,314474552710833743065242067006),(177,1013423727894192278),(178,117110270566440),(181,631424381922875744841203294249),(188,1116993872724295696),(190,1148541614937268381),(191,1139534415481471191),(192,10921301236433614585892),(193,9683596954127011907639249467161851455309607075863),(196,4612140935321771155488),(204,4612235513113841410093),(205,31133418946813198321655825),(206,10773132750418941878276),(207,103915459944500),(208,10773348927599370608644),(209,1022615549772223291440935460919),(211,90718635196456),(212,125905154768936),(213,95118829854772),(214,125905692565556),(216,125905155432500),(217,16711622708),(218,1026915284114505769),(222,68457817911415439206346920080005472285),(223,959353042360229940),(226,16643817512),(228,139104865755351),(229,727939573106564261282660540422),(230,3579091724402780610577),(231,100617059360808),(232,1139532215585316948),(233,314468810017979611403778146310),(234,1035927981531652137),(237,101167016476724),(239,16643833896),(242,1035923583015108649),(245,9150449853405432553513),(246,138552828133500),(250,30527590802285351592599560),(253,136903426236500),(255,2576175538225075449395465035399212),(256,1107986123714535464),(257,38387195256937462955900969),(259,1892392),(260,8458388794210214603646486222479445),(261,38387896273766103323918406),(264,7707625164623922361790234163109941),(268,31132127499068961018159112),(269,140202431127709),(271,38388006882169101574660118),(272,12483674284),(275,3984960646211910934569),(281,117653516058676),(282,9298167936027263213632),(283,140202162667718),(285,5111704550177276009940930406744200),(293,4686022490508124454991),(298,103366039732276),(303,16711876791),(304,999920074092658838),(305,846777893941313576),(306,140202632142998),(310,14610298719827592028177),(316,31132791649410708484202504),(317,32038895664264827462058000),(319,9298194957618987671645),(325,1139540462862303411),(326,8458074319959292453412463599534124),(328,12953534641),(330,122055858176063),(331,1144051209650290742),(332,11879456808),(334,3800484190580992426020),(341,262462330902642123870004674578),(342,12282388532),(344,12013690932),(347,16510279732),(348,96718751479049958212427805),(350,139104865755350),(351,136905708281908),(354,103916265316404),(356,103366442500148),(357,12416639028),(358,1148548762098712766),(361,3394583760616229994504),(367,3800421137435886804999),(369,855785096552431766),(370,1117018605360586791),(372,1031425482018947112),(376,1139511322648936488),(378,139100905775156),(380,923344037020311688),(381,12416639016),(382,614065412278549587094468706369),(384,2924897),(385,15034138720),(388,1107986675685048372),(392,103915527053364),(394,9408839363030877872269),(395,12654930343813439741990),(397,126035017979635242799349786),(398,12986944728738264948768),(399,120959232516253),(401,8620633219990898017962821345943560),(402,1013423725679353992),(410,1117016417613045964),(415,1876008),(420,564555669794773925729354981404),(421,89467299877542882714132488),(422,17114259508),(424,1117010915222429736),(425,101167016550452),(426,9335079439119793856599),(427,9150566931596877373480),(428,139100905914420),(429,1878068120661958733),(434,15090913876957219799058),(435,1031425481684066356),(436,118208037281844),(438,140203169423575),(439,936850986806395013),(440,4021840609816753848364),(441,828760196360183869),(442,4685936918815461326880),(448,14093884498193162969135),(451,38085074315869460290191404),(452,4686022490508392587311),(453,309516143387834308216547090473),(454,33551455035463848864268334),(455,32946918338680239438708780),(456,32039855016569794759639046),(459,1031422182813835316),(462,12819292332),(466,16710942784),(469,309514329740872973494287368224),(471,31133566489228495978668073),(472,4685864854624353656887),(474,1585320401457127441),(475,8458027275819689715325074676006918),(478,136354543165644),(489,9408839363030676545588),(490,31133418946813200335077414),(491,140204444418100),(492,1117016417143218380),(493,765084727010671615886188011561),(496,309517049787042104611669819408),(497,1873534831133229063),(499,136905774383158),(504,115464222261430136812830767),(506,14905446628856175190060),(507,101165137272872),(508,446468079699696563647250194224706793029698),(511,1031444175261311109),(512,125908511531141),(513,15237506057473788207159),(514,125358017388676),(517,12581242458804897357860),(522,140204712501300),(525,77077064573568603063885876),(528,126458200178887),(532,140204578291884),(533,103371644043195082955210774),(534,3948067158065498464297),(538,6652892820490043647825519931891730),(539,1013427026495840296),(540,80273543823400),(542,828760199649271860),(543,15053020595190753755202),(545,12617965620),(546,3992279861939812085493766346155898412651298882),(547,4095636594410358423596),(551,120956816408637),(552,3992279861773719438201525316281534625240629252),(553,12953518237),(555,314474552489432276285918814263),(556,1540278906820091926),(557,114860939934234693262360653),(558,1711436586065436741),(559,1148557008570081332),(561,126034501605920164077404172),(564,1491011),(565,135252212367412),(572,100614239846440),(573,1148544363783618662),(575,1148555360443285681),(577,4259615214474626482376950595803867541219426348),(578,140204712845364),(581,38387896273771049649627177),(585,38387453520386983515840553),(587,136353669357597),(591,2039848),(593,14227914836),(598,140203706269875),(613,2150098843603716459575852614696964),(627,631423777755140872549398274111),(629,136903694917684),(632,999917878962077846),(638,572010484829167671),(640,1148515222295814196),(652,38387896273750158727315488),(653,945840594210676788),(654,959351393092788276),(656,15089999660526313381934),(657,123709756735701),(658,122060287959175),(659,1032507282617142320124358205481),(661,9335115471767049961629),(663,309517049787010576661472133124),(664,972894627365814312),(665,8302025743848468627606),(666,1000349247404609903721594560550),(676,314474552821352054828417941533),(677,125351036977204),(679,15101313237),(681,8322211925),(682,1139532216055480524),(684,9408758316381741752465),(688,1148541614467506228),(690,136903694516276),(695,1148557008100360244),(698,8191210147224778621060),(700,3456759802611396243640586916833859183545827332),(709,4784072012326309678803620862327078259894829060),(710,74962182529262065777508538),(711,1711436583985127484),(712,140203236532443),(717,1148513574035103796),(720,8191178623127905345686),(732,139102986289309),(734,1477236209624916038),(739,16912449588),(740,123709689569484),(742,8191178622027387027601),(750,123708950937735),(754,1013432526202118348),(755,126035128835760413234176053),(756,959367336481046660),(758,2398355975301677449233),(762,9799016488),(763,101165137281169),(764,4612122919274396745760),(765,8744788131264694026292),(768,1135034113918247005),(769,1724939137335443543),(770,8043708254428163350664),(772,123709958078680),(776,118209849204871),(779,1139531663682019473),(780,123709958062225),(782,126038966321514534566322261),(783,8117414167029220417588),(784,118761685393541),(785,1148538312039997492),(791,37783433323425292444385340),(792,100059853537332),(793,4612235513112969232461),(794,11363649245956354228265),(798,4575283477618826264620),(799,1639370194458083372),(800,1032552009625728512242911510572),(803,7707625171273383336068569576620076),(807,15385039471619370033193),(815,1648386740299874350),(818,11363757329598632009769),(821,1022632168001088806074351689766),(822,37783433282878050243330084),(823,12953510045),(825,1040453574210543748),(826,17114325164),(829,3210102794234831904775),(830,1148557009710989532),(839,1878068121400131634),(841,1477234009796354118),(844,12483698833),(847,74357719596926305678991495),(850,14430150861),(861,4686036005155699957847),(862,1724914395572043824),(863,125906363392052),(864,107603732989098573951705156),(870,15385156547615750807578),(872,990910679572594820),(879,123709353820317),(883,14020088505352482938909),(887,11843381705806361255968),(888,17114456236),(889,1139540460714623028),(890,1603340847884836949),(892,139100503121972),(896,119860794851473),(898,1148557006959206557),(900,869299193499730077),(901,127008090284239),(909,1769950938648330244),(910,1787965337157812228),(911,1860020734655873062),(912,1751958533056086060),(913,1823994134176776196),(914,3318039),(917,15385147558010427047996),(921,3547445),(922,136903425556564),(924,76774980764688875527520398),(925,3481873),(927,31133566489226846711226409),(928,3252501),(931,3186967),(935,139104060145843),(939,3350811),(947,58035486826498557083877428),(951,262470492369517728868474404903),(954,3547433),(955,14430150840),(957,3547447),(959,124826092160020613624643610),(960,1783483730447679532),(962,1819512527466643500),(965,118761551708325),(968,15436669071),(973,2150158273491163044391432973639684),(979,14942340130748496445506),(981,1477234008655208465),(983,19647332181198188725927944),(990,3547457),(997,3449161),(998,3481929),(1002,224307217989731),(1003,14610298737421724516418),(1004,103366442246196),(1007,13135613073080762146893),(1010,4612122917624860950560),(1011,3449173),(1013,32644723786275777512120361),(1015,16644874342),(1017,1711437685778513980),(1025,1139511871801630772),(1033,3514721),(1038,1139527816062410804),(1040,15385071001765033975876),(1042,3481957),(1047,115759333264102050753159255),(1048,3481959),(1061,1860053722890649650),(1063,15385039458423552778281),(1064,1139534415280120018),(1068,1139511871331786804),(1069,136354073264332),(1074,3137857),(1075,136351724003460),(1082,1148554259790749748),(1083,936843840786145422),(1096,1585320401457242144),(1099,11437553318590417354774),(1113,1540282755446136851),(1117,122060555919507),(1119,136354878750761),(1120,1787975785739886598),(1123,135802035404852),(1127,126457864577158),(1130,139102919524565),(1134,63145470000283397004500115044417675293),(1137,973058653721318497156032217154),(1138,76170444067899767201562677),(1139,1585320401322909713),(1140,123709353918621),(1145,49183504813245866964854251157456994308),(1152,1531292599561445461),(1156,63145470000283397004486604245535563805),(1158,116010758881332),(1161,15975128093302922223652),(1162,140202833805519),(1165,12618969110134265290759),(1166,1540300898462031959),(1169,74961370674338045438861365),(1183,923334691171475592),(1196,1013431976714764495),(1204,1032497607963850357529677168692),(1205,11806353092076257116189),(1207,15101288661),(1210,136349240836228),(1213,67),(1214,1035947775090065607),(1235,115461003124883),(1241,117110270566547),(1253,2535563670948496279326200072478766),(1259,1540287703718486098),(1260,12618036870511105556559),(1261,9298154414233064145051),(1264,140204377366732),(1265,1720444885033271358),(1270,3416421),(1272,102815344336948),(1275,3383639),(1277,3800452665382459850760),(1278,3383607),(1279,3416445),(1286,4612235510912603635741),(1289,1116968033194614833),(1292,138003475005653),(1293,1139540462862532821),(1294,10920963413135516311560),(1296,9408839395470833500310),(1297,15237474529526476628009),(1298,3383679),(1300,103364630306956),(1302,12415664168),(1304,1139547607807819828),(1306,1139528367697477686),(1309,136354543141080),(1310,38388006873149807222194205),(1311,29319919527919614859411478),(1315,12415565864),(1321,3416405),(1323,2892097),(1325,250083535267882063511752671273),(1330,14093884496543291547703),(1332,243207025469734916),(1339,262470492037476332793191841836),(1342,14362132566),(1343,1148539963320803478),(1346,14765711573),(1348,3449175),(1358,1026939476591665284),(1359,21103644603738430964414112925221240876),(1361,3514709),(1363,15101255878),(1364,3383655),(1366,1720444883154198590),(1372,140202833805520),(1373,37781330218940160975093792),(1384,314474552304843223513463930918),(1385,136901613240372),(1387,11437553318590417354790),(1389,38385793119740276106379296),(1397,311994441502525245713119985710),(1399,123709488275613),(1402,2892105),(1403,3579082725450534092808),(1406,38387896201690914952200230),(1410,3449129),(1411,117112082825309),(1414,37783433305410893599178784),(1415,1387141674270367780),(1416,37782916814576383022219300),(1418,12618144956902162448454),(1420,139102919516317),(1423,38387896215219308503482400),(1424,76774980764688875326193806),(1425,2695479),(1429,3514711),(1435,29319919527907518889558048),(1436,1531274456545656883),(1437,16644890724),(1438,1540282755446382662),(1439,16644235396),(1445,28412966863738020437475350),(1446,3514697),(1451,1531279404817883218),(1453,999903583431532694),(1461,15385147566807593812028),(1464,3984951637364395507720),(1470,1531277205324841037),(1473,1148553160883396798),(1478,118761551708253),(1480,38388006873149807557795872),(1482,120958896808083),(1484,126035128835757662777286697),(1485,29319919505397767626555414),(1486,71947000835518941093781409164471451652),(1487,1031445275444158597),(1489,945853788819996819),(1490,1148553160883421371),(1491,3579082717203525869585),(1492,29319845686888028522807328),(1493,309521885785499986357414895657),(1494,9150593984538441351351),(1495,1013430876732792965),(1506,11806353092076122742801),(1508,1032508491654038715962998825001),(1510,37782916814591228576940092),(1515,1477234009930588168),(1519,382835658697400326),(1520,554002134573219925),(1522,114360954527880),(1526,1000349247404609903721661693974),(1536,31133455808773400576704534),(1539,7084369465202650300469),(1542,31133049957874784706830358),(1547,123709554417745),(1550,123709958062287),(1553,1013431976647655581),(1559,614087475174631445589416927273),(1561,1040432681274720431),(1563,9371513496330056687701),(1568,1035945576267300947),(1570,38388006841624609830600733),(1571,140204511650014),(1573,1035913683047981109),(1575,1135012671898640540),(1578,125358822826131),(1580,1878056576125411364),(1584,139649050722388),(1586,1117016417478754461),(1587,1013406682913538184),(1589,1612345298226176038),(1590,14905446628856040898589),(1592,1585335794821341216),(1593,1878056575655616589),(1594,436896997912608790),(1595,123709823844447),(1597,32039855025580842439712786),(1598,972894631594369157),(1600,14497022135),(1601,1720444885033402430),(1606,118757323317381),(1608,14430150852),(1609,1148557009710989502),(1618,1139547610023633080),(1619,38388006895683750760792096),(1620,4685909893919564873760),(1621,1396163717401862163),(1623,12987079838376621506589),(1627,125358352932996),(1628,13208332681418425950249),(1629,136354408882380),(1632,11437373169107428777991),(1635,120410818715788),(1636,11437553328486693134374),(1637,8412706206641659805853),(1638,4686035998006323953693),(1639,38387453493361539474243616),(1640,1711436584052072507),(1641,13208332683068834242601),(1644,136353871487108),(1648,37480722203628425615786028),(1653,3800421122591674408982),(1658,1612345298024325127),(1659,1013428677709635731),(1660,123709555384525),(1661,14647106643980540108804),(1663,101167351865477),(1669,210015244607582),(1670,519972560299795235629690440237428496515116),(1673,139104865665236),(1674,12349218951),(1675,1148531717184864401),(1678,162730472685573),(1681,1333101226581327889),(1682,1031444175731146949),(1685,120956816351372),(1691,113811265822860),(1696,14905446628855839596585),(1699,38387896201692564689485856),(1704,1139547059999326365),(1706,9150557956290641444996),(1707,31133566412661804285370376),(1711,16711868468),(1712,11806479192864413949969),(1714,7674777876554807648392),(1717,1026939476592181380),(1718,17114456239),(1719,113809185407112),(1723,38388006895682650913603616),(1724,38386973832963681350492182),(1728,122408425186410819356295234),(1730,4685896367176019271718),(1731,3800484175735572308009),(1735,1535794549719973938),(1738,8523395679932775022742),(1744,123709823844559),(1750,1589797059492626440),(1754,990904630581108881),(1755,140204712829133),(1756,114360954527884),(1759,12987985061900917964832),(1760,1603350193599430733),(1761,130307430326404),(1763,71334740861516989099909253),(1764,11437445232199360462895),(1766,1108004270018969747),(1767,7261414630130764430353781572075586),(1769,936845489248256133),(1772,14020088513050138124341),(1778,999919526551462038),(1780,1031441426817859781),(1782,1139534415280120004),(1783,1603336999258103813),(1785,1031448024223228109),(1803,26296571794562482897608708),(1805,14497022087),(1806,309514329740872988338164072470),(1807,14497276088),(1810,120960977641668),(1812,140204713124047),(1814,3800484194429753286741),(1821,38387195238940657437827113),(1825,114358941220999),(1826,99143944944950097314693188),(1832,6896281736338326593711902633803780),(1835,16710942820),(1836,6896281736338511092681136326983686),(1838,17114456257),(1839,1603336999258464292),(1842,12581143367518601535526),(1845,12986944728738600329245),(1846,2695489),(1847,17114579119),(1849,123709958094993),(1850,1013423728363954326),(1852,17114521813),(1853,140202833731774),(1857,9150575965740274655389),(1858,3579082718850914066440),(1862,96718751479049957876768785),(1864,1000352269719158940293994381341),(1868,9335178530960543547549),(1869,10957820880733260390441),(1871,140204713099439),(1874,9076770979996205965462),(1885,19647332235249081641074710),(1887,14093884498192558989367),(1890,16980386005),(1892,4612235510914549817373),(1896,1860043277261791270),(1899,115457101809195093984813111),(1901,139102651064477),(1904,1013431976714764493),(1905,3800421137435417001991),(1909,140204712960188),(1911,14942159966419147702278),(1912,1441256895997812796),(1915,140204712960220),(1916,990910679572619397),(1917,16711852215),(1919,11363649245956488470569),(1922,1148518522240155798),(1924,1148554259522584733),(1930,1013422626637562001),(1934,38388006945224996063715360),(1935,38388006954232195318456352),(1936,1842018981268332550),(1940,93702007797182400056147986),(1942,1315079681447624741),(1944,15975344272682642743337),(1946,1121513418089037878),(1947,140202833797265),(1950,14564368470),(1951,15385147558008279416877),(1953,114859759342613973703311405),(1956,1540287703248683030),(1957,828762948495523990),(1958,1013406682913554568),(1960,139103322169557),(1962,15237573608719084118071),(1964,1117016417478811854),(1972,123709353541768),(1973,8781663611061588770958),(1974,16711950519),(1977,138003474981060),(1978,1026944424730042468),(1979,123709957972125),(1980,1139536064413335652),(1983,15385147574503101579341),(1986,732948758531360015135107252228),(1990,14020088513049064382509),(1995,72240364842119498454966313),(1996,136903760986196),(1998,262470492295739762522475372550),(2000,1148557009912447198),(2005,1000352269719158943043713048608),(2006,1477234009930588228),(2007,1148538314254688406),(2010,119687567288493311217205314),(2011,118780872923779590154469442),(2017,10920927384338698674184),(2021,15237582618667923464254),(2027,3800484193329906098217),(2028,13134545706773861802025),(2029,936860884424425617),(2030,1585320400316006429),(2031,14496702599),(2032,7711153400711058325512),(2033,1612356293946564646),(2035,15237474527328594223145),(2039,11806488200064071442464),(2043,11806208965891655467037),(2044,140202833838225),(2048,14093884496544365289527),(2053,2150158270771006118239627001348102),(2065,378322711543431174),(2066,139654687866980),(2067,38386863053417298511839264),(2068,7305658333200229924999),(2071,119688268305299409180672066),(2074,14020088496555383365692),(2083,13208364209364596613161),(2085,172881056756032506483387056553678235385860),(2089,124825649622825273462874167),(2094,1878056576125411410),(2096,63473212966837899587181743815665393708),(2099,14497021975),(2110,140202833543351),(2114,1540278906819895303),(2125,140202833838296),(2131,855780146803818641),(2143,15385048483766427336781),(2147,1117016417277452492),(2156,140204444147890),(2162,1148555360577765478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38c03f8d2b00cd 0x11dc63a885b002e 0x387408183aa8163 0x221c05887a70a7a) (w 0x21c04081cd0bf2 0x27144b984cd0436 0x274400081eb0676 0x266c00388a900e6)) (q (w 0xeb449c8003002a 0xf408b4081803e 0x14e45d388870236 0x7ac040898b0a1e) (w 0x1cc4e8833b0002 0x22a42d88015075a 0x7c49c8003000e 0x3d243b681ca8003))) (q (q (w 0x38c39182d905b6 0x1e743f88923210a 0x154c06d802101a6 0x86c4c5850f096a) (w 0x541d6897300ea 0x1c45485b11336 0x221c49c82a10006 0x8600f800102ea)) (q (w 0x22ec34c8d37002d 0xf618a806714fe 0x221c03480770155 0x22a400f810d02ea) (w 0x522039c015000e 0x48c4f0807f0ad2 0x1cc59f8975007a 0x1c45480151a2a)))) (q (q (q (w 0x7ac0008175110e 0xf600f83ad0042 0x7ac01e850f00c9 0x40ba88870042) (w 0x16c4001801f075a 0x862b5814c8003 0x1c45481650001 0x1cec04780a6807b)) (q (w 0x2f142bd87b902da 0x17c2508277039a 0x33c03f80aa80cb 0x26cc03288870ab2) (w 0x274419d83a701ea 0x1c45480010042 0x8600f803d002a 0xcec000806b0029))) (q (q (w 0x266c010898b0aa6 0xa3201ec01f0006 0x20341248271032a 0xc7459b81370756) (w 0x1ae2a9833b0a72 0x221c035857b0011 0x14e419d803d174e 0x54010898b0aa6)) (q (w 0x22a4001899b003e 0x17a2004c001000e 0x12bc03f8e4300e6 0x400a83a70ab2) (w 0x5d444380071152 0x102a010c01f0012 0x26d401ecb57032a 0xad478281e50c1e))))) (q (q (q (q (w 0x12d429c8115019e 0xcec010898b0a1e 0x12bc4e88e431b72 0x156403a870500fe) (w 0x221c1d380f51f5e 0x22a4000800902ea 0x7c00a85b1000e 0x11fa000c0031336)) (q (w 0x2cfc08b40078852 0x28b44d484370a12 0xfc00088a9092e 0x2cfa004c951145a) (w 0x15d200ac11700da 0x248a00fcdc70112 0x148c86340218a12 0xfe2848ab919f2))) (q (q (w 0x57c04b8f590b9d 0xa640378f4d0042 0x15240b788870962 0x3b144e8803f13a6) (w 0x241d68939138a 0x8600089a90a12 0xef466390c70b9d 0x157c2848105005e)) (q (w 0x33dc2fa402f91d2 0x14240178b3f1ed2 0x8445480011352 0x1ae09382608043) (w 0x212a037c59f0136 0x16343f1863717c2 0x31942e58b570cce 0x26d42ed806f0a52)))) (q (q (q (w 0x26fc25a8a7f067e 0x28c4e9859f040e 0x44d489c512e6 0xa8400480d91152) (w 0x266c010898b1272 0x3fc0e240738006 0x81c4df807301c6 0x844c580031336)) (q (w 0x426c60e8c6480e7 0x274c454859f00e6 0x844c580a301b2 0x26a44cd89c512e6) (w 0x24e400480030002 0x142417d8c808013 0x8600480011352 0x3d400482fb0225))) (q (q (w 0x1a5410040738012 0x3644548123019a 0x3bc15a80211316 0x2600480730bea) (w 0x9e2010ccfb205d 0xef42a74073881a 0x26a4284808199f2 0x1ac42d40898002)) (q (w 0x23043c0406b877a 0x1ccc16c86650706 0x13940dd87f90ef6 0x154c25a82a11696) (w 0x26fc7988870811f 0x1a0432a860f0e0e 0x26a425580090c8a 0x240406240a78002)))))) (q (q (q (q (q (w 0x1e3c3cb877f1546 0xe0c05389b50c6a 0x23c67d87530d8a 0x3644548f770af6) (w 0x25cc4e2867b0aa6 0xc4cd84b501b6 0xa8400089a90012 0x26fc20187708157)) (q (w 0xb5432a860f03f2 0x266c32280a70d02 0x26a425580090006 0x7d44da40a78002) (w 0x1b14055826d014e 0x15ec0478cfb00be 0x154c06c88a91eee 0x36c4b989c50cf6))) (q (q (w 0x24001899b096a 0x23e15080011352 0xca4227815b07a1 0xc7c0358f77011e) (w 0x254406c88a90126 0x2714001899b0146 0x23e00089a912e6 0x29e14883c716b5)) (q (w 0x18dc30787eb1369 0x12d400486630d02 0xe42055c0031336 0x399418b84d1123a) (w 0x1c22058c40d096a 0x39405883771cea 0x2ac4df81c119d6 0x17142e58477014e)))) (q (q (q (w 0x19ec4e2852918ca 0x3644548453096a 0xa8400089a90012 0x221a053c0031336) (w 0x24c047806b05f2 0x22a42298111014e 0x254400089a901b2 0x2714001899b0146)) (q (w 0xf64632408f92e6 0x23a049ca3b0ac6 0x25442298093021e 0x27144b989d30146) (w 0x44d480d91152 0x266c044898b1272 0x3974084408f8006 0x1f5a051c59f0736))) (q (q (w 0x20a448084590fbe 0x23045ce87ed0ff2 0x183c4da819501a6 0x27144b98ceb137e) (w 0xa8433d80db0aa6 0x2244c584b51272 0x29e00480031336 0x22a405380e30145)) (q (w 0x26a4044898b01b2 0x26fa051c08f0002 0x126402f827700e6 0x26c2e988870b22) (w 0x26d204dc59f1ff2 0x26fc3ce860f0c9e 0xa840048ceb05b2 0xddc001899b1272))))) (q (q (q (q (w 0x183c10c89be814f 0x24e400481f5136a 0x2ac0b540bb86ee 0x44c02b80bb04d2) (w 0x39bc0f58a7f0442 0x24c2e585290b3e 0xcec04d8c651cf6 0x36445480a312a2)) (q (w 0x262c2a989390012 0x26a4001899b0112 0x29a049c08f0002 0x319473d809301c6) (w 0x28c4a8809b0a52 0x262c06c88a9011e 0xc4cd89390112 0x22600089a90012))) (q (q (w 0x44d48509092d 0x22a406c898b0102 0x1dca040c0011352 0x1aa047cfc31792) (w 0x3d41fd83bd12b2 0x274419d808f136a 0x1424762855f11d2 0x2544004827700be)) (q (w 0x44d480810cde 0xfc4323406b8112 0x27fc1ad8a250422 0x1f243e3861d0f7a) (w 0xfa421985f30fa2 0x20c0d781110066 0x2740f2805b05c6 0x1b1402f840d02da)))) (q (q (q (w 0x88c45d84770676 0x3d40b1859d0b42 0x19bc4a8838b136a 0x22400089a90102) (w 0x26fc035898b0aa6 0xc4cd89d30012 0xe3c6ec408f92e6 0x27dc4ff835b123a)) (q (w 0xddc1dc87b30f6a 0x58c2d08223011e 0xe2c13b84770b3a 0x154c19d86c512e6) (w 0x19bc4a880031336 0x3d400089a90102 0x244df806b1316 0x3d22047c08913a6))) (q (q (w 0x1f1c01a89f717be 0xfa41ff843312ea 0x216c2558645003e 0x12d420682d11bca) (w 0x44d480031336 0x20445d808901ea 0xe042418dd8803f 0x3f2c4ff835b123a)) (q (w 0x1ecc3da89f7144a 0xddc1ce83b90446 0x24e2a9833b0d8a 0x348c2c7818f20c1) (w 0x2cac3ba89ff10de 0x275c22a87f90fe2 0x12d44b9857b077a 0x262c2a9833b0d8a))))))) (q (q (q (q (q (q (w 0xc4cd800900d6 0x26a4040866f12a2 0x14ca051c0890002 0x26d402f801f011e) (w 0x154c1c5809301ea 0x204337895104ee 0x266c00089a90112 0x28c4b989c50006)) (q (w 0x26fc004806b1316 0x412c0fc401f93a6 0x1ef43ba82230772 0x218c06980db0b42) (w 0x14a463287f302c6 0xcec07a80a3003e 0x9dc035898b0aa6 0x266c4e2897300be))) (q (q (w 0x20433789510006 0x274c04480011352 0x3da200fc009137e 0x22407a89b3019e) (w 0x23e00089a90102 0x33c03e829318cd 0x1f607a88bb0b9a 0x10bc37f847d07c1)) (q (w 0x1f3443783e909a2 0x1fd4595847514a6 0x275c03f86450fe2 0x26d403e857b077a) (w 0x23c4c584b50716 0x274436289c512e6 0x19bc4a889d3057a 0x266c20680890102)))) (q (q (q (w 0x12c400489bf0006 0x44d4801f110e 0x25c43b85cc811f 0x158c63280f5077a) (w 0x221c258808f0127 0x44d48081003e 0xfbc74d401f8112 0x1ac4c58b3b1f86)) (q (w 0x9dc02f801f0676 0xc15e89d1110e 0x24040866f12a2 0x2604480011352) (w 0x3c54472815910ed 0x19bc03e83bd00fe 0xc04082bd0112 0x44d480090962))) (q (q (w 0x20400484b10126 0x2604480011352 0x22400fc59f02f9 0x44d480810012) (w 0x2677d81fa8003 0x2552035c1191299 0x4644a4407d8232 0x22608c89428103)) (q (w 0xe44030849d0861 0x2764473857d1f6a 0x1f243f8880d13ae 0x18638d8737096a) (w 0x1842f38f3f0c81 0x3b8c79088c1107a 0x34c19d84b50542 0x295c473406181b6))))) (q (q (q (q (w 0x24e24f8000811f 0x38a474f81d10b71 0x199c2aa40a38d4e 0x36dc3538fa10cfa) (w 0x179460e800a814f 0x2ae2838cf90a46 0x29e6db847b014d 0x342a05dc61b0001)) (q (w 0x356314862b0c06 0x278c50e837b06e1 0x21bc6ec845d07e2 0x2cac3de877513fe) (w 0x27ec27487f90fe2 0x37e362833b081a 0x82a077ce570001 0x40e2c486570826))) (q (q (w 0x2c3a082c57d0bf1 0xe1413d4109a046 0x1cfc101822d0706 0x1ac6c3819b044e) (w 0x4842c18001074a 0x186c040410d8006 0x4640868f34821f 0x403e810f0002)) (q (w 0x1f604980010112 0x1e3c2968a251a19 0x2c4431a866d0c72 0xc090858312f6) (w 0x4360ca86c50676 0x2c540ff8b990fe1 0x664086868d0546 0xc090897b0bb6)))) (q (q (q (w 0x195c32c86c50676 0x1c74060813e821b 0x116c29687d70422 0x27dc4ff880b0dca) (w 0x13a402c805d0fe2 0xcec2c1897b01be 0x43432b86590d8a 0xc090840d0d76)) (q (w 0x1d24471866c8183 0x25ec53480e90326 0x4fc22d821081bf 0x70c76888571016) (w 0x247458a84bd01be 0xcec71d858312f6 0x43432b86590d8a 0xc090840d0d76))) (q (q (w 0xdec4f140df8182 0x27dc595813f10de 0x1b1419d858301be 0xc09086bb0cb2) (w 0x136c77c8dc281bf 0x2ec2b581151436 0x35e401180e31146 0x1f44bd80091266)) (q (w 0x26ec28580030242 0x2d2011c0010c2a 0x24c30a802304be 0x8e000850b00fa) (w 0x29649d856b0149 0x3b4421581831629 0x5040de837b13ee 0x2944498c0702e6)))))) (q (q (q (q (q (w 0xeb44bd80010c2a 0x3540598e3b081a 0x3bec00181210b06 0x14b480540a58002) (w 0x202c3f9845b19ea 0x1fd44fb89ff1062 0xa9432b8b150fe2 0x37c35d868b0d1a)) (q (w 0x29419d86c50182 0x8c2068e3b01aa 0x160c03e809312f6 0x12a011c0030242) (w 0x29630a89851c76 0x1f404980010046 0x4092011c0030242 0x484004893d075e))) (q (q (w 0x430a89c30006 0x199477783f4816b 0x5cc2a08abb07b6 0xfe2060c1c10676) (w 0x14f47f380d58b66 0x1e3c3ca83db0f9a 0x2d206fc0c10212 0x8e03e80930046)) (q (w 0x8b441a8913070d 0x361c1138cd30e7e 0x249404082a1032a 0xe9408c80090c36) (w 0x1bec001812100d6 0x1f604980010046 0x18544c280a71381 0x3502053c0010046)))) (q (q (q (w 0xfd42da8a5b19a2 0x160446e87a7010e 0x4844dd897b0afa 0x2c4431c863b0006) (w 0x20343da81950542 0x1ccc431850b0a4e 0x1f4053833b1dfe 0x395c04980091266)) (q (w 0x21e0008615130a 0x2fb205aca9d00b5 0x64646872301c6 0x21c4598fdf016a) (w 0x1fc45e28cc11106 0x149c31d87b50f3a 0x654053833b1622 0x186c4998e570542))) (q (q (w 0x26ec4c2850b0012 0xc090897b0c2a 0x21e049807d0002 0x36dc46a8e290015) (w 0x1f3429e80d4814f 0x26dc19d80de81ab 0x33ac07280e7014e 0x25ec49889b10542)) (q (w 0x240018121081a 0x1f4043850b0c36 0x37e01180010126 0x3a62be85811b9d) (w 0x12cc086cc8d1ad5 0x3a427489d701c6 0x20b45e288790b7a 0x149c3da87c90fe2))))) (q (q (q (q (w 0x142c206897b0676 0xc09083af0002 0x3a4053893a81d3 0x2430d80df075e) (w 0x1bec00181210a16 0x24c03e80010046 0x3e5c6494009810e 0x29e00086a71f42)) (q (w 0x4243ca80d507b5 0x29c0f6833b0182 0x1034011897b0af6 0x39c07283af130e) (w 0xa84049807d19d6 0x4004804b010e 0x226a053c0030242 0x3bdc05185291cd6))) (q (q (w 0xcec06081088147 0x1e3c40580a303da 0x39407380a71fce 0xa841d78ceb1306) (w 0x103400489870096 0x8c049807d010e 0xc090897b0002 0x185404f89c28013)) (q (w 0x2ac00040238002 0x3ec2948c7680fb 0xcec150837f15a2 0x1f418140878382) (w 0x1cd2004c0030012 0x26140258089075e 0x127c00181210c2a 0x1112004c0090002)))) (q (q (q (w 0x15f42c08aa90f9a 0x2d5c71687e30fd2 0x25ec1d28081081a 0x1f62a98539096a) (w 0x26bc4d8840d00c1 0x14e44bd80010c2a 0x18600181210aa6 0x18e47d690851f39)) (q (w 0x1f243f8862d0d8e 0xfbc2f3862f179a 0x186c03e833b00c2 0x14e425a897b0002) (w 0xc09084fd0aa6 0x186c03e40618012 0x484004800109fa 0x7bc205409f8006))) (q (q (w 0x31ec5be82d305b6 0x15f47da85b709c2 0x1ed47d5879d1182 0x14e406987230676) (w 0x18433d897b01b6 0x154c04f84b50542 0x28e00181210012 0x1f5c00686c71b1d)) (q (w 0x28c2dd849d084e 0x154c29c88c10812 0xa84030867b12f6 0xc0908009096a) (w 0x1a4c7da40a3901a 0x25ec46080a3167a 0x12d415080610cf6 0x1f2400181210012)))))))) (q (q (q (q (q (q (q (w 0xcec02687d50fe2 0x14e446088391e42 0x19ec4bd809f0aa6 0x2425a82a100c2) (w 0x18544dd80030242 0x197c82340a38002 0x20b42068dc913b2 0x134051879d0fe2)) (q (w 0x230441c8841007a 0x18433d809f0676 0x12d44bd82a109fa 0xc09085530a72) (w 0x43c000404d8012 0x38b42c1807c80c3 0x41d280610bc6 0xc09085530a72))) (q (q (w 0x345402d40618012 0x13c44082ff19fe 0x2e9c01e80bb1262 0x24c030833b01b2) (w 0x154c0008539009a 0xc0908009096a 0x209c0e1858a807b 0x34c06d829d103e)) (q (w 0x6547ec85db0a86 0x2ec0408fd707de 0x154c000806b074a 0xc04981210012) (w 0x2ae46118f74809b 0x2ec4dc83490b3e 0xb4419d80ef010e 0x1434090855301b2)))) (q (q (q (w 0x40048093009a 0x13e001803d0606 0x24547bb8c230015 0xebc62580230b3e) (w 0xe430a850d009e 0xf418180930002 0xc0908009009a 0x46c02b88f28047)) (q (w 0x36c42783e30ee6 0x395c1f7819501a6 0x25ec30a893305fe 0x154c026833b0126) (w 0x143401181210012 0xc01e83030002 0x12ac2c9800a809f 0x14a42e885d71b42))) (q (q (w 0xf418180010a1a 0x3db449a40618006 0x275c60b843480d7 0x34c4fb87cb123a) (w 0x40c3f9885710ba 0x13419d84b50d8a 0x428680090aa6 0x484206803d0606)) (q (w 0xa5c049804f0006 0xc0c011806b00c2 0x1860008003007a 0x186c49882ff20f9) (w 0xc0c000802300c2 0x1142000c003007a 0xf8c2a187c9105a 0x10b406980db109e))))) (q (q (q (q (w 0xfbc0ca85db1fae 0xcec027840d0002 0x242a98093009a 0x1f12000c0030242) (w 0x1722001ce4506ca 0x22443d340098956 0x5cc7ee8caf1b02 0x14f481a842e8047)) (q (w 0x159c2aa403d893a 0x13e048805a809b 0x3652030c17f015d 0x16f2035c4ff097e) (w 0x1d203ecfb509c2 0x245400540758436 0x206284852319f2 0x21e6f68de910a1))) (q (q (w 0x2c82049c06300b5 0x231c050409f9fb6 0x13fc0d48a470a62 0x2860008401097e) (w 0x41c20c8dcd00b5 0x3f423540a38d6a 0x2be0008d5e814f 0x4194878b04a9)) (q (w 0x1a2c51187b28177 0x101c05d8adb0572 0x70425f81731aaa 0x3a9434b8951137e) (w 0x22a44e98cd91272 0x1a94045845f015e 0x13405180a11db6 0x13fc25f8401150a)))) (q (q (q (w 0x2bc7a889a90002 0x2bc66c8ea50d72 0x12fc5428401009a 0x28600085c709fe) (w 0x2ee00082f51d31 0x405d82f50bf5 0x111c3de8fee8183 0x11dc19e832d102e)) (q (w 0x13459b8ccf0b7e 0xcfa069c1730a52 0x142c27540d5985e 0x15c1a540d98002) (w 0x6e476881130ee2 0xb2c0a0837705c6 0x183c4df86bf10ce 0xca406dc0010b06))) (q (q (w 0x24e437c84431152 0x419f80d901aa 0xd646b6804c81ab 0x3644e98eeb1dee) (w 0x356090800101aa 0x2e7c36880c10bb9 0x21c6f688511432 0x35418185090aba)) (q (w 0x21c5188950810f 0x404585c70142 0x5d40678886810f 0x50c5c88115019a) (w 0x3a9434b82550652 0x13fc5c68a85002e 0x2e42050c001097e 0x282060c34102e6)))))) (q (q (q (q (q (w 0x336406088a90f16 0x12fc27f8b8d0802 0x2864a88121010e 0x16c06380a31a49) (w 0x324427f84bf020e 0x27c44340a38802 0x1e441a08b9102de 0x25bc27888a912fa)) (q (w 0x26a419a8cd915de 0x1a9420085290146 0x1bec16884ff150a 0x25440508121010e) (w 0x28600081be813f 0x49c5f2893f017d 0x28e0b38b210e72 0x2a05fcc2f12a1))) (q (q (w 0x14246f9896f07b2 0xcfc04f80bf0272 0x1c0204fc0010116 0x18c06180bf927e) (w 0x106c07680a100b6 0x306000821b0a02 0x100402a8cd91441 0x48479e84bf0d4a)) (q (w 0x17c13b807280ab 0x19aa063c4a100e7 0x25ac3d980cd93fa 0x3edc58640d58382) (w 0x32e432f8683107e 0xb442348aa920a6 0x29da06fc40d0fca 0x215c3e38ff7007a)))) (q (q (q (w 0xdf41bc80df0f66 0x443f2858101aa 0x22a41a081730a82 0x103406388870182) (w 0x274c4e282d108d2 0xf6000808b12a2 0x137418180870fde 0xcfc4e98055007e)) (q (w 0xac40ed403f813e 0x1ae405340558002 0x2842fb40878002 0x36c05988a9110e) (w 0x219c30789bf0b06 0x274c16582e90d7e 0x21c4cd84430652 0x24e4045895110ea))) (q (q (w 0x320204fc001007e 0xb2c04f83030a12 0x401f8939010e 0x27e2038cb8807f) (w 0x135201fc61b007d 0x1a3460040a78abe 0x10340e08ceb0d16 0x7dc01284328167)) (q (w 0x963e3877100ba 0x1e7206dc001148d 0x1a8456b85fd0412 0xca431b8255053e) (w 0x16c401f87f30dc2 0x3a600086c50a72 0x1a341548cf51cb1 0x2b5c16e8aad0d16))))) (q (q (q (q (w 0x1dec5548a250fce 0xdfc431885710ba 0x2b5c591803a81df 0x1b147bf868d0972) (w 0xb7201dc00107d6 0xec3ce8ad701d6 0x1c9424e805b006a 0x3a43c283710362)) (q (w 0x3bc6688f8d0dc2 0x704125848b0cb2 0xdfc50685390bc6 0x1fbc00085c70d8a) (w 0xdfc50688a906d2 0x271449c89d30d8a 0xcfc01f85c71316 0x8c74840358002))) (q (q (w 0x1c045f2403b82e6 0x417a86171b6a 0x190c17a86f281d3 0x190c3a740eb8002) (w 0x1ef4409803a81df 0x4077825481f7 0xaa420883b681df 0x2b6c06a87b50d1a)) (q (w 0xdd407783290572 0x22a429d81731952 0x262c1bf89c501d6 0x2da06ac1c1007e) (w 0x1a4425480f10222 0x1bdc00582870132 0x17b204ccdb50a56 0x32ec05140eb82ea)))) (q (q (q (w 0x26406780910ada 0x178c020836900b6 0x336416281ad0c86 0x3ac44380d50362) (w 0xdfc30789bf0382 0x41d6893913a6 0xfac24e84628083 0x1e9c31e880d0276)) (q (w 0x3fdc01d8fef065a 0x32a429d82b91d22 0x14d204cc37f02e6 0x2c1440981f30046) (w 0x1ecc3db87bb13fa 0x22a40b983750132 0x70406a818d0082 0x274c1bf860f137e))) (q (q (w 0x1b744c589c51272 0x11a401f85e3006a 0x36b44734035867e 0x1812020c05f04ee) (w 0x188c18a80cf1a6e 0x1a642d580f706d2 0x1c7a075c00113e2 0x28341dd87b30d0e)) (q (w 0x952077c1730682 0x8dc35180cb0642 0xddc68b816900a2 0x22a42d580f701de) (w 0x3592065c00101d6 0x44449f800b0952 0x3c409586990442 0x4263851b01e6))))))) (q (q (q (q (q (q (w 0x8dc68b805081e3 0x22a407783770b56 0x1402d84c701e2 0x6b40d882c519b2) (w 0x70402088870196 0x171c3078539137e 0x1ac422f898b1272 0x419f803f006a)) (q (w 0x221c0478e8c800b 0x22a41b480f700ce 0x41bf86c5141a 0x18441b4805a806b) (w 0xd44e980eb0362 0x262c29c8041110e 0x16a033c001007e 0x24435184c706ce))) (q (q (w 0x345c028816d046e 0x3bc1bb85ab01ee 0x10444380671152 0x274c30789bf0382) (w 0x24e42e38539006a 0xfc19f80051316 0x184444340358002 0x183c4df81c10082)) (q (w 0x6c4145805b0a52 0x200c17a814510b2 0x602028c0010c86 0x26466c87b7160a) (w 0x3541ba818d0362 0x1b744e285e30382 0x262c22f89d306fe 0x1444548173007e)))) (q (q (q (w 0x24e401a87ef0002 0x266c19f8469000a 0xd60008232800b 0x2542001c0d10005) (w 0x400280518116 0x154c29c8456800b 0x166c33a90a680cf 0x2cfc1588123072e)) (q (w 0x188c7ef841b00b6 0x1fba047c0010a02 0x3204cc939018e 0x16041c880df0fc6) (w 0x2cc1ea80e701ca 0x32e2a981050a72 0x3bc1be860f137e 0x23c45481730682))) (q (q (w 0xb942878099110e 0x274c2a985b1067e 0x262c4e2893900ce 0x14400284dd007e) (w 0x406140058002 0x2b6c5298b3880a3 0x186c002408f8f6a 0x2542bd8166800b)) (q (w 0x48c194831107aa 0x26600085f70fb2 0xd04077837d0195 0x154c09040c382e6) (w 0xfc30d898a8197 0x346000819e807f 0x76a06ac0010355 0x416440df8002))))) (q (q (q (q (w 0x3be000825481d7 0x672078c0010561 0x407040f38002 0x3f600082ac81c3) (w 0x6c2082c0010341 0x417a41078002 0x43e00083088213 0xc4208cc00115a5)) (q (w 0x41a6411d8002 0x48e0008352823f 0xda2093c00106b1 0x420a41298002) (w 0x4be00084848257 0x10f2099c0010555 0x428e41378002 0x4f600085008277))) (q (q (w 0x385a06ec00101b9 0x4518413f8002 0x50e00086be8283 0x15ba0a2c0011f09) (w 0x42cd41498002 0x54e0008766829b 0x200a0acc0010fb1 0x415b415b8002)) (q (w 0x576000815c82bf 0x24320b1c0010b8d 0x408541658002 0x5ae000881c8217) (w 0xb2a0b6c00112d1 0x415f41718002 0x5ee00081b282ef 0x15920bec00107a5)))) (q (q (q (w 0x4463417f8002 0x22e000808a8303 0x11a0c1c001034d 0x41eb40478002) (w 0x61e00084ea830b 0x98a0c5c0010885 0x4009418f8002 0x64e00082f08027)) (q (w 0x11e20cac0011e59 0x42a541998002 0x67600086308337 0x187a0cfc001072d) (w 0x431141a18002 0x60008560834b 0x17fc4d4850300c1 0xfc2a98121015e))) (q (q (w 0x5da030c163000a 0x186c4d441778d4e 0x32340494005800a 0x27c5534093822a) (w 0x27f414f8ad6813f 0x7e44ed877101de 0x85408382770b9e 0x15c0388887119e)) (q (w 0x24c2928b2102ce 0x16640948791022a 0x140c36e8aa701ee 0x1bec04580af12a2) (w 0x215c554809e834f 0xd0456887f30d16 0x17fc0d388a90a8e 0x2bc04589510382)))))) (q (q (q (q (q (w 0x27c1b689d2813f 0x347204fc5ff015e 0x150c29787d10eea 0x74c05880570866) (w 0xb7c07180e5022a 0xec4059831709c6 0x70430d89c5081a 0x14ba0d3c37f096a)) (q (w 0x74c05885430036 0x39c072831709c6 0x40c60689c5081a 0x1b1425a81c10a1a) (w 0x6e090837f034e 0x69e30d8f0913a5 0x31940cf86670959 0x167c737806f029a))) (q (q (w 0x14344e980b301c6 0x1cc443406f834e 0x167c55c86190932 0x4c2039c61b13a6) (w 0xcc23980790cea 0x1084814805b020e 0x167c73980cf064a 0x3360e080cc80f3)) (q (w 0x9c46a0863f0dcd 0x19d40b441079076 0x414077822313b6 0x3c408381f3031a) (w 0x17c4438e7300f2 0x33442b8771028a 0xfa41f587230eca 0x178c73284d101ae)))) (q (q (q (w 0x22c0e086dd0bfe 0x151c20689c5096a 0x167c07280e701c6 0xc8407740798166) (w 0x7cc1108151031a 0x1c8c1fa8d410446 0x68c0b48771004a 0x75403c837706f2)) (q (w 0x39c072859f1cde 0x22a420680b301c6 0x1cc28689c513a6 0x7042ff801b00de) (w 0x1404f84690242 0x1601f8061067e 0x22c002861b12a1 0x2c40128020800b))) (q (q (w 0x1b14081837f019a 0x39c20684b50382 0x3ba00dc0b301ca 0x2e8c02d4021831a) (w 0x18634b8695167e 0x198c04e841d1ed5 0x143f7406f8b3a 0x120457540058c36)) (q (w 0x1ce3418fe30c0e 0x24e203cce6f0299 0x225a002c0050c36 0xcbc3668757018a) (w 0x27e53b843f054e 0x45a058c0f100b5 0x36c281811b06a2 0x35e3108672818b))))) (q (q (q (q (w 0x50c0b88867021d 0x266c30d80050d72 0x18408740f18c36 0x11417181e5189e) (w 0x3ac0918113073a 0xcfc30780fd10ce 0x5c40a18039075a 0x47c4e94005800a)) (q (w 0x3c4002803e8073 0x22c4a140058c36 0x1860458950807f 0x44a002c61b000a) (w 0x56c09481830872 0x221a078c0db01ee 0x3343d98e8d021a 0x1ac27889bf080e))) (q (q (w 0x3dc3bb8cbb01b6 0xdfc25f8f3d0d4a 0x48400289391316 0x15ac665406b92a2) (w 0x26a2081c0050212 0x60c06f406b80d6 0x1ae043806a820b 0xb8c0e7812701d5)) (q (w 0xbec07e8193073a 0x1ae035899a81d7 0x2c82083c0db0eed 0x12a42d4809717ca) (w 0x3ca43a38760821b 0x1a3425c822b032a 0x294c268882118b2 0x1804653413187de)))) (q (q (q (w 0x14e4742414382c6 0x44c0b1888700ae 0xfbc09480f10bee 0x1407b80db136a) (w 0x20343bd813081e3 0x239c0bc4131902e 0x3c4454853b0262 0x1407b80db136a)) (q (w 0x221c09485f681e3 0x3c40b981751152 0x24e41bf80db01ee 0x2034342905c81e3) (w 0x2c646a880e88263 0x2e42074c129019e 0x58c29c81891396 0x221c067810d01d2))) (q (q (w 0x7041ba86590bda 0x26d44e284690926 0x3dc49c837f1952 0x51600286fb0252) (w 0x5367468e6d0f55 0x6452980591ca1 0x6ec02d87b50f5e 0x35042908091077e)) (q (w 0x1e9c21f832f0146 0x6245c8857b0b0a 0x3a40b181430c02 0x51406789bf021a) (w 0x271423484cd0252 0x221c07b837f1952 0x24e44da83ef029a 0x1e9a00cc0050df6))))))))) (q (q (q (q (q (q (q (w 0x31b4342880d217e 0x32a48138b1f0b7e 0x332202cc53b06fe 0x205c40690bf0ef6) (w 0x23a011c0231b02 0x1640118e9118da 0x124c0e083750cb2 0x8e29d83ef06fe)) (q (w 0x16658f81310b7d 0x31cc7ee8af50005 0x3164410819119c2 0xea001c53b07de) (w 0xa01dc7b5101a 0x1642c2803b199a 0x64454853b0046 0xdfc4e284691952))) (q (q (w 0x1407889b51272 0x12e42658afc8007 0x134466881970d1a 0x21a452989ff18b2) (w 0x1b141f7837f1d7e 0x8ec09286988033 0x47402d8077028e 0x15ec05180950122)) (q (w 0x1b1429c8bab0032 0x24c08680e902c6 0x22a409480f7019e 0x534443800302e6) (w 0x24e423484cd01e2 0x26d41f786fb138a 0x25444d4806b000a 0x16a001c99b010e)))) (q (q (q (w 0x43a00cc159031e 0xc04638402381c6 0x22c00140599b82 0x1ae1a0862e8007) (w 0xaa001c0af0005 0xc090402b8382 0x1de00289b48007 0x34545f281270031)) (q (w 0xed424c888706aa 0xdfc7e5880b0b82 0x5ac454895102e6 0x1400180db0b06) (w 0xc0b185531316 0xc4178ed68033 0x77c03b801912a2 0x66407c80ea8033))) (q (q (w 0x23e00c81631272 0x73c171837702c1 0x14a04ac0db0b06 0x54c19082e30276) (w 0x3e404a8221026e 0x36c0cc818b0246 0x4cc347405381fa 0x2f440686590c76)) (q (w 0x3c7c78e8ca7147e 0x262c25a8539063a 0x1b142c185db00a6 0x24e402389b5138a) (w 0x23c0ef800512a2 0x3d2a00cc0190006 0x62029c2fb039e 0x38b44984019893e))))) (q (q (q (q (w 0x23e00286ad07ce 0x144988e2d1265 0x14e40118a3e812b 0x6d2011c583096a) (w 0x2ec07781a10c96 0x15ac081869b0d46 0x82051c0050212 0x18dc26c85eb0d46)) (q (w 0x1a0c36086f707d2 0x1bbc3cd40bb8d86 0x2cdc1dd8ebb0a7e 0x1b2c05d8def0652) (w 0xdfc2c186870d06 0xee01d89ed02e6 0x299443880fb10dd 0x28c45480d30076))) (q (q (w 0x27142c1837f1c76 0xee0028003136a 0x28e00285ff117d 0x49c0518c33137d) (w 0x24e407e81710316 0x25ec0b189510076 0xc2a9898b0032 0x1e043a080e08077)) (q (w 0x2f5c04f40a381ca 0x33441dc851303e2 0xcbc6c282a70636 0x1f2c3bd897b0146) (w 0x21c43de8f4310d6 0x160c75f886913fe 0x82051c37f0d8a 0x47457e81f3053e)))) (q (q (q (w 0x28c122826b0376 0x1dd44ff881308b6 0x21c4434886f043e 0x13344e28ebf06fe) (w 0x1b142c18ec91152 0x2c1c34a815e8147 0xdcc0da8d770062 0x11c0b8815d0246)) (q (w 0xc051893901fa 0xec00c8951000a 0x24e40b88bac8063 0xc26e898b00ce) (w 0x6d2018c03112a2 0x364018403b8246 0x137406580a480cf 0x46402380228147))) (q (q (w 0x14e427e808f012a 0xc2c180a3014a 0x19c01886150032 0x8d4716894a8033) (w 0x644a481411286 0x160c018861500ce 0x6604580050006 0xe00c81390005)) (q (w 0x144c980af1369 0x3de40bd8ca48033 0x26dc00c84dd00ee 0x3b2011c0050006) (w 0x36c08b811b00da 0x19e00180318a12 0x24c40c3801b1305 0x66c7b6849f0a1a)))))) (q (q (q (q (q (w 0x26bc00189b112c6 0x644da80050c2a 0x1b7a00cc0050046 0x36c70f402381b6) (w 0x722036c0030a06 0x23e00181630202 0x1c2c6328ee10015 0x221c13b8d57137e)) (q (w 0x4a408a809300ae 0x1664057850302ae 0x24e553840701ee 0x12fc08a8c7d1ad5) (w 0x25600285031316 0x215c06680d7137d 0x151c13b87f3110e 0x22a41a08095188a))) (q (q (w 0x3dc55384070126 0xc28180af0b32 0xdfc0368019011e 0x2bc043893880db) (w 0x2542036c12100da 0x1b401a808b015e 0x294c480809e806b 0x1f443e4863b0ef6)) (q (w 0x44c02b843316e2 0xe2420680ff01c6 0x18cc1f781350bb6 0x154c00c84b50d8a) (w 0x10e2036c0350762 0x63c59f811302b2 0x14c49c408781b6 0x26fc07f806d01c6)))) (q (q (q (w 0x64043811d040e 0x254406d89c512f6 0xd4033898b0116 0x154c045895105fa) (w 0xd4033898b096a 0x151c03540538032 0x2b2035c8a900cf 0x225c16e8c83054e)) (q (w 0x1b61bf89fd144a 0x386c08b810b0169 0x5c400285090236 0x3bc11c81b4810f) (w 0x23e002814f0342 0x24e26e82bd0005 0x284c4f183290d79 0x1a8c7b4857b011e))) (q (q (w 0x2cfc65b805b0b9e 0xbc2af88e9014e 0x142462a808b12a2 0x2cfa017c0050006) (w 0x33c2948f69175e 0x5bc4ff88870fe6 0xc4f18d4710d2 0x22c4a883410d8a)) (q (w 0x221c04b8dd2812b 0x17741348277016a 0x173c2948f59147a 0x22a400480950af6) (w 0x14244b78c55005e 0x14c04981630006 0x22c4a8837f006a 0x1bc02d402f800a))))) (q (q (q (q (w 0x49411080831d06 0x47445d814b029e 0x7e402e8cfa80df 0x1fb43f1877500da) (w 0x6ec037852916ae 0xe34122820f04d6 0x40042bd85870fae 0x22a41bf80030e06)) (q (w 0x12d436286330762 0x254400d89bf0032 0x24e4017898b0116 0x14c0498163138a) (w 0x347202ec973006a 0x246c04f80dd0376 0x2a247a18cab1202 0x1dec3ba8a5313fe))) (q (q (w 0x21c4434886b0f7a 0x27141d8863300ba 0x58c00c86c512e6 0x22c4a8837f0126) (w 0x24e4017898b096a 0x12d4033803500a6 0x1b1449c802f1316 0xd404981630032)) (q (w 0xa017c08b12a2 0x1dbc219405d810e 0x93c3db85870f96 0x1ebc1df85190e06) (w 0x1c4014818080cf 0x11607e804505ce 0xddc1df886500cd 0xb444438277008a)))) (q (q (q (w 0x1aa022c057008e 0x18cc02280cf134e 0x3d40b2811307de 0x5c402e898b096a) (w 0x24c0b186c5005e 0xd400c808b12a2 0x23a017c9c500a6 0x37a022cccb0d46)) (q (w 0xba01dc0050076 0x2ac0174047893e 0x9c51a40538006 0x2a7c75f4027800a) (w 0x21b47a18ad71b82 0x1ef43bd89ed13fe 0xe2441a882d1062 0x261c2ed8cd30382))) (q (q (w 0x6436280350946 0x5ec08b405786fe 0xc10f80e30a1a 0x6c314802a80bb) (w 0x17c2948fe08037 0x186444185d10baa 0x1742bd801b0a1a 0xdfc02b84b507de)) (q (w 0xbc0018615006a 0x3fa00dc019008e 0x464286802ba0ce 0x10c00d804b1266) (w 0x640018053004e 0xbc30a803509ba 0x65c09f401b88d2 0x3fc7eb829d0a8e))))))) (q (q (q (q (q (q (w 0x70402980890aa6 0x6400d83a5033a 0x11a4023802f006a 0xe001802f1eda) (w 0x3ca00ac0150235 0x274a00cc7210ec2 0x16940a4401b825e 0x4ac378804d0016)) (q (w 0x6c4e840279b6e 0x274a00dc0031336 0xc26e8d13004e 0xfda00dc9d10036) (w 0x2034473888701ee 0x262c29c83ef02da 0x36c03b801b020e 0x3144d4402f9336))) (q (q (w 0x42017c99b005e 0x32201ac5810826 0x15ec0a840438142 0xd5c44381751736) (w 0x4c1d4821500ea 0x41400189d30436 0x36c02180e3167e 0x13742d880150a1e)) (q (w 0x56017840d01b6 0x38c2cf82650025 0x26a4011898b01fe 0x274c0178077002a) (w 0x204c46e40138006 0x20b441987bd13fe 0x15f402c8dcf106a 0x176c0088173006a)))) (q (q (q (w 0x26a2008c003081a 0x4c45480110062 0x11a403b801b005e 0x7431d80188023) (w 0x10cc72f86f5038e 0x3d543e6882518d6 0x13443f187e91552 0x262c25a83ef0a8e)) (q (w 0x103400988a90022 0xbc03b801b0bb6 0xc01c8939138a 0x274a008c49f03be) (w 0x4403040138006 0x37240394011893e 0x4400186870382 0x4f405f8050802b))) (q (q (w 0x274c285817e8033 0x16a00dc00318c2 0x444034806300aa 0x18c058803a803b) (w 0x8e008811100d2 0x2d46b580490d3d 0x3dcc23f402f800a 0x390c048846f016e)) (q (w 0x2e2018c4af0d5e 0x4b426c869908de 0xc402d84c30276 0x4ea018c4af01da) (w 0x2e402d8699025a 0x12bc01884731c86 0x19843578b830016 0x12bc054403181da))))) (q (q (q (q (w 0x13c0b340358526 0x1694712851f0276 0x19d401a84050016 0xc600280ed0062) (w 0xc422084a90119 0xc400e802e8063 0xca00ec6610d5e 0x311a019c3fd00f6)) (q (w 0xd600585a50daa 0x16b404b8ba506dd 0x1a401980350952 0x7633086af003a) (w 0x1abc0188023005d 0x1c05c402f8cc2 0x1abc01a84af17ca 0xb406a8d6f0cea))) (q (q (w 0x1e00e802f0052 0x19200ec50b0309 0x5d419480d10cea 0x1402240298022) (w 0x27414a402d8022 0x15a400b8ba913c2 0x16c014802d0a52 0x9dc2508b3f0142)) (q (w 0x552017c01102ea 0x21408e80291ee6 0x5c005802d07fa 0x6e4273400b8436) (w 0x17c0208af71752 0x1abc0ba82770942 0xb3419140178022 0x3445e286750f72)))) (q (q (q (w 0x5c294802d0652 0x1984017800b0b5a 0x9dc06389bf0d5e 0x24e4090805f0942) (w 0x7473c88871352 0x221a005c0110182 0xf45d389bf000e 0x22a409085410682)) (q (w 0x7473c89a91272 0xc008802702c6 0x6c08f801b0016 0x6c00e8060800f) (w 0x15e416b4007800e 0x275c0f9868d0322 0x33ec391807d0a6a 0x1dd45a68b2b004a))) (q (q (w 0x20d44198aa90ef6 0x334c20680e501ce 0x262c0c28f990166 0x260c4ab8987131e) (w 0xc00884a30382 0x2604025803f000a 0x274a003c0071316 0x263c630850902fe)) (q (w 0x262a005c003000e 0x1c005808102ee 0x2e52005c4cd000f 0x3a1200bca2908e6) (w 0x6200dc01100be 0x6a00ec1a5019e 0x14e400e888702ea 0x2544097812913a2)))))) (q (q (q (q (q (w 0x1c00989b507de 0x12dc317401b800a 0x3a446df87a70d8e 0x1cac3da87c9101a) (w 0x4bc4e883410312 0x6c454853b02e6 0x24e44b989c512a2 0x1c00989b507de)) (q (w 0x26a44cd80050022 0x5c6dc811c8037 0x5f44f084af00fe 0x24242a94017803a) (w 0x5c454401d800e 0x3eb43d58887003a 0x1ef43e6880d10c2 0x1fb43f48a531546))) (q (q (w 0x25441f7801b001a 0x4c4d489b512e6 0x47c00280070022 0x308c304400d8026) (w 0x4c00685970a06 0x3e00789d08037 0x18e4361801521c9 0x27fc5b5858f0dca)) (q (w 0x1ecc3da89fd1552 0x1c4da8973138a 0x3cdc4434015800a 0xd042a380151ac2) (w 0x254449c801b1152 0x3c2cb89b507de 0x1c0088013001a 0x4c0068001000a)))) (q (q (q (w 0x1a740108d228003 0x26fc3f68c470eea 0x221c2948fd716ae 0x1e400b809b01a2) (w 0x12d44da89510b3e 0x4c49c80011336 0x140038011001a 0x3e009800d003e)) (q (w 0x243408ef10e19 0x1ed435785910cc2 0x1cac3618637137e 0x151c3178bcd1fae) (w 0x12d400788a90682 0xfbc000899b0196 0x3400989b512a2 0x60028011000e))) (q (q (w 0x30dc7eb4009815e 0x26e44e1899f135a 0x1c00080090c2a 0x3600280030022) (w 0x38c04c80c31141 0x31c0bd88810166 0x32c09081c11362 0xc00880010012)) (q (w 0x62007c005000e 0x3a009c023034a 0x48418185391fae 0x4400380090196) (w 0x220c00988a2801f 0x6147d687ab003a 0x1ef43e6880d10c2 0x1fb43f48a531546))))) (q (q (q (w 0x310413f83ef16ae 0x3c4d18a7d135e 0x1b7430a82d108d2 0x3400080090196) (w 0x1400580070022 0x3e07e90d88017 0x14e47eb80051262 0x2406581210606)) (q (w 0x1c0058001001a 0x3c49940138022 0x1854006800b0026 0xdc7eb400b8002) (w 0x252c4a480cb0dba 0x244a280010c2a 0x1400880070016 0x2600481208017))) (q (q (w 0x2c00081771371 0xaa002c003000a 0x2c000850d02f6 0x5dc4e14007800e) (w 0x240038004801b 0x2c0008615001a 0x8b0006 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h10 h15 h28 h36 h44 h58 h59 h64 h76 h79 h80 h116 h120 h122 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3749,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u116 Z1025 116),Z1758,Z2613⟩,⟨⟨Z289,Z3910,Z289,Z289⟩,(R u120 Z1215 120),(R u37 Z1970 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u79 Z551 79),Z4029,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1431,Z2255,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4115,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1562,Z2387,Z3521⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3776,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u85 (R Z1075 u69 69) 85),(R Z1812 u100 100),(R u120 (R u116 Z2691 116) 120)⟩,⟨⟨(R Z349 u69 69),Z3953,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1239 57),(R u36 Z2029 36),(R u121 Z2943 121)⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4048,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,(R u85 Z1481 85),(R u101 Z2313 101),Z3323⟩,⟨⟨Z908,Z4133,Z908,Z908⟩,(R u79 Z1595 79),Z2420,Z3577⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3821,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1112 85),(R u101 Z1889 101),(R Z2777 u56 56)⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z3991,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,(R u10 Z1305 10),(R u121 Z2096 121),(R (R Z3101 u122 122) u128 128)⟩,⟨⟨Z706,Z4066,Z706,Z706⟩,Z1516,Z2345,Z3415⟩,⟨⟨Z945,Z4152,Z945,Z945⟩,(R (R Z1632 u28 28) u64 64),(R (R Z2460 u44 44) u64 64),Z3635⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3878,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1169 85),(R u37 Z1913 37),(R u120 Z2837 120)⟩,⟨⟨(R (R u10 Z482 10) u12 12),(R Z4012 u60 60),(R (R u10 Z482 10) u12 12),(R (R u10 Z482 10) u12 12)⟩,Z1375,Z2188,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u79 Z769 79),Z4086,(R u79 Z769 79),(R u79 Z769 79)⟩,Z1541,Z2369,Z3488⟩,⟨Z982,(R u101 (R u65 Z1692 65) 101),Z2537,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3757,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u116 Z1034 116),(R u36 Z1770 36),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z293,Z3916,Z293,Z293⟩,Z1219,(R u101 Z1987 101),(R u57 Z2926 57)⟩,⟨⟨(R u79 Z557 79),Z4034,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u76 Z1436 76),(R u76 Z2262 76),Z3257⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4119,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R Z1579 u15 15),Z2399,Z3545⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3783,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1080 21),(R u36 Z1822 36),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z379,(R Z3958 u60 60),Z379,Z379⟩,(R u57 Z1251 57),(R u120 Z2047 120),(R u121 Z3027 121)⟩,⟨⟨Z650,Z4052,Z650,Z650⟩,Z1500,Z2329,Z3328⟩,⟨⟨Z924,(R Z4138 u60 60),Z924,Z924⟩,(R u79 Z1599 79),(R u79 Z2426 79),Z3591⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1131 21),(R u101 Z1894 101),(R u120 Z2793 120)⟩,⟨⟨(R u65 Z447 65),Z3997,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1337 u74 74) u122 122),(R u121 Z2109 121),(R u57 Z3112 57)⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4071,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,Z1520,Z2349,Z3424⟩,⟨⟨Z956,Z4158,Z956,Z956⟩,Z1643,Z2466,Z3653⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3882,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1182,(R u101 Z1934 101),(R u120 Z2841 120)⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4016,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,Z1391,(R (R Z2195 u44 44) u59 59),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R u79 Z773 79) u80 80),Z4090,(R (R u79 Z773 79) u80 80),(R (R u79 Z773 79) u80 80)⟩,Z1545,Z2373,Z3500⟩,⟨Z986,Z1712,(R (R Z2562 u52 52) u58 58),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1046 21),(R u36 Z1775 36),(R u116 Z2675 116)⟩,⟨⟨(R u79 Z331 79),Z3944,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u120 Z1223 120),(R u101 Z1997 101),(R u121 Z2935 121)⟩,⟨⟨(R u76 Z611 76),Z4039,(R u76 Z611 76),(R u76 Z611 76)⟩,Z1442,(R u37 Z2278 37),(R Z3261 u128 128)⟩,⟨⟨Z896,Z4124,Z896,Z896⟩,Z1584,Z2411,Z3564⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1104 85),(R (R u36 Z1840 36) u44 44),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z400 u80 80),Z3982,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u121 Z1271 121),(R u120 Z2057 120),(R u121 Z3037 121)⟩,⟨⟨(R u79 Z660 79),Z4057,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1506,Z2335,Z3337⟩,⟨⟨Z929,Z4142,Z929,Z929⟩,Z1609,Z2435,Z3613⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1144 21),(R u101 Z1901 101),Z2798⟩,⟨⟨(R u10 Z466 10),Z4001,(R u10 Z466 10),(R u10 Z466 10)⟩,Z1341,(R (R Z2138 u44 44) u58 58),(R u121 Z3137 121)⟩,⟨⟨(R u79 Z761 79),(R Z4076 u60 60),(R u79 Z761 79),(R u79 Z761 79)⟩,Z1530,Z2358,Z3430⟩,⟨⟨Z968,(R Z4165 u60 60),Z968,Z968⟩,(R (R Z1656 u80 80) u128 128),(R (R Z2484 u80 80) u128 128),Z3660⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3886,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1193,(R u101 Z1939 101),Z2852⟩,⟨⟨(R u76 Z542 76),Z4020,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1422,Z2218,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z792,Z4094,Z792,Z792⟩,Z1549,Z2377,Z3508⟩,⟨Z995,(R u36 Z1727 36),(R u116 Z2568 116),Z3718⟩⟩⟩,⟨⟨⟨⟨Z35,Z3769,Z35,Z35⟩,(R u85 Z1064 85),Z1808,(R u116 Z2682 116)⟩,⟨⟨Z336,Z3948,Z336,Z336⟩,(R u120 Z1227 120),Z2011,(R u121 Z2939 121)⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4043,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,(R u21 Z1461 21),(R u101 Z2304 101),Z3318⟩,⟨⟨Z901,Z4128,Z901,Z901⟩,Z1588,(R u79 Z2415 79),Z3570⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1108 85),(R u37 Z1873 37),Z2770⟩,⟨⟨(R Z405 u80 80),Z3986,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1282,(R u57 Z2074 57),(R u121 Z3041 121)⟩,⟨⟨(R u10 Z684 10),(R Z4062 u60 60),(R u10 Z684 10),(R u10 Z684 10)⟩,Z1512,Z2341,Z3393⟩,⟨⟨Z936,Z4147,Z936,Z936⟩,(R (R Z1628 u28 28) u64 64),Z2450,Z3617⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3874,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1159 85),(R u37 Z1907 37),Z2824⟩,⟨⟨(R u10 Z478 10),Z4006,(R u10 Z478 10),(R u10 Z478 10)⟩,(R (R Z1364 u28 28) u59 59),(R (R Z2168 u74 74) u122 122),(R u121 Z3150 121)⟩,⟨⟨(R u79 Z765 79),Z4082,(R u79 Z765 79),(R u79 Z765 79)⟩,Z1537,Z2365,Z3452⟩,⟨Z972,(R u37 (R u1 Z1666 1) 37),Z2488,Z3668⟩⟩,⟨⟨⟨Z285,Z3902,Z285,Z285⟩,(R Z1205 u56 56),(R u37 Z1959 37),(R u120 (R u116 Z2892 116) 120)⟩,⟨⟨(R u76 Z546 76),Z4025,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1427,Z2222,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R (R Z799 u12 12) u15 15),Z4100,(R (R Z799 u12 12) u15 15),(R (R Z799 u12 12) u15 15)⟩,Z1554,Z2381,Z3514⟩,⟨(R (R Z1014 u28 28) u52 52),Z1737,(R u116 Z2583 116),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3752,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u116 Z1028 116),(R Z1760 u100 100),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z290,Z3911,Z290,Z290⟩,Z1216,(R u37 Z1972 37),(R u57 Z2923 57)⟩,⟨⟨Z554,(R Z4031 u60 60),Z554,Z554⟩,(R u76 Z1432 76),(R u76 Z2256 76),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4116,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1566,Z2388,Z3522⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3778,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,Z1076,(R Z1813 u100 100),(R u116 (R Z2697 u100 100) 116)⟩,⟨⟨Z370,Z3954,Z370,Z370⟩,(R u57 Z1242 57),(R Z2035 u56 56),(R u121 Z2944 121)⟩,⟨⟨(R u79 Z645 79),Z4049,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u85 Z1484 85),(R u101 Z2317 101),Z3325⟩,⟨⟨Z920,Z4134,Z920,Z920⟩,(R u79 Z1596 79),(R u79 Z2421 79),Z3578⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1128,(R u101 Z1890 101),(R u120 Z2790 120)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3992,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,(R (R Z1310 u28 28) u58 58),(R u121 Z2100 121),Z3105⟩,⟨⟨Z707,Z4068,Z707,Z707⟩,Z1517,Z2346,Z3418⟩,⟨⟨Z946,Z4153,Z946,Z946⟩,Z1633,(R (R Z2461 u44 44) u64 64),Z3644⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3879,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1170 85),Z1931,(R u120 Z2838 120)⟩,⟨⟨Z512,Z4013,Z512,Z512⟩,Z1388,(R (R Z2191 u44 44) u59 59),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u79 Z770 79),Z4087,(R u79 Z770 79),(R u79 Z770 79)⟩,Z1542,Z2370,Z3491⟩,⟨Z983,(R u101 (R u65 Z1698 65) 101),Z2541,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u116 Z1035 116),(R u36 Z1771 36),(R u116 Z2626 116)⟩,⟨⟨(R Z296 u69 69),Z3941,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1220,(R u101 Z1988 101),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z599 76),Z4035,(R u76 Z599 76),(R u76 Z599 76)⟩,(R u76 Z1437 76),(R u76 Z2265 76),(R Z3258 u128 128)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4121 u60 60),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1580,(R Z2406 u15 15),Z3547⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3784,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1083 21),(R u36 Z1825 36),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z386,Z3959,Z386,Z386⟩,Z1256,(R u120 Z2051 120),(R u121 Z3028 121)⟩,⟨⟨Z651,Z4054,Z651,Z651⟩,Z1501,Z2330,Z3331⟩,⟨⟨Z926,Z4139,Z926,Z926⟩,Z1601,(R u79 Z2427 79),Z3598⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3833,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1133 21),(R u101 Z1895 101),(R u120 Z2794 120)⟩,⟨⟨(R u65 Z450 65),Z3998,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1338 u74 74) u122 122),Z2112,(R u57 Z3117 57)⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4072,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,Z1524,Z2351,Z3425⟩,⟨⟨Z959,Z4159,Z959,Z959⟩,(R Z1653 u80 80),Z2472,Z3654⟩⟩,⟨⟨⟨Z179,Z3883,Z179,Z179⟩,Z1187,(R u101 Z1936 101),(R u120 Z2842 120)⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4017,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,Z1392,Z2202,Z3192⟩,⟨⟨(R (R u79 Z774 79) u80 80),Z4091,(R (R u79 Z774 79) u80 80),(R (R u79 Z774 79) u80 80)⟩,Z1546,Z2374,Z3501⟩,⟨Z989,(R u36 Z1723 36),(R (R Z2563 u52 52) u58 58),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1782,(R u116 Z2677 116)⟩,⟨⟨Z332,Z3945,Z332,Z332⟩,(R u120 Z1224 120),(R u101 Z1998 101),(R u121 Z2936 121)⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u80 80),Z4040,(R (R u76 (R Z612 u74 74) 76) u80 80),(R (R u76 (R Z612 u74 74) 76) u80 80)⟩,(R u21 Z1449 21),(R u37 Z2285 37),(R Z3262 u128 128)⟩,⟨⟨Z897,Z4125,Z897,Z897⟩,(R u79 Z1585 79),(R u79 Z2412 79),Z3566⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3791,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1105 85),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z401 u80 80),Z3983,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u121 Z1274 121),Z2064,(R u121 Z3038 121)⟩,⟨⟨(R Z669 u69 69),Z4058,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1507,Z2336,Z3339⟩,⟨⟨Z930,Z4143,Z930,Z930⟩,Z1614,Z2437,Z3614⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1156 85),(R u101 (R Z1904 u69 69) 101),Z2799⟩,⟨⟨(R u10 Z469 10),Z4002,(R u10 Z469 10),(R u10 Z469 10)⟩,Z1353,(R Z2164 u122 122),(R u121 Z3138 121)⟩,⟨⟨(R u79 Z762 79),Z4077,(R u79 Z762 79),(R u79 Z762 79)⟩,Z1532,Z2359,Z3445⟩,⟨⟨Z969,(R Z4166 u60 60),Z969,Z969⟩,(R (R Z1657 u80 80) u128 128),(R (R Z2485 u80 80) u128 128),Z3661⟩⟩,⟨⟨⟨Z247,Z3899,Z247,Z247⟩,Z1194,(R u101 Z1940 101),Z2858⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4021,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R u76 Z1423 76),Z2219,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z793,(R Z4097 u60 60),Z793,Z793⟩,Z1550,Z2378,Z3509⟩,⟨(R (R Z1011 u28 28) u52 52),(R u36 Z1728 36),(R u116 Z2570 116),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3773,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u85 Z1065 85),Z1809,(R u120 (R u116 Z2684 116) 120)⟩,⟨⟨(R u79 Z343 79),Z3950,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u120 Z1228 120),(R u36 Z2016 36),(R u121 Z2940 121)⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u80 80),Z4044,(R (R u76 (R Z617 u74 74) 76) u80 80),(R (R u76 (R Z617 u74 74) 76) u80 80)⟩,Z1470,(R u101 Z2307 101),Z3319⟩,⟨⟨Z903,(R Z4130 u60 60),Z903,Z903⟩,(R u79 Z1589 79),Z2416,Z3572⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1109 85),(R u37 Z1875 37),Z2771⟩,⟨⟨Z406,Z3987,Z406,Z406⟩,Z1288,(R u57 Z2076 57),(R u116 Z3086 116)⟩,⟨⟨(R u10 Z688 10),Z4063,(R u10 Z688 10),(R u10 Z688 10)⟩,Z1513,Z2342,Z3395⟩,⟨⟨Z941,Z4148,Z941,Z941⟩,(R (R Z1629 u28 28) u64 64),(R (R Z2456 u44 44) u64 64),Z3618⟩⟩,⟨⟨⟨Z153,Z3875,Z153,Z153⟩,(R u85 Z1166 85),(R u37 Z1908 37),Z2826⟩,⟨⟨(R u10 Z479 10),Z4007,(R u10 Z479 10),(R u10 Z479 10)⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2169 u74 74) u122 122),Z3155⟩,⟨⟨(R u79 Z766 79),Z4083,(R u79 Z766 79),(R u79 Z766 79)⟩,Z1538,Z2366,Z3470⟩,⟨Z979,(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57),Z3670⟩⟩,⟨⟨⟨Z286,Z3905,Z286,Z286⟩,(R Z1206 u56 56),(R u37 Z1960 37),(R u120 (R u116 Z2897 116) 120)⟩,⟨⟨(R u76 Z547 76),Z4026,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u76 Z1428 76),Z2250,Z3211⟩,⟨⟨Z830,Z4101,Z830,Z830⟩,Z1557,Z2382,Z3515⟩,⟨(R (R Z1015 u28 28) u52 52),Z1755,Z2586,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3755,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u116 Z1030 116),(R Z1761 u100 100),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z291,Z3913,Z291,Z291⟩,(R u120 Z1217 120),(R u101 Z1985 101),(R u57 Z2924 57)⟩,⟨⟨(R u79 Z555 79),Z4032,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1433,(R u76 Z2259 76),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4117,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1571,Z2390,Z3524⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3780,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1077 21),(R Z1814 u100 100),Z2700⟩,⟨⟨Z374,Z3955,Z374,Z374⟩,(R u57 Z1245 57),(R u120 Z2045 120),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u79 Z647 79),Z4050,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u85 Z1487 85),(R u101 Z2320 101),Z3326⟩,⟨⟨Z921,Z4135,Z921,Z921⟩,Z1597,(R u79 Z2424 79),Z3579⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3824,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1129,(R u101 Z1891 101),(R u120 Z2791 120)⟩,⟨⟨(R u1 Z417 1),Z3995,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1325,(R u121 Z2102 121),(R u57 Z3106 57)⟩,⟨⟨Z717,Z4069,Z717,Z717⟩,Z1518,Z2347,Z3420⟩,⟨⟨Z953,(R Z4156 u60 60),Z953,Z953⟩,Z1634,Z2462,Z3651⟩⟩,⟨⟨⟨Z173,Z3880,Z173,Z173⟩,(R u85 Z1171 85),(R u101 Z1932 101),(R u120 Z2839 120)⟩,⟨⟨Z528,Z4014,Z528,Z528⟩,Z1389,(R (R Z2193 u44 44) u59 59),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R u79 Z771 79) u80 80),Z4088,(R (R u79 Z771 79) u80 80),(R (R u79 Z771 79) u80 80)⟩,Z1543,Z2371,Z3495⟩,⟨Z984,(R u101 (R u65 Z1703 65) 101),Z2548,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1036,(R u36 Z1773 36),Z2646⟩,⟨⟨(R Z298 u69 69),Z3942,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1221 120),(R u101 Z1995 101),(R u57 Z2928 57)⟩,⟨⟨(R u76 Z600 76),Z4036,(R u76 Z600 76),(R u76 Z600 76)⟩,(R u76 Z1439 76),(R u76 Z2268 76),(R Z3259 u128 128)⟩,⟨⟨Z883,Z4122,Z883,Z883⟩,(R u79 Z1582 79),(R Z2408 u15 15),Z3557⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3786,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1085 21),(R u36 Z1831 36),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z392,Z3960,Z392,Z392⟩,(R u121 Z1265 121),Z2052,(R u121 Z3029 121)⟩,⟨⟨(R u79 Z656 79),Z4055,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1503,Z2332,Z3333⟩,⟨⟨Z927,Z4140,Z927,Z927⟩,Z1606,(R u79 Z2428 79),Z3604⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3835,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1140 21),(R u101 Z1896 101),(R u120 Z2795 120)⟩,⟨⟨(R Z455 u74 74),Z3999,(R Z455 u74 74),(R Z455 u74 74)⟩,(R (R Z1339 u74 74) u122 122),Z2117,(R u57 Z3118 57)⟩,⟨⟨(R Z721 u80 80),Z4073,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1527,Z2353,Z3427⟩,⟨⟨Z962,Z4160,Z962,Z962⟩,(R Z1654 u128 128),(R Z2482 u128 128),Z3656⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3884,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1188,(R u101 Z1937 101),Z2850⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4018,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z1393,Z2214,Z3194⟩,⟨⟨(R (R u79 Z775 79) u80 80),Z4092,(R (R u79 Z775 79) u80 80),(R (R u79 Z775 79) u80 80)⟩,Z1547,Z2375,Z3505⟩,⟨Z990,(R u36 Z1724 36),(R (R Z2565 u52 52) u58 58),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1060 85),Z1785,(R u120 (R u116 Z2678 116) 120)⟩,⟨⟨(R u79 Z334 79),Z3946,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1225,(R u101 Z1999 101),(R u121 Z2937 121)⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u80 80),Z4041,(R (R u76 (R Z613 u74 74) 76) u80 80),(R (R u76 (R Z613 u74 74) 76) u80 80)⟩,(R u21 Z1452 21),(R u37 Z2290 37),Z3263⟩,⟨⟨Z898,Z4126,Z898,Z898⟩,Z1586,Z2413,Z3568⟩⟩,⟨⟨⟨Z88,Z3792,Z88,Z88⟩,(R u85 Z1106 85),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z403 u80 80),Z3984,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u121 Z1277 121),(R u57 Z2067 57),(R u121 Z3039 121)⟩,⟨⟨Z671,Z4059,Z671,Z671⟩,Z1510,Z2339,Z3341⟩,⟨⟨Z932,(R Z4145 u60 60),Z932,Z932⟩,Z1620,Z2439,Z3615⟩⟩,⟨⟨⟨Z139,Z3868,Z139,Z139⟩,(R u85 Z1157 85),Z1905,Z2806⟩,⟨⟨(R u10 Z476 10),Z4003,(R u10 Z476 10),(R u10 Z476 10)⟩,Z1358,(R (R Z2166 u74 74) u122 122),(R u121 Z3143 121)⟩,⟨⟨(R u79 Z763 79),Z4078,(R u79 Z763 79),(R u79 Z763 79)⟩,Z1533,Z2361,Z3447⟩,⟨⟨Z970,Z4167,Z970,Z970⟩,(R (R Z1658 u80 80) u128 128),(R (R Z2486 u80 80) u128 128),Z3663⟩⟩,⟨⟨⟨Z262,Z3900,Z262,Z262⟩,Z1196,Z1957,(R u120 (R u116 Z2886 116) 120)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4023,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z1424,Z2220,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z797,(R Z4098 u60 60),Z797,Z797⟩,Z1552,Z2379,Z3510⟩,⟨(R Z1012 u52 52),Z1729,(R u116 Z2571 116),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3774,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1066 85),Z1810,(R u120 (R u116 Z2686 116) 120)⟩,⟨⟨(R u79 Z344 79),Z3951,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1229,(R u36 Z2022 36),(R u121 Z2941 121)⟩,⟨⟨Z618,Z4045,Z618,Z618⟩,(R u85 Z1475 85),(R u101 Z2310 101),Z3321⟩,⟨⟨Z904,Z4131,Z904,Z904⟩,(R u79 Z1591 79),(R u79 Z2417 79),Z3574⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3817,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1110 85),(R u37 Z1879 37),(R Z2775 u56 56)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3988,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R u10 Z1294 10),(R u57 Z2080 57),(R u116 Z3087 116)⟩,⟨⟨Z695,Z4064,Z695,Z695⟩,Z1514,Z2343,Z3399⟩,⟨⟨Z943,Z4149,Z943,Z943⟩,(R Z1630 u64 64),(R Z2457 u44 44),Z3619⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3876,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1167 85),(R u37 Z1910 37),(R Z2829 u56 56)⟩,⟨⟨(R (R u10 Z480 10) u12 12),Z4008,(R (R u10 Z480 10) u12 12),(R (R u10 Z480 10) u12 12)⟩,(R (R Z1366 u28 28) u59 59),Z2170,Z3158⟩,⟨⟨(R u79 Z767 79),Z4084,(R u79 Z767 79),(R u79 Z767 79)⟩,Z1539,Z2367,Z3471⟩,⟨Z980,(R u37 (R u1 Z1677 1) 37),Z2511,Z3672⟩⟩,⟨⟨⟨Z287,Z3907,Z287,Z287⟩,Z1213,(R u37 Z1961 37),(R u120 (R u116 Z2898 116) 120)⟩,⟨⟨(R u76 Z548 76),Z4027,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1429,Z2252,Z3231⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4102,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1558,Z2383,Z3517⟩,⟨Z1021,Z1756,(R Z2592 u122 122),Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u116 Z1031 116),Z1765,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z292,(R Z3915 u60 60),Z292,Z292⟩,(R u120 Z1218 120),(R u101 Z1986 101),(R u57 Z2925 57)⟩,⟨⟨(R u79 Z556 79),Z4033,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u76 Z1434 76),Z2261,(R Z3237 u59 59)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4118,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z1577 u15 15),Z2394,Z3525⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3782,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1078 21),(R u36 Z1819 36),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z378,Z3956,Z378,Z378⟩,(R u57 Z1248 57),Z2046,(R u121 Z3026 121)⟩,⟨⟨(R u79 Z648 79),Z4051,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1496,Z2325,Z3327⟩,⟨⟨Z923,Z4136,Z923,Z923⟩,(R u79 Z1598 79),Z2425,Z3589⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3825,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1130 21),(R u101 Z1892 101),(R u120 Z2792 120)⟩,⟨⟨(R u65 Z446 65),Z3996,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1336 u122 122),(R u121 Z2106 121),(R u57 Z3111 57)⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4070,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,Z1519,Z2348,Z3422⟩,⟨⟨Z954,(R Z4157 u60 60),Z954,Z954⟩,Z1637,Z2463,Z3652⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3881,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1180,(R u101 Z1933 101),(R u120 Z2840 120)⟩,⟨⟨Z532,Z4015,Z532,Z532⟩,Z1390,(R (R Z2194 u44 44) u59 59),(R Z3183 u58 58)⟩,⟨⟨(R (R u79 Z772 79) u80 80),Z4089,(R (R u79 Z772 79) u80 80),(R (R u79 Z772 79) u80 80)⟩,Z1544,Z2372,Z3496⟩,⟨Z985,(R u101 (R u65 Z1704 65) 101),Z2560,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1044 21),(R u36 Z1774 36),(R u120 (R u116 Z2674 116) 120)⟩,⟨⟨Z300,Z3943,Z300,Z300⟩,Z1222,(R u101 Z1996 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u76 Z601 76),Z4037,(R u76 Z601 76),(R u76 Z601 76)⟩,(R u76 Z1440 76),(R Z2270 u100 100),(R Z3260 u128 128)⟩,⟨⟨Z894,Z4123,Z894,Z894⟩,Z1583,Z2409,Z3563⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3787,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1103 85),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z395,Z3981,Z395,Z395⟩,(R u121 Z1268 121),(R u120 Z2053 120),(R u121 Z3036 121)⟩,⟨⟨(R u79 Z657 79),Z4056,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1504,Z2333,Z3335⟩,⟨⟨Z928,Z4141,Z928,Z928⟩,Z1608,Z2429,Z3610⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1142 21),(R u101 Z1898 101),Z2797⟩,⟨⟨(R u10 Z465 10),Z4000,(R u10 Z465 10),(R u10 Z465 10)⟩,(R (R Z1340 u74 74) u122 122),(R u10 Z2135 10),(R u121 Z3132 121)⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4074,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,Z1529,Z2356,Z3428⟩,⟨⟨Z967,Z4161,Z967,Z967⟩,(R (R Z1655 u80 80) u128 128),(R Z2483 u80 80),Z3658⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3885,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1190,(R u101 Z1938 101),Z2851⟩,⟨⟨(R u76 Z541 76),Z4019,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1421,Z2217,Z3204⟩,⟨⟨Z791,Z4093,Z791,Z791⟩,Z1548,Z2376,Z3506⟩,⟨Z992,(R u36 Z1726 36),(R (R Z2567 u52 52) u58 58),Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3764,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1062 85),Z1791,(R u120 (R u116 Z2680 116) 120)⟩,⟨⟨(R u79 Z335 79),Z3947,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u120 Z1226 120),Z2009,(R u121 Z2938 121)⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u80 80),Z4042,(R (R u76 (R Z614 u74 74) 76) u80 80),(R (R u76 (R Z614 u74 74) 76) u80 80)⟩,(R u21 Z1458 21),Z2299,Z3317⟩,⟨⟨Z899,Z4127,Z899,Z899⟩,(R u79 Z1587 79),Z2414,Z3569⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3810,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1107 85),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2753⟩,⟨⟨(R Z404 u80 80),Z3985,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u121 Z1280 121),(R u57 Z2070 57),(R u121 Z3040 121)⟩,⟨⟨(R u10 Z677 10),Z4060,(R u10 Z677 10),(R u10 Z677 10)⟩,Z1511,Z2340,Z3352⟩,⟨⟨Z933,Z4146,Z933,Z933⟩,(R Z1627 u28 28),Z2444,Z3616⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,(R u85 Z1158 85),(R u37 Z1906 37),Z2823⟩,⟨⟨(R u10 Z477 10),Z4004,(R u10 Z477 10),(R u10 Z477 10)⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2167 u74 74) u122 122),(R u121 Z3144 121)⟩,⟨⟨(R u79 Z764 79),Z4081,(R u79 Z764 79),(R u79 Z764 79)⟩,Z1536,Z2362,Z3449⟩,⟨Z971,Z1659,(R (R Z2487 u80 80) u128 128),Z3665⟩⟩,⟨⟨⟨Z284,Z3901,Z284,Z284⟩,Z1199,Z1958,(R u120 Z2889 120)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4024,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R u76 Z1426 76),Z2221,(R Z3209 u122 122)⟩,⟨⟨(R (R Z798 u12 12) u15 15),Z4099,(R (R Z798 u12 12) u15 15),(R (R Z798 u12 12) u15 15)⟩,Z1553,Z2380,Z3512⟩,⟨(R (R Z1013 u28 28) u52 52),Z1732,(R u116 Z2580 116),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3775,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1068 85),Z1811,(R u116 Z2688 116)⟩,⟨⟨(R u79 Z346 79),Z3952,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1235,(R u36 Z2024 36),(R u121 Z2942 121)⟩,⟨⟨(R (R Z639 u5 5) u15 15),(R Z4047 u60 60),(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,(R u85 Z1478 85),(R u101 Z2311 101),Z3322⟩,⟨⟨Z906,Z4132,Z906,Z906⟩,Z1592,(R u79 Z2418 79),Z3575⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3820,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1111 85),(R u37 (R Z1888 u5 5) 37),(R Z2776 u56 56)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3989,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R u10 Z1296 10),(R u121 Z2093 121),(R u116 Z3098 116)⟩,⟨⟨Z705,Z4065,Z705,Z705⟩,Z1515,Z2344,Z3412⟩,⟨⟨Z944,(R Z4151 u60 60),Z944,Z944⟩,(R (R Z1631 u28 28) u64 64),(R (R Z2458 u44 44) u64 64),Z3620⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3877,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1168 85),(R u37 Z1911 37),(R Z2830 u56 56)⟩,⟨⟨(R (R u10 Z481 10) u12 12),(R Z4011 u60 60),(R (R u10 Z481 10) u12 12),(R (R u10 Z481 10) u12 12)⟩,(R Z1367 u59 59),Z2185,Z3166⟩,⟨⟨(R u79 Z768 79),Z4085,(R u79 Z768 79),(R u79 Z768 79)⟩,Z1540,Z2368,Z3473⟩,⟨Z981,(R u37 (R u1 Z1678 1) 37),(R u121 Z2516 121),Z3689⟩⟩,⟨⟨⟨Z288,Z3908,Z288,Z288⟩,Z1214,(R u37 Z1969 37),(R u120 (R u116 Z2904 116) 120)⟩,⟨⟨(R u79 Z550 79),Z4028,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u76 Z1430 76),(R u76 Z2253 76),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4114,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1560,Z2385,Z3519⟩,⟨(R u116 Z1022 116),Z1757,Z2594,Z3742⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
