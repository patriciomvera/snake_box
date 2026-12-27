import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2755665 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3391845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528357437477) (lf 6778626117) (lf 13208337187768711561254)) (node (node (lf 110512261111943) (lf 13087473688) (lf 110512261111943) (lf 110512261111943)) (lf 10994736881380318609442) (lf 1794243) (lf 16040927409)) (node (node (lf 810733704834072708) (lf 109963242962996) (lf 810733704834072708) (lf 810733704834072708)) (lf 12953460881) (lf 6107619411) (lf 3195139)) (node (node (lf 8117288054694580748428) (lf 15033262176) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557138589) (lf 12913288357932669026382) (lf 3359031))) (node (node (node (lf 9592613182895642705925) (lf 3285391) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 8412490009117514285188) (lf 56630151012359) (lf 15638257893)) (node (node (lf 86321394720901) (lf 13087506460) (lf 86321394720901) (lf 86321394720901)) (lf 12685025453) (lf 15906611405) (lf 1007699)) (node (node (lf 14429659287) (lf 126456051843126) (lf 14429659287) (lf 14429659287)) (lf 12148056213) (lf 119311441649815) (lf 3244301)) (node (node (lf 14966841487) (lf 17047576702) (lf 14966841487) (lf 14966841487)) (lf 11732696719070832541742) (lf 17114587351) (lf 3506497))) (node (node (node (lf 2617434119) (lf 3506557) (lf 2617434119) (lf 2617434119)) (lf 127005338443943) (lf 8486466157489704943750) (lf 9150634525732254580904)) (node (node (lf 927837190414786694) (lf 1335363) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449600047) (lf 13893165199) (lf 8523833403)) (node (node (lf 153933775577110) (lf 13422362691) (lf 153933775577110) (lf 153933775577110)) (lf 104465886920854) (lf 136904298930329) (lf 3522845)) (node (lf 53330676293657) (lf 17114325167) (lf 123709622460577) (lf 3244363))) (node (node (node (lf 40133852209159) (lf 9664225296) (lf 40133852209159) (lf 40133852209159)) (lf 10920940888539839889416) (lf 8560262142083443769540) (lf 69826438291535)) (node (node (lf 7674638256168252833928) (lf 100066832859176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11215841098488869093392) (lf 123709085573265) (lf 140754602934462)) (node (node (lf 12550643867) (lf 123158724870216) (lf 12550643867) (lf 12550643867)) (lf 4094124085) (lf 122060556427418) (lf 3162411)) (node (lf 123705863938201) (lf 9445602264933595480224) (lf 13134568226422340206660) (lf 3473751)))) (node (node (node (node (lf 1597573) (lf 3539301) (lf 1597573) (lf 1597573)) (lf 55528894341157) (lf 112713432342661) (lf 130857454854342)) (node (node (lf 92919001325701) (lf 125354526933016) (lf 92919001325701) (lf 92919001325701)) (lf 1532079) (lf 5436448837) (lf 17248919785)) (node (node (lf 30238247673863) (lf 126455917625396) (lf 30238247673863) (lf 30238247673863)) (lf 3959873587) (lf 22817685572) (lf 3260675)) (node (node (lf 10805797015) (lf 126459138850916) (lf 10805797015) (lf 10805797015)) (lf 864795044787617948) (lf 15101321435) (lf 3506487))) (node (node (node (lf 13221568645) (lf 3391859) (lf 13221568645) (lf 13221568645)) (lf 56628003282983) (lf 98531217821735768159698950) (lf 15638257833)) (node (node (lf 95118293049477) (lf 125354795368476) (lf 95118293049477) (lf 95118293049477)) (lf 11611185293) (lf 5436465223) (lf 679987)) (node (node (lf 12282159251) (lf 139650191573046) (lf 12282159251) (lf 12282159251)) (lf 34638307680279) (lf 122060287959190) (lf 3277079)) (node (lf 999903581619568782) (lf 106115691372719) (lf 193520556818512) (lf 3293509))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (lf 127005875364007) (lf 44535120453641) (lf 1007723)) (node (node (lf 44533509398541) (lf 14362632278) (lf 44533509398541) (lf 44533509398541)) (lf 12819226791) (lf 1712209) (lf 25502367804)) (node (node (lf 119307280507017) (lf 15033172035) (lf 119307280507017) (lf 119307280507017)) (lf 4228341787) (lf 1117015867454570648) (lf 3178789)) (node (lf 10805813401) (lf 35738356260897) (lf 9445746397716005126304) (lf 3211601))) (node (node (node (lf 22541666164741) (lf 123154966773776) (lf 22541666164741) (lf 22541666164741)) (lf 92919941079177) (lf 8560262142083443769480) (lf 17114718439)) (node (node (lf 10134659219) (lf 109962437656616) (lf 10134659219) (lf 10134659219)) (lf 106114751783057) (lf 114912724066449) (lf 141304358969569)) (node (node (lf 120409073885339) (lf 15772221512) (lf 120409073885339) (lf 120409073885339)) (lf 4362575925) (lf 123160135155868) (lf 3309867)) (node (lf 106113677861009) (lf 565315) (lf 13134568226422339960868) (lf 3211615)))) (node (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (lf 99517413531813) (lf 1026932878448541828) (lf 1071984270166769830)) (node (node (lf 110511187435657) (lf 16644243480) (lf 110511187435657) (lf 110511187435657)) (lf 3288703013) (lf 5167947789) (lf 17248690353)) (node (node (lf 47832446984199) (lf 139650057355316) (lf 47832446984199) (lf 47832446984199)) (lf 33538661834789) (lf 52232641372183) (lf 3416479)) (node (node (lf 14966841505) (lf 139653278580836) (lf 14966841505) (lf 14966841505)) (lf 69823350956091) (lf 140202833862863) (lf 3211583))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (lf 30239724199943) (lf 118210990497927) (lf 16712016101)) (node (node (lf 918828892453707908) (lf 139648446742556) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218125) (lf 7449731143) (lf 1876149)) (node (node (lf 14429642887) (lf 117660629778496) (lf 14429642887) (lf 14429642887)) (lf 1396146124410372118) (lf 123709622509769) (lf 3473689)) (node (lf 18143888220177) (lf 140200686117039) (lf 1585320401457250336) (lf 3375433))) (node (node (node (lf 13355835527) (lf 3539327) (lf 13355835527) (lf 13355835527)) (lf 8486322021408760414342) (lf 12101424440460528091144) (lf 7315693645)) (node (node (lf 114908697059465) (lf 15302156388) (lf 114908697059465) (lf 114908697059465)) (lf 16040452239) (lf 53331750395921) (lf 69826438225983)) (node (node (lf 7969714099905612644488) (lf 15435874371) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819341499) (lf 6376087635) (lf 3309863)) (node (lf 10805780625) (lf 1441187619047702560) (lf 106993846205060452603936802) (lf 3391829))) (node (node (node (lf 40133852274697) (lf 85772107743256) (lf 40133852274697) (lf 40133852274697)) (lf 8560081976655523119240) (lf 12175328519692063703106) (lf 17114718383)) (node (node (lf 86321931657363) (lf 11275165736) (lf 86321931657363) (lf 86321931657363)) (lf 97318390276241) (lf 15101206729) (lf 141304358772929)) (node (node (lf 1279055281669775386) (lf 125358687682646) (lf 1279055281669775386) (lf 1279055281669775386)) (lf 33538661785629) (lf 53332690034775) (lf 3326257)) (node (lf 303139) (lf 1614019) (lf 61029942616135) (lf 3375457)))) (node (node (node (node (lf 872488965) (lf 3178861) (lf 872488965) (lf 872488965)) (lf 125906229469349) (lf 56630687899719) (lf 57731273269289)) (node (node (lf 15944059559941) (lf 98966515908636) (lf 15944059559941) (lf 15944059559941)) (lf 7315234853) (lf 15906513101) (lf 1153052362329948336)) (node (node (lf 100615582834835) (lf 109963377180726) (lf 100615582834835) (lf 100615582834835)) (lf 169328347856932) (lf 1540282755446259734) (lf 3514795)) (node (node (lf 14966546575) (lf 139653412798566) (lf 14966546575) (lf 14966546575)) (lf 69823216705591) (lf 14967070935) (lf 3375425))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (lf 88859811084653856798556166) (lf 127008023044231) (lf 16712016073)) (node (node (lf 13892722831) (lf 12080930868) (lf 13892722831) (lf 13892722831)) (lf 4228259887) (lf 16040730831) (lf 1040507)) (node (node (lf 1253401) (lf 12885778496) (lf 1253401) (lf 1253401)) (lf 104465886920854) (lf 119311441666201) (lf 3277083)) (node (lf 53328528777233) (lf 17114325179) (lf 123710025179297) (lf 3490121))) (node (node (node (lf 7305658333200028598407) (lf 92368640737296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 22542605918217) (lf 110514274869385) (lf 15906676909)) (node (node (lf 7674566190327676371080) (lf 2031779) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416622097) (lf 123709085573321) (lf 1720444884026638398)) (node (node (lf 972865490711117960) (lf 2031811) (lf 972865490711117960) (lf 972865490711117960)) (lf 1548349) (lf 12765696389844703002650) (lf 3424553)) (node (lf 15100813457) (lf 141300197744817) (lf 59930162520101) (lf 3539285))) (node (node (node (lf 92918464454791) (lf 98966247473176) (lf 92918464454791) (lf 92918464454791)) (lf 385069) (lf 1925325) (lf 9372022478413690945710)) (node (node (lf 99516339658901) (lf 100067638165556) (lf 99516339658901) (lf 99516339658901)) (lf 11879686289) (lf 8265082710607389065360) (lf 17248821441)) (node (node (lf 103914386186389) (lf 16644751446) (lf 103914386186389) (lf 103914386186389)) (lf 106115557187765) (lf 69825498701903) (lf 3424565)) (node (lf 1351843) (lf 55530505183301) (lf 61029808365607) (lf 3514795))))) (node (node (node (node (node (lf 1106053) (lf 3424613) (lf 1106053) (lf 1106053)) (lf 29139809902597) (lf 6778560517) (lf 13208364209366475784230)) (node (node (lf 84122371432581) (lf 109961363914776) (lf 84122371432581) (lf 84122371432581)) (lf 1433773) (lf 1925339) (lf 17248936145)) (node (node (lf 1237015) (lf 117659824472116) (lf 1237015) (lf 1237015)) (lf 3691421747) (lf 5839151123) (lf 3219847)) (node (node (lf 8117414157133615939732) (lf 15772418144) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557073053) (lf 12913288357382577635406) (lf 3408183))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (lf 8412526040113556504708) (lf 56630687883271) (lf 136904835916005)) (node (node (lf 95117487743109) (lf 109961632350236) (lf 95117487743109) (lf 95117487743109)) (lf 11879686285) (lf 14832738445) (lf 1007667)) (node (node (lf 100615582834823) (lf 12214689846) (lf 100615582834823) (lf 100615582834823)) (lf 103366241058964) (lf 122609976533143) (lf 3326221)) (node (node (lf 855771900466610318) (lf 17047683198) (lf 855771900466610318) (lf 855771900466610318)) (lf 106115691405495) (lf 17114587343) (lf 3522881))) (node (node (node (lf 4764917767) (lf 3539325) (lf 4764917767) (lf 4764917767)) (lf 100616656707719) (lf 1646665) (lf 893035)) (node (node (lf 1187857) (lf 13422362659) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 14966972559) (lf 8255283261)) (node (node (lf 153933305790472) (lf 13423370312) (lf 153933305790472) (lf 153933305790472)) (lf 1531963) (lf 136903761928345) (lf 3211553)) (node (lf 53330676293649) (lf 9371810785588751548590) (lf 9445746397716005191888) (lf 3293515))) (node (node (node (lf 40134925950983) (lf 13087408144) (lf 40134925950983) (lf 40134925950983)) (lf 10920940892388331929608) (lf 7969930299079227113608) (lf 69826438291503)) (node (node (lf 1204243) (lf 105564391079976) (lf 1204243) (lf 1204243)) (lf 11215908654132681342992) (lf 14027448465) (lf 1153061708313116862)) (node (node (lf 14698127515) (lf 125357748158536) (lf 14698127515) (lf 14698127515)) (lf 4094124061) (lf 123709890977949) (lf 3195179)) (node (lf 106113677893777) (lf 1153027620231053472) (lf 13134568226422340206628) (lf 3490135)))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (lf 55528894275589) (lf 125907571875973) (lf 130857454854310)) (node (node (lf 110511187370117) (lf 126454038577176) (lf 110511187370117) (lf 110511187370117)) (lf 1925295) (lf 7315529805) (lf 17248919761)) (node (node (lf 47830433718279) (lf 12080472116) (lf 47830433718279) (lf 47830433718279)) (lf 3691405331) (lf 22817685572) (lf 3293443)) (node (node (lf 10805764239) (lf 15301697636) (lf 10805764239) (lf 10805764239)) (lf 851282596235411612) (lf 123710025162959) (lf 3522871))) (node (node (node (lf 10000375941) (lf 3506547) (lf 10000375941) (lf 10000375941)) (lf 30239321546759) (lf 118211393167559) (lf 136904835915977)) (node (node (lf 112710479093893) (lf 126454307012636) (lf 112710479093893) (lf 112710479093893)) (lf 15906218149) (lf 6376005711) (lf 1666398938913718322)) (node (node (lf 14429642899) (lf 12885450816) (lf 14429642899) (lf 14429642899)) (lf 34638307581975) (lf 118761685827734) (lf 3375385)) (node (lf 999903581619536014) (lf 12953575607) (lf 1585320401457250336) (lf 3211591))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (lf 127005875298439) (lf 44535120437257) (lf 1941739)) (node (node (lf 26940249612297) (lf 15033172003) (lf 26940249612297) (lf 26940249612297)) (lf 11745419407) (lf 53331750412361) (lf 208915397443644)) (node (node (lf 119307280490633) (lf 15033983072) (lf 119307280490633) (lf 119307280490633)) (lf 8254906427) (lf 1117012018962432152) (lf 3227941)) (node (lf 10805813393) (lf 35738221944865) (lf 9445746397715736690848) (lf 3293521))) (node (node (node (lf 40133852209157) (lf 125353990062096) (lf 40133852209157) (lf 40133852209157)) (lf 128104447385737) (lf 8560262142083443753096) (lf 16040911055)) (node (node (lf 10403094675) (lf 117659019165736) (lf 10403094675) (lf 10403094675)) (lf 12953460911) (lf 15101206733) (lf 141304358969537)) (node (node (lf 14698373275) (lf 16644636744) (lf 14698373275) (lf 14698373275)) (lf 35738221912093) (lf 121510666272924) (lf 3326251)) (node (lf 123705863905425) (lf 581699) (lf 1062977070777794724) (lf 3293535)))) (node (node (node (node (lf 1597587) (lf 3506535) (lf 1597587) (lf 1597587)) (lf 95119098552453) (lf 1630279) (lf 1908841)) (node (node (lf 110512261177481) (lf 139648178307096) (lf 110512261177481) (lf 110512261177481)) (lf 4094042157) (lf 7315496973) (lf 1153052362330144976)) (node (node (lf 10256777027746147745798) (lf 105565330604086) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1387141674136125476) (lf 1540282755446358086) (lf 3449251)) (node (node (lf 10403111055) (lf 15435915366) (lf 10403111055) (lf 10403111055)) (lf 35738356211759) (lf 15101321423) (lf 3277119))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (lf 56628540203047) (lf 127007083520135) (lf 15638241481)) (node (node (lf 1171471) (lf 11274616867) (lf 1171471) (lf 1171471)) (lf 8707709976289488437388) (lf 7449862223) (lf 17249018073)) (node (node (lf 14429905047) (lf 123158187999296) (lf 14429905047) (lf 14429905047)) (lf 1396149973036613654) (lf 136904298930391) (lf 3490073)) (node (lf 35736342732825) (lf 17114341567) (lf 193520556703776) (lf 3408201))) (node (node (node (lf 11208417415) (lf 83572547584016) (lf 11208417415) (lf 11208417415)) (lf 8486322024707295297670) (lf 12101532526851584983048) (lf 7315693613)) (node (node (lf 114909770817679) (lf 15436374118) (lf 114909770817679) (lf 114909770817679)) (lf 8781505959783715618958) (lf 53331750363153) (lf 1720444884832075870)) (node (node (lf 972865490711134356) (lf 15436636262) (lf 972865490711134356) (lf 972865490711134356)) (lf 12685107355) (lf 8255168603) (lf 3326247)) (node (lf 12953329817) (lf 11806208975238779502624) (lf 1876069) (lf 3424597))) (node (node (node (lf 40134926016521) (lf 10200834072) (lf 40134926016521) (lf 40134926016521)) (lf 1044928033423917192) (lf 1695949) (lf 16040714415)) (node (node (lf 99516071190675) (lf 15771959336) (lf 99516071190675) (lf 99516071190675)) (lf 11879686313) (lf 123709085524113) (lf 17249018081)) (node (node (lf 10478020867438799962124) (lf 126458199326806) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 4094074925) (lf 69825498701915) (lf 3227955)) (node (lf 319523) (lf 1630403) (lf 61029942616103) (lf 3408225)))) (node (node (node (node (lf 2483101701) (lf 3244397) (lf 2483101701) (lf 2483101701)) (lf 125905424130181) (lf 47833655336967) (lf 57731139051561)) (node (node (lf 24740957921293) (lf 100066027552796) (lf 24740957921293) (lf 24740957921293)) (lf 7315365933) (lf 14832738501) (lf 1153052362061512880)) (node (node (lf 118207768879251) (lf 117659958689846) (lf 118207768879251) (lf 118207768879251)) (lf 1387141674136125476) (lf 12617996332616565440534) (lf 3547567)) (node (node (lf 14966841499) (lf 2031723) (lf 14966841499) (lf 14966841499)) (lf 69823216672815) (lf 17114587355) (lf 3408193))) (node (node (node (lf 1543577607) (lf 3416479) (lf 1543577607) (lf 1543577607)) (lf 88859811120685952352403462) (lf 7896134315035445444742) (lf 16712016041)) (node (node (lf 11745222791) (lf 12215148598) (lf 11745222791) (lf 11745222791)) (lf 7449485359) (lf 14027448463) (lf 1007707)) (node (node (lf 18143619768329) (lf 15772155968) (lf 18143619768329) (lf 18143619768329)) (lf 12752183462) (lf 136903762043033) (lf 3293467)) (node (lf 53330676293661) (lf 12819292335) (lf 123709890961617) (lf 3539273))) (node (node (node (lf 1122313) (lf 98965710602256) (lf 1122313) (lf 1122313)) (lf 57727649128487) (lf 119311039013063) (lf 15906480301)) (node (node (lf 7674638247921714299016) (lf 17046683683) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416605737) (lf 14027448521) (lf 141304358756543)) (node (node (lf 1269787) (lf 17046683715) (lf 1269787) (lf 1269787)) (lf 35738222026805) (lf 14967087323) (lf 3457321)) (node (lf 15101075617) (lf 869299194305052832) (lf 59930430971973) (lf 3359063))) (node (node (node (lf 110510650499207) (lf 100065759117336) (lf 110510650499207) (lf 110510650499207)) (lf 483373) (lf 1695939) (lf 16040960233)) (node (node (lf 99516071190661) (lf 105565196386356) (lf 99516071190661) (lf 99516071190661)) (lf 106114751733905) (lf 712787) (lf 1157564758855778496)) (node (node (lf 103914386186381) (lf 139652339056726) (lf 103914386186381) (lf 103914386186381)) (lf 106115557187741) (lf 69825364451415) (lf 3473717)) (node (lf 1368227) (lf 6778593349) (lf 61029808136231) (lf 3539297))))) (node (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (lf 55528894308389) (lf 97926681079912863791333380) (lf 128108608413863)) (node (node (lf 92918464454789) (lf 117657945423896) (lf 92918464454789) (lf 92918464454789)) (lf 1532077) (lf 1053962173398220994) (lf 17248936113)) (node (node (lf 30238247673875) (lf 123157382692916) (lf 30238247673875) (lf 30238247673875)) (lf 3959857203) (lf 22817685572) (lf 3227907)) (node (node (lf 8117414157133615939724) (lf 16644833376) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103915996946589) (lf 123710025195735) (lf 3424567))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 98530627489893313900199942) (lf 16712016103)) (node (node (lf 95118293082253) (lf 117658213859356) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 15906480269) (lf 811091)) (node (node (lf 118207768879239) (lf 15772074038) (lf 118207768879239) (lf 118207768879239)) (lf 1499191) (lf 122060287959238) (lf 3522833)) (node (lf 999887088542466190) (lf 12953575611) (lf 9371954918371161194702) (lf 3547567))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (lf 127005875314855) (lf 44535120453701) (lf 909419)) (node (node (lf 26939175837705) (lf 13423108168) (lf 26939175837705) (lf 26939175837705)) (lf 12819243183) (lf 16040714383) (lf 25502367852)) (node (node (lf 1261025489527685128) (lf 14362001475) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 4228358203) (lf 1117015867454570696) (lf 3293473)) (node (lf 10625612834976674545680) (lf 1581121) (lf 8302034753247350751392) (lf 3342667))) (node (node (node (lf 13745036271621) (lf 109960827043856) (lf 13745036271621) (lf 13745036271621)) (lf 10920940892388331913224) (lf 8560226109437932765320) (lf 13503516619794991923246)) (node (node (lf 1812127763) (lf 11274838056) (lf 1812127763) (lf 1812127763)) (lf 106114751783081) (lf 123709085556937) (lf 140203706269886)) (node (node (lf 102814874558611) (lf 126457259802696) (lf 102814874558611) (lf 102814874558611)) (lf 35738221977645) (lf 123709890863261) (lf 3244331)) (node (lf 123705863938193) (lf 1153027620096835744) (lf 13134550210374361710628) (lf 3539287)))) (node (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (lf 88253503491431971867082756) (lf 918844288368394372) (lf 1071984270166769830)) (node (node (lf 110512261111941) (lf 10201423896) (lf 110512261111941) (lf 110512261111941)) (lf 1053944579064430754) (lf 5436448781) (lf 17248886993)) (node (node (lf 47832447000599) (lf 15772057652) (lf 47832447000599) (lf 47832447000599)) (lf 92484965266054652776169490) (lf 2785348) (lf 3326211)) (node (node (lf 12819112087) (lf 15772450916) (lf 12819112087) (lf 12819112087)) (lf 1564735) (lf 140202833862871) (lf 3359035))) (node (node (node (lf 11074117765) (lf 3539315) (lf 11074117765) (lf 11074117765)) (lf 56628540153895) (lf 127007486189767) (lf 136904835915945)) (node (node (lf 112711552966797) (lf 10469859356) (lf 112711552966797) (lf 112711552966797)) (lf 12684992653) (lf 7449747535) (lf 2040037)) (node (node (lf 118209782145171) (lf 13087801408) (lf 118209782145171) (lf 118209782145171)) (lf 1396149973036711974) (lf 999917878962077846) (lf 3408153)) (node (lf 999903581216882830) (lf 140200686117047) (lf 193520556818464) (lf 3227975))) (node (node (node (lf 13355786375) (lf 3473791) (lf 13355786375) (lf 13355786375)) (lf 6715398561535624495238) (lf 57729796874249) (lf 1958123)) (node (node (lf 44533509398537) (lf 15033720928) (lf 44533509398537) (lf 44533509398537)) (lf 16040452263) (lf 53331750412305) (lf 25502253116)) (node (node (lf 119307817394313) (lf 15301640259) (lf 119307817394313) (lf 119307817394313)) (lf 8254873627) (lf 1117015867454455960) (lf 3211559)) (node (lf 12953329821) (lf 11806208975238779502624) (lf 9445746396616225063072) (lf 3342673))) (node (node (node (lf 40134925950981) (lf 16644177936) (lf 40134925950981) (lf 40134925950981)) (lf 792726454291169416) (lf 745549) (lf 16040911023)) (node (node (lf 10403111059) (lf 123156577386536) (lf 10403111059) (lf 10403111059)) (lf 11879702673) (lf 123709085556881) (lf 17249067233)) (node (node (lf 981886983818403986) (lf 139651399532616) (lf 981886983818403986) (lf 981886983818403986)) (lf 4362575917) (lf 123160135041180) (lf 3178801)) (node (lf 123708011454617) (lf 680003) (lf 1892455) (lf 3318163)))) (node (node (node (node (lf 873787397950718084) (lf 3539303) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692598437) (lf 47834058006599) (lf 57731273498697)) (node (node (lf 110512261243017) (lf 10940022812) (lf 110512261243017) (lf 110512261243017)) (lf 3288702989) (lf 14027432133) (lf 1153052362330144944)) (node (node (lf 10256777044238822162438) (lf 12214362166) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1387141674136125476) (lf 1540282755446358038) (lf 3457285)) (node (node (lf 12819062935) (lf 15772467302) (lf 12819062935) (lf 12819062935)) (lf 69823350956087) (lf 17114603743) (lf 3309887))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (lf 56628540137479) (lf 127008023109831) (lf 15638241449)) (node (node (lf 9731956871) (lf 11275624488) (lf 9731956871) (lf 9731956871)) (lf 1433647) (lf 14027448519) (lf 16712016089)) (node (node (lf 118209782145159) (lf 125357211287616) (lf 118209782145159) (lf 118209782145159)) (lf 11437260579116744491030) (lf 123709622509721) (lf 3522841)) (node (lf 53328528777241) (lf 12819325111) (lf 141302345490653) (lf 3424585))) (node (node (node (lf 13355901063) (lf 85771570872336) (lf 13355901063) (lf 13355901063)) (lf 1384489) (lf 12101532530700077023240) (lf 13429720636300764741676)) (node (node (lf 114909770817673) (lf 1335403) (lf 114909770817673) (lf 114909770817673)) (lf 1450033) (lf 12396576851988690042896) (lf 1720444884832075838)) (node (node (lf 972861642219094152) (lf 1925187) (lf 972861642219094152) (lf 972861642219094152)) (lf 12819325083) (lf 6376087579) (lf 3375401)) (node (lf 15100813465) (lf 1441187619047604256) (lf 57731139264549) (lf 3473749))) (node (node (node (lf 40134926082057) (lf 10939990040) (lf 40134926082057) (lf 40134926082057)) (lf 1044931881915957384) (lf 1679555) (lf 140203773452495)) (node (node (lf 99516339626131) (lf 16644374568) (lf 99516339626131) (lf 99516339626131)) (lf 106114751766673) (lf 14027399313) (lf 17249018049)) (node (node (lf 1279055281468424204) (lf 14362173526) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 4094074909) (lf 53332690001999) (lf 3375413)) (node (lf 417827) (lf 1613893) (lf 57731273252903) (lf 3440993)))) (node (node (node (node (lf 4630585349) (lf 3309933) (lf 4630585349) (lf 4630585349)) (lf 99517413499013) (lf 56629748359175) (lf 1621353597059760200)) (node (node (lf 42333143965709) (lf 105563585773596) (lf 42333143965709) (lf 42333143965709)) (lf 7315234829) (lf 15906480325) (lf 1153051262549885104)) (node (node (lf 10268893319) (lf 123157516910646) (lf 10268893319) (lf 10268893319)) (lf 169328817643556) (lf 122610110881991) (lf 3383707)) (node (node (lf 12819030159) (lf 2031851) (lf 12819030159) (lf 12819030159)) (lf 11732417495893935570990) (lf 140202699579599) (lf 3440961))) (node (node (node (lf 2617319431) (lf 3441021) (lf 2617319431) (lf 2617319431)) (lf 100617059377319) (lf 8486430125394151096454) (lf 15638012073)) (node (node (lf 13892706439) (lf 12885426211) (lf 13892706439) (lf 13892706439)) (lf 4228243495) (lf 14966972615) (lf 1007675)) (node (node (lf 1261025489527685128) (lf 16644571200) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12752183446) (lf 136904298930377) (lf 3440925)) (node (lf 35736342700049) (lf 140200551833775) (lf 141302345474257) (lf 3162443))) (node (node (node (lf 13745036271623) (lf 100065222246416) (lf 13745036271623) (lf 13745036271623)) (lf 10920688686960707141640) (lf 119310502125705) (lf 1067481769849749676)) (node (node (lf 7674638256168252850316) (lf 17046986878) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416605713) (lf 114912858284177) (lf 140754603065566)) (node (node (lf 1270064576834265106) (lf 17047249022) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 35738222026781) (lf 14832853147) (lf 3506473)) (node (lf 88521223381137) (lf 1153027620231151792) (lf 59930430971941) (lf 3408215))) (node (node (node (lf 92919001325703) (lf 105563317338136) (lf 92919001325703) (lf 92919001325703)) (lf 483375) (lf 1794255) (lf 16040960209)) (node (node (lf 99516339626117) (lf 12080144436) (lf 99516339626117) (lf 99516339626117)) (lf 12953460905) (lf 745555) (lf 3162371)) (node (node (lf 88521223348365) (lf 125359358771296) (lf 88521223348365) (lf 88521223348365)) (lf 103916399665309) (lf 69825364418639) (lf 3506485)) (node (lf 1351717) (lf 4899512325) (lf 13208364209916567371846) (lf 3342691))))) (node (node (node (node (node (lf 1335429) (lf 3506533) (lf 1335429) (lf 1335429)) (lf 55528088969221) (lf 125907840344261) (lf 131407143297191)) (node (node (lf 110510650499205) (lf 123155503644696) (lf 110510650499205) (lf 110510650499205)) (lf 1433763) (lf 1679437) (lf 16040730801)) (node (node (lf 47830433718291) (lf 125356405981236) (lf 47830433718291) (lf 47830433718291)) (lf 3557187603) (lf 2785362) (lf 3252619)) (node (node (lf 8117414157133615890572) (lf 139653010145376) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 864795044787683500) (lf 140202833862875) (lf 3473719))) (node (node (node (lf 11074084997) (lf 3359091) (lf 11074084997) (lf 11074084997)) (lf 30239724216359) (lf 98531217785703672605851654) (lf 15638257865)) (node (node (lf 112710479126669) (lf 123155772080156) (lf 112710479126669) (lf 112710479126669)) (lf 12684992677) (lf 8707854109071898083468) (lf 811059)) (node (node (lf 118209782161559) (lf 16644489270) (lf 118209782161559) (lf 118209782161559)) (lf 34638307680295) (lf 999917878962077846) (lf 3211543)) (node (lf 999903581619568790) (lf 140200686117051) (lf 1843297) (lf 3178821))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (lf 127004935774343) (lf 40136939708425) (lf 876643)) (node (node (lf 44531361882121) (lf 14362001443) (lf 44531361882121) (lf 44531361882121)) (lf 16040468655) (lf 8781650092566125265038) (lf 208915397443644)) (node (node (lf 153933775577096) (lf 14362894422) (lf 153933775577096) (lf 153933775577096)) (lf 4094124083) (lf 1008925627905540248) (lf 3326241)) (node (lf 10625756967207516209168) (lf 35738356260913) (lf 9445746397716005191840) (lf 3178833))) (node (node (node (lf 22541129293829) (lf 117657408552976) (lf 22541129293829) (lf 22541129293829)) (lf 97318121824421) (lf 8560262138234951729288) (lf 13503584176538449985582)) (node (node (lf 5570224147) (lf 13087604776) (lf 5570224147) (lf 5570224147)) (lf 11879702697) (lf 14027432137) (lf 17249067257)) (node (node (lf 120407060603027) (lf 13422649416) (lf 120407060603027) (lf 120407060603027)) (lf 35738221977629) (lf 123160135155916) (lf 3260715)) (node (lf 123708011454621) (lf 1597507) (lf 13134568224772871192612) (lf 3490139)))) (node (node (node (node (lf 1597575) (lf 3424615) (lf 1597575) (lf 1597575)) (lf 88255274378863047984037892) (lf 1026930679425286276) (lf 127558852591782)) (node (node (lf 92919001391241) (lf 15771828248) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 7315497029) (lf 17248886961)) (node (node (lf 47832446984211) (lf 16644472884) (lf 47832446984211) (lf 47832446984211)) (lf 1482805) (lf 1761367) (lf 3350935)) (node (node (lf 14966595735) (lf 16644866148) (lf 14966595735) (lf 14966595735)) (lf 35738356244535) (lf 15101321431) (lf 3522875))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (lf 56627600613383) (lf 127008023060679) (lf 128108608430249)) (node (node (lf 918828891648401540) (lf 16644276252) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906349229) (lf 6375989319) (lf 2039989)) (node (node (lf 12282159239) (lf 109964048269376) (lf 12282159239) (lf 12282159239)) (lf 1396149973036711958) (lf 122060220711062) (lf 3424537)) (node (lf 1318945) (lf 12953575599) (lf 1585320401457250336) (lf 3342663))) (node (node (node (lf 11208351879) (lf 3506559) (lf 11208351879) (lf 11208351879)) (lf 8486285992611741450374) (lf 12101532530700077023300) (lf 1941613)) (node (node (lf 82209907429036952849072136) (lf 15301640227) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16040583343) (lf 53331750395977) (lf 2089087)) (node (node (lf 720660063086346376) (lf 15302418532) (lf 720660063086346376) (lf 720660063086346376)) (lf 94905178124558541550665754) (lf 1794139) (lf 3227943)) (node (lf 15100813469) (lf 1441187619047702576) (lf 6913040483) (lf 3375445))) (node (node (node (lf 22541666230281) (lf 139647641436176) (lf 22541666230281) (lf 22541666230281)) (lf 1044931881915957412) (lf 745551) (lf 17114718415)) (node (node (lf 84672462880915) (lf 125355600674856) (lf 84672462880915) (lf 84672462880915)) (lf 106114751766697) (lf 14027432081) (lf 17249067201)) (node (node (lf 1286173) (lf 123159664394326) (lf 1286173) (lf 1286173)) (lf 4362575901) (lf 1826911) (lf 3309873)) (node (lf 123708011454609) (lf 811075) (lf 57731273482279) (lf 3342687)))) (node (node (node (node (lf 1089541) (lf 3228009) (lf 1089541) (lf 1089541)) (lf 99517145063557) (lf 56630151028807) (lf 57731273498665)) (node (node (lf 7379454317793297612932) (lf 92369446043676) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7315267629) (lf 14832771277) (lf 1071986469257216176)) (node (node (lf 10268893331) (lf 13087719478) (lf 10268893331) (lf 10268893331)) (lf 169328817643570) (lf 1540278906820018198) (lf 3482023)) (node (node (lf 14966546583) (lf 16644882534) (lf 14966546583) (lf 14966546583)) (lf 69823350956079) (lf 140202699612375) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 3375485) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88858040197222780681601030) (lf 118211393151111) (lf 136904835899561)) (node (node (lf 11745239183) (lf 12080021539) (lf 11745239183) (lf 11745239183)) (lf 3288719399) (lf 14966989007) (lf 140754200363224)) (node (node (lf 7896026202252887867526) (lf 126456722931776) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 105015642742935) (lf 136903762043081) (lf 3244315)) (node (lf 35736342732817) (lf 140200551866551) (lf 123710025179345) (lf 3457353))) (node (node (node (lf 13356032135) (lf 10939924496) (lf 13356032135) (lf 13356032135)) (lf 26940786663461) (lf 12101532530700077006856) (lf 15906676941)) (node (node (lf 6493974569610265067656) (lf 2031651) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622121) (lf 12396644407632502292496) (lf 1720444884831944766)) (node (node (lf 972865490711134344) (lf 2031683) (lf 972865490711134344) (lf 972865490711134344)) (lf 104466222637210) (lf 8255135771) (lf 3408169)) (node (lf 12953329809) (lf 1441187618913386528) (lf 59930162520133) (lf 3490133))) (node (node (node (lf 84122371432583) (lf 92369177608216) (lf 84122371432583) (lf 84122371432583)) (lf 1044931881915941000) (lf 1794253) (lf 140203773452463)) (node (node (lf 86321931657349) (lf 139649252048936) (lf 86321931657349) (lf 86321931657349)) (lf 12953460909) (lf 15101206673) (lf 141303956119745)) (node (node (lf 1279055281669775372) (lf 15772336214) (lf 1279055281669775372) (lf 1279055281669775372)) (lf 4094009373) (lf 69825498701911) (lf 3391797)) (node (lf 811043) (lf 5167980613) (lf 61029808365639) (lf 3490145)))) (node (node (node (node (lf 4630814725) (lf 3211631) (lf 4630814725) (lf 4630814725)) (lf 6641602578041397330052) (lf 56630687948871) (lf 1621353597059530792)) (node (node (lf 9887797121270329483268) (lf 10469531676) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879686309) (lf 13758931085) (lf 1007715)) (node (node (lf 12282175639) (lf 125356540198966) (lf 12282175639) (lf 12282175639)) (lf 12685058213) (lf 122610110881943) (lf 3178765)) (node (node (lf 14966513807) (lf 17046683755) (lf 14966513807) (lf 14966513807)) (lf 11732696719620923932718) (lf 14967038159) (lf 3473729))) (node (node (node (lf 4764803079) (lf 3473789) (lf 4764803079) (lf 4764803079)) (lf 96218610196615) (lf 8486466154191170060422) (lf 136904835670185)) (node (node (lf 13892968591) (lf 12886237248) (lf 13892968591) (lf 13892968591)) (lf 7449468967) (lf 16040714439) (lf 8523833435)) (node (node (lf 1261025489527685128) (lf 139650862661696) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12282282134) (lf 123709622395033) (lf 3490077)) (node (lf 53328528744465) (lf 17114325175) (lf 123709890896033) (lf 3195211))) (node (node (node (lf 22541666164743) (lf 105562780467216) (lf 22541666164743) (lf 22541666164743)) (lf 10920940892388331929636) (lf 119311039013001) (lf 1957999)) (node (node (lf 7674638256168252850312) (lf 98967321215016) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416572945) (lf 15101206735) (lf 140754603065534)) (node (node (lf 10537361555) (lf 117661166649416) (lf 10537361555) (lf 10537361555)) (lf 4362575931) (lf 14967070875) (lf 3522857)) (node (lf 106113677893785) (lf 1153027620231151776) (lf 59930162274341) (lf 3424599))) (node (node (node (lf 110511187370119) (lf 10201096216) (lf 110511187370119) (lf 110511187370119)) (lf 876591) (lf 1925327) (lf 16040960177)) (node (node (lf 810731505810817156) (lf 13087703092) (lf 810731505810817156) (lf 810731505810817156)) (lf 11879653521) (lf 679955) (lf 3187075)) (node (node (lf 6936696433977169445004) (lf 126458870415456) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557138605) (lf 12913153249393756520526) (lf 3522869)) (node (lf 29140078370853) (lf 55530236715013) (lf 13208364209916567371814) (lf 3375461))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x144a4d2c4190a25 0x1fd24d3c41f0aea 0x16b44d4c72f1062 0xc8a4d6c1411357) (w 0x26be07e821d070a 0x26c607e82170645 0x14524d9c6b90dad 0xaa40bf49b589f6)) (q (w 0x1a8428249b7854e 0xec414649b98d8a 0x1a8436b43a7874e 0x26f641d88009377) (w 0x14924dfc303062d 0x211c3ed49c18b3a 0x1e024e2c7b11387 0x272639589c7908e))) (q (q (w 0x272e1818141065e 0x1fcc4e6c83b1071 0x16b44e8c6c5139f 0x24eac65113a7) (w 0xcb24ebc05f00d2 0x83c140839b044e 0x1bfc38387490eca 0x276600086fd0e0a)) (q (w 0x5024edc2d10181 0x270c39549dd821a 0x2786351832e93bf 0x1c6442587890dae) (w 0x278e3ef87e30e26 0x27962c985890909 0xcba4f3c6a90a29 0x13ec28349e98606)))) (q (q (q (w 0x27b6090852893d7 0x20dc4f7c8471089 0x57c07a817e93e3 0x45c08e801493e7) (w 0x162c215852693eb 0x27e60ea815693ef 0x27ee1d283af0519 0x17f24fec1d302ad)) (q (w 0x15044b049ff8b9e 0x14fc4b54a018a86 0x221a501ca01130a 0x280c44888830a7a) (w 0x1f6c42387ce940b 0x26140ed893c940f 0x1de4418873c9413 0xc4e18981771417))) (q (q (w 0xb4a506c83b0f35 0x20d43df4a0f8ce2 0x284e1d981a29423 0x211450ac8470fe1) (w 0x28665038508942f 0x286e38e88270d55 0x1de250ec3c10519 0xecc3704a1f9062)) (q (w 0x1f82511c5a11443 0x1dd2512c811104a 0xefc19c4a27938e 0x28ae31f86b69453) (w 0xcf2516c6a50bc9 0x20ec3e84a2f877e 0x1f6a519c7f31463 0x28d62898a15942a))))) (q (q (q (q (w 0x10bc51bc2450c1d 0x1fde3fc87f69473 0x28343bb4a3b8f42 0x28fe3fb85ae947b) (w 0xd362ab834d02b9 0x155e49f8a2f1225 0x290638887770631 0x1f4a521c42f0a55)) (q (w 0x142c39e8a459062 0x163c2944a4782ee 0x292e35086d29493 0x14b2509c1d31425) (w 0xe5436b452d8862 0x293e1238058949b 0x2272528c8470f31 0x294e0ab89fd0392))) (q (q (w 0x68a52ac9c70f31 0x18e435b4a578392 0x296e2aa85aa94b3 0x243a52ec2ef0519) (w 0x69252fc9010a86 0x1e041964a618392 0x2996181831894c7 0x1a5239fc7190e7d)) (q (w 0x1fb43e14a6785fa 0x29a614084710ed2 0x2402535c243067d 0x29be4b58a6d8d5e) (w 0xc8a538c4310029 0xe3419e4a738422 0x74c1d983e294eb 0xa04387876a94ef)))) (q (q (q (w 0x29e6218852a8ed7 0xce253dc9bb0a25 0x179253ec3ab0486 0x16844f64a7f8d4e) (w 0x119c24a84689503 0x2a1614f828c9507 0x52543c83b0eed 0x1df24acc8d912b2)) (q (w 0xc64544c7d70ff2 0x150c4bc4a8b8a12 0x14ec4af4a8d8a72 0x1f52546ca8d12d6) (w 0x1424547c805104a 0x16ca549c5e51523 0xedc1464a959466 0x29465288844952f))) (q (q (w 0x1aa42854a9987aa 0x143254ec31b1537 0x1fe43eb4a95952a 0x29c61f98a70953f) (w 0x2a864b781ed1261 0x24ca551c2fd04ed 0x9ca552c1e103be 0x149a553c1f903f6)) (q (w 0x211c4054aa98b1e 0x2ab635f86d69557 0xa02557c63d154d 0x16542e547698ed2) (w 0x91c13a4ab183aa 0x12fc33c4ab38c5e 0x2ade24e8692956b 0x121255cc245067d)))))) (q (q (q (q (q (w 0x173425e855b0936 0x59c2b04abb8b96 0xbbc108827682cf 0x2afe17e83e2957b) (w 0x27d2560c2f30d39 0x27d609088c9128e 0x2b0e0fd833f1175 0x18f413b82ab0d29)) (q (w 0x18f417e8274958b 0x295652a83d0958f 0x2b2638e87810661 0xc5c565ca1f1079) (w 0x20f2566c3750d92 0x2b2c3644acf9062 0x2b4e37a893095a3 0x20da56ac64f0d2d))) (q (q (w 0xe54364832d138e 0x1b9c4494ad78d72 0x2b6e1ca832c95b3 0x2b7607b80f10029) (w 0x29561ca8a550659 0xf44506ca0d1071 0x2b861b48ad695bf 0x1ddc571c83b0ead)) (q (w 0x3dc0ac4ae584be 0x1d64418879c95cf 0x2bae273846a95d3 0x2b62576cad10629) (w 0x1aa418b4ad98d72 0x2b6656c86c895df 0x2bc62388a11103d 0x1f8c53d4af38cca)))) (q (q (q (w 0x1e2438987191096 0xe542bb832d0f0a 0x2bd641887de94f7 0x2be62898af79096) (w 0x29ec35186a9149a 0x20c43da4a7b8aee 0x1e1257ec7f515f7 0xcb43c2c84b1062)) (q (w 0x1cc4294aff8dae 0x2c0e41787049603 0x1d62582c0010eca 0x2c0c3e047599062) (w 0x1992581c4710002 0x1ae44d986d3072e 0x27464e885a8960f 0x2c2638888390d91))) (q (q (w 0x16cc585c9cf0d91 0x2c3e1818314961b 0x144a588c69f0bc5 0x1bac4498b138aee) (w 0x20f456c836910fa 0x1f4c38e87130fb6 0x22241fd85050f9e 0x13ec35786ad10f2)) (q (w 0x1f4441d87b295b3 0x2b662098ad8962b 0xcb258bc39507a9 0x8142f24b198606) (w 0x2c7650b86d69637 0x6ac0d283550785 0x1c36387870c8787 0x1b9c43e8ae11125))))) (q (q (q (q (w 0x1782387c3030dea 0x200458fc5050d4a 0x21e2400c7110fa2 0x1fdc2d44b218d5e) (w 0x4cc43d4b23909e 0x1abc29488790e1e 0x89456c88850d66 0x2b664e188368e1f)) (q (w 0x1e24592c7f90fc5 0x1b241e489b2964f 0x1fc441b884b0b5a 0x1f6c3ef871d0e26) (w 0x15dc35c87df8a26 0x1bd4373887d1126 0x220c217888509f6 0x1f7a387c4130e1e))) (q (q (w 0x2c823efc6b909f6 0x20dc590c6c906d2 0x11c427e85069653 0x1c0c38987bf0fa6) (w 0x2c1c364881f107a 0x16a42d684cb0792 0x2c821e4c9b30d72 0xf243f987111072)) (q (w 0x223c2cc8485090e 0x1ae42b7887f111a 0x220c594871d108a 0x1ae43ef8885085e) (w 0x1bd4373887d1126 0x15bc2f6841307e6 0x2c621e4c70f097a 0xe5457f4703872a)))) (q (q (q (w 0x211632786928e1f 0x1c74583c7cf0a0d 0x15dc2898b218fb6 0x2cae27d84131653) (w 0x1b22596c64f0d29 0x273c2d94b2f8d72 0x21ec1228876939f 0x89418a8ad7040a)) (q (w 0x1b2441e87130ef2 0x141435486b906d2 0x1b2441e87130fa6 0x1792598c6b906d2) (w 0x299a599c2050c36 0xbec0604b358c9e 0xcb41c683e30356 0x1adc43d85210a3a))) (q (q (w 0x2ccc43b82450482 0x1f4c40185050d4a 0x20f438e87130f02 0x181402b8225106e) (w 0x2cc443e84350792 0x2214217888307f6 0x21e435688891656 0xf7a59bc8930d5e)) (q (w 0x9341468b398746 0x1a5416182fd05ee 0x1b2436283590c9e 0x141259dc88f03f6) (w 0x2cdc38986a90fa6 0x181402b8b3b107a 0x21f435c83c90c0e 0x10bc44183fb1662))))))) (q (q (q (q (q (q (w 0x1ab44448b2b110a 0x2cc644986af10f2 0x1b14422c4c91089 0x1c4c3f9883d0b66) (w 0x14343e887d30e22 0x1ae41fd8b31035e 0x10bc44186ad1112 0x18144498b2b110a)) (q (w 0x1b72595c3c90c0e 0x13ec598c8850b42 0x1c643c48b18966f 0x2cc41c685130fc6) (w 0x894209824510f6 0x15bc3578879166e 0xf2459586dd0dbe 0x28ec1e84b318c0e))) (q (q (w 0xefc1264b378b5a 0x7ec36f82c91662 0x2cac1e4860700ae 0x28d651a85ac8793) (w 0x1f8c38c87890665 0x240c27d810d0a26 0x16841c6856f0826 0x1f8e11286af11f2)) (q (w 0x2cae49a83fb125d 0x1c743c0838d1631 0x7042d64b318f9e 0x2cc41d989131677) (w 0x2cc63e887110fe6 0xbbc35b845d04ed 0xda40fe8931074e 0x1c743ba89bf0632)))) (q (q (q (w 0x25dc48d832d0f02 0x2cc428386a909f6 0x12f42b783f30876 0x9343f185a1071a) (w 0x15c11281fb0592 0xd641f047e38c0a 0x2cf627d85129663 0xf2430387e30dbd)) (q (w 0x2cfe56f86c88fc7 0xc5c5a0ca3d07a1 0x1c743c08b189687 0x1f8c36e4b45906e) (w 0x2c2c2d647e38c0e 0x1a6c1528692968f 0x1b7a5a4c28d054b 0x1f8e30387e3077e))) (q (q (w 0x147635b851d0db9 0x2d2e34982a50cb9 0xc0c0e0836914a9 0x2d36593833094ab) (w 0x2d3e08683030a32 0x1d745a8c7f90f71 0x2d56131845516a7 0x51c39ac71b0e69)) (q (w 0x2d662cc852896af 0xf941f1838313f5 0xdec1ef4b5b839a 0x2d6c177828d13f6) (w 0x10bc48c4b5d839a 0x143427d83fb1236 0x10bc5374b5f8a0e 0x143427d83fb1206))))) (q (q (q (q (w 0x70458b4b618a0e 0x2d961fd850496c7 0x2cb447d82d516c5 0x1e7441e86c5166a) (w 0x1f4c5b04b358d72 0x23e44888b350e26 0x91430386050d5e 0x2d8626485b2966b)) (q (w 0x2cd45b1c6ad120d 0x2d9e522883c966b 0x1a842834b698a1a 0x20f43eb8b6b8d92) (w 0x1de43be87130e32 0x24fc1b489bf16db 0x210454f8b5e96df 0xda452a86c9123e))) (q (q (w 0x2d7c48f4a558d72 0x25d4217896696bf 0x1d94107828107f6 0x1c1437f87070e92) (w 0xe6c08480010dfa 0x7c5af8b450662 0xc641b9836103e2 0x1aa427d84ff062e)) (q (w 0x1f4c286850707d2 0x1c7438987810ef2 0xf7a00fc837107a 0x24c44528b45839a) (w 0x10bc533892e96bf 0x1e04196838d16be 0x177c18c87750e3a 0x193c303860507f6)))) (q (q (q (w 0x13ec28682250606 0x2d744544b5f8a0e 0x25aec935131a 0xfb45b8c7070e0a) (w 0x82c14086ab0eca 0x41408481f10bb2 0xcb419883190736 0x1c643c088270efa)) (q (w 0x2d7c3e787d70e3a 0x9040fd830316ba 0xd841b9835914aa 0x1b1432186c906ea) (w 0x89412a8245003e 0x299c48948278d72 0x7c362864f104e 0x181411286b914aa))) (q (q (w 0x7e12282550c0e 0x9da413c71d14c5 0xabc15583e501aa 0x12d424c865d09f2) (w 0x169c34d869508b6 0x181c35b82fd1342 0x18143578b35003e 0x7c4948b6f0d5a)) (q (w 0x9143578b350d5a 0x3563568990803f 0x2db418e8a55840a 0x1f4c2834a6386d2) (w 0xc5c41e86a90e26 0x21ba533cb6d0d92 0xb54180825d00de 0x20f4362864f0d2a)))))) (q (q (q (q (q (w 0x1f4c38887130eae 0x1aa418885070fa2 0xfec06a431194ce 0x13ec4bd842f12da) (w 0x1c643eb850d0a0e 0xc4452a83190efa 0x295652a83188623 0x141c3eb87190efa)) (q (w 0x24fc18886a10d46 0x181411288f714c6 0xf243f1801f0c0e 0x1a4c22d86b68623) (w 0x1c4c41e86c50c9e 0x1aa428387d314c7 0x1ab44b84b358d72 0x13ec5944b5d840a))) (q (q (w 0xc6453187789653 0x18142178b3516ba 0x1ae42098b290c0e 0x298e2a386b68ef3) (w 0xc443bc86050b4e 0x2b8e57187d0966b 0xfec30d850d04c2 0xc040f183e496bb)) (q (w 0x1d4432892f1146 0x2d744974b5f80de 0xb0c1ee4b5d926a 0xfec4514b6f8592) (w 0x6bc0f18a951152 0xf94264849909f2 0x2dce2d3869b0d2a 0x11e432584f90d25)))) (q (q (q (w 0x2dcc17b8301051a 0x2dbc126833d0746 0x2d7c5ae86b70a42 0x8940fd85a70d5a) (w 0xd64303860500ae 0x1ae4533837506d2 0x1f8c00f83110ef2 0x1de659a84350792)) (q (w 0x51a5aec6a90a0d 0xeac19e49ab9356 0x2dce35b852116bf 0x24d45b98b6f0499) (w 0x2cd43bc82050d5a 0x7ec533835906d2 0x1f8c00f860500ae 0x1de618886b90792))) (q (q (w 0x16ca59ac4c90d25 0xc042648859037e 0x193c47186950d26 0x20f436486c506d2) (w 0x1f4c38887130fe6 0x2dbe1fd850d0fa2 0x2dbc5b9c6ad11dd 0x1de4475842f11d2)) (q (w 0x104c18886b91652 0x1f8c00f86070c0a 0x126432e43118792 0x114a3bcc6950d36) (w 0x5840d34b6f8c36 0x2cb416a826296eb 0x1c6441c875d0d8a 0x114c3d987b90e22))))) (q (q (q (q (w 0x1d430d86b907f6 0x1ab446f8911120e 0x181411284130d5e 0xf243f1801f0c0e) (w 0x2ca4481401f8622 0x1abc5378911085e 0x2a6c19647b98826 0x7c3dc4b2d8fa6)) (q (w 0x2cb200fc7e30622 0x20f438e87130f02 0x15bc2944311906e 0x5142d681030f73) (w 0x20e4388872d0fe6 0x2cb603a8b6e8fc7 0x2dbe48083fb120d 0x2d825bbc36914cd))) (q (q (w 0x193c38986970fea 0x1f8c22986c50f6a 0x1ed620980750c36 0x2b523f1c76b1045) (w 0x2b562d986c50992 0x1c4438987f3107a 0x2b525bcc7d10fa6 0x246256ac7f1106e)) (q (w 0x1b125bdc91f07f6 0x1abc5b74b7d891e 0x2e0616a83d496ff 0x2dfa56ac79915aa) (w 0x10bc35c8b770d5a 0x2e0e01a840e96ff 0x1d7a5c2c4d310b5 0x1eec131875f8e36)))) (q (q (q (w 0x1d43da845305aa 0x240448388df0c36 0x1e2a3dac1c10826 0x1acc3da478b8e36) (w 0x2dfc3038605044a 0x1ae45bb86ad085e 0xb543cd83d48f6b 0x14143e88b790e22)) (q (w 0x1c743c0832d0d52 0x91447c839515aa 0x181c30282250f6a 0x1ae45bb8b7f0382) (w 0x90414647b58d5e 0x7c3da83c895ab 0x2de637a88fa8f6b 0x1bd44978b3311c5))) (q (q (w 0x2e1e37a893496ff 0x1f5438b880516fe 0x1ab438bcb790a1a 0x2dfe122842f0d4a) (w 0x1a9c18c85d9170d 0x1b14356871716f2 0x1c4c38c883d0efa 0x2dfc28287d30fae)) (q (w 0x1c4e122842f0d72 0x2caa38bc38d0da9 0x10bc38986ad0dea 0x2dfe37a89128e27) (w 0x1dfa5c3c1610519 0xff44b1471b8e36 0x2c14140477f8806 0x424082820b160b)))))))) (q (q (q (q (q (q (q (w 0xcb41988a650736 0x1c7438c87810efa 0x2cac28687cf0fae 0x24d445e892b1272) (w 0x299c1b983610dea 0x1ae41128b7f0606 0x10bc38986ad16f2 0x1c4e00f83c90f6a)) (q (w 0x24fa38ccafd0b65 0x2db418b47b58dea 0xda45c5c6a31713 0x238c46f8b8d96ee) (w 0x2e46373893e971f 0x2e425c9c6e71221 0x2e343898b918dea 0xa025cac01f061e))) (q (q (w 0x2d9c28347658eca 0x1b125ccc6c5172f 0x1f3c41b85070d42 0x2e7634f85e09737) (w 0x51a5cfc07508a5 0x1f042384ba1835e 0x2e8e1bc828c8f83 0xa32389c6af0e25)) (q (w 0x1b221bec38506fa 0x1f4441c85050d42 0x1abc5c94ba58e22 0x1c4e00f8b950e26) (w 0x2e563bb883b0e59 0x1d5a5d3c9bd0f65 0x9c04b4ba9937a 0x1ede41287b69757)))) (q (q (q (w 0x14225d6c0a50565 0x1e741ea4baf962a 0x1d403888589763 0x2ed64d485b29767) (w 0x1a8c36b4bb7828e 0x2eee4e481449773 0x14245deca310e59 0x1bfc37e8000977f)) (q (w 0x1bfe4e187748dfb 0x145a3adc8250eb5 0x6d42d64bc193be 0x2f165a685169787) (w 0xf7a5e3c10d0606 0xeb436f4bc98dea 0x2ca45c68b909797 0x1abc1e28b789723))) (q (q (w 0x1f7e2bb87de979b 0x28bc3ed81030a31 0x1c762d687f10e3a 0x15bc5e7c3bf0dc9) (w 0x7043ef89110e3a 0x104c5c88bcd11f6 0xc6238ec6af0c0e 0x2e345694b918e36)) (q (w 0x1abc38e8ad39206 0x2b4e3578ad28e3b 0x2ca448986eb1251 0x2f3627d8b8d178e) (w 0x23e45bc8a7b1725 0x1abc38e8ad3179a 0x50238ec2250826 0x141a53dc507177a))))) (q (q (q (q (w 0x7d418c4ad3977a 0x166c3724bcd83e2 0x2f4e084814497a3 0x1c1c38289d70002) (w 0x1c4c38e83c88e0b 0x20c4397401f803e 0x504383c79d0793 0x1c7627d8a7a8e27)) (q (w 0x1f8a397c4fb1625 0x1b5c16086650722 0x1aa428b47e38da6 0x2f5603a814493af) (w 0x2f5e35c8395167d 0x2f66102861b04c1 0x1b225edc0a501b9 0x2f7e18b8bdd8d46))) (q (q (w 0x1c4638887771072 0x1dde28c8a150b61 0x2f6241cc2f901b9 0x2d4e03a8b2d16a6) (w 0x1b925f0c15f01dd 0x9144714be38772 0x1df45ef4be59226 0x28ec2d94bdf9082)) (q (w 0x1ec25f4c3d517cf 0xc0c3874beb908e 0x2fb642387548e1f 0x2fbe56e81c902a5) (w 0x22c25c4c3751711 0x2e245948bf197de 0x7ec1128bc50206 0xc0c02b83f30826)))) (q (q (q (w 0x2f625f9c6b309f6 0x23ac4af88470eaa 0xcc4044808b0f02 0x56408189f500b6) (w 0x229456e81c917de 0x8945f989711712 0x7c02b83f303f6 0x1e0618186b30d5a)) (q (w 0x22741ba8b690d91 0x22c256ec6ad1656 0x2b743878bf39712 0x2fbc18182250dea) (w 0x7ec1f980570d66 0x1c3c35c8bf28e1f 0x4842948bef0ade 0x1acc02b83f303f6))) (q (q (w 0x7c3c0842f0606 0x2dec3e9850c8e1f 0x246c41e842f1062 0x2dfc1b487df0d92) (w 0x104c38789290d72 0x26ec283470f8d5a 0x10bc59489308f03 0x104c5bb855715ba)) (q (w 0x1f4e1f986b317de 0x1a8c35c8b8917e1 0x47c19e83ab0fa6 0x1c3c19286b307e6) (w 0x1c3e00f805703f6 0x1f4e2388a110fd1 0xb2c0604a118b06 0x2dde04a815895bb)))))) (q (q (q (q (q (w 0x40c28b4b7f8a86 0x2fce16f83d697e3 0x145a5fac3751139 0x1b9c3874b27964e) (w 0xdbc0dd8b468e1f 0x2fbc2b7889917ef 0xfcc0fd81210a52 0x1abc48886b900ae)) (q (w 0x1abc3738b790a76 0x37a5f7c70f003e 0x1f7c5c94bf983a2 0x1c3c5f789030826) (w 0x2e8a387c70f16f2 0x1abc3874ba386fe 0x11cc25a8b4a8e1f 0x14ec2a1843b08fe))) (q (q (w 0x15c1f986b70d5a 0x1c3c00f86070c0a 0xc4618886c4803f 0x1c3e4c385410d6d) (w 0x150c36e84bd0875 0x1c3c1f986b70a3a 0x13ec5e3470f80ae 0x7ec1db8b48978f)) (q (w 0x24725a4c9830592 0x25bc4828b49169e 0x110c22d853d140a 0x1b742b784bd0876) (w 0x1adc28e86af0dbe 0x15c1f98413044a 0x116e00f86070c0a 0x1adc2998bc712f5)))) (q (q (q (w 0x1abc488451d8826 0x224c4c389290a3a 0x7c387845b044a 0x2d4a28ec6050c0e) (w 0x14f44c8896d07f6 0x1abc48886b70d5a 0x261c28e824511ee 0x894387845b1126)) (q (w 0x7c30386050826 0x14762c785c488b7 0x261a303c4b50b89 0x1c3e22d801f0de6) (w 0xfec3668b670a09 0x1c4e38983d69693 0x2d3e1b781b307ad 0x1c3a5a9c8470ffd))) (q (q (w 0xcf222dc45b0dce 0xdd4533470f823e 0x27ac5b386c8978f 0x1a525fdc37517df) (w 0x98a24cc69b0932 0xbac1f14bfd80ea 0x300605b80de97ff 0x183a601c8311095)) (q (w 0xcec47c4c058c46 0x2c5422b4c078d5e 0x2b3e5678802962b 0x162c2924c098d8e) (w 0x30362c285249817 0x26d2607c12d0a55 0x1bc4324b219642 0xe0c1464c1180ea))))) (q (q (q (q (w 0x16543704c1386f6 0x305e17b828c982b 0x4fa60cc2f707c9 0x2cac2844c1b95a6) (w 0x307e5cb86c8983b 0xf922abc1030aad 0x20ec4064c2183ce 0x15402b833e9847)) (q (w 0x2e9e5d38452984b 0x309e330866314d1 0x11aa614c6a50c01 0x14f452c4c2b89e2) (w 0x30be31286b6985b 0x93a618c9c508a5 0x12c0ab4c338592 0xcf46128c32986b))) (q (q (w 0x30ce093852b067e 0x10644f58a070a2d 0x1bcc35b4c3789f6 0x2a761ba8a9c9873) (w 0xf8c1f283a91825 0xa346098b389877 0x2ce661d82f705d6 0x1b2a60cc37f1831)) (q (w 0x30fe2858c3d96ce 0x200a620c4010ca2 0x2b3c2f148039062 0x310e32982010d96) (w 0x1782622c63912d1 0x300c4074a8f951e 0x311e318891e9807 0x279647f890d13c9)))) (q (q (q (w 0xf7c1f282f713f5 0x204641288109893 0x14223e8cc230fa1 0x110c27d8c2396de) (w 0x31362c785ca9897 0x2b0a627c3771885 0x30ce6198c51824e 0x314e26f858b0b95)) (q (w 0x13ac62ac5650b99 0x16142b185c698af 0x2fb65f6880a98b3 0x17a262dc08b15cd) (w 0x1dec54e4c099812 0x2a242854a9d8faa 0x14ac302833e98bb 0x20944024c5f824e))) (q (q (w 0x55c012815298c3 0x31963798c2e98c7 0xbd44fd4c678a82 0x305a634c3df07ca) (w 0xf7c1f283a30752 0x31ae209860e982f 0x1fe4353877d0635 0x141440287d71666)) (q (w 0x8141fd8a9d104a 0x20160b083568faf 0xc8a636c3ad0675 0x1f6a637c025004e) (w 0xfec28b85e516a6 0x2a123edc5cf0832 0x1343074a85858a 0x31c642486d496a7))))))) (q (q (q (q (q (q (w 0x2ffa639cb670d89 0x19a436e4bff874e 0x1c36386800098eb 0xf7a63bc07308ad) (w 0xcfa63cc359071a 0x20342ff4c7b8496 0x31fe05b81aa98fb 0x93a640c0b501bd)) (q (w 0x1b7c19d86710cd2 0x2a5e1de8a969907 0xcfa642c2cd0675 0x17fa643c33d0592) (w 0x16342944c898b9e 0x1e8e3d287a29917 0xeec19c82cb0355 0x323e54b833c991b))) (q (q (w 0x1802648c4f701c1 0xcf2649c4190b9e 0x2e42634c95875a 0x13c43138468992f) (w 0x12c02780d69933 0x76c4fd83e29937 0x202c5f58452993b 0x2fae64983fb1017)) (q (w 0x203a223c4470a11 0xa241c5480f9062 0x13ec590438b8506 0x2c8635c86d49063) (w 0x1b8264cc4331931 0x327e351832f071a 0x1b82650c11f145d 0x19a45f18a1d943a)))) (q (q (q (w 0xa341dc86e09947 0xb41548220994b 0x88626289da805b 0xb2027c04f15b9) (w 0x7ec128402d83f2 0xaa6326867884a3 0x10f2220c3f30881 0xfcc21d443d87e6)) (q (w 0x10461f884108877 0x103a206c3f10819 0x14c44fb440f87e2 0x9360fd824c898b) (w 0x93a129c1fb04a5 0xfcc21f424f83f6 0x1976325865c887f 0x88a10fc1f9043d))) (q (q (w 0x193455a422383f2 0x276e1f88b828cf3 0x30b24fbc1f91509 0x190c32a4a858de6) (w 0x8de0f982368cab 0x8e211dc1f30475 0x7d4186423983e6 0x10161f48404861b)) (q (w 0x10a2212c3eb0849 0xfac213442987d6 0x8360f8820c884f 0x1992333c6450ccd) (w 0x191c2e846658c8a 0x83e0f8820e8ba3 0x2aca53ec12f14f9 0x18546494ab38102))))) (q (q (q (q (w 0x2b7629b8a78956b 0x2aea562c2f31589 0x4342ab4abb87e2 0x2e0e0eb8c688aaf) (w 0x30ca613c645184d 0x7c44ec4c2d864a 0x1c2e385800093b3 0x2380c7010001)) (q (w 0x1c5401040018e12 0x1c263b082808043 0xa0238ac7630501 0x1dcc18642818ece) (w 0x1d863c6834e861b 0x11c21a7c78f069d 0x1efc23847638f7a 0x1dce3e184708ecf))) (q (q (w 0x1562238c7c508e1 0x1ff42e845598fce 0x1e3641486aa8ba3 0x1aaa3c7c82d0d55) (w 0x211c3b046ab9056 0x1e3641d878c8ec3 0x1cca010c8250041 0x1fe42ac47338ff2)) (q (w 0x1d063d287408ab3 0xd3a392c7a50e49 0x20cc384434f8f4a 0x1d8e41987628e13) (w 0x1c52380c8350e01 0x20d43b34715906a 0x1d2e417874a8ecf 0x1eb23a7c82f0e9d)))) (q (q (q (w 0x20bc40b47a5905e 0xc36417830c8f5b 0xa02000c8210001 0x1fb439d42819042) (w 0x1d163f687448e77 0x1f2a3d4c7ed0f51 0x1fb43f547bd8fda 0x1c2e3f6870a8f7f)) (q (w 0x1d4a3b9c7ed0ee5 0x1e5c39147538f2e 0x1d1e3cb87468e47 0x523b8c7970ee1) (w 0xfc400a447b88f6 0xf9e1f3801487e3 0x521f9c3f30029 0x120400a447588ea))) (q (q (w 0x1e5e47380148903 0x523e1c94f0029 0x24b400a47c59286 0x1f9e4ae80148f97) (w 0x523f5c9470029 0x254c00a47ed922e 0x1ff644080148ff3 0x5240bc94b0029)) (q (w 0x218c00a482191fe 0x564508014904b 0x1212009c0130909 0x3c24240098012) (w 0xf9e46083e6801f 0x1e5a242c1f70ba1 0x23443e145d1916a 0x1f0e46287c48f2f)))))) (q (q (q (q (q (w 0x1f9a3e2c8bf0f95 0x23243f547cb91ba 0x1fae45d87ec8fcf 0x1ff23f6c8d30ff1) (w 0x233440b47f990ea 0x205e45c88208ffb 0x52410c8571049 0xdd43eb4015912a)) (q (w 0x1f6e30a87da8faf 0x209609181190f89 0x20a61028a7f0629 0x2c12415c07f1931) (w 0x80c416c307060a 0x20a2417c31d062e 0x2562414ca87137a 0x2674004800f0026))) (q (q (w 0x21443c5832e9067 0x195c2758692906b 0x9cc14f82229077 0x91c3178ab3108f) (w 0xa5c2478a6890af 0x218e2f185e50c86 0x220648084191211 0x22564c883fb12d9)) (q (w 0x22861b4836f1131 0x239e2c884df0b85 0x23fe2018099148d 0x9cc19d83b713ed) (w 0x245e122862904ea 0xf8a496c2450c15 0x13f458149438762 0x2ef4286494789fe)))) (q (q (q (w 0x115a4a7c1471297 0xd1453447198e32 0xf5427e8201057a 0x141c132826307ae) (w 0xf24518875b0f3a 0x254e0a3872d0e62 0x251a4aeca310a19 0x2a6c18b4a7f80be)) (q (w 0x299a54dca871462 0x8bc5824a679716 0x4cc19e4b038452 0xbd4174828c960b) (w 0x30ce0828b709717 0x2ab2634c38d07b5 0x8b46444aad8ae6 0x51419582629927))) (q (q (w 0x197c2b786dc9933 0x32a609580ee994f 0x32b607a8cab82be 0x23644ce8b8b10d9) (w 0x1d7c39a8c98995f 0x45400087289933 0x141c0348a7e822b 0x50253fc1470e53)) (q (w 0x17c3864cb1820a 0x32c40a38cb380d2 0x32de50b85ac996b 0xcba65cc573155a) (w 0x1dac3868309020a 0x81c100822b044e 0xcba65dc26504c6 0x32fe0828cbd8616))))) (q (q (q (q (w 0x32ce65f8cb31975 0x249c65dc13316bd 0x330e2b985ac9983 0x24a2662c5a10dc1) (w 0x1e02663c3ab0766 0x1fcc3f88a3113de 0x3d44ac47818b5a 0x70439489529993)) (q (w 0x217c0e5889c8e53 0x333611686009997 0x333e2cf85991065 0x2400780130f89) (w 0x334e05080e099a3 0x115a66ac6a30659 0x38266bc07507f6 0x320266cc0a1010e))) (q (q (w 0xecc1f04cdb80f6 0x337e05280d699bb 0x30ca670c3ab07b5 0x4c42964c338212) (w 0x338e4f7872a8a5b 0x1e4a672c21d0565 0xe7e1a2839f0502 0x2842673c6490d89)) (q (w 0x29e2674c6c90d76 0x167c2934a798262 0x33b635e86c899d7 0x336c4ac4cef86c6) (w 0x4c44ac4cf199b2 0xaec36a4cf38256 0xfa42824cf58572 0xaec36c4cf787da)))) (q (q (q (w 0xefc3704cf98572 0x1bbc0e68cdc99f7 0x33fe099852a99fb 0xae415b8cd519e9) (w 0x33763778cdc9a03 0x340e17187090ed9 0x13543b1c7630f8d 0x341e1d686e09a0b)) (q (w 0x1a9c3004d098dde 0xae415b83329a17 0x339e3218ce69a1b 0x982186c30d0f19) (w 0x1b320f9c1f303e2 0x10044004d0f8526 0xd7c6764d118ca2 0x19a431386969a27))) (q (q (w 0x345e0eb8cdc9a2b 0x19442448b9d0d89 0x346e02186009a33 0x347615d82b71911) (w 0x251a68fc069028d 0x33dc283850d0802 0x348e25985fc9a43 0x10468d4d25895e)) (q (w 0x349e1c6832c9a37 0x1a6a694c42f0c1d 0x173c2f04d2b8cd2 0x34be09983409a5b) (w 0x34c632486450da5 0x1822699c6690dc5 0x19a43138d35885e 0x34e603a84549a6f))))))))) (q (q (q (q (q (q (q (q (w 0x15e42d884ad0da5 0x194c14986c69a77 0x34fe1c883d09a7b 0xfc25cecb9d0d8d) (w 0x1d40a34d41806a 0x351626984569a87 0x2f4a588cb111a79 0x39c2834bd380be)) (q (w 0x4c007879681cf 0x19543624d3d8012 0x343e14b8d0e9a8f 0x9926a4c6690dc9) (w 0xcc26a5c20700d2 0x1ccc0a04d4d84b2 0x1cc43ad82629a9f 0x184633486109aa3))) (q (q (w 0x33426a0c1f91a81 0x17c6904cd19276 0x154c2ef86c49aa7 0x2dc44a387c10a0a) (w 0x99413180e70082 0x347c6738d53028a 0x1f32020c4ab19ee 0x123404f84d50e46)) (q (w 0x190c32385e081cf 0x1c8e36086d48bbf 0x10423e6c66f0db9 0x138c06e4d5599b2) (w 0x197c38b4d578172 0x19ac21a84c68e2f 0x35662cf80b909c6 0x28826adc01307e5)))) (q (q (q (w 0x207432a4a218dde 0x208c3324d5d8ee6 0x34fe1af8d3e9abf 0x358616b82db0ed1) (w 0x358e33682490c15 0x4c004800f0fcd 0xeac1ee4d6592ee 0x2bf657e84569acf)) (q (w 0x35a63cc89ef0dad 0x32b46b5c1cb19e1 0xb7c43682d509ea 0x35be66b896a9adb) (w 0x16cc3fa8afb1ada 0x35ce1d083d09ae3 0x1e4c6b888af06de 0x1e8c4e68d130502))) (q (q (w 0x235c2d987fb0fe6 0x35c616d82d71336 0xb40708c9b1755 0x29432d82b2805b) (w 0x2e4016828d1066 0xd040d58161016e 0x4cc1df81cb034e 0x25ac2678a110a9e)) (q (w 0x236412a81391ada 0x25e44ab899d1336 0x21b416a856f1346 0xb625584c905be) (w 0x20f439a8a4514fd 0x284435d86c91086 0x255c4cd88d714ff 0x1efc6b04c9b86de))))) (q (q (q (q (w 0xf440b983490b06 0x1b3442187a30e82 0x12ac2368651091a 0xdbc53f817386de) (w 0x35c4255802d115e 0x25e44ab899b11ae 0x2e1a016c927131e 0x33c40d382f905da)) (q (w 0x1bc43684f50396 0x23645ab8cad0266 0xf541c68979133a 0x1e8c1eb836f115e) (w 0x35bc2b787bf8ff6 0x29fe2d987f515f6 0x1f2441e8d130e29 0x1bc6a984d5148a))) (q (q (w 0x1e4c1d04d5380d2 0x1e7c14083d50743 0x98c421875b1a26 0x2e1a3cfcd5316ae) (w 0x72c67881a705f2 0x14ba5c3c99d11b2 0x1bc4a94d6f885e 0x235c5c3886d1aeb)) (q (w 0x25e409989571336 0xdb46214d77924e 0x173c6bb82b50f3e 0xd041128d6f132e) (w 0x1aec6568133077e 0x255c4cd88d71422 0x29fc25584c90ade 0x25e44b589a3124e)))) (q (q (q (w 0x2e1c15a87148f3f 0x160c65681330fd2 0x15bc4bc899b11ae 0xdb41c684ab0992) (w 0x1e6c1eb83d506be 0x11b42688d1110da 0x25ac4938a7f0f3e 0x1d6468c80408f3f)) (q (w 0x28c44de89cd0792 0xdbc1eb879b0f3a 0x29fc46b879f115e 0xbe4672479f924e) (w 0x20cc14680a10cb6 0x2dc05c816112b2 0x153c0d581a7016a 0x32b409983bf0396))) (q (q (w 0x26744cd88d91422 0x15bc4d1897912ae 0x310e4938a7f0956 0xf5c3cd8a310e51) (w 0x21b462188af06de 0x12ac3cf84cf09a6 0x266c46b802d14fe 0xb6493898f12ae)) (q (w 0x249c4bc8d7114fd 0x22bc0b98c9a8e53 0x25e44cd88d71ada 0x2d5c4214a7f8956) (w 0x133c50886bb0d92 0x266c53f896b00ea 0x1ca4255835912ae 0x1e6c4e68ce894ff)))))) (q (q (q (q (q (w 0x29fc3cf83d7099e 0xb41ac87290956 0xb64c789571336 0x1e4c3fd87a31ae5) (w 0x273468982d70502 0x235c4cd85ad0fe6 0x350c4b5472985b6 0xdbc4578d6d0f27)) (q (w 0x1fec39a89790e52 0x1efa394c02d0b5a 0x1e7e2d689790b42 0x1e7c4b5807516ad) (w 0xb42d687fb0e52 0x29a2016c9271346 0x1e8c68887299a7e 0x2c7a3cfc7fb0fe6))) (q (q (w 0x1b1441e8a451006 0x341453fc6510912 0x266c46b879f0b66 0x1ca23cfc6b912ae) (w 0x1c643fd83f90f46 0x1ca62b985790b66 0x2c7e6898a0d1a7d 0x29a403a84cf0e51)) (q (w 0xb7c16b82db0f3e 0x2c7c4ab899b11ae 0x98a394c5730af2 0x310e1ea8ae995d2) (w 0x1e7a64dcd751a09 0xf5c1ea836d072e 0x326c2688d110f36 0x235c4b587bf0b66)))) (q (q (q (w 0x15e42b789571336 0x1ca649387290ae6 0x14a23cfc359165d 0x1ca42218c9b8a9a) (w 0x169c09c856f0266 0x26ca394c92712f2 0x3f40bf43c7878e 0x2d40cc895919cb)) (q (w 0x72c66780a701b2 0x25ac43687bf09ea 0x32b402d807500de 0x27bc45783c716ae) (w 0x1fec3f8835906de 0x1ae439485ad168e 0x263c4bc8927005a 0x5740b8402d927a))) (q (q (w 0x1b246b086bb0e76 0x1d044e68cb11a26 0xdbc3fd87f30e6a 0xe3c184834e878f) (w 0x1f2436487151086 0x284426a86bb0aaa 0xf1c2d984ab02e6 0x25ac6b688af06de)) (q (w 0x25e44ab899b11ae 0x5ce16d82d705be 0x1d41a7c3fb129d 0x24f401681730e53) (w 0x32c43854173931e 0x344c1c9836d0ed2 0xf541eb8bd31a96 0x1e8c39a875f139a))))) (q (q (q (q (w 0x266c46b87fb0fe6 0x3464674473b92ae 0xf5c3cd89bd139a 0x1fbc2c147bf8956) (w 0x2844688872d196a 0x254a2c1c5b30956 0x1d6402047ef9aa6 0x1e7451889cd0792)) (q (w 0x1fbc1c983d50f36 0x1efc1b6858308da 0x235c39d85b30956 0x1c62020c9571336) (w 0x254a236c07507f6 0x1d423684ab099e 0x266c46b81730082 0xb449e898f12ae))) (q (q (w 0x41468f8b708083 0x35b44b58075028a 0xb6c1e38765115e 0x255c4cd88d705ae) (w 0x344c3fd873517a6 0x1cec2d687f3139a 0x25e44c780410b5a 0x82020c02d127a)) (q (w 0x1224246820700d2 0x32fc5e985b316e2 0x21043c587350fee 0x19443628843107e) (w 0xb5c16d876514d2 0x5ce32884708043 0x27343ac86c51966 0x1e643cd879d138e)))) (q (q (q (w 0x15e42b9802107aa 0x8658f83950d72 0x841e3ccb71499 0x235c01680410d72) (w 0x24f44c789571336 0xb633486088043 0x4cc2974041885e 0x10bc2c1c56f08db)) (q (w 0x1d6602089a28e77 0xb7c34e84f510d9 0x126c0c347bf85aa 0x2e1c0e58465199e) (w 0x3f443684f50142 0x9744ac805b00de 0xd0411282490496 0xf541c68133195a))) (q (q (w 0x193c2ee88af0f7e 0x1bec362835906de 0x1d6436786b9165e 0x1fcc3d1875f139a) (w 0x249c39d85ad0ff6 0x10bc309893d0b4e 0x186c4b58617132e 0x10041884249931e)) (q (w 0xb6c3df8a690c9e 0x266c46b825b05ae 0x2c7c1ca86b912ae 0x1044d185730af2) (w 0x185c4cb861b12d6 0x197c422425b8c26 0x1b5436285b30623 0x1e844f789cd0fee))))))) (q (q (q (q (q (q (w 0x1cee35c87990f36 0x1cec1ea825b078d 0x268c37d86b9072a 0x265c4b582490082) (w 0x8430986170c36 0x24f44c789790b4e 0x10c409a852a8043 0x8be11786008083)) (q (w 0x1412124cd6907a1 0x1e741e8425b89fa 0x32fc38243c78792 0xfe43c587350f82) (w 0x16cc38c87fb07fe 0x51a382c0750c36 0x333c29347078e0e 0x4d4641473b99e6))) (q (q (w 0x1bbc46c83ad192a 0x1efe2b78a208eb3 0xe9c37047ef9346 0x2fb4131483f8dde) (w 0x265c1168c93108b 0x1b8a4a9c65f0cd2 0x1fbc0104b1f8766 0xa5c1488b10970f)) (q (w 0x204a588c9cd137a 0x21b464984d3147e 0x19a41f0899703ae 0x20fc371837f0cbe) (w 0x236416a85a10766 0x25ac4c7861b133a 0x9543ac89270dde 0xbdc1d386de97db)))) (q (q (q (w 0x168458f4c838dde 0x263c30d8bed12a6 0x249c377896b00ea 0x268c5c382550eb2) (w 0x1daa3acc02112f2 0xe641cd84711622 0x16cc38283f90fe6 0x254e03a861b0e32)) (q (w 0x2c444f78d0105c5 0x1eec3d987b10f16 0x271c68682e2963f 0x514396872b1622) (w 0x17945d4826085c7 0x10a45c3c5cf045a 0x2dc410383ff08a6 0x2c7c17181050212))) (q (q (w 0x1f0423887a50ee2 0x186c4a984d3099e 0x32643fd42e380ea 0x1d430d85b30e0a) (w 0xe641cd876a8e0b 0x1d6c3628cb30ca6 0x1cac39889cd138e 0x32d43b8c6b90e5a)) (q (w 0xb8c38284cf08e2 0x235c2bc85731982 0xf144bc89571336 0x25ac4c7861b0042) (w 0x2d5c3fd42e38eb2 0x1d417189aa8e0b 0x8b413042e392d6 0x254e5dd83328eb3))))) (q (q (q (q (w 0x11c4690865118e5 0x266c46b81050e1a 0x1c340b94b1f92ae 0x1cd44e68cb10d8a) (w 0x35320b9c7fb0fe6 0x200c2f085e90d4e 0x1b14421883d0f16 0x16cc682848b0912)) (q (w 0x235c35c8b1f02e6 0x1a422189571336 0x265a0b9c06f00be 0x5cc30986171a52) (w 0x37c05a80b7049a 0x21b418084f503ae 0x263c12a805b00de 0x12244a74173864a))) (q (q (w 0x30c38285b31a0a 0x17a622189571336 0x1b143288cb508e1 0x1fec3f98735139a) (w 0x1c164ab899b11ae 0x4245b88403129d 0x2c7e4ab88d7020a 0x1da41cc8309065d)) (q (w 0x1dc44e38b111a1a 0x2c7c0a2872d0e56 0x235c3e084710ee6 0x21b23b8c9571336) (w 0x16cc3b884d10bd2 0xf822f4c6b90e0a 0x17a2382c30103ae 0x25e466085730af2)))) (q (q (q (w 0x176c4a745e98fde 0x32d439689cd0d8a 0x255c4cd88d708e2 0x10044a747718d72) (w 0x89430747718ee2 0x5cc3b885e89623 0x33043f785790ae6 0xb8c0108979131e)) (q (w 0x324c258860082e7 0xb8e11685cf0c2e 0x320c31386690931 0x28822f4c6ef0cd2) (w 0x1fbe4d187718b42 0x1da2510c02112f2 0x1c2c32983990736 0x32c468f86c50dae))) (q (q (w 0x1cd44e689ef17a6 0x16b43fd87f30fe2 0x255c4cd88d70d72 0x844bc898f1982) (w 0xf72010ca2102e6 0x11a20b9c359071a 0x2c7e3138a21885e 0x2eee26d84e71065)) (q (w 0x64c2b3849701b9 0x2840bf81870aba 0x169c64d8cf301fa 0x25a5f6c3010702) (w 0x38405a819919ca 0x333c05384ef01ba 0xe0412a813917da 0x13d46784bed8602)))))) (q (q (q (q (q (w 0x21b4656830117da 0x7040df88af127a 0x25e401081af036a 0x2b7e56f8b2e8043) (w 0x16b25f6c5db0d89 0xf1c0a24c998956 0x32ce38383d49937 0x8041b686531811)) (q (w 0x32d635c8b469813 0x205265bc6e718e9 0xf043704ce58f16 0x2cfe1b78b3e99d3) (w 0x33c62bc85730ee5 0x34662bc85730f81 0x1792694c8270ea9 0x7c40fb81f31752))) (q (q (w 0x28ee51d85ac83e7 0x18025d4c5a112b5 0x185c2e7822d108a 0x35360998a2e9a87) (w 0x16ca6a9c3b307b9 0xbac1464d6989a2 0x104c2974d6d85ee 0x2bf657e85a89adf)) (q (w 0x356a6b8c3810645 0x19726adc42b0862 0xbb406e4d738556 0x1026204846a9aeb) (w 0x58c0bf4d7789d2 0x283650683d69af3 0x35ee215859f0a49 0x35f6541841108cd)))) (q (q (q (w 0x183c30482cd0499 0x2ec61e48bb09aff 0x11826bbc0871aed 0x11826c0c4690052) (w 0x28cc2834d838822 0x27bc36a4d858b5a 0x36263fb85ac9b0f 0x149a6c5c65f1911)) (q (w 0x1b4a6c6c431026a 0x36462d68d8f942e 0x826c9c6b90da5 0xee436f40218d5e) (w 0x365617c82ed051a 0x1b7a6cbc66f1695 0x2dc06e4d998ce2 0xf0436f4d9b85da))) (q (q (w 0x365434d4d9d8ce2 0x35160388d449b2b 0x132c22784af0b61 0x36862ed85049b3f) (w 0x5126d1c20d0bc9 0x34741ea44498892 0x105e20b8d229b4b 0xfe61fc86510bc1)) (q (w 0x2f8c17982e70519 0x104c2284d238d2e 0x349669285b09b4f 0x1092691c6691a45) (w 0x1ea440e4425808a 0x14123d4c655080a 0x1a845484da9953e 0x10044dc4dab8bc2))))) (q (q (q (q (w 0x26e64e68a310ca2 0x51a64ccc990b65 0x94c138406580ca 0xe4c119832c9b5b) (w 0x12b425485fc9b5f 0x18a469144ad9a4a 0x349640f86669a47 0xfac1f4844f1281)) (q (w 0x37c01180dc9b63 0x36d616e83d69b67 0x18026dbc23d0675 0x1492210c421046a) (w 0xa641064db98b2e 0x19a431386088533 0x36f6201850c9b77 0x1b3c304845b0c15))) (q (q (w 0x36fe1b486c688b7 0x15425e85230875 0x15b423b85689b83 0x15b637a86b68ad3) (w 0x8c0584dc38c72 0x16b2011c0dd01be 0x13642e540b18376 0x21226e2c59309b3)) (q (w 0x12f42204dc78f1a 0x22c07d81589b93 0x1a7c3528c3e9b97 0x30fc6d586ca987f) (w 0x373609381529b57 0x373e592884f0da9 0x29226e8c6691905 0x2d4a6e9c5350242)))) (q (q (q (w 0x195c34e4b538096 0xcfc02581549bab 0x16b450a85149baf 0x37660938528942b) (w 0x2c2635c8b091091 0x2d1a6edc3751366 0x20c0ac4ddd8d42 0x378637386b69bbf)) (q (w 0x10f26f1c1270a55 0x37962958529097a 0x7446f3c11d02ad 0x18c435b4de980ee) (w 0x30641d383de9bd7 0x2d1c3508a149bdb 0x269465385fc9bdf 0x4840a94ca78832))) (q (q (w 0x37ce3778a769be3 0x101637e87a70809 0x3823d3c9cf0d99 0x30a44d249cf814a) (w 0x182400f860a9853 0x26945038b649beb 0x37e637386e09bef 0x37ee07b8083029d)) (q (w 0x1742642c2cf1909 0x1a626fec129025e 0x14326ffc64f0992 0x14c1274e0187f6) (w 0x31b419e8c851c07 0xcf25e5c3ad1796 0x38161d686e10a3e 0xdee1bd8b8b16b5)))))))) (q (q (q (q (q (q (q (w 0x37d258ecb1d0b59 0x28943004e078c46 0xdee1bd8b829c13 0x2a4a705ca970dc1) (w 0x38362e7861507f6 0x2e2e0eb8b8b07b5 0x5c2707c2eb07b9 0x1bac3704e1182b6)) (q (w 0x361e6c388369c27 0x115270ac2c3049d 0x13c434e4e178f62 0x386e60186d49c33) (w 0x26d2547ca8f0a11 0x65c0c04e1d8ade 0x140450a4e1f831e 0x343c1eb4e218ae2))) (q (q (w 0x13c42e54d0f86da 0x141a712c5311c47 0x43428b45518aa2 0x353e6a7877c9c4f) (w 0x1bdc2e34e29862e 0x38b635788fc9c57 0x253a717c163113d 0x58c44f8e31836a)) (q (w 0x252443f80751c67 0x14dc299853b1282 0x252c0a04e3587d2 0x2f5a71bc1b51297) (w 0x24ac4ad836f0366 0x25242e38e2b0dd2 0x6240b1889f1c6e 0x14a4081891507d2)))) (q (q (q (w 0x21fa715c55d0abe 0x38e62948e2b0242 0x218271ac55f1c6a 0x5c403883591716) (w 0x1f6439a8741027e 0x65444f81b50a1a 0x2304081816302d6 0x21fc0ad83e912aa)) (q (w 0x38ee0da85b282d7 0x1c413a82fb10c1 0x18b400f8e3300b6 0x21fc0b5852f087a) (w 0x14cc29d89411292 0x157c23e83e90a6e 0x157c71c8e3511ca 0x38ce29d89ec82d7))) (q (q (w 0x38dc7174e398abe 0x38f643f83e90206 0x1f6413a87a31701 0x704718850d00b6) (w 0x10f4316801f1c5e 0x38ac29b8e3d0a5e 0x11f41f48e3910fe 0xe5471a88e50abe)) (q (w 0x5ae48a816b1256 0x5ac4a485331c55 0x2e046e9887e9703 0x10f20b5c16b1292) (w 0x37845c0c63f0c5a 0x157c23e853b0a4a 0x5ac4ad8e3511ca 0x38bc715887e9c5f))))) (q (q (q (q (w 0x38d639a81409c57 0x11f471cccb70879 0x14dc0b5895b0abe 0x38f4297416b9c56) (w 0x38ac299894902d6 0x33da0b5c55f1c5e 0x389c715c7dd1462 0x38f61f583ed1c5f)) (q (w 0x142271fc1c10281 0x28647134e419462 0x38f44a24a1987d6 0x254466688e49c87) (w 0xfac30986250c76 0x33da722c81107de 0x5c2723ce450faa 0x227c49581bb06de))) (q (q (w 0x256c37081630766 0x1f3c3a089c31626 0xfb41f58cf70fb2 0x5ac4a2855f02b6) (w 0x392e373895a9c93 0x33dc3e789c31626 0x171a726c3ed07d6 0x157c724894903aa)) (q (w 0x5ac721887f0aba 0x39344a4455f922a 0x5ac4a2855f0de6 0x25247268e488abf) (w 0x390c43f89450a82 0x5ae2af891502d6 0x157e1f683eb1c4d 0x1b8a721ca89062d)))) (q (q (q (w 0xb440d54e498ce2 0x14c42e142d18dc6 0x389c4a24e4d89e2 0x394627b85c89c9f) (w 0x255a729c36f15bd 0x10b4304416b82d6 0x86419146758cea 0x181e2c586069cab)) (q (w 0x395e1f683eb0a2d 0x396633785910dc5 0x396e009800907cd 0x1bb45584e5d89be) (w 0x317662e83169cbf 0x39862e584bb0355 0x29da731c4d30e31 0x74c0a94e6585fa))) (q (q (w 0x39a604a81549ccf 0x39ae1f783eb1999 0x360272ec4eb1cb9 0x1b8a736c42f09e2) (w 0x168c3714e6f8b2a 0x36046c14e718cde 0x1f3c4e1872e9b07 0xfac29d8505128a)) (q (w 0x2c6a739c3e907da 0x35ea73ac3ef07d2 0x1c6c4044d7b8a6e 0x14aa73cc3191cef) (w 0xc5a73dc529097a 0x292273eca1b0eea 0x1e343c14a498a66 0xfa41f68c5c9cff)))))) (q (q (q (q (q (w 0x3a0e4ae879a9d03 0x1b82742c2ff04e9 0x18647354e87832a 0x12fc37386dc9d13) (w 0x38b2745c59d0a5e 0x1f3c746ca1b0606 0xfbc1f68e8f99ee 0x3a2e745895b0d72)) (q (w 0x14926bdcd7b12ad 0x1ae47464197832e 0x1b8a746c3ef07da 0x3a344ad86e70cde) (w 0x33dc3e7851f032a 0x147e48a89571d16 0x255c37381950dc5 0x3a44746895a9d23))) (q (q (w 0x147c0cb8dc1097e 0x3a2c6bd8cf70f9e 0x65e4a28957122a 0x38e228fce8d0f9d) (w 0x35ee294852f0a6e 0xa1414486e71949 0x5b64aa88c102da 0x28764aa88c11439)) (q (w 0x250447284e71581 0x1262560c6150c2e 0x17f4472865f05e6 0x2b041f783eb1cd6) (w 0x184c2fe4ac18cb6 0x25444a6865f1582 0x1b9c65b86ad0dc6 0x2872560c3ef07d6)))) (q (q (q (w 0x5b2560cac10dce 0xf9c0048ac102c2 0x256c6bd80ed032a 0x2aac4a289550a3e) (w 0x2ea20b6ccf70f9e 0x251467b816d0a3e 0x147e16f83d482db 0x2b06217862b1505)) (q (w 0x5ac48a819702d9 0x1ab44a6416d92ae 0x329c5d4c615032f 0x25043738cb712a2) (w 0x270c55583ef07da 0x37063738a589af7 0x256c59e856f1af6 0x33dc3e789c30e5e))) (q (q (w 0x32dc4a84d7b87d6 0x256c59e856f1752 0x150c4a083eb0e5e 0x157c43f89571af6) (w 0x252467b87cf1386 0x17f271cc91502da 0x32dc6ca89510cbe 0x132426988610dce)) (q (w 0x25047228e391b62 0x15bc4ad8d7b0a86 0x157c59e872f10fe 0x1f544e18aab0f6e) (w 0x25240b68cf70f9e 0xfbc4aa88c107d6 0x39720b6c957122a 0x2306558872f92aa))))) (q (q (q (q (w 0x2302558c3550dc1 0x2932460c6e90a82 0x1edc2294d7b8d72 0x256c35c8e8e9b63) (w 0x23061f783ed1182 0x38e62a086f70d6d 0x255c0b588c11229 0x2d44596416b82da)) (q (w 0xc0c3c648c19026 0x14cc71789449cbb 0x202a745c3ed07d6 0x25444728e6b00ea) (w 0x3a2c35b8c650c76 0xfa41f58a851282 0xdbc5eb480b8de6 0x146e086851a9cd7))) (q (q (w 0x255a727c5331c9d 0x5ac43f816d1016 0xfac727480b922a 0xfac28d4e4f87da) (w 0x163c4a2451b87da 0xc0c3558b250a36 0x15bc35c83ef07da 0x3a3e0f385c89d1b)) (q (w 0xfbc1f683030d55 0x2c947168e918d72 0x393c3098c389d27 0x5ac43f880b1d26) (w 0x202e48a895702da 0x322e645858d1d0d 0xfb46458a191289 0x5ac43f891507d2)))) (q (q (q (w 0x5b4405895b0dd2 0x81473c480b92ae 0x2392645ce751433 0x3a2c4054e4f8c76) (w 0x5b40b5887f122a 0x7642e5416b92ae 0x149402a852882db 0x391e72389149017)) (q (w 0x14ec4a4802110fd 0x322a73cc50f0a66 0x253473c88fd0606 0x10de21b85269917) (w 0x1bac4954e798262 0x3a444df895b06d2 0x3a1e3ec8a9f0e36 0x1422745c6f31291))) (q (q (w 0x3a1e1f483ed1d0e 0x1adc749c6af11fa 0x286c36185e09d2b 0x25344df83030c2a) (w 0x1ab438d8c6111fa 0x1f643e787d50d5e 0x3a5429b894119ee 0x24541f783e907da)) (q (w 0x14dc29546c39c8e 0x186c0cb4e9580a6 0x91c4728e951282 0x4c429741978872) (w 0x10e40cb860e9d2f 0x14c299852a832f 0x322a74cc4390c1e 0x91c472852b0d5a))))))) (q (q (q (q (q (q (w 0x10e40cb860f00a6 0x245472386c312a2 0x14c295419782d6 0x322e27585cc8d87) (w 0x3a6e1f58e2b1679 0x65c4a28cb70ade 0x3a7e2bb8e9a9d3b 0x10cc3568b531af9)) (q (w 0x3a42219c0030c56 0x256c35788fd1b52 0x24541f483ed1d3a 0x3a766bd892a9d23) (w 0x2cca22dc66908b5 0xfbc1f483ed1522 0x3a86312845a9523 0x3a72751c6690dbd))) (q (q (w 0x2c4c592884f0dea 0x392c1f683eb0aee 0x38f671e887e9c97 0x27e274ec9490a82) (w 0x21fc08188e500fa 0x2aac2af8e571d12 0x252467b87cf1386 0x395e4a289511d3a)) (q (w 0x252472b8a851281 0x24540b581971d22 0x38be717887e9caf 0xfb41f58a590a86) (w 0x3a7648a8197128a 0x37c55882a31439 0x218405a81d101b2 0x16c2b7887f12b6)))) (q (q (q (w 0x157c58984c909a6 0x2c942278453134a 0x1864744881316a2 0xa8e1f483ed07d6) (w 0x218417f80b517f1 0x287603e84c909a6 0x113c3d88aab194d 0x21fc4ad8a1d1752)) (q (w 0xfb41f5855f1626 0x1a6a2afc3ef07d2 0x134c32f886105fe 0xfac22785fd0992) (w 0x28765d483ef07d2 0x1f843db88111c8a 0x250415188e50abe 0x65c4a2816b1d3a))) (q (q (w 0x395c7488951122a 0xa8e2bb8d7a82d7 0x251472b8e4b02d5 0x6aa0b5c915032e) (w 0xb82059c38d0166 0x27ec1ed41978eda 0x2ac61ba83168abf 0x2fe620884db08d5)) (q (w 0x6aa722c4c90b51 0x163c2964e57817a 0x3a4627585c48a5b 0x2ac274ec11d029d) (w 0x13942e24ea58606 0x5ae0b589569d4f 0x1732397c00f0e5d 0x3cc0774ea983aa))))) (q (q (q (q (w 0x16342e14eab8236 0x396e0078e5a9d5b 0xb9c13782c907c5 0x137c4aa872e9d5f) (w 0x396e4aa8e5a8e5f 0xc5a21bc125086d 0x162472d4eb18dfe 0x3a061ba8e809d67)) (q (w 0x3ade2b28eb5913e 0x3a0275cc09508d1 0x18ec35b4e818606 0x227c7408e2c9d77) (w 0x1bcc7544e818aca 0x38ac28d4e819d02 0x3a344ad858d128a 0x3adc2e189150ade))) (q (q (w 0x3a0443f83030de6 0x171228dc91512ae 0x38b2740c565039e 0xcba28dc9570a36) (w 0x158c75a4e8d872a 0x5b62ca816c9d53 0x396c75485890b85 0x23f45a583030cd6)) (q (w 0x255431286af0d5a 0x26f45998e2c9cb7 0x25344728e89101a 0x2a14318863b1282) (w 0xfa472d89510d6e 0x146c4ab891507de 0x3aa228dc9570de6 0x1abc2b088fd0606)))) (q (q (q (w 0x255c0b589150e5e 0x12dc759416b8a36 0x1e720b5c51b02d6 0x13ac0b5472f95f6) (w 0x38bc4a2416b8a36 0x255c0b585330a82 0x5ae48a83ed07d6 0x183a28dc3690629)) (q (w 0x18ac2178d7f1d2a 0x18e474386b69c5f 0x245435788fd0a6e 0x24542a18e3c9cb7) (w 0x38f66e08e5b128a 0x252471e8e9f12b5 0x38f672d894502d6 0x253272dce931229))) (q (q (w 0x396c35b4a919522 0x2a4447e4e479c8e 0x38f44a086af0d5a 0x1edc50e89509523) (w 0x1f3c3ea845b1556 0x3a6c2bb8cf712b6 0x250454888e50c76 0x14ec4a28e4b1c7a)) (q (w 0x2454723816b1292 0x391e05380e0943b 0x2ef40a14e4b89de 0x24ac37a83e49cb7) (w 0xd640a381af0382 0x1c6c39a8915137e 0x134c43082ff0fb2 0x33dc3ea87b708a2)))))) (q (q (q (q (q (w 0xfac1f48a1d10fe 0x5ac4a48e3d1282 0x5ae7168a9111ca 0x2994228c1fd04ed) (w 0x218417f86af11fa 0x1c6c0b5805b00e2 0x239431d8cf70fb2 0x250450e887f1522)) (q (w 0x1a6a0b5c9151c7a 0x894137486189b6 0x5ae0b58956922b 0xf4250ec2550c81) (w 0x9141394a918376 0x38f603f81569c5b 0x1ab44ab4e878246 0x375e0918dd69d13))) (q (q (w 0x17aa749c1e102a5 0x1f7c4954e958cb2 0x8945144e9b92b6 0x33da74fc95b0206) (w 0x3a7c3004ea98f9e 0x270c5558b130a2e 0xfbc1f683eb1d52 0x1b9c74d4e9f82d6)) (q (w 0x150c5158e9b8dea 0x185430b894111ca 0x1ada74fc3eb1d3e 0x254431283eb1d36) (w 0x39cc22d895a9d37 0x3a7c4a886251d36 0x116e744894d12ae 0x5ac739c1270679)))) (q (q (q (w 0x3a1c0c88d8c9d53 0x1fcc722846a9d67 0x93c518863f012a 0x309400f8cf7087a) (w 0x14a4295856f097a 0xb240b5853b024e 0x116c4a289571d52 0x6460c881569c8b)) (q (w 0x5ac0938e45067d 0x393a22dc45b128a 0x3916309894d1cea 0x201c67bca9f19ed) (w 0x1abc47e8e891c8a 0x116c4a485411872 0x391604a846a88b7 0x54a22dc45b12ad))) (q (q (w 0xcc0aa4e4f83aa 0x1346f14e898052 0x14a422c81909bc7 0x6460938c0f067a) (w 0x11661c682d5079d 0x3ad674486ad081d 0x245c4724eb788b6 0x23f474f8e7512a2)) (q (w 0x253420780290d5e 0x1ab422d816b12aa 0xfb41f58b1312b6 0x3ada48bccf7100e) (w 0x245c4a4854117e2 0x253248bc3ed07d6 0x38ac48b49559d3e 0x49c29d8eb4922f))))) (q (q (q (q (w 0x5ac22d8917128a 0x3aa475983e6922f 0x5ac0938e890322 0x245c0c8c45b0a86) (w 0x2c4e542891687cf 0x25241f389551289 0x3a6c74549559626 0x1adc1f389451627)) (q (w 0x1ab44aa89510c56 0x1ada1f3c9170a86 0x245e1f386131626 0x49c5218e89081d) (w 0x116c4a88917128a 0x251248bc16b0d5a 0x1bcc4a481911d3e 0x253448b86151282))) (q (q (w 0xf9c30986b70d5a 0xa471688e48323 0x253420789db0c36 0x2544309845b02d6) (w 0x6442a189411752 0x55a0c8c6ad07ce 0x7840a743e7812a 0x6460c88956881f)) (q (w 0x11846c0849d0821 0x11cc26f8d9688b7 0xee440248e58dda 0xbb4146837d122f) (w 0x2d4527494585f2 0x29c0c049558872 0xb9452e41818aca 0x904173827493b7)))) (q (q (q (w 0x106412c8452949f 0xe6c5344a5d956a 0x1ae44e94b138732 0x9dc16182729753) (w 0x180415f823697e3 0x137464b42378bfa 0x365e35c8d9099ef 0x1fe2511c6f11445)) (q (w 0x223c004800f0026 0x4344f3832e911f 0x9b2715c9c3138e 0xc5a73ac031004a) (w 0xdd4364482d905a 0x1dac6af4e8b8d72 0x3a7e1b986c89d37 0x53c0a980910a89))) (q (w 0x84c17882709d53 0x12a42134eb3810a 0x7c40fa851a9d6b 0x22dc1b48b410a37) (w 0x1683 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372529668),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(15,1121523314164293729),(16,8412530502476195242009),(17,515044718053547161499015979150),(22,140203303690438),(32,972895730502393991),(39,113260906021007),(50,1261025489527644165),(88,1585320401457127453),(89,999887088273317903),(106,139654687866980),(115,24483625863555102978187268),(138,212945636025510543657585917956),(179,999920078253432979),(181,1491011),(182,9445881507353825247377),(185,1153027619290603581),(192,68009641239055374371422353),(200,1253443),(203,14314894102872073764880),(249,3837377668280098250760),(262,10773132750418941878276),(263,10773348923201055662084),(271,810742502202318980),(272,131401304367238),(273,1026919682631049348),(279,108202698242201285109817351),(283,7261830578286269596025549368918022),(284,10847144907794660253702),(285,10847144912193109417990),(292,38387896201692564689485856),(294,819750800968704134),(295,1035923583082487942),(296,1035927981128999046),(297,1035927981531652230),(301,22817759300),(320,14794766160564486242338),(332,10773389459995748507652),(337,14093884482798926438455),(338,1153052362061512877),(340,1144045712428351662),(360,77380661294717441678770326),(369,13208332683068297371689),(390,8458747765989792588135969497448466),(392,1153049055405645905),(393,18135842874291025558609932),(422,155039394127890),(423,454903696686522376),(445,9445786914165840126097),(446,8633927506343123763357),(453,103915929854108),(463,311992928795602618697247981602),(464,14757962747159199006766),(467,9408893426020367302818),(481,628940642424331266672850813070),(483,1265547233580253216),(484,3449113),(499,7969898756287098986646),(504,887298196832829572),(505,896305396087570564),(508,13134550210374361784393),(514,2028429149014349121198275170451460),(516,70125667467949770584162437),(518,112163609419908),(519,8301741982433502462088),(520,125358017388676),(523,108202698242201286787850313),(528,108202698242201285713911815),(530,12027664488512367419431),(531,12027736546106405347334),(532,12027736550504854511622),(537,1121523315305422983),(539,8191327264457945718919),(541,963883583378350214),(542,1035941177416278150),(543,1035945575462789254),(544,1035945575865442438),(547,1531268958182236169),(548,84627796074365790785314838),(552,1044931881915711525),(556,1441256895997812796),(557,71637415128356456089854150),(566,122060220711095),(568,15053020595190753755202),(570,923326993851793540),(573,932334193106534532),(576,986377388634980484),(578,1837524729771876418),(588,1153052362061488304),(598,886471457437845056170932953120),(610,1013428127551529110),(620,77379554490087314904653984),(653,169329153187875),(654,8302025743849005645984),(655,11806208975237504303121),(662,1013428677844213895),(680,22817792091),(683,7084117225690567483415),(684,15827855906080488570906),(687,70729281737441757120184480),(692,15034196124),(694,136904768684225),(705,118210789040223),(744,756685010740740136),(751,1603340298196131908),(756,77077655117103333312569506),(771,68010194893611054185111712),(776,1148545463832068262),(810,1639370194458083372),(814,130307430383788),(818,1648378493358686254),(819,1648386740299874350),(826,1148545463832142025),(828,1144045712428294318),(853,1927607717301207090),(865,972895730300936327),(894,14351864145614343290884),(895,2810165),(896,14499438098204019703812),(897,11437553318590417379366),(898,1153027620231151761),(899,176473763946504),(900,14352044302795457003554),(901,14942159955973048942596),(902,15089733908562725355524),(903,12752183449),(904,27984887861),(905,2398346971950310694934),(906,14499618255385133416482),(907,1720506462113882234),(908,31435650338658765123092488),(909,3547445),(910,47830903496726),(913,1720444884026376251),(914,3547409),(916,454903697290559513),(919,2695489),(921,3514649),(922,3547417),(925,9150557956290641444996),(927,3514653),(928,3547421),(930,3318049),(931,3350817),(933,3252517),(935,3252519),(937,3350823),(940,89464348038150891455676424),(941,3481897),(943,3547433),(944,124826092160020613624643610),(945,12433582936723997425730),(946,14610298719827390726178),(947,14499618272979467206722),(948,14905446625006743552034),(949,15089914065743839068194),(952,17114521793),(953,14942340130748496445506),(955,29319919505397767626555414),(956,77380034159485224383545516),(959,125357747904517),(960,572010485298741280),(962,3137847),(965,3547447),(966,1878068121400131634),(967,1945622115810689074),(969,10331293683938851291161),(971,1026900988382969956),(975,25502916735),(977,3547457),(978,3252551),(979,486442091439161376),(980,32946918275626545650696196),(982,3252585),(986,1157564758922084416),(987,3481929),(988,118761685434463),(990,3318097),(991,17114341471),(992,14610298737421724516418),(993,900800198816596040),(994,864771401797632064),(997,1143994578694602878),(998,140754602934479),(1000,2941269),(1001,12950091770787864870978),(1003,3726611638194505326621),(1005,31133566489237843035324438),(1007,572010484829044801),(1009,63473212966838806576712375464853078050),(1011,963850593599782998),(1013,819735405523927094),(1014,1035908187637710950),(1015,136353871831166),(1019,3514721),(1020,684627416702812184),(1022,1008886589873487968),(1024,1878060425221546052),(1025,3449189),(1026,104466222637213),(1029,122060287959175),(1031,3449191),(1032,3481959),(1035,810728206269186100),(1040,657604719426961424),(1042,7084373967159050666048),(1043,1860020734655873062),(1044,126034354072493372836585513),(1045,8523409190730717143175),(1046,51177427936563469212387987541343649796),(1047,51177427936563469212387987541813641222),(1048,6308945942),(1049,136354073264332),(1050,1724912745834758166),(1052,7674624745369370738828),(1053,9445804950009323200717),(1055,9408893441963420123298),(1058,13245230645675735433224),(1059,574473093641759578005508784260),(1067,571997214337965579348380541060),(1072,9445804950007846609072),(1073,3969674219586581375372662935562599130225475618),(1088,8486403092793753395252),(1095,981897982155882520),(1098,1144039663100477509),(1104,98966516015165),(1120,108504818881517118028062745),(1138,9408893447463327506639),(1139,9445881507354093748431),(1151,30528402481531046802366469),(1162,1044931881915940903),(1163,140200350539933),(1174,1071984270166646953),(1185,9445881489758954578080),(1186,77077654891907956163715217),(1187,262468376417292007190525165572),(1189,37385543032854),(1191,37385543032840),(1193,18740379517029239962648584),(1194,69823398943887340076073095),(1196,136349240836228),(1198,3416132),(1234,12618036868861838114889),(1235,12618036870511105556559),(1236,2892057),(1237,436900843049132040),(1238,436900843049132054),(1239,99517413433477),(1240,846776247090651269),(1241,210015244501054),(1242,188022797295638),(1243,6383316631413488566420),(1244,27985223757),(1245,1720444882952806462),(1246,3416421),(1247,169328817659957),(1248,1148536666665377990),(1249,3383639),(1250,2810185),(1251,3383607),(1252,2547993),(1253,2287643992258695602198),(1254,3416445),(1255,62870636653085369849487496),(1256,549498534677430352),(1257,549498534677430304),(1258,4501460470880117825568),(1259,1540278906014556182),(1260,28318010464902690997973752619012672195767316824068),(1261,8633945523490613698722),(1262,1261055728110796825),(1263,2810137),(1264,1396183508611162134),(1265,12655038443398636167190),(1266,1013432525396541492),(1267,1540282755446104086),(1268,1396149973036736534),(1269,2785367),(1270,122060287959193),(1271,3383679),(1272,3137917),(1273,6936791011218812985484),(1274,84122774044758),(1275,1053947328648847525),(1276,1013428673683046536),(1277,1053948428495978658),(1278,972883632652992648),(1279,13208364209916567396422),(1280,1121515614495309896),(1281,119307280056392),(1282,119303454654488),(1283,2810197),(1284,136350247157824),(1285,2531613),(1286,1715907196182986784),(1287,9408695258289840373902),(1288,311992929939422362203222278210),(1289,9408708756992618053774),(1290,3579091736498884837398),(1291,3137889),(1292,1607840595865649193),(1293,1860053722890649650),(1294,9150634525732254580777),(1295,3449141),(1296,70126220906306276918108296),(1297,140202833797313),(1298,2941271),(1299,2548021),(1300,140200014823574),(1301,1153058408301666473),(1302,13134550210373355077668),(1303,17114259606),(1304,3416405),(1305,2892117),(1306,3579091736498885148704),(1307,1044962120432017577),(1308,8560329699926144901289),(1309,176478126587936),(1310,2629941),(1311,1932097572764778528),(1312,229251731570724),(1313,1040450275608436886),(1314,3449173),(1315,3025572305850524213260),(1316,136904298913942),(1317,1720444884026638419),(1318,14093884496543291547703),(1319,1044962118888398984),(1320,3137857),(1321,7969682573058013397020),(1322,93096660177781470909579305),(1323,7010469897823791005838),(1324,140754200232137),(1325,12986944727088527310875),(1326,59489605699247644798192750719882567717),(1327,977380085454143540),(1328,8191061518541202309262),(1329,77380439978843247753101464),(1330,169328482099236),(1331,491573),(1332,2150158270771006118241827568320546),(1333,100616656568455),(1334,136902620020788),(1335,13422362676),(1336,7933005284632488460420),(1337,846776247359185044),(1338,12282150975),(1339,1153061705292841113),(1340,118761685852295),(1341,45082124427286),(1342,106115154387079),(1343,549496335922503757),(1344,140202229817497),(1345,8560262140434176327816),(1346,16711950537),(1347,3416373),(1348,2793781),(1349,369332556396904484),(1350,119307279974472),(1351,3984965149814424223812),(1352,11806353092076257116189),(1353,3837377684775524401188),(1354,53331683213344),(1355,9408893424920318804130),(1356,1724914395571945504),(1357,229252738285621),(1358,1909563628957499421),(1359,3514709),(1360,7895931627206777421888),(1361,1044941227764777096),(1362,725165861937872960),(1363,127554691555464),(1364,1013428677844189334),(1365,3383655),(1366,1720444883154198590),(1367,110512261324936),(1368,169328347856925),(1369,1040442026653720711),(1370,13208332683068834390054),(1371,9445804950007913750725),(1372,127005875314838),(1373,633896030576569881606447734944),(1374,8560158544446727987336),(1375,1153027620230996128),(1376,75264155639668450709282952),(1377,10939973686),(1378,9445804932963134414984),(1379,905329639316308104),(1380,1860016886029533206),(1381,3121461),(1382,67073766473757),(1383,3121509),(1384,20737638460),(1385,2302034),(1386,70730683680981960566825122),(1387,4685765761687045423142),(1388,3121495),(1389,11437553318590417354790),(1390,1121514518205350023),(1391,571992890965196832),(1392,4685765758938132135974),(1393,2793769),(1394,11400556238304780271652),(1395,7969714102104837128325),(1396,11843278096073809510408),(1397,8560262140434176311432),(1398,549472143445213220),(1399,169330361204789),(1400,13540387581146570522690),(1401,274854729019115366590001463342),(1402,3449175),(1403,3137879),(1404,1724930340168548422),(1405,3449161),(1406,31435650401713008532815880),(1407,38387896201690914952200230),(1408,5608458756888971116553),(1409,17614360195764927671581866039235985412),(1410,14429962423),(1411,3375186),(1412,25703735356),(1413,23690428476),(1414,549492486222348320),(1415,1387141674270367780),(1416,127558852591655),(1417,21103644591356310488466181658901839906),(1418,12581147876616525348872),(1419,11806488200064608370720),(1420,1396149973036736550),(1421,107598235323386771133603881),(1422,4686022487209387999264),(1423,8523368657784785150088),(1424,210015244632126),(1425,210562987049040),(1426,3514711),(1427,1400667318371532822),(1428,69825498636358),(1429,1026930679088717888),(1430,99135643779503741924089881),(1431,25502408764),(1432,9445602264932790042685),(1433,107598124629397786098835497),(1434,1153052362330144849),(1435,3579091724402914983968),(1436,77379886400858107520745629),(1437,1585320401457127449),(1438,188022797295686),(1439,549474892828114973),(1440,810683671215628320),(1441,2398355985748044693536),(1442,1153027620231151773),(1443,549492487161872416),(1444,486444290596741180),(1445,77380034159485224383807692),(1446,1544764912113598486),(1447,1441187618107924505),(1448,3514697),(1449,127558852092039),(1450,257515709381291302889053274120),(1451,238046415101960),(1452,120411020517526),(1453,9445786914166779691165),(1454,2785331),(1455,12953510038),(1456,193528073035808),(1457,136901278072884),(1458,186923755389001),(1459,3121493),(1460,3121220),(1461,25504153660),(1462,2531388),(1463,1026930678283411508),(1464,14647012050793696116740),(1465,136900472766504),(1466,8191210155471317213334),(1467,7969898756287098986644),(1468,1157562005511995444),(1469,1026930678417629238),(1470,208915397189701),(1471,9187383865151929393300),(1472,9187528000683587739782),(1473,9445786914167584997521),(1474,6641476438213530296372),(1475,257522661737762751783578664968),(1476,3557179421),(1477,70729281746455554384216209),(1478,532533),(1479,105565197238312),(1480,238047824592932),(1481,1157562005512503348),(1482,2531609),(1483,3121234),(1484,8188166226),(1485,3375212),(1486,114861087431616193937047612),(1487,99135754459968184181399577),(1488,153942432620552),(1489,8633945525140149616802),(1490,27984953404),(1491,13171443683126738976776),(1492,572016532814282784),(1493,7379454324941129851014),(1494,71333560125763489279221905),(1495,22079488068),(1496,1265547233580154912),(1497,756683907134595081),(1498,154487893917728),(1499,436893146467737608),(1500,1720444882952634419),(1501,136354073288905),(1502,2793753),(1503,18858262596),(1504,1265559329550417942),(1505,1585320401456832537),(1506,26297162157928486757777430),(1507,8187715613),(1508,1121502422839558304),(1509,9445881510101060608168),(1510,20669964323),(1511,140203706269879),(1512,140203706245310),(1513,10330424401798990340103),(1514,10330505466592283009046),(1515,571992890830938144),(1516,89464237222577360865640456),(1517,62870636653085369849487502),(1518,25501859891),(1519,28723085365),(1520,86321730322579),(1521,140203706269883),(1522,8523260544995784310824),(1523,176478126473248),(1524,3579028674008131698720),(1525,257522661737848330074049527816),(1526,1711434935657340997),(1527,8187994172),(1528,1044931332160127112),(1529,11806208974137992675345),(1530,864776894657568821),(1531,549492487161913373),(1532,574473094970060278545219911812),(1533,67076048199709),(1534,89464347903039054343880729),(1535,633902377769060650801203265696),(1536,7674638264415596716168),(1537,3137895),(1538,1121523316177813670),(1539,1121500771960406068),(1540,36876074875914471537483817),(1541,1013428677844263110),(1542,1013430327178879174),(1543,972895730301067411),(1544,900799093062967305),(1545,8633945525139679756445),(1546,140754602959038),(1547,77379886400860857709117600),(1548,1153027619627049120),(1549,369312763308326920),(1550,12544812900801583923264),(1551,8187953212),(1552,9445746381770938777757),(1553,12544812900800778616884),(1554,13356163207),(1555,2576140873485644109582156943425570),(1556,7261949420530040974526888299511846),(1557,8560302678878136598664),(1558,8486475169635688054937),(1559,140754200355032),(1560,12654934849062871531528),(1561,119988322814686348131360772),(1562,7969745628951496278151),(1563,56630687899670),(1564,136904768757976),(1565,633896029395829624506663829661),(1566,187474920702012),(1567,59380272234556),(1568,549494685379960892),(1569,257511175503540295367743766536),(1570,136904970149960),(1571,1121524412534521910),(1572,9445786914167584997536),(1573,12544812889799421141044),(1574,9445746394417134698656),(1575,36876074875930962869690397),(1576,968374536138596406),(1577,9445746394417134690464),(1578,77379554463061318959366301),(1579,9445746394416463216797),(1580,77379554476576516559077533),(1581,7969898751339095335045),(1582,369332556866691122),(1583,8597223188624259342489),(1584,3481957),(1585,972865490711134341),(1586,136904701649112),(1587,136904701649049),(1588,869298093987987519),(1589,127558852329543),(1590,140200686051494),(1591,103366240837765),(1592,1873567272162672702),(1593,22885122156),(1594,140754603008222),(1595,99135754491495030840434705),(1596,1153027618216861757),(1597,127005875159175),(1598,15348186522466875359270),(1599,8191210148874247389329),(1600,7674638256168252801159),(1601,9408911462958999412898),(1602,16040517807),(1603,12282355862),(1604,13208364209916567396390),(1605,9445746396616225038496),(1606,999899734335553686),(1607,9408893420521534013590),(1608,8301827554674377588872),(1609,108202919607636520111366185),(1610,140200686051478),(1611,8781650092566125265041),(1612,193520556695584),(1613,19647332235236435579551752),(1614,77379886544978794094362786),(1615,93701196901639459355156502),(1616,17114259609),(1617,77380661348783180349800610),(1618,77380661348778229326250146),(1619,59489890029361807156232181240839159881),(1620,118207835963539),(1621,118208037290131),(1622,118209647976595),(1623,1116998822943662096),(1624,1261038134381191187),(1625,2398355979149565435912),(1626,572010485298724896),(1627,140204444541150),(1628,572010485097414688),(1629,14429986999),(1630,1396149973036482579),(1631,1396149973036507155),(1632,136353871831094),(1633,1585336894333083680),(1634,140754602877118),(1635,106115690905654),(1636,9150400298414154760324),(1637,864779643436367888),(1638,108202698242201285109932073),(1639,136354408882380),(1640,981897982156210240),(1641,62870636594536924620849285),(1642,1396183508611162150),(1643,99135754586074471641456665),(1644,62871559003799854209179781),(1645,7674750854956036792455),(1646,1148524020469465248),(1647,53199119357155448965939336),(1648,869298094457880736),(1649,3137817),(1650,2941239),(1651,3113067),(1652,140754602934447),(1653,972895730905170070),(1654,25501859899),(1655,25501851677),(1656,122408425186410819356295234),(1657,136353871487108),(1658,1720444884831576111),(1659,8781650092015966797969),(1660,1720444882952527919),(1661,140754602934455),(1662,1148524020469465245),(1663,118761685827767),(1664,14094708658021262041135),(1665,262462633281657466569179283472),(1666,262470492148165809933201719312),(1667,1153061707239137463),(1668,140202632290487),(1669,13208337187766832357414),(1670,1396146124343336982),(1671,1711543784623677472),(1672,229255154540621),(1673,25501900859),(1674,9408902454111484059824),(1675,1148524020469465233),(1676,119688342092277903713206338),(1677,13208337187768711176199),(1678,13208337187768912715823),(1679,1261030437799796741),(1680,102762605831893551874621444),(1681,631420755293017883389604470946),(1682,1765480330611507246),(1683,1396220891536703526),(1684,1337603177880895526),(1685,9445881511203122577584),(1686,13134568226422474448964),(1687,118210252169382),(1688,210015244607582),(1689,1153061707843354814),(1690,1071984270166909129),(1691,140203236450505),(1692,99135754491495030974652441),(1693,115465402853049207104331808),(1694,8634103167071704154212),(1695,1441221704109482016),(1696,108312969494662),(1697,31133566412661804285370376),(1698,99135754568056224505602065),(1699,14021164873360542892076),(1700,140203236507838),(1701,89464348029139843910148101),(1702,17114521783),(1703,169876694179862),(1704,10367538570177045381128),(1705,1153061705292939440),(1706,4624904434351556853623944832589969),(1707,932341890627543180),(1708,127008023109777),(1709,579421832775745762476176982148),(1710,269902968788186869195566759980),(1711,1837529677708247086),(1712,122105418783587037975224354),(1713,127558852468911),(1714,981902380337037398),(1715,1153027620096893104),(1716,1585320400316006417),(1717,74961075566961964667256977),(1718,1053948428160475298),(1719,122060220317767),(1720,869294244891959444),(1721,130307430383781),(1722,7674633752568625479820),(1723,8560262140434175893637),(1724,8080520668986196787340),(1725,1720444882952658999),(1726,70126110225834137407783044),(1727,8560329690579020873862),(1728,8560262142083443769477),(1729,70126110225837986101665990),(1730,53332622852128),(1731,1715941285204705342),(1732,235851754487840),(1733,13208945174268498190374),(1734,8191327264457543311495),(1735,1589840495638331486),(1736,4686022494356415168544),(1737,210015244632158),(1738,633902377916819282314099179665),(1739,572017632325910560),(1740,140754602672303),(1741,936844940499099788),(1742,17181958319),(1743,871608923411475773052359835680),(1744,1531283803736940626),(1745,59156568533555079796155685157518770180),(1746,7261894951168312449307894763348000),(1747,12101960372664677203976),(1748,28790374468),(1749,14020011941960398438460),(1750,4706088535477877643381044008779910),(1751,11437445232199360462895),(1752,15680200877151237996552),(1753,7674638256168252850309),(1754,11806208974138261110801),(1755,104465886994601),(1756,1148538315999994054),(1757,140203236335814),(1758,22817841157),(1759,1711434935858372661),(1760,140204444418249),(1761,136903694819521),(1762,9445746394416597770400),(1763,1724945734069534770),(1764,1035950524204638342),(1765,7969898762884168753285),(1766,7969961814378463568020),(1767,1544804499364626494),(1768,9408893446911222489250),(1769,15101255833),(1770,9445777926760882086064),(1771,972878135094837383),(1772,999917878961954969),(1773,572008833883742237),(1774,436900846471970848),(1775,7969714099905478402181),(1776,140204444549336),(1777,7969961814377993674887),(1778,8486475169636828758150),(1779,972865490711019655),(1780,118757524643975),(1781,140754200338648),(1782,633902377769060657948632826016),(1783,3579091736497408442390),(1784,972895727750684820),(1785,140200685994137),(1786,1121527164670107745),(1787,3800484194429417701449),(1788,140204444467390),(1789,5903665252851260727429),(1790,824251100920053800),(1791,1153052358302605393),(1792,22817841225),(1793,1035923583082487959),(1794,9445881502955711504567),(1795,1121527164602982497),(1796,12654934865557425012774),(1797,77380661348778229930229922),(1798,463926292459888676),(1799,1153027620231151791),(1800,1279107510351167517),(1801,1148554809076883646),(1802,1035925232349929606),(1803,15200585535083281694728),(1804,9445795942809799827632),(1805,1616862093402554430),(1806,188031454339094),(1807,8228238735114278961292),(1808,436899197472735254),(1809,9445746397715736633504),(1810,9445746397715669524640),(1811,12617964804669589348377),(1812,2213848007115335213078),(1813,15237433991081979469849),(1814,8560329682331811217544),(1815,9187518998432269648040),(1816,436886549196644360),(1817,136904097587353),(1818,238046415101974),(1819,436886549196644374),(1820,1121523865665151129),(1821,1585320400517308441),(1822,7969898751338826875015),(1823,1261061226339966998),(1824,27985068100),(1825,187470759501874),(1826,70125667467947571225632921),(1827,62871706577752443885592712),(1828,1153061707239112879),(1829,7563957791726800871560),(1830,9445746397716005183689),(1831,1013428673683046548),(1832,9445746397716004733073),(1833,571992890964967453),(1834,1031427680908943508),(1835,8191286718314249896071),(1836,1153061707440578750),(1837,187468410437640),(1838,15385134050509878386741),(1839,1148541614534819993),(1840,633893310382795283698187239574),(1841,31435650307130816536387592),(1842,1153061705292783769),(1843,972883632652992660),(1844,7969898756286629200020),(1845,571992890495205405),(1846,70126220946839223790018693),(1847,1153061708313141438),(1848,140754602811582),(1849,118210252169369),(1850,792726454291046533),(1851,2924853),(1852,999917878962151559),(1853,118761685901462),(1854,4501446951832616607794),(1855,1400686560898859058),(1856,8302034751047790600349),(1857,2629700),(1858,1044928033423761544),(1859,7969898763983680381063),(1860,972885831676248197),(1861,208915732537373),(1862,11437553318590417354774),(1863,77379554490089513994952861),(1864,8302034753247350726816),(1865,8302007697010741919892),(1866,1044961020786090148),(1867,122060220711047),(1868,9187523510829600923783),(1869,274854729019061312397343293474),(1870,720660062952030343),(1871,208915396993069),(1872,17114800359),(1873,140754603008190),(1874,169328482099229),(1875,68010268698602297154412704),(1876,614085967227374159194523598993),(1877,968373436022988947),(1878,77380661308244735987212496),(1879,77379812613877415105822880),(1880,188570271129650),(1881,8560068465856640852101),(1882,12027736547755672788998),(1884,70125667467947571359850649),(1885,140754200232105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755665,get4 s2755665 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755665 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1df275bc799079d 0x1f6a6c4c51b1b12 0x289428c47db89f6 0xcea28cc419156a) (w 0xf1c0a04ebd848a 0x1bc16f8cb2878f 0x37c0be80da9967 0x5f64ae87dc81b7)) (q (w 0x29aa62fcc5f1859 0x1abc46b4a6b826a 0x3b061fd85e49d7f 0x1452761c1f703e2) (w 0x1bc0a34a4b9496 0x3b1e6f181569d8b 0x25525a6cb4d0a29 0x1e1436a495580f2))) (q (q (w 0x3b2e55585fe9d93 0x1ae4766c5770da5 0x3b4626985b29d9f 0x51a2afc1d30abd) (w 0x2ffc5d14ed38362 0x199a5ffcded1832 0xeb455f4af195e2 0x182c25f843a9bdb)) (q (w 0xbf431482749dab 0x3afc28d88b69daf 0x218633788609db3 0xf6a76dc38d1829) (w 0x2a7c2834edd85fa 0x22dc5e68edf8efa 0x2dda770c4fb1d7e 0x2542a24b778a7e)))) (q (q (q (w 0x2d02771c153029e 0x36244654b419d7e 0xe34370856f0b1a 0x22dc77088c71682) (w 0x14cc35b4b419d7e 0x3b9677088c71b13 0x21cc773c53b1501 0x3b944658b410382)) (q (w 0x3b625a0cee1118e 0x18e44618ec31cee 0x3b6635688cf0c26 0x2d0676c86e71681) (w 0x2cba761c61b1d85 0x3b9638d8ed99086 0x3afc45b83690a36 0x2a5228dcb4111b6))) (q (q (w 0xf9434e81af0992 0xc6c2f383590c9e 0x1f643ea871b18c2 0x232c46183fb1c02) (w 0x1ab42998537119e 0x7d417e863b0d6e 0x3afc45b81f703e2 0x22f437a8ee1118e)) (q (w 0x1d40f941f18a36 0x21cc46183fb0c36 0x1ab429d8537119e 0x1bd477088c70d6e) (w 0x7c4459851b117a 0x3afc5e688b683e7 0x230c76188090e36 0x7cc3188639119e))))) (q (q (q (q (w 0xaa20f8c1f11166 0x7ce34a869d0972 0x172a0fac05b1741 0xf920fbc1eb09ee) (w 0x13cc66c44b986b2 0x7c446b451b83ca 0x6460c8887e83e3 0x14b21f7c3ef0909)) (q (w 0x14fc41544858a62 0x179e37688e68a5b 0x2b02415c3011a2d 0x4c44aa48738a6e) (w 0x22ce3148a4e90ff 0x37920c0c1e50301 0x11fc47248b78016 0x215e0018856917b))) (q (q (w 0x2cfa461c61b19ad 0x1bbc5ff48c78376 0x233e0de8cb29197 0x2e1a46bc1b51529) (w 0x6d43c048db8c2e 0x239e30b8c9291cb 0x17a242bc08110ad 0xcc6be45e988f2)) (q (w 0x24c436495588ce 0x2044ac4a4f91ea 0x173c58d4ac191ea 0x304458088829637) (w 0x2cfe09989129603 0x2d0640687dd194d 0x97a5c3c3031721 0x185c68e82c11a52)))) (q (q (q (w 0x1d5a5d0c8e7045a 0x2f3610283031482 0x1c2c35d84ff0f1d 0x20242f28863003a) (w 0x98412f803f170e 0xc940b58769179a 0x8b430b860105c6 0x8141818ba10b9e)) (q (w 0x218e0f888e70c8a 0x123c35e89470f1d 0x178c14b886303e2 0x5ac5c388090bca) (w 0x239c32282e3064a 0x1804130803f04be 0xb8e2e7822d0c2e 0xca438683ef1435))) (q (q (w 0x26cc20d8419021e 0x270c4f785130a2a 0x2c1c0f8832502d6 0xca627d83fb07fa) (w 0xd141cd829b1d35 0x1b1436484150832 0x144c4d986d31a62 0x2a7c4e189ef1082)) (q (w 0x13ec19485050f9e 0x82c18c432983e2 0x202658a850487df 0x10125c3c4fb07f6) (w 0x1bb4728440583e2 0x2f360ea81589743 0x2ad23dec7bd1039 0x29742f247d18fa2)))))) (q (q (q (q (q (w 0x1f5455587b718c2 0x173c27d8b650f9e 0x140c083851694bb 0x39dc2f24bff8832) (w 0x13c42a54c118632 0x26d2649c5c70b92 0x9ba653c14113be 0x43461b4cb38c6e)) (q (w 0x1a8c3548c1e99af 0xd141a3832c9a2f 0x173c20c85fc868f 0x394608681429a53) (w 0x7da69ec98d1a79 0x14520fbc58d0a6a 0x90c1394e77820e 0xc0804e9b80fa))) (q (q (w 0x1fa42c04ebf8016 0x106428b45818ece 0x43c18583308fd3 0x28c45be85049d87) (w 0x3ec6ef4b7d939a 0x46c07981529bbf 0x3ba608185189dc3 0x1b92775c2fd04d9)) (q (w 0x45c3fe46778cee 0xc0c5704eed823a 0x13ac2b285c895c3 0x3bc61d98c149ddf) (w 0x36d2779c36d0d91 0x1342934db5837a 0x4ac2944ef58092 0x1afc2bd86d29def)))) (q (q (q (w 0x3bee3d784269df3 0x7c42bd857d14d1 0x13b427080089dfb 0x1f8e0f887e289c3) (w 0x20ba613c1f1184d 0x7c4581482f83e2 0x1bf60f886fc9607 0x1c02000c1f10001)) (q (w 0x7c44a3470183e2 0x1c360f8870c928f 0x1c2a5b8c1f116e1 0x7c43b4470b83e2) (w 0x1dae0f8876a8ed3 0x1c223b2c1f10ec9 0x7c438a470983e2 0xa060f882808e2b))) (q (q (w 0x452690c1f11a41 0x7c4534411583e2 0x35860f88d6094d3 0xe7a681c1f11a05) (w 0x7c4619439f83e2 0x2c4e0f88b129867 0x1a720f8c1f11059 0x4cc524482d8992)) (q (w 0x3c407b89589dff 0x1c2c3a882389e03 0x3c1638587689e07 0x3c1e68282dd14d1) (w 0x3c264b8820511d5 0x1a5a785c08f04d9 0x55a786c2ab053e 0x21b40ee8f0f811e))))) (q (q (q (q (w 0x1e02788c8af1122 0x15c46c24f138aee 0x3c5e51885069e2b 0x13ec7678f199092) (w 0x3c7638684709e37 0xf441eb838f1ac1 0x132c20a844e9e3f 0x30866098c209e43)) (q (w 0x30fe18d85d9187d 0x1f643e7871b1436 0x1a9c61f450b8a16 0xe6c7648b18987f) (w 0x14a2764c2330cc6 0x81418c4f23825a 0x1f546308b1a9e4b 0x29a2793ce0107f6))) (q (q (w 0x9c1374f298ca2 0x7ec56a4f2b84ea 0x2e9c2f04ad58c1a 0xa0614083a0974f) (w 0xe8612384390c1d 0x3cb62ba85710f81 0xc5a797ca970dc9 0xfdc78e4f3186ce)) (q (w 0xc0c086832e9e67 0x3cde1d589249e6b 0xe343ec878b1e6a 0x3cee356898c9e73) (w 0x223c79c850907f6 0x11e429e854112d2 0x11e627d848308fe 0x1934241c6251be9)))) (q (q (q (w 0x14cc23c8976911f 0x1abc486888f1306 0x23ca1ecc3d9185e 0x49c55c447985fa) (w 0x25a6026843a911f 0x18224bbc6210c15 0x3ce6326860b00ae 0x1e963e087a5084d)) (q (w 0x267274bc4391d2d 0x15dc19443d987b2 0x1abc4ce4f3d8d72 0x55c07481589e7f) (w 0x8b457283189e83 0x2c62572cf370606 0x309c36a4f37845a 0x24341028ae49e87))) (q (q (w 0xb5417e88f30d5e 0x2b964ce83d9132a 0x2654572861708f1 0xf664ce8f3b07b2) (w 0x11e64c686ad1339 0xf644ce86eb0dbd 0xa6c4314ae58c9a 0xc0c79b83150732)) (q (w 0x1d5455589c7150e 0x8143ab89bd0bc6 0xcf279dc6170b9e 0xa2c701c33b1c06) (w 0x97a145c5ed07b2 0x2494116825f9e76 0x3cfc48682050516 0x23cc23c861705aa))))))) (q (q (q (q (q (q (w 0xa2e17e8ae51342 0x26541ecc62b0d6d 0x18944ca44798516 0x1bdc6c449258516) (w 0x37d421d89831343 0x193449286091e72 0x11fe145899508fe 0x260c37b853d08f1)) (q (w 0x193423f862b1bea 0x3bea145c28b132a 0x1dac6af44798e1a 0x2496019840c88ff) (w 0x53a145c28b1339 0x43c28a498381ee 0x30d60298c3495cb 0x357e02a80510785))) (q (q (w 0x54407b80f107e5 0x14f421d4d8983ba 0x4840a74efb8a66 0x3cfe0cd81829e73) (w 0x24ec3578b8d1219 0x2692145c99d0516 0x26ee4e189ef1376 0x2cba51eca3d079d)) (q (w 0xf3c7a2c79b139a 0x3d261b483951e8f 0x185c116820504bd 0x3d2e048846884bf) (w 0x149a7a6cb711a31 0xdb45344f4f8266 0x3d2e29c8f4a9ea3 0x30a27a9c3fb1635)))) (q (q (q (w 0x7041ea4c298832 0x3d5e1df8c149eab 0x2aac685cd0b0659 0x15c3614f598f16) (w 0x270c5558c288d87 0x3d6e3b588229853 0x297249dcb8d1275 0x193434a4a5d8c32)) (q (w 0x24ec37a828b0c96 0x1c0a145c6af121a 0x1c2c3a8464b844a 0x1894145464d846e) (w 0x18ec79388f28e07 0x26541458613188a 0x1c0e357890d0e06 0xa2c38186311319))) (q (q (w 0x1c0e2bb85a88517 0xf5a3a8c4fb0a09 0x1c1c1eb48f39476 0x278c4f388348e0f) (w 0x20d61ca810d1af6 0x1b14486cb6716c9 0x3cdc51383149277 0x81418a498d8606)) (q (w 0x278e028843c932b 0x1d924f3c3ab07c5 0x16c2284a3b9866 0x1782228c4570bca) (w 0x1b4a14cc5e50532 0x2a6a2f0c5790cc2 0xfec12d4b6787f6 0x14042bd8512988b))))) (q (q (q (q (w 0x1c2440c4f278832 0x80416d82649ebb 0x135e3b184d68403 0x1d8e10384030bc9) (w 0x1daa7afc3910e45 0x14c428e4f61857e 0x3d8e03a84568a3b 0x2dc27b2c4f30b89)) (q (w 0x1b127b3c7650456 0x42c3864f698d76 0x15421d4f6b820e 0x3dbe55c843c9edb) (w 0x3dc611c87150e99 0x3dce1cb83910ed1 0x3b8a7bac4fb16f9 0x1a7c2ff4f7781f2))) (q (q (w 0x3dee1168c289ef3 0x2dc24c1c0891305 0x95c58c4f7d8222 0xb042ff4257879e) (w 0x14e47344f7f857a 0x28b61fd8a2c9cd3 0x70c28f4f8196ca 0x14602881a48a3f)) (q (w 0x26727c1c3fb041d 0x42c0a1428b8516 0x444386499d80be 0x3e1e20085049f0b) (w 0x15f428984b11b25 0x119427885489f13 0x16545d04f8b88ce 0xefc37686e29743)))) (q (q (q (w 0x1b1a7c6c6690b2a 0x15946684f8f8ca6 0x17c0a14f918ac6 0x3e5635e86c69f27) (w 0x24427cbc3950da9 0xd9c18e4f99945e 0x10542384367840a 0x42c0838f6b080a)) (q (w 0x82418e4f9b87d6 0xdb47c74f9d86ca 0x3e7e3768c929f1f 0xa327d0c24b0c1d) (w 0xcfc1d183a903f6 0x286a7d1c28b067a 0x11c27d2c6490c8e 0x7fc4ec46bf8d7e))) (q (q (w 0x1624ecc2050606 0xd1436b4059816a 0x18840164fa78d82 0xeb445f8a969f53) (w 0x1d4c11d4fab8516 0x8ee20a841908e2 0xd2e196834b1435 0x324a3a9c6a30d89)) (q (w 0x2c0c2ff4c93839e 0xcea581c307060a 0xdc418e4fad83f6 0x123c32a4faf83fe) (w 0x25de33489769f63 0xe9a65ec10f1979 0xa2c14643a78516 0x2aee1458aba851b)))))) (q (q (q (q (q (w 0x2d6a4fdc28b13f5 0xa2c3bc4b5b8516 0xdf6145837c8ef3 0x304a5d1c28b1745) (w 0xa2c5a54c138516 0x30ee1458c3a9697 0x328a624c28b1891 0xa2c4fb4ca38516)) (q (w 0x2a5e1458a9693ef 0x2e0a60bc28b182d 0xa2c64e4b838516 0x32961458ca4993b) (w 0x22647c28b191d 0xa2c00740098516 0x4e1458012801f 0x20fa641c28b1905))) (q (q (w 0xa2c691483f8516 0x35b61458d6c9a47 0x232a6cac28b1b29 0xa2c6e848cb8516) (w 0x2ce61458b389ba3 0x382a6adc28b1ab5 0xa2c5c54e0b8516 0xdee145837a9717)) (q (w 0x25124edc28b13b5 0xa2c27049458516 0x157e145855e89c3 0x3cba610c28b1841) (w 0xa2c56a4f2f8516 0x2b561848a1a8517 0x2b521a5c3090695 0x2440b4ad58d7a)))) (q (q (q (w 0x3ed609783389f67 0x3bf27dbc3930ed1 0x4c3f54fb98736 0x73442a4fbb8012) (w 0x2e8a665cccb03ae 0xefc19d4fbd8ce2 0xf7c1bc89da9f7f 0x3f061d986f107c6)) (q (w 0x145a308c6290c21 0x74c4654fc38826 0x3f1e5188b649f8b 0x3f2625784ab089d) (w 0x1be417e8c191939 0x3ef67de83dc9f97 0xf8c1f2837f074d 0x2e8c1d383de9f9b))) (q (q (w 0x3f367e682e505de 0xf8c1f28383074d 0x281c3f44fcf85fa 0x7340ed88a69fa3) (w 0x33f43388c129fa7 0xecc37782fd0dc6 0x3ece0078fb29fab 0xbbc1d34fd78026)) (q (w 0x94a7ecc3df07ca 0x85474a4fdb80fa 0x105c2c04e958c6a 0x1b8220bc69f0aa6) (w 0x276c1ed45539f56 0x4c2e84fab93f6 0xe8c4ed4fdd8012 0x32924edc3e507be))))) (q (q (q (q (w 0x173c2f14d9d9b3a 0x3f861e0828c9fbf 0x1b3211bcd1b046d 0x1a8c18a4d1b86d2) (w 0x2dde0f08b769fc7 0x145a7f1cfe30d91 0x173c2f24fe58836 0xb461e082d09fcf)) (q (w 0x3f9233bc3c10ced 0x7544534fe58222 0x7247714fe98392 0x226c71388709dc7) (w 0xbfc31e82749fd7 0x2a5c1be8a729fdb 0x1bc47e743bd877a 0x17602e81449f9f))) (q (q (w 0x3fbe07880f70ff9 0x3fc617382f30519 0x3d927f9c1610519 0xed41464f658a7e) (w 0x2545294ff58776 0x3fde0d788ca94a7 0x12f47fcc4bf0db9 0x3c40a94ffb8882)) (q (w 0x3dde0e48f769ffb 0x3ffe2cd85a319a1 0x324a68ecd1d07a5 0x14fc4fc4c938b2a) (w 0x40062018b7093f3 0xd961b282090629 0x40c2ab8cc70679 0x19a41798694a007)))) (q (q (q (w 0x3c7ee50058c52 0x3eee0078fba9fbb 0x3eaa1d1c3a30519 0x401e0c18fab82c2) (w 0xf6c25182fb015d 0x3eac4fd900702fe 0x401e0ed891c9f57 0x27ea74ec07d1d39)) (q (w 0xea41d1500985de 0xea63278ba68747 0x36da799c3fd1e65 0x26c44d7837d1fea) (w 0x4a409787fc9b6f 0x1fe609487f8a017 0x19924fcc09513f1 0x28c47c3500d8582))) (q (q (w 0x404626f85c8a01f 0xa32809c6f91671 0xf3a80acff516ea 0xbf45ad501799ea) (w 0x73c44e50198df2 0x404e0e79012a037 0x4076795822304dd 0xaa23a7c74f0f81)) (q (w 0x76c7e5501f89b6 0x2dde07c8b76a043 0x276c61d82e51825 0x141c1ba8c3c93b7) (w 0x2245f08958987b 0x2cbc486898ea047 0x4096487836f0d62 0x2362727c11f1c9d)))))))) (q (q (q (q (q (q (q (w 0x2412813c8b90d5e 0x2562814c9850d5e 0xcf2815c12f0252 0xc8c108902d9fea) (w 0x1abc8158c8d06fa 0x2d944804c8d9b6e 0x20f40468907148a 0xa84597826d1966)) (q (w 0x26dc054817f06b2 0x205c19d8ff5032a 0x2ad24dbc12f0252 0x2404659c7e9144a) (w 0x2402818ca85205f 0x40c44835033950a 0x89412289090d5a 0x409c27d8103136e))) (q (q (w 0x183a4dbc90f039e 0x1b5276ac62d1daa 0x3b41ab45f98bf2 0x26c41088959051a) (w 0x8f4121837d0646 0x268c1de833d0676 0xef651287e886af 0x54a81ac53d1455)) (q (w 0xd5a81bc1e10a82 0x37e448743578d5e 0x409c1ab8911077e 0x73c64643578ade) (w 0xcf41be8f3e991b 0x16244198565190e 0x36dc646902b0b26 0x2422646d027039e)))) (q (q (q (w 0x40c7cc4df99d42 0x16b43f889c3136a 0x73437b89da9e7f 0xbbc37a8c3a93b7) (w 0x323477150399f46 0x3d42771c50f023e 0x2d1c4ea83970722 0x265c20f8f151e26)) (q (w 0x2ae42bb87df0382 0x32346db902b130a 0x263c35c8ee31122 0x23644ab84fb0d62) (w 0x90c815833e93ab 0x275407a80fd12b2 0x1ae41b78c1e93ab 0x32367f88e74983f))) (q (q (w 0x13ec6dbcc1f115d 0x362c37249d593aa 0x20c43e7856f1556 0x265c358898f0a0e) (w 0xefc19d8225048a 0x28bc73ac4fb0206 0x3c4a4eac9d51346 0x1abc4ea4ee38382)) (q (w 0x3c4e5048fca93ab 0x268c4188577130a 0x24f446c81031cea 0x2754357893d16be) (w 0xa8431d826e93ab 0xcdc1a88387054e 0x15dc4184387921e 0x40c478ac9051ceb))))) (q (q (q (q (w 0x1ba481a4fcb89f6 0xd5e1ab8830a063 0x89412289091f96 0x1ab44838387180e) (w 0x40c1e2890f064a 0x26de4db8f14a077 0x119278ac9d52075 0x1b9c36f8ffb0d0e)) (q (w 0x2404488863f04ee 0xcc0188cb31f96 0x91440b8909004a 0xcec48382250486) (w 0x13ec28786ad070e 0xe1e0748103121e 0x18dc31f902f120d 0x27541c38f149f97))) (q (q (w 0x2a40bf4387878a 0xd5c08189b68153 0x3fa1abc10313aa 0x301c08f83b5191a) (w 0x243c07488b9064a 0x3fc207fc9d506ae 0x3f2c13b88b9100a 0x205c48480250062)) (q (w 0x8941218245066e 0xe1c1ab80e901fe 0x275448784fb0206 0x312a19bc33f01ff) (w 0xf9a1abc9070fa2 0x1e0443c81af0a86 0x2a1448285771dc6 0xcf41c683571202)))) (q (q (q (w 0x3fc484890f0d5a 0x275419b8245044a 0x3fe4ea80ff1f32 0x33ea19bc4fb183d) (w 0x241479f83578ade 0x240443c90310366 0x242435b8b4114be 0x1a7c31d8ea10dce)) (q (w 0x28c454f88410d92 0x244427d88a10a0e 0x3fc4878899066e 0x1c5c34a40ff93aa) (w 0xd6417e863b07ba 0x21043278b790d92 0x1f3c54f8b9913de 0xe1e47d85070d72))) (q (q (w 0x20c21f3c90f09f6 0xcf42b787178206 0x24441d68e130fa3 0x243c07f88fb07ce) (w 0x32cc4cb40ff93aa 0xb9c13682250482 0x85c4d8808906fa 0x236408b811d12b2)) (q (w 0x5f43f443e78206 0xfec27d8629132e 0x26de4b5810302fb 0xdbc4eac90d165d) (w 0xdf4173826e9683 0x4da18fc8d9063e 0xc8c13980e90092 0x182c3358f6c96f3)))))) (q (q (q (q (q (w 0x7f43ed89970c1e 0x40c287831f16f2 0x39043c14c0792d6 0x8946034c8d89f6) (w 0xf9c4db8c8d0666 0x25ac1fd8b41115e 0x249c1ca810309f6 0x3fc45608274936f)) (q (w 0x9540b080ed1683 0x24c7f64c0791b2 0x60c25180af1c83 0xc84603cc0702fe) (w 0xc7c4d88b790422 0x6a218fcb77039e 0x182412982cb0592 0x145c36a84130cbe))) (q (q (w 0x1e2c0768b2510a2 0x14c19981370f12 0x15bc31e831f044a 0x2ddc0e78891106a) (w 0x40c35c850f09f6 0x36dc4db8927072a 0x4744ac40ed89f6 0x3c4c49e431f822e)) (q (w 0x3b646c85a701da 0x16c52781bd1935 0xd641be82e704ea 0x3eaa4dbc8d904aa) (w 0x29ce1c089b114e6 0x40c73a80ed1309 0x19b430540ed81fe 0x3a74811814e96f3)))) (q (q (q (w 0x158c4194c9b81f2 0x171c77784df1d3b 0x396c2844ee38b96 0x3f0a72dc27300b6) (w 0x265c3ff860f1386 0x396c0fe87db0bca 0x8940be83fb09f6 0x323419783330d4e)) (q (w 0xfec64d8891021a 0x5f60e7839512d6 0x26dc16582c90355 0x2d0272dc8d906fa) (w 0x236412a816102be 0x9cc07a8ac09683 0x3c4e4d882550646 0x128c2b180bd1065))) (q (q (w 0x3bc0bf818312b2 0x69405ec1cf0642 0x3c4c4d881cf1682 0x43441a856f1cb6) (w 0xe540e78b771122 0x40042844321924e 0x173c211878d0616 0xc8a5a0ca3109f6)) (q (w 0x256407a815f017a 0x265c12082470786 0x2c943e085171682 0xccc3c187891a22) (w 0x396c4d88321044a 0x15bc2bd857d0c7a 0x2ddc448810d106a 0x5ac27d81cf02fa))))) (q (q (q (q (w 0xe541e286b90d9e 0x3ddc44840bd924e 0x2f44c28e75021a 0x3b407f89270a1e) (w 0x408205ec4fb1b6e 0xbf463440ed91b2 0x27bc42089b30f3e 0x74c28387cf153e)) (q (w 0x15dc73a810d1122 0x2f449e80ed130a 0x2f607f892709f6 0x3b8a076c3e712d5) (w 0x3b42a5817d8dda 0x143c27d81cf0b2a 0x22f474e43219346 0x1bb41f3cf9f1dde))) (q (q (w 0x245c1464b418c7a 0x73c2ca8b40922f 0x143c1908b4196ee 0xc8605e89a30ba6) (w 0x5f25bbc1e11935 0x143c2a581cf0b2a 0x27720bec9a316ee 0x13ec2848b77977a)) (q (w 0x174c5a089a29937 0x3e2a0bec17d0a1e 0x326c560805707ea 0xc8c78980f504a6) (w 0x224449382550a1e 0x5f25a0c63d1362 0x16ca0bec0bd0642 0x22440e083218892)))) (q (q (q (w 0x3b6081896b01da 0x15bc0768fd51279 0x13ec0818517136a 0x1fcc3ee872d11b2) (w 0x3b64b583fb12ba 0x4340e083211c4d 0x11260e18ed08643 0x21b272dc3211e22)) (q (w 0x22441ed8d4505f6 0x26147bb83b3039a 0x3b472d893d0702 0x1cb43d987dd0fe6) (w 0x25ac2a283fb12ba 0x5bc287892709f6 0x18f45f840ed930a 0x85c4d8837d17e3))) (q (q (w 0x396e46c8095063e 0x34443d08d0f14d1 0x1cb4399838f139a 0x8940a289531a23) (w 0xad45f8826f00b6 0x389a4a9c2e70c7a 0x8942098bf19c12 0x26da704c2751afa)) (q (w 0x16c13481451a22 0xb9c4a982171c12 0xad42e984fb0c7a 0x265c2e788d906fa) (w 0x388446c837d0cee 0x70450a85750ade 0x3a456049b789f6 0x844179832304ee))))))) (q (q (q (q (q (q (w 0x301a688c63d04aa 0x9a407482d30316 0x265c2e78e091582 0x19dc33882e712a6) (w 0x18f468889170782 0x174c46c825509f6 0x15d44db89b10206 0x70450a8e210ade)) (q (w 0x143c72d88910a92 0x3a6081898509f6 0xf6c17782e5122d 0x24f41c083b3039a) (w 0x249c0b580e90317 0x3322074c0ed11b2 0xbcc1918b411566 0x26c446c89170422))) (q (q (w 0x19de07a8be084d3 0x9a4173823f04e9 0x19dc4ac8ac10c7a 0x4340e089b71362) (w 0x9547bb88910a92 0x2614287892702d6 0x5f40c580e901da 0x2f44d180ff11b2)) (q (w 0x12bc35d858081d3 0x210428b89b50d92 0x257454f86510fba 0x13ec1fd8b651692) (w 0x7546e5831e81db 0x25ac2d38891140a 0x5f40d98a7a82fb 0x169c27d810301da)))) (q (q (q (w 0x105c59e40ed86de 0x1bb463a89970832 0x1f7440688410d92 0x2d244ae8a9f0ca2) (w 0x169c27d83fb16ca 0x2dda0bec9a30b2a 0x22440c5c5070366 0x25aa134c8af09f6)) (q (w 0xdbc076817d13f2 0x3f02076c8af04d2 0x169c076893d1412 0x3fc46c892702d6) (w 0x3b607480bd1346 0x348c1c98d1d132d 0x15bc2b884c914d2 0x3c8405885b319de))) (q (q (w 0x1ecc3f9880d1082 0x193c32986510f36 0x2d945a4895d153e 0x6ec46c84fb07f6) (w 0x2e5c366417d86de 0x160627d836f082f 0x1b2447f869f1b45 0x16cc63088411a0a)) (q (w 0x14143f987d5153e 0x23fe1b781bb12ba 0x29a41c982d907a5 0x1fec3f887a315aa) (w 0x132427a85b310da 0x18041198a6892a7 0x1f844e6881119de 0x265c20985170fba))))) (q (q (q (q (w 0x175c4a98d2308ca 0x18f43a588ff07ea 0x193c32986511e5a 0x38842b785750b02) (w 0x236412a84fb142a 0x25ac04a836f0376 0x22bc076898502fa 0x9a40b580bd1346)) (q (w 0x9a607f892701d2 0x1d2c5b8840311fd 0x13ec32986511e5a 0x13ec20b85750ae2) (w 0x95427d8d8506de 0x3b44c2817d0376 0x5ac05e89a3115e 0x9a4088810f01d2))) (q (q (w 0x3fda074c0ff124e 0x3ef4371417d91b2 0x28542b786ef05fa 0x261446c84fb02fa) (w 0x3f14448417d8766 0x24f446c817d021a 0x2f44d180ed01d2 0x20ca05ec0ff124e)) (q (w 0x1f44ac40e98b26 0x5f62cd883281db 0x9a627d8fd116c9 0x1e0c20bca3113d5) (w 0x1b8e1fa8ba48b03 0x263a47fc2c50355 0x1faa05ec0bd0d62 0x24343644953822e)))) (q (q (q (w 0x26de31d8c38921b 0xdf41914ab38a82 0x11cc5fc4ac181f2 0x2f25bbc4411683) (w 0x2a7c5b240bd8d5e 0x13ec2e785e5100e 0x197c3054bf987f6 0x33265198b64980f)) (q (w 0x2cd2688c22504e5 0x1064694844f0cbe 0x326e0d98c9a966b 0x1c8a48ac1fd1229) (w 0x1c8e36083091b8e 0x1dda68ecb131e85 0x2acc4824777883e 0x18ec4874d23921e))) (q (q (w 0xb0c75082529b47 0x37e26e3c27304ee 0x24225fcc90f17f2 0x371c1128247156a) (w 0x2e145c34dc784e6 0x371a704c05b011e 0x24444878bf903fa 0x1f3c6d18aab1e7a)) (q (w 0x3fc47c84fb16ca 0x348c05e88791c12 0x2f4483890110f2 0xe54646833297f3) (w 0xbf447d4c8d821a 0x9cc13b8225191a 0x9d41638d5e9a47 0x73c76a860f0c16)))))) (q (q (q (q (q (w 0x20d444c82250ade 0x143c1e28c9b191a 0xf9264dc8f91222 0x357e0ed8c9d054e) (w 0xa7c76a80030445 0x1bdc6af82671b47 0x1f6c4848c9b11f6 0x22e42878d2303fa)) (q (w 0x4345b789071202 0x2422133c8f91222 0x3b5264dc90104d2 0x32341128c9b16a6) (w 0x23e4086863b0a1e 0x1fa2646c90f01fe 0x240448488811862 0x99c64683869863))) (q (q (w 0x3fc5fc863b1222 0x2f4487890716de 0x7f4688426789f6 0xe1e27d87db1966) (w 0x1f6e1398da304e9 0x43431d83871bf1 0x241c07f88f917f2 0x243c48282671202)) (q (w 0x15940094387817a 0x3a846184c8d8ac6 0x434133838700b6 0x2dbc07f88f917f2) (w 0x2f448284fb121e 0x1fcc19088fa84cf 0x28c437587351386 0x244435b87d90f9e)))) (q (q (q (w 0x169c79e854716ca 0x2fe409c863b04ce 0x243c27d850f120e 0x2f448080ff11f2) (w 0x99e05e890f0d5a 0x205c60f80f71131 0x27e45bf8f41023a 0x38e448888fb03aa)) (q (w 0x25431f84fb2062 0x23ec4508b468643 0x55c4fe81af0392 0x15dc73a86b90206) (w 0x211e4238274870f 0x18fc4fccb930d6d 0xc844828387121e 0x2f44878a5f012a))) (q (q (w 0x243a190c2670886 0x99e05e8267150a 0x13ec1c3c1c114f5 0x21e40868267120a) (w 0x2f407f88f90642 0x15bc1d98e1293fb 0x141c3e789c3136a 0x27f447d4b7f89f6)) (q (w 0x241473a891116fe 0xc8443c810d04ce 0x3fc05e88f9121e 0x3fe134896a817b) (w 0x1b52028c05500a1 0x58c4194267857e 0x2d945038fe48643 0x210436249fd89f6))))) (q (q (q (q (w 0x14145478a9f0d3e 0x1422503c6510802 0x5125bfc143003a 0x3cc4ac4bb19762) (w 0x2cd43278a8e97f3 0x2aac1fd8c318b9e 0x2d943ea87b70f9e 0x31d44cb4c9b89f6)) (q (w 0x34462b28e9c9967 0x348e32b84070bd5 0x29ea0bec5a302f9 0xfec5474da38362) (w 0x38262a18a2a9b8f 0x304c1f182c916f1 0x32347d94e5b83ce 0x2bdc59e4c8d8ac6))) (q (q (w 0x2bde2be84151af6 0x405a59ecb8d0179 0x82c0f88e9d872e 0x1f6438d831d1f3a) (w 0x142454d879b1092 0x3c4618f81569da3 0x42c789c0610285 0x2d9c768872d1e2b)) (q (w 0x3cd2768c4fb07f6 0x1102513c9bf144e 0x119e233846b096a 0x20ca79fc65f0c19) (w 0x1c6c18b44e589ca 0xda47b6ced91e87 0x2a1c18b4f778606 0xda41ca832f0f06)))) (q (q (q (w 0x2a7c4f54f8b8606 0x3b527d5c77d1f3f 0x4744a94fb3848a 0x2cbc56c89b492a7) (w 0x18fc4b24ad98aee 0x2e5c5974fbd8c5a 0x3f061b48b9789f6 0x37da7e1ce1b1911)) (q (w 0x2a247984df789f6 0x260a798c3030a0e 0xb0c12949838392 0x2540e481569f8b) (w 0x1be449e4fcb8a86 0x1bd44994fd1930a 0x3f4659e8fd10de6 0xcc41cfc2bd073d))) (q (q (w 0x6bc1ed4fd59e6a 0x1b242d6838d06b2 0x1ae42bb89b305fa 0x1f3c4f7893d1346) (w 0x2a7c4208a310fe6 0x24f437784fb0a0e 0x19527f6cfd1167a 0x150c5294f5d9eba)) (q (w 0x1064420892f1d16 0x13ec2838b29153e 0x2ae449b810310fa 0x294e081893f017a) (w 0x2e244978fcb1139 0x294c48983031e7a 0x2f443e8e750206 0xbcc34b4a53927e))))))))) (q (q (q (q (q (q (q (q (w 0x16a4816865f0992 0x27bc3f989131d9e 0x28c43278103021a 0x141c5cc88310f9e) (w 0x18ec35c857714a6 0x22fc7f684fb127e 0x3fb43738fd1167a 0x27bc32f8ece94a7)) (q (w 0x3fde0e690389fa3 0x294e7f686f514a5 0x31725bac3b916e9 0x27c41514fed87f6) (w 0x2cf449e49f1965e 0x405e0e989e6a003 0x2d6c45750219122 0x408449383031712))) (q (q (w 0x16a2810c2fd11b2 0x2f2519c5071466 0x40868008a532042 0x164c4198d111915) (w 0x390a645cee30b12 0x22bc721c50706ea 0x279c49383031916 0x152c27d82fd03b6)) (q (w 0x322e09c850f0886 0x1b142d4865f1bfd 0x37fe35c85771d9e 0x33744938359137d) (w 0x1152771c2fd13ce 0x296c09f8b871f36 0x134c6a2809d0132 0xdd40bb817100e2)))) (q (q (q (w 0x7340eb88af10da 0x1c6c39a8ee3035e 0x1f543db87d90e82 0x2a7c4208dff1346) (w 0x1f3c4f78a310fe6 0x322c4c284fb0a0e 0x2e6204ec0bd05fa 0x193c4d184558d72)) (q (w 0x3b7c7714c8b89f6 0x386464584fb03b6 0x154a645c63d05fa 0x9dc2d582a70ade) (w 0x1a72063c05b018e 0xabc0be855389ce 0x4fc0818c8f035a 0xf741c580c1018e))) (q (q (w 0x5dc0b88a7d02b6 0x22bc436892706ea 0x6bc0e681d713ba 0x236418783b31dc6) (w 0x1d0438d8735078a 0x37fc4d188610fb2 0x28c43f98a9f1082 0x13ec28387cf13de)) (q (w 0x18f417e8c8b130a 0x4004529809d12d6 0x3b5204ec0bd2042 0x2ae4063c245025e) (w 0xe5c16e8efc827f 0xf1c3898ca70722 0x326c09f893685bb 0x1ab431d850f126a))))) (q (q (q (q (w 0x294c81a80bd171a 0x2e344974713813a 0x294c81a871314fb 0x2662389c0bd013a) (w 0x2a3c3278b35027e 0x31743d9880d0d4e 0x22544b683691536 0x13ec287893f1322)) (q (w 0x3b4254dc6ad0c76 0x227444f88a906d2 0x2a6c35686b917f6 0x227e05e8a53013a) (w 0x21f2645cc1f1145 0x323e05e887b1eee 0x3b447bb86ad123d 0x329e35c816b06d2))) (q (q (w 0xdcc79a8fb91369 0x31743c589c306c2 0x307459587d90f9e 0x1ab4086830309f6) (w 0x3b4605e8443013a 0x3b443568a071269 0x27427d8ca71226 0x2acc64780bd02d6)) (q (w 0x3e2a503c713013a 0x15bc4184ca7821a 0x14f4278810d0b96 0x281c5c6892f1226) (w 0x2acc52980bd191e 0x26fa503c713013a 0x24a41b48c8f9f56 0x2f43898a07127e)))) (q (q (q (w 0x281e7f688888e27 0x145c44584130059 0xa46d6402d8fd2 0x196420690050006) (w 0x32947f88e95042a 0xb2168c2d116ea 0x281c16881031d62 0xc0c43a863b0886)) (q (w 0x3cc44388eef06d2 0x13ec05e8f5710f6 0x1654529809d1566 0x220c5028e22805b) (w 0x169c529887d005a 0x1c4c2ca809d1566 0x24848028ca2805b 0x1a9c547864f166a))) (q (q (w 0x2d9c62e87b3101a 0x110c27d891f16f6 0x165431d86ad1176 0x294c04e8c8f1eae) (w 0x14f471142d1817a 0x246476f89be940f 0x3d5c27d836905a2 0x2742ca8a07017a)) (q (w 0x16047ea42d194a6 0xc0c0868c8f06e6 0x3d5c01682d11226 0x1c4c3678a53017a) (w 0x220c64d888a805b 0x1ab481a8ea11112 0x274559863b14a6 0x73c60f887085a3)))))) (q (q (q (q (q (w 0x2acc27d889310fa 0x322a389c02d013a 0x13ec81a8a9b113e 0x2f4389809d14a6) (w 0x226a547c02d039e 0x22c254dc929183e 0x2a3c54d8f31194e 0x73c05e871309f6)) (q (w 0x227c4974a8f805a 0x1cd44ee8913206a 0x73c54785070fb2 0x6bc04e8a5309f6) (w 0xb44389c713005a 0x227e5ab87d885a3 0x3054062838d0799 0x1cd43a0814702ee))) (q (q (w 0x217428387d90f46 0x26fa1e6c3691136 0xda41e689dd172a 0x43453d43cd89f6) (w 0x73c0ec83cd1226 0xb440d784fb1eae 0x294c05e802d0e26 0xb4631686b6805b)) (q (w 0x9147d98b530fb5 0x27521e6c6ad0c5a 0x1c4e05e836909f6 0x32843898c9b1331) (w 0x143c2218a63079a 0x294c31d80bd061e 0x32844b64713813a 0x18ec2878a631f82)))) (q (q (q (w 0x26d45128c888fb7 0x40c2b7865f044a 0x28bc37086df0676 0x3a8444589d5877e) (w 0x1f6c7048fc11126 0x294c04e80bd0e26 0x3f0465089908e27 0x1ab405e87131112)) (q (w 0xfe43a74713813a 0x8de2ba8571046e 0x10646fb8aab18c2 0x1f3c3ea82690b9e) (w 0x24bc1e68b65126e 0x21f449989351c12 0x13ec28781910e26 0xb405e830f04aa))) (q (q (w 0x294c04e86ad064a 0x110c31d8a628e27 0xedc4fb474f8a1e 0x2e6418885a8876f) (w 0x13ec35c85771d9e 0x1f6c4ea893e8fb7 0x4e43a7892f0c7e 0x1f3c4f786ad126a)) (q (w 0x24cc2838a310fe6 0xedc49f474f89f6 0x11747678e2d04ea 0x37d451b833b0cbe) (w 0x18b412283cd0d6e 0x1f3c4f7874f126e 0x1c4c59e89330a0e 0x2f418784fb0a1e))))) (q (q (q (q (w 0xede016809d14a6 0x2222389c6ad12f9 0x1ab44b1474f8d5a 0x275675088928fb7) (w 0x43c796820b16e1 0x9a46fb83f91526 0x31844fe83fb0b9e 0x27de27d8b650faa)) (q (w 0x197c7678ea1127d 0x27dc49b862d1bea 0x13ec5b287cf13de 0xedc489816b017a) (w 0x3824497802d1266 0x2cf4529809d10fa 0x2896356893493fb 0x27f659e809d13fa))) (q (q (w 0x2a3e1988373073d 0x15dc3c58bdf1e6a 0x141c41887d9153e 0x24cc18189fd021a) (w 0x13ec1db8b3d1226 0x222a016c02d017a 0x326a1dbc97f1566 0x281475d49fd8c76)) (q (w 0x27f41e683b69537 0xc3c2878a9b0886 0x79c72d83e49537 0x142e1ba850a966b) (w 0xbf459a4b3d90e2 0xfec27d86b9167a 0x3f3a59ac30310ea 0x2cd44ea4b3d83ce)))) (q (q (q (w 0x2cd63168e3910f6 0x304c5a9c2cf0ef1 0x2a941f183e50706 0x142c4534aa5878a) (w 0x23342e982fd154a 0xc0c1fd84fb0d72 0x2a966098fd88a17 0x24742858ea1130d)) (q (w 0x18b454d8b35110e 0x3ef435b43b7876e 0xede4fe83b7140a 0x281404e8a531d75) (w 0xb452980bd076e 0x3a8449443b7813a 0x26624fec9210a17 0x304c1f24a9b94ee))) (q (q (w 0x193c4164b3583be 0x36ac228c451105b 0x2cd44588375187e 0x37d4750866d11ba) (w 0xfec17e8dff1536 0x31843db87d90e36 0x1fcc54f88410faa 0x2d943e789ef1462)) (q (w 0x2a9254dc4fb0c76 0x2a6c05e4aa583be 0xedc04e802d14a6 0x9a411b8df69537) (w 0x9542e789f70832 0x31843e78aab017a 0x8de27d8b650faa 0x8dc31d8a9b14c5))))))) (q (q (q (q (q (q (w 0x274529850f0886 0x8de1db85a70322 0x197c78d8ea112d9 0x3ef470489651bea) (w 0x197c78d89d493ef 0x3ef44fb888b1bea 0x27de17e901693ab 0x20dc3f888491bfd)) (q (w 0x2a6e35c8a1b0f1a 0xc0c54d8a7712d9 0x13ec17e89f71232 0x27de70489d50b9e) (w 0x2a941d882e507c5 0x1de422f8ac49537 0x1f446834aa58d36 0x21d45ad47d1875a))) (q (q (w 0xc6c48a8c8896af 0x1f643e7871b1556 0x2d5c438850706ea 0x224c3e8887b0606) (w 0xbf4552865f1e36 0x18fc4ea85d309f6 0xedc4fb88831456 0x294c0168237017a)) (q (w 0x30fc2284237813a 0x1f6438d8375187a 0x14243ea8c610f6e 0x276c45543b787f6) (w 0x2d4a228c3cd11a6 0x79c61083e30506 0x104c5888330922b 0x22ac7f58303021a)))) (q (q (q (w 0x1f643c581391136 0x9ba4eac7cf1386 0x27524fbc1f903f6 0xc3c35c83b708a2) (w 0xbf427d83fb0a12 0x143c31d86b70a8e 0x341a1dbc1390886 0x2664228d0031c3a)) (q (w 0xf141878325079a 0xfec28487cf1386 0x2c46221850f09f6 0x27f44df837513a9) (w 0x1f6438d83b71622 0x18ec27d83fb0a12 0x151c4fb89151862 0x143c31d82fd0d6e))) (q (q (w 0x2aac22181390ba6 0x14243ea87b70f9e 0x88a1dbc4fb07f6 0x2a3c4df45099e56) (w 0x1e2c181810d1e6a 0xeda4eac7d90e36 0x8dc04e802d14a6 0x137c15443b7817a)) (q (w 0x1a5434e8c85151f 0x1ae461e864f1623 0x11444b64b538d9e 0x26fc48c83cd16a6) (w 0x1f643e7871b1386 0x2454451850706ea 0xc3c27d850f12c2 0x18ec17e89f7078a))))) (q (q (q (q (w 0x28dc22e827488a3 0x175c73e4915848a 0x229c1ba8c3d18ba 0x245448e830316b6) (w 0x13ec75089870d72 0x18ec17e89f70d6e 0x73460b45d7a06a 0x197461e82af114e)) (q (w 0x11cc26d869d0c9e 0x13ec36786b90552 0x2d5e17e89f70ba6 0x32145ab87d1130d) (w 0x18ec35b8aa50bae 0x2d5e81a85d305fa 0x27745bac1af07c9 0x286c73e872b06b2))) (q (q (w 0x141a5efc30309f6 0x24745ef86b913aa 0x175c4bf85cf16ae 0x13ec17e8451206a) (w 0x27401683c514a6 0xedc05e82370ba6 0x1a746b9826e876f 0x17fc23984db044a)) (q (w 0x1f444cc82a90b9e 0x321432f82fd0ba6 0x141c3e78aab122a 0x174c17e8aa509f6) (w 0x117c155869c88a3 0x9bc79582750446 0x27f42e785ff044a 0x151c552865f08a2)))) (q (q (q (w 0xbf46ff86b713aa 0x294c187850f0c76 0x174c04e802d078a 0x27bc55585a70272) (w 0x210451887f30f9e 0x8dc1db8507153e 0x222211bc0bd09f6 0xede356897d1566)) (q (w 0x114635690171111 0x3cf42ebce0912c5 0x1144356891f1112 0x29dc4c8445185fa) (w 0x151c11b86ad05fa 0x18ec35b850f0886 0x169c529809d005a 0x1ab42eb8888954b))) (q (q (w 0x294c1db8451154a 0xede11b809d005a 0x11464be8e391111 0x22a431d82fd16a5) (w 0x13ec28783cd13b6 0xf7a2ebc8d1061e 0xd641ba838d1fa6 0x4342c08c8f065e)) (q (w 0x25f42eb891f0606 0xb452986ad0886 0x2f41db8237013a 0x25f481a89628baf) (w 0x247481a891893b7 0x276e35689da954b 0x8dc04e8a530bae 0x262480187e88baf)))))) (q (q (q (q (q (w 0x27544e1891f079a 0x13ec28785070f9e 0x1ab422183c5061e 0x294c05e85d713b6) (w 0xedc11b809d005a 0x27bc17e8dfe8baf 0x210451887f30f9e 0x276e27d8507153e)) (q (w 0x1ab44c887d1123d 0x175c28389db13aa 0x2f427d8237076e 0x27401683c514a6) (w 0x19741578d66805b 0x8de0ef8a9a813b 0xede211841f1e39 0x37a2ebc4131e7d))) (q (q (w 0xc840d347d18172 0x27561c78fb68643 0xd024edc41912d5 0xe345984a539fea) (w 0x2cc680483de9537 0xf925a9c1cd16b6 0x2962598c1db1662 0x2aac1714a598a86)) (q (w 0xc6460887750806 0xc0c10285cf1e76 0x276610189d896af 0x2f125efc9fb034d) (w 0x16a260ac22b0836 0x134c63b4c1f9992 0x1a063408c829863 0x1f121a5c9c70695)))) (q (q (q (w 0x3a1c62d88251ffa 0x30fe0df8ec4904b 0x2344435837b1151 0x21ae3538a9286f7) (w 0x20ba62ec3e91e65 0x197c6fa482f9f5e 0x322e335860c9907 0xc62647c41108c9)) (q (w 0x14f448c4c9b93b2 0x40cc4824ca3923a 0x2ee05d828c994b 0x8ae088822b1699) (w 0x21b2653c07f029d 0x1fc4ac4cc99d52 0x35ce029860e9acf 0x2a9a6d6c3a30675))) (q (q (w 0xb8a553c8c5012a 0x26f43ad88110ec6 0x8142e787830f0e 0x23644fd47878606) (w 0x2400787c29bff 0x4348034e238026 0x39f666383dc9cb7 0x3eb272ece5d1215)) (q (w 0x8f480e4e958756 0x3b465ca831c9d63 0x322a730c5931cc1 0x189c4b54c8b885a) (w 0xbb46004ee38c4a 0x359e0458d669803 0x1a520b4c1690ac1 0x1e1c79b4f1d8586))))) (q (q (q (q (w 0x3f7a799c3950c2e 0xb3478e4f3f8c2e 0x175e11285d69e3b 0x3f827bbc38d0e1d) (w 0x3fd40d543b98772 0x2d5e30b8b569f17 0x55a2d8c4cd0b61 0x17c0a24f9b823e)) (q (w 0x15040f085cc80bf 0x1d40d987069f5f 0x1c3e7fa870e8e0f 0x2ee27d9c1ff0629) (w 0x40c6644fb793de 0x3ee603b89589993 0x14ba60ac1111829 0x47c4a94fbd8b2e))) (q (q (w 0x348e3198d2292a7 0x2c6a645c6271915 0x1bb40fb4b1b8c2e 0x1bc63788ef083ef) (w 0x3d925d0c1d91741 0x1bcc50341eb83d6 0x251e1f68946940f 0x3d4a202c3e90809)) (q (w 0xfac23c4ef18c36 0x245e1be891688f3 0x357a6f6c6ef1bd9 0xfac3d24d5f83f2) (w 0x245631789148f4b 0xca21dbc3eb076d 0xe6439143298d72 0xb8e10282e28e47)))) (q (q (q (w 0x1f8a11dc41b0475 0x1854694441b9a62 0x29761fd8a5c8fc7 0x1e1a539c1cd14e5) (w 0xfac11d47878c2e 0x34a603a8e508477 0x394626d86730d35 0x3d4e0de8071028d)) (q (w 0x47c7438fef02a5 0x1d6c1714f658392 0x162407442e39556 0x3fd463f901481d3) (w 0x318c7438bf898ff 0x14fc08f81d51c9e 0x1f647ac87ce97f3 0x3d6667286009d0f))) (q (q (w 0x5027e0c4fb1b09 0x2b243954fcf8366 0x3f560b181a69593 0x10427ecc2030631) (w 0x1a9c5e24fdf805e 0x2ec25f8c10d17e2 0x5425d8c06f037a 0x73c2e44fe18106)) (q (w 0x23fe47f83c29fd7 0x342a7f6c4eb01d1 0x1f943f0878b1022 0x3fc60af817e9a17) (w 0x1f2a7fecb610d39 0x25a41455001825e 0xa26144866d1166 0x3afa145ca970675)))))))) (q (q (q (q (q (q (q (w 0x186c48348b383c2 0x353c18c496991be 0x7c2183c307020e 0x7c67ce831d0416) (w 0x29a254bcf7307a1 0x26a40a04d4f85ae 0x3e760fd833e9353 0x40b223cc4b108f1)) (q (w 0x138406c50039f3a 0x6aa0c9c1630326 0x88a270c5930172 0x40161378f2b0556) (w 0x28da162c2c50519 0x84c716500787e6 0x4bc09490071fea 0x4056153828ca013))) (q (q (w 0x64e05081cf0325 0x405e1ae836b0ed1 0xc5a7aac2d91ea9 0xfb42894305860a) (w 0x42c02f43eb87d6 0xfb60d8885a80bf 0x3620b3c1670025 0x2b92014c02f0052)) (q (w 0x89c58c4ae58a06 0x46455c501d8736 0x408e05a80d8a043 0x20a2076c08901d9) (w 0x28f44ca482986b2 0x40be1818994947b 0x40c63c18a871e49 0x2dc50750398606)))) (q (q (q (w 0x40ee04a8ac6941f 0x40f6436807112d5 0x3cfa81fc50108e1 0x286618182051432) (w 0xcec19e82251dd1 0x3b4676881469dd3 0x2f1419886a51eb1 0x410675088d29eb3)) (q (w 0x2fc65f886a91eb1 0x2ad22c3c58718e9 0xffc2f25043845a 0xecc73843ff840e) (w 0x3ae63178eb8a08b 0x8b45f8c10d17e1 0x8b420c8bf0a08f 0x405c78f4bf18c32))) (q (q (w 0x412616b83d49e3f 0x3c7e78f904b8726 0x8a824c3972091 0xa32011c0dd055a) (w 0x19c46d42ad85da 0x1dc0a7504d840e 0x3dae0348f6aa09f 0xfae1f58ae51f09)) (q (w 0x1e92572d00d0da5 0x3e1628985150086 0x40360fd903b1189 0x7e40fd8f0b1041) (w 0x20860088007001a 0x264a785c10f1ef9 0x34927bec6450fc6 0x1f8c55a8767057e))))) (q (q (q (q (w 0x13743e847e39efa 0x19cc05f82d289bb 0xb4e0949000817f 0x1722339c419173d) (w 0x13423047d183b2 0x139c0044b9f88d6 0x140c73b4d2589b6 0x10645ff864c9cef)) (q (w 0xef61de86008c9b 0x2ffe4cc8a191321 0x19364e18aab0c99 0x1db617087090ed9) (w 0x3df60dd81c310a9 0x1b0636083990dad 0x82c38a835b0629 0xd9411c8f030e9a))) (q (q (w 0x2c6465e832f0222 0x82e181878b0e36 0x125c2dd855d0acd 0xd6e070818702fe) (w 0x32f61d686ef1d45 0x18be217862f0c1d 0x2a4a751c53b0a55 0x186c1fd8c110d52)) (q (w 0x1ab44c54a93840a 0x248a81dca932003 0x41464cf89751a9a 0x24e2829cb8d1271) (w 0x1abc4858dbf0dea 0x190c36c8849139a 0x39cc1c686450c92 0x1ee629d81270f72)))) (q (q (q (w 0x14ac36184bd1701 0x1ee435b8c5f0a52 0x49c19f853b024e 0x177a361c9231336) (w 0x19ac30445df87f6 0x2e0637c8e8e8f73 0x248c4ba8eff1335 0x2c161c68b0498bf)) (q (w 0x300c32286490daa 0x3a3e357899a9807 0x3fda77fc6431751 0x70445689390266) (w 0x23542c18eff036a 0x160c81d88f08b07 0x160e4cd890b0c8e 0x89400f86031325))) (q (q (w 0x24e455583ab0672 0x19143218b8d1736 0x242c09984130c8e 0x70465d89389737) (w 0x259c5cd85829dff 0x184c2b645839336 0x191460189ff1737 0x14dc356898b20a6)) (q (w 0x264e21789930826 0x502601c56f1e9d 0x1cd42958f4f8206 0x300c77f8d3110a2) (w 0x266c2c185371326 0x317c4c08e8f1216 0x25d482886c3111a 0x18ac30445839246)))))) (q (q (q (q (q (w 0x139c1548f0c8d87 0x3d9a446c28308e6 0x124c04f4975844e 0x300e2b080129327) (w 0x10ea62fc63b1bc1 0xcfc3358521184a 0x3f0a747c60b0c1e 0x30277fc39b0466)) (q (w 0x69c52b84c3008e 0x2b2c36540478292 0x35b27b3c375062e 0x312464e8fc386f2) (w 0x202c21e4ff79832 0x41465448b64a077 0x34b2829c04f0681 0xac057505587f6))) (q (q (w 0x23a2057c1850306 0x13625d9cbb31602 0x3f5a26cc5310b16 0x76c712505789d6) (w 0x7428650598b1e 0x28c43fd8735028e 0x148421f505b8fe6 0x4d409683f0887f)) (q (w 0xdb41af8efc87e3 0x51c01d8d208a43 0x25da82ecdbd0282 0x3eca4bbcfa900ae) (w 0x744a34fb386e6 0x51c28685070076 0xb64682505f8282 0x2e946898f50a0c3)))) (q (q (q (w 0xf47824f51939a 0x41961f98524a0c7 0x197c33486d50f95 0x41a66418d92a0cf) (w 0x77c835c6f51671 0x375c4598c34a0db 0xcf419f82c9049e 0x3d5a459c5411566)) (q (w 0x304c1ef46e98dd2 0x18b47164c3583ce 0x38b629989b69baf 0x9cc74d8089200d) (w 0x2a8a74dd021048a 0x25a47b1506f8c76 0x3d8e5b7890111be 0x41c654986a516c9))) (q (q (w 0x16762ce85971fad 0xc0c1b48ee51329 0x41ce31d89f69dcb 0x29624fbc2fd13ed) (w 0x3d0c42850758dce 0x441ca830320ce 0xda435c800d000e 0x7ec469860b11a6)) (q (w 0xb547a44f4391ba 0x2b8411688b520e6 0x205c0908ac31e86 0x1c00887c50d5e) (w 0x3d0e77388dd001a 0x1faa4c6c3951319 0x34003801118a2 0x1744102898c98a3))))) (q (q (q (q (w 0x44318863b0f2e 0x26361b4800d000e 0x26364c6862511a5 0x3d0c4c686af1171) (w 0x3400380110f8a 0x26366288ee711ba 0x314679b8ce52085 0x15dc4dd83691d6d)) (q (w 0x2acc83988cd05aa 0x26ee1ca8c51116a 0x443f589531f39 0x1742628c00d000e) (w 0x1c0088aa71dca 0x2a9e4628639001a 0x1f1446e8c511376 0x1abc40b898d1192))) (q (q (w 0x26ee0088007001a 0x18540168a5d0ba1 0x3446a90750f86 0x23244dd8011000e) (w 0x110c55349bb931a 0x183c305866b0876 0x410431288dd18a2 0x1f140fd89bb11a6)) (q (w 0x23643578817131a 0x26360088007001a 0x26344ddc6ad11a1 0x15fa4c6c87511b2) (w 0x1594753457f8fa6 0x2a9e27f85068fa7 0x299a628c30107b5 0x74c6288ce586b2)))) (q (q (q (w 0x302628c875131a 0x3452b81a70b3e 0x5e45e44287850e 0x54c0808c51050e) (w 0xc3c1c688d90a76 0x443f3898d03a6 0x21d400389f5001a 0x21d40e98edc9793)) (q (w 0x66c2944c51931a 0x44080817918a2 0x17e450d4179800e 0x13fc28387cf13de) (w 0xd8438a87270226 0x8d41818a6706e6 0x237446a86b90466 0x1f9c0bc82870766))) (q (q (w 0x21d44fa898d03a6 0x1c0088101001a 0x52c7754113861e 0x26340fd81f90226) (w 0x14ec4ac411390ea 0x1f9c45a81131cce 0x1c43a89f5131a 0x2082089c011001a)) (q (w 0x22d408980c305f6 0x2f2479b832f1632 0x44e181898d10ea 0x23620bcc2fd1319) (w 0x23620bcc17920e6 0x17443c388d10d5a 0x34008811302f2 0x27dc4c64113800e))))))) (q (q (q (q (q (q (w 0x15b44c641798c76 0x1f0c52e89ba8337 0x440cd8543050f 0x66e43a800d000e) (w 0x3400382870ba1 0x66c31c81130022 0x3400380110ba2 0x44e46c81790226)) (q (w 0x10f20bcc6f51d75 0x1bd452c419b896a 0xeac4a98338850f 0x1c00881130fd6) (w 0x263443a81fb001a 0x10942fe4113a04e 0xb8c3bd44258bfe 0x40d2171c3030eea))) (q (q (w 0x1bfc71345d18dee 0x17f60ed8c4c8bf3 0x28a237fc4970b8d 0x6f476247278266) (w 0x263407c8d708f0f 0xd02410c1f910ea 0x31fa46ac1330756 0x14cc29249538266)) (q (w 0x14d40908aa89377 0x28a61e4814093eb 0x1d45ec8ae320e1 0x2b8e03a81429553) (w 0x2d925e4c0a502fd 0x2f6627d8d29177a 0x31d2628c5851015 0xec41c44d718dda)))) (q (q (q (w 0x371a1c4c3510506 0x371e36286a10d3e 0x3a9e07980fb0fcd 0x1f9e08c81230fcd) (w 0x3692207c0f9081d 0x408a6d2c5cf1efe 0x17e44df4eb780f6 0x27343664ebb89f6)) (q (w 0x10b46c14ec58f36 0x27347f14edd8c56 0x2db468b831a9dcb 0x27345ee899496db) (w 0x70c5f94995950e 0x2fce5438ee497bb 0x1412772c4fb1c85 0x28b651889bd145a))) (q (q (w 0x193603580610c99 0x1ee2773c4cf0b65 0xaac0f947b9886a 0x35a775c283053e) (w 0x12ee0f180e10976 0x2f9e2698be717b9 0x3d0e11684191eb1 0x1d62775ceeb0445)) (q (w 0x35cc6bf475980ea 0x302e21a8c0a9ae7 0xc727acc5cf1821 0x12ac26a4f7f86ea) (w 0xf5a7cec5b30b5a 0x37aa7f1c36f036e 0x8147ac4deb8de6 0x41062c285289eb3))))) (q (q (q (q (w 0x419e35186a91879 0x240a695c6ed1a55 0x243c29b8a3113d6 0x132c0218946a0e7) (w 0x186c5b288c308a6 0x1d45ea8b6307f6 0x2bec48790731202 0x1fec3fa905b0e6a)) (q (w 0x230e51881c11216 0x2f568248cf10ed1 0x32d2839c65b0aa5 0x10ac0044cb58aee) (w 0x125c7eb4d5b9ab6 0x23e283bc55b096e 0x1ae452686d71eee 0x25a45c38902949b))) (q (q (w 0x15046f58dd3120e 0x13dc42d80730992 0x2acc46f84f11202 0x22845848d7a9eef) (w 0x241c52e89089613 0x37ac6528c6720f3 0x237c7bb8c4d1206 0x7542a085a71566)) (q (w 0x39be32f8e6e9eef 0x5427bbc6f31eed 0x386c473507b81ee 0x20f440190549c37) (w 0x41fe7628fe2a0fb 0x2424840ca5d1201 0x237c841c6250c72 0x184c48580bd210b)))) (q (q (q (w 0x3b0c2818e7ea10f 0x1d471845038616 0xb3e167828c9cff 0x216a2cec4990b39) (w 0x1fdc4034ec383c6 0x8b466a8e1aa113 0x335647388150f16 0x2ed62698bb51ea5)) (q (w 0x14a4098812b20c9 0x186446086009c37 0x137c82b48c18b9e 0x41962c785c6a0af) (w 0x171a845c5651fad 0x32366298eef191a 0x323483285852115 0x17f2646c1e718a6))) (q (q (w 0x253c0d8885b09ee 0x237c5b7889900ea 0x38b431c8c8d194a 0x3ddc43c86f70b4e) (w 0x14cc35b86ad0a66 0x2a148404c8d8dee 0x2402840c90711be 0x242c2e880bd0c2a)) (q (w 0x1ab484086ad120e 0x420664689031212 0x420e46f9083120d 0x1a7434d82af059d) (w 0x13dc1f642cf86a2 0xe345d28c7087db 0x31c61f283e306b2 0x1fcc7fe508b8d72)))))) (q (q (q (q (w 0x141449d8a310c9e 0x235a7fec3fb0d72 0x21e40eb8b85970a 0x3ff427d89030a76) (w 0xfec32f908b035e 0xbf435689071bea 0x3ff637a863b0d6e 0x4014400822518f9)) (q (w 0x1a6c34e865f0c9e 0x3b02400c5cf0c2a 0x42366308c7d83fa 0xc0453b508fa0de) (w 0x216c5a88c76a123 0x197c47390911026 0x31de29b8dc296a3 0x2264849c1b51f81))) (q (q (w 0xecc5a2509590f2 0x1bac1d88d98a12f 0x304c3759096a133 0x425e48788b92132) (w 0xf82585cb0b0b51 0xc244ba50999826 0x3744312859ca137 0x1bac45c8669196e)) (q (w 0x77c4a18b348b3b 0x427629b8a2a9287 0x38c43ea805b211d 0x173c30a88791c02) (w 0x167462f89090a76 0x4274483890116de 0x1bc448286eb0d5a 0x38c648790971132)))) (q (q (w 0x1b7c354878b1a4d 0x30c45a888090f76 0x424442d84d300e6 0x14ec61688f9045a) (w 0x25a45b78e7f10f2 0x16743568909120e 0x237c84b88990dd6 0x1bc448284431c62)) (w 0x59d921e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(15,1121523314164293729),(16,8412530502476195242009),(17,515044718533180521813973803150),(20,7674732831760427630725),(22,92915846938711),(32,972895730502393991),(35,4401753353801517744990785513848969),(39,113260906021007),(40,999908529421893767),(44,7305658333200229924999),(46,10330320810210796642311),(47,10330568516987066195975),(50,1261025489527644165),(78,77379997238960083688677552),(84,56825896815999337094086789),(87,544755279439118145865691381904),(88,1585320401457127453),(89,999887088273317903),(93,837764099563708551),(94,761166618121920564),(95,932349588282925222),(99,75264155630653003640676503),(106,139654687866980),(109,62870636581021727692275848),(115,24483625863555102978187268),(116,136354543165644),(118,1116985626589282441),(127,9150485837117039239190),(137,10939588632),(138,25994340335139282386731012),(159,9187518997882446733481),(179,8191345273908451582099),(180,999920078253678749),(181,1491011),(182,9445881507353825247377),(185,1153027619290603581),(188,136903694753961),(190,140204377366732),(192,8301958157414907936913),(197,3210102799732725489689),(200,548888),(201,68007870329103000978653317),(203,14314894102872073764880),(205,1035942826683719814),(245,8302034753246343667857),(248,6247244631740855199448113017634822),(249,77380624464302782478155950),(250,153942433538073),(251,1148541614467260561),(256,89464348029149190027550728),(261,4828255632155160073100154185134072239816556584),(262,10773132750418941878276),(263,10773348923201055662084),(271,810742502202318980),(272,131401304367238),(273,1026919682631049348),(277,28412966863738020437499911),(279,108202698242201285109817351),(283,77380661164101506740494489),(284,10847144907794660253702),(285,2150158273491089243907087965470759),(292,38387896201692564689485856),(294,819750800968704134),(295,1035923583082487942),(296,1035927981128999046),(297,1035927981531652230),(299,6491138615640223706682639711019045),(301,22817759300),(303,38387195256937462955900969),(307,14093884496541143916583),(308,463926292795432982),(320,38085074311363111413989420),(323,136902688120985),(324,574474001590633507421867573417),(325,1148518521837502626),(326,102266259734690),(332,7221260807318735326679160785797124),(337,14093884482798926438455),(338,1153052362061512877),(340,1144045712428351662),(342,837766849014022289),(354,860289795288826018),(359,77379812681440206951678114),(360,1153058409308422313),(361,1144014920800567422),(366,172881056431538711928051351308617625288721),(369,93393320049403090404974596),(386,169328817692725),(387,3209972179399069605907),(390,8458747765989792588135969497448466),(392,1153049055405645905),(393,18135842874291025558609932),(399,136349710737540),(400,614085362469514625425823998102),(404,572008835561627703),(411,69824827367453),(419,1396149423549374502),(421,15237452002731508555814),(422,155039394127890),(423,454903696686522376),(427,140754602614879),(429,4401748402645823513273701432918152),(434,11363649248705133297709),(435,11363649248705133223965),(445,9445759892563914096656),(446,851279847053607069),(451,436894248193957910),(452,1148522921024938140),(453,103915929854108),(463,38085074315869460290175015),(464,1044962121572753543),(465,869299743725289634),(467,1148524020670759074),(468,586815014419263926450411569160),(475,262474421489161483201370275844),(476,140200551743650),(478,2109625644049759195789689912344598),(481,628940642424331266672850813070),(483,2398355985746635202582),(484,3449113),(486,75264155630653003640766633),(492,1153058409308422345),(499,348491517900018685580860841230456612692120),(501,123625283051928447866822660),(502,68009788903022224113639449),(503,1387164214124494853),(504,7932987261437885997188),(505,896305396087570564),(508,13134550210374361784393),(511,107598235323386771469049861),(514,30225949719762040749342724),(516,70125667467949770584162437),(518,112163609419908),(519,8301850071023783952520),(520,125358017388676),(523,3416151),(525,945824577910268267328631742508),(528,108202698242201285713911815),(530,7261909808262209505806627541467208),(531,12027736546106405347334),(532,12027736550504854511622),(537,1121523315305422983),(539,8191327264457945718919),(541,963883583378350214),(542,1035941177416278150),(543,8486479664990051819654),(544,1035945575865442438),(547,1531268958182236169),(548,1585320400047841297),(552,75264192587187691981635608),(554,8523710546),(556,1441256895997812796),(557,71637415128356456089854150),(563,574473699433001609407595872390),(566,122060220711095),(568,15053020595190753755202),(570,923326993851793540),(572,33551454954395203388096516),(573,932334193106534532),(575,33551602663459632861003820),(576,986377388634980484),(577,136905171460193),(578,123709488177287),(588,1153052362061488304),(598,886471457437845056170932953120),(604,1153027619291398205),(605,62569032400989367489888392),(610,1013428127551529110),(619,262472305868950137102397882384),(620,9445746393866841956512),(622,7637857366808617689224),(624,8301967182756507205777),(626,9150598490336890831049),(641,4501446954581060010003),(644,574473093641755076055350427813),(645,1121523313023107126),(652,31133566520765789206003734),(653,8301940153461960220805),(654,8302025743298780012704),(655,11806353092076256960529),(656,2576128491667288936085707815362606),(662,1040455222470844551),(680,22817792091),(681,9445795942808457650352),(683,7084117225690567483415),(684,15827855906080488570906),(687,7121289985950399873177),(692,15034196124),(694,136904768684225),(703,262472306053458114634320543810),(704,2547799),(705,7181353014),(707,1153061707843379419),(718,9408807857626708254772),(728,12986944728737727643665),(744,1121520015763841193),(747,1044962114592628775),(751,1603340298196131913),(752,14093884496543895789647),(755,1148541614803321039),(756,9408879921819226218658),(764,11400479695804758941721),(766,9445746394417134698689),(771,68010194893611054185111712),(776,1148544911861424294),(791,1040449724912836774),(805,11437733496661043765301),(806,562163752206666397268494687689722889969673),(810,1639370194458083372),(814,130307430383788),(818,1648378493358686254),(819,1648386740299874350),(825,812120101642940573180854870041),(826,1148545463832142025),(827,99516339634323),(828,1144045712428294318),(832,1148546011037573282),(853,1927607717301207090),(863,123315119627687931564097602),(864,1720444882952609847),(865,1121527164602753222),(881,27986010172),(884,140204444491959),(888,17114603713),(894,1751936540138848260),(895,77379554490087315038904480),(896,1769950938648330244),(897,1585336894333050960),(898,1153027620231151761),(899,22065294554938933353095193),(900,1751958533056086060),(901,1823994134176776196),(902,1842008532686258180),(903,100616857993369),(904,27984887861),(905,136904230862944),(906,1769972931565568044),(907,10134208599),(908,31435650338658765123092488),(909,3547445),(910,47830903496726),(913,4685968444562810036279),(914,3547409),(915,140202162446502),(916,454903697290559513),(919,2695489),(921,3514649),(922,3547417),(925,9150557956290641444996),(927,3514653),(928,3547421),(930,3318049),(931,3350817),(933,3252517),(935,136899399024664),(936,22817726532),(937,25502253107),(940,732891939128613175295111102489),(941,3481897),(943,3547433),(944,124826092160020613624643610),(945,13134550210374361489413),(946,1783483730447679532),(947,14499618272979467206722),(948,1819512527466643500),(949,1842030525603495980),(950,32038674262801896899411984),(952,17114521793),(953,14942340130748496445506),(955,255044968012293734397450125334),(956,9445804950009255690412),(959,125357747904517),(960,572010485298741280),(962,3137847),(963,1261043632543309841),(965,3547447),(966,1878068121400131634),(967,1945622115810689074),(969,10331293683938851291161),(971,1026900988382969956),(975,25502916735),(977,3547457),(978,262474119257666047147497807878),(979,486442091439161376),(980,32946918275626545650696196),(982,3252585),(986,1157564758922084416),(987,3481929),(988,127558852731087),(990,2990417),(991,17114341471),(992,14610298737421724516418),(993,900800198816596040),(994,864771401797632064),(997,1143994578694602878),(998,140754602934479),(1000,9445746397716005126289),(1001,68010268680581851062206621),(1003,3726611638194505326621),(1005,136902620250184),(1007,572010484829044801),(1009,487322567291501352247799435107966036549698),(1011,7896030706402270937174),(1012,12618036865013211799574),(1013,819735405523927094),(1014,1035908187637710950),(1015,136353871831166),(1019,3514721),(1020,6752192961143177773080),(1022,1008886589873487968),(1024,348487695963823176243889281006437384396868),(1025,3449189),(1026,104466222637213),(1028,3837292106486395731976),(1029,122060287959175),(1031,3449191),(1032,3481959),(1035,810728206269186100),(1040,99516742344728),(1042,534850852578093884880194838592),(1043,1860020734655873062),(1044,126037490032514844821200937),(1045,140200686092433),(1046,1153049059767722065),(1047,6247244621162532862840330309050374),(1048,6308945942),(1049,136354073264332),(1050,4685896380920317272089),(1052,7674624745369370738828),(1053,9445804950009323200717),(1055,1148539963723579554),(1058,13245230645675735433224),(1059,70126110063686956488917124),(1067,8523422693281852891271),(1072,9445881511201511907504),(1073,886396201694690895436865437737),(1077,3837377675978491715620),(1081,9187518998432538239112),(1087,1040449722765156487),(1088,8486403092793753395252),(1094,76775349870719781553152165),(1095,1040449723704877209),(1098,1144039663100477509),(1103,187468880224264),(1104,98966516015165),(1113,75264118786695106072354966),(1115,8486475169636828758163),(1118,1148545463630962895),(1120,255046176163273530137538510873),(1121,69293169508199211205518953624849686553),(1123,549492485215731741),(1125,1148524019999588512),(1127,292768063391211537),(1130,118210453495974),(1131,436893148883689497),(1133,31133566403654604560826376),(1138,4685909895567288541209),(1139,13208364209366676987945),(1145,3579091724402780667936),(1151,628940642424331268322118254734),(1158,549494685379928124),(1162,8523373153686153199785),(1163,9408654724793481052317),(1170,112163609419925),(1174,1071984270166646953),(1181,549498534945767497),(1185,77380661164105355031191705),(1186,9408654726442077364369),(1187,3911083585281550499844),(1189,37385543032854),(1191,37385543032840),(1193,549710363957796167558135783569),(1194,70126110225834137407889544),(1196,136349240836228),(1198,3416132),(1204,8412526037910505988148),(1210,2150098843603716459575852614696964),(1211,140203236565127),(1217,761194658957279365),(1222,12886237208),(1225,9887945740058032709636),(1226,1878056573977665577),(1230,1261055727171215367),(1232,1121523865665331393),(1234,12618036868861838114889),(1235,12618036870511105556559),(1236,194065949990934),(1237,436900843049132040),(1238,436900843049132054),(1239,99517413433477),(1240,846776247090651269),(1241,210015244501054),(1242,188022797295638),(1243,136904298922153),(1244,27985223757),(1245,1121520017173307590),(1246,3416421),(1247,169328817659957),(1248,1148536666665377990),(1249,3383639),(1250,2810185),(1251,3383607),(1252,2547993),(1253,2287643992258695602198),(1254,3416445),(1255,62870636653085369849487496),(1256,549498534677430352),(1257,549498534677430304),(1258,14905446628856175190060),(1259,1540278906014556182),(1260,421971238626495623837783361260723659489286),(1261,1117002665663586375),(1262,1261055728110796825),(1263,2810137),(1264,1396183508611162134),(1265,1035941177416278159),(1266,1013432525396541492),(1267,1153027619761291424),(1268,1396149973036736534),(1269,2785367),(1270,122060287959193),(1271,3383679),(1272,4685909891719199424567),(1273,6936791011218812985484),(1274,123709488152729),(1275,127556302217379),(1276,9187523502580243087412),(1277,106115691282594),(1278,1121496371229933622),(1279,13208364209916567396422),(1280,1121515614495309896),(1281,119307280056392),(1282,119303454654488),(1283,1121520017173192864),(1284,136350247157824),(1285,2531613),(1286,1715907196182986784),(1287,9408695258289840373905),(1288,311992929939422362203222278210),(1289,9408708756992618053774),(1290,3579091736498884837398),(1291,3137889),(1292,3984960646211910934569),(1293,1860053722890649650),(1294,9150634525732254580777),(1295,3449141),(1296,70126220906306276918108296),(1297,140202833797313),(1298,136902083379264),(1299,3210012724991399206937),(1300,231449345335318),(1301,1153058408301666473),(1302,15385052987365249286180),(1303,17114259606),(1304,3416405),(1305,53332622852176),(1306,3579091736498885148704),(1307,1044962120432017577),(1308,8560329699926144901289),(1309,2150098843603716468584700197396484),(1310,250083535267882063511752671273),(1311,1932097572764778528),(1312,229251731570724),(1313,1040450275608436886),(1314,3449173),(1315,3025572305850524213260),(1316,136904298913942),(1317,115465033918161135642271766),(1318,115459057290184189907836980),(1319,1117003217700716560),(1320,3137857),(1321,824253300950188182),(1322,93096660177781470909579305),(1323,7010469897823791005838),(1324,140754200109209),(1325,12986944727088527310875),(1326,463926292795433001),(1327,977380085454143540),(1328,8191061518541202309262),(1329,77380439978843247753101464),(1330,169328482099236),(1331,491573),(1332,262470492037476332793191841836),(1333,118209782292615),(1334,136902620020788),(1335,13422362676),(1336,7933005284632488460420),(1337,7121258456904046452884),(1338,12282150975),(1339,1153061705292841113),(1340,118761685852295),(1341,45082124427286),(1342,109964048269365),(1343,549496335922503757),(1344,140202229817497),(1345,8560262140434176327816),(1346,16711950537),(1347,3416373),(1348,2793781),(1349,369332556396904484),(1350,119307279974472),(1351,9372022476214332170414),(1352,11806353092076257116189),(1353,454917443333562409),(1354,53331683213344),(1355,1000352270494106844473351045152),(1356,1724914395571945504),(1357,9445602257235134111805),(1358,1909563628957499421),(1359,3514709),(1360,7895931627206777421888),(1361,1044941227764777096),(1362,77380439753633021894918198),(1363,2785299),(1364,3726571094801937383449),(1365,3383655),(1366,1720444883154198590),(1367,110512261324936),(1368,169328347856925),(1369,136904298537113),(1370,13208332683068834390054),(1371,9445804950007913750725),(1372,127005875314838),(1373,77379554463061318557016224),(1374,8560158544446727987336),(1375,1153027620230996128),(1376,6678505071188846551193),(1377,10939973686),(1378,9445804932963134414984),(1379,905329639316308104),(1380,1265541735216627734),(1381,3121461),(1382,67073766473757),(1383,3121509),(1384,20737638460),(1385,2302034),(1386,1860040527677186103),(1387,4685765761687045423142),(1388,572010484828962838),(1389,11437553318590417354790),(1390,1121514518205350023),(1391,571992890965196832),(1392,571992890495377446),(1393,1261048030589820950),(1394,945896811412547758550583722047),(1395,7969714102104837128325),(1396,11843278096073809510408),(1397,8560262140434176311432),(1398,549472143445213220),(1399,169330361204789),(1400,311994441502525245713119985710),(1401,274854729019115366590001463342),(1402,3449175),(1403,4685864851325416120375),(1404,1724930340168548422),(1405,3449161),(1406,31435650401713008532815880),(1407,38387896201690914952200230),(1408,900803498021822473),(1409,3991983132392807325053001755908692344842821636),(1410,14429904959),(1411,3375186),(1412,6641530497902605508663),(1413,549492487162036284),(1414,549492486222348320),(1415,1387141674270367780),(1416,633902075611568394064341950640),(1417,2576128490155799620174094440783916),(1418,12581147876616525348872),(1419,11806488200064608370720),(1420,1396149973036736550),(1421,13134545706772720951337),(1422,4686022487209387999264),(1423,8523368657784785150088),(1424,210015244632126),(1425,210562987049040),(1426,3514711),(1427,1400667318371532822),(1428,69825498636358),(1429,1026930679088717888),(1430,99135643779503741924089881),(1431,25502408764),(1432,9445746381770938720418),(1433,107598124629397786098835497),(1434,77378373691277921869865113),(1435,3579091724402914983968),(1436,9445602261083559821469),(1437,1585320401457127449),(1438,9408852893622244491421),(1439,968379483134885942),(1440,70126110225837436143992964),(1441,2398355985748044693536),(1442,1153027620231151773),(1443,549492487161872416),(1444,486444290596741180),(1445,9445804950009255952588),(1446,28412966863738020437475350),(1447,1441187618107924505),(1449,9445602263832808669341),(1450,257515709381291302889053274120),(1451,4685936921012873895977),(1452,120411020517526),(1453,1153027619291414685),(1454,2785331),(1455,12953510038),(1456,193528073035808),(1457,136901278072884),(1458,186923755389001),(1459,1878056574850138165),(1460,3121220),(1461,25504153660),(1462,4026966052),(1463,1026930678283411508),(1464,1787965337157812228),(1465,136900472766504),(1466,1153027620096835617),(1467,38552277396537348002912304428684984452),(1468,127558852403366),(1469,1026930678417629238),(1470,229256362344525),(1471,12545047023099813478405),(1472,8302034753246813757597),(1473,1153027620096721041),(1474,445701939051240176073310445593),(1475,3837377678728076271624),(1476,3557179421),(1477,7121298999747663904913),(1478,532533),(1479,105565197238312),(1480,238047824592932),(1481,1157562005512503348),(1482,2531609),(1483,8523538492),(1484,8188166226),(1485,136903694753897),(1486,114861087431616193937047612),(1487,8560262142083443753095),(1488,140202833838225),(1489,869298644079460514),(1490,27984953404),(1491,267426484283635815526437519368),(1492,572016532814282784),(1493,7379454324941129851014),(1494,71333560125763489279221905),(1495,22079488068),(1496,19647332181198187853430801),(1497,7379454317793766481929),(1498,3578997148808726650897),(1499,436893146467737608),(1500,1720444882952634419),(1501,136354073288905),(1502,2793753),(1503,18858262596),(1504,1265559329550417942),(1505,1585320401456832537),(1506,26297162157928486757777430),(1507,8187715613),(1508,56825896815999337094086801),(1509,9445881510101060608168),(1510,1013428673683030152),(1511,140203706269879),(1512,140203706245310),(1513,10330424401798990340103),(1514,3568292112821534112498423335988793390680842272),(1515,571992890830938144),(1516,3726634156192776396825),(1517,62870636653085369849487502),(1518,11806353092076122742801),(1519,67102504206532578171371670),(1520,86321730322579),(1521,140203706269883),(1522,8523260544995784310824),(1523,29319144643056482960801809),(1524,3579028674008131698720),(1525,257522661737848330074049527816),(1526,1711434935657340997),(1527,8187994172),(1528,3800421132487614603289),(1529,229252201357348),(1530,864776894657568821),(1531,549492487161913373),(1532,9150598480989296959641),(1533,67076048199709),(1534,89464347903039054343880729),(1535,628943061603883831368224251945),(1536,936844940499099784),(1537,8191345273908451557523),(1538,1121523316177813670),(1539,127558852329583),(1540,36876074875914471537483817),(1541,1040455223477985487),(1542,1013430327178879174),(1543,972895730301067411),(1544,31435797993673398306619428),(1545,869298643609600157),(1546,26297162171439285639913479),(1547,9445602263833748193440),(1548,1153027619627049120),(1549,369312763308326920),(1550,12544812900801583923264),(1551,3726679203735734452297),(1552,77379554359460933263442077),(1553,12544812900800778616884),(1554,13356163207),(1555,314470321470415540720478142508),(1556,124825428261900238379884582),(1557,8560302678878136598664),(1558,8486475169635688054937),(1559,140754200355032),(1560,99135754568056224505733137),(1561,14647012062339038109700),(1562,77379554359468629844836509),(1563,56630687899670),(1564,136904768757976),(1565,77378373722804218773110941),(1566,549498533670461469),(1567,1261061224729354257),(1568,549494685379960892),(1569,257511175503540295367743766536),(1570,186923755462729),(1571,1121524412534521910),(1572,1153027620096721056),(1573,12544812889799421141044),(1574,9445746394417134698656),(1575,36876074875930962869690397),(1576,1013430327178879111),(1577,9445746394417134690464),(1578,77379554463061318959366301),(1579,9445746394416463216797),(1580,77379554476576516559077533),(1581,7969898751339095335045),(1582,32039854985041848588976134),(1583,140204444418217),(1584,3481957),(1585,972865490711134341),(1586,136904701649112),(1587,136904701649049),(1588,869298093987987519),(1589,127558852329543),(1590,140200686051494),(1591,103366240837765),(1592,633883637278885666319349170244),(1593,22885122156),(1594,140754603008222),(1595,136903627710657),(1596,1153027618216861757),(1597,127005875159175),(1598,13134824931601100324937),(1599,549700692145365843807141281937),(1600,7674638256168252801159),(1601,1121523866067132513),(1602,16040517807),(1603,12282355862),(1604,13208364209916567396390),(1605,127007486189734),(1606,9187491976833968537652),(1607,574473094674898860917516206212),(1608,8301827554674377588872),(1609,633902378285713624794976723096),(1610,140200686051478),(1611,8781650092566125265041),(1612,193520556695584),(1613,3457034754751937715054166408624902251011522566),(1614,9445746381770133438626),(1615,93701196901639459355156502),(1616,17114259609),(1617,9187455929888497270838),(1618,1121495269704794164),(1619,7416311777694326096007),(1620,118207835963539),(1621,118208037290131),(1622,118209647976595),(1623,1116998822943662096),(1624,1261038134381191187),(1625,1153061708984205414),(1626,572010484828962848),(1627,140204444541150),(1628,572010485097414688),(1629,14429986999),(1630,140203236270263),(1631,1396149973036507155),(1632,136353871831094),(1633,1585336894333083680),(1634,140754602877118),(1635,106115690905654),(1636,614085967227374159194388357136),(1637,88514981232656),(1638,108202698242201285109932073),(1639,136354408882380),(1640,981897982156210240),(1641,62870636594536924620849285),(1642,38387453520386983515840553),(1643,463918595274367001),(1644,62871559003799854209179781),(1645,7674750854956036792455),(1646,1148524020469465248),(1647,53199119357155448965939336),(1648,869298094457880736),(1649,3137817),(1650,1548341),(1651,3113067),(1652,140754602934447),(1653,972895730905170070),(1654,25501859899),(1655,25501851677),(1656,122408425186410819356295234),(1657,136353871487108),(1658,1720444884831576111),(1659,8781650092015966797969),(1660,1720444882952527919),(1661,140754602934455),(1662,1148524020469465245),(1663,118761685827767),(1664,14094708658021262041135),(1665,32038895664264827462058000),(1666,262470492148165809933201719312),(1667,1153061707239137463),(1668,140202632290487),(1669,103669226418631032005124134),(1670,1396146124343336982),(1671,1711543784623677472),(1672,1117016417478754461),(1673,25501900859),(1674,9408902454111484059824),(1675,491571),(1676,119688342092277903713206338),(1677,208914457567285),(1678,4259615216634621982953567524988459607602421804),(1679,1261030437799796741),(1680,12544263407213568114692),(1681,125907840344228),(1682,119860794826885),(1684,10330568534580795875353),(1685,9408884439714115485872),(1686,13134568226422474448964),(1687,118210252169382),(1688,210015244607582),(1689,1153061707843354814),(1690,1071984270166909129),(1691,140203236450505),(1692,99135754491495030974652441),(1693,115465402853049207104331808),(1694,1026940575633997924),(1695,1441221704109482016),(1696,108312969494662),(1697,31133566412661804285370376),(1698,99135754568056224505602065),(1699,14021164873360542892076),(1700,140203236507838),(1701,89464348029139843910148101),(1702,17114521783),(1703,17614096554156082120668583234478899241),(1704,10367538570177045381128),(1705,1153061705292939440),(1706,4624904434351556853623944832589969),(1707,932341890627543180),(1708,127008023109777),(1709,8043748802220925706402),(1710,269902968788186869195566759980),(1711,1153045212618424485),(1712,14905446628855839596585),(1713,127558852468911),(1714,981902380337037398),(1715,1117003218775326857),(1716,1585320400316006417),(1717,74961075566961964667256977),(1718,106115355779234),(1719,122060220317767),(1720,140203236532446),(1721,8560329690579020873879),(1722,7674633752568625479820),(1723,8560262140434175893637),(1724,8080520668986196787340),(1725,1720444882952658999),(1726,70126110225834137407783044),(1727,8560329690579020873862),(1728,8560262142083443769477),(1729,70126110225837986101665990),(1730,53332622852128),(1731,1715941285204705342),(1732,4381493223491685054086858595696774),(1733,13208945174268498190374),(1734,8191327264457543311495),(1735,1589840495638331486),(1736,4686022494356415168544),(1737,210015244632158),(1738,77380661366798127675490449),(1739,572017632325910560),(1740,140754602672303),(1741,936844940499099788),(1742,1153061707238965410),(1743,871608923411475773052359835680),(1744,1531283803736940626),(1745,369311114040885265),(1746,886461786031288140784654999584),(1747,12101960372664677203976),(1748,28790374468),(1749,14020011941960398438460),(1750,869295344940531874),(1751,11437445232199360462895),(1752,15680200877151237996552),(1753,7674638256168252850309),(1754,11806208974138261053457),(1755,1116978478018347073),(1756,1148538315999994054),(1757,140203236335814),(1758,22817841157),(1759,1711434935858372661),(1760,140204444418249),(1761,136903694819521),(1762,9445746394416597770400),(1763,1711427239008837705),(1764,1035950524204638342),(1765,7969898762884168753285),(1766,7969961814378463568020),(1767,1544804499364626494),(1768,1148544911525945506),(1769,15101255833),(1770,9445777926760882086064),(1771,9187518980837935972488),(1772,999917878961954969),(1773,572008833883742237),(1774,436900846471970848),(1775,7969808679346279424133),(1776,140204444549336),(1777,7969961814377993674887),(1778,8486475169636828758150),(1779,972865490711019655),(1780,118757524643975),(1781,136904567431384),(1782,1148524020133863584),(1783,3579091736497408442390),(1784,972895727750684820),(1785,140200685994137),(1786,1121527164670107745),(1787,463926293265309769),(1788,1148554806257565748),(1789,5903665252851260727429),(1790,824251100920053800),(1791,136352395419820),(1792,22817841225),(1793,1035932380182200488),(1794,9445881502955711504567),(1795,1121527164602982497),(1796,1153058407294771353),(1797,9445881505702342918306),(1798,463926292459888676),(1799,1153027620231151791),(1800,1279107510351167517),(1801,1148554809076883646),(1802,1035925232349929606),(1803,15200585535083281694728),(1804,9445795942809799827632),(1805,999917878961782916),(1806,188031454339094),(1807,8228238735114278961292),(1808,436899197472735254),(1809,981897982156275784),(1810,9445746397715669524640),(1811,12617964804669589348377),(1812,2213848007115335213078),(1813,15237433991081979469849),(1814,136904298913961),(1815,9187518998432269648040),(1817,136904097587353),(1818,238046415101974),(1819,436886549196644374),(1820,1121523865665151129),(1821,1585320400517308441),(1822,7969898751338826875015),(1823,1261061226339966998),(1824,110512261349521),(1825,45083533918237),(1826,70125667467947571225632921),(1827,62871706577752443885592712),(1828,1153061707239112879),(1829,7563957791726800871560),(1830,9445746397716005183689),(1831,1013428675696337044),(1832,9445777914665784180911),(1833,571992890964967453),(1834,1031427680908943508),(1835,8191286718314249896071),(1836,1153061707440578750),(1837,58337386136381010359820311),(1838,126037158072189611890327607),(1839,1148541614534819993),(1840,77379554463060768196919446),(1841,31435650307130816536387592),(1842,1153061705292783769),(1843,972883632652992660),(1844,7933005268139210096788),(1845,571992890495205405),(1846,70126220946839223790018693),(1847,1153061707440439407),(1848,140754602811582),(1849,118210252169369),(1850,69825498636310),(1851,1540282755445891091),(1852,999917878962151559),(1853,118761685901462),(1854,9445602263833278136374),(1855,3578997150458598105113),(1856,8302034751047790600349),(1857,2629700),(1858,1044928033423761544),(1859,103064763508823717417771046),(1860,972885831676248197),(1861,208915732537373),(1862,11437553318590417354774),(1863,8560329701025589420198),(1864,8302034753247350726816),(1865,8302007697010741919892),(1866,12953510051),(1867,127008492937351),(1868,9187523510829600923783),(1869,70126220757662197494333593),(1870,115464222261428487545389103),(1871,208915396993069),(1872,17114800359),(1873,1121514518004048022),(1874,169328482099229),(1875,7896021699202881994838),(1876,614085967227374159194523598993),(1877,968373436022988947),(1878,77380661308244735987212496),(1879,77379812613877415105822880),(1880,574473093752453557095543177385),(1881,8560068465856640852101),(1882,12027736547755672788998),(1883,7674750846158937096327),(1884,69823436013043914066174105),(1885,3210048753788418170905),(1886,127006345191593),(1887,98966516703367),(1888,13134550210374361751588),(1889,7121253948906036166672),(1890,21542830140),(1891,65289927183388373549236359),(1892,4686022490505305563183),(1893,15237506058024618049574),(1894,14093884496544365551703),(1895,1720444884026662999),(1896,2213847999418753818632),(1897,1261023840260202504),(1898,75264155630653002701127814),(1899,1040437628137422984),(1900,28992069692),(1901,140754602958911),(1902,616563963442890311228773204169),(1903,2531410),(1904,7969961813278951940243),(1905,15638257736),(1906,47832312987677),(1907,1585320400316342304),(1908,57430728403952156759744585),(1909,633902075463985433172879122564),(1910,1008890439305035872),(1911,9445746397714998100125),(1912,13134545706773056495657),(1913,208915397091373),(1914,999917878961578119),(1915,122060287959187),(1916,1720444884026613847),(1917,9187491977934352736390),(1918,2576128491667288936085707345477676),(1919,314473646274736963223181254703),(1920,1116979029519540358),(1921,252559716987521837668862312452),(1922,262463237744553761983627837444),(1923,144294679032498808326202026140991415001134),(1924,8412679160296561352741),(1925,14647106643980540108804),(1926,1071984268623061157),(1927,7969754636150751019153),(1928,9150557926050648621188),(1929,1261048029516054535),(1930,1261055729318699015),(1931,3416146),(1932,3137618),(1933,69826371133527),(1934,1153051262549614759),(1935,1000352269719158940293994381341),(1936,99135754568063921825587268),(1937,999917878961954963),(1938,1387164214124494889),(1939,12618144960200965808201),(1940,2211045120615058287348242096439340),(1941,1044931881915957381),(1942,119687567288493311217205314),(1943,9408911456361258516642),(1944,369330907263705117),(1945,38387195256942960648298537),(1946,11437373172956055117849),(1947,11437445230550093045801),(1948,968361891083747464),(1949,89767428043307229095829545),(1950,572010484829069367),(1951,13134568225872583925796),(1952,972865490711109768),(1953,257522661221276435718452092950),(1954,21542985788),(1955,571992890965196848),(1956,571992890495377456),(1957,70125630574459423940616337),(1958,2576128492272046993798198600974340),(1959,153941761589273),(1960,8458027275214784043119897026764846),(1961,1261048032200433681),(1962,96717644530288697423372305),(1963,140754602959031),(1964,31435871794160492026937385),(1965,1652879341253935148),(1966,32947139744644019507281964),(1967,1720444884026400827),(1968,15089936610131060293671),(1969,812157581922435863977876946969),(1970,67707815797183217262600288),(1971,549498531724279837),(1972,25502253147),(1973,123615875086324775648419849),(1974,69823015329842),(1975,62267059304099828821311622),(1976,262474118076930293647676858374),(1977,14905541226988472623148),(1978,229256362385485),(1979,1121520014354227252),(1980,13208422760010325221414),(1981,1022569908321486752808014635049),(1982,702640713217089569),(1983,169328347742237),(1984,13135613061535889956900),(1985,88254278367275257577119748),(1986,56826647007791321735487001621160362056),(1987,186923755389005),(1988,14094852773211485651023),(1989,67102135271651103980306574),(1990,140203236532407),(1991,1711434935388610605),(1992,8302030241949530955840),(1993,1261030437330010119),(1994,208914457526331),(1995,14093884496544365289527),(1996,824257697922662452),(1997,972878135564640392),(1998,106397868774995850321723408),(1999,3514455),(2000,1044962120432017543),(2001,106115154411670),(2002,227056332455986),(2003,1720444882952626235),(2004,140203236565190),(2005,2531415),(2006,12752183459),(2007,77380439947315850935247001),(2008,1639370194458026028),(2009,1387137825644060713),(2010,104465886920839),(2011,1860056471401119795),(2012,9150274191577006022788),(2013,981897982156128310),(2014,1148538315932745878),(2015,17114259622),(2016,53332622893088),(2017,869298644079485090),(2018,1035927981732978822),(2019,229254953058377),(2020,12101532538946816909380),(2021,9187383865151728066710),(2022,77380661164108104280064160),(2023,1261043631738003478),(2024,1860118046267154519),(2025,106113677393948),(2026,8191340761509778399382),(2027,981897982156111924),(2028,1387137825644027909),(2029,69519950026403262925840521),(2030,981897982156013608),(2031,125358017388685),(2032,65287897906426778783719557),(2033,1441187618107924497),(2034,12617964804669790674951),(2035,13134550211474074664996),(2036,88520954478620),(2037,9445746397716005126301),(2038,136354543165649),(2039,8264848494286016135264),(2040,6936696433976766783628),(2041,783720904035377307),(2042,105015642783906),(2043,9445746381770468901024),(2044,1153061707239252167),(2045,9445881510102470025350),(2046,41376907083323213141609878387914342429),(2047,1148540514217754688),(2048,16710983780),(2049,12282331286),(2050,71637415128336662732808358),(2051,574474000446768720772995268740),(2052,574474000741979680196495859848),(2053,1008906931979452512),(2054,869287647755051080),(2055,229254953058381),(2056,9445746397716005118112),(2057,1013416031312691357),(2058,851282595832701090),(2059,14905446628856040898589),(2060,1013416030373167261),(2061,1013415480079679516),(2062,11437553313092724973609),(2063,9372022476213258363054),(2064,1040432130579177619),(2065,7674566190327542120583),(2066,74958086658437037039190045),(2067,1335348),(2068,15033172020),(2069,136351724003460),(2070,100616857993366),(2071,11363649245956488470569),(2072,1400675013006606377),(2073,1121520014353563700),(2074,1153058408905646249),(2075,9187491944945446731924),(2076,1400675013140848681),(2077,69521425955105635424600263),(2078,1117002668414541833),(2079,123314344702294604793872450),(2080,1013430327178879126),(2081,108202661339699891323461673),(2082,140754602811585),(2083,31435871731111196889522201),(2084,11806488200064071442464),(2085,11806208971389616332832),(2086,31133566403654604560670725),(2087,5903647236803349586055),(2088,169881325158473),(2089,7600914342912917110927),(2090,13134568226422474448969),(2091,1013429776953016372),(2092,1153045214095024321),(2093,194065949990917),(2094,102769025321361848272158745),(2095,102769025321349203754221593),(2096,17614096561584327188257083269163917359),(2097,2150098843603384418181424921780228),(2098,9445746396616225120416),(2099,59377185087517),(2100,115461603296707909207728222),(2101,9187347844051626098845),(2102,9187347844051626074265),(2103,1121502421430075528),(2104,1531279403542552617),(2105,9445777913566272553133),(2106,140204444295321),(2107,1004424226965717044),(2108,69521647153834555683012649),(2109,65287897924442826694787205),(2110,14056905430107952029769),(2111,3984789486885612527633),(2112,9187514500329663529012),(2113,75264229480668697138487348),(2114,75264229264489313458642996),(2115,9187527986383359238196),(2116,2924897),(2117,77378373691270222939275332),(2118,15680475613773018447945),(2121,436900846740152345),(2122,54407417951409786225090612),(2123,1148524019932438580),(2124,633883637795466583818462560413),(2125,2150098842696874520912291057254404),(2126,1153058408234557609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755665 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x243c2ce8c771201 0x241c30a8df88b3b 0x2d4648586ad017a 0x349e3568ea120f1) (w 0x41e65a88e3191be 0x1674481890f1202 0x4347cc88f8a11f 0x21e40da871d0206)) (q (w 0x423c29e8543120a 0x425c44c890f0d9e 0x420a7ccc59d1206 0x1bac35686b718be) (w 0x1674481890f1f32 0x24045b78b2c8b3b 0x3e664838413085e 0x1b14841c6531625))) (q (q (w 0x1e2c4e689b90666 0x173c3008815101a 0x241c20981030c2e 0x23f435685250a52) (w 0x423e11686b91216 0x194c32883471a39 0x273442686c50d92 0x205440688110f16)) (q (w 0x31142f08d1d8d72 0x20344088a31109a 0x240431889071912 0x23f437a8dc30d6e) (w 0x244448786b91216 0x3112848c22d0b3a 0x34764068d1d1462 0x194c18583ff1e09)))) (q (q (q (w 0x24ec50d834b18c2 0x311427e87cf0faa 0xfe484190548697 0x1f543c58c610666) (w 0x251a841c5cf0fb2 0x1e0c4de89b907fe 0x420c5b286a90662 0x107429581030696)) (q (w 0x23f468e86010826 0x240411686b91216 0xfac81f434b8b9e 0x2c941ff83f9134a) (w 0x30a428c88130ffe 0xd2c48185772086 0x240431889070b9e 0x198c37a8dc30d6e))) (q (q (w 0x23f411690910cc2 0x1674488890f1216 0xffe37a8c2e8697 0xd2e487834b1212) (w 0x240a28cc1330a51 0x241c52e87ff9976 0xffc35689011212 0x243c1a588f91b86)) (q (w 0x237a1a5c90f1736 0xd2e487834b02f2 0x371a5cdc6ad121d 0x1a54484864f20fa) (w 0x18ec17e86f50906 0x75c5c288989a3b 0x347432f908b16b6 0xfec481853b10f2))))) (q (q (q (q (w 0x244445c890b017a 0xbf437a834b0b3a 0x2e164878b9b120e 0x240429b80bd1205) (w 0xd2c487890b170a 0x15dc5ad9094970b 0x240452f85371206 0x243c2ce89111172)) (q (w 0x2d6c44c4b9b8696 0x241c30a89091ffa 0x167448888b90d5a 0x1bd417e8b9b170a) (w 0xd6465a4b85921e 0xe0c33687789a3b 0xbac6094ffd9826 0x2d6c0e6903f9892))) (q (q (w 0x2dbc73f88992087 0x240c29d86ad10f2 0x167448888b91e7a 0x237c48786f50696) (w 0x1ffa83ec443170a 0x23e42ce89110aee 0x3b0c83547ffa0fa 0x39fc57e889909a6)) (q (w 0x25a446f88b900ea 0x23e43568b6f170a 0x1ffc221890f20fa 0x1f3c7e884828fff) (w 0x13ec52e8b651212 0x1ffc43c853b1206 0x244448786ad120e 0x2e1446f834b0b3a)))) (q (q (q (w 0x22e481f8b9a8fff 0x297c84a81cd0dea 0x240429b89030aee 0x1674488834b0ffe) (w 0x14f41ec434b921e 0xd2c48290810dee 0x197c6c943d9921e 0x193c26489ef0d26)) (q (w 0x24ec8438b870f9e 0x1ab4483896916ca 0x23e41e688df00ea 0x1ae41ec89010652) (w 0x244428790810dee 0x24147bb88790b3a 0xca627d890f0696 0x243c1a58c8d1209))) (q (q (w 0x114c2888142879b 0x1f643ea87350f6e 0x241c30d84fb16ca 0x3ddc1ecc87900ea) (w 0x76c5038b6f1202 0xf3448183290ade 0x16761a58905121e 0xb3c08683ed1295)) (q (w 0x40641f188f91132 0x237c59882fd13ce 0x21e445c8b6f0b3a 0x15bc0ed8a071eee) (w 0x18941e689030652 0x241448790810dee 0x2ef44f543298696 0xca21e6cd290697)))))) (q (q (q (q (q (w 0x3752194c90f0d5a 0x26a42d943ed89ce 0x1ffe81d8db88b3b 0x2dc24d4c12b102d) (w 0x69a598c06b00c2 0x37625c2c133039a 0x15dc5194b9b8a72 0x25dc21d4bbd89f6)) (q (w 0x2d40d2443b9f52 0x2fba4bbc19b00aa 0x1ae482b85631142 0x210a5f7c32911f6) (w 0x40c0d986c91c6a 0x158c29488991142 0x323635c8f7710f2 0x32347eb84b50a49))) (q (q (w 0x125c83b8bef1206 0x16ec19488fb121e 0x389c1df88f897df 0x270c4828f7710f2) (w 0x323627d85070f9e 0x243c83b85bf140d 0x16fc75088808b7f 0x16f483b86e1191a)) (q (w 0x243c4828bef1222 0x12d625a89c08b7b 0x32362218ea10335 0x36e464685bf1201) (w 0x240c25a8fd71016 0x16ec5f789110b7a 0x243c24b9077120a 0x27fc3548da0896b)))) (q (q (q (w 0x2aac64f832f0d8a 0x1fc43c58a31139a 0x70c2d987fb0fe6 0x1ab447c885b120e) (w 0x10bc484813309ea 0xca447d84b50992 0x1b7432f86e1071a 0x243c83b85290206)) (q (w 0x66a2decdb90826 0x202c6dc85bd196e 0x243a2dec90f20ee 0xb643b545bf9d42) (w 0x11c41ea8d131a1e 0x27fe3d189cd1372 0x28d43fd87f30aea 0x2fbe27d81c30b66))) (q (q (w 0x185452e802d11bd 0x2fbc42d84f51202 0x132448588fd1212 0x153c25a832911f6) (w 0x3a8483b86e1071a 0x2fbe2de8903121e 0x16cc3fd89ff0fe5 0x107c27a885b0386)) (q (w 0x2fbc2df89091102 0x12d4264890b11fa 0xe342a7832911f6 0x16f448190770dc2) (w 0x16f648786ad120e 0x16fe2098f4f1f79 0x297c29d90791205 0x43464f49ff921e))))) (q (q (q (q (w 0x176c36283bf11f2 0x242c27d80bd0a0a 0x18542df844e94bf 0x24045b78cb71212) (w 0x237c52f89030a6e 0x27344dc8afb1186 0x1fd43c587351462 0x7042d987fb0fe6)) (q (w 0x1ab448389ff10f2 0x41dc26486e10b7a 0xca447d890f096a 0xaa41228e8e8b7b) (w 0x197c7cb88f9190a 0x1ae431d82ff0d2a 0x1ab47b145bf9222 0x2bec362864f0b7e))) (q (q (w 0x1fc43fa89cd13de 0x14dc2d984f90fe6 0x11f42d384970992 0x7042de89110d72) (w 0x243c19488fb096a 0x1b5415d90628b7f 0xf5465f8333028a 0x1e8c3c5873513de)) (q (w 0xd7c2d987fb0fe2 0xe545eb801706da 0x4cc09588f90902 0x16fc40585290206) (w 0x132445c890b11fa 0x16f448886b920ee 0xca447d84b50382 0x16fe2bb89b4828b)))) (q (q (q (w 0x69c0d680d320a5 0x26cc1c685bf0206 0x1fc447c89c313de 0x240c2bb85af106a) (w 0x41dc26481c1028a 0x11f419488fb096a 0x34e2de89110aba 0x21e47198bbd1205)) (q (w 0x13242de891101a6 0x159c48784b520ee 0x34e25a85a7092e 0x13243738bbd1221) (w 0x516069890f096a 0x125c0d6c47d0acd 0x38cc51488788acf 0x16be2d987f50206))) (q (q (w 0x381c00f82751ec5 0x72c0d2897701a2 0x1fd457d86830d22 0x14bc2ae84f90ad2) (w 0x16bc294853b10f2 0x1324069868d0b66 0x12d42d385671fae 0x240c487849720ee)) (q (w 0x38cc43c401f828a 0x1aa45be40d18382 0xe547cb832f184e 0x344c5c984f98d72) (w 0x1e2c4e689ef1a1e 0x1fec3f987f10f46 0x34c26488fd0b66 0x10bc48481030a9e))))))) (q (q (q (q (q (q (w 0x14a409988f90a4a 0x23ec068801f0a6e 0x240c2b38fd70652 0x243c25a85a7028a) (w 0x391200fc49720ee 0x167c7eb40d38c7a 0x2dc01141458b32 0x3e5a011c2e903ae)) (q (w 0x13cc0b6449793c2 0x13ce31087b8896b 0x113a2b3cae50dad 0x15e426586d30962) (w 0x16be03b90228ad3 0x113c22b803f0851 0x10a60e58952807f 0x16f62bc84cb0b51))) (q (q (w 0x16fe2e5801f0b8d 0xaa2346c9470a09 0x1ee634b869d0dde 0x26a2405c12d067d) (w 0x228447d48c38262 0x17124a9c1d70396 0xdb41ce497783b2 0x364c1608fa714d2)) (q (w 0x1dcc3ca86b90dae 0x26a602690228f2b 0x16162c2858b1fad 0x294a4f0c0a51aad) (w 0x27fe12286291d66 0x34ca514c0b501b9 0x7942e24a5f8dde 0x2df61ca851e95cb)))) (q (q (q (w 0x1c6c577caef0a0d 0x2e4e3f98a310ff6 0x26f64de89cd1739 0x1036017849f0819) (w 0x240445180f91105 0xd4415082c4893f 0xb162748eb68543 0x68a274c225180d)) (q (w 0x2e760b08341009e 0x1f8a5d9cbb30285 0xb047ad47e38bda 0x3be44d985671f4e) (w 0x3a125dec6b90af6 0x1f44234bef811e 0x14ec3578ed50006 0x3e82423c62d0a86))) (q (q (w 0x3f401b4c078872 0x323668b8b88806f 0x327e4818b891149 0x22ba68bcb89112d) (w 0xb7c7f14d339712 0xae42458a689b43 0x344c1eb83d10d9a 0x11dc2d24d0f9a1e)) (q (w 0x17c5b84db988e6 0x4748274dd59a3e 0x4b47b78c0e9c6b 0xa5c3634e4594d6) (w 0x364a363c36d079e 0x3e6a160c9b30582 0x3d1a73fc1d50a82 0xcca742c39506de))))) (q (q (q (q (w 0x2c9e27d810d164e 0x4112759c1610351 0xa744c94eb78dde 0x10fe02a843e853b) (w 0x38ca3f3c1270fcd 0x76427049938b32 0x38ce0938ea289c3 0x2fba1f6c63307d9)) (q (w 0x18643394bef8c76 0xa8615082ce8ce7 0x2e12091c1231d8d 0xdd464642cf8756) (w 0x11fe322847e970b 0x3ac263fc1cb18fd 0x1be47fb4c8d8506 0x3ac62398edc9d47))) (q (q (w 0x28b23acc6190eb1 0x185c7ac4a2d87f6 0x27fe00389fe9d87 0xa225d8c2df1761) (w 0x9fc83042898506 0x3b1e30c8f4284ff 0x2ed276ac36f20fd 0x4e45d94bb5837e)) (q (w 0x3b7629c81529767 0x2f9a326c0750c99 0x9fc7834be78386 0x1e56698879484ff) (w 0x248a673cce71a1d 0x192632486471cba 0x1712687c2fd04dd 0x39762d3853f1fd2)))) (q (q (q (w 0x390a2c3c6ed0b0d 0x16247f54f07a0ce 0xdb46da4f438ac6 0x35c62ca8d709b6b) (w 0x34aa55bcab71695 0x137c2634f479ba2 0x11c42bd8566898f 0x1b222b3c6bf1046)) (q (w 0x1b1c6a346bf8d76 0x273442887a30d72 0x2cc40a34d479092 0x32c43864f4f9a32) (w 0x1c360a3806b00c2 0xc8a148c2910bc5 0x29c1624cb181f6 0x22ce63388b2858b))) (q (q (w 0x984171801d1821 0xc0c1168f3b161e 0x220a608c2050b9e 0x2a7c6904f598e3a) (w 0x2994602877d12c6 0x96420984af12ca 0x389c28a8225045a 0x13ec4e389c30662)) (q (w 0x50c034899d0606 0x2c1c08689670696 0x145653784af89f6 0x3d6448081af1f99) (w 0x231459e88a31c86 0x373c7134b0789f6 0x27722fac5f50be6 0x1a40a14b3d8e6a)))))) (q (q (q (q (q (w 0xc9c36389749b9f 0x3d6618583090d46 0x240446281db1d45 0x25ac49788e9095e) (w 0x25ac28a88e8895f 0x25b43768f571232 0x3d5e3768f568a2b 0x1bfe2c786ff1899)) (q (w 0xcca626c4f71ae9 0x5ac1ca832f1eb2 0xd1423f4d75864a 0x3d660e48fd4868b) (w 0xc0c1978c79062d 0x3d6e81d852498f3 0x402475e4f638b1e 0x2d9275ec005026e))) (q (q (w 0x213424b4f6f89f6 0xe5440a88110f16 0x213608f8b5e892f 0x41ea6d4c6a51b51) (w 0x126c6c14f9b8116 0x40c4198449b88c2 0x1fa44ef8ae29f43 0x2ebc33947e989f6)) (q (w 0x15f462e49df89f6 0x1a9c5c84baf8af6 0x8148388a930fb2 0x21ae4358a8a9527) (w 0x15825c8c10316bd 0x95a7d3c1630ac6 0x3a3a12bc78b0f46 0x3baa7d4c245122a)))) (q (q (q (w 0xbf46368d0f1e56 0x3bae3348df49a1f 0x100c4e183eb1369 0x13ec7928a8b0eea) (w 0x29921f5c2050606 0x1cd438d814304b2 0x4344da8b4d0fca 0xb8a12cc30309f6)) (q (w 0x1bd46244a8b8806 0x3f362cd86e0969b 0x35ca7e8c4a301b9 0x35ce2cc852f08da) (w 0x38d27a5c42f1e95 0x1a1c69a4e3583a2 0x13f427f8c5c8d0f 0x3bd27eac50d0a0e))) (q (q (w 0x38f277ac1570b1e 0x3b0a71ec1250a72 0x1abc4bc4feb8606 0x26aa7fbca931206) (w 0x33ec47c49ab80ea 0x243c59e89110dce 0x1fcc2d6856f0aee 0x141c0e087d91462)) (q (w 0x51a67dc90309f6 0x27e27b5c1411ed6 0x344c42187a31a7e 0x27e619488fb121e) (w 0xdb43298ec507ad 0x13c472f4ec585b6 0xac4252865c9cbf 0x129637c90588563))))) (q (q (q (q (w 0x3032804c5770581 0x16ca606cfd7087a 0x2fc448150198382 0x3a8435b89090a66) (w 0x243c37986e911f2 0x149420988c0a077 0x240c2c6853316de 0x174c47c822d17e2)) (q (w 0x277a460c90f0886 0x411622185d316de 0x189448486e91181 0x1eca374c90f2076) (w 0x40ee59688c192ba 0x40ec209858f1375 0x174c822890316de 0x31924ddc90f0886))) (q (q (w 0x31146a7503b8a66 0x1d7c5188bfd0402 0x1d430d88511092 0x3e7c3ae82009a9f) (w 0x1b5477c839714d2 0x183c32f82251a9e 0x1ae403a861b0c12 0x242447e890b0826)) (q (w 0x353e328893a8ebb 0x2cb43d98a311895 0x110c2e98b6f0eba 0x1d7635c84fb1a9e) (w 0x15f459689c50a25 0x240c27d875d082a 0x24243128b6f2076 0x23ec37489111376)))) (q (q (q (w 0x110c2e9890f0652 0x197c35c8f968a27 0x104c308860d1222 0x23ec3ee88490a2e) (w 0x110c61146118652 0x43411286111462 0x2dbc1ec46e991f2 0x3a8448888350d5a)) (q (w 0x23ec2218bf11212 0xf66194813911f2 0x143c1ec8cfb1949 0xcba1ecc32911f6) (w 0x1d764e389c313ae 0x23ec44c88a10e0d 0x380a383c8790652 0x21447cb48a1990a))) (q (q (w 0xccc593878b0be2 0xe5408684fb0bea 0x1ba47ba87a48beb 0x8940228c050c22) (w 0x18ec20985810666 0x15f41ca810d09f6 0x17d448488350af6 0x242c05e88f90d72)) (q (w 0x3d822c0c32911f6 0xcbc2b38f970612 0x1e2c7ba884f0d8e 0x1f745928799106e) (w 0x145c3ae8b270fca 0xe542be85f50b02 0x13ec47e86b9106a 0xca447d890b017a)))))))) (q (q (q (q (q (q (q (w 0x23e47bb8879021a 0x159c6b889108acf 0x1d945bf8b708b03 0xc2c18483270d8e) (w 0x8d411985ef0f1a 0x180a11ac9cd1462 0xcc41c686a71cde 0x3b6c19743278666)) (q (w 0x242419382350d46 0x1e2c39a88110b02 0x1f943ee87e10f46 0x13ec37988fd1c4e) (w 0xca447d890b017a 0x23e47bb8879021a 0x329211ac5671222 0x8d46fc85a70832))) (q (q (w 0x242211ac5671222 0x3294483813f0c2a 0x2f411a86ad206a 0x1bcc28785a71216) (w 0xd7c0de8ade817b 0xbe415642358722 0x197c6c38f94855b 0xab434e869b0c9e)) (q (w 0xe4411a885b09ee 0x21e445c834306be 0x23ec35c86f31eee 0x144c5b142358652) (w 0x18947508911046a 0x2f446f8f7710f2 0x1eec39a8786846b 0x132427b8d3910b6)))) (q (q (q (w 0x1864221888110f2 0x227c4f543279212 0x23ec0de834390f2 0x237c43c80750652) (w 0x27821c8cf77017a 0x31fc7778fd705f2 0x144e0ec88b91e86 0x23ec44c81b30685)) (q (w 0x241a1a1c8790652 0x366c82282a91076 0x16544f28593014e 0x216c0ec83270de6) (w 0xca447d89090722 0x237c43c80750686 0x17aa2b3cf77017a 0x131c06c867f1756))) (q (q (w 0x241c0508db30052 0x3f5c52e88170172 0x3bbc21f812f0252 0x3d0c2b385bf0a26) (w 0xe4442d81d90686 0x1bcc19488fb064e 0x237c7bb887900ea 0x8d44848443017a)) (q (w 0x241c05e90848053 0x21e41ec80290c62 0x40cc05e88df1eee 0x2f60e78c548053) (w 0x1bcc2c281cf0b7d 0x36601489030a66 0x16142e1847d0ad5 0xa448185330de6))))) (q (q (q (q (w 0x40ec60640d981b2 0x240c2998fd718a2 0x36606c8a850052 0x240c299903b1ec5) (w 0x2a1406c84730052 0x41040c4856081b3 0x7c82b858520ca 0x14cc37980d909d6)) (q (w 0x24b200fc0291206 0x23423540298c5a 0x23420440d98816 0x3f2c59d88788313) (w 0x1b5c584884f0fee 0xe5446185290ade 0x7c48289110d72 0x14a20ecc32911f6))) (q (q (w 0x7642d082359186 0xc9e461852a83b3 0xd0e54181450a49 0x1ae41c8c56f1639) (w 0x241419488fb072a 0x10264f683d9803e 0x1fc43c589ef09f1 0x180a205c7fb0fe6)) (q (w 0x309c53484970466 0x5fc4a9885b09a2 0xbc01985cf02c6 0x62423589071ab6) (w 0x102c80c84c901b2 0x22641ac836d0af2 0x2b7c4fc8b1d1972 0x40c2048879118e)))) (q (q (q (w 0x23f448588b90a52 0xca447d83950d72 0x2424209801f120a 0x2341a183d9085e) (w 0x622017c1d90c7e 0x34206cc0091a4a 0x36401780d18b32 0xca447d83430856)) (q (w 0x23431f801f120a 0x317c488402f83b2 0x21e2017c02f01b3 0x14a408181211296) (w 0x15bc356802f16de 0x241435c8395163a 0x62619488fb003e 0x21e444c81211305))) (q (q (w 0x6240ecc1c10376 0xca447d801f120a 0xca40ec88fa8313 0x2d2a0ecc01f120a) (w 0x66c35684730cde 0x1b9c0018525087a 0xbc2d0863b1d42 0xe420c4c1891222)) (q (w 0x241419e8529071a 0x36409986b9003e 0x3660c488f903b2 0x309c3b284fd0619) (w 0x3bcc30186510cc6 0x27344078d130d8a 0x1ae436b88491096 0x15bc1c686db1222)))))) (q (q (q (q (q (w 0x3c8c209833d044a 0x38c607812d1016 0x10448488170b9e 0x1ab451589071472) (w 0x242c31f802f11f2 0x36419488fb11fa 0x3c8c25e8e44805f 0x3645358817181e)) (q (w 0x36411a402f805e 0x216a0ecc5a10313 0x7040e188791e1e 0x1ae41ca8b1d035e) (w 0x23ec29181d91222 0x23e400f89050652 0xc9c0c4856f005e 0x484295402f81b2))) (q (q (w 0x1fdc2d681c110f2 0x16844888d7b109e 0xca447d801f120a 0x33fc47c40d98ade) (w 0x178482e40d981b2 0x19542e98f991212 0x1c2440c8145090e 0x27bc57d835f2092)) (q (w 0xa6c3d187351462 0x1fcc3f887f5168e 0x7042d68ba90ff6 0x7c482890b10f2) (w 0xbc46f832911f6 0x244435c80d90ade 0x13f46c241898b42 0x365c1af836d184e)))) (q (q (q (w 0x23f40ecc6b9168e 0x15bc19488fb120a 0x168400f84871222 0xa6e5188e00846b) (w 0x24042d6830d8fe6 0x309a193c01f120a 0x8d40a243438ca2 0x15bc193842f1212)) (q (w 0x2446c4414581b2 0xd640bf42358862 0x1ecc0af80f1174a 0x16c0418453102e) (w 0x26a420988b91b12 0x8d44808b6f0c36 0x216c44c84ef014e 0x3440e181bb1fae))) (q (q (w 0x22e42e98145035e 0x7c482832911f6 0x148c25e802f11be 0x3465b1818901b2) (w 0x198484740d993da 0x24441ca8cd51972 0x1ab435b89070dce 0x23ec0e080d111be)) (q (w 0x7c482802f0652 0x23e20a2c0d910f2 0x242406881450a32 0x18e40688525085e) (w 0x51623981ac81a3 0x253a06cc0d910f1 0x23ec03a81c116de 0x36400f89050652))))) (q (q (q (q (w 0xbc46f80d11202 0x33ec47d402f8d5a 0x7c482802f0652 0xb6c5068f8e81a3) (w 0x294482440d986da 0x240c62f8e308313 0x21e20d6c911005e 0x212211ac0d120ea)) (q (w 0x23ec5268327882e 0x15dc06888790652 0xbc481801f120a 0x240411a8911005f) (w 0x34401781ac81a3 0x3461ca8a90805f 0x14ec4818d271201 0xc9c20d41ad805e))) (q (q (w 0x106408f9003051e 0x3cf43ef88f9082a 0xca447d86b90aee 0x240c00f89051202) (w 0x237a11ac02f0a76 0x8d448881ad16a2 0x2404017853b1206 0x37d432f8d90835b)) (q (w 0x244435c85770c4a 0x21e40e089031d42 0xca447d801f120a 0x18944f79068846b) (w 0x24140e085ad0fe2 0xe4619488fb003e 0x205a1ecc7f31dcd 0x40b440582f31e56)))) (q (q (q (w 0x189445c8133048a 0x102e38684708813 0x214442487351372 0x23f448588f91f2e) (w 0x23ec00f89050382 0x2f5221fc6b90652 0x2b7c428835f0f46 0x133c6788f730daa)) (q (w 0x25a403a8ec50e32 0x10fc603840911be 0xfec3128df50cbe 0x70447e890b0ba6) (w 0x15e435c832911f6 0x241443c83910ae6 0x3bcc7b94497803e 0x1ae44248d47139a))) (q (q (w 0x2f9c42d44bd903a 0x1c1c147836d0852 0x3d7c36a8d611ee6 0x242c45c8cf1097a) (w 0x24142b786b911fa 0xca447d88df003e 0x35cc57d8da68853 0xfdc7738fd70fea)) (q (w 0x7c4828487099e 0x12f47cb88f889f3 0x1d427c8cf10852 0x70447e890b11be) (w 0xe4435c832911f6 0x381c32f862310f2 0x241c279801f120a 0x3b9c7a74429892e))))))) (q (q (q (q (q (q (w 0x1e2c39a87f7197e 0xe547cb8851109e 0x70447e890b11f2 0x241435c832911f6) (w 0x102421444bd803e 0x381c32f84bd180e 0x21e41c8801f120a 0x244424b89070c46)) (q (w 0x8d675082351202 0xaec39987a1162d 0x23f447c843f0e1a 0x23ec00f89050382) (w 0x6b411a42bb8652 0x19e40cd82a4846b 0x11b435a86b3184a 0x4cc19e8ff50776))) (q (q (w 0x26e41ec42a58d9e 0x3d44396870c8723 0x11c415282bb11f2 0x7642b785790ae6) (w 0x22e45b785470722 0x240401788fd1216 0x24140d688790382 0x241c19488fb003e)) (q (w 0x1fca0ecc2351212 0x2002152d01912ba 0x253a15dc63b05fe 0x216c15d88df00ea) (w 0x1b9c15284c909a6 0x7040ec891116de 0x7c48281ad10f2 0x2404483832911f6)))) (q (q (q (w 0x34b20d6c2351212 0x1ab40d641d9959e 0x150c67d8878835b 0x7c482832911f6) (w 0x7e01781ad0a6e 0x106a017c0a51071 0x3dc7f041ad9f1e 0xdbc67385b2846b)) (q (w 0x16a424586c4854b 0xc0427a8cda8577 0x7e00f890e8653 0xa921ecceb70875) (w 0x10260dd80b10ae2 0x94a152c1bb0549 0x1ac22b441b8096 0x10ee0848f128853))) (q (q (w 0x278a21fc42f1d71 0x3f0c1f144978982 0x7a25ec6f507be 0x164480844c19196) (w 0x144e5d1801e89f3 0x148e27886271e8d 0x246c2b3c71b137d 0x161667c8d028b03)) (q (w 0x72c0d4817b1b35 0xafc23f417b816e 0x1c6c12b8b0e8b23 0x164e1d78c1284af) (w 0x3e122d4c30b2135 0x1a8458645bf9f12 0x1fcc51883750a0e 0xa1c4b645c38b66))))) (q (q (q (q (w 0x17d62b786e08bdf 0x17d44da81031929 0x7c74585ef075a 0x2a7c4e188410d5e) (w 0x41b445185070f9e 0x150c37a84fb118a 0x40fc5ad4603951a 0x390c45181df0c23)) (q (w 0x1bd454684fb118a 0x1abc00f83030a86 0x188c30189188c47 0x12e460846038a86) (w 0x2c62311c25f05aa 0xd641ee838d2072 0x8b412f82d51822 0xffc4b28a6f11d2))) (q (q (w 0x18c44b1863b0c26 0xb8a359c6f50d6e 0xdd47f5831b0efe 0x250c18182051146) (w 0x1acc2f7868114de 0x23a44b1884d1232 0x1adc4b2863b0c62 0x180c46286f507fe)) (q (w 0x180e03f8de68bdf 0x7a143c2870bdd 0x2a2c76145ef8d5e 0x340a340c3031e4a) (w 0x43463c46b380de 0x41bc16490148d6b 0xd44150845f158e 0x27dc51583e307ca)))) (q (q (q (w 0x1b6e31c86f505fa 0x246a374c6b91615 0x1ba42bb8c9f0606 0x25ea374c30f0756) (w 0xe341d98cc7144e 0x13244fd83830dd2 0xf8c1f283590542 0x370c29b86f50c72)) (q (w 0xe9467283de8dd3 0x1ba637a86e91ada 0x1c6c35a8e951175 0x23244f587d90f16) (w 0x1bd46e185370dd2 0xcc47d2839e8dd3 0x43479a83731cea 0x1e2c27d8303137e))) (q (q (w 0x27ac3e787d90e36 0x1c1e1168fa0873f 0xa5c80e83470d65 0x40c460882610c86) (w 0x185c50c825f1e76 0xd1e1168303040a 0x1ace49486811321 0x1eee1d986f51989)) (q (w 0xf92374c6e90bdd 0x1f8637a82fd19ca 0x100474f85791625 0x1ae436a8d9309fa) (w 0x25b432f85070a1a 0x37d44f78a9f1086 0x1df438d8ea11dc6 0x1a0453289650eea)))))) (q (q (q (q (q (w 0x1fd610289671282 0x246459c8b851145 0x258c3f088e90fea 0x1f8646286f50d5a) (w 0x3b4a3fac3ab1c05 0x3462400cab1172a 0x1ba43f0480f9866 0x2b2c74f46e98bde)) (q (w 0x1c6c7ec47e19f66 0x27ac41887d91e16 0x122c32a48118606 0x204440d8a331732) (w 0x64435c85770fc2 0x1d3a408c30309f6 0x220a40bc2870dd2 0x3a84445481b9b86))) (q (q (w 0x224c36d88770d02 0x20e61c58e02903b 0x2ce460b8cbd075a 0x207443d483b8dea) (w 0x21d418788931076 0x363c381481d8db6 0x2ca42138eb50962 0xfac11587af0d02)) (q (w 0x15dc35c84fb0606 0x305c1ac8b6c8457 0x221440e822b10f6 0x205c102881b0a6e) (w 0x21d444186db10ee 0x1bd42f782870dd2 0x220c5028dc287d7 0x37240268c2a884f)))) (q (q (q (w 0x25ea374c4f11576 0x1ba475088f704b2 0x1ab424d8a070ade 0x1ebe31c84f10b9a) (w 0x163447b86b31331 0x1ab424d87af085e 0xc942788a070b9a 0x1a044be46b38c72)) (q (w 0x23b475086ad12fe 0x1b6c37a86b3130e 0x25bc3df82588d67 0x14f429b898711da) (w 0x2c1a12cc6db0d66 0x14cc4af8515021a 0x23a228ac96d0dea 0x25944b18681136e))) (q (q (w 0x25b428a8ea10d5a 0xc0c213825912c2 0x96614385ef07d6 0x37b41d68ea11071) (w 0x25b448c8b39182e 0x20ea28ac6f5118a 0x1ace36d83ad1f5a 0x17342c686e90935)) (q (w 0x13c450385230d5a 0x1acc48e88bb1946 0x261a359c6390dea 0x96428a86b3150a) (w 0x9661f585ef061e 0x13ec4538edf1efd 0x23b4102896f1672 0x2a144be8537119a))))) (q (q (q (q (w 0x18e437a86ad0ada 0x2a1448e45158db6 0x1ace2f783eb0a2a 0x25f41a38e2f12fd) (w 0x1ba647683c50d5a 0x8b419890310e25 0x1ebe08688ed0606 0x13ec20985f91e49)) (q (w 0x1ab4219897d1afe 0x1ba44b787af12fe 0x10ce47683030c72 0x1d0c3fe80e30e01) (w 0xc0427a832919b2 0x50c0378869038e 0x229c6e789dd133a 0x43427d8e430696))) (q (q (w 0x23b4219853712de 0x5ac3598303150a 0x109c1e286db0a2a 0x96414385ef07d6) (w 0x390c30888a2838f 0x1bd4299895f09f6 0x12ba1a5c303118a 0x71c4b0834b136e)) (q (w 0x17bc14383eb084e 0x6c44514433878a 0x21945808c59027a 0x292427b8e230206) (w 0x1df439985fd0dfe 0x1ab462989631e4a 0x26dc474843312be 0x109c37a83030696)))) (q (q (q (w 0x71c4b082870bde 0xffc3fa413d87d6 0xc3c60b838b136e 0xd2e37a88c51672) (w 0x109e47482051efd 0x4fc34e8a8f0d29 0x1c6c21382fd0c76 0x141c61e87d90c9e)) (q (w 0xd2c299895f09f6 0x258c451838b0d72 0x24643568b39182e 0x71c4628961027a) (w 0x1bd41f582590d9e 0x298a09ec5ef061e 0x26fc48c81db1976 0x71e37a863b06ea))) (q (q (w 0x257c74587bb12d9 0x1ccc38d884313ba 0x362c34a42598efa 0x1a84365864f0bb6) (w 0x343c2868507044a 0x96448c8fa912ca 0x2aac54f884306ea 0x71c3ba877d0e36)) (q (w 0xbf418781af0ba6 0x1f6c37a863b0d6e 0x71c0e688a2838f 0x28c45ae8f24838f) (w 0x1cb44b18259950e 0x25844328c3f0d5a 0x2e1445181e703c6 0xa1c09e81c711d2))))))))) (q (q (q (q (q (q (q (q (w 0x30fc0eb885c838f 0xe7c4f587d90e6a 0x734452434b878a 0x73474588a487d7) (w 0x109c750897a884f 0x1c6c340884312e6 0x3c244b883030632 0x396c53d44279236)) (q (w 0x6bc21384fb0696 0x71c63b86ad027a 0xc0c0e68d168697 0xd2e09e834b11c2) (w 0x6bc27d8b9114f5 0x1cb43548a40884f 0x2e44219c14114f6 0x14dc0d784271e12))) (q (q (w 0x71c31c834b0ada 0x1c721a5c6ad027a 0x109e0d7896f1cb6 0x3a2c4218cb50b01) (w 0x109e0d78375084e 0x12be1e2839f1fa5 0x2a9428ac5771f81 0x6bc21383eb095e)) (q (w 0x1a7480f869487d7 0x19f4562865c884f 0x272257c4e708be 0x12bc34d82a908e6) (w 0x1b3c37a8a2b084e 0x1ab418782fd191a 0x17441f589150c72 0x1bd4515909d05fa)))) (q (q (q (w 0x204111906e813b 0x27409e43eb8006 0x39f204ec1c70696 0xaa4239865d055e) (w 0x3ea421384af0d36 0x277449486ad191a 0x25ec4f587d90e6a 0x18e451582fd061e)) (q (w 0xcf2154c6f5213a 0x94c1d68d07031e 0x1274232418f8102 0x20fc32e83eb1b92) (w 0xb340c7906f0556 0xbf425790050d36 0x28ac84e863913ee 0x63e75086ad0dea))) (q (q (w 0xe9c1118fcd1a49 0xabc1538d52855f 0x63c34e845f20de 0x274154818f8d5a) (w 0xd2c17e89f71456 0x4f40d781c70c72 0x63a04ec30f0dea 0xbf431c8875061e)) (q (w 0x2c720c7c6f51456 0x15dc35c8cb502e6 0x221c442818f1126 0x6bc2e882fd213a) (w 0x2f2c43d41738dea 0x3a84444888b0d02 0x221428a88930d5a 0x1bd46e18537140a))))) (q (q (q (q (w 0x220c0b988771106 0x4f40d78287013a 0x1c1a09ec5ef013b 0x16247d341738606) (w 0x71e24787a8831f 0x39a2154cc9920b9 0x68a157c0f30236 0x382a166c1a70986)) (q (w 0x10bc6c0434b8b1a 0x1bc76943a78c4e 0x109e17b907287d7 0x117e2e5855b0b99) (w 0xce224ec6331c31 0x1182257c04b0092 0x4d409683f107e6 0x303c8208d5a87e3))) (q (q (w 0xf6a261c531025a 0xeac08f900305ee 0xe763c8839c8ab7 0x122c26a87bd0ca9) (w 0x87610e8cb08adb 0x6aa1cec7150739 0x2fcc3f9458180aa 0x3c1c44b45898b5a)) (q (w 0x12fe25f8efa8b97 0x174661e8c211135 0x1daa0f8cf1503e1 0x318454e45f986da) (w 0x1956549892e8bfb 0x31847c04695926a 0x1ace3be8a9f0ef6 0x14ba365ca2d1091)))) (q (q (q (w 0x22a236dc4350b3e 0x7a374c8a31526 0x2a4c09e40218042 0x1ab44be8b8d1266) (w 0x4cc4ff90068e0f 0x1cb47a9886910fe 0x1c76466888716ce 0x223c38e862f12c1)) (q (w 0xda412286251016 0x6f462082dc8e3b 0x1ae44c08949110e 0x34a16ec4fb06d2) (w 0x28046a080290d06 0xb7474d90211c12 0x2584720885710d2 0x261c122830f0c4a))) (q (q (w 0x2ae4081896f1d42 0x2474356897d0e3a 0xa638388ed119a 0x2ae40148443018d) (w 0x23b4356897d0e3a 0x3ea2014c91d0e0e 0xa449983ff05fa 0x2474312870711da)) (q (w 0x137c5a540298bde 0x1824069cefb08e6 0x319437986250d5a 0x11ce5e386e885bb) (w 0x3bbc2b280ab1c3d 0x1c1e0c781cf0012 0x2a1400f86b908e5 0x50c52588848e3b)))))) (q (q (q (q (q (w 0x20dc39a89c313de 0x36c6df8b011086 0x15bc0cf864f0cfe 0x13ac7778565094e) (w 0x240158033004a 0x63c0e787070d2a 0x197c335871d2026 0x3194542853305ba)) (q (w 0x1c08186ad18ce 0x1abc00f86b90006 0x2a4c4af40338de6 0x12fc06940db92e2) (w 0x158c00440d38de6 0x36a4599419f8aca 0x2a7418e8c610efa 0x1ada253c20506ea))) (q (q (w 0x1ab40198d7f01a6 0x95400186250de6 0x1a7418088e28067 0x172c44b864f0366) (w 0x13dc2b785c9033e 0x5045d989b5035e 0x1f643e787351386 0x23a44758f6f09f6)) (q (w 0x19ac09f88ef10ee 0x319454282dd0a66 0x1ab4357801f18ce 0xc08186250de6) (w 0x38b409b42dd8066 0xcc16e88e11566 0x142c002c003000a 0x31945428e8e8067)))) (q (q (q (w 0x189475088f7048a 0x25b2019c033000a 0x264454281379526 0x1abc00f80331d42) (w 0xb4a002c6ad000a 0xce28580051d42 0x34a169c5bb1805 0x13ac16940d380aa)) (q (w 0x1abc5c6801e85a7 0xb4a25fc91305bb 0x1fac2b7869d032a 0x19ac418864f07c6) (w 0x183c61e82fd048e 0x34c44d88e10c12 0x7c63286111526 0x12fc09e86af03b6))) (q (q (w 0x40c48d84fb0d72 0x1bcc45d8033000a 0x1ab448f80290c4a 0xb4e09587ea8067) (w 0x189400280331d32 0x1a5447140338052 0x1f0c55487968a17 0x2a143fc81291bfa)) (q (w 0x31c30782250496 0x319454280d30a66 0xcc357801f18ce 0xa431286ad000a) (w 0xce5c6850a800b 0x2a140028ab916be 0x1ab401486af003e 0x34e76f831c818f))))) (q (q (q (q (w 0x31c221813d097d 0xda474e81f08497 0x7c491816b1226 0x6c442e41f18d72) (w 0x3ff4150889b09ee 0x22ec0d783e307ca 0x1584708889a8b97 0x16dc1448fbb1842)) (q (w 0x22ec26f84eb0b76 0x193c2e8428985fa 0x22ec34d869d0cda 0x170425c82888ac3) (w 0x7c417e85cb0ac2 0x1cd438d874113de 0x3dbc3ec87cf0f46 0x38b448d86b909f6))) (q (q (w 0x2a4c4708c6513fa 0x1ab448f85ed003e 0x1bcc063824b1232 0x7c635780290c4a) (w 0x8141fd861b10d5 0x15947d7428989f6 0x302c8208fbb09d6 0x129c144889b1236)) (q (w 0x7c125891916f6 0x2acc2a086af11c2 0x31c48f81f110f6 0x1ab401486f3000a) (w 0x1a4c32f8ecc800b 0x24ec3e7864f13de 0x1ae41fd84fb0a0a 0x21ec54980208053)))) (q (q (q (w 0x31e48f891b0a76 0x15dc01484c9183d 0x189461780c709f6 0xa600286ad123e) (w 0x31e27d8577183d 0x8141b486b30629 0x186c35486af003e 0xda42f741f1923e)) (q (w 0x2a7c42086c90497 0x1bd448981f10a0a 0x247c1fd86b90052 0xa62f689fd0d5a) (w 0x2d4a0f8ca450a19 0x3a2c364889b06b2 0xfec2868a9f1082 0x1abc4fe801f0d72))) (q (q (w 0x247c45d85ed0dea 0x12fc01488e10d5a 0x136c2738fba8053 0x14ac02482d28513) (w 0x16641448b1f074e 0x246448d8537085e 0x14dc21785250052 0xb4e01489191236)) (q (w 0x27bc4208f890359 0x14143e78a9f1386 0x6b62bb86b909f6 0x247c2f6846107ea) (w 0x32dc49482890d5a 0x246409e891305a6 0xe9e31280050052 0x244c1d384130fbd))))))) (q (q (q (q (q (q (w 0xb4c65b8929027a 0x11e21d3c029000a 0x100c6cb81070216 0x1f7c0d681c1142a) (w 0x24642a1887b09f6 0x11e62bb813d1226 0x1fc44e189ef0b7d 0x10046c184c90e06)) (q (w 0x13ec3ef81ad0826 0x15dc48c891f1246 0xe9c2a78477035b 0x17b465b892908f2) (w 0x244c356891f0c4a 0xb4c0028029027a 0x3a8475885a4874f 0x12e600285a70d5a))) (q (q (w 0x12e423c8eeb1251 0x247c31285ed0512 0x1401489190d5a 0xa261d382d30a1e) (w 0x17b423c859b1251 0x1401486ad123e 0xe9e14483a705a6 0xe9c75081ad1251)) (q (w 0xb4c144854f08ee 0x17b4014813d1226 0xa600286250d5a 0x2abc6eb8ebd0445) (w 0x154217845d05e6 0x183c7d48e8f1572 0x1ab412286b7108e 0x15631280290d5e)))) (q (q (q (w 0x2e3449f8f1b1261 0xda45f98848835b 0x6b2144c2051d9e 0x169c5318443027a) (w 0x197c75086af003e 0xb4e31280051bea 0x24bc4b682891519 0x3b3a144c8e912c6)) (q (w 0x24c430d82050d96 0x2e3449f88e3126a 0xb4c2a1884d0512 0x1abc00f86ad0d6e) (w 0x197c75080550052 0xa2631280051bea 0x1adc29b8cbb0065 0xa4357801f0d5a))) (q (q (w 0xce14480550c4a 0x6b4519831108a9 0x15dc367850f09f6 0x19ac21a860c80ab) (w 0x1ab428585ee8513 0x95422180330dea 0x4fe09f802885a7 0x301c3428f2b07e5)) (q (w 0x143128df5146e 0x4fc014880b0066 0x110c16988e317ca 0x4fe01986f5117e) (w 0x1f146c086831be9 0x14dc2178c0f0082 0x1bd401480050c4a 0x120c00240298066))))) (q (q (q (q (w 0xb4e0d685ee8083 0xa437380410cbe 0xcc37a813f125e 0xd143644005800a) (w 0x21044d98ecf0582 0x194c3e78a9f13de 0x13ec265893b16ca 0xa635c8577018e)) (q (w 0x2b7a019cb8d0041 0x1abc5c74041960a 0x17bc5c68004818f 0x4fe1f88a42800b) (w 0x224c188cb8d073d 0x14f42a189870bde 0x79c35a4345800a 0x26fc1b4893f0dee))) (q (q (w 0x3e7c45887890efa 0xc0c2a088931dca 0x3bc0dc8e10873f 0x52c04787cb10de) (w 0x7f483781490112 0x2cd445883750636 0xe9e00f88dd05fa 0xda468d85dd0629)) (q (w 0x21041d3893f005a 0x1f6454f871b0e82 0x2644120824716ca 0x13ec4cf86ad108e) (w 0x7c1cf89870606 0xb6002834512da 0xb418acb8d0f69 0x1abc00f839f0a8e)))) (q (q (q (w 0xb64bd8005068a 0xc5631683150d6d 0x24fa168c6f705a1 0x390c4584345971a) (w 0xb418a801e873f 0xc0c52a402d8d5e 0x7c4bd8fab000a 0xb601688f70d5e)) (q (w 0xb4206ac13701a9 0x7d41f241378a66 0xc5c0fe835904ee 0x1f6439a871b14ca) (w 0x264429d88931c02 0x1bd417e86ad07fe 0x18b40028303005a 0x25b406a88f7068a))) (q (q (w 0x1df454f850c805b 0xb42f740d5937e 0x110c04e8344805b 0xb601686af003e) (w 0x1dca04ec4430279 0xb9413741f5890e 0x381c3bc42d18482 0xc5631282830cda)) (q (w 0x26fa18bcea10059 0xadc105434586d2 0x168470d420b879e 0x182c32f8f96856f) (w 0x2b5c41b822513de 0x2b821d3c6b9165e 0x320c76743f1844a 0x115629d83fe87e7)))))) (q (q (q (q (q (w 0x3a840168f3d0279 0x3a2a22ec005110a 0x229423cc3fb16d2 0x7c18a8b3512e2) (w 0x1abc37a82fd0d5a 0x4f4750802d1e7a 0x18b44fb800508ba 0x221471c896e862b)) (q (w 0x2e1c2ea831a88bb 0x1f3c02d871b1436 0xa9c28382770fb2 0xd441ac84c9051a) (w 0x114418182410542 0x7c4238abf07ca 0xffc37a82fd0d5a 0x18b44fb81d30d5e))) (q (q (w 0x4f435c800509f6 0x286c2ec831a8543 0x30f43ec87cf0e36 0x13ec4388f6f06ea) (w 0x3ff41f244b9803e 0x114418184b903ce 0x1abc17e86ad003e 0x4f415088870dee)) (q (w 0x1ae4002862d13ee 0x18b418a845d005a 0xe9c01642a19d42 0x319c43e83691ae2) (w 0x1abc00f83030c5a 0xe9a18ac2a1000a 0x18b4228c30306d2 0x17bc750802d000a)))) (q (q (q (w 0xa8418a89330973 0xda41d38316862b 0x7c181862d1262 0x24ba1d3c0050d5e) (w 0x3ae4307878b0c96 0x2ca4767841310a2 0x3a84341802d1e7a 0x1adc00f865f074e)) (q (w 0x18b400286af1bea 0xc5a1d3c3150542 0x12fe002836913e2 0x17ba26dcf3d062d) (w 0x158618a84bf897e 0x142b084db125d 0xc541d385430542 0x70c5eb8316874f))) (q (q (w 0xb22b0c369000a 0x147508bef07e2 0x24c400f856110ce 0xc5415083a70d5e) (w 0xc9e19382a2874f 0x221415084bf10f9 0x21f2150c315074e 0x170a18ac4b907fe)) (q (w 0x75c438885309a6 0x31c443a81af16b6 0xb432f83fb0d72 0x3a8400f84831112) (w 0x1abc37a82fd0d5a 0x221c18a85371106 0x12e4150887d026e 0x1b544ae8848862b))))) (q (q (q (q (w 0x8840d143a7871a 0x54c04787c501d6 0x197c1d3815718c6 0x15bc6cb81af0242) (w 0x197c1fd81210a52 0x10fc49740eb8d72 0x1a0c49a802d01d6 0x1adc35683ff1d42)) (q (w 0xc5429d8df50742 0x3ae25c862d0542 0x12e4110cc671265 0x14ec1ff831501d6) (w 0x221a075c2a1062a 0xa861ff853b0a66 0x1f5c0e98611114d 0x233435786f5003e))) (q (q (w 0x3ac44384fb11da 0x1c4c50282a112de 0xc5663282a187fe 0x21dc3578a93003d) (w 0xc54502854101d6 0x28c47ea43158542 0x1ab46338888874f 0x21f2150c2a1062a)) (q (w 0x243218ac2a10496 0x14cc502888509f6 0x319418b86b9110e 0x1ab44448887062a) (w 0xcbc2d48332862b 0x8821f8c32502d6 0x3a84002802d072a 0x3b62110c2a1062a)))) (q (q (q (w 0x1abc00f825784ae 0x1407588ed0442 0x3a8401682a11266 0x88615089330496) (w 0x1d82125c36904ad 0x12cc23f8af30aaa 0xc54633822084af 0x18947a586548443)) (q (w 0x2a4c11583168543 0x238c11082a11262 0x24d4277800501d6 0x1eca150c5ef0d5a) (w 0x186c18acc31145a 0xffe2e9892f1656 0x110c717822b1261 0x814750802d07fe))) (q (q (w 0xa8442f8005064a 0x289411080eb11c6 0x3ffc65b42a18bde 0x24bc0028f3d005a) (w 0xffe49882a10442 0xb400f822b1021 0xffc2218ea10d5e 0x238c11080051262)) (q (w 0x264c668422b81d6 0xa841158df50cd6 0x33aa115c2210c4a 0x2a4c4b842a18242) (w 0xffe357801f0d5a 0x10fe22a80eb11d6 0x10fc11084db0009 0x8ae115813d0456)))))))) (q (q (q (q (q (q (w 0x222221fceeb0059 0x21dc35684559526 0x8ac07586af003e 0x8ae115887d027a) (w 0xb41ca824b0bdd 0x7442d7447f9d42 0x12e61ca824a8907 0x3ac002847f11dd)) (q (w 0x32da23fc6ad0456 0x12dc6b244bf8b36 0x12fc33484990d36 0xb416a86e7196e) (w 0x23ac23f824b147a 0x14181862501d6 0x10fa25bc22b06d2 0x8ac1108005072a))) (q (q (w 0x12dc2f7443f8c4a 0x1e8c10544b7887e 0x2b84125885111e2 0xda4192816b0546) (w 0x3ac00285ed062e 0x12dc23f822b0442 0x32a2105c5ef087e 0x37423a819901e2)) (q (w 0x13bc05385290906 0x264c0908fdd046a 0x216444b82890a76 0x2b84125822510ee) (w 0x189410583c5131a 0xf440e181af1522 0xda411083cf05aa 0x8ac21f86af003e)))) (q (q (q (w 0x95a110c00501d6 0x1b541b28487057e 0x27bc5438fdd1366 0x1e643cd82891326) (w 0x88411288f110ee 0xb435c8ae10496 0x7c18183691d42 0xc940b585ed0d5e)) (q (w 0x82c115800501d6 0x2dca105c43f0c4a 0x3ac357801f0496 0x82c21f822b000a) (w 0x6ec54a40eb862e 0x2dc1e081a88417 0x245c1be8bc88353 0x88607a815f0352))) (q (q (w 0x6a40bf80a5122d 0x92e6a589748457 0x1cac3c58dcf1ae9 0x1d743f28799106e) (w 0x13ec1ca810d1c4e 0xa266e783f084af 0x92a151c5a30db9 0x2292125cbfd06be)) (q (w 0x25c21b2c93106de 0x13b457243c19fee 0x11fe259857e887f 0x32fc5e98d1f1e09) (w 0x1e2c39a8d3f2092 0xe54192816b0f46 0x141ca83168907 0x24cc29989308967))))) (q (q (q (q (w 0x177c68c85ac896f 0x113463087f31662 0x1f545188105099e 0x38044a5894f152a) (w 0x11361fd832502d6 0xaa225fc6b9118d 0x4f449844db836a 0x155654988ec89db)) (q (w 0x15863c487330285 0x15fe18183951685 0x30cc19889c915c5 0xc940b5876512ea) (w 0x15544b045a38606 0x2e34499455592fa 0x320c75082d28b5f 0x360a2dbc5af05a7))) (q (q (w 0x1adc31586c30d06 0x17ba2ddc62b0d5a 0x3dc22dbc62b0b6e 0x50c79282bd007a) (w 0x1e2c39a871b13d2 0x2f141b983610fca 0x43427d8ebb0a2e 0xc0c4b7898112fa)) (q (w 0x104c21783110b7f 0x1407585ef0d5a 0x2e3427645c18bda 0x16ec21785c10b87) (w 0x11d22ddc4430bde 0x21cc0fd808d0256 0x215c2db862f1486 0x16ec35685ef061e)))) (q (q (q (w 0x16bc2f741fb813a 0x16ee221813d0b6f 0x16ec04e8e2f05a5 0x18ac002832503f6) (w 0x3eac532409d98ca 0x25bc01984ec83f7 0x14f4075800503f6 0x174c221809d0a6e)) (q (w 0x145a019c5ef040a 0x434112862b18d6 0x3dc20fdc00501d6 0xc644df820906c2) (w 0x1e2c38d8f35057a 0xc0c2f681fb0fca 0x1407580330bde 0x213c1f983168067))) (q (q (w 0x17b42df8e27164a 0x14dc29e862b01d6 0x142e985ef013a 0xcc32487dc85a7) (w 0xc94169804503f6 0xce2f7830f000a 0x110c04e85370b85 0x3c5c3c140458bde)) (q (w 0x11408680330662 0x3ac00285ef0606 0xcc27d80448067 0x1418887128067) (w 0x17bc04e853d01d6 0x2b32019c0450066 0x640008739069a 0x5dc0b881050212)))))) (w 0x1ccc39f81470282 0x5ac55883750efa 0x17bc0028303064a 0x22c0eb036a))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979735667294212),(2,16711999542),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(15,1474612),(16,8412152194057900466201),(17,62871669760841434258440337),(20,4685932417416065376329),(22,139654688727166),(23,7674624745370176069774),(25,16711999689),(27,59244043621148172366184581),(31,6653437518339196800118881595760708),(32,7932924180250266927136),(34,136904700600349),(35,4401753353801517744990785513848969),(39,113260906021007),(40,999908529421893767),(42,77379812609347422366916661),(44,7305658333200229924999),(46,10330320810210796642311),(47,10330568516987066195975),(50,1261025489527644165),(84,56825896815999337094086789),(87,544755279439118145865691381904),(88,1585320401457127453),(89,999887088273317903),(93,837764099563708551),(94,9445746394416664912029),(95,932349588282925222),(99,136902083936296),(104,96718751479049958212427805),(105,45084003704868),(106,37387422326837),(108,4501460453284643151904),(109,8412679177888747397161),(115,24483625863555102978187268),(116,136354543165644),(117,16711999512),(118,1116985626589282441),(127,9150485837117039239190),(137,10939588632),(138,25994340335139282386731012),(145,7969961814378463568007),(155,9187519003930767401129),(158,16711688264),(159,4706091021635264680043671928979588),(162,15034196175),(179,8191345273908451582099),(180,999920078253678749),(181,1491011),(182,9445881507353825247377),(185,3800484172986658922518),(188,136903694753961),(189,67103057689934427164221585),(190,140204377366732),(192,8301958157414907936913),(196,14130777953351474946080),(197,3210102799732725489689),(199,15101288605),(200,548888),(201,68007870329103000978653317),(203,14314894102872073764880),(205,1035942826683719814),(207,1013431426018943109),(212,9408839372927153684625),(214,9371909865325208543285),(227,4021840607618468773892),(236,14056905430107952029764),(245,8302034753246343667857),(248,3448900),(249,77380624464302782478155950),(250,14942785995908504469570),(251,1148541614467260561),(256,89464348029149190027550728),(261,436893148883984413),(262,10773132750418941878276),(263,10773348923201055662084),(270,846776247359053957),(271,810742502202318980),(272,631416522096983577911708770449),(273,1026919682631049348),(277,42373645526096368761749253812720402577),(279,108202698242201285109817351),(282,65287897924442826694860933),(283,77380661164101506740494489),(284,10847144907794660253702),(285,2150158273491089243907087965470759),(292,38387896201692564689485856),(293,221503179748896552821810667200773028790842199589986322),(294,819750800968704134),(295,1035923583082487942),(296,1035927981128999046),(297,1035927981531652230),(299,314468809722755134034704408601),(300,229254952820777),(301,22817759300),(303,38387195256937462955900969),(307,14093884496541143916583),(308,463926292795432982),(319,17614096561584327188257083269163991089),(320,38085074311363111413989420),(323,136902150922312),(324,6288240255592839508152576035201046),(325,1148518521837502626),(326,102266259734690),(328,107598382910851810972803117),(332,7221260807318735326679160785797124),(333,27985223753),(334,1207024624592855044),(336,972895730905170073),(337,140754603065551),(338,7708187255892936311700969948192797),(340,871612556682229075378530680857),(342,102266460979345),(343,7933005274737353629843),(344,15906668685),(347,1148536666665009284),(349,14021110830164813267021),(352,210015244501039),(354,7564070381717485133959),(358,932349587209011350),(359,8191322748762079862938),(360,8560329687829772050596),(366,2039873),(369,93393320049403090404974596),(386,169328817692725),(387,3209972179399069605907),(390,23690256457),(392,436896996302168089),(393,18135842874291025558609932),(394,257522057127301517024277331985),(395,16711999614),(399,136349710737540),(400,614085362469514625425823998102),(403,572010484829003831),(404,905329638712156295),(411,69824827367453),(417,2576140875299512566953202514608172),(418,169329153204277),(419,314467903544872230031234244633),(421,77380661308241984993198242),(423,454903696686522376),(427,140754602614879),(429,4401748402645823513273701432918152),(434,963875883843239997),(435,11363649248705133223965),(445,9445759892563914096656),(446,851279847053607069),(451,436894248193957910),(452,1148522921024938140),(453,103915929854108),(456,454916893846347808),(462,32038895686787773938122796),(463,9371648620261057929266),(464,1044962121572753543),(465,869299743725289634),(467,1878059323964858374),(468,586815014419263926450411569160),(475,262474421489161483201370275844),(476,140200551743650),(478,2109625644049759195789689912344598),(480,1026938368556605481),(481,628940642424331266672850813070),(483,2398355985746635202582),(484,3449113),(486,391853303446970393),(492,9408879935014238224577),(499,348491517900018685580860841230456612692120),(501,1261030437598470161),(502,1153047412447191216),(503,1387164214124494853),(504,767554863178799545422083964932),(508,13134550210374361784393),(511,1121513960731385897),(514,30225949719762040749342724),(516,7708187255892936298190171066081309),(517,46525130010742826557783018533422366745),(518,13423386765),(519,8301850071023783952520),(520,125358017388676),(523,3416151),(525,1035927981531652233),(528,108202698242201285713911815),(530,7261909808262209505806627541467208),(531,9445777913566272692397),(532,99135754491495030840303621),(537,238710573607624726),(539,8191327264457945718919),(541,1261048031529345031),(542,1035941177416278150),(543,68010268698602297154052241),(544,1035945575865442438),(547,1531268958182236169),(548,1585320400047841297),(550,38387121451956665346949145),(552,8560329651538505424949),(554,8412399884890647371800),(556,1441256895997812796),(557,71637415128356456089854150),(558,75264192524137296929931288),(559,9445746396066469249184),(563,574473699433001609407595872390),(566,122060220711095),(568,15053020595190753755202),(569,8412616103307124318249),(570,923326993851793540),(572,572012682912636957),(573,932334193106534532),(575,274854728797776962301364633666),(576,986377388634980484),(577,8782597827190084324398411068735513),(578,123709488177287),(587,126457260597391),(588,1153052362061488304),(589,70126110248360382553465030),(590,9445795941160532385968),(591,7379368705414207340568),(594,123709488177345),(595,3726571103049079922717),(598,886471457437845056170932953120),(599,104465886683271),(601,136904700338239),(602,9445881507353825190033),(603,9187455935386055524416),(604,571992890495377449),(605,62569032400989367489888392),(606,9187347847901191880864),(607,572010483352584221),(608,1148524018724503604),(609,68010010372119423368839315),(610,1013428127551529110),(611,8781663611061588770958),(619,262472305868950137102397882384),(620,9445746393866841956512),(621,871612556682229075378530656281),(622,7637857366808617689224),(624,1013423728363749521),(626,9150598490336890831049),(628,127558851878951),(633,127008962699471),(636,9445881507354093674656),(641,4501446954581060010003),(644,574473093641755076055350427813),(645,8412616123101420716085),(649,869298643609600052),(650,69825498636320),(652,122060287959223),(653,8301940153461960220805),(654,8302025743298780012704),(655,11806353092076256960529),(656,2576128491667288936085707815362606),(657,9408879932814342496418),(662,1040455222470844551),(680,22817792091),(681,9445795942808457650352),(682,8412724213890524381237),(683,7084117225690567483415),(684,15827855906080488570906),(685,869298094457749657),(687,7121289985950399873177),(688,170975736021000),(691,238048294395957),(692,7748692595648605558154338106941508),(694,32946918298147842523758608),(703,4685765761687045447712),(704,8191250689517230866567),(705,7181353014),(706,7748194937404919084473470171840528),(707,140203236532443),(708,3579091721653531738144),(712,4095636594410358407207),(713,869299744127860893),(718,436893146467737622),(721,144291853956455392301893765739217372200964),(724,262463237633895815541051154436),(727,123158187999285),(728,12986944728737727643665),(731,136904231616608),(734,1585336894332985417),(747,1044962114592628775),(752,14093884496543895789647),(755,1148541614803321039),(756,9408879921819226218658),(759,2039860),(762,140754602672223),(764,15089914069593136513070),(766,1607822453923676189),(769,972888031169290375),(771,68010194893611054185111712),(776,1153027618351874205),(785,42539210766350012508794793814720421929),(804,1878101112252096594),(806,68623504908040331697814292930874253321),(814,130307430383788),(818,1648378493358686254),(819,1648386740299874350),(825,99135717629532080812924953),(826,1148545463832142025),(827,99516339634323),(828,1144045712428294318),(832,463926290647785513),(835,8560329699926681919665),(838,102762605728309663215173636),(842,8412616123094441304105),(853,1927607717301207090),(863,25502113852),(864,1720444882952609847),(867,14020966714974589665325),(877,127008023109782),(881,27986010172),(884,8412616103302493708316),(888,17114603713),(894,1751936540138848260),(895,9445746394417134674080),(896,1769950938648330244),(897,1585336894333050960),(898,1153027620231151761),(900,1751958533056086060),(901,1823994134176776196),(902,123622995561076170835623961),(903,100616857993369),(904,27984887861),(905,136904230862944),(906,1769972931565568044),(907,10134208599),(908,31435650338658765123092488),(909,3547445),(913,4685968444562810036279),(914,3547409),(915,140202162446502),(916,454903697290559513),(919,2695489),(921,3514649),(922,3547417),(925,9150557956290641444996),(927,3514653),(928,3547421),(930,3318049),(931,3350817),(933,3252517),(935,136899399024664),(936,22817726532),(937,25502253107),(940,89464311009554755215458329),(941,3481897),(942,15237402456538739040278),(943,3547433),(945,13134550210374361489413),(946,1783483730447679532),(947,14499618272979467206722),(948,1819512527466643500),(950,32038674262801896899411984),(952,17114521793),(953,14942340130748496445506),(955,255044968012293734397450125334),(959,125357747904517),(960,572010485298741280),(962,3137847),(963,1261043632543309841),(965,3547447),(966,1878068121400131634),(967,1945622115810689074),(969,10331293683938851291161),(970,7748194933777994114737284500135990),(971,1026900988382969956),(975,25502916735),(977,3547457),(978,262474119257666047147497807878),(979,486442091439161376),(982,3252585),(987,3481929),(988,584377824726676274136057512110),(989,140204444410049),(991,17114341471),(992,14610298737421724516418),(994,864771401797632064),(998,140754602934479),(1000,9445746397716005126289),(1001,68010268680581851062206621),(1003,3726611638194505326621),(1007,572010484829044801),(1008,549468294953148457),(1009,59485508650031222213458178638443257922),(1011,824242854582845526),(1012,3800421132486674948118),(1014,1035908187637710950),(1015,136353871831166),(1019,3514721),(1022,1008886589873487968),(1023,631418941461512557183219908808),(1024,1955580067739177459720),(1025,3449189),(1026,104466222637213),(1028,3837292106486395731976),(1031,21103644608692608973194863281422131204),(1040,99516742344728),(1042,534850852578093884880194838592),(1043,1860020734655873062),(1044,126037490032514844821200937),(1045,140200686092433),(1046,1153049059767722065),(1047,6247244621162532862840330309050374),(1048,6308945942),(1049,136354073264332),(1050,4685896380920317272089),(1055,1148539963723579554),(1058,13245230645675735433224),(1062,12953510041),(1072,9445881511201511907504),(1073,886396201694690895436865437737),(1077,3837377675978491732004),(1094,76775349870719781553152165),(1098,1144039663100477509),(1104,1076486767530926248),(1113,9187491959240909856918),(1115,8486475169636828758163),(1118,1148545463630962895),(1120,2695236),(1123,549492485215731741),(1127,292768063391211537),(1130,118210453495974),(1131,436893148883689497),(1133,31133566403654604560826376),(1138,4685909895567288541209),(1139,13208364209366676987945),(1145,3579091724402780667936),(1151,628940642424331268322118254734),(1158,549494685379928124),(1163,9408654724793481052317),(1170,112163609419925),(1185,77380661164105355031191705),(1186,9408654726442077364369),(1187,3911083585281550499844),(1189,37385543032854),(1191,37385543032840),(1194,70126110225834137407889544),(1196,136349240836228),(1198,3416132),(1210,2150098843603716459575852614696964),(1211,8302034753247350751377),(1222,12886237208),(1225,136903896260761),(1226,1878056573977665577),(1230,1261055727171215367),(1232,1121523865665331393),(1234,12618036868861838114889),(1235,12618036870511105556559),(1237,3579091728799551979545),(1238,436900843049132054),(1239,99517413433477),(1240,846776247090651269),(1241,210015244501054),(1242,188022797295638),(1244,27985223757),(1246,15385071003414905258044),(1247,169328817659957),(1248,1148536666665377990),(1249,3383639),(1251,3383607),(1253,2287643992258695602198),(1254,3416445),(1255,62870636653085369849487496),(1256,549498534677430352),(1257,549498534677430304),(1258,14905446628856175190060),(1260,421971238626495623837783361260723659489286),(1261,1117002665663586375),(1263,3800421132488487018521),(1267,1153027619761291424),(1268,1396149973036736534),(1269,2785367),(1271,3383679),(1273,6936791011218812985484),(1274,123709488152729),(1275,127556302217379),(1277,106115691282594),(1281,119307280056392),(1282,119303454654488),(1284,136350247157824),(1285,2531613),(1287,9408695258289840373905),(1288,311992929939422362203222278210),(1289,9408708756992618053774),(1290,3579091736498884837398),(1291,3137889),(1293,1860053722890649650),(1294,9150634525732254580777),(1295,3449141),(1296,70126220906306276918108296),(1297,140202833797313),(1300,7674638256168252833927),(1302,1878058225996734500),(1303,17114259606),(1304,3416405),(1305,53332622852176),(1306,3579091736498885148704),(1309,2150098843603716468584700197396484),(1311,1932097572764778528),(1313,1040450275608436886),(1314,3449173),(1315,3025572305850524213260),(1316,136904298913942),(1319,1117003217700716560),(1320,3137857),(1321,824253300950188182),(1323,7010469897823791005838),(1324,140754200109209),(1325,12986944727088527310875),(1326,463926292795433001),(1327,1148544913472233662),(1328,8191061518541202309262),(1330,169328482099236),(1331,491573),(1332,262470492037476332793191841836),(1334,136902620020788),(1336,7933005284632488460420),(1337,7121258456904046452884),(1338,12282150975),(1339,1153061705292841113),(1340,118761685852295),(1341,45082124427286),(1342,109964048269365),(1343,549496335922503757),(1344,140202229817497),(1345,8560262140434176327816),(1346,16711950537),(1347,3416373),(1348,2793781),(1350,119307279974472),(1352,11806353092076257116189),(1353,55530236583977),(1354,53331683213344),(1355,1000352270494106844473351045152),(1356,1724914395571945504),(1357,9445602257235134111805),(1359,3514709),(1360,7895931627206777421888),(1361,1044941227764777096),(1363,2785299),(1365,3383655),(1366,1720444883154198590),(1368,169328347856925),(1369,136904298537113),(1370,13208332683068834390054),(1371,9445804950009255952581),(1374,8560158544446727987336),(1376,6678505071188846551193),(1377,10939973686),(1380,1265541735216627734),(1382,67073766473757),(1383,3121509),(1384,20737638460),(1385,2302034),(1386,1860040527677186103),(1388,572010484828962838),(1389,11437553318590417354790),(1390,1121514518205350023),(1393,1261048030589820950),(1395,7969714102104837128325),(1396,11843278096073809510408),(1397,8560262140434176311432),(1398,549472143445213220),(1399,186937646743605),(1400,311994441502525245713119985710),(1401,274854729019115366590001463342),(1402,3449175),(1403,4685864851325416120375),(1404,1724930340168548422),(1405,3449161),(1406,31435650401713008532815880),(1407,38387896201690914952200230),(1409,3991983132392807325053001755908692344842821636),(1410,14429904959),(1413,549492487162036284),(1414,549492486222348320),(1416,633902075611568394064341950640),(1417,2576128490155799620174094440783916),(1418,12581147876616525348872),(1419,11806488200064608370720),(1420,1396149973036736550),(1421,13134545706772720951337),(1422,4686022487209387999264),(1423,8523368657784785150088),(1424,210015244632126),(1425,210562987049040),(1427,3210048754887929675801),(1428,69825498636358),(1429,1026930679088717888),(1431,25502408764),(1435,3579091724402914983968),(1436,9445602261083559821469),(1438,1950106471098482713),(1439,968379483134885942),(1440,70126110225837436143992964),(1442,1153027620231151773),(1443,549492487161872416),(1444,486444290596741180),(1445,9445804950009255952588),(1446,1121502422705127584),(1447,1441187618107924505),(1449,9445602263832808669341),(1450,257515709381291302889053274120),(1451,4685936921012873895977),(1452,120411020517526),(1453,1153027619291414685),(1455,12953510038),(1456,193528073035808),(1458,186923755389001),(1461,25504153660),(1464,1787965337157812228),(1466,1153027620096835617),(1467,38552277396537348002912304428684984452),(1468,127558852403366),(1470,96718751479049957876768785),(1472,8302034753246813757597),(1473,1153027620096721041),(1474,434205),(1475,3837377678728076271624),(1476,3557179421),(1477,7121298999747663904913),(1478,532533),(1481,23689920565),(1483,8523538492),(1484,8188166226),(1485,999917328266616985),(1486,510088727061914898414886371472),(1487,8560262142083443753095),(1488,140202833838225),(1490,27984953404),(1491,267426484283635815526437519368),(1492,572016532814282784),(1494,71333560125763489279221905),(1495,314468810017979604806708379654),(1496,2398355975300804952081),(1498,436889300391632913),(1499,436893146467737608),(1500,1720444882952634419),(1501,136354073288905),(1502,7748194937405214353991784328568876),(1503,18858262596),(1504,1265559329550417942),(1505,1585320401456832537),(1510,1013428673683030152),(1511,140203706269879),(1512,140203706245310),(1515,571992890830938144),(1516,3726634156192776396825),(1517,62870636653085369849487502),(1518,11806353092076122742801),(1519,67102504206532578171371670),(1520,86321730322579),(1521,140203706269883),(1523,3578997148810605830161),(1524,3579028674008131698720),(1525,257522661737848330074049527816),(1526,1711434935657340997),(1528,3800421132487614603289),(1530,864776894657568821),(1531,549492487161913373),(1532,9150598480989296959641),(1533,67076048199709),(1535,628943061603883831368224251945),(1536,936844940499099784),(1540,36876074875914471537483817),(1541,1040455223477985487),(1544,314468205850280745918492221481),(1545,869298643609600157),(1546,26297162171439285639913479),(1548,1153027619627049120),(1549,369312763308326920),(1550,12544812900801583923264),(1552,77379554359460933263442077),(1555,314470321470415540720478142508),(1556,124825428261900238379884582),(1557,8560302678878136598664),(1558,8486475169635688054937),(1560,99135754568056224505733137),(1561,14647012062339038109700),(1562,77379554359468629844836509),(1563,56630687899670),(1564,136904768757976),(1565,77378373722804218773110941),(1566,549498533670461469),(1567,1261061224729354257),(1569,257511175503540295367743766536),(1570,186923755462729),(1571,1121524412534521910),(1572,1153027620096721056),(1574,8301823051074750234764),(1575,36876074875930962869690397),(1579,9445746394416463216797),(1580,77379554476576516559077533),(1581,7969898751339095335045),(1582,32039854985041848588976134),(1584,3481957),(1585,972865490711134341),(1588,869298093987987519),(1590,140200686051494),(1591,103366240837765),(1593,22885122156),(1594,140754603008222),(1597,127005875159175),(1598,13134824931601100324937),(1599,67102135271651103778979985),(1600,7674638256168252801159),(1603,12282355862),(1604,13208364209916567396390),(1605,127007486189734),(1607,574473094674898860917516206212),(1608,8301827554674377588872),(1609,633902378285713624794976723096),(1610,140200686051478),(1611,8781650092566125265041),(1613,3457034754751937715054166408624902251011522566),(1614,9445746381770133438626),(1616,17114259609),(1619,7416311777694326096007),(1621,118208037290131),(1622,118209647976595),(1623,1116998822943662096),(1625,1153061708984205414),(1628,572010485097414688),(1629,14429986999),(1630,140203236270263),(1631,1396149973036507155),(1632,136353871831094),(1633,1585336894333083680),(1636,614085967227374159194388357136),(1637,88514981232656),(1638,108202698242201285109932073),(1639,136354408882380),(1641,62870636594536924620849285),(1643,463918595274367001),(1644,62871559003799854209179781),(1646,1148524020469465248),(1647,53199119357155448965939336),(1648,869298094457880736),(1649,3137817),(1652,140754602934447),(1654,25501859899),(1655,25501851677),(1656,122408425186410819356295234),(1657,136353871487108),(1658,1720444884831576111),(1659,8781650092015966797969),(1662,1148524020469465245),(1664,14094708658021262041135),(1665,32038895664264827462058000),(1666,262470492148165809933201719312),(1667,1153061707239137463),(1668,140202632290487),(1669,103669226418631032005124134),(1670,1396146124343336982),(1672,1117016417478754461),(1673,25501900859),(1674,9408902454111484059824),(1675,756690502862389288),(1676,119688342092277903713206338),(1677,208914457567285),(1678,851250155071660064),(1679,1261030437799796741),(1680,12544263407213568114692),(1681,125907840344228),(1684,10330568534580795875353),(1685,9408884439714115485872),(1686,13134568226422474448964),(1687,118210252169382),(1688,210015244607582),(1689,136349911261234),(1690,1071984270166909129),(1691,140203236450505),(1692,99135754491495030974652441),(1693,115465402853049207104331808),(1694,1026940575633997924),(1695,1441221704109482016),(1696,108312969494662),(1697,31133566412661804285370376),(1698,99135754568056224505602065),(1700,140203236507838),(1702,17114521783),(1703,549494685379960905),(1704,10367538570177045381128),(1705,1153061705292939440),(1706,4624904434351556853623944832589969),(1707,932341890627543180),(1708,127008023109777),(1709,8043748802220925706402),(1710,269902968788186869195566759980),(1711,1153045212618424485),(1712,14905446628855839596585),(1713,127558852468911),(1715,1117003218775326857),(1716,1585320400316006417),(1717,74961075566961964667256977),(1718,106115355779234),(1719,122060220317767),(1720,17114652897),(1723,8560262140434175893637),(1724,8080520668986196787340),(1725,1720444882952658999),(1726,70126110225834137407783044),(1729,70126110225837986101665990),(1730,53332622852128),(1734,8191327264457543311495),(1737,210015244632158),(1738,77380661366798127675490449),(1739,572017632325910560),(1740,140754602672303),(1741,936844940499099788),(1742,1153061707238965410),(1743,871608923411475773052359835680),(1744,1441187617638162449),(1745,369311114040885265),(1746,886461786031288140784654999584),(1749,14020011941960398438460),(1750,869295344940531874),(1751,11437445232199360462895),(1752,15680200877151237996552),(1753,7674638256168252850309),(1754,1441187617906565137),(1755,1116978478018347073),(1756,1144037465621446861),(1757,140203236335814),(1758,22817841157),(1760,140204444418249),(1762,9445746394416597770400),(1763,1711427239008837705),(1765,7969898762884168753285),(1766,7969961814378463568020),(1767,1261030437330010117),(1768,1148544911525945506),(1769,15101255833),(1770,983009019209995691255138557970),(1772,999917878961954969),(1773,572008833883742237),(1774,436900846471970848),(1775,7969808679346279424133),(1776,140204444549336),(1777,7969961814377993674887),(1778,8486475169636828758150),(1780,118757524643975),(1781,136904567431384),(1783,3579091736497408442390),(1784,972895727750684820),(1785,140200685994137),(1786,1121527164670107745),(1787,463926293265309769),(1789,5903665252851260727429),(1791,136352395419820),(1792,22817841225),(1794,9445881502955711504567),(1798,463926292459888676),(1799,1153027620231151791),(1801,1148554809076883646),(1802,1035925232349929606),(1803,15200585535083281694728),(1804,9445795942809799827632),(1805,999917878961782916),(1806,188031454339094),(1808,436899197472735254),(1810,9445746397715669524640),(1812,2213848007115335213078),(1813,15237433991081979469849),(1817,1121514518004293785),(1818,84122572824711),(1819,436886549196644374),(1820,1121523865665151129),(1821,1585320400517308441),(1822,968384431541919879),(1823,1261061226339966998),(1825,45083533918237),(1827,62871706577752443885592712),(1828,1153061707239112879),(1829,7563957791726800871560),(1830,9445746397716005183689),(1831,1013428675696337044),(1832,9445777914665784180911),(1833,571992890964967453),(1834,1031427680908943508),(1835,8191286718314249896071),(1836,1153061707440578750),(1838,68010268698597898839072796),(1839,1148541614534762649),(1840,77379554463060768196919446),(1841,31435650307130816536387592),(1842,1153061705292783769),(1843,972883632652992660),(1845,571992890495205405),(1846,70126220946839223790018693),(1848,140754602811582),(1849,118210252169369),(1850,69825498636310),(1851,1540282755445891091),(1852,999917878962151559),(1853,118761685901462),(1855,1121520014555553928),(1856,8302034751047790600349),(1857,2629700),(1858,571992890495336477),(1859,103064763508823717417771046),(1860,972885831676248197),(1861,208915732537373),(1862,11437553318590417354774),(1864,8302034753247350726816),(1865,8302007697010741919892),(1867,127008492937351),(1871,208915396993069),(1872,17114800359),(1873,1013416031178473632),(1874,169328482099229),(1875,7896021699202881994838),(1876,614085967227374159194523598993),(1877,968373436022988947),(1878,77380661308244735987212496),(1879,77379812613877415105822880),(1881,8191210155471317213326),(1883,17114456257),(1887,98966516703367),(1888,13134550210374361751588),(1889,3800484180133484576809),(1890,454899299512557600),(1891,31133049917338539434254358),(1892,4686022490505305563183),(1893,15237506058024618049574),(1895,1720444884026662999),(1896,2213847999418753818632),(1897,1261023840260202504),(1898,486424497105379345),(1899,1040437628137422984),(1902,7933005263191407771796),(1904,7969961813278951940243),(1905,15638257736),(1906,47832312987677),(1907,1585320400316342304),(1908,57430728403952156759744585),(1910,1008890439305035872),(1911,9445746397714998100125),(1912,13134545706773056495657),(1914,68010047315124624687284359),(1915,122060287959187),(1918,2576128491667288936085707345477676),(1919,314473646274736963223181254703),(1920,1116979029519540358),(1921,252559716987521837668862312452),(1923,59379131260957),(1924,8412679160296561352741),(1925,14647106643980540108804),(1926,1071984268623061157),(1928,9150557926050648621188),(1932,3137618),(1934,1153051262549614759),(1935,1000352269719158940293994381341),(1936,99135754568063921825587268),(1937,999917878961954963),(1938,1387164214124494889),(1939,12618144960200965808201),(1940,2211045120615058287348242096439340),(1942,119687567288493311217205314),(1943,9408911456361258516642),(1944,369330907263705117),(1945,38387195256942960648298537),(1946,11437373172956055117849),(1947,11437445230550093045801),(1948,968361891083747464),(1949,89767428043307229095829545),(1950,572010484829069367),(1951,13134568225872583925796),(1952,972865490711109768),(1953,1153045214363517085),(1954,21542985788),(1956,571992890495377456),(1958,2576128492272046993798198600974340),(1961,1261048032200433681),(1962,96717644530288697423372305),(1963,17114603703),(1964,8191340761509577040022),(1965,8486502191785355886792),(1966,32947139744644019507281964),(1970,67707815797183217262600288),(1971,549498531724279837),(1972,25502253147),(1973,123622995624126564679286809),(1974,69823015329842),(1975,186923755429961),(1976,262474118076930293647676858374),(1977,14905541226988472623148),(1980,13208422760010325221414),(1981,1022569908321486752808014635049),(1982,702640713217089569),(1983,169328347742237),(1985,88254278367275257577119748),(1987,186923755389005),(1989,67102135271651103980306574),(1990,140203236532407),(1991,1711434935388610605),(1992,8302030241949530955840),(1993,1261030437330010119),(1995,14093884496544365289527),(1997,65289410570969868984828037),(1998,106397868774995850321723408),(1999,3514455),(2001,106115154411670),(2006,12752183459),(2008,1639370194458026028),(2009,1387137825644060713),(2010,104465886920839),(2011,1860056471401119795),(2012,9150274191577006022788),(2014,1148538315932745878),(2015,17114259622),(2016,53332622893088),(2018,1035927981732978822),(2019,229254953058377),(2020,12101532538946816909380),(2022,140754602909886),(2023,1261043631738003478),(2024,66800826302577616448790670),(2026,1531282152657330182),(2028,1387137825644027909),(2029,69519950026403262925840521),(2030,981897982156013608),(2031,125358017388685),(2032,65287897906426778783719557),(2033,1441187618107924497),(2034,12617964804669790674951),(2035,13134550211474074664996),(2036,88520954478620),(2038,136354543165649),(2039,8264848494286016135264),(2040,6936696433976766783628),(2041,783720904035377307),(2042,105015642783906),(2044,1153061707239252167),(2045,9445881510102470025350),(2048,16710983780),(2049,12282331286),(2052,1720444883154165807),(2053,1008906931979452512),(2054,869287647755051080),(2055,229254953058381),(2057,1013416031312691357),(2059,14905446628856040898589),(2060,1585320400517603353),(2061,1013415480079679516),(2062,11437553313092724973609),(2065,7674566190327542120583),(2066,74958086658437037039190045),(2067,1335348),(2068,15033172020),(2069,136351724003460),(2070,100616857993366),(2071,11363649245956488470569),(2075,9187491944945446731924),(2078,1117002668414541833),(2080,1013430327178879126),(2081,140750441693341),(2083,31435871731111196889522201),(2085,11806208971389616332832),(2086,31133566403654604560670725),(2088,169881325158473),(2090,13134568226422474448969),(2093,194065949990917),(2095,102769025321349203754221593),(2103,1121502421430075528),(2106,140204444295321),(2116,2924897),(2118,15680475613773018447945),(2121,436900846740152345),(2124,633883637795466583818462560413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755665 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95406d8a490aa9 0x9f41a48b190472 0x1d3414e817502ba 0x30cc38087210e6e) (w 0x13f47b386ad0efe 0x424721850d0d42 0x20040a18103020a 0xcc192816b0bda)) (q (w 0x1ccc3ba89c706ea 0x2ac43be8a9f0e7e 0x142f78303008a 0x3c0c58c404581d6) (w 0xa7413e834900de 0x5dc390873702ba 0x42409d8c3302e2 0x271c1ba832502d6))) (q (q (w 0x2ac43be873f0eea 0x1d409e409d8606 0x2cac01e82bd1e06 0x2747e7833113d2) (w 0x13fc00e8f670d5a 0x390c28686a109fa 0xcc192816b0bda 0x2a7c3998775138e)) (q (w 0x17bc1818ab10efa 0xf602280eb000a 0x1160e686f50c21 0x1b142b9839b1e51) (w 0x1ae42de8d930daa 0x37d4750865f005a 0x276002832502d6 0x1f045898c3313d1)))) (q (q (q (w 0x1b14355865109fa 0xc940b586b90b7a 0x210451887f30f16 0x82418183ef153e) (w 0x38043ec871b14ca 0x27bc49c809c81b7 0x210451887f30f9e 0xd845328209153e)) (q (w 0x38043ec871b137e 0x140198b8d125e 0x24d4285862d0bde 0xcc2f78b8d0d5a) (w 0xb9428482d0813b 0x2dd20bac2830482 0x22a4533844d06b2 0x1bd417e813d16b6))) (q (q (w 0x17bc016862d13ee 0x23420fdc00501d6 0x345a104c8b51526 0x82409e423988e6) (w 0x7ec11c85ef008a 0x14181802d0d72 0x1ab475080330bde 0x34f204ec03d013a)) (q (w 0x17bc5498c0b0dfe 0x79c29986f718b2 0x315c6058fdc83f7 0x14cc0f38c5903f6) (w 0x1ba444b41fb8dee 0x4f4019855503f6 0x1bd45a941fb8bde 0x27dc0ba88a71826))))) (q (q (q (q (w 0xc3c0fd862d026e 0x35e209bc6ad0bde 0xfec06a41fb839a 0x228c44e88a906d2) (w 0x3562f78033000a 0x11447c8901b0b8d 0x1894379858f1816 0x35429985ef000a)) (q (w 0x4dc2db8317026e 0x27601e809d0d5a 0x18b40ba82fd1841 0x232418783c111d6) (w 0x17bc37b803d114a 0x1ab4019809d12be 0x197c36a802c81ab 0x13dc259869b1a56))) (q (q (w 0x1a8431686f305fe 0x25c41e08b6511d6 0x2a7c7a988670d5a 0x1dd43be89ef0e66) (w 0x257c0758005137e 0x35449883690066 0x15fa06ac09d0bde 0x24c209bc1c106d2)) (q (w 0x3a840168137008a 0x229446480050bde 0x3ac06a896f007a 0x111c28b403d813a) (w 0x1cd43ee8a9f0286 0x13ec3c7878d0d56 0x1408683030c8e 0x276075803d0bde)))) (q (q (q (w 0xe641cd83731ee1 0x1df479a8331137e 0x50c0308f9f0f12 0x43418185ed1a52) (w 0x3ac01e85ef000a 0x18601686b9013a 0x26d47f2857d074d 0x1cb439589c309f6)) (q (w 0x3ac002810d00c2 0xf401686b9013a 0x1409e8a7c800b 0x1675080330bde) (w 0x16342928ff91eb5 0xa0c32e8e18805b 0x360c5a58679058e 0xab46d9403389e2))) (q (q (w 0x1861c0801e807b 0x17ba04ec8b50089 0x27604e8897170a 0x368a028c0510881) (w 0xe9440240d589f6 0x48473340eb8702 0x78c1808e46826f 0x78e0af82cc82eb)) (q (w 0xcca104cd6d19f9 0x14e415042398466 0x36f461942c78856 0x26cc589879485a3) (w 0x37c6d9809685a7 0x35c026819a862f 0x13624b80a517b6 0x31a0cdc4ef01c1)))))) (q (q (q (q (q (w 0x16846ce409d813a 0x3e607c801e818f 0x1ffa1a6c1d11fc1 0x28d21c0c47d0b2e) (w 0x1aec5a343a59bba 0xf063738e70874f 0x1a721f9c3bf1f99 0x210c5b544478c42)) (q (w 0x1d040bb444d8fb2 0xe1400f4451889a 0x846108801e870b 0x7a239c9af003d) (w 0xdfc00f437986f2 0xc8e191801e86ff 0x7a23ec9f3003d 0x3f400f44b39362))) (q (q (w 0x406187810081fb 0x7a07ac0f5003d 0x3ec00f40f381e6 0x13b6358801e81f7) (w 0x7a10bc217003d 0xc3c10f42198432 0x88e1878222843f 0x7a284cabd003d)) (q (w 0x306400f437d86fa 0x145e637801e8a17 0x7a1c5c30f0715 0x372c00f4525995a) (w 0x15fe72a801e8aab 0x7a2dbceab003d 0x3b8400f45bb928a 0x17066ef801e8b7f)))) (q (q (q (w 0x7a2e1c30f1d7d 0x19dc00f45c7922e 0x1746539801e8b97 0x7a2eacac1003d) (w 0x3a8c00f45d997f2 0x103e207801e8bbb 0x7a2efc821003d 0xc3c3244037806e)) (q (w 0xc3e18788b28c13 0x7a25ec4bd003d 0x87400f460b9d4e 0xabe157801e843b) (w 0x7a110c221003d 0x3ac00f422b8456 0x3ae0848f92803f 0x26ca306c9b914d1))) (q (q (w 0x11fe35c86d508fe 0xc72307c8c90bb9 0x1c4769461183fe 0x18ae14783f08c4b) (w 0xc0c198901d1475 0x141c35285fe8c5b 0x18be1cc89d88bff 0x195c34e84950bd5)) (q (w 0x15862b08330892b 0x7fc58c83990c59 0x1d6c3ac82038406 0x18b63ba877b138e) (w 0x2292323c6b91599 0x4f459c83fb094e 0x1ab44b8863b11d6 0x25e422e86f70bde))))) (q (q (q (q (w 0xf1446481391542 0x14c451044a792de 0x316427285cc8c93 0x139626c85311a22) (w 0x17e2011c0230a25 0x6a41be45f986be 0x2cc1ea41a98456 0x2b3c6d540b3819e)) (q (w 0x1a845fb40cf9a5a 0x192e0e78eee8457 0x2aac19686a71999 0xa4614b8290865b) (w 0x337a14bc61b1459 0x1956142886d195e 0x19765188e01131d 0x9ba18bc4f7062d))) (q (q (w 0x2562336c2771fb6 0x55c0ac812501f6 0x542076c5bf01da 0x19de03f8539024a) (w 0x23aa33fc6ef1c1d 0x1ab44b886811566 0x129c48d800512e6 0x2a840ac860b0b4e)) (q (w 0xc2a085a71262 0x1aae2a08bcc8d27 0x31847788a8512bd 0x1ab44b883670ef6) (w 0x1aac07b860b114a 0x25cc3498ab311d6 0x393a1b3c003000a 0x182e1b380250a82)))) (q (q (q (w 0x17bc78483fb11b5 0x144b9860b1236 0x257c04488eb00b6 0xd9c35689710116) (w 0x98400e8b1a86cf 0x1dec171875b18c2 0x185c1168369205e 0x246c3f3830e85c7)) (q (w 0x25cc4758f0905c6 0x2acc4b88367000a 0xb8e4bc85ef12f2 0x183c559862311d5) (w 0x2a844b8800512e6 0x184c253891b0dee 0x169c171893108ba 0x25ea1b3c9790272))) (q (q (w 0xb8c49883670de2 0x25e2171c9790d5a 0xb744bc43678d5a 0x11767a283d285bb) (w 0x3f9a253c2dd1261 0x2134253460b98c2 0x17940fe906e8c1f 0x185470087d518c2)) (q (w 0x144b985cf07f6 0x31f4757866c8bcb 0x17943ea814d18c2 0xbf437a863b0a1a) (w 0x129c54683fb0c2a 0x144b989710b9e 0x25e41b3817912f2 0x11721b3c60f094e))))))) (q (q (q (q (q (q (w 0xb7c0d7833d071a 0xd9c47581d110ce 0x7240e9893106ca 0x32844bd445d823e) (w 0x11244af445d88ba 0x6bc5eb897b20ea 0x1e843fb897906ca 0x229422e891b1fc6)) (q (w 0x74443382df0392 0x74c498836711d6 0x3c92171c2e312de 0x23245a643658606) (w 0xb74498897905c6 0x12f446489fa88bb 0xdfc464897905c6 0xb8e16e893108ba))) (q (q (w 0x3c2477883fb0bf9 0x144b986ad12e2 0xd9c171813d11d6 0xb8e4bc82dd1262) (w 0xb7449888c90089 0xb7617188a512f2 0x1772171c0f902b1 0xac407041db83b6)) (q (w 0x11763778d9886cf 0x8c17480b71fa1 0x20ba174c1d70a26 0x27447a42298452) (w 0x129e3768e58813b 0x395a2eecc6913d1 0x13dc3e845e58262 0x28407e81868bfb)))) (q (q (q (w 0x183e29a8dd8830f 0x188e03b8125029d 0x113e1fb84cf089d 0x342336c0391fa9) (w 0x122482f40d19d06 0x199c21246938a1a 0x2702212c7ab103e 0x13ec0c546ab9ab6)) (q (w 0xa76390829c8317 0x3802101c20314c9 0x1f52357c807153e 0x38041fd86150c16) (w 0x186c1d0809c8c17 0x99c58c43a18c26 0x99e1cd89c713de 0x274042807912b1))) (q (q (w 0x189c27a8f0c8d63 0x1ad630a90548d67 0x1bf21a0c1290681 0x295a361c1050212) (w 0x13e0e482cd009e 0x203a034c0691da1 0xf1e1e384010806 0x272365c53f1cbd)) (q (w 0x3ec09b427784ee 0x1b7429d89848dbb 0x14d409b46dd85ba 0x1b7616e80fb0dba) (w 0x16fc374c5ef12b1 0x1b74814853503da 0xbf404e46dd85ba 0x1bfe1238ed68de3))))) (q (q (q (q (w 0xf9210cc2190139 0x3bd21f2c6f905d6 0x40a40f68535024a 0x234a0f6c2dd0dba) (w 0x18419146dd8226 0x42343ea470181f2 0x8761bf821c8e0f 0xcf238ec1d31e71)) (q (w 0x29c46be47218746 0x403455184ed042e 0xabc29c80950c7a 0x3e42e842af8886) (w 0xd0a2e8c1390bbe 0x322455686b519de 0x27bc6308841132e 0x1bfc30982251556))) (q (q (w 0x9b43e787d5153e 0x52c70089590a12 0x84410e832301e6 0xf6c2af838d051e) (w 0x9b646c81390322 0x1b2441e8a451c01 0x3b435c826d06b2 0x22bc276898f03a6)) (q (w 0x17bc4d1896b0ba2 0x7b416e82fd055e 0x38f42df895881db 0x13b44c7426d8a72) (w 0x6e42698b0c855f 0xbf638e808310da 0x321a09bc539026d 0xbf44b54343824e)))) (q (q (q (w 0xd6403088af026e 0x1c7209bc6b901f6 0x7b416e81370a2e 0x29c4295413781f6) (w 0x49446c896b151a 0x134c54a42fd92b2 0x6e417e850987f6 0x1c0419188af01e6)) (q (w 0x256217ec2dd03da 0xc522e8c11b024a 0x9b218ac61b07f6 0x7f418a896b03a6) (w 0x268c09b809d05fa 0x7b407682af05ba 0xfec61842fd90da 0x74c136896b0c36))) (q (q (w 0x1ae4364883d15f6 0x27443682fd06b2 0xabc16e89a3026e 0x1b0217ec1ed01da) (w 0xfe40d58a690ade 0x27ec05b8569189e 0x212435284fd1006 0x2434493883d0f66)) (q (w 0xad435c86c9174a 0xdfc28988af0e42 0x4e40c8835900c2 0x186c0f488d91336) (w 0xc042af42b587f6 0x3cc05a89588ad3 0x114c02d871d01be 0x174401f8d6f0992)))))) (q (q (q (q (q (w 0xb740f4826d12d6 0x1a5c0e28b60807f 0x17b4613864119de 0x1d9c3a387ab007e) (w 0x371c327865108e2 0x26cc36a856f0cbe 0xf1409c81910d72 0x16f43d980c31336)) (q (w 0xa3c0f8883d0fe6 0x2e2c1c68aad05ea 0x212446c8569050a 0x186c2e882b512ba) (w 0x25ac1fd85d3013a 0x7b417e81e904da 0x3b44d182af026e 0x265a01fc5ef05ba))) (q (q (w 0x30e51686150742 0x2364076c1d30981 0xfe01f85ef026f 0x21b4457836f17cd) (w 0xb720f4c1d10392 0x7f406141ed9502 0x30e2bf8323131e 0x2ca0f8c4e31065)) (q (w 0x2740f482df00e6 0x1fcc3d187250186 0x70c26984490ff6 0x49449e8e3510da) (w 0x2a3429a89850b42 0x2ce01f82dd03da 0x30042dd89cf0b8d 0x6bc0dc8cc88187)))) (q (q (q (w 0x143c2d385151cea 0x6aa0f6c9a303d3 0x8c01e8db9063e 0xde4030803f0a1e) (w 0x74c46c8513016e 0x22bc0dc8d1c8047 0x9b64d18061007e 0x21b401184c91615)) (q (w 0xdfc4fd86b904da 0x15dc2d388d906b2 0x1512011c9a3007e 0x25640a7815300fe) (w 0xfc28781d3063e 0x9b608e8ca680ff 0x7b4457801f1ad9 0xc8c0fc821d0abe))) (q (q (w 0x22ba00fc985007e 0x1fc18f85cb03d2 0xfc4d18985003e 0xc8c0fc84c0803f) (w 0x2d3400f407f83a6 0x74c03f832303f2 0x7e19181f903b6 0x1fe2f788d903b5)) (q (w 0x7a628982eb14ed 0x7a20f6c01f11b2 0x4e40f680050dba 0x8c4c241e9803e) (w 0x1b744fd84bc8047 0xdfc09c8023000a 0x74c0f4807f003e 0x1fc377802283d3))))) (q (q (q (q (w 0x7a437a801f03d2 0x4e408981da803f 0x268c0dc85148047 0x74c19484c110da) (w 0x3ec4c288af12b2 0x44c00f80f301f2 0x8c22182870272 0x142c4fd41e9807e)) (q (w 0x4e408981d3097a 0x276c59441ed8dea 0x7e407689a283f3 0xfc0f481390226) (w 0x8c0f6898503da 0x1f603e809c8047 0xaec67783771eb9 0x40240148b990d92))) (q (q (w 0x4dc4d186b90aee 0x27bc4cd84fb0046 0x210451887f30f9e 0x22bc4b589eb153e) (w 0xa601f801f01f2 0x236401481db1309 0x6e4194886c8053 0x14b44c28515035e)) (q (w 0x8c4cb80f9115e 0x7c07980fb12b2 0xfc09b89a30052 0x399404e401f8bde) (w 0x1435689890fae 0x8e00f84fb0dd6 0x2622014c63b0139 0x3b6356803f9526)))) (q (q (q (w 0x8c4558237013a 0x1bac09c86dd003e 0x3b92011c287000a 0x105c3ee41138606) (w 0x384c2b78137934a 0xa1c01184fb0766 0xc0c763809c8047 0x7a6559809c83b7)) (q (w 0x226a0f6c045114d 0x1b7402241f9909a 0x7e60fc8139000a 0x4e400286dd2085) (w 0x30dc081830e843b 0x144c389991252 0xabe35c8bfa846f 0x7c0118287046e))) (q (q (w 0x194482a423783f2 0x15c44c886150fc6 0x64414389a50d5a 0x1f546308aab0272) (w 0x21047458999134e 0x270c0118005153e 0x7c0fc85070f9e 0xe7a0fcc23709f6)) (q (w 0x1b741438f3d008a 0x8c27d8139000a 0x8de00f81f90606 0x44e00f811303f1) (w 0x22c215ac22d16a9 0x261c37b81132086 0x8c09c80050dba 0x2fec4534023846e)))))))) (q (q (q (q (q (q (q (w 0x1436e8ab3008a 0x1ae411b801f0272 0x1b740f641138046 0x390c11b8139000a) (w 0x7c0fc830309f6 0xc643178f3683db 0x1d545438609138e 0x55c02d82630eae)) (q (w 0x8b40ed8103021e 0x150419281390322 0x13ec60a8e390c26 0x76e04e801f0606) (w 0x8760f686f70439 0xf8c1c68e8713d5 0x8b420c81db05aa 0x8c0e980051156))) (q (q (w 0x38e430986f71c86 0x44c181809d03da 0x87400f84fb03f2 0x81418a4023850e) (w 0x2e2402288a88227 0x2720edcc470606 0x1adc61681db1526 0x1b7437a81790d5a)) (q (w 0x14ec00f8139000a 0x8e143802305ba 0x14ec002811b116d 0x76e139809c82f3) (w 0x3e4292862312b1 0xaca0f6c1211bf6 0x6d458641f985ee 0xcec11e837c843b)))) (q (q (q (w 0x17bc44842379f5a 0x3ba2143cca104e7 0x21c4b08f2f0ade 0x228405b897d01ae) (w 0x385412784ed08e6 0x4bc1df897f119a 0x4cc4b7900b0142 0x12ca17ac3bf0676)) (q (w 0x402c1df82f5046e 0x28bc7ab88a710d2 0xa1c0de81c10366 0xa1e7c68237835e) (w 0xa1c00281c11309 0x8dc0028891046e 0x6ec00a42379942 0x12c19f40158ffa))) (q (q (w 0x25e217ac11f050f 0x39fc45789a3066e 0xbd611b8dd305ea 0x11ec24085ef1065) (w 0x263407d80f308ea 0x13ec81242fd8272 0x169c4d189791406 0x393c2a08535115e)) (q (w 0xf1411b82f505fa 0x2564239902c85eb 0x40dc2078be1050e 0xf1409c898d023e) (w 0x229a143c2f501f2 0x17547be8869036e 0x53c0418027190e 0x4e44c681af01f6))))) (q (q (q (q (w 0x6de08f8287078a 0x2ca217ac2872051 0x229424f82fd8832 0x22ac457853b0a86) (w 0x22c400a8c7b1bd2 0x8dc07c80f31efa 0x6dc08f82870272 0x6ec45740158376)) (q (w 0x3aa20dbc2f50bde 0x17bc0db886d03da 0x6bc17a81c3002a 0x5fa00ac11f050e) (w 0x64e05085170326 0x5481481c104e5 0x2dc0508c4c836f 0x40ac542831683db))) (q (q (w 0x4bc11e82c303da 0x7b61dd833b016e 0x40aa0c9c0fd0325 0x409c1be81930bde) (w 0x6bc00a81b703da 0x7b600a82728327 0x7b40de85ef10d9 0x408a0c9c19303db)) (q (w 0x31fc25780e9014e 0x236405a802f1fea 0x172c4ac423789ee 0x8dc19e8ff508e6) (w 0x64c0f685ef11b2 0x22420c9c1af036e 0x17bc0d9c8af0366 0x2dc200ac0150326)))) (q (q (q (w 0x3d40c141939cee 0x1ab44ac418382be 0x7b63768eac836f 0x39e211bc63d0139) (w 0x77411a42738b3e 0xa1e0ee8dfa846b 0xb1217ac1d70651 0x1bb427c42c58396)) (q (w 0xc5e0948be0861f 0x10fa194c0110985 0x13bc0ba43378aca 0xde61d8867e82eb) (w 0x156a1cfc3b108b9 0x1bb41a543b183a6 0xf6003803c8697 0x3bfa1e2c6431eb9))) (q (q (w 0x18647bd443f8cc6 0x11d63228af288bb 0x88223dc6431ab9 0x18417442218022) (w 0x11e0a6804685d3 0x30420a6c3b51739 0x72c0d444818c2e 0x127e2378bbc8353)) (q (w 0x272177c2ef0139 0xbcc04e42f185e2 0x84e109809c85e7 0x272108c2110139) (w 0xbec04e42e585ca 0x12be31b809c85f7 0x272259c63f0139 0x18a404e44bd8c6a)))))) (q (q (q (q (q (w 0xbfe17f809c8983 0x272173c2e70139 0x24c04e408f811e 0x25604a809c8127) (w 0x272044c0890139 0x1e404e4085810a 0x206040809c80f3 0x27210bc2170139)) (q (w 0x8fc04e423d847a 0x906120809c847f 0x272123c2470139 0x85404e4245848a) (w 0x86e10d809c842b 0x272046c08d0139 0x90c04e426b84d6 0x9be137809c8487))) (q (q (w 0x27213ac2750139 0x954128409d84e2 0x93612a824c84a3 0x87a127c255049d) (w 0x95404b421f84aa 0x95669882d2812f 0x9d2138c8430d89 0x150c6be42d38de2)) (q (w 0x113e22787e28987 0x256409e8b8d0f89 0x6dc3cb44f99526 0x20b422b44f989f2) (w 0x9dc630805b0d6a 0x38043d981fd0faa 0x18541fd829b0c16 0x1f14378813d0dea)))) (q (q (q (w 0x143f68029171a 0x256427c81b70f2e 0x115e1228338836f 0xce41ed823d1825) (w 0xc9409983ab1586 0x142e37883e289f3 0x145e0de8db5152d 0x32422adc1b70dd1)) (q (w 0x15a605082ff03ca 0x3822bfc4f10c91 0x28e05182f1010a 0x2a20cdc2ff0335) (w 0x6341dc8195070a 0x2a9c38540a981fa 0x34842258404831b 0x1ce40ae846f14b6))) (q (q (w 0x6072803b0002 0x9ec2d584cd013d 0x12444a380011a32 0x1df454f850d0a0e) (w 0x1bf45b889bf0e3e 0x1cb40a3803b022a 0x60728b930e22 0x4540bb8a0b137d)) (q (w 0x1cb40a3803b0002 0x291a000c0e50e22 0x7400c83130d52 0x287c577401d8036) (w 0x40b8873d148a 0x1c443968147003a 0x266c09e89388003 0x6d41ba8000803b))))) (q (q (q (q (w 0x27bc3fd8d3a8003 0x1cd41b88b130d42 0x272c53d84010e56 0x44a581411c52) (w 0x149a01dc1b50606 0x24da04fc121151a 0x396002888b0046 0xa3208ac2f304ed)) (q (w 0x11a20aec2f305ce 0x33a0cac095046e 0x91463640cf87f6 0x3c004855a84f7) (w 0x9404b40098026 0x9603e855a8027 0x48c189c0f10ab5 0x49c0ef8dcd18c6))) (q (q (w 0x54c6f183128247 0xf8a189c12702ae 0x45c2ad4371875a 0x5940774405823a) (w 0x5760ae869681df 0x59604680810ab5 0x87a225c0291bc1 0x18cc575446f911a)) (q (w 0x85c1914491880e 0x2a6436a45df81f6 0xb26164824e8c13 0x188e7fa81a1005d) (w 0x46419f822517d5 0x16c03e80890ffa 0x144bf86150832 0x89401481da8233)))) (q (q (q (w 0x7f43e78aab156a 0x25fc27d8e0d16ca 0x1ab44be8119000a 0x55c03e8fee8c53) (w 0x2240ac462f82a6 0x18bc08e8eed1fde 0x17bc79888a71fd2 0x24cc314891d09f6)) (q (w 0x76a0acc9610046 0x86c314c2771f8a 0x12bc08f811d1dda 0x40c0a4826912fa) (w 0x5644b0800512fe 0x5260148114823b 0xa0c002825300fa 0xa4179826e8437))) (q (q (w 0x464389421b8436 0x4664b0821b0292 0x2ad41b485671029 0x25fc356897d0bde) (w 0x894387891d000a 0x25840118933119a 0x41444be421b8232 0x24cc0ed84af068a)) (q (w 0xee44c344af8046 0xb541738f49008e 0x1ff40af802904de 0x229c257807d011e) (w 0x8c49988cd1e62 0x4640ac84fb12c2 0x2472023c5ef0436 0x46410d804714a6))))))) (q (q (q (q (q (q (w 0x156a023c11d119a 0x6ac0af81610176 0x8c2d740bb834e 0x864706897c8233) (w 0x144bf89610232 0x11c08cc1fd09f6 0x23340a4870e808f 0x47608c80470112)) (q (w 0x46408e80290c51 0x1402380030112 0xd408f8628808f 0x143c00184671d12) (w 0x150c2598095000a 0x2ddc2614035808e 0x25400286ad0486 0x11a208cc5430966))) (q (q (w 0x46431480570d22 0x25400281db04ee 0x4662a184b30d6e 0x9d414f82230bdd) (w 0x35f45a0844100ae 0x150c2598095000a 0x11c01a86ad0232 0x3d9448e40358a1e)) (q (w 0x229c83a89871e66 0x1ab42f7897d170a 0x8c499800512fe 0x2582023c543006a) (w 0x25fc01a804714ba 0xd64c28713000a 0xcfa023c3610609 0x198c59041198486)))) (q (q (q (w 0x814069411d872e 0x2f044ce40d389f6 0x93a0a4c10b0846 0xbdc1458fa300a6) (w 0xeb41ee83790de2 0x144c11e8dac80a7 0x84c04e415986fe 0x12432c8c8e8427)) (q (w 0x3c2cb8fbd107e 0x19ec005800314e2 0x90c169400f8cfa 0x9da024c081046e) (w 0x8fc025828d0422 0x2061c583788097 0x866260824116f1 0x3bba10dc2370aa5))) (q (q (w 0x79c84c422383ce 0x12e025826e847f 0x6da145c4df0011 0xa7e0088007001a) (w 0x220f7c1ef13cd 0x136422f85cd0942 0x94c13742d38a62 0x20fc21382ab001e)) (q (w 0x386414f85230b1a 0x1bc434d867110c2 0x6da007c23709e2 0xcfa03ec07d0112) (w 0x25ba09ac243026a 0x8442ea41b7806a 0x28c41fa850c853f 0x129c7e680088557))))) (q (q (q (q (w 0x2e400442f78dda 0x1c006855a860b 0xa7c2e340078022 0x460ef8ae6801b) (w 0x45214fc4f10a39 0x1aac00441158422 0x14c400385650ac6 0xde62c686ed1c9a)) (q (w 0x2daa171c1e105c5 0xb8a1cbca31139a 0x18a2171c53f012a 0x30d202bc1db00ae) (w 0x76e0f383e305ca 0x392424c859b0011 0x218428983890ce2 0x24d21c4c0610dde))) (q (q (w 0x221a14dc92f0536 0x13ac00441b7836e 0x1bb42c68c74875b 0x29417880e087c7) (w 0x90413a42f18396 0x3efa120c4c105ce 0x15bc5f142e7848a 0x1e409880588847)) (q (w 0x183a02cc439048e 0x2dc12744398b1a 0xd36090834c88bf 0xc2e18584ff1435) (w 0x6a222fc45f0345 0xf120d4c59b02c6 0xc0c7d94467891e 0x2e946898466891f)))) (q (q (q (w 0x119e1b489cd1a36 0x33b224cc3591759 0xf1436244a186c2 0x1c2c0828e3e895f) (w 0x2bb2259c32502d6 0x15d42d844c386d2 0x6660cc817e89b3 0x10f624b85810879)) (q (w 0x217c66580a70335 0x1bbc1b8419b913a 0x14760ee8e4a86e3 0x37a291c36917e9) (w 0xc160e58e4b060a 0x138c004453f85fe 0xbfc72583050aa7 0xbbc0998fa2860b))) (q (q (w 0x7e420685ea8acb 0x13a10ac659042a 0x77c1ed404f82c2 0xbc2cf8f8a881b) (w 0x72c09984e30172 0x4840ab44e3800e 0x72c18245678392 0x293c29f886c860b)) (q (w 0xfbc619453f9776 0xc0c39a871b0282 0x165e04a85668b03 0x139c32d867902b9) (w 0x241dd83b51fea 0x14ac73d8b59067a 0x14dc01480050266 0xa1c2ad415d800e)))))) (q (q (q (q (q (w 0x48452143b59c6a 0x1aa443544e78a72 0x14ae30b82051d86 0x34ba2cdca9312f9) (w 0x93c2ad8f230c46 0x29c6bb82c51b36 0x13d427181cb0012 0x140998b59000e)) (q (w 0x40c29744e38c72 0x16be05380088b3f 0xc3c376864b0011 0x41041d6430f839e) (w 0x27d409085c50c0e 0xeb60f085350b1e 0x13ac00485870701 0x7b60f685e709e2))) (q (q (w 0x16c637a80290d6d 0x400a2e2c22d0c59 0x18422e3c325167e 0x333c05d45e786e6) (w 0x2b240a0460793f6 0x89416581ab0206 0x294303460f8606 0x13e60e684f88c0f)) (q (w 0x184602d81752079 0x410a214c3fd0851 0xbbc1d14623800e 0x29ea1d1c0071876) (w 0x6d401d800109fa 0x28404284ba8003 0x73405c81ab19e6 0x4ac297403b85f6)))) (q (q (q (w 0x12ee2b284f885f7 0x196c0eb821b2079 0x3f340ad8833034e 0x16841d98eb7018e) (w 0x1ccc39f814702e2 0x268c3be81030dde 0xdd43238ab11c52 0xc0c45781b50de2)) (q (w 0x22444c28cc1000e 0x86e56889be82b7 0x33c4619905b1dcd 0x1da43b287811396) (w 0x1ae410d836106e6 0x2140ce865489f3 0x734667873b0a4e 0x1596003886d13f6))) (q (q (w 0x21b481e84d3176d 0x3e0c4a5462d92d6 0x1cec08180170866 0x333c01d843d0a4e) (w 0x274a21ec96b039a 0x33c44a7834f1f62 0xe3421e84870c22 0x1da44ab84f90c5a)) (q (w 0x25ac38488190e96 0x265c76483730eca 0x266c35c821b06c2 0xf6a21ec7711346) (w 0xaca27cc1cd0de2 0x13bc32d87b904d6 0x2946ab856502ea 0x13e41d789fb009a))))) (q (q (q (q (w 0x153421e81bf10da 0x86c1ac81cd0de2 0x56c3b889a30d72 0x1360038891130a) (w 0x2ba05fc60f017d 0x84a057c0071fe6 0x78c2ad4213811a 0x1794129821319e6)) (q (w 0xc940a280bf015e 0x33c2057cccf046e 0x26b400b820f0802 0x40c67984331296) (w 0x2ba05fc9571336 0x69c0b188330076 0xee0e686f1199e 0x26b42d6905b1865))) (q (q (w 0x21b452782f0815f 0x416c2d98d690992 0xe344fd89cb1866 0x2bc67884870076) (w 0x1da41ac8957017e 0x3b241b987650e96 0x1ae410d8361132e 0x266c4c287711346)) (q (w 0x4ac5ef403b800e 0x35ac2cc816305e2 0x21b429f8a4f09ea 0x2244026803b037e) (w 0x56c0e686f1130a 0x13242ce403b800e 0x284042810301c2 0x1c6678e1b0a52)))) (q (q (q (w 0x273413384ae809b 0x253c396872b07f6 0x1342438611028e 0xd840e686f10a9a) (w 0x25ac35c821b06e6 0x56c3b889a30c5a 0x1e0a026c891130a 0x1a2c19885eb0cba)) (q (w 0x67404e83e1044a 0x35c07089250062 0x284042817f0206 0x2470d81630a52) (w 0x13040e686f1199e 0xc60038d5912d6 0x21470d81a107b5 0x13bc0ba80a701ba))) (q (q (w 0x6fc436854d0062 0x73418186f1009a 0x268c35c821b06b2 0x22444c2815b0ee2) (w 0x272a018c0070076 0x13e2026c42f0b3e 0xd64667804d071a 0x1dc44d186b90436)) (q (w 0x1da467880ae813b 0x15bc02640af8eca 0x121c057839b0f02 0xd844ab899b013a) (w 0x268c35c821b06e6 0xbea026c9850ee2 0x14fc27a8d6b0b32 0x10bc02681bf10da))))))))) (q (q (q (q (q (q (q (q (w 0x2614448803b0062 0x1d92018c15b0de2 0x249a01dc36106e6 0xc60ad80310976) (w 0xc4026cb8d1279 0x2760038b828063 0x326a05fc5dd124d 0x2fc1818109020a)) (q (w 0x22444ab899b124e 0x7fc23d86c481af 0x1aa435084cb0632 0x1fec28385510b66) (w 0xfdc5438a31139a 0x26ac4a7872d0e6a 0x2a4c03a89570f26 0xfdc23d414592d6))) (q (q (w 0x1b142de815b89fa 0x27343fd85070a1a 0x1ae439687351462 0x14340ad86c4833b) (w 0x56e51889cd0a0e 0x9c0b081f90519 0x366c009809702fe 0x13bc05386571452)) (q (w 0x4e003830102ea 0x2946ab8b590011 0x40c00983db13f6 0xdcc1ac819d15c6) (w 0x1dc418089a314ce 0x5140d781bf10da 0x25ac2a68a93131e 0x22444c2803112ae)))) (q (q (q (w 0x1c49e8b85115e 0x12242bc847a8027 0x1b142d685b31986 0x28c44e687fb0a1a) (w 0x9e35c872d0e6a 0x5d40708cd90c0d 0x21b402d84f50602 0x50461f81470206)) (q (w 0x9a04bc007039a 0x255c04b872d04b2 0x299c1b987711346 0x1aa47ec81c6804f) (w 0x2734283850d0d8a 0x187204bca871462 0xe343d682651e6e 0x4ec4ec87651a06))) (q (q (w 0x2fc084901d07b6 0x22444ab899b124e 0xae436c413b927a 0x1acc12e865f1a06) (w 0x93c02d81fd043e 0x2dc0ba8d23044a 0x68c2b78ccf11aa 0x212409d83ab059e)) (q (w 0x263c04b87830eae 0x268c35c84431336 0x73466c82f50ee2 0x35ac095815f01c6) (w 0x21b427a893d0602 0x1d9454f82d0812f 0x2fc06b901d0efa 0x1e0c4ab899b124e))))) (q (q (q (q (w 0x97205fc89104b2 0x5d4112805b0b0a 0xb3c2b78ccf11aa 0x9643ab8849017e) (w 0x35ac0af8097040a 0x6fc43684f50602 0xd841b98359004e 0x1dc40e689a314ce)) (q (w 0x22444c280311336 0x4c49e8b85115e 0x1a947654013971a 0xff44608428804f) (w 0x11b43028d2e8063 0x2fe24b846c812f 0x14c426290411065 0x38e2c7851881af))) (q (q (w 0x14c426290410011 0x4ee003828c8257 0x2d6a0a0c00713f5 0x1c1be4145800e) (w 0x676003851282eb 0x31220d0c0071825 0x1c64e41c7800e 0x7fe00385e883c7)) (q (w 0x3652107c0071ad9 0x1c6e84265800e 0xa360038d5a84d7 0x157a159c0070b75) (w 0x1c61042cf800e 0xbc60038ff485a3 0x175217dc0072025 0x1c63f4331800e)))) (q (q (q (w 0xebe0038e1a86fb 0xab21dcc0070771 0x1c15b42ad800e 0x4fe003813e856f) (w 0x164a1a5c0070695 0x1c06343fd800e 0x1160038044818f 0xba2104c0070411)) (q (w 0x1c53842e9800e 0x30e00380c28853 0x14a05dc0070175 0x1c0ed4053800e) (w 0x36003800c83b7 0x8fa1c4c0070711 0x1c4a1423f800e 0x10ce0038b38885f))) (q (q (w 0x562025c0070095 0x1c0544159800e 0x1e00381a88153 0xea0d4c3031a65) (w 0x32fc21d83ef16e2 0x1e2c39a871b04ce 0xfec28687d90f9e 0x99e35c8a670606)) (q (w 0x263c25e82151bfd 0xd644ab899b04ce 0x1fbc1c6896b14ce 0x79c533835907c2) (w 0x1bc400986f90352 0x24f20d4c891127a 0x6a60d489271976 0x3d9a0f7c6f903dd)))))) (q (q (q (q (q (w 0x3c18189a30d72 0x79c457864f124e 0x1bc411b8e1905a6 0x24f40d484f10df2) (w 0x3504615400f8026 0x8dc2ad808d04ee 0x4b42138fa284cf 0x3c02482670652)) (q (w 0x1bc40d48531046e 0x3e009893d0df2 0x13dc1808447132d 0x3d9c43685c50c9e) (w 0x22bc35c88011562 0x263c51186231346 0x266c49383031526 0x4c49e86f912ae))) (q (q (w 0x4b6448800f00ea 0x2404b82a70929 0xd4c2ae80bf0276 0x13840d381ab0716) (w 0x163c1d5809d0b92 0x6bc43684f70602 0x2b8c3c986250206 0x5bc1ba87110e5a)) (q (w 0x4b4009893d0df2 0x22444b58a93131e 0x1be4311400f801e 0x24f400788af012f) (w 0x129449e400f8026 0x3e009800f013b 0x3a009c1e709c9 0x1c44396400f971a)))) (q (q (q (w 0x15bc04f40bf8f26 0x14e4540409f8a1e 0x6a621a82a0825b 0x22ba0d5ca751771) (w 0x374c0074267970a 0x348c045846e8543 0x2982045c6330922 0x4840af852f092e)) (q (w 0xb4e0a083de854f 0xca64cd866d1e01 0x55c0a980f100f9 0x174403e80108717) (w 0x852008c38b0236 0x1944167898f097a 0x1b1474f8c2706b2 0x2c8455686c90942))) (q (q (w 0x1f3c54f89ef1082 0x85635c86f112ae 0xb3e2f08a170b79 0x15bc2698b231365) (w 0x1f404782a710da 0xb3c10a83290e3a 0x25ac00782670d72 0x134c5854215932e)) (q (w 0x23c153886d0ade 0x2914194871d00fa 0xf6c1ac86c9107a 0x1bc40ef8215071a) (w 0x3c13386b9059e 0x4210ac99712d6 0x46007826703be 0x268c153c6ef085d))))) (q (q (q (q (w 0x99c00786f1042a 0x56c3c14215927a 0x202401387b082b7 0x1b4467883f71862) (w 0x9e26980730c32 0x9c57e8fb113a1 0x1ae430c807309a6 0x333c7ac8832804f)) (q (w 0x2d1c2b780ba8653 0xa1c1ed83590706 0x9c43681c50602 0x1da438487431032) (w 0x3cdc1c683990e2a 0x2d5c3f08ec902b6 0x266c4ab822d0606 0x1ae4167816f0272))) (q (q (w 0x484660893d03be 0x99c49e896b132e 0x24f43f7800f042a 0xa1c4ac4027971a) (w 0x9c4c240bb9c6a 0x46008893c804f 0x2d5c39d808b131d 0x4847cd80f10852)) (q (w 0x4409189271346 0x99c49e81df132e 0x56e00780270a72 0x56c33b8cab12b1) (w 0x24f40ef81211f36 0x3c013853904ce 0x1cea0adc93d0ee2 0x3e6c07884291506)))) (q (q (q (w 0x99c0e481211dba 0x8dc04a800f0a72 0x316c2144215801e 0x13d40ee8f4108d2) (w 0x263c43686330122 0x2a1c3cc836516fa 0x8b456d8783138e 0x3c29c82670606)) (q (w 0x7247cd8312850f 0x3c093853904ce 0x8544d18287124e 0x265c4c2802702b6) (w 0x9c096800e82b7 0x3c046f8402782b6 0xeb4688858b086e 0x9c007853503c2))) (q (q (w 0x91c13a402784ce 0x1f2096c14b1e02 0x4b40ef814f1956 0x1304008893d0de2) (w 0x4840078267004e 0xc62008cb8d001e 0x1b1432785eb03fa 0xc0c54389cd0556)) (q (w 0x13a4590412d8d72 0x4b43c188491632 0x484194412d8c42 0xf1467889d082b7) (w 0xe643b4815b090e 0x13cc096838d0736 0x255c2698113131e 0x26144b580271336))))))) (q (q (q (q (q (q (w 0xc0c3f0800f04ce 0x7ea096c6b90022 0x50474b80a51e02 0x333c419815b07fa) (w 0x2ec0d08ff0814b 0x13bc053814b1b36 0x356418080a50a3a 0x68205dc1210392)) (q (w 0x52e31083b11ac6 0x263c0a5812d124d 0x3c05d886d0226 0x444c2896b004e) (w 0x4613387711346 0x37478081a10331 0x13bc05380771b36 0xc0405285290a3a))) (q (q (w 0x29609081c91ab2 0x249c052812d10d9 0x1dc44d180110246 0x134007802704ce) (w 0x139c01340118542 0xb4a007c00f0022 0x460a281cd05de 0x3b241b08373015d)) (q (w 0x3d32013c6b90436 0x34e42d584ff083a 0x28c43db87fb0a0e 0xfdc39687310e6a) (w 0xc403a894f028e 0x3f54352822e8063 0x132c5188aab0a0e 0xc4222872d0e56)))) (q (q (q (w 0xc603a894f028e 0x80a052cb150a19 0x2be38d878b045a 0x76a05dc1091fa9) (w 0x17fa06ec1e70746 0x2bc11687d9102a 0x3f6408285a28227 0x1584331848f008e)) (q (w 0xc0c11681130b8a 0x262c089412380ea 0x1f3a089c32502d6 0x5ac0c68b710616) (w 0x1af4431412d864a 0x114455414b901a 0x144cc89370c8e 0x114454415b8606))) (q (q (w 0xc0c49a89910c8e 0x24e406d893e808b 0x191c45680da8333 0x2e1443840db8606) (w 0x2a2475240db81b6 0x51406d88b11c02 0x36e378813d0dea 0x36c497819910f9)) (q (w 0x56c35680450b9e 0x32ec4904045801e 0x226a06dc005126e 0x514494891f08f2) (w 0x1bc409e86f51976 0x193c24c889c82b7 0x1ad474586c905fe 0x3184420885f0b8e))))) (q (q (q (q (w 0x1f5454f81fd1a8a 0xa6c700860b0f66 0x244c35c86151656 0x24bc43e893f126a) (w 0x1ab402280db02b6 0x3c740f94045801e 0x1ad40fe864f04de 0xfec3ea8c611fce)) (q (w 0x25f44bf8e010c2a 0x16c409e86f50a66 0x36e01480050de2 0x36c25b8c391265) (w 0xa428786ad008a 0x106c13b4045801e 0x16c05240db84de 0xbfc34e82770992))) (q (q (w 0x351435a885f0c9e 0x1f540fe87b718c2 0x2cac30a8e010c16 0x21f449b86ad126a) (w 0xa400287bb125e 0x1c1c06d415b8dce 0x381470085cf0c2a 0x14cc4be897f073e)) (q (w 0x1bc42d8813d0d5a 0x6663738029000a 0x66425b802d1265 0x143c02286e702b6) (w 0xfa022c00f000a 0x198405d403f800a 0x2bc08985610fb2 0x22244c5899100ea)))) (q (q (q (w 0x8b4192816b0606 0x6fc1bd40af9526 0x25344c88031036a 0x2ba018ca931112) (w 0x4f4356803f0c32 0xfc30c8030815f 0x143c05785830d5a 0x3c37a813d008a)) (q (w 0x262c09189908063 0xfc1928a9302d6 0x38c48f403f827a 0xfc2cd85331526) (w 0x11543188613027a 0x247a01fc13d0c62 0x26842cd40af9526 0xc401f813d0d5a))) (q (q (w 0x1a52018c045001e 0x3c018803f8d5a 0xfc00787bb008a 0xdf2018c00f008a) (w 0x2e34018404585f2 0x2ee356800e8063 0x9c2c0865104e1 0x1ae4764821b0076)) (q (w 0x66c6aa846a804f 0x217c04982ff09ea 0x227401381af037e 0x24d449589130002) (w 0x14dc31c80bb02ba 0x24fc0028937003a 0x110c007850f027a 0x138c61f885e8003)))))) (q (q (q (q (q (w 0xd1c12c89130e5a 0x2e1444e86ad126a 0x1449b85370002 0x110c007813d127e) (w 0x2a1449940018062 0xc4221813d0002 0x21f2000cb8d001e 0x110c013c13d171a)) (q (w 0x600780310002 0xc400085371b81 0x170c0aa4001801e 0x1f409085671bca) (w 0xc600281790a76 0x2e340188023007d 0x7f453c86288063 0x3a2c421871b0636))) (q (q (w 0xc0c192889d0a46 0x10a201dc0950b2e 0x376c44e80f101ee 0x2e6c0aa838d0ade) (w 0x244c0938e33067a 0x8c002893f0076 0x14ec0188639012a 0x33c451f403b971a)) (q (w 0x1da406580cd1026 0xd84681826110c6 0x185c240825f1e76 0x121c0458935040a) (w 0x1f8416389930012 0x14ec181822d1d92 0x24dc01d81390322 0x24fc35c8939000a)))) (q (q (q (w 0xcfa03ec0310046 0x49c56e833d0592 0x1f44894093800a 0xc401d80930046) (w 0x26540a584c280fb 0x2ffc4c88653040a 0xb1c4c980090116 0xc0c1b484b91332)) (q (w 0x1f4018853b000a 0x81418e40bb8076 0x1c6c004808b123e 0x1b2442182c71326) (w 0x2ec49486b906d2 0x1401d809300fa 0x24ca03ec0310a76 0x261a045c0231ba6))) (q (q (w 0x1f404584b91ba6 0x374c48e408b8076 0x1f401d80930116 0x429d8a810062) (w 0x3a44bb4001801e 0x26cc160839c801f 0x1a72018c57b13de 0x1bc454d403b89ee)) (q (w 0xf3479a89bf0df2 0x1e243be89851412 0x24f44938f9f0622 0x1f600089791122) (w 0x39d44cb8cbd1345 0x22e0008979186e 0x1be42858ad315c5 0xeac04589851412))))) (q (q (q (q (w 0x24f44bc84fb00fa 0x1f6448800112d6 0x22e0e681a107b5 0x83c0b082cd0299) (w 0x24e0e683ab0602 0x2ee37c82230641 0x270c37785f51349 0x27ac59487cf1346)) (q (w 0x25e420c84fb127a 0x8a430040cb8002 0x1f64353880d0e36 0xdd44f58e430e22) (w 0x3fb42e640cd89f6 0x3344578d110176 0x1be4730850b0c32 0x106406589851412))) (q (q (w 0x25ac4cd8957132e 0x249c1d5810b0206 0x25e4448807d021a 0x2ee000854b127a) (w 0xdcc24f84cf04a9 0x10545338a3313de 0x27ac59485770f9e 0xc0401d40cb89f6)) (q (w 0x2fc32781b110da 0x13ec44883751e0e 0xee37c800112f2 0xec4578093047d) (w 0x358c06589850df2 0x263c1ec86211346 0x2ec2f684571526 0x40c08689270756)))) (q (q (q (w 0x266c4ab896b00fa 0x24f4448800112f2 0x224418889268077 0x17203ec00112f2) (w 0x188c45740bb837e 0x1f44c286f91dca 0x44bc89270606 0xfb422d407d927a)) (q (w 0x11045dd88330f72 0x1bbc75b8fcd0102 0x25e445782af1346 0x268a040c0010756) (w 0x7341b883db0f3e 0x27ac54f88410102 0x8dc37880490a92 0xeac01d800112f2))) (q (q (w 0x1262d3893d00fa 0x3cfc6ea829d02ed 0x3184399873f00de 0x1dec3be8ed100d2) (w 0x6d41838f7f06ea 0x296c2384069840a 0x5dc2b6849302e2 0x3c1c03483751ed6)) (q (w 0x28c43f98741036a 0x1c6c2f38735187e 0x1f3c4e189a70fb2 0x309a034c4fb13d6) (w 0x1ae4767854f0576 0x68466e89a30b4a 0x69c0d1856f016e 0x35ac815815f059a)))))))) (q (q (q (q (q (q (w 0x75c03488af19b2 0x11c43684f50602 0x1fcc4208c3f0bce 0x2a7c39a871b13de) (w 0x27ac3ec87cf1462 0x266c4ab89970092 0x1f41d5803b0886 0x25e444885a7127a)) (q (w 0xc43d240478002 0xd841b984a90916 0x28cc5cc87cf0086 0x27ac594883114ce) (w 0x268c35c857709f6 0x266c02385ed197a 0x110c49e800112f2 0xc603e83250076))) (q (q (w 0x127418083eb10d9 0x193c0698735131e 0x27ac78383750fb2 0x44bc84fb0df2) (w 0x394441940439122 0x34c4c7863307da 0x25e41f0823f06b2 0x50a023c6f90002)) (q (w 0x1bc049810315a6 0x3d0c023830110da 0x142c2788043115e 0x25e427d83ab0df2) (w 0x261450488910002 0x24f401d807d0062 0xee27d8c3c8063 0x10e02d83052079)))) (q (q (q (w 0xc2023c6b10609 0x192c17b4031971a 0x5b2024c6ed077e 0x1f627b86ed0a96) (w 0x20627a82ff1ad5 0x51400882e50341 0x24e37882a68023 0x44bc8ad91345)) (q (w 0x21b40dc8dee817f 0x37cc3118301115e 0x99a05fc0bf0dde 0x15dc4d186ef0c46) (w 0x297a065c00112f2 0x38e1d981ff02fa 0xc400080bf12f1 0x268a05fc93d0196))) (q (q (w 0xc0c3788df31eda 0x22ba065c93d0062 0x37cc04589a3055e 0xeac19c823d0de2) (w 0x40c49e80cb124e 0x44bc8031017e 0x186422e8e168117 0x32e26980730832)) (q (w 0x25e44b58f3d1345 0x2be436940e98002 0x69c2b780ca81e3 0x9ac4368353132e) (w 0xecc0e38301041e 0x74c07486ef1be6 0x25e44b581030062 0x186461440f78002))))) (q (q (q (q (w 0xa3c1a487148227 0x3e8c2808559103e 0x89408984750cca 0x16f41c684cf0672) (w 0x26cc6c982c10e06 0x20dc42089ef0fee 0x268c2bb86b90d92 0x25ac081899b12ae)) (q (w 0x3dc493800112f2 0x325449e80bf0116 0x40c49e80f7124e 0x268a045c08b017e) (w 0x3de0008979172e 0x2c001810104d9 0xbac1a98a130182 0x188c0e38301041e))) (q (q (w 0x1bbc0e98df31d6e 0x2fc081808b01ee 0x4072001c93d0062 0x83a045d0090f0a) (w 0xce41ed8301009e 0x13e0ef83ab023e 0x3a44938375115e 0xc1ac893d0062)) (q (w 0x21b40658996817f 0x1efc66e882b04d6 0x1bbc0498433124e 0x2fc1ba88af03be) (w 0xc4000897912d6 0x24e0018359127a 0x9d41c6822515fd 0x1bc404a8237081a)))) (q (q (q (w 0xdd4457809306b2 0x15dc018893d0006 0xc0c35c800112f2 0xf1438d83ee8127) (w 0x2e6478587d909a2 0x71473a89eb1466 0x4e44ab84fb0a2a 0x1ae42bb83750062)) (q (w 0x1da43a287650606 0x25e44d180930116 0xd844cd83730002 0x13c493408b8006) (w 0xdd445783590116 0xc6018893d0006 0x24f410483b31009 0xd641ba88af0062))) (q (q (w 0x20c7dc40038006 0xe5c680028063 0x13e1f9868317a1 0x20e0dd822b1469) (w 0xae416d820508cd 0x2cdc47985890fe6 0x231a045c3690b5a 0x1dcc53489d50d7a)) (q (w 0xd145448f6e8127 0x30620c82b4817f 0x342c2828f2718b9 0x32e20c84fb1d0e) (w 0x22bc5c680971279 0xc0c00189851dca 0x25e0008979124e 0xb7c4cb86190181)))))) (q (q (q (q (q (w 0x21b42c384c900e6 0x1bb45d0830f0b92 0xbec02640c18b2a 0x25c001898504ce) (w 0x1262ca80488007 0x13649f80231125 0x25e44480231269 0x3682074c2dd1109)) (q (w 0x8c49740f795d2 0x4a42ad40239106 0x406517812f145e 0x114a089c6f701b9) (w 0xa0c06d41238c9a 0xc9406dcd5f03c6 0x1bd40148005025f 0x4f422185470de2))) (q (q (w 0xc49885b10272 0x50e000891b0002 0x33c038882d0149 0x219c1fd861506ea) (w 0x44c0f78971114a 0x110c2a381430d5a 0x1bd409e85b10de2 0x144b981391262)) (q (w 0x2e3400180290002 0x24c41ff813c814b 0x2e3405280010006 0x33e00280da814b) (w 0x4e42d885470052 0xc09e84430002 0x1c45d340db8de2 0x10642e783fb0c2a)))) (q (q (q (w 0xec45588a910aa 0x1ab40f78b110c9e 0x1b3c35c80db01ba 0x1bc40528029000a) (w 0x409c85b10a8e 0xee001813d0886 0x1bc468385b906e1 0x185403883a881b7)) (q (w 0x21bc58884190b9e 0x36c4cc8991112a 0xec06786ad03de 0x16c437884430a8e) (w 0x4e40028001027a 0xee05280030052 0x270c2ab83571369 0x1543e78913127e))) (q (q (w 0xa449985070622 0xc01d80a509f6 0x37147c885cc80ab 0x335c497853d09e2) (w 0xc00289372036 0x244c1818ee5113a 0x1c602a803b014a 0x1f5420c864d1b61)) (q (w 0x24bc2e786150f9e 0x2a1449a8b2b183a 0x15403883250d5a 0x1401d892b126e) (w 0xee05284fb0006 0x17dc4f781ab1435 0x6b43e781031226 0x39d459483110aee))))) (w 0x24cc49b86b90a0e 0x1b9c37986f5127e 0x1400084fb0076 0xee5c680a50006)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761333),(1,2031669),(2,2040039),(3,9408825852231861542964),(4,14631420108),(6,9408623190248964653096),(7,74961702841850857367634065),(8,140750441652264),(9,77380403053824954267607197),(10,100609676443681),(14,7181238336),(15,12953264180),(16,8412152194057900466201),(17,1121506263210393624),(18,689131016531509288),(19,1121479874931236888),(20,16712015912),(22,77380661330765482903134408),(23,7674624745370176069774),(24,1116976830026489993),(25,5192925802200968668576968206811337),(26,123155570753623),(27,59243416400315122732539956),(29,3557097497),(30,7674683292164526555269),(31,9187379374190242471977),(32,7932924180250266927136),(33,74961444497329386017726473),(34,8191178624776166097041),(35,9150566931600166232104),(36,140202833535133),(37,70124560519167615516966952),(38,1144051203006005272),(39,1148538315530027191),(40,69521425946093487897444506),(41,9445881510101060649143),(43,70126183936238790938525736),(44,1040449721154461736),(46,10330320810210796642311),(47,10330568516987066195975),(48,106115556941876),(50,1261025489527644165),(52,17614360272525975852597914959968706585),(60,79723788034088),(62,77078171598920747150672017),(63,15101075508),(64,9150490370406500933672),(65,3579091736498079801373),(66,79723788017704),(68,84121834528808),(69,3579091724402310848544),(70,110510113595432),(71,84122371432488),(73,144295842289536806560234485349711916400669),(74,110511187370024),(75,1121521658252230680),(78,1117016417076060224),(79,968382781804240968),(81,7674624745369370665000),(82,5771796505),(84,9408699751442496397364),(87,8412534992879535693865),(88,1585320401457127453),(89,631424380373024951038085087284),(93,10330613544186575724551),(94,9445746394416664912029),(95,3726634156193447600181),(96,347129224891313467926438984385975326007337),(97,77076695566629534834950196),(99,140754602877100),(101,1416241617112322296214252633592421654844293126),(102,17614380569790859901905925911171276806),(104,38386973747395288766013469),(105,454911395147194409),(106,391829112177737745),(107,9150598488687287804054),(108,4501460453284643151904),(113,1148554259925115073),(114,136896043286552),(115,24483625863555102978187268),(116,14362001432),(117,1261038134985170951),(118,9187514432701644316713),(119,842259452048605331),(120,38387896273766103323918406),(121,84122639949876),(122,86321663205428),(123,257511174986999934456613183496),(124,86321931657268),(125,84122639835188),(126,86321663090740),(127,9150485837117039239190),(128,17114259588),(138,1044930230432989224),(140,100615381377064),(142,1720444883556638767),(145,4605550351244027226046816770641071669518975001),(149,1013428127350202518),(150,122418386500268763622981636),(151,633895426298168039177720356904),(154,118209782013992),(155,463922444504809545),(157,12483674284),(158,16711688264),(159,574474001664461020513143545988),(160,12953575596),(164,3800421137434477273095),(172,869298644212678696),(178,110510717607976),(179,8191345273908451582099),(180,999920078253678749),(181,1491011),(185,3800484172986658922518),(186,103915527053364),(189,67103057689934427164221585),(190,140204377366732),(192,8301958157414907936913),(193,8117414157133615882292),(195,66497856775238581174181940),(196,14130777953351474946080),(197,391848905400360985),(198,1824144770491006980),(199,15101288605),(200,548888),(201,983027757818548724374880436228),(202,7969930299079226761256),(203,14314894102872073764880),(206,106115557081140),(207,1013431426018943109),(212,1040450275608486041),(214,9371909865325208543285),(217,1116978479695929377),(219,123159664394264),(236,14056905430107952029764),(244,136904298405928),(245,8302034753246343667857),(246,1148541614803321047),(248,1117012568382734481),(250,14942785995908504469570),(251,1148541614467260561),(252,8707732500884695056524),(256,89464348029149190027550728),(261,436893148883984413),(262,10773132750418941878276),(263,12953534641),(264,95118829191208),(265,70125113921494776686878760),(267,90718635196456),(268,15503581224),(270,4501442447133477412889),(271,774709854475821097),(272,77077212075463598836686900),(273,9445746397714998370461),(282,7969700589106730508421),(283,15638011944),(284,11437445230550092996630),(285,2150158273491089243907087965470759),(286,100617059360808),(288,127005338173480),(289,100616522227752),(290,127005875298344),(291,127004801294376),(292,38387896201692564689485856),(293,221503179748896552821810667200773028790842199589986322),(294,819750800901324841),(295,1035923583015108649),(296,1035927981061619753),(297,1035927981531652230),(299,314468809722755134034704408601),(301,22817759300),(306,9445881514501724569745),(308,463926292795432982),(310,905311496300560519),(313,118761685901447),(314,1044931881714384936),(315,1044931881580167208),(317,1148544911525994536),(319,17614096561584327188257083269163991089),(320,38085074311363111413989420),(324,6288240255592839508152576035201046),(325,123709689569484),(326,981902929958609095),(328,13134550210374361554989),(331,1878056574849982500),(332,7221260807318735326679160785797124),(335,1013430876867469472),(337,140754603065551),(338,7708187255892936311700969948192797),(340,871612556682229075378530680857),(342,12483698833),(343,69824827269149),(344,15906668685),(345,1148515222295814196),(347,140202229817476),(352,210015244501039),(354,923348435066822791),(360,9445746381770133455005),(369,8301940143016330559528),(371,140203236188200),(372,8154397735417671721012),(376,12819292332),(377,11879686184),(378,110513871790215),(382,572013784035156041),(383,11879456808),(386,981871040161447976),(390,23690256457),(394,3726679192188110536721),(395,100615851245715),(399,136349710737540),(401,103365100077108),(403,572010484829003831),(406,8377402720568368475406257415856166),(408,783716505653289012),(411,8302034751047588880529),(416,104465886920851),(417,118209782341785),(421,1148541614467506348),(422,7969961797884983779461),(423,454903696686522376),(429,4401748402645823513273701432918152),(435,71637267464309880411791496),(444,1148541614467653789),(446,8191178622027387027601),(447,106115557072948),(448,9408875425917187055816),(450,103915459944500),(451,436894248193957910),(452,77077581195012451778035764),(453,65287897924442826694107176),(456,454916893846347808),(459,3416124),(464,8523364110197779636297),(466,3579091736498079760416),(467,436900847008841760),(471,122060287959172),(474,5792966772361092284561),(475,262474421489161483201370275844),(476,17114325164),(478,2109625644049759195789689912344598),(480,140204444344510),(481,628940642424331266672850813070),(483,11601851323299759088776049118920699274773550858265),(484,3449113),(497,140203236532439),(498,1013416031648342176),(499,348491517900018685580860841230456612692120),(502,1153047412447191216),(504,767554863178799545422083964932),(505,140754602909879),(508,13134550210374361784393),(514,10268893316),(516,7708187255892936298190171066081309),(517,46525130010742826557783018533422366745),(519,8301741982433502363700),(520,125358017388676),(523,3416151),(528,108202698242201285713911815),(529,140203705983071),(530,65139433208091310841994807934703960110),(532,968384434159108228),(540,1148541614467506329),(543,38387896246749454301323311),(544,1035945575865442438),(548,1585320400047841297),(549,140204444418088),(550,3539004),(551,32704756629011106798439131865541730459658440196162),(552,32987496554508),(556,1441256895997812796),(559,4665424676533369262663500282511401),(568,15053020595190753755202),(569,95118292983860),(570,33551455035463848864268334),(574,6936696433976699617332),(575,7748194937404992988558750296588350),(577,8782597827190084324398411068735513),(578,123709488177287),(589,70126110248360382553465030),(594,123709488177345),(595,140202833731774),(598,886471457437845056170932953120),(601,1002816060207492161224199684100),(602,9445881507353825190033),(607,572010483352584221),(608,15638257704),(611,8781663611061588770958),(619,262472305868950137102397882384),(620,12986944724889436946449),(621,871612556682229075378530656281),(622,7637857366808617689224),(627,127008023060633),(630,1876020),(641,4501446954581060010003),(644,454916893577576465),(650,69825498636320),(651,1000352270494106844473350889489),(653,8301940153461960220805),(654,7563957790077264994440),(655,11806353092076256960529),(656,2576128491667288936085707815362606),(657,105563585749045),(658,118208037281844),(661,463926291520200745),(662,1040455222470844551),(671,9150566955790159380496),(681,119860794851473),(682,7969898751338826735668),(685,9798992004),(692,8301741978034516303912),(703,8560329705424642711688),(705,7181353014),(707,140203236532443),(712,4095636594410358407207),(724,262463237633895815541051154436),(727,981897979001708685),(731,968358592548855860),(735,7969961801733610037300),(736,7969714099905276977204),(741,86321730314292),(744,1117010915356762244),(747,1044962114592628775),(748,9150598480989296730164),(751,846760851511083048),(755,169328347815977),(759,2039860),(764,1842030526073380910),(766,1153045214564941969),(769,972888031169290375),(772,38387896273750158727315488),(774,8458027278539772777923995492532268),(785,17181450397),(788,70126183859667699789512744),(789,767575114309623100191906381828),(805,1153045214564819101),(819,1648386740299874350),(825,99135717629532080812924953),(826,1148545463832142025),(832,463926290647785513),(835,8560329699926681919665),(838,102762605728309663215173636),(841,102769025321350853155880985),(855,23958691913),(858,1603340847884836937),(863,25502113852),(865,14351864157159685283844),(867,14020966714974589665325),(869,140202833682585),(877,127008023109782),(881,27986010172),(888,12953460776),(898,1153027620231151761),(900,1751958533056086060),(901,1823994134176776196),(902,123622995561076170835623961),(906,1769972931565568044),(907,10134208599),(908,31435650338658765123092488),(909,3547445),(913,4685968444562810036279),(915,140202162446502),(916,454903697290559513),(919,2695489),(922,3547417),(933,3252517),(935,136899399024664),(936,22817726532),(937,25502253107),(942,15237402456538739040278),(943,3547433),(945,13134550210374361489413),(946,1783483730447679532),(947,14499618272979467206722),(948,1819512527466643500),(950,32038674262801896899411984),(952,17114521793),(953,14942340130748496445506),(955,255044968012293734397450125334),(960,572010485298741280),(962,3137847),(963,1261043632543309841),(965,3547447),(969,10331293683938851291161),(977,3547457),(979,486442091439161376),(982,3252585),(987,3481929),(991,17114341471),(992,14610298737421724516418),(998,140754602934479),(1001,68010268680581851062206621),(1007,572010484829044801),(1009,59485508650031222213458178638443257922),(1012,3800421132486674948118),(1019,3514721),(1025,3449189),(1026,104466222637213),(1042,534850852578093884880194838592),(1043,1860020734655873062),(1044,126037490032514844821200937),(1045,140200686092433),(1048,6308945942),(1050,4685896380920317272089),(1058,13245230645675735433224),(1118,1148545463630962895),(1123,549492485215731741),(1127,292768063391211537),(1131,436893148883689497),(1138,4685909895567288541209),(1139,13208364209366676987945),(1145,3579091724402780667936),(1151,628940642424331268322118254734),(1158,549494685379928124),(1189,37385543032854),(1191,37385543032840),(1194,70126110225834137407889544),(1198,3416132),(1210,2150098843603716459575852614696964),(1241,210015244501054),(1242,188022797295638),(1244,27985223757),(1246,15385071003414905258044),(1249,3383639),(1251,3383607),(1254,3416445),(1258,14905446628856175190060),(1263,3800421132488487018521),(1269,2785367),(1271,3383679),(1274,123709488152729),(1282,119303454654488),(1287,9408695258289840373905),(1288,311992929939422362203222278210),(1290,3579091736498884837398),(1294,9150634525732254580777),(1303,17114259606),(1304,3416405),(1305,53332622852176),(1306,3579091736498885148704),(1314,3449173),(1320,3137857),(1324,140754200109209),(1326,463926292795433001),(1328,8191061518541202309262),(1331,491573),(1332,262470492037476332793191841836),(1334,136902620020788),(1341,45082124427286),(1343,549496335922503757),(1344,140202229817497),(1350,119307279974472),(1352,11806353092076257116189),(1353,55530236583977),(1359,3514709),(1365,3383655),(1370,13208332683068834390054),(1371,9445804950009255952581),(1386,1860040527677186103),(1389,11437553318590417354790),(1400,311994441502525245713119985710),(1402,3449175),(1403,4685864851325416120375),(1405,3449161),(1407,38387896201690914952200230),(1409,3991983132392807325053001755908692344842821636),(1410,14429904959),(1414,549492486222348320),(1417,2576128490155799620174094440783916),(1419,11806488200064608370720),(1422,4686022487209387999264),(1423,8523368657784785150088),(1424,210015244632126),(1427,3210048754887929675801),(1431,25502408764),(1438,1950106471098482713),(1442,1153027620231151773),(1444,486444290596741180),(1445,9445804950009255952588),(1447,1441187618107924505),(1452,120411020517526),(1455,12953510038),(1458,186923755389001),(1470,96718751479049957876768785),(1472,8302034753246813757597),(1475,3837377678728076271624),(1478,532533),(1484,8188166226),(1487,8560262142083443753095),(1490,27984953404),(1492,572016532814282784),(1495,314468810017979604806708379654),(1496,2398355975300804952081),(1498,436889300391632913),(1501,136354073288905),(1503,18858262596),(1505,1585320401456832537),(1511,140203706269879),(1512,140203706245310),(1515,571992890830938144),(1516,3726634156192776396825),(1518,11806353092076122742801),(1520,86321730322579),(1524,3579028674008131698720),(1526,1711434935657340997),(1528,3800421132487614603289),(1536,936844940499099784),(1540,36876074875914471537483817),(1549,369312763308326920),(1555,314470321470415540720478142508),(1560,99135754568056224505733137),(1561,14647012062339038109700),(1567,1261061224729354257),(1569,257511175503540295367743766536),(1570,186923755462729),(1584,3481957),(1585,972865490711134341),(1593,22885122156),(1600,7674638256168252801159),(1605,127007486189734),(1609,633902378285713624794976723096),(1610,140200686051478),(1611,8781650092566125265041),(1616,17114259609),(1625,1153061708984205414),(1628,572010485097414688),(1631,1396149973036507155),(1632,136353871831094),(1633,1585336894333083680),(1641,62870636594536924620849285),(1648,869298094457880736),(1649,3137817),(1652,140754602934447),(1655,25501851677),(1656,122408425186410819356295234),(1657,136353871487108),(1658,1720444884831576111),(1659,8781650092015966797969),(1664,14094708658021262041135),(1666,262470492148165809933201719312),(1668,140202632290487),(1670,1396146124343336982),(1672,1117016417478754461),(1673,25501900859),(1674,9408902454111484059824),(1676,119688342092277903713206338),(1679,1261030437799796741),(1680,12544263407213568114692),(1681,125907840344228),(1690,1071984270166909129),(1691,140203236450505),(1695,1441221704109482016),(1697,31133566412661804285370376),(1700,140203236507838),(1702,17114521783),(1703,549494685379960905),(1704,10367538570177045381128),(1705,1153061705292939440),(1712,14905446628855839596585),(1715,1117003218775326857),(1716,1585320400316006417),(1717,74961075566961964667256977),(1720,17114652897),(1725,1720444882952658999),(1729,70126110225837986101665990),(1730,53332622852128),(1734,8191327264457543311495),(1739,572017632325910560),(1741,936844940499099788),(1743,871608923411475773052359835680),(1744,1441187617638162449),(1746,886461786031288140784654999584),(1751,11437445232199360462895),(1754,1441187617906565137),(1755,1116978478018347073),(1757,140203236335814),(1758,22817841157),(1767,1261030437330010117),(1781,136904567431384),(1787,463926293265309769),(1792,22817841225),(1806,188031454339094),(1808,436899197472735254),(1810,9445746397715669524640),(1813,15237433991081979469849),(1819,436886549196644374),(1821,1585320400517308441),(1829,7563957791726800871560),(1833,571992890964967453),(1838,68010268698597898839072796),(1841,31435650307130816536387592),(1845,571992890495205405),(1846,70126220946839223790018693),(1849,118210252169369),(1850,69825498636310),(1856,8302034751047790600349),(1858,571992890495336477),(1862,11437553318590417354774),(1864,8302034753247350726816),(1865,8302007697010741919892),(1867,127008492937351),(1881,8191210155471317213326),(1888,13134550210374361751588),(1890,454899299512557600),(1891,31133049917338539434254358),(1898,486424497105379345),(1905,15638257736),(1907,1585320400316342304),(1915,122060287959187),(1918,2576128491667288936085707345477676),(1925,14647106643980540108804),(1928,9150557926050648621188),(1932,3137618),(1935,1000352269719158940293994381341),(1936,99135754568063921825587268),(1938,1387164214124494889),(1942,119687567288493311217205314),(1950,572010484829069367),(1962,96717644530288697423372305),(1963,17114603703),(1972,25502253147),(1975,186923755429961),(1977,14905541226988472623148),(1980,13208422760010325221414),(1987,186923755389005),(1991,1711434935388610605),(1995,14093884496544365289527),(1998,106397868774995850321723408),(2010,104465886920839),(2011,1860056471401119795),(2016,53332622893088),(2019,229254953058377),(2020,12101532538946816909380),(2026,1531282152657330182),(2031,125358017388685),(2045,9445881510102470025350),(2048,16710983780),(2055,229254953058381),(2059,14905446628856040898589),(2060,1585320400517603353),(2069,136351724003460),(2078,1117002668414541833),(2080,1013430327178879126),(2083,31435871731111196889522201),(2085,11806208971389616332832),(2086,31133566403654604560670725),(2093,194065949990917),(2106,140204444295321),(2116,2924897),(2121,436900846740152345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755665 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5240838baf026d 0x15627d87e913be 0x1c65f886ad015d 0xec001800501d9) (w 0x2940018071015f 0x5cc49a40718076 0x24dc489810d0d5a 0x1c409e80a5000a)) (q (w 0x1c65c6803b0006 0x33e05282fd015d 0xd841b987090f8d 0x1984533848b09aa) (w 0x2e6451981bf0cc6 0x13ec28a81ad0d72 0x14000801d126e 0x4f405285770d9e))) (q (q (w 0x22a067c003019e 0xec2bb80cf0382 0x400402a408b814a 0xec00180af1526) (w 0x2f42914055814a 0x1ab449a803301a6 0x18e427886f30a7a 0x15409e892f1266)) (q (w 0x1b3c001803b000a 0xce5c680a50116 0x15f4330841f01e1 0x1ab431188a880ab) (w 0x20a44a6408b8dea 0x1bd435687b300a6 0x24ac4ad86730c32 0x29400283e912a2)))) (q (q (q (w 0xcc00180710076 0x334045803e817b 0x400430c84190292 0x110c05e8a93015e) (w 0x29427d803b0006 0x87c0438464807f 0x348c20382f90882 0xfcc00483ed058a)) (q (w 0x1400083bf0782 0x1b9c31c80710076 0x2c0a038c4f50006 0x185c2e78f250ec6) (w 0x994038865f126a 0x30fc2f3885f09ea 0x1cd438d8aab18c2 0x22743ec87cf0faa))) (q (q (w 0x7401d806913d6 0x1b9c49786391256 0x4f449b8033127e 0x2940018005007e) (w 0x11845cf8ffa803b 0x1ab449a852b07ea 0x74499853d09e2 0x24fc49b86390dce)) (q (w 0x401f813d125e 0xcc001803b000a 0xce3568002803b 0x7201dc571074d) (w 0x1ab404b401d971a 0x2aac3db844e807f 0x1f3c3ea85710aea 0x106430a8b651bee))))) (q (q (q (q (w 0x13ec0c880e5012e 0xc3568b8d00d3 0x400e80e91e7a 0x7401f800280e3) (w 0x37dc2bb8068807f 0xc072803f0ba6 0x1a6000801d01d2 0x243435c8ca11331)) (q (w 0x222c49080331312 0xc03884fb000a 0x74074806906d2 0xcc4c8408b8002) (w 0x3a404584190fbe 0x296000801d00d2 0x2943568ca1123d 0x7400180710e9e))) (q (q (w 0x194440687e280e3 0x2d245d285710aea 0x1f7c03883fb1bee 0x1a41b4808b0832) (w 0x7407484fb0322 0x2d7c43d40698002 0x22241348103025e 0x3a443e86f10066)) (q (w 0x7a444580290de6 0x140008069036e 0x222405f801d0006 0x6dc0f480e90066) (w 0x74001800100d2 0x2ad47e3880c8053 0xa443d833f044a 0xcc44482690206)))) (q (q (q (w 0x13ec00281e91116 0x7403481b701d2 0x25a002c0030002 0xc072803314ba) (w 0x400e800501d2 0xc0138005971a 0x2e3401f4027803a 0x6bc38b838a8053)) (q (w 0x15dc1578515113a 0x3a409e844b009a 0x1401185430002 0xce0138003003a) (w 0xcc07286810051 0x3a401380350006 0x2092014c001003a 0xa448940338a86))) (q (q (w 0x145444e81af0066 0x3a401a813d055e 0x1401180270002 0x132014c003003a) (w 0x14011802920ea 0x2e34013801d0006 0x7452c80228053 0xc01386f3000a)) (q (w 0x34c4b140238052 0x7a42a080051bd6 0xda40148003004e 0x400e80e90046) (w 0x9c01486f314b2 0x8f419d40018006 0x16275828a8007 0x4aa00ecab708c9)))))) (q (q (q (q (q (w 0x15fa011c1330fa6 0x156a013c4c1012a 0x42f7402980ee 0xd600084ec8067) (w 0x7c201fc00100fd 0x23fc0b18c010a3a 0x1360e88a610786 0xef2034c9c70659)) (q (w 0x8b476386a70d52 0x22431440718832 0x1a8c41340778ab6 0xdbc46383d10f32) (w 0x2104152407f8376 0x22e3b782e08113 0x30a04bccc30815 0x39d2052c0010396))) (q (q (w 0x19bc15140af821a 0x29140758fd4817b 0x1b24226883d0e6a 0x1fdc7738096817f) (w 0x7043ce87a10792 0x1ec043855a812f 0x131c2da869a80f7 0x322c12682cb0586)) (q (w 0x19ac26f852d085a 0x30e0008384810f 0xdfa066c00108e5 0x419140cf8002) (w 0x36e000847c81a7 0x3ea06ec00101e5 0x410640e58002 0x3b6000817481d7)))) (q (q (q (w 0x1492078c0010339 0x401040f38002 0x3ee00085548043 0xaca089c0010b6d) (w 0x42df412b8002 0x4de00085c0825f 0xcc20a1c0010b95 0x42ec41458002)) (q (w 0x52e000840e8293 0xa6201bc001006d 0x4536414d8002 0x3d600080f482b7) (w 0x18207cc00101f1 0x411040618002 0x3f600080fc82bb 0x61a0b6c00105d1))) (q (q (w 0x400f41718002 0x5ce0008216803f 0x2ca0bac0010305 0x400a40b38002) (w 0x5de0008210802b 0xb8a0bcc0010bbd 0x400641838002 0x61e0008388801b)) (q (w 0x12a08ac0010229 0x40ac404b8002 0x2a600080a882b3 0xa2000c001000d) (w 0x1e07c8151046a 0x32a014c22d00d1 0x8b435c8055072a 0x1c4087811109f6))))) (q (q (q (q (w 0x3740a940558c32 0x180c07d84050ab6 0x1c60d98e6a80d3 0x12c457840cb915e) (w 0x3ee34f8f790c02 0x325a087c0fd0ab5 0xcdc0078d110cd6 0x265c436856f09ee)) (q (w 0x2fc45d888350826 0x25ac0658257021a 0x4e44cd89790a96 0x3444649400f872a) (w 0x446376838d094e 0x13dc382816d0bf9 0x2142b441538df2 0x56e0ad896a810b))) (q (q (w 0x156a0b6c0331121 0x3941a6419181ba 0x1a4c2d94199875e 0x66e39587cf0fe2) (w 0x6760378d510f0d 0x36da0d0ce53115d 0x13c5dd41a381f2 0x7c49e404f877e)) (q (w 0x33044bc41a79122 0x6940b183048357 0x72c09880b500f2 0x4c61d0855a80f3) (w 0x25520b1c3cb0495 0x55406e80e50852 0xd429c8237012a 0x31144dc847e834b)))) (q (q (q (w 0x1a1c58f41ad9462 0x17440b9807704ee 0x69411b81250236 0x55a092c539012a) (w 0x2df443681d10122 0x6c60908539124e 0x2b6c209809f1f6d 0x6c43cc89c70052)) (q (w 0xe542738997045a 0x4942218985124e 0x139c4cb409f9122 0x263c092809f0c2e) (w 0x64204fc0351122 0x3840a780b50056 0xbfc0e8808f01be 0x16cc22484c910da))) (q (q (w 0x2244090898f061a 0x3e41da402b806a 0x22bc43680df81e6 0x48401581bb0386) (w 0x1a847e3402b9122 0x1cbc61841b18fe6 0x18c34641b796fa 0x1e6c62180171462)) (q (w 0x2d41ea82270ab6 0xd7c0268d610bf2 0x15bc2bc877308e2 0xc43c0839117ae) (w 0x32e44cd816b01e6 0x6dc4368121072a 0x2244493898f07f6 0x16b200bc0350d9e))))))) (q (q (q (q (q (q (w 0x22ba031cb1d0362 0xe5400b81b1897e 0x2bfa00bc02b124e 0x81c35484ff12ea) (w 0x273414b85051a26 0xe546bd88491462 0xab20dcc6b907f6 0x2840bf835b02c2)) (q (w 0x2dc05a80ed0ab6 0x30240dc856f009a 0x48401880070d72 0x6ec45780f301f2) (w 0x6dc4368017035e 0x266c493816b0056 0x263c1fd88910d9e 0x3cc0984017806a))) (q (q (w 0x186c5eb835902f2 0x263c30a89971122 0x3cc1da402b806a 0x1360e1886d0242) (w 0xae44880f90056 0x642050c1bb0a11 0x74413b814f02e6 0x21b417f808f00b2)) (q (w 0xac45781210142 0x184c30d8615132e 0x22444c78927002e 0x261404f896b006a) (w 0xae07c804c802f 0x82c2ad84c91901 0x7440a780dd01ca 0x1e02026c2ff011e)))) (q (q (q (w 0x4b202cc1c1072a 0x40643b2876920b6 0x265c26485cf087e 0x11dc2088e9708ca) (w 0xd7c1b686b91336 0xe44c781c117ae 0x197c00e4039806a 0x27bc01c8f971776)) (q (w 0x3f40cd84290ab6 0x1ae407981c11336 0xb64304401d806a 0x2adc243865f14d2) (w 0xe45dd84650822 0x266c0b584290ab6 0xdb435c83951972 0x249c0e08bd706be))) (q (q (w 0xb643064039806a 0x70480c8be90fe6 0xe40b980d2813f 0x1bec5eb8359003a) (w 0x15bc0b282370382 0x20443680590af2 0x249c367896b01e6 0x309c30f401d930a)) (q (w 0x346413f87ad0c12 0xdb41af809f09a2 0x70465c86b917ae 0x21b402c8579072a) (w 0x5ac00e80f30102 0x249c4c2898f1336 0x21b200ec03512d6 0x338c67a4039808e))))) (q (q (q (q (w 0x34fc2388a690e1a 0xf5414986b90722 0x7041ca809707a2 0x266c0b580630af2) (w 0x249c1ca81c11972 0x261400e8035131e 0x1c2c82d8d68803b 0x7041ae901714d2)) (q (w 0x7041e380d0808f 0x38da02cc39511ca 0x11c53481090802 0x136a023c36b06ba) (w 0x1e8451883c90fee 0x65a031c79b0f3a 0xf546808709008e 0x1641ae836b00c6))) (q (q (w 0x66c4e389ef197e 0x7445788e50af2 0x5c01081c11972 0x266c4c78985072a) (w 0x24f401a816b124e 0x374072855a802f 0x49c29c809502aa 0x5dc09d401d826a)) (q (w 0x37408980d306aa 0xbc2023c1790ab6 0x3cc19e855b019a 0x37a02cc1350266) (w 0x1344364097824e 0x3b41fd88af0142 0x4d400e804712d6 0x39cc093898f127a)))) (q (q (q (w 0x7601a88910686 0x25ac5468d6702a9 0x7f44368be1062a 0x263c07c8145012e) (w 0x744488343024e 0x39cc1c681b1006a 0x22a00ec93d1122 0xf4c08e8cf10192)) (q (w 0x2c343cd8849091a 0x1ae41b7839708a2 0xbc4122828f132e 0x2394099833d067e) (w 0x8402c88af160a 0x255c4c28015003a 0x5c1928583127a 0xf6a00bc979006a))) (q (q (w 0x7603081cd0282 0x72045c1730ab5 0x5943788237022a 0x2fb4286409781e6) (w 0x114204fca31139a 0x43a04dc3770136 0x2b40fc40b581ea 0x9cc5ac86890012)) (q (w 0x3342ad804b19e6 0x3cc2a6828502ee 0x18404b801d0022 0x3b9a008c6f1003e) (w 0x21b200ec3f92112 0x13d40968c3300ba 0x1a5c3b487651b7a 0xe641cd87351462)))))) (q (q (q (q (q (w 0x193c329865f0d4a 0x36143c087fb0fe6 0x255c5e18ba91b2e 0x6d44c786b91336) (w 0x34d44cb404b806a 0x29a459086630cbe 0x8dc4cd89571626 0x193c07585e280bb)) (q (w 0x1a5c2e780991006 0x197c23a8451107a 0x2c8413e836319de 0x1d2c04d8b1300ba) (w 0x132453f8d191a0a 0x263c35c899b12ae 0x15e42b98443036a 0x1bc445782370096))) (q (q (w 0x25e01a801f1122 0x10041bb836300b9 0x1ae404b88d7043a 0x12c2bc8573131e) (w 0x224437888af046e 0xcd204bc035003e 0x1aa45348b130462 0x33bc68c83771866)) (q (w 0xe5c6de85071a42 0x1e2c51889cd1372 0x15e42b988511092 0x1944639850c815b) (w 0x26461940b78802 0xd8c2f98451066a 0x2c4c02e8b210612 0x1e0c3f98f9d0136)))) (q (q (q (w 0x6d404b809f0c3e 0x34643d680ad0886 0x1ae405b87670f92 0x12c2bc8573131e) (w 0x224437888af046e 0xd44ab899b003e 0x28c67985288097 0x15bc1ac83db0282)) (q (w 0x1fcc4208bc30d92 0x28c454f84c903ae 0x142470088d710da 0x12c4b5854d07f6) (w 0x1bc400888af036a 0x263c35c801f1122 0x846608035130a 0x7c4488979130a))) (q (q (w 0x2432008c035002e 0xcc008401786de 0x12e01a898e8023 0x17600883271279) (w 0x24f449380150a29 0x3ed202ec05d0022 0xcc02e40978486 0x2660c482c080bb)) (q (w 0x22ba04dc01f1121 0x2014107409fa126 0x27c03081cd19c2 0x26c05789270756) (w 0xcc02e80110aee 0x22a008c033130a 0x69421880570236 0x13c40ca8237012a))))) (q (q (q (q (w 0xcc4c740578a6a 0x10ac0cf405d806a 0x3a0414f855b1b06 0x13c429881cf01e6) (w 0x189c045c035090a 0x55c63180248137 0x14d40ea8121025e 0x9c02b409f8022)) (q (w 0x15e11b808a804f 0x6a46888e910011 0x21b416f8d43132e 0x3cc0a8800700b6) (w 0xcc29a80f92082 0x104c09081d50b1e 0x664436400793ea 0x1c4578e8505be))) (q (q (w 0x4429a80330b1e 0x3a4a003c09f00ba 0x49c58281a101f2 0x4429a8927002a) (w 0x3a40b680070066 0x27e01f8010800f 0x5b400f80331279 0x1e42ad4007800e)) (q (w 0xb7c58b4079810a 0x163c02b4085837a 0x189c736813e80af 0xb42051c4f10a62) (w 0x1be40f3806107ca 0x15c06540ad8de2 0x21202bc1390022 0xccc43689c70f32)))) (q (q (q (w 0x35c116851b0206 0x265c2ad8e250d1e 0x3cc0e7808b1d02 0x15c2c784850136) (w 0x14c409c83950196 0x4404e801109e2 0xfec81e894e80af 0x163c03c408592d6)) (q (w 0x6f4042407981e6 0x15c008807910da 0x17400381390196 0x120c3ec850c810b) (w 0x2fa04dc6b901b2 0x1ecc0b181b91f92 0x4144ae8c090eae 0x26c192816b0d72))) (q (q (w 0x1b1c144409b87f6 0x1e8c3c58735139a 0x16a204ec8511092 0xccc7468dcf0402) (w 0x6b43c1872d0eae 0x442d3809b013a 0xe544cd816b0d72 0x25ac042832500ea)) (q (w 0x15e02e800700ae 0xcc02b809f1279 0x163c298802280af 0x1ca44b54023839e) (w 0x5400880590046 0x8e4938cc1127a 0x8c457836f0081 0x249c660893d002a)))))))) (q (q (q (q (q (q (q (w 0x17400380570066 0x4c30d896a8047 0x1b12009c6f9015a 0x6f44a740578ca2) (w 0xfec03c886d207a 0x163c045896b0c36 0x1c0088013127a 0x4e011861300ba)) (q (w 0x249c457813900e1 0x24f40d9836f0082 0x4400988af007e 0x1e01980070272) (w 0x1e003803312f1 0xc7c0a581430049 0xd64486401382f2 0x440c1815b0026))) (q (q (w 0x224435c84fb00ba 0x28140344013800e 0x29145b2889112d6 0x22bc1b78b2f107a) (w 0x442d381d50026 0x13ec448801f127a 0x22ba009c05d000e 0xc242c84017802e)) (q (w 0x27bc74683331642 0x2c82011c395138e 0x27bc3ae83330bae 0x17ec5904025938e) (w 0x271c4f7875d0666 0x1dbc28b82e08083 0x3e1c2908773079e 0x1e6441b87cf1f1e)))) (q (q (q (w 0x43402e843f0082 0x15f427d86b9072a 0x16600388350af6 0x1a62f985f1164d) (w 0x214477e878b0471 0x15c0348f970e46 0x173c02088371f1e 0x17435c8395021a)) (q (w 0x164003883509f6 0x33d43c28d0c80b3 0x35ac2b1817480d3 0xbfc0e784f10a7e) (w 0x3dbc4b5407190da 0x1a458b81bd00e2 0x36dc00883590a42 0x1f3c3cc883509f6))) (q (q (w 0x1304012883700ae 0x266c4ab8059132e 0x4c35c810d072a 0xb82038c05d000e) (w 0x1ae41e7851700d2 0x1dbc1ca8007021a 0x15c7c7877300e2 0x13040128799106e)) (q (w 0x15f42bd8059132e 0x1740868395106a 0x1c35c89571336 0x5cc81540138026) (w 0x25c05a80d3067a 0x9400180ec804b 0x40ac08c80b48007 0x5dc06180cd01a6))))) (q (q (q (q (w 0x4c493800305e2 0xe00384fb1b6e 0x44001803f1279 0xe3431581408007) (w 0x3b8c043401382a6 0x3e3c6898c26804b 0x10202bc6b900ae 0x15c41b80290a22)) (q (w 0x344401289970c2e 0x3e5c2b7857b1cba 0x1ae44ab805d0dae 0x224400f893d072a) (w 0x22bc0038003124e 0x3c64008896b09e2 0x3c2a012c00709f6 0x1d7c011826300da))) (q (q (w 0x89c5b287d90f9e 0x1f0423a827905ae 0xe5436b8f970af6 0x1ae46a78af70c36) (w 0x9402a805d09f6 0x266c493801f127a 0x255c00380031122 0x21245188f6e8047)) (q (w 0x1c02e80250046 0x1447ef84628047 0x15ac34b855d0c4e 0x38426e84a30562) (w 0x25ac502809103d6 0x13dc44881d50b4e 0x15bc32f890d006a 0x21b44f786d71f2e)))) (q (q (q (w 0x2cbc16a82df106e 0x8c0b7836f1d0a 0x44493839509f6 0xc02e86b90a1e) (w 0x224400f893d000e 0x2bec11d84528047 0x1b5c15f879d0af6 0x294462183d50c12)) (q (w 0xb7c19e838d07aa 0x16c00a832510da 0xc418b8016804b 0x186c1fd8d4f004a) (w 0x47c0d1815b029e 0x8c27d814903aa 0x224400f893d0d72 0xc003805d0022))) (q (q (w 0x6040b340179336 0x34446b580f502be 0x6140b485ae8047 0xbb415680ed02c2) (w 0x197c67b8d110046 0x104c7cb886d0ade 0x13c404e8bb1106a 0x32c0e7800f04ae)) (q (w 0x143c00883950d72 0x43409c899b0006 0x3e0038017124e 0xfc414781411689) (w 0x1cac3f28dcf0f16 0x4344cd8e2b136a 0x8e03080110df2 0x28c48078dbd076d)))))) (q (q (q (q (q (w 0x8b428183330f06 0x4342e78617208e 0x19ac5a5402589f6 0x344401289970c4e) (w 0x15bc2bd8b810446 0x266c00180070046 0x1ae437c8927002e 0x13c402e800f127a)) (q (w 0x2d12011c0350022 0x25aa012c0610df2 0x941c6802317b2 0x24f4493800300ba) (w 0x5c0038011001e 0x15bc6e780128047 0x20c43c5873510da 0x22bc4f587d901aa))) (q (q (w 0x434007893d0046 0xc0038011124e 0x64a007c0171336 0x2bd43b28d1f00be) (w 0x2144425835f0e6a 0x1ae404c89b30492 0x40ac0228d6a8027 0x5ea011c17102ea)) (q (w 0x40aa014c0ed0776 0xbc41be8eb3007a 0x8c68880b9005e 0x21b4009856f0052) (w 0x544ab899b119e 0x24f427d8db7039e 0x8e00884f1007e 0x1c2c2018bbf1a3d)))) (q (q (q (w 0x29ec27d810b020e 0x1ae406c84fb1ee6 0x2e1a014c05d000e 0x186c03a8d4f09ae) (w 0x8c2be857b12d6 0x36401488cf0026 0x24f400a84fb0d72 0x255c00b800f007e)) (q (w 0x442d380031336 0xe019800700ba 0x1e384874901d5 0x2242007c0030849) (w 0x1742008c979024a 0x16cc0a784c919a6 0x4e01580f903ba 0x4c45781210099))) (q (q (w 0x112443682ff011e 0x25ac1fd895d0fe6 0x25e4448804b0022 0x9c376802c8023) (w 0x25e400889850a6a 0xc2f689a31122 0x634210800e8023 0x273468987690e2a)) (q (w 0x173c5188dbd1462 0xd7c1c783d08027 0x1fcc256800e802f 0x173c6d280130e2a) (w 0xda007c1c1002e 0x10a414681730156 0x153c12d83f508ca 0x406426484cd1422))))) (q (q (q (q (w 0x28c44dc87f70b5a 0x5940e0880d1026 0x36d400740138006 0xf243fb82a8801f) (w 0x1e6c3ce87a11462 0x3e22181c1001e 0x284412d85db1ed1 0xc4dc89cd1462)) (q (w 0x9e1c98f548047 0x16b480c84cd0045 0x2ec39a87fb0047 0x28c46de818d1866) (w 0x5c01387650ed2 0x2ea014cdb50382 0x1cb403284b31866 0x9c3b487650052))) (q (q (w 0x9e0e08db5002e 0x1e6c3d087f70045 0x21b4009800f004e 0x5ac11b80f30102) (w 0x249c0e089791336 0x2612007c04b0022 0x25e44d1800f06f2 0x12ac073400f8006)) (q (w 0x16b414a80c50032 0x1fcc5a781471c76 0xe5c22880630e5a 0xdbc09c81b31336) (w 0x94c1094013915e 0x31c674842905e6 0x7b424d84311dee 0x163411b86ed09e2)))) (q (q (q (w 0x4c4c280350a62 0x12c2f68443001e 0xc4bc89a30022 0x1c642698038801f) (w 0xe044b580f30086 0x4e42f6854d07f6 0x25ac30a89791346 0x3c0e085a70096)) (q (w 0x284200cc0030022 0x1fdc35f80b1095a 0x1e6c3d08aab139a 0x8e001836f0f32) (w 0x28435782910ed9 0x2a445a780170726 0x64457836f0046 0x173c0b581c1003a))) (q (q (w 0x1854493899b0022 0x66025800f12d6 0x63c32580bd0011 0x268c4bc86ed0b1a) (w 0x660018019130a 0x252c0a686c30e91 0x6cc1a786af00d6 0x25ac30a83fb0032)) (q (w 0x4409c8927001e 0x3e02585cf02d6 0x45c0b9823700ed 0x724136814f063e) (w 0x46448809501f2 0x1e8c2ba87f30111 0x11346c28397153e 0x6ec01d84fb0a0e))))))) (q (q (q (q (q (q (w 0x107c041401986de 0x64457401d8aea 0x17b40b589850022 0x22444d186cb001e) (w 0x194c00340118006 0x3b0435a82330036 0x1edc6308ab508a6 0x1f3c3ea8aab15aa)) (q (w 0x106427d83fb0a0a 0x173c008896b0c2a 0x249c4cd800f0096 0x15d42668776800f) (w 0x1b3424481d88023 0xe1a00cc6510f4e 0x8e27d801b821a 0x9e0038927001e))) (q (q (w 0x268c376823707cd 0x16540e78003006a 0x62c4578027130a 0x1c09c89a30a1e) (w 0x3fc001800f124e 0x249c003810d0096 0x35344bc4007801e 0x3e00180071346)) (q (w 0x268c013cca11121 0x268a014c003000e 0xae00180070202 0x1b8411b868504ed) (w 0xc4d183bf179e 0x28bc08188310ade 0x268c0158173011a 0xae001800f000e)))) (q (q (q (w 0x185420c83fb0245 0x1f543db802b12d6 0x3c01489eb0f9e 0xc944ab898f0b9e) (w 0x4ea003c035000e 0x156c0bb821901de 0x2cc0bc80d30ba2 0x224407c89791346)) (q (w 0x1124436400f8006 0x2e9412087f3011e 0xfec007835901da 0x224469b896b131e) (w 0x268c4bc83e3130a 0xd40018007132e 0x91c1a88046801f 0x45413a813b1a92))) (q (q (w 0x15bc04782ff0482 0x1fcc22485ad10da 0xdbc0dd83fb174a 0x26144b5800f115e) (w 0x263c26083e31a6e 0x25e44d18007132e 0x3e01a80031122 0x5c1eb83930ed9)) (q (w 0x14a2014c36f1522 0x168415b8d490152 0x3c09c8d370a9a 0x25e4003899707c6) (w 0xa2015c0031346 0x2ed422883d7052a 0x22bc009836f00c6 0xf8c4c281c10056))))) (q (q (q (q (w 0x265c493898f1336 0x3c4bc89a3000e 0x1192007c0350006 0x16b420987f30dc6) (w 0xdbc2b78bbb074a 0x22bc6a48bd10376 0x90408a800d0772 0x13040078891012a)) (q (w 0x268c00389970cd2 0x4dc788400d8006 0x1124436808f03a2 0x15145b28a310fe6) (w 0x143c448898f12d6 0xd400784fb0b4e 0x249c0078023001a 0x1c6b88996801b))) (q (q (w 0xc00689851346 0x268c1738996801b 0xcc0018007001a 0x3600189a2800f) (w 0x1bbc11b81871aa5 0x33c1ee400f8de2 0x1bc437783b3018e 0x8e003893d001a)) (q (w 0x34003800f1279 0x270c3df89b4801f 0x3c4b58b650f9e 0x13ec003893d131e) (w 0x25e40868035001a 0x249c00381a70046 0x5643778052801f 0x3449e800f04f6)))) (q (q (q (w 0x3ea003c033000e 0xc351822d1b5e 0x89c03f400f800e 0x29a2011c0070726) (w 0x33bc36486bb09b2 0x3b544e687f70ca2 0x368416f879b0f42 0x1c0dd8ec506de)) (q (w 0x13d403d80a48053 0x29472585528057 0x1a016c1cb0256 0x844c2402fa096) (w 0x2242010c007006a 0x2244546800d1502 0x203201bc02112f2 0x199c53488e71372))) (q (q (w 0xc0038e210022 0x3c2c201904c8023 0x17e43b288230022 0x2f74762802f002e) (w 0x292008c0070386 0x1e6a01cc09109ea 0x46008803d882e 0xfe06d84a302e9)) (q (w 0x2f4433a81f50011 0xf52020c38d13aa 0x15c42ba8041007a 0x265c33486271f82) (w 0xb7c0e18ec50022 0x263c4cd803910da 0xd4003889112ae 0x7400c80928023)))))) (q (q (q (q (q (w 0xdbc01d8ec50046 0x345200cc0070376 0x7601a84f506ce 0xb54156842311e5) (w 0x265c334801d803a 0x21b404881d10032 0x6ec1b780230052 0x255c4cd8011115e)) (q (w 0x25ac01a8891131e 0x249c4c28037127a 0x19c12e4011801a 0x3c2c195875f040e) (w 0x15bc2d68a150ff6 0x5c1c687650dca 0x255c4cd851f005e 0x70c76282df0cd2))) (q (q (w 0x263c27d803910da 0xcba00bc035000e 0x3cb43a98f0b0082 0x176c20185710aea) (w 0x26e43fb87510b5a 0x1e844e38a31139a 0x3b1400b87990f36 0x266c01c886d0386)) (q (w 0x265c334861312ae 0xd4003898f0c2e 0x2440e8801c802f 0xdbc011802910da) (w 0x19a400b88af0376 0x22440088617132e 0x25ac4c789571336 0x249c4c28037127a)))) (q (q (q (w 0x6c01a8007001a 0x261449e803709f6 0x1cc7314011924e 0xc40164017800e) (w 0x5a000c0f90002 0x3cc000886d0386 0x263c30d83fb127a 0x1c01a800d1122)) (q (w 0x1aec27e890c802f 0x1fcc78f8d9f0ee6 0xe445d2879b0f66 0x5c45781bb06de) (w 0x249c4ab899b127a 0x1c4c7861b07f6 0x26140108979006a 0x366c07640178022))) (q (q (w 0x13bc00cc0a7007e 0x744000815d02fa 0x22440e08b3c8003 0x21b420488af0002) (w 0x1fcc4208f211862 0x28c454f87a30f6e 0x5c3a887d90faa 0x249c00883fb0c36)) (q (w 0x26144c78957127a 0x601a8007001a 0x340008021004d 0xaf44228da48023) (w 0x2f7428f835f0502 0x1c762806f05be 0x4a422f40178006 0x72c005834102be))))) (q (q (q (q (w 0x2e00383bf0056 0x2c436803d002d 0x2244192899b132e 0xd44c780151942) (w 0xa0415e819c8017 0xb7c5ee851f06be 0x6200bc003000e 0x5a00cc02b0396)) (q (w 0x2400c886d007a 0x19a43138bd10cea 0x3b14192899b0016 0x263c00a8ca11122) (w 0xd400383bf009e 0x15bc2098a348017 0x265c27d8d491b76 0x541df800b0c2e))) (q (q (w 0x465088910026 0x25ac008898f130a 0xd4003800d127a 0x32843c988908017) (w 0x443a887d90e6a 0x110c49e8001002a 0x34005898f07f6 0x3da000c035000e)) (q (w 0x12d4436806f05be 0x185c11686cb1122 0x1bb469b88af132e 0x1c298898f06f2) (w 0x449e8927006a 0x1c9a005c00d12d6 0x28c1a58283049e 0x14c4006858d1b1a)))) (q (q (q (w 0x25ac00580070002 0x16540ae802a8017 0x4445d8886d03ca 0x2244086818b115e) (w 0x249c4bc896b0d96 0x40058f57000e 0x2872005c00d127a 0x33445e8cf30db6)) (q (w 0x63c063864b0012 0x1bb42c6800b0886 0xd4003800d0002 0x19440078cb28013) (w 0x27344de86bf0d92 0x1e643cd89c71556 0xd44c789571336 0x22440d98728801f))) (q (q (w 0x3c6d0886d03ee 0x249c00488af06de 0x2c30d83fb127a 0x4376858d131e) (w 0x2601a8007001a 0x5421c87291121 0x263c005893d0012 0xd4003800d0002)) (q (w 0x3043e68d108013 0x25e449e81e10b2a 0x1bb4493800b0012 0x3e0038001001a) (w 0x4345d8807d10d9 0x24f400788910222 0x244bc84430002 0x1c00689270016))))))))) (q (q (q (q (w 0x3e00680010092 0x1434c84590dbd 0x1e6c2c386690dda 0x29745d2864f132e) (w 0x3c457836f1692 0xfec004897909f6 0x344c7893d0016 0x601a80070002)) (q (w 0x13ec03781bf1835 0x2002c007021a 0x2600f80018066 0x22444bc84a50041) (w 0x240008443027a 0x94450780f08017 0xbd41d9882b0602 0x17b4192800510da))) (q (q (w 0x4f4448800b1346 0xc00380010886 0xecc01240058012 0x4f400289851346) (w 0x3e00180010886 0x16541d9815310d9 0x261400788af01aa 0x268c005810d000a)) (q (w 0x4221813d1122 0x268a002c0090006 0x40018443027a 0xc07189968007) (w 0x4221813d000a 0x16004816c8007 0x2600087710019 0x25ac0048bd912f1)))) (q (w 0x1c00280030096 0x6ac00040038066 0x387468440058006 0x144f587cf1386) (w 0x344938c950206 0x1980030002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h15 h28 h42 h44 h46 h58 h59 h62 h64 h79 h92 h120 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755665 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3776,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z896,(R u42 Z1729 42),(R Z2618 u59 59)⟩,⟨⟨Z177,Z3927,Z177,Z177⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1898 101),(R u120 Z2892 120)⟩,⟨⟨(R Z510 u106 106),Z4038,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u120 Z1228 120),(R u57 Z2076 57),Z3319⟩,⟨⟨Z719,Z4135,Z719,Z719⟩,Z1538,(R Z2406 u15 15),Z3572⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3823,(R Z61 u10 10),(R Z61 u10 10)⟩,Z932,Z1784,(R u120 Z2674 120)⟩,⟨⟨Z284,Z3948,Z284,Z284⟩,(R u85 Z1104 85),(R u101 Z1939 101),(R u57 Z2924 57)⟩,⟨⟨(R u79 Z545 79),Z4058,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u122 Z1334 122),Z2205,Z3375⟩,⟨⟨(R u79 Z770 79),Z4161,(R u79 Z770 79),(R u79 Z770 79)⟩,(R Z1579 u15 15),(R u79 Z2427 79),Z3618⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R u1 Z102 1),(R u1 Z102 1)⟩,Z969,Z1817,Z2697⟩,⟨⟨(R Z349 u69 69),Z3991,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1144 21),(R u101 Z1997 101),(R u57 Z3118 57)⟩,⟨⟨(R (R (R Z588 u10 10) u28 28) u44 44),Z4079,(R (R (R Z588 u10 10) u28 28) u44 44),(R (R (R Z588 u10 10) u28 28) u44 44)⟩,(R (R Z1393 u89 89) u123 123),Z2268,Z3458⟩,⟨Z796,(R u79 Z1599 79),Z2479,Z3665⟩⟩,⟨⟨⟨Z150,Z3904,Z150,Z150⟩,(R Z1013 u28 28),Z1865,Z2823⟩,⟨⟨Z405,Z4018,Z405,Z405⟩,(R Z1205 u56 56),Z2046,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u79 Z647 79),Z4105,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u62 Z1507 62),(R (R Z2325 u105 105) u125 125),Z3517⟩,⟨Z816,Z1656,(R Z2562 u58 58),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3783,(R u65 Z23 65),(R u65 Z23 65)⟩,Z901,Z1751,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z181,Z3932,Z181,Z181⟩,(R u85 Z1066 85),(R u37 Z1906 37),(R u120 Z2896 120)⟩,⟨⟨Z520,Z4043,Z520,Z520⟩,(R u57 Z1248 57),(R (R (R u42 (R Z2141 u10 10) 42) u44 44) u58 58),Z3323⟩,⟨⟨(R u79 Z751 79),Z4141,(R u79 Z751 79),(R u79 Z751 79)⟩,(R Z1550 u126 126),(R u79 Z2412 79),Z3578⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,(R u65 Z65 65),(R u65 Z65 65)⟩,Z943,Z1791,(R u120 Z2680 120)⟩,⟨⟨Z290,Z3953,Z290,Z290⟩,(R u85 Z1108 85),(R u37 Z1959 37),(R u57 Z2928 57)⟩,⟨⟨(R u79 Z550 79),Z4064,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1353,(R (R Z2219 u105 105) u123 123),Z3427⟩,⟨(R u79 Z774 79),Z1584,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3639⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,Z980,Z1825,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z369,Z3998,Z369,Z369⟩,(R u85 Z1166 85),Z2011,(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z600,Z4085,Z600,Z600⟩,(R u21 Z1461 21),(R Z2272 u106 106),Z3488⟩,⟨(R u79 Z804 79),Z1609,Z2485,Z3690⟩⟩,⟨⟨⟨Z155,Z3909,Z155,Z155⟩,Z1018,Z1869,(R u120 Z2837 120)⟩,⟨⟨(R u65 Z434 65),Z4022,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1216,Z2050,Z3296⟩,⟨⟨Z654,Z4109,Z654,Z654⟩,(R u62 Z1513 62),(R (R Z2378 u106 106) u126 126),Z3524⟩,⟨Z820,(R u37 (R u1 Z1666 1) 37),(R Z2567 u58 58),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,Z920,(R Z1763 u106 106),(R Z2645 u123 123)⟩,⟨⟨Z185,(R Z3937 u60 60),Z185,Z185⟩,(R u21 Z1077 21),(R u37 Z1912 37),(R u120 Z2905 120)⟩,⟨⟨Z532,Z4049,Z532,Z532⟩,Z1293,Z2188,Z3331⟩,⟨⟨(R u79 Z760 79),Z4147,(R u79 Z760 79),(R u79 Z760 79)⟩,Z1557,Z2416,Z3608⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,Z953,Z1800,(R u120 Z2684 120)⟩,⟨⟨(R Z298 u69 69),Z3960,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1112 85),(R u37 Z1970 37),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u79 Z556 79),Z4069,(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z1365 u28 28) u59 59),Z2254,Z3436⟩,⟨Z788,Z1588,(R (R Z2460 u44 44) u64 64),Z3652⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R u65 Z127 65),(R u65 Z127 65)⟩,Z986,(R Z1840 u44 44),(R u62 Z2770 62)⟩,⟨⟨Z386,Z4002,Z386,Z386⟩,(R u85 Z1171 85),Z2026,Z3231⟩,⟨⟨Z613,Z4089,Z613,Z613⟩,(R u85 Z1475 85),(R u37 Z2287 37),Z3505⟩,⟨(R u79 Z808 79),(R (R Z1629 u28 28) u64 64),Z2511,Z3708⟩⟩,⟨⟨⟨Z159,Z3918,Z159,Z159⟩,Z1038,(R u37 (R Z1888 u5 5) 37),(R u120 Z2841 120)⟩,⟨⟨Z486,Z4028,Z486,Z486⟩,Z1220,(R u120 Z2054 120),Z3300⟩,⟨⟨(R (R Z694 u10 10) u46 46),Z4125,(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,Z1517,Z2383,Z3551⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1692 65) 101),Z2600,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3810,(R u1 Z36 1),(R u1 Z36 1)⟩,Z924,Z1773,Z2657⟩,⟨⟨Z258,Z3944,Z258,Z258⟩,(R u21 Z1083 21),(R u101 Z1934 101),(R u120 Z2909 120)⟩,⟨⟨Z541,Z4053,Z541,Z541⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R Z2195 u44 44) u59 59),Z3337⟩,⟨⟨(R u79 Z765 79),Z4153,(R u79 Z765 79),(R u79 Z765 79)⟩,Z1566,(R u79 Z2421 79),Z3614⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,Z959,Z1811,(R u120 Z2690 120)⟩,⟨⟨(R u79 Z335 79),Z3984,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1131 21),(R u101 Z1987 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z565,Z4073,Z565,Z565⟩,(R (R Z1388 u89 89) u92 92),Z2258,Z3446⟩,⟨Z792,(R u79 Z1595 79),Z2468,Z3658⟩⟩,⟨⟨⟨Z139,Z3900,Z139,Z139⟩,Z992,Z1848,(R u120 Z2792 120)⟩,⟨⟨Z401,(R Z4012 u60 60),Z401,Z401⟩,Z1190,Z2042,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z617 u92 92),(R Z4098 u60 60),(R Z617 u92 92),(R Z617 u92 92)⟩,Z1500,(R Z2299 u46 46),Z3510⟩,⟨(R u79 Z812 79),Z1641,Z2548,Z3715⟩⟩,⟨⟨⟨Z173,Z3923,Z173,Z173⟩,(R u21 Z1044 21),(R u101 Z1892 101),Z2858⟩,⟨⟨Z497,Z4034,Z497,Z497⟩,(R u120 Z1224 120),Z2059,(R u120 Z3310 120)⟩,⟨⟨Z703,(R Z4130 u60 60),Z703,Z703⟩,Z1527,Z2390,Z3566⟩,⟨(R u85 (R u65 Z862 65) 85),Z1724,Z2607,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3778,(R u65 Z19 65),(R u65 Z19 65)⟩,Z897,(R u42 Z1732 42),(R Z2620 u59 59)⟩,⟨⟨Z178,Z3928,Z178,Z178⟩,(R u85 Z1060 85),(R u101 Z1901 101),(R u120 Z2893 120)⟩,⟨⟨Z512,Z4040,Z512,Z512⟩,(R u57 Z1239 57),(R u57 Z2080 57),Z3320⟩,⟨⟨Z720,Z4136,Z720,Z720⟩,Z1540,(R Z2408 u15 15),Z3574⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,Z934,Z1785,Z2675⟩,⟨⟨Z285,Z3949,Z285,Z285⟩,(R u85 Z1105 85),(R u101 Z1940 101),(R u57 Z2925 57)⟩,⟨⟨Z546,Z4059,Z546,Z546⟩,(R (R Z1335 u89 89) u92 92),Z2214,Z3380⟩,⟨⟨(R u79 Z771 79),(R Z4166 u60 60),(R u79 Z771 79),(R u79 Z771 79)⟩,Z1580,(R u79 Z2428 79),Z3619⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R u1 Z103 1),(R u1 Z103 1)⟩,Z970,Z1818,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z353,Z3993,Z353,Z353⟩,(R u85 Z1156 85),(R u101 Z1999 101),(R u62 Z3167 62)⟩,⟨⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z4080,(R (R (R Z589 u10 10) u28 28) u44 44),(R (R (R Z589 u10 10) u28 28) u44 44)⟩,Z1447,Z2269,Z3470⟩,⟨Z797,Z1601,Z2482,Z3668⟩⟩,⟨⟨⟨Z151,Z3905,Z151,Z151⟩,(R Z1014 u28 28),Z1866,Z2824⟩,⟨⟨Z406,Z4019,Z406,Z406⟩,(R Z1206 u56 56),(R u120 Z2047 120),(R Z3261 u125 125)⟩,⟨⟨(R u79 Z648 79),Z4106,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u62 Z1510 62),Z2359,Z3519⟩,⟨Z817,(R Z1657 u92 92),(R Z2563 u58 58),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,Z903,Z1754,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z182,Z3933,Z182,Z182⟩,(R u85 Z1068 85),(R u37 Z1908 37),(R u120 Z2899 120)⟩,⟨⟨Z521,Z4044,Z521,Z521⟩,(R u57 Z1251 57),(R (R (R u42 (R Z2142 u10 10) 42) u46 46) u58 58),Z3325⟩,⟨⟨(R u79 Z755 79),Z4142,(R u79 Z755 79),(R u79 Z755 79)⟩,(R Z1551 u126 126),Z2413,Z3579⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3840,(R u65 Z66 65),(R u65 Z66 65)⟩,Z944,Z1796,Z2681⟩,⟨⟨Z291,Z3954,Z291,Z291⟩,(R u85 Z1109 85),(R u37 Z1960 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u79 Z551 79),Z4065,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1358,(R (R Z2220 u105 105) u123 123),Z3432⟩,⟨(R u79 Z775 79),(R u79 Z1585 79),(R (R Z2457 u44 44) u46 46),Z3644⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,Z982,Z1831,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z370,Z3999,Z370,Z370⟩,(R u85 Z1167 85),Z2016,(R u62 (R (R Z3183 u46 46) u58 58) 62)⟩,⟨⟨Z606,Z4086,Z606,Z606⟩,(R u21 Z1462 21),(R Z2273 u106 106),Z3491⟩,⟨(R u79 Z805 79),Z1620,Z2486,Z3694⟩⟩,⟨⟨⟨Z156,Z3910,Z156,Z156⟩,Z1031,Z1870,(R u120 Z2838 120)⟩,⟨⟨(R u65 Z437 65),Z4024,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1217 120),(R u120 Z2051 120),Z3297⟩,⟨⟨(R u79 Z660 79),(R Z4111 u60 60),(R u79 Z660 79),(R u79 Z660 79)⟩,Z1514,(R (R Z2380 u106 106) u126 126),Z3525⟩,⟨Z821,(R u37 (R u1 Z1672 1) 37),(R Z2590 u113 113),Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3791,(R u65 Z32 65),(R u65 Z32 65)⟩,Z921,Z1765,Z2647⟩,⟨⟨Z186,Z3939,Z186,Z186⟩,(R u21 Z1078 21),(R u37 Z1915 37),(R u120 Z2906 120)⟩,⟨⟨(R Z534 u15 15),Z4050,(R Z534 u15 15),(R Z534 u15 15)⟩,(R (R Z1309 u10 10) u28 28),(R (R Z2191 u44 44) u59 59),Z3333⟩,⟨⟨(R u79 Z761 79),Z4148,(R u79 Z761 79),(R u79 Z761 79)⟩,Z1558,(R u79 Z2417 79),Z3610⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,Z954,Z1801,(R u120 Z2685 120)⟩,⟨⟨Z300,Z3981,Z300,Z300⟩,Z1128,(R u37 Z1972 37),(R u122 Z3090 122)⟩,⟨⟨(R u79 Z557 79),Z4070,(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z1366 u28 28) u59 59),Z2255,Z3437⟩,⟨Z789,(R u79 Z1589 79),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3653⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3895,(R u65 Z128 65),(R u65 Z128 65)⟩,Z988,(R Z1842 u44 44),(R u62 Z2771 62)⟩,⟨⟨Z388,Z4004,Z388,Z388⟩,Z1180,Z2029,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z614 u92 92),Z4090,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u85 Z1481 85),(R u37 Z2290 37),Z3506⟩,⟨(R u79 Z809 79),(R Z1630 u64 64),Z2541,Z3710⟩⟩,⟨⟨⟨Z160,Z3920,Z160,Z160⟩,(R Z1039 u92 92),(R u101 Z1889 101),(R u120 Z2842 120)⟩,⟨⟨Z488,Z4029,Z488,Z488⟩,(R u120 Z1221 120),Z2055,(R u120 Z3307 120)⟩,⟨⟨(R Z695 u46 46),Z4126,(R Z695 u46 46),(R Z695 u46 46)⟩,(R u62 Z1518 62),Z2385,Z3557⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1698 65) 101),Z2601,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3813,(R u1 Z38 1),(R u1 Z38 1)⟩,Z925,Z1774,Z2663⟩,⟨⟨Z261,Z3945,Z261,Z261⟩,(R u21 Z1085 21),(R u101 Z1936 101),(R u120 Z2910 120)⟩,⟨⟨Z542,Z4055,Z542,Z542⟩,(R (R Z1313 u10 10) u58 58),(R Z2196 u59 59),Z3339⟩,⟨⟨(R u79 Z766 79),(R Z4156 u60 60),(R u79 Z766 79),(R u79 Z766 79)⟩,Z1571,(R u79 Z2424 79),Z3615⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3875,(R u1 Z90 1),(R u1 Z90 1)⟩,Z962,Z1813,(R u120 Z2691 120)⟩,⟨⟨(R u79 Z343 79),Z3986,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u21 Z1133 21),(R u101 Z1988 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z570,Z4074,Z570,Z570⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2259,Z3447⟩,⟨Z793,(R u79 Z1596 79),Z2472,Z3660⟩⟩,⟨⟨⟨Z141,Z3901,Z141,Z141⟩,Z996,Z1849,(R u120 Z2795 120)⟩,⟨⟨Z402,Z4015,Z402,Z402⟩,Z1193,(R u120 Z2043 120),Z3247⟩,⟨⟨Z618,Z4101,Z618,Z618⟩,Z1501,(R u101 Z2304 101),Z3512⟩,⟨(R u79 Z813 79),(R Z1653 u92 92),Z2553,Z3716⟩⟩,⟨⟨⟨Z174,Z3924,Z174,Z174⟩,(R u21 Z1046 21),(R u101 Z1894 101),(R u120 Z2886 120)⟩,⟨⟨Z499,Z4035,Z499,Z499⟩,Z1225,(R u57 (R u42 Z2067 42) 57),(R Z3313 u126 126)⟩,⟨⟨Z705,Z4132,Z705,Z705⟩,Z1529,Z2394,Z3568⟩,⟨(R u85 (R u65 Z868 65) 85),(R u42 Z1726 42),Z2613,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,Z898,Z1735,Z2630⟩,⟨⟨Z179,Z3930,Z179,Z179⟩,(R u85 Z1062 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2894 120)⟩,⟨⟨Z515,Z4041,Z515,Z515⟩,(R u57 Z1242 57),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3321⟩,⟨⟨Z721,(R Z4138 u60 60),Z721,Z721⟩,Z1543,Z2409,Z3575⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,Z936,Z1787,(R u120 Z2678 120)⟩,⟨⟨Z287,Z3951,Z287,Z287⟩,(R u85 Z1106 85),(R u101 Z1941 101),(R u57 Z2926 57)⟩,⟨⟨Z547,Z4060,Z547,Z547⟩,Z1341,(R (R Z2217 u105 105) u123 123),Z3399⟩,⟨(R u79 Z772 79),(R u79 Z1582 79),Z2429,Z3620⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,Z971,Z1819,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z365,Z3994,Z365,Z365⟩,(R u85 Z1157 85),(R u101 Z2000 101),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4083,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u21 Z1449 21),(R Z2270 u106 106),Z3473⟩,⟨(R Z798 u15 15),Z1606,Z2483,Z3670⟩⟩,⟨⟨⟨Z152,Z3906,Z152,Z152⟩,(R Z1015 u28 28),Z1867,(R Z2829 u56 56)⟩,⟨⟨(R u1 Z417 1),Z4020,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1213,Z2048,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z650,Z4107,Z650,Z650⟩,Z1511,Z2370,Z3521⟩,⟨Z818,(R Z1658 u92 92),(R Z2565 u58 58),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,Z904,(R Z1760 u106 106),(R Z2643 u113 113)⟩,⟨⟨Z183,Z3934,Z183,Z183⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1909 37),(R u120 Z2902 120)⟩,⟨⟨Z522,Z4045,Z522,Z522⟩,Z1256,(R (R (R (R u42 (R Z2143 u10 10) 42) u44 44) u46 46) u58 58),Z3327⟩,⟨⟨(R u79 Z756 79),Z4143,(R u79 Z756 79),(R u79 Z756 79)⟩,Z1553,Z2414,Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3841,(R u65 Z67 65),(R u65 Z67 65)⟩,Z945,Z1797,Z2682⟩,⟨⟨Z293,Z3955,Z293,Z293⟩,(R u85 Z1110 85),(R u37 Z1961 37),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z554,Z4066,Z554,Z554⟩,(R (R Z1363 u28 28) u59 59),(R Z2221 u123 123),Z3433⟩,⟨(R u79 Z776 79),Z1586,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3645⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R u65 Z118 65),(R u65 Z118 65)⟩,Z983,Z1837,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z372,Z4000,Z372,Z372⟩,(R u85 Z1168 85),Z2020,(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z609,Z4087,Z609,Z609⟩,(R u21 Z1467 21),(R Z2275 u106 106),Z3500⟩,⟨(R u79 Z806 79),(R Z1627 u28 28),Z2487,Z3696⟩⟩,⟨⟨⟨Z157,(R Z3915 u60 60),Z157,Z157⟩,(R Z1036 u92 92),(R u37 Z1875 37),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z443 65),Z4025,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1218 120),Z2052,(R u120 Z3298 120)⟩,⟨⟨(R Z669 u69 69),Z4113,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u62 Z1515 62),(R (R Z2381 u106 106) u126 126),Z3545⟩,⟨Z822,(R u37 (R u1 Z1677 1) 37),Z2594,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3792,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z922,Z1770,Z2650⟩,⟨⟨Z187,Z3942,Z187,Z187⟩,(R u21 Z1079 21),(R u101 Z1932 101),(R u120 Z2907 120)⟩,⟨⟨(R Z538 u15 15),Z4051,(R Z538 u15 15),(R Z538 u15 15)⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2193 u44 44) u59 59),Z3334⟩,⟨⟨(R u79 Z762 79),Z4149,(R u79 Z762 79),(R u79 Z762 79)⟩,Z1560,(R u79 Z2418 79),Z3611⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,Z956,Z1808,(R u120 Z2686 120)⟩,⟨⟨(R u79 Z331 79),Z3982,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1129,(R u101 Z1985 101),(R u122 Z3092 122)⟩,⟨⟨Z558,Z4071,Z558,Z558⟩,(R Z1367 u59 59),Z2256,Z3439⟩,⟨Z790,(R u79 Z1591 79),Z2464,Z3654⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3896,(R u65 Z129 65),(R u65 Z129 65)⟩,Z989,(R Z1843 u44 44),(R Z2776 u56 56)⟩,⟨⟨Z397,Z4007,Z397,Z397⟩,Z1182,(R Z2034 u56 56),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z615 u92 92),Z4092,(R Z615 u92 92),(R Z615 u92 92)⟩,(R u85 Z1487 85),(R u37 Z2291 37),Z3508⟩,⟨(R u79 Z810 79),(R (R Z1631 u28 28) u64 64),Z2545,Z3712⟩⟩,⟨⟨⟨Z161,Z3921,Z161,Z161⟩,(R Z1040 u92 92),(R u101 Z1890 101),Z2849⟩,⟨⟨Z491,(R Z4031 u60 60),Z491,Z491⟩,Z1222,(R u120 Z2056 120),(R u120 Z3308 120)⟩,⟨⟨(R (R Z696 u10 10) u46 46),Z4127,(R (R Z696 u10 10) u46 46),(R (R Z696 u10 10) u46 46)⟩,(R u62 Z1519 62),Z2387,Z3563⟩,⟨(R u21 (R u1 Z847 1) 21),Z1712,Z2604,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3816,(R u1 Z39 1),(R u1 Z39 1)⟩,Z926,Z1775,(R (R Z2668 u56 56) u60 60)⟩,⟨⟨Z262,Z3946,Z262,Z262⟩,(R u21 Z1086 21),(R u101 Z1937 101),(R u120 Z2911 120)⟩,⟨⟨(R u79 Z543 79),Z4056,(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2201,Z3341⟩,⟨⟨(R u79 Z767 79),(R Z4157 u60 60),(R u79 Z767 79),(R u79 Z767 79)⟩,(R Z1574 u15 15),Z2425,Z3616⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,(R u1 Z91 1),(R u1 Z91 1)⟩,Z967,Z1814,(R u120 Z2692 120)⟩,⟨⟨(R u79 Z344 79),Z3987,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u21 Z1140 21),(R u101 Z1995 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R (R Z586 u10 10) u28 28),(R Z4076 u60 60),(R (R Z586 u10 10) u28 28),(R (R Z586 u10 10) u28 28)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2266,Z3454⟩,⟨Z794,Z1597,Z2475,Z3661⟩⟩,⟨⟨⟨Z146,Z3902,Z146,Z146⟩,(R Z1010 u28 28),Z1853,(R Z2804 u126 126)⟩,⟨⟨Z403,Z4016,Z403,Z403⟩,Z1196,Z2044,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4102,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1503,(R u101 Z2311 101),Z3514⟩,⟨Z814,(R Z1654 u92 92),Z2554,Z3718⟩⟩,⟨⟨⟨Z175,Z3925,Z175,Z175⟩,(R u21 Z1050 21),(R u101 Z1895 101),(R u120 Z2888 120)⟩,⟨⟨Z502,Z4036,Z502,Z502⟩,(R u120 Z1226 120),(R u57 (R u42 Z2070 42) 57),Z3317⟩,⟨⟨Z708,Z4133,Z708,Z708⟩,Z1532,Z2399,Z3569⟩,⟨Z883,(R u42 Z1727 42),(R Z2615 u59 59),Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3782,(R u65 Z22 65),(R u65 Z22 65)⟩,Z899,Z1750,Z2639⟩,⟨⟨Z180,Z3931,Z180,Z180⟩,(R u85 Z1065 85),Z1905,(R u120 Z2895 120)⟩,⟨⟨Z516,Z4042,Z516,Z516⟩,(R u57 Z1245 57),(R (R (R (R u42 (R Z2140 u10 10) 42) u44 44) u46 46) u58 58),Z3322⟩,⟨⟨Z723,Z4140,Z723,Z723⟩,(R Z1548 u126 126),Z2411,Z3577⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,(R u65 Z64 65),(R u65 Z64 65)⟩,Z941,Z1788,(R u120 Z2679 120)⟩,⟨⟨Z288,Z3952,Z288,Z288⟩,(R u85 Z1107 85),Z1957,(R u57 Z2927 57)⟩,⟨⟨Z548,(R Z4062 u60 60),Z548,Z548⟩,Z1352,(R Z2218 u105 105),Z3424⟩,⟨(R u79 Z773 79),Z1583,Z2435,Z3632⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,Z972,Z1822,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z366,Z3997,Z366,Z366⟩,(R u85 Z1159 85),Z2009,(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨(R (R (R Z591 u10 10) u28 28) u44 44),Z4084,(R (R (R Z591 u10 10) u28 28) u44 44),(R (R (R Z591 u10 10) u28 28) u44 44)⟩,(R u21 Z1452 21),(R Z2271 u106 106),Z3475⟩,⟨(R Z801 u15 15),Z1608,Z2484,Z3689⟩⟩,⟨⟨⟨Z153,Z3908,Z153,Z153⟩,Z1016,Z1868,(R Z2830 u56 56)⟩,⟨⟨(R u1 Z421 1),Z4021,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u120 Z1215 120),(R u120 Z2049 120),(R u120 Z3295 120)⟩,⟨⟨Z651,Z4108,Z651,Z651⟩,Z1512,(R (R Z2376 u106 106) u126 126),Z3522⟩,⟨Z819,Z1659,(R Z2566 u58 58),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3787,(R u65 Z27 65),(R u65 Z27 65)⟩,Z906,(R Z1762 u106 106),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z184,Z3935,Z184,Z184⟩,Z1076,(R u37 Z1911 37),(R u120 Z2903 120)⟩,⟨⟨Z528,(R Z4047 u60 60),Z528,Z528⟩,Z1288,Z2170,Z3328⟩,⟨⟨(R u79 Z757 79),(R Z4145 u60 60),(R u79 Z757 79),(R u79 Z757 79)⟩,Z1554,(R u79 Z2415 79),Z3596⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,Z946,Z1799,Z2683⟩,⟨⟨(R Z296 u69 69),(R Z3958 u60 60),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1111 85),(R u37 Z1969 37),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u79 Z555 79),Z4067,(R u79 Z555 79),(R u79 Z555 79)⟩,(R (R Z1364 u28 28) u59 59),(R (R Z2222 u105 105) u123 123),Z3434⟩,⟨Z777,(R u79 Z1587 79),(R (R Z2459 u46 46) u64 64),Z3651⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R u65 Z126 65),(R u65 Z126 65)⟩,Z985,(R Z1839 u44 44),Z2753⟩,⟨⟨Z378,Z4001,Z378,Z378⟩,(R u85 Z1170 85),Z2022,Z3211⟩,⟨⟨(R Z612 u92 92),Z4088,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1470,Z2276,Z3501⟩,⟨(R u79 Z807 79),(R (R Z1628 u28 28) u64 64),(R u57 Z2490 57),Z3707⟩⟩,⟨⟨⟨Z158,Z3917,Z158,Z158⟩,(R Z1037 u92 92),(R u37 Z1879 37),(R u120 Z2840 120)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4026,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1219,(R u120 Z2053 120),(R u120 Z3299 120)⟩,⟨⟨Z671,Z4124,Z671,Z671⟩,(R u62 Z1516 62),Z2382,Z3550⟩,⟨Z823,(R u37 (R u1 Z1678 1) 37),Z2598,Z3757⟩⟩⟩,⟨⟨⟨⟨Z35,Z3795,Z35,Z35⟩,Z923,Z1771,Z2651⟩,⟨⟨Z191,Z3943,Z191,Z191⟩,(R u21 Z1080 21),(R u101 Z1933 101),(R u120 Z2908 120)⟩,⟨⟨(R u79 Z539 79),Z4052,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R (R Z2194 u44 44) u59 59),Z3335⟩,⟨⟨(R u79 Z763 79),(R Z4151 u60 60),(R u79 Z763 79),(R u79 Z763 79)⟩,Z1562,Z2420,Z3613⟩⟩,⟨⟨⟨Z87,Z3873,Z87,Z87⟩,Z957,Z1809,Z2688⟩,⟨⟨(R u79 Z334 79),Z3983,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1130 21),(R u101 Z1986 101),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z562,Z4072,Z562,Z562⟩,Z1384,Z2257,Z3445⟩,⟨Z791,Z1592,Z2466,Z3656⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3899,(R u65 Z130 65),(R u65 Z130 65)⟩,Z990,(R Z1844 u44 44),(R u120 Z2791 120)⟩,⟨⟨Z400,(R Z4011 u60 60),Z400,Z400⟩,Z1187,(R Z2035 u56 56),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z616 u92 92),(R Z4097 u60 60),(R Z616 u92 92),(R Z616 u92 92)⟩,(R (R Z1496 u89 89) u125 125),(R u37 Z2296 37),Z3509⟩,⟨(R u79 Z811 79),(R (R Z1632 u28 28) u64 64),Z2547,Z3713⟩⟩,⟨⟨⟨Z172,Z3922,Z172,Z172⟩,(R Z1041 u92 92),(R u101 Z1891 101),Z2850⟩,⟨⟨Z496,Z4033,Z496,Z496⟩,(R u120 Z1223 120),(R u120 Z2057 120),Z3309⟩,⟨⟨(R (R Z697 u10 10) u46 46),Z4128,(R (R Z697 u10 10) u46 46),(R (R Z697 u10 10) u46 46)⟩,(R u62 Z1520 62),Z2388,Z3564⟩,⟨(R u21 (R u1 Z849 1) 21),(R u42 Z1723 42),Z2606,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3820,(R u1 Z45 1),(R u1 Z45 1)⟩,Z930,Z1782,(R (R Z2672 u56 56) u60 60)⟩,⟨⟨(R Z270 u5 5),Z3947,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1103 85),(R u101 Z1938 101),(R u57 Z2923 57)⟩,⟨⟨(R u79 Z544 79),Z4057,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u122 Z1332 122),Z2203,Z3372⟩,⟨⟨(R u79 Z768 79),Z4160,(R u79 Z768 79),(R u79 Z768 79)⟩,(R Z1577 u15 15),(R u79 Z2426 79),Z3617⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3877,(R u1 Z92 1),(R u1 Z92 1)⟩,Z968,Z1815,Z2693⟩,⟨⟨(R u79 Z346 79),Z3988,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1142 21),(R u101 Z1996 101),(R u57 Z3117 57)⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4078,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2267,Z3456⟩,⟨Z795,(R u79 Z1598 79),Z2476,Z3663⟩⟩,⟨⟨⟨Z149,Z3903,Z149,Z149⟩,(R Z1011 u28 28),Z1862,Z2806⟩,⟨⟨Z404,Z4017,Z404,Z404⟩,Z1199,(R u120 Z2045 120),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u79 Z645 79),Z4104,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u62 Z1504 62),(R u101 Z2317 101),Z3515⟩,⟨Z815,(R Z1655 u92 92),Z2560,Z3719⟩⟩,⟨⟨⟨Z176,Z3926,Z176,Z176⟩,(R u21 Z1052 21),(R u101 Z1896 101),(R u120 Z2889 120)⟩,⟨⟨(R Z509 u106 106),Z4037,(R Z509 u106 106),(R Z509 u106 106)⟩,(R u120 Z1227 120),(R u57 (R u42 Z2074 42) 57),Z3318⟩,⟨⟨Z718,Z4134,Z718,Z718⟩,Z1537,(R Z2404 u15 15),Z3570⟩,⟨Z894,Z1728,(R Z2616 u59 59),Z3775⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
