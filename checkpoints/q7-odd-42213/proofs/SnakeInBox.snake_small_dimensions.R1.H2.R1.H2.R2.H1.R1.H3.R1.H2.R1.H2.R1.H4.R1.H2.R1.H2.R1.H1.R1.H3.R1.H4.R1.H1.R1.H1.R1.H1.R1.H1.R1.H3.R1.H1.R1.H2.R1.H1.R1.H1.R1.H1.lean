import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2379550 : Store4 := (node (node (node (node (node (lf 57349) (lf 30239992635415) (lf 1117028512710705334) (lf 57349)) (node (lf 46730922074117) (lf 106115624304816) (lf 3211553) (lf 46730922074117)) (node (lf 35736342749201) (lf 1761367) (lf 3375445) (lf 35736342749201)) (node (lf 7315365933) (lf 1062977070778040516) (lf 136349643374616) (lf 7315365933))) (node (node (lf 11074117765) (lf 4228341787) (lf 2072701) (lf 11074117765)) (node (lf 47830433718291) (lf 126457663250566) (lf 3457321) (lf 47830433718291)) (node (lf 10773348927599370608644) (lf 8255152219) (lf 3162467) (lf 10773348927599370608644)) (node (lf 12819243183) (lf 66527500754985) (lf 1294366) (lf 12819243183))) (node (node (lf 22541666164741) (lf 139100906021021) (lf 3162371) (lf 22541666164741)) (node (lf 100615985488007) (lf 14832738501) (lf 3359031) (lf 100615985488007)) (node (lf 10847144912193109417990) (lf 14832803997) (lf 3482023) (lf 10847144912193109417990)) (node (lf 12953460911) (lf 139104127590605) (lf 125356405981236) (lf 12953460911))) (node (node (lf 82209907429028706310520840) (lf 4228341815) (lf 3211535) (lf 82209907429028706310520840)) (node (lf 10404369013426501148690) (lf 14027448465) (lf 3227973) (lf 10404369013426501148690)) (node (lf 1044931881915957384) (lf 14899937488) (lf 3359103) (lf 1044931881915957384)) (node (lf 12282405043) (lf 129757943038128) (lf 1753174) (lf 12282405043)))) (node (node (node (lf 1106053) (lf 1396146124410372118) (lf 16712122600) (lf 1106053)) (node (lf 46732801122309) (lf 12953551024) (lf 3195173) (lf 46732801122309)) (node (lf 35736342700049) (lf 188022327394326) (lf 3490133) (lf 35736342700049)) (node (lf 12685025453) (lf 61029808365639) (lf 98966515908636) (lf 12685025453))) (node (node (lf 1105927) (lf 12819325083) (lf 139105000063164) (lf 1105927)) (node (lf 47830433718279) (lf 1794253) (lf 3260715) (lf 47830433718279)) (node (lf 125906229436549) (lf 68725718605909) (lf 3391845) (lf 125906229436549)) (node (lf 16040583343) (lf 15638257833) (lf 138549069316126) (lf 16040583343))) (node (node (lf 84122371432583) (lf 106115557073053) (lf 3252619) (lf 84122371432583)) (node (lf 13745439023113) (lf 6375989319) (lf 3522871) (lf 13745439023113)) (node (lf 1384489) (lf 1826911) (lf 3539315) (lf 1384489)) (node (lf 106114751766673) (lf 7449927727) (lf 105565330604086) (lf 106114751766673))) (node (node (lf 1543675923) (lf 106115691405495) (lf 3490067) (lf 1543675923)) (node (lf 51131384569883) (lf 14430150867) (lf 3211591) (lf 51131384569883)) (node (lf 163831125229612) (lf 194620404039779) (lf 105562780467216) (lf 163831125229612)) (node (lf 33538661720085) (lf 2056439) (lf 2064508) (lf 33538661720085)))) (node (node (node (lf 1089541) (lf 1107989974220161190) (lf 1024123) (lf 1089541)) (node (lf 99516339658901) (lf 1459221259950268420) (lf 3162407) (lf 99516339658901)) (node (lf 29140078370853) (lf 16711885015) (lf 3490135) (lf 29140078370853)) (node (lf 15906218149) (lf 13208337187768711561254) (lf 116558702215196) (lf 15906218149))) (node (node (lf 4764917767) (lf 35738221977629) (lf 778303) (lf 4764917767)) (node (lf 47832447049751) (lf 6241787981) (lf 3178801) (lf 47832447049751)) (node (lf 1368103) (lf 68725718556701) (lf 3539301) (lf 1368103)) (node (lf 26941189333009) (lf 136904835899561) (lf 1376296) (lf 26941189333009))) (node (node (lf 9961593105864873598982) (lf 139100905971869) (lf 3350935) (lf 9961593105864873598982)) (node (lf 1261021641035644936) (lf 6375989263) (lf 3277117) (lf 1261021641035644936)) (node (lf 57727112224777) (lf 6376054815) (lf 3449251) (lf 57727112224777)) (node (lf 12953460881) (lf 16040714415) (lf 136351656640566) (lf 12953460881))) (node (node (lf 10134659219) (lf 106115691307167) (lf 3375385) (lf 10134659219)) (node (lf 85837127663781805736280076) (lf 186923151433796) (lf 3162443) (lf 85837127663781805736280076)) (node (lf 12483674284) (lf 55531981545509) (lf 85772107743256) (lf 12483674284)) (node (lf 1387141674136010772) (lf 2056419) (lf 136354877866086) (lf 1387141674136010772)))) (node (node (node (lf 2483200005) (lf 9076653868811560468630) (lf 1007675) (lf 2483200005)) (node (lf 6641530511650192507012) (lf 56630687948871) (lf 3326247) (lf 6641530511650192507012)) (node (lf 55528088969221) (lf 136903762026649) (lf 3277149) (lf 55528088969221)) (node (lf 7449485359) (lf 9076870068535266164902) (lf 92369580261406) (lf 7449485359))) (node (node (lf 10134610055) (lf 106115557187765) (lf 1720442135247568958) (lf 10134610055)) (node (lf 87421443301511) (lf 7315628109) (lf 3424565) (lf 87421443301511)) (node (lf 56628540153895) (lf 139103053766869) (lf 3178861) (lf 56628540153895)) (node (lf 11215908654132681342992) (lf 1639378441399271468) (lf 138549740404776) (lf 11215908654132681342992))) (node (node (lf 927837190414786694) (lf 1564735) (lf 3178761) (lf 927837190414786694)) (node (lf 118757524684936) (lf 16040714439) (lf 3375425) (lf 118757524684936)) (node (lf 10920940892388331913224) (lf 14967038111) (lf 3187075) (lf 10920940892388331913224)) (node (lf 3557187603) (lf 130857723298000) (lf 126456722931776) (lf 3557187603))) (node (node (lf 46731190509587) (lf 35738356260897) (lf 3277083) (lf 46731190509587)) (node (lf 999903581552427150) (lf 990910679573217476) (lf 3293515) (lf 999903581552427150)) (node (lf 7315267629) (lf 13134550210374361710628) (lf 105563317338136) (lf 7315267629)) (node (lf 99517749035156) (lf 16712130791) (lf 99517749035156) (lf 99517749035156))))) (node (node (node (node (lf 155653) (lf 34638307581975) (lf 2039929) (lf 155653)) (node (lf 46732801155093) (lf 12953567420) (lf 3244321) (lf 46732801155093)) (node (lf 18143888220177) (lf 52232641372183) (lf 3391829) (lf 18143888220177)) (node (lf 7315234829) (lf 1062977070778040484) (lf 138548666662936) (lf 7315234829))) (node (node (lf 11074183301) (lf 3959840795) (lf 68726792364093) (lf 11074183301)) (node (lf 30238650343447) (lf 647245) (lf 3522857) (lf 30238650343447)) (node (lf 125905692598437) (lf 8255135771) (lf 3309923) (lf 125905692598437)) (node (lf 12819226791) (lf 66527500738601) (lf 116558836432926) (lf 12819226791))) (node (node (lf 22541666230281) (lf 106115557138605) (lf 3187075) (lf 22541666230281)) (node (lf 7895918115861830975622) (lf 15906480325) (lf 3408183) (lf 7895918115861830975622)) (node (lf 100617059377319) (lf 16980353229) (lf 3359091) (lf 100617059377319)) (node (lf 11879702673) (lf 139104127590573) (lf 126455917625396) (lf 11879702673))) (node (node (lf 82209907429036952849072140) (lf 4228309039) (lf 3244303) (lf 82209907429036952849072140)) (node (lf 87421711769747) (lf 1712333) (lf 3260741) (lf 87421711769747)) (node (lf 385069) (lf 14765719760) (lf 3383707) (lf 385069)) (node (lf 12550840499) (lf 1007667) (lf 1867876) (lf 12550840499)))) (node (node (node (lf 1204357) (lf 1396149973036613654) (lf 16712122584) (lf 1204357)) (node (lf 83417800140907063963435012) (lf 1613893) (lf 3227941) (lf 83417800140907063963435012)) (node (lf 10625612834976808796184) (lf 9076770979996205891734) (lf 3539285) (lf 10625612834976808796184)) (node (lf 15906250925) (lf 56631493189671) (lf 100066027552796) (lf 15906250925))) (node (node (lf 1543577607) (lf 1548349) (lf 139104999932092) (lf 1543577607)) (node (lf 47832447000599) (lf 14631420108) (lf 3309867) (lf 47832447000599)) (node (lf 810742502202318980) (lf 51133398294557) (lf 3424613) (lf 810742502202318980)) (node (lf 8781505959783715618958) (lf 136904835915945) (lf 98967321215016) (lf 8781505959783715618958))) (node (node (lf 684626317392527492) (lf 139101174472877) (lf 3260675) (lf 684626317392527492)) (node (lf 18143619768329) (lf 7449731143) (lf 3359035) (lf 18143619768329)) (node (lf 22542605918217) (lf 6376087639) (lf 3252619) (lf 22542605918217)) (node (lf 12953460909) (lf 1648378493358686254) (lf 1490998) (lf 12953460909))) (node (node (lf 3422724115) (lf 106115691405471) (lf 3178773) (lf 3422724115)) (node (lf 33537319477269) (lf 14698586323) (lf 3227975) (lf 33537319477269)) (node (lf 1433773) (lf 15504023779) (lf 1179664) (lf 1433773)) (node (lf 1387141674136125476) (lf 2023651) (lf 117661971955796) (lf 1387141674136125476)))) (node (node (node (lf 1409359877) (lf 1107989974220161174) (lf 8389615707) (lf 1409359877)) (node (lf 99516071190661) (lf 125908377247941) (lf 3211559) (lf 99516071190661)) (node (lf 55528357437477) (lf 14564384921) (lf 3539287) (lf 55528357437477)) (node (lf 1433647) (lf 13208364209916567142438) (lf 125354795368476) (lf 1433647))) (node (node (lf 4765048839) (lf 68723570810909) (lf 8255299679) (lf 4765048839)) (node (lf 47832446984199) (lf 6241755205) (lf 3309875) (lf 47832446984199)) (node (lf 30239724216359) (lf 12839492372788972978204) (lf 3359079) (lf 30239724216359)) (node (lf 35737416605737) (lf 16712016041) (lf 125355600674856) (lf 35737416605737))) (node (node (lf 96216999387271) (lf 139100905906333) (lf 3416479) (lf 96216999387271)) (node (lf 1261025489527668744) (lf 14027448519) (lf 3309885) (lf 1261025489527668744)) (node (lf 10920940892388331929636) (lf 14967070935) (lf 3473785) (lf 10920940892388331929636)) (node (lf 1466419) (lf 131407076245678) (lf 138550679928886) (lf 1466419))) (node (node (lf 1220629) (lf 105015911309471) (lf 3408153) (lf 1220629)) (node (lf 846763051944411276) (lf 186923151433748) (lf 3195211) (lf 846763051944411276)) (node (lf 1417261) (lf 57731139018789) (lf 86871619387416) (lf 1417261)) (node (lf 103915996881045) (lf 2056403) (lf 138553901154406) (lf 103915996881045)))) (node (node (node (lf 4630683653) (lf 4228358203) (lf 8255135803) (lf 4630683653)) (node (lf 7822122132367603810436) (lf 56630687883271) (lf 3375401) (lf 7822122132367603810436)) (node (lf 55528894341157) (lf 16711884953) (lf 3342685) (lf 55528894341157)) (node (lf 4228243495) (lf 1908841) (lf 98966650126366) (lf 4228243495))) (node (node (lf 11208351879) (lf 106115557187741) (lf 1024121) (lf 11208351879)) (node (lf 100615985504407) (lf 14027432133) (lf 3473717) (lf 100615985504407)) (node (lf 56627600613383) (lf 139103053766813) (lf 3342701) (lf 56627600613383)) (node (lf 106114751783081) (lf 16980484325) (lf 100067638165556) (lf 106114751783081))) (node (node (lf 927837191354310790) (lf 35738356211743) (lf 3227913) (lf 927837191354310790)) (node (lf 118757524668552) (lf 16040845519) (lf 3440961) (lf 118757524668552)) (node (lf 792726454291169416) (lf 14966972575) (lf 3219847) (lf 792726454291169416)) (node (lf 3959873587) (lf 130857723297968) (lf 136352327729216) (lf 3959873587))) (node (node (lf 46732801122323) (lf 4362477601) (lf 3326235) (lf 46732801122323)) (node (lf 18144022470681) (lf 990910679573217428) (lf 3342667) (lf 18144022470681)) (node (lf 4094009381) (lf 13134568226422339960868) (lf 1245208) (lf 4094009381)) (node (lf 846776247694688404) (lf 16712130775) (lf 846776247694688404) (lf 846776247694688404))))) (node (node (node (node (lf 155655) (lf 1396149973036711974) (lf 25233924200) (lf 155655)) (node (lf 46731190509573) (lf 106115624304816) (lf 3326241) (lf 46731190509573)) (node (lf 35736342732825) (lf 188022797295686) (lf 3424597) (lf 35736342732825)) (node (lf 90673421238059478307602444) (lf 1044961022799544484) (lf 86871887822876) (lf 90673421238059478307602444))) (node (node (lf 13221666949) (lf 8254873627) (lf 14020088513050138345532) (lf 13221666949)) (node (lf 47830836387863) (lf 745551) (lf 3162411) (lf 47830836387863)) (node (lf 125906229469349) (lf 12765696389844770185242) (lf 3342691) (lf 125906229469349)) (node (lf 11745419407) (lf 15638257893) (lf 125354929586206) (lf 11745419407))) (node (node (lf 9739988966106397196292) (lf 106115557138589) (lf 3195139) (lf 9739988966106397196292)) (node (lf 1253401) (lf 5436465223) (lf 3473719) (lf 1253401)) (node (lf 127005338443943) (lf 16980353181) (lf 3391859) (lf 127005338443943)) (node (lf 106114751766697) (lf 1135037413527748780) (lf 136351522422836) (lf 106114751766697))) (node (node (lf 936845489248256136) (lf 4228309023) (lf 3326223) (lf 936845489248256136)) (node (lf 102815008792731) (lf 14027432081) (lf 3293509) (lf 102815008792731)) (node (lf 483373) (lf 1859683) (lf 3441023) (lf 483373)) (node (lf 837769598330101906) (lf 811059) (lf 1884262) (lf 837769598330101906)))) (node (node (node (lf 1204359) (lf 11437260579116744491030) (lf 16712007896) (lf 1204359)) (node (lf 99516071190675) (lf 55531042086981) (lf 3309861) (lf 99516071190675)) (node (lf 10625612834976808763408) (lf 9076798001593970114710) (lf 3359063) (lf 10625612834976808763408)) (node (lf 12684992677) (lf 13208364209916567371846) (lf 105563585773596) (lf 12684992677))) (node (node (lf 4764803079) (lf 35738222026805) (lf 139104060407996) (lf 4764803079)) (node (lf 47830836371475) (lf 1679437) (lf 3326251) (lf 47830836371475)) (node (lf 1026915284316102788) (lf 68725718556749) (lf 3457381) (lf 1026915284316102788)) (node (lf 1450033) (lf 16712016101) (lf 100066832859176) (lf 1450033))) (node (node (lf 9887797121271134789636) (lf 139101174472861) (lf 3293443) (lf 9887797121271134789636)) (node (lf 10330320810210796666888) (lf 5302181903) (lf 3178813) (lf 10330320810210796666888)) (node (lf 57727112241189) (lf 6376054863) (lf 3375481) (lf 57727112241189)) (node (lf 106114751733905) (lf 16040911055) (lf 125356540198966) (lf 106114751733905))) (node (node (lf 3422740499) (lf 106115691372719) (lf 3211543) (lf 3422740499)) (node (lf 51131384602653) (lf 1744981) (lf 3293511) (lf 51131384602653)) (node (lf 1532077) (lf 1876069) (lf 136349106503696) (lf 1532077)) (node (lf 1387141674136125460) (lf 2023635) (lf 136353669906516) (lf 1387141674136125460)))) (node (node (node (lf 4630585349) (lf 1107986125593821334) (lf 8389615675) (lf 4630585349)) (node (lf 117110136316053) (lf 116561924366468) (lf 3260711) (lf 117110136316053)) (node (lf 29139809902597) (lf 16711885013) (lf 3359067) (lf 29139809902597)) (node (lf 3288719399) (lf 131407277777095) (lf 136349911810076) (lf 3288719399))) (node (node (lf 10134560903) (lf 68723570745373) (lf 8255168575) (lf 10134560903)) (node (lf 84022336846697872777953286) (lf 7315497029) (lf 3375413) (lf 84022336846697872777953286)) (node (lf 56628003282983) (lf 14832853205) (lf 3424615) (lf 56628003282983)) (node (lf 26941055115281) (lf 1941613) (lf 126455112319016) (lf 26941055115281))) (node (node (lf 96217938927759) (lf 7084401006900703232156) (lf 3547567) (lf 96217938927759)) (node (lf 84122707067016) (lf 14966989007) (lf 3162431) (lf 84122707067016)) (node (lf 10920940888539839889416) (lf 14967070879) (lf 3506553) (lf 10920940888539839889416)) (node (lf 3691421747) (lf 16040960233) (lf 1572928) (lf 3691421747))) (node (node (lf 29138736029715) (lf 105015642808479) (lf 3490073) (lf 29138736029715)) (node (lf 990895282651873428) (lf 186922681532436) (lf 3244363) (lf 990895282651873428)) (node (lf 3288703013) (lf 13134568226422340206660) (lf 92369177608216) (lf 3288703013)) (node (lf 103366241173668) (lf 2056371) (lf 103366241173668) (lf 103366241173668)))) (node (node (node (lf 4630814725) (lf 4094124083) (lf 16980599003) (lf 4630814725)) (node (lf 1237015) (lf 1468229558850871302) (lf 3408169) (lf 1237015)) (node (lf 55528894275589) (lf 1117012018962530456) (lf 3318163) (lf 55528894275589)) (node (lf 7449600047) (lf 66527500755045) (lf 100066161770526) (lf 7449600047))) (node (node (lf 1122313) (lf 139101174472891) (lf 1024065) (lf 1122313)) (node (lf 100615582834823) (lf 14832771277) (lf 3506485) (lf 100615582834823)) (node (lf 56628540137479) (lf 14832804045) (lf 3285391) (lf 56628540137479)) (node (lf 11879702697) (lf 16980484301) (lf 105565196386356) (lf 11879702697))) (node (node (lf 82208726765350394861289480) (lf 4362592311) (lf 3326217) (lf 82208726765350394861289480)) (node (lf 10404368998033204142098) (lf 184723389923404) (lf 3547567) (lf 10404368998033204142098)) (node (lf 1044931881915957412) (lf 14899970264) (lf 3416479) (lf 1044931881915957412)) (node (lf 3691405331) (lf 130857723101360) (lf 138551351017536) (lf 3691405331))) (node (node (lf 29139004497941) (lf 11806208975238779502624) (lf 3522845) (lf 29139004497941)) (node (lf 18144022437905) (lf 972894631594852500) (lf 3178833) (lf 18144022437905)) (node (lf 3020201997) (lf 130307766132933) (lf 116558433779736) (lf 3020201997)) (node (lf 103366241058964) (lf 16712130743) (lf 103366241058964) (lf 103366241058964))))) (node (node (node (node (lf 141838207991812) (lf 1396149973036711958) (lf 136905708339416) (lf 141838207991812)) (node (lf 46732801187861) (lf 12953567408) (lf 3178789) (lf 46732801187861)) (node (lf 35736342732817) (lf 188022797295638) (lf 3473749) (lf 35736342732817)) (node (lf 11879686309) (lf 1062975421309026468) (lf 92369446043676) (lf 11879686309))) (node (node (lf 13221798021) (lf 94905178124558541550665754) (lf 139105000063196) (lf 13221798021)) (node (lf 30238247673863) (lf 181425459019852) (lf 3244331) (lf 30238247673863)) (node (lf 125906229502117) (lf 1810525) (lf 3375461) (lf 125906229502117)) (node (lf 16040452263) (lf 16712016103) (lf 136350046027806) (lf 16040452263))) (node (node (lf 9740061023700435124228) (lf 139101174472885) (lf 3227907) (lf 9740061023700435124228)) (node (lf 18143619768341) (lf 6376005711) (lf 3506487) (lf 18143619768341)) (node (lf 1035923583082487942) (lf 139103053652125) (lf 3506547) (lf 1035923583082487942)) (node (lf 11879686313) (lf 7449927759) (lf 138550545711156) (lf 11879686313))) (node (node (lf 1204243) (lf 96111964126363120197550110) (lf 3522833) (lf 1204243)) (node (lf 1286173) (lf 1712273) (lf 3342661) (lf 1286173)) (node (lf 483375) (lf 6913040483) (lf 100065222246416) (lf 483375)) (node (lf 1482805) (lf 203417839222834) (lf 2031736) (lf 1482805)))) (node (node (node (lf 9798992004) (lf 855784546461073558) (lf 2056315) (lf 9798992004)) (node (lf 99516339626131) (lf 55531042021381) (lf 3326245) (lf 99516339626131)) (node (lf 1351717) (lf 14564384981) (lf 3408215) (lf 1351717)) (node (lf 11611185293) (lf 13208364209916567371814) (lf 1277980) (lf 11611185293))) (node (node (lf 2617434119) (lf 35738221977645) (lf 909407) (lf 2617434119)) (node (lf 47832446984211) (lf 5436448837) (lf 3522861) (lf 47832446984211)) (node (lf 1026919682631049348) (lf 51132995575837) (lf 3506533) (lf 1026919682631049348)) (node (lf 35737416622121) (lf 15638241449) (lf 105564391079976) (lf 35737416622121))) (node (node (lf 918828891648401540) (lf 139100905971885) (lf 3326211) (lf 918828891648401540)) (node (lf 1261025489527685140) (lf 7449862223) (lf 3244349) (lf 1261025489527685140)) (node (lf 26940786663433) (lf 52232641437727) (lf 3408249) (lf 26940786663433)) (node (lf 12953460905) (lf 16040911023) (lf 126456051843126) (lf 12953460905))) (node (node (lf 10109040946669330530323) (lf 106115691372703) (lf 3277079) (lf 10109040946669330530323)) (node (lf 85835946946058649289785356) (lf 51132995510293) (lf 3342663) (lf 85835946946058649289785356)) (node (lf 1532079) (lf 59930162520133) (lf 138548129792016) (lf 1532079)) (node (lf 1387137825643986964) (lf 2023603) (lf 138552827412566) (lf 1387137825643986964)))) (node (node (node (lf 4630618117) (lf 1107989974220062870) (lf 1007707) (lf 4630618117)) (node (lf 99516339626117) (lf 125358017388676) (lf 3309863) (lf 99516339626117)) (node (lf 55528894308389) (lf 14564368537) (lf 3178845) (lf 55528894308389)) (node (lf 4228259887) (lf 8781695141208057757862) (lf 138548935098396) (lf 4228259887))) (node (node (lf 13355786375) (lf 95509714830349899919622172) (lf 7449862207) (lf 13355786375)) (node (lf 100615582834835) (lf 5167947789) (lf 3391797) (lf 100615582834835)) (node (lf 30239321546759) (lf 16980353243) (lf 3457383) (lf 30239321546759)) (node (lf 35737416572945) (lf 68726792429613) (lf 136350717116456) (lf 35737416572945))) (node (node (lf 927828394321764486) (lf 9298010295745849426076) (lf 3383707) (lf 927828394321764486)) (node (lf 118757524684948) (lf 16040730831) (lf 3350935) (lf 118757524684948)) (node (lf 10920940892388331929608) (lf 14967038159) (lf 3539321) (lf 10920940892388331929608)) (node (lf 3959857203) (lf 15906513073) (lf 125357211287616) (lf 3959857203))) (node (node (lf 46730922074131) (lf 1581121) (lf 3522841) (lf 46730922074131)) (node (lf 990895282651824268) (lf 119311307415701) (lf 3260747) (lf 990895282651824268)) (node (lf 4094042157) (lf 13134568226422340206628) (lf 98966247473176) (lf 4094042157)) (node (lf 103366241173652) (lf 1126035161941164210) (lf 103366241173652) (lf 103366241173652)))) (node (node (node (lf 11074084997) (lf 8254890043) (lf 16980598971) (lf 11074084997)) (node (lf 30238247673875) (lf 117661570228358) (lf 3424553) (lf 30238247673875)) (node (lf 10773348923201055662084) (lf 6376104027) (lf 3514795) (lf 10773348923201055662084)) (node (lf 11879702695) (lf 57731273498665) (lf 105563719991326) (lf 11879702695))) (node (node (lf 22541666164743) (lf 139100906021045) (lf 991297) (lf 22541666164743)) (node (lf 100615985488019) (lf 15906513101) (lf 3522869) (lf 100615985488019)) (node (lf 10847144907794660253702) (lf 16980353237) (lf 3342703) (lf 10847144907794660253702)) (node (lf 106114751783057) (lf 16980484269) (lf 1474612) (lf 106114751783057))) (node (node (lf 82209907356971112272592904) (lf 4362592287) (lf 3178765) (lf 82209907356971112272592904)) (node (lf 10404369013426501156891) (lf 1712335) (lf 3178821) (lf 10404369013426501156891)) (node (lf 8560081976655523119240) (lf 14899970256) (lf 3441021) (lf 8560081976655523119240)) (node (lf 11289668611578937106450) (lf 130857454665904) (lf 1736788) (lf 11289668611578937106450))) (node (node (lf 46731190542357) (lf 106115624304816) (lf 3178785) (lf 46731190542357)) (node (lf 35736342749209) (lf 990909030104334484) (lf 3342673) (lf 35736342749209)) (node (lf 4094009357) (lf 128108474179749) (lf 125354526933016) (lf 4094009357)) (node (lf 1499191) (lf 16577781943) (lf 1499191) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83e10783ef042d 0x14a210bc1e10425 0x20c0f645298aba 0x9140fb45f583aa) (w 0x17e62b1850c8bef 0x11c42fdc5630981 0x20c0ea80cf040e 0x98c09982048bfb)) (q (w 0x121c253811f02d2 0x110422384430892 0x2ac067411f800e 0xeec01282968bff) (w 0x107421382f905f6 0x17e4238460185d6 0x81a302c3070c07 0x1582303c0b103aa))) (q (q (w 0x1f40f645618ac6 0x125629e84948c13 0x182e2e383bb0b81 0x5c2306c3e9084d) (w 0x179a135c26b04e2 0x18462bd860f8636 0x143628685630a01 0x150e22b854307cd)) (q (w 0x140a25cc5510971 0x89407045038aba 0x154428240e18646 0xc8e23680b4844b) (w 0x7c226cc5fb09b1 0x12e613e84db0972 0xa22282c1c502e1 0x13041024613839e)))) (q (q (q (w 0x18560ea81ee8983 0x13e230bc3bb0859 0x5a415384ab0a3a 0x186e1fd840a8c33) (w 0x102a30ec5e70bc2 0x91c215461f87fa 0x188e115842a8c43 0x11442564625864e)) (q (w 0x15742a744ad82d2 0xf941bc4627896e 0x18ae128842a8c53 0x5c2316c41f02e1) (w 0x157425b462f830e 0xd1c1de842c8c63 0x142428f84bc868f 0x141a31ac1ef0c67))) (q (q (w 0xde417a852d0a82 0x18e60a1820e8c6f 0x10b2284c51f0a11 0x158c299463b876a) (w 0x12ae25581688a67 0x130a31ec3450c55 0x75425b820708a6 0x93414444538c2a)) (q (w 0x18fe2a8855e896f 0x127e24f855109b5 0x129c26dc54b088d 0x93c0b84641800e) (w 0x136c27a423f847e 0x55226dc2a7000e 0x152c27a4643803a 0x191e1fc84088c8b))))) (q (q (q (q (w 0x5c2324c1d50409 0xde2120c24104a6 0x11442274253822e 0x9cc0c68170889f) (w 0x78410b81f903ee 0x144628f851088a3 0x45c0a9464b898e 0x193e13482828c9b)) (q (w 0x11da325c64b0411 0x924135447788aa 0x1622328c289050e 0x8942af465380fe) (w 0x11242238006844b 0x112622b84c0888f 0xf6c1ef82bf0789 0x115e0f081f4878b))) (q (q (w 0x1322251c4550945 0x5140b844c188aa 0x157e04186148993 0x5a222ac455097d) (w 0x129c0b444bf8c82 0x13d627a82a6894f 0x163a11cc23902e1 0x8c0fb464180fe)) (q (w 0x195e0c681f68cab 0x17f232cc08303dd 0x194a2fec0a304ca 0x74c0fd46538106) (w 0xf0e1e183828cb7 0x11ca32ec0a30415 0x1104003465f8a06 0x150425044418886)))) (q (q (q (w 0x17fc30183088887 0x192c18444a18156 0xbcc32f80ce8c07 0x96e12d820a8cc3) (w 0x8e202cc1a500b1 0xf941bb42398486 0x69402d466383de 0xa0c0df823880b7)) (q (w 0xcc41794665850e 0x19a61d684088ccf 0x7d230dc3110c35 0x62c21483f5030e) (w 0x19b60e082868cd7 0x1022337c3150815 0x19ce1fc8671874e 0x30e00580090185))) (q (q (w 0x115a295c63f0a55 0xbca31fc1e10caa 0x15aa286c3070a1a 0x9240b846558086) (w 0x72c0b8423b8476 0x19d60e582888493 0x5b40f1812d03e9 0x19de1d3840c82db)) (q (w 0x24c06d801f03f1 0x10e41f1820c8127 0x15442a08565098a 0x8ea106c5350a6e) (w 0x14d6143828904da 0x7040b8823b0c9d 0x8e229ac5350396 0x90c33a45518382)))))) (q (q (q (q (q (w 0x836106838e8acb 0xdda112c2250849 0xedc08984250a56 0xa240e5826a876f) (w 0x150429b44258506 0x8d611a83b68a57 0xd8616f835706c1 0xede2f783510b51)) (q (w 0xa1a296c5410a59 0x90c11c826b033e 0xa240e4826a8a6f 0x1540d545418506) (w 0x8e429b826b037e 0x7da02ac5410486 0x9b412441ab87ea 0x90e141828904d2))) (q (q (w 0x10a2124c26902e1 0x68431745378776 0x7dc0fe81e30bdf 0x25417e462f8512) (w 0x113e227800685fb 0x8e2327c2590505 0x19d6144828704da 0x78410b81a30429)) (q (w 0x19e61b3838e8347 0x3e232bc65703f1 0x19ee13a820f034a 0xe4233ec19f041d) (w 0x9ac143467f86ce 0x1a0e19f82fa8d03 0x8f40b8826d0cd9 0x8f40b8466d8496)))) (q (q (q (w 0x21c33346858496 0x5ac0b782568d0f 0x9b433e828684af 0x1a26137820e8cfb) (w 0xa44153864509c1 0x19d42a8824289c3 0x109c1f883868c8b 0x91c31782828ceb)) (q (w 0x840c7812c8c5f 0x16e01d805a8d17 0x102202cc03b00b1 0x2442fb468d87fa) (w 0x96e058825a8123 0x11422fbc24f0cd5 0x113400344518346 0x11162228006889b))) (q (q (w 0x1ba003c44b000d 0x12940b4406f88d2 0x5a625481688897 0x77a0c2c4af0309) (w 0x132c11341df8966 0x11a627882a6844f 0xa9a252c4f3054d 0x13e415344a989ee)) (q (w 0xa9e27d82a6895f 0xda2192c5150649 0x148c1b444b38a4a 0xda629083688997) (w 0xf9a278c54507cd 0x151c1f344f38a92 0x89e2b1822687cf 0x13c2192c5630649))))) (q (q (q (q (w 0x147c23a44f18aba 0x1be28f806e88eb 0x119a23ec4dd08f9 0x13740c2446789ba) (w 0x13562ac84d4830b 0x112a248c5590921 0x1564234444b8ab2 0xda62ac836888d3)) (q (w 0x1112244c55b0911 0x156c25244458ab6 0x116e2a5845a894b 0x13aa245c54b0915) (w 0x14f427144dd8a96 0x1e29e800689c7 0x12a20b4c53d02d1 0x147427244a98a7a))) (q (q (w 0x13ae28e84ec89cb 0x12ba226c51d0899 0x135c23244af8a3a 0x123e26b848e88cb) (w 0x126223dc4d708f5 0x135c22e449989ae 0x121626b848488bb 0x198a26bc2a90c01)) (q (w 0x45c1bd44ed822e 0x45c31481ea89ef 0x13ee1d185e289f3 0x7e432b801f0259) (w 0x18c429484f88a2b 0x1476260820689f3 0x7b228fc2650c0d 0xad430c45218c4e)))) (q (q (q (w 0x148e1bb837902f2 0x2de05e80b7001d 0xa0c0df81c90491 0x9b414340bd8512) (w 0x2f434281bf0493 0x149614582fe817b 0x78c29ec02303e9 0x17dc0d0817102da)) (q (w 0x5b631782890506 0x7f42a2c68b01ed 0x10ac0c5862c8a8f 0x91c0b6418b885a) (w 0x8c0c8812c82db 0x10ac1fa81f503ee 0x6fc0b84549885a 0x27c22341bf8392))) (q (q (w 0xc2e1f9830a8393 0x159a2a5c1390cf1 0x77410341bf837e 0x18ea04fc09f0ab3) (w 0x28c330455b864e 0x158e20f842a8abb 0x9fa2b3c1370411 0x29c0e4427f84de)) (q (w 0x7260518206814f 0x17de23485390771 0x12c2300c26b0509 0x812303c1b90896) (w 0x5e41dc462784c2 0x189e0ed86268c53 0x196a316c1e103ed 0x654105465b821e))))))) (q (q (q (q (q (q (w 0xc41c84663832e 0x6640ca86788cd7 0x1a3e12381fa8333 0x1a46020808101a5) (w 0x10141bb852d0aa5 0xb3c1c6455386ce 0x91c12285968d27 0x18b2140c2810d2b)) (q (w 0xbc3354697848e 0x1a6623b85568cd7 0xdea34dc24708ad 0x10aa1bdc2b30572) (w 0x7f234ec1fb07ea 0xae41ba469f8d2a 0x1a861df812c8573 0x1a6c34b8023085a))) (q (q (w 0x6600c81548d47 0x12aa352c1c102e1 0xe420d7c1af0366 0xd9c1cf854b0596) (w 0x18fc09641b38272 0x112424d445788ae 0x55c24f827c8893 0x1a9e1288346893f)) (q (w 0x1994354c1a90471 0x1a9202ac54100aa 0x1542b541cb8396 0x14f40fb40558b42) (w 0x14f435081f48a7b 0x14f61f483ef0852 0x1134053813d0411 0xa82053c4ab094e)))) (q (q (q (w 0x187a150c39505b2 0xeec21342d98636 0x15063368242872b 0x102a28ac51501b5) (w 0x9142c346658636 0x1a8617182aa8cdb 0x362352c3bf0859 0x1032024c0490172)) (q (w 0x2c418346ab875a 0x9c1bf812c8d5b 0x110426f829086ff 0x6941ff81468d5f) (w 0x1ac62fc8306834b 0x3a359c36b0705 0x3a05fc0bf0182 0x1834334408f811e))) (q (q (w 0x195c1bf40c18776 0x195e19f842c8c1b 0x1ad6107803b01f1 0xbca047c097011d) (w 0x2ac18446b7863e 0xa0c11485ee8d73 0x7540f642298512 0xbe401282fa8bdf)) (q (w 0x1af603e80ce8d77 0x7b235fc39b0811 0x153420246c18c66 0x17d2362c5f90d87) (w 0xd7a311c4550c46 0x8a40fe46c785ce 0x1b2604381ec8453 0x144a365c54f0809))))) (q (q (q (q (w 0xfd431e451d8a3a 0x1b3e03f84a08d9b 0x1b462a184b503d9 0x130a0e4c1d50391) (w 0x9940e446d389e2 0xfee1fd84088393 0xa5a36ac2e306c5 0x184a36bc3bb077a)) (q (w 0xe8c20246d9848e 0xbe41f984268db7 0x103215dc2bb057e 0xecc20446dd8766) (w 0x1b860ea86088dbf 0x55a371c3d107b5 0xff433446e58262 0x1ba619f82f88dcf))) (q (q (w 0x1412375c09503f1 0x6f40b041bb8376 0xc542034505828a 0x1bbe013812a8ddb) (w 0xe0c378c381031a 0x1bd6128858c8de7 0x1bde03d8089089d 0x15a35ec0fb0d79)) (q (w 0x16410780390176 0x82401983088073 0x155c2a684c10bf2 0xb1414e40578166) (w 0x131c288830680b3 0x33c34c8404858b 0x1bee1fe86de8df3 0xdda34cc69901a5)))) (q (q (q (w 0x192c18346fd876a 0x1bfe16182948c97 0xa7231dc22b0c75 0x18c4365470189d2) (w 0xd7416a83628d97 0x14c13a80f885ab 0x1c0e115855a80a7 0xf6c1f082d707a5)) (q (w 0xf4e013829485af 0xf861de82e307c1 0xa221a3c24d068d 0xe7433f47058456) (w 0xaee15e82ba8cff 0x135a15ec3a90a09 0xe742a943398672 0xe5c1f5839889af))) (q (q (w 0xe661cf854a872f 0x15ea129c36704a5 0x148420245058caa 0x1a433584be8a43) (w 0x7bc0f581970436 0x1154324820902a6 0x4e40ea84c10946 0x54c0bb81ea8a97)) (q (w 0x75425184550a96 0x11240a9454b8272 0x4e41cf8199033a 0x1a422641998732) (w 0xde4104801b0cd6 0x18c429485fb03de 0xd9c0ea849d0936 0x67609c839f022e)))))) (q (q (q (q (q (w 0x11542a5801303dd 0x104c279444983aa 0xddc29182b50c52 0x54c224853106f2) (w 0x112c29c819d02aa 0x4e41cf81b30956 0x45c0ea819906ce 0x67620d84f28333)) (q (w 0xad42fb841509e5 0xddc0bc8199033a 0x6cc224853106f2 0x4e41cf815502a6) (w 0x12cc2a1419d86ce 0x105631981f08367 0x10a4193822b05e6 0xfbc28a441b884e))) (q (q (w 0x107419d862a8853 0x1126161842c8677 0xfbc17e860d0dd5 0xc6404a840b07da) (w 0xe0c16083d285fb 0x3061dd80c10702 0x33a18ec31d06b9 0x87410243d38c0a)) (q (w 0x2ac068444b8436 0xefc127842c89e7 0x28414c84da8a2b 0x82229cc307060a) (w 0x22a2a5c0af03ba 0x482045c44108d6 0x1ac42a6446b82ea 0xc1a2a9c0ab0db6)))) (q (q (q (w 0x2cc04545f78d8a 0x1ba2306c0ab015e 0x14a4276462b861e 0x10142ab854f08aa) (w 0x2c410546338106 0x13bc14e465584ca 0xd3430c466b889e 0x125c09f46b18696)) (q (w 0xad41dc413f889a 0x45c1b3825306ee 0x1166220845884a7 0xa2224bc0ab07a5) (w 0xf941c746c58476 0xb061608448871f 0x572224c11703dd 0x109a00fc161003e))) (q (q (w 0x3ec2fe46e987ea 0x16fc2d0858f0bbe 0x1f42c846eb8b96 0xc4c1b145918106) (w 0x1c2626483968e0f 0xf4a191c4450645 0x1b2207fc0ff014a 0x2ac10346c98462)) (q (w 0x294183470b83aa 0xdc14f470d86a2 0x1c3e08781f4806f 0x1c4627a84dd0539) (w 0x1972389c1390c91 0x20c068465d8272 0x9840c081988e2b 0x18c40ea871303d6))))) (q (q (q (q (w 0xddc24d85330bf6 0xd9c08b849d0a52 0x126e0a98199873e 0x1c5e1c186ef0701) (w 0x1aea315c2e90c55 0x82a38cc33f05d2 0xdda38dc67f0606 0x126a38ec17b0302)) (q (w 0x126e1cf8139022e 0xc2222cc4590089 0x154a38fc29b0166 0x155c26081390e36) (w 0x7c22a9c54d0a66 0x45c0f5471b821e 0x4ae011812a8e43 0x1c8e050807701a1))) (q (q (w 0x46608c828f06f1 0x4ee09d829b0cfd 0x19fe05080a9089d 0x37a392c02d0d71) (w 0x9bc14340df8442 0x1c9e1d7812e8443 0x1ca601f80a901a1 0xa74016803302ad)) (q (w 0x113c14d83088e57 0xc7c178472d8cfe 0x1cbe27382a70522 0xbc2192c2230649) (w 0x1a4a15cc28d0572 0xaaa349c5390532 0x424023473186b6 0x111c34984f48213)))) (q (q (q (w 0xcca349c5330bf2 0xcca399c4a90a32 0xb9c1b14735854a 0x1ce614682f08e6f) (w 0x1c4409c854b09b5 0x1adc159828f0e4a 0x130417982f509e6 0x153c281855708ee)) (q (w 0x2ac18386b90592 0x1cee202854d0bf2 0x1dc04082c90cd5 0x83c0d686e48e7b) (w 0x16a434a827f04de 0x562107c5d30bba 0x1c3c26b46e58e1e 0x14ec12886e50c52))) (q (q (w 0x1a5435146e583a6 0x1b94351c58b0b1a 0x1522372c20f06da 0xdb4351836d04a2) (w 0x1a540e8827e8d47 0x174c2ee856f0b52 0x150c37280430d46 0xc9c190832b0652)) (q (w 0x155c251843f05e6 0x15342fb80a5013a 0x140c29483670572 0x1bd213fc4050a9e) (w 0x196c2a1456f848e 0x1534177832106f2 0xde6039854f0a52 0xc961f1832503bd)))))))) (q (q (q (q (q (q (q (w 0xde419284170a85 0x10142a681e70ade 0x104c192854286f3 0x3241bc820f0652) (w 0x1134349827f00fe 0xd9c08c82b90cfe 0x128c2a6843f03ce 0x153c29485030aae)) (q (w 0x2a4050809d080a 0x152213fc5f7014a 0xde62ea8325848e 0x104e1ff826f042d) (w 0xc9c21f836d06f1 0x10142a7850305e6 0x105e21d85dc86f3 0x174c2ee84130b51))) (q (q (w 0x17ce21d84138be6 0x29404e843f06f2 0x5021bcc27f0bee 0x1a8e0aa8159032a) (w 0x10fc372c56f03f9 0x1a8c087807f00e6 0x28404084450926 0x2a413f83790192)) (q (w 0x10142ab84a30bee 0x274052827f0be6 0x15a213fc43f0bee 0x8c04d43798d8e) (w 0x39c2e586970d36 0xbb421083790666 0x10ec1994023864e 0x15a433385e88ad3)))) (q (q (q (w 0xb2423485170046 0x28439183090086 0xbcc35b869300ce 0x155c23b843f018a) (w 0x4ec13f83490bf2 0xae408c854d0a66 0x153c281852906ce 0xd2c3494023880a)) (q (w 0x46415c802300ee 0x14a428183670276 0x10142a685330a9e 0xfc068402384fe) (w 0xa72033c67f089e 0x19c2748309000a 0xd3415384a50cfe 0x15342fc855708ee))) (q (q (w 0xbcc17a82b30d6e 0xa3c202854f0a06 0x10142a7850305ea 0x17ce01981548ad3) (w 0x1a6e054803f0612 0xc2424980c90d45 0x128c34d873d088a 0x2042a685f90aae)) (q (w 0x1b9420b46f580ee 0x1bd4087807f00e6 0x9fc011843f0ad2 0x1b340fd470f880a) (w 0x162e34b856f0b16 0x1cc087843b0d3d 0x10142b4807f0dea 0x8e13f80230e1e))))) (q (q (q (q (w 0x14cc2a984370731 0x15342fc80ab060e 0xae4358427f880a 0x76c0ab8113032e) (w 0xfc34d820b07ca 0x9fc39e813700ae 0x140c2ab84a30982 0x1ae439d854f0a52)) (q (w 0x15342fc80ab060e 0x16e2011c023080a 0xa3c34983290c42 0x28417982f5064e) (w 0x16d41b383e90152 0x1664137821707fe 0xfe2d6809d014a 0x1cc03f866d0c59))) (q (q (w 0x16d41b382b9007e 0x1664137821707fe 0x16bc2fb809d014a 0x153c2948503087e) (w 0x8c2d684050a9a 0x9bc05f86b4832f 0x117402380fd0b32 0xc2437c82c9054e)) (q (w 0xa434980a10e46 0x9142a38097011e 0x17e42ab847706da 0x10fc2d785ad0a9a) (w 0xacc19386b70692 0x140c17a828f05e6 0x8c0cb84050a9e 0x1c04184409786ce)))) (q (q (q (w 0x23c01f84a50052 0x91404b8547069a 0xc942dc86670b0e 0xbd435b83270566) (w 0x153c281836d05e6 0x16bc202854d0bf2 0xa60cb843f0046 0x7f4345822901e5)) (q (w 0x1fc2c3836d048a 0x10fc2d7802900e6 0x37c03740298046 0x27c0ee810301fa) (w 0x11ec22e844f008e 0xacc1478725054e 0xbd42ff84f30d6e 0xc1c35c82c905e6))) (q (q (w 0xd1418e403f8156 0x23e1a48301008f 0x161c047843b0b71 0x153c281803f00fe) (w 0x15542ab84c108ee 0x15342fc80ab060e 0x100c17680c5080a 0x77a011c0230052)) (q (w 0x1aba014c12102ca 0x23e054803f8142 0x58c0a040978566 0x1a8c235812102ae) (w 0x37e21f85d4817f 0x6b4079c2470511 0x5400e814182b2 0x2842ab84a30d5e)))))) (q (q (q (q (q (w 0xbd415985f70152 0x10142a7850305e6 0x7f621d820e832f 0x1a242d4422984ee) (w 0x1264351427f8ba6 0x9fc33382288573 0x5400e81550262 0xbcc17a8197012e)) (q (w 0x153c28185570946 0x17dc05280ab013a 0x6fc1424197880a 0x78c028826b00ba) (w 0x5f40fd817302c6 0x79c087846b0242 0x1674123855708ce 0xa6423081410d2e))) (q (q (w 0x124c226848d017e 0x79c2ab84a3088a 0x10142a685f9060a 0x5060d6828480bb) (w 0x31c064805d03f9 0x65c039807f0102 0x2a405280df04ee 0x17dc04e80ab0142)) (q (w 0x10142ab84a30046 0x145c1a6846880bb 0x9ec20b84210666 0x4140818378818f) (w 0x5641938349018e 0x1a4400a84a3003a 0x1adc39482b3007e 0x155c23b802305ea)))) (q (q (q (w 0x10142a7850305e6 0x10ec13f40c780ba 0x6b40aa813101e6 0x10142ab84a302b2) (w 0xfc00a801d018e 0x8c04e80ab014a 0xacc2ab84770e52 0x153c28182f305ea)) (q (w 0x10427040c7880a 0x31c18480d10592 0xbcc17a86b70566 0x140c2ab84770046) (w 0x10142a685f90a9e 0xd3439740c780ba 0x1dc227854f0a06 0x5f620280a90102))) (q (q (w 0x3c0b88053009d 0x840c780e301ca 0x94407b86e501ea 0x17242cf858d0bba) (w 0xab4196843f0043 0x1741a4832702fa 0x29404e807f00e6 0x13e01180ab018e)) (q (w 0x163401083450bb9 0x1cc1a4843b087e 0xab405580a5013a 0x8c02782f1011e) (w 0x174202854f0a06 0x86063808100fe 0x49c0ac826b0281 0x162c2e6859d021e))))) (q (q (q (q (w 0x9dc34a820f0d2e 0x10142ab84a30876 0x1fc03980230042 0x32405280ab013a) (w 0x18b42e54021818e 0x196c34d40238d2a 0x17e42ab84a300ae 0x10dc1c7404f8a9a)) (q (w 0x19ac09c820b0412 0x10ec34a8023009e 0xc2416485330982 0x10142ab854d0bf2) (w 0x20403b807f00e6 0x55423581568047 0x8401180de809f 0x1aba010c05d018e))) (q (q (w 0x542704023802a 0x14e18480d10592 0xbd415983070d6e 0x842d8405d85e6) (w 0x75c38e82368043 0x10fc2de811703e2 0xc8433583670a86 0x11342698333054a)) (q (w 0x45c21181f080ef 0x10ec03b408f8c66 0xacc054852908aa 0x153c28182f305ea) (w 0x17e418280670a36 0x11dc2fb80a10a9a 0x1abc07384050aae 0xacc2fb80a90142)))) (q (q (q (w 0x153c28182f305ea 0x96421c40c7880a 0xffc0e983e30426 0x45c16585d90cb2) (w 0x16f42e482a70a72 0x1dc195843f060a 0x2742b0852908aa 0x2a417982b30156)) (q (w 0x17e418280670a36 0x11dc2fb80a10a9a 0x153c28182f50aae 0x23c2c44077880a) (w 0x155c22a80770cce 0x10142a7850305e6 0x2a405086af018e 0xbcc17a82b30bee))) (q (q (w 0x1de202854f0a06 0x28611b816909a1 0x7c40eb80c782ee 0x7c2064c5bd0cb2) (w 0x9ec2de80c901da 0x140c179855708aa 0x10ec0ca84050a9e 0x74348815502b2)) (q (w 0x11dc17a8077002a 0x153c28185570946 0x10fc2de4077880a 0x8403b80830193) (w 0x7c40c083b880ef 0x16fc319811701c7 0x19fc29d855708aa 0xbcc17a82b30bee))))))) (q (q (q (q (q (q (w 0x25c202854f0a06 0x140c17982f50bee 0x25e21d84050a9e 0xa1407a80e50395) (w 0x9bc2e38345049a 0x194c21d859b0b76 0x2ac04b80730106 0x31a04bc5f7014a)) (q (w 0x19640f881d701da 0x65421d82770b7e 0xbd400e815502b2 0x204020869105e6) (w 0x128c23b8077012e 0x153c281855708aa 0x14a03bc021080a 0x1adc39485f9007e))) (q (q (w 0xfe17982f50566 0x1c74033853b0771 0xdbc32c81f103b2 0x11542df8633022e) (w 0xbcc17a82b30a52 0x11dc2a78503007e 0x14e202854d0aae 0xfc029808f0b7d)) (q (w 0x155c22a847705e6 0x10142a6854f0a06 0x171a01fc0770042 0xbb420180470876) (w 0x194c1a480c50602 0x8401f80770106 0x8601085be807f 0x7c40eb81770d61)))) (q (q (q (w 0x5640ca80210cb2 0xbd4159801d02aa 0xfc040804105e6 0x155c22a84a300ee) (w 0x86202854f0a06 0xb4084403f8b62 0xdb419285e8808f 0x37c21d85bf00a7)) (q (w 0x153c28182f3064e 0xae42594067880a 0x132a03bc1550716 0xc8414e854309d6) (w 0x190c3574081854a 0x13a047c0230272 0x139c2a1848f0716 0x1384148806d0642))) (q (q (w 0x25e01882b30d5e 0x10e412c82810b7d 0x174a063c3210656 0xa2412382390cfa) (w 0x5640d680e58b7e 0x27404b80ed803a 0xa642fb85570946 0x10142a685f9060a)) (q (w 0x5940b18266812f 0x10e40d681530242 0x123c1c58389018e 0x137c273854309aa) (w 0xa4403680ad0642 0x25c00a802309c2 0x15842ab84a30532 0x17e418280310566))))) (q (q (q (q (w 0x9dc2fb84050a9a 0x124424780be812f 0x3b414884df09ce 0x10142ab84a3013a) (w 0x104a05fc0310566 0x103c2df82770c42 0x2b426f83690a86 0x54011829100da)) (q (w 0xc9c04e8097017e 0x17e418280310566 0x25e2fb84050a9a 0x10e420786210bd1) (w 0x80404087110596 0x1abc00e81550406 0x23c01183270ac2 0x16fc1598031015e))) (q (q (w 0xc142ab84a3012e 0x17dc202854d0bf2 0x20627282908047 0x10ec011408f891a) (w 0x140c17982f501be 0x8e03384050a9e 0x19e14c81350c31 0x25e134826d02e1)) (q (w 0x214195832f09b5 0x4e0098018815b 0x19aa00cc0630089 0x6c425340458272) (w 0x1cc31780de817f 0x17a2011c1e70046 0x8e01180c78876 0x3b6088822f03e1)))) (q (q (q (w 0x2bc30a81170d5d 0xc14018855708aa 0xacc2fb854d0bf2 0x153c28182f305ea) (w 0xb2c1e540f5880a 0x106410284390272 0x3de0b3826103b6 0x13b2011c0230b7d)) (q (w 0x3d2071c11701c6 0x15ea07ac615022a 0x38c3574109807e 0xacc294855708aa) (w 0x153c28182f305ea 0xc14018844f0a76 0x17dc202854d0bf2 0x185c12185cc8243))) (q (q (w 0x45c0a0c22b024f 0x4840ec81ef03da 0xc9c210855708aa 0x10142a7850305e6) (w 0xa3c0a081f08243 0x155c22a8121022a 0x140c179832705ea 0x115407a84050a9e)) (q (w 0x135a07ac4050aae 0xf435181590c52 0x155c251828d01aa 0x13e206ac53b080a) (w 0x35417884f70e06 0x153c2948503022e 0x173206ac421080a 0xd1409341218a82)))))) (q (q (q (q (q (w 0x354043858f049a 0x1ec04484450926 0xc1401880730dee 0x274202854d0bf2) (w 0x116206ac0f50bee 0x5fc031c15900c6 0x106421c412782ee 0xb34093823704c2)) (q (w 0x133c02c866b0596 0x45c0ce81eb088e 0x7aa02cc1d50842 0x129c0288111024e) (w 0x19ac389826304c2 0x139c14882a3055e 0x22422384630dee 0x47a0a0c1d500f6))) (q (q (w 0x10aa0b2c1d50222 0x4e42598543081e 0x8ac11b817702a6 0xc9c07b816503d6) (w 0x42c02c814105e2 0x133c06a86ad03aa 0x111c277853f0906 0x21c044807b0dee)) (q (w 0x130401f810901ea 0x155c23384550946 0x1584299854f0a06 0x15342fc83050062) (w 0x9dc21085f7080a 0x8e063802301be 0xccc28c84e30521 0xca427a40318566)))) (q (q (q (w 0x6d405f4059865a 0x3561a2858e817f 0x2fc0ca845902a9 0x1cd207ac447094e) (w 0x17c0dc40f78546 0x129a0b2c2dd00bf 0x1aba0b3c1530266 0x5a617982f50566)) (q (w 0x5f604481150c29 0x8bc11681af02cd 0x5920b3c1d503d6 0x112c07a4165809a) (w 0x53c02f417f82ee 0x434078405f80c6 0x48609085d68303 0x38a0c7c2470a6d))) (q (q (w 0x76422780e38a76 0x1c6c33a4195851e 0x65e1dd86170456 0x5520d8c02d0be5) (w 0x6c4184802f0056 0x107416f82aa8363 0x3541ca835f036b 0x1ce20dcc2ad0bc6)) (q (w 0x4820dfc2a706f6 0xe407c4197832e 0x9bc05d82e705be 0x160c2e985a906be) (w 0xc9c14581970bba 0x6d201cc2f305ea 0x4841af839505c6 0x6e404484e08243))))) (q (q (q (q (w 0x21c090832705e2 0x174c29a85968113 0xe404380890bba 0xd241a8834b069a) (w 0x7bc1bd81948073 0x22608b82f305ea 0x1bdc1a5834d037d 0xe408b81b10112)) (q (w 0x128c011803f087e 0x14a4281855708aa 0x10142a685f90a9e 0x5a4057806e8073) (w 0x15c0be855501d2 0x140c17981d503da 0x10142ab84550a9e 0xbcc17a86b70062))) (q (q (w 0x11540be854f0a06 0x822037c4050aae 0xd3c1848045808a 0x22603d81d50162) (w 0x47c1308419044d 0x3a60ea811103d2 0x4e438984370725 0x58c02881268243)) (q (w 0x12cc2a1821f046e 0x3a40f581218242 0xd3406e82a7055e 0x22408581410696) (w 0x21c0ea85330bf2 0x1104266847f0dee 0x1114230800708f2 0x10d40d9414180f6)))) (q (q (q (w 0x58e10482070272 0x7ac0b183030241 0xd4408580dd01d2 0xc7c19980f70562) (w 0x130421f814105e2 0x153c28184670946 0x146c043854d0a66 0x1104266847f0dee)) (q (w 0x1114230800708f2 0x5f4011806f00f6 0x75402b855708aa 0x1be01f8039080a) (w 0x592022c3030089 0x49c0268063029e 0x1104258845f05ba 0x118408b813300a2))) (q (q (w 0x11fc085828d088a 0x5fc32640dd8882 0x13fc06e40e9822e 0x13402f40dd81d2) (w 0x37416382d1024e 0x22408580e90266 0x21c08b85f9051a 0x12c423f845f0dee)) (q (w 0xcca026c07b0882 0xbc202fc37b063e 0x21c08b805f009a 0x111c0b386f70a36) (w 0x18540f5807b089a 0x5f402b806f022e 0x8c01f803903aa 0x115425184c10a9a))))))))) (q (q (q (q (q (q (q (q (w 0x14a4281855708ce 0xe621d84050a9e 0x16ea026c1390725 0x39405b85d301e6) (w 0xc0420185d5063a 0x3bc13d8159035a 0x146419383490666 0x88c10e81590952)) (q (w 0x7400a801703be 0x137c14880110006 0x128c17684af08d2 0xacc35b855708fa) (w 0x153c28182f305ea 0x12543514011880a 0xc8c237801d002a 0xc241c6806d016a))) (q (q (w 0x4416482cf069e 0x128c29985f907ca 0x153c28182f50aae 0x12340144011880a) (w 0x1400081b10102 0xbcc17a82b30022 0x155c2a784a30a06 0x8c01f85f9080a)) (q (w 0x13a008c6c30072 0xc24015802f011e 0x427080010592 0x1ba41f482128003) (w 0x16f4213826f0176 0x15dc2dd860b0b36 0xa615984e0802f 0x140c17a86b705e6)))) (q (q (q (w 0x1882015c4050a9e 0x175400b8543081e 0x5405a830900ee 0x11b40158003003a) (w 0xacc00084a506a2 0xbcc193854d0bf2 0x153c28182f50d6e 0x5e20285570946)) (q (w 0x9fc10b803b0349 0x177413780bb01f2 0x171c2c185d30b52 0x10fc1a48351002e) (w 0xfc01180390022 0xe02008c023069a 0x1e4056401787e2 0x16fc31785d48057))) (q (q (w 0xe42f4843f00e6 0x10d42a140118022 0xee1d28380805f 0x77401780af0ab1) (w 0x109c1dd85d6805f 0x804184403f8c42 0x7400a8155053a 0x132c0178543089e)) (q (w 0x552036c34d0bf2 0x152c227801d002a 0x1b4207803e802b 0xa9c27480150272) (w 0x17e400084af094a 0x13042df843f069a 0x1adc2a685570946 0xbcc17a82b3064e))))) (q (q (q (q (w 0x17a4202854f0a06 0x5600d866a8003 0x4dc01fc02d009d 0x4dc01f830880db) (w 0xfe24484450166 0x170c305836b0075 0x5d4303403b8b82 0x76c2458663017e)) (q (w 0x15c0d8806d0e56 0x130401f84e9002a 0x15342fc85570946 0x13ac14e40158036) (w 0x1be002802f0996 0x155c260854d002a 0x10140008303069a 0x15bc30b85e2802b))) (q (q (w 0x2cc2df80ad00ef 0x15342fc830900d2 0xd3401c8001087e 0x140c17883270046) (w 0x108400884050a9e 0x21403b407b8292 0x198c0ba84a680ef 0x1b439581db0916)) (q (w 0x19ac27480570362 0x128c2608077007e 0xd342a685f90aae 0x153c28182f1064e) (w 0x10fc03d8303080a 0xe421080110002 0x153403781490046 0x10141a685570982)))) (q (q (q (w 0x8c03d84210022 0x52401c85bf0292 0x53c31380be80db 0x602037c44708b2) (w 0x38407a80bf02ee 0x13c10085430832 0x11e4223846b00de 0x1de2208487000e)) (q (w 0x12ac03180eb0309 0x814099814b00a2 0x13042a18419086a 0x18e22684670946) (w 0x54c087868f0ba9 0x43203dc1d30402 0x5ec02880f100c2 0x5640ab811f0266))) (q (q (w 0x150c031841901c2 0xad415b807700f6 0x128c26082a7055e 0xbbc039846708fa) (w 0x1a40038479089e 0x1204259803b0036 0x183401f844f08c2 0x5418480690166)) (q (w 0x128c036828b0036 0x10142a685f90aae 0xe400883510002 0xd2c210843f0042) (w 0x1e0a48023069a 0x11410284370099 0x175412381fb03a6 0x10fc0378153021e)))))) (q (q (q (q (q (w 0x121c027834d00e6 0x17e4299871f0882 0x4e4260854b0a9a 0xe4000801b000e) (w 0x155c25180210046 0x5242108011080a 0x560a480390b7e 0xbc4009802b0115)) (q (w 0x4e42a5871f002a 0x8c000834d000e 0x128c26080210072 0x17e42a785030aae) (w 0x108400884050a9a 0xb2438840018292 0x2ec1ff8450800f 0x600080c68023))) (q (q (w 0x562009c34b0e21 0x148c0c182dd0032 0x19c028811309ae 0x10cc20c8679026a) (w 0x13f41b3810b09e2 0x1c4422d8465090a 0xd2c27a82a708d2 0x1a418482c906a2)) (q (w 0x14cc179807900d6 0x119c28185290bf2 0x155c2a7854d0946 0x8c0108005080a) (w 0x4146828f0292 0xedc05d8412802b 0x16fc31785830ba6 0x167c00885d88033)))) (q (q (q (w 0x642de85790b92 0xd3427a84470276 0xa3400a83510696 0xe40118301051e) (w 0x10ec00081490042 0xbcc039854d0a66 0xbc4202854f0a06 0x46202854f0a06)) (q (w 0xc2409c82c90025 0x1600280af0a96 0x82c08982630d61 0x15c09b81b103b6) (w 0xd3427a84470166 0xa3c14680050696 0x128c28185f905e2 0x155c2a7854d0982))) (q (q (w 0x52401180110db6 0x1a1414140058002 0xc9c21d80528023 0x16fc0a48001000a) (w 0x10fc2ea81490072 0x160e782208003 0x15a009c2450c25 0x8f40dd401583aa)) (q (w 0xa0c13481ba8033 0x6ec124401b8512 0x8600d823d0d0a 0xc22011c36706ed) (w 0x6ac31e402b805a 0x21c2bb403984a2 0x5c201dc6530ae2 0x5c201fc1bd038e))))) (q (q (q (q (w 0x882022c27504e6 0x19f434240198032 0x42d8404d8036 0x6600c801a809f) (w 0xa0c14481c504d5 0x8f40dd86808037 0x17a200dc01b0496 0x13c21d8613048e)) (q (w 0x1c9c0b0404f8baa 0x13c2df405182b6 0x15042cf404f887e 0x6c2e440538b52) (w 0x1600285d480af 0x12030c2df06bd 0x10fc0294005887e 0x161a880050876))) (q (q (w 0x10ec2e9843f00ad 0x161a880050b3a 0x16bc33d826f0021 0x16e421f85ad0176) (w 0x1408485990876 0x17dc000834906a2 0x1342ea4005813a 0x10fc21d80050bd2)) (q (w 0xeec00b40058b96 0x16e2008c395075e 0x10fc21d85af0a82 0x1600080050b5a) (w 0x16842ea801b0bd1 0x10fc28f80010b62 0x10142ab84c10876 0xa12000c04f000a)))) (q (q (q (w 0x8cc11240058396 0x191a00bc6870662 0x48c1e1404d8756 0x43c0398636809f) (w 0x17fa029c1f503ee 0x1cca02bc2f50cbe 0xd6c0304063851a 0x1a615f835e80cf)) (q (w 0x172035c3d107b9 0x131c28184750a22 0xebc1c1406d8986 0xc6c36e406f8776) (w 0x1e6261820680ef 0x33c06880470d71 0x11e05584750a22 0x15e03f810500ad))) (q (q (w 0x1cc03f80390b1d 0x15c12385d48073 0xbc227405380a6 0x11c414d82a70bf6) (w 0x1284330831f069a 0x2ac08284970bfe 0x1ee36c85d4805f 0x14c146828f005e)) (q (w 0xfa41f7863d0b1e 0x1342f283670dbe 0x9437f402f8072 0xfbc0fc83850706) (w 0x131c04f402587d6 0x82a029c44f008e 0x11c0298033098e 0x1ccc22e81050d9e))))))) (q (q (q (q (q (q (w 0xa3414782ef054e 0x42f340338156 0x14e2e586fb008f 0xec409280250811) (w 0x20637d85ca804b 0x11a042c43d0bd1 0xbc2bd408980ee 0xd2c019402f8bc6)) (q (w 0xbc092806e8067 0x21404486df07d6 0x1982017c053008e 0x14341a880550206) (w 0x4c2c7833100fe 0x15ec2ea85e90156 0xbc023805300ee 0x4e2df802f00f6))) (q (q (w 0xc241a6802d0e21 0x11cc28780d1060e 0x11d4284805c805b 0xbe25a84bd0bf2) (w 0x1752029c0ab0bea 0x1762f48055887a 0x1b72029c08300a5 0x6a41e2406f8c22)) (q (w 0x184436e804680f7 0x5ac03d407f8002 0x172a03dc6c5050e 0x11542fa80898d1a) (w 0x163c34382330a16 0x1741d981cf00f6 0x4c03f836d008e 0x8ac327870a80f7)))) (q (q (q (w 0x14e055805300da 0x11c02e86fb0b96 0x4c03f808300f6 0x7417a405d8bd2) (w 0x18c428181ef02d2 0xbd403182f280f7 0x18e31885030d92 0xbd4179801d0061)) (q (w 0x18c428186c903de 0x760ea82070986 0x342018c51d060d 0x2a4239850f0056) (w 0x97403180788057 0x18e0ea834d0696 0x1e619b83430555 0x22e09e829b0c05))) (q (q (w 0x72047c3bf02e1 0x3fa00ec34b04ba 0x11542fa409f86a2 0xc1c01882790a26) (w 0x2ac0ea8083092e 0x2860bd80a08153 0x7605580630039 0x18e009808300fd)) (q (w 0x20400ec01d0151 0x18c210801300fe 0x1ba02ec05d008e 0xa0c2ea40638806) (w 0x96422a85f50456 0x75418380310a26 0x188c289407f8156 0x20c2868307064e))))) (q (q (q (q (w 0xd4400d85a08153 0x18c03f85d5015b 0x672009c0810026 0x7bc25a80638a66) (w 0x1fe0ea81170332 0x9840ba8115023d 0xf4389815702aa 0x1ec06c84c3093a)) (q (w 0x75404e80af0166 0xa2040c07f0272 0x1ec17982f50006 0x130c14c834b0a06) (w 0x22c10486030c96 0x75403f857b0102 0x1a02001c1390c22 0x12dc14485850496))) (q (q (w 0xd442218157035a 0xf4104864b098a 0x15ec06b80db013a 0x4e40018073010e) (w 0x4c20186110b62 0x6840c5400383aa 0xbca014c2890506 0xfe42f2407b8c6a)) (q (w 0x100c308840b0103 0x102a001c5d50006 0x172a045c3fd0c22 0x100c308840b07fa) (w 0x128c03140038006 0x45c1bb85310a4e 0x16fa031c1d506ce 0x14f42df40af848e)))) (q (q (q (w 0x2bc33283e90a6e 0xe00180130af6 0x175205ac66902d9 0xdc42d940038006) (w 0x3442af82f50296 0xf9c23b84550a06 0x103c289850f0a22 0x75405483070c96)) (q (w 0x852054c0830156 0xbd205bc14700e2 0x18c4284802d051a 0x157a016c55f097a) (w 0x130c0368631022e 0x20c055870b0177 0x20c08b802c817f 0x52c068402d8156))) (q (q (w 0x192c289855f08ee 0x2ac0ea8307005e 0x58c23840d78106 0x4440a584ad01a2) (w 0x98413182090abe 0x75405f806d005e 0x2fe06b80830156 0xb6041807f0059)) (q (w 0x1fe2e5807f0bc9 0x1fc06bc0bf0b95 0x15042d886710106 0x1fc05a85be80ff) (w 0x1bba03fc0030026 0x14dc1c083830496 0xb205ac5cd0776 0xb605f80a90696)))))) (q (q (q (q (q (w 0x14240f8862505e5 0xddc298852f08aa 0x45c1b3841b076a 0x20c01685cf0b9a) (w 0xb41b680d6805b 0x1fc1fe83f907d2 0x4c2d880130006 0x16fc123853c8007)) (q (w 0xd441328030805b 0xb40c785be8063 0x1fc009802d87d2 0x2ec10440038006) (w 0x13b2009c0ab03aa 0x10b422a8529076a 0xc1c19385130a1e 0x11540f8407f8a1a))) (q (q (w 0x1fc183822b0a26 0x18ec276407f822e 0xc2ea40a983e2 0x4e04180128007) (w 0xbd205dc6bf0005 0x1154281855f06e6 0x2ac18385130a1e 0xe7c2d840bf8106)) (q (w 0xbc0a6855e81af 0x4e04180ab0026 0xbe20186110819 0x1bba06dc0030736) (w 0xe041c1824b048e 0x20604080ba81bb 0x2b606b80ad017d 0x2b405fc6d90b7d)))) (q (q (q (w 0xc04080d70b96 0x20606d80bb07fa 0xe6c0f380130169 0x52401640138292) (w 0xff41f583e90026 0xb604180528027 0xbb401680c10b99 0x2041cd83fd07d6)) (q (w 0xb600180bb01b6 0xfa42d9818f0b55 0x30436c85c080a7 0xc1cd82ed00a6) (w 0x204009802d07d6 0x175405d800301b6 0x4e05880308007 0x1bbc14a824b0581))) (q (q (w 0xe941c08383004e 0x11a013c36b0776 0x754009402d8006 0xe00185e68027) (w 0xc609482c10529 0xbb42d8802709f5 0x9e00181e7005a 0x7c1ed83bb025d)) (q (w 0x1a1426483cf02ba 0x73c309824b047a 0xb41cd802703ce 0xe8c2d540278bca) (w 0x14e0b680478b82 0xe0c1c080310b7d 0xbb4029836b0776 0x9c001802d0736))))) (q (q (q (q (w 0x72c1e783da8063 0x91c02386850776 0xb41cd8031047a 0x2bc30980270006) (w 0x672013c5e5004e 0x45c26284430a56 0x184c2d8402d83aa 0x9c00180010742)) (q (w 0x4c01085ca8063 0xe842d8801b0b42 0x16fc01380030002 0x13b2000c031048e) (w 0x140c29482f30ab6 0x9ac00240038c62 0x8601a804a800b 0xaaa013c5410b95))) (q (q (w 0x14dc1ed841d079a 0xe040c681870582 0xeec1b583830e2e 0xe8c1d085d70bb2) (w 0x1752018c39b0292 0x8c420a40018002 0xd619380d505e6 0x179a025c6470bcd)) (q (w 0x38a025c04b074e 0x76422a852d0e5a 0xbcc03d850b0a0e 0xd9c31b828d051e) (w 0x14e1cf8083022e 0x3b40ec81d7097d 0x149c0c984550a86 0x107c1bb81710a62)))) (q (q (q (w 0xa3c1da83bf081e 0x18dc216842b0056 0xd9c001c0350006 0x178c2f28117073e) (w 0x420386110106 0x20c001403587fa 0x45c1b382d90af6 0xd41cd85e30bca)) (q (w 0x1c4a001c0010096 0x17942e5825d005a 0x400180358bc6 0x8a001c5bf0096) (w 0x12ec1da852d073e 0x8e08b81f10836 0x32c10c82590971 0x39c02f807f013a))) (q (q (w 0x54c0b9813104aa 0x14ec0d7825302b2 0x14c396844d0a36 0x14b401581d903ae) (w 0xa3c36885f90886 0x107c25a84bb0c62 0x7c431b83f5081e 0x45c1cf83670046)) (q (w 0x411582770842 0x18442f285e30106 0x12c1fe840b07fa 0x12c00080350006) (w 0x14da001c5e70b7e 0xeec1f483eb0de6 0x179c0018669075a 0xe9435940038b62)))))))) (q (q (q (q (q (q (q (w 0xae18787188047 0x18a01ac3ad0181 0x45c0ce404b873e 0xdf435d829680a7) (w 0xfb417c82c3081a 0xfa419f8427062a 0xfac01a405f8cde 0xd142a440358cd2)) (q (w 0x3405b406384a2 0x7dc22b809b02d6 0x1ee0f083fd0c7e 0x11c4299842f0cf1) (w 0x27409880cf07a6 0x8fc02281a30422 0x163c082807b049e 0x178c2d0839f00c6))) (q (q (w 0xff42f281e105da 0x19a4000809f018a 0xc339808b07fa 0x1a9c03382aa808b) (w 0x16842c780d50676 0x1c4203dc001013e 0x198409c81370566 0xd2c2fd820b00ae)) (q (w 0x17fc24b82c908e2 0x2ac03d81050d9e 0x1ee00085cb04ba 0xf408381b7093d) (w 0x2e402480d90ad6 0x4b40fc808d001e 0xb1412d400f8126 0x3c2d080b106a2)))) (q (q (q (w 0x14f42c7822b049e 0x1844205806307de 0x17942f18139073e 0x9741768673006a) (w 0x1ec2bd80010b96 0x3e2d88003008a 0x23a022c39b00b9 0x126215842d083e)) (q (w 0x114044405d8482 0x16fa031c00f0002 0x1bc0008421003a 0xca00ec00f00c6) (w 0x1b3c24b86610592 0x18f42c7810500ae 0x102401285e307d2 0x52417684210156))) (q (q (w 0x1bc000825d008a 0x3e007801d00c6 0x76299844300a5 0x1cc2019c2e10ad5) (w 0x3c2f3405386aa 0x3c01c857a801f 0x151434e40578006 0x102a031c34504a2)) (q (w 0x15ea037c31b0852 0xb1432a407b8c82 0x15a03fc3510162 0xc007807300de) (w 0xe2f382ed006a 0x16fa01ac05306bd 0x1dc2bd800f0106 0xe401740538006))))) (q (q (q (q (w 0x14c000800f008a 0x16c2001c5e70006 0x1bc4011400f89f6 0x10fc000402386d6) (w 0x158c0b840018006 0xe742f24003847e 0xdc384402f8bc6 0xde0b783cf057a)) (q (w 0x45c31885290151 0xeec01186168073 0x7041424023874a 0xe1a022c24d00ba) (w 0x4ba029c3c10526 0x7e0ae801f0322 0x4fa02bc2930555 0x2ac1048149002a))) (q (q (w 0x1304385826303aa 0x93401440158aae 0x8f40e5868080bb 0x4cc324406f8496) (w 0x2cc2b3407784c6 0xb5419c86a08103 0x22618b833f06c6 0xe427c80730a49)) (q (w 0x107c1df80048117 0x1032002c42b085a 0x181435e408d85fa 0x107402b408f814a) (w 0x232008c3950022 0xa2c27b408d8632 0x24e1f983b505fe 0xfcc1f286fd084d)))) (q (q (q (w 0x14a419f808b0e42 0x24c215408b822e 0x1cc045822b0cae 0xe6294833f0072) (w 0x1a042cc8351011d 0xa4125823d0396 0xcfc2ba805d0b0e 0x115401c405d8112)) (q (w 0xe620285570a9e 0x23c2c9408b8746 0x22c2bf85a506a2 0x93404481cb0d02) (w 0xcfc014823d0496 0x166a014c05d0bce 0x10142a685f90e1a 0x109202ec0890aee))) (q (q (w 0x11c02e806f80de 0xf72014c0290b8a 0x11e16f806105b6 0x1761c3812b05fd) (w 0x8f434281cb00d5 0x107402e805705be 0x109c12583f107e6 0xa41dd833f0cae)) (q (w 0x175c01880388053 0x324014843f0b5e 0x1c4a018c5e70052 0x4042e8827d09b2) (w 0x169c2b6821104be 0x6b40cf81c30342 0xf4416f83dd006a 0x1740b880570526)))))) (q (q (q (q (q (w 0x176c2e285b70456 0x14c02382aa806b 0x17c401a818d0312 0xfcc20f841d01be) (w 0x8c37483e907e2 0xc41dd83950c2e 0x17da011c029067e 0x15ca014c3510162)) (q (w 0xcfc192403180ce 0xd62f380df0046 0xf441ec837f03f1 0xfcc17f805705be) (w 0xaac17b82d48073 0xe40f980530cea 0xeec37485150006 0xe5430b841d07e2))) (q (q (w 0xe19f8023006a 0x5c2011c6850091 0x107c027803f0dc6 0xd61d783bb07e2) (w 0x10041d48145072d 0xd940f2829f07ee 0xa5c1ba800b0012 0x7b403982ff0516)) (q (w 0x109c21583b50456 0xcfc154841d05d6 0xb8c1ee400b82de 0x73c00582ab077a) (w 0x109c1ea801e8017 0x5200fc33f083a 0x1c2c03a8261014e 0x7ac08e811b0af6)))) (q (q (q (w 0xef432b822b03da 0x2c0d3801f0556 0x153c26084550a52 0xc040ea84050aae) (w 0x8c0c98089039e 0x166a005c1ff067e 0x1b8200ac0290036 0x11400285930456)) (q (w 0x15fc2d2845504e2 0xa4202800b0aae 0xcfc0118089002a 0x30c0108050800b) (w 0x2f404b81430c72 0x2e0b581cf0032 0x8c00580050b95 0x161808089067e))) (q (q (w 0xe6c0b58037005d 0xcfc01180050602 0xef415540058006 0x188432b841d0033) (w 0x1619f8005048e 0x17e43858431060d 0x155c2a680ab0982 0x5401484050062)) (q (w 0xb7c1ef839b0112 0xcfc01183d1039e 0x8c180800b0b96 0x1436c8089067e) (w 0x179a002c5e70006 0x42002c00501be 0xcfc0028395006a 0x1c404c40038006))))) (q (q (q (q (w 0x177c02f8002800b 0xfc406e40038002 0x2e1dd83950c2e 0x1a02008c6990809) (w 0x562b284250aa2 0x6e04386c10d0d 0x1be200fc33706b9 0xc2f540218146)) (q (w 0xbe00185e08053 0x7c017830f0bbd 0xd612586a48063 0x4401bc5050b61) (w 0xc4c1b082aa8023 0x1c1a01cc3370686 0xd741a982d50d42 0x7a01cc3130072))) (q (q (w 0xfa4185401f86a6 0xcf417c403f884e 0xc2022c2ab00ae 0x7425d403186aa) (w 0xd7200ec1d5096a 0x6a023c353066a 0x1b2c30a401b8466 0x13e19e86d48093)) (q (w 0x14603e823303e1 0x760ea801d0e41 0x14e0ee86d30a95 0x8ea004c0090131) (w 0x15e32884250382 0x342004c00d0011 0xd14363400d806e 0x36062800c806f)))) (q (q (q (w 0x31a008c0c50021 0x73c007405d8002 0x19e119860880c3 0x1ae10e821b040d) (w 0x1c617082e50555 0x178c00e82d90b95 0x109435585e50456 0x1542d8831b0cee)) (q (w 0x16fc00a805480eb 0x8d42c7405580ea 0x111c04884ab00b2 0x21414d85d5089a) (w 0x14ac08c81db0722 0xf1c1e4852909e2 0x195410684c3098a 0x168413280b106a2))) (q (q (w 0x17a4208805500a6 0xfbc1cd83670002 0x10342f181390bbe 0x16c4046840b0c3a) (w 0xc6c20186dd0d56 0x102c2e583f90bca 0x14e2df831b0c3e 0xcb41948139000d)) (q (w 0x20410486b9060e 0x140c2fd85f905e6 0x754055847308e2 0x16417940078106) (w 0xa7425e84dd0a12 0x4e40a582c90abe 0x17e410486b9060e 0x34439481d50bf6))))))) (q (q (q (w 0x2ac00085e9000e 0x1b42a540558106 0x157c22481690296 0x10402a84b50a02) (w 0x20c003872901a2 0x42f480ab03aa 0x4e433985e4800f 0x1c00a85be8083)) (q (w 0x1fa003c5d50b62 0x16c400385a10082 0xa1a003c05d0bce 0x11a00ac2830aa2) (w 0x100c3074041861e 0x6b4382801c808f 0x19dc2f280530936 0xeb42f183b30b62))) (q (w 0x11c16c85cb081a 0x184c35483c4808f 0x1c0e783b3004a 0x177c30d85e10002) (w 0x15ec00a856504ee 0x25862a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(1,2072663),(2,6641530511650326749316),(3,6198497868667530174489),(4,810733705035423879),(5,9335097462319429984424),(6,10330933365181262250004),(7,125355600846953),(8,50780197631100385352687636),(9,47832447229983),(10,12953567413),(11,4612235516961259692061),(12,139104127500494),(13,562996686222671901),(14,3800484175735572308009),(15,139102919524567),(16,36573843213825437893599252),(17,139102986444974),(18,9187455935941516132407),(19,16980123702),(20,139102583947348),(21,139102651064453),(22,11474338740137988890665),(23,2072790),(24,139102919057492),(25,14027448336),(26,139102986444973),(27,139103120367761),(28,16980304025),(29,810733705034899477),(31,76473265944738765915865238),(32,14698602709),(34,8449590689239293116622),(35,16711688345),(36,4464580470439084851220),(37,3984960646211910934569),(38,16711999657),(39,14497259725),(40,11363757328497979400217),(43,12953313437),(45,113260906135695),(47,16980582613),(48,1026926829791813737),(49,9335079421529151479956),(51,11363757328498918924313),(52,130307027861709),(53,1396149423549374486),(55,16980123807),(56,14631444625),(59,1396146124611772457),(60,16980353230),(61,85772108210197),(80,37479061866046405432614940),(87,139101174472756),(95,139101174308916),(99,2064505),(111,1572985),(204,10957829906074121445417),(228,1396146124611641369),(289,12953551031),(299,1135011022027219100),(309,106115691282591),(336,131407277514886),(349,1139529467276435661),(354,170980367065110),(362,14765719759),(363,1062977070844739758),(419,139101979811997),(496,139103791849648),(509,16712007895),(549,1396149423549374502),(553,2287643992258964013076),(554,3547445),(570,3514649),(571,3547417),(589,3800484172986658979881),(608,3547447),(637,125352446599209),(642,83572547723273),(656,4464580473187864035348),(666,12953510045),(672,16980123831),(686,27808430045344575414018068),(690,12953493677),(712,954848886466486293),(759,1387141674270367764),(762,11363577188362450542617),(766,3136194219649335025689),(768,869298093988085919),(771,2361444477154332344336),(781,2040023),(782,14496497750),(784,1139548159443738805),(789,139102651064516),(791,139101174407316),(792,3416373),(802,12953510069),(811,139104060350652),(814,93695551328666361425813529),(823,16712122581),(825,2040039),(827,16711999704),(833,1139529467276443796),(835,1531292598487392285),(875,139104127328388),(878,16711876777),(883,16711983287),(885,7822239241351682293785),(886,136905708339413),(906,10330559516384411435016),(923,14765719697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2379550,get4 s2379550 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2379550 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0xd442d882c50cb9 0x94206861d0766 0x172c2f285a10146 0x96433984030af6) (w 0x19142b2801504d6 0x181a00ac0470b7e 0x5e403b844b0086 0x664016801d02aa)) (q (w 0x45c1cf804b0936 0x17942f1801d8272 0x163a012c3a7075a 0x17a400d85a100ae) (w 0x177c2f080010026 0x4e0ea83150622 0x3341aa80fd0b41 0x15ac282804500e6))) (q (q (w 0xd7439b82d505f6 0x11d4033858f0682 0x130c26385e30c62 0x17a409c8209003a) (w 0x19dc00183ed0bca 0x2ac00385df0dda 0x1b742d8802503aa 0x54023857b0026)) (q (w 0xfec2f0400784ee 0x1b742d88025000e 0x542bd82770026 0x45c0284007808e) (w 0x13416b40138b62 0x115400981cf0766 0x1a1c00b850b076a 0x163c12b85df0822)))) (q (q (q (w 0x90c33785e90bc6 0xff42a086e70a6a 0x79c2bd80070b96 0x282003c047002a) (w 0x824103806b0336 0x560e880648027 0x16fa003c0070ba9 0x18bc2df4017812a)) (q (w 0x7631085be8037 0xea012c1e70dd5 0x18c2df402d83ce 0x160f380048077) (w 0x18aa004c1e70011 0x10e32b802b0dae 0x2a023c0010bd1 0x15741cd84fb064e))) (q (q (w 0x3ec2e585b10042 0x15aa005c5410af6 0x1682008c0110206 0x4a005c00b00de) (w 0x14842ab80fb0982 0x28c20280490042 0x42f0401383aa 0x12619f82d48043)) (q (w 0x126024830f005d 0x15ec025c039005d 0x14603785a6809b 0xd1407e803306bd) (w 0x1bc2d080250bfa 0x1342ef802106ae 0x52012c1ff0092 0x7340af82e700b6))))) (q (q (q (q (w 0x1c5401e81510b62 0x114c2b58475021e 0x72413280fd098e 0x28c041839b0bfa) (w 0x5603780250b42 0x114155806107c1 0x1784174830f003e 0x179a019c39b0006)) (q (w 0x15ea019c03300be 0x42f08039002a 0x5601280330bbe 0xd1c01b83530555) (w 0x3ec07e85950ada 0x16042f680250bfa 0xce028802f0072 0xf841ee82a1007d))) (q (q (w 0x2400282bb077a 0x1a0c12681c10556 0xc3c0218023003e 0x1e4019802b05d2) (w 0x186c0178039004a 0xb42be4005805e 0x10b411585ef0b22 0x11541a183bd068e)) (q (w 0x1400a84050aae 0xc40e485a28013 0x168200fc2ab0afa 0x20c13b84210026) (w 0xaaa009c005002a 0xf5c3004023866e 0x8c01a842d06be 0x17d4115801306b2)))) (q (q (q (w 0x10142ab8455004a 0x842bd8005002a 0x155c2608009003e 0x1400a8025080a) (w 0x13c15540058096 0xc2f0830f0082 0x10b2001c025000a 0xa2002c34300d2)) (q (w 0xe4010801b002e 0x10c01740098006 0x4e2ef8003015e 0x179a00ac003017d) (w 0x442c740178c36 0x2a008c57b00f6 0x241a2858f00f6 0x2e00b80150026))) (q (q (w 0xd7c18682d30555 0x2742d08359000a 0x1cc069800d01fa 0x1414008856b0076) (w 0x155c23b857b0b62 0x62002c00f080a 0x14038835f06ae 0xfcc1f480af085a)) (q (w 0x10b41dd801d083a 0x2bc00a80170016 0x178400980090006 0x37c01380130002) (w 0x5c2f04001818e 0x1600385e68007 0x11c2f4805f0bbd 0x179c0018005087a)))))) (w 0x2 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h28 h36 h41 h44 h58 h59 h64 h80 h81 h92 h100 h112 h120 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u63 := (R (R (R Z4113 u36 36) u100 100) u127 127)
  have good : Claims4 f s2379550 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1355,(R Z3050 u127 127),(R u1 Z3 1)⟩,⟨Z474,(R (R Z1654 u92 92) u128 128),Z3470,Z474⟩,⟨Z785,Z2170,Z3707,Z785⟩,⟨(R u21 Z1085 21),(R Z2588 u122 122),Z3937,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1461 21),Z3158,(R u65 Z67 65)⟩,⟨Z516,(R (R Z1814 u97 97) u100 100),Z3512,Z516⟩,⟨(R Z908 u17 17),(R u37 Z2284 37),Z3765,(R Z908 u17 17)⟩,⟨(R u85 Z1157 85),Z2656,(R (R Z3969 u36 36) u100 100),(R u85 Z1157 85)⟩⟩,⟨⟨Z155,Z1536,Z3317,Z155⟩,⟨Z555,(R u101 Z1936 101),Z3572,Z555⟩,⟨(R Z962 u17 17),(R u112 Z2368 112),Z3830,(R Z962 u17 17)⟩,⟨(R u120 Z1217 120),Z2796,Z4042,(R u120 Z1217 120)⟩⟩,⟨⟨Z376,(R u63 Z1566 63),Z3384,Z376⟩,⟨(R Z644 u5 5),(R u112 Z2046 112),Z3635,(R Z644 u5 5)⟩,⟨(R Z1040 u92 92),(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3880,(R Z1040 u92 92)⟩,⟨(R u121 Z1265 121),(R (R u120 Z2911 120) u128 128),(R (R Z4104 u36 36) u100 100),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R Z1365 u28 28) u59 59),(R (R (R Z3100 u92 92) u122 122) u128 128),(R u65 Z19 65)⟩,⟨Z479,(R (R (R Z1658 u80 80) u92 92) u128 128),Z3489,Z479⟩,⟨Z794,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3713,Z794⟩,⟨(R u85 Z1104 85),Z2606,Z3944,(R u85 Z1104 85)⟩⟩,⟨⟨Z88,(R u85 Z1487 85),(R (R Z3206 u122 122) u128 128),Z88⟩,⟨Z521,(R u101 Z1891 101),Z3522,Z521⟩,⟨Z929,Z2335,Z3776,Z929⟩,⟨(R u85 Z1170 85),(R u120 Z2680 120),Z3979,(R u85 Z1170 85)⟩⟩,⟨⟨Z172,Z1540,Z3322,Z172⟩,⟨Z567,(R u37 Z1969 37),Z3579,Z567⟩,⟨Z989,Z2382,Z3841,Z989⟩,⟨Z1222,(R u63 Z2824 63),Z4050,Z1222⟩⟩,⟨⟨(R u1 Z408 1),Z1580,Z3408,(R u1 Z408 1)⟩,⟨Z681,(R u121 Z2093 121),Z3644,Z681⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3903,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1305,(R u121 Z2935 121),(R (R Z4112 u36 36) u100 100),Z1305⟩⟩⟩,⟨⟨⟨Z35,(R Z1389 u92 92),(R u63 (R u57 Z3106 57) 63),Z35⟩,⟨Z497,(R (R Z1735 u33 33) u36 36),Z3498,Z497⟩,⟨Z894,(R u112 Z2255 112),Z3722,Z894⟩,⟨(R u85 Z1109 85),(R Z2618 u59 59),Z3950,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1512,(R u64 (R u63 Z3221 63) 64),(R u1 Z103 1)⟩,⟨Z531,(R u37 Z1907 37),Z3545,Z531⟩,⟨Z936,Z2348,Z3783,Z936⟩,⟨Z1188,Z2688,(R (R Z4022 u36 36) u100 100),Z1188⟩⟩,⟨⟨(R Z326 u5 5),Z1545,Z3328,(R Z326 u5 5)⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1973 37),Z3602,(R (R Z589 u28 28) u44 44)⟩,⟨Z1005,(R u63 Z2401 63),Z3861,Z1005⟩,⟨(R u120 Z1228 120),(R u120 Z2842 120),Z4062,(R u120 Z1228 120)⟩⟩,⟨⟨(R u65 Z434 65),Z1587,Z3432,(R u65 Z434 65)⟩,⟨Z695,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3661,Z695⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2551,Z3918,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u121 Z2939 121),Z4151,(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1393,(R u63 (R u57 Z3118 57) 63),(R u1 Z43 1)⟩,⟨Z506,Z1782,Z3506,Z506⟩,⟨Z899,Z2265,Z3746,Z899⟩,⟨(R u21 Z1133 21),Z2645,Z3963,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z125 65),Z1527,(R u63 (R Z3237 u59 59) 63),(R u65 Z125 65)⟩,⟨Z543,(R u37 Z1913 37),Z3566,Z543⟩,⟨Z945,Z2361,Z3810,Z945⟩,⟨(R Z1206 u56 56),(R (R Z2777 u53 53) u56 56),Z4032,(R Z1206 u56 56)⟩⟩,⟨⟨(R Z349 u69 69),Z1553,Z3351,(R Z349 u69 69)⟩,⟨(R (R Z616 u80 80) u92 92),(R u101 Z1996 101),Z3614,(R (R Z616 u80 80) u92 92)⟩,⟨(R Z1015 u28 28),(R u112 Z2415 112),Z3866,(R Z1015 u28 28)⟩,⟨(R u57 Z1245 57),(R (R u120 Z2906 120) u128 128),Z4072,(R u57 Z1245 57)⟩⟩,⟨⟨Z466,Z1609,Z3446,Z466⟩,⟨(R Z775 u80 80),(R Z2164 u122 122),Z3668,(R Z775 u80 80)⟩,⟨(R u21 Z1080 21),(R Z2565 u58 58),Z3925,(R u21 Z1080 21)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u121 Z3027 121),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1358,Z3052,(R u1 Z5 1)⟩,⟨Z475,(R (R (R Z1655 u80 80) u92 92) u128 128),Z3471,Z475⟩,⟨Z788,Z2188,Z3708,Z788⟩,⟨(R u21 Z1086 21),(R Z2589 u122 122),Z3938,(R u21 Z1086 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1464 21),Z3178,(R u65 Z69 65)⟩,⟨Z518,(R u37 Z1873 37),Z3515,Z518⟩,⟨Z922,(R u37 Z2296 37),Z3773,Z922⟩,⟨(R u85 Z1166 85),Z2662,Z3970,(R u85 Z1166 85)⟩⟩,⟨⟨Z158,Z1537,Z3318,Z158⟩,⟨Z560,(R u101 Z1937 101),Z3574,Z560⟩,⟨Z967,(R u112 Z2369 112),Z3833,Z967⟩,⟨(R u120 Z1218 120),Z2797,Z4043,(R u120 Z1218 120)⟩⟩,⟨⟨Z377,(R u63 Z1571 63),Z3385,Z377⟩,⟨Z645,(R u120 (R u112 Z2051 112) 120),Z3637,Z645⟩,⟨(R u21 Z1044 21),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3881,(R u21 Z1044 21)⟩,⟨(R u121 Z1268 121),(R u57 Z2925 57),(R (R Z4106 u36 36) u100 100),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1366 u28 28) u59 59),(R (R (R Z3101 u92 92) u122 122) u128 128),(R u65 Z21 65)⟩,⟨Z480,Z1712,Z3491,Z480⟩,⟨(R Z800 u48 48),Z2220,Z3715,(R Z800 u48 48)⟩,⟨(R u85 Z1106 85),Z2610,Z3945,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1500,(R (R Z3207 u122 122) u128 128),(R u1 Z90 1)⟩,⟨Z522,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3524,Z522⟩,⟨(R Z930 u81 81),Z2336,Z3778,(R Z930 u81 81)⟩,⟨Z1180,Z2682,Z4017,Z1180⟩⟩,⟨⟨(R Z189 u100 100),Z1541,Z3323,(R Z189 u100 100)⟩,⟨Z570,(R u37 Z1970 37),Z3589,Z570⟩,⟨Z992,(R u63 Z2394 63),Z3854,Z992⟩,⟨(R u120 Z1223 120),(R (R Z2829 u53 53) u56 56),(R (R Z4053 u36 36) u100 100),(R u120 Z1223 120)⟩⟩,⟨⟨(R u1 Z414 1),Z1582,Z3412,(R u1 Z414 1)⟩,⟨Z683,(R u121 Z2096 121),Z3645,Z683⟩,⟨(R u85 Z1060 85),(R u121 Z2516 121),(R (R Z3906 u36 36) u100 100),(R u85 Z1060 85)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u121 Z2936 121),Z4114,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1390 u92 92),(R u57 Z3111 57),(R u1 Z37 1)⟩,⟨Z499,Z1755,Z3500,Z499⟩,⟨Z896,(R u112 Z2256 112),Z3724,Z896⟩,⟨Z1129,(R Z2619 u59 59),Z3953,Z1129⟩⟩,⟨⟨(R u1 Z104 1),Z1519,(R u63 Z3225 63),(R u1 Z104 1)⟩,⟨Z532,(R u37 Z1910 37),Z3560,Z532⟩,⟨Z941,(R Z2353 u48 48),Z3784,Z941⟩,⟨Z1193,(R u120 Z2691 120),Z4026,Z1193⟩⟩,⟨⟨Z332,Z1546,Z3331,Z332⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1985 101),Z3603,(R (R Z591 u28 28) u44 44)⟩,⟨(R Z1011 u28 28),(R u112 Z2409 112),Z3862,(R Z1011 u28 28)⟩,⟨Z1235,(R (R Z2858 u117 117) u127 127),Z4063,Z1235⟩⟩,⟨⟨Z459,Z1591,Z3433,Z459⟩,⟨(R Z718 u80 80),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3663,(R Z718 u80 80)⟩,⟨Z1076,Z2557,Z3919,Z1076⟩,⟨Z1331,(R u121 Z2940 121),Z4152,Z1331⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1449 21),(R u57 Z3124 57),(R u1 Z44 1)⟩,⟨Z507,Z1785,Z3508,Z507⟩,⟨Z901,(R u112 Z2268 112),Z3749,Z901⟩,⟨(R u21 Z1140 21),Z2647,Z3964,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1529,(R u64 (R u63 Z3265 63) 64),(R u65 Z126 65)⟩,⟨Z544,(R u101 Z1932 101),Z3568,Z544⟩,⟨Z946,Z2365,Z3817,Z946⟩,⟨Z1213,(R u120 Z2790 120),Z4034,Z1213⟩⟩,⟨⟨(R Z352 u69 69),Z1559,Z3353,(R Z352 u69 69)⟩,⟨(R (R Z617 u80 80) u92 92),(R u101 Z1998 101),Z3616,(R (R Z617 u80 80) u92 92)⟩,⟨(R Z1036 u92 92),(R u112 Z2417 112),Z3868,(R Z1036 u92 92)⟩,⟨(R u57 Z1248 57),(R (R u120 Z2907 120) u128 128),Z4076,(R u57 Z1248 57)⟩⟩,⟨⟨Z469,(R u64 Z1626 64),Z3449,Z469⟩,⟨Z778,(R Z2166 u122 122),Z3670,Z778⟩,⟨(R u21 Z1081 21),(R Z2567 u58 58),(R (R Z3928 u36 36) u100 100),(R u21 Z1081 21)⟩,⟨(R Z1339 u122 122),(R u121 Z3028 121),(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1363 u28 28) u59 59),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R u1 Z9 1)⟩,⟨Z477,(R (R Z1656 u80 80) u128 128),Z3475,Z477⟩,⟨Z789,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3710,Z789⟩,⟨Z1102,(R Z2591 u122 122),Z3940,Z1102⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1467 21),(R Z3183 u58 58),(R u65 Z70 65)⟩,⟨Z519,(R u37 Z1879 37),Z3517,Z519⟩,⟨Z924,(R Z2299 u41 41),Z3774,Z924⟩,⟨(R u85 Z1167 85),(R u120 Z2674 120),Z3973,(R u85 Z1167 85)⟩⟩,⟨⟨(R Z163 u36 36),Z1538,Z3319,(R Z163 u36 36)⟩,⟨Z565,(R u37 Z1959 37),Z3577,Z565⟩,⟨Z969,(R u112 Z2371 112),Z3835,Z969⟩,⟨Z1219,(R Z2804 u117 117),Z4047,Z1219⟩⟩,⟨⟨(R Z404 u80 80),(R u63 Z1572 63),Z3390,(R Z404 u80 80)⟩,⟨Z647,(R u112 Z2052 112),Z3639,Z647⟩,⟨(R u21 Z1046 21),Z2488,Z3883,(R u21 Z1046 21)⟩,⟨(R Z1282 u81 81),(R u57 Z2927 57),(R (R Z4107 u36 36) u100 100),(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1367 u59 59),(R (R (R Z3104 u92 92) u122 122) u128 128),(R u65 Z25 65)⟩,⟨Z488,Z1729,Z3495,Z488⟩,⟨(R Z802 u48 48),Z2222,Z3716,(R Z802 u48 48)⟩,⟨(R u85 Z1107 85),(R Z2615 u59 59),Z3946,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1501,(R (R Z3210 u122 122) u128 128),(R u1 Z92 1)⟩,⟨Z525,Z1905,Z3525,Z525⟩,⟨(R Z932 u81 81),Z2346,Z3780,(R Z932 u81 81)⟩,⟨Z1182,(R u120 Z2684 120),Z4018,Z1182⟩⟩,⟨⟨(R Z272 u5 5),Z1542,Z3325,(R Z272 u5 5)⟩,⟨(R Z586 u28 28),(R u37 Z1971 37),Z3598,(R Z586 u28 28)⟩,⟨Z993,(R u63 Z2399 63),Z3858,Z993⟩,⟨Z1225,(R u120 Z2838 120),Z4057,Z1225⟩⟩,⟨⟨(R u1 Z420 1),Z1584,Z3424,(R u1 Z420 1)⟩,⟨Z687,Z2117,Z3649,Z687⟩,⟨(R u85 Z1062 85),Z2541,Z3915,(R u85 Z1062 85)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u121 Z2937 121),Z4121,(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1391 u92 92),(R u57 Z3112 57),(R u1 Z39 1)⟩,⟨Z501,(R (R Z1760 u97 97) u100 100),Z3503,Z501⟩,⟨Z897,(R u112 Z2261 112),Z3733,Z897⟩,⟨(R u21 Z1130 21),Z2626,Z3958,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1520,(R u63 Z3227 63),(R u65 Z116 65)⟩,⟨Z533,(R u37 Z1911 37),Z3563,Z533⟩,⟨Z943,(R u112 Z2356 112),Z3787,Z943⟩,⟨Z1194,Z2753,Z4027,Z1194⟩⟩,⟨⟨Z334,Z1547,Z3339,Z334⟩,⟨(R (R Z612 u80 80) u92 92),(R u101 Z1986 101),Z3606,(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1013 u28 28),(R u112 Z2412 112),Z3863,(R Z1013 u28 28)⟩,⟨(R u57 Z1239 57),(R u120 Z2886 120),(R (R Z4067 u36 36) u100 100),(R u57 Z1239 57)⟩⟩,⟨⟨Z462,Z1596,Z3437,Z462⟩,⟨(R Z720 u80 80),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3665,(R Z720 u80 80)⟩,⟨(R u21 Z1077 21),(R Z2562 u58 58),Z3922,(R u21 Z1077 21)⟩,⟨(R (R Z1336 u92 92) u122 122),(R u121 Z2941 121),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1452 21),(R u121 Z3137 121),(R u1 Z45 1)⟩,⟨Z512,(R (R Z1788 u33 33) u36 36),Z3509,Z512⟩,⟨Z903,(R Z2273 u100 100),Z3756,Z903⟩,⟨(R u21 Z1144 21),Z2649,Z3965,(R u21 Z1144 21)⟩⟩,⟨⟨Z141,Z1530,(R u64 (R u63 Z3268 63) 64),Z141⟩,⟨Z546,(R u101 Z1933 101),Z3569,Z546⟩,⟨Z956,(R u112 Z2366 112),Z3823,Z956⟩,⟨(R u120 Z1215 120),(R u120 Z2793 120),Z4035,(R u120 Z1215 120)⟩⟩,⟨⟨Z374,(R u63 Z1560 63),Z3359,Z374⟩,⟨(R Z640 u5 5),(R (R (R Z2032 u36 36) u48 48) u56 56),Z3620,(R Z640 u5 5)⟩,⟨(R Z1037 u92 92),(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3875,(R Z1037 u92 92)⟩,⟨(R u57 Z1251 57),(R (R u120 Z2909 120) u128 128),Z4077,(R u57 Z1251 57)⟩⟩,⟨⟨Z471,(R Z1627 u28 28),Z3458,Z471⟩,⟨Z782,(R Z2167 u122 122),Z3689,Z782⟩,⟨(R u21 Z1082 21),Z2579,Z3929,(R u21 Z1082 21)⟩,⟨(R (R Z1340 u92 92) u122 122),(R u121 Z3029 121),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1364 u28 28) u59 59),(R (R Z3099 u122 122) u128 128),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z478,(R (R (R Z1657 u80 80) u92 92) u128 128),Z3488,Z478⟩,⟨Z791,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3712,Z791⟩,⟨(R u85 Z1103 85),(R Z2592 u122 122),Z3943,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1470,(R (R Z3205 u122 122) u128 128),(R u65 Z71 65)⟩,⟨Z520,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3521,Z520⟩,⟨Z927,Z2329,Z3775,Z927⟩,⟨(R u85 Z1168 85),(R u120 Z2678 120),Z3978,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z164 u36 36),Z1539,Z3321,(R Z164 u36 36)⟩,⟨Z566,(R u37 Z1960 37),Z3578,Z566⟩,⟨(R Z985 u81 81),Z2375,Z3840,(R Z985 u81 81)⟩,⟨(R u120 Z1221 120),(R u63 Z2823 63),Z4048,(R u120 Z1221 120)⟩⟩,⟨⟨Z406,Z1574,Z3399,Z406⟩,⟨Z671,(R u120 (R u112 Z2057 112) 120),Z3641,Z671⟩,⟨(R u21 Z1050 21),(R u57 Z2490 57),Z3902,(R u21 Z1050 21)⟩,⟨Z1288,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R (R Z4111 u36 36) u100 100),Z1288⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1388 u92 92),Z3105,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z491,Z1732,Z3496,Z491⟩,⟨Z883,(R u112 Z2250 112),Z3718,Z883⟩,⟨(R u85 Z1108 85),(R Z2616 u59 59),(R (R Z3949 u36 36) u100 100),(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1511,(R u64 (R u63 Z3219 63) 64),(R u1 Z102 1)⟩,⟨Z528,(R u37 Z1906 37),Z3534,Z528⟩,⟨(R Z934 u81 81),Z2347,Z3782,(R Z934 u81 81)⟩,⟨Z1187,(R u120 Z2686 120),Z4019,Z1187⟩⟩,⟨⟨(R Z296 u69 69),Z1544,Z3327,(R Z296 u69 69)⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 Z1972 37),Z3601,(R (R Z588 u28 28) u44 44)⟩,⟨Z995,Z2400,Z3859,Z995⟩,⟨(R u120 Z1226 120),(R u120 Z2839 120),Z4058,(R u120 Z1226 120)⟩⟩,⟨⟨(R Z429 u41 41),Z1585,Z3427,(R Z429 u41 41)⟩,⟨Z692,Z2135,Z3651,Z692⟩,⟨(R u85 Z1066 85),Z2547,Z3916,(R u85 Z1066 85)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u121 Z2938 121),Z4131,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1392 u92 92),(R u63 (R u57 Z3117 57) 63),(R u1 Z42 1)⟩,⟨Z502,(R (R Z1761 u97 97) u100 100),Z3505,Z502⟩,⟨Z898,(R u112 Z2262 112),Z3742,Z898⟩,⟨(R u21 Z1131 21),Z2643,Z3959,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1524,(R u63 Z3231 63),(R u65 Z118 65)⟩,⟨Z541,(R u37 Z1912 37),Z3564,Z541⟩,⟨Z944,(R u112 Z2358 112),Z3789,Z944⟩,⟨Z1199,Z2771,Z4031,Z1199⟩⟩,⟨⟨(R Z348 u69 69),Z1551,Z3341,(R Z348 u69 69)⟩,⟨(R (R Z614 u80 80) u92 92),(R u101 Z1987 101),Z3613,(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1014 u28 28),(R u112 Z2413 112),Z3864,(R Z1014 u28 28)⟩,⟨(R u57 Z1242 57),(R u120 Z2901 120),Z4071,(R u57 Z1242 57)⟩⟩,⟨⟨Z463,Z1606,Z3439,Z463⟩,⟨(R Z723 u80 80),Z2158,Z3666,(R Z723 u80 80)⟩,⟨(R u21 Z1078 21),(R Z2563 u58 58),Z3923,(R u21 Z1078 21)⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R u121 Z2945 121) u122 122),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1456 21),(R u121 Z3138 121),(R u65 Z64 65)⟩,⟨Z515,(R (R Z1813 u97 97) u100 100),Z3510,Z515⟩,⟨(R Z906 u17 17),(R u37 Z2278 37),Z3763,(R Z906 u17 17)⟩,⟨(R u85 Z1156 85),Z2651,Z3966,(R u85 Z1156 85)⟩⟩,⟨⟨Z149,Z1533,(R u64 (R u63 Z3271 63) 64),Z149⟩,⟨Z550,(R u101 Z1934 101),Z3570,Z550⟩,⟨(R Z959 u17 17),(R u112 Z2367 112),Z3825,(R Z959 u17 17)⟩,⟨Z1216,(R u120 Z2794 120),(R (R Z4038 u36 36) u100 100),Z1216⟩⟩,⟨⟨Z375,(R u63 Z1563 63),Z3372,Z375⟩,⟨(R Z642 u5 5),(R u120 (R u112 Z2045 112) 120),Z3632,(R Z642 u5 5)⟩,⟨Z1038,(R (R u112 (R Z2485 u80 80) 112) u128 128),Z3876,Z1038⟩,⟨(R Z1256 u17 17),(R (R u120 Z2910 120) u128 128),(R (R Z4103 u36 36) u100 100),(R Z1256 u17 17)⟩⟩,⟨⟨Z472,(R (R Z1653 u80 80) u92 92),Z3469,Z472⟩,⟨Z783,(R Z2168 u122 122),Z3696,Z783⟩,⟨(R u21 Z1084 21),Z2583,Z3932,(R u21 Z1084 21)⟩,⟨Z1341,(R u121 Z3040 121),Z1341,Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
