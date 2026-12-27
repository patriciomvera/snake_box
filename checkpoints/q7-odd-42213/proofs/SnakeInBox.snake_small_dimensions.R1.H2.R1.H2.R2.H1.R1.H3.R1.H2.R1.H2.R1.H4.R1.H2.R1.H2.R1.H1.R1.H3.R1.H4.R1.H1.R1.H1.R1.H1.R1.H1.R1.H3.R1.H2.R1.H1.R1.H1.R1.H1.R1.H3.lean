import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2755663 : Store4 := (node (node (node (node (node (lf 155655) (lf 10920940892388331929636) (lf 1728595) (lf 3244331)) (node (lf 112710479126669) (lf 12282405043) (lf 1810525) (lf 3440993)) (node (lf 118208171548823) (lf 12819325111) (lf 66527500738633) (lf 136349911810076)) (node (lf 18144022437905) (lf 12101532530700077023240) (lf 16980599003) (lf 117661166649416))) (node (node (lf 11074117765) (lf 876591) (lf 1531274456545771540) (lf 3506487)) (node (lf 3422724115) (lf 99517749035156) (lf 139103053717661) (lf 3359091)) (node (lf 153933305774088) (lf 680003) (lf 15638012073) (lf 1925155)) (node (lf 106113677893785) (lf 876635) (lf 1818814) (lf 16912449643))) (node (node (lf 7305658333200028598407) (lf 1062946280693858444) (lf 122610110881943) (lf 3342663)) (node (lf 15944596496389) (lf 8254890043) (lf 14967038111) (lf 3244417)) (node (lf 50029859676187) (lf 117111747322053) (lf 15906480301) (lf 117659824472116)) (node (lf 88255274378863047984037892) (lf 7315497029) (lf 3547567) (lf 88255274378863047984037892))) (node (node (lf 110512261111943) (lf 106114751783081) (lf 136903761928345) (lf 3375445)) (node (lf 99516339658901) (lf 35738356244535) (lf 13134568226422340206660) (lf 13087473688)) (node (lf 1302559) (lf 12027664488512300269574) (lf 2056419) (lf 125357211287616)) (node (lf 10846892702916925472774) (lf 6375989319) (lf 3490077) (lf 10846892702916925472774)))) (node (node (node (lf 1597573) (lf 97318121824421) (lf 6107619411) (lf 3178801)) (node (lf 25840603766799) (lf 12282388627) (lf 8389369941) (lf 3195235)) (node (lf 118208171532435) (lf 12819226783) (lf 1908965) (lf 100066161770526)) (node (lf 4362346527) (lf 7969930299079227113608) (lf 2072701) (lf 15772319828))) (node (node (lf 13221798021) (lf 128655344124076) (lf 990910679573217476) (lf 3277119)) (node (lf 12013707411) (lf 170428463505458) (lf 1135028616763637916) (lf 3408249)) (node (lf 88520954929289) (lf 1728707) (lf 1007723) (lf 100066832859176)) (node (lf 303139) (lf 1794253) (lf 991297) (lf 303139))) (node (node (lf 40133852209159) (lf 4228243495) (lf 972895731106496662) (lf 3457353)) (node (lf 46730922074117) (lf 16845856923) (lf 778333) (lf 98965710602256)) (node (lf 87421711769747) (lf 117111478853765) (lf 15839592656) (lf 105565330604086)) (node (lf 125905692598437) (lf 15906513101) (lf 3358995) (lf 125905692598437))) (node (node (lf 110512261111941) (lf 11879686313) (lf 1117012018962432152) (lf 3539285)) (node (lf 117110136316053) (lf 34638307647519) (lf 1062977070778040516) (lf 10201423896)) (node (lf 10551960982613844549658) (lf 14430052551) (lf 1859763) (lf 138551351017536)) (node (lf 11745435815) (lf 14027448463) (lf 3490079) (lf 11745435815)))) (node (node (node (lf 106662426886276) (lf 1044931881915957412) (lf 14295916691) (lf 3326257)) (node (lf 44531361882121) (lf 1387141674136125476) (lf 68725718556749) (lf 3506533)) (node (lf 118209782145159) (lf 11806208975238779502624) (lf 1908937) (lf 116558836432926)) (node (lf 2214830097) (lf 8560262142083443753096) (lf 139105000063196) (lf 136353804124246))) (node (node (lf 4765048839) (lf 7315267629) (lf 990910679573102740) (lf 3408193)) (node (lf 7748434236364146507923) (lf 105015642841255) (lf 6376054863) (lf 3506553)) (node (lf 119307817394313) (lf 55531042054213) (lf 1941613) (lf 11275165736)) (node (lf 1351717) (lf 1794243) (lf 3195139) (lf 1351717))) (node (node (lf 22541666230281) (lf 11745419407) (lf 136903762043093) (lf 3244363)) (node (lf 46732801187861) (lf 68723570860085) (lf 761889) (lf 9664552976)) (node (lf 981886983952621714) (lf 125908377182341) (lf 129757943038128) (lf 15772074038)) (node (lf 99517413499013) (lf 13758931085) (lf 3408153) (lf 99517413499013))) (node (node (lf 110512261243017) (lf 12953460905) (lf 6376087579) (lf 3490135)) (node (lf 117110136283269) (lf 106115691405471) (lf 1062977070777794724) (lf 86871887822876)) (node (lf 88521357615255) (lf 118211393151111) (lf 25233924200) (lf 15302418532)) (node (lf 12282355879) (lf 5436448841) (lf 3326245) (lf 12282355879)))) (node (node (node (lf 4630683653) (lf 1044931881915941000) (lf 1744981) (lf 3506485)) (node (lf 7674638256168252850316) (lf 1387141674136010772) (lf 121510733455517) (lf 3309933)) (node (lf 1253401) (lf 106115624206496) (lf 15638241449) (lf 138549069316126)) (node (lf 106113677910173) (lf 647235) (lf 16846151871) (lf 136354743648356))) (node (node (lf 13355786375) (lf 15906250925) (lf 188022327492678) (lf 3293509)) (node (lf 46730922074131) (lf 100617260679318) (lf 12913148743045081579550) (lf 3309947)) (node (lf 972865490711134344) (lf 46734412128261) (lf 15906676941) (lf 105565196386356)) (node (lf 55528894308389) (lf 6241787981) (lf 3326211) (lf 55528894308389))) (node (node (lf 79791760605864921497911300) (lf 35737416605737) (lf 136903762043033) (lf 3178833)) (node (lf 117108257235091) (lf 33538661785629) (lf 1876195) (lf 86871619387416)) (node (lf 121506840682645) (lf 1630279) (lf 811091) (lf 13087801408)) (node (lf 1026915284316102788) (lf 1695823) (lf 3522841) (lf 1026915284316102788))) (node (node (lf 24740957921293) (lf 3959857203) (lf 16846151899) (lf 3277151)) (node (lf 100615582834835) (lf 12953575607) (lf 127558517047462) (lf 109961632350236)) (node (lf 18144022470681) (lf 1646665) (lf 16712007896) (lf 16644595832)) (node (lf 1384489) (lf 14027432137) (lf 3457321) (lf 1384489))))) (node (node (node (node (lf 9518817198302440767492) (lf 10920940888539839889416) (lf 5839167571) (lf 3260715)) (node (lf 918828892453732493) (lf 12550840499) (lf 6241869909) (lf 3490145)) (node (lf 100615582834823) (lf 12819325087) (lf 66527500738601) (lf 138548935098396)) (node (lf 35736342749209) (lf 12101532530700077006856) (lf 16980598971) (lf 15772221512))) (node (node (lf 13221601413) (lf 10994736881380318609442) (lf 1531270608053633044) (lf 3522871)) (node (lf 5570207763) (lf 12148048020) (lf 139103053652125) (lf 3391859)) (node (lf 153933775577096) (lf 811075) (lf 136904835670185) (lf 16643981347)) (node (lf 106113677893777) (lf 12175328519692063703106) (lf 16779034814) (lf 16913358972))) (node (node (lf 1122313) (lf 3288719399) (lf 122609976533143) (lf 3375433)) (node (lf 29139004497941) (lf 4228341787) (lf 14966972575) (lf 3309953)) (node (lf 50031738740763) (lf 125907840344261) (lf 139104127590573) (lf 125356405981236)) (node (lf 88255274414894044026257412) (lf 7315628109) (lf 3383707) (lf 88255274414894044026257412))) (node (node (lf 110510650499205) (lf 11879702697) (lf 1117012018962530504) (lf 3391829)) (node (lf 117108525703317) (lf 35738356211759) (lf 13134568226422340206628) (lf 109961363914776)) (node (lf 52231030448159) (lf 118211393167559) (lf 2056403) (lf 12885778496)) (node (lf 10846928735012479320070) (lf 5302181903) (lf 3522845) (lf 10846928735012479320070)))) (node (node (node (lf 1204359) (lf 92919941079177) (lf 5839151123) (lf 3211569)) (node (lf 87420906365063) (lf 837769598330101906) (lf 6241820701) (lf 3309923)) (node (lf 118209782145171) (lf 7084410014100092207262) (lf 16712016101) (lf 105563719991326)) (node (lf 18143888220177) (lf 8560226109437932765320) (lf 8389500989) (lf 136353669906516))) (node (node (lf 7231862348606289805445) (lf 1417261) (lf 990910679573217428) (lf 3326271)) (node (lf 14161191059) (lf 170427993702438) (lf 1826911) (lf 3424633)) (node (lf 119307817394327) (lf 1859779) (lf 1941739) (lf 105564391079976)) (node (lf 319523) (lf 1925325) (lf 211114555015232) (lf 319523))) (node (node (lf 40134925950983) (lf 11879702695) (lf 999917878962077846) (lf 3490121)) (node (lf 46732801155093) (lf 1126004372998078618) (lf 6376103969) (lf 105562780467216)) (node (lf 102815008792731) (lf 125907571875973) (lf 15839592624) (lf 13087719478)) (node (lf 99517145063557) (lf 14027432077) (lf 3490067) (lf 99517145063557))) (node (node (lf 92919001391241) (lf 12953460909) (lf 1117012018828214424) (lf 3359063)) (node (lf 99516339626117) (lf 11732417495893935570990) (lf 1062977070778040484) (lf 15771828248)) (node (lf 86441664369572614550798350) (lf 118210990497927) (lf 1728691) (lf 13423370312)) (node (lf 100616656707719) (lf 14966972615) (lf 3522847) (lf 100616656707719)))) (node (node (node (lf 1089541) (lf 8560081976655523119240) (lf 14698602707) (lf 3375413)) (node (lf 114909770817673) (lf 1387141674136125460) (lf 68725718556701) (lf 3539301)) (node (lf 6715326495144419672198) (lf 12953567408) (lf 1908905) (lf 125354929586206)) (node (lf 4362346525) (lf 647245) (lf 16980590828) (lf 138552827412566))) (node (node (lf 9597689991) (lf 4094009381) (lf 1761367) (lf 3547567)) (node (lf 1220629) (lf 105015642742935) (lf 6376054815) (lf 3539321)) (node (lf 720660063086346376) (lf 46734143692805) (lf 68726792429645) (lf 136350717116456)) (node (lf 29140078370853) (lf 1053962173398220994) (lf 3227907) (lf 29140078370853))) (node (node (lf 40133852274697) (lf 1450033) (lf 119311441764505) (lf 3260747)) (node (lf 46732801122309) (lf 35738221977645) (lf 1585318752055590944) (lf 136349106503696)) (node (lf 1286173) (lf 7822338331541218279556) (lf 1007715) (lf 136351656640566)) (node (lf 125906229502117) (lf 15906611405) (lf 3424537) (lf 125906229502117))) (node (node (lf 7379454313395251101828) (lf 12953460881) (lf 104576584825608357357961242) (lf 3539287)) (node (lf 6641530511650192507012) (lf 12953575611) (lf 15637995687) (lf 98966515908636)) (node (lf 122606352326807) (lf 13893165191) (lf 16712007896) (lf 876611)) (node (lf 11745419399) (lf 5436416017) (lf 3211559) (lf 11745419399)))) (node (node (node (lf 10000343173) (lf 483373) (lf 51132995624981) (lf 3522869)) (node (lf 7674638256168252850312) (lf 12148162724) (lf 139103053766813) (lf 3342701)) (node (lf 18143619751945) (lf 12953452704) (lf 128108474212521) (lf 12885426211)) (node (lf 106113677910169) (lf 745551) (lf 2048222) (lf 138553766936676))) (node (node (lf 13355835527) (lf 11611185293) (lf 188022797295686) (lf 3342661)) (node (lf 29139004465171) (lf 104465886920854) (lf 14967070935) (lf 3391869)) (node (lf 972865490711117960) (lf 55531042021381) (lf 15906676909) (lf 13087703092)) (node (lf 55528088969221) (lf 7315529805) (lf 3350935) (lf 55528088969221))) (node (node (lf 110510650499207) (lf 26941055115281) (lf 136903762026697) (lf 3211601)) (node (lf 99516339626131) (lf 68723570810925) (lf 1876069) (lf 92369177608216)) (node (lf 990879889489084564) (lf 47834058006599) (lf 811059) (lf 109964048269376)) (node (lf 1368103) (lf 5436465223) (lf 3244315) (lf 1368103))) (node (node (lf 9887797121270329483268) (lf 3557187603) (lf 14967070875) (lf 3318163)) (node (lf 118207768879251) (lf 106115691307167) (lf 15570878630) (lf 116558702215196)) (node (lf 18144022470673) (lf 44535120453641) (lf 16712007896) (lf 16912449603)) (node (lf 26940786663433) (lf 14027432081) (lf 3506473) (lf 26940786663433))))) (node (node (node (node (lf 1106053) (lf 10920940892388331929608) (lf 6107603027) (lf 3309867)) (node (lf 918828892453707908) (lf 12148170899) (lf 68725718605909) (lf 3514795)) (node (lf 118207768879239) (lf 12819292335) (lf 57731139051561) (lf 92369580261406)) (node (lf 2214846489) (lf 119310502125705) (lf 2056411) (lf 136352864600136))) (node (node (lf 11074183301) (lf 1532077) (lf 12544200348022960848916) (lf 3162431)) (node (lf 10109185075051814354963) (lf 1499191) (lf 1135028616763703500) (lf 3252619)) (node (lf 1261025489527668744) (lf 1614019) (lf 893035) (lf 16912449571)) (node (lf 106113677861009) (lf 1695949) (lf 1024121) (lf 138555109113976))) (node (node (lf 22541129293831) (lf 4228259887) (lf 999917878962176198) (lf 3408201)) (node (lf 46731190542357) (lf 8254906427) (lf 1004422578034032798) (lf 85771570872336)) (node (lf 10404369013426501156891) (lf 112713432342661) (lf 9298226494919463764140) (lf 136351522422836)) (node (lf 99517413531813) (lf 14027432133) (lf 3326217) (lf 99517413531813))) (node (node (lf 92919001325701) (lf 12953460911) (lf 977398781112287384) (lf 3473749)) (node (lf 99516071190661) (lf 35738356211743) (lf 13134550210374361710628) (lf 116558433779736)) (node (lf 52231030431771) (lf 13893181639) (lf 2056371) (lf 15772155968)) (node (lf 100617059377319) (lf 14027448519) (lf 3359007) (lf 100617059377319)))) (node (node (node (lf 1597575) (lf 128104447385737) (lf 14430150867) (lf 3244337)) (node (lf 96216999387271) (lf 1482805) (lf 8389369933) (lf 3391845)) (node (lf 118208171532423) (lf 1581121) (lf 15638241481) (lf 13087522846)) (node (lf 35736342732825) (lf 8560262138234951729288) (lf 8389369917) (lf 138552693194836))) (node (node (lf 2617319431) (lf 3288703013) (lf 972894631594852500) (lf 3350935)) (node (lf 10403111059) (lf 170428463505446) (lf 6376087639) (lf 3449251)) (node (lf 88520954912905) (lf 1613893) (lf 1925347) (lf 11274838056)) (node (lf 417827) (lf 1695939) (lf 3162371) (lf 417827))) (node (node (lf 22541666164741) (lf 12819243183) (lf 999917328870719638) (lf 3162443)) (node (lf 29139004465157) (lf 35738222026805) (lf 778321) (lf 109960827043856)) (node (lf 120407060603027) (lf 125908377247941) (lf 15839396016) (lf 125356540198966)) (node (lf 125906229469349) (lf 14832738501) (lf 3178773) (lf 125906229469349))) (node (node (lf 110511187435657) (lf 11879686289) (lf 6376104027) (lf 3408215)) (node (lf 117108525670533) (lf 11732417495893935505438) (lf 1044961022799544484) (lf 136349643374616)) (node (lf 10551960982613844549646) (lf 13490512007) (lf 137454121795762) (lf 14228676692)) (node (lf 12282306727) (lf 1712209) (lf 3195173) (lf 12282306727)))) (node (node (node (lf 872488965) (lf 1044928033423917192) (lf 14430134419) (lf 3391797)) (node (lf 6493974569610265067656) (lf 1387137825643986964) (lf 105181121517887267174711324) (lf 3195245)) (node (lf 7895918115861830975622) (lf 12953567392) (lf 16712016101) (lf 10604077086)) (node (lf 2214797329) (lf 630851) (lf 16980590812) (lf 15301697636))) (node (node (lf 10134560903) (lf 7315365933) (lf 1540282755446358086) (lf 3195205)) (node (lf 15944596496403) (lf 104465887019174) (lf 6375989279) (lf 3187075)) (node (lf 972865490711134356) (lf 55530236715013) (lf 13429788191944845393964) (lf 138549740404776)) (node (lf 55528357437477) (lf 1679437) (lf 3252619) (lf 55528357437477))) (node (node (lf 40134926016521) (lf 35737416622121) (lf 136903762043081) (lf 3293515)) (node (lf 83418980732527781374738436) (lf 35738221977629) (lf 1859683) (lf 138548129792016)) (node (lf 85837127663781805736280084) (lf 8412634141899923931268) (lf 1007699) (lf 138550679928886)) (node (lf 125906229436549) (lf 15906480269) (lf 3473689) (lf 125906229436549))) (node (node (lf 7379454317793297612932) (lf 1466419) (lf 14967087323) (lf 3359067)) (node (lf 7822230218758660702340) (lf 106115691372719) (lf 15571108038) (lf 105563585773596)) (node (lf 8191210140077751713934) (lf 14430036103) (lf 2040040) (lf 1925187)) (node (lf 12282290311) (lf 12396576851988690042896) (lf 3309863) (lf 12282290311)))) (node (node (node (lf 11074084997) (lf 385059) (lf 51132995510293) (lf 3359031)) (node (lf 7674638256168252833928) (lf 12148162708) (lf 139103053717709) (lf 3285391)) (node (lf 1261025489527668744) (lf 565315) (lf 16712016073) (lf 548899)) (node (lf 106113677910161) (lf 876623) (lf 2048190) (lf 16643981419))) (node (node (lf 11208417415) (lf 15906218149) (lf 122610110882003) (lf 3211591)) (node (lf 46731190509587) (lf 855784546461073558) (lf 14967070879) (lf 3416479)) (node (lf 17044376608787) (lf 97926090784102505085681668) (lf 16980484301) (lf 109963242962996)) (node (lf 55528894341157) (lf 5436448781) (lf 3416479) (lf 55528894341157))) (node (node (lf 92919001325703) (lf 11215841098488869093392) (lf 119311307448473) (lf 3244369)) (node (lf 117108525670547) (lf 68723570810909) (lf 57731139018789) (lf 98966247473176)) (node (lf 990878240020267148) (lf 47833655336967) (lf 679987) (lf 116561118134336)) (node (lf 30239724216359) (lf 6376005711) (lf 3293467) (lf 30239724216359))) (node (node (lf 86321394720901) (lf 3959873587) (lf 16846119067) (lf 3375457)) (node (lf 87421443301511) (lf 12953575599) (lf 15168225446) (lf 10469859356)) (node (lf 35736342749213) (lf 12101532530700077023300) (lf 13946297033705294348346) (lf 16913031292)) (node (lf 26940786647049) (lf 14027399313) (lf 3522857) (lf 26940786647049))))) (node (node (node (node (lf 1204357) (lf 10920940892388331913224) (lf 5704933395) (lf 3326251)) (node (lf 17043571204103) (lf 12550856883) (lf 6241820749) (lf 3539297)) (node (lf 118209782161559) (lf 12819292319) (lf 66527500509225) (lf 98966650126366)) (node (lf 2214846481) (lf 8560262142083443769540) (lf 2056379) (lf 138551887888456))) (node (node (lf 13221666949) (lf 1925293) (lf 1531274456545656852) (lf 3244351)) (node (lf 10134659219) (lf 1396149973036711974) (lf 995415378645057692) (lf 3375481)) (node (lf 88520954929301) (lf 1630403) (lf 876643) (lf 98967321215016)) (node (lf 725166411895472272) (lf 1679555) (lf 1024065) (lf 725166411895472272))) (node (node (lf 22541666164743) (lf 3288719375) (lf 999917878962176150) (lf 3424585)) (node (lf 29138736029701) (lf 16845889723) (lf 6376104017) (lf 86871082516496)) (node (lf 10404369013426366930962) (lf 125908377215173) (lf 15906513073) (lf 138550545711156)) (node (lf 95119098552453) (lf 14832771277) (lf 3326221) (lf 95119098552453))) (node (node (lf 110511187370117) (lf 106114751766697) (lf 1117012018962530456) (lf 3490133)) (node (lf 117108257235077) (lf 34638576148511) (lf 13134568226422339960868) (lf 117657945423896)) (node (lf 10551960966121102983182) (lf 113812943986823) (lf 1859795) (lf 136352327729216)) (node (lf 96218610196615) (lf 14966989007) (lf 3408159) (lf 96218610196615)))) (node (node (node (lf 1597587) (lf 792726454291169416) (lf 14698586323) (lf 3260721)) (node (lf 113809185431687) (lf 33538661720085) (lf 8389369885) (lf 3457381)) (node (lf 118209782210711) (lf 35738356260897) (lf 2040041) (lf 109961766567966)) (node (lf 2214830105) (lf 8560262142083443769480) (lf 14020088513050138345532) (lf 15772336214))) (node (node (lf 4764803079) (lf 4094042157) (lf 990909030104334484) (lf 3375425)) (node (lf 12013723795) (lf 1396149973036711974) (lf 6376087583) (lf 3473785)) (node (lf 119307817394325) (lf 46734412161093) (lf 2056427) (lf 125355600674856)) (node (lf 811043) (lf 1794255) (lf 3187075) (lf 811043))) (node (node (lf 40133852209157) (lf 12819226791) (lf 119311441764553) (lf 3195211)) (node (lf 46731190509573) (lf 33539064504349) (lf 778273) (lf 116557896908816)) (node (lf 981886983818403986) (lf 117111747289221) (lf 15570960560) (lf 12214689846)) (node (lf 125905424130181) (lf 15906480325) (lf 3375385) (lf 125905424130181))) (node (node (lf 110512261177481) (lf 106114751733905) (lf 6376087635) (lf 3473751)) (node (lf 117110136348821) (lf 106115691405495) (lf 1062975421309026468) (lf 138548666662936)) (node (lf 10551960982613777399822) (lf 14430101703) (lf 2039929) (lf 14362894422)) (node (lf 11342766215) (lf 5436465225) (lf 3227941) (lf 11342766215)))) (node (node (node (lf 1409359877) (lf 1044931881915957384) (lf 14698569875) (lf 3473717)) (node (lf 7674638247921714299016) (lf 11363464594523139899412) (lf 139103053766869) (lf 3244397)) (node (lf 7896026205551422750854) (lf 106115624206496) (lf 15638241481) (lf 136350046027806)) (node (lf 4362346521) (lf 745549) (lf 16980476124) (lf 15772450916))) (node (node (lf 11208302727) (lf 11879686309) (lf 188022797295698) (lf 3227973)) (node (lf 29138736029715) (lf 104465887019158) (lf 52232909938719) (lf 3219847)) (node (lf 972861642219094152) (lf 55531042086981) (lf 16980484325) (lf 100067638165556)) (node (lf 29139809902597) (lf 5436448837) (lf 3293443) (lf 29139809902597))) (node (node (lf 40134926082057) (lf 26941189333009) (lf 119311441666201) (lf 3342667)) (node (lf 99516071190675) (lf 68723839311925) (lf 13060772240729089523746) (lf 85772107743256)) (node (lf 85837127663781805736230924) (lf 8412670172895966150788) (lf 1007667) (lf 12885450816)) (node (lf 810742502202318980) (lf 8707854109071898083468) (lf 3490073) (lf 810742502202318980))) (node (node (lf 15944059559941) (lf 3691421747) (lf 16846135515) (lf 3277149)) (node (lf 87421443301523) (lf 106115691372703) (lf 15571108006) (lf 13087506460)) (node (lf 1318945) (lf 7896134315035445444742) (lf 2040024) (lf 16643981379)) (node (lf 819750800968704134) (lf 14027448521) (lf 3408169) (lf 819750800968704134)))) (node (node (node (lf 13221568645) (lf 483375) (lf 1531274456545771588) (lf 3408183)) (node (lf 1812111379) (lf 99517749035156) (lf 121510330736797) (lf 3482023)) (node (lf 153933775577108) (lf 581699) (lf 16712016041) (lf 15301640227)) (node (lf 88521223381137) (lf 745539) (lf 16779034814) (lf 16644923512))) (node (node (lf 13356032135) (lf 15906218125) (lf 122610110881991) (lf 3227975)) (node (lf 46732801122323) (lf 4228358203) (lf 14967038159) (lf 3383707)) (node (lf 32437673631771) (lf 97926681079912863791333380) (lf 16980484269) (lf 116560312827956)) (node (lf 55528894275589) (lf 6241755205) (lf 3514795) (lf 55528894275589))) (node (node (lf 110511187370119) (lf 11215908654132681342992) (lf 136903762026649) (lf 3342673)) (node (lf 117110136283283) (lf 1564735) (lf 59930162274341) (lf 105563317338136)) (node (lf 990879889489035404) (lf 12027628456416746422278) (lf 1666398938913718322) (lf 117660629778496)) (node (lf 30239321546759) (lf 5436465167) (lf 3326235) (lf 30239321546759))) (node (node (lf 95118293082253) (lf 3691405331) (lf 9224371956933029675162) (lf 3408225)) (node (lf 100615985504407) (lf 12953575583) (lf 1908841) (lf 15771861020)) (node (lf 2214846493) (lf 12101532526851584983048) (lf 2072827) (lf 116561655005256)) (node (lf 10920688686960707141640) (lf 941365585509941392) (lf 3162411) (lf 10920688686960707141640))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c022bec5290af9 0xa0415b47a78942 0x1eae0e582a28f53 0x8a23d6c403086d) (w 0x1a32179c2f305fa 0x19ac21d47af8d7a 0x48c3d8c5cf0b86 0x10ea3dac4b30f67)) (q (w 0x32c14947b78966 0x12fc22247b984ee 0x1ef635f866a8f77 0x1afc30e46438c86) (w 0xaa43e0c5cf0f7f 0x32c3e1c277023e 0x1aee35e86ba8f8b 0x25a3e3c56909ed))) (q (q (w 0x2161d98085011e 0xd52047c5630b35 0x10a42158537004e 0x25e20785810b22) (w 0x10dc3e4c7bd0b9d 0x1f362ae84368f97 0x16423e7c2770551 0x100c21047d18afe)) (q (w 0x40608084468fa7 0x1f5607883490859 0xb543ebc0c30525 0xbec11447d98aba) (w 0x116c3ae42f185e2 0x1dfa17dc7670eb6 0x1e2a3edc45f08c2 0x1f6e3ed878508ba)))) (q (q (q (w 0x1bb4371845b0dc9 0x15fc2ca47db8fb6 0x1f7e074842a8fbb 0x19ae33586bf0cc1) (w 0x1f42318c6bd0c61 0x1a842af47e18a6e 0xdac02046a18b86 0x1f8e17f859e8083)) (q (w 0x16723f2c7bf0c25 0x1c2438c857f05f2 0x148e291857a8fcf 0xada3f4c55909c9) (w 0x1af433147eb860e 0x13a23f7c67f0fdb 0x11743ae47f18a6e 0x146c27447f38eb6))) (q (q (w 0x1a0e34286828feb 0x18c618886310c29 0x1fde2de86150529 0x134a3fcc3690891) (w 0x1fee21387ef8fde 0x164a3fec3410851 0xdac22547ff8afe 0x200e3df862e9003)) (q (w 0x1f422bdc51d0af5 0xd0421848058a7a 0x2026138831a900f 0x1e2a405c2770529) (w 0x1782406c74501d2 0x19ec32a45bf8b7e 0x178611183a30c0a 0xa72407c1eb0571))))) (q (q (q (q (w 0x204e06f8811850a 0x4240ac2710625 0xbfc18c481786d6 0x181a40dc19b1033) (w 0x10aa303c2230b76 0x1f74381481d881a 0x20861798312903f 0x8a2411c55b09c9)) (q (w 0x130408048258b06 0x209e250842a8203 0xf161c683c5071d 0x1852414c2370451) (w 0x1de4008482b8d7a 0x201625188048ef3 0xa5433386850c31 0x11843c8482d8846))) (q (q (w 0x11643c0482f88ae 0x19923c0c82f0f0a 0x1394211868f0d3e 0x20c625087dc905f) (w 0x1092419c3010451 0x199a14bc2970aba 0xc9c40b46678d0a 0x20d62988596902f)) (q (w 0x1aa2355c6ad0d55 0x12042ca48378fda 0x181630282229073 0x53620b814d08fd) (w 0x105e13381c50431 0x4ea23fc2710631 0x4241dc1a101c2 0x123c0ab470d8e1a)))) (q (q (q (w 0x20fe11e854a907b 0xa72420c5210432 0x9c410b48438502 0x68418d48458a42) (w 0x201e24f8806908f 0x15e2424c34709d9 0x1574149457988b6 0x1a0435686469097)) (q (w 0x21362bf859a8c8f 0x1804427c6a50b65 0x213c32848518006 0xa42427c3a30006) (w 0x1a94328485384ee 0x13ce279857490ab 0x215e33186bd0c89 0x16e242cc277054d))) (q (q (w 0x156427045b98b76 0x16f4331868d083e 0x16f634286708b77 0x36c40846638c42) (w 0x1a360dc82008ce3 0x1082408c2870451 0x152a42dc48b01a2 0x1414272485d8a62)) (q (w 0x15041d9485f8372 0xc9c2a7854b07ca 0x153c11c854890c3 0x2196228857290c7) (w 0x1512433c6630875 0x8a2431c54910c6 0x198c15548698b0e 0x21ae1f2854e8cc7)))))) (q (q (q (q (q (w 0x572325c6850c95 0x17042ec486d8166 0x21be0cc831a8bb3 0x1bca438c331083d) (w 0x16cc0014873818a 0x174409245b38b6a 0x21d62ae84208b6b 0xf242a24877852a)) (q (w 0xdfa2a2c54b0a9e 0x14409148798a0a 0x21e602b887890f7 0x21f639e83310e85) (w 0x21fe0f88811056d 0x17f2440c2810535 0x170431145fd8b82 0x220e065880a8c47))) (q (q (w 0x88a2e0c5c10c35 0x74c440461b90a2 0x1806300822290a3 0x1742328c6510745) (w 0xa5230ac6150d7a 0x1a7c32448858196 0x21ca443c5d50c93 0x9d415048738196)) (q (w 0x222e2a184ea9113 0x22360cb818f0de9 0x1742447c7c10245 0x16b400148918fda) (w 0x122c21045ad8b5e 0x1a7c2fc45af8e06 0x224e2e088848bf3 0x47a434c52f10d1)))) (q (q (q (w 0x108244ac4211122 0x6143da48979122 0x174e35685d28f6b 0x16720ffc1b103fd) (w 0x185414a46ad8afe 0x226e2ae82aa9133 0x10e244ec35109d9 0x15c091489f8aba)) (q (w 0x228e18385a29143 0x80a452c0c70249 0xaaa453c1b90a0a 0x48a2e1c5c30c3a) (w 0xd44218461d910e 0x22ae02b88a69153 0x15ca456c3030b45 0x161c45648af88b2))) (q (q (w 0x1f963f282929163 0x138a459c40d0859 0x22de14a88b58ab6 0x22e62a783c90a95) (w 0x1f4a45dc23703b1 0x14542ba48bd8926 0xc542a182f2917f 0x1082460c57f0b26)) (q (w 0x224408e48c38926 0x231628785749123 0x108242bc8570705 0xc6a335c7ad0cd6) (w 0x225c08e48c784d6 0x18d635b8634912f 0x89414181d90535 0x29c01287789193))))) (q (q (q (q (w 0x232e140829d1102 0x39409d801d053d 0xb742498296919b 0x14743bf429781a2) (w 0x21c044861a919f 0x5a40b6813f027a 0xd6427e417b82f6 0x199430b82968c37)) (q (w 0x1a3e34f868e852f 0x15ca34fc4810861 0x159414e450b8a16 0x23460a582ca8ae7) (w 0xa8a469c2f90569 0x56a46ac01b003a 0xf40fb414b8296 0x164a0adc24f0566))) (q (q (w 0x164c3d142b38a6e 0x236605982a291af 0x1c02414c24d1051 0x230e05980e11186) (w 0x167246dc0e90859 0xa6a46ec4fd0ac2 0x15a414f48df8ad2 0x238e20688da91c3)) (q (w 0xe0a2dcc5b90005 0x22c04d48e580aa 0xc16182883291cf 0x1ea2419c1d5053d) (w 0x21a42ce48e985f2 0x2246448842691d7 0x13d2476c5650b39 0x100c33548ef89b2)))) (q (q (q (w 0x23c600f842c8cd7 0x167a2f5c6330bd5 0x215431b48f385be 0x1faa19fc33f0746) (w 0x13ba07fc28101fe 0x22b411446378ac2 0xcc43cd47eb90d2 0xa1408b48558f0e)) (q (w 0x8ec0ec41178502 0xc9c1bb40218042 0xd5e19283568477 0xd521a9c32506a5) (w 0x114c4714355864a 0x22b6070829c86ef 0x78a29ac5250a69 0x6ac0f041e38356))) (q (q (w 0xd8618f836083c3 0xcf21afc31f06bd 0x149c26b433d863a 0x7060d481c089af) (w 0x21020e1c1a90385 0x89c430484184d2 0x25e1d88096844f 0xa042c00d0109)) (q (w 0x16c400145b78b6e 0x16c62e480a48007 0x88a052c5cb0149 0x180c11145c98bfe) (w 0x172e32683a28447 0xe8a2ffc64f0745 0x19541d146038ca6 0xe8e32b83a28c9b))))))) (q (q (q (q (q (q (w 0x135a239c67508e5 0x1a2c26b464f8d12 0x157e351855e89af 0x17922bec6b90af9) (w 0x1afc2d845e58d7e 0x11ce35f84728b63 0x175a2afc6bd0abd 0x1a142f445d78d0a)) (q (w 0x29634280a48bd3 0x18922f1c6330bc5 0x1ad42e446258d6a 0x172e35a85ca8b93) (w 0x1a522f6c6b70bd9 0x1adc00146338d6e 0x17fe35b85fe8007 0x17ba327c6b70c9d))) (q (q (w 0x1a9431f45ef8d4a 0x183e34e860e8c7f 0x180a111c69d0445 0x19ec2ee46038d3a) (w 0x18e633d86388bbb 0x19322dbc67b0b6d 0x18b4315464d8cf6 0x17c631685f08c57)) (q (w 0x17122efc62d0bbd 0x18b42e345c58c5a 0x184631686108b8f 0x421d6c3ad0021) (w 0xc9400843298652 0xc9e1938010864b 0x42195c32b0021 0xec400843a7874e)))) (q (q (q (w 0x18b63b880108763 0x42329c76b0021 0x1d6400846558eda 0x19d63be80108caf) (w 0x4233dc76f0021 0x1b8400846858e96 0x1a2e39d80108d13 0xeca008c6f70021)) (q (w 0x241d9400f801e 0x3600683b28013 0x193a1d9c1af09ad 0x21fc15d44d7835e) (w 0x25e1d480968c9f 0x22da042c0050109 0x200c18846958372 0x139a34ec2e50f9e))) (q (q (w 0x208c14846a38372 0xd1c1c846a58372 0x1ebc35246b58a2e 0x3c3bc46a59056) (w 0x1ade3cf8009001a 0x3e608180f90ef1 0xaa2081c2e50551 0xa1414f46b98c46)) (q (w 0xf042f046bd839a 0x138c27285250462 0x1b86289854a8d7f 0x10ec205835d0b65) (w 0x14043c346f7886e 0xc04414473b8f36 0x1f1c10b8215056a 0x1a72180c1ed0a26))))) (q (q (q (q (w 0x1f943e7469d85aa 0x1d66172874b84ee 0x13dc29d81e910d1 0x146426c86e10b3a) (w 0x1db617f83148ed7 0xa0c3b7c0250535 0x840af47719192 0x1014427477d8546)) (q (w 0x22d415447c7880e 0x122c06288908fcb 0xa8c0d884e49007 0x109c20f80b30ab2) (w 0x2092411c7ed0f5e 0x8e62cb85950472 0x167a412c4510aed 0x1dc414e48298afe))) (q (q (w 0x10c04e47718506 0x7e40d88021040e 0x218606081248043 0x80243fc28311a1) (w 0x2c245ac1ab0352 0x52414284150212 0x176409140b181b6 0x52605c811e8213)) (q (w 0xada45bc27f0551 0x43e140810f05ee 0x1c22464c4811069 0x1ada384c2f905fe) (w 0x157415448d18976 0x1fb43df842111c7 0x23d608f85d10b9e 0x20a247bc08b0649)))) (q (q (q (w 0x23ee26088f985fe 0x138427181bb0679 0x23fe059811e91fb 0xd52480c281053a) (w 0x113c1e782a10052 0x165c215842f0aca 0x103425080ef0b2a 0x241605a811e9207)) (q (w 0x1ada1b1c3630f75 0x1ffc2ca83d3092e 0x1ff2484c57f120f 0x2d42db47fd893a) (w 0x3400786569217 0x6b4155490d8012 0xe0a0d5c6230356 0xaaa0d6c0570662))) (q (q (w 0x18c04e490f83be 0x16c473491180fa 0x244e023812291cf 0x6a40d784e30e3d) (w 0x1c7e062811e835f 0x245606480b90b65 0xafc17682230c51 0xafe16f83168447)) (q (w 0x10bc1e8802306a9 0x10aa314c0ef02be 0x24660778917889e 0x246e20686f50eb6) (w 0x2476190831d083d 0xff448888e70ce9 0x1c0c38c86d50162 0x247e29f87fe91cf)))))) (q (q (q (q (q (w 0x1ffc29f82f31051 0x248e2ec89129243 0x20a2492c53f05e5 0x6544734927860e) (w 0x239e0bb818f030a 0x97c29a86330c15 0x80a319c2310776 0x97c19e8243009a)) (q (w 0x1a6c34c86110c72 0x8c426f83c10a6a 0x137e48187108783 0x14fc308c2f1062d) (w 0x17262e486088c73 0x64273469984be 0xfd42e586589207 0x17fc19188fc9253))) (q (q (w 0x18d61fa865b0c6a 0x18ea32dc2310a69 0xc7400c833d0b72 0x48c0fd82aa91fb) (w 0x2482495c5d90c46 0xc7443c492d8ea2 0x6c44444879863e 0x1ebc271855f1113)) (q (w 0x24be17c83128abf 0x24c612282430559 0xfd2153c245054d 0x16ea499c40510e2) (w 0x2062299c533066e 0x22841fa4935833a 0x1c2a2e5c5cb0cb2 0x21343aa46598982)))) (q (q (q (w 0x43e08787e6926f 0x43c3b489270e15 0x9f4495410f926e 0x21343b449398d32) (w 0x13406481249277 0x24fe4988938927b 0x108421383370f8d 0x208c3544941923a)) (q (w 0x2e42dc83a3066e 0x1fb448e893d1282 0x1acc2ec89130d52 0x1d8c497874e9047) (w 0x1d3c41185708e9f 0x2e4427474f84a6 0x247420f8421066e 0x17643f6893d1226))) (q (q (w 0x1afa411c6b30d52 0x24740fe88230442 0x48c2ad855d04fa 0x176449587ed0f5e) (w 0x1d3c2b886b30d52 0x1c94490871a8443 0x24c412f46bf8e42 0x188c25c86790c1e)) (q (w 0x188c49844b98d66 0x24e2307c5710d66 0x1acc25c860f0742 0xe7449f43a18ae2) (w 0x15c435986230742 0xe7625586bf021e 0x1ebc271855b1255 0x43c2b886b30d52))))) (q (q (q (q (w 0x12ac1ce8231045a 0x94c4978936873b 0xf0427143a19276 0x156c02b81fd09ca) (w 0x17f449587af0246 0x15c435986a90bb2 0x12bc25a82210742 0x12ac35f84cf073a)) (q (w 0x1aca110c5a90b4a 0x144084c5710212 0xe863548570873b 0xf062eb86b10ae1) (w 0x886267839d0441 0x15fc18384c10b3d 0x12be3b4870b0e92 0x12bc08784c10fcd))) (q (q (w 0x12be2d9860c821f 0xbfc38c84df0de1 0x7ec44d44b5862e 0x1f920fdc1210842) (w 0x86c118822d05da 0x24c4313860d04be 0x137e48a81fa8973 0x1da444688310eb9)) (q (w 0x12d60c78177096a 0x97c17686250c11 0x80c155822d04fa 0x137c08d81df055a) (w 0x247449884b903f6 0x94c0ca81ab096a 0x46e2fe85d90c46 0x7f42ad863309c5)))) (q (q (q (w 0x188c091892b1262 0x130438c41ab8bb2 0xcf61db833c83f7 0xcf427383bb0cb5) (w 0x16cc2dc86970c76 0x156c2ab855e867b 0x46c0d544b58aba 0x1acc35487af0fda)) (q (w 0x12e62d485a50ae2 0x6be10e8633035d 0x1ffc10ec52b1249 0xbb22abc82909bf) (w 0x21ec25c42ed858a 0x1ebc341811b09a6 0x1aa435885d90fda 0x16a408785710d66))) (q (q (w 0x51c0b5410f8b4a 0x86c1cd83df05d6 0xedc198825f07ea 0x24ca08dc6330b76) (w 0x5ac0a3839b072e 0x46c10f8245048e 0x189c2ed860d0cba 0x47c05c80c50b66)) (q (w 0x1fb448e893d1226 0x78c02b82028237 0x17cc12f822d067a 0x5ae2d980030c1a) (w 0x172a10fc1bb1205 0x154c29383b708e6 0x7f41ef84e309ce 0x28c04f812302ce)))))))) (q (q (q (q (q (q (q (w 0x47c10f891302d6 0x21e431a409f8c66 0xe643b98395073e 0x5b204fc633013e) (w 0x27c051c245048e 0x1a0c26981af0236 0x17f42f587af0c96 0x1aa435386b10bb2)) (q (w 0x27e0c285710d66 0x24006800f0d09 0x24b423a83d3097e 0x1d243a887dd0ffe) (w 0x1abc2b8411b8eaa 0x61408441678bf2 0x6aa04fc09f00a2 0x1a0c09184d300a2))) (q (q (w 0x1aa435885d90f5e 0x61404f85710d66 0x16a42d28221021e 0xefc1e184e6813f) (w 0x2e405a8494821f 0x194430185b30cee 0x6ae206891682d7 0x13820d7c6390b2d)) (q (w 0x1f743d0421f906a 0x91e20e88fc8443 0x1d72175c4d1013d 0x7ec2d0433d9236) (w 0x4221cac71905fe 0x6ac3c641fd83fa 0xf0448041ab8f0e 0x91c27243978236)))) (q (q (q (w 0x47c2ad827f00ae 0x248c2ec892b0246 0x1acc35487af021e 0xbac0fe83970ae2) (w 0x1f74392410f813e 0x27e04f8481021e 0x1444087c36909e9 0x91e206842e83fb)) (q (w 0x246204fc5a9013d 0xa419242eb881a 0x1c4417586f0872f 0xfcc1c142eb8e1e) (w 0x27e2d2809e8733 0x1ffc29f82f30d59 0x1e5c2d2879b073f 0x27c2d4876108e7))) (q (q (w 0x6ec0268206813f 0x12e62eb811e892b 0x8122afc0f10ce9 0x48c0ed85d50bf2) (w 0x180e32586b08b97 0x18262fd85d70245 0x113c36681a30c51 0xd5a306c40d0856)) (q (w 0x57c488838b07a2 0xff4139851106d2 0x18343bf86cf0346 0x19521e8c11f0166) (w 0x1832307c0b10116 0x214192460d81de 0x10a429f858101be 0x16543ea87fd0856))))) (q (q (q (q (w 0xff4139840d0b2e 0x1b1437d8703089e 0xcf41e886ff0df2 0x48c021805700a2) (w 0x6ae3ee81aa810b 0x6aa1e8c7dd0f0d 0x15c435985d911fe 0xc8c10f877a8c4b)) (q (w 0x1f743c6421f863a 0x18ce02b86248c4f 0xe0c1bf83ef06c1 0x2cc12381ab065a) (w 0x18f43138633024a 0x214482821f0006 0x244c45a84950b4a 0x17642fe87af0c96))) (q (q (w 0x15c435986a90d62 0x2162d48481013e 0x12040d5c7dd0ed1 0x59e0b38206843f) (w 0xa14114808d0ce9 0xa82046c7a30506 0x27403f808d11fe 0x9cc48880210136)) (q (w 0x1c0c36a81a307fa 0x542010c0510086 0x994114408d8332 0xf443ee802082a3) (w 0x1acc2fe85d907a3 0x87c09180570ae2 0x122c2b886b30bb2 0x27c2d480850912)))) (q (q (q (w 0x183c04d40858902 0x1dfc1fe82731222 0x23da10fc60d0d9e 0x10ac214809b01be) (w 0xff4139840d0faa 0x1be436286fb089e 0x18c32a421f843e 0x2c4367877f00b6)) (q (w 0x37c00844958c1a 0x18c02d840d0856 0x1be436286fb089e 0x46175821f092a) (w 0x87e20680ef085d 0x10404d824b0471 0x22c086805b07fa 0x2c43be80eb0cae))) (q (q (w 0x1c2c36587690eb6 0x65c0bb888d0eca 0x6ba020c195030a 0x1e0c366870f04e6) (w 0x9cc473408b8f0e 0x212058c1950daa 0x16940d5408589a2 0x6be3b2890c81d7)) (q (w 0x47a075c5a901d5 0x8e62b886b30bb2 0x422175c5a50c49 0xbae175849580ae) (w 0xede1db83bb0b75 0xeee2d485a50ed1 0x1acc2fe871f07a1 0xf061e081230ae2)))))) (q (q (q (q (q (w 0x27418b807f05e5 0xf463d187030346 0x134638c81fb0fc5 0x1b541fe827307a1) (w 0x47c0218051018a 0x16941e043d18246 0x3ae07582eb013e 0x2cc1e0c1b10545)) (q (w 0xcc444881670c1b 0x27c17580eb00ae 0x4419e40eb810a 0x1c0c20686288023) (w 0xde42d287dd0f1a 0x65c0c781770022 0x460758195030a 0x1060fc85a50081))) (q (q (w 0xedc1f78031109d 0x6b41bf8405080e 0x1fb43258205083e 0x1acc35486b10bfa) (w 0x15c4175c33100ae 0x10402b81670376 0x65c3ab871b0ec6 0x22c3ee80b08083)) (q (w 0x6540c281770b4a 0x149417540418082 0x1aa43f685bb123a 0x6ec2b8808b8662) (w 0x10402b81670352 0x21404f80eb0022 0xfd42e3865e8023 0x1382020c3bd00f6)))) (q (q (q (w 0x6ba03dc5250a4e 0x127424b844f06c6 0xeec3ae875b081a 0x8dc49740b18b52) (w 0x2204421802503b2 0xda422240eb8236 0x1e343c3840d089e 0xb7c25a82a882cf)) (q (w 0x6a63ff88290a62 0xbae10088890555 0x12a20b3c1a902cd 0x54c19ec42d079a) (w 0x1e1c010840d089e 0x144427d40218f1a 0x3c329832702a7 0x14ac1e98009001a))) (q (q (w 0xef623a87ff097e 0x11d401082eb03b6 0x48c08f80b302ce 0x1aa431185d90bfa) (w 0x2c407585710d66 0x862d285a903f2 0x234a058c4bf1099 0x82075c2810b96)) (q (w 0x86008809f092a 0x1ffa0b3c6591275 0x11d425f81af07a6 0x9d414e43f58b42) (w 0x2cc35986230552 0xc143a488f50ae2 0x1d9448f83f505be 0x4404285a90776))))) (q (q (q (q (w 0x9cc49743f58042 0x1ffa270c6d5096b 0x210c01281d9047a 0x14427085259102) (w 0xc340fc811b01d6 0x34007870c81d7 0x130429583d30012 0x155c3ff8475097e)) (q (w 0xf443c3411b872a 0x76c1de81a887a3 0x47c05983d105d6 0x17f449e88b50116) (w 0x1acc35486230bb2 0xfd42d280eb0ae2 0x44042809f0042 0x2163b882288043))) (q (q (w 0x6140cb85a502cd 0x169408d408b8042 0x22c01081850022 0x862d487608023) (w 0xbfc2d0408b8022 0x44239808a813f 0x22e1f6838e8023 0x11cc00885030041)) (q (w 0x1812008c0110a06 0x13da010c25504b2 0x16a43af40eb83e2 0xbe42d0411b8022) (w 0x24006867a82cf 0x16820d4c78f001e 0xe7c3c9425585e6 0xc4a12cc78f0b4a)))) (q (q (q (w 0x96408d42eb85ea 0x9cc43740118022 0x11342b384f48237 0x168a12cc51106d2) (w 0x96427a815b0ac2 0x1d9a12cc36909f6 0xe221dec0110b4e 0xd435b83f90682)) (q (w 0xd8c22284490976 0x167a1a0c36b081a 0x103422643d1860a 0x1016202841e87eb) (w 0x14f42a683c70b21 0x12ec25f824d0d6e 0x247c042884d0b3a 0x2163d2879f0afe))) (q (q (w 0x1ada126c3310f15 0x212239c4a30936 0x440fc8791077a 0xef62f4816c810b) (w 0x44647481111195 0x16842b0815b09f9 0xd6422681f90b36 0x48c2ea86490702)) (q (w 0x133425580570a0a 0x56e3c28799081a 0x133409188870359 0x1e64282815b0f16) (w 0x443c8878500ae 0x1754324838282b7 0x68c369812307e6 0x103410f8629065a))))))) (q (q (q (q (q (q (w 0x1224247878b0e02 0x163a10fc7850902 0x8b411784e30aa6 0x8be35d87af0462) (w 0x182c0b481430bfd 0x8bc34c825f05ce 0x134c1f983ef07e2 0x174c2f286810146)) (q (w 0x50e09185d10b9e 0x50c38b84c1013d 0x1ddc3ce8723043e 0x15c3cc8505061a) (w 0x44608887530f0a 0x9ac13282f311d5 0x1adc1b784fc8287 0x166c2a085610b0a))) (q (q (w 0xdfa118c79f04aa 0x158c1ac8429049a 0xbcc2ce88dd087e 0x1adc2a083cf07a6) (w 0x153411884bb097e 0x81426981db07da 0x174c2fc86490d02 0x1e7c28281430baa)) (q (w 0x1414088821f0246 0x4463c280570f32 0x56c088839f0f49 0x21400887910f3e) (w 0x56e07788428223 0xab210fc51104b1 0x7e410f4231911e 0x96616f8230849b)))) (q (q (q (w 0x50c12fc5111171 0x12ec25f86b7087f 0x443c8879f049a 0x134a042c111010a) (w 0xfe435b411187da 0x46c369424d87ee 0x65438087670e2e 0x2140c78197030a)) (q (w 0xf341aa40118022 0x37c042c42b085a 0x160c2c944c1800e 0x8a429f8592899b) (w 0x46462801089c3 0x244c0a4893d0b65 0x154e006839689c7 0x10b41e6800906a9))) (q (q (w 0x9ac0a845918856 0x16ee2e185ce82a3 0xc6a2e1c67f09a5 0x37c19345c784e6) (w 0xf141ab838c8b97 0xe3c00f8386878b 0x179606f842c8ba7 0x15ea305c76f0539)) (q (w 0x1054194460f88aa 0x14f424e87d08c4b 0x18a6184859c8c4f 0xe6228ec51d0af1) (w 0xf3c1aa439980a6 0x17262e4825c8af3 0x13d2319c4bb0889 0x13cc27b46358a22))))) (q (q (q (q (w 0x11642bb44f389ea 0x18ee17c83148c73 0x1542212c6670849 0x14fc2cb46598a72) (w 0x197602f83288cb7 0xc5232fc5370ffd 0x4ea33bc8c705e6 0x13b233cc135006a)) (q (w 0x103c21746af91c2 0x14ec0e984ea8d7f 0x1b36068866a8d97 0x1122367c4d909d5) (w 0x23b446946f9881a 0x1bfe0cc876c8df7 0x1082132c2650625 0x15b2237c46d08de))) (q (q (w 0x9dc149470d89b2 0x12e625c86188e1f 0x1c4621480270855 0xe5a38fc18f1005) (w 0xe5e151829d050a 0x47a3a7c0c3023d 0x11842bd4751832e 0x15ee353857088c3)) (q (w 0xd2421847658f7a 0x16a43bb476d81da 0x1dc61b284f48edf 0x4023c1c1cd0545) (w 0x15c2080c40d08a6 0x8f40eb46038c06 0x1e5e13888468f1f 0x4da3e8c2711035)))) (q (q (q (w 0x114c40e47e380e2 0x1f9e3b284388fcb 0x16823fec3470859 0x24402048038986) (w 0x24635c86728083 0x1f7235cc4a10b29 0x1704349481d8902 0x111c1f584488d27)) (q (w 0x20c631187ce9047 0x213e21583cd0859 0x15da19ec33d0855 0xdbc3dd487988be) (w 0x221e2f486209103 0x15d2446c03d0891 0x38c413488f8a3e 0xe42413c40d08a6))) (q (q (w 0x141c2b8489b87ee 0x231e1b6838c916b 0x221e0b488870551 0x239e07483470861) (w 0x10aa476c5030ae1 0x14dc26648f78822 0x23f620887fc899b 0xe3a41bc8370ae1)) (q (w 0xda427d48ff80e2 0x1fe620a87f89203 0xe7a481c0810139 0x1ddc2d2877b0eea) (w 0x23143b74775918a 0x1dbc3ba87568edf 0x1dbe1fb854e8eaf 0x17263b9871d0b91)))))) (q (q (q (q (q (w 0x167238ec45d11cd 0x3a43f2477385fa 0x1f9620984468eeb 0x13a2473c56709d1) (w 0x159c3c7c4ed0f1e 0x243606c88fc920b 0x1f9e190831f0fcd 0xa7a488c53b09e1)) (q (w 0xaf248ac1cd01ae 0xf3c1ab42bd860e 0x47a1abc3870ba6 0x1f3415549178196) (w 0x2400786549233 0x21fa3c4c789001a 0x189243fc8690606 0x1896225844706ea))) (q (q (w 0x246e0e682830535 0x7a60f48263042d 0x16e248ec02903ad 0x1a22490c0bf01a6) (w 0x1bac004800d001e 0x249618286ac9247 0x1efc495c7cd0551 0x5e43a7492d8f7a)) (q (w 0x104e209863282f3 0x16dc2f7890f0381 0x10e20e0c6050c02 0x188c3de82ab0062) (w 0xd7a319c6b30d4e 0x16f43d6474f87b6 0x24ce3e7892f8c42 0x236a49bc3590875)))) (q (q (q (w 0x41c224493988be 0x7ac05681149277 0x7ae26c81fc815b 0x49241bc8370841) (w 0x14f43ff493d80a2 0x15ee3df857a927f 0x10da4a0c56b053d 0x66c18a46638cc6)) (q (w 0x250e1e78352862b 0x18423e9c4890fa5 0xbe423f46118336 0x251e1a3842e928b) (w 0x25262d288c50e45 0x4d4099807108c5 0xe8641583a08267 0x1c842d4839f0e35))) (q (q (w 0x231439189490e4a 0x13ce28784f288c7 0xd4a38dc0fb0ff1 0xc8c1d947218052) (w 0x135e19184d68767 0x1c6a391c45d1219 0x9cc49a471b88ae 0x7a628981e88e4b)) (q (w 0x1a7204bc497012d 0x14140d6417d82fa 0xd062278340835b 0x130234ec2851229) (w 0xeac21f44c18822 0x10fe24885328757 0xf121dbc3b9076d 0xe8a1dcc38d004e))))) (q (q (q (q (w 0x242a1e2c483090e 0x154a060c4630182 0x23243514483801e 0x1aa43f687af10e2) (w 0xa52248c5010ae2 0x215c20f41bf837e 0x154e255884c8a67 0x126e2c0849b0b29)) (q (w 0x1fe6159856109d5 0x246242bc3cf0b2d 0x1c82464c7bf0f7a 0x24841e24721879a) (w 0x242e23188710846 0x1a4e14a869309c9 0x1f2608f87c90f59 0x118c12e85c9095d))) (q (q (w 0x1d5407f871884bb 0x172a07fc7470dde 0x9fc15544af81e2 0x70e11681c28b93) (w 0x172e47688c90d4d 0xa723b2c7650f59 0x3a43d5490d81d2 0x11fe17f847e8f57)) (q (w 0x235a48ac7a30ced 0x15943cf852b0b4a 0x208422f80e9053a 0x3a415181c504e2) (w 0x235e07482a29043 0xa741cb8377022d 0x4ec09b819b007a 0x235c41080e90416)))) (q (q (q (w 0xd5402e88448417 0xa14427842d064a 0x1eac074829d0ad6 0x82c46b81cd1042) (w 0x1b1c0c886f08417 0x5fc0c386c48323 0x1af426041878322 0xfc225419181be)) (q (w 0xe422546c5807a 0x12dc21b4035806a 0x1bc6320835e8d8f 0x47c01780c90b72) (w 0x52623181490246 0xc06483390845 0xc41af863d0bfe 0x5240b182ad116e))) (q (q (w 0x17643f687bd0872 0x1aa435384b70c46 0x100c2b887650d66 0x159c217414988c6) (w 0x5ee231817a8673 0xa25bc4630b59 0x118c3e3400388c6 0x16e623185b88b5b)) (q (w 0x16da2d9c4630b65 0x118c30245b788c6 0x181623186068bff 0x1bda300c4630c01) (w 0x118c2f0460788c6 0x8623180208bc3 0x138a34cc4630d31 0x118c0b544e388c6))))))))) (q (q (q (q (q (q (q (q (w 0x88e231822282d7 0x70237bc4631241 0x11d426241c188c6 0x1bb4229879088c7) (w 0x114422f86e68f57 0x17d40f046e78f56 0xfcc36a45f58b6e 0xfe42a447ab8f0e)) (q (w 0x16e41d147c78a7a 0xfbc1ad837c9043 0x246640a86da91af 0xc5a375c6eb073d) (w 0xf3442b49218346 0x215e0dc8294879b 0x8fc0af493584ee 0x252e0c187c89293))) (q (q (w 0x13e60f7837509f1 0x253625884ad0ca1 0xaec15b81e51021 0x20e11f80828577) (w 0x13ca408c1db0c35 0x156c42f44f38a5a 0x17043f688768a5b 0x21de2b886b30d52)) (q (w 0x14ae295852f0b25 0x1e7c29585a50f45 0x15ec3e744f389e6 0x14be28484f68a57) (w 0x236a2c9c1b9040d 0xfc27a479f8ad6 0x18fc1af47a389ee 0x41c15c494f8ca2)))) (q (q (q (w 0x254e065812092a3 0x1bc24aac5d702f1 0x227c15546f18b72 0x13ac48e84e8913f) (w 0x3ec06c8136923b 0x238e471843892af 0xe3a147c28f084d 0x22321c7c45700da)) (q (w 0xcb434f488d807e 0x25660dc82908d3f 0xa424adc3310845 0x1214202495d84f2) (w 0x16dc01044858662 0x258602b838292bf 0x258e30081df0b65 0xb6017802d113d))) (q (q (w 0x22a2161c2c30289 0x1f34081489f81da 0x115c3f148a98966 0x1fa619887e88fc7) (w 0x34c2d9496590e2 0x25a6018820492cf 0x1eb24b5c35f005e 0x11c4b4496d8f7a)) (q (w 0x5aa4b4c5b90872 0xd741db807b08da 0x100c0d6833110e2 0x192c35487af0fda) (w 0x5ae1f080c90d62 0x19041d1848506bd 0xcdc20f446d8b72 0xedc03d846c890b))))) (q (q (q (q (w 0x1bc40d6833102d6 0x192c35487af0fda 0x2e406483e10d62 0x81c12181e280f7) (w 0xf4469416b8406 0x10842658238807b 0x1aa43f68765035b 0x6b21dbc4030ae2)) (q (w 0x15c435487ed0806 0x25be0188202835b 0x10e2023c0470872 0x17f4201804700f6) (w 0x183435387bd0d66 0x1ee2b88765035a 0xc8c211860d09c9 0x1ec3d787ed063a))) (q (q (w 0x1ee20185710d52 0x1ca43b284ab02cd 0xc7603d85a90e56 0x62c0c082c30149) (w 0x16e402c88b704fe 0xb41d185df0b8a 0x11bc1df83310676 0x1084211811f0242)) (q (w 0x1eb4201843907c2 0x12cc47c8704805b 0x27c38240598956 0xf84236835d0292) (w 0x1cd425584030872 0xb406480b900b2 0x188c2ec86a90fda 0x1cb439886b10d66)))) (q (q (q (w 0x15c435387bd0f5a 0x1eb402c8735087e 0x1aa435387bd063a 0x16a403d872b0ae2) (w 0x16632f874c805b 0x25a42dc81c3008d 0x2584378407b8be2 0x176426584c71226)) (q (w 0x2e420e86b10c96 0x1f9c35983b70192 0x1a9c3de843907c2 0x2963b284030ae2) (w 0x48a0a4c57d0d41 0x145c1c64181899e 0xcbc3ad81810086 0x17643b087630746))) (q (q (w 0x1ec21c83e106b2 0xedc06480b90fce 0x1acc2fe86a70f7a 0x107c196828d005a) (w 0x15c435487ed014a 0x119c3b284ad0806 0x46420c856f0866 0x222402340a58b52)) (q (w 0x1ef435985fd0c66 0x70c10240478d4e 0x1224110418b8406 0x1d520e1c481078a) (w 0x1c4a02cc84300b2 0x11c3784205813e 0x1a9c3de843900b2 0x11e3f380b30b4a)))))) (q (q (q (q (q (w 0x1bf438a811b0da1 0xcbc09183a3032a 0x70c20f804700ae 0x1ec05284ad0966) (w 0x2e43f3843907c2 0x1d941db80c50192 0x17642fe87ed0f7a 0x15c435986a90d4e)) (q (w 0x11e016828d0806 0x1cbc32f85a50e69 0x14d2016c02d008e 0x16943a340478d36) (w 0x16a437f873880b3 0x12cc38381ad10e6 0x6b2016c02d0eca 0xb63b2802d0196))) (q (q (w 0x1ee16981bd0531 0x1df2052c05f0ce9 0x38442140b981c2 0x1d1c3f087428193) (w 0x32606487488237 0x70e199835b1041 0x1a82064c0c90de9 0x1bac37742218582)) (q (w 0x2e60d080b88583 0x207a161c2f9056d 0x32436f40b98172 0x2e605c82c08193) (w 0xc7629485270d41 0x18020b5c5f302d5 0xcc4248425784ae 0x32606487388647)))) (q (q (q (w 0xeca1dbc50911dd 0x5221d9c35b0c9a 0x5261ad83b30c9a 0xc1221fc4f31249) (w 0x96c12b430589e6 0x14dc28b84f084af 0x11b6168895c84b7 0x124606981b71015)) (q (w 0xa4a162c2c50d41 0x70c13d81490442 0x8861ae84030766 0x1f843a689270e25) (w 0xcbc1ae81c284f7 0xc1e18385a08387 0x131e21c802f12dd 0x1d5418384b30e31))) (q (q (w 0xc1e3b284ab0aa6 0x10e2265c2f91051 0xefc258833f0442 0x1fb4210842308de) (w 0x170424887bd0d52 0x9dc353831d0d66 0x10e2110c4030ae2 0xf1420f832f0de2)) (q (w 0x1bdc2d984b1129a 0x1d943ab8221017e 0x12443de86a90fda 0x1a9c18e86b30b82) (w 0x100c2b882770c66 0xf142424221860e 0x1bdc2d984b1129a 0x8840dc880b017e))))) (q (q (q (q (w 0x9dc248831d0c66 0x1d943ab8403060e 0x1fb435985c10d4e 0x14ba110c5710d52) (w 0xbe42cf430789b2 0xefe1af8438867f 0xdfa110c5a50441 0x1ce2237c35d0096)) (q (w 0x9ea242c7370996 0x1aa43f684210902 0x3fc25584030ae2 0x8843b2802d0966) (w 0x1d1c421875484f7 0x8843b280b30aa6 0x1424274427b84f6 0x132e18387428923))) (q (q (w 0x133e00c81c30de1 0x77c0c5c02f0315 0x77c0c584388a4f 0x75a0c5c5ed0006) (w 0x136424845298a86 0xbce27982f28923 0xbc2114c4f30451 0x13cc32742f189e6)) (q (w 0x150e27985448a5f 0x218a2a2c4f31181 0x13cc3f5457d89e6 0xc0627983008b8b) (w 0x32004c4f30011 0x13cc007400d89e6 0x50e2798142801f 0x1642270c4f309c1)))) (q (q (q (w 0x13cc12a459189e6 0xe7e279839e84ab 0x19da0a8c4f302a1 0x13cc30845df89e6) (w 0x120e27984828bdb 0xf4215dc4f30575 0x8b434c43d189e6 0x9f42f7893104ae)) (q (w 0x18cc263852712d6 0x62c31e84cf0386 0x1acc2fe86230806 0x10e400c86a70f7a) (w 0x1ef43ab82210806 0x162413d85710d4e 0x7e43b284ad0962 0x1d8c0cd85448033))) (q (q (w 0x6437487950e2a 0x7e43b284b3005a 0x1c1c47c87388033 0x18ac17686a08317) (w 0x70e31e864109ae 0xcbc1d982c50291 0xc740ee81c306be 0x2842e488b70872)) (q (w 0x1d5c20180190002 0x1a9c3de86b30c46 0x12cc2c4827b0ae2 0x7e43b284ad0962) (w 0x6ac3f082048033 0x107c050c4810b12 0x1fb425584030032 0x1d9425985710d52))))))) (q (q (q (q (q (q (w 0x6405084208033 0x1aa43f684ab0806 0x16a43b284b30ae2 0x2860cd85de8033) (w 0x169437787690e32 0x1d942598019005a 0x3dc33a414983f2 0x70e004868a81ef)) (q (w 0x640a4830d0775 0x1c2441480fe8033 0x2f425584b30192 0x15c435487ed0842) (w 0x1d9401682210806 0x131a064c5a503f2 0x3fc2d984850782 0x12ac3ab84b3129a))) (q (q (w 0x1d9419d83370192 0x640fc802d0442 0x1ef435985fd0b4a 0x1fb421080b30d4e) (w 0x107c20185710d52 0x100c2b886a90fda 0x600083be8193 0x6d44b582450bfd)) (q (w 0x131c21c827d055a 0x42d9863303be 0x12b44a6864d0c7e 0x1acc2fe86230962) (w 0x647686a70f7a 0x207fc18b0e8d 0x107c19b87570676 0x100c35487ed10e2)))) (q (q (q (w 0x1d94064801911da 0x3fc05c81aa8003 0xb411084b30916 0x12042d284db0956) (w 0x640fc87650002 0x3c33a40018b52 0x1e842a987648033 0x1b6a000c5a50002)) (q (w 0x1bba016c001005a 0x169438c40b98b4a 0x1b6417f89188193 0xbc0c040ff8dbe) (w 0x107c21c8337129e 0x17643f687bd10e2 0x15c435986a90d4e 0x12c4256875701fe))) (q (q (w 0x3fe25980010806 0x40a4c0a10e09 0x16943e887188303 0xdf207fc0ff0302) (w 0xeea0c0c3e107ba 0xbcc18940ff81fe 0x1c429084170317 0x12cc07f41ab84e2)) (q (w 0x16943c1879a81ff 0x1bba0dac02d0166 0x3fc0da85a5035a 0x6b6138886e81ff) (w 0x1b7436c80d10dae 0x6b438341b5805a 0x12cc0da88730196 0x14ec179402d805a))))) (q (q (q (q (w 0x3c00681c2836b 0x20dc07f802c8387 0x12cc0a4402d8806 0x32207fc02d0002) (w 0x3fc138881b0966 0x724488402d805a 0xb41dd40c98a32 0x3fe26f8814805b)) (q (w 0x16820a4c6290b89 0x154c01641c98612 0xad40b880ac805b 0xaec11482870596) (w 0x73428d86ae815b 0xb62d4802c82e3 0x66004800d0031 0xb2102c3030451))) (q (q (w 0x9a4114402d8992 0x99c434422184c6 0x98413380ac845b 0x18ec056c2f90626) (w 0xb43b242458afe 0x98617c8814805b 0x99e25e84c3035d 0x2024056822d0625)) (q (w 0xa0417c88d303ca 0xb4c0de8290815b 0x144c134854a837b 0x8b6177822883cb) (w 0x78213dc31305d6 0xbd411641e18492 0xad63de87cc845b 0x1e842d480ff0ec5)))) (q (q (q (w 0xb400087310b4a 0x1c0406286ec8003 0xaee1a28388805b 0x35c07c880f0ef1) (w 0x8a2162c28101ca 0x9bc36942cb90fe 0xbb625987ac85d7 0x2252177c2090535)) (q (w 0x1bb4380802d031a 0xbd625e86b6831b 0x13aa181c0370ef1 0x632184c5370a32) (w 0x8a20c6c7010916 0x92c48d88df1116 0x19d210ac2150432 0x22b2186c06500ba))) (q (q (w 0x85219dc2290506 0x9c4a14215839a 0x8a2013c4ed09d6 0xa741518283038a) (w 0xd7e2448894868b 0x1d9a162c2c51085 0x2b616285a7015a 0x1e94162c91f087d)) (q (w 0x421980ad0767 0x2b644780010ea6 0xcaa1dfc66710e1 0x854184806500ba) (w 0xf060e6869d0a32 0x1d9a1eec4ab0b35 0xd0c27840ff81fe 0x6ac3c243e18a72)))))) (q (q (q (q (q (w 0x1ef433e84d307e6 0x1c5c36984b30f5a 0x20240bb819b034a 0x1b4c04984168357) (w 0x144c1cc85430a9e 0xcc443886650c92 0x440484030f32 0x2cc3c1409384e2)) (q (w 0x146410c8043112e 0xe663768271039a 0xbcc33581c511b1 0x66438b83130966) (w 0x105c17944399012 0x225c0218417902a 0x1e142908439005a 0x6ac37683990126))) (q (q (w 0x1d9c404827102ee 0x100c2c485a70912 0xf743d640938002 0x100c43886610f7a) (w 0xbd626182f48357 0xcec12682630a9d 0xcee290891f0936 0x24a41d180870b71)) (q (w 0x134c0a083df066e 0x19f40b4816d083e 0x1ef417285eb0fda 0x1eb438b86730cda) (w 0x33c42684ab05ea 0x24fc3ab8403017a 0x2f60c9857f1072 0x20e405e85530cd5)))) (q (q (q (w 0xcec38087990afe 0x1e640d58785017b 0x1e942bf88390782 0x2b600080ad0126) (w 0x1adc1ab83eb1099 0x126c29087ff049a 0x6ac0c687850283 0x2b4233865f0f32)) (q (w 0x106449f857f1072 0x24c3d284030866 0x24c3d280ff0002 0x1d12049c88f0002) (w 0x24e0008093111e 0x1eb2056c0fd01ed 0xf144a688d70c86 0x2fc06986f70b66))) (q (q (w 0xb9449940f7890e 0x92411140fd8966 0x5a62d387a481ff 0x5b600087670002) (w 0x1b4c42d83f30fdd 0x5dc0d081a50e02 0x88e3668700831b 0x1c5c259818d0635)) (q (w 0x1bb420184891036 0x88a0c6c2710002 0x88e37689450342 0x1c0415781a1057d) (w 0x19ac33980d10c46 0x88c3a982770f5a 0x122440d87170966 0x1e14038884503b6))))) (q (q (q (q (w 0x43768271031a 0x5b400087a50126 0x1b4c029811c831b 0x176423f8177033a) (w 0x100c06584210cd2 0x14e00080930912 0x1edc44b837b09a5 0x14c38b84b3030a)) (q (w 0x19843f687bd0cfe 0x420184890842 0x245a029c0930196 0x19a42ec847f02ee) (w 0x122420180cb0842 0x10c045411d8f4a 0x1edc44b84d306b2 0x47438b84b3030a))) (q (q (w 0x19843f687bd0cfe 0x148423384890842 0x10cc20c80530f0a 0x5b400087a50806) (w 0x24c0c680cb0232 0x22e0c1811e80a7 0x252a029c88f00a5 0x24bc081411d8966)) (q (w 0x2443d6416d8966 0x3e403283008123 0x12ac426805281f3 0x108c4b686608307) (w 0x4ca0c6c4030662 0x2cc219841901f2 0xbc1be40f98002 0x21c41f980f70706)))) (q (q (q (w 0xc0207bc4030662 0x3dc099c78500e2 0x19b433787ed0c92 0x67c36987770f5a) (w 0x24c068870101f2 0x63409940f78002 0x1ab207bc0f70002 0x9dc04880f985be)) (q (w 0x24c00080f70ea6 0x60c00086ed00a6 0x166c3e382f481ef 0x201417a41338afe) (w 0x636240866a8307 0x3dc3cc865f00a5 0x8842a540f78002 0x67628c8537099a))) (q (q (w 0x1d4c0298183124d 0xdec02041838002 0x5421a84d307b6 0x49403d81570956) (w 0x178c3de867f124e 0x19843f685d90b82 0xb5442d848b0cd2 0x14c20181830e02)) (q (w 0x1d4c0cb80930196 0x1c5a00ac0f70002 0x3dc0658015023a 0x1e6200ac0010126) (w 0x400a8041833a 0x17043dc401580a6 0x1eb4048830f0ce6 0x1ee13b80cb0f92)))))))) (q (q (q (q (q (q (q (w 0x20ac30282d30f71 0x17441e282e105c6 0x1d4425887c5112a 0x100c00a807b032e) (w 0x3dc06580010eee 0x10cc12240158126 0x63c44a407b8232 0x6b438b411d8916)) (q (w 0xbac18b41578966 0x2440bb819505be 0x47438081570f92 0x1d9c03d875304ee) (w 0x100c07b80cb002a 0x5602980930002 0x47a029c1b11109 0xcc4416407b8b9e))) (q (q (w 0x14c435140918372 0x24e240841d0b2e 0x166a07bc3f311c9 0x24fc3ee84a708ea) (w 0x55e0ca887a823b 0x20ba0c1c1951279 0xcc4048819d8ab6 0x20d434a40918372)) (q (w 0x220c26e8422833f 0x19cc33685c10fda 0x6b606584030f5a 0x88e356853f0609) (w 0xd4a122c6150241 0x13ac01482af879a 0x136429b850909d2 0xb8e0a1884685c3)))) (q (q (q (w 0xbae274852909d9 0x50c356821d0a95 0xd2c0ea84ec843b 0x120c1fb8550861f) (w 0x13a42c081510686 0xacc266856109d6 0x140c39343378a6e 0xabc274433b8e86)) (q (w 0x13641848537039e 0x44633e8110855f 0x1e62184c4df0625 0x144410e43538cbe) (w 0xd5e40e866a843b 0xcda1ccc7250da5 0x3432943378a2e 0xafa1e0c00f0012))) (q (q (w 0x185414c42bf82ee 0x2462828090879b 0x152a1efc4cd02a1 0x1364275891d046e) (w 0x7e428187610a6e 0xd9427d441d89fe 0x140415787608847 0x107439584ff06f2)) (q (w 0x24cc1808748855f 0x166c35684ab05be 0x1b7c038857f0e72 0xabc3ad841d0e56) (w 0x106446287670002 0xacc3b042af873e 0x10fc29f81e48603 0x166c25581ad0e92))))) (q (q (q (q (w 0x15fc20e872b0e72 0xe7c46287670002 0xe7c2bf8301055e 0xdb40f784fa835b) (w 0xd1407280d70cae 0x1cac36f807103d2 0x153c10488d883cb 0x20140d783f70846)) (q (w 0x7a606286f50936 0x6bc1fc853d0aa1 0x16042c182210ede 0x16540f4818c8413) (w 0x13fc395820903ca 0x8242cd84ab0002 0x140c280872b0eb6 0xe7c3b3800109fe))) (q (q (w 0x15220c6c1ad118a 0xacc2c081af07ee 0x136427483430a6e 0x14dc27f85070eb6) (w 0x1cac0e687f883cb 0x6343b0853703ca 0xe7c3b3800109fe 0x1d4a0c6c1ad118a)) (q (w 0x14fc38b843f01fa 0x15d43a287ff0266 0x15d43c240fd831a 0x14443c240fd81fa) (w 0x3f607e81338a1e 0x199c46b846f1215 0xcc428284030c96 0x76c30d837c835b)))) (q (q (q (w 0x8429a868d07e2 0x131c37b85b70d36 0x198433287bd0c92 0x34c2c4809310e2) (w 0x17ec2018091017e 0x6f428284e709aa 0x217c2ad8291059a 0x6b430c83310d22)) (q (w 0x6340dc879d0eee 0x23143a2873306a6 0x1424367409181fa 0x51623881448127) (w 0xa420d6c08107ad 0xf5404141e58366 0x7a628b83e08107 0x255a104c5110845))) (q (q (w 0x14443b8422188a6 0xc0619085ac855f 0x4821a2c4090d8d 0xb143a9435380ae) (w 0x15fc1ee835687ab 0x1dbc12581f686af 0x1400485110412 0x92e29280908413)) (q (w 0xf5e16582f50391 0xa843c2820903b1 0x1c5c0b682750356 0x201441c849b07ae) (w 0x15fc1ab80b3123e 0x2440c687530f32 0x472048c8c50496 0x197c048857f0832)))))) (q (q (q (q (q (w 0xc9208ec88f0123 0x1af410a834b00c2 0x119c0a0416d82e2 0x2f449f8419005a) (w 0x63421988430ea6 0x1e7400a84ff02da 0x24407e811d0f0a 0x10205ec3570166)) (q (w 0x2442bf88390356 0x632020c0bd023a 0xcaa020c0410b52 0x246006800f0012) (w 0x1b4a045c7cb0115 0x1ebc0cf40bd80a2 0x1f2c08f40fd9056 0x1ec408f411d8816))) (q (q (w 0x3f607e85b48283 0xd4444e80250861 0x1f4076815e82db 0x1364286884880fb) (w 0xb3c16c85fe82e3 0x67e06e8778831b 0xd34006800f0649 0xd743d941ab86a2)) (q (w 0xc0b540498092 0x6e40d981c082d7 0x13120e0c75704ee 0x70a0ecc3a50752) (w 0x352104c497093a 0x3563ab84b70b9a 0x14ba10ac40b086d 0x3342db424b845a)))) (q (q (q (w 0x25620c6c18d0176 0x1dbc483434b84ee 0xb7c2bf831104a6 0xd5e10e87670d5a) (w 0xea616a87a70b29 0xaa43df862f06ae 0xb143b3875304ee 0x1ab4099821d05be)) (q (w 0x1ff210ec57f0f0a 0x14dc1a3851711ce 0xf5e06681be86af 0x22c2e8882b0fb1) (w 0x1cca045c0c302f2 0x1e642a781b90a26 0x1adc1db829107ce 0xc4404b835904a6))) (q (q (w 0x16f431783790876 0x18843df821d1056 0xea413b87cf0c3e 0x62425586ad05be) (w 0x15fc2cd82f50e2e 0xe7c3b383d50c4e 0x47c30a870e812f 0xc1648f8304843b)) (q (w 0x134c36f83ed11fd 0x1bd4240817f02f2 0x140435c85950eb6 0x10741db872b0ec2) (w 0x10ec2b8835909fe 0x175c2de86830d4e 0xa343e786210f7e 0x1c2c25586ad05be))))) (q (q (q (q (w 0x166c1cf862704ce 0xc143a441798afe 0x16a4356839f02f2 0x25543104097812e) (w 0x3e429541798f9e 0x3e40bc43058a02 0x1d2418287f30dbe 0x12843b086f5087e)) (q (w 0x1ffc2ca82b30a7e 0x3e62bf80410e16 0x3e40bcc2671099 0xe7c04b85a90c4e) (w 0x9dc433810281f3 0x5ec1ae825c8207 0x28c06681bd12b2 0x1d6441585e90fb6))) (q (q (w 0x22c0be813d027e 0x221c380861f0c42 0x9dc17281030f9e 0xacc3a984a10f32) (w 0x12cc0c482c50b2a 0x1e743bb80410e2e 0x22e2bf87670752 0x28e31382f51099)) (q (w 0x25c1cf80f90116 0x188c3de892a8117 0x140c2b886b30d4e 0x153c2b482ee812f) (w 0x1cac28984f509f6 0xb7c1f583e7012e 0x1d840d786ad0b36 0x15fc3ee82b3092e)))) (q (q (q (w 0x1c2c39c84b30c4e 0x33421f8748819b 0x16a4045839f123e 0xe7c3138178819b) (w 0x22a2066c5a9019a 0xc2a07cc7bf0f7a 0x15a414184fd049e 0x20343a886ec8207)) (q (w 0xfac081829d0166 0x173c48486ad0b36 0x15fc38b804101f2 0x1d9c3a282c50ea6) (w 0x22e066808b073e 0x22e04580cd0145 0x22a051c0070af1 0xad42e7408b918a))) (q (q (w 0x3e61e68124819b 0xe0203dc8c900f5 0x15ec42c41038c3a 0x5f626181c882f3) (w 0x14140dd833509c9 0x6ee17f88028313 0xd4a046c08d02b9 0xe7c3ae41bd9132)) (q (w 0x976020808b0b52 0x974133c8c50f15 0x238a045c0410116 0x13ec3df87bd06b2) (w 0x8c409181db0b9e 0xad6467857484bb 0x5f6401817d0409 0x10d2102c5110edd))))))) (q (q (q (q (q (q (w 0xe42172c31f0642 0x1e7a036c45d00da 0x10a2177c90d08ba 0x1ff2182c34708ba) (w 0x3a4217430b88ba 0xc7e02688608623 0x16e2036c34700d9 0xe2a190c0c7016e)) (q (w 0x241219ac51b068e 0xe41c343a981ce 0xfe400443cd8722 0x6344ac43d587ee) (w 0x89c11443dd90ae 0x16142c380eb09ea 0xbe40a1859d0ac2 0x1a4c2ae882e81d7))) (q (q (w 0xf860dc85050662 0xc920b1c163023d 0x212c21044098ba6 0x108e0ee8962883b) (w 0xea621883a90851 0x2dc06384230555 0xfc0fb443584ee 0x163a21cc4f709ea)) (q (w 0x1043a0443f90ba 0x90c10344678e7e 0x90e0dc8057114e 0x6a60d480410f11) (w 0x47a237c36f09e9 0xc1a00bc123002e 0x79201fc3b7007e 0x238444e41e585b6)))) (q (q (q (w 0x15ac222447183aa 0x120e2d4865688ff 0xac62b282b10b39 0x12161f0855912b5) (w 0x121e25f84bb0385 0x2234204421f843e 0xda438d8457070e 0x12b604587408813)) (q (w 0x24a258c5150f1d 0x213c1aa40938a6e 0x130e0598084896f 0x1212263c0bf12cd) (w 0x115429144858196 0x133602b895288ab 0x1e92267c185122d 0x39c21644d78116))) (q (q (w 0xa0401e88e889b7 0x137605b8002807b 0x1fb43d787e9083d 0x117c25b893889bf) (w 0x13961b788ee896f 0x6f2275c51510c9 0xfa404a41bd84ee 0xf541c84095813a)) (q (w 0xfa617485f4813b 0x6aa1d0c3a11015 0x1894224847507d6 0x182445344f3881a) (w 0x1264004450180ae 0xb7414c450f893e 0x10442f245238186 0x149e16884228a4b))))) (q (q (q (q (w 0xff41b6805b0715 0xd261a484da80b7 0xc9a26dc4990855 0x70a294c0250152) (w 0x14be23a83e7078e 0x20943a0808b0e8d 0x14fe02b871e8a63 0x128e25184871099)) (q (w 0x1bcc29f86390db9 0x183c251873d10fa 0x119c39f857f0b2a 0x1c9c45f87470a62) (w 0x140794467911e 0x14c60d185c68947 0x9cc2a2c1a50635 0x134c32388e48a93))) (q (q (w 0x15d646287448aa7 0x3aa13ec27d0845 0x15d4000857989fe 0xbf42c2859c8af7) (w 0x97c0fb81c30b03 0x132c0a1803f0ee2 0x141c39e84d90af6 0x427f85030676)) (q (w 0x87a0e1c1f90aea 0x7e410fc14304be 0x46a12fc1c30e82 0x1b2407b83310b4a) (w 0x15d428383c707f6 0x1d0c29c854c8237 0x3dc2a486c88677 0x192c08d833b0662)))) (q (q (q (w 0x141c2b881430d62 0x46e12f873d0aea 0x121c12fc84d00b1 0x70c3a085750236) (w 0x4240bb831a8237 0x87c39e850700ae 0x7e408d86dd0286 0x4260e187410aea)) (q (w 0x15b208dc3f90cb1 0x29c054844708f2 0x13cc057856c8153 0x2a4215842d08ee) (w 0x1242054c4d9081a 0x70e0d580af8a72 0x97a054c0070151 0xfc11d421f8a5e))) (q (q (w 0x23c3dd425f876e 0x14ec248433b87ca 0x132e033865c88f3 0x1392279c2731241) (w 0x9c42a644e58a12 0x16a439c81090e4e 0x87c25684870a7a 0x4262c484670e8a)) (q (w 0x4242d485570e71 0x1d143ee82090e7e 0xd82084c58908ce 0xbe1be8383005e) (w 0x16621984ad00b1 0x1122084c0b10211 0x42c15c420986ea 0xd9c19a410b8512)))))) (q (q (q (q (q (w 0x39c478421f80c2 0x8ce11984e68513 0x10aa15cc00b0945 0x31c26e43358dce) (w 0x8ec1f585a288cf 0x2ae05588428477 0xb1c42180a70f51 0xa0426c80ab0ada)) (q (w 0x7c43658228814f 0x136427b80a709b2 0xc3c01382a0814f 0x13d40fa832703aa) (w 0x29c14084d909ee 0x13b444e83248157 0x13d40fa832703aa 0x2ac05384d909ee))) (q (q (w 0xaf438b40a78a12 0x7c6428822c8157 0x1e420d5c1ab09d1 0x13f2116c78b0082) (w 0xae20fac1f506e6 0x103c21684290932 0xaf61a384788543 0xb1e18f89130b65)) (q (w 0x14dc24887210125 0x73401387828127 0x10aa18fc51309b2 0x7841554373893e) (w 0x3c423841e18552 0x46e28b811a8857 0xcea02dc51100b5 0x158427e433b897e)))) (q (q (q (w 0x11e607484b688e3 0x181a243c33109bd 0x32c3a342e585ca 0xd0c05744a38dde) (w 0x1e6c2818734815f 0x1e1c2838734895b 0xca449d8684896f 0xa9c10044dd864e)) (q (w 0xa9e16e87d68403 0xaca26fc0e50545 0x23da276c5370c6e 0x2bc00c452f81ba) (w 0x94421c453d8b0a 0x13fc25684d9060e 0x14142c9425183f2 0x10962ac84248873))) (q (q (w 0xf84334855b1125 0x121606581b9090a 0xb2a0cec19d1059 0x1c640e4886f04d6) (w 0x12da0e4c4ab0966 0x9cc128809b07fa 0x55c36a88430346 0x48c02184170e6a)) (q (w 0x7243d686730bb2 0x2cc06284a30e06 0x26e000811909fe 0x100c3e484c91129) (w 0x26e3d283bb0136 0x1da40ca87250da9 0x26c0c28719032e 0x31613883ba8137))))) (q (q (q (q (w 0x72607280d70ce9 0x1daa128c3bb0f49 0x94413886e1036a 0x1c44208542836b) (w 0x13fc0da873b04e2 0x26c37787a50002 0x160400c409b84a2 0xeec07583ab03ee)) (q (w 0x136401f83070ee2 0x26c25684b7036b 0x63d2800109fe 0x55c36a409b918a) (w 0x2cc07085ae8597 0x19e03380a4882f 0x29614e8137050a 0x13262c284bd0b3d))) (q (q (w 0x1e34105888f04a1 0x1eac2a9420b8136 0x120402f8787096e 0x236c3ef8675065a) (w 0xa742b582850512 0x66c36a87190966 0x4d409b8177034a 0x94639a809b0f1a)) (q (w 0x1aac01f88ed0f35 0x3da2adc4d30d02 0x1204188832d0c06 0x26c3c6856b0ab6) (w 0x19d414e87190966 0x1b543d58177096e 0x11743c38735034a 0x66c04d878d04a2)))) (q (q (q (w 0xac04184ee8623 0xae1a881d509b2 0x1ef410382e504ad 0x1acc35382e70bfa) (w 0x92c3aa88ed012e 0x1c643d081b103a2 0x1e6c151801300aa 0x1b5409884b70056)) (q (w 0x11743c38735034a 0x26c3c6820b04a2 0x4e0cd87190966 0x1e3400988130621) (w 0x4e48a820b0136 0x4c015c8790f49 0x25a009c09b0f1a 0xcf43cd847511e6))) (q (q (w 0x15ac3aa83470fbe 0x243442182ef0aca 0x1c64259802b0e6a 0x82c009812b0336) (w 0x134a041c09b0f1a 0x192433e88e50d3e 0x154a098c66f0f7a 0x236c3ef832d0902)) (q (w 0x1eac09884370802 0xac0418787096e 0x66c36a87190966 0x1e340bb812b034a) (w 0x4c10587350136 0x15ac4664083922a 0x63440541318512 0xe141db418d90a6)))))))))) (q (q (q (w 0x19d40eb80df11fa 0x16c15e817100c6 0x18e25b84ad068e 0x19d423b82850e19) (w 0x136418784af0d7e 0x1c62103c40f068e 0x30c0a084b30292 0x11dc23a8703031e)) (q (w 0x75c01289470932 0x6420782070e8e 0x113c1ac83650f26 0x16c03183910716) (w 0x5c41a382bd015e 0x12dc1fe84ad09fe 0x18e0fe879280b7 0x1bbc02d878d0002))) (w 0x12b426c84b70ade 0x3 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,76168525426357270691651689),(1,1769950938648330244),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,1026920226614485017),(9,5111645119685034514467002214482007),(10,9150346227178059522133),(11,153933775577093),(12,1135026966690889852),(16,14905446628855839596585),(19,70126147164364328548991125),(21,1135024214354395256),(22,9150287705672744869909),(23,812187197062818173496804843588),(26,999917878961578119),(30,106115154485383),(31,1876103),(32,16979255381),(35,1837536825003573292),(36,3468379739159299039239),(41,11363937490076401287193),(44,98964167385140),(49,1135031364401201238),(51,9298064320797154025596),(54,70126147105815334436937873),(61,28412966742131483441569812),(62,8117526747124300128389),(65,623980117149052064754138316887),(66,68916741670855888258367620),(69,2072663),(70,4462669912998029629435390536597644),(71,1818835),(72,124809201172684),(73,1139536614638911688),(74,7637744768020833730696),(75,36573732709031619754123305),(77,138546787311701),(78,70125741290952663082532997),(79,14899749023),(80,12953313433),(81,1067478469435760787),(82,623987069210497201811093618812),(83,15369429173),(84,8449595192839054729363),(85,74960153126169989732040734),(86,9297875169613139968124),(87,15369609417),(88,16980304079),(92,138548666638360),(94,9150233644879728287753),(96,14942159953224739758086),(98,138550344753273),(100,125907236135081),(102,154487692648499),(106,25388475337673277540712452),(117,15570837687),(123,12101532526851450544145),(124,18135842811238431282331656),(126,42041297754332823351920070234126581768),(127,32038895686789422534418462),(128,118211795476633),(129,31435023117833409923325960),(132,139102650794036),(133,118209782268051),(135,127558517186761),(136,1855597951750733856),(139,7896021713497137275014),(141,125907840344240),(142,3468379716618840866835),(152,65289853387404879456182405),(153,15637348424),(161,1581233),(162,10404391531424638009371),(165,8117409653534122811540),(166,9224371956933029240979),(168,12953534641),(169,13490503846),(171,153934379556881),(173,117110270763165),(177,10330604557878645956628),(179,14899749047),(180,138555109081153),(181,49183545378065074268195099051959566340),(182,70126147164368727669645445),(184,125908377215140),(188,4464580474287509905446),(189,47522051017481406482645614444041871364),(190,13892944031),(192,12101532538946816909380),(193,1261030437329993745),(195,86871888756769),(196,13134536697924534214661),(197,12953452716),(198,6247244621162348395399592877989894),(200,7969952816526467080339),(206,257522056684620191652699734036),(207,74961259836229473207877752),(212,9335034403677772824780),(213,71335183677961896652873934),(214,71334740861516989099909265),(215,981897982156210240),(218,76170886956406666100179065),(221,13893116063),(222,22064925588528413144195092),(223,11363649242107861958661),(224,51509734915701146394773334972493348868),(225,1031444175731146957),(228,9297974248804807917692),(236,122609909473438),(240,11438305414230294462470),(241,1324087980348203014),(242,11363757328498919055401),(244,125907840344228),(245,15369691337),(248,1031430430359216309),(250,124258706972807),(253,1135029716073283614),(254,15168364745),(255,10921215611965601529864),(256,6288279869069375453580677416796196),(258,13893181616),(259,41875387953295631724554653351168491644),(260,972895731106103431),(266,188022797295635),(270,2213857015963857395732),(271,69218862422775455957721223),(272,968391028141875336),(273,16980484279),(275,1044954973673488557),(276,12483674284),(278,1139547059529613432),(279,126035128849273411609174061),(280,2287643984012358393864),(281,107598382910851808959635501),(284,544992731664162836),(285,9224335917139552092294),(289,732891939054826197901163962393),(290,169876224376840),(291,990910129817288852),(293,106115154411670),(294,1117012568382709880),(298,14899749036),(300,7046903955029422710792),(301,1139536613296603300),(302,70120907550370733209362440),(303,125908444365000),(304,12953510057),(306,12953567407),(307,14228062292),(317,106115154444460),(318,2150098842696874520912291057254404),(327,102762089250996398223433765),(331,128150748948012475185659933),(336,66196658576715274691739783),(339,11363757328498918924313),(343,15168299209),(344,12282388647),(345,16980590821),(346,136903425425480),(348,810733705035423879),(349,65289669028073076425818245),(350,125908377215149),(351,106114683756577),(352,106113073643544),(353,106115154460822),(354,2072759),(355,983009018435119845220649476114),(357,10331311667556605304857),(368,139103590580424),(369,12953297049),(370,14648255077280830267396),(373,626467786025566774630070681732),(374,188022327517215),(376,106115691282591),(377,12953575596),(378,1117015316825890936),(381,8006751685094735937600),(384,32039670540121858879045636),(385,9150337241971252297848),(386,8449599694789079015577),(387,1876134),(388,16980123824),(389,8449568167941815607444),(390,9297920205609078169724),(391,8560320698774204096645),(394,106115624067225),(398,227056332455986),(399,1031440876323643561),(400,15089733919008555704326),(401,626434233611070915574023757865),(402,108311694327940),(403,109411205955716),(404,116008275722372),(405,124804368744580),(410,66498779337617298539855896),(411,139103590490305),(412,1022438075987951764),(413,118761685917903),(414,76170370389032406965518484),(415,137453853221047),(416,9150553451591300604024),(418,188022595969055),(420,7969952822025367265413),(421,11363649245956488470569),(425,1261048030589820948),(426,1026932878649892996),(427,9335083944373252595860),(431,4612068869477838823444),(432,1468220762757849094),(433,972895731106570441),(441,7969952822025635733652),(443,968391031027835033),(455,70125630574459423940616337),(458,1135025316550377502),(459,108314043252870),(460,1116998821131255824),(462,4464580462741094080529),(463,2072769),(464,4464580470439084851220),(465,15053020595190753755202),(467,112709740839044),(468,4706086071084070274140598082797721),(469,13758963905),(470,113809252466820),(472,120406322233476),(473,136351723782264),(475,1876166),(476,574473094970082794893888102536),(477,16913006713),(478,15827729787694776311822),(479,15827761329388399509577),(480,981897982156275784),(482,15053020596840490975298),(486,8560262142083443753095),(488,137453853139116),(490,119860794826885),(491,11363649242107862032389),(494,51177428023221085351112044226535464966),(495,139103590424753),(496,30528992889953937791459348),(500,1338795030910166140779632896557060),(506,999917329072046230),(514,1531274456948449348),(516,70125630583470471687495833),(521,120411020517574),(523,841875395719104795917194797138),(526,102770058275970783923052564),(529,2150098843603716459575852614696964),(530,15827752322189144653844),(533,1044961021927006341),(538,51509734935509093791522633484526100501),(540,89464237222577361335427080),(543,114856512945342234911014972),(554,136903627710633),(560,16711753881),(561,1004424227301474462),(563,14499438108649850052614),(566,1387177408666705956),(567,127558517186767),(568,16845947046),(569,9335169515514481582200),(572,616563056195096252048049643652),(575,999917878962077875),(577,864771401797632121),(578,3726625148993387438105),(579,126034354072506568654004260),(584,15839568068),(586,4464580480333884162073),(589,16980336797),(593,9297969744653746610197),(598,9298185926231953711209),(599,959376134184804486),(600,75264081897717705106325636),(602,12953510033),(603,9298059825442387337321),(604,169876694179860),(608,8412688192242479177875),(609,68916741670855888258236437),(611,14647097636781151133702),(612,14698397855),(613,950370032562618505),(614,10330559527381406916633),(615,1261054628464943129),(616,9298285031266909650974),(619,136347764326487),(621,8080646798916378140820),(622,65289927048272686871511094),(623,99516809420933),(624,139104999653550),(625,119996218156275477900427289),(626,15369691343),(629,136904567349461),(630,139103590449316),(633,106115624050833),(636,1044959372793684103),(640,30528070408617471045271577),(645,16711983320),(647,995412629462950021),(654,16711852233),(657,11363757328497979400217),(658,972894630655205523),(659,170158797070203461017491916287379673071620),(660,896314743211597958),(661,544992733677674549),(662,107598124516805045628854313),(663,990910679572783251),(664,12953297041),(665,257519336601526065335468851208),(666,1639378441399271468),(670,9298289542563991462012),(671,3136275292689568866329),(673,1135034664748449964),(674,106114684493969),(676,12953264273),(683,16980361409),(687,76170185763930494244798588),(697,16845807764),(698,12080578612),(700,12953509993),(702,1135034664748712140),(712,564566552341255224669725327508),(728,15237379927543069704211),(729,1787965337157812228),(731,1823994134176776196),(732,1842008532686258180),(733,154485075099686),(734,3514711),(735,3514653),(736,3547445),(737,1873549128207302688),(741,36573732709031619284246566),(747,3514649),(748,3547417),(750,3318043),(751,1581216),(752,262470492037476332793191841836),(757,3547423),(758,869291496649777305),(764,3481897),(766,3547433),(767,1819512527466643500),(768,1783483730447679532),(773,12148162693),(778,2531609),(785,3547447),(790,1026900988382969956),(792,11400380605617169367072),(794,15168250054),(796,16711868569),(797,12953510048),(804,3481929),(805,3514697),(808,14610298737421724516418),(810,954843394345042004),(811,864771401797632064),(813,16980345005),(815,2072805),(817,3468379744108645072934),(819,3514709),(821,423388948346871828),(824,12147990675),(826,1134987379439861884),(828,972865490711117959),(829,963850593599782998),(833,3514721),(836,684627416702812184),(838,89464348029142593159110694),(839,3481957),(842,881506399244266231986032812052),(844,32038895664264827462058000),(849,107598382910851808959569961),(850,126034354072493372836585513),(854,2072766),(858,8449581680390435315848),(859,1117012568181407864),(860,139104999874717),(861,3416445),(866,999917878961823879),(869,1044961022799421613),(870,3468402264857574285341),(883,977398225181523992),(891,15089819494550180372486),(892,972895731307823254),(893,106115624263846),(895,12953313437),(902,137454323122354),(903,1387141674270367764),(904,990910679573217413),(910,8449599694788474871961),(913,1031441426146336915),(914,12953313425),(925,9298185943824139755625),(933,279256165937225748),(935,1468218013576126470),(939,67),(950,8117540287063193264261),(951,127557242003632),(952,127558517121225),(953,16778797231),(954,990910129817165977),(956,1116972980930379896),(960,977365239832690760),(971,106114214764697),(977,15571107975),(980,104465887043734),(981,1135017066924834897),(982,188022797295701),(983,3416421),(985,3468379737510031597576),(986,391851652568784904),(987,188022327394335),(990,3383639),(991,3383607),(992,2547993),(993,2287643992258695602196),(994,3136225745947647541273),(996,3468379745756368805908),(999,170428463505461),(1001,1531292598621872148),(1002,7969952822025367494789),(1005,977347095474798616),(1006,2072796),(1007,8117540287063797440665),(1008,16980418780),(1009,7933005268139210096788),(1010,999919528296767638),(1014,3416405),(1016,1139538264443338948),(1018,8707894651363880632489),(1019,1878030185027371028),(1021,28413151344703301518360596),(1022,8449581680390569533588),(1024,8191327264457543041159),(1026,16980222109),(1027,7969952819276588228756),(1030,9150274193224595308596),(1032,15167184935),(1033,14295670931),(1034,12953567401),(1035,968384434159108228),(1036,106114684551327),(1037,106114684543129),(1038,2072669),(1041,972895731106570390),(1043,1139528917520195737),(1045,3416373),(1048,238048428613685),(1049,1031423832416747653),(1050,16980344941),(1053,7969862734086948462728),(1054,85838345148890670566637580),(1055,127555161399461),(1059,106114684526745),(1060,8560320698775009566884),(1062,2072798),(1066,9298185943824139460677),(1067,11363649242107862130708),(1071,107598124629397786098835497),(1074,136904768676053),(1077,127557241987248),(1078,990878240020201493),(1080,12544240884268099321929),(1082,1531274456545517588),(1083,36573843380487762640928788),(1084,16711852185),(1088,118761685926095),(1090,11363577184513824161817),(1094,972895731106242695),(1095,2039977),(1096,27808430103891370167140360),(1098,3394583760613008416788),(1101,8560262141533687939208),(1103,8449599696438547423365),(1104,1261048030589878297),(1105,137453853139103),(1106,10330415389651463372805),(1107,89464237222577360865640456),(1109,89464237222577360865640473),(1110,99517748977817),(1111,136904768675993),(1112,14899699871),(1113,972895731307806868),(1114,206716306792489),(1116,15570935984),(1117,1026918033095172228),(1118,12544348967910376710164),(1119,2040037),(1121,6896633338210592205112012689809490),(1122,249),(1123,8560262138234817020039),(1124,1860038328989442086),(1125,9150409318807683252344),(1128,9150589481488167305336),(1129,106115154460838),(1130,12147826821),(1133,7969952822025031950489),(1134,13289111718),(1135,15235195044),(1136,124806717800596),(1141,12752109740),(1142,206716307021865),(1146,27808430076882417256439828),(1149,139102650900639),(1152,127557778874534),(1153,62871706577752443885592712),(1154,70126147096801536703266948),(1156,1139547059462455416),(1158,117110136520857),(1159,1396146124410396679),(1161,1261030437799796743),(1162,138551418421372),(1163,1261054628464951321),(1167,2072749),(1169,981897982155882520),(1174,1860038328989499447),(1177,3468379745758382317621),(1178,11363649243207575085076),(1179,188029843783767),(1183,2072781),(1184,116010624778388),(1187,8449599694789079015572),(1188,8744747577974843482260),(1192,968374537145335961),(1196,11363649245956354228265),(1199,2150098845719447346883892655210500),(1202,881516070503235680685217357860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755663,get4 s2755663 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755663 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e3202dc369071d 0x16c3c9809b00da 0x12b427f83fd0002 0x943fe4001896e) (w 0xdb400c8675081e 0x19c1c8838d07ee 0xd1c0b8845d0e46 0x228c145405b815e)) (q (w 0x1c6400384bd1162 0x103c3da81d70e1a 0x14f400c8359040e 0x13643b8803f076e) (w 0x14405782bd02e2 0x16c37780010daa 0x12dc39a809b0f1a 0x136403184ff095a))) (q (q (w 0x19d2000c4ad096e 0x2432003c10501f6 0x147428584790ad6 0x1da4456808280b7) (w 0x45c02d87a50b52 0x4c400380ad0f26 0x3a409a86790276 0x18e1ea838880b7)) (q (w 0x3a409b881300cd 0x1cc23a803480cf 0xddc206801f067a 0x68400987930eea) (w 0x3a409b805b034a 0x7e1dd802a8027 0x4da009c0670026 0x4c0748191061a)))) (q (q (q (w 0x4141cb401380ce 0x20ec041879306ee 0x4c09480e9003e 0x16a43d2401380b6) (w 0x245200fc01308be 0x7c3b480830342 0x4c229879301d2 0x4c18f873a8027)) (q (w 0x73429083b8803f 0x35c33a836b00e2 0x1e3404d879308ae 0x43a015c0e50026) (w 0x1c0e588e10a42 0x1e3404d87930fc6 0x31410c405b8026 0x11543d280710a42))) (q (q (w 0x4c3c6809b0f26 0xeea015c05b0056 0xbcc40a405b922a 0x714036c3bb00cf) (w 0x121c2e140738546 0x73412a879b0956 0x22ba041c1b1038a 0x1cc3d280ad8a3e)) (q (w 0x4c3c6809b0f26 0x26c056879280e7 0x1fea056c0130f1a 0x146436288550956) (w 0x1eac0418219041e 0x122c1dd81a504e2 0x1c0c059809b0f26 0x35c33a830d01c2))))) (q (q (q (q (w 0x7c039812f01ca 0x1e1c0bb80ad0f4a 0x7e009878d0056 0x4e422c805b0f49) (w 0x35c003830d003e 0x26c3c9807301ca 0x19d200fc0130f1a 0x18e43d2402b803a)) (q (w 0x26c3c9805b00e7 0x250202dc0130f1a 0x111c01a84150056 0x26c03987928057) (w 0xeec01ac0130f1a 0x134c05287aa80e7 0x5dc09b802b0956 0x684381848b034a))) (q (q (w 0x1ac4341809b0f26 0x1cc00f80010ae2 0xd4009878d00b6 0xdac3d584d28057) (w 0x100422384490956 0x6940bb81c9082e 0x1e4c0d087030916 0x1a0c35487ed0136)) (q (w 0x7c00085710d62 0x4c3c6805b00e6 0x1eaa015c02b006a 0x134c00c83ed0576) (w 0x12ac22184bb097e 0xd6423f88328107 0x15407b838110aa 0x26c3c987870f56)))) (q (q (q (w 0x1b5400f80010e6a 0x1e3402d8073034a 0xa72052c0350026 0x20c052836908fe) (w 0x15c4358864b0d06 0xac00381270252 0x40bb809b0f26 0x122c01a81a5003e)) (q (w 0x4c3c681a10e06 0xa72015c05b00e6 0xd64255844d0ad6 0x192c341838109a6) (w 0x1eac02a85710d62 0x115c097812b0f0e 0x1cd404d87930056 0x1b5400f800102ee))) (q (q (w 0x1c0c2458035034a 0x1cc009878d0342 0x15640c4401380b6 0xae1a78430803f) (w 0x129201ac56f0ae9 0x212202dc3a5075e 0x762b38905003a 0x1d12039c50901d5)) (q (w 0x1d1a02cc03500b2 0xd43a285a50212 0x153a01ac0590e82 0x80202cc2710a26) (w 0x20e0ee86230bfa 0x16943af839f0f25 0x18c414940a58b52 0x2b6068827705aa)))))) (q (q (q (q (q (w 0x31604585a50f19 0x234207dc8130abd 0x4141044109897e 0x45e2b98034821f) (w 0x1e32094c27f04f9 0x3fa098c7930136 0xaac21b831d02c6 0x9dc38787cf05b6)) (q (w 0x17042ec86230806 0x1f4c33087bd0cd2 0x157444a40ff8196 0x17442ae87f6826b) (w 0x4e6065891706be 0x205a09dc08b0ddd 0x5062c284bb029a 0xe1a0a4c4bb0fc9))) (q (q (w 0x56c01a414d86ce 0x10bc051808c82b7 0x5742b1847d0592 0x6640a581508147) (w 0x57600986ee8297 0xc4a0b1c1d109bd 0x1f4a0c8c2f90286 0xefc30c41c98196)) (q (w 0x1a3c244896483a3 0x80630c86670c2e 0x2282008c0110069 0x81e3c38719030a) (w 0x6761f085590339 0x1a3c30c842510bd 0xb7406882970532 0x150a104c4930372)))) (q (q (q (w 0x169c17d420b907e 0x14140dc819c841f 0x143c388419d8662 0x95e1b784fa84a3) (w 0x26c07fc5a701fd 0x944042427d8082 0x24287802a810b 0x9461ae843a8057)) (q (w 0x1d5c15481290559 0x20c48783dc8253 0x9dc3ab86230b82 0xb6c293427f8372) (w 0x121c32242898eae 0x2340af428b81ee 0x2fc0698288811b 0xa5e20784da8527))) (q (q (w 0xca214cc29d0069 0xd6446e429d8012 0xa76006829c855b 0x13c4528615037d) (w 0x91442b404f818e 0xaac3e084cc837f 0x91613b87570846 0x136063804d037d)) (q (w 0xa220dfc057037d 0x6140df8501016e 0x20ac1a5428984ee 0x912144c5d10512) (w 0x4e417384070366 0x32c0c288f5112a 0xa2445041b38912 0x13613b8185009a))))) (q (q (q (q (w 0x102c2d881650289 0x6f40db81c105ca 0x18042ff84350bba 0x7743e787bd0eae) (w 0x51613b87bf0556 0x59606182dd0e95 0x9dc15381e50289 0x10445e809a828b)) (q (w 0x16941cf8734836f 0x240a0dec8c50e66 0xd20e0c1a304e6 0x144448041dd8c16) (w 0x11741a383a883cb 0x3be0778034848b 0x6f62d481bd0e55 0x6f60de88c50e65))) (q (q (w 0xd2070c0e10069 0xa1401a42898f52 0x7160e28034850b 0xd214dc29b0069) (w 0x3a401a429f853e 0xa8e151803481d3 0x3d2079c28d01e5 0x36c01a40f5851a)) (q (w 0x35e06b803481b7 0xd206fc0df0069 0x3c401a40e581ca 0x72e0e5803481e3) (w 0xd2140c2810069 0x73401a42838506 0x74e0e98034839b 0x75a0eac1d50069)))) (q (q (q (w 0x1f7c01a41d7851a 0xaae46a8034854f 0xd215dc8db0069 0x230c01a42c986ee) (w 0xbbe465803485cb 0xd217dc8df0069 0x204c01a430d8982 0xc763ea80348623)) (q (w 0xd218fc71d0069 0xa34482434f872e 0xd7e257803486bb 0xbaa1b3c6710069) (w 0xc3c01a42eb851a 0xdae2158034861f 0xd21b6c28d0961 0xf401a436f8a4a))) (q (q (w 0x29e0538034807b 0x128a0f8c1f10069 0x1b2c01a4377851a 0xa8614682a0870b) (w 0xd215cc28d0571 0xa3400e40138026 0xe2e26f8034803b 0xd20aec15d0069)) (q (w 0x3ec01a416382c6 0x3ee1468244806b 0x91627b88b90121 0xa362c382830ad9) (w 0xe3e23a83c70d6d 0xd8a0cfc76d033d 0x5a21cbc40d089e 0x12ec2cd43a98116))))))) (q (q (q (q (q (q (w 0x26a1dfc5850773 0x29c00840418082 0xf562d280408137 0x563ce85790029) (w 0x192407b84b50da5 0x122420188710cca 0x1ccc28283310082 0x1d4c0398799002a)) (q (w 0x1414243401587aa 0xbe4135831287bb 0xf86083824b8496 0x101e41587ed0839) (w 0x543a983e10f21 0x14e428b84e8802b 0x99411443438686 0x145c04e440b85e6))) (q (q (w 0x8261988208813b 0x29420ac8c50f21 0x10761428298882f 0x1ad2185c0e30615) (w 0x109639184cb08ba 0xa7207dc51701f5 0x1094215c3c707ee 0x3ee07d8723081e)) (q (w 0xe341e483e50539 0x11741a3851b0fea 0x1c8c265840f0ace 0xc7a07dc0fb084a) (w 0x103c21280fb0856 0x143446340fb8e46 0xe1c02f8326863f 0x17c18f43918722)))) (q (q (q (w 0xbaa02fc34708ba 0xcac1c684a900e2 0xf1c02f83270762 0xc141a485170722) (w 0x117407d82bb0616 0x6aa02fc3470e46 0x3ee25480910a6e 0x6ae23a84770b35)) (q (w 0xe1c1e383f701f6 0x1c3215dc517068e 0x103c23b87fd0a52 0x6c00e87fc85d7) (w 0x3ea00dc34700d2 0x2bc28b836505d6 0x12a200ec1710576 0x1ff41ab85670686))) (q (q (w 0xd1c00e82b90542 0x5b4079401d80be 0x10a421885670822 0x145c02f8347003a) (w 0x18444d800c803b 0x103c1ae83290686 0x10a444f852f0ace 0x2be00e8517068e)) (q (w 0xd7419483f7043d 0x145c1a38411053a 0x341fb814c82db 0xc6c1dd8778829b) (w 0xe1c27485470a3a 0x3740ac83270656 0x534250816d0ffa 0x74057849f0932))))) (q (q (q (q (w 0x27206ec3470a2e 0x2bc24c80dd0036 0x6e28b8347003a 0xa740a6830f0759) (w 0x201c3fe82970ace 0x6c1b7851701de 0x3ec214401d868e 0x145c1d383ad0652)) (q (w 0x741a3801b06de 0x5341fc83cc803b 0xc3c2b3831c813b 0xd1c04e801c815f) (w 0x6e28b801b015e 0x6c20781ab0851 0x41ce401b868e 0x6f42d286ef0daa))) (q (q (w 0x6542d286d48003 0xff402f80010172 0x7604580a48003 0x600d844f0002) (w 0xd1c00080c900d9 0x600d844f003a 0x76208840f0539 0x95202fc2710235)) (q (w 0x74c278406d8956 0x16940da409d8a76 0x113c05285170116 0x113c05240af8036) (w 0x103c0b640b98036 0x402c83ba81bb 0x605780b90116 0x1662c2847507a1)))) (q (q (q (w 0x251c1a182af0039 0xde410740af8672 0x2e600d80010832 0x1b207dc0df053d) (w 0x1b61a38517013a 0x55c36982730a9d 0x5360ed8306813b 0x145c04e85cf1192)) (q (w 0x169c3b3806d0f22 0x5c40e687330fb6 0x422780a70ea6 0xde420c801b08b6) (w 0x134c036820e813b 0x1764343819507da 0x2741fe86d302ae 0x116c0b881cd0e66))) (q (q (w 0x10641bc80010fb6 0x3bc380406d8036 0x1b4240848f128e 0x2741fc83f7003a) (w 0x135c00d845b0002 0x113c22d80010f22 0x22c3c8401d8036 0x113c22d800100db)) (q (w 0xbcc2ce409d8036 0xb7c0b2875282b3 0x12642cf833f0e02 0x1dbc2b0824d071e) (w 0x14ec11b84e90aa2 0x2743d28171068e 0x10641bc87db003a 0x145c00d845b0002)))))) (q (q (q (q (q (w 0xb74061821c82cb 0x1c043a9816d831e 0x1663d2849900b2 0x1ccc13980bd01f1) (w 0xb74061805f0236 0x1e9438084a9031e 0x1adc0a1876e80bf 0x59402c805f093e)) (q (w 0x10641bc87db0a2e 0x116c000809d003a 0x83c0b881b10036 0x10641bc809d0f4a) (w 0x16600d845b0002 0x43c880b909ad 0x17e00d844f08b6 0x175c3e782bf023d))) (q (q (w 0xa5430986190f7e 0x2cc13d875304ee 0x1f6c08d80dd128e 0x1640d8841906f2) (w 0x7400d845b0002 0x9c40e783470192 0xaf40eb405f80be 0x2ba00ec01d00be)) (q (w 0x1641a3801d004a 0x14ec2b08158803b 0x145c00e884909e2 0x10641bc820f068e) (w 0x116c000825b0f4a 0x61a3801d0036 0xdf200dc1d3053d 0x8ca00ec32f07e2)))) (q (q (q (w 0xa3c2434025846a 0x131c34b40598fda 0x72c151405f8a6a 0x2be17387ce813b) (w 0x10cc3c287811001 0x13e40de40b9820a 0x153205ec4ff0a0a 0x223c0de40c987ce)) (q (w 0x596018837e81bb 0xd3c16441718096 0xe437c41ab81d2 0x114c0748105026e) (w 0x8640de41ab8356 0x73e06b841c836b 0x75e1e783c90711 0xa62107c28302a1))) (q (q (w 0x9c40de42198ad2 0x7360e681bc843f 0xa62119c8bb0635 0x4bc2ef42358ad6) (w 0x7560ea838a846f 0x169412dc39f0025 0x1414198828a84f7 0x274145c799037a)) (q (w 0x27615181b103aa 0x102a05ec0bd090d 0x2f43cc81d3051a 0x134c33f81cf0ef2) (w 0x8640bb84ab087a 0x27415181b107e6 0x1b4c1cf80130912 0x1e2c2ef812f0a92))))) (q (q (q (q (w 0xa2a05ec6390356 0x2f412a81c503a6 0x1b4c24482a30362 0x177c2a48013025e) (w 0x18e40d5878b073e 0x2f620b827b0f02 0x120424487dd0025 0x19fc3f682e4825f)) (q (w 0x18e40e7877883ab 0x12ec2218062839f 0x27412a81370f0a 0x73c0b182ab0052) (w 0x6ac3c5812f0546 0xa631c85490da6 0xa407280d70ef1 0x50c2a640298c72))) (q (q (w 0x205c126810903ae 0x1400587850172 0x134a031c1050292 0x1124255840103aa) (w 0x18c1f983750896 0x1524369817704b6 0x4bc05e8029020a 0x177c09681ab0f16)) (q (w 0x18e13d84170c72 0x4dc01c82350891 0x2f4014810500c6 0x2132014c41704f6) (w 0x66c11940638212 0x9c42f6409d8546 0x17b205cc2a3038a 0x2740e98299041e)))) (q (q (q (w 0xc5204ec0b90546 0x27604e816305e2 0x19cc06785eb02f5 0x8ac16f82ed0cd6) (w 0x1e740a881590626 0x117415340b98966 0x7641f3846307fe 0x2e43c5859b0a9a)) (q (w 0x564380823d091e 0x54400981a10da6 0x1c5c1cf85df0a92 0xa42198757013a) (w 0xa0c2b582a3022e 0xf9c1ff40138532 0x166c2a681d9013b 0x9ec46280128173))) (q (q (w 0x3a4062880c8027 0x15da05ec0290026 0x4c05e80c5846e 0x33e1ea8028817b) (w 0x1c5a02ec05d0379 0x1ef40a1881b05da 0x33c38081b70cc2 0xa400980e10166)) (q (w 0x4e00980c5017a 0xedc12f814310d5 0xf1c2a640298a12 0x11bc2b0859a817b) (w 0x16435240c5897e 0xcc40ce86a90836 0x6f428185710646 0x33e0ce81bc80b3)))))))) (q (q (q (q (q (q (q (w 0x12cc3e783bd0c41 0x386179831681af 0xf02072c5190fe1 0xc9c19580590c6a) (w 0x18b41d383b1075a 0x10b405983a080b3 0x16432a845309ba 0xca4045867b0372)) (q (w 0x6f43168503064a 0x3a6045867a80b3 0x6f2096c39f0ce9 0x16a43bc412f8022) (w 0x4b432b8639026f 0x19d2074c67501d2 0x128407941498116 0x147c097842d0852))) (q (q (w 0x4dc43284510a2a 0x195c19480e90d12 0x19ec33a8325025a 0x14840de40e98292) (w 0xf0419581fc81e7 0xeb41d383b10352 0x18b2096c0e90cea 0x44c32f8261019e)) (q (w 0x16a432b88fb0892 0xec40d48329064e 0x32c1d683a70cea 0x3a408c846b0caa) (w 0x33e2b7812d06f2 0x1e5c03384a70cb5 0x16a432b865f00b2 0xec407480cf1246)))) (q (q (q (w 0x1661d683a70cea 0x372033c0e506d9 0x18b431c8689090a 0x4b402c86b700ce) (w 0x6a432a83250656 0xe9c33a83b101d2 0x1040084059875a 0x6f431c86890caa)) (q (w 0xec407481a9111e 0x19d402c83ad074e 0x33e00982c080cf 0xaa072c1c90081) (w 0xe940e1402b81da 0x3b61fd81c081d3 0x90a089c2fd04c9 0x28c0af412d8a0a))) (q (q (w 0x4be13481bc8147 0x6f209bc1c70379 0x9bc0de4149838a 0x56628c81bc82a3) (w 0x6f20b1c5130379 0x1ac0de417b84c6 0x1be03781bc80d7 0x6f2038c0710379)) (q (w 0x1840de406580ca 0x66e0e581bc80c3 0x6f20d4c1e70379 0x7b40de41ab83de) (w 0x1a603481bc836f 0x6f20e0c20d0379 0x85c0de41c38422 0x6f610981bc838b))))) (q (q (q (q (w 0x1d20e3c1f903ed 0x1dcc241407583f2 0xcac2bf828d09c2 0x1de433a832900b2) (w 0x14dc248405980ce 0x169402c8675064a 0x19e0f8828880b3 0x211a0e4c2f90df5)) (q (w 0x93c0e341cb843e 0x74e025895e839f 0x16602c88c50ef1 0x6d208ac1730229) (w 0x58a0b9c21f01e6 0x158427a84fd038e 0x5ec11441d58b36 0x88c2cb412f825e))) (q (q (w 0x229c0e9868c82f7 0x12040bd41d38a0a 0x108c3a982d70f4a 0xb3416985f703a6) (w 0x674069879d017e 0xf64239817a83af 0x1e9406887010ca2 0x74c211875305ae)) (q (w 0x2fc16682d30bee 0x5ee0ce80d30f3a 0x199434785350d45 0xcc40eb817b080a) (w 0x1a5c16982d70a0a 0xba0bdc19d098e 0x19040bd839307e2 0x191428283310dee)))) (q (q (q (w 0xb340e98171033a 0x2fc28283310f3a 0x19142fb819d01a6 0x12c0b2820282e3) (w 0xa42025c6450bee 0x9e418083c503a2 0xdfc01083f107b6 0x6e419884390706)) (q (w 0x34c2db86f70a0a 0x14d2010c19d017e 0x1a3c35183610726 0x9e414886170402) (w 0x14140dc83310436 0x1a8c239883482cb 0x185c100868f0f4a 0x5ee28281b90662))) (q (q (w 0x41c124816f0155 0xa443a981e304ea 0xf8c0a3817b0696 0x10541ec839b0302) (w 0x19142f380d10e02 0x76c00185f30bb6 0x1bdc320816503a6 0x141402584c70d2e)) (q (w 0x17dc0b883310372 0x1e740ce80bf01a6 0x19041bd802f0eae 0x12c010819d0dee) (w 0x5c419881b90a0a 0x1d5c3ce85f70c8a 0x1a3c29682908007 0x107c33486650b82)))))) (q (q (q (q (q (w 0x741f78301078a 0x12c37b800306fa 0x1e743ab864502e2 0x34c28281b90662) (w 0x6dc4694003833a 0x86287876c803b 0x8420984990281 0x49c19e4021872e)) (q (w 0x158c2b285850586 0x12e03881b4805f 0x4ba055c3511165 0x49e4a881c5050e) (w 0x4be017812b0585 0x206a017c12b005d 0x14ec12a412b843e 0x51e1f2854c8283))) (q (q (w 0x1a3410180450d31 0xb3c0c680bb0846 0x6e442b808305b2 0x17041eb85fd0696) (w 0x24fc0d7404584ee 0x34424588768107 0x5962bf83b88177 0x2ee0dc85030175)) (q (w 0x20e05881650105 0x24fc00784bb0aad 0x20e05880590106 0x95410f81370369) (w 0xefc49f800882cb 0x22c05280b10106 0x24fc00640838b52 0x29404180b1077e)))) (q (q (q (w 0x52417940838116 0x341e980bc82df 0x4c402d8143077e 0x1ac4476405b8832) (w 0x21540b180f70c96 0xfc2a5879b0e76 0xfe41fd87870daa 0x11aa05ec5a50a9a)) (q (w 0xfdc047844d020a 0x341f284bf0676 0x15bc05e83bf0a9a 0x169404184190262) (w 0x150417988ea817b 0x4c41dd83bf001a 0xa6a07bc5a50832 0x8fc046810501ea))) (q (q (w 0x15942c3844d047a 0xdc42cd808f04aa 0x1400583af097e 0x7cc1ba8470811b) (w 0x2f404680f70ee6 0xeec02d84190262 0xeec0a185a50106 0x95c122405b8106)) (q (w 0x87c0b181ab077e 0x572046c4190262 0x1043cd80bb0022 0x16c381808d007e) (w 0x16e04183bb0b4a 0xdc11481490369 0x12cc46440378352 0x53c01d8174811b))))) (q (q (q (q (w 0x1324086858707ea 0x13440fd82ff0dfe 0x6f2005c00b0e32 0x152c27d823d0072) (w 0xfc0b181ab0a86 0x105a01cc3bb043e 0xf9c04884bb012e 0x16742cd82df0956)) (q (w 0x3ac45c85610eaa 0x1e6c0a1854f0f46 0x25c3aa403b807e 0x172a047c2df05f2) (w 0x7d446e875503b6 0x15842c284c507d6 0x12cc047859d0b42 0x58401f879b082e))) (q (q (w 0x440c285008123 0x76c44684530dde 0x25e20684330f36 0x188c3d781890251) (w 0x8ac47686b30d52 0xb7c17c82f30eaa 0x25c27e88dd09aa 0x1e6c3d0809106ea)) (q (w 0xec2888787007e 0x25e40d813a8123 0x4641a984690985 0x23b435985d9012e) (w 0xbfc20b859d0ac6 0x1e1c04887190016 0x50c3cd803b0a22 0x1e34002856f007e)))) (q (q (q (w 0x2e0c28494800b 0x169402d80050071 0x23a002c0830776 0x16142ce859b0956) (w 0x8141d5879b0032 0xc5a01cc1430002 0x1c640d084b3011e 0x1e8413f80970e06)) (q (w 0xada01dc0cf0276 0xac418c8847005e 0x1d5417c81c90b3a 0x22d43cd86b30076) (w 0xe43c380290a0e 0xbe3c6813b0286 0x2cc0dd80850679 0x158c2c28353040e))) (q (q (w 0x81a01cc3790b3a 0x1acc2ec803905fe 0x11a428380290ae2 0x1e3408c856f06f2) (w 0x20c1dd8417005e 0xff416540398b4a 0x17641d585110afa 0x1e6c28185710d66)) (q (w 0xbc01c87870002 0x20c3c683bb082e 0xefc00c402f8b4a 0x1e343c383970756) (w 0x12ec220833c8073 0x16e0ed85008077 0x1bbc46e809b030a 0x7ec12581070886))))))) (q (q (q (q (q (q (w 0xbe403985a10f36 0x141c00540858866 0x1c0c022879a8017 0x2204004802b01d2) (w 0x15c422980070d66 0x1dec00580cf0dde 0xe54283840d0f42 0x1c0c05983728057)) (q (w 0x3a43cd804510ae 0x1acc41185c10032 0x1bbc2b8827708a6 0x10343d0877b019e) (w 0x1d541ca802b0016 0xe428383bf010a 0x16942d4802f0f1a 0x17a015c0830776))) (q (q (w 0x139c3528025121e 0x188c3d781b9033a 0x1acc354879b10aa 0x22e428388b50a12) (w 0x7f400c8787076a 0x16742d08561097e 0xefc0a182770ef6 0x11a012c4190262)) (q (w 0xf742dc84e70786 0x34c05f81df0f5e 0x23b40ce81790d52 0x215439d87870372) (w 0x71c18381e50f36 0xb7c17982fd0456 0x1d54067877b004a 0x106409886ef07c2)))) (q (q (q (w 0x8e41bb8010804b 0x22e43c384ff0a2e 0x7ec00c800b030a 0x50c1df85a1097e) (w 0x46420c81310082 0x1f140f58010805f 0x1c6400581850f0e 0x10401782df05fe)) (q (w 0x1d52005c4190262 0xac012800b0322 0x1404183bb0b4a 0x1dbc235833a8017) (w 0x153c1df88b90032 0x1064098821f02c6 0x6d2012c56f0232 0x175c0918043107e))) (q (q (w 0x1f3c38c8621030a 0xc4c16f82f305fe 0x58c0758755043e 0x169404183bb0016) (w 0xc4c0b782a28057 0x943c6802b006a 0x2c10f80050b4a 0x2e2012c0830776)) (q (w 0x152c07981c10442 0x694189881b0b32 0x111a015c21f0636 0x632003c453000e) (w 0x187c04480871056 0x1c20b87cf01ae 0x4dc02c84110056 0x1e843bd81b1047a))))) (q (q (q (q (w 0x1c0c40d871902fe 0x1b5417982df108e 0xbe43aa831b034a 0x752015c21f0626) (w 0x1f3c31085bd126e 0xbe3aa87190966 0x1c032816302c9 0x206c01780a5081a)) (q (w 0xb7c2d2821f0226 0x1532003c3bb05f2 0xbe2a082410796 0x152c2a680f30139) (w 0x13fc025873a806b 0xbc01a853b0a56 0xbcc3aa802b000e 0xc4c0d282df05f2))) (q (q (w 0x1bbc06780050636 0xeec005821f004a 0x62a003c0830b4a 0x12fc0ea4025843e) (w 0x22e41df82270032 0x4c4012816301d6 0x2c10f8113000e 0x169404183bb000a)) (q (w 0x1f8419b8092800b 0x2e01180a2800f 0x51200cc0370385 0x2402c4023815e) (w 0x162004c00f001a 0x22006c05d00ca 0x3e058849b100a 0x960a8806f0369)))) (q (q (q (w 0x742b481b709ed 0xefc0628008803b 0x24fc1df80088057 0x22e4015402f8162) (w 0x180201ac21f02c6 0xde09482e705d2 0xe6183803f039d 0x32022c4970011)) (q (w 0x58c0db81270216 0x11e0dc8486801b 0x103406c810f00b1 0x17640e81688097) (w 0x840cf88070d6d 0x1034227834106c6 0x139407486b680bf 0x169c00787a480cb))) (q (q (w 0x176462805c801f 0x2b2037c4850f31 0x141407e408384a6 0x952042c78500ae) (w 0x1c0432d88050212 0x68c03e40878916 0x2262c680f880fb 0x1f0c16882e90bc1)) (q (w 0x23e1d18321043a 0x23c19082db0439 0xd43b3408f8746 0x24e462805d0123) (w 0x9ac03980390625 0x59c3a9409784aa 0x1e7404b8799009a 0x1c5c02f87850dda)))))) (q (q (q (q (q (w 0x1943c5409b8dfe 0x17e40b5409d8912 0x140408185d50062 0x31c0dc80571142) (w 0x6e40268089016e 0x1ddc3ce809d0f32 0x1e2c02f878500ae 0x1c5c0c284810912)) (q (w 0x1c0402e87670dfe 0xcc03a404d891e 0x1f407680810132 0xfcc36981a304e6) (w 0x42425d804d07da 0x1e1402e87670136 0x1c04376809300be 0x1e94244878b091e))) (q (q (w 0xce4628481103a 0x13601581431171 0x23143b3803309fe 0x6b4369403380ba) (w 0xcd4388804a80eb 0x10cc3c5840d0dce 0x21c01981190902 0x1743b384810f4a)) (q (w 0x103407183348097 0x1224247878b0e02 0x46424084330096 0xce01986390066) (w 0x12e24f84990011 0xe5c010849f0011 0x2422004c44f00be 0x169c3d280218162)))) (q (q (q (w 0x174448b405d8ece 0x17402fc78b080e 0xcc38082d50186 0x1bb401a8767032e) (w 0x174007876680bb 0x8402f4035806a 0x215a02ec5a70f4a 0x1f641587ed10ea)) (q (w 0x91c35c800b06a9 0x201425087e10b2e 0x157402984ec8017 0x14fc2108799065a) (w 0xcc010878b090a 0x4942e887ed1056 0x14e061818f00ae 0x6e43a980730f31))) (q (q (w 0x1e9416e85230e1e 0x4942e8882b00a6 0x30c0c7878500ae 0x138c36085aa80a7) (w 0xcdc3cc807d0ba2 0xcc2c480210f16 0x14c061818f0eee 0x1bb401a87010ece)) (q (w 0x6e425c85228103 0x21e06180010f32 0x1544044c1090281 0x17a049c5170236) (w 0x2043d282dd010e 0xd4019876700a6 0x1bb438080c3031e 0x14c16a805c80a7))))) (q (q (q (q (w 0x1c04061818f0066 0x61404240538dda 0x1f8438b80b30f32 0x1bb437f800b0942) (w 0x2e3b38053006a 0x1d202ec0970069 0x14e41a683ed07e6 0x12ac08484d3093e)) (q (w 0x6143c2803300ba 0x1bb402986ff0e2e 0x1a5202ec5d90d0e 0x6e428280f90b16) (w 0x20ac3d7805d0f32 0x1e1402b81250ba2 0x1bfc38b8185006a 0x228202fc6ed00a6))) (q (q (w 0x6143c2803500ba 0x1bb402986ff0e2e 0x16cc018838080bb 0x8bc34c860107e6) (w 0x11b409684391156 0x175441585f90c92 0x14140dc80570ba2 0x2dc02e87991142)) (q (w 0x1c5c0c2805f018e 0xcc00587a50dfe 0x14c01a87770f3a 0x2e3b386ed0f0a) (w 0x158c0a380c90889 0xf7c3f082b308e6 0x1cc3a940318a6e 0x61444883330366)))) (q (q (q (w 0xc43d286ff0e2e 0x11ac06584850f32 0xcc3b3800b0f16 0x1e1402b80530f3a) (w 0x1ba005c6ed006a 0x84239878b0fc2 0x2c2d387a50162 0x14c01a86ed0f0a)) (q (w 0x1f42e884ce8017 0x1bfc19b87170f32 0x1e2c06587670066 0xd4029800b0012) (w 0x22427840318dda 0xcb444281b103d2 0x1fb421084270aba 0x145c06580331056))) (q (q (w 0xff4139809280bb 0x1742e881830da6 0x6e409c405d8196 0x1c5c0c2805d0f32) (w 0x1e2c01887a50dfe 0xd437687670012 0x14c007800b00a6 0x2e37f87008013)) (q (w 0x2aa018c0a900b1 0x87c184403581ce 0x17632f87a480a7 0x1e6202fc0210f15) (w 0x344003806f833a 0x1e14380805f0832 0xd401840078ece 0x464373810f00ca))))))))) (q (q (q (q (q (q (q (w 0x108a018c40d0866 0x154453807900ee 0xd42a286d2806b 0x20f40aa813d027e) (w 0x185c2fc87770f3a 0xb741a586190b7e 0x2cc19e403582fe 0x4041df8717006a)) (q (w 0x1b9c01887990286 0x4640198433081a 0xc63d287010012 0x8243cc85090099) (w 0x1c3d280310f16 0x1e1438087530122 0xf8400440078ece 0x22e2003c767000e))) (q (q (w 0x1e2c03182df0106 0x1c040c980210d5a 0xc60038169000e 0x58c018800d0ea5) (w 0x344037400d8012 0x1c04010878b05c2 0x1c0b4800d0f0a 0x159c1268408800f)) (q (w 0xda431a81530826 0x1c006c4570a22 0x72c00440078012 0x1a018c767000e) (w 0xa007c031001e 0xcc2198505008e 0xe3c2800f0012 0x1d9c00482e3000d)))) (q (q (q (w 0x244138168801f 0x1e92003c00f000e 0xc3cc85a705c2 0x3400780070f16) (w 0x1e42001c8c50012 0x26001800789ae 0x1bb43a9816d0015 0xc3c8808b0f4a)) (q (w 0x6fc06681208017 0x158c02b85910166 0x16743cc81630956 0x6ec07585a10992) (w 0x11a400582f70052 0xc3c287670f22 0x3fc3a9400d8dda 0xc3c880410dda))) (q (q (w 0x3ac2668162801f 0x1bb407286690bb2 0x1e2c00780030f22 0x363c28767001a) (w 0x3aa005c00b0ecd 0x341bc87670266 0x4741f4400b8016 0x12cc0c287c300f6)) (q (w 0xd6c246808e801b 0x1a0c3db834509a6 0x17cc0f086210b7a 0xfb4027800d08ce) (w 0x124014854f0f32 0x1e743bb875304ee 0x1c5c25986ed030a 0x22c3d287850016))))) (q (q (q (q (w 0x1d9c10f80030f22 0x1d9c0b1801d02c6 0x3e3df8022801b 0xbe446e805b0f31) (w 0x20ac00787530052 0x1ed42e885cf06b2 0x1e9400680571142 0x1d9c3ce87850116)) (q (w 0x2c38b86ed030a 0x1f0a006c0030f22 0x166c16f847b10da 0x12c11f85850b3a) (w 0x1dbc2a186b70a96 0x1e2c38080010756 0x6143a9827d02da 0x3cc00587170dda))) (q (q (w 0x1e943b3821f001a 0x3ac00187910116 0x3e006876701e6 0x1b4c16f805104b9) (w 0x1c040a185310626 0x6143b3875302da 0x3c00587170dda 0x1e9400683790266)) (q (w 0x3ac00187910116 0x1d9c00683790266 0x2c2d380068017 0x2e09580078006) (w 0xa4006c20b0369 0x10fa007c21f02c6 0x1ef421b855502c6 0x134c33f867d0d76)))) (q (q (q (w 0x3c03586d307e6 0x1624003848f02fe 0x1c5c2598785043e 0x2e00187910016) (w 0x1c00581cb0e01 0x3610f800c8017 0x1c07980710002 0x3c366878a801f)) (q (w 0x12cc0e58701091e 0x87c005881b0e2e 0x1d9c00380030f22 0x27a005c0090b12) (w 0xb7c156400f8956 0x23243e7843b03b6 0x256430987bf0f7a 0x1e4413b80290f32))) (q (q (w 0x284003401d8006 0x1674158812e8047 0xbe431d81c90f16 0x211c00e8753002a) (w 0x8c38b84b30286 0x1e443c28589000e 0x3c38b40158006 0x7600187910966)) (q (w 0xbfc1d582f50b41 0xb7c41886868063 0x1614247859d09a6 0xfb41fe8701030e) (w 0x1dbc42386b70ea6 0x50c1d580eb0a9e 0x1c00e80230266 0x24005801506f2)))))) (q (q (q (q (q (w 0x1bfc38b400b8ece 0x7c06a40158966 0x24d410a8251086e 0x188441587af0b7a) (w 0xb7c15489330c3e 0x50c01483170f32 0x18ec3a98277002a 0xb7438081a10396)) (q (w 0xc3c887850012 0x2c3b380070232 0x19ac1498662803b 0x6ec025814a803f) (w 0x12c4a440239032 0x50c2a1854b0ede 0xde400080e30266 0x7a014c0070342))) (q (q (w 0xa43c584030912 0x5431d875304ee 0xb7438081a10396 0x2c00e80090b12) (w 0xc3c8879d0ece 0xc3c883a9000e 0x1a403080588007 0x144628002800f)) (q (w 0x2624e80448007 0x9b40af80950095 0x13ac3d2400b80fe 0x1e94036865f000a) (w 0x1bb200ec8bf000a 0x143b3401f800a 0x762d3801c8053 0xce001828501f5)))) (q (q (q (w 0xdac0da83030385 0x7340198159043e 0x1400e87670006 0x161425d85a2803b) (w 0x7415280650072 0x8ea019c0050f22 0xedc01c835f022e 0xcc21982a5007e)) (q (w 0x60018001003a 0x1400080a70ea5 0x572000c8bf0006 0x76001865f0b4e) (w 0x1437680130ecd 0x6a00ec003003a 0x6e00183850ad2 0xc1b382ab00b1))) (q (q (w 0xcc03080268067 0x87c15182fb036a 0xc0ac81cd0002 0xce2d3805c804f) (w 0xca013c0270ece 0x1f843d24033800a 0x43c584810912 0xe63928716806b)) (q (w 0xfe0ca81850da6 0x17540f485f903fd 0x95402881570212 0x94c139826b0da6) (w 0x9642cf4045829a 0x424369858500a2 0x24c08d83fd049a 0x11601f814d008a))))) (q (q (q (q (w 0x55c17984f30da5 0x232405985cf0036 0x1143c880150f92 0x534000878b0a2e) (w 0x12ac2d0401b807e 0x13cc36983f309a6 0x8c42ec82df0d0e 0x1e1402b803f1142)) (q (w 0x1d9c01a814d0036 0x1d4c00e80270066 0x4d42dd401b800a 0x534000878b023e) (w 0x1e2c016818f0916 0x6c38081190002 0x22fc002801d0ea6 0x6e02084168003))) (q (q (w 0xa8a00ec0050f15 0xc07740278006 0x11600180de806b 0xa02023c00301e1) (w 0xc17740498006 0x136001830c8097 0x772008c0030021 0xc188404f8006)) (q (w 0xf6001803c80a3 0x56a02ac00302b9 0xc06d405b8006 0x4e001801280bb) (w 0x66a02fc00300cd 0xc0a440618006 0xe001801880c7 0x7a00cc8bf0065)))) (q (q (q (w 0xf402540338026 0x4002876700be 0x162000c8bf0032 0x16200cc051009e) (w 0x9a022c045008e 0x14402c804700c2 0x12e2d38054808f 0x1e62027c8790dc5)) (q (w 0xcc44484051800a 0x4643c5802d0926 0x4c376402d8e02 0x402840598ece) (w 0x86010841480a3 0x15602a808b000a 0x247c0be80090fb9 0x17e1ac81528013))) (q (q (w 0xbe3c8802f02d1 0x37400283a9000a 0x1e003817280c3 0x8940318003008d) (w 0x87c02981630a86 0x403080050ece 0x140484003803a 0x1740d3404780c2)) (q (w 0x18c0038025004e 0x3cc18982f305fe 0x87c2ef80590232 0x1e03080050ece) (w 0x10c3d680150059 0x19840b1800d0f7a 0x5dc003878510e2 0x1643b387990bbe))))))) (q (q (q (q (q (w 0x14244840300c2 0x8b400080030832 0x1402387910036 0xe06e80030832) (w 0x1e02a851d009d 0x7437284610efd 0x1c2d38028801b 0x6640114007801a)) (q (w 0xcc003400d806a 0x15bc3ed8576800f 0x40084007800e 0x14741d440238006) (w 0x382012c0070046 0x10c0d182730016 0xd40ab81230da6 0x17a005c003007e))) (q (q (w 0x232421d802783b6 0x5400585cf0f7a 0x14442a1400b8a3a 0x562c4822b0002) (w 0x1a0c21d874f09a5 0x5401b86210b7a 0x1b4c139879d0966 0x16ac24780390006)) (q (w 0xb1c2dc86c30c82 0x47c36980b50182 0x63c0ab8913002e 0x14743b3800b0e02) (w 0x1eda005c003000e 0x563de808d004e 0x173c00a80310e2d 0x1d5c01287670016)))) (q (q (q (w 0x1d4c28e80070046 0xeca003c0050a3a 0x1c00285a70a3a 0x1d9c01e80188017) (w 0x1400580490a3a 0x23143c24007800e 0x72003c007000a 0x12a003c007056a)) (q (w 0x2e43c83a90042 0x1400588c50dd9 0xc1d480108017 0x2c00288c50002) (w 0x1446280588017 0xb7c46e40178016 0x173c046892d03b6 0x12cc3da812306b2))) (q (q (w 0x663a98717030a 0x760018057118a 0x2cc3d9881100f5 0x15842b1833d031e) (w 0x3c2ce84c90e02 0x1d9c23482ff001a 0x8c21981190ea6 0x8c00e88c50012)) (q (w 0xc002805706f2 0x260058007002e 0xf40b380450075 0x36206805b0496) (w 0xb1400688c50ecd 0x18ec0268114801b 0x11a4125803d02ce 0x2314000800d0ece))))) (q (q (q (w 0x2400b8119000a 0x1e00383790016 0x42004c00504cd 0x1c004400b8866) (w 0x1d9a004c419000f 0x1d9c1d48005005e 0x4c006c8c5000a 0x6c2448110801f)) (q (w 0x153c2598185002a 0x144438b802b0046 0x1401883ab0286 0x3400388c5003e) (w 0x231400f4011801e 0xe6400c4013801e 0x100c244853307e6 0xcc428280570082))) (q (q (w 0xa9402887850046 0x3400280130022 0x1192003c003000e 0x4400385770016) (w 0x2400180010026 0x6443a94001801e 0x2314000800d000a 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h28 h44 h48 h58 h59 h64 h81 h92 h94 h112 h115 h120 h122 h123 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u119 := (R u127 (R u120 (R u115 Z2837 115) 120) 127)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755663 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1011 u28 28),Z2064,Z3521⟩,⟨Z288,(R u121 Z1265 121),Z2329,Z3760⟩,⟨Z545,(R u127 Z1592 127),Z2661,Z3958⟩,⟨Z782,(R Z1843 u44 44),(R u121 Z3137 121),Z4104⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1052 21),(R (R Z2140 u44 44) u58 58),Z3578⟩,⟨(R u1 Z414 1),(R (R Z1339 u94 94) u122 122),Z2374,Z3833⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),(R u120 Z2692 120),Z4006⟩,⟨Z815,(R u37 Z1885 37),(R (R u127 (R (R Z3262 u119 119) u123 123) 127) u128 128),Z4158⟩⟩,⟨⟨Z139,(R Z1128 u94 94),Z2203,Z3651⟩,⟨Z470,(R u21 Z1456 21),(R u127 Z2427 127),Z3889⟩,⟨Z622,Z1749,(R u120 Z2795 120),Z4040⟩,⟨Z906,(R u37 Z1911 37),Z3339,Z906⟩⟩,⟨⟨Z177,Z1213,Z2269,Z3707⟩,⟨Z497,Z1554,(R Z2562 u58 58),Z3927⟩,⟨Z724,(R Z1791 u51 51),(R u121 Z2939 121),Z4071⟩,⟨(R Z959 u51 51),(R u37 Z1969 37),Z3456,(R Z959 u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1016,(R u57 Z2076 57),Z3545⟩,⟨Z308,(R u121 Z1277 121),(R u48 Z2341 48),Z3767⟩,⟨Z551,(R u127 Z1599 127),(R u120 (R u115 Z2674 115) 120),Z3965⟩,⟨(R u48 Z787 48),Z1866,Z3158,Z4119⟩⟩,⟨⟨(R u65 Z71 65),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2164 u122 122),Z3610⟩,⟨(R u65 Z440 65),(R (R (R Z1364 u11 11) u28 28) u59 59),(R Z2379 u112 112),Z3859⟩,⟨Z596,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2720 21) 37),Z4018⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1891 101),(R u64 (R u48 Z3283 48) 64),(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨Z150,(R u21 Z1140 21),(R Z2220 u123 123),Z3656⟩,⟨Z474,(R u85 Z1493 85),(R u64 (R u48 Z2438 48) 64),Z3901⟩,⟨Z645,Z1753,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z4050⟩,⟨Z922,(R u101 Z1934 101),Z3401,Z922⟩⟩,⟨⟨Z183,(R u120 Z1221 120),(R Z2274 u112 112),Z3715⟩,⟨Z501,Z1570,(R Z2588 u122 122),Z3934⟩,⟨(R Z747 u11 11),(R u115 Z1799 115),(R u121 Z2943 121),Z4077⟩,⟨(R u115 Z969 115),(R u101 Z1988 101),Z3465,(R u115 Z969 115)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z1037 u92 92),(R u121 Z2100 121),Z3551⟩,⟨Z366,(R (R Z1310 u28 28) u58 58),Z2346,Z3782⟩,⟨Z558,(R Z1627 u28 28),(R u120 (R u115 Z2679 115) 120),Z3970⟩,⟨(R u48 Z792 48),Z1870,(R (R Z3205 u122 122) u128 128),Z4130⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1080 21),(R Z2169 u122 122),Z3615⟩,⟨Z455,Z1378,(R u48 Z2387 48),Z3863⟩,⟨Z609,Z1726,Z2753,Z4028⟩,⟨Z883,(R u101 Z1898 101),Z3319,Z883⟩⟩,⟨⟨Z158,(R u85 Z1167 85),Z2252,Z3665⟩,⟨Z478,Z1507,(R u64 (R u48 Z2451 48) 64),Z3912⟩,⟨(R Z670 u69 69),Z1758,(R (R u120 Z2911 120) u128 128),Z4060⟩,⟨Z926,(R u101 Z1938 101),Z3433,Z926⟩⟩,⟨⟨Z187,(R u120 Z1226 120),(R u37 Z2291 37),Z3722⟩,⟨Z505,Z1582,(R Z2593 u122 122),Z3940⟩,⟨Z751,Z1809,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4088⟩,⟨(R u115 Z980 115),(R u48 Z2022 48),Z3496,(R u115 Z980 115)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1041 u92 92),Z2117,Z3569⟩,⟨Z403,(R (R Z1314 u28 28) u58 58),Z2362,Z3816⟩,⟨Z565,(R (R Z1657 u92 92) u128 128),(R u120 Z2686 120),Z3979⟩,⟨Z806,(R u37 Z1878 37),(R u127 Z3253 127),Z4145⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1106 85),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3639⟩,⟨Z463,(R (R Z1391 u92 92) u123 123),(R Z2408 u63 63),Z3871⟩,⟨(R Z616 u92 92),Z1730,(R u120 Z2791 120),Z4035⟩,⟨Z898,(R u37 Z1907 37),Z3327,Z898⟩⟩,⟨⟨Z164,Z1193,Z2259,Z3689⟩,⟨Z489,Z1517,(R u121 (R u115 Z2516 115) 121),Z3919⟩,⟨Z710,Z1765,(R u57 Z2926 57),Z4066⟩,⟨(R Z932 u81 81),Z1958,Z3439,(R Z932 u81 81)⟩⟩,⟨⟨Z261,(R u57 Z1242 57),(R u101 Z2316 101),Z3754⟩,⟨Z541,(R u127 Z1586 127),(R (R u115 Z2644 115) u123 123),Z3949⟩,⟨Z778,Z1818,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4098⟩,⟨Z989,(R u120 Z2049 120),Z3512,Z989⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1013 u28 28),(R u57 Z2067 57),Z3522⟩,⟨(R Z297 u69 69),(R u121 Z1268 121),(R u48 Z2330 48),Z3762⟩,⟨Z546,(R u127 Z1595 127),Z2662,Z3959⟩,⟨Z783,(R Z1844 u44 44),(R u121 Z3138 121),Z4109⟩⟩,⟨⟨(R u65 Z68 65),(R u21 (R Z1059 u5 5) 21),(R (R Z2141 u44 44) u58 58),Z3579⟩,⟨(R u1 Z415 1),(R (R (R Z1340 u92 92) u94 94) u122 122),Z2375,Z3835⟩,⟨(R (R (R Z590 u11 11) u28 28) u44 44),(R u37 (R u1 Z1678 1) 37),Z2693,Z4011⟩,⟨Z817,(R u37 (R Z1888 u5 5) 37),(R u127 (R (R Z3263 u119 119) u123 123) 127),Z4159⟩⟩,⟨⟨Z141,(R u21 Z1130 21),Z2214,Z3652⟩,⟨Z471,(R u21 Z1461 21),(R u127 Z2428 127),Z3891⟩,⟨Z634,Z1750,Z2797,Z4042⟩,⟨Z908,(R u37 Z1913 37),Z3341,Z908⟩⟩,⟨⟨Z180,(R u120 Z1215 120),(R Z2270 u112 112),Z3708⟩,⟨Z498,Z1558,(R Z2563 u58 58),Z3928⟩,⟨Z734,Z1796,(R u121 Z2940 121),Z4073⟩,⟨(R Z962 u51 51),(R u37 Z1971 37),Z3458,(R Z962 u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1018,(R u57 Z2080 57),Z3546⟩,⟨Z331,(R Z1282 u81 81),(R u48 Z2342 48),Z3773⟩,⟨Z554,Z1600,(R u115 Z2675 115),Z3966⟩,⟨Z788,Z1867,(R u64 Z3173 64),Z4121⟩⟩,⟨⟨Z87,Z1076,(R Z2166 u122 122),Z3612⟩,⟨(R u65 Z441 65),(R (R (R Z1365 u11 11) u28 28) u59 59),Z2382,Z3860⟩,⟨Z598,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2736 85) 101),Z4019⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1892 101),(R u64 (R (R Z3286 u56 56) u63 63) 64),(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨Z151,(R u85 Z1156 85),(R Z2221 u123 123),Z3658⟩,⟨Z475,(R Z1496 u94 94),(R u48 Z2439 48),Z3903⟩,⟨Z647,Z1754,(R (R u120 (R Z2907 u119 119) 120) u128 128),Z4052⟩,⟨Z923,(R u101 Z1935 101),Z3408,Z923⟩⟩,⟨⟨Z184,(R u120 Z1223 120),(R Z2275 u112 112),Z3716⟩,⟨Z502,(R Z1575 u63 63),(R Z2589 u122 122),Z3935⟩,⟨Z748,Z1800,(R u121 Z2944 121),Z4080⟩,⟨Z970,(R u101 Z1995 101),Z3467,Z970⟩⟩⟩,⟨⟨⟨Z35,Z1038,(R u121 Z2102 121),Z3563⟩,⟨Z397,(R (R Z1311 u28 28) u58 58),Z2348,Z3783⟩,⟨Z559,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u120 (R u115 Z2680 115) 120),Z3973⟩,⟨(R u48 Z793 48),(R u37 Z1873 37),(R (R (R Z3206 u94 94) u122 122) u128 128),Z4131⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1081 21),Z2170,Z3620⟩,⟨Z459,Z1384,(R u48 Z2389 48),Z3864⟩,⟨(R Z612 u92 92),Z1727,Z2770,Z4031⟩,⟨Z894,(R u101 (R Z1904 u69 69) 101),Z3321,Z894⟩⟩,⟨⟨Z159,Z1182,Z2253,Z3666⟩,⟨Z479,Z1511,(R u48 (R Z2457 u44 44) 48),Z3915⟩,⟨Z671,Z1760,(R u57 Z2923 57),Z4062⟩,⟨Z927,(R u101 Z1939 101),Z3434,Z927⟩⟩,⟨⟨Z190,(R u120 Z1228 120),Z2299,Z3724⟩,⟨Z506,(R u127 Z1583 127),(R u115 Z2630 115),Z3944⟩,⟨Z757,(R u115 Z1810 115),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4091⟩,⟨(R u115 Z981 115),(R u48 Z2029 48),Z3500,(R u115 Z981 115)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1046 21),Z2124,Z3570⟩,⟨Z404,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2365,Z3817⟩,⟨Z576,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2689,Z3987⟩,⟨Z809,(R u37 Z1879 37),(R (R u127 (R (R Z3258 u119 119) u123 123) 127) u128 128),Z4146⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1108 85),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3641⟩,⟨Z465,(R (R Z1392 u92 92) u123 123),(R u127 Z2420 127),Z3874⟩,⟨(R Z617 u92 92),Z1732,(R u120 Z2792 120),Z4037⟩,⟨Z899,(R u37 Z1908 37),Z3328,Z899⟩⟩,⟨⟨Z174,Z1194,Z2263,Z3690⟩,⟨Z491,Z1518,Z2541,Z3922⟩,⟨(R Z720 u94 94),Z1770,(R u57 Z2927 57),Z4067⟩,⟨Z936,(R u37 Z1959 37),Z3445,Z936⟩⟩,⟨⟨(R Z270 u5 5),(R u57 Z1245 57),(R u101 Z2317 101),Z3756⟩,⟨Z542,Z1587,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3950⟩,⟨Z779,Z1825,(R (R (R Z3103 u92 92) u123 123) u128 128),Z4099⟩,⟨Z995,(R u120 Z2053 120),Z3514,Z995⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1014 u28 28),(R u57 Z2070 57),Z3524⟩,⟨(R Z298 u69 69),(R u121 Z1271 121),Z2335,Z3763⟩,⟨Z547,(R u127 Z1597 127),Z2663,Z3963⟩,⟨(R u48 Z784 48),Z1853,(R u127 (R u121 Z3143 121) 127),Z4111⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1062 85),(R Z2142 u58 58),Z3606⟩,⟨(R Z429 u11 11),Z1341,(R Z2376 u112 112),Z3854⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2710 21) 37),Z4013⟩,⟨Z820,(R u101 Z1889 101),(R u64 (R u48 Z3276 48) 64),Z4165⟩⟩,⟨⟨Z147,(R u21 Z1131 21),(R Z2217 u123 123),Z3653⟩,⟨Z472,(R u21 Z1462 21),(R Z2430 u112 112),Z3896⟩,⟨(R Z642 u5 5),Z1751,Z2804,Z4047⟩,⟨Z920,(R u101 Z1932 101),Z3359,Z920⟩⟩,⟨⟨Z181,(R u120 Z1217 120),(R Z2271 u112 112),Z3712⟩,⟨Z499,Z1559,(R Z2565 u58 58),Z3929⟩,⟨Z740,(R u115 Z1797 115),(R u121 Z2941 121),Z4074⟩,⟨Z967,(R u101 Z1985 101),Z3460,Z967⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1031,(R u121 Z2093 121),Z3547⟩,⟨Z332,Z1288,(R u48 Z2343 48),Z3776⟩,⟨Z556,Z1606,(R u115 Z2676 115),Z3968⟩,⟨Z789,Z1868,(R u64 Z3174 64),Z4122⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1077 21),(R Z2167 u122 122),Z3613⟩,⟨(R u65 Z443 65),(R (R (R Z1366 u11 11) u28 28) u59 59),(R u48 Z2383 48),Z3861⟩,⟨Z602,Z1712,(R u101 (R u85 Z2745 85) 101),Z4020⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1894 101),Z3317,(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨Z155,(R u85 Z1157 85),(R Z2222 u123 123),Z3661⟩,⟨Z476,Z1501,(R u64 (R u48 Z2443 48) 64),Z3906⟩,⟨Z651,Z1755,(R (R u120 (R Z2909 u119 119) 120) u128 128),Z4057⟩,⟨Z924,(R u101 Z1936 101),Z3412,Z924⟩⟩,⟨⟨Z185,(R u120 Z1224 120),(R u37 Z2278 37),Z3718⟩,⟨Z503,(R Z1577 u63 63),(R Z2591 u122 122),Z3937⟩,⟨(R Z749 u11 11),(R u115 Z1801 115),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4082⟩,⟨(R u115 Z971 115),Z2011,Z3489,(R u115 Z971 115)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1039 u92 92),(R u121 Z2106 121),Z3564⟩,⟨Z400,(R (R Z1312 u28 28) u58 58),Z2354,Z3811⟩,⟨Z560,(R (R (R Z1655 u92 92) u94 94) u128 128),(R u120 Z2684 120),Z3975⟩,⟨(R u48 Z795 48),(R u37 Z1874 37),(R (R (R Z3207 u94 94) u122 122) u128 128),Z4142⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1085 21),(R (R Z2191 u44 44) u59 59),Z3633⟩,⟨Z460,(R (R Z1389 u92 92) u123 123),(R u48 Z2391 48),Z3866⟩,⟨(R Z614 u92 92),Z1728,(R Z2777 u56 56),Z4032⟩,⟨Z896,Z1905,Z3322,Z896⟩⟩,⟨⟨Z160,Z1187,Z2257,Z3668⟩,⟨Z481,Z1512,Z2488,Z3916⟩,⟨Z694,Z1761,(R u57 Z2924 57),Z4063⟩,⟨Z929,(R u101 Z1941 101),Z3436,Z929⟩⟩,⟨⟨Z191,Z1235,(R u101 Z2304 101),Z3733⟩,⟨Z509,Z1584,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3946⟩,⟨Z776,(R u115 Z1811 115),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z4092⟩,⟨(R u115 Z982 115),(R Z2034 u56 56),Z3505,(R u115 Z982 115)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1049 21),Z2135,Z3572⟩,⟨Z405,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2372,Z3823⟩,⟨(R (R Z587 u11 11) u44 44),(R u37 (R u1 Z1666 1) 37),(R u120 Z2690 120),Z3989⟩,⟨Z811,(R u37 Z1880 37),(R (R u127 (R (R Z3259 u119 119) u123 123) 127) u128 128),Z4156⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1109 85),Z2197,Z3644⟩,⟨Z466,(R Z1393 u123 123),(R u127 Z2424 127),Z3875⟩,⟨Z619,Z1734,(R u120 Z2793 120),Z4038⟩,⟨Z901,(R u37 Z1909 37),Z3331,Z901⟩⟩,⟨⟨Z175,(R Z1205 u56 56),Z2264,Z3691⟩,⟨Z492,Z1519,Z2557,Z3923⟩,⟨(R Z722 u94 94),Z1774,(R u57 Z2928 57),Z4068⟩,⟨Z941,(R u37 Z1960 37),Z3447,Z941⟩⟩,⟨⟨Z284,(R u57 Z1248 57),(R u101 Z2322 101),Z3758⟩,⟨Z543,(R u127 Z1588 127),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3955⟩,⟨Z780,(R Z1839 u44 44),(R Z3129 u63 63),Z4100⟩,⟨Z1001,(R u120 Z2056 120),Z3515,Z1001⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1015 u28 28),(R u57 Z2074 57),Z3525⟩,⟨Z305,(R u121 Z1274 121),(R u48 Z2340 48),Z3764⟩,⟨Z548,(R u127 Z1598 127),Z2667,Z3964⟩,⟨(R u48 Z786 48),Z1865,(R u127 (R u121 Z3144 121) 127),Z4112⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1064 85),(R (R Z2143 u44 44) u58 58),Z3609⟩,⟨(R u65 Z434 65),(R (R Z1363 u28 28) u59 59),(R Z2377 u112 112),Z3858⟩,⟨Z592,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2719 21) 37),Z4017⟩,⟨(R Z825 u112 112),(R u101 Z1890 101),(R u64 (R u48 Z3280 48) 64),(R Z825 u112 112)⟩⟩,⟨⟨Z149,(R u21 Z1132 21),(R Z2219 u123 123),Z3654⟩,⟨Z473,(R u85 Z1488 85),(R u48 Z2437 48),Z3897⟩,⟨(R Z643 u5 5),Z1752,(R u120 Z2901 120),Z4048⟩,⟨Z921,(R u101 Z1933 101),Z3380,Z921⟩⟩,⟨⟨Z182,Z1219,(R Z2272 u112 112),Z3713⟩,⟨Z500,Z1565,(R Z2567 u58 58),Z3930⟩,⟨(R Z746 u11 11),Z1798,(R u121 Z2942 121),Z4076⟩,⟨Z968,(R u101 Z1986 101),Z3462,Z968⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1036 u92 92),(R u121 Z2096 121),Z3548⟩,⟨Z333,Z1305,(R u48 Z2345 48),Z3780⟩,⟨Z557,Z1609,(R u120 (R u115 Z2678 115) 120),Z3969⟩,⟨(R u48 Z790 48),Z1869,(R Z3183 u58 58),Z4128⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1078 21),(R Z2168 u122 122),Z3614⟩,⟨(R u65 Z446 65),(R (R Z1367 u11 11) u59 59),(R u48 Z2386 48),Z3862⟩,⟨Z604,Z1723,(R u101 (R u85 Z2746 85) 101),Z4026⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1895 101),Z3318,(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨Z156,(R u85 Z1166 85),Z2251,Z3663⟩,⟨Z477,Z1506,(R u64 (R u48 Z2445 48) 64),Z3907⟩,⟨(R Z669 u69 69),Z1756,(R (R u120 (R Z2910 u119 119) 120) u128 128),Z4059⟩,⟨Z925,(R u101 Z1937 101),Z3432,Z925⟩⟩,⟨⟨Z186,Z1225,(R u37 Z2287 37),Z3721⟩,⟨Z504,Z1580,(R Z2592 u122 122),Z3938⟩,⟨(R Z750 u11 11),(R u115 Z1808 115),Z3052,Z4084⟩,⟨(R u115 Z972 115),(R u48 Z2016 48),Z3491,(R u115 Z972 115)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1040 u92 92),(R u121 Z2109 121),Z3568⟩,⟨Z402,(R Z1313 u58 58),Z2361,Z3813⟩,⟨Z564,(R (R Z1656 u94 94) u128 128),(R u120 Z2685 120),Z3978⟩,⟨(R u48 Z796 48),(R u37 Z1875 37),(R (R (R Z3210 u94 94) u122 122) u128 128),Z4143⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1103 85),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3635⟩,⟨Z462,(R (R Z1390 u92 92) u123 123),Z2395,Z3868⟩,⟨(R Z615 u92 92),Z1729,(R u120 Z2790 120),Z4034⟩,⟨Z897,(R u37 Z1906 37),Z3325,Z897⟩⟩,⟨⟨Z161,Z1188,Z2258,Z3670⟩,⟨Z488,Z1513,(R Z2511 u51 51),Z3918⟩,⟨Z697,Z1763,(R u57 Z2925 57),Z4065⟩,⟨(R Z930 u81 81),Z1957,Z3437,(R Z930 u81 81)⟩⟩,⟨⟨Z258,(R u57 Z1239 57),(R u101 Z2310 101),Z3746⟩,⟨Z539,Z1585,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3948⟩,⟨Z777,Z1813,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4097⟩,⟨(R Z983 u81 81),(R u120 Z2043 120),Z3509,(R Z983 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u21 Z1050 21),(R (R Z2138 u44 44) u58 58),Z3574⟩,⟨(R u1 Z411 1),(R (R Z1338 u92 92) u122 122),Z2373,Z3830⟩,⟨(R (R (R Z588 u11 11) u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),(R u120 Z2691 120),Z4001⟩,⟨Z814,(R u37 Z1882 37),(R (R u127 (R Z3260 u123 123) 127) u128 128),Z4157⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1112 85),Z2201,Z3645⟩,⟨Z469,(R u21 Z1449 21),(R u127 Z2425 127),Z3881⟩,⟨Z621,Z1735,(R u120 Z2794 120),Z4039⟩,⟨Z903,(R u37 Z1910 37),Z3337,Z903⟩⟩,⟨⟨Z176,(R Z1206 u56 56),Z2265,Z3696⟩,⟨Z495,Z1553,Z2560,Z3925⟩,⟨(R Z723 u94 94),(R Z1788 u51 51),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4069⟩,⟨Z944,(R u37 Z1962 37),Z3449,Z944⟩⟩,⟨⟨Z287,(R u57 Z1251 57),Z2325,Z3759⟩,⟨Z544,(R u127 Z1589 127),Z2647,Z3956⟩,⟨(R u48 Z781 48),(R Z1842 u44 44),(R u127 (R u121 Z3132 121) 127),Z4103⟩,⟨(R Z1010 u28 28),(R Z2059 u112 112),Z3517,(R Z1010 u28 28)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
