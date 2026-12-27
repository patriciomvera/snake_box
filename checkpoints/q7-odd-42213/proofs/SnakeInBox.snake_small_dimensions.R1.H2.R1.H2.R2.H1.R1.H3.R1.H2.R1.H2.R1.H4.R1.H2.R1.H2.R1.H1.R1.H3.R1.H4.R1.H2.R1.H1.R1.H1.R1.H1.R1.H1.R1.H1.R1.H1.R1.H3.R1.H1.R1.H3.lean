import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2696052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138552827412566) (lf 57349) (lf 57349)) (lf 12685025453) (lf 14027448519) (lf 2023603)) (node (lf 110511187435657) (lf 1482931) (lf 117112082825364) (lf 1157561459784024256)) (node (lf 1302663) (lf 4228341791) (lf 9445746397716005126304) (lf 3260747)) (node (lf 95119098552453) (lf 12027736550504854519879) (lf 62129722662957) (lf 1753174))) (node (node (lf 10000343173) (lf 4228243471) (lf 62128917192781) (lf 140754200477928)) (node (lf 44533509398537) (lf 103366241173652) (lf 549489738181656602) (lf 3277077)) (node (lf 119859250946194) (lf 35738289143856) (lf 130307766132901) (lf 3342691)) (node (lf 1324114368627277863) (lf 44535120453701) (lf 130307497500845) (lf 131951999451166))) (node (node (lf 1122439) (lf 62125695688745) (lf 132505178579145) (lf 68726792364093)) (node (lf 1728659) (lf 12685107379) (lf 123709890978005) (lf 3162411)) (node (lf 35736342700049) (lf 1613893) (lf 9076870068535266394278) (lf 1179664)) (node (lf 26940786647049) (lf 1044949476249731208) (lf 131407143362735) (lf 123157382692916))) (node (node (lf 22541666230281) (lf 132504104607919) (lf 14430150867) (lf 8188182590)) (node (lf 117110136316053) (lf 106115557187765) (lf 122609976598687) (lf 3309887)) (node (lf 1008894837821472912) (lf 125907571875973) (lf 132506789388489) (lf 105563317338136)) (node (lf 385069) (lf 14027432133) (lf 9445818464107210014928) (lf 125357748158536)))) (node (node (node (node (lf 1204357) (lf 138553498501216) (lf 1204357) (lf 1204357)) (lf 11611185293) (lf 14966972615) (lf 1859795)) (node (lf 95117487743109) (lf 1466515) (lf 5839142982) (lf 3227907)) (node (lf 1253401) (lf 106115691405471) (lf 6913040483) (lf 3293521)) (node (lf 125905424130181) (lf 118211393167559) (lf 68726792429645) (lf 1966192))) (node (node (lf 11074117765) (lf 12819243183) (lf 62127843385361) (lf 2056315)) (node (lf 7674566190327676371080) (lf 1564851) (lf 9224371956933029675162) (lf 3293473)) (node (lf 10805829787) (lf 106115691421873) (lf 1062977070778040484) (lf 3260781)) (node (lf 96218610196615) (lf 40136872591368) (lf 1957999) (lf 109962437656616))) (node (node (lf 13355835527) (lf 35737416605713) (lf 123709085524113) (lf 68726725247036)) (node (lf 46732801122323) (lf 9224227824150620029082) (lf 139103322218709) (lf 3326251)) (node (lf 10625612834976808763408) (lf 46734143692805) (lf 9076870067985174806694) (lf 105562780467216)) (node (lf 26391030824968) (lf 181425459019852) (lf 1974385) (lf 109964048269376))) (node (node (lf 79791760605864921497911300) (lf 132504104607917) (lf 14430134419) (lf 141304224751841)) (node (lf 10671562899) (lf 139101174472885) (lf 1004422578034032798) (lf 3195205)) (node (lf 24741763391493) (lf 125908377182341) (lf 128108474212521) (lf 123155503644696)) (node (lf 1433773) (lf 15906480325) (lf 9445818464106941382832) (lf 117661971955796)))) (node (node (node (node (lf 1409359877) (lf 138553901154406) (lf 1409359877) (lf 1409359877)) (lf 15906218125) (lf 16040714383) (lf 16712130791)) (node (lf 9961593105864873607183) (lf 33538661720085) (lf 122609976631495) (lf 3326211)) (node (lf 1677885448) (lf 12819325087) (lf 59930162520101) (lf 3178845)) (node (lf 810742502202318980) (lf 118210990497927) (lf 13429788191944442740780) (lf 98966650126366))) (node (node (lf 7231862348606289805445) (lf 11745419407) (lf 101553901350691461298487312) (lf 1007707)) (node (lf 7674638256168252833928) (lf 4228358203) (lf 68725718605909) (lf 3227941)) (node (lf 8191210140627843104910) (lf 106115557105825) (lf 1892455) (lf 3244399)) (node (lf 11745419399) (lf 128107132035271) (lf 7584211023) (lf 125355600674856))) (node (node (lf 1122313) (lf 62125695639569) (lf 8855446076609906966672) (lf 141304224653501)) (node (lf 46732801122309) (lf 68723570860085) (lf 1135030266232520908) (lf 3309873)) (node (lf 123705863954585) (lf 11953868503918762827780) (lf 128108608659625) (lf 123154966773776)) (node (lf 97318121808009) (lf 14631420108) (lf 62129789829200) (lf 125357211287616))) (node (node (lf 110511187370119) (lf 132503030800529) (lf 50583239802948) (lf 141304224555201)) (node (lf 1302681) (lf 1135012671898730668) (lf 6510313504) (lf 3162439)) (node (lf 55528088969221) (lf 1630279) (lf 136904835670185) (lf 136349643374616)) (node (lf 1417261) (lf 8707854109071898083468) (lf 1007667) (lf 131955623329876)))) (node (node (node (lf 2483200005) (lf 4228259887) (lf 62127843434569) (lf 2023655)) (node (lf 113811198713999) (lf 32988905898004) (lf 1794139) (lf 3211535)) (node (lf 10805780617) (lf 35738356260913) (lf 59380406698020) (lf 3318163)) (node (lf 1368103) (lf 127008023044231) (lf 139104396091565) (lf 117658348077086))) (node (node (lf 4764803079) (lf 16040452239) (lf 132506252353743) (lf 138555311210682)) (node (lf 10403094675) (lf 4228341811) (lf 68725718556749) (lf 3211559)) (node (lf 53328528793625) (lf 1153027620231151776) (lf 56631426072614) (lf 3252619)) (node (lf 1035923583082487942) (lf 1044949476249747652) (lf 13503521126143398363182) (lf 105565196386356))) (node (node (lf 40134925950983) (lf 91882494649641645491191824) (lf 5704933395) (lf 1153060609606779068)) (node (lf 117108257235091) (lf 68723570810925) (lf 123710025162959) (lf 3309885)) (node (lf 106113677861009) (lf 125907840344261) (lf 136904835915977) (lf 1245208)) (node (lf 8560081976655523119240) (lf 7315529805) (lf 132507057856721) (lf 138551351017536))) (node (node (lf 110510650499205) (lf 1466419) (lf 117112149942421) (lf 141303419248833)) (node (lf 1761433) (lf 4362592315) (lf 141302345474209) (lf 3342663)) (node (lf 10773132750418941878276) (lf 47833655336967) (lf 9150666052578913616040) (lf 1474612)) (node (lf 4094009381) (lf 7449731143) (lf 67076786634802) (lf 125358687682646))))) (node (node (node (node (node (lf 155655) (lf 125359358771296) (lf 155655) (lf 155655)) (lf 11879686285) (lf 14966989007) (lf 2056419)) (node (lf 110512261177481) (lf 12550840499) (lf 990909030104334484) (lf 3162371)) (node (lf 1761439) (lf 4228243487) (lf 1153045214564843680) (lf 3293515)) (node (lf 125905692598437) (lf 12027664488512367419398) (lf 68727060930637) (lf 1835104))) (node (node (lf 11074084997) (lf 7449600047) (lf 53331750395921) (lf 17181909238)) (node (lf 44533509529617) (lf 99517749035156) (lf 14967087323) (lf 3326229)) (node (lf 1302559) (lf 35738289143840) (lf 128108474179749) (lf 3178861)) (node (lf 1324114368224616454) (lf 44535120453641) (lf 1080994217999302828) (lf 138549069316126))) (node (node (lf 11208302727) (lf 62126769446959) (lf 132506252353741) (lf 68727664902236)) (node (lf 1220629) (lf 12685107355) (lf 139103322218715) (lf 3195179)) (node (lf 53328528744465) (lf 46734412161093) (lf 8781695141208057757862) (lf 86871082516496)) (node (lf 26391030841380) (lf 647245) (lf 131957436235982) (lf 125356405981236))) (node (node (lf 40133852274697) (lf 106114751766697) (lf 14698586323) (lf 999486)) (node (lf 117110136283269) (lf 139101174472891) (lf 1008928926708973726) (lf 3326271)) (node (lf 1008911880453079192) (lf 125908377247941) (lf 132506789388457) (lf 109961363914776)) (node (lf 483373) (lf 14832771277) (lf 9445818464107210014896) (lf 126457259802696)))) (node (node (node (node (lf 1204359) (lf 126459138850916) (lf 1204359) (lf 1204359)) (lf 15906218149) (lf 16040714439) (lf 1859763)) (node (lf 112711552835717) (lf 1482805) (lf 712786) (lf 3252619)) (node (lf 18143619751945) (lf 12953575599) (lf 194620404039779) (lf 3342673)) (node (lf 99517413499013) (lf 127007486189767) (lf 68726792429613) (lf 2031736))) (node (node (lf 11074183301) (lf 11879702671) (lf 62128917192721) (lf 1024123)) (node (lf 7674638247921714299016) (lf 1564839) (lf 1810525) (lf 3326241)) (node (lf 10805829775) (lf 106115691421857) (lf 1044961022799544484) (lf 3309933)) (node (lf 127005338443943) (lf 43985364631560) (lf 7584211047) (lf 116559507521576))) (node (node (lf 1368199) (lf 62126769446957) (lf 132505178546321) (lf 141304224768189)) (node (lf 29138736029701) (lf 1548349) (lf 139103322218701) (lf 3178801)) (node (lf 10625756950164884619280) (lf 55530236715013) (lf 132506789404901) (lf 109960827043856)) (node (lf 97318121824421) (lf 1695949) (lf 62129856946257) (lf 116561118134336))) (node (node (lf 92918464454791) (lf 132503030833297) (lf 1744981) (lf 141304224751809)) (node (lf 1253523) (lf 139101174472877) (lf 1843297) (lf 3227973)) (node (lf 55528357437477) (lf 954875284611965060) (lf 136905372803273) (lf 125354526933016)) (node (lf 1532077) (lf 15906611405) (lf 9445818463007429755056) (lf 123159530176596)))) (node (node (node (node (lf 2483101701) (lf 138554572243056) (lf 2483101701) (lf 2483101701)) (lf 8707709976289488437388) (lf 8781650092566125265038) (lf 16712130775)) (node (lf 9961593105864873598982) (lf 32988906012708) (lf 135804653068487) (lf 3350935)) (node (lf 2147688456) (lf 12819226783) (lf 55531981545509) (lf 3277149)) (node (lf 1026915284316102788) (lf 127007083520135) (lf 139104396091621) (lf 105563719991326))) (node (node (lf 1105927) (lf 16040452263) (lf 123709085573321) (lf 1007675)) (node (lf 1204243) (lf 4094124083) (lf 53332555767885) (lf 3309861)) (node (lf 1318945) (lf 141300197728417) (lf 61029808136231) (lf 3285391)) (node (lf 15503581351) (lf 114912455614601) (lf 7584210991) (lf 126455112319016))) (node (node (lf 13745036271623) (lf 62126769446929) (lf 1728595) (lf 141304224522429)) (node (lf 10182981044251920580612) (lf 35738221977645) (lf 1135028616763703500) (lf 3326257)) (node (lf 106113677910161) (lf 11953940561512800755716) (lf 136905372803303) (lf 125353990062096)) (node (lf 128104447385737) (lf 1679437) (lf 62129789829168) (lf 126456722931776))) (node (node (lf 110512261111943) (lf 132504104607889) (lf 50583239802900) (lf 141303956250849)) (node (lf 14429708441) (lf 1135011022429913260) (lf 6510215200) (lf 3211591)) (node (lf 29140078338053) (lf 47834058006599) (lf 8855486620552901755048) (lf 138548666662936)) (node (lf 3288703013) (lf 1695823) (lf 811091) (lf 136353669906516)))) (node (node (node (lf 4630683653) (lf 7449485359) (lf 62128917192783) (lf 2023639)) (node (lf 783713206245908614) (lf 99517816152213) (lf 6241869907) (lf 3244303)) (node (lf 87971199090824) (lf 35738356260897) (lf 55531914428452) (lf 3162467)) (node (lf 56628003282983) (lf 963883583378350214) (lf 132507057627309) (lf 123155906297886))) (node (node (lf 4765048839) (lf 8781505959783715618958) (lf 123709085573265) (lf 2072701)) (node (lf 12013707411) (lf 4228341787) (lf 12839366271999406669900) (lf 3227943)) (node (lf 35736342749201) (lf 9445602264933595480224) (lf 60480052314150) (lf 3187075)) (node (lf 1384489) (lf 936859236700815496) (lf 132507192058063) (lf 109963242962996))) (node (node (lf 22541666164741) (lf 106114751783081) (lf 6107619411) (lf 1139548160517701820)) (node (lf 117110136283283) (lf 11658630518499585720364) (lf 123710025162911) (lf 3326269)) (node (lf 123705863905425) (lf 112713432342661) (lf 136904835915945) (lf 86871619387416)) (node (lf 1044928033423917192) (lf 6241755205) (lf 132507057856689) (lf 116561655005256))) (node (node (lf 110511187370117) (lf 3959857203) (lf 121510330671253) (lf 1157563659344281824)) (node (lf 1302675) (lf 35738356146207) (lf 1153045214564942032) (lf 3162443)) (node (lf 10773348923201055662084) (lf 56629748359175) (lf 1941613) (lf 1572928)) (node (lf 7315234853) (lf 5302181903) (lf 2056439) (lf 126458199326806))))) (node (node (node (node (node (lf 141838207991812) (lf 126458870415456) (lf 141838207991812) (lf 141838207991812)) (lf 15906250925) (lf 16040730831) (lf 2056403)) (node (lf 110512261243017) (lf 12148170899) (lf 120960574849172) (lf 3187075)) (node (lf 1761415) (lf 11732417495893935505438) (lf 1153045214430625952) (lf 3342667)) (node (lf 99517145063557) (lf 12027736546106405347334) (lf 68727060930605) (lf 1867876))) (node (node (lf 13221568645) (lf 4058562945784431820814) (lf 62128917192777) (lf 16712122600)) (node (lf 1771031555610981269512) (lf 846776247694688404) (lf 16846135515) (lf 3211553)) (node (lf 34636831121435) (lf 35738289045536) (lf 130307497435301) (lf 3195245)) (node (lf 1324114368627269638) (lf 44535120437257) (lf 1135039063399170220) (lf 98967321215016))) (node (node (lf 13355786375) (lf 35737416605737) (lf 123709085556881) (lf 68727664902204)) (node (lf 29138736029715) (lf 16845873339) (lf 139103053766869) (lf 3244331)) (node (lf 53330676293657) (lf 55530505183301) (lf 9076843046387410583718) (lf 92368640737296)) (node (lf 22542538801160) (lf 745549) (lf 131957436039342) (lf 126455917625396))) (node (node (lf 40134926016521) (lf 132503030833321) (lf 14295916691) (lf 901182)) (node (lf 810731505810817156) (lf 139100906021045) (lf 1008928926708908190) (lf 3350935)) (node (lf 1351717) (lf 117111747289221) (lf 136904835899593) (lf 116558433779736)) (node (lf 483375) (lf 15906513101) (lf 8892402629997261095088) (lf 131954818023496)))) (node (node (node (node (lf 9798992004) (lf 131956697071716) (lf 9798992004) (lf 9798992004)) (lf 12684992653) (lf 13893165199) (lf 1728691)) (node (lf 112161729912964) (lf 33538661834773) (lf 5839142982) (lf 3260675)) (node (lf 17593863929864) (lf 12953575583) (lf 15504023779) (lf 3162451)) (node (lf 125906229502117) (lf 113812943986823) (lf 13429734148748914294828) (lf 2064508))) (node (node (lf 13221666949) (lf 16040468655) (lf 101553310987325458780586000) (lf 8389615707)) (node (lf 7674638256168252850316) (lf 135252682358950) (lf 53332555817045) (lf 3178789)) (node (lf 14966595743) (lf 106115691323553) (lf 1062975421309026468) (lf 3342701)) (node (lf 11342766215) (lf 43985364615176) (lf 62129856897103) (lf 117659019165736))) (node (node (lf 1630343) (lf 35737416572945) (lf 132506252353681) (lf 139105067180253)) (node (lf 46730922074117) (lf 35738222026805) (lf 139103053717709) (lf 3211569)) (node (lf 10625756967207516225552) (lf 55531042086981) (lf 136904835916005) (lf 116557896908816)) (node (lf 92919941079177) (lf 1794253) (lf 62129856946225) (lf 117660629778496))) (node (node (lf 110510650499207) (lf 106114751733905) (lf 51132995624981) (lf 141304224686305)) (node (lf 14429659283) (lf 139100905971885) (lf 53332555735073) (lf 3293509)) (node (lf 29139809902597) (lf 1026932878649892996) (lf 136905372803241) (lf 126454038577176)) (node (lf 1532079) (lf 14832738445) (lf 1007715) (lf 125358553464916)))) (node (node (node (lf 4630585349) (lf 1433647) (lf 1712209) (lf 2040055)) (node (lf 96217938927759) (lf 32988906012692) (lf 14967038151) (lf 3178761)) (node (lf 17593863929864) (lf 864796144299262110) (lf 59930162274341) (lf 3293533)) (node (lf 1026919682362613892) (lf 127008023109831) (lf 132507057823949) (lf 109961766567966))) (node (node (lf 1006706695) (lf 12819226767) (lf 132505178595529) (lf 16980599003)) (node (lf 369322658980069395) (lf 4094124059) (lf 68725987057749) (lf 3326245)) (node (lf 18144022437905) (lf 869299194305052832) (lf 60480052543558) (lf 3309935)) (node (lf 127005338427527) (lf 128106595147913) (lf 7449927759) (lf 131952670539816))) (node (node (lf 22541666164743) (lf 91880723694654925561987088) (lf 5839167571) (lf 1153060609606910172)) (node (lf 10182981059645083369476) (lf 68723839311925) (lf 123710025195735) (lf 3227955)) (node (lf 123705863954577) (lf 11953940565911115702276) (lf 132506789404873) (lf 126453501706256)) (node (lf 792726454291169416) (lf 5436448837) (lf 62129789599792) (lf 131954281152576))) (node (node (lf 84122371432581) (lf 8855301943827497320616) (lf 46734747664404) (lf 141303956250817)) (node (lf 1253511) (lf 1564735) (lf 53332488618016) (lf 3227975)) (node (lf 55528894341157) (lf 56630151028807) (lf 9150634525732254580904) (lf 1294366)) (node (lf 4094042157) (lf 5436465223) (lf 811059) (lf 138552693194836)))) (node (node (node (lf 4630814725) (lf 4228243495) (lf 53331750395977) (lf 2039929)) (node (lf 927828394321764486) (lf 103915996881045) (lf 8255152219) (lf 3293455)) (node (lf 102265185853586) (lf 35738356162593) (lf 59380406452260) (lf 3228003)) (node (lf 56627600613383) (lf 1035945575865442438) (lf 139104127590605) (lf 125354929586206))) (node (node (lf 315272865576452103) (lf 1450033) (lf 132505178595473) (lf 68727732019293)) (node (lf 1269907) (lf 8254906427) (lf 12839492374438441861196) (lf 3309863)) (node (lf 53328528793617) (lf 1153027620231053472) (lf 128108608413863) (lf 3219847)) (node (lf 26940786663461) (lf 1044945627757707400) (lf 132507192058031) (lf 116560312827956))) (node (node (lf 40133852209157) (lf 132503030849705) (lf 5839151123) (lf 1153060608667254972)) (node (lf 99516071190661) (lf 11658900736126696767532) (lf 123710025097375) (lf 3211583)) (node (lf 123708011454617) (lf 125908377215173) (lf 128108608430249) (lf 92369177608216)) (node (lf 1044931881915957384) (lf 7315497029) (lf 141303419347153) (lf 117661166649416))) (node (node (lf 110512261111941) (lf 3557187603) (lf 120960574963908) (lf 1157563659344281792)) (node (lf 14429708435) (lf 4362592303) (lf 1013431976714698912) (lf 3195211)) (node (lf 10773348927599370608644) (lf 56630687948871) (lf 68727060930661) (lf 1638472)) (node (lf 7315365933) (lf 7449731087) (lf 2023651) (lf 131955757547606))))) (node (node (node (node (node (lf 1106053) (lf 131956428636256) (lf 1106053) (lf 1106053)) (lf 12684992677) (lf 14027448463) (lf 2056371)) (node (lf 7379382255801213173892) (lf 1532083) (lf 1761367) (lf 3195139)) (node (lf 963857191877623942) (lf 12953575611) (lf 1859683) (lf 3211601)) (node (lf 125906229469349) (lf 12027736550504854511622) (lf 62129722466349) (lf 1884262))) (node (node (lf 10000375941) (lf 11879702695) (lf 53331750363153) (lf 17181909224)) (node (lf 6493974569610265067656) (lf 103366241058964) (lf 14832853147) (lf 3244321)) (node (lf 17594266632206) (lf 35738154827808) (lf 1062977070778040516) (lf 3244397)) (node (lf 11745435815) (lf 43985364631620) (lf 1135037413527748780) (lf 105564391079976))) (node (node (lf 1171591) (lf 62125695672361) (lf 132506252353737) (lf 68727664771132)) (node (lf 46730922074131) (lf 16845889723) (lf 123709890928845) (lf 3309867)) (node (lf 53330676293649) (lf 55531042054213) (lf 9076870068535266164902) (lf 98965710602256)) (node (lf 26391030841352) (lf 745551) (lf 131407076245678) (lf 131953475846196))) (node (node (lf 40134926082057) (lf 106114751766673) (lf 14698602707) (lf 141304224751857)) (node (lf 954846693886673028) (lf 106115557138605) (lf 1008928926440472734) (lf 3178821)) (node (lf 29140078370853) (lf 125907840311429) (lf 136904835899561) (lf 117657945423896)) (node (lf 163831125229612) (lf 14832738501) (lf 9445818464107209818288) (lf 138551887888456)))) (node (node (node (node (lf 1089541) (lf 138553766936676) (lf 1089541) (lf 1089541)) (lf 15906349229) (lf 16040845519) (lf 1126035161941164210)) (node (lf 9961593097067841052678) (lf 29140480991253) (lf 712774) (lf 3293443)) (node (lf 2147688468) (lf 106115691307167) (lf 1876069) (lf 3277139)) (node (lf 125906229436549) (lf 127008023060679) (lf 13429788193594314162220) (lf 92369580261406))) (node (node (lf 13221798021) (lf 12819226791) (lf 101553901283135817486237712) (lf 8389615675)) (node (lf 7674638256168252850312) (lf 1531963) (lf 68725987057755) (lf 3195173)) (node (lf 14966579343) (lf 141300197744817) (lf 1062977070777794724) (lf 3211631)) (node (lf 15503532199) (lf 128106595147973) (lf 62129856897071) (lf 123156577386536))) (node (node (lf 13356032135) (lf 62126769446953) (lf 8855378520966094717072) (lf 139105067180221)) (node (lf 46732801155093) (lf 68723839311931) (lf 1008927827197329612) (lf 3244337)) (node (lf 106113677910169) (lf 55531042021381) (lf 128108608659657) (lf 117657408552976)) (node (lf 128104447402149) (lf 1794255) (lf 62129856716849) (lf 123158187999296))) (node (node (lf 92919001325703) (lf 132504104607913) (lf 51132995510293) (lf 141304224686273)) (node (lf 10671562887) (lf 864795044787683500) (lf 6510313552) (lf 3342661)) (node (lf 55528894308389) (lf 1026937276964839556) (lf 132506789159081) (lf 131951596797976)) (node (lf 12483674284) (lf 15906480269) (lf 1007699) (lf 126458065109076)))) (node (node (node (lf 4630618117) (lf 3288719399) (lf 53331750412361) (lf 16577781975)) (node (lf 113810124972175) (lf 29140413874196) (lf 1108007568553951430) (lf 3162383)) (node (lf 10805780629) (lf 1581121) (lf 59380406698052) (lf 3342685)) (node (lf 1026919682631049348) (lf 127007486173319) (lf 139104396091597) (lf 116558836432926))) (node (node (lf 2617319431) (lf 16040583343) (lf 114912858284177) (lf 16980598971)) (node (lf 1220755) (lf 8254890043) (lf 68725987057741) (lf 3162407)) (node (lf 35736342749209) (lf 1153027620231151792) (lf 60480052543526) (lf 3342703)) (node (lf 15503515783) (lf 128106595131529) (lf 7449927727) (lf 138549740404776))) (node (node (lf 40133852209159) (lf 91882494582086001678942224) (lf 6107603027) (lf 1153060609606910140)) (node (lf 99516071190675) (lf 68723839311917) (lf 123710025195679) (lf 3178813)) (node (lf 123708011454623) (lf 117111747322053) (lf 132506789404841) (lf 131951059927056)) (node (lf 1044931881915957412) (lf 6241787981) (lf 62129655382064) (lf 136352327729216))) (node (node (lf 92918464454789) (lf 8855234388183685070992) (lf 50583239688212) (lf 141303956119745)) (node (lf 14429659271) (lf 35738356244511) (lf 123710025212065) (lf 3293511)) (node (lf 55528894275589) (lf 56630687899719) (lf 9150666052579047833768) (lf 1376296)) (node (lf 7315267629) (lf 7449747535) (lf 679987) (lf 123159664394326)))) (node (node (node (lf 9463472261) (lf 7449468967) (lf 62127843418185) (lf 140754200477928)) (node (lf 927837191354310790) (lf 103366241173668) (lf 6241869851) (lf 3178773)) (node (lf 119857371898002) (lf 35738221944865) (lf 130307766132933) (lf 3309923)) (node (lf 1324083581899038726) (lf 1646665) (lf 139104127590573) (lf 126454441230366))) (node (node (lf 9597689991) (lf 35737416622121) (lf 123709085556937) (lf 68727731888189)) (node (lf 1466515) (lf 12819341499) (lf 12839492372788973043788) (lf 3326247)) (node (lf 53330676293663) (lf 1153027620096835744) (lf 9076870068535266394310) (lf 83572547584016)) (node (lf 22542605918217) (lf 1044949476249747592) (lf 132507191861423) (lf 117659824472116))) (node (node (lf 40134925950981) (lf 106114751783057) (lf 12470404365078758055954) (lf 999534)) (node (lf 117108257235077) (lf 11658900734477227950124) (lf 122610245099679) (lf 3277119)) (node (lf 123708011454609) (lf 117111478853765) (lf 136905372803301) (lf 98966247473176)) (node (lf 1044931881915941000) (lf 7315628109) (lf 132507057660081) (lf 123158724870216))) (node (node (lf 92919001391241) (lf 1378133375302656018) (lf 120960574963860) (lf 1157563658807279808)) (node (lf 1761427) (lf 4362592287) (lf 1153045214564941984) (lf 3244363)) (node (lf 99517413531813) (lf 56630687883271) (lf 62129722662989) (lf 1736788)) (node (lf 11879686309) (lf 495439944778039310) (lf 2023635) (lf 136353804124246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x122240ac3770911 0x18ac331481786fa 0x206e22a848a9033 0x20762be83470a39) (w 0x3240fc5ef0cc5 0xa52410c07100f6 0x16c0024823819e 0x182c2a0482580aa)) (q (w 0x16ac33048278c02 0x164c016836c9053 0x18d432a847d08fe 0x2e408e482b88c6) (w 0x20be0318112905b 0x20c626e84d707a1 0x11fa419c5f70915 0x3241ac6550c0a))) (q (q (w 0x191a41bc0d701ba 0x3bc00648398c56 0xd7c24040e981d2 0x1f3a41dc0e301df) (w 0x1f6241ec66b0cd2 0x20f641e88090cee 0xc26184830f03dd 0x11fa187c5090a69)) (q (w 0x1cf437e483f81c2 0x1ca639987289083 0x210e0ae814f0f35 0x189a422c73d0d85) (w 0x15a429348478ae2 0x212e315865e9093 0x1224426c5ef0cbd 0x21461ab847c909f)))) (q (q (q (w 0x189a429c62b0cc1 0x5fc0f748558ad6 0x1de4070877e90af 0x216e13181ee90b3) (w 0x141242ec3570909 0x17c432f485f888e 0x218e2c9865c90c3 0x1752432c6070cad)) (q (w 0x1c6438148678b56 0x21a60f383c90d8e 0x188a435c6130c45 0xa14150486d8c2a) (w 0x36c006486f81b6 0xfec1fe884e90e3 0xff6137833687f7 0x1962439c2e90cb1))) (q (q (w 0x1a4c36448758596 0x118423f46c983ce 0x13e02781da90ef 0x7ba43cc5f50a35) (w 0x16ac332487b8c6e 0x21fe14082a090fb 0x22061de83e1077d 0x32441c1ff03dd)) (q (w 0x5743dc48858512 0x142428d48878f82 0x222e2bd865c9113 0x198a446c6310cc5) (w 0x18d4254488f8be2 0x224e2fb84749123 0x171a363c6c703cd 0xfa42f048958816))))) (q (q (q (q (w 0x128c1f383d0912f 0x226628185050812 0x226e2cc82650bd5 0x3244ec81f0915) (w 0x77244fc0f501d6 0x1f72450c56f04de 0x21c2451c3950716 0x364006487181c6)) (q (w 0x93c19248a581be 0x8f40998326914f 0x22ae31586449153 0x20e2456c24d0e85) (w 0xd7429548af85aa 0x22ce23183d09163 0x3245ac5f70529 0x210439748b7816e))) (q (q (w 0xc92420c5b90792 0x22ee09f88b985fe 0x1a2245ec0650e7d 0xbb40f748bf8e72) (w 0x230e01581909183 0x2302462c4ab0905 0x231e15088c185ca 0xf2400288bf0dfd)) (q (w 0x23261638638917f 0x1462465c7390dfd 0xa0415148cd8bda 0x23462ce8526919f) (w 0x146a469c2cb0541 0x1a4c34848d582de 0x1a4e2f985168d23 0x16e433048d788e2)))) (q (q (q (w 0x236e03c83c091b3 0xbd446ec6290cc5 0x23860b781c291bf 0x183a471c62b0c85) (w 0x5bc28e48e58c6a 0x23a6165833a91cf 0x169c2f482050bc1 0x19c1d548eb8bc2)) (q (w 0x71a477c42511db 0x10ac27948f1849e 0x23d62f7847291e7 0x12d447bc2d50c8d) (w 0x1b140f348f98c56 0x14344868b0d8b 0x1a2c344800491f7 0x23fe2fb847291fb))) (q (q (w 0x8be1178227066d 0x169a480c8ff052d 0x240e2f185e907ca 0x44a482c4150bd1) (w 0xbc0c8490780c2 0x242e03383a89213 0x24363dd83470f85 0x1a1a487c6c90e6d)) (q (w 0x16e4002872f0e7a 0x244e1ee86429223 0xa7a469c0c311a5 0x19c0e349158502) (w 0x24660d581ee922f 0x246e3bc80cf08ed 0xdaa48ec18d1229 0x17c414a491f87d2)))))) (q (q (q (q (q (w 0x23dc16a80cf1243 0x11cc2f7864291ef 0x24960d787a89247 0x1dea493c5ed0a2d) (w 0x1bfc1e449298cea 0x24ae17081ee8dff 0x24b623885ef0c8d 0x6421b5c02f06d5)) (q (w 0x224c14b492f840e 0x24ce06782969263 0xa8249ac02b0541 0x199c3104937840e) (w 0x24ee0a2877a9273 0x1d1249ec0cf0ef1 0x209249fc06700c6 0x14a2344c68b0d12))) (q (q (w 0x1a0c002468b8b3e 0x19c0e246838d0a 0x209609c81128d0b 0x43a4a0c2870591) (w 0xbe448749438186 0x197c33182230b72 0x251e255847e928b 0x252626684c507a1)) (q (w 0x32463c281118d 0xda4295494b88ca 0x19c12787e4929b 0xbc006494f864e) (w 0x254e033811292a3 0x4524aac57d0c85 0x5bc0e249578196 0x256e2f8864692b3)))) (q (q (q (w 0xdc4247495d852a 0x2586033895892bf 0xa2623282890c1d 0x1e224b1c4af09e1) (w 0x24242934965849e 0x259e1c787809213 0x191a4b4c13f09e1 0x1b0c0f3496b896a)) (q (w 0x243c2dc46c38e7a 0x25b61fb85cb121f 0x25be1b8848f0f01 0x19124b8c4b50efd) (w 0x46a4b9c58505b2 0xb9c4954975810a 0x25de10382f09257 0x25e60f481ed05e1))) (q (q (w 0x11d24bdc5b30cbd 0xd04242497d8bde 0x26062bd85d292ff 0x198a4c1c4610901) (w 0x17d428c498585fe 0x123a4c4c297130f 0x17cc29a498b86ee 0x2dc073498d891a)) (q (w 0x181c0ff829e931f 0xeaa4c8c2050cae 0x16ac32f49938852 0x79c42286b8932b) (w 0x19cc3104845834a 0x7a40f58314932f 0x240038106862b 0x266e33b886a9333))))) (q (q (q (q (w 0x125a178c2bf05e1 0x24d448a499d89b2 0x125a4cfc281126b 0x324d0c46709aa) (w 0x17b432149a381fe 0x1d2a4d3c517134b 0x14da4d4c06700c2 0x1cf437449ab8a12)) (q (w 0xa0c0c9829e8dd3 0x102c2e241eb83d6 0x16d42db8868935b 0x15662ac8624935f) (w 0x37408d80230545 0x26ce2d585349363 0x14124dac5ab0ba5 0xc224dbc4cb087e))) (q (q (w 0x26e619c833f04d2 0x140a4ddc4db0a05 0x19124dec43909b2 0xdc42a449bf8afa) (w 0xbd440c49c18b52 0x27162be851c9387 0x18924e3c4ab0909 0x189a4e4c6110a9a)) (q (w 0xafc4bb49cb8aa6 0xeb24bbc2a30542 0x273e03289cd8852 0xce419f82670611) (w 0x25604a823a93a3 0xc1c185826903dd 0xab24e9c339067e 0x132407349d58366)))) (q (q (q (w 0x7ba4ebc6710cb2 0xd0428d49d9860e 0x27762c9865693b7 0x1512441c2291105) (w 0xa0c44149df808a 0x278619f82a1054e 0xeb24f1c0e10901 0x1a4400249e58682)) (q (w 0x152c30b85448d23 0x1941d649e78a1a 0x27ae130892a93d3 0xcf44f6c30b1255) (w 0x63c15149ef867e 0x27ce11982ac93e3 0x2752433c42910cd 0xe4c1df49f58c32))) (q (q (w 0x24de49b82a293ef 0x27e6127824d0ead 0xab24fdc4f90235 0x142429c49fd85ea) (w 0x2612500c37713ff 0x7fc13a4a038c56 0x281e1ae8192940b 0x1fc2504c67710d9)) (q (w 0xefa505c74d04a2 0xcf2506c4470aaa 0xab2507c1570612 0x10a439f4a118096) (w 0x2856264847e9427 0x285e17582e303dd 0x28660f481ed05e5 0x1f5250dc0250901))))))) (q (q (q (q (q (q (w 0x283250ec74904a2 0x232c3754a0d8726 0x274a465c3530792 0xcfa4f7c9ef13d6) (w 0x14b250fc2e704d2 0xce2510c6550c06 0x19624f0c2e913c2 0x8240c94a2390f6)) (q (w 0x184c30f4a258052 0x28a630a8620944f 0x1562515c6130c49 0xbb44c845598c22) (w 0x27460a989d09323 0x12347c68f0009 0x1a3400246878d0e 0x79e36081e6800b))) (q (q (w 0xf2213fc6d504fd 0x1bf41e4468d8df6 0x1b5638083c88d83 0xf2237dc7030791) (w 0x1c3c22f43c98e0a 0x117e386845e8dfb 0x142a380c71d0a15 0x1c7c28547038e42)) (q (w 0x142e38d850a8e0b 0x1ada34bc73b0d2d 0x1cec37846b78e76 0x79e39d81e68de3) (w 0x117a346c73b0d19 0x1cec285445f8e76 0x1abe39e86ae8a17 0x1a1a386c73d0e49)))) (q (q (q (w 0x1cf436046878e7a 0x1ac639c86b08d83 0x1baa35dc7390d75 0x1ce437a46eb8e72) (w 0x9fe39c827e8deb 0x12380c7390e01 0x1ccc36a40058e66 0x1a7638c869c8dab)) (q (w 0x1bb2354c7190d51 0x1c6437b46ed8e32 0x1c2638c87088def 0x1a3a387c7190e29) (w 0x1c6437d468f8e32 0x1b8e37286e28df7 0x1afa35ac6e50d69 0x1b9435146bf8dca))) (q (q (w 0x1b6e37286da8d47 0x1b4a355c6e50d55 0xf3441546d38dca 0x1c560b789888dcb) (w 0x1c660b788790525 0x1214232835f0019 0x1e3238dc4c908fe 0x9ec47d471d85aa)) (q (w 0xa540b6871f84fa 0xd741e047218532 0x64a392c4470ac2 0x1cce15189370046) (w 0x158422383610781 0x1cee4c382928e73 0x6bc39ec6190a89 0x168c10786589057))))) (q (q (q (q (w 0x12141f4860510f3 0x261e264883508fe 0x324c4c2ff0645 0x15bc1df4a2d81be) (w 0xf744344a2f888e 0x28c628c851b03ee 0x28ce3dd83770f89 0x117451ac37911f9)) (q (w 0x1f1251bc48b091e 0xc9251cc7c70b56 0x3d4006425384a6 0x28f60c282a29477) (w 0x20fa43cc8790ca9 0x5bc149494b9296 0x97c13389d8947f 0xcf24ecc33f0672))) (q (q (w 0x285c12f8a418616 0xd042414a4393b2 0x291e2f88a3e948b 0x16a43304a49937e) (w 0x180c31485491497 0xa0c015829e949b 0x8a40f781eb83d6 0x278419f83391322)) (q (w 0x278637383509323 0x146428b868d02e2 0x29461278326949f 0x22fa4d2c9a50a31) (w 0xeb2529c45908ae 0xba43bd4a55884a 0x296621084f494af 0x17cc15381650a35)))) (q (q (q (w 0x296e23b84710186 0xfac52ec20b0b45 0x180432b8659053e 0x224c14a4a5f8bf6) (w 0x1964102887a94c3 0x67447d42058cba 0x16a42e9487b8336 0x2646174899094c7)) (q (w 0xa84015820b0325 0x197432c8607053e 0x5940cc81c294cb 0xa0448a8a67855a) (w 0xa0c0f582a094d3 0x99c12f81ee83d7 0x106c21083c894d7 0x197a537c4f314db))) (q (q (w 0x173c5368a718c62 0x29d62bf85d094e7 0x29b433086330d91 0xb7a53bc88d0b9e) (w 0x29a216fc1e70dae 0x1cac2c84a698c36 0x115c2394a798df6 0x29a61868a6894f7)) (q (w 0x43a53ec6330cc5 0x12b42384a7f8266 0x2a0e09983389503 0x43a542c4ad09e1) (w 0x294c23a4a87818e 0x2a262598a5894a7 0x1dd2545ca6b0669 0x1e0449d813914d2)))))) (q (q (q (q (q (w 0x1600286a094d3 0xd42350c4ab09e1 0x2a3628b851902e2 0x12fa547c9430541) (w 0x2a3a548c68d0e22 0x29a65348a8f8502 0x2142549c02f06d9 0x38c23f4851899a)) (q (w 0x26ce28489b2952b 0x72454bc5150bad 0x2a660338425075a 0x24ec16583270ef5) (w 0xeb2534ca6905d2 0xc1254dc067068e 0x40c3ba4a9d8c66 0xcd2550c139153f))) (q (q (w 0xc043314aa3861a 0x2a9e02a8112954b 0x1dd2554c0d50221 0x4cc09c893b1546) (w 0x1b22555ca69047a 0x29cc53b865f057a 0x1e4a539c4f30b9e 0x9045394a778206)) (q (w 0x30c4624a73848e 0xeb408a84f50682 0x29a2462c067084a 0x29ca555caab14e6) (w 0x29a455582e91276 0x29ce5508a7294d3 0x1fb4555c62b137d 0x1b5c16d4aad8fea)))) (q (q (q (w 0x29b2558c1e7155f 0x13d431682b70d92 0x2692559c6490c86 0x2aba55ac57d096a) (w 0x108431682b70d1a 0x175c32486430836 0x12d455a857d02d6 0xc5c1458785056f)) (q (w 0x2abe5398a690f1a 0x293e2f6862d149d 0xb6c55bc2b11031 0x15240cc81c302d6) (w 0x14243f78617071e 0x1b6c3738a8d0a0e 0x190c2578a6d0d1a 0x10842d48a4f137e))) (q (q (w 0x175c2e987db0836 0x1fd43f6857d1532 0x29a41458317155e 0xadc3e84a8d94e6) (w 0x88c5594aaf828a 0xadc0b585d3064a 0x1e1425a8ab50afa 0xade145878d155e)) (q (w 0x2acc557c4af14dd 0xb3c16b82230d92 0x51419383250ba6 0x1fd43f687cb0afa) (w 0x29a45398a8d056e 0x1b2455b89be856f 0x9042358a6d149e 0x13cc20d857d048e))))) (q (q (q (q (w 0x15f455984af096e 0x231412082470f1a 0x29a43c284611542 0x16c1a848c5856e) (w 0x1b22539c1c90a3a 0xc9416d4a8d956e 0x5ac54681e50446 0x1a3436d86e714e6)) (q (w 0x190c25784ed14de 0x106c2108a4f137e 0x15f454c85d70ba6 0x13b6317864685b7) (w 0x23143c682db0f09 0xa2c53482b708d6 0x15f447142b78f02 0x231608289a285b7))) (q (q (w 0x293e10c821b0cc1 0x29a610c821b0cc9 0x179a525c6291495 0x1c1a537c6610b52) (w 0x2a662178a8d8d82 0x9642c7870d0d99 0x163a386c1f707b2 0x195a559c68d0e46)) (q (w 0xbd4184859911ba 0x1e243ba866f0676 0x4e4099823d05d2 0x7dc55948dd9276) (w 0x14242dc865e9567 0x78c0f98a310bda 0x1b04366872f04b2 0x2ade0f386ca956b)))) (q (q (q (w 0x40c3d14ab984b2 0x237615b813911ba 0x125a525ca4b0bcd 0x163a55dc617071e) (w 0xe241e84abd83ee 0xd4434886ee957f 0xc4c04a4ac18036 0x2b0e00d8114812b)) (q (w 0xae615c827f0d89 0xf2246ec8dd09e1 0x7d43244ac58da6 0xd3446b4ac78b16) (w 0xf544d348d78b12 0x1406a49a78b12 0x29a41588ab8800b 0x5140a188391032))) (q (q (w 0xadc46e8ac709e2 0x86c10b89aa81ab 0x16c066811491bb 0x2b262848518958f) (w 0x1e32561c05b1585 0xba443f4acb85d2 0x2b3e47e86ce959b 0x145a568c3d506a1)) (q (w 0x6943424ad38a12 0x2b5617489148d0b 0x2b5e1ed83df0a39 0x2b420e0c1c10225) (w 0x12b437486bf0d0a 0x16e455a872f0e6e 0x17b4561865f07ee 0x2a9c56485190a3a)))))))) (q (q (q (q (q (q (q (w 0xf5c534870d0382 0x354550890709e6 0x181c32c4685856e 0x1c3617486e9854a) (w 0x236255ac3df1565 0x21a436082f90e5e 0x2b5c28c8ac90bda 0x2af4364872c91b3)) (q (w 0x2b0e0a281c0957b 0x2af455a82f91119 0x2b242f68944956b 0x146255acab50a32) (w 0x197c17c85ed157a 0xf5c55a83f70cca 0x35415b84f31586 0x1a14122823f028a))) (q (q (w 0x29f617c8a7c8d0b 0x120a55ac38f0a7d 0xfdc32f4abd88c2 0x7d43224ac389e6) (w 0x241c12c4ad18b16 0x2a84561868d0d96 0x2b4452784af096e 0xbe41914ad98c56)) (q (w 0x2364434864115b7 0x2b640a28ac30382 0x2b4452784af096e 0x14442fc41c18c56) (w 0x249c32245118c7a 0x162c4668ad08c7b 0x3540e0868491b3 0x71206ac785056e)))) (q (q (q (w 0x2b0c43441c18032 0xc9c19282b1056f 0xc9c16b832505fa 0xc9c25b84af0c7e) (w 0xc9c15882de8c7f 0x1afc3774685864a 0x254c5648a73034a 0x7f40e18ad7154e)) (q (w 0x1a16193868502d6 0x29ce0b8805b0391 0x1a14568c2fd0649 0x1b0231fc28b0c7e) (w 0x2a9c0d286b91586 0x70c56485190bda 0xac416f816b03fa 0xa2c25684b3096a))) (q (q (w 0x18fc193832505fa 0x594151463f81aa 0x66408781c30186 0x186c4e18281055a) (w 0x1dec5658a8e8d0b 0x2a8431f80d50d0a 0x24c05240d589e2 0x29639885b88127)) (q (w 0x198a06acaa101a9 0x18cc330463f8562 0x12041f384d08d0b 0x2a9c54388be951f) (w 0x163256ccac7150a 0x1e1256ec6fb0e56 0x2a1c47d40d581aa 0x13c256fcac7154e))))) (q (q (q (q (w 0xb3c56d4ae1896a 0x8fc12286c695b7 0x16f40d9854095c7 0x35606a878095cb) (w 0xcda573c30b066d 0x29f44344ae9861a 0x11c622b847095d7 0xcea188c31103dd)) (q (w 0x2aea576c27302a6 0x16a432f4abb88c2 0x2c409580aa95df 0x2bce1c783be95e3) (w 0xf9c1b64af58aaa 0x2406d847f0902 0x2be61e784d095ef 0x64a57dc6370cad))) (q (q (w 0x23f257ec915133e 0x2bfe5538a87158e 0x13ca580c3410751 0x115c5404b03882e) (w 0x12cc20e84f49503 0x229e4538788960b 0x13d2583c42509e5 0x9840f744238846)) (q (w 0x12d441c4b0984d2 0x13cc21287889617 0x24b2587c77d161b 0x1dd2496ca5b0596) (w 0xf5428b4a5b8272 0x2c4e230883a9623 0x190a58ac35b0781 0x138424b4b178c5a)))) (q (q (q (w 0x22042284b198712 0x941dc4881877e 0xdbc1dc4b1b877e 0x2c7e17f8664963b) (w 0x36c2404b218b56 0x20a631588289647 0x14644d581bd0ba5 0x2c962d5884a837b)) (q (w 0xa924eac31313a9 0x16ac0de4b2788f6 0xfa41b641bd8a12 0x2cae01d83829653) (w 0x2cb61a986ed0e55 0xfd429a4b2f8b1a 0x1dc0064b3187ee 0x924193406b80d6))) (q (q (w 0x9260d382ac80ef 0x19120bcc1fb02f1 0x13041e84b3385aa 0x163259bc4c7166b) (w 0x189a59cc1e70e46 0x13ca59dc56b0cea 0x23259ec143084e 0x2cfe05680af003e)) (q (w 0x13745a0c4330a05 0x2d1633486229687 0x80c01383ed0119 0xe72046c0a9015e) (w 0x15f42e942038812 0x2d1e038800c87db 0x2d125a4c66d0ca9 0x13242424b4b8c2a)))))) (q (q (q (q (q (w 0x2d3e2c98654969b 0x29025a8ca170671 0x274c1718a171612 0x24b61a3892c96a7) (w 0x2d4a021c04313bd 0x19ac31149df8cde 0x2d56333862296a7 0x13d25abc5650c49)) (q (w 0xdd429a4b598856 0x35c0064b5b8b5a 0xbc291819296bb 0x2d86020811a96bf) (w 0xd4a503c35f140d 0x64a5b1c6830dce 0x2d9e1518b65926e 0xfe42d9863310d1))) (q (q (w 0x2da624486650cc6 0x14a25b5c13f09e5 0x8dc4f94b6d8a1a 0x3ec080800c93e7) (w 0x281e503848496df 0x284614086151421 0x18825b8c04b0371 0x21aa310c6110a9a)) (q (w 0x16c432f4b738cd6 0x2dde51b86fe96eb 0xdcc1fdc3fb07fd 0x1ac437f43ff8b62) (w 0x2dee230847c96f3 0x2a2a5bec3470a35 0xd7423e4a8b82a6 0x2e0603189cc96ff)))) (q (q (q (w 0x220a5c1ca070545 0x1972441c915060e 0x111c2f54b858992 0x264e0318992970f) (w 0x140a521c15f1485 0x14343074b89888e 0x2e3616a8a489717 0x2e3e23e802d08fd)) (q (w 0x13ea5c8c145021d 0x11342804b93888e 0xe2c29f4b958cda 0x2e6620a83a6972f) (w 0x6425cdc14f023d 0x14942414b9d8416 0x2e861ae8480973f 0x165c58ecb1b1639))) (q (q (w 0x5ea5d1cb87088e 0x5142784ba58d62 0x11fc1f38480974f 0x2a3e547847e9753) (w 0x125a5d5c24d0649 0x184c2308bad809a 0x2ec62c98528975f 0x23ca5d9c06f03b9)) (q (w 0x4cc2784bb58286 0x2ee609c84f0976f 0x19625ddc3930779 0x4dc1914bbd8c0a) (w 0x2f061ae8484977f 0x164c57d4bc381c2 0x2f1610885a495f7 0x14aa5e3c4651741))))) (q (q (q (q (w 0x13544484bc98a1a 0x2f2e33888729123 0xf9423e86050ca9 0xe3c2a34bcd87c2) (w 0x5742814bcf8c2e 0x2f4e0a884e897a3 0x18922d2c20f0b49 0x93c2ea4bd58ab6)) (q (w 0x2f660b2852e97af 0x149a5edc5bf0bc5 0x2e742934bdd8c12 0xf025cec6090a56) (w 0x3645e34bdf888e 0x2f8e336886297c3 0x11f25f2c28f0bf1 0x3841514be78992))) (q (q (w 0x13961e684e497d3 0x2b325f5c6150c49 0x154c49c4bed81c2 0x2fc630a8b5697df) (w 0x233a5f9c4ab0cb5 0x1e41dd4bf5830e 0x186c2af862480f3 0x2fe611685c497ef)) (q (w 0xab242dc25b10b5 0x1141ce4bfb8c32 0x2ff61dc83c10816 0xdbe016847b06dd) (w 0x14d429c821f033d 0x20ae286882a88f7 0x2ffe06480d10d21 0x224626184671121)))) (q (q (q (w 0x3006219843f07a1 0xa6014801f03a9 0x191a38fc71f0529 0x15444154c0385b2) (w 0xa4c0fd86489057 0xbfc44e464985b2 0x301e2558838980b 0x120a51ec0e31479)) (q (w 0x15ec28c49db93b6 0x2136426848a9813 0xa8a605c0610229 0x11845d04c0d8c1a) (w 0x15ec165865a981f 0x2ad62868ab49823 0x1bf2609c3dd074d 0x163432246fd8daa))) (q (q (w 0x305e1ae8482982b 0x189260cc18103bd 0xab22a9c6110aa6 0xb2c4454c1b850e) (w 0x25fe061897e9117 0x2ef62648bbd1429 0x12fa60ec4030a09 0x17bc2444c1f87ae)) (q (w 0x13ca610cac307ea 0x27044264c23882a 0x1864156860b091e 0x15f416a88aa9383) (w 0x165c22185ea984b 0x30a62308a14984f 0xdba5e2c3ef1789 0x18644ea436f87ce))))))) (q (q (q (q (q (q (w 0x27561f18bcc87cf 0x235a372c4c50dc9 0x19c452148d78972 0x29362fd8a4c9487) (w 0x2be246cc1f311b1 0x24dc5c14af98796 0x2e8e3368ba29707 0x138e27183cf09cd)) (q (w 0x139e2a185fd0a8d 0x269a2a1c46515ed 0x10641ff454787ae 0x269e0bf8ad487ff) (w 0x2bde25684b30791 0x2e7a46ac50911a9 0x196432e86e90c0a 0x26a445e87628dd3))) (q (q (w 0x26a60bb8296917b 0x2e7e0ce80550389 0x24125e6c56d1271 0x19c08849058b52) (w 0x30b622485049857 0x30be1bb845d0919 0xdb2618c56d1451 0x14d2291c02f0a46)) (q (w 0x30d62848c3386ee 0x12241d384531489 0x1664176865c986f 0x30ee01b819e9873) (w 0x145a61ec37d117d 0x30fe2f983450afe 0x2d960708b6517d1 0x28f2620c15d0235)))) (q (q (q (w 0x20643c64c438502 0x311e2f9848a988b 0x7525d9cbb30019 0x23344df41a98352) (w 0xba441c8808919b 0x252c15084ab0596 0x310c070800b050a 0x2eca4dfcc431476)) (q (w 0x74408d4bb39886 0x2142a141d18662 0x7440c381dd1766 0xe7444041d181c2) (w 0x6ac5478903079e 0x11942a180ed0466 0x7ba076c00d03de 0x34037885b0352))) (q (q (w 0xa8c17382e1050a 0x1be62180e1054e 0xba4170833301d9 0x72c0bf81871886) (w 0x12c08d8159039e 0x21fc070806f039a 0x2edc4df404b81c2 0x345b0883f0956)) (q (w 0x310c15082850c1a 0x122c3c040ed81c2 0x13c4255883f08a6 0x46c09989bf01ee) (w 0x12c07681d103a6 0x252a0d4c0e100de 0x46c09981a90d42 0x12c07681d103a6))))) (q (q (q (q (w 0x38462189bf00de 0x1dd409e87408097 0x3b660e84fe80df 0x175209ec49b09dd) (w 0x2dd20d4c217043e 0x50403b41ab8bde 0x72e33f862280ef 0x14641ee858110d1)) (q (w 0xe3c4d041cd8a36 0xd7c03c41cf8c2e 0x1a4437c838480f3 0x74e13d882283a3) (w 0xcce222843b07a1 0x44a222c6090905 0xf5c2784823826e 0x184c49c488189e6))) (q (q (w 0x252e17f8bbe9207 0xa524dfc61316a9 0x1b543894a8f911e 0x153c55a4bb3983e) (w 0xbfc09f8322956b 0xfe41bc8910977f 0x1502488c8150912 0x307628681af0aa2)) (q (w 0x307e3fc816f0f59 0x2aa624c07f03a9 0x166410485e50822 0x1a434186948413) (w 0x5ec34786b280d3 0x1b1435d819e8d2b 0x1ace21285d4833f 0x312e20b8373074d)))) (q (q (q (w 0x195c32e8635099d 0x31360b78296899f 0x313e0ee802303ad 0x1d8a628c6070ca9) (w 0x1dd2509c76f1426 0x33c3bf4c53826a 0x1a3438884ba98ab 0xa5400c869498af)) (q (w 0xdcc24446958526 0x316e09b810e98b3 0x7b60f481ed05dd 0x27c262ec1750525) (w 0xd0c45f4c5f81ba 0x2d5630a8b5498c3 0x318e1af80df0909 0xd7c24280210775))) (q (q (w 0x319e0b7890098cb 0x46a634c6191839 0x16ac3594c6b816e 0x31be0a184f498db) (w 0x442638c1350225 0x184c5ab4c73819e 0x31d62c2886896af 0x2b0263bc5650c4d)) (q (w 0xdc44d94c79818a 0x2dc65b882ac98f7 0x141263ec0df0235 0x1840e34c7f82be) (w 0x279603389e49903 0x1522641c2cb1555 0x14a2642c61912be 0x11742fc49099212)))))) (q (q (q (q (q (w 0x322609b88b8990f 0x2e3a5b2c28116c9 0x32362648c8b88c2 0x1462647c2810559) (w 0x2052648c1f903fa 0x9f443d4c93903e 0x5b40e44c9584f6 0x32660a28324992f)) (q (w 0x190a64dc6b10d89 0x72264ec62d0962 0xa441934c9f80ce 0x328e0b78ac89943) (w 0x32961a3845508e9 0x329e23d868f0d79 0xa62654c4af135d 0xddc4d94cab82ca))) (q (q (w 0x32be21284ee995b 0x722658c0cf14c1 0x15fc4344cb382ca 0x107c2eb4cb58b02) (w 0x31e60678c78996f 0x24b265cc34708e9 0x5e428b4cbb896a 0x31445f41798a36)) (q (w 0x32fe13d8292997b 0xd42660c5b50cbd 0xd1c5304cc38196 0x12c42384cc5819e) (w 0x116c2444471868e 0x722664c377198f 0x10c2665c16b048a 0xd3c28d4a8d951a)))) (q (q (q (w 0xf6c27a4ccd82e2 0x2b3a667c41d075a 0x2b3e12b805d00ae 0x71a668c2f90d09) (w 0x19c6594cd3843a 0x2abe55784f09967 0x335631782d10c89 0x16cc3624cd790d2)) (q (w 0x336e026839a99b3 0x174266ec24b0641 0x12f266fc5d503ee 0x315a25ec6d50e26) (w 0xf5c2e84ce18b06 0x1b1a671c5830c86 0xcf2672c2fd05f2 0x9408d4ce7861a))) (q (q (w 0x33ae22685e699d3 0x2654676c5ed0a6d 0xfdc4344cef8b56 0x79c36b82dc99e3) (w 0x108e25b842299e7 0x33d610e82230a6d 0x23f267bc1fd0bad 0x1540884cf981a2)) (q (w 0x33f601d81c699f7 0x3392129c14104a5 0x12742fc4cff8d1e 0x34061fc884a893b) (w 0x8740e14d038912 0x341e31686469a0b 0x692684c58b0c89 0x342e0e281c9042e))))) (q (q (q (q (w 0x2b3456a802b01cd 0x343601d81c481cf 0x343e174867114c9 0x344632d86290cbd) (w 0xa62689cacd0f19 0xc7440c4d158c82 0xb4c0ba82989a2f 0x342616b8d089a33)) (q (w 0x346e2aa84470771 0x34762c985610bd5 0xce268fc1b70a89 0x7ba46fc65911be) (w 0x702690c3070616 0x640e441c18022 0x1ae46854d238022 0xfd41fc85d09a4b))) (q (q (w 0x59c16982989a4f 0x2a963198aa49a53 0x722695c6310791 0xc4c1884d2d83ee) (w 0xa640fe858e8623 0xce2697c16f0e2a 0x16cc3324d31861a 0x18fe319863e9a67)) (q (w 0x10e469ac44307a1 0x91c12086c49a6f 0x12e425886fe9a73 0x164c2b0852e9a77) (w 0x32fe1688cbe9a7b 0xbee17b82fb0d89 0xddc1e486bf0349 0xf6c5b146bf86e6)))) (q (q (q (w 0x28825b1c47308ea 0x164c43182cb1956 0x34fe0a887749957 0x350624680391a19) (w 0x350e336866f0f9d 0x29b41e483dd0bad 0xde402c83a89a8b 0x352630185269a8f)) (q (w 0x6426a5c54b0a4d 0x14346a54d4d8b3e 0x1da40ab875a9a97 0x19e44f748439086) (w 0x354612785d69a9f 0x354e10f821d10a5 0x1d0204ac5bd0129 0x2f7a6aac77b02a6))) (q (q (w 0x1dd26abc0850ade 0x216a6acc78302ae 0xc1c42d4d5b85c6 0x29026aec33f0672) (w 0x35741718a1710b6 0x2f262a88bc89483 0x357e16682d30d8d 0x1f026b0c0fb0019)) (q (w 0x28ba6b1c769019e 0x5043a04a2f810a 0x1dbc06787c69acb 0x35a649e87589acf) (w 0x2e1a69fcd3f0f05 0x15bc0ee4d6b8ade 0x61c5e44d6d84e2 0x35be02981129793))))))))) (q (q (q (q (q (q (q (q (w 0x35c612e826503dd 0x24526b9c15d0ef5 0x356c6734d75830e 0x356e103865c99cf) (w 0x17a2316c62d0941 0x2d8a6bbc4470ade 0xb4c62e4d79803a 0x35ee2d785d498bb)) (q (w 0x35726bec1651811 0x339e338815719ce 0x357606b80dd1475 0x7540ee8563032d) (w 0x31861a48c609aff 0x19826c0c1f3064d 0x26b460e4d838b66 0x152260ec6191056))) (q (q (w 0x13741e84d858a0e 0x36261458d689b0f 0xc826c5c1fb0525 0x25cc67286610b9a) (w 0x363631582d50c8a 0x363e33684390a01 0x174a6c8ca4f0641 0x277c3c44d938b66)) (q (w 0x158c2c98d489b2b 0x65c0eb4d49969e 0x19bc19b4d97989e 0x10d42e34d9984de) (w 0x36761eb83a69b37 0xeea6cfc9ad0a81 0x227a6d0c43f06b6 0x7f45584da3830a)))) (q (q (q (w 0x30c26d3c2231b4b 0x23044bb4c318ce6 0x18545ea4da98542 0x60e0c1868a97ab) (w 0x15026b6c0831ad9 0x13746c74dab8b7a 0x36b62df85e69b1f 0x13a6d7c66d169d)) (q (w 0x13e0428a2f0ade 0x14a2493c92712a9 0x13ea4aac52b123e 0xf341f2850517a6) (w 0x2f4e43c86550796 0x247a6d8ca4f1b25 0x247e2958529005a 0xa84153828310ad))) (q (q (w 0x36ce25a847290af 0x1d0263ac58318e9 0xfdc2e94db58286 0x132c1e84db78bae) (w 0xbf46c84db98986 0x36ee1218d929b23 0xe72531ca630a81 0x36f61de83c10802)) (q (w 0x14aa6dfc01d14c1 0x51c2174dc18bfa 0x370e026800c885f 0x37161d480370a71) (w 0x21a26e3c6770ef5 0x18926e4c4b90962 0x12d46574dcb8ace 0x2d660a18b589b9b))))) (q (q (q (q (w 0xcbe42d832f1835 0x111c51788991aad 0x110e22185049133 0x28ea60dc4410bd5) (w 0x2c944024d5798d6 0x2a0e17a8a829b9f 0x265261ec37f1879 0x5d40e64dd18c62)) (q (w 0xa5c169817a9ba7 0x17243404dd5852a 0x326e64d817a9baf 0x2da26ecc41b09e5) (w 0x35e414c4ddb8842 0x7e46794d7994c2 0x166469083369bbb 0x107c25e4ddf84de))) (q (q (w 0x378618f85d6897b 0x26526f1c24b033d 0x18545a94de58be2 0x37a617487789bcf) (w 0x302a483c143120d 0xb8c5354c0b8286 0xc340a989d9067a 0x37ae566877882a7)) (q (w 0x37b6156822f16e1 0x222e14c888b0e29 0x27f613c89fd111d 0x34c26f7c5bb0bd1) (w 0x3534295414f829e 0x63c2954d318a4e 0x10d42f54d4d86c2 0x18d4584835907a2)))) (q (q (q (w 0x4640ee4df18a4e 0xa1c5fd4df3835e 0x37de42d81dc9beb 0x277457d86031be1) (w 0x367c2a24df18b26 0x37e66908bfa9b3f 0x34826f8c5611be1 0x111c68e49a7934e)) (q (w 0x2d8e13e8b629a3b 0x365a043c041010d 0x2bec5844d97834e 0xb0415f8bfa9bf7) (w 0xd644684dfd9ae2 0x37be21a8dee91a3 0x19746ffc59903dd 0x1964301863715ca))) (q (q (w 0x2e5e2dd8b969c03 0x380e11982270bc5 0x180c31b8ae503dd 0x381e16587189c0b) (w 0x13ea5b6c54b16d9 0x8ac13a4e0989ba 0xa5a054c0b10152 0x452115c16f1bca)) (q (w 0x242213ac0610282 0x1df2705c6550c06 0xf6453c4e0d97e2 0x13fc4db88309c1f) (w 0x452708cb431b72 0x38560a28e1380ce 0x385e32a83e510f1 0x1a2a43ac62910e9)))))) (q (q (q (q (q (w 0x14b2345c59f1ab6 0x90c6af4d5b840e 0x386e0b382929c33 0x1b1a70ec059038d) (w 0x184c5a24e1f82ce 0x2ad630b8ab4968b 0x309a62fc28118bd 0x19b468e4c278cda)) (q (w 0x2b9630c8ae49a3b 0x220a5cbc555172d 0x116c24548838652 0x377e3378dde9c43) (w 0x8225d1cd1d1745 0xde435f420984d6 0x83c42a85a284d7 0x147c5c7836d0cb2))) (q (q (w 0x17fc23e83e90c4e 0x188c2fd84c90caa 0x10f410443798cd2 0x147e3088bee8413) (w 0x13ea35fc56b1271 0x215249cc4d70986 0x17c45f48558cce 0x383c2ea4bef883e)) (q (w 0x383e18882ac9a3b 0x196432e86371bfd 0x10d42df85e89bff 0x38965fe85e09c47) (w 0x2f4e31a84c317a5 0x742713c071077d 0x174a714c5b10b56 0x2fbc1d44e2b83fa)))) (q (q (q (w 0x5b414b4bef874e 0x46c1b783ba9c5b 0x38c60a287589c5f 0x2482719c15d1321) (w 0x24e41e849218636 0x36ae2fd8daa9273 0x14345b682071211 0x38d61c9800c840f)) (q (w 0x1962511c8c11445 0xe8c2794e378c06 0x222e0b7888a9c73 0xa5a71dc81b0efd) (w 0x5dc38f4e3d84fa 0x122a71fcd190532 0x390620d86fb0936 0x38a2721c14509e5))) (q (q (w 0x27541e84e4588ba 0x391e01b81a493ab 0x22c4698802b1699 0x34c6286854f06ba) (w 0x152c2c9820717c5 0x392e21d84fc9c93 0x54e3a081530ee9 0x1212726c5bd0bd1)) (q (w 0xda44a68e4f8056 0x285c1988e4c9ca3 0x111c42f85551c02 0x393633884c90c32) (w 0x394e19d825f0409 0xcec50b81b30129 0xc343a0878904e6 0x4e40a9893a812b))))) (q (q (q (q (w 0x13ca19dc10f0286 0xfe40e84e559842 0x123c714884c9caf 0x19c02d8e449c53) (w 0x444245848f109a 0x24ec3378cfb0f12 0xcee3bb810f0676 0x3442722c1b303dd)) (q (w 0x79a72cc57b0b96 0x223c68886d70446 0x15ec2c0863f05ba 0x5bc38a8299052e) (w 0xcec3ac46d78c76 0xc8c70c83248677 0x5b4685488f99ca 0x1df469887849c33))) (q (q (w 0x20cc14b816f1cb7 0x19c19d8e3b0f06 0x114c4284e5d8222 0x1e4427e88310916) (w 0x1d1c62d84c90892 0x1ef43dc87c10f76 0x44403380611cba 0x43c099881b0676)) (q (w 0x153c45847bd8eee 0xcec3c148318a1a 0x19c42648e528677 0x22f469887529cbb) (w 0x1f842cf8d209cbf 0x2e1472f8c2d1cba 0xa5c14a816f0596 0x44403380611066)))) (q (q (q (w 0x1d1a72ec6710992 0x19c03087bb185a 0x19c42648e5d0222 0x7ec0f985d6985b) (w 0x29fc61687769cbb 0xcee3de8e3b0676 0x1d620a5c6a90295 0x82c0cb433b8676)) (q (w 0x7ba354c1d7189e 0x4b45c942298452 0x18a44c2412d90be 0x9bc6ef85ea8f7b) (w 0x12ac5d38782985b 0x397e0a287829bbf 0x2532730c24b19c9 0x139a731c50d0312))) (q (q (w 0x17bc32f85a912be 0xcec4afc1af0916 0x399e264877e9ccb 0x38fa72fce5f021d) (w 0x16cc1124e699abe 0x68c0478e690486 0x1a3c47e86bd0d36 0x293460885d6811f)) (q (w 0xa541b883a3063e 0x23c22e827d091a 0xbf418d8e3e811f 0x17402b808f0347) (w 0x1e243c2877d07fe 0x43c0a081110a62 0x316c2ae85570376 0xcec0d785511cce))))))) (q (q (q (q (q (q (w 0x3984193408f9036 0x23c3bc42258646 0x1c7a047ce651cbe 0x1bfa18fc29902ea) (w 0x122c51b845b187e 0x1dea35ec3ff0d37 0x29fc520408f811e 0x20cc14b4a4d8ce2)) (q (w 0x290419781d502ca 0x43c088813300a2 0x2702608c1af0c32 0x2c1c09c8791061a) (w 0x30443e087c70f76 0x15742ab81af149a 0x23e19d808f12be 0x2d2219dc0150a35))) (q (q (w 0x1f062cb88510c0a 0x223c11281e11abd 0x23e0478758844b 0x2fea447c27b0529) (w 0x16a417a85490c16 0x123c426881f06e2 0xa62526c6190916 0x1dfa608c2d31b02)) (q (w 0x210c7084d8186f2 0x210e33884eb0eb6 0x3072708c40107a1 0xf4260ec65903da) (w 0xd8c2a285410816 0x18dc31a84831232 0x154428685fb0c0a 0x14342a8868b183a)))) (q (q (q (w 0x3212345c4c90f0a 0x3076301862915de 0xfa42e284451909 0x195443c81ed0796) (w 0x143c0d78c1d0cb2 0x213a0f6c4c90186 0x20ac63483710b52 0x30c0f6868a87d3)) (q (w 0x155c4af41ed811e 0x7b63c181ed0d17 0x9343a081551729 0x1df40b780670392) (w 0x1ddc3bd87750f0a 0x1cee0b7873a9057 0x29325cac24d0391 0x396c634c9170332))) (q (q (w 0x1e2412789870a1e 0x321606187770ef6 0xf4271fc1b31499 0x307432a4e5b86c6) (w 0x25641e881990b2e 0x20ac03384dd09ae 0x1dd43c287770efa 0x1dd4096877b180a)) (q (w 0x1324724877b180a 0x7b43c1808f190a 0x892096c81b0efe 0x2e9c27988811c82) (w 0x7b63bd893b0f12 0x1e12112c12d0d16 0xd042bd859311ce 0x377c415c485106a))))) (q (q (q (q (w 0x7b427587770ef6 0x4b404780c3044a 0x1c6a096c81b0efe 0x1a6c3c241ed8202) (w 0x7b43be83ff07d2 0x1dec3c48c050eea 0x2920f6c0cb0186 0x123c4268a3707f2)) (q (w 0x4b40f68680814b 0x15c08941ed811e 0x1df41278c68844b 0xfa63bd87770f12) (w 0x14c401981d10919 0x30c38d469b88a6 0xf441f9869a98d3 0x28541ab846318d2))) (q (q (w 0x30c1f4839f090a 0x1a0473380c50196 0x7b4096881b011e 0x19b43c141ed9c76) (w 0x7420f6c12d03da 0x123c42683f90072 0x24421f4c0c50196 0x116c538888d05fa)) (q (w 0x13cc440841716ee 0x32c3bd893b0efa 0x24ec089469b818a 0x14c434d839f07d2) (w 0x7b427586810b92 0x2932096c08f025a 0x107c4f241ed835e 0x114c22d86ff0906)))) (q (q (q (w 0xffc34dc48b146e 0x1e0c3c4877d1cce 0x24460f6881b0eee 0x24443c18d31130d) (w 0x23c06580c303da 0x31a63438d249223 0x25640e482170149 0x1df43c2806702de)) (q (w 0x1e0c7338e4d1c92 0x1724298881b0eee 0x4b448881ed0196 0x12ac34d4911811e) (w 0x1a6e06183ff195e 0x305c0e2816f0f09 0x123c71484530076 0x54a4acc77d0916))) (q (q (w 0xfa408989070272 0x14c43bb87890d36 0x4b448881ed0196 0x50c04a4153811e) (w 0x2ee427887750266 0x7b43bb882b0956 0x30c48881530b92 0x206c3bf812d011e)) (q (w 0x2543388782812b 0x173c2774153825a 0x256401d84ab038e 0xfa4714848f109a) (w 0x1e240f687770d36 0x31406580c30a62 0x173e08583ac87d3 0xfa234dc4530915)))))) (q (q (q (q (q (w 0x1b9c1aa43e98cde 0x54c1f4877e9057 0x4b404a808f1036 0x19c02a8e56812b) (w 0x4b6089848f109a 0x207a04ac0950ef1 0x294426848b0446 0x2542ad895e814b)) (q (w 0x19a4310898682a7 0x156e65081c887d3 0x23c06183e90f05 0xfa604a851f012a) (w 0x31406581450259 0x23c298877b0eee 0x1dda1f4c3e902a6 0x6cc5a88133025a))) (q (q (w 0xbd43358531149a 0x314065848b103e 0x54c047809507d2 0x242a047c81b0efe) (w 0xbe457140958682 0x1de2096c3270646 0x34a047c759011e 0x3362069c6830d3e)) (q (w 0x107c2eb85d50b0e 0x257a0a9c6ff1a72 0x117424543e98aba 0x28ea069c0d30b0f) (w 0x23a310c0df01b2 0x23c06c80df1476 0x241e60287748d3f 0x1a7e34f869b1429)))) (q (q (q (w 0x122c22d8a3702a5 0x244407787de9223 0x6bc22981ab0f5e 0x2a940078a4d0916) (w 0x3ac452879b001a 0x1a7c40380f501e2 0x1b9469a40ef811e 0x226434fc50501da)) (q (w 0x38023d7c66d0992 0x37cc11e83270596 0x13242ab87af0266 0x1a7a44cc6190cda) (w 0x1a7e33684c910be 0xb2c32c87bd1a7d 0x262445683268f7b 0x54409987770f7a))) (q (q (w 0x23c44c869f02b6 0x1ef6077866d0992 0x1ebc7008dfd1be5 0x19b42648557035e) (w 0xd0470347af8c32 0x222c0618b4d177a 0x1ebc72487a70fa2 0x277a3d7c66d0992)) (q (w 0x1ef43d7889982ba 0x2912077c0ef011e 0x222c38c87af8186 0x1c644bf82988f7b) (w 0x22b61fc890e914b 0x285a4acc2ab066d 0x3bc3c1495f9c7e 0xdb45f340ef8ef2))))) (q (q (q (q (w 0x206c077877e930f 0x29164198a3e81df 0x1dd25a8c0ed07a1 0x2f745d04be781e2) (w 0x2f762c9835d0ac2 0x321614c827d1581 0x3286262846308f9 0x81a66cc0851141)) (q (w 0xab2103c5930a96 0x1222692c5ff0c1a 0x1ebc4734d318be6 0x114c2f989da8f5f) (w 0x34d60bf829e93b7 0x179a593cb270a59 0x1d4a69cc5990402 0x6645004d3f8856))) (q (q (w 0x15ac30f4ddf855a 0x37ce1bb83aa8c3f 0x396a6fec2171571 0x35265a78d490c6a) (w 0x239a703c15d0d3d 0x15ec2418e298682 0x30245a44e3f8c0a 0x1ef451f86050bea)) (q (w 0x1962604c16f0992 0x30241658b851c7e 0x3026264888b0186 0x24144764e3f8f0a) (w 0x15d43e28a33186a 0x24163dd87c30f4a 0x32aa720c60508f9 0x120a724c4830186)))) (q (q (q (w 0x285a461c52d1186 0x2c2421c85e70b7e 0x2c246d64e4d85c6 0x64a6d6c2e3142e) (w 0xba41408ad5126a 0x397e07082a09caf 0x217c50a81331285 0x2d7c2414e618992)) (q (w 0x1c3643986050e1a 0x2d945a6802f17d1 0xa8a439c0e10502 0x18342cb8b831526) (w 0x132450a8835169a 0x37fe50b8dfe9527 0x60c6b88bdb03dd 0x158c2c986030c6e))) (q (q (w 0x1db461a876297b7 0x26640438d7e9ae3 0x290c6cb81a70ade 0x21e0f4826f19ce) (w 0x11fc06c804f0019 0x318c274819708c6 0x2e3c4c3404f82a2 0x2f6c6a449878992)) (q (w 0x14145e989d497b7 0x3b24eac4c902ba 0x2f40904bd382ba 0xe5c2a441218262) (w 0x22fa098c5c1036a 0x10cc27d439788b6 0x352605b80e4917f 0x27562648bd313a9)))))))) (q (q (q (q (q (q (q (w 0xba469a85a31709 0x2f4e26488790c0e 0x261a21fc43f09f5 0x171c2f349878c0a) (w 0x35fe21c8e089a6b 0xd426cbcc391445 0x98450b4e0987ba 0x1d040ac89de9ccb)) (q (w 0x39ae62e819e9cd3 0x2642736cbb90eb1 0xc92737c4f10266 0x2f9c3ac423f847e) (w 0x2e560328b949ce3 0x276e06189db0915 0x5bc27884ab1116 0x39d609989de9ce7))) (q (q (w 0x39ca73bce6d0ee9 0x395a739c77b1cea 0x13c425587791872 0x4cc4c887789ceb) (w 0x26463bb8e731cea 0x1dea739cc6316c9 0x26463c187851322 0x34a73ac13f0ee9)) (q (w 0x38845d940d39a46 0x13c44408c211cf3 0x206c31d8c2189e6 0x1de473987589cf7) (w 0x39fe07887589cfb 0x39ec0a2813f1ce1 0x26463c189911d03 0x8fa6f7c5551bdd)))) (q (q (q (w 0xddc5cc423f85fa 0xd7472d87a91b5a 0x81c46187b30682 0x181431a82eb05d2) (w 0x164c5a788630c06 0x4cc090806e9d07 0x101c21e840309e6 0x1f22090cdad082a)) (q (w 0x396c09087d31316 0xa2c724820706ba 0x18d431b86050b26 0x18a433182f510c6) (w 0x28cc5cc4121969e 0x15841a085e70f76 0x81c70588c31612 0x218c2c982e905d6))) (q (q (w 0x2d3c31b86050c06 0x101c52b87b8880f 0x18a432f85a90242 0x2522090cb4f10c6) (w 0x37ec2f344079b5a 0x2774314865f0b52 0x10543bd8593080e 0x264409084ab09de)) (q (w 0x105411e85e68243 0x1cfa203c4f3064e 0x10f621e874301d2 0x51c21e8d3905dd) (w 0x197c2d48407028a 0x39241b48e5b177e 0x18142c983170516 0x2d3c31a86370c52))))) (q (q (q (q (w 0x120a177c8630596 0x179a21eca21053a 0xbbc3bc4a219846 0x1dd4074875885df) (w 0x197c2d48407028a 0xbbc21e8369130a 0x218c30286290596 0x39c2177c593169e)) (q (w 0xbbc2558969174e 0x4863c189910242 0x1de4165873b0f09 0xe6a177c57b0eee) (w 0x15e42a0853f036a 0x285c3d981b590a2 0x1ed43d383d1132a 0x1ef43c24407890e))) (q (q (w 0x6d450b453f8596 0x14fc3dc83d11472 0x18d432f85a9080e 0x17ec30186050c52) (w 0x187424382ef0caa 0x1de20dac12114ae 0x21e430287770a7e 0x4840da8a570796)) (q (w 0x29ac04c8b3e836b 0x26617582e3142e 0x10543e3842b0e8e 0x203404c8d3e85df) (w 0x1dec1e882ef148a 0x13c42778133082a 0x13343bb8a570596 0x4840da84ab098a)))) (q (q (q (w 0x6d60ac8e528133 0x23a177c7af1115 0x23cc4058753036a 0x1964314880d132a) (w 0x23c0da8746880f 0xbbc3e38a3911e6 0x181432e857b080e 0x18a433182f50cbe)) (q (w 0x4cc46f42ef8cb2 0x2643bb8a6505de 0x2da43e342ef8242 0x146428b816f07aa) (w 0x376c4064407903e 0x15ec2d181f1080e 0x207c31485ed0cae 0x1e22203c663111a))) (q (q (w 0x14fe04787870b56 0x13c42778a83080d 0x15e66da8758880f 0x12ac2668e6f080d) (w 0x48404c877705de 0x265204cce810ef6 0xcf2177c87d153a 0x1bc690825f02b2)) (q (w 0x97e50b82eb01e2 0xba412f853f1099 0xf4212fc1211cf6 0x17bc2454407871a) (w 0x97c3bd45a3932a 0x26542f7881484bf 0x1ebe09087888e77 0x18145bf81b50e95)))))) (q (q (q (q (q (w 0x250c60b41b58cb2 0x1964302876d0fc6 0xf9c0b047b5836a 0x237c19b8a6b040a) (w 0x198c17a81b50f6a 0x181c3148637132a 0x13c447984ab0cb2 0x97c04c87af160e)) (q (w 0x8160db8bfa836b 0x4cc4ec814f00dd 0x1ef672086588f6b 0xbd40a18e530ea9) (w 0x18a44ca86630eda 0xbba406c1330cb2 0x29c410e8a6d0dc6 0x1e1c29f8cef10fa))) (q (q (w 0x203425584ef1cda 0x4c41e84879811e 0x38c4c8c00d11bf 0x18d4511847f01b6) (w 0x167c2ce85fb0c0a 0x197432c8e37101a 0x4843c487b510f2 0x2660da809904be)) (q (w 0x12ac2bc89d11ced 0x6d412f87b50132 0x48649d87608133 0xeea04cc0990ef5) (w 0x4fc5f341b5880e 0x101e20d8e7884bf 0x18ec278888109e6 0x22ec73845799036)))) (q (q (q (w 0x1ddc2bc8145049e 0x2663c180990f5e 0x99e72b82671545 0x13ac04c866f0ef5) (w 0x28fc64287188af3 0x25fc47347af82de 0x13cc2558e590dae 0x276c36b47b589e2)) (q (w 0xe2c71746d782de 0x10ac3be87410102 0x25242778caf082a 0x1ed409986d70956) (w 0x1b5e2d1878712be 0x1b5c3bc88591a25 0x1a0440d863b0f12 0x1ddc27580990c3a))) (q (q (w 0x99a36bc7850af2 0x16c4ab426785d2 0x16b41be830e8f6b 0x29cc559851c901b) (w 0x2a645bb834b02e2 0x2a4427884ef0286 0x25fe2bc878890f3 0x19942848cf505dd)) (q (w 0xbbe047853f0f0e 0xbbc73b82670e81 0x13c45ac86df0266 0x18ec54886d51772) (w 0x1b5c4bf87591036 0x79c38842678af2 0x12fc12082470c66 0x16c427785d50cbe))))) (q (q (q (q (w 0x206c31d82670836 0x145a133c97f0eee 0x15fc27783db188e 0x25fc71082670842) (w 0x13ac04c861d0d02 0x34a133c7850af2 0x34bc47081c9006e 0x25a45f340d382de)) (q (w 0x99c40d863b1522 0x14fe73e877c85df 0x2512177ce2105dd 0x5ae0b585ed0a12) (w 0xf7c56b83db0a2e 0x145c0b5851c8dab 0x1b5427783d907aa 0x17243bb826705de))) (q (q (w 0x30dc069885882d7 0xbbe1e1810906e6 0x2b8c17780d30a7d 0x12fc389870f0e52) (w 0x206c31d84ef0956 0xf0c2e481090eee 0x99c0b58a7d078e 0xfd41fb884e81a7)) (q (w 0x1874340816b01a6 0x99c18b84eb0132 0x18ec43c875881a7 0x172406987771036) (w 0x99c7188e551c42 0x38c4440416b81a6 0x1a04069826702d6 0x26430e8267062e)))) (q (q (q (w 0x16e2069c78509d6 0x2c320b5c65f0446 0x153c3c342678af2 0x1df41ae83b905df) (w 0xdc41338789132a 0x2ecc22d86310912 0x13c427984151caa 0x34c2bc881b0c76)) (q (w 0x19bc3c442679102 0x2a9435381488a7f 0x273c02f891111fa 0x2a441ed8d4714aa) (w 0x15da2bcc45b08ba 0x594296852f0a1a 0x175c0e483410af6 0xe7c128806513d2))) (q (q (w 0xffc2bc848a8aef 0x18ec29f842509de 0x1ddc08482671036 0x1a9e3bd84eb0132) (w 0x14fe275853f0131 0x114c2bc89e508f9 0xffc24584ab084a 0x109440d863b09de)) (q (w 0x484133853f0eee 0x2dfa2bcc2670d4e 0x17bc4ca46a78d36 0x153c1b887870912) (w 0x20421b83c10776 0xd7435387411292 0x2f0c1778b9c8d4f 0x12ac2d58c6316fe))))))) (q (q (q (q (q (q (w 0x10ac12884ef0baa 0x25fc3be835d0d4e 0xbbe06985790eee 0x812353c1390eb1) (w 0x344c18488710536 0x1e1c418808f031a 0x1a9c31d87750b46 0x34c2bc877d0a7e)) (q (w 0xbbc090826705de 0x5945b6412184ce 0x117402c868284cf 0x1c4424483ab002a) (w 0x2a4425f83731896 0xbbe1bb80a48537 0xf6c1d383ad00be 0x206c31d84ef0536))) (q (q (w 0x99c0e4429b8eee 0x123c1bb83a30f0e 0x107437d8a7d15c6 0x1ddc090829b082e) (w 0x722133c0d30b26 0x251402f831d02d2 0x12241e382ef0cc6 0x99c318845b102a)) (q (w 0x1df43bb81211cf6 0x1c410483d082d3 0x340c8874110a2 0x149c07080df0c12) (w 0x158469e8bdd1942 0x164c0b4835d17c2 0x48473d814701a6 0x13ac04c861d0d02)))) (q (q (q (w 0x18746eb8121062e 0x48418b84eb0132 0x2660908e7b1c62 0x34e27984271cd1) (w 0x37fc3be81a719b1 0x19bc27884ab01a6 0xcf417a889c81a7 0x9bc33780d30266)) (q (w 0x56452040d38132 0x48658384270eae 0x285a0b4c3030cc9 0xcfc19e8209846a) (w 0x9b403f8159015e 0xfa42d18754846b 0x8d43c488f30e96 0x48627984150242))) (q (q (w 0x26409081331481 0xfa43c3412181a6 0x1e2411ac5a30efa 0x31240374267961a) (w 0x196c690830d0416 0x257c4e08c1d065e 0x12ac3c381af0c32 0x1e2411a8caf0e76)) (q (w 0x34c04c812104ce 0x1a2c4c587d281a7 0x8d61b9848e8243 0x292133c68b0f3d) (w 0x172413380e9001e 0x484610813f1316 0x34c04c881b0c76 0x3d46358a2c81d3))))) (q (q (q (q (w 0x97c3e4808512ea 0x2640748e7b0266 0x318c44f409981a6 0x13cc203878881d3) (w 0x206c31d84f11102 0x4fc3bd40998132 0x2665f3809901a6 0xd52069c43707a1)) (q (w 0x4861d583a7002a 0x97e06580c50d21 0x1d6a133c0990eb1 0xa6e6218c0516de) (w 0x5de4ab81770675 0xbbe17489a71b31 0x5143bd81331b29 0x1e1c2d182671cf6))) (q (q (w 0x21c204cc099011e 0x21fc184c7750202 0x51409c809914ae 0xef204cc2671cf6) (w 0x2145f0835d1c6a 0xf8429342679cc6 0x2e4072431d87ca 0x37dc1838df48173)) (q (w 0x99c0c3808e865f 0x30243e842679062 0x1a7c70388870f4e 0x30243af433b9a86) (w 0x350c19d875d0ed6 0x1f4460487b88677 0x984613898686e7 0x1d74604876a87c3)))) (q (q (q (w 0x30243f043e98cda 0x3982203c66d0f52 0xfa43af44bf8d36 0x389c1c684e887d3) (w 0x20fc0a8871b08c6 0x2e4c42f844701c2 0x1e9a29fc66d0992 0x396c46145799d06)) (q (w 0x1a6e175868b9c9a 0x1e0a353c3771215 0x93464b46d58132 0x1c1c375843106aa) (w 0xeac1ea86c10dfe 0x45c41a46d78752 0x1a7c19d81178b26 0x1b7e33684c90212))) (q (q (w 0x180c30286350d15 0x164c5f18daf05d6 0x132404c833b0ec2 0x2c24482468b8cda) (w 0x19b417187139c7e 0xdce33683728e53 0x1ca432c86370e25 0x19b4264861d06e6)) (q (w 0x26436f868b0eee 0x19b434d43738daa 0x18143018be30b26 0x1a6e2648daf0c6a) (w 0xddc0338b011c91 0x181434d87c90f72 0x1a2c3bb83731b5e 0x19b426480990dbe)))))) (q (q (q (q (q (w 0x149441a468b8daa 0x3845f48b4d1526 0x1b7e140866d0992 0x19b461c8e570ef5) (w 0x1b5434584c90e27 0x10f41bb80948e53 0xba430287c90ec2 0x164c5f18daf0af2)) (q (w 0x132434586df0e52 0xdca04ac6d50cda 0x1b5404a87d30d36 0xdcc1748ae686e7) (w 0x2543e98dff04c2 0x25636a866d0992 0x19b43a38c090ea5 0x165c06f836c86e7))) (q (q (w 0xb2c5c28bbd0f7a 0x1ddc1b9824d064e 0x56c099866d0992 0x132434f81170d3e) (w 0x2cc436b41178cda 0x23b440a85f308b6 0x3024203837700ce 0x19b42e480991036)) (q (w 0xc8417c887a86db 0x332c485823d0696 0x24140338c2f13fe 0xdb43dd8a330f86) (w 0xfa43bb866d0c3a 0xb2c36a8095022e 0x1f14604880a86db 0x262c20343738cda)))) (q (q (q (w 0x7bc1138e0e880f 0x261420389050f22 0x17ec30386290c6e 0xdb45c286590b32) (w 0x13243bb83e906e6 0x25408b861d0cda 0x5543a2436d8daa 0x396c1d48d8f00c6)) (q (w 0x1e3c1bb8e490682 0x1ecc3d4875d0f4a 0x36bc31a86050cda 0x55445e43738992) (w 0x101e4c5876c87d3 0x9343a545798ec6 0x363c0998155064e 0xd0472d86a70f2a))) (q (q (w 0x36bc31a8be30596 0x356c461424d8992 0x93612687868c0f 0x26141b985790c0e) (w 0x36bc30186050c52 0x45c1b6859317c6 0x45e04a86d50992 0x1b5408b86df0eb1)) (q (w 0xd2c53e887a86db 0x1a9c3c28a011996 0x1e1c3be8067185e 0xd2e04a877706da) (w 0xea21b6cb6f0f1d 0x1d6c1bb8d8f07d2 0xdb412687630eda 0x26141a083691cb6))))) (q (q (q (q (w 0x18143148635087a 0xd2c2c98be31b5e 0x132404a81170dbe 0xcea04ac6d50cda) (w 0x19b404a8099097e 0x158471241178daa 0x1d82126c59306ba 0x30e436f8e57097e)) (q (w 0x111c12684c9022e 0x121c36a866d012a 0x93626487c0822f 0xcee4c488751309) (w 0x9344838d7f1271 0x19b404a8447022e 0x1e2204ac6d50992 0x45e3c3877d0e76))) (q (q (w 0x1f4c3ea873b0f91 0xd2e06f8b9c849b 0x339438382530859 0x16042bf86fb0d82) (w 0x2752129c5d30baa 0x168c3c443738ce2 0xee204ac09507d3 0x1dea022c3c1008a)) (q (w 0x2543c3443d8ce2 0x8746e9819e812b 0x29c443e8aa506fe 0x14242d589b31356) (w 0x285c19582488af3 0x1dea124c60d0bfe 0x121c04346079c0e 0x350c17784c91bfe)))) (q (q (q (w 0x25430387610132 0xdcc3bd46078daa 0xdce30386d5090e 0x1dac0dd880d0af1) (w 0x1ef22bcc8430ede 0x1d7c5e982e906ae 0x19c42d58d710af2 0xdcc3b5876f0ec2)) (q (w 0x25436a84c90c0e 0x121c177808686e7 0x2541b98dff0212 0x2646a186d50992) (w 0x1e52043c3e90ef6 0x28ba1b9c7a1195a 0x1e522bccb930406 0xbfc07a85791316))) (q (q (w 0x132419d4607890e 0xcee34f81330cda 0x1a7c0a88c930f29 0x226c1c6804e8d17) (w 0x2e4c51785790a7e 0xcec345856f088e 0x13240438095090e 0x254303869f0cda)) (q (w 0x54433684c9010e 0x13e36a87590d3e 0xdca19dcb210f11 0x132419d80e901e2) (w 0x5d43af40e98f0a 0xbf414d819f039a 0xdfc43e81bb05f2 0x26cc40689ab14e2)))))))))) (q (q (q (q (q (w 0x26d20e6c5ab0a12 0xdfc0cf8cb50496 0x26cc40689ab14e2 0x92e17e82f90b56) (w 0x3a43b581cd0edd 0x1b540438095009e 0xdfc2f88e6a809f 0xbe44d5830f0cbe)) (q (w 0x14cc24740e985fa 0x117462e8cfe839b 0x14e41bf848b1066 0x3a628480e9039a) (w 0x40bb80cb0345 0x3a644e850901d2 0x5de3ca8c4316dd 0x1eea0d1c66d097d))) (q (q (w 0x3a44c581a302ee 0x21c36a8c050376 0x5de3c28095009e 0x329a0d1c37f091d) (w 0x3a20e6c377185e 0x36c38d40e98376 0x1f946218101001a 0x92c40387c70f42)) (q (w 0x30140dd80991316 0x94c46e8de28497 0x29c44d5868506fe 0x16ac40689b3195a) (w 0x264074824b0f12 0x21c04a87850376 0x36ba027c04f02ee 0xfa433684c917b6)))) (q (q (q (w 0x13e04a804f0daa 0x7841218d1d1b75 0x2560278786810f 0x252074c3071281) (w 0x21cc04cc09901de 0x297415241778daa 0x237c46041e18cb6 0x2f2a0f0c1e10e36)) (q (w 0x365c3bd84c907c2 0x26436a84c90cda 0x92c386877a8497 0x1b54264866d1872) (w 0x5dc3ac424b8132 0x17a4454850084a7 0x1c1cd84390812 0x2d2422282cb1652))) (q (q (w 0x38145728e0109ce 0x186433684c9090e 0x8ea14dc1b30b7a 0x6cc3ba8313025e) (w 0x19c3ca412f980a 0xbd411d812b0226 0x140219dc1330646 0xb2c3bb833b025e)) (q (w 0x2d2432c85d90bb6 0x30140d985bd0cda 0x1ddc485877c825f 0x152424183710682) (w 0xa6c09786030c0a 0x365c2de81b304a6 0x92c04a86191872 0x26436a84c90cda))))) (q (q (q (q (w 0x13243898098825f 0xf9c3ba424b8daa 0x316c6cb829b8502 0x4bc061824b0eb2) (w 0x26426480950cda 0x1dea097c6d502ee 0x1b5404c84c91a1e 0x208c09b894e8497)) (q (w 0xc8417c89108677 0x1e2412783ff14e6 0xdce3be82cb0f0a 0xf8603389650391) (w 0xdcc15381650efa 0x4bc04c82530eee 0x30ac3be412f8496 0x30c3ac83738eee))) (q (q (w 0x782097c177025e 0x1834304846306ae 0x28545a685ff0c0a 0x19b454941e18992) (w 0x144506887086af 0x94c1ab80c3022a 0x254336885f0266 0x1b5409780990992)) (q (w 0xd5e080877484a7 0x7840618c5b0611 0x26404a82530eb2 0x92c36a812f02ee) (w 0x4bc0f68094825f 0x5de30c8c8e825f 0x78632d85250549 0x132452b843d0dd1)))) (q (q (q (w 0x7b609786d50132 0x7ba125c3690a59 0x18d42ce859f1322 0x2f2c32e85fb0c6e) (w 0x10f43bd850d05d2 0x13240f680db01c6 0x25409786d50132 0x3409888c083db)) (q (w 0x118c1b48e5b03c2 0x17fc302860d08ca 0x1434070883f169a 0x380c6d541318992) (w 0x14346d7854b0b26 0x264098875883c3 0x94e04a812f0daa 0x1ddc129833b0535))) (q (q (w 0x25409784c903c2 0x7b404c88c10596 0x63c12541e18daa 0xa6e602836c8497) (w 0x32184c1010eb5 0xcec30c828906ae 0x192c125829b0eb2 0xb2c0f0866d0ca2)) (w 0x7b404c81310a1a 0x78604a812f0daa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3099287203109908037636),(20,792726454290980997),(33,9076843046387410083975),(34,1044949476249731207),(37,8265100717857529208985),(39,9335088446317437706327),(52,21762140573662811898560516),(53,92918531629193),(55,86871083065377),(59,292766964148019217),(60,7859249834636969386117),(67,307043285955912527111264935983),(70,66800826099900788803485832),(71,1139537711398584407),(73,44863027004546143139845368848773611526),(74,1139537163857109079),(76,1139527815793680471),(82,504459239197581316),(84,4868293345967529398097962876371080),(92,810733155279609988),(105,981899631423725713),(106,8412530502476195242009),(115,9335007370533055692946),(116,1126006022332702874),(118,1153045214430617760),(119,1139537711398125655),(139,131956832010327),(144,97926681115946059326627910),(150,1819489987612450848),(151,1139536064345481303),(152,76473081517835373134651545),(158,53332421533776),(165,14942295063412919697424),(167,1153027620096696473),(169,119687825511375798970826793),(180,7382360095),(181,13503566162689427882047),(187,127006345175206),(188,88255311515560969450618884),(193,9335097462319832473769),(207,2140029502325107515398),(209,6912925703),(212,62127776063527),(213,7583981647),(218,65894131933376791251583111),(222,508966138433806377),(224,22542538678277),(229,9298280544712867446976),(230,31133455808768450760851460),(231,1040455223679312073),(232,30830486416546749686530052),(233,382838957635182617),(240,76472417304424536167358551),(243,213858904293420),(245,1026924081684324520),(246,1139527811833978944),(257,1035950524204638342),(258,127006345150599),(259,76473450461726243993059496),(260,1139516821416157327),(274,40134322102279),(276,105015844151468),(277,4169428086948872134676),(279,1153027620096827559),(282,5839118409),(287,35737282355232),(292,9335002866933965332641),(293,8707894651364685815941),(294,8855473093258928382016),(297,1139527811833978904),(303,1842001386330562566),(307,626467786099367271071049130071),(309,27204041017111690512547879),(314,292756517445337105),(319,1787960941393371154),(324,1126035161941188755),(333,756677311004680232),(347,302086689357514680561196957728),(348,2324523968508660645906),(365,68727060865116),(367,4575067281746565644332),(375,1139543209829376169),(376,1135012672032972972),(381,1783461190794838047),(388,83571943653400),(391,60480052568134),(392,12819202207),(394,105565935476894),(398,1044961022799651021),(399,30527590793274302167826436),(407,8560329687829369372808),(409,123709689569425),(421,4706086068968265545804269367795861),(437,954875284611965093),(439,125359158239381),(441,109962437271572),(444,139104932864213),(459,26297199087456973920190468),(484,224306412503116),(496,8854765953890262482969),(502,563012083211083824),(509,495443793135919174),(510,9445818439365111021737),(511,62128246087753),(515,1035911483017994264),(529,563003284902903825),(535,6815166954715201037145109479039009),(543,9445746397716005101769),(545,9445818456959310471328),(546,1022438075987951764),(559,14351972260597132320786),(568,563005484866117705),(573,10847149439983603220486),(590,441403896880578610),(606,307043285439372167850207330377),(615,77380587570810235804811452),(625,123160269340830),(626,1008928925903593630),(627,1071984270166769830),(630,68725651243067),(645,213861857525859),(648,37782953708079925550268453),(655,139104932995303),(657,1049450876786745509),(673,1026937826452086931),(675,68726255394893),(681,16712081639),(684,16711999689),(685,19647000139804861551255560),(699,5030631862141673035567899817091089),(707,712723),(721,7584145495),(722,1135039063399170237),(743,2951807851951936446485),(783,1153058410315260105),(784,14295441557),(790,563000537063768090),(798,563009333827764284),(799,499771),(804,563000534513369133),(833,213856219611140),(834,7382483003),(835,216055242866692),(836,1787951593732325385),(838,213861052039244),(839,222652312633348),(840,224851335888900),(841,59380406575172),(842,247606143699950350403966746630),(843,3186959),(846,3318031),(848,14831853600),(849,3350805),(851,3800421132488487018521),(852,71637415128336662732808358),(853,3350817),(855,3219749),(856,3252517),(857,508967237542551600),(858,3350821),(859,3186983),(861,3252519),(862,508962289069137924),(863,1139547611433148617),(864,216060075294796),(865,216057927548972),(866,217707194990636),(867,222105241501740),(868,224854020571180),(873,3350833),(874,1139533865322225751),(877,3350845),(881,3350847),(882,9445872508950864896200),(885,3252549),(886,3318085),(888,3187015),(890,3252551),(891,3318087),(893,222657145061452),(894,27204004159657838140555282),(895,217709342736460),(896,218259904036963),(897,224307217989731),(898,222108194734179),(900,3318097),(903,3318109),(906,486444288650321940),(908,454900949786730537),(909,9335065928324669931654),(910,138542827675701),(911,18135842856281024290144260),(912,18135842856281025699545094),(914,8892362091552025682056),(921,8412530547011919970441),(924,8892362091551219843205),(925,62129319895113),(926,1044962122311188646),(983,250089278182088114108220383238),(986,238713322386694149),(1034,56630687973449),(1035,56630687973455),(1036,1024062),(1037,712789),(1038,4612194980716322824228),(1039,679998),(1040,110511187443849),(1042,53328394526728),(1043,1071984270166614182),(1044,68727060881470),(1045,14315123807345938309124),(1046,102265185853589),(1047,40134322102289),(1048,1040457422299799716),(1049,712755),(1051,99516071190662),(1052,8389361724),(1053,959382182841196677),(1054,1157562001754161216),(1056,33854018585810625662386222),(1058,3763397025106856566790),(1059,140754200109225),(1060,8707894651363880632489),(1061,1024110),(1062,901207),(1064,1139527817807634633),(1065,8389509182),(1066,139104932995273),(1067,846776247426293908),(1069,106115355779241),(1070,990909029768831124),(1071,9445818456959310438560),(1072,901171),(1073,9445872508951536042172),(1074,1153060608666992819),(1075,508963387641036817),(1076,3320765255823988736044),(1077,17181909207),(1078,2097401),(1079,117110606307475),(1080,117110136283270),(1083,120960709206164),(1085,31131979875570177766735876),(1086,7584145470),(1087,12617949332),(1088,6510190624),(1089,106115691356337),(1090,12013584516),(1092,56631627382820),(1093,77380587498685011130130452),(1094,745534),(1095,32989308690452),(1096,1139534415481462938),(1097,46733808001044),(1098,131407076188334),(1099,77380144857964063808397509),(1100,1139543211976958105),(1103,1253508),(1104,8892235973167320187016),(1105,1040445326731427912),(1106,66498778846676556148187172),(1107,1080899648857907232),(1109,8389492796),(1110,33854018585800178959499308),(1111,68725651284021),(1112,8560320698775009566884),(1113,117112150016204),(1114,45633759518740),(1115,10000318596),(1116,35737349390367),(1117,53330676416543),(1118,900803498021822473),(1119,9445746397716005118153),(1120,139100905971886),(1122,1761412),(1123,139100369043604),(1124,138555311210687),(1125,30226466255621554296102916),(1126,4612194984565687156772),(1127,12148048020),(1128,9335097462319832735945),(1129,99517748191253),(1130,463926291520200745),(1131,68726255427661),(1132,68726255132717),(1133,8560226109437798129797),(1134,56631627227183),(1136,454892702644117542),(1137,8389492828),(1138,9335160511064878760114),(1139,486444289657053225),(1140,9445602264932790042685),(1141,633901471333153050184327495884),(1142,360328107062009881),(1143,4169401049959085973529),(1144,508942494772543496),(1146,67626139820052),(1147,4612100396326712680473),(1148,563003285440045109),(1149,2140029502323630850052),(1150,218254266122244),(1151,50583239548948),(1152,414377898519330836),(1153,1139547611097530583),(1156,71335183677961894102401192),(1157,328801260268757017),(1158,8412616116498780954676),(1159,33854018585804027250196524),(1161,563017029805252677),(1162,12617949348),(1163,328789163828887577),(1164,1040433780048076967),(1165,810698516166377497),(1166,125906699329709),(1167,70126147164364328548991125),(1168,4538191810746502094868),(1169,563009333223923732),(1170,1040441476293132328),(1171,4612194984565687418948),(1172,141303956250688),(1173,106115557138606),(1174,6678284360167790911561),(1175,851279296895164548),(1176,382843355278901268),(1177,382835108740366361),(1178,103366241173637),(1179,99517749108884),(1181,105559626096665),(1182,98961750958101),(1183,756683907134595081),(1185,9999482905),(1186,4501510013223724130348),(1187,117112082432093),(1188,139103053717710),(1189,35738154688537),(1190,8560320698775009263749),(1192,108312969494662),(1193,40134926139417),(1194,70126147164364328548991108),(1196,1153027620096835751),(1197,68725651243059),(1198,563000534983155732),(1200,3726571094801937383449),(1201,68725987041312),(1202,131945757810729),(1203,127007083520086),(1205,563017030140862524),(1206,33551713343925724385755180),(1207,1753287),(1208,116556621946973),(1209,563017031214342189),(1211,9298023809293577765012),(1212,138551351550127),(1213,8188207151),(1214,67625669918740),(1216,130299712094256),(1217,118211795779732),(1218,8187813919),(1220,35738154696735),(1221,6912925769),(1222,60480052453446),(1223,116558434312324),(1225,508946894765105169),(1226,8188207207),(1227,1121531563320606945),(1228,117658348617861),(1229,136904298913985),(1230,9076811512392852299974),(1231,12617949317),(1232,1108009218089869510),(1233,14429503620),(1234,563009333827960868),(1236,454892702778163205),(1238,131957435981998),(1239,4095641104608263618604),(1240,815249399827603589),(1241,62129320009798),(1242,62129655570480),(1243,9445872500153832251552),(1244,9445818439364976574623),(1245,9445746393866908729503),(1246,9445818456958974943392),(1247,139104932995287),(1248,127006345052247),(1249,1564797),(1250,563012082606833700),(1251,117111142907997),(1252,16711999717),(1253,140754200436967),(1254,508946894630821896),(1257,1153054008711544992),(1259,5132068667752713950691749931401348),(1260,1153027620096704657),(1262,9445872513900143747260),(1263,139104395731104),(1264,14315051745353585434628),(1265,959382182505652377),(1267,8892371100950437871782),(1269,1085473625753428145),(1270,106115691421877),(1271,1153054008711487648),(1272,1031423832416747653),(1273,135255970693295),(1274,127006345150639),(1275,8560329696077853819015),(1276,1080943079768596521),(1277,9482639885309171630216),(1278,16510140467),(1279,56631627399206),(1281,8389140511),(1282,8855301943827497287845),(1283,66498779297098099254927508),(1284,16711950529),(1285,8855391997672062066729),(1287,9445746381770133438623),(1288,136901949825159),(1289,8855337958878606925848),(1290,1139534415078768788),(1291,139101174472878),(1292,138551150149807),(1293,959382179284066437),(1294,8855301925678172479529),(1295,9445818439364506919072),(1296,77380144857966260683284512),(1298,125355601207437),(1299,140754200363223),(1300,17181909224),(1301,16712007895),(1304,250093509938992619872183500836),(1306,14647106647829904506884),(1307,218258897182724),(1309,10268852356),(1310,959366238378991749),(1311,454896551270432809),(1312,1153060605781156000),(1313,139103321989265),(1315,553998283530739753),(1316,4612194980714644938793),(1317,77380513806358535904559166),(1318,15503507543),(1319,8187682863),(1320,508942496047636512),(1321,25692551701197325070286852),(1322,508960089106317320),(1324,508960090381459488),(1325,86867928424473),(1327,77380587620358628872519861),(1328,382843355748802580),(1329,609136625549358410579149946928),(1330,77380587534779238151790760),(1331,9076653866061908017193),(1332,401455),(1334,1837530776884428881),(1335,77380144848943668265959486),(1336,901211),(1337,454889953395154949),(1338,508967237811044429),(1339,118210385412126),(1340,37480722248671019093557292),(1341,50583642480660),(1342,532539),(1343,10804731924),(1344,53332421550148),(1346,53332421550112),(1347,46731391868947),(1348,508960089911697440),(1349,7121298999747663880337),(1350,33853465129440271045066768),(1351,34088887427092),(1352,4575211414528975290444),(1354,990909030104211589),(1355,4169419068205819101221),(1356,33853243727977340482420752),(1357,3726625152843020312601),(1359,1761310),(1360,118204009816089),(1361,869298093987987615),(1362,483359),(1363,22542136057863),(1364,83418980840614721986035716),(1365,68727060865084),(1366,9298185950420471021628),(1367,1837537375027994656),(1368,2361457992901419450412),(1370,1071983720276877513),(1371,167679415926828),(1372,33852284393686771224117264),(1373,1040453574143418569),(1374,990910129817288852),(1375,981902929958609095),(1376,25390246441303524251942918),(1377,67076719501344),(1378,167681563672652),(1379,382828510462550021),(1380,59380540940324),(1381,106115557138556),(1382,139101174407316),(1383,18610672678221916912980718385530798089),(1384,35737349513248),(1385,59380540940356),(1386,139101174407332),(1387,55531578957860),(1388,29319587423469843238879257),(1389,68723839295520),(1390,33853944789827131569438764),(1391,25691813696313195137073177),(1392,68725986992160),(1395,1153027620096835759),(1396,1153027620096835743),(1397,3320765255824458498092),(1398,77380144655278989489987729),(1399,1958010),(1400,7674638255618497020040),(1401,8560329699926614810760),(1402,8892371093253386739848),(1403,1837521980522930254),(1404,138553499295951),(1405,9445872508951535780027),(1406,1026924081281597608),(1407,1787975784061992985),(1409,53331616145440),(1410,436895898267099168),(1411,62128917127200),(1412,132504104681649),(1413,68725986992188),(1414,131947905490976),(1415,131954817900576),(1416,486444291670548557),(1417,968391031363379333),(1418,8560226111637156855941),(1419,68726725247067),(1420,9076766473647598149791),(1421,1044949476249747589),(1422,70126110207823587592184006),(1423,7382507551),(1424,62129319714847),(1425,959382182505652371),(1426,8389533799),(1427,4787215711312250152694669966196900),(1429,12027664488512367419431),(1430,13466573575556983988228),(1431,277331515718200808123054522372),(1432,56631426162767),(1433,563017030878896181),(1434,1013431426489106636),(1435,123709890928846),(1436,33853944789819433645621292),(1437,136905372541121),(1438,53331213099025),(1440,9445746397715132653728),(1441,9445746389468392456351),(1442,139104932864215),(1443,905307647540011140),(1445,16980582625),(1447,9445872513900143747292),(1448,9445746396616359248032),(1449,139104933036225),(1450,16980582641),(1451,136904567349449),(1452,508960090381033489),(1453,508963389319012425),(1454,815235655193903236),(1455,1049447026616762533),(1456,87971199090823),(1457,2028451434957481429006789376000004),(1458,8412674663849263308932),(1459,8412530547011919970436),(1461,53331683188767),(1462,1085497268072390820),(1463,1302660),(1464,9076834016644946051240),(1465,139104932782273),(1466,8188207183),(1467,3320805789321354878980),(1468,161084493905996),(1469,120960709206212),(1470,454917444139032612),(1471,1031445275242807497),(1472,508946894630887441),(1473,66498779297103047728365716),(1475,77380144848956865694474416),(1476,9445818456959444656288),(1477,9224480049372071608498),(1478,4612194980714980483113),(1479,120960574963845),(1480,53330676228116),(1481,9445818456959444811977),(1482,328798509677707281),(1483,9076883578784056991945),(1485,8043649699386536173714),(1486,70126147096801536703266948),(1487,463893304023654407),(1488,1031441426750709908),(1489,626470506219336877185846263984),(1490,14647165178680061501444),(1491,53332488495129),(1492,117112082899092),(1493,292768063391268881),(1494,1108007568553951367),(1495,1121518367436087431),(1496,9335137996365948010660),(1497,37480131907821365780660300),(1498,62128916733969),(1499,10805321820),(1500,53332488216601),(1501,8560329692229227577479),(1503,53330676514847),(1504,1031445275242733716),(1505,8449599694788474871961),(1506,138554573168781),(1507,1031441426146295955),(1508,1040457421158785193),(1510,1139547611433148585),(1511,8781695141207319584934),(1512,9445746397715199697049),(1514,16711999657),(1515,508967236401635369),(1516,1062977070777794597),(1518,9335137994715606622356),(1519,8892375602350102446216),(1520,1031441426146336915),(1521,9335137994716412084412),(1522,4501446951832146714645),(1523,1253406),(1524,959366238378950809),(1525,2040040),(1526,1139527816666587289),(1527,2292135137996457148764911801876486),(1528,16711983305),(1529,1139548160517439581),(1530,125906229469332),(1531,136905372770519),(1532,131957436039345),(1533,127006345150630),(1534,72241878047169870420320452),(1535,1842018980395655174),(1536,123709689569481),(1537,563017029805056045),(1538,5839003679),(1539,14832083004),(1541,436871705521192977),(1542,116010624778388),(1543,1031442526463664276),(1544,292763115857379348),(1545,490936345016475718),(1546,901258132033129809412350246956),(1547,8449599694789079015572),(1548,8560081978854747472005),(1549,77380144848956864352297136),(1551,8412679160296561352741),(1554,563012082606809141),(1555,9335137996365679403184),(1556,1139534415213011092),(1557,40134926082068),(1558,633901773564580919047368442025),(1560,136905372737705),(1561,495452590436966473),(1562,495452590638293065),(1565,1324083581899038729),(1566,31133160660864922755940356),(1567,508962288800735305),(1568,1013416029299310728),(1569,117110136447109),(1570,2064446),(1571,811095),(1574,454892702778335252),(1575,1044931881915957381),(1576,1153060608667254963),(1577,86863633391633),(1578,116551789518869),(1579,3542193746401240399948),(1580,47834259382345),(1581,35736208482324),(1583,125906229338245),(1584,27203967239142594794635270),(1585,990909029500002437),(1586,8117526773515532419205),(1587,3726656680787848798228),(1588,30829121195326570865147908),(1590,508963389251854384),(1591,436899746758729745),(1592,17044108091400),(1593,46732801155080),(1594,37783101318059662709833774),(1595,140754200338633),(1596,22972247214602081519443974),(1597,109408991109221),(1598,959354691828908165),(1599,9445746396615688069265),(1600,216195324652494865),(1601,103912238358629),(1603,549493036447842323),(1604,35737349382169),(1605,120960709206149),(1606,1139534415213011077),(1608,55531914371117),(1610,31131795439656287464644612),(1612,436884902143983641),(1613,30225285519868054475153412),(1614,68726725238869),(1615,328789163828871193),(1616,139102919499972),(1617,486445391383273513),(1618,454911396825079828),(1620,309518561313305554164793163820),(1621,633901773564567414845756317716),(1622,508963389520404553),(1623,62128917282889),(1624,382843355748802585),(1625,743134073912107033),(1626,34156176249234388490338350),(1627,508966136688746544),(1628,454910297112125460),(1629,6678284360168126455881),(1630,222852783928994738480156295172),(1631,68723436593188),(1632,8188125263),(1633,802210535703367721661031981077),(1634,3726625148993857298457),(1635,6107619398),(1636,56630956449865),(1638,454917444138770437),(1639,436891499951816712),(1640,7382507579),(1641,283753167957860360),(1642,68726724976693),(1643,309517654139239919536151314476),(1644,8892235973167320187033),(1645,117661570236615),(1646,508942496182009901),(1647,62129789599789),(1648,309519165997571786765207502926),(1649,563017031214809165),(1650,222105711403052),(1651,1139534413736255647),(1652,887297097791078533),(1653,77380144857966263972266129),(1654,67627347927078),(1656,33551012273072582468943916),(1657,4575080794195117850668),(1658,56631426015279),(1659,508950742452011053),(1660,14647097629632178044934),(1661,22541666254855),(1662,319781964573900807),(1664,8389255239),(1665,68725315878991),(1666,283753167957860388),(1667,68725651497020),(1668,563017030409134125),(1669,10847144905045612494854),(1670,319778115947659271),(1671,76472970819353782246613160),(1672,1139540462862303342),(1674,4612176961917619044372),(1675,68723839213601),(1676,454899300049461268),(1677,8892371098750475092164),(1679,9076843046387410583687),(1680,12953575596),(1681,26391030702085),(1682,14161526950),(1683,62129655373895),(1684,292763115857453076),(1685,224308627095628),(1686,490917101146767368),(1688,6644490310),(1689,7583809583),(1690,633898146602645627224366383278),(1691,132506252427473),(1693,1783494178157273166),(1696,391858250309730311),(1697,1157564208629153856),(1698,123314603001751481291939888),(1700,98966248267908),(1701,1085497268072390852),(1702,8560320698774204096645),(1703,1085491218207908000),(1704,508966136890007593),(1705,8388993063),(1706,88521356869648),(1707,87971198992516),(1708,106113677393950),(1710,12147957909),(1711,1819489987679658030),(1712,10671407236),(1713,8264952076524132671509),(1714,79169199546393),(1715,8855247886883912065045),(1716,98966247743509),(1717,77380144848953015792959657),(1718,1085478022457639057),(1719,17593863905287),(1721,123705863905344),(1722,125906699329705),(1723,77380144857960215047700649),(1724,2028451434957481460533086279319558),(1725,508963388110798895),(1726,130303201681506),(1728,139104932864084),(1729,67077793103919),(1730,9076870067983295496291),(1731,1013432526336262303),(1732,83568588398613),(1733,490925348289396781),(1734,1819522976518250549),(1736,67074571862063),(1737,62129655119919),(1741,8892407130296810021038),(1742,418877101442646084),(1743,74357793388417197140197542),(1744,8301958181607116439685),(1745,99517145063577),(1746,4021678471983831351342),(1747,33551713172779043142451252),(1748,7084410011351044702356),(1752,67077793480751),(1753,563003285440184340),(1755,62129655373872),(1756,139103322218702),(1758,70126184003803232857030790),(1759,3136216737647807332357),(1760,1112516666678870180),(1761,13355860100),(1762,3800470672084522532871),(1763,141303956119616),(1764,37782363340203724858834988),(1765,136905708314793),(1766,563012082338537545),(1767,1035951067987058784),(1768,7584145499),(1770,722987208486467894123423760388),(1772,62128917176352),(1774,4575080794195117850661),(1775,74355948470745069173530697),(1776,4169450593402942365729),(1778,7584145459),(1779,16980582593),(1780,139101174472756),(1781,139101174136884),(1782,633899657538392573543294845096),(1783,9445818460256972906672),(1784,77380587593330981982445756),(1785,463918595744276488),(1787,8560158547195238596744),(1788,1040437628741451942),(1789,77380587593330981445533873),(1790,33852284393686771089858576),(1791,9445872508950931841198),(1794,76473819464168312550514860),(1796,11953981098307493601284),(1798,16711983176),(1800,119860794851527),(1801,328785314934104084),(1802,3578997148809330630676),(1803,77380587633869427754893521),(1804,88859811116179601865359365),(1805,270245118056177705),(1806,328789163828887559),(1807,14905230449475850674213),(1808,745559),(1809,77380144830928721678827695),(1812,887268506998317097),(1813,508967235126427693),(1814,238718270792957957),(1816,83569393803297),(1817,633901773084934039686385827993),(1820,436889300794343433),(1821,1736791),(1822,29139474219027),(1825,53331683188761),(1826,127006076666023),(1827,1324114368627269641),(1829,8302034753246746378385),(1831,990909029164556421),(1832,8560320698775479427205),(1837,1031444175731146949),(1838,62127776047141),(1839,959370086871089305),(1841,8560329707623531487365),(1842,1139543209829441713),(1843,139103322218580),(1849,68916889244803528857551001),(1850,86867928686625),(1855,1302552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696052,get4 s2696052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cc0068c050611 0x85472386b90d0e 0x148453140b38a62 0x7bc31b865b0af6) (w 0x17c02c81990166 0x93c30c81c90386 0x2f8c04a850d0ede 0x63c14d81650992)) (q (w 0xf8404c812f031a 0xa9c0b2818f0536 0x4c426481e117c6 0x4bc36a81ed0132) (w 0x30ac3bb40b3812a 0x1df405980c304a6 0x209c11681d88167 0x3448c81ef0086))) (q (q (w 0x4c630082850506 0x4bc0598bf50131 0x193c30c860e83b3 0x60c0c381310a52) (w 0x11e46ba850d0aa2 0x15445e48e6303b2 0x25409780b30132 0x30041c983b88167)) (q (w 0x281c65080db001a 0x2640c786d50992 0x153c29382670b3e 0x1434059883106ba) (w 0x1e2c04ac095025e 0x15d2059cbeb0133 0x2ce059857316aa 0x262097c1451619)))) (q (q (q (w 0x272c059413186f2 0x231a0c1c0990cce 0x284415681b310e2 0xbd404786110502) (w 0x38c445341d98166 0x2f9a0ecc1d90eee 0x7643c4842516d6 0x1df404c81830f06)) (q (w 0x18445a9877a8307 0xde40c180b30132 0x15742a240b38132 0x5bc5be4183871e) (w 0x78607189f083b3 0x320f6c461092d 0x22d4239422d9636 0x135c26084fc84a7))) (q (q (w 0x12141a5847c84cf 0xa6e26e8e4a8507 0xc2638e8bbf0ee9 0x283a19dcd311661) (w 0xd2e50f89b913d6 0x4a405e82c30239 0x1b9422740bd8cb2 0x385a08ec3cd079e)) (q (w 0x18d408e844716fe 0x2f444843578986 0xdb626184ff0c6a 0x1fcc1abc46306ad) (w 0x1ffc094889087c3 0x55427d83e11036 0x1e021f0c4c309fe 0xf3c22785d91206))))) (q (q (q (q (w 0x18d42618655079a 0x111c63b8e1687cf 0x18d426183e707d3 0x18c6f987ee87cf) (w 0x1f6c28f87650e9a 0xf341e7844f023a 0xf9c40d83e9082a 0x54427d863507c2)) (q (w 0x47626184ff02aa 0x206c1f0c0950efd 0x130c09484fe87cf 0xfa4448878087d3) (w 0x1e0208ec11d07ce 0x2f427f43e99036 0x130c31a83e91122 0x10f61ab877e817b))) (q (q (w 0x130c27d84ff02b6 0x20bc3ed415b817a 0xd5e1ab87650e9a 0x113e3e580950f99) (w 0x1efc25482e51059 0x18d404a8463142a 0x30143f442e58986 0x18d432c82e50f2e)) (q (w 0x56c1ab815f089e 0x13fc27d8133023a 0xb9605e836d0986 0x28545c780b90951) (w 0xb94145877f08c6 0x2f4261863502b6 0x12a4161882c8173 0x130c31a8463142a)))) (q (q (q (w 0x56c5a587f282b7 0x130c31a80b90cb2 0x10f205cc0bd023a 0x13ec05c80bd0892) (w 0xf843c040b98986 0x17dc13e8d78817b 0x50409b8742823b 0x1e4c09a874882b7)) (q (w 0x135405c42c382b6 0xb963c086710173 0xd5e3a680630fb5 0xb9440d8d810f15) (w 0xce2172c2e507ce 0x2b54174818d1a42 0xf8642d833686db 0x275a098c1310efd))) (q (q (w 0x8bc15685fb016e 0x348419b8dfb04ee 0xa041748671031a 0x290c5668ad50056) (w 0x39e07f80e6845f 0x125a13bc0ff0f01 0x136445f443d8712 0x12a664688c488f3)) (q (w 0x1e0225fc1330229 0x4c63bf81310952 0xaa614382a907c1 0xb2619b82c910b5) (w 0x82c0ea80510219 0x348419682ab07c3 0x290409986570592 0xaa41728ce7023e)))))) (q (q (q (q (q (w 0xa410942a98ce2 0xa6326800d0302 0xaac01483e10cb9 0x18dc42d83371a42) (w 0x24f452081330552 0xa607f81050ce2 0xf44206840b0475 0xaa626584f7092e)) (q (w 0xaae20083e507a1 0x1d1a164c49709f6 0xa543dd43e1852a 0x60c08683e100c6) (w 0xf4411d85970b86 0x4cc16484d9013a 0xaa462882a9127a 0x69c15682790c16))) (q (q (w 0xcac1988a170492 0x39c08280290596 0x19c46738a411486 0x186c098846b05ca) (w 0x43667686608053 0x206c3c080290eb1 0xfa409840298262 0x92626c843c8307)) (q (w 0x8b213cc4ab11fd 0x10cc1c4810501fe 0x4c423580e68553 0x319c48640e78306) (w 0x1ddc3c2893d1236 0x1d74633876a8593 0x39c164875f1ad2 0x39e25580290262)))) (q (q (q (w 0x1d743b5888b0ebd 0x35a444587788593 0xa409880e71a1e 0x1a4a1f0c7850ce2) (w 0xb2c32e84750af6 0x1ec41a384019962 0xb241f087a50f52 0x343c09886711ad2)) (q (w 0x1d02073c02901ce 0x39142a442c998a6 0x22f43d443e18a1a 0x15da206c115127e) (w 0x1d8c39f876f1426 0xc0c6c144338eba 0x8bc6b48372887b 0x1d64098802901ce))) (q (q (w 0x30c566893c8053 0x39e0988133021e 0x31c2098c4d91681 0x4c41e8422f80c2) (w 0xb9433880e7136e 0xa63ac81830052 0xa4073c0f90f01 0x26dc5a88e671036)) (q (w 0xa40ae82e50ce2 0x3c407c84e88307 0xb9433884ff01da 0x1fe2076c02902ba) (w 0x1944e683470aee 0x1ff43a787dd0852 0x60c5a5881b0f5a 0x19c45208a431132))))) (q (q (q (q (w 0x38ca172c02902ba 0x5743388a4106da 0x219c3f7436d8052 0x1eac505874d01de) (w 0x3be40d87db0fe2 0xdb407782e50fd1 0x22643388a411486 0x5740c180ed0992)) (q (w 0xa407c84eb0052 0x3b607b800c8053 0x3be2d582510ba9 0x1992098ca7f0261) (w 0x4408741838b62 0xb5c19342e58226 0xdce0a2836d848a 0x14e224bc2d91c35))) (q (q (w 0x132e08980370072 0x113c26ec81b0f99 0x147e214857689fb 0x1496364872d0b21) (w 0x21b229fc42114e9 0xb545df45758ce6 0x15e61438b088aef 0xc822cbcb71067a)) (q (w 0x19d4436459f85aa 0x206c04a87ea8bb3 0x181e49588568bb7 0x7660ec85f31971) (w 0x367231bc59316d9 0xf7c62b464b87b6 0x19462ce852c8c9f 0x11ca32cc0c919f1)))) (q (q (q (w 0x326064867188b2 0x2bdc345c6db05b9 0x1a7e1658c068d37 0x76236acab704a9) (w 0x2cac29a41d9819e 0x12bc58b46d78a6e 0x1b9625a89228dbf 0x13fa374c1571375)) (q (w 0x388425d470d8982 0x1c7638780cf0e27 0x1a3a394c0370221 0x31ca063c0c7019a) (w 0x4e4583474380ce 0x1d1e06189c68e8b 0x18f233bc6770c45 0xd1c65c851d0522))) (q (q (w 0x18f614089f08a3b 0x27f23abc5b11095 0x113463f475f8c36 0x37c240476f8cf2) (w 0x1e9606286868f23 0x148e5d485230901 0x7323d4c95b147d 0x13d20e6c05d00ae)) (q (w 0x2d0a3d8c41d096e 0xbc72747b382ae 0x2e841ae8b9c8f73 0x8c4fd87b88f7b) (w 0x93c2cf47bf81be 0xbc01584808f83 0x29a3e1c461005f 0xe544ce47c58266))))))) (q (q (q (q (q (q (w 0x2cdc3dc47c78c2e 0x1184260847e8fff 0x110e2638442901b 0x208e0fe81f7064d) (w 0x2c8a413c50d0e79 0xf541aa482d88ca 0x20d62af8626905f 0x396a25ec4190979)) (q (w 0xd7c3c844df89be 0x5c422e83968f23 0x11fa1cbc51b0bf2 0x240a41fc46501b6) (w 0x7cc14c48438ad6 0x2ec006484f83ea 0x13e467440bb8056 0x2fa242bcb8f0902))) (q (q (w 0x341db80bf0a46 0x278c27c8b610236 0x13e424240bf88fe 0x24dc5f48b6116be) (w 0x2fc3068465001a 0x1efc6068856817f 0x4ec5d540bf817e 0x13e62cd8c1a876f)) (q (w 0x2cd23dfc40308a1 0x27a21cc4ff0872 0x16c46e4409f8472 0x1bcc6e886c08473) (w 0x216600380e490af 0x13fc28284d51a6d 0x1406603850089ff 0x216e63a84bb0c85)))) (q (q (q (w 0x13fc4de84431669 0x219e02e83ac89ff 0x32022bcc579066d 0x10942e8487384a2) (w 0x21e642b86d690eb 0x37ea123c2470bad 0x352a443c261142e 0x104404f488b8b2a)) (q (w 0x17402b88fc813f 0x224630981ec8823 0x37c244cc6eb0241 0x221a44dc66f142e) (w 0x4e427948878cde 0x153c1198544913b 0x171430b838f0a1a 0xf2c27242338b86))) (q (q (w 0x5ae0b5866289cb 0x105c32f83f9074d 0xeb401c838687f3 0x105c2774387874e) (w 0x190c6d3884a8b87 0x18ac40c88390562 0x18fc60a48a7828a 0x33aa454c62b03c6)) (q (w 0x286a45ac2730cf2 0x2ebc45b48bd81be 0x22fe67a8660916f 0xc12453c8a709e1) (w 0x88c31f886905ae 0x1b8431586631096 0x19e422146638df6 0x2e00588589187))))) (q (q (q (q (w 0x2af242cc1f50649 0x22dc43b48c786d2 0x171246fc461171e 0xd7c46248f3846e) (w 0x237426588fa91ff 0x1a4c65c48dd8a12 0x1e92349c3470afa 0xfd419d47a58196)) (q (w 0xafc10082288677 0x116c22e8bee8403 0xafe00a83508453 0xe4e30c83931a3d) (w 0x634294820f1229 0x6344aa854f0a1a 0x2dc43f48fb8a1a 0x1864060860f058a))) (q (q (w 0x23ea060c2810a1a 0x14a410782a501b6 0x14340d981ef031a 0x2606080090502) (w 0x634294820f0549 0x23ec4f981ee91f7 0x3040048541016e 0x26140850d0c32)) (q (w 0x63c6a6891f13e1 0x6dc026873c8183 0x24006850d0e7b 0x306140850d0182) (w 0x340c7894d0019 0x304004850d0e7a 0x18641cc8d1e8013 0x242a587888183)))) (q (q (q (w 0xb1c2ce86388e7b 0x119c47242c7879a 0xf441b3865088cf 0x186423389a3031e) (w 0xe541cc82810a1a 0x2429e817688cf 0x10cc161840c82ef 0x2a606180210152)) (q (w 0x58c05482f10549 0x11a4006849109f6 0xb1c188860f0cfa 0x2f142d083eb07ca) (w 0xa0428686190a42 0x152c2a8854d0a9e 0x5dc23383990012 0x63c1b3852c8153))) (q (q (w 0x11a4464860e82c7 0x18640548163001a 0xf341cc82810a1a 0x84a054c17708ce) (w 0x24ac0c685a10116 0x348444180ff1b86 0x22e0bb80a90616 0x24d401685a50a59)) (q (w 0x3fc6e1818f13e2 0x242a582810a1a 0x268a016c4670116 0xb61cc802d18be) (w 0x2fec026830d020d 0x331c346408b8502 0x20bc20f84190dce 0x242c64f88ed003a)))))) (q (q (q (q (q (w 0x2dc49b40a9849e 0x1f2c0458bfb1a42 0xdc414087650152 0x317c44f41638fd2) (w 0x143c3d587db02c6 0x2429e85510a9e 0x3ac6e14163805a 0x327c3ee417798be)) (q (w 0xb0e40d87ad0ece 0x58e0b1802d07d1 0x1eb43b3890b0fb9 0x1fc440d87fc858f) (w 0x242a5802d02c6 0x21bc4f68bfa805b 0x1d62045c2810116 0xdc4287877d0152))) (q (q (w 0x1cf4016877708d6 0x242a8854f02ee 0x6940018aa88153 0x1adc35185d3043e) (w 0x14b437386ef0af6 0x23b40b2801d105e 0x19c1a08917193e 0x1d9c3ee82c7049e)) (q (w 0x14c428780a90f5a 0x15442a7828b0a1a 0x5dc016846b06e2 0x342a001c73d0012) (w 0x1b9c1aa8001003a 0x331c360868d0d72 0x242c476841f0832 0x1e9c3e487cd00ce)))) (q (q (q (w 0x22c39e80030ec2 0x15442a785310a1e 0x2429e817706e2 0xf42001c02d08d6) (w 0x231c12584a507d6 0x1184438860f1346 0xb40018399072a 0xe140850d0c32)) (q (w 0xa9432683eb0b49 0x38c463818f0496 0x118430781051346 0x152c140850d0c32) (w 0x27cc1f0402d8012 0x24dc170892b0117 0xc140861910fe 0xb1404581ee8153))) (q (q (w 0xc140886f126e 0x143430c828901b6 0x5de266865a82c7 0x92e3d688f10ff9) (w 0xa26690892b1239 0x1f5c27e88530fb1 0x1e32163c2f50b52 0x694125436790a6)) (q (w 0x54c03380870d76 0x2543d687dd0ffa 0x3344330863106ce 0x23cc1f9878b10a6) (w 0xbd411b8289058e 0x152c2a885310a1e 0x6dc2a485a90066 0xb4001850d0c32))))) (q (q (q (q (w 0x21e004854f0a9a 0xab20d2c1370ee9 0x18640db8281010e 0x2544258772810f) (w 0x153404387710ece 0x15242d4802d0012 0x18642868003036e 0x38c31e402d81ea)) (q (w 0xb60b1802d001a 0xa0410289f30511 0x143430c81b70a92 0xb9c04540878006) (w 0x3449a82e11256 0x18640548087016e 0x9da001c0030502 0x317c51d40879036))) (q (q (w 0x3408282c28117 0xa0415189f102ca 0x154439e824f0a9e 0x21e043808b0012) (w 0x24054c5510eed 0x21e016877f010e 0x1e3a045c0d70115 0x43c3d681370206)) (q (w 0x58e3d5875d1036 0x19c3ca81030fb9 0x1d640878111026e 0x1d92102c0c31036) (w 0x58c10287db1856 0x153c04380c30116 0x2601680090aa2 0xe00480030ef5)))) (q (q (q (w 0x263b2881b0ecd 0x1eb2016c3e90efd 0x2872043c7ab1036 0x10ec055408b93f2) (w 0x2c2404097812e 0x12c431640ab88c6 0x544133416388ae 0x191c1588da482a3)) (q (w 0xf6460942058c86 0x212a11bc64b11c6 0x13a125c8190446 0x131c21f404f8a62) (w 0xa26185828884cf 0x37fa161c66f1be1 0x2f0c73942c78cde 0xd9e2fd8e0485c3))) (q (q (w 0x38f21a5c6790695 0x19bc6164399818a 0xf5e1eb8bb287c3 0x10020e6c0670399) (w 0x6ec28f4401819e 0x10ce13781d6881b 0x10ee33c815d1711 0x217a21fc3591115)) (q (w 0x119e0ae843b0946 0x1eea234c89711d5 0x1cdc0b544918006 0x18ac42d44cd9a56) (w 0xab227ec68d0e22 0x13743e5451f9a42 0x26bc111896c89bb 0x148640c884b09de)))))))) (q (q (q (q (q (q (q (w 0x1fba06ec0dd054d 0x212a29ec81b012a 0x38408d43f787ee 0x13c3c640818102) (w 0x2543d5404f8efe 0x88c29d454b8f6e 0x20bc1d4454d843a 0x135c38645518756)) (q (w 0x118c2608b7e89af 0x168603e8c188b3b 0x1a422d2c18903bd 0x18344d8460f82da) (w 0x300458d460d917a 0x115c22c8c608c5b 0x21aa31cc47708e6 0x12e4546463d8cfe))) (q (q (w 0x6bc197464b8962 0x8441f785a6865f 0x162c64888aa8423 0x193634689e087df) (w 0x19465538ac1021d 0x14da351c3a10911 0x2bfa2d7c5af0336 0x151c1d6470d826a)) (q (w 0xd942424547868a 0x1c464f98b7086cb 0x22c239ec07d1629 0x1e3e3048b9d0046) (w 0x72e30885530395 0x8123d3c8231155 0x55c42f42058c56 0x104408947ab8cf2)))) (q (q (q (w 0x2c0c54386ff0f6f 0x30f23ddca85160a 0xf6432147d785ca 0x1f5a411c4b709de) (w 0x1f5e09c848f0b0e 0x16923ddc1390f75 0x161412345a580fa 0x216e0318c70905f)) (q (w 0x107c2c18de10c89 0x17540fb86d490d7 0x7ac58446d58ba2 0x222e13782e9110e) (w 0x33c244bc86314c9 0x2a9444084f303ea 0x262458f8a69111a 0x22f617f813f064a))) (q (q (w 0x15a442482ab0779 0x212649587788557 0x2ee2463c3db1225 0x121c06a48c98956) (w 0x14641ee865091cb 0x704002451b8a36 0x706318816a800b 0x23ae3bf84b51595)) (q (w 0x254478c81b0fd9 0x23ee0a2832691e7 0xd92482c8ff0779 0x4643064365898e) (w 0x18361408be88233 0x241e3be8b3b0f11 0x13c2486cb5d16cd 0x222c19f491192e2))))) (q (q (q (q (w 0xd0446a491385d2 0x17ac6cd85e29233 0x23ae47584f09237 0x2cba276c2d109d9) (w 0x38a4242491d87ba 0x217248fc4ab0c82 0xe341dc485d898e 0xe43eb81d09273)) (q (w 0x161c279888107ea 0x258c08982e5091e 0xb9613e8c8683a3 0x169439e85a10b4d) (w 0xa4137856f170e 0x2dc21fac4470cf2 0xb0650c82f30582 0x1dca179c5791bd9))) (q (q (w 0xfc42bd81131156 0xb046a7813309ee 0x14400f82f30596 0x2c6c1ad8da10aaa) (w 0x136426a849507a2 0x34841fa861b088e 0x7e014867901f2 0xb021adc3eb0b4d)) (q (w 0x179c2aa87110502 0x19e40148331170e 0xe3c58d43eb888e 0x171c2f443f18aaa) (w 0x134a154c4470552 0xf3c26c847903da 0x7b62e388950796 0xe261c484d90825)))) (q (q (q (w 0x43c3b989230ec9 0x12ac26080310186 0x268427d83af076a 0x82c1c483d109aa) (w 0x179c2bd859b0422 0xc2c04d82a903da 0x5740af832d1a42 0x1c4e982f30266)) (q (w 0xa433c86e90c36 0xc61fa844707e2 0xca410781ed0bcd 0x19e40148d210616) (w 0x165a04dc61b088e 0x7b2108c2610662 0xa42f383eb03d2 0x19e419e861b088e))) (q (q (w 0xd6c00f8b9283db 0x7e0148679041e 0x19e404d821103d9 0x8446741ed8c36) (w 0x7c160818f0e72 0xa417981ed041e 0xfd422383f10c36 0x1584018401f8cf2)) (q (w 0xc2c04d8b090552 0xfc433c801f060e 0x9a427c401f888e 0x26e00f802c8063) (w 0x99c26387ab09d1 0xf2c1e6809b03db 0x2f7a04dc01f0cf2 0x12141ce80210aaa)))))) (q (q (q (q (q (w 0x111c1e884c118ca 0x346a108c35f000e 0x55c4cc42678716 0x19e4101843b0a06) (w 0x8441338007088e 0xb24089420386be 0x1ecc3ac805104cf 0x80c03c83bb00f6)) (q (w 0x111c33c835f0422 0x140c251850480f7 0x84606789008407 0xb2134c7e9183e) (w 0x1e2400f809b00f6 0x1ee1a08bd8803f 0x99c471857b1169 0x99e4f787788137))) (q (q (w 0xeec028809b0f19 0x217c25584470052 0x23543c2409b8cf2 0x300c158890f0eee) (w 0x206442588390496 0x353c3bc42a98c56 0x15bc3c682a90583 0x26c1a0835d08d2)) (q (w 0x2d0c255840f0812 0x19e4014885f0a06 0x1dda04dc3f3088e 0x8be6ac8741045e) (w 0x57c11742a98ade 0x256435442c989d6 0xdbc2d38607041e 0x103c5fe8b9306ba)))) (q (q (q (w 0x35dc6b58e231bde 0x13ac15482c904de 0xf4422386790052 0xb41e8809b02be) (w 0xaa60ae87588137 0xbd432382cb0671 0x1dca164c62b1032 0x217c25582c9113e)) (q (w 0x26c33c80290552 0x171c0d784328137 0x35ac2d381e90416 0xa4137856f1aee) (w 0x8bc3ac41e98cf2 0x16740f4820309d6 0x119c260876f079e 0xb404d84470cf2))) (q (q (w 0x7c462801f0f12 0x2c242cd8d348137 0xf2c1838d210616 0x23140f6802c83d3) (w 0x7c04d83cb079a 0x7e3be87890cf2 0x11dc463845715b9 0x7f40b784730137)) (q (w 0x18ac49186471202 0x1484092816283db 0x206431f84f11046 0x12d447181fd0c56) (w 0xbbc1748896824b 0x7ec14c41638cde 0x1d02101c2d91156 0x21fc54580c31816))))) (q (q (q (q (w 0x29ca0f5c30d03d6 0x1934368814304b2 0x33041cb86fb0ca2 0x1e1c15c85090346) (w 0x24ac32289f50b16 0x161c12581eb0596 0x1e043bb87851032 0x12dc3158281062e)) (q (w 0xc3445384af096a 0x35820f5c7790206 0xa04080877f147a 0x1cac4548304845f) (w 0x92c66086fb0dc2 0x143c00187871032 0x12dc315831703d6 0x12d41178123095e))) (q (q (w 0x7420f5c779114e 0x1ee400641d18272 0x1194083422f907e 0x21c411782a2820f) (w 0x64a154c4ab0502 0x34940208c171142 0xa8c690892b0362 0x1c14089370542)) (q (w 0xae609c810e8363 0x1dfc15481b10186 0x12ac25a81eb0eea 0x1de43be8789114e) (w 0x368c0ef41b18f1a 0x7ae137856f010a 0xaa61408e5f1221 0x13c447584ab05c1)))) (q (q (q (w 0xca609982a90593 0x1bc04089710c8d 0x3c431582cb0592 0xcd4139806e8103) (w 0x3740c58d210552 0xca404080f1113e 0x6c43c6875903d6 0x1e0c3bc877d0f12)) (q (w 0x15540f44081803e 0x3206ec44109f2 0x370c22583bb00da 0x133c5f6886f02c2) (w 0xdbc0c9859901ba 0x24d4161833715d2 0x2b34489888b02c6 0x19bc17782e915aa))) (q (q (w 0x1e243bc82810102 0x652036c77d003e 0x9c240402f805e 0x9dc006408186be) (w 0x58c082878082c7 0x348401782130102 0x226c30283071612 0x166404a86570616)) (q (w 0x374267866f1a42 0x34842cc83071612 0x2ee43cb402f8cde 0x2600482691036) (w 0x1b4145801f005d 0x582017c7890efa 0x246c225832f010a 0xbc2b78a4107c2))))))) (q (q (q (q (q (q (w 0x7c6908b090b32 0xc1c3c4866f0efa 0xc2c50b830b061a 0x1d74651876a805f) (w 0x1e2425582c68103 0x58e30d82f281bb 0x1e24337802f07fa 0x6564408a908317)) (q (w 0x1d9a0d8c53d0ff5 0x2404a87991772 0x176c3fb400981ba 0x7c0c5800901bb) (w 0x19bc01783fd00da 0x263c4877d0586 0x2b2460583dd18f1 0x1d9c3a788d5173e))) (q (q (w 0x62e3d687f9183e 0x5bc0a183990a35 0x152c3b2874d0a12 0x62c04a881b11e6) (w 0x58c31d81b101ba 0x1b400f800915da 0xb0c337802f07fa 0x2e6a004c7890efa)) (q (w 0x3a416384a701d6 0xcdc1798b090bf6 0xbc1fe800913be 0x2c72004c7890cde) (w 0x318c32e85df12de 0x3e444f83cd094e 0x2c2407580e9023e 0x19bc161814f066e)))) (q (q (q (w 0x4a40b0411f8aaa 0xcdc1398b0901d2 0x3a608f866f13be 0xd9c5cb803107a1) (w 0x186407486030c6a 0xbc00f80090aaa 0x263c4877d0cde 0x4ac023844b0139)) (q (w 0x6cc6f7823b0bd2 0x1db2018c5550b7a 0x98419b40818102 0x1e24337802f0012) (w 0xf745cf8ac08013 0x9f406785190f0e 0x28fc38c82990bea 0xb2c3c2877702de))) (q (q (w 0x23c4b384e6813b 0x2742aa85bd0366 0x27650b828b0212 0x984337803113bd) (w 0x1fe460f8ac88063 0x2b240b7808681d3 0x6c4074809511e6 0x285c018808101f2)) (q (w 0x20651080dc8063 0x197a043c8f30ff1 0x21c42687ad148e 0x3e409980810b52) (w 0xc42bd875913be 0x19bc3be801f013a 0x285c13082cb005e 0xc603687890012))))) (q (q (q (q (w 0x1c42040c3e70f01 0x24242f185fd0c16 0xc42b08593040e 0x19bc036828b0efa) (w 0x285c13082eb005e 0x582017c7890012 0x35b462780731ac2 0x29040d38df719b2)) (q (w 0xb8c130802f0ade 0x1df400f8009142e 0x32a2004c7890cde 0x1b74182402f896e) (w 0x21e40c80318d86 0x74a04ec0cb1979 0x33c08a40e9859a 0x8fc6af812c823f))) (q (q (w 0xa5406286948253 0x4b61278c9e8257 0x2cca0b0c2d50ef5 0x1f1c1e841638be2) (w 0x1c54061891e8317 0x2fa0d9c16f134a 0x1844312875901c2 0x188a05fcbd510da)) (q (w 0x2fc3bc8c251b8e 0x2f543bb40bf8c22 0x1df20f5cb8d03d3 0x1dfc4678165103a) (w 0x35743ac42078ef2 0x8ee16b86c88427 0x1de42ac8213040d 0x19dc3bd80bf03d6)))) (q (q (q (w 0x2fe4e487850c22 0xa820b1c1630529 0x1dea0f5c2811906 0xbc457e42079412) (w 0x84e5088101062a 0x25c3a9814114a1 0x1f0c3ff810703d6 0x148c3998a05144a)) (q (w 0x38c1658979119e 0x1894109800d133e 0x42431d86110a86 0x25e18b85590502) (w 0x18ec467897714cd 0x41e12783170502 0x1e043be8ca50efd 0x32243cb41eb8f0a))) (q (q (w 0x986349877c8427 0x84c1308c890f39 0x30c0f58103049e 0x15641038097020e) (w 0x18444e48bd5017e 0x1dea04bcbd50eee 0x282405fc785171a 0x1de45ea89c90eee)) (q (w 0x2d140164097812e 0x1e341bc80970f1a 0x5bc4524097812e 0x41c25587a8820f) (w 0x25e04b8788820f 0x1d620f5c30b13e9 0x2c1c3be420781f2 0x109449d84f28427)))))) (q (q (q (q (q (w 0x9a606a877884c3 0x5bc096889d14ed 0x390c3e8412d884a 0x1de43be8425025a) (w 0x1564103878911ca 0x24aa096c1e91392 0x9ce140899f03d6 0x9de3f087450f39)) (q (w 0xaa63f387450f45 0x72410b803b1089 0x109403383ab12c2 0xb64298877d02de) (w 0x2dcc1548a4905a2 0x7a410381030ab2 0x4b413987790f12 0x40c2ac8277118a))) (q (q (w 0x4b63c489c9040e 0x7a613d82cd147d 0x12dc25783ff0df5 0x18ac4bd84ef0d8e) (w 0x292416c82d1084a 0x1e04059878d0f02 0x4b43be83e90efe 0x1e144e48bd50f12)) (q (w 0x2f543bb85591392 0x344e18a1084ef 0x9cc3c68b6701b6 0xaa62ac80b30502) (w 0x2942161cb070f91 0xb0c3be8e1511a6 0xaa62ac82810552 0x15641548b070ec5)))) (q (q (q (w 0x243413981ca8553 0x1ba161c28101ea 0x1040238aa3014e 0x24540068a2503fe) (w 0x2d9c49580db15fa 0x4cc140827303d6 0x24ec7188760808f 0x2cc16182a9008e)) (q (w 0x1e62037c5590eee 0x35409f876701e2 0x8ba023c0470f9a 0x397c43681cb0ca6) (w 0x3543b380f50c1a 0x30c70940a78502 0x9cc5b28b670ece 0x1bc3ee8047014e))) (q (q (w 0xb43bb82810ab2 0x272409682770ef2 0x11e3c4809717aa 0x1e0a037c57d1199) (w 0x31a2023c047012e 0x8d44a24097844a 0x16ec1ca84e6814f 0x356333878c8167)) (q (w 0x249a023c553008d 0x12bc277412d8afa 0x72e4b98cd6827f 0x4b4349846d0a39) (w 0x6cc524412d8afa 0x10c4fb41ff8afa 0x8be15087788087 0x2a5407187b91819))))) (q (q (q (q (w 0x9de2d88c7484e7 0x1b92150c2db0f09 0x7643bf42a9819e 0xb0e16c86c483b3) (w 0x20aa164cd550ee9 0x362c32242e38d1a 0x2c943c342e985b2 0x1e3402382eb8f12)) (q (w 0x1e7426d87f885df 0x1f6c40d87dc85e3 0x211c1778379168a 0xbbe61882ef0cd2) (w 0x21e2179c0470f0d 0x142466082db096e 0x2b22183c5ab0c56 0x18920bac58102ea))) (q (q (w 0xd742b284810bfe 0xca61af8dbc862b 0xe72196ce5b08f9 0x1b6416e432f809a) (w 0xd6e49a87788663 0xd9e02e80cb0221 0x49625a81251071 0xce619e8e650671)) (q (w 0xb6a1b7c51508ed 0x29a42ea438998ae 0x1e9c672438b8b66 0xa0e1ae8282872f) (w 0x25721d7ce5b1a95 0xa143bc43b585aa 0xf2e2fb82e8850b 0x5321e6c99f0ef1)))) (q (q (q (w 0x293c2ea414d8d4a 0x2aac09543e18b66 0x18ac4b982d104f6 0xfc60fd89b487d7) (w 0x21a427e8425105d 0x231c20f83ac87eb 0xe94114848c87fb 0xffc31583e10746)) (q (w 0x1c0c172422980b2 0x354455886c911ce 0x338c20f85ab048e 0x54c1fa88fd118e) (w 0x18ac1148c751156 0x388402f805907fe 0x5fe0bf877880b3 0x1de2114c29f0ef1))) (q (q (w 0xb9c3bc42478546 0x3860708778853f 0x1de2151c2a50ef1 0xa2c07242a5854e) (w 0x35e06b877881cb 0x1de206dc0db0ef1 0x6143bc40e381c6 0xa061408778830b)) (q (w 0x1de20c3c1870ef1 0x63c3bc418d831a 0x6461458190831f 0x1de20cbc28b032d) (w 0xbb43bc429d853a 0xb9e48a8778854f 0x1de2176c8cf0ef1 0x24dc3bc43f593c6))))))))) (q (q (q (q (q (q (q (q (w 0x104e4bb87788813 0x1de2219c8c10ef1 0x297c3bc443b93e2 0x11a6399877888cf) (w 0x1de2236cad50ef1 0x150c3bc447990fe 0x133e41d8778894f 0x1de2269c8710ef1)) (q (w 0x2f0c3bc44e99422 0x13e65c1877889ef 0x1de227dc8830ef1 0x2c4c3bc44fd906e) (w 0x12e02587788a0b 0x1de228dc92d0ef1 0x317c3bc451d9886 0x14f665d87788a43))) (q (q (w 0x1de22a1c28b1ac5 0xa2c6b3454b9b52 0x15566ba87788aa7 0x1de22accd4d0ef1) (w 0x2c9c3bc45799cbe 0xb8617087788b2f 0x23a1a5c34b0ef1 0xa2c6a4408f8516)) (q (w 0x166e145892e8b33 0x1de22d0c82d0ef1 0xa243bc45a590de 0x2ae14580aa8513) (w 0x1de2005c28b0015 0xc3bc41e183c2 0x169e145878e8007 0x1de22ddc60d0ef1)))) (q (q (q (w 0xa2c3de41198232 0x9ce13987788b7b 0x26a2141c28b0505 0x24ca145c34f1126) (w 0x4c1a7c4750bee 0x11c3f74015802a 0x36c40e545fb8fe6 0x18ac2be8b75193a)) (q (w 0x183618088688c0f 0xeaa303c8d70c0d 0xa62308c3f71a02 0x38b2326c0d11b7e) (w 0x206c3cb46518196 0x206c3fd4677812a 0x1184196468d8bf6 0x8ee167823a865b))) (q (q (w 0x182406f859b0a59 0x3206fc47d090a 0x166e07f81051916 0x11841e8861b0491) (w 0x9262cd84c70982 0xb640e181f71155 0xa422744c182ce 0x20022cdc4870bb6)) (q (w 0x113a2edc7a30206 0x1e0c01487930206 0x166c3c6444f8bb6 0x40c3cd444f889e) (w 0x206c01487f70b37 0x1372349c44f0f1a 0x11ac34987930206 0x113e17e8303089e))))) (q (q (q (q (w 0x34b2300c601048d 0x1584293469382ce 0x1cb21acc3590b2a 0x163e2c782dd0db6) (w 0x64219cc66f0671 0x149c240802b0416 0x12062fe85ff1b82 0x2ccc2c6c3df0b19)) (q (w 0x31b22cac2d50c8e 0x1540e44695849e 0x1aa630086228d4b 0x17fe35485ff0a45) (w 0x32fc66a816f0b19 0x55c1a5458d83c6 0x1aa604a87808697 0x1184229848d0f01))) (q (q (w 0x2f8441083bb06e2 0xf8c268448d86ba 0x1b862b2878a8db7 0x118c2468c010db5) (w 0x17d42d7871e8dd3 0xa6414a816702da 0x1c461208d7a8b5f 0x34a38cc64109dd)) (q (w 0x944434874107a6 0x1c4438c85d7027e 0xb4416c8781102e 0x1e2420a84530b5e) (w 0x1e343c187870eee 0x30c2b0854f0066 0x318c5e08283001a 0x123460084610dd2)))) (q (q (q (w 0xaaa069cbe108c6 0x2084231860906ba 0x3842141c48d17c2 0xaae30483bd11a2) (w 0x25241f280df02ed 0x37e231860507a2 0x1eb43fe80ef0e9d 0x1e2c077c0950362)) (q (w 0x153c06f843708c2 0x34c15585650ac2 0x123420a882106ba 0x34e1418be108c6) (w 0x1e2c3c080950db5 0x34c27b80e1062a 0x118c230848d1802 0x11440778af881a7))) (q (q (w 0x175a06fc41507c6 0x1d0421582510e32 0x1e344ae87770f12 0xeec1c689490f06) (w 0x6d206fc4ab01be 0xd742ce84c71802 0x2f84006807116fe 0x232077c0d30f22)) (q (w 0x13ba024c3bb0092 0x1e0c5db8049082a 0x1c425580c301be 0x2362a78bba8093) (w 0xef2024c0f70091 0xfd40248569009a 0x3bc038808d1742 0x2dfc3c88be1001a)))))) (q (q (q (q (q (w 0x370a024c35d01a6 0x37e069879117c2 0x1c406f86e10779 0x1e445f0800d0092) (w 0xf02024c35d01a6 0xe4419740df968e 0x10d4038808d077a 0x2f843c8856101be)) (q (w 0x341ae80d30092 0x1265f080d30f22 0x1e0c3ac8c6f0e81 0x112c22384150092) (w 0x12ac2b0835d0772 0x2ec30c8b8a80e3 0x134423184a51742 0x2be41ce8831087e))) (q (q (w 0x13ac0388487012a 0x12ac5dc8a9e811b 0x2343c080490eb2 0x12fc281408d8f06) (w 0x3405b8bc68177 0x842d38ba0816f 0x1c9405b835d00fa 0x1e0a046c561011a)) (q (w 0x289c3c540b78492 0xac1e0852f0bba 0x303c2b0835d0042 0xac45b878a8057) (w 0x1584312402b981e 0x1c401584930f16 0x2343c5402b811a 0x19cc240861e811b)))) (q (q (q (w 0x15841ae839f05de 0x164c33385e081a7 0xecc20580d315f2 0x2340238dbd073a) (w 0x15841ae80710056 0xd6439284d08057 0x2f742de860900e6 0x1c00580ab1742)) (q (w 0x1584024835d0056 0x119472880e48017 0x2c23e84850c12 0x2e2b0804906ba) (w 0xae1e884351271 0xd7400585a10019 0xac220804480e3 0x156430484ce8057))) (q (q (w 0xd740158070811b 0xae2b0800b011a 0x2eb428683cf065d 0x1584046800d0bfa) (w 0x2c23e84a30b42 0x1c6015846306ba 0x3403880410779 0x2c2d08561011a)) (q (w 0xcfc49d407186ba 0x1d643c184f50266 0x149c14e85df0bba 0x11420a80711162) (w 0x345d0847d0956 0x234015859d08c6 0x1241ae800b0b42 0x36c006400b8ac2))))) (q (q (q (q (w 0x97a015cc0f0a0a 0x116557810f154e 0x1c62d6837d1319 0xa5a046c63f19e5) (w 0x1b02055c1bf192a 0xe5c19140d3895e 0x1334371830481b7 0x39601c869081bf)) (q (w 0x12bc0fb8adb056d 0x5146c88327096e 0x18ac16a88391666 0x3de01d819e81df) (w 0x341a0bbc2cd111d 0x34ca0cfc8691b92 0x345410841b585fa 0x5941a741bf819e))) (q (q (w 0x33c29385290682 0x946379838683ef 0x16ac1f081a919d9 0xa0e42c83228353) (w 0x1b0c2f686f30dad 0x33b214ec6850cc2 0x2e4a10bca4f042e 0x63c15142ab8cda)) (q (w 0x115c1a18b788547 0x11cc23b801d02f6 0x94215bc0cf0422 0x109425e42518d82) (w 0x346068828a862b 0xa2e68083f7074d 0xcbe62a8d890ec9 0x227a1a1c3790059)))) (q (q (q (w 0x4a21a7c5bb0f72 0x1dda094c7b50d1e 0x2a3444c406b80d6 0x16d41fd43598dfe) (w 0x3424672437987ee 0xe4640d8764871b 0x1dda1cbc0211305 0x44072439d8aaa)) (q (w 0x1e32008c3ad074e 0x2e7c09440e592e2 0x8ec5278ad0874f 0x258c37d83c901b6) (w 0x36e31581470846 0x1dda0a3c1df0eed 0x25c441c4187830e 0xa1412341df8596))) (q (q (w 0x1efc1dd40d781ae 0xcd2142c49509ca 0x372c3bb43b39386 0xef658587828773) (w 0x11e46f481df0f19 0x226437f41df8f06 0x1bc038842506ee 0xb843c387890efa)) (q (w 0x20e425584b7095e 0x16ec0b2846b0596 0x12c6f4878d01ce 0x11e40ef884903d6) (w 0x1cec3ef404b8502 0xb2c03788030092 0x201407385bb02ca 0xa040ef884903d6))))))) (q (q (q (q (q (q (w 0x37a43c6804b100e 0x262c3c3404b88f2 0x12c2e4806d00df 0x11e442481eb01ce) (w 0x464620404b8502 0x12c07580f5001a 0x37a4592878c80e3 0x1c43f787f108f2)) (q (w 0x206c42482c103d6 0x11e4140804b02ba 0x3d427e404b81ce 0x1e12025c04b00e3) (w 0x379c3c640e79366 0x1e2208cc2f3164a 0x1dda0efc1190bb2 0xac434241db83b6))) (q (q (w 0xa5c2fa8c9085c3 0x360a1e7cddd19e6 0xf6429243d3889e 0xd6c4bc8b7087c7) (w 0x6943ac43e58502 0xfd67188782834b 0x4ec00680750e81 0x2d8408d80eb0eea)) (q (w 0x1c607880710266 0x1d603881010349 0xf943008cb30ef9 0xb400684d309f2) (w 0x20e4255810301f6 0x18ec18b82810376 0xb428e800c8237 0x46a09dc10301f6)))) (q (q (q (w 0xb2c2268af1047a 0xf943008469144a 0x134c21d835b0f12 0x3ec016800d164a) (w 0x1ddc14087870206 0x3ee18b863b0276 0x91c0b28d170385 0x40c0cc802d09a6)) (q (w 0x4ec3bb80fb17f6 0x1c41fa81a50502 0x20207dcd6500ea 0x69407d878d0206) (w 0xd6c4d140fb80e2 0xbd462282810866 0x134c209411b8626 0x3ec08d802d0102))) (q (q (w 0x1c40d283170502 0x3ee038875900ea 0x1e2208dc0710eb1 0x22401080b1089a) (w 0xc442a582011052 0xd6c1f2897905ea 0x1e343c383170502 0x2266b08615008e)) (q (w 0x1e244d98dcb0f09 0x2241778c3106ee 0x1e1c30a87810686 0x46c6b28103008e) (w 0xfd403a80fb0f16 0x1c60388133034a 0x1d6561896315d5 0x22606189490905))))) (q (q (q (q (w 0x100207dc56f0eed 0x2f343bb411b868e 0x70e269877e8277 0x1dea100c1b10d19) (w 0x206c02742ef8096 0x5560aa829a809f 0x2e8a14dc2810a3d 0x86c10b43138492)) (q (w 0x86e2d98276842f 0x163a0b1c2d502c5 0x12d4325427783fa 0xf963158d908687) (w 0x521bcc37d06f1 0x14242654015819a 0x6ce0d98106819b 0x1dda1bec56d0eed))) (q (q (w 0x9943bb426384c6 0x6060c0877684cb 0x1dda0bfc17f0eed 0x9b43bb425b84b6) (w 0x9be137877684db 0x1dda1fdc5670eed 0x158c3bb44018ae2 0x108e2b487768817)) (q (w 0x1dda21ac5570eed 0x9c43bb44378aba 0x97612e877684e3 0x1dda03fc07f0eed) (w 0x2143bb40838106 0x1ce0398776810b 0x1dda0c2c1850eed 0x6bc3bb41a7834e)))) (q (q (q (w 0x6260c48776835f 0x1dda03ec07d0eed 0x75c3bb41ad835a 0x7560ea877683af) (w 0x6e20eec1dd0eed 0x6ec0c941b98376 0x6460dd81908327 0x138a0ddc1bb0ae5)) (q (w 0x17242064285850a 0xb6434988aa881b 0x149c1058190887f 0x9bc0ee41918a56) (w 0x11460d785448883 0x15e2229c5b7117d 0x186422844638502 0x17d4320851888a3))) (q (q (w 0x37f2234c2970532 0x11f60e481c511b2 0xa4c3d785f71a81 0x120e10180308903) (w 0xa5a094caa70251 0x4e06581110026 0x2d8a246c0231345 0xf6c1a944938bee)) (q (w 0x12962238af2892b 0x76c5fd81811a41 0x12f601b8c728303 0x12fe06386710d1d) (w 0xc3a265c40b0bc9 0x9740f7430f8b6a 0x1c194425d84ca 0x1fa426d8796800f)))))) (q (q (q (q (q (w 0xca666d845084cb 0x1bfc37784190241 0x17402b84110d22 0x2c401f80ac8243) (w 0x9542c18cb6807f 0x79c38b86cb0976 0x10400640b18d92 0x28dc3be40419aae)) (q (w 0x1b14020800f099b 0x3e0ae80eb154a 0x3862020c4450a59 0xfaa222c00100b2) (w 0xb4400080cb0e42 0x25cc5bb8869099f 0x18c05844d18c56 0x190c66a8b3300ce))) (q (q (w 0x13442c1882307fa 0x92c315897307fe 0x1d6c3d187951c42 0x1332058c81b0cee) (w 0x92c36288330026 0x1336552862b12e6 0x28dc22281af1381 0x1aec26687630eda)) (q (w 0x92c4b982f50d8a 0x206c3158819164a 0x802058c0b1154a 0x806243808f012a) (w 0x21342d584458f1a 0x6bc52640b18162 0x402f8e18899b 0x54a02fc6bb146e)))) (q (q (q (w 0x1dd4552805f1c42 0x1f7a0a9c3ff099a 0x1f2437d8823001e 0x1b1c42585b11406) (w 0x18ac4b98aa50496 0x206c3ed80950fce 0x2c40a987951c42 0x2543ed400f8f0e)) (q (w 0x16ac425873b0fce 0x5ea007c00f1036 0x9ec65f82950032 0x2c635786c305a2) (w 0x33720a9c18903ad 0x10c11644d185a6 0x153c2868233080a 0x10e1c78617156a))) (q (q (w 0x41a01cc0390221 0x303c3f5422d85aa 0x28ea119c0c3019e 0x6142dd446588ca) (w 0x14340c4894c89c7 0xe3c48244e58152 0x100431244f5886e 0xda61b489828803)) (q (w 0x11c2ec81bb1455 0x7bc143818089ef 0x76c131825b032e 0x60621b81af03ba) (w 0x1e07d8007113d 0x189a0cbcc7d1aad 0x76e31180e10bfe 0x199c27cc37d0c4d))))) (q (q (q (q (w 0xfee1fd8bea89fb 0x3842dd84650a45 0x41400640e197d6 0x38c3e182ec88cb) (w 0x64630481908a07 0x382012c025072d 0x61c17640e18a42 0x6bc21a81dc872f)) (q (w 0xfb410f88e083bb 0xb44447421f8482 0x32fc30783c887db 0x209a282cc750b06) (w 0x214a28ec1af0152 0x1002291c2fd0b6e 0x26bc42545298c2a 0x21240d3829a8a57))) (q (q (w 0x309c1b5429f853e 0x180c12e85271762 0x164c4318b4f058a 0xa43e542c58816) (w 0xb2c1a08cb086d7 0x149e06788631956 0x5745e884430871 0x116c3288b768873)) (q (w 0x3482221c8150bee 0xa7c19b82e702fe 0x135c6c3433784de 0x14b60bf82e689af) (w 0x15163ee87bb0fd1 0x33da153c2a70a59 0x1ac4393452d83ea 0x126c24e454b82f6)))) (q (q (q (w 0x3143db86c4893b 0x2ccc5ad8c748a9f 0xbdc2f785f308b6 0xbde1bb854d102a) (w 0x167c59985cd1865 0x205417b85ef0be6 0x152e2a5859485ef 0x58a15bcdc9056d)) (q (w 0xc522aac3ed1672 0xc5665c847708ae 0x3872096c3470259 0x1ec23b4557833a) (w 0x18bc4b5407b852e 0x13b4362455985a2 0x10b2064c0c911fa 0x2cb4540455d9b6e))) (q (q (w 0x106c0fe8a790b22 0x7f62ea86b30ba6 0x4e45448dd915b1 0x23140e182a28ac7) (w 0x29620e1c281020a 0x4e402242a3896e 0x15f469381ca8acf 0x315c32141cb843e)) (q (w 0xd4c23a45699a4e 0x12d41b786e48adb 0x191425c8b3886df 0x5bc240456f8c8e) (w 0x15c60318ace8903 0x1f42118189028d 0x315c3248868828f 0x108e20883a88313)))))))) (q (q (q (q (q (q (q (w 0x15ce0f18add19a9 0x156e033855b1c25 0x7e410e887b1089 0x327c1928d230562) (w 0x384c1278a51122e 0x15e673a877a83f3 0x13cc20b83a514a5 0x33945348324874b)) (q (w 0x37122c7c6fb15d6 0x17c42fa816b06f6 0x2ffc23781f30526 0x163c1698c11064e) (w 0x1bec39a83c909e2 0x2c1454284f3082e 0xce4104833e88df 0x9c40ac866f015e))) (q (q (w 0x1d043bd878d00fe 0x109c20b83430eb2 0x13cc278846f082a 0xe9203fcb0f0b92) (w 0x45402e8057160a 0x1df43bf807f18aa 0x2be081875a80ff 0x2a3a0acc63f03a5)) (q (w 0x1b8c43483050a5a 0x12cc25680cf15ee 0x19920acc38b02b2 0x207a104c65f1242) (w 0x2a8410343398636 0x53c2a9407f80fe 0x37343ea87a103da 0xb2c09288f90b86)))) (q (q (q (w 0x33ca0a7c4b51072 0x1aac1e441ed85c2 0x19ec0a741498292 0x53e275861d0c76) (w 0x1fc07c87430eb1 0x5a4434433f8efa 0x32bc3c44169935e 0x125c51f8b388687)) (q (w 0x16cc12086b2874b 0x1bb41aa83f8882f 0x28fc395816d15ba 0x3354168858d197e) (w 0x12dc31581e304f6 0x3e405741e3895e 0xfe630d8400815f 0x180c2df831d07a1))) (q (q (w 0x132a18ec5eb0bc6 0x184c09d44278b26 0x3cc58f87748277 0x1e2402387870b56) (w 0xfe410940f38276 0x13ac3c480f307ea 0x18f2079c78b0276 0x3cc3c5831709d6)) (q (w 0x4ee1be8a2a81e7 0x137a079c0f30f16 0x1e142bb877509c2 0x2dec1a0878711aa) (w 0x1e2c3bf804711be 0x84e07984ab096a 0x2382237c2f30f15 0x93c0f4817510f6))))) (q (q (q (q (w 0x132e0dd8bea8967 0x2e3c43b80d901d9 0x2e3c2cc84ab08c2 0x1dfc255846110ee) (w 0x1b245368bd681b3 0x7a40ba88e10336 0x1e12076c24f0b56 0x1a54076877d17e2)) (q (w 0x3cc06c84ad0f12 0x1e1206cc46f0f16 0x203a076c9030abe 0x2dea076c0ed17ee) (w 0x3b45aa87f51232 0x1e2c10980f30956 0x392076c0d908de 0x364076846b16aa))) (q (q (w 0xd242a540d98f16 0x21dc5c7859881db 0x2d143c640f388c2 0x252c54f42138f06) (w 0x84c3ac82d509bf 0x3663c580f901b2 0xc72109c67509f1 0x8aa18ecb4f0b26)) (q (w 0x8ae3fa880f019e 0x2761ba837b0139 0xd5218ec6350639 0x13641964355803a) (w 0x2fe40a9432d89aa 0x3fc2a08395001a 0x14340d784510182 0xd2443340c18c36)))) (q (q (q (w 0x30605480c082a7 0x14ba11cc5b30471 0xd841e080231302 0x8c20a85d48047) (w 0x3643bd43498aca 0x1dea06cc78b03be 0xb44161439583be 0xf0655c81c68587)) (q (w 0x190c2fb86511239 0x23d4067847308ee 0x3fc03544d5819e 0x2b404f88b480d7) (w 0x3484106820f007e 0x57c4ec833d061a 0xc4a01fc679089a 0x19b405c8c27157e))) (q (q (w 0xe3c0d784e6813f 0x66c10b81c6815b 0x8360ce853a8173 0x106423b86390742) (w 0x1df406c8342841f 0xc4c5a287828627 0xb6c405433d8f16 0x184c1dc82a08687)) (q (w 0x1e2c19e80d90f1a 0xcb445b433d8f12 0x1e0c50a8c8d0992 0x5844ae432d88c2) (w 0x266c46283690186 0x364196878d0f06 0x1892196c78b0626 0xcf4309832d0376)))))) (q (q (q (q (q (w 0x2f5a196c78b008e 0x83e40385ab041e 0x1f3c6f38dcf0f19 0x201c3f58543041e) (w 0x2ea107c047100a 0x2ee0338bd7082a 0x2ec26d81a5023d 0x16ac33480670efe)) (q (w 0xa43bd8c5505e6 0xcb410787890f16 0x1e2c06c8313067a 0xb5462a895c8177) (w 0x23dc3bd411f8f96 0x2ec3c68a09023e 0xcf418980d9041e 0x1df43ac832d0f16))) (q (q (w 0x47e457878c8177 0x1daa05dc0f90175 0x252407941a5860e 0x83e23086131632) (w 0xc1e05d83f90f15 0x379c4088b570685 0x1f42189c0470fa6 0xa12196c80f1bce)) (q (w 0x100c012835f00f2 0x252455f8891118a 0x214410780f3098a 0x224203cc46109d6) (w 0x83e36d83b10946 0xd7c1078c7b0775 0x3fc0068b8f004a 0x184c03c81050c4a)))) (q (q (q (w 0xcb423084eb0f12 0x319c3e5402596ae 0x1e46f3822a80f3 0x1f2a03cc32d0626) (w 0x1e406787f51bce 0x1e24189802516ae 0x1e245ab82a0804b 0x692012c02500f3)) (q (w 0x1d846f3877316ae 0xc4c0128487073e 0x20f443640258f12 0x112446d4025804a) (w 0x15941b083490116 0x36403c80248117 0x9618380bb0f16 0xbcc5908ba7015d))) (q (q (w 0x943c580d90f12 0x6c02d811080f3 0x5bc1cc88d50966 0x2d5c02387870f0a) (w 0x1e2c05d8307004a 0xc5c04588c48037 0x22e023876d0b56 0x674362865918cd)) (q (w 0x7a40ba88e10336 0x9243b2808b0ed6 0x93c00d876d0ed2 0xc1c012804701b2) (w 0x1e2403c878b0176 0x1e2c09d801b81f2 0x6c3c5855f09ee 0x1e60ec8784804b))))) (q (q (q (q (w 0x6c0128675144d 0x6a012c77b0f16 0x47a045c78b137e 0x96012808b01b2) (w 0x1dea045c1030f3d 0x17241cf80bb920e 0x47e012878b0036 0x47c45788430f19)) (q (w 0x1e2c00d802501b2 0x15042e083288037 0x2a430c81af1b3e 0x51c44240258a1a) (w 0x367c185825b13ea 0x6bc21b850d0726 0x15468640d98c32 0xd9c5bb411f870a))) (q (q (w 0xf2412f810e8277 0x15020a3c225046a 0x5d628681af0152 0x2dba0cec1431add) (w 0x193c32241a580fa 0x3b20ecc62b1072 0x2984662829903f6 0x43a076c2d502c6)) (q (w 0x5bc1d341e9819e 0x7ba0fdc145018a 0x22cc23f420f84c6 0x6c08b8780844b) (w 0x1dea08bc78b008e 0x8c0c8422b8232 0x1e142b2835d1742 0x10545c880c303f6)))) (q (q (q (w 0x8ac12785ab09e6 0x1e1c40d877f0a52 0x2f9a011c789008e 0x11c3c385ab163e) (w 0x8c3ac81df0ef6 0x6c3c081170f16 0x39fc2bc40238f12 0x1e2401181191276)) (q (w 0x1e2a011c7830f16 0x2d2c3c6411783be 0x39a011c0230f16 0xddc023878707f6) (w 0x11c3c3801b0f02 0x14a43be40e78f16 0x39e3c580e70233 0x1e220c8c73b0f0d))) (q (q (w 0x11c0c840e781ce 0x77e70681918f12 0x45c01180e7017e 0x1e2c00d87810f12) (w 0x39e0ca84f08047 0x3208bc4af09d9 0x1e02039c07d00e6 0x13e4011401b8036)) (q (w 0x1e2c494807d8f16 0xc745a741958046 0x8c06a807c83f7 0x12dc0a340d58f16) (w 0x11c40284f112c6 0x8c33980d51316 0x51e00d878b00fa 0x1f8a076c0cf01d9))))))) (q (q (q (q (q (w 0x123a115c0470a52 0x2e4406580c5187a 0x8d627884b712c6 0x3543c581470456) (w 0x1f7a06ac01b032a 0x19cc0a380d50a52 0xfd4011878b00fa 0x1f433981950212)) (q (w 0x44a03ec78b0046 0x262c00d40d58266 0x199c41a414788de 0x8ae1f28720832b) (w 0x8c2e481470175 0x1afc3be40bb8f16 0x98e3c586150046 0x98a11ac1450469))) (q (q (w 0x8d43c68263828e 0x8d605d801b08de 0x2c2af89970fbd 0x200c339861e850b) (w 0x2ea142c2850fc2 0x51c142807d045a 0x98c3c680230c2a 0x6a03ec78b046a)) (q (w 0x2faa00dc07d1c76 0x6c3ac407d86fa 0x2ee1ca878a8037 0xc2200dc0f10035) (w 0x6e05d801b04c6 0x8a05dc56b17d5 0x6c3c1878b0aea 0x13c421784ee8037)))) (q (q (q (w 0x51e01d85508047 0x12dc2578b750df5 0x18ac16882db0d8e 0x98e0fa8e2a846b) (w 0x50c142c2551a89 0x3142088ccf14aa 0x22340c186fb151e 0x1b240f380310d96)) (q (w 0xa863a286c50d8e 0x145459e82550bad 0x1bcc3668425070e 0x133440842f38d0e) (w 0x4aa183c01b0402 0x314149801905e6 0x4f422f4309852a 0x5ec356850b0bf2))) (q (q (w 0x95409e8ac48617 0x145428985d70bf2 0x15c52a8b3d068a 0x64062830b0612) (w 0x9ec0e98293052a 0x4f621282a10c66 0xc1c09f84b70275 0x18cc5ba813d195e)) (q (w 0x10941c584250542 0x4f630c81748277 0x146209fc7870f0a 0xa4c2fa813f0b02) (w 0x4ec66f85a91cba 0x7452a413b884a 0xa141c3401d80ba 0x2c1c37886cf0286))))) (q (q (q (q (w 0x5ec35686b50d62 0x742d885b3084a 0x2a5c1c34175852e 0x1bfc36886f504aa) (w 0x50c05a8c3f0df6 0x16cc21282f3160e 0x7614b801d0b62 0x2d602b80390755)) (q (w 0xad4446801d02e9 0xc1c67982b10566 0x109405a813b0a5a 0xb44043401d8b66) (w 0x14b43a285b3003a 0x33ca00ec4250276 0xb84212852d0716 0x214c1f08030816b))) (q (q (w 0x2d617080b50c56 0x4ec2968745003a 0x14b4046401d884a 0x2362d9813b084a) (w 0x104444683fd10d1 0x18ac16882c30062 0x1d142d985b1011a 0x314212813b0a5a)) (q (w 0x4ec29680b5003a 0x763c484250e8a 0x72012c0c10049 0x15c1d5401d825e) (w 0x18cc4ca408d86f6 0x16ac66f81a90542 0xc441440b5884a 0x337c05a82e119e6)))) (q (q (q (w 0x10942d587450352 0x7600e812f0f12 0x134416682430a9d 0xbfc4c488b9021e) (w 0x1d6400e8782816b 0x109444e8a9e803b 0x1e3400d82010f02 0x72c26782e28183)) (q (w 0x32bc40c84af0062 0x20bc20b889d14aa 0x18ac03383fd084a 0x3040a788ef1a02) (w 0x3063c4801b003a 0x3040a289650ab5 0x18c454840c1803a 0x10944ca8caf02b2))) (q (q (w 0x4e40a288ef06ea 0x16ac43a83dd160e 0x304592806714aa 0x763c18789003a) (w 0x1bb434781470389 0x13b432386c70522 0x9046698d828183 0x7600e87588277)) (q (w 0x461c380110df1 0x1e320a3c1b11021 0x1d1c276414f8d52 0x12bc657415987da) (w 0x6c6614878c82eb 0x80608781cb8186 0x1dec121c0290f19 0x50b)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15504023604),(2,25389360857959355314749446),(3,596756620066346974458428850216),(4,1139516816717905992),(5,132506520821961),(7,7379409264752982679605),(8,252565762871169663307878670354),(9,29140413784069),(10,382835107062423557),(13,983093),(14,1080987066072375349),(15,123708011053128),(17,831929559901807478700528697409),(18,1080990919531495464),(20,16980385985),(21,8449577176790337634356),(22,1753300),(23,37783027504065619404734508),(24,2361467000100271521822),(28,39034340671495),(31,1085491218207867025),(32,71335072956957909446852756),(33,8855477612803018793106),(34,37783101263996123733032985),(35,2040039),(36,125908377215129),(37,12953264180),(39,68177841938519),(44,309519165185860993329194672137),(47,14647174209521030963241),(52,21762140573662811898560516),(53,118207231893544),(54,106110388863028),(55,15435751497),(56,4362502177),(57,110510717607976),(58,309521885637853974523158036512),(59,292766964148019217),(60,8412670100868289601561),(61,584377824689260301902013677588),(62,16712081448),(63,7933054824773782511656),(64,16980295801),(65,110510650499112),(66,110511187370024),(67,4611974280692464189470),(68,9335011883480209981461),(69,126458266435614),(70,463914746983424007),(71,1139537709519003701),(73,44863027004546143139845368848773611526),(74,139102516093015),(75,2068986531211024009514944210993156),(76,139104865656919),(77,170161456459304728462840461282468753145876),(78,255042851727963566798520131605),(79,76473450466227646342176944),(82,504459239197581316),(83,36876370028333696415178796),(84,128108608659496),(85,255031667983396377978766172164),(86,8781695141207319584808),(87,14428651544),(88,118781573913544846685339688),(89,8892375605649576943782),(90,34154847921511150764941337),(91,118211795820640),(92,56628003282952),(93,16712081609),(94,139102583201876),(95,8412580057467071143977),(96,93547249854324932695719897700263682508894799583576068),(99,1824004580007124998),(100,309512818251381413798393987076),(102,463926289104052231),(104,55531041890309),(105,14499703845221684592716),(106,10804731912),(107,90170222338100),(108,8855477612802079203368),(109,563003284970283025),(110,1139533865389334624),(111,2271882438953858980907658984669214),(112,9187509990133435932724),(113,117107988668468),(114,138552692973661),(115,4575229428927484772384),(116,382841706414252057),(118,2535603291679103660281139795656729),(119,563003284097769497),(121,990910129816928309),(123,2619698892536864374823),(125,132506789158952),(131,7858875980883054469161),(134,60480052248614),(139,563003285842649141),(140,16710697000),(141,633901772789227628772362461209),(142,247613700187344257582085865478),(143,807167736100484485985459273753),(144,18777373904276899189622926607334391817),(146,68725986992159),(148,2398315442904628404242),(149,247606143699950350403966803974),(150,4612194980716322824245),(151,1080917241782345753),(152,77379554458557169306640404),(157,549501280100622344),(158,130857387728936),(159,130848729628712),(163,1035945570361876582),(164,222852783929044282474708008976),(165,14942295063412919697424),(166,14462679734539102961680),(167,117662039375993),(168,8302021238599640670361),(169,382849953690755077),(170,1013430876330254481),(172,959374481158529077),(173,711647910324084761),(176,105561505374261),(177,563009331411722260),(180,31133160620332525237403679),(181,1648384541343924302),(186,563012082338586697),(187,35738087759892),(188,88255311515560969450618884),(191,95118829191208),(192,69823878703372083495608360),(193,7583948862),(194,90718635196456),(195,125905154768936),(196,20771134768315858466097421907279626286),(197,8523409191831168762060),(198,125905692565556),(199,125905155432500),(200,136905304498249),(201,1026915284114505769),(202,139104932995301),(203,117108727029896),(206,53327991808007),(207,309510702373046261654355296300),(209,6912925703),(210,110511590023208),(211,11745419304),(212,62129319837743),(213,7583981647),(214,11208286248),(215,15503515688),(216,1013428127953748092),(217,7858875984734096629801),(218,7583834159),(220,1035923583015108649),(221,8855486620552901754921),(222,508966138433806377),(223,4612176957519572533273),(224,1648379043114606670),(225,1031442524784984116),(229,1013428127953551381),(230,3800470679781304901641),(231,1040455223679312073),(232,4612122915424830742553),(233,382838957635182617),(234,792724804889280552),(235,1044931881714614312),(236,4612118413475276505148),(237,9445854479157917065268),(238,1085494515601571880),(239,136905305661527),(240,1031441424602669108),(241,2535578528345141326569956111196201),(243,213858904293420),(244,46732801212441),(245,127006546477231),(246,4575287961427445661740),(251,71335183677961887726084121),(252,279796514172965303870468276230),(253,633901773564580930594052374703),(254,20605326119328444036092139734431039492),(255,7858875987482875699241),(256,8302003224195493003289),(257,68723033874452),(258,4612100384781706362926),(259,1761304),(260,495431696695697428),(262,495452588557541383),(263,869296994543583272),(264,414377898519330841),(265,136905372475432),(267,6912614447),(269,4612194986215491715130),(271,4612194980714175127593),(274,990909029835964564),(276,103366039732276),(277,309504657079761810266274299910),(278,7858875980883390013481),(279,103366039601204),(281,567044245771607813137906212885),(282,309519165702428367590812663852),(283,68724644716614),(284,37783101327068511701778476),(285,1842040971433844782),(287,35737282355232),(289,15101075580),(291,97867541938228),(292,123709488275657),(293,1024047),(294,8855473093258928382016),(296,252566972018359216770139103300),(297,414377898989232148),(301,106114751782952),(302,132503634845736),(303,1842001386330562566),(304,864753257372262425),(305,62129789444141),(306,8302039252440206442526),(307,1153054008711315508),(308,8412152194057900466201),(309,27204041017111690512547879),(310,106114751537192),(311,132504104607784),(312,132503030603816),(313,120960574332980),(314,292756517445337105),(315,37480832969660160476160058),(316,121501739540500),(319,1787960941393371154),(320,1466420),(321,35738289020960),(322,15100510272),(324,125907034955828),(325,68724778934340),(333,1107991622749306932),(334,272377941655830038214613516332),(335,1107991623889223720),(337,563012082338471968),(338,103365100077108),(339,139099831173160),(340,4612172460519162552345),(341,9335137992517187502281),(347,170157800534614500201655375658142950293529),(348,53328394526740),(351,11953868503918762827785),(352,1085491218207735860),(353,1783494176009527342),(354,5192923329040936284947638702899240),(355,1139543211641413806),(356,88514981249040),(365,68727060865116),(367,4575067281746565644332),(369,30226466282644251840389124),(370,549493036447866899),(371,12617809972),(372,563017027187785773),(373,16108011645),(374,11007066164),(375,10268180532),(376,8412728730129971986462),(379,309519165776170314487252295711),(381,1783461190794838047),(389,11145087458782325215402816682407229950603907186692),(391,56631627472966),(392,12819202207),(394,307043285623803574841944604692),(399,30527590793274302167826436),(407,116558433525781),(408,14905527693099577851948),(409,123709689569425),(411,9445840983751727153192),(412,45634095128609),(413,56630687965263),(415,7933054824773782773813),(421,1085491218207727668),(423,120960574496820),(426,11953940565911115702309),(427,7822320286348798533641),(428,18611220419660878860834362446597111824),(429,103366039478324),(434,1013427027905249413),(435,40135731388421),(437,1139534415010627648),(438,562985690569449504),(439,4612140935321770827796),(441,4612122903328390979609),(444,68726389661775),(452,309519165702423879936184533068),(454,14905532228587726839871),(456,116558433804312),(459,125904013918248),(460,29139474259987),(462,125906698272808),(466,20771459333908819869865572055300554793),(471,72846488535441621319852238),(473,869298093987987581),(474,563000535318700052),(475,292768063391260689),(478,123153691615292),(480,2271788349465137299205109686861832),(484,224306412503116),(485,563017029201076269),(486,12617556020),(487,307039657481177570463130697748),(489,4575342035962545569839),(491,4575211414528975315022),(496,67077793251375),(497,37480722248666069948809260),(498,68723839303727),(499,16979533911),(500,1753173),(501,37783101092859337825787910),(502,68723436593172),(503,68726255534125),(504,508963385963290661),(507,8389271631),(510,4612235519709502054408),(511,62128246087753),(512,136905708085288),(515,1035911483017994264),(516,97868145918004),(517,132506789388328),(518,9150616447001911697425),(520,1787969185918369801),(521,9298023809293376192564),(529,14647043595785652609042),(531,76473450493251442659688488),(537,139100905914420),(538,132506789404712),(539,128108608430120),(540,77380144799411771429888153),(541,1031422181135917108),(542,67077792981023),(543,562979093499682824),(544,8892375584755567099944),(545,255041945107399344019871178777),(546,5608368711288796930101),(551,558512880690389039),(552,1044962122311188520),(553,67077122310191),(561,117110606078004),(562,14429601924),(563,77380587620358628872519732),(564,4612140933120600080404),(566,139101174267956),(568,563005484866117705),(572,12617678900),(573,10847149439983603220486),(574,2535578529552997117917126090424328),(576,250090185171618751255503347753),(577,309504354959009893997512736788),(582,118208574070918),(584,1040457421426327604),(585,247613700187312731283102154756),(586,11953940570858649591812),(587,562979093835259945),(590,53882311630898),(594,72846340961486832418758792),(595,1026937826451808308),(596,139103322169557),(606,382835108002078727),(607,14942277077601376845828),(608,562979093499682854),(613,9187559539077065277481),(614,15502860328),(617,117107988676660),(618,20771459311630735788407439703673217049),(619,77379554494589265062920351),(622,117661972824128),(623,118201862553625),(625,959350842195345448),(626,1040457422299242536),(628,136901949448244),(630,68725651234869),(634,8523364153085175857192),(637,106115691323444),(638,139104932995112),(639,9445818456958974992544),(640,77379554490082913703403580),(641,118211795263540),(642,20771479616322655425964912011175411718),(645,213861857525859),(648,37782953708079925550268453),(653,4612140932572992053300),(654,127008962560040),(655,1107991623152009382),(656,125904350126132),(657,68726389481519),(658,37480722248663321169739820),(659,633901773564567414838307233817),(660,16711753768),(661,4612149938672131063852),(670,4612140935321771122740),(671,508967237811183693),(674,64685353669643171256328217),(675,563005483926495240),(678,56629546967087),(680,97926681115942210632744964),(682,2535578529251208416403032958664724),(683,463910897015136263),(684,563003285439995957),(686,6815169433920379027678899676250128),(689,4169401056554209501209),(691,37783101263996123733024793),(692,2535603291982183769008725134245959),(694,802215371738732613350342164484),(695,2535603291679657116643798167175212),(696,2271810629665761341916591599796233),(697,309518863434048459936100737077),(698,16712081633),(707,712723),(710,110016861775403971802210345),(715,4787215711312250152694669764755508),(717,123159731503134),(718,1031448024424554697),(721,7584145495),(722,117110606028852),(733,117108995465268),(743,2951807851951936446485),(748,16712081601),(749,138546787303454),(765,116556286443604),(771,563012082606972981),(774,27203708975712864504741919),(776,68724778934280),(784,14295441557),(790,8560302679977648242821),(795,1139543212379906212),(799,499771),(806,46733271146501),(808,238718270792998917),(817,4612091385279905505310),(833,213856219611140),(836,1787951593732325385),(837,15089995133836673368108),(839,222652312633348),(841,490921499461754888),(843,3186959),(845,2515258979331090100191407926362156),(846,3318031),(847,14832607357),(848,14831853600),(849,391858252994388037),(850,216195324518277127),(851,3800421132488487018521),(852,139102583955577),(856,3252517),(858,3350821),(859,3186983),(861,3252519),(862,508962289069137924),(864,216060075294796),(865,216057927548972),(866,217707194990636),(867,222105241501740),(868,224854020571180),(873,3350833),(874,279807697290302658488111005712),(879,68726725288027),(885,3252549),(886,3318085),(888,3187015),(890,3252551),(891,3318087),(893,222657145061452),(894,27204004159657838140555282),(895,217709342736460),(896,218259904036963),(897,224307217989731),(898,222108194734179),(900,3318097),(902,14647097623035779424273),(903,3318109),(905,12839366271999205343308),(906,486444288650321940),(909,9335065928324669931654),(910,1002760449472315026431040233493),(911,18135842856281024290144260),(912,18135842856281025699545094),(916,21442154627079),(925,62129319895113),(929,382846104058011673),(939,8389533775),(943,14429765683),(978,1769943792292634630),(980,4612140932571314167849),(984,563003284903239712),(986,238713322386694149),(987,1787969186388189202),(992,4612194960923569856553),(994,6493907013966452817953),(995,1040455223410835663),(1030,1013430327111753876),(1036,1024062),(1037,712789),(1040,110511187443849),(1041,68727664812109),(1042,53328394526728),(1043,1044962122512515238),(1044,68727060881470),(1049,712755),(1052,8389361724),(1056,33854018585810625662386222),(1058,3763397025106856566790),(1060,106115557081140),(1061,1024110),(1062,901207),(1063,29140346839060),(1065,8389509182),(1066,139104932995273),(1067,1472739207469973580),(1069,40134254993425),(1070,1013427027905683604),(1072,901171),(1074,1153060608666992819),(1076,3320765255823988736044),(1077,37783433377460240830177313),(1078,2097401),(1081,508929300431577105),(1083,120960709206164),(1085,31131979875570177766735876),(1086,7584145470),(1088,6510190624),(1091,1139543212245393585),(1092,56631627382820),(1094,745534),(1102,53331682910233),(1103,1253508),(1105,1040445326731427912),(1107,563003285909700633),(1109,8389492796),(1110,33854018585800178959499308),(1116,35737349390367),(1117,53330676416543),(1118,6510092319),(1121,8892344070555909496992),(1122,1761412),(1123,68727664648261),(1124,121502544683033),(1125,30226466255621554296102916),(1130,463926291520200745),(1131,68726255427661),(1134,2089338270595290063989420543066116),(1136,454892702644117542),(1137,8389492828),(1140,9445602264932790042685),(1142,360328107062009881),(1144,125358553464919),(1149,436884902009765913),(1150,218254266122244),(1151,118211795820741),(1155,136902150586440),(1157,328801260268757017),(1159,33854018585804027250196524),(1170,1040441476293132328),(1176,382843355278901268),(1177,382835108740366361),(1185,9999482905),(1186,4501510013223724130348),(1187,117112082432093),(1188,139103053717710),(1189,35738154688537),(1192,108312969494662),(1193,40134926139417),(1200,3726571094801937383449),(1201,68725987041312),(1208,116556621946973),(1209,563017031214342189),(1214,67625669918740),(1216,130299712094256),(1217,118211795779732),(1218,8187813919),(1220,35738154696735),(1221,6912925769),(1223,116558434312324),(1225,508946894765105169),(1233,14429503620),(1238,131957435981998),(1239,4095641104608263618604),(1242,62129655570480),(1250,563012082606833700),(1262,9445872513900143747260),(1267,8892371100950437871782),(1279,56631627399206),(1281,8389140511),(1300,17181909224),(1304,250093509938992619872183500836),(1306,14647106647829904506884),(1311,454896551270432809),(1316,4612194980714644938793),(1317,77380513806358535904559166),(1319,8187682863),(1320,508942496047636512),(1325,86867928424473),(1328,382843355748802580),(1332,401455),(1334,1837530776884428881),(1335,77380144848943668265959486),(1336,901211),(1337,454889953395154949),(1340,37480722248671019093557292),(1341,50583642480660),(1342,532539),(1343,10804731924),(1350,33853465129440271045066768),(1352,4575211414528975290444),(1356,33853243727977340482420752),(1357,3726625152843020312601),(1359,1761310),(1360,118204009816089),(1362,483359),(1363,22542136057863),(1365,68727060865084),(1366,9298185950420471021628),(1370,1071983720276877513),(1373,1040453574143418569),(1374,990910129817288852),(1376,25390246441303524251942918),(1377,67076719501344),(1379,382828510462550021),(1380,59380540940324),(1385,59380540940356),(1387,55531578957860),(1389,68723839295520),(1391,25691813696313195137073177),(1392,68725986992160),(1395,1153027620096835759),(1399,1958010),(1401,8560329699926614810760),(1402,8892371093253386739848),(1405,9445872508951535780027),(1407,1787975784061992985),(1409,53331616145440),(1411,62128917127200),(1416,486444291670548557),(1423,7382507551),(1426,8389533799),(1432,56631426162767),(1433,563017030878896181),(1438,53331213099025),(1449,139104933036225),(1450,16980582641),(1452,508960090381033489),(1461,53331683188767),(1463,1302660),(1466,8188207183),(1472,508946894630887441),(1476,9445818456959444656288),(1480,53330676228116),(1482,328798509677707281),(1487,463893304023654407),(1490,14647165178680061501444),(1491,53332488495129),(1498,62128916733969),(1499,10805321820),(1500,53332488216601),(1504,1031445275242733716),(1511,8781695141207319584934),(1515,508967236401635369),(1519,8892375602350102446216),(1521,9335137994716412084412),(1522,4501446951832146714645),(1525,2040040),(1529,1139548160517439581),(1533,127006345150630),(1536,123709689569481),(1537,563017029805056045),(1541,436871705521192977),(1543,1031442526463664276),(1544,292763115857379348),(1556,1139534415213011092),(1557,40134926082068),(1562,495452590638293065),(1565,1324083581899038729),(1571,811095),(1574,454892702778335252),(1578,116551789518869),(1580,47834259382345),(1581,35736208482324),(1594,37783101318059662709833774),(1601,103912238358629),(1604,35737349382169),(1608,55531914371117),(1612,436884902143983641),(1613,30225285519868054475153412),(1615,328789163828871193),(1622,508963389520404553),(1624,382843355748802585),(1626,34156176249234388490338350),(1631,68723436593188),(1632,8188125263),(1633,802210535703367721661031981077),(1636,56630956449865),(1638,454917444138770437),(1640,7382507579),(1642,68726724976693),(1648,309519165997571786765207502926),(1650,222105711403052),(1654,67627347927078),(1657,4575080794195117850668),(1658,56631426015279),(1661,22541666254855),(1662,319781964573900807),(1664,8389255239),(1665,68725315878991),(1666,283753167957860388),(1668,563017030409134125),(1672,1139540462862303342),(1676,454899300049461268),(1680,12953575596),(1684,292763115857453076),(1689,7583809583),(1693,1783494178157273166),(1697,1157564208629153856),(1701,1085497268072390852),(1705,8388993063),(1706,88521356869648),(1708,106113677393950),(1711,1819489987679658030),(1721,123705863905344),(1726,130303201681506),(1728,139104932864084),(1729,67077793103919),(1730,9076870067983295496291),(1734,1819522976518250549),(1737,62129655119919),(1752,67077793480751),(1753,563003285440184340),(1756,139103322218702),(1764,37782363340203724858834988),(1770,722987208486467894123423760388),(1772,62128917176352),(1775,74355948470745069173530697),(1778,7584145459),(1780,139101174472756),(1781,139101174136884),(1788,1040437628741451942),(1796,11953981098307493601284),(1801,328785314934104084),(1804,88859811116179601865359365),(1807,14905230449475850674213),(1808,745559),(1820,436889300794343433),(1821,1736791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4dc00e84a90bb5 0x74100801d050a 0xa860f4877e8403 0xa1400e42b18402) (w 0x32c419c84748567 0x15ec0fb42b5819e 0x16a428680a90ba2 0x1e1c1a3813f0f0a)) (q (w 0x16a410440a9856a 0xc5215ac0cf027e 0x33c05482b5068e 0x80415882b30efe) (w 0xa43bd40a98f02 0xac601487cc8403 0x30a4159c0c30221 0x1d0c3bf42b580ce))) (q (q (w 0xb8415a878085c3 0x2a63c6801d0152 0x364c2e2857d027d 0xbce3158215149e) (w 0xf4456b84990311 0xb44146829116ea 0x3455582db06ca 0x9408280ff0f0a)) (q (w 0x30c315846b09d6 0x1e1c146c4610f8e 0xe7c315843d021e 0x2e040a64307953e) (w 0x56455583410162 0x25cc179808705a2 0xc1c04587c70c56 0x11a2058c46109d6)))) (q (q (q (w 0x1e140ea82db02ca 0x6bc012826d00d6 0x18ac21e828d0e82 0x1dec05881350f0e) (w 0x2a7a035c307073e 0x1e04183806b026e 0x2ab43db82c280d7 0x33c06287ef004a)) (q (w 0xe7c54f843d021e 0x18ac00e806b0c76 0x1d5c15b40b18152 0x25cc067812d07da) (w 0xb2c1d9412d8c56 0x941368aad029b 0x10f409687ef0e9a 0xe7c3bd8a9f026a))) (q (q (w 0x2c403581330c76 0x4b6054862b003a 0x1d3424c83330a01 0x1d5c0cf81d904ca) (w 0x21ac33e83e505f2 0xb5409b81411032 0x18ac4b9812d062e 0x1ac31d84eb0c3a)) (q (w 0x4cc00d801d0152 0x74035802d0162 0x62c3c3406b8152 0x11844068877098e) (w 0x3144a380c08163 0x19c1b381110186 0x4ec4b9846108d6 0x1ac0ff80670c56))))) (q (q (q (q (w 0xa3c24e40a98152 0x154401d84bb038a 0x1bac38088fd0e1e 0x31403386c50d8e) (w 0x19c1fe89730182 0x2a4170403b818a 0x176a035c78100d6 0x2a608780c31852)) (q (w 0xa82096c44f10f9 0x17438f40a98152 0x72c0c5c11500ae 0x67e05a85ab03da) (w 0x75642783f10531 0x9962d582630396 0x14d41d1809d0229 0x10f420f85ed0c62))) (q (q (w 0x62a136c5ab0352 0x67c3bf81ed019e 0x2d613680b50b56 0x98c1328c5503a9) (w 0x16ac05480b50317 0x2a6035801d0f02 0xa6205ac36b0fe9 0x19820cfc1d31936)) (q (w 0xa542f8827b0062 0x14da132c5ab03da 0x99207bc53501ee 0x13ac09685ab0412) (w 0x30a43bf42658036 0x30c06785db04db 0x1e042d5818b04ca 0x62e054806b003a)))) (q (q (q (w 0xa542fa827b01ed 0x1bec198426583da 0x107c2f88631052a 0x7940d4843d0832) (w 0x2002146c5ab04ca 0x98c0ea428f8562 0xa362d5828d03ab 0x30c06781b10169)) (q (w 0x62c09b828f051a 0x2c94035801d0152 0xdec10640a980d6 0x7e40d8828e8317) (w 0x30c06780c50efe 0x7b439041b19c26 0x7562d581d483f3 0x8361478c290169))) (q (q (w 0x93c6688e1f193d 0x3142ed868f041a 0x30ac06180cf0196 0x16ac0c584eb025a) (w 0x72c05a412d8036 0x4dc14787430222 0x16ac0c581b1025a 0x2a4035801d00ce)) (q (w 0x1114035c06b164a 0x386447e40a98036 0x262c054412d8d76 0x338445540a980d6) (w 0x62e1ff881b1072 0xf841fe8c750ad1 0x18ac21480631326 0xa1c12d820e8363)))))) (q (q (q (q (q (w 0x72e18682ad066a 0x355430c81af0ef6 0x38840c582cb0362 0xfb440d84eb07fe) (w 0x3c00d418b8f0e 0xeb20c5c39f0316 0x12ec53884110b96 0x1bb438786c506aa)) (q (w 0xb5440d8d8d07ca 0x9f42c1857d0b0a 0x58c1da82950532 0xfb4275818b05aa) (w 0x74054898b1856 0x28d41d4418b80d6 0x206c1fe82e30dfe 0x1b142c18db08363))) (q (q (w 0x15c20883eb0dfe 0x6c2107c62b12e6 0x388410783fd0712 0x83e1ff862b1036) (w 0x1c7413d87050939 0x206c06081b10076 0x25cc1ff80c50196 0x18ac03383fd0276)) (q (w 0x314065820f0d7a 0x62c054801d09d6 0x4840d8401d80d6 0xffc6568cc9046e) (w 0x741bb881b0c56 0x62c06580c50152 0x1fc200ec78900d6 0xee06180cf1852)))) (q (q (q (w 0x16341ef871d0e55 0x743ac406b99aa 0x8e453d8868803b 0x2a61f6884b0b62) (w 0x25cc02c813b010d 0x52c6c640598c56 0x48602f82fa8183 0x18e03181430229)) (q (w 0x11040eb81050919 0x4ee0d7843504de 0x70437f414b8ef6 0x107408984110e62) (w 0x2241a08b030022 0x17240a2810f018a 0x2cc230814b0f06 0x1e0a008c435035e))) (q (q (w 0x443c34089917a 0x1e0a008c01d0f1a 0x1e041cf801100fe 0x62e254878c8023) (w 0x19b43bf811b0f09 0x36e41cf866d058a 0x7421a81af0166 0x443c3818b0f1a)) (q (w 0x4600d84450f02 0x242c0cc837113cd 0x352c0b28341038a 0x2ce03385930c6e) (w 0xe6403387b5012d 0x2cc3c28aa102de 0x1e1c0088783003a 0x2cc03c40978f02))))) (q (q (q (q (w 0x1e1c04b8781056a 0x463c68011003a 0x4203cc3670149 0x2102008c01b088a) (w 0x206425783f70446 0x2ee444e88231096 0x1bf428840978c56 0xb642c588aa814b)) (q (w 0x1e1c0a587808167 0x166a0a5c0ef0237 0x4ec3e7881905fe 0x740a588050fee) (w 0x32fc043414b8022 0x293c6a981c68317 0x15640f141b18c56 0x25c077808709da))) (q (q (w 0x1e0c03381b1087e 0x4400e85c90296 0x46e08d801c8297 0x1b1413e84110221) (w 0x11fa0e0c203052a 0x206417c81c10186 0x20e425583e508c2 0x18ac07641c185aa)) (q (w 0x3b40e0877e81db 0x13945b741c18b92 0x12ec1e3894483af 0x1fe468486c90e2e) (w 0x1e6440c82f903ae 0x3b40e087e90ff6 0x20e41f2894b07be 0x172408d82d51666)))) (q (q (q (w 0x13ac008862b003a 0x2c419740118296 0x52c3c081110186 0x21a008c01100ce) (w 0x1e1a058c20307da 0x172403c40ed899a 0x171a008c01d0022 0x17ac202894903f6)) (q (w 0x1e620585930bc6 0x1dd408dc1030f01 0x17e43af87808297 0x1e14318849b0a12) (w 0x14c403c8a91034e 0x9bc09c88811606 0x12ac163846b0cde 0x1e600e80111772))) (q (q (w 0x1e3203fc07f0a89 0x1e61cf807f00f2 0x1f442848be51111 0x30c55e8341084e) (w 0x126c32f85a9021e 0x1d2413883d70c62 0x11ac03c87cd0fb2 0x2cf4255841500fe)) (q (w 0x4e45dc889d1606 0x1e0c008801d073e 0x1e63bd82430296 0xbd414a82cb0669) (w 0x16dc22988530bea 0x9bc31582c90162 0x1e40088063003a 0x258c3d8816880c7))))))) (q (q (q (q (q (q (w 0x1fe3158cc10272 0x4410183ed00c6 0x231c2e7406380f2 0x212a0e0c41d0f62) (w 0x2942b941d78b6e 0x32fc66a84ed095e 0xb8c21140a584f6 0x300c257809d0dfe)) (q (w 0x32c0678cc10166 0x27631581c1018a 0x29404e807f010d 0x3140678cc103ae) (w 0x1e4031862b0382 0x18e00e85c90022 0x15c101814d0e3d 0x214a02ec11100ba))) (q (q (w 0x17203fc5b70606 0x1e0a02ec07f14fe 0x3564474406380c6 0xbd467a85f5052a) (w 0x13ac04385b710a6 0x27610183ed0cf2 0x9bc04e826f00b9 0x57c42d874080bb)) (q (w 0x33c3bf84ff1ab2 0x13ac3c0867900ba 0x1e4008801d00c6 0xbf464c405d8ef6) (w 0x113c3324063842e 0x52a04ec5b700f3 0x44a052c05d18b6 0x51406288fb0ae2)))) (q (q (q (w 0x3342a8414d80c6 0x1bb4347841106f6 0xb346af80cd8d8a 0x31406580cf029a) (w 0x11ea031c063028a 0x15c3d286b91c72 0x7cc14985f50226 0x51403182d311f6)) (q (w 0x18e1bd855080af 0x23740a6c6ed0d1e 0x113c17c8ce50ae2 0x1b0a0afc323064e) (w 0xc8412b86cd14fa 0xd1418784308383 0xdec04683a90aa2 0x23637687090d1e))) (q (q (w 0x339419082170381 0x57c0a0810b011a 0x31406580cf0036 0x33606686c682bf) (w 0x33410b844f0649 0x16dc33240cd8036 0x42c18d808d1abe 0x57c16680cd0282)) (q (w 0x15c06280cb019e 0x2364a5814a80af 0x174052805705a6 0x15e00e85c90022) (w 0x17402b82d50119 0x33ca02bc0111316 0x18fc14a405d909e 0x2966158056811b))))) (q (q (q (q (w 0x197a066c87b0781 0x9640e3815f8a66 0x18cc1bd87a50d9a 0x32c06280b9019a) (w 0x9642ab41c180ce 0x1b9c37786830da6 0x70431f8a3f0aa2 0x254c0a180cd04f6)) (q (w 0x2e406280cb019e 0x25840a640cd80ce 0x33c033887b0d8e 0x1e0a0a1c0c50196) (w 0x30c55285db041a 0x50c2e480cd019e 0x18a066c0670172 0x1c8c39586830dda))) (q (q (w 0xb442768a3f0b1a 0x17240a1827b019a 0x2e406280cb019e 0x57c2a8406380ce) (w 0x97c14986ef0be2 0x2e7c0e28ac903ea 0x18c0b38693193e 0x18e03380cb019e)) (q (w 0x50c0b38245193d 0x19c05c806314fa 0x15c008801d014a 0x1a9c1ea8442803b) (w 0x741bb88ed0676 0x463ac801100ae 0x122200ec62b014d 0x238202bc62b0796)))) (q (q (q (w 0x18e3158a4f1aa6 0x123a052c1e309d9 0x29448780a79a02 0x33640d824b1096) (w 0x206c12580a50d8d 0x19405c8868814b 0x19611b83590ae6 0x1940b78cbf0a55)) (q (w 0xde411b86fb014a 0x15c1bb881b1992 0x2ad43a9406586ee 0x2963a5874f0eaa) (w 0x174c0a1c5a9027d 0x1b342928bb504aa 0x50c332414d8d86 0x534210889d0062))) (q (q (w 0x57e085803c829b 0x6841c0849d09e2 0x1bc42858a6d0122 0x1ad421586970d6e) (w 0x3140bd830b0d5a 0xa4c14a812b0032 0x2dd4552827b03a6 0x50c0f640198c66)) (q (w 0x175a00cc14d0032 0x203a095c5250aba 0x44a0a1c8030052 0x174c12a80a30142) (w 0x1b0c36685250ba2 0x1e1c06c80248143 0x6600c85c90286 0x4fc4d6851d0f09)))))) (q (q (q (q (q (w 0x6410a85c90f0e 0x32d453685d68033 0x9541ed8b588147 0x21a465a80a30a2e) (w 0x4fe36186cd0d92 0x4fc44682b90609 0x33cc36e82950bea 0x9ec046413f8d86)) (q (w 0x2362d88019027e 0x1b24051819d04a9 0x49a051c6c30d9a 0x2ee4089849f006a) (w 0x28c44683050272 0x1b1c361868f0dba 0x28e0818794806b 0x6841c080910079))) (q (q (w 0x1bd447e8699007b 0x24637f86c10d76 0x1a5c35b86f10079 0x1b3436587a5007b) (w 0x10842bf85d704aa 0x2ed4073810b0122 0x31401a8aa5019e 0x642d8808d0196)) (q (w 0x28c1cd40918022 0x150402688a3086e 0x141c0d786190a92 0xf437340a3893a) (w 0x17cc28b83511582 0x13bc250810b0b96 0x2ed415d80a309e2 0x1e1c04883c5111a)))) (q (q (q (w 0xd413d8633154a 0x23406780cb018a 0x4400c85a90b62 0x9ec5ba813e807b) (w 0x197a046c2950be2 0x31406580350c66 0x1b5201ac1ed011a 0x60c5ba8bb5057a)) (q (w 0x6401e80350836 0x10dc5e740358022 0xa43ef87f7007b 0x1e1c2d481af0f1a) (w 0x1f7a046c0350022 0x1fda048c7e7041a 0x218414a40a3851e 0x2d43f5412783da))) (q (q (w 0x33c04880b7027f 0x28c04681270186 0xa5201ac011006a 0x1bec2f886d905ba) (w 0x7940c18d83111a 0xa543458a6c811b 0x175432f85f10c62 0x14fc0f2808d0432)) (q (w 0x57c07340918b66 0x1bfc12f86f50702 0x106c53880cf0792 0x87411082190baa) (w 0x16cc29f80911a66 0x15fc58885d08123 0x16cc048807881cf 0x6c0088019006a))))) (q (q (q (q (w 0xf43be40198ef6 0xd63c381af0f02 0x3004579403d8b52 0x1f844018437039e) (w 0x1f82048c13d0ff2 0x244052813d0106 0x1e0455d877c8123 0x82408740a58efe)) (q (w 0x2604688403d807a 0x49e33282cb0632 0x1a04614871b0fb9 0xd4428b857b0caa) (w 0x49c149817b01ce 0x252443086290bda 0x2943bf840f0cbe 0xc5c2e4861d0bb6))) (q (q (w 0x16a458f85a90036 0x1bbc34780330d62 0x334436486c70d8a 0x32c06280350b52) (w 0x1e1c01e80c3019e 0x660088019036a 0xce25580c310ed 0xd600d80090ef5)) (q (w 0xd4400813b0fb1 0x6400887890f0e 0x43c01984f0807b 0x5143c082a10067) (w 0x45407e815a814b 0x2bcc028808300e6 0x10dc01d81cf1802 0x1f9440987fd100e)))) (q (q (q (w 0x20e26d8b888077 0x1294039c0ff00e5 0x31621a81030f36 0x322411e809f0f05) (w 0x1df43c68435018a 0x2943c387810076 0x6601e80190022 0x1f2a01dc0730301)) (q (w 0x3fc021403d8012 0x6c22280188087 0x1ce008877c8033 0x296088805109e9) (w 0x29406188ff1305 0x3161008782814b 0x1144305851f0ef5 0x10dc30b81f1035e))) (q (q (w 0x2bba073c787071e 0xa540a280910be2 0x121c3c38c111a32 0x1e5a03bc2d300ee) (w 0x252c03b80cf0206 0x1cc05280e705a6 0x6600880190f0e 0x1de0a3808f0f01)) (q (w 0x663c6801b0032 0xca047c33f0fb5 0x24612487831542 0x17c413d8b750d35) (w 0x158c54f40a58532 0x6c00880090efe 0x24604880c50ef6 0x9243c181450065)))))))) (q (q (q (q (q (q (q (w 0x3161978b908067 0x2b7a073cc5b153d 0x39a07ec137047e 0x1cc048803318aa) (w 0x243e840198032 0x1dc00c878c8067 0x29410840198036 0x1e32039c0cf052e)) (q (w 0x161c09440198032 0x23243ba4077828a 0x1e4a048c10301e6 0x75413240a58012) (w 0xe41c140e78b56 0x106c04688570a9a 0x75407381a90842 0x23600c8011065e))) (q (q (w 0xa5403d82cb17e5 0x1ee0fb8603019e 0x232c32d82cb0c99 0x11cc1ed84ab095a) (w 0x17c42fb8cc108ea 0x164c0fb860300f6 0x33c3c4801b0066 0x44046803481e7)) (q (w 0x6c1f387810122 0x23600487c8806b 0x6c04a80910f01 0x7f2094c77f024f) (w 0x7b412081a90842 0x379414a41378b56 0x1cc0b7816d026e 0x4a4039c0cf03aa)))) (q (q (q (w 0xca094c019006a 0x1e2400d80f30ac2 0xd3413d827681e7 0x235462687150532) (w 0xf406780f302de 0x49c00d808f0252 0xf60088019006a 0x242d180730fd1)) (q (w 0xd4093803d09ba 0xd600c80110036 0xd601a80910189 0xd401686a90035) (w 0x1f2401487de806b 0x1b5201ec0b70053 0x16ac0ea80a107aa 0x20c3e74073819e))) (q (q (w 0x1e2400480a51a86 0xf5453c40098052 0x364c2f686311662 0x1cc10b83d30352) (w 0x1ce00d80cf03aa 0x242d5807901cd 0x9e403d40798036 0x350c07d85930a4e)) (q (w 0x33c01487890066 0x1cc4be40838036 0x20c07381e507a6 0x27fa039c01b019e) (w 0x20e0678039097a 0x27c2f4844b0ea1 0xf3c2d482af04ba 0x3ec18f8c9103da))))) (q (q (q (q (w 0xa407387891a86 0x344041809d0a12 0x4cc03c813500e6 0xf409f80cf03d2) (w 0x25405a40738036 0x1e606e80a31036 0xd4a039c01b00e6 0xc4376829d0786)) (q (w 0x33b41e9408f8d8e 0x2e40fc40918336 0x7542d5800100b6 0x7b40478cb0813b) (w 0x2462d58090811f 0x2440f681d3011d 0x242d581d5013a 0x4fc0f48133019e))) (q (q (w 0x1e42438073007a 0x9ec02e40098036 0x194432680b90392 0x176067805b02da) (w 0x94c65886ed0929 0x23e0678cf30d8e 0x33c5cf84931265 0x66c227810c8123)) (q (w 0x164c03d409d8b6e 0x16ac3c480330ac2 0x9ec31983010cc2 0x240488167011e) (w 0x4fc02e809d0052 0x1cc00d8079007a 0xa6413d83ce8013 0x33c004816f189a)))) (q (q (q (w 0x27403c803d027e 0xe0a004c01b00e6 0xa607b847b0b6a 0x1bdc00080130bea) (w 0x5dc36186b90d8e 0xe439485388067 0x17d413e868f007b 0x79c35680331baa)) (q (w 0x442019c1770d8e 0x9f40b9803d00d2 0x50414a82990bea 0xce0198c1105a6) (w 0x1ae436386f70051 0x121c01940298d86 0x8cc401403d8012 0xf4061826d0fbe))) (q (q (w 0x44401b89fe807b 0x5dc68c80290072 0xde2848009090e 0x1bb44448e090a31) (w 0x137c2848d5f0522 0x2401e80370196 0xde0088019006a 0xe62db82fd0cc9)) (q (w 0x14240418d190051 0x33c014c0e90066 0x242438039006e 0xce00c8011006a) (w 0xa201bc0bd0035 0xdc40d80cf0072 0x6401a80090066 0x12a43ed40298022)))))) (q (q (q (q (q (w 0xcc124877e8067 0xf6409540378f06 0x93c2d589b50baa 0xaac29382f08073) (w 0x1e2433681311b72 0x1c24243877d0072 0x34a407e87830d8e 0xdc067827501d2)) (q (w 0xe600d8009013a 0x333404183990d1d 0x1b1c01c816f0a12 0xdc06780e91a52) (w 0x20400d8009013a 0x6401a80290036 0x212a004c78d0022 0x6640c80310b66))) (q (q (w 0x21a2014c20307da 0x10f44b982a312c6 0x25c09c8aa51bb2 0xd6004862b0296) (w 0x32fa01bc3ed0905 0xc437f8aab174a 0x25cc5ba8e210cc6 0xdc065862b1046)) (q (w 0x37a01cc24b1032 0xe40538841022e 0x92c42588191046 0x18ac008803503a2) (w 0xd600480ef0012 0x2a64101805304bd 0x2c940b488250792 0x22745528963096e)))) (q (q (q (w 0x179201cc1391772 0x22ac3e8857b04de 0x2c0b482d90166 0x10543c485a901f6) (w 0x258c25b8b251096 0x4e45dc889d154a 0x1df43158cc10296 0xf60088009006a)) (q (w 0xaa40df836f0135 0xa43bf89711b66 0x18ac660832f0406 0xe401a803d0012) (w 0x2401a862b1982 0xe600480ef0022 0xf2416184af1071 0xdc065825f11fa))) (q (q (w 0x7442c388191046 0x68c660824b01de 0x20cc009403d8c56 0xd401e80388027) (w 0x1fe201ac0090022 0x6940c0403981b2 0x1f3c3cd805381b2 0x1f8202ec8050fbe)) (q (w 0x186401281cb1906 0x1f24007892502ae 0x962e4801b0fc6 0x2c2034c01f0f91) (w 0x172402e40738496 0x1e1c029877480bb 0x52c02e80250ef6 0x17240088009006a))))) (q (q (q (q (w 0x14e00f877a804b 0x44012805d8f06 0x16245694025806a 0x2c9402e407b918e) (w 0x20603487de80bb 0x24008805d0049 0x209c01d4025806a 0x1fdc21b838f035e)) (q (w 0xee40287df0f9e 0x1e0201cc0390ff5 0x10dc056405d8492 0x16a402e87ef0fd2) (w 0x18b446240839096 0x1e1c21b81cf071e 0x181c3bd85c90072 0x2401d877d0106))) (q (q (w 0xea01cc011006a 0xd4008803900a6 0x1f3412487ca8073 0x27fc0bd403b803e) (w 0xefc1a083711262 0x14400a8c3b17be 0x444067844701f6 0xfb436286b10d76)) (q (w 0xec067820300fe 0x2c943c4878300d2 0xd400480110072 0xdfc0764015804a) (w 0x4c17486c70d1e 0x11741808303091e 0x18ac24588190bee 0x560048025002a)))) (q (q (q (w 0x1e1440c871d0719 0xf7c255862b1782 0x30c16a88391156 0x1df440d877f004b) (w 0x1b2438b87128073 0x206c01c81770406 0x20e445583df07ca 0x2401a801505aa)) (q (w 0x1743bf40398022 0x1df401c80cf00a7 0x20e01a87830022 0xa6428a83e5033d) (w 0x1934101816314c2 0x14c3be408f85aa 0x20c0088039011e 0xd43c18009002a))) (q (q (w 0x4402e877c802b 0x15543ab8dc8806b 0x5dc14c83e502de 0x33c1da84b90406) (w 0x14e3bf803985aa 0x206402a81b10061 0xa6414a816f023a 0xc606783ed0406)) (q (w 0x24008801f02c1 0x1e74021879e80bb 0x181c59285c90206 0x14c016803100ba) (w 0x2400a80350efe 0x330c38a40318022 0xb6c37389c515ae 0x1fb40f3816f0afa))))))) (q (q (q (q (q (q (w 0x10c4b98aa5087a 0xec2e48b250fde 0x10e029802d0c56 0x372468085b50a75) (w 0x1f4c03f80ab0192 0x14402d805515ea 0x33c1f682030222 0x1763c4801f088e)) (q (w 0x16c02a84b9097d 0x10f408886c70152 0x80c1f6805d00ab 0xb40188043019e) (w 0x18ac00a801100a6 0x202018c0350012 0x1541f682030032 0xe410183ed0102))) (q (q (w 0xd401887db019e 0x18ac00a801109d6 0x3bc3c140318012 0x11f434482c2806b) (w 0x5bc03181070732 0x2c3c18c0b0f0a 0xa41f680350f12 0x2cc0c54039806a)) (q (w 0x14e0b7804380c6 0x1e140b780630315 0x154059878480ab 0x17601a87890016) (w 0x25cc524821f0469 0x15ec02040638c56 0x32fc66a84ab02ca 0xd7400c804189da)))) (q (q (q (w 0x25cc3fb80630ff2 0x303c02a40198c56 0x30c02e89730032 0x6601a862b0072) (w 0x12bc54c80611049 0x22741fb8bb9096e 0x643c180358ace 0x5bc0df87148033)) (q (w 0x80c26a4039819e 0x14c3bf80cf096a 0xcbc014405581de 0x643c180ef00aa) (w 0xc40048011002a 0x26bc55a88048053 0x12c425c884b0b52 0x115c0d588ca80ab))) (q (q (w 0x11dc26a858302da 0x154471821108e6 0xe410183ed1006 0x643fb87eb019e) (w 0x540088029006a 0x443be80090062 0x5bc11680428033 0xc616a822a8053)) (q (w 0x1e24005801f0fa1 0x9410185548073 0x20e459983e507be 0x18ac014803905aa) (w 0x16c096402589d6 0x20a438182e50d1e 0xdc36386c90d8a 0x25cc67d803107da))))) (q (q (q (q (w 0x360a014c24b0c56 0x31d414882411a0a 0x38841f9883911c6 0x2f0402083d10956) (w 0x21743c2835d0b3a 0x940ff80290186 0xa4445540258c56 0x33ec0b5821b023e)) (q (w 0x1bdc347873706fe 0x125c36386c91a02 0x11741808303091e 0x388442680131066) (w 0x18ac012848b1032 0x33ec10180308027 0x388468181d8804b 0x340a014c3a50bee))) (q (q (w 0x4c71d40318356 0x1ac1ef80288027 0xb5441c8b3307ca 0x4c3be40298c56) (w 0x4400480150032 0x9601280728027 0x1fac00580531005 0xa606788070052)) (q (w 0x29c4118e211081 0x18ac125884b007a 0x200a012c0250052 0x2c48788c711aa) (w 0x1fac24b8d010312 0x123c22a83010606 0x388442687891066 0x942458819006a)))) (q (q (q (w 0x173467e40258c56 0x3354710848f0a0a 0xdc04385870216 0x92c42580771032) (w 0x18ac4b98783008a 0x1e0a014c0250062 0x1df401280290ace 0x2400880190026)) (q (w 0x17c44b94009802a 0x2b5c2404011892e 0x1d62009c16f0f52 0x5607c80098012) (w 0x135c21c40198f02 0x960ae86791186 0x1e1c014c4cd0031 0xd44c5877c806b))) (q (q (w 0x168c0038788806b 0xa401a80850f0e 0x1e32003c7810012 0x1c016402987ce) (w 0x1e32003c00901f2 0x540a740359406 0x20cc1d240378036 0x208c17c84af0436)) (q (w 0x206442588391156 0xb54003824b0c56 0x300c257826a8073 0x19406680570982) (w 0xf6125862b000e 0x16e424b85f718b1 0x19402f87310d8a 0x2064180884b0496)))))) (q (q (q (q (q (w 0x5245834041800e 0x4243158b751046 0x892021c1750012 0x30c255836302aa) (w 0x1641f684ed02b2 0xe43c140458246 0x7201cc0370032 0x1c5ca816700ca)) (q (w 0x1243be80370032 0x5441d7401d8012 0x1dd42bd878702aa 0xd445580650956) (w 0x743a0844d1072 0x1c02487890efa 0xb5400d8019012a 0x1e140048039006e))) (q (q (w 0x7601b8007045a 0x1f0400882f70241 0x10340608019000e 0x294405f80490efa) (w 0xb5401c84eb003a 0x42430e8317006e 0x7600d80070012 0x6431588230079)) (q (w 0xde0318006806b 0xe60758821032d 0x4c0d98641176e 0x206c3be80490f0a) (w 0x640048783000e 0x4e00d8015029e 0x1c30e840d0069 0x208c306403d8036)))) (q (q (q (w 0x18ac40c80310086 0x640ba80110496 0x53c01e8035000e 0x543c1801b0026) (w 0xdc01a4011803a 0x53c00980110f0a 0x4600d80150f06 0x1e2401280410ee9)) (q (w 0x6c00a814f0032 0x35cc3bd80390efa 0x4e004801d0022 0x103400780450e81) (w 0x1df400981ff0f0a 0x446b9814f0072 0x54004861d003a 0x6c00380191036))) (q (q (w 0x30d466489ae800f 0x206c003877e8013 0x3e40a740078032 0x1c33381da801f) (w 0x1c02480e08023 0x3e3ac800f0f16 0x1c08284d3072d 0x4e3c680950f02)) (q (w 0xaa005c00b0ef9 0x2a7a00ac007020a 0x17240468019917a 0x5423580330fbe) (w 0x98c292401b8f1a 0x8fc52889b50842 0x1c41278cd117ae 0x231200ec0070b56))))) (q (q (q (q (w 0x743e48deb01c6 0x1f7c3f1801b0fca 0x143c00a80330922 0x1c009878d08d6) (w 0x63457381ee8027 0x219432e86030b2e 0x221c6f48afb13ba 0x5600385930cde)) (q (w 0x1e3400a80190ef5 0x6e13087d4802b 0x6c6f480070385 0x54003846b025e) (w 0x3e009800f0f1a 0x1e3400784a90f05 0x140c462400f829e 0x3e007878a8027))) (q (q (w 0x2312009c0070025 0x56003846d031e 0x4c3c0819503bd 0x1d62007c78d001e) (w 0x1f4a009c0070096 0x1c453401b964a 0x160038004803b 0x92c257898b1081)) (q (w 0x212c41184f11606 0xae58380258c56 0x1c00182eb001d 0x784232400b8016) (w 0x1c140878101fe 0x3c037800a801f 0x3392005c0070006 0xf2411d832306e6)))) (q (q (q (w 0x258c3d885b70df6 0x18ac0a2884b1982 0xc6005877e801f 0x2102019c00705dd) (w 0x1c11440358c22 0xe60038246806f 0xa9201ec007045d 0x1c0714041800e)) (q (w 0x11600382808087 0x37a2024c00702f9 0x1c1734053800e 0x15e00382ec80ab) (w 0x212202cc0070799 0x1c133405d800e 0x186003840880bf 0x10ca031c0070825))) (q (q (w 0x1c21d4065800e 0x1be003846680d7 0x37aa039c00704fd 0x1c2364077800e) (w 0x206003847880ff 0xb7a041c007094d 0x1c1344085800e 0x23600384e8810f)) (q (w 0x13ea047c00706b5 0x1c28d4091800e 0x26e0038520812f 0xb0204ec0070a79) (w 0x1c2d2409f800e 0x28e00382888143 0x134a052c00702f1 0x1c00140a7800e))))))))) (q (q (q (q (q (q (q (w 0x2a6003829a8007 0x16ea055c0070409 0x1c03640ad800e 0x2c6003827280db) (w 0x61a059c0070695 0x1c02540b5800e 0x2de00381848097 0xd3a038c00700e1)) (q (w 0x1c0bf40b9800e 0x2fe00380d6817b 0xe5a060c0070739 0x1c23140c5800e) (w 0x32e00382a68193 0xa7a066c007066d 0x1c27140cf800e 0x346005802c800f))) (q (q (w 0x31206bc0b30ef5 0x32062c0711286 0x1d6405a809b017e 0x33c3bd40b5820a) (w 0x2d205fc0c10c36 0x34405f80d1018a 0x26e04d889e816b 0x17544da826307c5)) (q (w 0x143c528823f19a2 0x16ac05a824f00e2 0x22604480ae817f 0x32241228aa50109) (w 0x2d4038823f1312 0x292a044c089153e 0xb2c39f89dd089a 0x22e44c483b7047a)))) (q (q (q (w 0x164c336807105fe 0x30604d80af016a 0x130c53783330e81 0xb2c3628be30c66) (w 0x2bfc14183b7047a 0xc417f88b91312 0x8fc06085930cda 0x1e3454f80b500e2)) (q (w 0x22a044c0890f12 0x1c400188b9017e 0x22604480b5049e 0x384c22c84b90ad9) (w 0x143c063868f097e 0xc6440c408b816a 0x1bac363808b0d4a 0x2b1c36286b10092))) (q (q (w 0xdb4315850f0ade 0xc4103823f15b6 0x22a05fc0b500e2 0x12405f824f0d4a) (w 0x1b1436386b10dd6 0xdb456d823f158e 0xc4038850f040e 0x1260688089016a)) (q (w 0x1e32044c81b0061 0x26c3ac408b824a 0x2fe024877a8137 0x44400680c300d5) (w 0x3fc0368067020a 0x1fda060c0b5008a 0x3041cf87990a8a 0x31600580bf00da))))) (q (q (q (q (w 0x31e3cc85630fed 0x2d43c985630f9d 0x158c3d140d18092 0xb2c1de40d99012) (w 0x54462808f01b2 0x11406280c701a2 0x56018809b016a 0xc602480c10ef5)) (q (w 0x6a05fc243017d 0x1d0200dc0490006 0x89c118810f0f8a 0x6640dc80c310e6) (w 0x41403580270042 0x6c05188c5055a 0xb430d8031017e 0x2d400180450016))) (q (q (w 0x2c71d809b002a 0x32001c0890236 0xe2005c0a1011e 0x231400ac043016e) (w 0x6600c87808037 0x1e0a00dc0450035 0x21c3b040198032 0x1f3c3e680f90036)) (q (w 0x6600180190f96 0x212010c0030f09 0x2ba013caa503ea 0x29a40134031917a) (w 0x2b843ba88bb1296 0x64018810300e2 0x663c0877b0f06 0x2a013c0b70081)))) (q (q (q (w 0x11430d8105019e 0x3402180268063 0xe60188018804f 0x11403b808f131d) (w 0x126029804b0087 0x268a01cc0390efd 0x9a035c105016e 0x21c00940278142)) (q (w 0xc01c801900ef 0x1fc04540398f06 0x12c081806b0eb6 0x1e7416d87a280ff) (w 0x39403680031772 0x1e8a042c07f08d6 0x2ee4001879d013a 0x1fc235808501ca))) (q (q (w 0xe4081846b0092 0x1da01cc7830032 0xe400c87830006 0x16446240198f02) (w 0x12604c80188073 0x1fcc003c007113d 0x6440d80290ee2 0x24384802280b3)) (q (w 0xfbc4118ce5005e 0x206442582f90b6a 0xc3c2862b0a12 0x6bc0318bfa8013) (w 0x18ec3108787008a 0x133440d87ee8047 0x2600487590046 0x121c003c00709b9)))))) (q (q (q (q (q (w 0x6402c80090ec2 0x6b403280268013 0xa43c54023834e 0x12bc54c40278032) (w 0x2e9c279802b01b6 0x640a288231586 0x9c004877b0c56 0x1e3427e87888013)) (q (w 0x19fc436402b8012 0xac31d807d005f 0x1a8424240098012 0x126024878c8057) (w 0x208c125836d00e9 0x243bd80710c56 0x21543c44059804e 0x1f94008876280c7))) (q (q (w 0x11c00884ca80cb 0x18c03284070006 0x11c00480190f1a 0x194c058401180b2) (w 0x15c030803d0326 0xf6001886d008a 0x1f9a02bc0bb0f11 0x1f92030c14512a6)) (q (w 0x15c0308b550322 0x16400480190022 0x15ac01740118ef6 0x18ec02c805797d6) (w 0x254401540618022 0x20c03880ad01ea 0x1843ac80030c42 0x15e31d80568057)))) (q (q (q (w 0x15c3be800f0f0d 0x16402380090056 0x62004c77b0022 0x1b2004c0091c76) (w 0x9400c400f873e 0x40452d800900da 0x20c0228015001a 0x1240048013001e)) (q (w 0x19c01a400d8006 0x12bc007877d1316 0x92c40c88230156 0x3431583171096) (w 0x6400480490026 0x206c01487f2801b 0xe42008c00d0032 0xc47840138096))) (q (q (w 0x27426687ee802b 0x34a012c98b002a 0x16e400e872f0a8e 0x212c30887ed0446) (w 0x9403388191036 0x4c001806d1316 0x2400c800d0022 0x32c30a80a8801b)) (q (w 0x4610988130046 0x204c0dd866b1451 0xe7c02380110bb2 0xfa43bf8003120e) (w 0x64004800d090e 0x15410585e68023 0x2441958d21082a 0x212c6ef84f30b52))))) (q (q (q (q (w 0x17c0998615008a 0x241c01087870cea 0x340088789008e 0xfba004c0190012) (w 0x18fc4118869188e 0x212c1118aab0dbe 0x15f43158b751032 0x2400c8021001b)) (q (w 0x462009c0270023 0x14a4126401d8e76 0x1dd2012c0470032 0xab4212831116d6) (w 0x11401180cb0fc6 0x7402386150802 0x4c2e4878d004a 0x29a00ec0190012))) (q (q (w 0x199417a803d011a 0x7402387870b56 0x7600980090f1a 0x742e4863b005d) (w 0x17ea00ec0090026 0x4c30e83e90b46 0x7400c84870012 0x19ac0378b528027)) (q (w 0x1724024878d00a6 0x4400180130012 0x1e3402980428007 0x4600180130096) (w 0xc008800d0029 0x202001c0190012 0xc3c140098186 0x17e422d8a308007)))) (q (q (q (w 0x1a3c039817114e6 0x461038780801b 0x252c009c2cb0071 0xea00ac011153e) (w 0x6c3e54019873e 0xd5c15980408037 0x186c035803f019e 0xc00d826f0062)) (q (w 0x19c06a84fe8037 0x6c3bd86790efe 0x44001801900d2 0xa140014019802a) (w 0x29200ec0150037 0x8e0a982510a12 0x3c012c0150ef5 0x10c442d8774804f))) (q (q (w 0x1b0435887070046 0x11c404b828b1a76 0x2cc0138069068e 0x235c00a800309d6) (w 0x940108011003a 0x356404f40238032 0xa2c37f8a8d0e1a 0x1a41a384711536)) (q (w 0x235c0128023001e 0xc2758019003a 0x1e0400a80210022 0x14411e81dc801f) (w 0xbd40388113064a 0x11430c81af055a 0x3e00787888023 0x2e4064869f0f19))))))) (q (q (q (q (q (w 0x35f402a4019812a 0x17b4165866d0cae 0x26144c4878d0c52 0x1c400c87971406) (w 0x3c01080031036 0x1a00cc75901e2 0x643ac84870096 0x51a003c78b001e)) (q (w 0x3c2438011009e 0x161c03985f8803b 0xde443486c508b6 0x3424284807b0a46) (w 0x840078adb0c56 0x7403880110f0e 0x13ac03c878c8023 0x2a940b4401d890e))) (q (q (w 0x73406a40239c42 0x8c3c9801f013e 0x84284800f0006 0x142403d837907de) (w 0x8e00780210c56 0x123c552824b1159 0x332012c00f109a 0x1e4c3cf86790c32)) (q (w 0x942f983ee804f 0x8c01380258916 0x44010800f0006 0x74008800301ae) (w 0x1c00780030022 0xa400740078f16 0xde42c3800c8023 0x3c31580210a12)))) (q (q (q (w 0x452006c6c70d8a 0x211447e805b000a 0x206c362800d0b0e 0x8fc56d800f154e) (w 0x843158d0900e2 0x1600380110032 0x14007801d0005 0x140198758801b)) (q (w 0x3c01280208023 0x1740048e12801f 0x17c00f81eb0266 0x3c3c9879f0cf2) (w 0x35c02280030046 0x1400680110006 0xa002c78b000e 0x163c480050aea))) (q (q (w 0x543c04007964a 0x4c45540098036 0x1400480210afa 0x3601480098f02) (w 0xafc00080170125 0x175c351842d06a2 0x1c2c34e88190632 0x8ec36385f30dde)) (q (w 0x13ac4e2851915ae 0xb5c16780031036 0x15f43158db11406 0x60028009001a) (w 0xb2c000816500a9 0x15f447188ab16ea 0x3431580050042 0x37e43c3400180e2))))) (q (q (w 0xdc0d680bd0ef6 0x16ac01680450016 0x15f445582cb1096 0x2424380050042) (w 0x1462000c001001a 0x5940db804d1b0a 0x1e1c02a86190016 0x212c2d4802d008a)) (q (w 0xb2c2be81bd090e 0x2400080211556 0x63c58005001a 0xc40d8d810f19) (w 0x1e1c00380010012 0x1008e 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h28 h44 h47 h52 h58 h59 h63 h64 h75 h78 h91 h92 h108 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2696052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4131,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1104 85),(R u101 Z1985 101),(R u121 Z2938 121)⟩,⟨Z185,(R u121 (R u91 Z1265 91) 121),(R (R Z2167 u108 108) u122 122),(R Z3315 u127 127)⟩,⟨(R u91 (R u75 Z555 75) 91),(R u63 Z1569 63),Z2485,Z3666⟩,⟨Z921,(R Z1786 u33 33),Z2766,(R (R Z3951 u14 14) u78 78)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1143 21),Z2025,(R (R Z3100 u92 92) u122 122)⟩,⟨Z372,(R (R Z1337 u92 92) u122 122),(R (R Z2299 u47 47) u173 173),Z3417⟩,⟨(R (R Z669 u69 69) u78 78),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2580,Z3774⟩,⟨(R (R Z958 u17 17) u27 27),Z1819,Z2798,Z3977⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),Z1189,Z2049,Z3178⟩,⟨(R u75 (R u65 Z447 65) 75),(R u85 Z1478 85),Z2356,Z3517⟩,⟨Z794,Z1712,Z2642,(R (R Z3896 u14 14) u78 78)⟩,⟨Z1001,(R Z1870 u108 108),Z2851,Z4041⟩⟩,⟨⟨Z158,Z1217,(R u121 Z2093 121),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z501,Z1527,Z2426,Z3611⟩,⟨(R Z825 u78 78),Z1754,Z2685,Z3925⟩,⟨(R u21 Z1044 21),(R u101 Z1932 101),Z2906,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4139,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1108 85),(R u101 Z1995 101),(R u121 Z2942 121)⟩,⟨Z285,(R u121 (R u91 Z1277 91) 121),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3321⟩,⟨Z565,Z1582,(R u57 Z2490 57),Z3694⟩,⟨Z925,Z1796,Z2770,(R (R Z3957 u14 14) u78 78)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1157 85),Z2030,Z3105⟩,⟨Z401,(R u91 (R u75 Z1379 75) 91),Z2325,Z3473⟩,⟨(R u75 Z751 75),Z1634,(R Z2589 u122 122),Z3814⟩,⟨Z968,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2806,Z4022⟩⟩,⟨⟨(R u65 Z127 65),Z1196,Z2055,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z469,Z1496,Z2367,Z3525⟩,⟨(R Z798 u14 14),Z1727,Z2646,Z3903⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2859,Z4067⟩⟩,⟨⟨Z164,Z1223,(R u121 Z2106 121),Z3302⟩,⟨(R u75 Z539 75),Z1539,(R Z2434 u127 127),Z3633⟩,⟨Z895,Z1758,Z2689,Z3931⟩,⟨(R u85 Z1060 85),(R u101 Z1937 101),Z2910,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4152,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1112 85),(R u101 Z2000 101),(R u121 Z3027 121)⟩,⟨(R Z324 u5 5),Z1305,Z2207,Z3327⟩,⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),(R u91 Z1591 91),Z2548,Z3742⟩,⟨(R Z930 u81 81),Z1800,(R Z2778 u53 53),Z3964⟩⟩,⟨⟨Z87,(R u85 Z1167 85),Z2035,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z405,(R u21 Z1449 21),Z2335,Z3491⟩,⟨Z774,Z1646,Z2594,Z3821⟩,⟨(R u91 Z979 91),Z1850,(R u63 Z2814 63),Z4026⟩⟩,⟨⟨Z141,Z1201,Z2061,Z3199⟩,⟨Z479,Z1507,(R Z2379 u78 78),Z3550⟩,⟨Z810,(R Z1734 u33 33),Z2677,Z3909⟩,⟨Z1027,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4071⟩⟩,⟨⟨Z176,Z1227,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3306⟩,⟨(R u91 (R u75 Z544 75) 91),(R Z1550 u78 78),(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3642⟩,⟨Z899,Z1765,Z2693,Z3937⟩,⟨Z1076,Z1957,(R u57 Z2925 57),Z4120⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1131 21),Z2017,(R u121 (R u91 Z3040 91) 121)⟩,⟨Z336,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2276,Z3384⟩,⟨(R u75 Z596 75),Z1608,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3756⟩,⟨Z936,Z1811,Z2794,Z3971⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1171 85),Z2045,(R (R Z3155 u117 117) u127 127)⟩,⟨(R u65 Z437 65),(R u21 Z1458 21),Z2346,Z3500⟩,⟨Z784,(R Z1655 u92 92),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3854⟩,⟨(R Z985 u81 81),(R Z1865 u108 108),(R Z2829 u53 53),Z4035⟩⟩,⟨⟨Z151,Z1206,(R u57 Z2074 57),(R Z3207 u122 122)⟩,⟨Z489,Z1518,Z2413,Z3603⟩,⟨Z820,Z1750,Z2681,(R (R Z3918 u14 14) u78 78)⟩,⟨Z1038,(R u37 Z1908 37),Z2897,Z4077⟩⟩,⟨⟨Z180,Z1235,Z2152,Z3310⟩,⟨(R u91 (R u75 Z548 75) 91),(R u63 Z1557 63),Z2477,Z3651⟩,⟨(R Z904 u17 17),Z1774,Z2699,(R (R Z3944 u14 14) u78 78)⟩,⟨(R u21 Z1081 21),(R u37 Z1970 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4133,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1105 85),(R u101 Z1986 101),(R u121 Z2939 121)⟩,⟨Z186,(R u121 Z1268 121),(R Z2168 u122 122),Z3317⟩,⟨(R u91 (R u75 Z557 75) 91),(R u63 Z1573 63),(R Z2486 u108 108),Z3668⟩,⟨Z922,(R Z1787 u33 33),Z2767,(R (R Z3952 u14 14) u78 78)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1144 21),Z2026,(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨Z373,(R (R Z1338 u92 92) u122 122),(R u101 Z2304 101),Z3420⟩,⟨Z724,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2583,Z3810⟩,⟨(R (R Z960 u17 17) u27 27),Z1825,(R Z2802 u117 117),Z3979⟩⟩,⟨⟨(R u65 Z117 65),Z1191,Z2051,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z459,(R u85 Z1481 85),Z2358,Z3519⟩,⟨Z795,Z1723,Z2643,Z3897⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1873 37),(R (R Z2853 u117 117) u127 127),Z4042⟩⟩,⟨⟨Z159,Z1219,(R u121 Z2096 121),(R (R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z505,Z1530,(R Z2431 u127 127),Z3612⟩,⟨(R Z826 u78 78),Z1755,Z2686,Z3928⟩,⟨(R u21 Z1046 21),(R u101 Z1933 101),Z2907,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4141,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1109 85),(R u101 Z1996 101),(R u121 Z2943 121)⟩,⟨Z292,Z1288,(R (R (R (R (R Z2193 u11 11) u44 44) u47 47) u59 59) u171 171),Z3322⟩,⟨Z576,(R u91 Z1584 91),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3696⟩,⟨Z926,Z1797,Z2771,(R (R Z3958 u14 14) u78 78)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1158 85),Z2031,(R u63 (R u57 Z3106 57) 63)⟩,⟨Z402,(R u91 (R u75 Z1384 75) 91),Z2329,Z3475⟩,⟨(R u75 Z755 75),Z1635,(R Z2591 u122 122),Z3816⟩,⟨Z969,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u63 Z2811 63),Z4023⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),Z1197,Z2056,Z3188⟩,⟨Z473,Z1500,Z2369,Z3545⟩,⟨(R Z799 u14 14),Z1728,Z2674,Z3906⟩,⟨Z1016,(R u101 Z1889 101),Z2862,Z4068⟩⟩,⟨⟨Z173,Z1224,Z2117,Z3303⟩,⟨(R u91 (R u75 Z541 75) 91),Z1541,Z2435,Z3635⟩,⟨Z896,(R Z1760 u97 97),Z2690,Z3932⟩,⟨(R u85 Z1062 85),(R u101 Z1939 101),Z2911,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4163,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1128,Z2009,(R u121 Z3028 121)⟩,⟨(R Z326 u5 5),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2213,Z3328⟩,⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),(R u91 Z1596 91),Z2551,Z3746⟩,⟨(R Z932 u81 81),Z1801,Z2790,Z3966⟩⟩,⟨⟨Z88,(R u85 Z1168 85),Z2042,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z406,(R u21 Z1452 21),Z2340,Z3495⟩,⟨Z777,Z1648,Z2613,Z3823⟩,⟨(R u91 Z980 91),Z1851,(R u63 Z2815 63),Z4027⟩⟩,⟨⟨Z146,Z1202,Z2064,Z3200⟩,⟨(R Z481 u14 14),Z1511,(R Z2380 u78 78),Z3551⟩,⟨Z811,(R Z1735 u33 33),Z2678,Z3910⟩,⟨Z1031,Z1905,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4072⟩⟩,⟨⟨Z177,Z1228,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3307⟩,⟨(R u75 Z545 75),(R Z1551 u78 78),(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3644⟩,⟨Z900,Z1770,Z2696,Z3938⟩,⟨(R u21 Z1077 21),Z1958,(R u57 Z2926 57),Z4121⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1133 21),Z2019,(R u121 (R u91 Z3041 91) 121)⟩,⟨(R Z347 u69 69),Z1322,(R u37 Z2281 37),Z3385⟩,⟨(R (R Z617 u92 92) u108 108),Z1609,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3765⟩,⟨Z943,(R Z1813 u97 97),Z2795,Z3972⟩⟩,⟨⟨(R u1 Z104 1),Z1180,Z2046,Z3158⟩,⟨(R u65 Z440 65),(R u21 Z1461 21),(R Z2351 u14 14),Z3501⟩,⟨Z785,Z1656,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3866⟩,⟨Z989,(R Z1866 u108 108),Z2838,Z4038⟩⟩,⟨⟨Z155,Z1213,(R u57 Z2076 57),(R Z3209 u122 122)⟩,⟨Z495,(R Z1521 u14 14),Z2415,Z3604⟩,⟨Z821,Z1751,Z2682,Z3919⟩,⟨(R Z1039 u92 92),(R u37 Z1910 37),Z2898,Z4103⟩⟩,⟨⟨Z182,(R u57 Z1242 57),Z2161,(R Z3311 u127 127)⟩,⟨(R u91 (R u75 Z550 75) 91),Z1561,(R Z2482 u108 108),Z3661⟩,⟨(R Z906 u17 17),Z1775,Z2753,(R (R Z3946 u14 14) u78 78)⟩,⟨(R u21 Z1083 21),(R u37 Z1971 37),(R u121 Z2935 121),Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4134,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1106 85),(R u101 Z1987 101),(R u121 Z2940 121)⟩,⟨Z187,(R u121 Z1271 121),(R (R Z2169 u108 108) u122 122),Z3318⟩,⟨(R u91 (R u75 Z558 75) 91),(R Z1574 u27 27),(R Z2487 u108 108),Z3670⟩,⟨Z923,(R Z1788 u33 33),Z2768,(R (R Z3953 u14 14) u78 78)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1154 u151 151),Z2028,(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨(R Z374 u136 136),(R Z1339 u122 122),(R u101 Z2310 101),Z3470⟩,⟨Z727,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2586,Z3811⟩,⟨(R (R Z962 u17 17) u27 27),Z1831,(R Z2803 u117 117),Z4017⟩⟩,⟨⟨(R u65 Z118 65),Z1193,Z2052,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z462,(R u85 Z1482 85),Z2361,Z3521⟩,⟨Z796,Z1724,Z2644,Z3900⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1875 37),(R (R Z2856 u117 117) u127 127),Z4043⟩⟩,⟨⟨Z160,Z1221,(R u121 Z2100 121),(R (R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨(R Z506 u78 78),Z1533,(R Z2432 u127 127),Z3613⟩,⟨Z883,Z1756,Z2687,Z3929⟩,⟨(R u21 Z1050 21),(R u101 Z1934 101),Z2908,Z4110⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4144,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1110 85),(R u101 Z1997 101),(R u121 Z2944 121)⟩,⟨(R (R Z298 u69 69) u78 78),Z1294,(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3323⟩,⟨(R (R (R Z587 u11 11) u44 44) u140 140),(R u91 Z1585 91),(R u121 Z2516 121),Z3697⟩,⟨Z927,Z1798,(R Z2776 u53 53),(R (R Z3959 u14 14) u78 78)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1159 85),Z2033,(R u57 Z3111 57)⟩,⟨Z403,(R (R u91 Z1389 91) u92 92),Z2330,Z3488⟩,⟨(R u75 Z757 75),Z1640,(R Z2592 u122 122),Z3817⟩,⟨(R u91 Z970 91),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2812,Z4024⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),Z1199,Z2057,Z3192⟩,⟨Z474,Z1501,Z2372,Z3546⟩,⟨(R Z801 u14 14),Z1729,Z2675,Z3907⟩,⟨Z1018,(R u101 Z1891 101),Z2863,Z4069⟩⟩,⟨⟨Z174,Z1225,Z2124,Z3304⟩,⟨(R u75 Z542 75),Z1544,Z2450,Z3639⟩,⟨Z897,(R Z1761 u97 97),Z2691,Z3933⟩,⟨(R u85 Z1066 85),(R u101 Z1940 101),(R u57 Z2923 57),Z4116⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1129,Z2011,(R u121 (R u91 Z3029 91) 121)⟩,⟨Z334,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u75 Z2214 75),Z3351⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1603 u127 127),Z2560,Z3747⟩,⟨(R Z933 u81 81),Z1808,Z2791,Z3969⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1169 85),Z2043,(R u121 Z3137 121)⟩,⟨(R (R Z429 u11 11) u137 137),(R u21 Z1455 21),Z2341,Z3496⟩,⟨Z782,(R Z1653 u92 92),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3824⟩,⟨Z981,Z1854,(R u63 Z2823 63),Z4030⟩⟩,⟨⟨Z149,Z1203,(R u57 Z2067 57),(R Z3205 u122 122)⟩,⟨(R Z484 u14 14),Z1513,Z2409,Z3557⟩,⟨Z812,(R Z1737 u33 33),Z2679,Z3911⟩,⟨(R Z1036 u92 92),(R u37 Z1906 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4075⟩⟩,⟨⟨Z178,Z1230,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3308⟩,⟨(R u91 (R u75 Z546 75) 91),Z1553,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3645⟩,⟨Z901,Z1771,Z2697,(R (R Z3940 u14 14) u78 78)⟩,⟨(R u21 Z1078 21),(R u37 Z1959 37),(R u57 Z2927 57),Z4122⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1140 21),Z2022,Z3052⟩,⟨(R Z348 u69 69),Z1331,(R u37 Z2284 37),Z3388⟩,⟨(R (R Z665 u69 69) u78 78),Z1614,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3769⟩,⟨Z946,(R Z1817 u97 97),Z2796,Z3973⟩⟩,⟨⟨(R (R Z113 u11 11) u131 131),Z1182,Z2047,Z3166⟩,⟨(R u75 (R u65 Z443 65) 75),(R u21 Z1462 21),(R Z2353 u14 14),Z3505⟩,⟨Z786,(R Z1657 u92 92),Z2630,Z3868⟩,⟨Z990,(R Z1868 u108 108),Z2839,Z4039⟩⟩,⟨⟨Z156,Z1215,(R u57 Z2080 57),(R Z3210 u122 122)⟩,⟨Z499,(R Z1524 u14 14),Z2417,Z3608⟩,⟨Z822,Z1752,Z2683,Z3922⟩,⟨(R Z1040 u92 92),(R u37 Z1911 37),Z2899,Z4104⟩⟩,⟨⟨Z183,(R u57 Z1245 57),(R (R Z2164 u108 108) u122 122),(R Z3312 u127 127)⟩,⟨(R u75 Z551 75),(R u63 Z1562 63),(R Z2483 u108 108),Z3663⟩,⟨(R Z908 u17 17),Z1782,Z2764,(R (R Z3949 u14 14) u78 78)⟩,⟨(R u21 Z1085 21),(R u37 Z1974 37),(R u121 Z2936 121),Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4137,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1107 85),(R u101 Z1988 101),(R u121 Z2941 121)⟩,⟨Z189,(R u121 (R u91 Z1274 91) 121),Z2170,Z3319⟩,⟨(R u75 Z560 75),(R u91 Z1580 91),Z2488,Z3690⟩,⟨Z924,(R Z1791 u33 33),Z2769,(R (R Z3954 u14 14) u78 78)⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1156 85),Z2029,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨Z400,(R (R Z1340 u92 92) u122 122),(R u101 Z2311 101),Z3471⟩,⟨(R (R (R Z746 u11 11) u47 47) u143 143),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2588 u122 122),Z3813⟩,⟨(R u91 Z967 91),(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2804 u117 117),Z4019⟩⟩,⟨⟨(R u75 (R u65 Z125 65) 75),Z1195,Z2054,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z463,(R u85 Z1488 85),Z2366,Z3524⟩,⟨Z797,Z1726,Z2645,Z3901⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1879 37),(R (R Z2858 u117 117) u127 127),Z4046⟩⟩,⟨⟨Z161,Z1222,(R u121 Z2102 121),Z3301⟩,⟨(R Z507 u78 78),Z1537,(R Z2433 u127 127),Z3632⟩,⟨Z894,Z1757,Z2688,Z3930⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1936 101),Z2909,Z4112⟩⟩⟩,⟨⟨⟨⟨Z35,Z4146,Z35,Z35⟩,(R u85 Z1111 85),(R u101 Z1998 101),(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z322 u5 5),Z1296,(R (R (R (R (R Z2195 u11 11) u44 44) u47 47) u59 59) u171 171),Z3325⟩,⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),Z1587,Z2541,Z3703⟩,⟨Z929,Z1799,(R Z2777 u53 53),Z3963⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1166 85),Z2034,(R u57 Z3112 57)⟩,⟨Z404,Z1447,Z2332,Z3489⟩,⟨(R u75 Z768 75),Z1641,(R Z2593 u122 122),Z3820⟩,⟨(R u91 Z971 91),Z1847,Z2813,Z4025⟩⟩,⟨⟨(R u65 Z130 65),Z1200,Z2060,Z3193⟩,⟨Z475,Z1504,(R Z2377 u78 78),Z3547⟩,⟨Z809,Z1732,Z2676,Z3908⟩,⟨Z1019,(R u101 Z1895 101),Z2869,Z4070⟩⟩,⟨⟨Z175,Z1226,Z2135,Z3305⟩,⟨(R u75 Z543 75),(R Z1547 u78 78),(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3641⟩,⟨Z898,(R Z1763 u97 97),Z2692,Z3936⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1941 101),(R u57 Z2924 57),Z4117⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u21 Z1130 21),Z2016,(R u121 Z3039 121)⟩,⟨Z335,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2217 u108 108),Z3382⟩,⟨(R u75 Z592 75),Z1606,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3749⟩,⟨(R Z934 u81 81),Z1810,Z2793,Z3970⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1170 85),Z2044,(R u121 Z3138 121)⟩,⟨(R u75 (R u65 Z434 65) 75),(R u21 Z1456 21),Z2343,Z3498⟩,⟨Z783,(R Z1654 u92 92),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3825⟩,⟨(R u91 Z982 91),Z1860,(R u63 Z2824 63),Z4032⟩⟩,⟨⟨Z150,Z1205,(R u57 Z2070 57),(R Z3206 u122 122)⟩,⟨Z488,Z1515,Z2412,Z3598⟩,⟨Z813,Z1749,Z2680,Z3914⟩,⟨(R Z1037 u92 92),(R u37 Z1907 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4076⟩⟩,⟨⟨Z179,Z1231,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3309⟩,⟨(R u75 Z547 75),Z1556,Z2465,Z3649⟩,⟨Z903,Z1773,Z2698,(R (R Z3943 u14 14) u78 78)⟩,⟨(R u21 Z1080 21),(R u37 Z1961 37),(R u57 Z2928 57),Z4124⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1142 21),Z2023,(R (R Z3099 u108 108) u122 122)⟩,⟨(R Z352 u69 69),(R (R Z1336 u92 92) u122 122),(R u37 Z2285 37),Z3412⟩,⟨(R (R Z666 u69 69) u78 78),Z1620,Z2579,Z3773⟩,⟨(R (R Z957 u17 17) u27 27),Z1818,Z2797,Z3974⟩⟩,⟨⟨(R u65 Z115 65),Z1187,Z2048,Z3168⟩,⟨(R u75 (R u65 Z446 65) 75),(R u85 Z1475 85),(R Z2354 u14 14),Z3506⟩,⟨Z787,(R Z1658 u92 92),Z2641,Z3895⟩,⟨Z992,(R Z1869 u108 108),Z2842,Z4040⟩⟩,⟨⟨Z157,Z1216,(R Z2086 u33 33),(R (R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z500,(R Z1525 u14 14),Z2421,Z3610⟩,⟨Z823,Z1753,Z2684,Z3923⟩,⟨(R Z1041 u92 92),(R u37 Z1913 37),Z2901,Z4105⟩⟩,⟨⟨Z184,(R (R Z1256 u17 17) u27 27),(R (R Z2166 u108 108) u122 122),(R Z3314 u127 127)⟩,⟨(R u91 (R u75 Z554 75) 91),(R u63 Z1563 63),(R Z2484 u108 108),Z3665⟩,⟨Z920,Z1785,Z2765,(R (R Z3950 u14 14) u78 78)⟩,⟨(R u85 Z1103 85),(R (R Z1983 u47 47) u167 167),(R u121 Z2937 121),Z4130⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
