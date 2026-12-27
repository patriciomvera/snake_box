import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2695955 : Store4 := (node (node (node (node (node (lf 57349) (lf 11879686309) (lf 68725987057755) (lf 3195179)) (node (lf 9731956871) (lf 104465954168998) (lf 1892455) (lf 3277139)) (node (lf 10268893319) (lf 118211393151111) (lf 141303419363505) (lf 3408249)) (node (lf 55528088969221) (lf 7583965201) (lf 3162371) (lf 1884262))) (node (node (lf 13221568645) (lf 16040468655) (lf 139103322218701) (lf 3424565)) (node (lf 1543675923) (lf 4228358203) (lf 136904835916005) (lf 3244381)) (node (lf 18143619768329) (lf 1695949) (lf 2039989) (lf 3383707)) (node (lf 30239724216359) (lf 1744981) (lf 3383707) (lf 126458870415456))) (node (node (lf 13355901063) (lf 132503030849681) (lf 123710025162959) (lf 3326269)) (node (lf 46730922074117) (lf 12685058221) (lf 68726792429645) (lf 3375461)) (node (lf 1269907) (lf 8707854109071898083468) (lf 1153058409375531192) (lf 116558433779736)) (node (lf 127005875364007) (lf 1540282755446358038) (lf 3293463) (lf 127005875364007))) (node (node (lf 79790579942186610048679940) (lf 1387141674136125460) (lf 9445746397716005191840) (lf 3408201)) (node (lf 12147925125) (lf 55531042021381) (lf 7584211023) (lf 3244399)) (node (lf 158336117121040) (lf 16040714439) (lf 1153060608667254972) (lf 116560312827956)) (node (lf 8560118005452542083208) (lf 123709622493337) (lf 3326241) (lf 8560118005452542083208)))) (node (node (node (lf 1106053) (lf 8707709976289488437388) (lf 68725987057741) (lf 3326251)) (node (lf 13892968591) (lf 101717107974313) (lf 61029808136231) (lf 3473749)) (node (lf 118207768879239) (lf 5436399685) (lf 9445818464106941382832) (lf 3506553)) (node (lf 10773132750418941878276) (lf 132505178595473) (lf 3252619) (lf 117661971955796))) (node (node (lf 2617319431) (lf 12819226767) (lf 16980353229) (lf 3359031)) (node (lf 1812127763) (lf 4228341811) (lf 136904835915945) (lf 3211615)) (node (lf 1261025489527685128) (lf 5436448837) (lf 1876181) (lf 3506559)) (node (lf 56628540153895) (lf 51132995510293) (lf 3522833) (lf 126459138850916))) (node (node (lf 1140924423) (lf 3691421747) (lf 14967038159) (lf 3350935)) (node (lf 10182981044251920580612) (lf 4228309039) (lf 13429788191944442740780) (lf 3506533)) (node (lf 990879889287708812) (lf 7449747535) (lf 1007707) (lf 126454038577176)) (node (lf 1384489) (lf 122609976533143) (lf 3473689) (lf 1384489))) (node (node (lf 84122371432581) (lf 1499191) (lf 6913040483) (lf 3162443)) (node (lf 47830433718291) (lf 125358017388676) (lf 13503521126143398363182) (lf 3375473)) (node (lf 10805780625) (lf 1712209) (lf 210014909087838) (lf 131953475846196)) (node (lf 483373) (lf 1117015867454554264) (lf 3309861) (lf 483373)))) (node (node (node (lf 2483101701) (lf 7449485359) (lf 12839492372788973043788) (lf 3244337)) (node (lf 26940249612297) (lf 136901614297257) (lf 1612349146650951718) (lf 3408215)) (node (lf 118209782145171) (lf 180325276237892) (lf 1007667) (lf 3375485)) (node (lf 95119098552453) (lf 132506252353681) (lf 3326211) (lf 131955623329876))) (node (node (lf 4764917767) (lf 26941189333009) (lf 53332690001999) (lf 3506487)) (node (lf 10134659219) (lf 12819325083) (lf 1117024664621465768) (lf 3408225)) (node (lf 7969714099905612644488) (lf 7315497029) (lf 3080313) (lf 116557896908816)) (node (lf 56628540137479) (lf 1531274456545656852) (lf 3178773) (lf 138553901154406))) (node (node (lf 1140924421) (lf 3691405331) (lf 53332689952801) (lf 3293509)) (node (lf 117108257235091) (lf 1613893) (lf 139104396091565) (lf 3424615)) (node (lf 855771900466610318) (lf 7449862223) (lf 68727731888189) (lf 100066832859176)) (node (lf 1333091880732508196) (lf 118761685827734) (lf 3244315) (lf 1333091880732508196))) (node (node (lf 1207006484530044932) (lf 34638307581975) (lf 59930162520101) (lf 3293515)) (node (lf 47832446984211) (lf 5302181895) (lf 1974385) (lf 3482023)) (node (lf 15100813465) (lf 62128917192783) (lf 1720442135247568958) (lf 123157516910646)) (node (lf 1532079) (lf 6241869851) (lf 3227943) (lf 1532079)))) (node (node (node (lf 4630683653) (lf 4228243471) (lf 14832853205) (lf 3162419)) (node (lf 7674566190327676371080) (lf 136901614182553) (lf 130857454854310) (lf 3539287)) (node (lf 118209782145159) (lf 180325276221448) (lf 1666398938913718322) (lf 3473789)) (node (lf 125905424130181) (lf 6107619411) (lf 3482023) (lf 126458199326806))) (node (node (lf 11208302727) (lf 62125695639569) (lf 6376054863) (lf 3522875)) (node (lf 29138736029715) (lf 1423171021246464044) (lf 62129722662989) (lf 3162467)) (node (lf 7969822190145161560200) (lf 14832771277) (lf 3080313) (lf 92369177608216)) (node (lf 127005338443943) (lf 52232641470487) (lf 3162391) (lf 127005338443943))) (node (node (lf 22541666230281) (lf 33538661834773) (lf 1585320401457250336) (lf 3227975)) (node (lf 12147957909) (lf 6778691653) (lf 1135037413527748780) (lf 3309933)) (node (lf 1318945) (lf 14027448519) (lf 1711436586065559612) (lf 123156577386536)) (node (lf 101716705222823) (lf 136904298930391) (lf 3178785) (lf 101716705222823))) (node (node (lf 112711552868493) (lf 1396149973036613654) (lf 1603340847750594596) (lf 3178833)) (node (lf 10256777044238822162438) (lf 56630687948871) (lf 1657386792662171728) (lf 3424627)) (node (lf 29140078370853) (lf 5436448785) (lf 141303956250849) (lf 1736788)) (node (lf 7315267629) (lf 104576584825608357357961242) (lf 3408169) (lf 7315267629))))) (node (node (node (node (lf 155653) (lf 15906250925) (lf 68725718605909) (lf 3244331)) (node (lf 11745239183) (lf 104465954168982) (lf 61029808365639) (lf 3375445)) (node (lf 12282175639) (lf 127008023044231) (lf 9445818464107210014928) (lf 3424633)) (node (lf 29140078338053) (lf 101553901350691461298487312) (lf 3187075) (lf 1966192))) (node (node (lf 13221601413) (lf 12819226791) (lf 15101305037) (lf 3473717)) (node (lf 1812111379) (lf 4094124083) (lf 128108608659625) (lf 3277149)) (node (lf 18143619751945) (lf 1794255) (lf 2072805) (lf 3408255)) (node (lf 25841275035655) (lf 51132995625029) (lf 3178761) (lf 131956428636256))) (node (node (lf 13356032135) (lf 97318390276241) (lf 15101321431) (lf 3211583)) (node (lf 46732801155093) (lf 16980091053) (lf 68726792429613) (lf 3391845)) (node (lf 1532059) (lf 1695823) (lf 1024123) (lf 117657945423896)) (node (lf 127005875298439) (lf 1540278906820018198) (lf 3326231) (lf 127005875298439))) (node (node (lf 84122371432583) (lf 1387137825643986964) (lf 9445746397716005126304) (lf 3424585)) (node (lf 14295408773) (lf 11953940565911115702276) (lf 7584210991) (lf 3285391)) (node (lf 1319065) (lf 13893165199) (lf 8255299679) (lf 117659824472116)) (node (lf 8560118009301034123400) (lf 136904298930329) (lf 3178789) (lf 8560118009301034123400)))) (node (node (node (lf 9798992004) (lf 1433647) (lf 68725718556749) (lf 3457327)) (node (lf 927837190414786694) (lf 101717107974297) (lf 1612349146651181126) (lf 3490133)) (node (lf 118209782161559) (lf 4765294601) (lf 9445818463007429755056) (lf 3539321)) (node (lf 10773348923201055662084) (lf 132506252353741) (lf 3260675) (lf 123159530176596))) (node (node (lf 4764803079) (lf 16040583343) (lf 1826911) (lf 3408183)) (node (lf 3422740499) (lf 4228341787) (lf 132506789388457) (lf 3293535)) (node (lf 1261025489527668744) (lf 6241787981) (lf 1876149) (lf 3539327)) (node (lf 56627600613383) (lf 1531274456545771588) (lf 3358995) (lf 131956697071716))) (node (node (lf 22541666164743) (lf 3959857203) (lf 1843297) (lf 3547567)) (node (lf 10182981059645083369476) (lf 1432179320012849198) (lf 139104396091621) (lf 3539301)) (node (lf 990895282853200020) (lf 6375989319) (lf 1007675) (lf 131951596797976)) (node (lf 26940786663461) (lf 122060287959238) (lf 3490073) (lf 26940786663461))) (node (node (lf 92918464454789) (lf 34638307680295) (lf 194620404039779) (lf 3195211)) (node (lf 30238247673863) (lf 1630279) (lf 132507192058063) (lf 3408241)) (node (lf 15100813465) (lf 6510223439) (lf 210014909087806) (lf 1490998)) (node (lf 483375) (lf 6376104027) (lf 3326245) (lf 483375)))) (node (node (node (lf 4630585349) (lf 4228243495) (lf 123709890978005) (lf 3260721)) (node (lf 44533509529617) (lf 136901614297241) (lf 128108608413863) (lf 3424599)) (node (lf 12282159239) (lf 1477224662940811272) (lf 811091) (lf 3391869)) (node (lf 125905692598437) (lf 5839167571) (lf 3350935) (lf 138552693194836))) (node (node (lf 4765048839) (lf 62125695688745) (lf 6510338135) (lf 3522871)) (node (lf 10403094675) (lf 1548349) (lf 1117024664621449384) (lf 3440993)) (node (lf 7969822190145161576596) (lf 7315628109) (lf 3080313) (lf 125353990062096)) (node (lf 10846928735012546469894) (lf 990910679573102740) (lf 3227925) (lf 138554572243056))) (node (node (lf 22541666164741) (lf 3959840787) (lf 53332555735073) (lf 3342661)) (node (lf 12147925139) (lf 5704884293) (lf 139104127590605) (lf 3457383)) (node (lf 999887088542466190) (lf 6375989263) (lf 68726792364093) (lf 1376296)) (node (lf 1333088032240467976) (lf 122060220711062) (lf 3277083) (lf 1333088032240467976))) (node (node (lf 9731940485) (lf 1396149973036711974) (lf 55531981545509) (lf 3342667)) (node (lf 47832446984199) (lf 6912925767) (lf 62129856946257) (lf 3506545)) (node (lf 15100813457) (lf 53331750412305) (lf 141304224751857) (lf 125356540198966)) (node (lf 12483674284) (lf 6376087635) (lf 3309863) (lf 12483674284)))) (node (node (node (lf 4630814725) (lf 7449600047) (lf 16980353243) (lf 3309875)) (node (lf 7674638256168252850316) (lf 1116994424628740264) (lf 1071984270166769830) (lf 3391835)) (node (lf 1253401) (lf 745549) (lf 2072825) (lf 3506557)) (node (lf 99517413499013) (lf 5839151123) (lf 3514795) (lf 131955757547606))) (node (node (lf 13355786375) (lf 11215841098488869093392) (lf 12913153249393756520526) (lf 3178813)) (node (lf 46730922074131) (lf 1423205656064114732) (lf 62129722662957) (lf 3228003)) (node (lf 155035032051730) (lf 15906513101) (lf 3080313) (lf 98966247473176)) (node (lf 100616656707719) (lf 47834326425623) (lf 3211543) (lf 100616656707719))) (node (node (lf 1677860873) (lf 29140480991253) (lf 1585320401323032608) (lf 3293511)) (node (lf 14295441557) (lf 5704818693) (lf 1957999) (lf 3342701)) (node (lf 53328528744465) (lf 14966989007) (lf 14020088513050138345532) (lf 125355600674856)) (node (lf 128105521160359) (lf 123709622509721) (lf 3211553) (lf 128105521160359))) (node (node (lf 11610988677) (lf 105015777091735) (lf 1603336999258325028) (lf 3211601)) (node (lf 10268893331) (lf 56630687883271) (lf 1657386792662171696) (lf 3506547)) (node (lf 55528357437477) (lf 62128917192781) (lf 141304157634800) (lf 1753174)) (node (lf 4094009381) (lf 122060556427418) (lf 3457321) (lf 4094009381))))) (node (node (node (node (lf 155655) (lf 12684992653) (lf 53332555767885) (lf 3260715)) (node (lf 13892722831) (lf 101167352037526) (lf 61029808365607) (lf 3391829)) (node (lf 14429659287) (lf 117661570228358) (lf 9445818464107210014896) (lf 3449251)) (node (lf 55528894341157) (lf 132506252353743) (lf 3195139) (lf 2031736))) (node (node (lf 1105927) (lf 11745419407) (lf 16980386013) (lf 3506485)) (node (lf 3422724115) (lf 4094124059) (lf 136905372803303) (lf 3293533)) (node (lf 1261025489527685140) (lf 14631420108) (lf 2072789) (lf 3441023)) (node (lf 56628003282983) (lf 51132995624981) (lf 3260685) (lf 136354475212896))) (node (node (lf 7305658333200028598407) (lf 132503030833321) (lf 15101321423) (lf 3277119)) (node (lf 46732801122309) (lf 1564735) (lf 13429734148748914294828) (lf 3424613)) (node (lf 1794203) (lf 5436465223) (lf 8389615707) (lf 123155503644696)) (node (lf 819750800968704134) (lf 1540282755446259734) (lf 3375385) (lf 819750800968704134))) (node (node (lf 92918464454791) (lf 1387141674136010772) (lf 9445746397715736690848) (lf 3457353)) (node (lf 1237015) (lf 117111747289221) (lf 7449927759) (lf 3309935)) (node (lf 1319057) (lf 16040714383) (lf 8255168575) (lf 123157382692916)) (node (lf 8560118009301034107016) (lf 1117015867454570708) (lf 3195173) (lf 8560118009301034107016)))) (node (node (node (lf 1089541) (lf 3288719399) (lf 12839366271999406669900) (lf 3178801)) (node (lf 1187857) (lf 136901614297269) (lf 1612349146651181094) (lf 3539285)) (node (lf 12282159251) (lf 5436399625) (lf 1007715) (lf 3187075)) (node (lf 10773348927599370608644) (lf 123709085556881) (lf 3293443) (lf 125358553464916))) (node (node (lf 1543626759) (lf 16040452239) (lf 53332690034775) (lf 3424567)) (node (lf 5570224147) (lf 94905178124558541550665754) (lf 136904835899561) (lf 3318163)) (node (lf 101715631349911) (lf 7315529805) (lf 1745077) (lf 92368640737296)) (node (lf 56628540203047) (lf 1531274456545771540) (lf 3391763) (lf 136354743648356))) (node (node (lf 1677795335) (lf 3557187603) (lf 53332690051153) (lf 3178821)) (node (lf 10268876947) (lf 12819325111) (lf 132507057823917) (lf 3359079)) (node (lf 990895282853150860) (lf 7449731143) (lf 2072701) (lf 136349643374616)) (node (lf 22542605918217) (lf 999917878962077846) (lf 3522841) (lf 22542605918217))) (node (node (lf 92919001325701) (lf 34638307680279) (lf 1876069) (lf 3244363)) (node (lf 47830433718279) (lf 5839118407) (lf 131957436039342) (lf 3441009)) (node (lf 15100813457) (lf 7583965263) (lf 210014908956734) (lf 116560447045686)) (node (lf 163831125229612) (lf 6241869907) (lf 3162407) (lf 163831125229612)))) (node (node (node (lf 1409392645) (lf 3154436111) (lf 139103322218715) (lf 3309873)) (node (lf 82209907356971112272592904) (lf 101716973658265) (lf 131407143297191) (lf 3473751)) (node (lf 14429642887) (lf 180324605132808) (lf 811059) (lf 3416479)) (node (lf 99517145063557) (lf 6107603027) (lf 3416479) (lf 123159664394326))) (node (node (lf 79187223900077411688054791) (lf 26941055115281) (lf 6510338127) (lf 3359035)) (node (lf 84672462880915) (lf 68723570860085) (lf 1941613) (lf 3490145)) (node (lf 7969822186296669536392) (lf 6241755149) (lf 3080313) (lf 126453501706256)) (node (lf 10847144907794660253702) (lf 1761367) (lf 3277077) (lf 138555109113976))) (node (node (lf 1677795333) (lf 11289668611578937106450) (lf 1585320401457348688) (lf 3162439)) (node (lf 14295408787) (lf 6778626117) (lf 139104127590573) (lf 3178861)) (node (lf 999903581619568790) (lf 7449731087) (lf 1711436586065690716) (lf 116559507521576)) (node (lf 1333091880732508168) (lf 123709622509781) (lf 3293467) (lf 1333091880732508168))) (node (node (lf 11611021453) (lf 1396149973036711958) (lf 59930162274341) (lf 3359055)) (node (lf 10256632912558071889926) (lf 5839052807) (lf 62129856716849) (lf 3359091)) (node (lf 123705863905425) (lf 6510223437) (lf 141304224751841) (lf 131953610063926)) (node (lf 3288703013) (lf 8255168603) (lf 3326247) (lf 3288703013)))) (node (node (node (lf 10000343173) (lf 91277957943850287122137102) (lf 123709890928845) (lf 3375413)) (node (lf 7674638256168252850312) (lf 1116994424628740248) (lf 127558852591782) (lf 3440987)) (node (lf 18143619768341) (lf 745551) (lf 2040037) (lf 3539325)) (node (lf 1026919682631049348) (lf 6107586579) (lf 3547567) (lf 138552827412566))) (node (node (lf 13355835527) (lf 11216124826914795126800) (lf 123710025195735) (lf 3244349)) (node (lf 46732801122323) (lf 12685107381) (lf 68727060930637) (lf 3309923)) (node (lf 155037179535378) (lf 13758931085) (lf 17249018073) (lf 100065759117336)) (node (lf 127005875314855) (lf 52232641372183) (lf 3227927) (lf 127005875314855))) (node (node (lf 2751602697) (lf 33538661720085) (lf 9445746397716005191888) (lf 3342663)) (node (lf 99516071190661) (lf 6778560517) (lf 7584211047) (lf 3162479)) (node (lf 158331889188880) (lf 16040730831) (lf 14020088513050138345532) (lf 100067638165556)) (node (lf 8560118009301034123428) (lf 136903762043033) (lf 3244321) (lf 8560118009301034123428))) (node (node (lf 13758734477) (lf 101717107859607) (lf 1603340847750348836) (lf 3162451)) (node (lf 100615582834835) (lf 12027736550504854511622) (lf 1657386792661942320) (lf 3252619)) (node (lf 29139809902597) (lf 7584096337) (lf 141304157569248) (lf 1835104)) (node (lf 7315234853) (lf 1810525) (lf 3522857) (lf 7315234853))))) (node (node (node (node (lf 141838207991812) (lf 15906218125) (lf 68725987057749) (lf 3309867)) (node (lf 13892706439) (lf 104465886920854) (lf 56631493189671) (lf 3424597)) (node (lf 100615582834823) (lf 126457663250566) (lf 8892402629997261095088) (lf 3473785)) (node (lf 55528894275589) (lf 123709085573265) (lf 3227907) (lf 2064508))) (node (node (lf 1543577607) (lf 16040452263) (lf 14832804045) (lf 3522869)) (node (lf 5570207763) (lf 8254890043) (lf 132506789404841) (lf 3342685)) (node (lf 1261021641035644936) (lf 1679437) (lf 2072757) (lf 3473791)) (node (lf 30239321546759) (lf 46734814781461) (lf 3244303) (lf 138553498501216))) (node (node (lf 1122313) (lf 132503030800529) (lf 14967070935) (lf 3326271)) (node (lf 10182836929063844724740) (lf 4228341815) (lf 13429788193594314162220) (lf 3457381)) (node (lf 12550627475) (lf 6376005711) (lf 8389615675) (lf 125354526933016)) (node (lf 1035923583082487942) (lf 119311441649815) (lf 3408153) (lf 1035923583082487942))) (node (node (lf 92919001325703) (lf 846777897163456660) (lf 9445746396616225063072) (lf 3490121)) (node (lf 30238247673875) (lf 116561924366468) (lf 7449927727) (lf 3342703)) (node (lf 1843361) (lf 8781650092566125265038) (lf 7449862207) (lf 125356405981236)) (node (lf 385069) (lf 1117012018962530456) (lf 3227941) (lf 385069)))) (node (node (node (lf 1409359877) (lf 4228259887) (lf 12839492374438441861196) (lf 3211569)) (node (lf 26939175854089) (lf 101717107875993) (lf 1612345298024710182) (lf 3359063)) (node (lf 14429642899) (lf 5436383241) (lf 1007699) (lf 3219847)) (node (lf 99517413531813) (lf 132505178579089) (lf 3318163) (lf 126458065109076))) (node (node (lf 2617434119) (lf 1450033) (lf 6510338139) (lf 3473719)) (node (lf 82814444134824463330082835) (lf 12819341499) (lf 136905372803241) (lf 3375457)) (node (lf 6789122479188201341064) (lf 6241755205) (lf 2039929) (lf 1179664)) (node (lf 56628003266567) (lf 1531270608053633044) (lf 3490067) (lf 138553766936676))) (node (node (lf 2751537159) (lf 3959873587) (lf 53332690051105) (lf 3227973)) (node (lf 99516071190675) (lf 12819292335) (lf 139104396091597) (lf 3408231)) (node (lf 14966841505) (lf 5302181903) (lf 68727732019293) (lf 138548666662936)) (node (lf 26940786647049) (lf 122060287959190) (lf 3162395) (lf 26940786647049))) (node (node (lf 92919001391241) (lf 30239992635415) (lf 59930162520133) (lf 3260747)) (node (lf 47832447000599) (lf 6912860231) (lf 131407076245678) (lf 3457393)) (node (lf 10805780625) (lf 5436465169) (lf 210014103650366) (lf 117659958689846)) (node (lf 1433773) (lf 8255152219) (lf 3211559) (lf 1433773)))) (node (node (node (lf 2483200005) (lf 7449468967) (lf 15101305051) (lf 3326257)) (node (lf 82209907429036952849072140) (lf 136901614280857) (lf 130857454854342) (lf 3490135)) (node (lf 14429905047) (lf 180325276237832) (lf 679987) (lf 3441021)) (node (lf 125906229469349) (lf 5704933395) (lf 3449251) (lf 125358687682646))) (node (node (lf 10134560903) (lf 62125695672361) (lf 6376087639) (lf 3391803)) (node (lf 1220629) (lf 68723570810925) (lf 68727060930661) (lf 3514795)) (node (lf 7969822190145161576584) (lf 14027432133) (lf 3080313) (lf 136349106503696)) (node (lf 10847144912193109417990) (lf 52232641470535) (lf 3326229) (lf 10847144912193109417990))) (node (node (lf 2751537157) (lf 1482805) (lf 1585320401457348640) (lf 3211591)) (node (lf 10268876933) (lf 5167947781) (lf 130307497500845) (lf 3244397)) (node (lf 999903581619536014) (lf 100949364644900102929432590) (lf 1711436586065690684) (lf 117659019165736)) (node (lf 1333091880732491784) (lf 119311441764505) (lf 3326235) (lf 1333091880732491784))) (node (node (lf 13758505101) (lf 1396146124410372118) (lf 1603340847750594628) (lf 3457359)) (node (lf 10256777027746147745798) (lf 6912794631) (lf 62129722499121) (lf 3391859)) (node (lf 1351717) (lf 7583965261) (lf 141304224686305) (lf 138550679928886)) (node (lf 4094042157) (lf 6376087579) (lf 3375401) (lf 4094042157)))) (node (node (node (lf 11074084997) (lf 11879702695) (lf 15101305045) (lf 3391797)) (node (lf 7674638256168252833928) (lf 1116994424494424216) (lf 130857387475110) (lf 3178845)) (node (lf 13745439023113) (lf 181425459019852) (lf 2040021) (lf 3359103)) (node (lf 1368103) (lf 12470404365078758055954) (lf 3358983) (lf 125359358771296))) (node (node (lf 11208417415) (lf 132503030849705) (lf 15101321435) (lf 3309885)) (node (lf 29138736029701) (lf 16980091067) (lf 68727060930605) (lf 3342691)) (node (lf 155037179789339) (lf 15906480269) (lf 17249018041) (lf 1245208)) (node (lf 127004935774343) (lf 1540282755446358086) (lf 3277079) (lf 127004935774343))) (node (node (lf 2751668233) (lf 1387141674136125476) (lf 8302034753247350751392) (lf 3375433)) (node (lf 117108257235077) (lf 55531042086981) (lf 62129856897103) (lf 3211631)) (node (lf 158336117121048) (lf 14966972615) (lf 1711436585126035516) (lf 1474612)) (node (lf 8560081976655523119240) (lf 136904298930389) (lf 3293473) (lf 8560081976655523119240))) (node (node (lf 1216014783430647814) (lf 855785096552431766) (lf 1062977070777794724) (lf 3227987)) (node (lf 118207768879251) (lf 127008023109831) (lf 1657386792527724592) (lf 3375481)) (node (lf 55528894308389) (lf 6510223377) (lf 141303889133792) (lf 1867876)) (node (lf 7315365933) (lf 53332555817045) (lf 3162411) (lf 7315365933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99a3dbc2f3077d 0x66e070819b0582 0x1ee6070819504cd 0xf023ddc5430ad9) (w 0x143c1d547bd8726 0x166438b86890aaa 0x11f436286c70b2e 0x15b23dfc4b705b2)) (q (w 0x1c5436147c18a1e 0x9823e2c6eb0f87 0x1f2612487c78186 0x18a23e5c7210d1d) (w 0x9d42e287cd8e42 0x1c4a3e7c249024a 0x1f4e35887d18e2a 0x1f5e22b87d58aaa))) (q (q (w 0x7b416481a104e5 0x16242f186030316 0x1c2c085870b06 0x22e116808a8fb3) (w 0x1712116c4dd0ad5 0x10fc19247db8f96 0x145c1e047dd888a 0x1f8612482748fbf)) (q (w 0x1c7a3f1c3930759 0x1f9e38887e58e42 0x1fa607d81010015 0x13e42aa87d10dd5) (w 0x1fb614c87528fd7 0x15d43be47ef8f0a 0x4da3f8c7870aeb 0xa543a947f382d6)))) (q (q (q (w 0x1fde234848a8feb 0x14d438f87210dfd 0x165c38185368ff3 0x1c8434147fb8d66) (w 0x1fbc2a047fd8d1e 0x2006387866a8fff 0x1c7c401c7210d5d 0xeba403c459100b)) (q (w 0x1bd428c48098ffa 0x1c1431046f58b42 0x20360b5877c9017 0x1bc434a480f826e) (w 0x144c23d48118da6 0x205638a86849027 0x12b43bf48178d62 0x1daa40cc7530f0a))) (q (q (w 0x1cfc40dc753051e 0xefc401868e903b 0x1ad635b86b49007 0x15a240fc7ef0e7d) (w 0x3c13148218a86 0x209638286869047 0x1a2c2cd862504c5 0x20a622183ce904f)) (q (w 0xefc415c50f0ad1 0x20be3fa873e905b 0x1654418c7010a6d 0x15aa41ac6851067) (w 0x1c8438848378a86 0x20ee2dd80f49073 0x187a2ddc5bb01ed 0x92413188339066))))) (q (q (q (q (w 0x20fe008800f107b 0x85610c821504e5 0x9ca420c16302a5 0x92413148438c52) (w 0x211e39086e8908b 0x1702265c4cb0ac1 0x1fd43af458f8b1e 0x1fd638a86ea8b83)) (q (w 0x19c23fdc7fb08b1 0x7b418f86070d5a 0xd3c1aa882c9093 0x7b42c98608869f) (w 0x187c38a870086ab 0x20b60dd827e8c13 0x4c2425c51508f5 0x1bf42de484d82c6))) (q (q (w 0x213e26e856e8b7b 0x214620c84270649 0x187a2e1c5930b85 0x1adc31248538e2a) (w 0x209c1d748558d16 0x1b1c3788688904f 0x216623d83af10af 0x1a2a42dc1410015)) (q (w 0x12d42b0485d8d6e 0x218640a870090bf 0x1b32431c4430799 0x219e36088658e42) (w 0x15b2434c5490ad9 0x334005486b8a22 0x21be28b83ae90db 0x1c7a303c60703d9)))) (q (q (q (w 0x21c627e8847908e 0x21ce26882450a15 0x21d608380fd0015 0x1c5a405c80b0e2d) (w 0x202c2ac48778e0a 0x37c068800a90f3 0x21f606b886c90f7 0x55a43fc5430aad)) (q (w 0x35c09c4881820a 0x221621983be9107 0x982443c5a10d1e 0x200436f48898a2e) (w 0x1a4a445c4e9063e 0xefc392888d8e0a 0x22463828662911f 0x116418b88938d66))) (q (q (w 0x1c94382862c912b 0x225e37e85868c5b 0x19b244cc0070c06 0x225e18f8007112e) (w 0x15623eac7d508a9 0x92412f47d38fa6 0x227628684789137 0x1982443c8870d05)) (q (w 0xfea44fc6850e2a 0x168442148a18836 0x228e0a283fa9087 0x9ca450c1451141) (w 0x92413948a58a2a 0xafc16181f2914f 0xb0e0bf847a857f 0x11da2c8c5930b21)))))) (q (q (q (q (q (w 0x1b0c1d585938a26 0x1152361c5950d0a 0x1a5a454c7290d6a 0x22ae31886978d6e) (w 0x1efa456c17f03a1 0x150c2aa48af82fe 0x22ce28983ae9163 0x115a45ac17f08f9)) (q (w 0xb643bf48039006 0x22e61c983be916f 0x140a45dc37d08b5 0x140c26c85090406) (w 0x87c0ec81c48407 0x22ae4558276917b 0x173245fc6b70ccd 0x147c3bc45cd8b3a))) (q (q (w 0x230e02f83169183 0x1d7a462c2d90761 0xb641d548c78a42 0x232e41287169193) (w 0x1a2c2ac850f0759 0x18942cb859b0e2e 0x23143b946218c42 0x16242c38006919b)) (q (w 0x162644c81ec8b0f 0xb2407380eb030e 0x165c34383ac9133 0x156413087170a2e) (w 0x14743cb45978c42 0x221c1d6462182fe 0x145c1d646878726 0x14743bf488784c6)))) (q (q (q (w 0x140e1b48502919f 0x1362468c28d0ebd 0xcee28285090676 0x552469c2d90629) (w 0x17c18a48d58286 0x23661aa86e691af 0x155246dc2d90ee5 0x2dc1d848dd8662)) (q (w 0x17f62ce85fc91bf 0x7ca319c59d0c65 0xb0c3a948e18372 0x238c46b875a91c7) (w 0x16542cc86610d8e 0x30c1d886850d12 0xbac289851d0ebe 0x235c3a94599837a))) (q (q (w 0xeac34285950cc2 0x16660de82eb0b32 0xc5a471c2c50ad5 0x239e02f88e586fa) (w 0x1664474c51d116d 0x30c4224599880e 0x16762ce862691d7 0x9cc13b889911d5)) (q (w 0x16842cd86290c4a 0x22dc1d886830d16 0x165c15b82b50efe 0x67c061876b0492) (w 0x14743af84070a86 0xc422cbc73f0b32 0x180c0f6459986fa 0x155446583ac8b37))))) (q (q (q (q (w 0xeb428785548c07 0x1a2e28684768c4f 0x165a336c66d063d 0xaf40f945978a42) (w 0x143c2ac42bd8582 0x165434287130756 0x165637886ee8583 0x171a377c2d90621)) (q (w 0x198230fc61f0e2a 0x22fc18848998f86 0x23be061826291db 0x1724332c6f10cc9) (w 0x23ce03a820891e3 0x53247ac89f075d 0x16c39648f780e6 0x20542e3472d80be))) (q (q (w 0x23ee20283aa91f3 0x16062c18581000d 0x165c2c1c51b0f0d 0x23f63e5861c8b2f) (w 0x17242fdc6f10bf5 0x24063ed83c291ff 0xf0a481c3931109 0x30c34348ab9156)) (q (w 0x241e07283c4920b 0x4a2484c59d11dd 0x190c165490b81d6 0xc7c335870f121b) (w 0x200e2198802921f 0x9da488c61f04c5 0x165c3bc49138492 0xf0c28b82768b2f)))) (q (q (q (w 0x245e02f8128922b 0x74a48cc0bf0255 0x18a413b491b82fe 0x5040a545a18b42) (w 0x173e38685ce8c53 0x165a478c8f10251 0x17c48d45978a3e 0x247e0a080b4923b)) (q (w 0x6f43a9492181aa 0x156a492c76b1247 0xa5c3af455b8a86 0x24a60a08150924f) (w 0x24ae43e81630265 0x24aa496c047062d 0x14f429f8043020a 0x14fe25b85548a7b))) (q (q (w 0x13a2495c35f0609 0xd2410d892f91b2 0x1eec0ff84f3056a 0x15542ac84550ad2) (w 0x1c1438886af0e4a 0x240c34786930e42 0x24c621984070a86 0x155a1e4c3c91255)) (q (w 0x4ba495c4bf056e 0x239405b80e5008e 0x1a3c33187e3078a 0x1c5439087050d0a) (w 0x115435886af0d66 0x2004354468586fa 0x14f42cb46b3863e 0x200638d853e8a7b))))))) (q (q (q (q (q (q (w 0x1c8434188e90755 0xbac1c988850d1e 0x160c29e877b080e 0x1e5a29ec51f0ef2) (w 0x1dea474c79b0f7e 0xbac499c75f1262 0x147c2a083dd0ef2 0x12040e282990a42)) (q (w 0x160c2cb84930086 0x56434249358a7a 0x10cc49888030ed2 0x1d5a342c4070726) (w 0x1a143b188e90c42 0x101c1ee82eb0902 0x15a442384fa8c43 0x11e428988848d0b))) (q (q (w 0x1c8438286c10d26 0xa0a349c71f0e4a 0x15b4162871f8206 0x12dc0bf85430d26) (w 0x1e343c887550866 0x80c31087610f12 0xf74182832106b2 0x147c2a0851d0a42)) (q (w 0x10c17581bd0526 0x15342cb84950926 0x24ca349c53d0b06 0x188214bc3dd052e) (w 0x142414b851d0a42 0x12041ee830506b2 0x22bc3c1429785d6 0x1ffc203875f0efe)))) (q (q (q (w 0xa5c290851d0676 0x10c460854d0a5e 0x24d40f7821f0372 0x12542cb853d0d26) (w 0xeaa10fc5830926 0xa5e16c855f1196 0x1c7a249c7210d81 0x145423c44958526)) (q (w 0x75229ec2630a13 0x144c245459780be 0xe0418b46218786 0x1c7e041809c8d27) (w 0x15a23b0c4dd0ad1 0x1c14392476390e2 0x1286250849c8f1b 0x1b123ffc89f0631))) (q (q (w 0x11f4401c55710ee 0x21c622083ca908f 0xf4244fc43d0795 0x204c1d748af8222) (w 0x14342aa48e985b2 0x1ff41d6493188ee 0x22dc1d749338f7a 0x24de26e8490926b)) (q (w 0x12342ab88390d99 0xf0a41cc469096e 0xa1249cc4911022 0x99a49dc0410086) (w 0xd84276493d82ee 0x226644c8314927f 0x250627284e71091 0x1bb24a1c513091d))))) (q (q (q (q (w 0x10dc42446ed8e0a 0xcb425f82c70592 0x13ec2b58569068e 0x1c14374872509fa) (w 0x124436686d10e42 0x1b3626e85430352 0x20e24a2c039026d 0xf0a41cc54309ba)) (q (w 0xe4c17987e30ffa 0x25263e284fa928f 0x13ea4a5c4dd0915 0x1c14362494d89ba) (w 0x215e42b84768d8b 0x1d8a3c6c78d0da1 0x1bc436947638a86 0x253e22184648da7))) (q (q (w 0x25461c2844108c9 0x211a4a9c4b70aad 0x11f2423c2d9096e 0x1bc43634955861e) (w 0x4dc00e81328d8f 0x15e42528540803b 0x13fc376866292af 0x198e02e83810632)) (q (w 0x67c4acc2eb0939 0x25760e0828092b7 0x14c42ac88770e05 0xf0a4afc54310ef) (w 0x1f2c37f49439286 0xbcc29883c512c3 0x14c44b083c092c7 0x1fe43dd49618726)))) (q (q (q (w 0x259e1ea83ce92cb 0xeb249ec0b71279 0xe4c430c53110c2 0x1e4426e878e92d3) (w 0x11ec249868e92d7 0x11a417982d90786 0x1a3e01d849c8927 0x199c35b87090a61)) (q (w 0x127c2584667862e 0x25b61c083188963 0xc622c8c591000d 0x20c0ab496f80ba) (w 0xa0c111828492e3 0x25d6234848c92e7 0x1c0a4bbc6ff0a61 0x1fd427d46ed8dda))) (q (q (w 0x8940ab47038e26 0x123a112c2cf04fe 0x1fd6179871388d2 0x24e24bcc2f30629) (w 0x1b4249cc4dd05e6 0xe4c49946d18e0a 0x25ee08181329267 0x22a4bec2d90f5d)) (q (w 0x10e41a7408b86ca 0xd9611c8662869f 0x1a331c00910f9 0x1614003458d8b1a) (w 0x1e2c580068b0b 0x2ba01ac59f0069 0x16b4057458b8b56 0x2be2d780ae8b3f)))))) (q (q (q (q (q (w 0x7b22d5c5ff03d9 0x18140f645ad8c02 0x876305821c83db 0x9522d7c61b04a9) (w 0x18d415642558c32 0x180631b82ac8bff 0xc7a156c6390559 0x19ac18f46058cd2)) (q (w 0x1866337831e8c17 0xc7a30dc671063d 0x19d41ab431f8ce6 0xd5e33b83568c6b) (w 0xe7a31bc67f073d 0x19f41cf46398d02 0x19a634d83f8873f 0x11aa1fcc69d07f1))) (q (q (w 0x1afc235466b8d76 0x19c635e846a8cdf 0x1462235c6b908d5 0x1be428c46738dee) (w 0x146637d85188ceb 0x162a01ac7210069 0x1c842ff458b8e42 0x18d639086348bff)) (q (w 0x18022cfc7150b3d 0x1c5433446018e2a 0x19ce38a86728cd3 0xd5a10ec6f10439) (w 0x1c1433a43578de2 0x172e35b85ca8ceb 0x16a2057c6b7015d 0x192c15645a98c96)))) (q (q (q (w 0x16e638685b8855b 0x19522f6c70d0bd9 0x1c3436e464b8e1a 0x16ae38685aa8cab) (w 0x181212ac70d04a9 0x1c341cf46058e1a 0x11ae386846a873f 0x16122f2c70f0bc9)) (q (w 0x1c3c2d645858e1e 0x182e387860a8b5b 0x179a2d9c6fd0b65 0x1bf42f845e78dfa) (w 0x193e37e864e8be3 0x18da32cc6fd0cb1 0x1bf433546378dfa 0x169637185a48cd7))) (q (q (w 0x1a309c6e30c25 0x1b8c0f640078dc6 0x1866371861883db 0x177a2eac6ad0ba9) (w 0x1ab432845df8d5a 0x196e356865a8ca3 0x1aaa33bc6ad0d49 0x1ab42c6467d8d5a)) (q (w 0x186e356861a8b1b 0x17aa323c6490c8d 0x19242eb45eb8c92 0x17d632485f48baf) (w 0x19022dbc6490b6d 0x19242f046418c92 0x185e32486168bc3 0x97a29ec17f0a79))))) (q (q (q (q (w 0x1622324c17f1096 0x9840be824d0496 0x1f0c324467f84ca 0x142412f464990a6) (w 0x1c7438b859d0d8a 0x14260bf84b70aae 0x982340c1bd0939 0x924304c5330c12)) (q (w 0x7e419888488d37 0x161a34ec47908f6 0xf141cd86a585ea 0x1bb427f46ab8782) (w 0x11e2356c3810a62 0x97c28686230d8e 0x144425b817f0a12 0xe5444b45098a12))) (q (q (w 0xdf418c46b7872e 0x99c0bb847a8d73 0xec41d580b70a26 0x98235dc8150f86) (w 0x1af6429881510de 0x1afe0d281ab0b11 0x21a236ec0e70b0d 0xdec18f46e3885e)) (q (w 0x2a409e437186e2 0x1bb625c84f88153 0x2282378c1a912e9 0x43c05a46f7888e) (w 0x1bee06981410df3 0x3e437ec0070b7d 0x186c36c84c88e0b 0x2ec07585908e1b)))) (q (q (q (w 0x1c3e09581290182 0x39c38ac25104e9 0x21be2fd87068e43 0xffc1d5453b8a76) (w 0xffc21784569143 0x26060db81d092ff 0x19ca4c1c3fd10bd 0x145c13a498588e6)) (q (w 0x262623786f4930f 0x16d24c5c6b7075d 0x1a7c208498d800e 0x1cba4c7c3eb0c0a) (w 0x17c0eb499182ca 0x252e234894a9327 0x9ca4cac47509fd 0xb6418c49978a22))) (q (q (w 0x69c13b499980be 0x26761bd845a9337 0x9dc36ec0eb0db9 0x268620388b0933f) (w 0x26824d1c54312a5 0x1e1c3bf8779096e 0x268629c87010fa2 0x16ac4d2c63b0571)) (q (w 0x268629389a0934f 0x26a619e802305d1 0x15624d0c52d1341 0x1f4445849ab8a8e) (w 0x26be25b88b0935b 0x15aa4d0c9a10f09 0x15ba4d8c20f0422 0x74a4d9c20f0422)))))))) (q (q (q (q (q (q (q (w 0x17340258129005e 0x1b5426349b58bfa 0x14b43bc49b78c0a 0x8344cb89b09373) (w 0x13a42b44997841e 0x1a7428684691377 0x1b7c11e81e903ea 0x183234ec60b0c1e)) (q (w 0x26fe11e89bd8b56 0x19e24e0c01908f9 0x7e426346798c0a 0x271600c812a9387) (w 0x1e1a4e3c4e90ad5 0x185c18f49c98a4e 0x7dc260823d1397 0x10bc21a85551362))) (q (q (w 0x27363e8854312be 0x27324e7c20f04e5 0x1c0437f87e502b6 0xdfc4e649d18a72) (w 0x1c0437f87e51342 0x14e438486b508b6 0x130c0fb855e939b 0x130416f86c293a7)) (q (w 0x1304194893093ab 0x275e32886149263 0x27324c6c98d0195 0x27364e489a113a2) (w 0x25944d982a1137d 0x14e437f87e512be 0x274c4e6845702b6 0x1c243e886b51392)))) (q (q (q (w 0x27364d085390e02 0x25d24e8c031091d 0x4aa4e9c211041a 0x122a4ecc0530182) (w 0x14c4e249db86a2 0x274601789d0938b 0x4a44eec5cd0e15 0xcb44e149df8a6e)) (q (w 0x278623484769387 0x26da4e0c1811381 0xccc23e49e38666 0x2ec20849e5865e) (w 0x19b430c85870d46 0x27a6165856a93cf 0xe941f680a7073d 0x27ae2a5856c814f))) (q (q (w 0x14e24f6c33308ed 0x11a44e849ef93ba 0x29c056812693e3 0x155c2388673073e) (w 0x18344df82a90542 0x56c227823d12ca 0x1c2c2e68401080e 0x150c4d887010fa2)) (q (w 0x7d429c86ff0fca 0x11341b989ba93e7 0x184c038823d012a 0x16c42da86550b4a) (w 0x2634065802d13e2 0x27cc094812b0142 0x101c0fa81cf0302 0x1c2c2d485cd0812))))) (q (q (q (q (w 0x1f942a189b110ca 0x230a016c5390dfe 0x113c2b4869d069a 0x1004204815b08a6) (w 0x3e2038c5431362 0x11a40db85f30b1e 0x2844c689c508f6 0x17340e981290256)) (q (w 0x26c438087c30bfa 0x26d437f87e50a86 0x11f2065c5390e16 0xd242b443738986) (w 0x155a2d2c43508b2 0x271a2dac4c303ee 0x4a406581a904e2 0x1b7c11e805903a6))) (q (q (w 0x1694302860b0c1a 0x101c12b802d00e2 0x17f42e684010812 0x1ad445f87c30e16) (w 0x1bfc3f289b10e12 0x1c043e885430b6a 0x11c437a402d8a72 0x1a2c2ab40718a9e)) (q (w 0x11c61b583168197 0x11f232ac0a11319 0x11a437a469d8aa6 0x26d61bf8318931b) (w 0x16d6261889d0b69 0x26844e6802d1391 0x242e025890a805b 0x74a016c02d0efd)))) (q (q (q (w 0x14c0eb49a1802e 0xbc32a49bb8302 0x19560ea81290256 0x4924e2c5cb0249) (w 0x14ec0ea49c793de 0x14e443781d68a77 0x273645f870890df 0x19524f7c5390632)) (q (w 0x17342fe89bb00be 0xb412b85370e16 0x195420389c88cab 0x26ee162856c8cab) (w 0x1c2445f89991371 0x195632a84530a72 0x27ce194832d0d85 0x225a4fac6e109d1))) (q (q (w 0xe5c4f9836b0066 0xeac4cc8315072a 0x17f440a88bf03aa 0x17c38587010e12) (w 0x21bc0c0853905b2 0x195401689b900be 0x19562a5856a805b 0x1b4e29b86d30e0d)) (q (w 0xe2427582ff06cd 0x1dfa1b3c449010a 0x1b64262402d805a 0x27de0ff89b98c36) (w 0x12624fcc4d10411 0x224c18c49fb8382 0xb601687849127 0x7ca4fec3950755)))))) (q (q (q (q (q (w 0xb2430342cd859a 0x280617583cc93ff 0xc5204dc0730135 0x204c1d54a0385a2) (w 0xb6290802c940b 0x281e21a842f0c35 0x282621a842f0cd9 0x17da450c3951141)) (q (w 0x112419248439086 0x23fc0944a0b888e 0x283625b84fe91ff 0x394507c2eb07a5) (w 0x224e44984549423 0x1aee35d82b30581 0x127424b82270389 0x25d40e584fa9427))) (q (q (w 0x20142b44a1588f2 0x1dc0a64a1788ae 0x2576167895c9433 0x285623484dd1429) (w 0x1efa1aec35d09d9 0x16c4da47bf880e 0xc441a58458936b 0x130423b4a1b86d6)) (q (w 0x6c413b4a1d85aa 0x181c2cd858d0dba 0xd241a2848a943f 0x204039800a9443) (w 0x2a511c09d013e 0xec2512c06500d6 0xc92513c2e10182 0xf22514c41d0826)))) (q (q (q (w 0x1ad438443c98082 0x56c1bf84589457 0x28be072827e945b 0x1fae26e85430fd5) (w 0x1a12518c6730e45 0x20c2342c4dd0a86 0xc1a35dc2d90d76 0x41441448318076)) (q (w 0xe4347482987b6 0x1a3e08583ce8073 0x4e23fdc37d0ff5 0x42c1e84a3380d2) (w 0xf3c1af8306946b 0xbbc2454a3787a2 0xdc09c4a3989be 0x1abc22a4a3b8266))) (q (q (w 0x125c10f84988d5f 0x1edc3fe88c8947b 0x35c034812e947f 0x290e089800a9483) (w 0x26da522c4e10ad1 0x3b42c84a4783fa 0xc7c3558a4981d2 0xd3c31a4a4b8cda)) (q (w 0x1f2c27082ed069f 0x204424546358fca 0x29362f3866c9023 0x293e23482d910b1) (w 0x1882528c05b12d9 0xc5a310c7cb10ca 0x1e342b54a538cbe 0x295e42b83ae94ab))))) (q (q (q (q (w 0xf42349c05b0d25 0x164c1d74a598232 0x2976234847894b7 0x1fe62a187f90ad5) (w 0x297e1f583f30759 0xeaa530c0ef0785 0x1f3437f4a63906a 0x982533c53514cb)) (q (w 0x27143124a698492 0x29ae2a18672938b 0x220a536c6650629 0x2154130488380da) (w 0xa540cb826690ab 0x14d44e68314832f 0x1b4e369848a939b 0xf42537c59d0d95))) (q (q (w 0x4ba1afc3cf06be 0x19ca538c16900de 0xff422f4a738492 0x1041e74a7586d2) (w 0x108c2304a778796 0x11dc3e284f894f3 0x29ee0b384608f8b 0x1fe253ec05b0251)) (q (w 0x5c42334a7f89ba 0x3fc06780b49503 0x215642a83ae816b 0x27a1fdc41707f5) (w 0x49a1c7c38f00ee 0x5c409948f991f2 0x132e2bb84ca9507 0xa12542c25b0ce5)))) (q (q (q (w 0xec51a4a87837a 0x2a262f881b6946b 0x2a545c7df04ed 0x8fc0f14a8d81ae) (w 0x73418a41b98372 0xc7a547c7f505e6 0x2122548c33307d6 0x1d7a549c2c70592)) (q (w 0x150c3eb4a958a4e 0x85c0d947d7880e 0xc420d9c48b091e 0x12f41bb8555065e) (w 0x101c2a18a16952f 0x2f40628590942f 0xb0620382c09533 0x1f3407787df04e9))) (q (q (w 0xabc0f947df8f96 0x5c2c88a90855f 0x97c2ac82610aae 0x2136080884c9537) (w 0x4ca54ec2b70ab1 0x128c34043e587ca 0x3cc4cd818a953f 0x181c2cd858d0bce)) (q (w 0x97c0fe855e9543 0x157e3e88853056e 0x1f2c13b80330785 0x3cc38586ff0c66) (w 0x124e1c984929547 0x11ea552c4b708f1 0x27740954aa785b2 0x20ac1e049dd8a6a))))))) (q (q (q (q (q (q (w 0x14dc53282769057 0x2aa6198831094cb 0x15aa555c6190c71 0x2194246462d8c5a) (w 0x150c2198568955b 0x2ac62628556955f 0xc1244ac37f1129 0x4ba559c49906c2)) (q (w 0x267255ac10700ce 0x10cc22a499d880a 0x2ae6419825e956f 0x19ca1adc35b08cd) (w 0xcac27f4abb8a92 0xacc4c14abd8666 0x299e53388a69307 0x26a2174c33d05d1))) (q (q (w 0x2afe0a683b30a52 0x6e227bc4f71385 0xa3c55a41b9894e 0x275620589d49387) (w 0x288a2dac1f50b69 0x10e431a4a2382ca 0x27ce19589f28c6b 0x18d2498c32b1261)) (q (w 0x5fc41e463586da 0xffc202831e956b 0x2b0e23482c29583 0xeba562c1170ed5) (w 0x260c45a4a85950a 0x20543e186491192 0x1c024c1c5370e02 0x1622563c5370d7a)))) (q (q (q (w 0x83c15080a113a2 0x9dc0e8826304be 0x18cc2fe859d114e 0x97a564c1a90492) (w 0x167456481d103ee 0x2b260d482490bfa 0x274c10d884303a1 0x1632378c6f10352)) (q (w 0x9dc00c89d10142 0x1f0c3e6826308f6 0x9242fc85f710a6 0x210e0d4817f08d2) (w 0x9242ce88231591 0x1b2c185847a9047 0x210c564c1d31046 0x11a40d4848f0c0e))) (q (q (w 0x1bc60bf82490de2 0x11a40d48ac9091d 0x166c4a0866a9087 0x15a40ff821b0542) (w 0x19a439485550f76 0x1a4434b87d10ce6 0x94407880a30f7a 0xa842cd40a38726)) (q (w 0x1eec2b481ff0436 0x1a5c3e887290aaa 0xbd407983c30d22 0x19a62d885b30b02) (w 0x1eec0ff82a113fd 0x1a5c3e887290aaa 0x7fc2cd49ff8d22 0xb2437a87110aaa))))) (q (q (q (q (w 0x31a564c26d0542 0x15b4391867304b2 0xefc179866f1592 0x161c2c6859113fe) (w 0x19a633480f301de 0x138430d813b07f1 0xb242d586d5098a 0x1eec2b481ff0542)) (q (w 0x1f4439485d50aaa 0x1a4434b888d13fe 0xe4c05186690f7a 0x28e16982db05b2) (w 0x164409dc66f0de9 0xbd417980f104da 0x1f941df83c10f76 0x28c1d643f98f96))) (q (q (w 0xfe438886830ab2 0x28e1c982d905b6 0x1b9c33784b709d1 0xb240ff851906aa) (w 0xbb4179826d0542 0x1eec2b485550ab2 0x1f9438d83bf0782 0xeac341885d0f96)) (q (w 0x98a051c3930146 0x1ffc1d5426d830e 0x6ac02581d287f3 0x1b1c547847a8cd3) (w 0x1a0c34488650cca 0x1ffe23483931192 0x2a2a446c369062d 0xf0a4ffc7cd0f96)))) (q (q (q (w 0x2a2e179839b01d2 0x2a3e1318a6f08f5 0x251a564c3e708c1 0xa8c139494781de) (w 0x22942464acb8542 0x122a452c211041e 0x2b3e2348acd85e6 0x1242568c0ef024d)) (q (w 0xbd426e83c3005e 0xc7c30d85910ce2 0x21943e585130c6a 0x2b56289886095a7) (w 0x28ae2988a2b08b5 0xefc07482f9112d 0xbcc1e14ad78f7a 0xb5425c847695b3))) (q (q (w 0x94413b4adb8a26 0x23741d54add81e2 0x2b7e3e888150816 0x2b862c085b1018d) (w 0x6321f2c29507c9 0x3745194ae383ea 0x227644e89529467 0x2b821adc35b08c1)) (q (w 0x2b9607780f101e6 0x2b9e1c5842308c5 0x2ba61f683f308a9 0x2bae106821709f9) (w 0x1c32522c50f1489 0x2bb627c84fd03f2 0x18e2403c8070ec1 0x814157463987e6)))))) (q (q (q (q (q (w 0x21040a4814b0452 0xbc07b420582aa 0xf32114c27504e6 0x15a2157c0370076) (w 0x54a420c549086e 0x10e4424415382da 0x23b43844aef886e 0x92c3e348ed8a6a)) (q (w 0xe341c383248f8f 0x1164195845695e3 0x1b0e361870095e7 0x1cd257ac36b1091) (w 0x6d239ac74900de 0x126257bc58d0be6 0x17a257cc1bd0946 0x13f257dc18b0b1a))) (q (q (w 0x18b44534afd86fa 0x18b60d684e70592 0x92457fc17f04c5 0x2c0e26088489603) (w 0x2c160f1801f03b9 0x25ca44cc89908ed 0x1a7c2064b078516 0x2c2e1f88b098c0a)) (q (w 0x97c130801715f5 0x15a41a384f8961b 0x165437f87e509c2 0x97423e4b0f8e0e) (w 0x1c0440a87c3075e 0x1242588c2d90a62 0x19ac17a81af09ce 0x212418f866d1532)))) (q (q (q (w 0x10e417683be835f 0xbd454c866e9627 0x161441d4b1585e6 0x2ae60c28ab89077) (w 0x2c5e0df83030939 0x19b258cc0a115c1 0x13a258dc431085a 0xa441414b1d8422)) (q (w 0x2c861698896963f 0x9d23dfc17f0f7d 0x221a591c24901de 0x1c2c380859d102a) (w 0x1f9421987ba910f 0x75a592c5310dfe 0x12141394b2782fe 0x150c21980a29653))) (q (q (w 0x2cae06681328147 0x2c609b80b10271 0x8b2596c1a9114d 0x30c093422d8a86) (w 0x2122598c0e5165f 0xad43034b33897e 0xb1c0ff86f0966b 0x214c1248b2d04be)) (q (w 0x11e42fb88650f9a 0x11a40bf85f90f86 0x1ffe16c87fe8de3 0x2cde31185fb1325) (w 0x27fa06fc0df0271 0x3bc1e24b3981de 0x2cf602c81d49677 0x241e14382eb120d))))) (q (q (q (q (w 0x298259fc4b709f5 0x19ca5a0c2770a2e 0x3c41e04b438736 0xfe01f8944968b) (w 0x118a4a2c83b0785 0xf641824b47883e 0x17bc0fd85ac9693 0x2d3608187f29697)) (q (w 0x11e25a7c0e515b1 0x1afa5a8c1fb03fe 0x19725a9c24b049a 0xb645614b558b22) (w 0x16ee2c285ba9587 0x250e17d80f31285 0x15525abc5e70b35 0x4c25acc5450806))) (q (q (w 0x20ea418c3d11062 0xb145174b5b817a 0x6cc2c685f2945f 0x2d7e200894096bb) (w 0x252a5b0c2c50459 0x144c5664b6385e6 0xdf455b4b658f6e 0x155446588c896cf)) (q (w 0x223e44787609197 0x2b325b4c105079d 0x223c39285130da2 0x1b4617984dd0ec2) (w 0xc1a5b5c17f04bd 0x5fc552403d807a 0xb641d74aa588d2 0x2fc05c8a1e96db)))) (q (q (q (w 0x2cee2198b3a96df 0x1aea5b8c0e70249 0x2e444b46bb880e 0x2dd6125825e96e7) (w 0x2dde21a84e50ad1 0x1af606182d90d79 0x2de622183d508bd 0x2de22dac5b50b11)) (q (w 0x100c4fe4b79883e 0x10dc1df49fd85b2 0x1b525bdc2f30732 0x9343824b7d8b56) (w 0x19e633c838296ff 0x49a490c10d1241 0x2e0e0748b818176 0x2e160c082e108f5))) (q (q (w 0x1c4e0d582fb0e25 0x116a5c3c439063d 0x2e261ba8319065e 0x2b1a5c5c6dd0249) (w 0x177c0b04ac78186 0xc7c2f08160971b 0x2e4615a87c6971f 0x13f25c9c40b0aa9)) (q (w 0xc625cac34709c2 0x2e661958b9780be 0x7525cdc37d08a9 0x69c2c34b9d8426) (w 0xfac2aa4b9f8b36 0xad42ab4ba18a8a 0x2e964248ba38a8e 0xa0a5d3c2b30ac1))))))))) (q (q (q (q (q (q (q (q (w 0x7dc4244ba98512 0x2eb62a187609757 0x2ebe27e81f909f1 0x1a8e30c86a3081d) (w 0xb541884bb18872 0x2ed619786a29767 0x2d025dbc40508b5 0x2d06077802b0052)) (q (w 0x17ba155c2ab027d 0x12f45844bb98b5a 0x155419584f89777 0x165438087d1097a) (w 0x2ee40da4bbd8e0e 0x2efe1c98ade9773 0x97a5e0c38115d5 0x3641f24bc383ea))) (q (q (w 0x2f16286848c87cb 0xaea5e3c4dd0ec2 0x161a5e4c5ab0c76 0x6c44a14bcb81e6) (w 0x84c10d848c9287 0x1bf637e8228891b 0xaec31d82c90b55 0x2f3e0ff84fe979b)) (q (w 0x5fc234882303a5 0x204e16c88129047 0x3142c34bd19192 0x12c076812697a7) (w 0x2f5e01981d497ab 0xefc58cc0311631 0x1bfc3e5839312c2 0x6040eb4bd98a6e)))) (q (q (q (w 0xbec1e14181801e 0xeaa5edca490b22 0x1bd24f6c2df13da 0xbe44ed4bdd87de) (w 0xd3441049db95ae 0x161c4ed866c95af 0x276e43287cb0726 0x2db25efc34b15ad)) (q (w 0x1c0440a8be18726 0x12c5eb4be38a6e 0x2f5e52485910786 0x2c744f6850d0ad5) (w 0x1f0c40a86e7063e 0x2c7637f87e50e02 0x1b7c28a89ed0c15 0x19542a584e90c02))) (q (q (w 0x2c742eb8355027a 0x1f9438087c3102a 0x151443b4b1d8dfe 0x27cc1f589e697cb) (w 0xe4c4cc88c905ea 0x1c2445f8701102a 0xc7a4f3c34b0182 0x155a5f3c59113fa)) (q (w 0xbd45f34be98986 0x2fb616f83aa97d7 0x26644f389f317cd 0x1c2445f8701102a) (w 0x266605d80c10696 0x2e724f3c5490de9 0xaa42d749f39366 0x75c10681b697df))))) (q (q (q (q (w 0x108c1924bf183a6 0x2b5c5f34423882e 0x304293878713aa 0xefc07480ed17c6) (w 0x1c0440a839312c2 0x14dc37f87e50f96 0xd2c2278b8e95af 0x2e0c1e189c700b2)) (q (w 0xeb452f89db01d2 0x2b5c3e5870b0b9a 0x2e1437f88650e26 0x20543e1846913da) (w 0x2e0e1c985370e02 0x2e0c05d843713b5 0x11a43898b8513da 0x1c043e188150726))) (q (q (w 0x2b5c29b86ff10ca 0x276e1a586048e27 0xf0c5c1c03303a5 0x2fc25c7c0ed0096) (w 0x16141e185ef023e 0x17f41c98b8f1332 0x30437f87cb0e16 0x9544d24bf38176)) (q (w 0x11cc2ae86f50546 0xfac1fa83ab08ea 0x1c043e888150dfe 0xea423a88b084ab) (w 0xfd629b87010fa2 0x2fbc15080710aad 0x8e430384e90caa 0x1f942a181611362)))) (q (q (q (w 0x4a41fa83ab02f6 0x29245eb86df039e 0xc7c305861b0bc2 0x205438585fd0b9a) (w 0x30437f87cb0fa2 0x5ec12a870113aa 0x14dc5f180bb17e6 0x10cc21c839304ae)) (q (w 0x2b5c38985270f0e 0x83c4f68aee84ab 0x145412781d502f6 0x2a8c0258b8f04f2) (w 0x17f43198999034e 0x1c043e188150e16 0x1ef41c98a6117c6 0x14dc37f87cb01de))) (q (q (w 0x2d445f4425584aa 0x1d4a1fac4371526 0x7a42d7425584aa 0xfbc5f886f5031a) (w 0xbb452585ef0bd2 0x16142c6866f00be 0x3b407480ef1492 0x149e19787cb077e)) (q (w 0x212436a85471561 0x155a2aec4030c0a 0xb6c29345af8a8e 0x95c1d683af05e6) (w 0x1c0440a870b0bfa 0x1bfc3e58393077e 0x2fc2293c9610a6e 0xe4c3db471385e6)))))) (q (q (q (q (q (w 0x6da4ccc6ff0f96 0x2b8c0c681d503ce 0x17a44cc818d97e2 0x17f42c285ef0b1a) (w 0x47c12b85370e16 0x3bc12a85270182 0x79e4b080ed01d2 0xc7a293c9990a6d)) (q (w 0xef452488c3068e 0x113c2a68bb09333 0x195424286f4934b 0x157457782a10546) (w 0x17840b08239046a 0x1e1c21c8543063e 0x2694106844f0726 0x75c0e987d10fca))) (q (q (w 0x276400985fd0036 0xebc52f832f1332 0x95437f8709117e 0xe4c1d6870b0b9a) (w 0x79c29b8701102a 0x17bc21c860a846b 0x6c077823517e2 0xcbc4cc80130bfa)) (q (w 0x1c2c2e68bd5075a 0x1c2445f81e714be 0x1c0440a8393075e 0x17c09342358a6e) (w 0x14dc38585cd046a 0x22fc1d48314846b 0xef408f85370e12 0x26622aec23503ce)))) (q (q (q (w 0x22c44e449a5886e 0x15741d589a50662 0x1c043e888150726 0x79c29b8709117e) (w 0x2e3a2aec2350182 0x17ac5eb859115c6 0x26945cc831e934b 0x1c2c2fe80c10176)) (q (w 0xf0c1a5825704aa 0xe4c37f87cb0aba 0x8d41d481e707d6 0x27b629b8709117e) (w 0x16342f785e90319 0xb4c18f4ab18b0a 0xf0c1a5843715af 0x2ec2ae89a503ce))) (q (q (w 0x1bfc3e582350182 0x95c12a870b0bfa 0x1c0440a89ed0756 0x7520f3c3930a6e) (w 0x49a11ac1d315c6 0xe4c1d783c30616 0x79e0f3875284ab 0x1e1a2aec55304c9)) (q (w 0x27b63bf89a58a46 0xbb44f684031495 0x1bfc3e583bf17c6 0xe4c1d683af065e) (w 0x2b8e29b8701102a 0x26ea5c7c1f71791 0x1dac477827f0a22 0x6c0e9819f0ebe))))) (q (q (q (q (w 0xe4c1d78ae30026 0x2054385859d0bfa 0x14dc37f87e50e02 0x26ee4b080ef01ca) (w 0x26ec571c0c30ebd 0x14bc08d81e7053e 0x2e662448bf09377 0x2ec6410834d1091)) (q (w 0x297c3e5899904a9 0xe4c1d683af065e 0x1c0440a8709117e 0x14dc37f870b0b9a) (w 0x10dc5c349999376 0x150c5df831e970f 0x2b8a5ebc4370872 0x1d7a4ccc99903ce))) (q (q (w 0x122c5f841e783ce 0x21242d683510bde 0x2b8e0e981d7041a 0x99412581f715dd) (w 0x75c10681e711de 0xebc197801b03a6 0x26640608053075a 0x16742fe83931376)) (q (w 0x14dc38088150e16 0x2db24ccc75303cf 0x86c5d849bb8186 0xadc5d8c82112ca) (w 0x86c4874be98806 0x93c303490f869a 0x178c2f8818c97df 0x8d25f9c6050cda)))) (q (q (q (w 0x63211ac6f504de 0x11ac33785e30bea 0x1bd41f78bf2831b 0x2ae55880ab031a) (w 0x19bc2f483ef0469 0xb6c1768896831b 0x8dc26484f8846b 0xb6c17680aa84df)) (q (w 0x1c2c2fe86ff0726 0xc2c018832f0a6e 0x1bfc3e583bf0a4e 0x2ae4b083930a6e) (w 0x8d42c8858d0319 0xbcc185839305b6 0x2ac197803101e2 0x1f2c1df870b0bfa))) (q (q (w 0x25841c985370dfe 0x1c0440a83ad075e 0x2ae5f183930a6e 0x63617c81a51091) (w 0x1272264ca890b35 0x9bc27e45278386 0x3c4d0426f869a 0x3c00b81d69343)) (q (w 0x2ac62a689c89513 0x74c2f982711731 0xd3400780170c36 0x100c410896517b2) (w 0x266455887870816 0x1f9438585fd0156 0x1bfc3e583bf0062 0x17ce4b083930a6e))))))) (q (q (q (q (q (q (w 0x1df423183690631 0x2e662f78bf09563 0x13e22f9c2570be5 0x2c625ecc345069a) (w 0x1f2c1d583bf0032 0x258438086ff102a 0x2ac4cc83930a6e 0x2d6a055c5f304ae)) (q (w 0x266439f45f3818a 0x2d6e055875e9633 0x2f8e0bc81f704c9 0x15b41a68549063d) (w 0x7e40eb4bf38ade 0xefc018883a97eb 0x1bfc4b083930f96 0xb3c1664bf78a6e))) (q (q (w 0x1dfa5fcc283059b 0x934131817f0a46 0x14dc385859d17ee 0x8d4163886897f7) (w 0x21140bf81790fb2 0x1674319824901e2 0xefc01887e50e16 0xcbc4b086ff0f96)) (q (w 0x20541c983ad075e 0x2fec434c5370e02 0x17c43b08bf097f7 0x834265859b0f06) (w 0x144412582b303ee 0x75c0e9877d0efe 0x4c422826304ca 0xff45fd817d05c2)))) (q (q (q (w 0x16742fe83ad075e 0xc438088150e16 0x25841c987cb077e 0x132e29b86ff0fca) (w 0xb4c11a8b1513cd 0x279e05e839305b2 0x5fc23e84f703ad 0x103c1f786f5162a)) (q (w 0x279c1d583190656 0xe4c406812f008e 0x2a6436d86a7016e 0x14bc13482490536) (w 0x1c2c2fe80e50156 0x22fc38087c3102a 0x1f2c1df80310e12 0x14dc37f89610726))) (q (q (w 0x132c2f980ab96b6 0xc44cc8b1916b6 0x14dc37f87cb077e 0xfbe2a689610726) (w 0x14f413281ff098d 0x5f443444cb82fe 0xc2c38944f7908a 0x1c4e16c89828617)) (q (w 0x1f62434c2c713d5 0x1f660bf824902f2 0x260e2c88be70cdd 0x1e1c20182b51761) (w 0x5e45fb824d04c2 0xefc385859d02fa 0xeb41d7832f0f96 0x1f9438088150726))))) (q (q (q (q (w 0x1e1a4f5c5370dfe 0x98c132824b17d2 0x1f94385859d13d6 0xcbc37f87cb077e) (w 0x20541c983ad075e 0xaea4f5c5370e02 0x18ec5f884891042 0x2f8c2cd85ab0be2)) (q (w 0x74c0eb824b041a 0x5f4009826304ca 0x1f94385859d0bfa 0x1bfc3e583bf0062) (w 0x20541c983af12c2 0x27aa58ac5370e02 0x1f2c1df80310be6 0x14dc37f89610726))) (q (q (w 0x1c2c2ce84f693d7 0x2ac3a744f78a6e 0x2d6c1f789eb09ee 0xb242cd40ab9332) (w 0x1125d8c965056e 0x2ec405540458102 0x161c43487d904be 0x92407884f7018a)) (q (w 0xc41f78b5b13d6 0x16743e587e5077e 0x258438586ff0c66 0x2ae4cc83930a6e) (w 0x2fc21f7c9c90ebd 0x74c2cd818d0be2 0x152c150856c831b 0x2b0432082ba93d7)))) (q (q (q (w 0x98417689eb080e 0x5f40bc8bf7049a 0x1f2c1df870b0b3a 0x1c0440a8393075a) (w 0x2f8e29886ff0fca 0x98c1268b1517ed 0x14c4385859d17c6 0x1f2c1df80310be6)) (q (w 0x25841c985310dfe 0xaec0fb81d0962b 0x10145b34be384e2 0x2fcc0d0834d09d2) (w 0x2f8c59688a70ade 0x21a43ec825f1762 0x2a642c386e70c7a 0x92407884f7018a))) (q (q (w 0x18cc4cc8b5b162a 0x1ad4385859d0bfa 0xefc01887e50e12 0xe4c29886ff0f96) (w 0x1812055c0ab12c2 0xcbc207869f05da 0x18f630d867089ef 0x2c5637a82ed05e6)) (q (w 0x2d6e19784f70aa2 0x166a5d8c6710de9 0x19b25f1c2370466 0x1df25f3c40b0806) (w 0xad45ba4be9884a 0xa9c4c681b696eb 0x17d40db498d83d6 0x6de17682f3063e)))))) (q (q (q (q (q (w 0x2fde062817d1089 0x8d203fc21900fd 0x2e0a5fdc2d305ea 0x9c0e94b838056) (w 0x2e0e5c183c3005e 0x2ff618f89e517d9 0x93426585870dad 0xebc13189e505c2)) (q (w 0x2ff2265c17f075a 0x132c54c84370872 0xe4c4f6817f1706 0x1c2c2ce85fd0156) (w 0x1f2c38087c3102a 0x13fa265c5370dfe 0x2af43514bfd8662 0xc7a55ecb9507d6))) (q (q (w 0x1c325cac37117fa 0x2ed41d74bfd8662 0x1c0440a8393075a 0x14dc21984370872) (w 0x152c5774bff8156 0x96c0ea86f50466 0x2e0c027802f02f2 0xc7c5fd8a990786)) (q (w 0x10dc3e5839315a6 0xb4c05e80c50872 0x26c031800a9803 0x1cbc1c380851446) (w 0xc9c1178239064a 0x30041d586a3157a 0x40c10281450282 0x1dac39f8be902d6)))) (q (q (q (w 0x10cc21583930efa 0x2ffc05b8439086e 0x205438585fd1332 0x1c1c2ca86ff0e02) (w 0x1e1c26580ab0a6e 0x2a4412685908137 0xebc29e826305c2 0x2512117c17f075a)) (q (w 0xb8412684cb8696 0xe4c1d78263045e 0x2c6c207422f82fe 0xb641d589e507d6) (w 0x2f454c85870d4e 0x5fc5c1822f018a 0x2ac4cc83930136 0x2054385859d0bfa))) (q (q (w 0x1bfc3e587010f86 0x3c42c0409b8a6e 0x103c27b869f0786 0x3c405744f7865e) (w 0x297c21984f6957b 0x1c0440a83ad075e 0x1c2c2ce8bf70f96 0x14dc1248aa30dfe)) (q (w 0x10e456b44f78726 0x4ea56bca99086e 0x9dc13a81a90aca 0x4ec1de83108277) (w 0xeac1f5840f0656 0x1c0440a863315ae 0x1a9c37f8709117e 0x1c2c05584f71532))))) (q (q (q (q (w 0xe4c29b82491546 0x4ee05584330136 0x13de4f283eb081d 0x13dc1d582df170d) (w 0x2a64353817f0726 0x2c6c5608bec89ef 0x2a642c384f70862 0x4ec0bf8845017a)) (q (w 0x26c1248bf71546 0x1c2c2ce80ab0726 0x14dc38087c3102a 0x93411a89448137) (w 0x2504248413b8726 0x19b4424866b034a 0x12440e68316846b 0x22fc37f88650cde))) (q (q (w 0x10e411a44f78e12 0xad42a88b5b0dea 0x4ec131826102f2 0xeb4205840710ca) (w 0x1f2c40a83af14be 0x1c2c2ce87010dfe 0xe0a09dc3930a6e 0xc5c0ea82330462)) (q (w 0xbd4027867b0346 0x10e4118c60b1092 0xe0e5c181790496 0xf0c1a38027062d) (w 0x98415a8b5b0462 0x4ec5c181790706 0x102c2038709117e 0x20541d78a5f075a)))) (q (q (q (w 0x167438086ff0f96 0xe4c29b870b0bfa 0x8340c68ae28277 0x75c28a824b056e) (w 0x4c131826503a6 0x102c09d800102fa 0x17f41d683af14be 0x1bfc432870b0b3a)) (q (w 0xe4c29b8701102a 0x20ec18583c28277 0x96c5c185850bde 0x63605e80c50726) (w 0x2e0c2c384cb17cd 0x8c605e80c50726 0x17f412d818d0756 0x205437f87cb0e16))) (q (q (w 0x4ec1c985370e02 0xc2e54c8bd6831b 0xe0e09d85370e02 0x1f2c5c1825d12bd) (w 0xea41c1870b0bfa 0x4ec1c985370dfe 0xe0e4cc80ab0136 0x16fc1a580f50785)) (q (w 0xe4c54c8007063e 0x24da07ac0bd018a 0x19ac26281ab05f6 0x1b642a186f50aae) (w 0x1c043e88be70c36 0xe4c29b86ff10ca 0x3d421c840b07d6 0x102c118817904ba)))))))) (q (q (q (q (q (q (q (w 0x6341c183ab07d6 0x17f405589990276 0x26c37f87cb0e16 0xe4c29b8701102a) (w 0x8bc11888c88277 0xe4c09d817f1706 0x16742fe80ab1332 0x1c043e188150e16)) (q (w 0x26c29b86ff0f96 0xd442c884f68277 0xf0c11a80f1068e 0xad42a88b5b0dea) (w 0x984203840b02f2 0xeb41d7884514be 0x1c0440a88650f96 0x1bfc385859d17ee))) (q (q (w 0xe4c29b82491546 0x8be0d48490831b 0x26c055830b0319 0x14dc1248aa30e02) (w 0x229a0c6c13b0726 0x181c0d088ad041e 0x2f415a82b70b1a 0x6340bf884504be)) (q (w 0x4ec1248bf71546 0x18cc2fe859d0136 0x26e1c985370e16 0x2ec209dcac90e89) (w 0x1dd20c6c56309ba 0xfba118c7710aee 0x3c438a42358136 0xe0e0d385908617)))) (q (q (q (w 0x1bd2265c32b0621 0x28441d44f7849e 0x3cc17a83c28aa3 0x19ee2c88bd68ac7) (w 0x13da38ac0fb0015 0x11c4bc44f78a8e 0xa2c081816b025e 0x1dd63b5873f0efa)) (q (w 0x1dfa41dcb4f025d 0x26c3af89458a56 0x24b409749798392 0x31c05286f4925b) (w 0x2f5c45885b708de 0x1f441d582e10a86 0x14c438086ff102a 0x79c04d80ab0726))) (q (q (w 0x2b264b489790392 0x1fe24c0c23d1301 0x74456bc2170426 0x1744c085431362) (w 0x254c261807117e2 0x26062a187e50196 0x2b8e0ea830d09fd 0x2b8c0e784f50631)) (q (w 0xa844c6856b09d2 0x11f40bd82b903d6 0x1bd423489810aa6 0x1405080a50786) (w 0x1b942a187e50f96 0x11a45f840a58c36 0x40078017170a 0x190430b80a5018e))))) (q (q (q (q (w 0x10e45eb85f50b6e 0x102c05583eb0726 0x1f0c38585fd0dfe 0x1c2445f87010fa2) (w 0x25e429b87070b2a 0xea40e481e70136 0x153c4c440a59592 0x20540528b6c839f)) (q (w 0x25e41c985370e02 0x2a4c0bd8372814b 0xc2c1e1834b05b2 0x1c2c319839301e2) (w 0x1f2c38089d50f86 0x25e405285330dfe 0xae60e480ab07d6 0x2ac1c98b830cf5))) (q (q (w 0x1f2c380870b0bfa 0xae40e485330dfe 0xdce4bc82e11592 0x724380867b0155) (w 0x14cc1708ac90572 0xd2c1fa44f592f2 0x69c1e1851104f2 0x11cc27a80f31546)) (q (w 0x1c2c319839306e6 0x1c044ea87d10f86 0x29429986ff0f96 0xdce0e480ab12f2) (w 0x27541c98a931639 0x25e405285330e02 0x2560af809489eb 0x16de30389bf0bbe)))) (q (q (q (w 0x184c2ec80950479 0x17fc05485d30b9e 0xd4c1e182710b6e 0x68427a834b068e) (w 0x3c00a81811342 0x154c28a846915c2 0x2e0c2a784c3096e 0x79c04d847d08f6)) (q (w 0x1f0c38585a90bfa 0xfac20386ff0f96 0x2b2415c81c90156 0x20541c98373075e) (w 0x25e405285330e02 0xf0c4ed85b0802b 0x5400b8ae5018e 0xfac15c8373075e))) (q (q (w 0x26c05583931592 0x275440a81c903ce 0x14cc37f87cb0e02 0x2bba00ac979014a) (w 0x72411a40958592 0x30c4304015802a 0x2961248aa28137 0x1ff456c40a99532)) (q (w 0x12602483168157 0x12ac0c984cd08fd 0x67c0cc81e08303 0x1d74061873c83cf) (w 0x2a61c980a8846b 0x97a0d9c9d10365 0xa2458c42b98a22 0x121c0da43538516)))))) (q (q (q (q (q (w 0x1d14061876486e7 0x16de15c855889eb 0x1da22e7c46908f5 0x1d1a2ffc74b0186) (w 0x24b2309c7670186 0x1f2c45f83c301ca 0x11f233dc6ff0e12 0x1dfc0bb8747896e)) (q (w 0xa5614a819704ce 0x20b23aec52b116d 0xaac55e4765820e 0xebc00d85870616) (w 0x29412480a904c6 0x167431987090726 0x175c38088150e16 0x175e07782548557))) (q (q (w 0x52c03a814303e5 0x1e023b3c2bf029a 0x22dc1798769953e 0xdcc37a47fd85d6) (w 0x1d7c1a9876a86e7 0x20b6077896086a7 0x17ca1f2c16307c9 0x24b61df88618062)) (q (w 0x1c0440a875d0755 0x50410249798726 0x260610981b4840b 0xc524c4cadd0616) (w 0x543a9498d85b6 0x29241a2831e93b7 0x30422c897f15e6 0x258439f8433023a)))) (q (q (q (w 0x221438486b50866 0xe4c29886ff0f96 0xb6c525873e957b 0x1bfc3e584331626) (w 0xeb41ff83af065e 0x1c0440a8393157a 0x3c45fd4abd8a62 0x2b765248bd69593)) (q (w 0x43415e87b90015 0x1e040128a8712ba 0x2ec0608bdb0b22 0xe4c39f876b17ae) (w 0x1bfc3e5870113b6 0x158c2c84ae38a62 0x2512572c0bb0182 0xcc28a827907ea))) (q (q (w 0x2ec06085911546 0x2f5c39f80ef14c2 0x18cc21c839315c6 0x2efc3e887c30e16) (w 0x1bfc3e585430e02 0x44c4b943f58a62 0x50c0a081f30016 0x99c3dc814b031e)) (q (w 0x1e041298bda8f73 0x25740e784c315de 0xacc15e85570416 0x14ac3bf82e10f72) (w 0xff43e585430726 0x6ec089828484a7 0x94c06980e10016 0x1cfc2eb81670ed6))))) (q (q (q (q (w 0xebc1d68bd70efa 0x2af44ed839307ea 0x1f4440a870b0b9a 0x1f2c2a18701177e) (w 0x34e3af85310dfe 0x20bc070cae50bad 0x1c2c2e680150726 0x2f5c37f87cb102a)) (q (w 0x1cea129c5310e02 0xd4c5eb825301c2 0x173440a87cb01a6 0x14c438587010dfe) (w 0x34e3af89c90726 0x9dc2b282c906e5 0x120c33840e184ea 0x16bc15481cf0dea))) (q (q (w 0x150c3f2856913d6 0x1f944878568839f 0x2b241c987cb077e 0x15a41a6861b039e) (w 0x1f2c3f283af077e 0x102c20188150fa2 0x25a44b087010dfe 0xe4c2a189650a62)) (q (w 0xb140728ba8839f 0x1dac4e4896512c2 0x34c4ed873f105a 0x19c427b40d38ebe) (w 0x14ac45b877484a7 0x40c543878101b2 0x1c2445f811b0ed6 0x238424c42a98a62)))) (q (q (q (w 0x15ac253814309b6 0x11a454987810296 0x11ec1fe87830986 0x22dc464829508fa) (w 0x65c0bb818f0efe 0x94a0a5c54304ce 0x12fc0238aef1076 0x15ec3c18ab1096e)) (q (w 0x10cc3be816b0856 0x10dc30d87cb0a9a 0x40409741978872 0x3ec102425380ce) (w 0x1d740dc8196840b 0x2c036883b0f02 0xff41058253040a 0xacc4af8557057a))) (q (q (w 0x10ac29783930296 0x1df40b58439086e 0x2efc3e887c3102a 0x1f943e585430e02) (w 0x14c438488bf0dfe 0x272406c84330552 0x34c00a85c113b6 0x3941f2414b8ebe)) (q (w 0x14bc1da83a112c2 0x52c06989db02d6 0x1cbc1c084e8832f 0xbcc10d86e50632) (w 0x208430d804700de 0xea409783bf1626 0x1f2c3f288bf0806 0x1c244bc80e5177e))))))) (q (q (q (q (q (q (w 0x14c44b087010dfe 0xe4c2a18965039e 0x34c00a85c10296 0x34e4e4819713b6) (w 0x1c0440a875d075d 0x34c05b83930a62 0x85c0da40d38ebe 0xebc00783148297)) (q (w 0x1094102419785b6 0xb6c59041b982d6 0x2ec0608590839f 0x94e271856a8177) (w 0xbd41e180270629 0x1c2445f86ff0f96 0x1c0440a8196852b 0x2c520cbc709117e))) (q (q (w 0xaa61c985430806 0x2be21a9c66f1575 0x4ba1b9ca9f127e 0xcac18c80470206) (w 0xebc05b80f502c6 0xa5440a87cb117e 0x14c438086ff0e12 0xa3c21b80d30726)) (q (w 0x30c39f43e58236 0x14c43808815075e 0x4ea1fac0d30726 0xe8406184f502ce) (w 0xf943b5413b84ae 0xf961c98a6307ea 0xfd605b8163025d 0x4ea2d7c1fd04bd)))) (q (q (q (w 0x4ee061874b0aee 0x17062bb838508c5 0xc64023881b025d 0x2dc14a80f50656) (w 0x1f2c45f83af0756 0x1c0437f8709102a 0x1d6429b810302d6 0xf944cc8b190ea2)) (q (w 0x10cc06980150726 0x23540f94295886e 0x24d40c083e5859a 0xb143b245d7844a) (w 0x3343c0800b045a 0xd7433d8af90cc6 0x15ec3fe846306d2 0x1f942eb8783126a))) (q (q (w 0x14c438086ff102a 0xb4429783930a9a 0x40c11283a907fa 0x1e1a1aec28f02d6) (w 0xd7435145d78aee 0x10e421b832f0866 0x6ba1aec42b052a 0x219445881af88de)) (q (w 0x1bfc37a87d1177e 0x96415b82b50e02 0x150c4af853112d2 0x2a237c0d30726) (w 0x552331c16b040a 0x2c0c08141059a 0xb44331842512fa 0x6060b589c30206))))) (q (q (q (q (w 0x6043d981b90015 0x606036816b1386 0x274439983730e69 0x6042788ad30702) (w 0x2fec02383c3062e 0x1f2c43288bf14e2 0x2dc05e83f51532 0x14c44b486ff0e12)) (q (w 0x89408d80d30726 0xb6c147816b0206 0xb4c18f82d905a6 0xa541ae846f0856) (w 0x10cc3be84370872 0x10e421b8bb48303 0x93415441b98866 0x1daa154c2d917f6))) (q (q (w 0x6bc37a41818302 0x22c454e8259056a 0x1cfa0d7c95f12d2 0xb6c15483c315ba) (w 0x1f2c2a18bbf086e 0x138c27d42598726 0x1c0412c86fe86bb 0x34c14a81810a62)) (q (w 0xa5421c8437035e 0x21942a18bbf0fa2 0x34c29887010dfe 0x6e414a41af8726) (w 0x9c44641b9835e 0x2fec1f383c308be 0x14bc1c983b50742 0x2f414a843701ea)))) (q (q (q (w 0x1c2445f86ff0f96 0x1d3c21281670a62 0xe4c04d874512d2 0x10cc0c081b9035e) (w 0x1d2207ac0d30856 0x13e426d84dd15f2 0xb7c19483310c26 0x1654212813b01ea)) (q (w 0xed429889690e0e 0xa5421582570a5e 0x26c3a784330e8a 0x6041c980d30372) (w 0x543a9876b035e 0x3142c38be681eb 0x4ee1d783ab017a 0x60605e80c50b11))) (q (q (w 0xebc1df80c310c1 0x1c0437f88150f96 0x34c1c9853112c2 0x1da449a41af81ea) (w 0xefc17583a905e6 0x1bfc40a87cb0726 0x6bc07a85310e02 0x17c433641af8ed6)) (q (w 0x1bfc3e5892c8373 0x26c07a853112c2 0x6bc1c98835075a 0x100c154409b81a6) (w 0x20542a18bbf0276 0x3d63e583931626 0x26e00a809b0ea5 0x2ae209dc1fb0315)))))) (q (q (q (q (w 0x2a44339866f1622 0x84c2b282c70b5a 0x9dc13a85ef0bea 0xe4c1de82f301c2) (w 0xc7a070c4390492 0x3c42c881cf0996 0x5407083c3032e 0x18cc3808393014a)) (q (w 0x22fc37f87cb0e16 0x34c04d85310e12 0x11f2070c439086e 0x166c33784bb030a) (w 0xb24163867309d2 0x1a8c5f985491082 0x65e37387c30492 0x52e453814b0add))) (q (q (w 0x166c04b81f71785 0x52c16482c700fe 0xcac19a831900c2 0x168c2f7815f032e) (w 0x16042c285a70bba 0xebc06280a90b0e 0x16a42ce8249002a 0x18cc38488bf0fca)) (q (w 0x3d41798b130e16 0x1f2c45c8701102a 0xe4c29880a50dfe 0x26c069896101e2) (w 0x73c2c88352802b 0xbcc00a82db05b2 0xe4c05282491626 0x1bfc3e588b90e02)))) (q (q (w 0x34c4b080f10a62 0xaac33640158136 0x54560840507fe 0x1f2c41683931626) (w 0x26c06985310dfe 0x10e40e7401581c2 0x2941d58061886e 0xe4c00a83ad017a)) (w 0x26c2988701102a 0x7f81a6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(10,66526695317589),(14,7969822190145161576581),(22,8412530502476195242009),(26,124824173590529663033212935),(28,127558852092039),(30,126457663250575),(31,7969822193993922060423),(34,7305658333200229924999),(36,1477224662940393479),(48,3505273233906270879750),(56,1022576255403432186992226877477),(63,66526829535317),(69,131401304367238),(74,28715198291624478550450220),(77,66526292647990),(81,4612122918174616887351),(82,13909236889828251312135),(83,1751951388109856789),(85,1535784103621312534),(87,129660319644891343849947155),(88,7969822190145161552008),(90,968373436022988947),(93,1842018978516606982),(101,114861087508179586625601596),(105,66526292647988),(111,65289853400915678338285701),(157,10773348932546904498180),(169,8302034716959037333646),(192,25691813727839492241530886),(198,1022660578126969299812276125746),(205,101167217877125),(217,886453927976544622506294968343),(219,222855504012169952133688647686),(220,162184005533772),(231,3320796782121629925382),(243,70126146975189500404211751),(246,220455974060076),(257,633901471333153050184327495884),(258,8191345248616261517459),(266,1396146124410445839),(270,128452426897000134244352014),(271,1121523314164293729),(274,8191183131675536392342),(276,767606847874518221259964350482),(278,1720443784716410942),(279,13208364209364596613161),(280,9482765964655509372982),(282,6715425574331791884309),(297,1720442135448633391),(298,846853755896435892686703214612),(310,11363649242107861958661),(311,61151870910245144948497009169442332713),(331,37782916814591228576940092),(342,130870721258093759498174490),(343,999917878961578119),(348,1387176309222187044),(350,12685058222),(351,16980091054),(352,15385147560759206117436),(353,13134536697924198768681),(358,12819292332),(372,125357547167876),(389,1396163717401862163),(399,224306412503116),(413,633901471333153050184327233708),(423,8377581055865370199753447348756550),(426,224854020571180),(427,128452427041132916653998094),(429,9445746396616225054880),(430,1657386792527462447),(431,118761685901462),(434,508966136084504593),(435,1085494518219399313),(440,1837530776884428881),(441,8855477612800871088297),(449,15089684372816524361732),(455,8892253978219376681096),(463,14351972260597132320786),(484,14966907031),(498,8191178623127905370262),(503,1015860),(506,828746454143139861),(508,3394583760616229994504),(509,123709958086810),(529,15101305038),(565,213861857525859),(568,1477234009393643528),(582,1612345298024652847),(585,3800484190580992409622),(586,136901949841561),(592,1121523316177813670),(600,74962256325247207124304038),(612,30829748465705265861550086),(613,1477231810236170308),(634,8264952076524132671509),(635,15237573608719084118071),(641,9445818464107210014801),(644,4612194980714644938793),(652,1927607717301207090),(659,1044962120432017543),(669,544961945942671368),(670,107605761626495690282967060),(671,14020088513050473963612),(680,1992356458997481521156),(685,1711436585126035516),(686,93091900287288364071419924),(687,15385147558008279416877),(689,1540278906819895303),(698,141304224751712),(704,213856219611140),(705,2039932),(706,216055242866692),(707,218254266122244),(708,2140029502323630850052),(709,124824616366432827151122451),(710,222652312633348),(711,3318039),(712,224851335888900),(713,1603340847750471748),(714,3481969),(715,1333091880732508185),(716,1477242806694625348),(717,217707194990636),(718,3547445),(719,126033542186047456325828627),(720,1860016886029533206),(722,14094897806459651350560),(725,213858904293420),(726,216057927548972),(727,11363685274753373192237),(729,3252501),(730,63145550647117941295935112918241165316),(731,114859316620739711664037924),(732,3186967),(733,3172948079714691497988),(734,3252503),(736,76473450434700800018735264),(737,3350807),(741,3514649),(742,3547417),(743,1603338098971279396),(746,3318043),(747,141303419248764),(751,3318049),(752,3350817),(754,3219749),(755,3252517),(757,3350821),(758,3186983),(760,3252519),(761,25691666153874806527926278),(765,3481897),(766,3547433),(767,8855247886883912065045),(768,126035017979635242799349786),(769,37783433354950489835978772),(770,213861052039244),(771,222105241501740),(772,544968543817842708),(773,216060075294796),(779,3350833),(780,220458121805900),(781,222657145061452),(783,2531609),(784,15237506057473788264470),(787,114860497212369227316109332),(788,990895282853150867),(790,549495783079452719),(793,3547447),(794,227056735150159),(795,14647120165776485146642),(796,14757823148216879308818),(798,3763586205431351590988),(800,3350845),(803,3350847),(804,15385039458423552778281),(805,3187015),(807,3252549),(808,3318085),(810,210014103388219),(812,3252551),(813,3318087),(818,3481929),(819,66525822763016),(820,10920936384940078211079),(821,218259904036963),(822,217709342736460),(823,224307217989731),(824,222108194734179),(825,1878068121400131634),(826,1896082519909613618),(827,3318109),(828,33853465129440271045066768),(830,3318111),(831,762589200042650530363560067078),(832,1044962120432017577),(834,4612194984565821653040),(835,3579082729299831734292),(837,1603349094557589572),(839,999917878961954969),(841,1477242804882317329),(843,3514711),(845,544968543952085012),(846,107599010086635118155767844),(849,4575224926977527496780),(850,1787976885586771972),(853,14648255077280829849604),(854,544997684566949905),(855,1855536379099578448),(857,192970331111500),(858,3514721),(859,3136320334185749331972),(860,1477242806694608904),(861,55617265986644105547751509),(862,15385039467769401614361),(863,31131979875570177766735876),(865,13909331475868269846596),(866,3449189),(867,3481957),(870,309519165776170312837313724457),(872,549501283859152983),(873,544996034964373574),(878,1787959290313760772),(881,210013231210558),(886,13577312605488041033805),(887,1477236208819634246),(888,10957829906074121445417),(890,1860053722890649650),(891,16980336855),(892,118207835963539),(893,14429888659),(894,6287759921559154487898967522721796),(897,1715933587817988144),(898,3173083187703512612868),(902,37480722248671019093557292),(903,123622995615113317506555912),(905,633901769136772302178475221033),(906,84122774061188),(911,7674638264415596716168),(912,1396149973036507155),(918,92368640614409),(931,13134644792563807584292),(944,1720442135448969310),(945,4612194985664729186352),(947,9335043388883304874129),(948,1031433178601300070),(966,3137895),(987,1540287703718486098),(989,210015110283326),(990,1540282755446382614),(991,37783101282034714451288105),(992,210013029818430),(993,3416421),(994,34156213174253781957345348),(995,11363577188362718978073),(996,11363577188362450542617),(997,3383639),(998,3383607),(999,18740379584583234373206036),(1000,3416445),(1001,1589839396126556220),(1002,37783433354953239219109968),(1003,4612172460519766794272),(1004,6287690594801260494776427457069060),(1005,2810137),(1006,15101321420),(1007,15237433991081979469849),(1008,1396149973036736534),(1009,1531274456680013844),(1010,3383679),(1011,3137917),(1012,10268893316),(1013,4612194984565821636688),(1014,136901614051368),(1015,101715094208552),(1016,141303955292256),(1017,8302007711854148894856),(1018,1612345298226176038),(1019,1612349146651205702),(1020,68727597809726),(1021,544997683829129248),(1023,3800484193329906098217),(1024,15790975944126590918748),(1025,1607853794636169276),(1026,3137889),(1027,36876406926330942429200416),(1028,1544781406935744532),(1029,3121461),(1030,10805780576),(1031,7969822186296669438048),(1032,1544795152240623686),(1033,1603336998386032676),(1034,3416405),(1035,2892117),(1036,128101158518824),(1038,101708449775640),(1039,101712878960664),(1040,210015110414430),(1041,8783169812913612761501533166968870),(1042,3449173),(1043,25692699239112873404039188),(1044,15101255833),(1045,14094852763866106617878),(1047,101716972601368),(1048,569517707998561897618575900820),(1049,2531449),(1051,210015110414398),(1052,4612194981816908087334),(1054,544965795038658580),(1055,544965795038437381),(1056,210014103625815),(1057,886454532439467932373360123940),(1058,1387138925356941332),(1059,37783433377473435774976036),(1060,3320765255823988736044),(1061,1603336997244919844),(1062,972861642084778119),(1063,1720437186975481918),(1064,14832804046),(1065,3416373),(1066,25692699239116721896177684),(1067,1535786853340037188),(1068,30528992889958886600376340),(1069,10402971780),(1070,3514709),(1071,1153060607593250925),(1073,1013428677844189334),(1074,3383655),(1075,2941285),(1076,210013029621815),(1077,210013029646387),(1078,84122639843460),(1079,544961945942654984),(1080,1013428677844263110),(1081,77380587593332631719485609),(1082,100615582834820),(1083,563017031751532604),(1084,1391681012522254396),(1085,117108257235078),(1086,10268876934),(1087,208915598770236),(1088,8191322747111268884622),(1089,7969822195093433688197),(1090,1540284404713799750),(1091,13909259409475521249300),(1092,1387154318989631508),(1093,33854018585810625662386222),(1094,180333933281288),(1095,36876406926329292692013126),(1096,3449161),(1097,3579091739247529984008),(1098,3579091727149680435208),(1099,3320765255821304053764),(1100,3984951637364395507720),(1101,1387141674270367780),(1102,940942028867029695485570416676),(1103,1013430327178879174),(1104,1531277205727518788),(1105,14899970267),(1106,108210298300736012535848998),(1107,1396149973036736550),(1108,1724931989905834064),(1109,26297162157928486757777430),(1110,10920927384338698674214),(1111,972895730301067411),(1112,208915598770268),(1113,1531278304836354068),(1114,13134568224770857803817),(1115,15301517381),(1116,1540282755446382662),(1117,1585329197751697440),(1118,833265998501306502),(1119,3514697),(1120,2039892),(1121,1477224662940590105),(1122,1531279404817883156),(1123,2039860),(1124,1531279404817883218),(1125,37783433354955438108090450),(1126,102767107202246806826565652),(1127,2039908),(1128,136901614297140),(1129,1477236208819552264),(1131,1477219165248233497),(1132,201764276387884),(1133,1026920776303419446),(1134,14020088513049064480837),(1135,1531305793096949828),(1136,1040433780048076967),(1137,210019539697774),(1138,1477242806694625288),(1139,12101573072442370629657),(1140,13135613059885548470292),(1141,11363577185613537116185),(1142,66525822763076),(1143,11363577184513824161817),(1144,1481701871268839432),(1145,8707709976289488437393),(1146,1481731012152557588),(1147,8117414157133011886213),(1148,1535741218305245192),(1149,12544222866021097775172),(1150,2810165),(1151,1337586683192983560),(1152,1265559329550417942),(1153,1540284404713824326),(1154,29319845718424221567590425),(1155,103370500236976676494098519),(1156,15975263202941212065817),(1157,10330424401798990340103),(1158,1765445692438265902),(1160,1265540635704983572),(1161,1396146124611698710),(1162,103374594950228148538884118),(1163,1261030437799796758),(1164,10330415389651463372805),(1165,10920927384338228887560),(1166,10920927384338228887577),(1167,10067542163),(1168,14295687315),(1169,127005875298344),(1170,127004800630824),(1171,136901614051380),(1172,855771900198150286),(1173,14020088513050473570349),(1175,33854018585804027250196524),(1176,14021128846212858519629),(1177,3468402264857574031380),(1178,1531349223336460308),(1179,1612350795918393382),(1180,4169428079254236872726),(1181,109413756493959),(1182,846777897162416149),(1183,131957435981998),(1184,4095641104608263618604),(1185,13209409044479287418887),(1187,31133234447846164322787348),(1188,1607847196761096240),(1189,1612350795918647366),(1190,1657386792527913008),(1191,9445746394417134698656),(1192,77380144799408473029337248),(1193,14020088513050473963580),(1194,13134568224771730079753),(1195,9187564043226247266488),(1196,127558852329543),(1197,127558851551271),(1199,68727597662268),(1201,544992186069606422),(1202,68727597678654),(1203,1013431976379195542),(1205,1080990368634101844),(1206,1477242804748034056),(1207,1477224662806372369),(1208,8191210148874247389329),(1210,1612349146651205670),(1211,3375225),(1213,7969822202790015082644),(1214,1135032458745126981),(1215,1585320401255964704),(1216,10847144917140509089798),(1217,56494725374629073121765646704029253636),(1218,126035018155287723565793317),(1219,1396161518378606614),(1220,767611684168205080125381959686),(1221,841824919265759784256474759172),(1222,1477227411719389189),(1223,4575220423377497473100),(1224,1318928),(1225,1333091880732491801),(1226,111225344823614089892069413),(1227,1720545485649223727),(1229,11437229051169969717255),(1230,12987016787981436035104),(1231,119997324825803115358003204),(1232,1333088032240345093),(1233,1711436585461653564),(1234,1876092),(1235,274751466596843564),(1236,15302434957),(1237,1711436584052031547),(1238,229256563884124),(1239,1711436585461653596),(1240,210014908588079),(1241,210013029539887),(1242,1477234008655077393),(1243,37480832969667857997201452),(1244,33853944789827131569438764),(1245,12544240880419607060505),(1246,167679415926828),(1247,4132331908230449299472),(1248,13134568224769045602309),(1250,1391629878721429524),(1251,544953148775776276),(1253,167681563672652),(1254,66525151657992),(1255,11437229051170506792998),(1256,1612345298024325127),(1257,1612345298225864751),(1258,1878069770868924493),(1259,2662705),(1260,10330559509787811454981),(1262,544953148775759880),(1263,544953148775776264),(1264,1603340847884836932),(1265,37480832969669508069965868),(1266,1603336998922854436),(1267,8376850593567268956504898649890822),(1268,115464148451927597030752302),(1269,210013029638203),(1270,1015908),(1271,66525822746632),(1272,1612345298225651719),(1273,115463336669061724982550536),(1274,14610325770565971460142),(1275,33853944789827131569438781),(1276,76473450268042321884119180),(1277,1071984270166646959),(1278,1531292599561445461),(1279,15237433991081509568534),(1280,999917878961684551),(1281,180333127974920),(1282,107606942186586264648056868),(1283,222657614962764),(1284,217709812637772),(1285,14967038156),(1286,13577366650332836921392),(1287,122060220317767),(1288,122060219670551),(1289,8560329690579020873862),(1290,911232080909486138256526188585),(1291,4612181467719021535264),(1292,8117490733720645304465),(1293,12987985061900917964832),(1294,1603350193599430733),(1295,51509674068472335329081600336944316420),(1296,1612345298024800335),(1297,936845489315389576),(1298,92918531629193),(1299,12544240884268098854917),(1300,123709890928846),(1301,544988887400448032),(1302,1585320401456799761),(1303,828762947890700311),(1304,1724945734069534770),(1305,65288783476248604302254213),(1306,7969961814377993674887),(1307,1035946675980648582),(1308,1612350795918622799),(1309,7969822190145161560199),(1310,1121527164670107745),(1311,31133566520768538924982354),(1312,6789122479188201316485),(1313,100615448576132),(1314,1720437186371412047),(1315,37480832969667857997201445),(1316,1842020078028251140),(1317,846779399948766841137961050116),(1318,161084493905996),(1319,3800484189481279455252),(1320,1477242804748099601),(1321,226504764604424),(1322,197370525368382),(1323,32644723813297375276466196),(1324,972895730301067399),(1325,107606942218116409841975316),(1326,1603340847884836900),(1327,1531276106215890964),(1328,12617964804669589348377),(1329,544986138151632964),(1330,544965794837348374),(1331,544969643463712806),(1332,1387141674270367764),(1333,1878069770667573298),(1334,233650919079944),(1335,2924853),(1336,6789163011584847675537),(1337,15385134050509878386741),(1338,8302034751044568457297),(1339,122060287959175),(1340,9445746397715736666272),(1341,1153045214564942040),(1342,1261025489527685137),(1343,563016481458937918),(1344,9445746396616225063065),(1345,8302007711854148894868),(1346,8458606640825314068308624958464037),(1347,1040432681274646678),(1348,1333091880732368901),(1349,1540287703248216083),(1350,84122639941766),(1351,30528992813381748808515604),(1352,1837528577726980174),(1353,3320765255824324354092),(1354,2072628),(1355,114860054490519156277485638),(1356,1842018980395655174),(1357,517280375533267470266346813816649917022214),(1358,14020088513049064284205),(1360,421966752096624259329823143097241952206852),(1362,107599010140683813456879657),(1363,1603336999258464292),(1364,1477240606530576454),(1365,27204004159657838140555282),(1366,1860047126156558374),(1367,1720443784515035223),(1369,8560329699376254730374),(1370,4464566959640202780692),(1371,1585320401323090000),(1375,8117540287062320873620),(1376,1837521980522930254),(1377,13134545706773861802025),(1378,14429642806),(1379,4464494909193460293657),(1381,1396149423549374502),(1382,1612349146651181143),(1383,1612349146651205719),(1384,10330568524683177787400),(1385,8376914970983816732096466161647620),(1386,544989986912116756),(1387,68727597293607),(1388,1540287703248683030),(1389,1603343596529541197),(1391,15385147574503101579341),(1392,1918569481602930360324),(1395,9445818456959444689056),(1396,1585320401255948368),(1397,1657386790648406055),(1398,7464233777429770628539699872514124),(1399,3505273228957730586668),(1400,123709689569425),(1401,1585320401457225760),(1402,29319771904421380357472300),(1403,30829305680793252013326340),(1404,1071983720276615337),(1405,30224768984008543076139012),(1406,1657386792662081584),(1407,11363649242107862130708),(1408,11363649243207575085076),(1409,309517956776577237110430744620),(1410,8560118009301034123397),(1411,824258249356419222),(1412,3542193746401240399948),(1413,3542193743102302847003),(1414,6247229764068414440926157362839558),(1415,1697924137312157775),(1419,1044962121572753543),(1423,1121500773102198934),(1425,11437373172956055117849),(1426,563016480385065022),(1427,10920927384338698674184),(1428,93695846661243316166123570),(1429,7969822190145161576595),(1430,11437445230550093045801),(1431,10330559516384411435016),(1432,10330856771553883004936),(1433,309519165997544756920166334510),(1434,14905532195049400811564),(1435,1391638675888308249),(1436,15237433991081509568537),(1437,12618009843414642122777),(1438,10920688686960707051537),(1439,13577366650333441073200),(1440,103374594950219900188172295),(1441,15385134050510213890067),(1442,12617996332616565317651),(1443,9445746397715535364256),(1444,9187491977934352736390),(1445,1328595429071634469),(1446,8302007711856162185352),(1448,1603336999258267693),(1449,31131795439656287464644612),(1450,179771359150084),(1451,161082346160172),(1452,1711436585126027349),(1454,7261357683376656168054850616082436),(1455,309518561313305554164793163820),(1456,1720480069405515879),(1457,1612350795918647383),(1458,13209409048328652177495),(1459,1585329197751697495),(1460,122060287959193),(1461,11363649245956354228265),(1462,1531279404348096532),(1463,51509674068472335439780080278497861653),(1464,10330424396850718212115),(1465,222852783928994738480156295172),(1466,1387177408666705956),(1467,1720442134777831503),(1468,1013428127954239648),(1469,188023401308247),(1470,200664764760108),(1471,25993897608793307228454916),(1472,10330559500991047294984),(1473,103374078441400680801665031),(1474,13134536697925339521029),(1476,12987985061900783452168),(1477,119996218021148796307800068),(1478,222657547345936),(1479,558479892791304238),(1480,11363757346091709145113),(1481,14020088513050138288205),(1482,1010270297401675909507230244912),(1483,1477224662806372377),(1484,970634455073768626038872539142),(1485,1585329197751713884),(1486,10920756244804012417032),(1487,143617668984422448746939432964),(1488,1711436585126060123),(1489,1711436585125765173),(1490,7707625167041774001019491640000556),(1491,1153060608667254845),(1492,855784546662424726),(1493,27203708975711765798461486),(1494,1720443784716410974),(1495,1657386792661942317),(1497,1477236208484065350),(1499,12986944723789992796192),(1500,30829748429675369062522886),(1501,309519165997571786765207502926),(1502,13909408048608216727629),(1503,15385147574503235821645),(1504,1657386788433747985),(1506,1612356293946564646),(1507,14094924823110016024614),(1508,558479892791279660),(1509,14647106637931078631428),(1510,4575076290595490553900),(1511,13577312588992682000429),(1512,13135613059886018633764),(1513,14647097629632178044934),(1514,10330568516986596392967),(1516,1657386792527716423),(1517,1012738319093439253095324467204),(1518,15237452008780970213426),(1519,210015110160455),(1520,1531279404482338836),(1521,1783487578738401321),(1522,563016480049553468),(1523,1783494178157273166),(1525,56494725372149566265736042270263754756),(1527,1819484489450373164),(1528,732949363068065805943653335046),(1529,15054263590886797008958),(1530,10920963408737201324040),(1532,101167352086678),(1534,37480722248671019093499948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695955,get4 s2695955 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695955 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeb403f89e71171 0x29412480150756 0x1f2c38088150726 0x26c06985310dfe) (w 0x1fe0818a82802b 0x127204bc10d0015 0x4ca04dc4a91566 0x24fa052c17107c6)) (q (w 0x7fc4d340a98456 0x1242070c21b01a7 0x3d626e822d0f1a 0x14840a5c0150f09) (w 0x105c192415f8ebe 0xe4c05588c8832f 0x6be34b82548157 0x18ac31888150b96))) (q (q (w 0xa56196831084b3 0x12bc154c5790a81 0xcae345853e8557 0x2a051c4070145) (w 0x1c5219ac06d00ce 0xaf413343539106 0xdd452343e781b2 0x11be40b88c8882f)) (q (w 0x2b3c18884db0a05 0x26c41ae450385e6 0x93c518865486bb 0x12f459945a38a96) (w 0x26c004819c8b4f 0x6760f081e30402 0x20020f1c8570755 0xeac0f1885d0a1a)))) (q (q (q (w 0x4447c4201896e 0x85c2b545a9875e 0x184e5758af68beb 0x2174286871b0aa9) (w 0x130416f83ab03c6 0x198e332831685bf 0xaaa33dc42514f5 0x12d40f142ab87c6)) (q (w 0x219416c84690a06 0x232434486650d06 0x108419241e38726 0x20545424415882a) (w 0xe4c56c84930d22 0x11ea210c46905b2 0x1f0c33983af04b6 0x2a645274493902a))) (q (q (w 0x67c0f0831f02ee 0x1fd44e880471442 0x198436783150622 0x11a421082f30926) (w 0x78616c815f0726 0x2f6417a80bd1305 0x16541e183af08ee 0x1c643e588250d8a)) (q (w 0x10840c387110e2e 0x102c16c884712a6 0x124e1c984b7052e 0x1bac1e18bd917d5) (w 0x1b243e187cb10ba 0x11dc05e80c50d82 0x102c249850d14ae 0x12dc1c982d9052e))))) (q (q (q (q (w 0x124e0268126852f 0x4dc05280cd0669 0x220c3f4817107c6 0x126a19ac3e302e2) (w 0x217412a450389b6 0x187431287cb0b96 0x26a345c7c904ab 0xb3458f46e5837a)) (q (w 0x1cce52a89748e2b 0xfd239ac393147d 0x67c13b43f5808e 0x24ac549856a8e77) (w 0x10dc3888bbf0e52 0x188434886970872 0x137456c86d105e6 0xd4a3a4c5430726))) (q (q (w 0x1df41f1816b0202 0x540e487ef0296 0x19c43681328203 0xf8c407816b00da) (w 0x1fbc0a581010efa 0x294a080c0150392 0xd4e26e82f30c42 0x108449c81e70efd)) (q (w 0x1b943c041e78726 0x79e2a183b503ce 0x12a440c84210f01 0x249404d474b8392) (w 0x1cbc1c083530f02 0x2c0f38047144a 0xed41348113021a 0x3942a1874b0392)))) (q (q (q (w 0x2a4c59141e7802a 0x102c20186330c6a 0x180c15b868d0d06 0x11b425b8297126a) (w 0xa5e2a180c30726 0x79c3b58353919e 0x39439f85790f06 0x100c42441e782be)) (q (w 0x79c0a5474b8816 0x10425041e78202 0x96413b819f0136 0x1d2414b87810efe) (w 0x92406180e5076a 0xa443c1876b02be 0x79c40f814b0af2 0x26e3be81c9002a))) (q (q (w 0x16a20f3c473075d 0x16ac2f1818b0036 0x2d8413f44a18592 0x24e434b819f0e52) (w 0x154569427f95b2 0x252c2458315152e 0x217443286650e36 0x73c1d786830d12)) (q (w 0x10e421b80e901da 0x137436882f304fe 0xe4c1488a870f02 0x57c06185790f06) (w 0xd4c3c1427f8a86 0x1dac077815f0af2 0x1df40a5873f04fe 0x1ed204dc1010136)))))) (q (q (q (q (q (w 0x26e00a809b0fe2 0x1312080c2d90401 0xad410d820196fa 0x2a7455787bb05b2) (w 0x1ca41d585590aaa 0x1a5c40a87d1177e 0x101c1c987bd0d22 0x1aba13fc4330a86)) (q (w 0x1cbc48187cb06fe 0x2dc2f98a710062 0xd4e072873f0866 0x101c1a982f30d0d) (w 0x57c1348a870f02 0x39400a81c9103e 0x28e051876a86a7 0x9fe0af827f06a6))) (q (q (w 0x136c1b482450a0d 0x1dac55784550e2a 0x39407787e50d62 0x24cc3418815096a) (w 0x9fc06183ad0c06 0x13c425785430866 0x112c0af83930afa 0x26c3c384070296)) (q (w 0x1edc28688108137 0x11da13fc6d105e6 0xb6421080ab0a9e 0x2b6434887c308d2) (w 0xb3c14340ab8726 0xd4e1c58466859f 0xadc47584a104e9 0x95612a8259056a)))) (q (q (q (w 0x7863bf81e10f01 0xa441da81130dca 0x150c0a584af0a3a 0x78212cc4030816) (w 0x150c257851d150e 0xa4412c84030816 0x44c37241e18296 0x78c3c08a8704b3)) (q (w 0xa4425783b50efe 0x52c04d81e10a3a 0x78e14c82aa83c3 0xadc59180950f79) (w 0x215431987cb056a 0x24d445b868d0d06 0x3bc12480c30726 0x2560af814b0a3a))) (q (q (w 0x102c28e82df0efd 0x52c1c9876b012a 0x7840a581e30e7e 0x3bc061868a812b) (w 0x25604a878683c3 0x39452b83f51131 0x12dc17980ab08d2 0x12b440c8781116e)) (q (w 0x1e0c1f185410952 0x541c9881f0e7e 0x52c04d815f0392 0xa6419a409b812a) (w 0x26e0a5809b0e9e 0x6f437280390339 0x1e0401cc4a90522 0x22dc25b8a5708d2))))) (q (q (q (q (w 0xed428e87830efe 0x2540a582570726 0x6760af809b0186 0xa5a14cc1450291) (w 0x26c3b5878301de 0x2560af819d012a 0x3bc04a825503c1 0xe4c0ce876b0492)) (q (w 0x57c04d80c30392 0xe628e8038812b 0x6e204ac0950f0d 0x10c421681b3143a) (w 0xbcc39a88650d8e 0x1a0c34480ab08d2 0x101c01c88c90f02 0xe4c1da877d0efe))) (q (q (w 0x2540af82570392 0x28c0a5851d04d2 0xe63c380950efa 0x162204ac38509dd) (w 0xbac281409b8362 0x2ae5ab818a8147 0x57e0d882fb1155 0x2f220cec2cd050d)) (q (w 0x6e615081b383f6 0xe20f0c291150d 0x1a8a01cc14b0a36 0xf8c232425586ee) (w 0x9fe26e827e852f 0x1f62155cb4b0369 0x3cc0af42df82fa 0xcd6237845482bf)))) (q (q (q (w 0x25ba1d5c05d12d9 0x145442c43f586fe 0x1674363853c8843 0x49a218c68d0d12) (w 0x1f945e344658c3e 0x4ec3e4446f90ca 0x146c0a544a191d6 0x906120871e8297)) (q (w 0x2972051c19f0145 0xa4c4bd44ad9292 0x12e025812889df 0xb3a281c3e31501) (w 0xfdc09f42cf8382 0x141e02788e487ef 0x23da29ec17904bd 0x13c0ea454f81ae))) (q (q (w 0x16a60b38b788afb 0x26222f9c1ad1149 0xb1c2d14603800a 0x1a1e0bf88428b47) (w 0x8120dbc2f5036d 0x17c5684205819a 0xddc02b88968d17 0x1abe21b81ce8d47)) (q (w 0xf92372c1ff09f5 0xc5238ac2cd12e2 0x1712351c3110d46 0x5140aa471f8b42) (w 0x1d3e0be82628e93 0x1d4617981a9126d 0x22123acc38708c5 0xdca3aec7cb12b2))))))) (q (q (q (q (q (q (w 0x271413147658456 0xf023bac24d01d2 0x17c4ee47b381da 0x1ee629287788f6b) (w 0x5f45f847d98296 0x1cc071814c8fdf 0x111404281568ffb 0x7f40fa84fe9003)) (q (w 0x96612c81e0901f 0x1722408c37709f1 0x241c24d45c98cc6 0x1f042b482c509b6) (w 0x1f2c219875d0a1e 0x1d9457c449b8fca 0x9b416e884a8cc7 0x2b6c33642dd830e))) (q (q (w 0x1d761e086ab0732 0x127a3b2c24b04c1 0xf1441582eb09b6 0xaaa24fc7cb0fca) (w 0x29a416482c71682 0x1f2c13a827715a2 0x1bfc31985cd0b3a 0x92441e85350e16)) (q (w 0xe6c57b42ab81de 0x2066051882a902f 0x1e1206ac0d50c51 0xb2440b46298a3e) (w 0x1f2c3ef89ff0782 0x146c3c247df81de 0x206e01983c4902f 0xc92412c0f304ee)))) (q (q (q (w 0xd344fa435986b2 0x20b61e2882b0d56 0x52c41ac5250f15 0x210e2c28b989077) (w 0xb8a423c1230631 0x3b4025484b8c9a 0xf0410d87c08097 0x2a82416c82d1056)) (q (w 0x1f7a42ac17f02f2 0x1f2c07789ff1036 0x1f2c3f2882c8fbf 0x20b60a587789037) (w 0x12242ac24910a9 0xe641e040498702 0x322430c43710af 0x97a064c5810b62))) (q (q (w 0x2d122d8c0c9002e 0x5943b348838736 0x15441cd83c08ecf 0x28406445518192) (w 0xb240d088a6912f 0xeae1d5872e9133 0x266a04cc0810131 0xee40c648a581e6)) (q (w 0x152c32a82750ada 0x1f9416f858d058e 0x2daa45cc249114a 0x6a453248d58492) (w 0x144c1df48f78492 0x23e61ba8bb2877f 0xc5a2e4c5c90255 0x1cec24e48f191e2))))) (q (q (q (q (w 0x241e488868a8e77 0x208e2fe81a91045 0x2a22487c2c70c0d 0x2852488c0c9171e) (w 0x1bfc43287010f86 0x322496c7070b2a 0x143c13f49339106 0x14c524427f8da2)) (q (w 0x24de02989188da3 0x24e62b4821b09d1 0x57249fc50f0f82 0x17724a2c6050bb2) (w 0x16c434d49498b0e 0x1d76176875c8b63 0x2f2a3b4c7690ed5 0x4c171494b81e2))) (q (q (w 0x1cea4acc3170622 0x164239dc2eb077a 0x16c24aec0bf0172 0xedc24545b18492) (w 0xbcc46b43b78a26 0x235e08982868917 0x25324b0c98715b1 0xbec1e2496983ea)) (q (w 0x2a2c5ae496f81da 0x14ac3af497185e6 0x1d763ae83c48a57 0x77a46bc1c311ad) (w 0x9fc3c142218442 0x25c24b9c4330f02 0x118a4b8c7cb10ca 0x145c42c417382e6)))) (q (q (q (w 0x21660bf82d9151e 0xeb21e5c3d50795 0x2fc2c348899112 0x25e60d08b9e92eb) (w 0x25ee2c38be70191 0xefa4c1c3310989 0xc121dfca21068e 0xa1427583c71276)) (q (w 0x267a1e3c499093a 0x92405c80bf12f2 0xb240d687329277 0x125c02181c48e67) (w 0x21740d741c58932 0x16c4ee41af8b96 0x4a450883168b97 0x1c2c38485cd117e))) (q (q (w 0x1541248b7e930f 0x271c4ee8609004e 0x1cc602d87309313 0x17c48d820d03ad) (w 0x1f0c4f041d782fe 0x266e16c89e09333 0x12c617584db0961 0x19ea4cfc9b103a9)) (q (w 0x13842b7467b8886 0x44400549c3886a 0x76414149c58232 0x7661668117050e) (w 0x14f22b0c57f0ac1 0x24cc2a8453d856e 0x24ce200831e8aa3 0x4a4014802b091d)))))) (q (q (q (q (q (w 0x543bd448f93e2 0x1bb24edc7b91393 0xf8c4ab437b86f6 0x71c0b8803e8ddb) (w 0x78c14182850446 0x2a01fc29307c6 0x144c5b641c7946a 0xcbc26541e390b2)) (q (w 0x132e1998b088447 0x156a359c6b30875 0x21fa2adc3b307fa 0x279e29887010fa2) (w 0x156e16884750ab5 0x27c651082ef0621 0x92405e80c50df9 0x27d61a588488dfb))) (q (q (w 0x1242508c0bd17a5 0xeb250ac1b105ee 0x55a510c0bd072e 0xdfc3334a2586c6) (w 0x1882518c0470ccf 0x1f9426e822d145e 0x26f64de823a8c43 0x78a517c2c70ca9)) (q (w 0x26b438041e38186 0x1f4431349ad8a72 0x101c29a8701102a 0x23f647e8a608c4f) (w 0x118251ac41f0765 0x104c23043398672 0xe6421b87b28827 0x30c05c840d0b1a)))) (q (q (q (w 0x11da3d9c677017e 0x1c5242fc3fd10be 0x4144314715822e 0xc2423b486387b6) (w 0x28fe51c88488613 0x127424b822709d9 0x13b602f8b2e844f 0xae2523c40708a9)) (q (w 0xae649582b7030a 0x2db423e825d0195 0xb6440a87c30fa2 0x28d61f08a34949f) (w 0xf0a529c43d14ed 0x41c0054a558a1e 0x295e05c8584820f 0x23f61c988fd0f91))) (q (q (w 0x16de42987d10b6d 0x1dd605c817f0ee9 0x281640a87c31409 0x25c602a804d12e1) (w 0x116a532c2ed0c35 0x244a538c3750812 0x9244834a778352 0x2a0622383ce920f)) (q (w 0x1340d8871f0251 0x13401781288363 0x25d605c89748e3f 0x23fe02f88ff1235) (w 0xd4a438c2ff10e1 0x3ac4ef4353883a 0xad44bc441d809a 0x14f405c80bf1507))))) (q (q (q (q (w 0x167413b88451136 0x812542c2490c66 0xca4171420582c6 0x9561b68254950f) (w 0x117254fc43d079d 0x28d2550c3850af2 0x7d41324a3581b6 0x3fc1e84aa383ee)) (q (w 0x2ce44ad83c49563 0x65a4adc0ef0f96 0x140a0cbc38b070a 0x144c4654503883e) (w 0x14fc38b86c508ee 0xfe376803e9567 0x2a052c0cd0149 0x43e1e78115021e))) (q (q (w 0x188255cc3691185 0x1552310c491033e 0x259a55dc5a7081a 0xd8c01e4abd822e) (w 0x25340fa8a5c807b 0xc243fb41f58976 0x1c4438b88650d8a 0x15418c430988d2)) (q (w 0x1b161818a5886c7 0x2cf23e9c7d308a9 0xdf427c4a598472 0x2b3e11b84fe9593) (w 0x125c24c80431179 0x22f608b83d28087 0x2b4602a804d0b0d 0x9dc13a85ef1301)))) (q (q (q (w 0x2b761ee8b6895a7 0x23ea571c64f12b1 0x24e42b648fb85a6 0x15a41a683109273) (w 0xbf2572c43506d6 0x2be618883190056 0x115238ac1650e29 0x2082588c43506d6)) (q (w 0x1f443f2855501c2 0x257c38086ff0542 0x3862a1853112ca 0xf42589c4a3162d) (w 0x4441424b158606 0x860108a349633 0x1be24ccc9990dd5 0x7ec23e4147828e))) (q (q (w 0x2c6e246856a8df3 0xa6258ec4191145 0x56c53e42998832 0x29f602e815c8833) (w 0x32e3e187d10195 0x266626e899909f5 0xb9e011833d05cd 0x205416c84b714b5)) (q (w 0x2fc52b433d8f86 0xd161a283be94af 0x246405f80111079 0x1cb63968126877f) (w 0x24e44f5821b11b1 0x150c21b88410f76 0x296e2898a8e91b3 0x7044fd822b050d)))))))) (q (q (q (q (q (q (q (w 0x8ae02f89cc8383 0x2a293c3030a4d 0x10fc0a949cd9632 0x1b0c29c4153828a) (w 0xa8406946c385b2 0xac014891481a7 0x1bfc3e5870b0c66 0x27ee28b8562922b)) (q (w 0x115c22c840115e9 0x260413b4af595e6 0x2a7c578498184ea 0x22c416b8294953f) (w 0x250430382230b1a 0x2ca427b429589ce 0x10dc14a83b9049e 0x18cc4b2830b12c2))) (q (q (w 0x22fc38087d10e16 0x1f2c4a182f30e12 0xb5e29986ff10ca 0x220c3db83990529) (w 0x250c16b82c70ace 0x1f2c38087d105e6 0x1c2445f86ff10ca 0xcb455442958a66)) (q (w 0x1c043e882231162 0xb5e2988709117e 0x1eec185c21b1041 0x13de2218abc8773) (w 0x153a223c44715b9 0x5b4400454f82de 0x258616c8a049003 0x6c2418c35f1061)))) (q (q (q (w 0x17c4b841b181d6 0x28161a58a9292e3 0x226a31ec63d0ce5 0x167415b887f03fa) (w 0x2aa638087d10e16 0x181434f85431575 0x2aee20388768d3f 0x2af62a283eb0ab1)) (q (w 0x2dc256ec375176d 0x15402685910176 0x27243bc470f8e1e 0x74258fc7851393) (w 0xa8413a49cf939e 0xa4c01f4b218546 0x2c8c50283c0807f 0x3bc3e687cb14c2))) (q (q (w 0x110c19c894e8783 0x281652f86b28673 0x2ca61c3844108bd 0xd1e1a483471041) (w 0x24ba1a4caa90a69 0x86c2484b338542 0x2a1c18a44918426 0x58c3a44b3d862e)) (q (w 0x104e21f84128e93 0x20261c9880915b1 0xce619c8359129d 0xe4c56c87db09d9) (w 0xe4c47a848a86b3 0x1a3428a89088fb7 0x30c0bf81e310b2 0x20543e188e883c7))))) (q (q (q (q (w 0x1086210882691d3 0x20aa0a2c14507f5 0x6f41e343fb8912 0x9e0138914878f) (w 0xeb41ca8397039d 0x170c11448f58762 0xe541cb831f1526 0x1b4409545c38a2e)) (q (w 0xcfc26c46d1824a 0x2d4443f4207840e 0xcfe3e887c30986 0x27ba26cc4330771) (w 0x11c2484c2d51262 0xb941d9447185da 0xd4e1a987dc85cb 0x15623eec70f063d))) (q (q (w 0x34e2a188b101a6 0x82248ac4cb10fd 0xcb42aa42e785ce 0x2b3a498c40908aa) (w 0x10bc2d3494f897e 0x2d061be8a2a959f 0x1c2445f8a0f0ddd 0x124e07584928ddf)) (q (w 0x13e427e81f91379 0x4145128414937b 0x18cc2fe89ce944b 0xcbc46e49cf8342) (w 0x23762a48938865f 0x152c12782c70c01 0x18064fd88a4849f 0x4c4099806f0535)))) (q (q (q (w 0x2d16412855093f7 0x2122419c8330f91 0x29145494b4b865e 0x4441434a458f82) (w 0x2a589cb130016 0x42458a4b4f962a 0x2d462448b3a962b 0x202e29e880b1539)) (q (w 0x74a04ac0950a09 0x167416f8845023e 0x39c07586330bfa 0x299c47b870b058e) (w 0x51208fc1a90a6e 0x24c45494145887e 0x1f442a1834912ca 0x14d438486b50e02))) (q (q (w 0x6b42f9821c8a0b 0x17ce164821509ce 0x87247bc3bf0db9 0x151c43b421d932e) (w 0x5fc5424997856a 0x2c8410981b2950b 0x26a5abc27704ea 0x9243f082770426)) (q (w 0x2d0e1268b428137 0x992443c0c3110d 0x2d6e15b887f03fa 0x24325aec40916bd) (w 0x2fc5b9490d8b5a 0x98405c8b0c96bf 0xd861b08b48961b 0xa0434080a90931)))))) (q (q (q (q (q (w 0x2a60de82910952 0x2a01cc0390ef5 0x1daa06ac7fd01aa 0x236c1d740a98152) (w 0x1dcc46d8593046a 0xa060f1873c846b 0x1cfa218c43117c1 0x95c46345938526)) (q (w 0x12dc21887528d03 0x22dc1b2872e8863 0x3f400580690ea6 0x5c409c8a3b0266) (w 0x1a043af8431016e 0x2a428e8779096e 0x1a639f876b0a3e 0x7409b80a5038d))) (q (q (w 0x1cfc3bd810b02e2 0x1dfc3b5859300d2 0xf8c39f40698a3a 0x2a7c22f406980d2) (w 0x1d4a052c443022e 0x1474054877f03c6 0x1a646388c100d2 0x1de207ec1e30ef1)) (q (w 0x1a42c141c78186 0x3f607e877e80d3 0x1e0a0f1c9e51611 0x101c5e8406980d2) (w 0x189442e86230d8e 0x1a064e28b4e8863 0x1daa3fec9610e45 0x3f43a948db8b26)))) (q (q (q (w 0xa343af80a90a3a 0xa3628f88db0ed6 0x2c6246dc0a90ea5 0xf3a10fcab1043e) (w 0x12524e2c10b07ba 0x1a0400e89c5029e 0x53e1ee810b043e 0x87e39f876b051a)) (q (w 0x3f4016c02d0ebd 0x147410f83b50a3e 0x1f643c3421f91b6 0x1e1c0a5877a851b) (w 0x87c460877f0f7e 0x108210fc51d0f06 0x268a210c8590a26 0x53436382b30e32))) (q (q (w 0x8e16880230e8e 0x231c054821f0ea5 0x1f0c3e8889c8153 0x1a43be421f896e) (w 0xe1410140698152 0x125c054cb490642 0x255c2bc84a50a3a 0x3f439f420380d2)) (q (w 0x147c28e86ed01fb 0xc8603485210ebe 0x2a62bc83610151 0xd8628f851d01f9) (w 0xc8414985210ebe 0xa06140875e8643 0xf2414b819708c1 0x2a42a08281025a))))) (q (q (q (q (w 0x1dcc3b685211426 0x15e428f851d0642 0x7240048069094a 0xc12096c5830a9a) (w 0x127427581170012 0x1a4252827d0932 0x10ac2118462832f 0x1cb43de81590722)) (q (w 0x1a0c2e687cb024a 0x1d5c0618be10d1a 0x9643bc875b0e72 0x255c10183d909d6) (w 0x14843af81970dda 0x3942bc851f0a3a 0x1a4096851b0012 0x10405440098ed6))) (q (q (w 0x2446b800a8083 0x1d4a054c10d04f6 0x70c04b410d81fa 0x146c4ab8041093a) (w 0x1474004876b0152 0x263be8069094a 0x2401f81e10219 0x1df4290875f0a3e)) (q (w 0x263b5851d00d2 0xfe1c984330669 0x1dac14883c70a81 0x2aba020c069094a) (w 0x1dfc3bd817f0ffa 0x14743bc84070ea6 0x136c02085210ebe 0x1a42528009147a)))) (q (q (q (w 0x25e28d851f0f0e 0x14742a083dd0219 0x10425285210ebe 0x25e04b80690a3e) (w 0x147404b82930219 0x1043b585210ebe 0x5fc21040418a3e 0x434463409785b2)) (q (w 0x72408d851d0a3e 0x4b612c876a8153 0x149c2808b050015 0x2403484a5147a) (w 0x1dac1488b190082 0x2a43a98925025a 0xee459985588153 0x1f9438d87bb155e))) (q (q (w 0x2324261868310ba 0xfc1c9836b1196 0xfe20385430866 0x1de401f814f0ef5) (w 0x2a42c9873f0a3e 0x1474240877f0f0e 0x15cc3b5800909e2 0x215a004c0690082)) (q (w 0x29bc3a3403f885a 0xcaa020c17f15fe 0x1a625b87c30fa2 0x2a6192885105c9) (w 0x3ce07982f50789 0x4b620085450fa5 0x23020a7c92b1749 0xbc37e40398072))))))) (q (q (q (q (q (q (w 0x65e124827504e6 0x23840f982210931 0x4cc40a88de8387 0xb142b581050e46) (w 0x2cc045815083c3 0x74099806f0016 0x41426d81e1026e 0xf3c2158a1702b2)) (q (w 0x101c26d82d9020a 0x23043bf87870a86 0x28f458b851b0a3a 0x12a401c873f07ba) (w 0x22e0e4852f103e 0x1a419e83a5149d 0x20a43be4069896e 0xe601c873f0116))) (q (q (w 0x2f8a045c1090015 0x246c456804f1422 0x167429e8b7512f2 0x2f406286cb0bfa) (w 0x92425b804108fa 0x23d2020c17f05b2 0x19bc3358a9917ce 0x1182059c81514e6)) (q (w 0x5ac4318443144a 0x5443ec877a82a3 0x5463be83e30aea 0x1e0c39784b706c9) (w 0x10fc192838b071a 0x786230846706b6 0x5fc413853d0301 0x1e0c37689270492)))) (q (q (q (w 0x1f2c38d8563135e 0x1a34341885d0b3a 0x22dc0f083fd1192 0x14743bf816b0012) (w 0xc920f0c39307c6 0x28d4281835b066e 0x7843bc8413083e 0x7860b583e30ea6)) (q (w 0x36c0a6802305d1 0x5fc28482b3146a 0x1fa4099402388da 0x249c3978a3301b2) (w 0x12dc02083650ebe 0x1de428e877f116e 0x7842bc87830a3e 0xf8c3a980090ef6))) (q (q (w 0x5443c3882902d6 0x2416382c90efa 0x54639f8039058a 0x78625b82d90195) (w 0xf3a0c0c1a70301 0x1043bc408b8116 0x8a020c7530012 0x1d4c0b88041083e)) (q (w 0x8e39f877d0072 0x10c0e281ef0675 0x14f45ba81808083 0x167444c88a715fe) (w 0x10e0bf82490c66 0x10ac0b8842308c1 0x13ac021872b0ae2 0x147c3bc804109b6))))) (q (q (q (q (w 0x1e0c25286ed0af2 0x544134846d0046 0x1d4c004854d07c6 0x233c39f877d0072) (w 0x12dc55940238a86 0x231a020c54305b2 0x2302011c5830046 0x1e0c28e877f0f7e)) (q (w 0xe43a985210ebe 0x2a0a021c0230b06 0x60612f8151856e 0x22e04580ff079d) (w 0x17e44568899137d 0x202c5ba89790c56 0x10c405e80c512c2 0x1e1c04b84070a86))) (q (q (w 0x92404684f10a36 0x1d4c011817f0012 0x1dfc46080390086 0x1982021c8c70a3a) (w 0x22dc046c3f512c2 0x1cbc28d8787080e 0x8c28f87790086 0xe43a9817f08da)) (q (w 0x87a011c8c7119e 0x1f4425b80cb0ab6 0x10e06c875e8073 0xc4206cc98f08b1) (w 0x1bac330836d17b2 0x80e416877a838b 0x1aca10fc5490d65 0xacc49e422186a2)))) (q (q (q (w 0x1f0c0f0833d0e8e 0xde418f41e185b2 0x1df41ec877a84b3 0x9ee15e875e84e7) (w 0x2e2a13ec4e10b4d 0x2ee48589d90176 0x9b2140c43508a9 0xa4e02a89190c3e)) (q (w 0xa4a14bca5b104d 0x47413b4293817e 0x17dc42987cd15fe 0x17c124891b0bf2) (w 0xb962328afe857b 0x18743e6873b12b5 0xba612488fd0f92 0x14e05f805305c9))) (q (q (w 0x18cc2ce818104ed 0xb2458141818492 0x20842b58555085e 0x28f426d85431622) (w 0x1b743f043058012 0x13041ca866d1526 0x150c58885550a32 0x1c6c40a86b10c66)) (q (w 0x614124826d10ba 0x2314346859d11d6 0xc12190c4070186 0x205435886830fca) (w 0x23ac0c2885d0e36 0x1a342ce87c9056a 0x8c20380c3118a 0x43425488c70012)))))) (q (q (q (q (q (w 0x46c1d0851d0efe 0x23042c188c70046 0xb9602f82e4821b 0x110c438842314f5) (w 0x1c3a182c3d90af2 0xc7c52885db02c2 0x198420584030c16 0x1a402081c50b8e)) (q (w 0x1de43c188b7096e 0x8c00483050efe 0x147c463851b0f0e 0x1dec086851d0efa) (w 0x171401985a08083 0x3ac026812911e2 0x13fc1088606860b 0x165415c8ba309f2))) (q (q (w 0x18ac31788530fa2 0x1dd40a8432b896e 0xa4c077850911fe 0xc3c06543358492) (w 0x17bc4c0862b0656 0x4940268a570b1a 0x92414984b70252 0x143c2a283c0866f)) (q (w 0x32c15c895305aa 0x171c2e288530fa2 0x2e419b40cb896e 0xcd407780cb024a) (w 0x9dc1098bb88197 0x1f3c09285c50f9a 0xcde12480050172 0x295456d836d029d)))) (q (q (q (w 0x2bdc17a8563060a 0x9dc3ae82131742 0x1f443e687cb1646 0x3bc2e385c50f86) (w 0xcd41248293096e 0xcac3e18954860b 0x16342f789810c56 0x494026825d14ae)) (q (w 0xad419b83050252 0xa4c19a80cb056e 0x10407782490902 0x12dc46380090046) (w 0xfdc2c540cb919e 0x5f442a86ab0736 0x181c49d85d5120e 0x9dc0d087cb0b36))) (q (q (w 0xa4e12480ef0f9a 0x14f2182c6051095 0xcae11b8179166e 0x102c20182b70781) (w 0x2db408082e90d06 0x243bc80c30726 0x233c46380410046 0x12a43a941018a3e)) (q (w 0x2e44bc41018202 0xcac02982e5056a 0x233c0808509057a 0x8c02080ef0492) (w 0x1e1c06588c70012 0x16bc2ab40538a36 0x147410340cb856e 0x91c1c8850b013e))))) (q (q (q (q (w 0x146c01187550e62 0x40602385790a3e 0xb1c16482b71771 0x189459182770f92) (w 0x56408081af0c62 0x1a2c0938125009a 0x2407782490902 0x160c0118041118e)) (q (w 0x147c01188c7038e 0x92429e82928203 0x158c21c80b2840f 0x30c1c98b6d0f7a) (w 0x171440a87cb0ef2 0x120428f81010b8e 0x8c00480ef118e 0x2602085830a86))) (q (q (w 0x14f4534893b0b35 0x243be40238492 0x260298783021a 0x14c00484a50f05) (w 0x1063f389a28013 0x22a45d64053975a 0x12dc25e89588167 0xb840c38a8e8203)) (q (w 0x36c1eb8132821b 0x15405f81268527 0xb96417875e857b 0x26ba140c3470501) (w 0xb2434f42e99612 0x1fe45178bbd0872 0x1f442a188411042 0x14d437f87e50e02)))) (q (q (q (w 0x144c0f388ee8657 0x2054385859d0a2a 0x13f20f3c0c30e02 0x26b219ac4e31366) (w 0x101c16b8abb13ee 0xcde21a842f0a86 0x113430586df1271 0x151c5a1433b86d6)) (q (w 0xd96296875e86b7 0x32a1c2c4411541 0x26c427e438d8a2e 0x268c58643a589c6) (w 0x150c49582b50496 0xf1e0fe894c8783 0xf2619783770631 0x1d7a0c7c18f0ebd))) (q (q (w 0x99c3af419b8336 0x33e067875e84cf 0x1d7a06ec0dd0ebd 0xa243af4195832a) (w 0xa2e145875e8513 0xa7214fc257053d 0x95c14d429d84ae 0xfde37d875e8537)) (q (w 0x1d7a05ac0b50ebd 0x1aec3af4413960e 0x10c65d4875e8843 0x17fa21fc25709e9) (w 0xf9c3af444184ae 0x119612b89fa87cf 0x1d7a11ac2570469 0x145c47741e183c2))))))))) (q (q (q (q (q (q (q (q (w 0x4e0098011075e 0x53a12bc23910dd 0x12dc5878b5906ba 0x1f9438087d10a86) (w 0x275438385950dfe 0x15ac11087ba88cf 0x2f7c18b42218a86 0x1b74093446d868e)) (q (w 0x3de2df80f6892b 0x125e062817d1079 0xc5c0cf84b108fd 0xb440bb84b509fa) (w 0x95c356838103aa 0x14bc11c805d12da 0x22fc38585fd09e2 0x14c438385950e12))) (q (q (w 0x5e413242578392 0xb7e16382de893b 0x2eaa252c0bf0e9d 0x13ec5d082a11362) (w 0x1c043e889e7161e 0x20843fc87070b2a 0x14cc5de86ff0fca 0xa2c14144a98a86)) (q (w 0x13d60b38ae68963 0x1f2c4ff88190789 0x2abc19545018fca 0xcae29a86ff0fca) (w 0x21fa281ca930ff1 0x5e415b81d103f2 0x161c579866c83a3 0x1dda0fcc0bf023a)))) (q (q (q (w 0x1e4c3d3879d09ee 0x1e1a28cc7b90a17 0x52c3c345218f72 0x1cbc40084148297) (w 0x13f41b4838108c6 0x1e0c29887070b2a 0x76612281d888c7 0x80c221811707c9)) (q (w 0x76c04a88728a4f 0x1dac1438283124a 0x76429384d10392 0x80c08b844308c6) (w 0x281423740958ed6 0x30c14389250f02 0x105422f83db0e7e 0xcb41c0872f1002))) (q (q (w 0x13ec27e836906da 0x1bfc38388150b2a 0x175c3c185370e02 0x1df4221814b012a) (w 0x80c08b84310392 0x59c3b583a10f0e 0x289405240958efa 0x1cbc0b5886307b6)) (q (w 0x14ec02f805d0e7e 0x1df422180950ea6 0x1dac1d087870406 0x83c109821b0a42) (w 0x256162820b0592 0x2ee42d4804d1119 0x1f8448982c9058e 0x1c2c3848633117e))))) (q (q (q (q (w 0x14943c385350692 0x3940e484810ed6 0x1e141e582eb12ce 0x2964b381170012) (w 0x56445f8ab908bd 0x17c29b89df0e12 0x28a41b280a50ea6 0x259c1e580e505d6)) (q (w 0x1e141ea88710886 0x12cc11340a58012 0x3941e941d98012 0x110c0ec852b09da) (w 0x1de429b870b0b9a 0x1d4c0048785014a 0x135c211834083b3 0x514192407980f2))) (q (q (w 0x13b40728bf900f2 0xe04295872f053e 0x230c3bf82d106d2 0x76417588d3062a) (w 0x173408d875300be 0x14dc38488bf0e16 0x1e143c180a50ef2 0x11c59840798012)) (q (w 0x7c40cc81c30382 0x198c1b98b1303de 0x5160de84a30a56 0x2cbc56886a1081d) (w 0x13cc471419981ca 0x2b6c0cc86ef050e 0x11dc2878397072a 0x79c03489350762)))) (q (q (q (w 0x205438585cd0186 0x1bfc3f287010f86 0x1dfc00487850a6e 0x7841f74199916e) (w 0x5143bf81990512 0x110c2258079037a 0x14dc38585cd0e02 0x1e143c180a50ef2)) (q (w 0xff40b940798012 0x1e0c3c3857b135e 0xe1c54a87010fa2 0x1dfc45b8a510e5e) (w 0x1c2445f84430a56 0x1e0c05287790a6e 0x51603c80090f0a 0x1d4c49287690331))) (q (q (w 0x5141e980e509da 0x1c2c2e6807905fe 0x1de422584810a6e 0x1e141348443014a) (w 0x258203cc7830012 0x2054444414582fe 0x5e45fa417390a6 0x1f0c34e89608333)) (q (w 0xccc26241bd85b2 0x70e1d28ace8383 0x173a020c0410459 0x86c53341d98d8e) (w 0x8cc27e81db842e 0x2e8c0bf81c083df 0x1c2c2ce81e916ea 0x26ea0e0c7010fa2)))))) (q (q (q (q (q (w 0xfec3ef41f18d6e 0x10cc0778b391676 0x2fc107c7e50f96 0x1b44025895c8437) (w 0x89e4f58bc88097 0x1f943e584331055 0xd060158590865b 0x16ac503830b0dc5)) (q (w 0x2c4436a86d91372 0x261a185c553098a 0xc2a1b9ca2d0856 0x26b449882a103fe) (w 0x150c3dd8abb080e 0x21243a58be48617 0x291a1c3c87f097e 0xb3c15f43cb86fa))) (q (q (w 0x13e2167c0090ac2 0xf6c34743fb86da 0x30c2ae8886881f 0x4ba20ac70b0b3a) (w 0x65a031c0630212 0x195c57c41098186 0x227c52983068847 0x2bac5e2430787b2)) (q (w 0x1f9443284dd074a 0x10c638385950dfe 0x117e16983750621 0x48c2c68b3515c1) (w 0x2b7418c8397001e 0x26e4169837515be 0x26b417b81ff11ea 0x10d42038abb066e)))) (q (q (q (w 0x22fc3808815085e 0x150c29887090d6a 0x11be018891288c7 0x8364d8820d1789) (w 0xc1e0048323060d 0xf4a191c48d147d 0xb4c52641118222 0xec400d818b072a)) (q (w 0x20540618887075a 0xbc3f044a38e02 0x3145aa44d1914e 0x1ae457c83970056) (w 0xb4c47d845f0762 0x284447a445f86fa 0x108e305842289af 0x19b212ac37d04a9))) (q (q (w 0x7fc37c44f395ca 0x26dc2868ae489f7 0x2be223dc47d08f6 0x11dc32b850d0676) (w 0x10144db860b1336 0x131c50886d68677 0x1434188847705e2 0x101419d8ae506d6)) (q (w 0x2f7c1a388ec8677 0x149e2a983b0898f 0xc92222c4450eb1 0xcc469443d887a) (w 0x764344452d8052 0x229a0ecc8c505b2 0xb243e687e50bea 0x19b433c8ae28a93))))) (q (q (q (q (w 0x139421c834e8aaf 0xd3e3f287cb068e 0xd022adc2d7140d 0xd0618c8311001e) (w 0x3ae07380eb0b01 0x244c59780291301 0x12842f185ed01d6 0xb241a4890e8053)) (q (w 0x17342ce80288abb 0x158629a870b0c66 0x158e3b680150edd 0x15822b8c2490051) (w 0xc438245618492 0x15d60b987008ae7 0x170a0f2c1e50ea5 0x1f9438586330502))) (q (q (w 0x2bf2140c5350dfe 0x104a2c5c79112d6 0xb6404644138216 0x4e400f800a811b) (w 0x19c3a9401f9476 0x2eb43c6822e80cf 0x3fc595422f89ba 0x16860bf808c81ff)) (q (w 0x1bc436088650d0d 0x10e454945a99586 0x16fe2ce88448b5f 0xdb454383bb0d45) (w 0x5440f7864d1226 0x5f40bf88550b02 0x1c1c2ca8709117e 0x14dc3858633114a)))) (q (q (q (w 0xad41cc839b0492 0xf2453283148b87 0x32430380570032 0xad42e18845139e) (w 0x143c1cd83990b62 0x1c2445f87010fa2 0x167429e8633114a 0x16c612485370e16)) (q (w 0xddc33985450c35 0xc643a3866f05da 0x268400c81a9062a 0x78a176c7c300ae) (w 0x19bc25b853f1742 0x2b641a585430ce6 0x161c4a588830786 0x166c303835505da))) (q (q (w 0x17f442289cf16ea 0x1f2c38087d10f86 0x229438488bf0dfe 0x1c2c2ce853d0c66) (w 0x29aa0f1c2490a6e 0x5fc124859b0cd6 0xd2e26088b485db 0x24ba1e1c2a10ca9)) (q (w 0x254129453f86a2 0x24ac191822c8a8b 0x1f4443287e51746 0x102420086eb0dd2) (w 0x12dc23487eb09f2 0x8b626e837d0a86 0xc8e25e84090fd5 0x170e2688017112d))))))) (q (q (q (q (q (q (w 0x10ea04cc0770131 0x274409345c794be 0xb4c33688f515a2 0xec452f8a39072e) (w 0x1c2c2e68ad5075a 0x1bfc4328701102a 0x134447a45cf8a62 0x5bc5204197832e)) (q (w 0x2a607180a88bab 0x1cca0b6c16d0889 0x59406a444589ce 0x436062810c81ab) (w 0x9f2106c2110419 0xbe41a7427d89c6 0x17b60be8854869f 0x123a009c0c10025))) (q (q (w 0xc7446c448f88d2 0x12be25787528beb 0x1d4a121c2430ea5 0x6443a94245848a) (w 0x63e0c787528323 0x1d4a255c4ab0ea5 0xa443a944a7894e 0x91e12387528523)) (q (w 0x1d4a11fc23f0ea5 0x1b43a9406f80de 0x1ae035875280db 0x1d4a032c0650ea5) (w 0xa3c3a94195832a 0xa261448752851f 0x1d4a0dfc1bf0ea5 0x6ec3a941938326)))) (q (q (q (w 0x7760ee87528377 0x12ca0efc1df0ea5 0x72414f44b38392 0x7260e4829a853f) (w 0x21fa14dc0150655 0x2c6a195c2b70332 0x17de3f2886509ce 0x11a43fa8867154d)) (q (w 0x1c2c2ce889a8bf3 0x645c180c88bff 0x19241328517049a 0x181608d817f16d6) (w 0x2584160825d1189 0xb0616c8407102a 0x1fb425783e30551 0x266c29386bc8553))) (q (q (w 0x1f0c40a80c305b2 0x11d42938ac68c3f 0x1c0440a80c3082a 0x2dd401785b4882b) (w 0x5fc48e81d7164e 0x474542452780be 0xaf457b45b5956a 0x98a312c03305e6)) (q (w 0x18c605f81270022 0x195649184a703bd 0x77e122819303bd 0x198e147806d1399) (w 0x1c2c2ce80131319 0x1c2445f8701102a 0x1a060758b568cf3 0x2b02343c1bb0015))))) (q (q (q (q (w 0x1a3e22d8459086a 0x10d422683a51091 0x1e0234ec5430812 0x8fc0f9469f8012) (w 0xc1c192423f848a 0xf642bc8a7912a2 0xe161ec83848d43 0x25621fdc4df07f5)) (q (w 0x1644336865306da 0x137e02a804d15a2 0x3bc53084871225 0xacc55f46a38a26) (w 0x2c408381368d57 0x2fc33f83c08163 0xa12083c2b50002 0x25dc491849f01ca))) (q (q (w 0x98400b818a893f 0x16b415a824b16ea 0x2943c046b18bca 0x2d4c0178842814b) (w 0x2bfc16e8127049a 0x1f0c2ce85cd02fe 0x17f448e805f0e02 0x93413146bb8e16)) (q (w 0xc409346cb8172 0xe4380402b8056 0xe634d8533016e 0x1b461e6803d02ad) (w 0x99a058c0df0161 0xf4206ec0dd032a 0x198a01bc0370076 0x19c43e403b9246)))) (q (q (q (w 0x25ea06fc133026e 0x4de43288bf13e2 0x8cc59f82171159 0x6c00c8844832b) (w 0x78e2d881e28033 0x20f453482b50bd9 0x14d4385859d0c66 0x198e15a8764842f)) (q (w 0x2f5236bca8b15a1 0xbee07682fb1202 0x1fdc410848d13e9 0x150c23489410ad6) (w 0x130c0c284788dd7 0x11e615b84c31006 0x14ca376c43312dd 0xb6c57d45758aea))) (q (q (w 0x17fe2ff85368de3 0x1be60bf88130e25 0xe544f884fb13c5 0x11a435e899b0762) (w 0x148c3bf88b7126a 0x20543e18865117e 0x14dc38086ff0e12 0x1bee278854d0186)) (q (w 0x1dcc25a8ba70d79 0x20543e18523046a 0x8d639e85370e02 0x145c1cc84a51495) (w 0x1b400546bd8f6e 0x644343406780ce 0x4641424687850a 0xd0208cc2890376)))))) (q (q (q (q (q (w 0x2f3a0ddc0bd0752 0x95418c46fd83ee 0xec41d78011072a 0x16740628019107a) (w 0x22fc38088150e16 0x178a12ac5370e12 0x2f72250c4a10d02 0x280433343ed87da)) (q (w 0x106402d842b01ca 0x1ad438585cd145a 0xc92333c5390e12 0x9242504681810a) (w 0x25b2250c8eb0f92 0x20fc35c471380a2 0x23dc4e347198032 0x1c8e29a870b0b9a))) (q (q (w 0x20f433182b70155 0xb043c3472d8d36 0x1e439f47318efe 0x1c641be861280f3) (w 0x1c2445f870b0b3a 0x184e29a87070b2a 0xa2034c2d900d1 0x189c1d884b70032)) (q (w 0x18cc12484070186 0x2054385859d0b9a 0x19a014c5350e02 0x1d0a07dc13901f6) (w 0x27a014c79b0052 0x1d60b280750486 0x6fc03281150089 0x84411d40458606)))) (q (q (q (w 0x12dc50682b909f2 0x196430a8af905c6 0xdf4336861b0c9e 0x17c43018586813f) (w 0x6fe0d5857c822b 0x16ea108c2f70a0d 0x22fc2ce82110e32 0x1c2c3198a770e12)) (q (w 0x5bc50c42118a72 0xad42a38aba8487 0x161c4cb859a8573 0x39c0a843039442) (w 0x2f8a27cc4ed0b2e 0x13e627684f90dba 0x1daa283c04f03a5 0x12cc051407980f2))) (q (q (w 0x95c2cb88c309fa 0x17f429782390702 0x165438488bf0e16 0x1bd2051c5330e0e) (w 0x53a11cc251072e 0x9460ca84b717b2 0x6dc15a842d0259 0xbcc1be8aeb0992)) (q (w 0xd6c2c0442d85ea 0xb8c32685ab08d6 0x165c0e9823302fa 0x253c02f842d123a) (w 0xd6e17a82f306fa 0x92445280c9042d 0x32629a870b0c66 0x10b65ec8b090aa9))))) (q (q (q (q (w 0x73a258c10b0961 0x92429e41cf809e 0x21dc0ff85548967 0x14f615988f28993) (w 0x166a2a3c2b51355 0x1ac0054495892a 0x216c0a4457d80ca 0x109c03b806500d6)) (q (w 0x184a03bc247071e 0x18cc3908a6709a2 0xc520a4c5390e16 0x364515442795a2) (w 0x36629c87090d6a 0x2e8a2ddc6dd1225 0x1e1a301c1e91372 0x101c5a046278dee))) (q (q (w 0x189e31387790f06 0x1c864588a9d1371 0x442180c30107a5 0x11c033831705d6) (w 0x13743778aec8223 0x16541be8781020a 0x101c20287338e0e 0x14c41f5842b0686)) (q (w 0x1de43fd837d1456 0x10ac08283d28687 0x1cfc1a182ff0ff6 0x2db416d813a8687) (w 0x6ec57c883d0d36 0xd0c3c147399456 0x1b2a1a1c627064a 0x1bf456881f10316)))) (q (q (q (w 0x28242f58013009a 0x267434789dd1312 0x2054385859d0186 0x165438486b50e02) (w 0x10d41be85390e0e 0xff445146278ff6 0x1ad445d87fb0856 0x8ea347c5390e12)) (q (w 0x2ebc54886170cce 0x1e3c4b5820d1592 0x1bfc3f288650b16 0x22ec1be87070b2a) (w 0x10d429c87090d6a 0x162e1da86270ff6 0x2e402686131225 0x45c4e389df0ed6))) (q (q (w 0x120417f83cd01ca 0x10ac34783250b16 0x14bc08d83e90ff6 0x14e438586330896) (w 0x4ec36542ff8686 0x28240f885e715a2 0x4ee0268013086a 0x11641b5830f1315)) (q (w 0x4c026813b03e3 0x2b74009c9dd1312 0xed417f87910882 0x2054385859d0236) (w 0x14e438486b50e02 0xc9c39942ff8686 0x9443e430f8a62 0x2074126812f0b22)))))))) (q (q (q (q (q (q (q (w 0xe8c5768739031a 0x120457c86ef05b6 0x4141028067061e 0x10ac37f83b502c6) (w 0x1654380881507fa 0x19642f38a070e0e 0xdf451584071412 0x10d4193842f063e)) (q (w 0x14c438488bf0ff6 0x6363bc82ff0e7e 0x1e0a187c4850471 0x3404f418d831a) (w 0x120406c810f0cce 0xfac2c58627086a 0xdf43fd88bb0856 0xfa417f8327076a))) (q (q (w 0x1674225852f0236 0x22fc38087d10e16 0x1c1c2ca87090d6a 0x4a04fc18d0a72) (w 0x1ad404f87910882 0x1c04384859d102a 0x63408d85390e16 0x4e17f8327076a)) (q (w 0x27e09783011519 0x8a4268830f0369 0x7ac2a58acb145e 0x1a6c0fd82bb1526) (w 0x1c2c3198249107a 0x63629886ff0fca 0xc940c6881d013d 0x1e1c08286f7040a)))) (q (q (q (w 0xff421a842b076a 0x28242f885bd080e 0x27e0b18a070c7e 0x5dc0c988e90efd) (w 0xf94122807d0412 0x2b142678225057e 0x1c043c3809f0ed6 0x20740b1842b0a62)) (q (w 0x17c4503863f031a 0x10d42038a090b7a 0x6343b58111076a 0x16f42f8863f0376) (w 0xed45048a07063e 0x1ad456e897f117e 0x10d421585310e12 0x4ba03eca2b080e))) (q (q (w 0x51a04fc28f0216 0x288c12081f3019a 0x1cbc037824700ea 0x1d61b4806f82c6) (w 0x1cfc03e814786fe 0x6cc34d407d8026 0x1d422c418d907a 0x1cfc29887090d6a)) (q (w 0x4c03e845906fe 0x4e29887090d6a 0x1de203ac6810139 0x4ec4c440138026) (w 0x1c0440a859d076a 0x1c2c38486b515ba 0x7c406189dd0a72 0x2b744ee8055009a))))) (q (q (q (q (w 0x1ad438088150186 0x1f63bc85390e12 0x1d60b2838f00e9 0x1c82009c07d0025) (w 0x1c043e885430582 0x1f621784350a6e 0xe3c03a83890649 0xa3c1414075848e)) (q (w 0x23d4012800a813b 0x9605b80cd01ae 0xc5c00582eb115d 0x1d4023806500d6) (w 0x20f40fd82ba80cb 0x33632081bb0d36 0x4ee16481db0add 0x1f0449a41f1831a))) (q (q (w 0x1dac04e82c50a46 0xc42102c1050f0e 0x6ec1d482c517e6 0x4143b58205013a) (w 0x1bfc3f28701102a 0x114c29b8709117e 0x10142038013089e 0x1c07b8912813b)) (q (w 0xc4417782f115ee 0x63405e80c50752 0x21a40668ac10276 0x114c2278407013a) (w 0x1f943858633076a 0x14dc38488bf0dfe 0x44404f409d8026 0x56421584510ed6)))) (q (q (q (w 0xdf40378782813f 0x27c22a836906fe 0x22fc3808815004a 0x14dc38486b51622) (w 0x24416986b8804b 0x2ebc27e89bd1526 0x159c3c182c70592 0xed4228842f032e)) (q (w 0x165445f870b0c66 0x1c2435a8b110e0e 0x1be29b8701102a 0x1bc22a837d0f05) (w 0x14dc38486b5004a 0xb641d3863c80df 0x2a641a08a1505a6 0x27e2048c24910ca))) (q (q (w 0xafc0f9807b0322 0xc9404380890016 0x634048831f064e 0x2be203dc23f0f0e) (w 0x157423182d30cb6 0x22fc380807d0582 0x14dc38486b51622 0x50403d40878592)) (q (w 0x1d240aa81570286 0xb241638087020a 0x65c16285650ace 0xed42158451085e) (w 0x1c2c31986ff02b2 0x1ad45888a21117e 0x14dc38088150e12 0x51c22a407b89e2)))))) (q (q (q (q (q (w 0x1c2435a806f00f6 0x4c04e80250a6e 0x27ac3e340258e7e 0x1bfc3f2833480df) (w 0x182203dc7070b2a 0x212416586fd10d6 0x16540618ac10c8e 0x1bc20283ff0e0e)) (q (w 0x1c2c2ce86ff0fca 0x26f4270853900f6 0x1bc383859500f6 0x1c2c2ce86ff0fca) (w 0x1943c140878a72 0x22fc229844f010e 0x1cbc0ac85390e12 0x2b143b58a8102b6))) (q (q (w 0x23140fd84a280cb 0x19458888870aea 0x205438486b50186 0xfa400985390e02) (w 0x94225852f0236 0xb6c16c84a080cb 0x101c5ab81210632 0x1c2445f863308a6)) (q (w 0x167447588330492 0x1bc2043c5390e16 0x22651083b1118a 0x23ac24981fb010e) (w 0x30c00980651066 0x2054385859d0b9a 0x4e01285390e02 0x113c203886903e1)))) (q (q (q (w 0x4e0098778804b 0x28bc16384dd0291 0x19629886ff0fca 0x1bdc19284490e29) (w 0xf2a043c4d309aa 0x2762a1837d0386 0x1bfc3f28b110f06 0x1c1c2ca87090d6a)) (q (w 0x101c15c89ad0a72 0x2f2207bc9a5013f 0x2b0c3bf41118786 0x1ea42bf86f88277) (w 0x1f0c225852f0276 0x1eba09dc5390e02 0x1f0c04f87b11586 0x3dc09d85390e02))) (q (q (w 0x21c16740f78026 0x21e22583fd0e5e 0x115422f842f1289 0xdf42408b1108b6) (w 0x21e12b80868277 0x13b4473803109ad 0x115422f813b1412 0xed408b80871622)) (q (w 0x1ad438088150b9a 0x1c2c1be82570902 0x4c29c8709117e 0x1e1a043c0f70ed6) (w 0x21e3c18087013e 0x6ec2868ae51581 0x5fc04b82c312c2 0x15fc37c877e81ef))))) (q (q (q (q (w 0x1c043e1844b0a5e 0x4ee00980870a72 0x27c3d7897d01ed 0x1c043e1837d0276) (w 0x1c2445f86ff0fca 0x3de04380130a72 0x228432481ff08f5 0xb644b089e508fa)) (q (w 0x3dc3d582c102fe 0x1f9438087c3102a 0x14e438488bf0dfe 0xc5a043c0870026) (w 0xaea07bc311039e 0x1434369413b82f2 0x5065bb84e505de 0x50e02781ab03a5))) (q (q (w 0x4ee130813b04c5 0x25c19d84fb0c91 0xffc20387c305b2 0x1c0420389ed028f) (w 0x1c2445f86ff0fca 0x13c41da80130a72 0x283c07b4155810e 0x3de217842b1622)) (q (w 0x3dc1ba807d13d9 0x13c438486b5117e 0x28843b5810b010e 0x1c040aa8145102a) (w 0x27b203ec0130a72 0x5540a2807d0616 0x1bfc3f287010fa2 0x4c29c87090d6a)))) (q (q (q (w 0x2fca03ec08709e2 0x98432081b313e6 0x1c1412686cb0276 0x2e5c037802b05b6) (w 0x1ed4229844f1186 0x1cfc061805f09da 0x17f42e68407080a 0x1bfc3f2870b0b3a)) (q (w 0x3de29c8709117e 0x4ee2158117079d 0xbc287899f0365 0x1bc1d6817311ea) (w 0x30c02f84ed110e 0x51409d830b0e7e 0x1f41f480f71622 0x1734225852f0ed6))) (q (q (w 0x2054385859d0bfa 0x1bfc3f287010fa2 0x4c29c87090d6a 0xbe04384f1076a) (w 0x2bf427f834d0e19 0x2b2c0e681cb11ca 0x1a6c41e818d0dfa 0x1c2445f870b0c66)) (q (w 0x1c1c2ca837d03de 0x1adc31e406f8a72 0xb1c2d28b2d09a2 0x1c040c680250a96) (w 0x1c2435a86ff0fca 0xffc20384970492 0x1c2c3198899080a 0x9bc56040258a72))))))) (q (q (q (q (w 0xdf42cc80cd0db6 0x1c1c2ca8709117e 0x1e0c20284070a72 0x9408483a9058e) (w 0x14e43858633076a 0x12ec5728a9280fb 0xb0c45a81090a1a 0x1f416c8ab5028e)) (q (w 0x1f0c3858633076a 0x22fc37f87e50e02 0xbc00985390e12 0x2a03ec40507fe) (w 0x1d9c2ea80831252 0x1cbc0e48063020a 0x69c283408382c6 0x2a4c56081790b22))) (q (q (w 0x1772043c40507fe 0xc640ae804f1422 0xfd4043836b1436 0x30c05e81090752) (w 0x17f43808147004a 0x1ad445f86ff0fca 0x1c2c31984970e12 0xed403e84f10a72)) (q (w 0x1ba012c02f0026 0x20541d88a5f05a6 0xdf422a8701028a 0x13e29c87090d6a) (w 0x159c576821108bd 0x18cc02780c30212 0x1c1c2ca88bf0e16 0x1c040a288151442)))) (q (q (q (w 0xdf422a842f1622 0x13e29c87090d6a 0x13c4d685470139 0x1bfc3f287010fa2) (w 0x1ad458887070b2a 0x2b2a027c5390e12 0x1a6c0c688f5034e 0x1c0440a870b0c66)) (q (w 0x24418f406f8a72 0x115421785670aca 0x13c3c1407d9622 0x544237404f876a) (w 0xd2418583370606 0x214440408792be 0x106c192872f1416 0x1cfc0b180830852))) (q (q (w 0xdfc169807c8107 0x20c3c3407d87ea 0x30c08482c500fa 0xed4297806f016e) (w 0x20545108269117e 0x1ad444c8b110e02 0x1c2c31986ff0e12 0x1f943e880870a72)) (q (w 0x125c38486b50dfe 0x1c040a288151442 0x14e438586331132 0x4c012804f09e2) (w 0x25805e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(4,2040039),(9,7933054781343073214504),(10,8120885333),(12,1387146622072692741),(14,7969822190145161576581),(15,65288783404191010264350866),(16,1013427024415498373),(17,51513832128326560638222427171619938329),(18,7933054781343073476661),(19,1697904891965546503),(20,2676380730787626621035189579874998696129503272),(21,1261046930004410375),(22,8412152194057900466201),(26,124824173590529663033212935),(27,118761685328007),(28,4381527874628892867554999982809141),(29,69823399006939383589814312),(30,15436669071),(31,1540284404982276118),(32,4612194981816908103740),(33,10268876852),(34,1040449721154461736),(36,1477242804882251783),(37,123622995624119417853706265),(41,4612194981816908365884),(48,3505273233906270879750),(49,64986551926765506207555719),(50,299615645240400232717568245785),(51,84122438541352),(52,15385147569556373020725),(53,79723788017704),(54,84121834528808),(56,1022576255403432186992226877477),(58,8892312516217432768552),(59,72845639868082702519509032),(60,8855477610603995136054),(61,1697919188234534959),(63,8302007711856162185364),(68,6896247071900425673975706371129350),(69,999917878961709188),(70,30528956027997584028368913),(74,558512880690389039),(75,454910295165706260),(76,7674768860557446545543),(77,6287802010311564384735479185162244),(79,8855000171860969824309),(81,72544072117637484365684753),(82,1013428127953371161),(83,1751951388109856789),(84,981903480318443653),(85,30225285519868054475153412),(87,129660319644891343849947155),(88,65289853400928323191906440),(89,37783101291041914310328400),(90,968358592548855860),(93,1012754948353597334298070089753),(100,170161289798683104653245826328353583546372),(101,114859316620756203868667949),(103,84122639949876),(105,14020088496554443702318),(106,990909028627521670),(108,307045703327864347361570029600),(110,6936804518167793008680),(111,7969822190145161576488),(112,563016480183779380),(117,1751930493294796804),(121,1540282755446136839),(122,4612194981814827728934),(125,65288783381669163702583336),(126,1026937273473998889),(127,7969961814928219381907),(128,812186593374793230411278975046),(131,63144577091460592830125109885377126405),(134,3726683702385613094917),(135,122060287959172),(136,14093870979145124921388),(138,983018086707139706474528292868),(140,968374534258720808),(143,4464575966839457521689),(150,4612122919274396909628),(155,4784072012326248819193897434616068678057246724),(160,1720441585022017615),(161,1333122117302255623),(164,2454451367321917965016505239535641),(165,8322211925),(167,63140865403075486146672815893079564334),(169,1013430322749120654),(175,3800421137435417001991),(182,1153045214430617745),(192,8782592860015680197878226360614916),(198,37481164781358360641781780),(199,95118829191208),(200,95118829854760),(201,125905692565544),(202,911213334036886345598858813481),(204,10920963413135516311560),(205,101166680678452),(206,100616858026134),(215,15827698275141298602004),(216,3800277004653611393031),(219,27204041017110589860069415),(220,558480992504234021),(222,15385147562958229315620),(223,1333122117772058631),(224,933516806482952131245741875241),(226,1873559574641500228),(227,116551789518869),(228,1116994424627699753),(232,114858873898860501151326246),(235,10920927384338631565337),(236,3800484193329771479060),(237,544996581498593327),(238,8560118009300832780328),(239,72846340952451042572828712),(240,126037305659656299185086516),(241,170161290326055474581682402066177942913048),(242,8560118009300698333224),(243,13909299949570896601113),(246,220455974060076),(250,13578406981846893895725),(252,479133691420899604187727744184777600811014),(256,33853944789819433645621292),(257,16980295892),(259,8377397775154481537004558327554073),(262,1720571877149515823),(263,124825169935404168776982532),(266,1396146124410445839),(267,2535600808242131822202296369053714),(269,1022567792110830957768873287701),(270,8620969961437783543790998489710606),(271,4538331439929351585868),(272,115457027891610561595146302),(273,180326148710470),(275,14093870970349031899180),(277,544974042382540825),(278,4612194981816908390453),(279,37783101291040263431970857),(280,9482765964655509372982),(282,5192923322692341409210699690197045),(284,15237560097920403300371),(289,8117490733720175542417),(290,132503030833192),(291,132503030603816),(295,1878034033922203674),(296,4237642532548897465643873782153751877298593833),(297,1720442135448633391),(298,37481165029072832955850757),(300,1837518131426869265),(307,846777896022474804),(310,11363649242107861958661),(313,136903761068118),(317,12685000756),(318,4612194986215491715130),(319,62129319952471),(320,3925101316231391199927387162943050372797005848),(324,101717106917416),(325,101717107744820),(326,1015895),(327,101717107744808),(328,136901614297128),(329,7933059319581545537686),(330,37783396474979188746936364),(331,30528513198035832360173588),(332,986405427121127564),(333,4612231016112089391159),(334,1116994424628510773),(335,1116994422614433833),(340,1121528813467148328),(341,299612320325443395514253123604),(342,130870721258093759498174490),(343,999917878961578119),(348,4612231007314318417973),(350,1261037034399776773),(358,12819292332),(363,68727597539398),(366,13135468944695324999685),(367,767541866967975262277731500038),(370,101708315557912),(371,71334445664062866655125668),(372,7707625168553337184979891673219148),(374,567611759280568315637789917765512399757349),(381,31133049957863237821300743),(385,56494725421668678994313165067526389764),(386,30226466282644251840389124),(387,136904298946775),(388,14056914439506230026321),(399,224306412503116),(400,309515538814289072455305043993),(401,4612194981816639815757),(405,114858873898860501151326216),(406,1860047125753815062),(407,1711436586065436741),(412,77379554472072916932026528),(414,15385147569556373020692),(415,1878069770869030957),(418,13209409044479287631951),(419,210015110176847),(420,563016477566214189),(421,107599010086626322062680105),(423,1860055372493676623),(425,77380144799412321387192480),(426,224854020571180),(427,128452427041132916653998094),(428,31133049971380634846961686),(429,2556477959495976196166319759973382184010637838061922492441),(430,14094969864054763257903),(431,118761685901462),(432,136899398639657),(433,1477224662806241285),(434,1744948),(435,1085494518219399313),(440,1837530776884428881),(441,7647339995347678490483824565297160),(445,13577312605488041173069),(449,15089684372816524361732),(450,9187564039927376830671),(451,63140865400599605219497783656528166958),(454,114859316620756205881958445),(463,14351972260597132320786),(466,14094969864054763028527),(469,1477259850198581289),(475,13208364209366274596947),(476,210015110283311),(479,84629271732816998652125189),(480,7708078258234935648208631174995974),(481,210014103380027),(483,13577312601636193280037),(484,114860054490519156277485576),(498,8191178623127905370262),(499,828757999954894900),(502,1860040528415645746),(503,1015860),(506,1477234008655208465),(507,14429610036),(508,3394583760616229994504),(509,1657386792527913039),(519,1013431976378949785),(521,968374536943902772),(522,933444573017642698163785998361),(523,307042983687550624507871477797),(524,1261061223655587857),(526,544965793629282311),(528,55615199933282456183676980),(529,812119496700410920199153877060),(531,14648192013690632085522),(534,517290344743235862576666747429785711509575),(536,1697919188838514735),(542,1013432526134952140),(543,8264825944947502260245),(546,549495786166476847),(547,136903896260761),(562,5030572426814613989120105539313717),(563,126044426102868751072010293),(565,213861857525859),(566,1720555385951739912),(568,1477234009930588168),(572,4612235513113841410093),(581,12101528030948404568089),(582,1612345298024652847),(583,108209191496116877589159943),(584,1612345296145604655),(585,1261038133911388167),(586,5679218306691452141145179931344900),(589,124830151204892793897754711),(590,11363464594522804396052),(591,69822255308789218525503528),(594,11363433067675876794373),(595,132506789404712),(596,563016481458995308),(597,132506789388328),(598,34156213174254881670037540),(599,136905372803112),(600,968378385771470900),(601,11363757329598632009769),(611,1720443785253085252),(612,14020088513051010760749),(613,4021822604766240997454),(616,1396149973036736519),(619,119998431797099968281878534),(620,1720443783642538031),(623,54500639987081975215226696086614851593),(631,9187451426842921345172),(633,980563975631407979646650253380),(634,1153054010859307213),(635,123709488275639),(636,3300891426404963232919133374125981936946192388),(640,124830151204843860328374294),(641,309521583886077474325934825516),(642,309521583406480149405199949877),(644,4612194980714644938793),(645,9297717512285738139702),(652,558499136124125238),(656,1015892),(659,4237626200992595553741237472316102986059366404),(661,1876020),(662,1477236208819298311),(669,544961945942671368),(670,8707655931444088414269),(671,33854018585813373099032620),(674,115456991115233048730009647),(675,1711436584052023349),(676,1860053720004730927),(679,990895282383364229),(680,846779399838072836206316535812),(683,54500619704674185173682656166128697360),(685,14942425716185121939526),(686,14905532228035420807221),(687,15385147558008279416877),(688,2454424132036148023459076066451460),(689,963886880704634934),(696,422001315939128672972454930653902396399620),(697,3173159765939943784452),(702,80274080735272),(704,213856219611140),(705,2039932),(706,216055242866692),(707,218254266122244),(708,2140029502323630850052),(710,222652312633348),(711,3318039),(712,224851335888900),(713,136901614297112),(714,3481969),(715,1333091880732508185),(717,217707194990636),(718,3547445),(719,126033542186047456325828627),(720,30528956027997584833716241),(721,495449840583925815),(722,14094897806459651350560),(723,37783101318059662709833774),(724,3800484189479467655209),(725,213858904293420),(726,216057927548972),(727,28715309021635663869960236),(728,20771641885502098480742676638441218072),(729,3252501),(730,8782592879964727172010425767436313),(731,15385147558008749203492),(732,3186967),(733,119997324825804764625444868),(734,3252503),(735,1950088878778253332),(736,76473450434700800018735264),(737,6287754969798997359895814036709397),(739,866660789736636187310775975956),(740,2951794321361308123144),(741,544953148775759889),(742,3547417),(743,299615645461923311531780677652),(746,828746454143213701),(747,141303419248764),(751,3318049),(752,3350817),(754,3219749),(755,3252517),(757,3350821),(758,6287762396230307252567783200038930),(760,3252519),(761,128461577598983638876569647),(762,945823973078423576891189862444),(763,1860053723226325039),(764,3800484190580992426020),(765,3481897),(766,3547433),(767,544968543952085028),(768,12618969110134265290759),(769,7707625168251068809559891589423157),(770,567647818768660226883586153068316397576233),(771,222105241501740),(772,544968543817842708),(773,216060075294796),(779,3350833),(780,220458121805900),(781,222657145061452),(783,126035128844769811512074265),(784,68628656840651636662133108715886927942),(786,46524744597911078789874643601442652178),(787,2454451365810354965710288206430233),(788,1745016),(790,549495783079452719),(792,93097618525725993520513029),(793,3547447),(794,227056735150159),(795,14647120165776485146642),(796,14757823148216879308818),(798,8458066892923630353929916713107506),(805,3187015),(807,3252549),(808,3318085),(810,72846303851798961427906600),(812,3252551),(817,1387177408666705940),(818,3481929),(820,10920936384940078211079),(821,218259904036963),(822,217709342736460),(823,224307217989731),(824,222108194734179),(825,1878068121400131634),(826,1896082519909613618),(827,3318109),(828,13909227876031792357381),(829,1153060607929024727),(830,3318111),(831,762589200042650530363560067078),(834,4612194984565821653040),(835,55617339989817375044288552),(837,10330568524684251570196),(841,1477242804882317329),(843,3514711),(845,544968543952085012),(846,63478101034983042300718225113410388012),(847,2039910),(848,9187564039927511048352),(849,846844682422695425171765239833),(850,1787976885586771972),(853,8117540287060441727037),(854,544997684566949905),(855,28715198332165122271887366),(856,973113962778555630047434473512),(857,3542202753600629358668),(858,3514721),(860,1477242806694608904),(861,933437316990609071593490685972),(862,56830744057007139340762399376601849881),(863,31131979875570177766735876),(865,544994935318478933),(866,1040450275608289415),(867,3481957),(869,1387137824704372755),(870,309519165776170312837313724457),(872,69521425955105634350530710),(875,14648255082228632199177),(878,1787959290313760772),(881,210013231210558),(882,13577312605485356417069),(885,7748766871445798781374069129822252),(886,12618036870511105089543),(890,1860053722890649650),(891,16980336855),(893,76473449966261008769392665),(894,1657386790648520749),(897,1715933587817988144),(898,3173083187703512612868),(902,37480722248671019093557292),(903,15090697706923012390937),(905,1477242804748034053),(908,812181757523940812705887592453),(911,1261029338288168967),(913,119990351956544902012280852),(918,51177813438531432247532521661913006084),(920,15385719589930699235381),(922,3800484194429753286741),(933,37782363340203724858834988),(936,13208377720164619575337),(942,881516675298186882426222067716),(944,1720442135448969310),(945,4612194985664729186352),(985,8215222669483448878810430521417749),(986,544958097047887892),(987,1540287703718486098),(988,2072660),(989,210015110283326),(993,3416421),(994,34156213174253781957345348),(995,11363577188362718978073),(996,11363577188362450542617),(997,3383639),(1000,3416445),(1002,37783433354953239219109968),(1003,4612172460519766794272),(1005,31133049971388881184170004),(1006,693273625967052098186632232985),(1008,1396149973036736534),(1009,1531274456680013844),(1010,3383679),(1012,10268893316),(1013,4612194984565821636688),(1014,136901614051368),(1015,6004321182253595136336352428212229),(1016,141303955292256),(1017,8302007711854148894856),(1020,68727597809726),(1021,544997683829129248),(1023,3800484193329906098217),(1026,3137889),(1027,36876406926330942429200416),(1028,3800421139085556629524),(1029,37783433282871452972195881),(1030,10805780576),(1031,1657386790648389669),(1032,1657386792662171725),(1034,3416405),(1035,2072696),(1037,124825723405301818104922116),(1038,101708449775640),(1039,101712878960664),(1040,210015110414430),(1041,130879428305966674848686121),(1042,103374594981762691779411975),(1044,15101255833),(1046,16980279383),(1048,69521204589642911155667092),(1049,4464494904795078238233),(1050,139103254085716),(1051,210015110414398),(1052,4612194981816908087334),(1053,139103254085719),(1054,544965795038658580),(1058,1387138925356941332),(1059,12101424437709265641493),(1060,3320765255823988736044),(1062,972861642084778119),(1063,1720437186975481918),(1070,3514709),(1071,881490688558545325554251046980),(1072,188022595969046),(1073,123709488152729),(1074,3383655),(1076,210013029621815),(1077,210013029646387),(1078,84122639843460),(1082,100615582834820),(1083,563017031751532604),(1084,1391681012522254396),(1085,117108257235078),(1087,208915598770236),(1089,1540282755446136851),(1090,1540284404713799750),(1093,33854018585810625662386222),(1095,36876406926329292692013126),(1096,3449161),(1097,3579091739247529984008),(1098,3579091727149680435208),(1100,1396146124611772457),(1101,1387141674270367780),(1104,1531277205727518788),(1106,11437373169107428777991),(1107,1396149973036736550),(1109,26297162157928486757777430),(1113,1531278304836354068),(1115,15301517381),(1116,562197980030386906648231665141501491560452),(1117,1585329197751697440),(1118,122060220711095),(1119,3514697),(1120,2039892),(1121,1477224662940590105),(1122,1531279404817883156),(1123,2039860),(1124,1531279404817883218),(1126,102767107202246806826565652),(1128,136901614297140),(1130,11363649245956488470569),(1134,115465919294318281243713614),(1139,12101573072442370629657),(1141,11363577185613537116185),(1143,11363577184513824161817),(1148,1477236209624916038),(1150,26297272838395678129823769),(1153,1540284404713824326),(1154,29319845718424221567590425),(1156,114861087508186733451255816),(1158,283758665985802284),(1160,402914927172199259859320345741439292030982),(1161,1396146124611698710),(1162,940872212330945712486284378172),(1163,1261030437799796758),(1166,10920927384338228887577),(1167,10067542163),(1168,14295687315),(1169,127005875298344),(1170,127004800630824),(1173,14020088513050473570349),(1174,13909353997715435724841),(1175,33854018585804027250196524),(1176,114860939934234693262360653),(1177,15053106167432971141196),(1178,1531349223336460308),(1179,10330415394599735599109),(1180,115465919339359775612452942),(1183,115465919294318281243648078),(1184,4095641104608263618604),(1185,13209409044479287418887),(1187,31133234447846164322787348),(1188,158880638222340),(1189,1787976884513071108),(1191,13577366650331427348521),(1198,1842001386330562566),(1199,68727597662268),(1200,1878056576125411364),(1201,544992186069606422),(1202,68727597678654),(1204,13577312604388663336997),(1208,124825391345890242318245897),(1209,131956831166551),(1210,1787958190802116614),(1213,309513120224451282288920018948),(1215,1585320401255964704),(1216,767611684168060962188527058950),(1217,13429734148748914237484),(1218,126035018155287723565793317),(1222,1477227411719389189),(1224,1318928),(1225,1333091880732491801),(1226,111225344823614089892069413),(1228,4169450606049742061616),(1229,1603340847884836949),(1232,1333088032240345093),(1233,1711436585461653564),(1235,274751466596843564),(1236,15302434957),(1238,68727597793372),(1239,1711436585461653596),(1240,210014908588079),(1242,1477234008655077393),(1244,33853944789827131569438764),(1247,4132331908230449299472),(1248,13134568224769045602309),(1249,1720437186572705854),(1252,14363033721),(1253,167681563672652),(1256,1612345298024325127),(1257,1612345298225864751),(1258,1878069770868924493),(1259,2662705),(1261,16980295801),(1264,1603340847884836932),(1267,68727597793340),(1268,115464148451927597030752302),(1269,210013029638203),(1271,66525822746632),(1278,1531292599561445461),(1279,15237433991081509568534),(1281,180333127974920),(1282,841828244438998068338845384724),(1283,222657614962764),(1284,217709812637772),(1285,14967038156),(1290,1612349146650828807),(1294,1603350193599430733),(1295,51509674068472335329081600336944316420),(1297,936845489315389576),(1299,12544240884268098854917),(1303,210014103363639),(1304,617059675913371665),(1306,123709353918617),(1307,1035946675980648582),(1308,1612350795918622799),(1313,100615448576132),(1314,945820345636827898755808682028),(1316,1842020078028251140),(1317,846779399948766841137961050116),(1320,1477242804748099601),(1322,1540298698364862486),(1323,1769943792292634630),(1324,10920981420936486133777),(1326,1603340847884836900),(1328,12617964804669589348377),(1329,544986138151632964),(1332,1387141674270367764),(1334,233650919079944),(1336,1585335794821341216),(1337,15385134050509878386741),(1338,8302034751044568457297),(1342,1297059234885861385),(1343,563016481458937918),(1344,120411020517526),(1347,11953940565911451246596),(1348,1333091880732368901),(1349,1540287703248216083),(1353,3320765255824324354092),(1354,2072628),(1355,114860054490519156277485638),(1357,517280375533267470266346813816649917022214),(1358,14020088513049064284205),(1361,1387137825576951828),(1362,107599010140683813456879657),(1364,1697925782686834733),(1365,27204004159657838140555282),(1366,1860047126156558374),(1367,1720443784515035223),(1370,4464566959640202780692),(1371,1585320401323090000),(1374,1711436584253612092),(1377,13134545706773861802025),(1378,14429642806),(1379,4464494909193460293657),(1380,1657386792662171745),(1381,1396149423549374502),(1382,1612349146651181143),(1384,218254735982601),(1385,970638686314141785788682256390),(1387,68727597293607),(1388,1540287703248683030),(1389,1603343596529541197),(1391,15385147574503101579341),(1394,14094789720068594458692),(1396,1585320401255948368),(1397,1657386790648406055),(1399,3505273228957730586668),(1400,123709689569425),(1402,871547570167862391244243435552),(1403,30829305680793252013326340),(1404,99143944944950097314693188),(1406,1657386792662081584),(1408,11363649243207575085076),(1412,3542193746401240399948),(1413,3542193743102302847003),(1414,6247229764068414440926157362896902),(1415,1697924137312157775),(1416,193520556802127),(1418,1040450275608043655),(1422,14899962069),(1423,16644751572),(1424,1396149423549374486),(1425,11437373172956055117849),(1426,563016480385065022),(1427,10920927384338698674184),(1428,68010194893611054184792209),(1430,11437445230550093045801),(1437,12618009843414642122777),(1438,99143871148965503038455812),(1441,15385134050510213914643),(1442,56830784599541310205998015192580136964),(1443,9445746397715535364256),(1445,7707625171273014369666845796319276),(1446,8302007711856162185352),(1448,846784538363160590171068751897),(1451,93696326087413858203639830),(1452,1711436585126027349),(1453,14020912673427523215380),(1454,37783027504065619404734508),(1455,27203708975707365537128454),(1457,1612350795918647383),(1458,13209409048328652177495),(1459,1585329197751697495),(1461,11363649245956354228265),(1463,51509674068472335439780080278497861653),(1466,1387177408666705956),(1467,1720442134777831503),(1469,188023401308247),(1472,10330559500991047294984),(1474,13134536697925339521029),(1476,12987985061900783452168),(1478,222657547345936),(1479,558479892791304238),(1480,11363757346091709145113),(1481,14020088513050138288205),(1482,1010270297401675909507230244912),(1485,1585329197751713884),(1486,10920756244804012417032),(1488,1711436585126060123),(1489,1711436585125765173),(1494,1720443784716410974),(1495,1657386792661942317),(1500,30829748429675369062522886),(1501,309519165997571786765207502926),(1502,13909408048608216727629),(1504,1657386788433747985),(1508,558479892791279660),(1510,4575076290595490553900),(1514,10330568516986596392967),(1517,1012738319093439253095324467204),(1519,210015110160455),(1521,1783487578738401321),(1523,1783494178157273166),(1527,1819484489450373164),(1532,101167352086678),(1534,37480722248671019093499948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695955 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbe271823315f9 0x13e13081b904c5 0x26e432882e315c9 0x2dd45b586d902fa) (w 0x92c5d182b50382 0x1f44385859d03d2 0x22fc37f87e50e02 0x100420485430e12)) (q (w 0x1f6012877880df 0x1d2041c9d101f1 0xa442a0407582ca 0x64c173847e810b) (w 0x169a043c245099a 0x1374342876306da 0x58c08280de8123 0xc9204ec3dd0fda))) (q (q (w 0x110c0b384f50b82 0x101c3c340cd8aee 0x146c46080f78efa 0x3de07b87788213) (w 0x9a41488ac517f1 0x198c15b88488277 0x2ebc34e414594d2 0x188c3f28595145e)) (q (w 0x6c44ae81450c3a 0x113c226824909ba 0x102418f85430c5a 0x12720a2c435085e) (w 0x23c18b4147856e 0xdb417783570476 0x2442d588490c1a 0x1c94448872709ba)))) (q (q (q (w 0x2a8c381408f975a 0x23a048c4bf1256 0x1cac2ce80910cc6 0x23e2a184dd175a) (w 0x54617782f716bd 0x1e120aac01b05c5 0x2fc13141098212 0xd8a0aac2e302aa)) (q (w 0x1fc433d416585b6 0x1e141ec844b0f0e 0xc240a741738212 0x7143e286cf13a6) (w 0x11a425b80691332 0x137428e877f116e 0x150c00487810f06 0x147c3bc840b0806))) (q (q (w 0x1172034c78502e6 0xc1c192838b0886 0xf6403483850af2 0x1a61fe81090f0a) (w 0xb2410a8aeb0439 0x5ce43c8a688213 0x65e15a82b70b35 0x26e20d8c9bf03a9)) (q (w 0xec42aa839505a6 0x6ce40a87d1075a 0x2ab20dcc033062d 0xf445e41bb8a26) (w 0x344033403d82ae 0x2ddc4028b1081a3 0x65c0a184d682af 0x6cc2fd855904ba))))) (q (q (q (q (w 0x18ac31788150fa2 0xfe40dd865e8287 0x159c50382d307ea 0x1f520ddc37f00ba) (w 0xdfc0dd88931306 0x169a0ddc54300ba 0x45c01e41c3856a 0x69410681d4807b)) (q (w 0x26bc18487ea834b 0x1dfc3c084dd096e 0x1e0c3c380090a3a 0x71640b878500d2) (w 0x8e42f98663143d 0x219406185430492 0x5ac19c88628397 0x281c1b88322839b))) (q (q (w 0xc843bc41cf885e 0x1dfc234851f0e7e 0x1e1434f851d0b06 0x91c25a853c83df) (w 0x1cbc09d899b0ab2 0x5dc4da86c70e36 0x764330868910ba 0x30c45b8731118a)) (q (w 0x1dac2a1851f0ef2 0x153434f873f0efe 0x71428e81ef0b06 0x72a09dc0690f0a) (w 0x1a0c344859d030a 0xec414b862b0d1a 0x30c45b810d0c3e 0x1dfc234851f0ef2)))) (q (q (q (w 0x24124873f0f02 0x43628d87870a3a 0x1df43b585790109 0xed409d810d04e6) (w 0x1e140e284af00d2 0x2141b08784810b 0x13140ae87d6810b 0x177c36d83270376)) (q (w 0x181c1aa842b1416 0x2cb416282c70da2 0x18b40ab814302c6 0x146c3c385431016) (w 0x13c412481a90b52 0x1e0404e811b07ba 0x147c3bc81050012 0x2dc0b484ee821b))) (q (q (w 0x5fc2d081d90e5e 0x4343b5851d0efe 0x1e041ee851f0ef2 0x73204ec09d0012) (w 0x1df422383dd0af2 0x1e140e28085013a 0x2194310406980d2 0x2122042c2f309ba)) (q (w 0x1c742ce86630122 0x10e44474091829e 0x198c165409d85f2 0x1eec52580bf14d2) (w 0x43630c86450772 0x1f943dd83b91219 0x2d0c50f413b886e 0x21a40658631090a)))))) (q (q (q (q (q (w 0x1f442a1824904ee 0x222c41041439042 0x5a6491819c82af 0xe6c2cf83f1027d) (w 0x7b430385d30b1a 0x19e033812e827f 0x2f22097c5b70cc1 0x248c142419d8dfa)) (q (w 0x248403341bb851e 0x36c147810302c6 0x1fc06880b080cf 0x1fe1f0828f02d6) (w 0x1722068c4690efd 0xfec424410380be 0xad415b81ad0de6 0x6bc20584030aa6))) (q (q (w 0x3bc4a388fd1156 0x6be17983930492 0x1dec00489730ef9 0x37a0e2c0690f0a) (w 0x13ba07dc16301f6 0x160c3c241cb82c6 0x2440e18172839b 0x13742178435028a)) (q (w 0x150c316837d0646 0x2cc200808e8123 0x18b41be83230122 0xad4097408f8a86) (w 0x12fc2d3818b0202 0x5443f585e90c9e 0x10d40a28a071412 0xdf4191822d085e)))) (q (q (q (w 0x24605f85430c5a 0x48c4488151062d 0x2cc40387250802 0xc8c0478091175a) (w 0x1dea047c37d0a86 0x1a7c3c2409180d2 0x169c37488108167 0x219411b82c71526)) (q (w 0x1b3407a84370872 0x1374117862d0ea2 0x3d617981a90a86 0x6ba080c6290ef1) (w 0x1e1434f876b0186 0x48e0e681010122 0x494093805b02c1 0xc7c2e285e11492))) (q (q (w 0x4962a1809d010a 0x49432f80551319 0x102c1798393010a 0xa44061844b0806) (w 0x1f8c0428682824b 0x48c09282910186 0x71408080910d3e 0x1fa2091c785039a)) (q (w 0xf8c06f80fb01ae 0x71440f81670e7e 0x1aba06bc1230f0a 0xe4c2a1827f013a) (w 0xbec1ac87db01d2 0x24434f80c30726 0x35c08081cd0f0a 0x1a7c07a876a813b))))) (q (q (q (q (w 0x1f8c53a831681bf 0x72c5a680b7008e 0x214215865f0d06 0x164c34f82f304fe) (w 0x37c39f817107c6 0x1e14034809d0ef6 0x35c08081c5039a 0xa6403a40858f06)) (q (w 0x27fa039c06b00e6 0x10cc3e5832d16a2 0x18cc3948142813b 0x1a4434b85c50c3a) (w 0x3bc59d809d0d32 0x1d4397409d8c5a 0x27203ac04700b6 0x2fe204ec5430866))) (q (q (w 0x15f412381e50d0e 0x44c039800a81af 0x2484397899101ae 0x38c52180d680e7) (w 0x1ce490872f00e6 0x10cc02d815b1129 0x1cc004878105e6 0xbcc04e876b0522)) (q (w 0x243c08085095e 0x1de43be80910f0a 0xd4c2304073839a 0x1de41ef8167083e) (w 0x1e1404280730af2 0xadc0d6813e80e7 0x22ac34882db056a 0x251c56c880911fa)))) (q (q (q (w 0x3bc061814b05e6 0x1e041c9824902be 0x2443b587850012 0x25c4536409d80e6) (w 0x11a4341868905e6 0x14743bf88b7126a 0x243c0809d04d2 0x1cc06183930f0a)) (q (w 0xdbc5f340738122 0x205433287e31186 0x1843db86910d2a 0x3dc482406182c2) (w 0x2cc17982030ef2 0x112c03486290122 0x2dec1a2831e813b 0x4ac2e287cb10ca))) (q (q (w 0x35e179805f0206 0x161c2ee82f300c1 0xbec16d859101ae 0xb4c1ac80e90726) (w 0x2cc3bc80c30fb6 0x274416878700e6 0x802030c6290122 0x151c54e855509b2)) (q (w 0x1a5c3e88adf0e52 0x13c448185430d22 0x52c2038393010a 0x1ce08080690ef6) (w 0xbcc03984330e69 0x52c20387850d3e 0x1ce08080690ef6 0x1cc3be82a90e7d))))))) (q (q (q (q (q (q (w 0x1ce0308785010a 0x4da042c51d0f09 0x17e436086c90356 0x2b0c23480bd018a) (w 0x1ffc04b82d902fe 0x1e1434f80850efe 0x1cc3bd81010296 0x1dfa030c06900c2)) (q (w 0xb2405540698a52 0x161c0dc827680e7 0xb242cd86dd15a2 0x924032837d0292) (w 0x1c2445f870b0c66 0x1e0c042c0610a6a 0x98405c889b002e 0x14d4124870b0b3a))) (q (q (w 0x18dc279409180c2 0x1024200807108ea 0x9244af89e70a86 0x1c2445f86ff0fca) (w 0x14d4385859d1136 0x614048409780c2 0x14d4385859d1136 0x1cfc3be806900c2)) (q (w 0x1c64032807280d3 0x22fc385859d0292 0x1e0c03085350e12 0x1674124826303f6) (w 0x1ce03085350e16 0x16541be86fd0109 0x2fc03085350e0e 0x2463c180858172)))) (q (q (q (w 0x86c155407380e6 0x27603085350dfe 0x1df2055c0331679 0x6d4565407380e6) (w 0x161415d85ef03d6 0x2d5c07580e70c76 0x2ee42dd40b383f6 0xad42a48197017b)) (q (w 0x9b40fd80b30a86 0x1bfc124849304c6 0x1c2c2ce85cd0c66 0x244062c0610a6a) (w 0x2f42cd407380e6 0x1ce039877c8123 0x18cc12481db0211 0x165437f87e50e16))) (q (q (w 0x2f603085350e0e 0x10242008b0f0c35 0xad44d784b70c0e 0x35e38087d10a86) (w 0x1a603480730e7d 0x9843c48017041d 0x1bfc12488331136 0x18429a870b0b3a)) (q (w 0xa405e804e80e7 0x1e241be8149010a 0x1674124809d0f36 0x18400985350e16) (w 0x1a4030801300e6 0x10ac1ca8a448053 0x59408783af06ee 0x7ec2b0800d0032))))) (q (q (q (q (w 0x1f2447780c50f2a 0x1e8c3c5843f002a 0x1c2c2ce82490052 0x1bfc3f28701102a) (w 0xfa429a8709117e 0x36030852f00d2 0x1d0400a80250e85 0x184034800d0e8a)) (q (w 0x13745d78a1e801b 0x17cc2ca837d00ca 0x1c1c31986ff10ca 0x98405c889b002e) (w 0x92429a870b0b3a 0x1b742e8402580c2 0xab421787e1027a 0x18cc2a58869058e))) (q (q (w 0x98405c889b002e 0x1e0a014c2490b3a 0x1940ce4025804a 0x17cc2ca808f06fa) (w 0x18cc37f88650492 0x18429a87070e16 0x1b745c48a08809f 0xe84027878280cb)) (q (w 0x4c4e44025804a 0x960308025009f 0x2e450f81fd12d1 0x92444d8261002e) (w 0x9242f9818c80d3 0x1c1c385863310ca 0x1bfc3f284dd145e 0x552039c0610a6a)))) (q (q (q (w 0x12dc2a98a510b9e 0x2eb42548161177a 0x22fc39180730a86 0x16742ca80690e12) (w 0x181c2ef859b0c9e 0x17cc3f284dd145e 0x18cc37f88650492 0x18429a87070e16)) (q (w 0x9242f9859b12ea 0x2854383870b0c66 0x1f9426e8a2f10ca 0x1ce03085350dfe) (w 0x1cc042c1f70dc9 0x13742f98a2f00d2 0x18cc12480250f46 0x1f94432870b0b3a))) (q (q (w 0x14d438385950dfe 0x2eb2006c061001a 0x3439f4025839e 0xc5c01580f8801b) (w 0x21ac5688433024e 0x16742e68261049a 0x22fc37f87e50e16 0x1841be85350e12)) (q (w 0x8ec5ca40698b7a 0x2e2435c815b011f 0x186c03480b915a2 0x243430686e31386) (w 0x166c30383550b56 0x1ad445f86ff0fca 0x14d438385950e12 0x8ec27f406980c2)))))) (q (q (q (q (q (w 0x2be438284750832 0x1c2445f870b0b9a 0x183c1be87070b2a 0x2c3405ec5850cae) (w 0x98405c825f002e 0xe7a06fc70b0b3a 0x178c235867315d2 0x2ba44e540e38316)) (q (w 0x11cc27f86730476 0xc420c82d508ea 0x37c02686b9062e 0x1c1c2ca88bf0b9a) (w 0x98400b80b901c6 0x1c2c2ce87c704be 0xdf4034854b0496 0x14d438087090d6a))) (q (q (w 0x10d42b4403180c2 0x102408640df89c2 0x10cc5b3828d025a 0x1a42a580df0062) (w 0x1f943e5870b0b3a 0x14d438486b50dfe 0xc7a018c37d00c2 0x16542c88b0d06f6)) (q (w 0x2e412f80170e0e 0x37e385859d04c2 0x13435c847517f9 0x14442a1825f01be) (w 0xe94564842f086a 0x167401884e300f6 0x22fc37f87e50e16 0x14d438385950e12)))) (q (q (q (w 0x1e1a018c37d00c2 0x1dec00980f58a4a 0x24ac07dc28d00c2 0xc4407825f0a22) (w 0x1c043e8870b0b3a 0xdf429a87070b2a 0x192c2f1403180c2 0x154111818b05fa)) (q (w 0x173409588bb01b2 0x1c2435a88bf0e16 0x6c35c410186fa 0x23c57c401b80aa) (w 0x404325861102b6 0x142f185eb0bce 0x4c1d080e30316 0x165435a87010ef6))) (q (q (w 0x1384271837d0e0e 0x1c2c2ce82630036 0x18429a8709117e 0x8ec30b865c800b) (w 0x12e447c84ff05fa 0x22fc31385cb01b2 0x14d438385950e12 0x1384271837d00c2)) (q (w 0x1ae4056898480ab 0x265457c408f824e 0x19b430a86590476 0x4840578adb0c36) (w 0x2f402a815b011e 0x165438087c30b9a 0x1384271837d0e0e 0x1c2c2ce82630036))))) (q (q (q (q (w 0x18429a8709117e 0x134015831680ab 0x1c2445f870b0b9a 0x1b8c02a80048057) (w 0x152c15082a3054a 0x1bfc3f2828d1792 0x1c1c2ca80310dfa 0x18429a837d0056)) (q (w 0x2d2c57c400589c6 0x243432c86e3164a 0x142a182b5032e 0x1c043e884e309c2) (w 0x1c2445f86ff0fca 0x16541be80310dfa 0x1603085350e0e 0xcc42f1864b15f1))) (q (q (w 0x108a02ac70d0316 0x6c02a837b08ea 0x10bc21a851104c6 0xa345e4807b074a) (w 0x1c2445f870b0b3a 0x1654564837d0dfa 0x1bfc3f283c30e0e 0x243200dc0610a6a)) (q (w 0x1562a18837074a 0x1f9400283c30036 0xdf401886fd0dfe 0x18429a87070b2a) (w 0x1b8c1e48848800b 0xad40cb890d15a2 0x138c27080fb0a86 0x1bfc3f287010fa2)))) (q (q (q (w 0xc437e8709117e 0x14d4383859506fa 0x1600280b900c2 0x281c325833115f1) (w 0x1ec31d863f086a 0x22fc1468bc90576 0x16541be86fd0e12 0x15403085350e0e)) (q (w 0x1bf40028ac90786 0x1bfc3f2837d0062 0x18429a87070b2a 0xc5a002c00d0f06) (w 0x37a00dc2f7009a 0x92c3b08b77085e 0x1bfc3f280690a96 0x165426e8baf0862))) (q (q (w 0x22fc1be801b0e0e 0xc603085310e12 0xf0c5e4890d14fd 0x13742188baf0062) (w 0x165437f87e506fa 0x1e0c03085310e0e 0x1cfc3be800d000a 0x245c03287fa800b)) (q (w 0x1ad445f870b0b9a 0x3602f85370e12 0x167431980290045 0xc6292807c8047) (w 0x243412881070609 0x17f45cd87bb0802 0x1ad435c870b0b3a 0x1c1c2ca894f005e)))))))) (q (q (q (q (q (q (q (w 0x1c043e883c906fa 0x239c5ef854300be 0x1bfc3f28709117e 0x276a02ac0610a6e) (w 0xc603087870062 0x65c27c864f02a9 0xf242da8023056a 0x1c6400680310a86)) (q (w 0x16742fe85cd0492 0x1f9438087d10e16 0x22fc02f86b90dfe 0x1c1c2ca802f0e12) (w 0x1dea006c0610a6e 0x1541ad842b117a 0xc42a1809f0792 0x1c2c2fe800d0ed6))) (q (q (w 0x1c1c2ca87010fa2 0x239c175805f0d72 0x1429b8709117e 0xdac46e400580c2) (w 0x282422b84590822 0x257436e86a70dce 0x245c20e8b890186 0x1bfc3f285cd0f6a)) (q (w 0x17c38486b5117e 0x1c2c2ce8249094a 0x1e0a006c0610a6e 0x30c41a4005800a) (w 0x1df2011c0610f6a 0x2ac0e94005800a 0x181c12e86510b1a 0x1c2c2fe854710ee)))) (q (q (q (w 0x1c2445f87010fa2 0x94a017c0610a6e 0x582018c233173a 0x198c02ac5ad0bb6) (w 0x1f44495859d0186 0x17c2a180310e02 0x1c2c2fe86ff0fca 0x230a032c0610a6e)) (q (w 0xfac0a88b09068e 0x1ed406180b9005e 0x1f9438585cd126e 0x14dc38488bf0dfe) (w 0x1a62a1806100be 0xaf2002c0050e7d 0x2b4a03dc00301f2 0xaac077841d14ae))) (q (q (w 0x582047c0610492 0x2a5c549409f9292 0x295451c83991256 0x3bc59186a314c2) (w 0x1c043e8870b0c66 0x22fc37f88650f96 0xbcc03085310e12 0x2be05280048157)) (q (w 0x30c2b080c50f91 0x14c4385859d0ef2 0x1e43c040bd80c2 0x1de412a80bc80f3) (w 0x2bc002807900c2 0x2bc404c8324815f 0x2be057877a8133 0x14052852301f9))))) (q (q (q (q (w 0xf42057c0af0ef6 0x2bc3c340bd85d6 0x15241e08090815f 0x18cc37f841d077e) (w 0x24ac385859d0b9a 0x14c438087d10a86 0x1c4c0b040df80c2 0x181c04885df0032)) (q (w 0x173431986630926 0x1c2c2ce8709117e 0x1bfc2a185491552 0x2e3207cc0610a62) (w 0x2bdc2ae80330092 0x2e408e891304ea 0x150c2a480f9017e 0x1c2445f86330dfe))) (q (q (w 0x184298870b0492 0x124c15b80908093 0x16742e6863314d2 0x3e6052877a8123) (w 0x2bc00280df00f1 0x2f7c3a5830281bf 0x1a4c0b283a50056 0x1bfc3f288150702)) (q (w 0x1c1c2ca8709117e 0x1c043e885431256 0x1c2c2ce80c30cc6 0x1e2015c0610a62) (w 0x1422580df0092 0x8aa06fc77b015e 0x107c1d982d1017a 0x30c072877907aa)))) (q (q (q (w 0x17343da8129016e 0x17c03085310e16 0x17343318494817b 0x69c16f40fb8b3a) (w 0x47448982750302 0x92425280fb0172 0x19207ec59d0c66 0x1e4002402b8056)) (q (w 0x1c043e8892b01fa 0x1bfc3f285430062 0x14c4385805f0bfa 0x96c1f6406580c2) (w 0x2cf4019840d03a6 0x193c33585870cee 0x17f437f859b0c0e 0x14c438488bf0e16))) (q (q (w 0xbc05c805f00c2 0x1c043e883c91256 0x14c438488bf00be 0x2f2080c0b900c2) (w 0x37c057800500ca 0x2f6294879680cb 0x30c05c85270f12 0x173449b87b50252)) (q (w 0x1f0c385859d0bfa 0x18429887010fa2 0x24ac02a410380be 0x18429887010fa2) (w 0xad428480bc80ab 0x28c015878900aa 0x1bfc3f280310206 0x1c2c02f85430bfa)))))) (q (q (q (q (q (w 0x19403087990a62 0x2bc002844b01be 0xddc10f884e80ab 0x10c404a854506da) (w 0x992032c6ff0fca 0x1eba04acaa3078e 0x1f0c0fa85250a52 0x14c438385950e02)) (q (w 0x24342b540a380c2 0x44413085110496 0x1f94385859d00e6 0x137403085310dfe) (w 0x184225853100ca 0x2be292850a80cb 0x30c22580730a31 0x71c04a406580ca))) (q (q (w 0x167403280850146 0x14c438385950e16 0x15400284dd00c2 0x10c4186849080cb) (w 0x198c0958073121a 0x2194385859d0b9a 0x150c4958a7f0dfe 0x18429887010fa2)) (q (w 0xd1c26f8316810b 0x1c2445f86b302a2 0x2ef437f87e5175a 0x12a425b85310a86) (w 0x2e4061806109ba 0xc343828128812b 0x2434218849105ee 0x1cc04a8abd056a)))) (q (q (q (w 0x173404280bf0172 0x2eb453f88650e16 0x150c49586ff0fca 0x18429887010fa2) (w 0x1ee03d818a810b 0x176c2ec85e50b72 0x145417b816104c6 0x10c424684910702)) (q (w 0x29fc4328073121a 0x1c043e885431256 0x21426e84a9096e 0x167433185cd0dfe) (w 0x28e03085310e16 0x12441c082f7013d 0x2af415a890d0862 0x28c05f80b9012a))) (q (q (w 0x150c495808500e6 0x1c043e88a7f175a 0x14c437f87e510ca 0x14225806500c2) (w 0x198c486407380aa 0x184298870b0b3a 0x2541f5802e810b 0xac04280bf0172)) (q (w 0x24ac0188bbd00d2 0x2eb408f854309ba 0x1f4438585fd14fe 0x2a9402f86ff0fca) (w 0x18429887010f86 0x14225807300ca 0x54c04c402b80aa 0xa3401540558102))))) (q (q (q (q (w 0x17c43f7858680cb 0x257c5dd89e680d3 0x14c437f8635002a 0x169c216407380c2) (w 0x16c34983a50792 0x1f9438087d10702 0x165438488bf0dfe 0x150c03085310e0e)) (q (w 0x35408980548103 0x107c490857d02da 0x1dac4c8872f0af6 0x4ec03982b30102) (w 0x112c297863516b6 0x5438087d10dfe 0x1c2c2ce86630a9a 0x18415580610a62))) (q (q (w 0x15603080150ef2 0x2f8c0b08bc10b2d 0x165438585fd0b36 0x177403085310e0e) (w 0x2f5409380e900d2 0x17c3da81470d16 0x17f42e6844b00aa 0x14c4385859d0cc6)) (q (w 0x1244486405580c2 0x1843318a7f16b6 0x1c2c2ce87010fa2 0x14c417986ff10ca) (w 0x19402a80ab00c2 0x23a02ac02b000a 0x14c438586330092 0x1a9418a404980c2)))) (q (q (q (w 0xf02034c3050cda 0x1f2c430813b01da 0x1a2039c5431256 0x20603080150792) (w 0x19b42cd84bd06b9 0x16740268ad10782 0x165437f87e50e16 0x1f442a1892b0e0e)) (q (w 0x21603085310e02 0x2141e482e90101 0x1c2c2ce804900e6 0x1c2445f87010fa2) (w 0x1bfc31a8543002a 0xfb2024c0610a62 0x4043d9824b0ce2 0x543e5802f0102))) (q (q (w 0x24ac31a80b9017e 0x17f437f87e50062 0x1f4402f83c90e16 0x1c2445f85430e02) (w 0x53a039c0610a62 0x12dc293875d1742 0x17c01883c900e6 0x1c2c2ce85fd0092)) (q (w 0x1f2c38087d10f86 0x2fc38488bf0fca 0x1bfc31a85430172 0x1422580610a62) (w 0x16015805500ca 0x2dec16b84df0101 0x1f442a1863516c6 0x1c2445f87cb0e02))))))) (q (q (q (q (q (q (w 0x1bfc43282f3002a 0x19400280610a62 0xac02a80bf0172 0x105423b40058f06) (w 0x226407e402b83ce 0x18429a870b0c66 0x259429f87f88063 0xde41894049921a)) (q (w 0x70202ac32f02c2 0x81c4ae85470db6 0x1734319868b0c02 0x1c043e8870b0b3a) (w 0x18429a86ff0f96 0xef416b866c80cb 0x1f9409d83b90872 0x68c54d40738b36))) (q (q (w 0x264c29d825d04b6 0x17f41dc89b10872 0x1c043e8870b0b3a 0x18429a86ff0fca) (w 0x2062a180b900be 0x70419987b30db1 0x1f2c38087d11746 0x12403085350dfe)) (q (w 0x19402f8061005e 0x2042a180b9017e 0x2dd4577881a805f 0xbc0bf85271212) (w 0x17f437f80810656 0x1f443e1870b0b3a 0x17c03085350e02 0x1fe2017c0b9017e)))) (q (q (q (w 0x2d6c4a088490922 0x1f2c1a78b7b05ae 0x18433182f310ca 0x151c2af86ea8103) (w 0x2f6c58480690a2e 0x19b418f80bf0dae 0xd3c5bd82d70102 0x1c043e8870b0b3a)) (q (w 0x1c2445f87e510ca 0x1bfc3e58a8b05e6 0xc52034c0610a62 0x4433989810776) (w 0x1cb433580010032 0x65c2f888450492 0x1cfa000c06114d2 0x16c41764005800a))) (q (q (w 0x12cc38088450cc6 0x1c2c31988990b3a 0x18f2008c0610a6e 0x22e41cd80f110c2) (w 0x279c44d84bd02fa 0x150c12480610f96 0x18412e81e2810b 0x23c2848084811f)) (q (w 0x1bfc38086350022 0x14dc385859d0c66 0x148c3cf401180c2 0x2cc0ad826d0f4e) (w 0x924319805b0256 0x21142e6849314d2 0xdfc1b940858b3a 0x2b2c5e6408f82b6))))) (q (q (q (q (w 0x91c0ee819f114e 0x7ec0bb80850e5e 0x16743198a69108a 0x129c03085390e16) (w 0x1df4047877a810b 0x23e02d87090d6a 0xc9204ac0610a72 0xd9c4c886f700ee)) (q (w 0x254397877b0f0e 0x1e0414e8085016e 0x1de03080050a5e 0x1843d080130f31) (w 0x1e2c0098788812b 0xa74042409980c2 0x1dc04a80990186 0x1de03080050a5e))) (q (q (w 0x21602d815b0255 0x3e403bc0770ed5 0xec40f3885e812b 0x20543bc88b70efe) (w 0x18429c87010f86 0xacc2bb8523013f 0x14e4385859d14d2 0x332051c78700c2)) (q (w 0x1e4c055c4250dee 0x1dec04a80a30186 0x233204ac077000a 0x30c11a83fd0a46) (w 0x1ddc11885250eda 0x13c403b844b012a 0x14e43808815000a 0x15cc18a407780c2)))) (q (q (q (w 0x4c3be40958252 0x28e3bd806101ea 0x9a422583a1015d 0x2b1c159809e815f) (w 0x1843bc88b70186 0x142bb809f8a46 0x1dc05180af0f0e 0x2c845c74077851a)) (q (w 0x2ad446a8b27023a 0x17c278800d0efe 0x167431988990bfa 0x1dac03085370e16) (w 0x2c840fb8588801b 0x69c36580bf023a 0x2ad40eb88d5164e 0x1e7c3b8891d02fe))) (q (q (w 0x17c002800d0046 0x1c2c2ce85fd0c66 0x3603b80610a6e 0x67c14f8ac50509) (w 0x17f4297877f123a 0x18429185370e16 0x1dc291800d04d2 0x149404f400d8ef6)) (q (w 0x1e1c002800d0aee 0x8e15e881a801b 0x140a006c28d0019 0x169449c84e9085e) (w 0x38a03bc54314e2 0x257c05f80b908a6 0x1c042a18a691136 0x1c2435a870b0b3a)))))) (q (q (q (q (q (w 0x1841a482490a6a 0x18e418e893e813f 0x2e404840a38c6e 0x19ac33980a30006) (w 0x27c15a819703da 0x1c0435886df00ee 0x1ad43f2870b0b3a 0x15241a482490e12)) (q (w 0x150c03085350dfe 0x1b8452b87228007 0x1f9403b841d0dbe 0x15241a487090d6a) (w 0x150c03085350dfe 0x474062809680ef 0xd1c49c409781ce 0x27e16b8317140e))) (q (q (w 0x27a001c3a10005 0xd5402680330dce 0x244c163855d1772 0xc03b80970fc2) (w 0x1f9438586330742 0x15241a48709117e 0x150c03085350dfe 0x101c24980888007)) (q (w 0xc04c80c311d6 0x2054385859d0b9a 0x1841a485350e02 0x13041f582208007) (w 0x2e8c2a382c710d2 0x167416e80908067 0x22638087c30e16 0x13c400680030ef9)))) (q (q (q (w 0x2aac0384003800a 0xadc261887e80e3 0xe001876a8123 0x2c0c8806b0ca9) (w 0x24843978245008a 0x9a4562808f02d2 0x23140d940458ef6 0x30c2038b5b1622)) (q (w 0x13c43c080450132 0x2054385859d0a86 0x1c043e887090d6a 0xc3be80610a6a) (w 0x1da001c00d000a 0x1f4402f832b0062 0x14d438585fd0e02 0x2dd4024403180c2))) (q (q (w 0xcac2ce817f03ae 0x17f438087d100be 0x11603085350e16 0x1427880310ed5) (w 0xc63be8003001a 0x150c4d88ad70a75 0x18429a86ff0fca 0x151c15c806e80d7)) (q (w 0x1c043e8832b0092 0x1ac29a870b0bfa 0x1e2a03bc06100be 0x1e7c15a87c70a52) (w 0xcac2ce80450092 0x1c2c2fe87010fa2 0x18402f806b0a6a 0x9a403bc4f100ee))))) (q (q (q (q (w 0xc0188005001a 0x19e41a382fc8007 0x30c2b8849302ca 0x1c2c2ce85cd0c66) (w 0x1c2445f86ff0fca 0x195c3bc80610a6a 0x1c2c1a4859d0d62 0x14d42a186ff0a92)) (q (w 0x222018c00d00c2 0x1f440188033038e 0x152422587e50e02 0x18429a85430dfe) (w 0xc052800d0006 0x11fa018c76b0ef6 0x64c26680471406 0x22dc015403383be))) (q (q (w 0x1c043e180330efe 0x18429a8709117e 0x2b140b483d305d6 0x1de42538269124a) (w 0x1dec3c080a50886 0xc4001800d000a 0x1de406180fa8057 0x167412484a50e16)) (q (w 0x2e4402440318e16 0x13c405280310eda 0x1c043e8832b0b3a 0x1ac29a870b0bfa) (w 0x34002877b00c2 0xe015805f0006 0x1b5423580a70ce5 0x92c33185470382)))) (q (q (q (w 0x16742a180450092 0x17f438087d10656 0x17c03585350e16 0x3400284f100c2) (w 0xe00182690056 0x2a4c2ef804d00a9 0x163438f86250872 0x218448980230aba)) (q (w 0x2c8c2a480bf0172 0x274155834901de 0x1c2c2e686330a86 0x1bfc3e587010fa2) (w 0x18429a8709117e 0x3400284f10ed6 0x14fc3dd402b8006 0x2d6c331890d0ff2))) (q (q (w 0x1c043e8870b0b3a 0x18429a86ff0fca 0x2494253849a8063 0x1bfc13487810efa) (w 0x1400180610a6a 0x161c03940338056 0x3a4294877f05ba 0x9a43e186ff01da)) (q (w 0x198c38087d116b6 0x18429a870b0b3a 0xe441238a22808b 0x49c023805b0e5e) (w 0xed458f8921008a 0x14d438585cd0a5e 0x132c2a3404580c2 0x24bc3fc40479746))))))))) (q (q (q (q (q (q (q (w 0x24542644049921a 0x10e40238049056e 0x1c043e88543086e 0xa1a023c0610a6a) (w 0x1eec01182c501ca 0x1bfc3f2870b0b9a 0xd2011c0610a6a 0xc7c4ae82f51492)) (q (w 0xc941098219064e 0x1bfc26d84eb0ff2 0x126405f80610a6a 0x10e40238b1d00ea) (w 0x114011842b086e 0x1e044928b1f094e 0x9a4019844b002a 0x184006852f0056))) (q (q (w 0x142788003076a 0x13c403280768047 0x5401780308057 0x184032805f00d6) (w 0x34011802b0896 0xe00284f10006 0x1e1c3dc86fb00c1 0xa2006c003000a)) (q (w 0x9245b74023856a 0x19cc1ce86ea8053 0x26c3968469143a 0x1f0c2ce85cd057a) (w 0x150c01487e50e02 0x219412485f30692 0x1c2c31987070dfe 0x26b2015c0610a62)))) (q (q (q (w 0xc641ba84530402 0x1b74090801904da 0x166c01487230056 0x17cc38488bf0b3a) (w 0x1c1c31988650492 0x1bfc3f280230692 0x8e03085310e16 0x26b4410848307d9)) (q (w 0xde430d82011742 0x9b418a831905de 0x1b7409081610032 0x166c01585df0e46) (w 0x1c043e886630c0e 0x17cc38488bf0fca 0x1c1c37f88650492 0x1c2c2ce86330692))) (q (q (w 0x2c2a015c0610a62 0x28bc127833309ca 0xa415a8ba30a8e 0x1ea014c02b0186) (w 0x26b41ba84c10036 0x1fe43dd8b5d140e 0x166c486858f0bce 0x1bfc3f285cd0c0e)) (q (w 0x2d6c3318709117e 0x1c2c2ce87010fa2 0x49a00dc0610a62 0x166c2c78ad10106) (w 0x98c28a85f70c0e 0x1c2c2ce85cd0d96 0x18429886ff10ca 0x1eec17b855a8057))))) (q (q (q (q (w 0xbe303890d0b1a 0xdd4538832f108d 0x124421781508063 0x219427387f91042) (w 0x150c01886ff0fca 0x1f4438488bf0d6a 0xce03085310e02 0x151c20080710c05)) (q (w 0xd61258b751746 0x5443368305084d 0x2ddc0488a9d0802 0x2fc06186ff0fca) (w 0x1ad42a180310172 0x1c043e88709117e 0xd401780610a62 0x2ddc385859d0066))) (q (q (w 0x2fc06186ff0fca 0x1ad42a180310172 0x1c043e88709117e 0xa2017c0610a62) (w 0x9242f983490046 0x1f4438586330e0e 0x1bfc3f288650e02 0x342011c0610a62)) (q (w 0xac00d85f70a52 0x1dec2a186ff0026 0x2d6c33184f10046 0x1c2c2ce87010fa2) (w 0x171a00dc0610a62 0x1fe43dd867d09ca 0xa6030890d0c0e 0x123415985150c11)))) (q (q (q (w 0x139c1f287f9010e 0x1dfc25580290416 0x13dc3bc861f02ce 0x219440a8ac50886) (w 0x1dac3bd86ff0fca 0x2d6c33184f10046 0x1c2c2ce87010fa2 0x6c3be80610a62)) (q (w 0x1de427b877c8037 0x1dac00d80c3005e 0x14278877b0046 0x2cf2006c00d0006) (w 0x163456882f7091e 0x2cf200dc59b0ca2 0x19442c6802385ee 0x173400d86068053))) (q (q (w 0x22fc37f88650e16 0x1e9a00dc5310e12 0x204290402b9076 0x1c043e8870b0b3a) (w 0x18429886ff002a 0x258c27281f88063 0x1ad421986ed16ca 0x2dec4328a8b0e12)) (q (w 0x18429886ff0f96 0xcc03485208067 0x3403080150062 0x47c030400d8006) (w 0x8345518bc88063 0x12944c982650496 0x1c2c2ce85fd02fa 0x14c437f87e510ca)))))) (q (q (q (q (q (w 0xa9c339403380c2 0x5e40888bc90906 0x93436580ad04c2 0x167438080330e0a) (w 0x69401885cd024e 0x1bfc43287e500be 0x184298870b0bfa 0x12243fc403385ee)) (q (w 0x51c4df890d0a76 0xc42ce80330cc6 0x21943f2805f034a 0x173404285fd0dfe) (w 0xd603085310e16 0x26fc28a89eb04c1 0x19fa022c1bf13a2 0x264a022c045044e))) (q (q (w 0x1eea023c1791546 0x11440228663121a 0x22fc04280351186 0x173409387b50e12) (w 0x694018859d008e 0x1bfc43287e500be 0x184298870b0bfa 0x182428a89d0806b)) (q (w 0x752022c0610cfe 0x178424281610126 0x2a1c1f986530ce6 0x27ac2528a050d66) (w 0x2f24272824b054e 0x1ed438088150222 0x69402280350d76 0x17f402380310fca)))) (q (q (q (w 0x219402f85cd024e 0xca4385859d0dfe 0x14c438488bf1186 0xce03080330456) (w 0x10ec18d82011741 0x15b42b5867d09ca 0xad42a18607121a 0x1aec01a80450066)) (q (w 0x1c043e88031034a 0x49c37f87e510ca 0x1674023805f0b9a 0x184298870b0bfa) (w 0x34001800509e2 0x5544eb823c8067 0x2541bf81bf091e 0x2e2412580d90e0a))) (q (q (w 0x16742e689170036 0x69438486b5117e 0x1c2c2fe886500be 0x1bfc3f281410062) (w 0x6c200dc0610a62 0x18e433940358d7e 0x14ec24484870ad2 0x295c003860f047a)) (q (w 0x92c061870105ee 0x1f940d280350a96 0x2fc05c86ff10ca 0x14c438585fd00be) (w 0x8f40df400780c2 0x193432985810c2e 0x11444f58b6b167a 0xd412580071186))))) (q (q (q (q (w 0x1674017801b02b6 0x2fc0618709117e 0x1f9402f81a50172 0x1c2c2fe86ff10ca) (w 0x1e03080310a62 0x1afc303891d0051 0x1c2445f870b0bfa 0x30c02f80610a62)) (q (w 0x146200dc0b9017e 0xc427880070186 0x16043288022800f 0x2dac0e086d50db2) (w 0x92c00382b50a8e 0x1f442ce84f10036 0x30c38488bf0e02 0x17c0d280b9017e))) (q (q (w 0x17f437f88650fca 0x1e03085310e16 0x144459e848913d1 0x295c12f86530c86) (w 0x74c52e81f712ba 0x5e40cc89930cd2 0x1f0c2ce800703d2 0x30c38488bf0e02)) (q (w 0x17c0d28031017e 0x17f437f88650fca 0xcc03085310e16 0x1e0068003000a) (w 0x5642eb8b470ef1 0xc7c034804b0056 0x542e68b7b0866 0xca435e842b06d2)))) (q (q (q (w 0xd14385859d0916 0x1f2c38488bf1186 0x14c437f886505e6 0xc006800700c2) (w 0x7ec2df4003800a 0x184299869b0e16 0xe001873e800b 0x3cc26889090b5d)) (q (w 0x166c2fa8115004e 0x198c5348001030e 0x1c2c2ce8633107a 0x1f2c38087d10f86) (w 0x152438488bf0fca 0x18429886ff0a86 0x6400783128003 0x166c4a58bdf068e))) (q (q (w 0x167443485011272 0x1c2445f87e50e16 0x18429a86ff0a92 0x170c13a40078a86) (w 0x3612482c716ea 0x11e2007c34900c1 0xa54281401b88d2 0x2dec17982d7069e)) (q (w 0x18429886ff0f96 0x2b341a887b68047 0x60c286850f12f6 0x17fc078855f0196) (w 0x16741248943000a 0x1f2c38087d10e16 0x18429886ff10ca 0xe344424005856e))))))) (q (q (q (q (q (q (w 0x295406540298a86 0x16741798249000a 0x1f2c38087d10e16 0x1603085310dfe) (w 0x1c043e8806f0a8d 0x29f2015c0610a66 0x24bc2d684710bb6 0x10cc557802b15ea)) (q (w 0x1bfc3f2801509b2 0x14c438486b5117e 0xac303402f80c2 0x1bfc3f2801509b2) (w 0x2122015c0610a62 0x155c301805d034a 0x1baa018c06105ae 0xac018817f16ea))) (q (q (w 0x2dec1a782d70c36 0x1c2c2ce85fd002a 0x21943e587010fa2 0x1c2445f86ff0fca) (w 0xae17980610a62 0xcac014805d0aad 0xd3c16b802b0036 0x17f400a854316f6)) (q (w 0x1c043e8870b0b3a 0x1c2445f86ff0f96 0x6e17980610a62 0x1c02015c4091265) (w 0x13044f0403188ce 0x65406b4033865e 0x165438585fd0a12 0x1c043e8892b0e0e)))) (q (q (q (w 0x20a400140358a86 0x2c2022c77d0ef6 0x6ec43a806d101a 0x1df41f0811b103a) (w 0x14bc58f876b0006 0x11e0308045076a 0xb5c01383bd1301 0x1b7c0038aef1212)) (q (w 0x18cc12485ad0bde 0x1c043e887c30e16 0x150c29986ff0a92 0x34030800f0002) (w 0x5408d877f0002 0x1674319800f0006 0x11c02285330e16 0x1494253878700c2))) (q (q (w 0xed42978b1f0f06 0xa000c061008a 0x1e3be876b00fe 0xe420f80db0d55) (w 0x1841f0877f0f0e 0x1df4292800302d6 0x543bc8001000e 0xa000c061008a)) (q (w 0x26a40a6400781b6 0x1de42948000801f 0x1e040308045002a 0x42c01d81348003) (w 0xf5c362887b051e 0xc08d8b44804f 0x5c37f87cb0c66 0x1674124826104be))))) (q (q (q (q (w 0x5e03085350e16 0x2adc1898bdf0055 0x2bd40ae837f00a2 0x1ad445f80030236) (w 0x181c2ef83550e12 0x1f94434834909b2 0x167400c84330dfe 0xae03085350e16)) (q (w 0x136400b8197022a 0x209429283a10f0e 0x1f2c124870b0c66 0x10cc29a86ff0fca) (w 0x5e24080610002 0x10cc030849f0ed5 0x5c40e84810002 0x1cba00bc0030236))) (q (q (w 0x119409882eb1462 0x21ec0b1810507a2 0xc3bd83d7162a 0x5c24080010a5e) (w 0x1daa01cc06104d2 0x5c01c877b004e 0x80c3c340178006 0x18400b89c8804f)) (q (w 0x5c24080010026 0x19c001401380c2 0x1dac1a48294802f 0x1bfc3f28aaf0f02) (w 0xe600980610a6a 0x46c3b580050045 0x1e1c01c80010006 0x63bd80170a4a)))) (q (q (q (w 0x600089c900c1 0x1c0b181051061 0x400183d70026 0x140278060800b) (w 0x600083b5008a 0x182002c1050005 0x58c149401380fa 0x72400180050026)) (q (w 0x1df403080010a5e 0xdc06d884c800b 0x4e001810b146e 0x2a0449080a90015) (w 0x4e0098004802f 0xd7c00986c5002d 0x1f400180050216 0x1f2002c77d00c2))) (q (q (w 0x184002800307ae 0xabc43640058efa 0x110c3f98133003a 0x722009c10507b6) (w 0x20342218013081e 0xc002844b0a5e 0x11b2002c0610002 0x1c2445f86ff0fca)) (q (w 0x17fc48888448027 0x10cc43488830bda 0x17f4001811b114a 0x1bfc3f287cb0b3a) (w 0x444c824900c2 0x1dea00bc70b0c66 0xac064401d800a 0x226400e84331106)))))) (q (q (q (q (q (w 0x1c2c31980030236 0x14cc1d086ff0f96 0xae03080f50002 0x17f438086050005) (w 0x1bfc3e5870b0b3a 0xde03080010a66 0x1fa2015c02b0ed5 0x5ac09981390042)) (q (w 0x724003800307c2 0x1df403080010a5e 0x3433140078056 0x1412006c0030236) (w 0x9c401f83c517be 0x166c10b85871342 0x2c94219800d1106 0x1f943e585fd1132))) (q (q (w 0x22942ce84b30dfe 0x14cc38586330492 0x26fa010c0610002 0x2a2400989ef04b2) (w 0x3241cc801900ae 0x19ac5a186f5042e 0x1c04006859b06aa 0x226412485fd0dfe)) (q (w 0x12cc01185430c66 0x4299870b0b3a 0x36001811b00c2 0x74454e8401036d) (w 0x46c00d802f0052 0x16742fe80010006 0x1f2c38087d10e16 0x1bfc3f284d90a86)))) (q (q (q (w 0x9a00cc4331262 0x1e1a00dc007000a 0x8e002806113b6 0x158c00e80150019) (w 0x18400380050046 0x24e402b8012801b 0x1f2c001811b0aa2 0x429986ff0fca)) (q (w 0x4e03080150a86 0x4c57782d50695 0x2c045ba85ad0dbe 0x2294006817f1046) (w 0x226401184b3003a 0x1f0c385859d0c66 0x14cc37f88650e02 0x1c2b182490002))) (q (q (w 0x29ca006c061000a 0x9433784bd0502 0xc43038355135a 0x12cc2a184070572) (w 0x46c3c488990036 0x1c2c2ce86330e02 0x1c2435a86ff0fca 0x342b180010a66)) (q (w 0x1400380030efa 0x8400b401380c2 0x14cc3be8013002a 0x18400280070ac6) (w 0xa6c26e80108027 0x112c00e8015051a 0x1c2b1800d0026 0x18400080030236))))) (q (q (q (q (w 0x150c00c4007800a 0x1c043e8800704d2 0x7429987090d6a 0x1e3be80f500c2) (w 0x18400080350a65 0x14a400387870efe 0x3a000c77d0a4a 0x543bf80370566)) (q (w 0x107c294801d00c2 0x40b880db146a 0x1403089c90006 0x14aa001c3650003) (w 0x454a40058002 0x9d40d08bee800f 0x25fc3ee400d84f2 0x4600083ee801f))) (q (q (w 0x99a009c0010335 0x406740158002 0x6600080c6802f 0x231a00dc0010311) (w 0x4172401d8002 0x8e000827a8043 0xb2012c00107ed 0x405a40278002)) (q (w 0xae00084208053 0xf9a016c001134d 0x4070402f8002 0xd600080d28063) (w 0x234201bc0010515 0x402140398002 0xfe00081e08077 0x63a021c0010511)))) (q (q (q (w 0x420940458002 0x12600080dc808f 0x12c2025c0010231 0x10f404540018002) (w 0xec1ed854f0486 0x2458f404d9652 0x1acc0ab40098f02 0xd601a840b0806)) (q (w 0x178438786ad02c1 0x2a4c18f838703ee 0xb2416384e104fa 0x1460738b80809f) (w 0x1360ba83db0099 0x88202ac0030ef1 0x15e40a89fd13aa 0x3da015c02b0021))) (q (q (w 0x1324140405b800e 0x3dc2a189d514c6 0x1dfc3be83a10f0e 0x22dc00380050fa2) (w 0x14cc38087090d6a 0x1402a87850ed6 0x16e1d0805a80bb 0x2c445cd8031082d)) (q (w 0x16c22a86c312c2 0x22dc45087090d6a 0x14d438088150efa 0x3a018c0050efe) (w 0x3e21a8405089e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,118210252169369),(1,213),(2,229),(3,253),(4,14363033702),(6,122112945041656662987186198),(7,871594416043376980968461492249),(8,124),(9,12349448325),(10,103366442385556),(11,10268876947),(12,1243006692703223812),(13,1315075283132653572),(14,249),(15,65288783404191010264350866),(16,12415467544),(17,1548462),(18,1761427),(19,1026874047126118425),(20,118207836004499),(21,828728858668441685),(22,33538997338156),(23,101166748041369),(24,123153423253589),(25,114861087508187283341484109),(26,520014597520572285532408621557587580018734),(27,12416639129),(28,16711622839),(29,1253525),(30,8486502191233922162848),(31,15385413288532263084117),(32,4612194981816908103740),(33,12416639016),(34,11611185192),(35,118209782341785),(36,846777895284154408),(37,118209782013992),(38,8302025743297437442193),(39,34713786161098028920669945280735446144298990886937),(40,10330559517483923038216),(41,4612194981816908365884),(42,84),(43,1032557449791921281124136558654),(46,1117015865104711704),(49,64986551926765506207555719),(60,8855450583504444506166),(70,30528956027997584028368913),(85,139104395993303),(93,1012754948353597334298070089753),(117,1751930493294796804),(124,1013427020992528409),(127,7969961814928219381907),(222,15385147562958229315620),(272,115457027891610561595146302),(358,12819292332),(399,224306412503116),(414,15385147569556373020692),(415,1878069770869030957),(449,15089684372816524361732),(469,1477259850198581289),(475,13208364209366274596947),(546,549495786166476847),(596,563016481458995308),(598,34156213174254881670037540),(611,1720443785253085252),(662,1477236208819298311),(704,213856219611140),(721,495449840583925815),(729,3252501),(742,3547417),(746,828746454143213701),(752,3350817),(766,3547433),(773,216060075294796),(781,222657145061452),(793,3547447),(822,217709342736460),(826,1896082519909613618),(848,9187564039927511048352),(858,3514721),(865,544994935318478933),(885,7748766871445798781374069129822252),(993,3416421),(1000,3416445),(1010,3383679),(1034,3416405),(1052,4612194981816908087334),(1074,3383655),(1113,1531278304836354068),(1115,15301517381),(1119,3514697),(1124,1531279404817883218),(1167,10067542163),(1174,13909353997715435724841),(1180,115465919339359775612452942),(1200,1878056576125411364),(1233,1711436585461653564),(1238,68727597793372),(1239,1711436585461653596),(1248,13134568224769045602309),(1252,14363033721),(1258,1878069770868924493),(1267,68727597793340),(1278,1531292599561445461),(1299,12544240884268098854917),(1324,10920981420936486133777),(1353,3320765255824324354092),(1415,1697924137312157775),(1423,16644751572),(1452,1711436585126027349),(1457,1612350795918647383),(1474,13134536697925339521029),(1481,14020088513050138288205),(1523,1783494178157273166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695955 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x3ac2c0852d04ed 0x6c28b83970bc6 0x1b0c4b088c903fa 0x1ad4018800f144e) (w 0x18cc2e68815117e 0x14d438587010e12 0x1e143be805d004e 0x1402a877f0ed6)) (q (w 0xac402281f2801f 0x2c00b8029002a 0x4c16640178092 0x45c01282830016) (w 0x5a009c04b0086 0x401b804b0046 0x247c0054001808e 0xec0b785d500c6))) (q (q (w 0x1dfa005c10b006e 0x1cfc01b80050056 0x4e0138012802f 0x3c02a877d002e) (w 0x43a64017800a 0x1cdc203808c8003 0xbc005878702ee 0x11c01b87ad000e)) (q (w 0x4c00280010e9a 0x15400780170f4a 0xe0a000c77b000a 0x58402c8a5900a2) (w 0xc7c33685e10176 0xb844598b84800f 0x3e002877e8017 0x2722000c01d0001)))) (q (q (q (w 0x4009c3b50006 0x1e1a000c01d0f0a 0x1baa00bc0010156 0x42258221058e) (w 0xcc37f87e510ca 0xcfc3e187d10a86 0x6e299870108d2 0xd2011c0f90ef1)) (q (w 0x27f416484c70036 0x4225805705b2 0x1bfc3f287d1102a 0x15400785330e02) (w 0x120401e401b802e 0x15c49c8443058a 0x1aa436f843b02ce 0x22dc4fe84c70c16))) (q (q (w 0x6c000844b0ed6 0x150c37f87e5102a 0x14cc380801713aa 0x1dec0028055001e) (w 0x1a8200bc7850f06 0x400b844302ce 0x6e2608b92802f 0x5e3c180170ef5)) (q (w 0x5c1da8003163d 0x7c00a4017803a 0xf6c0b8803b01fe 0x5600080210e7e) (w 0x6c00a804f00ad 0x1f443f2805516b2 0x1c0437f82b30b9a 0x14cc25489e70e16))))) (q (q (q (q (w 0x112c3bf876b096e 0x4400b85430002 0x1341d5401f800a 0x1de400b873f116e) (w 0x8600280010006 0x6454980a10019 0xcf40de89c102f6 0x2d645f3861b0b66)) (q (w 0x1dac00187790036 0x2c3c3e1870b0c66 0x26bc4d18543096e 0x14dc38087d1001e) (w 0x3600b8011003e 0x2d6400380c10015 0x112c3b580230036 0x1c2c2fe85cd0002))) (q (q (w 0x1c043e887c3102a 0x150c25b8b0f125a 0x3400b80110a6e 0x1e12003c01f001e) (w 0x1e003800b803a 0x403c811b0029 0xacc134801709e2 0x3600b84b713ce)) (q (w 0x403c811b0041 0x34134801709e2 0xacc26e8709117e 0x279c254853307fa) (w 0x4400784b7135a 0x1dec0058007002e 0x19d2003c0130003 0x1c5c1358865076e)))) (q (q (q (w 0x10402988390e22 0x1c3c2400b9346 0x150c0058000800f 0x2e234801709ba) (w 0xb40fb81fb0959 0xe4c26e84450b46 0x2425b84690016 0x41da877f0ef2)) (q (w 0x4400280170a86 0x22005c0030ed6 0x1dfc01f86cf16c6 0x41da80030ef2) (w 0x4400580070072 0x5002e 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h32 h36 h44 h52 h58 h59 h63 h64 h78 h96 h100 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u79 := (R (R (R Z3966 u15 15) u32 32) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have good : Claims4 f s2695955 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1103 85),Z2332,Z3519⟩,⟨(R u79 Z331 79),(R (R Z1389 u89 89) u123 123),Z2594,Z3703⟩,⟨(R u79 Z543 79),Z1809,Z2894,Z3859⟩,⟨Z899,(R u36 Z2030 36),Z3317,(R (R Z4072 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1159 85),Z2369,Z3566⟩,⟨(R u1 Z408 1),(R u21 Z1449 21),Z2675,Z3745⟩,⟨Z570,(R u101 Z1889 101),(R u122 (R u121 Z2976 121) 122),Z3881⟩,⟨Z941,Z2117,Z3341,Z4134⟩⟩,⟨⟨(R u65 Z129 65),Z1218,Z2413,Z3604⟩,⟨Z474,(R u78 Z1543 78),Z2770,Z3775⟩,⟨(R u79 (R u78 Z645 78) 79),Z1957,(R Z3103 u123 123),Z3929⟩,⟨Z980,(R (R Z2193 u44 44) u59 59),Z3428,Z980⟩⟩,⟨⟨Z162,(R (R Z1311 u28 28) u58 58),Z2484,Z3653⟩,⟨(R u78 Z502 78),Z1732,(R u63 Z2814 63),Z3821⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u101 Z1996 101),(R Z3208 u125 125),Z4039⟩,⟨Z1039,Z2262,Z3475,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1128,Z2343,Z3525⟩,⟨(R u79 Z346 79),Z1422,Z2613,Z3712⟩,⟨Z547,(R u36 Z1819 36),Z2910,Z3863⟩,⟨(R Z904 u17 17),Z2047,Z3322,Z4114⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1169 85),(R u78 Z2375 78),Z3572⟩,⟨(R u1 Z417 1),(R u21 Z1458 21),Z2682,Z3752⟩,⟨(R (R Z590 u28 28) u44 44),(R u37 Z1906 37),(R u122 (R u121 Z2980 121) 122),Z3885⟩,⟨Z945,Z2135,Z3399,Z4141⟩⟩,⟨⟨(R u36 Z148 36),(R u57 Z1239 57),(R u79 Z2426 79),Z3613⟩,⟨(R Z481 u14 14),(R u63 Z1571 63),(R Z2778 u53 53),Z3782⟩,⟨(R u78 Z719 78),(R u37 Z1961 37),(R u63 (R u57 Z3117 57) 63),Z3933⟩,⟨Z989,Z2214,Z3436,Z989⟩⟩,⟨⟨Z178,Z1341,(R u57 Z2490 57),Z3661⟩,⟨Z516,(R (R Z1761 u97 97) u100 100),(R Z2829 u53 53),Z3826⟩,⟨(R u79 Z808 79),Z2011,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4046⟩,⟨(R u21 Z1046 21),(R Z2275 u100 100),Z3495,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1133 21),(R Z2354 u14 14),Z3547⟩,⟨Z370,Z1429,(R (R Z2619 u52 52) u59 59),Z3718⟩,⟨Z554,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u57 Z2925 57),Z3873⟩,⟨Z921,Z2057,Z3327,Z4120⟩⟩,⟨⟨(R u1 Z103 1),Z1188,Z2387,Z3578⟩,⟨(R u65 Z434 65),(R u85 Z1487 85),(R Z2698 u100 100),Z3759⟩,⟨Z613,(R u37 Z1911 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3907⟩,⟨Z956,(R (R Z2143 u44 44) u58 58),Z3412,Z4152⟩⟩,⟨⟨(R u36 Z154 36),(R u57 Z1251 57),Z2444,Z3639⟩,⟨Z489,Z1712,Z2794,Z3787⟩,⟨(R u79 Z771 79),(R u37 Z1972 37),Z3168,Z4018⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R Z2220 u105 105) u123 123),Z3445,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1358,Z2548,Z3668⟩,⟨Z528,(R u36 Z1772 36),Z2859,Z3830⟩,⟨(R u78 Z816 78),Z2019,(R u63 (R Z3237 u59 59) 63),Z4056⟩,⟨(R u85 Z1066 85),(R u37 Z2285 37),Z3501,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1143 21),(R u78 Z2362 78),Z3553⟩,⟨Z401,Z1440,(R (R Z2642 u113 113) u123 123),Z3724⟩,⟨Z558,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3877⟩,⟨Z925,(R u57 Z2076 57),Z3335,Z4126⟩⟩,⟨⟨(R u65 Z117 65),Z1201,(R u63 Z2399 63),Z3596⟩,⟨Z462,(R (R Z1521 u14 14) u32 32),Z2765,Z3765⟩,⟨Z617,(R u101 Z1933 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3922⟩,⟨Z969,Z2183,Z3422,Z969⟩⟩,⟨⟨Z158,Z1294,(R (R Z2460 u44 44) u64 64),Z3645⟩,⟨(R u78 Z497 78),(R u36 Z1726 36),(R Z2804 u117 117),Z3816⟩,⟨Z777,(R u101 Z1985 101),(R (R Z3181 u58 58) u64 64),Z4025⟩,⟨Z1020,Z2255,Z3469,Z1020⟩⟩,⟨⟨Z289,(R (R Z1366 u28 28) u59 59),(R (R Z2563 u52 52) u58 58),Z3689⟩,⟨(R Z538 u15 15),Z1782,(R (R Z2880 u52 52) u64 64),Z3837⟩,⟨Z894,(R u36 Z2024 36),Z3307,(R (R Z4068 u32 32) u96 96)⟩,⟨(R u21 Z1080 21),Z2299,Z3509,(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1106 85),Z2335,Z3521⟩,⟨(R u79 Z334 79),(R (R Z1390 u89 89) u123 123),Z2606,Z3707⟩,⟨(R u79 Z544 79),Z1811,Z2906,Z3860⟩,⟨Z900,Z2035,Z3318,(R (R Z4075 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1166 85),(R u78 Z2370 78),Z3568⟩,⟨(R u1 Z411 1),(R u21 Z1452 21),Z2677,Z3746⟩,⟨Z576,(R u101 Z1895 101),(R u122 (R u121 Z2977 121) 122),Z3882⟩,⟨Z942,Z2122,Z3351,Z4137⟩⟩,⟨⟨(R u65 Z130 65),Z1220,(R u79 Z2415 79),Z3608⟩,⟨Z475,(R u78 Z1546 78),Z2771,Z3776⟩,⟨(R u79 (R u78 Z647 78) 79),Z1958,(R u63 (R u57 Z3106 57) 63),Z3930⟩,⟨Z982,(R (R Z2194 u44 44) u59 59),Z3430,Z982⟩⟩,⟨⟨Z172,(R (R Z1312 u28 28) u58 58),Z2485,Z3654⟩,⟨(R u78 Z503 78),(R Z1737 u33 33),(R u63 Z2815 63),Z3823⟩,⟨(R u79 (R u78 Z804 78) 79),(R u101 Z1997 101),(R u63 Z3225 63),Z4040⟩,⟨Z1040,Z2268,Z3488,Z1040⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1129,Z2346,Z3540⟩,⟨(R Z349 u69 69),Z1423,(R (R Z2615 u52 52) u59 59),Z3713⟩,⟨Z548,(R u36 Z1822 36),Z2911,Z3864⟩,⟨(R Z906 u17 17),Z2051,Z3323,Z4115⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1170 85),Z2382,Z3574⟩,⟨(R u1 Z420 1),(R u21 Z1461 21),Z2686,Z3755⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 Z1907 37),(R u122 (R u121 Z2981 121) 122),Z3886⟩,⟨Z946,(R (R Z2138 u44 44) u58 58),Z3401,Z4144⟩⟩,⟨⟨Z149,(R u57 Z1242 57),Z2435,Z3620⟩,⟨(R Z484 u14 14),(R (R Z1574 u15 15) u32 32),Z2790,Z3783⟩,⟨(R u78 Z720 78),(R u37 Z1969 37),(R u63 (R u57 Z3118 57) 63),Z3936⟩,⟨Z990,(R (R Z2217 u105 105) u123 123),Z3437,Z990⟩⟩,⟨⟨Z179,Z1352,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3663⟩,⟨Z520,Z1765,Z2838,Z3827⟩,⟨(R u79 Z810 79),(R u36 Z2016 36),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R (R Z4050 u32 32) u96 96)⟩,⟨(R u21 Z1050 21),(R u37 Z2278 37),Z3496,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1140 21),Z2356,Z3548⟩,⟨Z373,Z1430,Z2630,Z3719⟩,⟨(R u79 Z555 79),(R (R u36 Z1840 36) u44 44),(R u57 Z2926 57),Z3874⟩,⟨Z922,(R u57 Z2067 57),Z3328,Z4122⟩⟩,⟨⟨(R u1 Z104 1),Z1189,(R u63 Z2388 63),Z3579⟩,⟨(R u65 Z437 65),Z1500,(R Z2699 u100 100),Z3760⟩,⟨Z614,(R u37 Z1913 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3910⟩,⟨(R Z957 u17 17),(R Z2165 u105 105),Z3415,Z4163⟩⟩,⟨⟨Z155,(R u57 Z1254 57),Z2450,Z3641⟩,⟨(R u78 Z491 78),(R u36 Z1723 36),Z2796,Z3789⟩,⟨(R u79 Z772 79),(R u37 Z1973 37),Z3178,(R (R Z4019 u32 32) u96 96)⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R Z2222 u105 105) u123 123),Z3446,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z1363 u28 28) u59 59),Z2551,Z3670⟩,⟨Z532,(R u36 Z1773 36),Z2862,Z3831⟩,⟨(R u78 Z818 78),Z2020,Z3301,Z4057⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z2287 37),Z3505,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1144 21),(R u78 Z2365 78),Z3560⟩,⟨Z403,(R Z1442 u96 96),(R Z2643 u113 113),Z3735⟩,⟨Z565,(R u37 Z1875 37),(R u122 (R u121 Z2973 121) 122),Z3878⟩,⟨Z926,(R u57 Z2080 57),Z3337,Z4129⟩⟩,⟨⟨(R u65 Z118 65),(R Z1203 u32 32),(R Z2404 u15 15),Z3598⟩,⟨Z463,(R (R Z1524 u14 14) u32 32),Z2766,Z3769⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u101 Z1934 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3923⟩,⟨Z970,Z2185,Z3424,Z970⟩⟩,⟨⟨(R u36 Z159 36),Z1296,(R (R Z2461 u44 44) u64 64),Z3649⟩,⟨(R u78 Z498 78),(R u36 Z1727 36),Z2806,Z3817⟩,⟨Z795,(R u101 Z1986 101),(R Z3182 u64 64),Z4026⟩,⟨Z1024,Z2256,Z3470,Z1024⟩⟩,⟨⟨(R u78 Z290 78),Z1373,(R (R Z2565 u52 52) u58 58),Z3690⟩,⟨(R u79 Z539 79),Z1785,(R (R Z2881 u52 52) u64 64),Z3840⟩,⟨Z896,Z2025,(R (R Z3312 u96 96) u127 127),(R (R Z4069 u32 32) u96 96)⟩,⟨(R u21 Z1081 21),(R (R Z2325 u105 105) u125 125),Z3512,(R u21 Z1081 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1110 85),Z2340,Z3522⟩,⟨(R u79 Z335 79),(R (R Z1391 u89 89) u123 123),Z2607,Z3708⟩,⟨(R u79 Z545 79),(R (R Z1813 u97 97) u100 100),Z2907,Z3861⟩,⟨Z901,Z2045,Z3319,(R (R Z4076 u32 32) u96 96)⟩⟩,⟨⟨Z88,(R u85 Z1167 85),(R u78 Z2371 78),Z3569⟩,⟨(R u1 Z414 1),(R u21 Z1455 21),Z2678,Z3747⟩,⟨(R (R Z588 u28 28) u44 44),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u122 (R u121 Z2978 121) 122),Z3883⟩,⟨Z943,Z2124,Z3376,Z4138⟩⟩,⟨⟨Z139,Z1221,(R u79 Z2417 79),Z3610⟩,⟨Z479,Z1553,(R Z2776 u53 53),Z3778⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 Z1959 37),(R u57 Z3111 57),Z3931⟩,⟨(R Z983 u81 81),(R (R Z2195 u44 44) u59 59),Z3432,(R Z983 u81 81)⟩⟩,⟨⟨Z173,(R (R Z1314 u28 28) u58 58),Z2486,Z3656⟩,⟨Z512,Z1756,(R u63 Z2823 63),Z3824⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z2000 101),(R u63 Z3227 63),Z4041⟩,⟨Z1041,(R Z2270 u100 100),Z3489,Z1041⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1130 21),(R Z2351 u14 14),Z3545⟩,⟨Z353,Z1424,(R (R Z2616 u52 52) u59 59),Z3715⟩,⟨(R u79 Z550 79),(R u36 Z1825 36),(R u57 Z2923 57),Z3866⟩,⟨(R Z908 u17 17),Z2052,Z3325,Z4116⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1171 85),Z2383,Z3575⟩,⟨(R u1 Z421 1),Z1470,Z2688,Z3756⟩,⟨Z597,(R u37 Z1908 37),(R u122 (R u121 Z2982 121) 122),Z3900⟩,⟨Z954,(R (R Z2140 u44 44) u58 58),Z3403,Z4145⟩⟩,⟨⟨(R u36 Z150 36),(R u57 Z1245 57),Z2437,Z3632⟩,⟨(R u78 Z486 78),(R u79 Z1591 79),Z2792,Z3784⟩,⟨(R u78 Z723 78),(R u37 Z1970 37),Z3158,Z3937⟩,⟨Z992,(R Z2218 u105 105),Z3439,Z992⟩⟩,⟨⟨Z181,Z1353,Z2541,Z3665⟩,⟨Z521,(R u36 Z1770 36),(R (R Z2856 u117 117) u127 127),Z3828⟩,⟨(R u79 Z812 79),(R u36 Z2017 36),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4054⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z2281 37),Z3498,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u21 Z1141 21),Z2358,Z3550⟩,⟨Z375,Z1434,Z2639,Z3721⟩,⟨(R u79 Z556 79),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u57 Z2927 57),Z3875⟩,⟨Z923,(R u57 Z2070 57),Z3331,Z4124⟩⟩,⟨⟨Z113,Z1194,(R u63 Z2390 63),Z3589⟩,⟨(R (R Z455 u89 89) u105 105),Z1507,Z2753,Z3762⟩,⟨Z615,(R u37 Z1914 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3911⟩,⟨(R Z959 u17 17),Z2170,Z3417,Z4165⟩⟩,⟨⟨(R u36 Z156 36),(R Z1256 u17 17),(R (R Z2456 u44 44) u64 64),Z3642⟩,⟨(R u78 Z492 78),(R u36 Z1724 36),Z2797,Z3810⟩,⟨(R u79 Z773 79),(R u37 Z1974 37),(R (R Z3179 u58 58) u64 64),Z4023⟩,⟨(R (R Z1014 u28 28) u52 52),Z2250,Z3447,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z1364 u28 28) u59 59),Z2560,Z3680⟩,⟨(R Z533 u15 15),(R u36 Z1774 36),Z2869,Z3833⟩,⟨Z821,(R u36 Z2022 36),Z3302,Z4061⟩,⟨(R u21 Z1077 21),(R u37 Z2290 37),Z3506,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1154,Z2366,Z3563⟩,⟨Z404,(R Z1443 u96 96),(R (R Z2644 u113 113) u123 123),Z3737⟩,⟨Z566,(R u37 Z1879 37),(R u122 (R u121 Z2974 121) 122),Z3879⟩,⟨(R Z934 u81 81),(R u57 Z2083 57),Z3339,Z4131⟩⟩,⟨⟨(R u65 Z127 65),(R Z1206 u32 32),Z2409,Z3601⟩,⟨Z469,(R u78 Z1532 78),Z2767,Z3773⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 Z1938 101),(R u122 Z3090 122),Z3924⟩,⟨Z971,Z2188,Z3425,Z971⟩⟩,⟨⟨(R u36 Z160 36),Z1305,Z2482,Z3651⟩,⟨Z499,(R u36 Z1728 36),(R u63 Z2811 63),Z3818⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u101 Z1987 101),(R Z3183 u58 58),Z4034⟩,⟨Z1037,Z2259,Z3471,Z1037⟩⟩,⟨⟨(R u78 Z293 78),Z1375,(R (R Z2567 u52 52) u58 58),Z3697⟩,⟨Z541,(R Z1791 u33 33),(R (R Z2884 u52 52) u64 64),Z3854⟩,⟨Z897,(R u36 Z2028 36),(R (R Z3314 u96 96) u127 127),(R (R Z4070 u32 32) u96 96)⟩,⟨(R u21 Z1083 21),Z2329,Z3515,(R u21 Z1083 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1112 85),Z2341,Z3524⟩,⟨(R u79 Z344 79),(R (R Z1393 u89 89) u123 123),Z2610,Z3710⟩,⟨Z546,(R (R Z1814 u97 97) u100 100),Z2908,Z3862⟩,⟨Z903,Z2046,Z3321,(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1168 85),(R u78 Z2373 78),Z3570⟩,⟨(R u1 Z415 1),(R u21 Z1456 21),Z2680,Z3749⟩,⟨(R (R Z589 u28 28) u44 44),Z1905,(R u122 (R u121 Z2979 121) 122),Z3884⟩,⟨Z944,Z2126,Z3385,Z4139⟩⟩,⟨⟨Z141,Z1227,(R u79 Z2421 79),Z3612⟩,⟨(R Z480 u14 14),(R u63 Z1566 63),(R Z2777 u53 53),Z3780⟩,⟨(R u79 Z656 79),(R u37 Z1960 37),(R u57 Z3112 57),Z3932⟩,⟨(R Z985 u81 81),Z2205,Z3433,(R Z985 u81 81)⟩⟩,⟨⟨Z175,(R Z1335 u89 89),Z2487,Z3658⟩,⟨Z515,(R (R Z1760 u97 97) u100 100),(R u63 Z2824 63),Z3825⟩,⟨(R u79 (R u78 Z807 78) 79),Z2009,(R u63 Z3231 63),Z4042⟩,⟨(R u21 Z1044 21),(R Z2273 u100 100),Z3491,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1131 21),(R Z2353 u14 14),Z3546⟩,⟨Z359,Z1428,(R (R Z2618 u52 52) u59 59),Z3716⟩,⟨(R u79 Z551 79),(R u36 Z1831 36),(R u57 Z2924 57),Z3868⟩,⟨Z920,Z2053,Z3326,Z4117⟩⟩,⟨⟨(R u1 Z102 1),Z1182,(R u63 Z2385 63),Z3577⟩,⟨Z429,(R u85 Z1475 85),Z2691,Z3758⟩,⟨Z612,(R u37 Z1910 37),Z3052,(R (R Z3903 u32 32) u96 96)⟩,⟨Z955,(R (R Z2141 u44 44) u58 58),Z3408,Z4146⟩⟩,⟨⟨(R u36 Z151 36),(R u57 Z1248 57),Z2439,Z3635⟩,⟨Z488,(R u79 Z1596 79),Z2793,Z3786⟩,⟨(R u79 Z760 79),(R u37 Z1971 37),Z3166,Z3938⟩,⟨Z1001,(R (R Z2219 u105 105) u123 123),Z3441,Z1001⟩⟩,⟨⟨Z184,Z1355,Z2547,Z3666⟩,⟨Z522,(R u36 Z1771 36),(R (R Z2858 u117 117) u127 127),Z3829⟩,⟨(R u78 Z814 78),(R u36 Z2018 36),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4055⟩,⟨(R u85 Z1060 85),(R u37 Z2284 37),Z3500,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1142 21),(R u78 Z2359 78),Z3551⟩,⟨Z377,Z1436,(R (R Z2641 u113 113) u123 123),Z3722⟩,⟨(R u79 Z557 79),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u57 Z2928 57),Z3876⟩,⟨Z924,(R u57 Z2074 57),Z3333,Z4125⟩⟩,⟨⟨(R u65 Z116 65),Z1195,(R u63 Z2394 63),Z3591⟩,⟨Z459,Z1518,Z2764,Z3763⟩,⟨Z616,(R u101 Z1932 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3915⟩,⟨(R Z962 u17 17),Z2181,Z3420,(R Z962 u17 17)⟩⟩,⟨⟨(R u36 Z157 36),Z1288,(R (R Z2458 u44 44) u64 64),Z3644⟩,⟨(R u78 Z496 78),(R u36 Z1725 36),Z2798,Z3813⟩,⟨(R u79 Z775 79),Z1983,(R (R Z3180 u58 58) u64 64),Z4024⟩,⟨(R (R Z1015 u28 28) u52 52),Z2253,Z3449,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z1365 u28 28) u59 59),(R (R Z2562 u52 52) u58 58),Z3684⟩,⟨(R Z534 u15 15),(R u36 Z1775 36),Z2875,Z3835⟩,⟨Z883,(R u36 Z2023 36),Z3304,Z4063⟩,⟨(R u21 Z1078 21),(R u37 Z2291 37),Z3508,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1156 85),(R u78 Z2368 78),Z3564⟩,⟨Z405,(R Z1446 u96 96),(R (R Z2646 u113 113) u123 123),Z3742⟩,⟨Z567,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u122 (R u121 Z2975 121) 122),Z3880⟩,⟨Z936,(R Z2086 u33 33),Z3340,Z4133⟩⟩,⟨⟨(R u65 Z128 65),Z1215,(R u79 Z2412 79),Z3603⟩,⟨Z473,(R u78 Z1536 78),Z2768,Z3774⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 Z1941 101),(R u122 Z3091 122),(R (R Z3925 u32 32) u96 96)⟩,⟨Z972,(R (R Z2191 u44 44) u59 59),Z3427,Z972⟩⟩,⟨⟨(R u36 Z161 36),(R (R Z1310 u28 28) u58 58),Z2483,Z3652⟩,⟨Z500,Z1729,Z2812,Z3820⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),(R u101 Z1995 101),(R (R Z3184 u58 58) u64 64),(R (R Z4035 u32 32) u96 96)⟩,⟨Z1038,Z2261,Z3473,Z1038⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z1388 u89 89),(R Z2590 u113 113),Z3701⟩,⟨Z542,Z1808,(R (R Z2885 u52 52) u64 64),Z3858⟩,⟨Z898,(R u36 Z2029 36),(R (R Z3315 u96 96) u127 127),(R (R Z4071 u32 32) u96 96)⟩,⟨(R u21 Z1085 21),Z2330,Z3517,(R u21 Z1085 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
