import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2297172 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 97318390276241) (lf 16040706222) (lf 141838207991812)) (node (lf 96217938927759) (lf 106115691421857) (lf 3440925) (lf 96217938927759)) (node (lf 118209782145159) (lf 16040730831) (lf 3457393) (lf 118209782145159)) (node (lf 94569275629700) (lf 1567305453124812828) (lf 94569275629700) (lf 94569275629700))) (node (node (lf 1105927) (lf 170427993604118) (lf 2056371) (lf 1105927)) (node (lf 7748434236364146507923) (lf 13490495621) (lf 3424565) (lf 7748434236364146507923)) (node (lf 32437673631771) (lf 62128917192721) (lf 1179664) (lf 32437673631771)) (node (lf 1044931881915957384) (lf 123710025097375) (lf 1044931881915957384) (lf 1044931881915957384))) (node (node (lf 40133852209157) (lf 4362575901) (lf 17248952513) (lf 40133852209157)) (node (lf 10537312389) (lf 1646665) (lf 3424585) (lf 10537312389)) (node (lf 1302559) (lf 1794259) (lf 1302559) (lf 1302559)) (node (lf 4228259887) (lf 140752589668512) (lf 4228259887) (lf 4228259887))) (node (node (lf 92919001391241) (lf 4362592287) (lf 3547567) (lf 92919001391241)) (node (lf 84023517546408279781031942) (lf 1679437) (lf 3318163) (lf 84023517546408279781031942)) (node (lf 123705863954577) (lf 1108007568553951430) (lf 123705863954577) (lf 123705863954577)) (node (lf 62125695672361) (lf 15638012073) (lf 62125695672361) (lf 62125695672361)))) (node (node (node (lf 9798992004) (lf 132503030833297) (lf 1657386792661942320) (lf 9798992004)) (node (lf 113811198828687) (lf 869299194305052832) (lf 3309863) (lf 113811198828687)) (node (lf 1261021641035644936) (lf 13893165199) (lf 3252619) (lf 1261021641035644936)) (node (lf 3691372583) (lf 53332690001999) (lf 3691372583) (lf 3691372583))) (node (node (lf 10134560903) (lf 1107986125593821334) (lf 2056411) (lf 10134560903)) (node (lf 1946329107) (lf 1630279) (lf 3506487) (lf 1946329107)) (node (lf 120407194837147) (lf 132506252353743) (lf 100066161770526) (lf 120407194837147)) (node (lf 12483674284) (lf 1008928926708973726) (lf 12483674284) (lf 12483674284))) (node (node (lf 79791760605864921497911300) (lf 12953559227) (lf 3162371) (lf 79791760605864921497911300)) (node (lf 30238247673875) (lf 1477224663142154248) (lf 3244363) (lf 30238247673875)) (node (lf 7010483411371519295630) (lf 1720516) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228243471) (lf 15637979301) (lf 4228243471) (lf 4228243471))) (node (node (lf 9887797121270329483268) (lf 106115691405495) (lf 3211535) (lf 9887797121270329483268)) (node (lf 87421443301511) (lf 7315628109) (lf 3490145) (lf 87421443301511)) (node (lf 123705863938201) (lf 1108007568553853078) (lf 123705863938201) (lf 123705863938201)) (node (lf 62126769446953) (lf 16175177933) (lf 62126769446953) (lf 62126769446953)))) (node (node (node (lf 4630585349) (lf 12550856883) (lf 9445818464107209818288) (lf 4630585349)) (node (lf 7674638256168252850316) (lf 1153027620231053472) (lf 3244331) (lf 7674638256168252850316)) (node (lf 153933305774088) (lf 53331750412361) (lf 3416479) (lf 153933305774088)) (node (lf 100616656707719) (lf 6510338079) (lf 100616656707719) (lf 100616656707719))) (node (node (lf 11208417415) (lf 4228341787) (lf 17181917372) (lf 11208417415)) (node (lf 1946329093) (lf 47833655336967) (lf 3408193) (lf 1946329093)) (node (lf 10478020865789331144716) (lf 114912724066449) (lf 117659958689846) (lf 10478020865789331144716)) (node (lf 12684992677) (lf 53332690051153) (lf 12684992677) (lf 12684992677))) (node (node (lf 92919001325703) (lf 12684992669) (lf 3252619) (lf 92919001325703)) (node (lf 47830836387863) (lf 1044945627757707400) (lf 3359063) (lf 47830836387863)) (node (lf 88521357631641) (lf 1605780) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819226791) (lf 129757540286628) (lf 12819226791) (lf 12819226791))) (node (node (lf 774704907479523460) (lf 106115691307167) (lf 3408153) (lf 774704907479523460)) (node (lf 118207768879239) (lf 13758931085) (lf 3424615) (lf 118207768879239)) (node (lf 106113677861009) (lf 6241869851) (lf 106113677861009) (lf 106113677861009)) (node (lf 91882494582086001678942224) (lf 1941709) (lf 91882494582086001678942224) (lf 91882494582086001678942224)))) (node (node (node (lf 13221601413) (lf 169328817504276) (lf 2023635) (lf 13221601413)) (node (lf 1812111379) (lf 178125984538628) (lf 3178801) (lf 1812111379)) (node (lf 84122707067016) (lf 62128917192781) (lf 3506559) (lf 84122707067016)) (node (lf 1333091880732508168) (lf 123710025195735) (lf 1333091880732508168) (lf 1333091880732508168))) (node (node (lf 22541666164743) (lf 1548349) (lf 25636487230) (lf 22541666164743)) (node (lf 10537312403) (lf 118210990497927) (lf 3522881) (lf 10537312403)) (node (lf 720662262378037388) (lf 132506252353681) (lf 1753174) (lf 720662262378037388)) (node (lf 15906349229) (lf 193520556818512) (lf 15906349229) (lf 15906349229))) (node (node (lf 92918464454789) (lf 35738356211759) (lf 3350935) (lf 92918464454789)) (node (lf 47832446984211) (lf 1695949) (lf 3539287) (lf 47832446984211)) (node (lf 88521357598865) (lf 188022327394326) (lf 88521357598865) (lf 88521357598865)) (node (lf 35737416622121) (lf 24025546790) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 9961593105863934074886) (lf 175926223028284) (lf 3522841) (lf 9961593105863934074886)) (node (lf 118209782145171) (lf 6375989319) (lf 3309933) (lf 118209782145171)) (node (lf 1351717) (lf 53332555816989) (lf 1351717) (lf 1351717)) (node (lf 106114751783057) (lf 909391) (lf 106114751783057) (lf 106114751783057))))) (node (node (node (node (lf 1106053) (lf 132503030833321) (lf 1974385) (lf 1106053)) (node (lf 113810124972175) (lf 141300197744801) (lf 3522845) (lf 113810124972175)) (node (lf 7895918115861830975622) (lf 14027448463) (lf 3482023) (lf 7895918115861830975622)) (node (lf 1368103) (lf 1826911) (lf 1368103) (lf 1368103))) (node (node (lf 1543577607) (lf 855784546461073558) (lf 1859795) (lf 1543577607)) (node (lf 1220629) (lf 1679557) (lf 3522869) (lf 1220629)) (node (lf 10404369013426501148690) (lf 123709085573321) (lf 1245208) (lf 10404369013426501148690)) (node (lf 385069) (lf 122610245099679) (lf 385069) (lf 385069))) (node (node (lf 40133852274697) (lf 35738221912093) (lf 17248821441) (lf 40133852274697)) (node (lf 702645114753925252) (lf 1477224663142154308) (lf 3457353) (lf 702645114753925252)) (node (lf 10551960965571011592206) (lf 1728659) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7449485359) (lf 1153045214564843680) (lf 7449485359) (lf 7449485359))) (node (node (lf 110512261177481) (lf 4228341815) (lf 3383707) (lf 110512261177481)) (node (lf 87421443301523) (lf 6241787981) (lf 3375457) (lf 87421443301523)) (node (lf 123708011454623) (lf 999917328870719638) (lf 123708011454623) (lf 123708011454623)) (node (lf 35737416605713) (lf 1941613) (lf 35737416605713) (lf 35737416605713)))) (node (node (node (lf 1089541) (lf 106114751733905) (lf 1657386792527724592) (lf 1089541)) (node (lf 1187857) (lf 1153027620231151792) (lf 3457321) (lf 1187857)) (node (lf 153933305790484) (lf 16040845519) (lf 3449251) (lf 153933305790484)) (node (lf 3691307015) (lf 6510338135) (lf 3691307015) (lf 3691307015))) (node (node (lf 11208302727) (lf 1107989974220062870) (lf 2056379) (lf 11208302727)) (node (lf 15944596496389) (lf 47834058006599) (lf 3522871) (lf 15944596496389)) (node (lf 102815008776339) (lf 123709085573265) (lf 117658348077086) (lf 102815008776339)) (node (lf 3288703013) (lf 1008928926708908190) (lf 3288703013) (lf 3288703013))) (node (node (lf 84122371432583) (lf 12685107357) (lf 3187075) (lf 84122371432583)) (node (lf 47830433718291) (lf 1477224663142137864) (lf 3260747) (lf 47830433718291)) (node (lf 8191210140627843104918) (lf 1720468) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7449600047) (lf 129757943185604) (lf 7449600047) (lf 7449600047))) (node (node (lf 86321394720901) (lf 106115691405471) (lf 3178773) (lf 86321394720901)) (node (lf 100615985504407) (lf 14027432133) (lf 3514795) (lf 100615985504407)) (node (lf 106113677893777) (lf 9076798001593970114710) (lf 106113677893777) (lf 106113677893777)) (node (lf 62125695639569) (lf 16175177901) (lf 62125695639569) (lf 62125695639569)))) (node (node (node (lf 2483134469) (lf 12282388627) (lf 9445818463007429755056) (lf 2483134469)) (node (lf 7674638256168252850312) (lf 1153027620096835744) (lf 3260715) (lf 7674638256168252850312)) (node (lf 720660063086346376) (lf 62128917192783) (lf 3359103) (lf 720660063086346376)) (node (lf 95668787273862) (lf 6376087639) (lf 95668787273862) (lf 95668787273862))) (node (node (lf 13355901063) (lf 12819341499) (lf 16779149500) (lf 13355901063)) (node (lf 10182728842672787832836) (lf 5839118407) (lf 3440961) (lf 10182728842672787832836)) (node (lf 10478164998020038606868) (lf 132506252353741) (lf 1490998) (lf 10478164998020038606868)) (node (lf 11611185293) (lf 1585320401457348688) (lf 11611185293) (lf 11611185293))) (node (node (lf 110511187370119) (lf 1564735) (lf 3260675) (lf 110511187370119)) (node (lf 30238247673863) (lf 1044949476249731208) (lf 3424599) (lf 30238247673863)) (node (lf 88521357631633) (lf 1761367) (lf 88521357631633) (lf 88521357631633)) (node (lf 12819226767) (lf 7449665575) (lf 12819226767) (lf 12819226767))) (node (node (lf 918828892453707908) (lf 105015911309471) (lf 3424537) (lf 918828892453707908)) (node (lf 118209782161559) (lf 1062963875027648652) (lf 3457383) (lf 118209782161559)) (node (lf 123705863905425) (lf 16846151899) (lf 123705863905425) (lf 123705863905425)) (node (lf 106114751783081) (lf 1941677) (lf 106114751783081) (lf 106114751783081)))) (node (node (node (lf 11074183301) (lf 1499191) (lf 2023603) (lf 11074183301)) (node (lf 1812127763) (lf 13758963909) (lf 3244337) (lf 1812127763)) (node (lf 87971199107208) (lf 62128917192777) (lf 3539327) (lf 87971199107208)) (node (lf 1333091880732491784) (lf 123710025195679) (lf 1333091880732491784) (lf 1333091880732491784))) (node (node (lf 40133852209159) (lf 4362575931) (lf 25636356158) (lf 40133852209159)) (node (lf 86321931657349) (lf 118211393151111) (lf 3547567) (lf 86321931657349)) (node (lf 846764701413228692) (lf 8855446076609906966728) (lf 1835104) (lf 846764701413228692)) (node (lf 8707709976289488437388) (lf 193520556802128) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 110510650499205) (lf 35738356211743) (lf 3449251) (lf 110510650499205)) (node (lf 47832447049751) (lf 1794253) (lf 3277149) (lf 47832447049751)) (node (lf 106113677910169) (lf 1540282755446259734) (lf 106113677910169) (lf 106113677910169)) (node (lf 62125695688745) (lf 196819963920422) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 87420906365063) (lf 1441187619047702576) (lf 3293467) (lf 87420906365063)) (node (lf 100615985488007) (lf 7449862223) (lf 3285391) (lf 100615985488007)) (node (lf 3020234789) (lf 53332555702301) (lf 3020234789) (lf 3020234789)) (node (lf 132504104607919) (lf 909359) (lf 132504104607919) (lf 132504104607919))))) (node (node (node (node (lf 1204357) (lf 106114751766673) (lf 1657386792662171728) (lf 1204357)) (node (lf 96217938911367) (lf 106115557105825) (lf 3490079) (lf 96217938911367)) (node (lf 1253401) (lf 14966972615) (lf 3506545) (lf 1253401)) (node (lf 30239724216359) (lf 53332690034775) (lf 30239724216359) (lf 30239724216359))) (node (node (lf 2617434119) (lf 1107989974220161190) (lf 1728691) (lf 2617434119)) (node (lf 15944596496403) (lf 13758931077) (lf 3359031) (lf 15944596496403)) (node (lf 87421711769747) (lf 132505178595529) (lf 86871887822876) (lf 87421711769747)) (node (lf 163831125229612) (lf 122609976598687) (lf 163831125229612) (lf 163831125229612))) (node (node (lf 40134926016521) (lf 4094009373) (lf 141303419248833) (lf 40134926016521)) (node (lf 1237015) (lf 12101424440460528091144) (lf 3490121) (lf 1237015)) (node (lf 10551960982613777399830) (lf 14698602707) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228243495) (lf 1153045214564843680) (lf 4228243495) (lf 4228243495))) (node (node (lf 110512261243017) (lf 4228309039) (lf 3178761) (lf 110512261243017)) (node (lf 100615582834835) (lf 6241755205) (lf 3440993) (lf 100615582834835)) (node (lf 88521223381137) (lf 1108007568553951382) (lf 88521223381137) (lf 88521223381137)) (node (lf 62126769446957) (lf 200118431744044) (lf 62126769446957) (lf 62126769446957)))) (node (node (node (lf 1409359877) (lf 132504104607913) (lf 9445818464107210014896) (lf 1409359877)) (node (lf 6493974569610265067656) (lf 1153027620231151776) (lf 3522857) (lf 6493974569610265067656)) (node (lf 1261021641035644936) (lf 8781650092566125265038) (lf 3187075) (lf 1261021641035644936)) (node (lf 10846928735012546469894) (lf 53332690001951) (lf 10846928735012546469894) (lf 10846928735012546469894))) (node (node (lf 13355786375) (lf 4228358203) (lf 17181917420) (lf 13355786375)) (node (lf 1946361877) (lf 5302198343) (lf 3277117) (lf 1946361877)) (node (lf 837756402579759250) (lf 132505178595473) (lf 1294366) (lf 837756402579759250)) (node (lf 7315267629) (lf 1008928926440472734) (lf 7315267629) (lf 7315267629))) (node (node (lf 92918464454791) (lf 12953559213) (lf 3195139) (lf 92918464454791)) (node (lf 17044108140551) (lf 936859236700815496) (lf 3293515) (lf 17044108140551)) (node (lf 8191210140627843072142) (lf 14094467220) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11879702695) (lf 129757943185572) (lf 11879702695) (lf 11879702695))) (node (node (lf 95118293082253) (lf 106115691372719) (lf 3277079) (lf 95118293082253)) (node (lf 118208171548823) (lf 15906513101) (lf 3539297) (lf 118208171548823)) (node (lf 123705863938193) (lf 1794139) (lf 123705863938193) (lf 123705863938193)) (node (lf 62126769446929) (lf 16175177933) (lf 62126769446929) (lf 62126769446929)))) (node (node (node (lf 10000343173) (lf 12550824083) (lf 2056439) (lf 10000343173)) (node (lf 7674638256168252833928) (lf 1613893) (lf 3309867) (lf 7674638256168252833928)) (node (lf 720660063086346376) (lf 53331750395977) (lf 3383707) (lf 720660063086346376)) (node (lf 1384489) (lf 6376054863) (lf 1384489) (lf 1384489))) (node (node (lf 13356032135) (lf 12685107355) (lf 17181802684) (lf 13356032135)) (node (lf 86321931657363) (lf 118211393167559) (lf 3473729) (lf 86321931657363)) (node (lf 88521223397525) (lf 123709085556881) (lf 1572928) (lf 88521223397525)) (node (lf 15906218149) (lf 193520556818524) (lf 15906218149) (lf 15906218149))) (node (node (lf 110512261111943) (lf 35738356244535) (lf 3293443) (lf 110512261111943)) (node (lf 47830433718279) (lf 745549) (lf 3473751) (lf 47830433718279)) (node (lf 106113677910173) (lf 188022797295686) (lf 106113677910173) (lf 106113677910173)) (node (lf 8781505959783715618958) (lf 24025874502) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 17043571204103) (lf 105015642808479) (lf 3473689) (lf 17043571204103)) (node (lf 100615985488019) (lf 5436465223) (lf 3506535) (lf 100615985488019)) (node (lf 123708011454617) (lf 14967070875) (lf 123708011454617) (lf 123708011454617)) (node (lf 97318524493969) (lf 925807) (lf 97318524493969) (lf 97318524493969)))) (node (node (node (lf 13221666949) (lf 170428463505446) (lf 2056419) (lf 13221666949)) (node (lf 10134659219) (lf 13758963909) (lf 3375413) (lf 10134659219)) (node (lf 87971199090824) (lf 53331750363153) (lf 85771570872336) (lf 87971199090824)) (node (lf 792726454291169416) (lf 123710025162959) (lf 792726454291169416) (lf 792726454291169416))) (node (node (lf 13745036271621) (lf 4094124061) (lf 210014103650366) (lf 13745036271621)) (node (lf 10537345173) (lf 113263121064070) (lf 3227973) (lf 10537345173)) (node (lf 846764701413228684) (lf 8855378520966094717072) (lf 1966192) (lf 846764701413228684)) (node (lf 1433647) (lf 140752589668560) (lf 1433647) (lf 1433647))) (node (node (lf 92919001325701) (lf 4362592311) (lf 3482023) (lf 92919001325701)) (node (lf 47832446984199) (lf 1794255) (lf 3293533) (lf 47832446984199)) (node (lf 123705863954585) (lf 1540282755446259734) (lf 123705863954585) (lf 123705863954585)) (node (lf 62126769446959) (lf 16175145161) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 96216999387271) (lf 175926223028272) (lf 3375389) (lf 96216999387271)) (node (lf 118208171532423) (lf 14027448519) (lf 3375473) (lf 118208171532423)) (node (lf 2751766533) (lf 1567305453124927516) (lf 2751766533) (lf 2751766533)) (node (lf 132503030849681) (lf 7449731119) (lf 132503030849681) (lf 132503030849681))))) (node (node (node (node (lf 1204359) (lf 132504104607917) (lf 1657386792662171696) (lf 1204359)) (node (lf 113810124955783) (lf 141300197728417) (lf 3522847) (lf 113810124955783)) (node (lf 1261021641035644936) (lf 16040714439) (lf 3539313) (lf 1261021641035644936)) (node (lf 3691323431) (lf 6510338139) (lf 3691323431) (lf 3691323431))) (node (node (lf 4764917767) (lf 1107989974220161174) (lf 16577650871) (lf 4764917767)) (node (lf 1677893651) (lf 1613957) (lf 3424567) (lf 1677893651)) (node (lf 102815008792731) (lf 114912858284177) (lf 1277980) (lf 102815008792731)) (node (lf 1433773) (lf 1008928926708973774) (lf 1433773) (lf 1433773))) (node (node (lf 40134926082057) (lf 11658630518499585654812) (lf 141303352131776) (lf 40134926082057)) (node (lf 17044108140563) (lf 1477220814650114056) (lf 3539273) (lf 17044108140563)) (node (lf 10551960982613777367054) (lf 14430134419) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7449468967) (lf 140752589553824) (lf 7449468967) (lf 7449468967))) (node (node (lf 7379454317793297612932) (lf 4228309023) (lf 3293453) (lf 7379454317793297612932)) (node (lf 118207768879251) (lf 7315497029) (lf 3473761) (lf 118207768879251)) (node (lf 106113677893785) (lf 1108003719927611542) (lf 106113677893785) (lf 106113677893785)) (node (lf 35737416572945) (lf 1974509) (lf 35737416572945) (lf 35737416572945)))) (node (node (node (lf 2483101701) (lf 132503030800529) (lf 8892402629997261095088) (lf 2483101701)) (node (lf 7674566190327676371080) (lf 9445602264933595480224) (lf 3162411) (lf 7674566190327676371080)) (node (lf 153933305790472) (lf 1712209) (lf 3219847) (lf 153933305790472)) (node (lf 100617059377319) (lf 6510338127) (lf 100617059377319) (lf 100617059377319))) (node (node (lf 13355835527) (lf 4094124059) (lf 140754267504828) (lf 13355835527)) (node (lf 1677893637) (lf 5839069255) (lf 3375425) (lf 1677893637)) (node (lf 1286173) (lf 123709085556937) (lf 1376296) (lf 1286173)) (node (lf 15906250925) (lf 1843297) (lf 15906250925) (lf 15906250925))) (node (node (lf 110510650499207) (lf 12953559197) (lf 3227907) (lf 110510650499207)) (node (lf 30238650343447) (lf 8560226109437932765320) (lf 3342667) (lf 30238650343447)) (node (lf 8191210140077751713934) (lf 14094467220) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819243183) (lf 127558517031076) (lf 12819243183) (lf 12819243183))) (node (node (lf 112710479126669) (lf 106115691372703) (lf 3375385) (lf 112710479126669)) (node (lf 100615582834823) (lf 14027432077) (lf 3359079) (lf 100615582834823)) (node (lf 123708011454621) (lf 6376104027) (lf 123708011454621) (lf 123708011454621)) (node (lf 91880723694654925561987088) (lf 16175177901) (lf 91880723694654925561987088) (lf 91880723694654925561987088)))) (node (node (node (lf 11074117765) (lf 4093943829) (lf 2023651) (lf 11074117765)) (node (lf 1204243) (lf 42336097181701) (lf 3326251) (lf 1204243)) (node (lf 87971199107220) (lf 62127843418185) (lf 3441023) (lf 87971199107220)) (node (lf 26940786663461) (lf 6376054815) (lf 26940786663461) (lf 26940786663461))) (node (node (lf 1122313) (lf 9224227824150620029082) (lf 25636487262) (lf 1122313)) (node (lf 10268876947) (lf 113812943986823) (lf 3506497) (lf 10268876947)) (node (lf 103914654638229) (lf 132505178579089) (lf 1638472) (lf 103914654638229)) (node (lf 12684992653) (lf 1585320401457348688) (lf 12684992653) (lf 12684992653))) (node (node (lf 84122371432581) (lf 4362592315) (lf 3326211) (lf 84122371432581)) (node (lf 47832447000599) (lf 181425459019852) (lf 3490135) (lf 47832447000599)) (node (lf 123705863954589) (lf 188022797295638) (lf 123705863954589) (lf 123705863954589)) (node (lf 1450033) (lf 24025874470) (lf 1450033) (lf 1450033))) (node (node (lf 25840603766799) (lf 1581121) (lf 3490073) (lf 25840603766799)) (node (lf 118208171532435) (lf 7449747535) (lf 3539303) (lf 118208171532435)) (node (lf 123708011454609) (lf 1126021967331868826) (lf 123708011454609) (lf 123708011454609)) (node (lf 132503030849705) (lf 7584211023) (lf 132503030849705) (lf 132503030849705)))) (node (node (node (lf 13221798021) (lf 170428463505430) (lf 2056403) (lf 13221798021)) (node (lf 10403094675) (lf 1646789) (lf 3391797) (lf 10403094675)) (node (lf 17044376608787) (lf 62127843385361) (lf 86871082516496) (lf 17044376608787)) (node (lf 8560081976655523119240) (lf 123710025162911) (lf 8560081976655523119240) (lf 8560081976655523119240))) (node (node (lf 22541666164741) (lf 4362575917) (lf 17248952545) (lf 22541666164741)) (node (lf 10268876933) (lf 117661570228358) (lf 3375433) (lf 10268876933)) (node (lf 846764701413179532) (lf 1761491) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 3288719399) (lf 123709957996704) (lf 3288719399) (lf 3288719399))) (node (node (lf 110511187370117) (lf 4362592303) (lf 3514795) (lf 110511187370117)) (node (lf 84023517438318590189256710) (lf 14631420108) (lf 3342685) (lf 84023517438318590189256710)) (node (lf 106113677910161) (lf 135804653068487) (lf 106113677910161) (lf 106113677910161)) (node (lf 35737416605737) (lf 16175145129) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 113809185431687) (lf 175926223011888) (lf 3391773) (lf 113809185431687)) (node (lf 118209782210711) (lf 14966989007) (lf 3441009) (lf 118209782210711)) (node (lf 11611218085) (lf 1567303803656044572) (lf 11611218085) (lf 11611218085)) (node (lf 106114751766697) (lf 132507191861423) (lf 106114751766697) (lf 106114751766697))))))
set_option maxRecDepth 65536 in
private def p2297172 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5229fc25b04f1 0x8e42194541855e 0x88c20d822a8a87 0x11cc28584e48447) (w 0x10ea20dc3b50457 0x13441ad454584ce 0x151e087846f08c6 0xe341ad4549871a)) (q (w 0x153628a84d08a97 0x135422e84f307b1 0xabc0c3835b08bb 0x154628a84a48a9f) (w 0x154e085821f08de 0x8722aac3910a89 0x10e20c2c265030a 0xf9c216455787ea))) (q (q (w 0x4b22adc4290ab3 0x11ba096c135013e 0x157e1ab855d8a9a 0x134c22d85170875) (w 0x10b420f834a88b7 0x158e06d821e8ac3 0xd5a2b2c5150a25 0x159e06d839708b6)) (q (w 0xd8e1b1841906d1 0x10f21b4c0d10a95 0x10b22a5c4630a26 0x9c40d44569882a) (w 0x56c08d456b84d6 0x11fe288847e8adb 0x14ec29681630a69 0x15c628a84e28adf)))) (q (q (q (w 0x15d61dc85738a26 0x12bc23185130875 0x128628584a08aef 0x13422bcc3e10795) (w 0x152c27145718ae2 0x13a627584e88a97 0x15f61dc857b896e 0xd222bfc427044d)) (q (w 0x97421d429b8536 0x118c257827c8b03 0x154425745838a26 0x161e13e821d0b0b) (w 0x9f22c4c1ff0351 0x145427e458b84ba 0x163e1f384348b1b 0xb5c24a84e10999))) (q (q (w 0x116424b4591834a 0xcfc1a54497834a 0x165615483548b27 0x165e13781910445) (w 0x6a22ccc213044d 0x15cc2a2459b8856 0xfd421e43b7876e 0x1676288849e8a8b)) (q (w 0x10f22cfc18f0445 0x5a408a45a18b06 0x13be28a84ee822b 0x8a620c84250451) (w 0x144a24ac4950349 0x10f420485138b1a 0x118c26883568a2b 0xee42d1c4e30b1b))))) (q (q (q (q (w 0x59c12782928b4b 0x169e2c2827882cf 0xd322d4c25d04f1 0x9742c345ab854e) (w 0x16b612e821c8b0f 0x169e12e85a70439 0x13621bac375074d 0x16be255835d08c2)) (q (w 0x12a422f84d706a9 0x117e12e838b043a 0x134e28b850b09a5 0x98413e45b186aa) (w 0x118c26883548b67 0x16d628584c089a3 0x16e616485b789ca 0x142c25345bb8772))) (q (q (w 0x10ec10e84a78a2e 0x1244284844e8b7b 0x4a41bb45bf8002 0x170e1f883ca8b83) (w 0x92e12582510351 0x115a2e2c5730875 0x13ac26b445788b2 0x135e2bd827888b3)) (q (w 0xc6c1dd45c7876a 0x152606885488b93 0x11e2262c4eb0989 0x172e088847988c2) (w 0x22e6c3210771 0x442227c451089e 0x49c0a5441b8836 0xe2c1c8852a88a3)))) (q (q (q (w 0x1236230848c8b9f 0xb22255c4610955 0x128a2e8c0470636 0x16fc0d2446188c2) (w 0x16fe2db83ba8947 0xb1a248c4910349 0x132416b42c7808e 0x140628185008993)) (q (w 0x144423845d389ce 0x140c261449f893e 0x444288c4750987 0x175e035813e8bab) (w 0x4442ecc22b0775 0x112c22480008bb7 0x112e281848a8893 0x57c144448b88ea))) (q (q (w 0x11ce28584728bbb 0x34429444b38966 0x177e02081108a53 0x43a2f0c2a7079d) (w 0x2bc08845e3808e 0x118c25282208bcb 0x1296092813a88c7 0xee22f3c06d0121)) (q (w 0x43a2f4c35b0ae2 0x82404845118a22 0x17ae15383508123 0x17b613083910875) (w 0x28605c81250141 0xd2a2e5c5cb09d9 0x99c2b345ef8686 0x17c6094813a8acf)))))) (q (q (q (q (q (w 0x9fa2f9c33f06c9 0xcfc1a645f583ce 0xe5c130843a8bef 0x17ee04080928bf3) (w 0x145a2fec3f5086d 0xc08145ff8a16 0x3e40044005800a 0x180628584fe8207)) (q (w 0x8a411381d10325 0xfd42034193884a 0x109619783c6844f 0x15aa2ffc5ff09e1) (w 0x180e1468293040e 0xf12279c50309e5 0x128a281c329073a 0x48408f807500ee))) (q (q (w 0x130203ac145028e 0x73414840778c02 0x9b410381a8823f 0x486146829304d2) (w 0x20a3c4d306ad 0x11416541cd88ae 0x9b408f822488af 0x8962b3852c823f)) (q (w 0x24a251c0810299 0x1dc16444c180f6 0x1de18f83f50812 0x9ec18fc4bb0971) (w 0x51c2fc44b98a36 0xa7c1a64147872e 0x58c2b58290869b 0x13c628584f08c03)))) (q (q (q (w 0x142e12682490351 0x12e613084b90bf1 0x160a243c4bb090d 0xf422c1c5f904c2) (w 0x165a302c42d083a 0x10640c9459781f6 0x106622a80008327 0x2226c44d0001)) (q (w 0x123c0d2400188a6 0x69624981a488a7 0xb5a22ac4cb05ad 0x133c16b448f899a) (w 0x11de275847685af 0x120a242c4eb0909 0x143422944838976 0x1136287844c88a7))) (q (q (w 0x2249c5090979 0x13ec0d2400189f6 0x115627d8454834b 0x11ea233c4e108cd) (w 0x138426e447b89c2 0x106627084188977 0x22247c4e1091d 0x87a25ec0ef01ca)) (q (w 0x158a265c51b0956 0xca41de44cd84ce 0x13761368290899f 0x13860e781d30119) (w 0xb2a275c31b0595 0x6bc2cd44fb8b7e 0x6a20d7c4350862 0x113a102c20503f2))))) (q (q (q (q (w 0xe1c21d45098192 0xc4c18c82d68a1b 0x143e20f83668633 0x9fa2b1c0ab0221) (w 0xd142e0459b83d2 0x11b22dfc4290746 0x38607080018002 0xf9624784f907c9)) (q (w 0x87a236c5730769 0xe1c1da44f98192 0xbc4039457386f2 0x99c1c8843c85e3) (w 0xe941d182de8c0f 0x109c07f83650c13 0x1062305c33f0536 0x16c04a40a5814a))) (q (q (w 0x13c260405b80d6 0x18361f184048983 0x87a284c0d30a11 0x22307c0cf04ce) (w 0x2202dc05b0982 0x40a07bc0f701fa 0x70c21c41038202 0x28c08844c18382)) (q (w 0x70c0df83d68c23 0xbe417d83d48c27 0x126e227849a85f7 0xb2a30ac3110991) (w 0xe441da4617863a 0x186e14a85f68c33 0x66623a844b0331 0x112e088848b0335)))) (q (q (q (w 0x1252245c0a30c35 0xa2a30ec1d903be 0x16dc165461f84da 0x54c02d45b78772) (w 0x109c081836480b7 0xae408083668c43 0xc7c13c4623884e 0x16e62dc83ba8c4b)) (q (w 0xa5423c86110bed 0xee42db861189da 0x16062b285808c4f 0x10ca259c4b30221) (w 0x18241b146298856 0x154410f462b81ee 0x130c165462d895e 0xb8416f462f88ea))) (q (q (w 0x18ce15483628c63 0x10ba2aac4a70aa9 0x11b421d442f8856 0x18d612e821e88db) (w 0x18de1c78387091d 0x18e61c783870991 0x6a231dc51b0879 0xee2103c20703f6)) (q (w 0xb7a31ec1110456 0x12ac30742b5856a 0x9841c885a08c7f 0x190603d808c8b43) (w 0x185a295c0cf0a55 0x184c13e46178086 0x33c12d821e8c27 0x191615483608c87))))))) (q (q (q (q (q (q (w 0x87217dc2fb0771 0x882323c2590312 0x124420c85090316 0xbd41ea4649892a) (w 0xee217ac2fb05ee 0xc8c1e242f7863a 0xafe18282be85f7 0x924285820709b9)) (q (w 0xabc03b41218242 0x137615785ba80ef 0xd92325c5a30769 0x1104090464d81e6) (w 0x3cc11483668243 0x14e02980088c9f 0xd94328c3050579 0x9841c885448ca7))) (q (q (w 0x10242e983ba8cab 0x19661f984328caf 0xd9a32dc38d0771 0xa7c1a8465d867e) (w 0x1986157835a8cbf 0x144e2fe85130809 0xd22331c33f0691 0x10c03b4665853e)) (q (w 0x17fe2ff843880ef 0xd2a333c0d706b1 0x42a334c349003a 0x97422d466b815a) (w 0xa841a8445b8716 0x10fc2ac466d8182 0x10fc19c83c28cdf 0x19ce28c843a8ce3)))) (q (q (q (w 0x10c20dac1b50301 0xcac1e24675849e 0xf162ae810a8657 0x15761b2830506cd) (w 0xd72236c25b08d9 0x18b413c435d878a 0xd840198364878b 0x3f415d836286c3)) (q (w 0x51424284a88c5b 0x190e067864304b6 0xd9a33bc3e70799 0x10c08740318062) (w 0x117e0c3845e8cf3 0x68233dc38b0bf9 0xcfc14d467d80a2 0x51424286728537))) (q (q (w 0xaee15d836a890b 0x19ce19f80bd0695 0xd82192c32505a5 0x10ba33fc415083e) (w 0xd0c1a6442f87ce 0x36c2d784cc8d03 0xd2420f842c899b 0x1a0e17582ed0b5f)) (q (w 0x10e231dc4ab0c75 0x15d421e468584ba 0xcdc03780948d0f 0x1a2e05f85aa8d13) (w 0x198a346c38d0769 0xd141b2468f853e 0xf3c0da83ca868b 0x2dc34041b58846))))) (q (q (q (q (w 0x1a0621f858e879f 0x109c015802d0c9d 0x1a4621385f28c9f 0x8da349c1b30301) (w 0x7cc2c4412b8256 0xba41b782d6846f 0x98c132859086df 0xf640e3818c8b13)) (q (w 0x92c314418d87aa 0xcbc16f41c78352 0x8cc0d4432f8646 0x6e6218842d0372) (w 0x155a119c38b06ad 0x17e21ecc4ab0a36 0xabc2a445f98aca 0xc6c2dc4629808e))) (q (q (w 0x1a5618e83ba8b73 0xf1a34bc1710521 0x98413c469985fe 0x1a76171837e8d37) (w 0x1a7e1f683330825 0xa0e08d82830445 0xea61d482dd0759 0x18e29780630a41)) (q (w 0xeb629780550011 0x42a052c0ab0149 0x126c0f840ab8abe 0x1a860e183d68abf) (w 0xd62351c2af07a9 0x5d408e4359855e 0x15c62b8835a8d4b 0xf0a34cc6990781)))) (q (q (q (w 0x6b41f246a78666 0x17f2354c4050812 0x9406f45758aea 0x10da012c21f043a) (w 0xfcc21640df8726 0xee417183b4886f 0x115622a84da8d57 0x189428d44db8d3a)) (q (w 0x17b613085ed0c4b 0x126024844908c9 0xd92232c31b0811 0x3e61a3842701f2) (w 0x1a421a3c175078d 0x344055469181e6 0x87c2c2853e8d3b 0x54166421f84b6))) (q (q (w 0x472150c2a106a2 0x87229fc11b013a 0x15942ab4585830e 0xf6e31983da8aaf) (w 0x472319c0bf0d49 0xabc16146a5817e 0x39c05b81188d5b 0x7404f80088d5f)) (q (w 0xe2c22d835a803b 0x1ace19f86688d63 0x125a35ac22906c9 0x150235bc23b047e) (w 0x3442a345418a9a 0xc601a80308d73 0x15d210bc21704fd 0x10f235dc38b0636)))))) (q (q (q (q (q (w 0xe2c06b825d0996 0xd662a683588d7b 0xe2c35883d30b79 0xf4e06b825d0d7a) (w 0x15d22dec1790431 0x12cc13f46b18722 0xabc2d885fc8d7b 0x1afe025811a8b63)) (q (w 0xaf22e5c5cb0b91 0x1424248402f805e 0x1b0e00d81808d83 0x17ce21380ff0be5) (w 0xd52362c2530a19 0x2821aac2af0726 0x2861a1821301ea 0xc5416582e50775))) (q (q (w 0x10401d849a8427 0x11c165449b83e2 0x32c06a81cc8597 0x1b262b285fc8d8f) (w 0x1b2e12f82570929 0x4fa366c0c10bd5 0x72c1eb46cf8032 0x401241c5838a)) (q (w 0x962a682328003 0x12b20e5c1270291 0x10ea0d2c247034a 0x8b421d423384c6) (w 0x8e42de8604845b 0x1a4a123c3e70b1e 0x16f61e884ad802e 0x1a4e0bd82450431)))) (q (q (q (w 0xf2a034c0690261 0x96424a46d1883a 0x101e280840684b3 0x1252369c2e70809) (w 0x147236ac23b047e 0x147a28ec15102b2 0x147628e852502ca 0x19aa08ec0610239)) (q (w 0x49c0d4451f81a2 0x92c09f813b00da 0x9d413981a88a4b 0x9a613481a884e7) (w 0x18020ffc1ff0ad5 0x8de1268249046e 0x167a134c26d04d1 0x11440d4459f84ea))) (q (q (w 0xf9c368445184e6 0xb0a300c55907be 0x57408b46d185c6 0x3d400446d781d6) (w 0x174c20440f581f6 0x174e28c85fc81f7 0x38e07180e90011 0x199a074c33505bd)) (q (w 0xce41e3433588ba 0x199e1d082de88bb 0xd5a36cc3ff0821 0x148222dc38b08b6) (w 0xfcc0d446db8126 0x14b406d81468dbb 0xa260b58288828f 0x17a2283c31f0a0d))))) (q (q (q (q (w 0xace1c483130566 0x9f203bc1d700ed 0x18bc08745078a0e 0x43601d810c8c5f) (w 0xeea1ebc5ff07ad 0xca416f45ff8642 0x10c0f686bc8dbf 0x1b8619983c68d7b)) (q (w 0x4e2259c4b304f1 0xe5c29641298252 0x95612a82588273 0xa3212cc3970d39) (w 0x58c11b829303fe 0x73e0e781ae83ff 0x60211bc31d08ad 0x2140d444578362))) (q (q (w 0x1b8e35d853a810b 0x81a24fc49f0431 0xa742e1442f885e 0xfbe1f781a88b87) (w 0x117a2fdc1fd0bf5 0x9cc0a6445f855e 0x1b9e0de85908dcb 0x101a36ec42b0db9)) (q (w 0x129c2a2440787ea 0xe408744a78b0a 0x1516023863c8073 0x92c21886dd0869) (w 0x1b7618d85448b0b 0x1b520d8c1b107a1 0x1bc17946e983ba 0xcc61f8829d0662)))) (q (q (q (w 0x2205dc0bb0bad 0x6417845d78096 0x1a7e21f869e85e3 0x1a8235ac4270d69) (w 0x110c0ff46a18312 0x10d421583ee83ff 0x1bae12583ef8862 0x199a376c0430221)) (q (w 0x128c22846678736 0x118c237427384e6 0x118e0c385a688a3 0xf0e0ab86670785) (w 0xfec251c63b0c8d 0xe6c1e0463b84ba 0x191e1a082de8737 0x17ba07dc0fb0771))) (q (q (w 0x8ac08546ef8172 0x1bce00d83508de3 0x6ba2f0c2a70bc2 0x181237ac28f03f2) (w 0x1ba413e460587c6 0x1bde36586e984f2 0x1ae03580c1027d 0x20c0a682ff0125)) (q (w 0xa340e782928df3 0x1bee1b88318839f 0x96085802508dd 0x9e413f81e50d95) (w 0x8f412284948dfb 0x1bf40d186d4892b 0x1bde20c81a38dee 0x107c1a186750185)))))))) (q (q (q (q (q (q (q (w 0xa7c221866506a2 0x129605c84a48dfb 0x9fa37fc0b90011 0x6ae11f82190356) (w 0xb7a338c1610ce1 0xac42a347018546 0x5bc0e742b18076 0xe606a80388e07)) (q (w 0x1702158c0d50561 0xf0a2e0c4290682 0x110c38147058dbe 0x85c0cd4703849e) (w 0x9e412b861c8337 0x35c294421784fe 0xc7c246819a8a53 0x112423580b28337))) (q (q (w 0x54c292400d801a 0xee42b986148167 0x1f404644498d56 0x11ae22181ce80fb) (w 0x1a642ad833305bd 0x142a246c43f078e 0x1496148829303a2 0x1a7230ac3410691)) (q (w 0xbfc208469d815a 0x1c2634e85228e0f 0x11ba385c54109c5 0x554301470d8a82) (w 0x5241ba814c8e1f 0x14da0a4c0810df2 0x190a1bac5210086 0xfc416f40998132)))) (q (q (q (w 0x127e24f81108e23 0x1c02288c5110591 0x18062ac86010852 0xd3a389c1750919) (w 0x1b62361c3d10d86 0x81e124850b040e 0x13321f7c50b07dd 0xabc19a44cd872e)) (q (w 0x12c03e4335830e 0x5d434c404b8012 0x1b6619183bc80fb 0x191a04ec09d0185) (w 0x12a38ac6650db2 0x142c17880b703f2 0x10dc33a834b0cd2 0x10a41a086150862))) (q (q (w 0xf1c341833d05be 0x149a178c17500fa 0x1c442d744378e12 0x7ec28545af8e02) (w 0x1c3e127870e8c2b 0xeea090c1710241 0x9f238bc31506f6 0x6a20ecc25f03b2)) (q (w 0x7e434b425f83fa 0x11541bf469784d2 0x1c6601f86c688ab 0x17922b1c03f0ac5) (w 0x77c13f471b807e 0xe2c2a042438486 0x1c7e1c586c88e3b 0xc62390c1fd0291))))) (q (q (q (q (w 0xc661dc83b506f2 0xa7c03283e105a5 0xb0c008829880cb 0x35c33540118592) (w 0x2bc05381cc8533 0xf8414f82ce839b 0xbb417583ca8587 0xb1e15782c68593)) (q (w 0x1a8a0d8c1b10d85 0xbae27782cf87ea 0x29605285df0831 0x12622efc4410a69) (w 0x7c60f8845388a6 0x10f224cc2570b21 0x88c35a82530706 0x19ae3808662887b))) (q (q (w 0xb6c16e855b0679 0x58416ec3410cca 0x4b2351c3c1077a 0xd041a58377046a) (w 0xf0421484310852 0x110c096c3990d46 0xe5c38442358a72 0x5d40b185270a5a)) (q (w 0x10dc29646a3846a 0x1a8c1e0839b0706 0x8d60828443046a 0x148c16e86970a15) (w 0x10c412686a3078e 0x8d611a84290886 0x110c291871305e1 0x10a433a823485bb)))) (q (q (q (w 0x1a6438842358886 0xbc62218235085a 0x108420a811f0a15 0x1dc290411f8886) (w 0x14f413486f5051e 0x1a041f985230a6e 0x107c332811f086a 0xa8203bc2f10886)) (q (w 0x1bf4191811f860a 0xa8616c84430e2a 0x14dc02182af0a8d 0x8d422185af0542) (w 0x148406883970a46 0x9dc1d7856f0a46 0xd2a03bc07702ee 0x5de19f86b30186))) (q (q (w 0x1acc310839d0b5d 0x110c11a8539067e 0xc1c208407780ee 0xbc61ce82fa8543) (w 0x110c212869905bd 0x8d603b8175046a 0x8d403b810505b9 0x8d617e82de80ef)) (q (w 0x3a424686830679 0xd1c1e086990732 0xb7a074c1750886 0x3a4178812d084a) (w 0x143a074c44302ea 0x9342b542dd882a 0xbc6137857e849b 0x4ae21582490255)))))) (q (q (q (q (q (w 0x11ba17dc2410bd9 0xc1e056810b06b2 0xd9a191c2e50da1 0x109c07986910ca2) (w 0xe0c32240f3867e 0xd6617e82bc868f 0x1b2a1cdc50708c9 0x114c0f744258c6e)) (q (w 0x10de131843883df 0x129a21cc1e90895 0xe641e0445384ce 0x11960f6827e8783) (w 0x10ea283c0ff04e5 0x32c024443b8996 0x39c34580088093 0x108c20b836506c2))) (q (q (w 0x1136053844c8997 0x1bca0e2c1c50c25 0xc0c046401f803e 0xe8c1a2450f812a) (w 0xe2418885e88aff 0x62c228810e8bd3 0xe641a246138076 0xe8e1d18700868b)) (q (w 0x178a322c0bd06a1 0x12e2115c3b90456 0x5cc22e465183da 0x160e0f3858288bb) (w 0x1bb22c0c581095d 0x30a2ecc31d0bb2 0xe941d1468b8006 0x7ec285842e8747)))) (q (q (q (w 0x10be37883ba83f7 0xdaa34bc0a30695 0x113a351c0ff084e 0x193235ac0410076) (w 0x11040fd464d884e 0x1b0e1c883b883f7 0xfba029c05f00a5 0x54c283405f8882)) (q (w 0xe3c18883b287df 0x6de0db80728767 0xa7c1a180b9069d 0xaa41c185ba8a0f) (w 0x16aa1b2c36706ca 0x2f408a4367867e 0x16ae003868a822b 0x761a4801d06ed))) (q (q (w 0xefa1bbc6390891 0x2bc226416d82da 0x15b6076856c889b 0x54c102826b0395) (w 0x16f62de82f28397 0x113e06380cd089d 0xb561c082d506f9 0xdf605b80bf0011)) (q (w 0xe9a1c0c0ad0221 0x17ca16dc2d905b6 0x59405d43a7873e 0xbc607f82f08177) (w 0x1c3a095c26b0255 0x54c139426b8882 0x81e220820684e7 0x136a2f4c2ab0bd1))))) (q (q (q (q (w 0x34c30942e385c6 0x974312868489b7 0x184e35a84908be7 0x15de13085770d35) (w 0x162a08ec1730239 0xd04332462583da 0x173e2e783b48d17 0x44220dc0470835)) (q (w 0xf5a368c10b0e32 0xa941a843d7830e 0x826104825e854b 0x97e1c685710d19) (w 0xaae18882ab0b75 0xee2048c06d0121 0x3441ad45718622 0x436069810c86b7))) (q (q (w 0x101420481ad03dd 0xbe184802e835b 0x138404982ef00e5 0x3ea039c1a703f2) (w 0x99c2a940fb87ea 0x10fc1de41ef819e 0xcdc1f682f283f3 0xc2606086fe85df)) (q (w 0x53219bc5550c1d 0x1b5410b40338066 0x152c1da421783b2 0x8dc0cd84c68813) (w 0xd1c288419b808a 0x11c1b280c50456 0xe442be85b28457 0xd1e1c8841a846f)))) (q (q (q (w 0x14aa1b2c5650d09 0xfdc34344e181ae 0x192a288c6390992 0x12ba1c2c38506f2) (w 0x1714361436586ca 0x146a295c39104ce 0x99c1ec454b8c7e 0x741a543d98c1e)) (q (w 0x1bec204401d8852 0x51411784970d0e 0x79418f84870d36 0x19542d0851b03ba) (w 0x8be1fa82610722 0x181a2aac7010691 0x1854146454b8a96 0xb41ac428d8522))) (q (q (w 0xbc03685e7011a 0x7e619981f8811b 0x532148c3890ae1 0xa9209ac14f026a) (w 0x2b40d5414f817e 0xd660218380854b 0x13aa1c0c0470b95 0x61436045718baa)) (q (w 0x5ec10e82630442 0x7742c3417b82fa 0xa5c2b841898312 0x19242c880af0082) (w 0x15442b284f9086e 0xc6c3438387071e 0x1adc1b741dd87ea 0x13f413c85c9080a))))))) (q (q (q (q (q (q (w 0xe3c0ee84af09c6 0x6241cd868703ca 0x62618d825d07ea 0x1b6a0eec59b0a5d) (w 0x14820f2c30f0642 0x55419081e50396 0x98e33686fe8397 0x108c05f845707a1)) (q (w 0x17aa14bc34906a2 0x19b429340bf817e 0x55c353436f8012 0x15741a2870088af) (w 0xf2a1a2c33f0cc6 0xa7614e83e907ba 0xf121e5c4410519 0x93430145718482))) (q (q (w 0xe6a126c441051a 0x90c24c428d83da 0x197a121c27903b2 0x14c16682b706fa) (w 0x16f224cc29f079e 0x126416f857d87e2 0xd04211829f00ca 0xb44176823480cb)) (q (w 0x108c14f83e10af2 0x1941e780530682 0xb442e182348933 0xa5c21942d18846) (w 0x107c16f82ed052f 0x107c14b45798682 0x102c38f84fc852f 0x14ec29e852103d6)))) (q (q (q (w 0xa5c1f185390a5e 0xb441ee8579064e 0xc3c029833f053e 0xf3c1a08065065e) (w 0x30a029c6650932 0xd4421183430bc2 0xf74029829f0692 0x15419282de80cb)) (q (w 0xd040da8009053a 0xd2436686ef0846 0x15603283dd053e 0x19629484e10a61) (w 0x6d6085818308a1 0x125214bc3d90a65 0x1a3c29c429d83b6 0x61c0cc810685a3))) (q (q (w 0x101c25a410781ae 0x14cc11486648333 0xac29081eb020e 0xeb4004804f0052) (w 0x148c29e80a3002a 0x14e402a803700a6 0x5614f83510d1e 0xa7c00a83430691)) (q (w 0x140c98296802b 0x148c13b81630ade 0x6640ee40058a76 0x1429a824103d2) (w 0xefc00f83d107c6 0xadc182800906de 0x108c1a1857d0c8e 0x1a3c29e80530cca))))) (q (q (q (q (w 0xb4c1f0852f059a 0x15429d868b065e 0x732002c29f002a 0xd7200fc6d10072) (w 0xc3c2d24029815e 0x5401482a90586 0xa60298523000a 0x167c2cb84470b09)) (q (w 0x35c06885330a5a 0x148c02a8029018a 0x2400283af00a6 0x692014c00b0a0e) (w 0x76c0f08565045a 0x1794225843908de 0x14bc01f817d093e 0x14f4057812f0052))) (q (q (w 0xa6029852300aa 0x76c27684970631 0x112c23c8245047a 0xfc0be8563093e) (w 0xae29180af0a5e 0xee418785950585 0x11bc23c854d09da 0x177201cc005002a)) (q (w 0x90429a820b04de 0x1b2424e403f8472 0xf4290803f0432 0x4442968533001e) (w 0x2bc01c851f0532 0x148c01485270056 0x14c02a853d000a 0x4c40098218801f)))) (q (q (q (w 0x3a009c47f0b3a 0x3e16880050716 0x1a3c29c80250009 0x9606280530a46) (w 0x1aac28c80df08a9 0xd5c32584e308b2 0xacc1c583f50b1a 0x31401280ad0053)) (q (w 0x148c02a853d000a 0x96347853900a6 0x14cc0d382730a41 0xe2c1e985850b9a) (w 0x14f400283af088e 0x148c347853900aa 0x14d4271802500a6 0x14b4068822e8057))) (q (q (w 0x15429e80050056 0x148c29a868f0a72 0x354024402b80a6 0x42c088859b08ca) (w 0xac29380ad0482 0x148c00782c10a6a 0x14f4347853900a6 0xae23784af00aa)) (q (w 0xe2c18c86c70215 0x14c291800f015a 0x14f4002868f0a72 0x3e271846f00aa) (w 0x34403f81cb0a59 0xb7c03580290012 0xb8c198816b06da 0x17341dc85210626)))))) (q (q (q (q (q (w 0x141c127838b076a 0x138c015800f0a4e 0x15429e8005002a 0x1a3c29c80530a46) (w 0x19ec002400f804a 0x1a3c29c80550a7a 0x3e00780258aca 0xcc422a836d05bd)) (q (w 0x30c1a6402b825e 0x1c001802b0c8e 0x1e02982bf060a 0x12b411384470c09) (w 0x23c0eb80c50396 0x54c02d80290106 0xc6429385070056 0x1c161852f003e))) (q (q (w 0xc3c18982db0752 0x1aac2e683b90a42 0x11bc27184fd076a 0x14e40078383004a) (w 0x5400283af0d1e 0x14c14f853d0a46 0xc6c343400580aa 0x96c06d8570800f)) (q (w 0x560298522801f 0x30a00fc68b0b5d 0xcbc36c8675023e 0x197c00f841f0686) (w 0x5408286650d16 0x2ac29c40158886 0x7e0b1821b00ca 0x7540f981870a5d)))) (q (q (q (w 0x94c2a882210306 0x6a4085855308de 0xe0c1ce801e804b 0x9200fc4430d32) (w 0x10d421883f30856 0x6d40ea40258886 0x9414082850a16 0x960b1821b00ca)) (q (w 0x94359809d06c5 0xef4181830105fa 0x1a640b7807d003e 0x15ba00fc0a30886) (w 0x149a012c53904b2 0xcfc0128029815a 0x1a640b7801f0696 0x7e2218277075e))) (q (q (w 0x14e2012c3a10655 0x148a015c5370cc2 0x7e221807d003e 0x6c201cc12d0b5d) (w 0x107420f84290e02 0x7c1f386810cde 0xa41cb835c807b 0xa60ff87030a5a)) (q (w 0x7c01e84430c01 0xfe1cc82de807b 0xcd415780290a5d 0x5429b852301ae) (w 0x7c22180390a72 0xa40ba846a8053 0xd2c05b804a8073 0xcf40db8647040a))))) (q (q (q (q (w 0x142c1e380bf0d06 0x5d401c8249049e 0x110c00f803d0052 0x5742464015802a) (w 0xa61f68410803f 0x7b4297811d0a41 0x106410b403983d2 0x3041b3403d8e36)) (q (w 0x12e244818c8093 0x382027c5b10a71 0x14241bb4065804e 0x44408587170082) (w 0xd92035c47709d2 0x3c4004407d87ea 0x5c435f407f81ce 0x1d62438074811f))) (q (q (w 0x6e2028c0510a5d 0x14cc141822304da 0xc42ae83ab06e6 0x3c408d817506c2) (w 0xc62b686af0012 0xc601884270a65 0x19f2055c5df0ab5 0x14540eb819d0792)) (q (w 0x14f425383f50a5e 0x14b413b82670156 0x14ec29b831d0ada 0x23c290811b02ea) (w 0xd241d5838301e2 0xc42b68305006a 0xc6078811b02ea 0xd621682870865)))) (q (q (q (w 0xf9c29e83f50a25 0xb7401ac03507c6 0x14dc18e83830062 0x148408d81750a76) (w 0xd2018c0f1011e 0xc74018867f0722 0x14b4290853b0a6e 0x46c0ba808f0ada)) (q (w 0xad2018c05301e2 0xae419f829b003a 0x95c0ef8496803b 0x76435b827904fe) (w 0x23e10a812a806b 0x9205fc3a50c59 0xe24155402582c2 0x1ce0e980728187))) (q (q (w 0x66a009c0b10025 0x80429740df83ce 0x3c6101852e81cf 0x14ba083c1f30a5d) (w 0x834297411d8416 0x4ae1ef852e823f 0x14ba098c20f0a5d 0x7d4297416383ee)) (q (w 0x186030852e82df 0x14ba02ec05d0a5d 0x134297405980b2 0x5f60c7852e809b) (w 0x14ba0bfc17f0a5d 0x674297418d8322 0x6460d0852e831f 0x6020c9c19f0a5d))))))))) (q (q (q (q (q (q (q (q (w 0x6540334181832a 0x65626081f080cf 0x11b20ccc12b081d 0xfe41ea419b8722) (w 0x67e2ef858e833b 0x14dc29c82af06b5 0xfe1ce803e8343 0xcfc1a5862304c5)) (q (w 0x6cc00b8180834b 0xccc1f483d105e6 0x60605b8116802f 0x220d8c05d0c65) (w 0x3be29f811b01de 0x220c0c0e50301 0xc20d9c0ef00a2 0x40411141b580a2))) (q (q (w 0x2dc0044101831a 0x6e6329865c836f 0x10f41c1818307b5 0xfd427785650bfa) (w 0xc32780308307 0xbc0a64031867e 0xcfc2b483608397 0xeac185870683a7)) (q (w 0x74e1f381fb03a6 0x6d6001833f0369 0x6e2077c6a501dd 0x21400441b9867e) (w 0x52c0a68125024e 0x52e0268640810b 0x59a0eac2fd0541 0x1c042fb4167823e)))) (q (q (q (w 0x76e17f836a83b3 0x104a0eec39d099d 0x5c09583eb01e2 0xd24179842300e2) (w 0x53c22e870107d2 0x5e37081690666 0x6ca038c6e105bd 0x3c60ba81810362)) (q (w 0x1c628183c100e1 0x5fc03680e70375 0xfcc0bf83cc8303 0x14402e80088363) (w 0x17620c86e880a3 0x1720d9c6b705ad 0x20c16f405d89f2 0x6061f9818083bf))) (q (q (w 0xcea0f0c11d0511 0x25428781bb05da 0x39c04a41bb80da 0xaea04ac15300da) (w 0x10c24d41e781fa 0x13402c800883d7 0x16609a85aa809b 0xb7c004806f0295)) (q (w 0x7b60a981358092 0xbe01780330579 0xfbc0a9808d0d45 0x40c2cc80088067) (w 0x4061378100811b 0x24a0b3c44102cd 0x77e0a9868903be 0xb7a0f9c15b0499))))) (q (q (q (q (w 0x4c434481df065a 0x7de0be850a83eb 0x20c04883a50dc9 0x20e0a980ff065a) (w 0xe1c18a803505ad 0xc7c23081aa8123 0x7d60a981f48357 0xff425141ff806e)) (q (w 0x1482100c25d071e 0x7fe376811103fe 0xe3c18883f90d0d 0x13b427b82f48407) (w 0x71c20e81b0840b 0x6c612583e70866 0x10741ff82c905bd 0x157a0e3c413081a))) (q (q (w 0xbdc0ff823f015e 0x13a4296827904fa 0x190c064831f08f2 0x18ec21d851b0a32) (w 0xdb41c3850d06e2 0x14dc26d825d0806 0x8fc04c81ea8417 0x17b40f782370b6e)) (q (w 0x10542a140998722 0x31418f836b04f2 0xdd430b862f098e 0x66419682350a42) (w 0x16fc30482df07fe 0x6f40b180990a5a 0xb9409583e70362 0x82c22a82e305c2)))) (q (q (q (w 0x100c19f812f0406 0x97433985230a6e 0xee435b84d68133 0xe3c188820109be) (w 0x66612e845506fe 0x138c27782ad0339 0x11541c783110772 0x8fc11d81f0833b)) (q (w 0x13a413c827d05ee 0x143428d8519063e 0x20c0f64201870e 0x189a041c0a10262) (w 0x14dc2908375063a 0xc7c27881c483db 0x1434100851b0a2e 0x20c29682610806))) (q (q (w 0x14dc1b6838703da 0x7c20e2c6730a46 0x8fc11d808b07f6 0x17b411b81ed0d0e) (w 0x124004408b8722 0x182416f81e703e3 0x109c19f85bf0142 0x14b4130808a8403)) (q (w 0x100c33985230402 0x7140ce82e1062a 0x4bc29b80990a66 0xcc296408b800a) (w 0xe0c1c881d70a42 0x14dc003839b051a 0xc7c0d1400787ea 0xdfc10284bb0067)))))) (q (q (q (q (q (w 0x16d4191409988aa 0x101435184ff0552 0x26417082e90c12 0x14cc00382610a5a) (w 0xcfc097818907ea 0x148c003c5370636 0x626045853d0ce6 0x6240cec3870ae9)) (q (w 0x22c29e85370636 0x67404c408b800a 0x1ac25b40998636 0x5e433b41898b52) (w 0x12c42ce82190256 0x188420b85330b52 0x2dc00483a306c2 0xbec296833f0482))) (q (q (w 0x1574380419d8146 0x62429984270afe 0x3dc051819d0a46 0x14dc334834b0692) (w 0xbec296833f0482 0x74315419d8a4e 0x7614d86690c12 0x149c17d852d033a)) (q (w 0x33c10f419d867e 0x1a20e2c241019f 0x42c05284670136 0x11e424181ab0346) (w 0x13b401d8041063e 0x2b435e83b90c7a 0x16a2034c31b0482 0x904348853300fa)))) (q (q (q (w 0xbec29683a300fb 0xe0c3108532814b 0x90429b80690312 0x28c0528523000a) (w 0x14f4334834b0692 0x1a619f8527033a 0x1a2052c0050a6d 0x1a6045852706f6)) (q (w 0x6e2045c2410be5 0x67604e85ab0d1e 0x6e612085810b51 0x38401083670011) (w 0x178c08880a3014e 0x11c1a984730e36 0x12ec30e82368043 0x80622a837f0622))) (q (q (w 0x2841dc802109c9 0x66422a85330622 0x66629680690a4e 0x80417182e50b6d) (w 0xc7c23c803c8403 0x146c06680c7007b 0x8041b8850d090a 0x17b4130823b0406)) (q (w 0xe8c17740cd808e 0xb8403780990a7a 0x7b4066852d0c12 0x1a429b85270706) (w 0x2661c880cc80df 0x3360f4831b01f5 0x77c186802d00cd 0x7f4044832d07fe))))) (q (q (q (q (w 0x16fc05981d906ce 0x1642b286c4805b 0x3dc004846f00f6 0x28c06080b90222) (w 0xc540cc4059820a 0xb405180590a8a 0x4140f680cd0a7a 0x26429680470a4e)) (q (w 0x166034853700de 0x28c06f802d0a41 0xb2c26384790222 0x1c22a853d05ca) (w 0x1641c383b1071e 0x11c03780990a5a 0x149c08280690a6e 0x8141214007800a))) (q (q (w 0x44423b8479096e 0x2b40028537008e 0x1c1bd83790482 0x118c299400780d2) (w 0xbec29683a30c9a 0x19cc2938241067e 0x148c034833f0692 0x19a40ce4007800e)) (q (w 0x155a016c33f0b26 0x9440c0405984ba 0x2400d81ba80cf 0x4f40a58125009a) (w 0x9440d381530166 0x1c2034c06d01ce 0x164c340843f026e 0x109c081834480df)))) (q (q (q (w 0x12bc37440898d66 0x224299805904ba 0x1bc16a853d0976 0x1be003853b025e) (w 0xe0c1cf85770a59 0xb7a044c5270482 0x10fc0fc812d03ba 0x14ec03780890133)) (q (w 0x3e40bb40b9800e 0x30629681c50a66 0x14cc045c3f50115 0x304066c527074e) (w 0x1bc04485270a46 0x2e429e80070a76 0xe7421f80168113 0x5e04c803f0732))) (q (q (w 0xfe1cc839d0cd5 0x5c01f807d0a79 0x22403780178a4e 0x71a003c0070a76) (w 0x1b72037c55907ce 0x94c1eb407d8722 0x27c09f408987ea 0x6ec036804d027a)) (q (w 0x4740f0826902fe 0xcfc115406d82d6 0x14ec29b853d0636 0x93c0d28427033e) (w 0x81a04fc0070a6a 0x1c0408181d503b6 0x15641238429054e 0x1c0cf83e703f6))))))) (q (q (q (q (q (q (w 0x14b205cc427067e 0x1f415483830d46 0x2e429e85d10dba 0x11c423a859d0986) (w 0x1429b80470222 0x2b419f80070a6a 0x148c29d809f0a4e 0x55419b852c813f)) (q (w 0xdaa05cc24f039e 0x1c041d180f703aa 0x91c2b48429054e 0xcfc1f381fb0ab2) (w 0x8740cb849e8183 0xf942c484950816 0x174436e82f90c6e 0x614060853d0636))) (q (q (w 0x154426185010d26 0x11c423784750b3a 0x11c0f781110a5a 0xde405680050a6e) (w 0x14cc05c852706f6 0x1c29a853b013e 0x130c109409f8a46 0xe3c23a84e508aa)) (q (w 0x1b740888021070e 0x14b4050807d008e 0x86c097853d00fa 0x22010c1a50a6e) (w 0x2841d181d903ce 0x139c361852d0b7e 0xd9c14a84eb0986 0xcfc01080a30bee)))) (q (q (q (w 0x14dc18d8047084e 0x84a010c53d034a 0x11e422a84c309da 0x4441c3838f08ea) (w 0x4bc29e80470dba 0x15aa05cc0050a6e 0x21c20a814d0cb2 0x3dc0ec800903ce)) (q (w 0x5542df84a50746 0x131c255860f0a5a 0x17dc1b3829509d6 0x14dc02380b90146) (w 0x93c29e833f000a 0x8429980070a6a 0x27c2ef85230a76 0xaa40084021800e))) (q (q (w 0x11d435184930986 0x44429683830c72 0x11c18d807d0dba 0x4619f80050a6e) (w 0x112c24f86370539 0x1f605680470dba 0x42016c4270059 0x462918527015a)) (q (w 0x1f4254818702f5 0x2b4002853700d6 0x149c1bd80110a66 0x27c2ef853d0042) (w 0x46291853b000e 0xa3a010c1070c3d 0x14b203ec15504e2 0x14cc03e80878a56))))) (q (q (q (q (w 0x41c29e831b0042 0x142c2819f0a6e 0x1f60038535049e 0x404046830906cd) (w 0x7b2046c42704de 0x1b4046852d0722 0x1b6002824f0a76 0xe3c0f3863108a9)) (q (w 0x23619f8383070e 0x27e2b586f90269 0x554033811d009a 0x2340f640678b7e) (w 0x1824042408d800a 0x10cc32c83f10ad6 0x3f4033808d082a 0x16fc25281f10006))) (q (q (w 0x21c127812f02aa 0xc6c29a806d0a66 0x177c29e80050a6e 0xe29d800700fa) (w 0x4740268069013d 0x55412784a50b7e 0x2436785f6809b 0x10a403740678612)) (q (w 0x17c08f85590256 0xfd4354405f8bbe 0xfdc0d6406d871e 0x142428884c904ca) (w 0x10402184790216 0xee431e823309da 0x6a2036c31b00da 0x1b2037c081011e)))) (q (q (q (w 0x2b403585050a32 0x14ec00285370a7a 0x6a4285865880db 0x88c210821102fa) (w 0x1f613780ff05e2 0xdec03e806d0a65 0x14ec001852706f2 0xe003853500be)) (q (w 0xc6c00186b10a59 0x1429b805f0a7a 0xe29d80070a6a 0xa00ec33f0039) (w 0x1ba001c5230022 0x47402d81e5012a 0xc8429b852100c6 0x460aa830f0636))) (q (q (w 0x5600a80770a65 0x12619f80490c41 0x16e00380150a69 0x6d40db40038006) (w 0x14d419f834b0cd2 0x1b6001800700c7 0xe8c3158089005d 0x14cc29e815b017e)) (q (w 0xbe15180530062 0xbc296839108a5 0x2dc00480310a66 0xcfc1a586690692) (w 0x14f400385350006 0x1572004c53b00da 0x19a41a4870100fe 0x15642b4841f0852)))))) (q (q (q (q (q (w 0xc00485df07ce 0x14b2001c05b000e 0xd640d640078746 0x13d43508479086e) (w 0x195c27685050a32 0x14dc18d85c900d6 0xfd42a5852d003a 0x14f413b80ad0006)) (q (w 0x2401685328013 0x2629d85230a4e 0xdd42ff861109f5 0x19c07e804d0a42) (w 0x4400e84a50a6e 0xfd42a5852d02aa 0x14ec127853d0006 0x13a41c885d28023))) (q (q (w 0x14cc03e852d0c32 0x14f429d80030022 0x17a004c5230012 0x7dc145401184ee) (w 0x4ac0c8401d8446 0x260088008805b 0x14841ba831d0bb5 0x954374402f8a6e)) (q (w 0x43406480410832 0xc6c21781ab0222 0x17242768479063e 0x18d4069805c809b) (w 0xc7c25580af04ba 0x14dc02685c909da 0xc29d85350a7a 0x1360048523000a)))) (q (q (q (w 0x704118809b0c25 0x4cc13f842f0222 0x9040568279054a 0x5bc12581ae80b7) (w 0x1a41f783a5026a 0x31c29681530b7e 0x68c2238419012e 0x14dc2e484ed063e)) (q (w 0xc29a853b0a7a 0x10bc08880230082 0x120c02d8527005e 0x13b418f847908c2) (w 0x14dc29e831b0b92 0x16e001853b0a6a 0xec08780270b71 0x16c05780a70dee))) (q (q (w 0x13b418f84790a66 0x14d429b853d0b92 0x14b2013c0030a76 0x149a02dc60b05f6) (w 0x14cc013805b034a 0x148c0048535009a 0x9040c440278a76 0x148c29380ad0a6a)) (q (w 0xed438b8424809b 0x12dc27682a504f2 0x11c423b84790b3a 0x95c0ca405b8482) (w 0x12c4152827904fe 0x120423f85650942 0x38404d813308fa 0x42c08880230082))))) (q (q (q (q (w 0x176412082fb00b6 0x100c0018353015a 0x2429a8527009a 0x14dc013853b0a46) (w 0x6fc18a81b28047 0x9e42c583bb0766 0x12dc27685ad0a1a 0x11dc23c85510aca)) (q (w 0xeea026c25d08de 0x12dc31c84e9062a 0xf1413c85c70a12 0x1b9c059405d84ba) (w 0xecc2908387062a 0x17e34a83b50776 0x15942c584c10c91 0x13b4271831f0956))) (q (q (w 0x17411f823b00be 0x7fc05180af014e 0x66c296804d0b7e 0x14dc29d85350006) (w 0x1762df8082809b 0x4440e180c703d5 0xc7c23c827d0216 0x186411f840909da)) (q (w 0x17e2f682610722 0xbc02f805d0a59 0x17e29b84030006 0x16d433c80650589) (w 0xc7427684e508f2 0x17429083750d2a 0x14cc29b83530282 0x1244227810e80bb)))) (q (q (q (w 0x11e42d981c303d6 0x8ec20484ed063e 0x9841c88619047e 0x186c02e40658bda) (w 0x2bc05380650a5a 0x14d4001805f0146 0x14cc29b84030a76 0x240138023009a)) (q (w 0x2601380550a46 0x13ea011c3810a6d 0xc6c02380230916 0x14ec29180030a6e) (w 0x8e002853d0012 0x14b429a815f0499 0x11e4276861900b6 0x14dc01780470222))) (q (q (w 0x14ec01180090006 0x149c0028523015a 0x9ac1a3852c804f 0x2401180270a6e) (w 0x1400185230a76 0xc4404840238a6a 0x11e425b84ed0776 0x11c20d811108ee)) (q (w 0x8c00280030a6e 0x1a5c004853b0a46 0x14d400a8009867e 0x33c066852c8047) (w 0x149c12085230012 0x2741a240278046 0x14cc21385930d66 0x9e29e8009004e)))))))) (q (q (q (q (q (q (q (w 0x9e4187860d0a85 0x13f4312852102da 0x9741fa8059095e 0xc24024867f0a66) (w 0x14f40118593007e 0x262011c0270012 0x260118009007e 0x15fc2aa402380c6)) (q (w 0xd22013c33f0aba 0x3b419f83630746 0xbc1af81ca805f 0x9c1fa83d704a6) (w 0x2429e80ed02b6 0x14b41c883b6804f 0x14dc18d8003004e 0x3ca013c53d0a76))) (q (q (w 0x2401385330062 0x142011c5350046 0x140114027816e 0x60c27183ba8047) (w 0x14b4076808b0a66 0xc6c004800305f6 0x14f429b80230a4e 0xe00480530a76)) (q (w 0x8e00480e90a69 0x8c00480170005 0x7cc00440038006 0xdf42b040238006) (w 0x2ac01181d307ce 0x2429a80030bbe 0x142c00d80728047 0xf2c1498113031e)))) (q (q (q (w 0x47c0b880610a4a 0xc22280708037 0x14d4004802302ea 0x5e426586768047) (w 0x16740dc82190706 0xbe12085a90962 0x605480b10001 0x1544000812b005d)) (q (w 0x16a42d384af0316 0x4141a982fb04ba 0x149c12080030012 0x8c293824108c6) (w 0x8c00b80088003 0x6000853b0007 0x8c1a482fb000d 0x24348833f0a4e))) (q (q (w 0xc29d80010a66 0x142000c0090ce6 0xe08d8117016a 0x1b8a003c0150a75) (w 0x2940008539002a 0x13da004c53d0a6a 0x429c82cf0066 0x16c41ca848f0012)) (q (w 0x429c853d0a6e 0x13f436986ac8013 0xc5c27a84ef098a 0xabc1fa800907aa) (w 0x429c853d0a6e 0x16c40524009800a 0x14e429e80090726 0xd7429c40098002))))) (q (q (q (q (w 0x149c056838b0002 0x14e400a826b0a76 0x14d400485230002 0x14dc0008539055e) (w 0xb6419483c2802b 0x47c2ef801c802f 0x14cc13780c50012 0x14d4291801501ae)) (q (w 0x91a00ac0010a72 0x167426182c7052a 0x2b4088847108ea 0x242ef826b0a4e) (w 0x11c00085390a6a 0x1429b80150a46 0xe14247804a802b 0xec15787170bd2))) (q (q (w 0x34405682990212 0x14e400a852d0a46 0x1334296401d8002 0x429c82af002a) (w 0x93c01086ea8047 0x149c01185330bbe 0x18a429a8009003a 0x153423c84f309c6)) (q (w 0x148c0d084d909aa 0x14e400a852d071a 0x1c00280010a6e 0x1c2c22440158a6a) (w 0xe2c38681110d6a 0x14dc18380cb015a 0x7600085390a46 0x3d413a817d0445)))) (q (q (q (w 0x14cc09586cd0362 0x74293853907a6 0x148c00a853b0012 0x72403c40218002) (w 0x11541b88143028a 0xe342f4825f0d56 0x113424384e308d2 0xd7426c854d0086)) (q (w 0x1a741b485490562 0x8429680d1071a 0x429b8539055e 0x106a010c5230a76) (w 0xc5417182d7039a 0xd5401e84d88047 0x151c2dd80cb0046 0x30c157838b0562))) (q (q (w 0x5429c801d008e 0x14ec29180010a6e 0x48c009401d8042 0xe4c12b847b0832) (w 0x167425b82a50d96 0x354065847108ee 0x2b418383590966 0x50429c85370482)) (q (w 0xe0c338852106ea 0x148c004801d0002 0x115c3824013802a 0x10fc00985270b82) (w 0x4e41c18009003a 0x11ba009c0010a72 0xa4333402189a2 0x4c433885fb0802)))))) (q (q (q (q (q (w 0xdc0b08339004a 0x841ac81110a42 0x10fc2918527015a 0x14e41578009003a) (w 0x8e00985370002 0x9633385c105bd 0x58c012812b0d3d 0x10fc01186eb002e)) (q (w 0x1a6a011c009003a 0xc7c20c81bd0daa 0x136402080a70dd6 0xac42a3835d0a4e) (w 0x14b4068869d0342 0x10fc29180150046 0x14e41578009003a 0x5600985370002))) (q (q (w 0x149c05680210221 0x8629180010a72 0x55c00b86e10049 0x1ae42964017887e) (w 0x540238021002e 0x2429c82af0026 0x7429180010a6e 0x1aec29c4013800a)) (q (w 0x5629b853d0002 0x18405d84bd0225 0x760028014802f 0x14e2008c0110a69) (w 0x8629b80010a9e 0x48429085a305ed 0x4c29b80210a66 0x15400085390716)))) (q (q (q (w 0x4629a801d0022 0xbda010c0510225 0x6c011c5210e16 0xe2c00a85df02ce) (w 0x4c00880c50a6a 0x1400085390a6e 0x960a480b28037 0x36c29681f30025)) (q (w 0x1372014c0010a72 0x1484017c045063a 0x4c1c585350242 0x14cc00085390a6e) (w 0x4400d80150052 0x6e2008c0050a6a 0x135c17b401b8716 0x86400682c48053))) (q (q (w 0xabc2a0849d097e 0xa54095819302f2 0x7441878341069e 0x18401285fb03ea) (w 0xa429081310166 0x7412e838b020a 0x116c06e80d9018a 0x6c2938151017a)) (q (w 0xebc2b3852d0a6e 0x4c00880010a72 0x1440fa8022801b 0x3411c84a50be2) (w 0x54405e801d0716 0x14b429b801b0a4e 0x4400085390ace 0x14e429b845f0026))))) (q (q (q (q (w 0x3600280010022 0x24c089807b06f9 0x1484187815900c2 0x9ec17b83b903ae) (w 0xe2c2a084af09c6 0xdf4089401b8a6e 0xbdc290815900c2 0x88c0c6854109c6)) (q (w 0x14b4075801b04a6 0xe2c008824105f6 0x14cc00085390a6e 0x8200dc013001a) (w 0x2f407581510142 0x14840b28016803b 0x17e411c84e305ee 0x2f400e852d0bda))) (q (q (w 0x14e429b838b0022 0x4c00685330002 0x14da00bc01b0a4e 0x6e00085390e3a) (w 0x1c5c2b9829105ad 0x7625784e3006a 0x8617b857b0be9 0x14dc00b801b0039)) (q (w 0x6e00085390022 0x1c8200ec0570bad 0x28400e80b304ea 0x148428e80eb017a) (w 0x4c2f680210a5a 0x14dc00685330716 0x541d780010a72 0x6c2938011002e)))) (q (q (q (w 0x82413a81488043 0x4ec09380b3003a 0x2f40758151094a 0xd54269850c803b) (w 0x138c2e7865b05c6 0x14b413085f90406 0x8e40178521003a 0x5c00d85270042)) (q (w 0xebc0098537002a 0x429c838b0022 0x36002800d0a66 0x1aa2003c535000e) (w 0xc3c356840505ce 0xe5425f84fd077e 0xfd417583830726 0x57429e8537009e))) (q (q (w 0x14e4293800f0a5a 0x3429d80130002 0x162998007000a 0x1b3402880e30229) (w 0x3429d80050dde 0x14cc29c82250026 0x14ec00f80058002 0x14b2008c013001a)) (q (w 0x429c8011001e 0xefa007c533000e 0x6433381290dbe 0x2f43228169029e) (w 0x45437780508023 0x3429d801101c6 0x3c29381470026 0x1c29980010a72))))))) (q (q (q (q (w 0x9c0774005800a 0x1482007c15d0dae 0x14e407781730ca2 0x149c12080010a7a) (w 0x3c429a800f0a5a 0x3429d80050026 0x2dc01c84b88023 0x149c120801100a2)) (q (w 0x14d429e80010a72 0x14007852d01e2 0x46009800d0a76 0xc07780e500a1) (w 0x3429d801102d2 0x4a001c013000a 0x14006853b01e2 0xdf40c6802c8023))) (q (q (w 0x1d426c40158232 0x31425e802b0016 0x9ec0eb81e3002a 0x9841cb8541095e) (w 0x14b400180010a72 0x9040b98521001e 0x1407781690a4e 0x14d4009800d0a76)) (q (w 0x17ba002c5370022 0x4c0028051016e 0x4a001c00300aa 0x24006853b003e) (w 0x14b42c18006800b 0x429c8003000a 0x123400440018a42 0x14ec009800102e6)))) (w 0x1a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2297172 : (runProg 5 (evenMask 217) (s2297172,get4 s2297172 0) p2297172).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h26 h28 h44 h52 h58 h59 h63 h64 h92 h108 h110 h114 h115 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u60 := (R u58 (R u57 (R u26 Z2950 26) 57) 58)
  have u62 := (R u58 (R u57 (R u26 Z2953 26) 57) 58)
  have u42 := (R u58 (R u57 (R u26 Z2956 26) 57) 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u106 := (R (R (R Z4121 u42 42) u60 60) u124 124)
  have u51 := (R (R (R Z4151 u60 60) u115 115) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u126 := (R (R (R Z4165 u60 60) u62 62) u124 124)
  have good : Claims4 f s2297172 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1220,(R (R (R Z2858 u115 115) u117 117) u127 127),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z334,Z1635,Z3454,Z334⟩,⟨Z558,(R u101 Z1987 101),Z3829,Z558⟩,⟨(R (R Z930 u81 81) u90 90),(R (R Z2355 u42 42) u62 62),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩⟩,⟨⟨Z88,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u121 Z2941 121),Z88⟩,⟨Z455,(R u106 Z1753 106),Z3566,Z455⟩,⟨Z621,Z2031,(R (R Z3915 u60 60) u124 124),Z621⟩,⟨(R Z1040 u92 92),Z2417,(R Z1040 u92 92),(R Z1040 u92 92)⟩⟩,⟨⟨Z156,(R u26 Z1512 26),(R u126 Z3305 126),Z156⟩,⟨(R u106 Z503 106),Z1818,Z3654,(R u106 Z503 106)⟩,⟨Z724,(R u121 (R u106 Z2096 106) 121),Z724,Z724⟩,⟨(R u21 Z1131 21),(R (R Z2484 u108 108) u110 110),(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨Z184,(R u63 Z1563 63),Z3339,Z184⟩,⟨Z538,Z1905,Z3756,Z538⟩,⟨Z812,(R Z2217 u108 108),Z812,Z812⟩,⟨Z1195,(R u114 Z2689 114),Z1195,Z1195⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1224,(R (R Z2884 u52 52) u64 64),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z346,(R Z1653 u92 92),Z3505,Z346⟩,⟨(R (R Z587 u16 16) u44 44),(R u101 Z1997 101),Z3854,(R (R Z587 u16 16) u44 44)⟩,⟨(R u51 Z954 51),Z2387,(R u51 Z954 51),(R u51 Z954 51)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1391 u92 92),(R u126 (R u121 Z3137 121) 126),(R u65 Z116 65)⟩,⟨(R u26 Z465 26),Z1765,Z3578,(R u26 Z465 26)⟩,⟨Z648,Z2045,Z3965,Z648⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2431 u127 127),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z164,(R u126 Z1530 126),Z3317,Z164⟩,⟨Z515,(R (R Z1843 u44 44) u52 52),Z3665,Z515⟩,⟨Z771,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z771,Z771⟩,⟨(R u21 Z1143 21),(R u114 Z2583 114),(R u21 Z1143 21),(R u21 Z1143 21)⟩⟩,⟨⟨(R Z270 u5 5),Z1580,Z3384,(R Z270 u5 5)⟩,⟨Z543,(R u37 Z1913 37),Z3762,Z543⟩,⟨Z816,(R Z2221 u108 108),Z816,Z816⟩,⟨Z1200,(R u114 Z2791 114),Z1200,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1274 121),Z2909,(R u1 Z39 1)⟩,⟨Z403,(R Z1657 u92 92),Z3521,Z403⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z2016,Z3875,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨Z970,(R u63 Z2392 63),Z970,Z970⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1461 21),(R u126 (R (R Z3207 u110 110) u122 122) 126),(R u65 Z128 65)⟩,⟨(R u26 Z476 26),Z1774,Z3615,(R u26 Z476 26)⟩,⟨(R Z692 u16 16),Z2050,Z4055,(R Z692 u16 16)⟩,⟨(R u85 Z1107 85),Z2437,(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨Z175,(R u126 Z1546 126),Z3322,Z175⟩,⟨Z519,(R Z1868 u108 108),Z3716,Z519⟩,⟨Z804,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z804,Z804⟩,⟨(R u85 Z1166 85),(R (R u114 Z2592 114) u122 122),(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨(R Z294 u69 69),Z1587,Z3433,(R Z294 u69 69)⟩,⟨Z547,(R u101 Z1938 101),Z3787,Z547⟩,⟨Z820,(R u37 Z2285 37),Z820,Z820⟩,⟨Z1205,(R u126 (R u114 Z2796 114) 126),Z1205,Z1205⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R u26 (R Z1309 u25 25) 26) u28 28),(R u121 Z2937 121),(R u65 Z68 65)⟩,⟨(R u1 Z411 1),(R (R (R Z1737 u33 33) u42 42) u50 50),Z3545,(R u1 Z411 1)⟩,⟨(R (R Z615 u92 92) u108 108),Z2025,Z3885,(R (R Z615 u92 92) u108 108)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2409,(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨Z149,Z1500,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z149⟩,⟨(R u106 Z492 106),Z1800,Z3619,(R u106 Z492 106)⟩,⟨(R Z719 u110 110),Z2057,(R (R Z4130 u60 60) u124 124),(R Z719 u110 110)⟩,⟨(R u85 Z1111 85),(R (R (R Z2460 u16 16) u44 44) u64 64),(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨Z179,Z1558,Z3328,Z179⟩,⟨Z528,(R u101 Z1889 101),Z3724,Z528⟩,⟨Z808,(R (R (R Z2194 u41 41) u44 44) u59 59),Z808,Z808⟩,⟨Z1187,(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z1187,Z1187⟩⟩,⟨⟨(R Z323 u5 5),(R (R (R Z1629 u16 16) u28 28) u64 64),Z3439,(R Z323 u5 5)⟩,⟨Z554,(R u37 Z1969 37),Z3816,Z554⟩,⟨Z883,Z2333,Z883,Z883⟩,⟨Z1216,(R u63 (R u51 Z2823 51) 63),Z1216,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1221,Z2859,(R u65 Z19 65)⟩,⟨Z335,Z1642,Z3458,Z335⟩,⟨Z560,(R u101 Z1988 101),Z3830,Z560⟩,⟨Z936,Z2382,Z936,Z936⟩⟩,⟨⟨(R u1 Z90 1),(R Z1388 u92 92),(R u121 Z2942 121),(R u1 Z90 1)⟩,⟨Z459,(R u114 (R u106 Z1755 106) 114),Z3570,Z459⟩,⟨(R Z644 u5 5),Z2042,(R (R Z3937 u60 60) u124 124),(R Z644 u5 5)⟩,⟨(R u21 Z1044 21),Z2421,(R u21 Z1044 21),(R u21 Z1044 21)⟩⟩,⟨⟨Z159,Z1514,(R u126 Z3306 126),Z159⟩,⟨(R Z506 u90 90),(R (R Z1839 u44 44) u52 52),Z3656,(R Z506 u90 90)⟩,⟨(R Z746 u16 16),(R u121 (R u106 Z2100 106) 121),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u21 Z1133 21),(R Z2485 u110 110),(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨Z186,(R u63 Z1566 63),Z3341,Z186⟩,⟨Z539,(R u37 Z1907 37),Z3758,Z539⟩,⟨Z813,(R Z2218 u108 108),Z813,Z813⟩,⟨Z1196,Z2753,Z1196,Z1196⟩⟩⟩,⟨⟨⟨Z35,Z1225,(R (R Z2885 u52 52) u64 64),Z35⟩,⟨Z353,(R Z1654 u92 92),Z3512,Z353⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u101 Z1998 101),Z3861,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u51 Z956 51),(R u63 Z2388 63),(R u51 Z956 51),(R u51 Z956 51)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1392 u92 92),(R u126 (R u121 Z3138 121) 126),(R u65 Z117 65)⟩,⟨Z470,Z1770,Z3579,Z470⟩,⟨Z656,Z2046,Z3971,Z656⟩,⟨(R u21 Z1077 21),(R Z2432 u127 127),(R u21 Z1077 21),(R u21 Z1077 21)⟩⟩,⟨⟨Z172,(R u126 Z1536 126),Z3318,Z172⟩,⟨Z516,(R (R Z1844 u44 44) u52 52),Z3666,Z516⟩,⟨Z773,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z773,Z773⟩,⟨(R u21 Z1144 21),(R (R u114 Z2588 114) u122 122),(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨Z284,Z1582,Z3412,Z284⟩,⟨Z544,(R u101 Z1932 101),Z3763,Z544⟩,⟨Z817,Z2222,Z817,Z817⟩,⟨Z1201,(R u114 Z2792 114),Z1201,Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u121 Z1277 121),Z2911,(R u1 Z41 1)⟩,⟨Z404,(R Z1658 u92 92),Z3522,Z404⟩,⟨(R Z612 u92 92),Z2019,Z3880,(R Z612 u92 92)⟩,⟨(R (R Z985 u81 81) u115 115),(R u63 Z2394 63),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1475 85),(R u126 (R (R Z3209 u110 110) u122 122) 126),(R u65 Z129 65)⟩,⟨(R Z481 u42 42),(R u51 Z1782 51),Z3616,(R Z481 u42 42)⟩,⟨(R Z694 u16 16),Z2051,(R (R Z4062 u60 60) u124 124),(R Z694 u16 16)⟩,⟨(R u85 Z1108 85),(R (R Z2456 u44 44) u64 64),(R u85 Z1108 85),(R u85 Z1108 85)⟩⟩,⟨⟨Z176,Z1553,Z3323,Z176⟩,⟨Z520,(R Z1870 u108 108),Z3719,Z520⟩,⟨Z805,Z2170,Z805,Z805⟩,⟨(R u85 Z1169 85),(R u51 Z2613 51),(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1591,Z3434,(R Z298 u69 69)⟩,⟨Z548,(R Z1957 u110 110),Z3789,Z548⟩,⟨Z821,(R u101 Z2316 101),Z821,Z821⟩,⟨Z1213,(R u126 (R u114 Z2797 114) 126),Z1213,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1341,(R u121 Z2938 121),(R u65 Z69 65)⟩,⟨(R u1 Z417 1),(R u106 Z1749 106),Z3547,(R u1 Z417 1)⟩,⟨(R (R Z616 u92 92) u108 108),Z2028,Z3886,(R (R Z616 u92 92) u108 108)⟩,⟨(R (R Z1015 u28 28) u52 52),Z2412,(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨Z150,(R u26 Z1501 26),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z150⟩,⟨Z496,Z1809,Z3620,Z496⟩,⟨(R Z720 u110 110),Z2058,(R (R Z4138 u60 60) u124 124),(R Z720 u110 110)⟩,⟨Z1128,(R (R (R Z2461 u16 16) u44 44) u64 64),Z1128,Z1128⟩⟩,⟨⟨Z180,Z1559,Z3333,Z180⟩,⟨Z531,(R u101 Z1891 101),Z3746,Z531⟩,⟨Z809,(R (R Z2195 u44 44) u59 59),Z809,Z809⟩,⟨Z1189,(R (R (R u51 Z2619 51) u52 52) u59 59),Z1189,Z1189⟩⟩,⟨⟨Z331,(R (R Z1630 u16 16) u64 64),Z3447,Z331⟩,⟨Z555,(R u37 Z1972 37),Z3823,Z555⟩,⟨(R u26 Z894 26),Z2344,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1217,(R u63 (R u51 Z2824 51) 63),Z1217,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1222,(R (R Z2880 u52 52) u64 64),(R u65 Z21 65)⟩,⟨Z343,Z1646,Z3465,Z343⟩,⟨Z565,(R u101 Z1995 101),Z3831,Z565⟩,⟨Z941,Z2383,Z941,Z941⟩⟩,⟨⟨(R u1 Z102 1),(R Z1389 u92 92),(R u121 Z2944 121),(R u1 Z102 1)⟩,⟨Z460,(R u106 Z1756 106),Z3572,Z460⟩,⟨Z645,Z2043,Z3940,Z645⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2426,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z160,(R u26 Z1517 26),Z3310,Z160⟩,⟨Z512,(R Z1840 u44 44),Z3658,Z512⟩,⟨(R Z747 u16 16),(R u121 Z2102 121),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u21 Z1140 21),(R Z2486 u108 108),(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨Z187,(R u63 Z1571 63),Z3351,Z187⟩,⟨Z541,(R u37 Z1910 37),Z3760,Z541⟩,⟨Z814,(R Z2219 u108 108),Z814,Z814⟩,⟨Z1197,(R (R (R Z2778 u50 50) u53 53) u62 62),Z1197,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1226,Z2907,(R u1 Z37 1)⟩,⟨Z400,(R Z1655 u92 92),Z3515,Z400⟩,⟨(R (R Z589 u28 28) u44 44),Z2009,Z3866,(R (R Z589 u28 28) u44 44)⟩,⟨(R Z957 u17 17),Z2389,(R Z957 u17 17),(R Z957 u17 17)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1449 21),(R u126 (R (R Z3205 u110 110) u122 122) 126),(R u65 Z118 65)⟩,⟨(R u26 Z471 26),(R u51 Z1771 51),Z3602,(R u26 Z471 26)⟩,⟨(R Z665 u69 69),Z2047,(R (R Z3978 u60 60) u124 124),(R Z665 u69 69)⟩,⟨(R u21 Z1080 21),(R Z2433 u127 127),(R u21 Z1080 21),(R u21 Z1080 21)⟩⟩,⟨⟨Z173,(R u126 Z1541 126),Z3319,Z173⟩,⟨Z517,(R Z1866 u108 108),Z3668,Z517⟩,⟨Z775,(R (R (R u106 Z2167 106) u108 108) u122 122),Z775,Z775⟩,⟨(R u85 Z1156 85),(R (R u114 Z2589 114) u122 122),(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨Z287,Z1584,Z3427,Z287⟩,⟨Z545,(R u101 Z1934 101),Z3764,Z545⟩,⟨Z818,Z2276,Z818,Z818⟩,⟨Z1202,(R u126 Z2793 126),Z1202,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1280 121),(R u121 Z2935 121),(R u65 Z63 65)⟩,⟨Z405,Z1712,Z3524,Z405⟩,⟨(R Z613 u108 108),Z2022,Z3881,(R Z613 u108 108)⟩,⟨Z989,(R u63 Z2399 63),Z989,Z989⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1481 85),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u65 Z130 65)⟩,⟨Z486,Z1796,Z3617,Z486⟩,⟨Z698,Z2052,(R (R Z4076 u60 60) u124 124),Z698⟩,⟨(R u85 Z1109 85),(R (R (R Z2458 u16 16) u44 44) u64 64),(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨Z177,Z1554,Z3325,Z177⟩,⟨Z521,(R u37 Z1875 37),Z3721,Z521⟩,⟨Z806,(R (R (R Z2191 u41 41) u44 44) u59 59),Z806,Z806⟩,⟨Z1180,(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z1180,Z1180⟩⟩,⟨⟨Z305,Z1596,Z3436,Z305⟩,⟨Z550,(R u37 Z1959 37),Z3791,Z550⟩,⟨Z822,(R u101 Z2317 101),Z822,Z822⟩,⟨Z1214,(R u63 (R u51 Z2811 51) 63),Z1214,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z1363 u25 25) u28 28) u59 59),(R u121 Z2939 121),(R u65 Z70 65)⟩,⟨(R u65 Z434 65),(R u114 Z1750 114),Z3563,(R u65 Z434 65)⟩,⟨(R (R Z617 u92 92) u108 108),Z2029,Z3896,(R (R Z617 u92 92) u108 108)⟩,⟨(R Z1036 u92 92),Z2413,(R Z1036 u92 92),(R Z1036 u92 92)⟩⟩,⟨⟨Z152,(R u26 Z1506 26),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z152⟩,⟨(R u106 Z498 106),(R (R Z1814 u97 97) u115 115),Z3635,(R u106 Z498 106)⟩,⟨(R Z721 u110 110),Z2060,(R (R Z4162 u60 60) u124 124),(R Z721 u110 110)⟩,⟨Z1129,(R (R Z2482 u108 108) u110 110),Z1129,Z1129⟩⟩,⟨⟨Z181,(R u63 Z1560 63),Z3335,Z181⟩,⟨Z532,(R u101 Z1895 101),Z3747,Z532⟩,⟨Z810,(R (R Z2196 u41 41) u59 59),Z810,Z810⟩,⟨Z1191,(R u114 Z2685 114),Z1191,Z1191⟩⟩,⟨⟨Z332,(R (R (R Z1631 u16 16) u28 28) u64 64),Z3451,Z332⟩,⟨Z556,(R u101 Z1985 101),Z3826,Z556⟩,⟨(R u26 Z897 26),(R (R Z2352 u42 42) u62 62),(R u26 Z897 26),(R u26 Z897 26)⟩,⟨Z1218,(R u63 Z2826 63),Z1218,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1223,(R (R Z2881 u52 52) u64 64),(R u65 Z25 65)⟩,⟨Z344,Z1648,Z3467,Z344⟩,⟨(R (R Z586 u16 16) u28 28),(R u101 Z1996 101),Z3832,(R (R Z586 u16 16) u28 28)⟩,⟨(R u51 Z945 51),(R u63 Z2385 63),(R u51 Z945 51),(R u51 Z945 51)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1390 u92 92),(R u121 Z3041 121),(R u1 Z103 1)⟩,⟨(R u26 Z462 26),(R u114 (R u106 Z1758 106) 114),Z3575,(R u26 Z462 26)⟩,⟨Z647,Z2044,(R (R Z3958 u60 60) u124 124),Z647⟩,⟨(R u85 Z1060 85),(R Z2429 u127 127),(R u85 Z1060 85),(R u85 Z1060 85)⟩⟩,⟨⟨Z161,(R Z1524 u62 62),(R (R Z3315 u124 124) u127 127),Z161⟩,⟨Z513,(R (R Z1842 u44 44) u52 52),Z3660,Z513⟩,⟨(R Z749 u16 16),(R u121 Z2106 121),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u21 Z1142 21),(R (R Z2487 u108 108) u110 110),(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨Z191,(R u63 Z1572 63),Z3378,Z191⟩,⟨Z542,(R u37 Z1911 37),Z3761,Z542⟩,⟨Z815,(R Z2220 u108 108),Z815,Z815⟩,⟨Z1199,(R u126 (R u114 Z2790 114) 126),Z1199,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1227,Z2908,(R u1 Z38 1)⟩,⟨Z401,Z1656,Z3517,Z401⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z2011,Z3868,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z967,(R u63 Z2390 63),Z967,Z967⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1455 21),(R u126 (R Z3206 u122 122) 126),(R u65 Z127 65)⟩,⟨(R u26 Z473 26),(R u51 Z1773 51),Z3614,(R u26 Z473 26)⟩,⟨Z671,Z2048,(R (R Z4031 u60 60) u124 124),Z671⟩,⟨(R u85 Z1106 85),Z2435,(R u85 Z1106 85),(R u85 Z1106 85)⟩⟩,⟨⟨Z174,(R u126 Z1542 126),Z3321,Z174⟩,⟨Z518,Z1867,Z3670,Z518⟩,⟨Z776,(R (R (R u106 Z2168 106) u110 110) u122 122),Z776,Z776⟩,⟨(R u85 Z1157 85),(R (R u114 Z2591 114) u122 122),(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨Z288,Z1585,Z3432,Z288⟩,⟨Z546,(R u101 Z1935 101),Z3784,Z546⟩,⟨Z819,(R u37 Z2278 37),Z819,Z819⟩,⟨Z1203,(R u126 Z2794 126),Z1203,Z1203⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u26 Z1305 26),(R u121 Z2936 121),(R u65 Z67 65)⟩,⟨Z406,Z1725,Z3525,Z406⟩,⟨(R (R Z614 u92 92) u108 108),Z2023,Z3883,(R (R Z614 u92 92) u108 108)⟩,⟨Z990,(R u63 Z2401 63),Z990,Z990⟩⟩,⟨⟨Z141,Z1496,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z141⟩,⟨(R u106 Z489 106),Z1798,Z3618,(R u106 Z489 106)⟩,⟨Z709,Z2053,(R (R Z4111 u60 60) u124 124),Z709⟩,⟨(R u85 Z1110 85),(R (R Z2459 u16 16) u64 64),(R u85 Z1110 85),(R u85 Z1110 85)⟩⟩,⟨⟨Z178,(R u63 Z1557 63),Z3327,Z178⟩,⟨Z522,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3722,Z522⟩,⟨Z807,(R (R (R Z2193 u41 41) u44 44) u59 59),Z807,Z807⟩,⟨Z1182,(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z1182,Z1182⟩⟩,⟨⟨Z308,Z1606,Z3437,Z308⟩,⟨Z551,(R u37 Z1961 37),Z3792,Z551⟩,⟨Z823,(R Z2325 u110 110),Z823,Z823⟩,⟨Z1215,(R u63 Z2814 63),Z1215,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z1364 u25 25) u28 28) u59 59),(R u121 Z2940 121),(R u65 Z71 65)⟩,⟨(R u65 Z437 65),(R u114 (R u106 Z1752 106) 114),Z3564,(R u65 Z437 65)⟩,⟨Z619,Z2030,Z3897,Z619⟩,⟨Z1038,Z2415,Z1038,Z1038⟩⟩,⟨⟨Z155,(R u26 Z1511 26),(R u126 Z3304 126),Z155⟩,⟨(R u106 Z500 106),(R (R Z1817 u97 97) u115 115),Z3652,(R u106 Z500 106)⟩,⟨(R Z723 u110 110),(R u121 (R u106 Z2093 106) 121),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u21 Z1130 21),(R (R Z2483 u108 108) u110 110),(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨Z182,(R u63 Z1562 63),Z3337,Z182⟩,⟨Z534,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3749,Z534⟩,⟨Z811,Z2213,Z811,Z811⟩,⟨Z1193,(R u114 Z2686 114),Z1193,Z1193⟩⟩,⟨⟨Z333,(R (R (R Z1632 u16 16) u28 28) u64 64),Z3452,Z333⟩,⟨Z557,(R u101 Z1986 101),Z3828,Z557⟩,⟨(R u114 Z922 114),(R (R Z2354 u42 42) u62 62),(R u114 Z922 114),(R u114 Z922 114)⟩,⟨Z1219,Z2842,Z1219,Z1219⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2297172 ok2297172)
