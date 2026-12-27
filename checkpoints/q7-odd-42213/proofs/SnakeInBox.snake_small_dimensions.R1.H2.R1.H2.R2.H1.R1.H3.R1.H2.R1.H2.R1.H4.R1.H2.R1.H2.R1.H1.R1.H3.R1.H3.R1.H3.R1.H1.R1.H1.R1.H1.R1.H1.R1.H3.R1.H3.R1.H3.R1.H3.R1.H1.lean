import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s2722804 : Store4 := (node (node (node (node (node (lf 57349) (lf 846776247694688404) (lf 6913040483) (lf 117657945423896)) (node (lf 29138736029701) (lf 12953575607) (lf 131957302001836) (lf 29138736029701)) (node (lf 6509830169) (lf 14832771277) (lf 16712114357) (lf 6509830169)) (node (lf 4094009381) (lf 9076770979996205891734) (lf 3162371) (lf 4094009381))) (node (node (lf 1543577607) (lf 1107989974220161174) (lf 61029808136231) (lf 117660629778496)) (node (lf 118207768879251) (lf 35738154827808) (lf 140203907735759) (lf 118207768879251)) (node (lf 1351717) (lf 14966972615) (lf 1153058410315284712) (lf 1351717)) (node (lf 7449600047) (lf 16846119067) (lf 3211559) (lf 7449600047))) (node (node (lf 1677795335) (lf 35738222026805) (lf 1908841) (lf 126458199326806)) (node (lf 17593863946260) (lf 15302434948) (lf 141303419363565) (lf 17593863946260)) (node (lf 1368103) (lf 62128917192721) (lf 8188035132) (lf 1368103)) (node (lf 12953460911) (lf 69825498701911) (lf 3293509) (lf 12953460911))) (node (node (lf 6493974569610265067656) (lf 106115557138605) (lf 16712016103) (lf 139654620758136)) (node (lf 4093911067) (lf 43985163288584) (lf 2056437) (lf 4093911067)) (node (lf 11879620745) (lf 1761367) (lf 9445881518900173848766) (lf 11879620745)) (node (lf 3557187603) (lf 17114587351) (lf 3244399) (lf 3557187603)))) (node (node (node (lf 1204359) (lf 9002857884217955877012) (lf 1876069) (lf 131951596797976)) (node (lf 98966046916740) (lf 17114341567) (lf 69826572574823) (lf 98966046916740)) (node (lf 35736342700049) (lf 8707854109071898083468) (lf 16712130775) (lf 35736342700049)) (node (lf 12685025453) (lf 123709622509721) (lf 3252619) (lf 12685025453))) (node (node (lf 10134560903) (lf 4228358203) (lf 495453140528185382) (lf 131954281152576)) (node (lf 100615582834823) (lf 141300197728417) (lf 131407143362735) (lf 100615582834823)) (node (lf 1315079681447600132) (lf 16040714383) (lf 1153058410180968664) (lf 1315079681447600132)) (node (lf 12819226791) (lf 761947) (lf 3195179) (lf 12819226791))) (node (node (lf 9739988966106397196292) (lf 499771) (lf 66528037642343) (lf 125359358771296)) (node (lf 84122774184073) (lf 5839052807) (lf 9445818464107210014896) (lf 84122774184073)) (node (lf 1324114368627269638) (lf 132506252353741) (lf 69826438225983) (lf 1324114368627269638)) (node (lf 12953460909) (lf 12913153249393756520526) (lf 3244363) (lf 12953460909))) (node (node (lf 10134659219) (lf 69823350956091) (lf 16712081641) (lf 10134659219)) (node (lf 6241624097) (lf 181425459019852) (lf 2056439) (lf 6241624097)) (node (lf 1044931881714614408) (lf 52232641372183) (lf 141304358969537) (lf 1044931881714614408)) (node (lf 12550840499) (lf 53332622934096) (lf 3187075) (lf 12550840499)))) (node (node (node (lf 2483200005) (lf 34638307581975) (lf 468429893160960036) (lf 105565330604086)) (node (lf 30238247673863) (lf 12819292335) (lf 69826572574767) (lf 30238247673863)) (node (lf 15100813465) (lf 6375989319) (lf 17114783927) (lf 15100813465)) (node (lf 15906218149) (lf 123159866687640) (lf 3350935) (lf 15906218149))) (node (node (lf 13355835527) (lf 16845873339) (lf 127008828350631) (lf 1835104)) (node (lf 118209782145171) (lf 9445602264933595480224) (lf 1974385) (lf 118209782145171)) (node (lf 15369347237) (lf 62128917192783) (lf 1007675) (lf 15369347237)) (node (lf 16040452239) (lf 761933) (lf 3326251) (lf 16040452239))) (node (node (lf 9731907717) (lf 4362575917) (lf 7584161893) (lf 126459138850916)) (node (lf 720660063086346376) (lf 127008023109831) (lf 1007715) (lf 720660063086346376)) (node (lf 12282290311) (lf 1080978823360118928) (lf 69826371108926) (lf 12282290311)) (node (lf 132504104607917) (lf 123710025162959) (lf 3178833) (lf 132504104607917))) (node (node (lf 14161240211) (lf 69823216705591) (lf 7584194637) (lf 14161240211)) (node (lf 999887088542466190) (lf 14631420108) (lf 2056419) (lf 999887088542466190)) (node (lf 163831125229612) (lf 51682885550102) (lf 141303956250849) (lf 163831125229612)) (node (lf 12550824083) (lf 53332488618016) (lf 1179664) (lf 12550824083)))) (node (node (node (lf 11074084997) (lf 34088551759894) (lf 9003074085041038983332) (lf 125356540198966)) (node (lf 47832446984199) (lf 1581121) (lf 13503584177088541343790) (lf 47832446984199)) (node (lf 106113677861009) (lf 4058707078566841466894) (lf 2039929) (lf 106113677861009)) (node (lf 4228259887) (lf 6376104027) (lf 3195173) (lf 4228259887))) (node (node (lf 7305658333200028598407) (lf 12550824091) (lf 8781695141208057757862) (lf 2031736)) (node (lf 1253401) (lf 5167947781) (lf 508967238281003088) (lf 1253401)) (node (lf 99517413499013) (lf 62128917192781) (lf 17114816699) (lf 99517413499013)) (node (lf 62126769446957) (lf 1826911) (lf 3211583) (lf 62126769446957))) (node (node (lf 9731956871) (lf 4094074925) (lf 136904835916005) (lf 136354877866086)) (node (lf 972865490711134344) (lf 117661570228358) (lf 811059) (lf 972865490711134344)) (node (lf 127005875298439) (lf 5839151123) (lf 9445881521099734106334) (lf 127005875298439)) (node (lf 8855301943827497320592) (lf 15101321423) (lf 3228003) (lf 8855301943827497320592))) (node (node (lf 29138736029715) (lf 106115691405495) (lf 13429734148748914294828) (lf 29138736029715)) (node (lf 999903581216882830) (lf 6241755205) (lf 1859763) (lf 999903581216882830)) (node (lf 1417261) (lf 122609976533143) (lf 1157564758855909600) (lf 1417261)) (node (lf 32988906012692) (lf 9445746397716005191840) (lf 139647641436176) (lf 32988906012692))))) (node (node (node (node (lf 155655) (lf 1098981675319574692) (lf 194620404039779) (lf 123155503644696)) (node (lf 3556941829) (lf 140200686117047) (lf 131957301805228) (lf 3556941829)) (node (lf 4362346513) (lf 15906513101) (lf 16443547829) (lf 4362346513)) (node (lf 7315234853) (lf 9076798002144061472918) (lf 3187075) (lf 7315234853))) (node (node (lf 2617434119) (lf 1107986125593821334) (lf 495453140528414790) (lf 123158187999296)) (node (lf 10268893319) (lf 141300197744829) (lf 140203907735727) (lf 10268893319)) (node (lf 29140078338053) (lf 16040714439) (lf 1153058410315284696) (lf 29140078338053)) (node (lf 11879702695) (lf 1810525) (lf 3227943) (lf 11879702695))) (node (node (lf 13745036271621) (lf 4362575931) (lf 62129454243941) (lf 131955757547606)) (node (lf 13745371906056) (lf 1630279) (lf 141303419363505) (lf 13745371906056)) (node (lf 56628540203047) (lf 101553901350691461298487312) (lf 7248511036) (lf 56628540203047)) (node (lf 16174686383) (lf 69825498701903) (lf 3342661) (lf 16174686383))) (node (node (lf 7674638256168252850312) (lf 105565801365676) (lf 136905372803301) (lf 7674638256168252850312)) (node (lf 6241394715) (lf 57179302821896) (lf 2007267) (lf 6241394715)) (node (lf 15637815461) (lf 52232641470535) (lf 9408965512754617893054) (lf 15637815461)) (node (lf 3959873587) (lf 17114587343) (lf 3285391) (lf 3959873587)))) (node (node (node (lf 9798992004) (lf 1098981675319459988) (lf 59930162274341) (lf 136349643374616)) (node (lf 1237015) (lf 12819325111) (lf 62129856897103) (lf 1237015)) (node (lf 53330676293657) (lf 5436465223) (lf 16712130743) (lf 53330676293657)) (node (lf 15906250925) (lf 136903762043033) (lf 3260675) (lf 15906250925))) (node (node (lf 11208302727) (lf 4094124083) (lf 131407277777095) (lf 136352327729216)) (node (lf 118207768879239) (lf 869299194305052832) (lf 140203773255855) (lf 118207768879239)) (node (lf 1315106069726666756) (lf 1712209) (lf 2056315) (lf 1315106069726666756)) (node (lf 11745419407) (lf 6510321741) (lf 3244331) (lf 11745419407))) (node (node (lf 84122371432583) (lf 35738221977645) (lf 7584161895) (lf 126458870415456)) (node (lf 119307817394327) (lf 6912794631) (lf 9445818464107209818288) (lf 119307817394327)) (node (lf 12282355879) (lf 123709085556881) (lf 69827176546398) (lf 12282355879)) (node (lf 11879686289) (lf 12913288357932669026382) (lf 3260747) (lf 11879686289))) (node (node (lf 14161191059) (lf 35738356211759) (lf 1117024664621465828) (lf 14161191059)) (node (lf 6241624085) (lf 1695949) (lf 2023651) (lf 6241624085)) (node (lf 127554490237064) (lf 51682885648454) (lf 141304358904033) (lf 127554490237064)) (node (lf 12148170899) (lf 53332622934048) (lf 3219847) (lf 12148170899)))) (node (node (node (lf 4630683653) (lf 34088551858214) (lf 9003074085041039229092) (lf 1490998)) (node (lf 47830433718279) (lf 140200551833775) (lf 69826438291535) (lf 47830433718279)) (node (lf 12953329809) (lf 5302181903) (lf 16577781975) (lf 12953329809)) (node (lf 15906349229) (lf 136354006220952) (lf 3211529) (lf 15906349229))) (node (node (lf 11208417415) (lf 12819325107) (lf 131407143297191) (lf 1867876)) (node (lf 12282159239) (lf 1153027620231053472) (lf 62129856946257) (lf 12282159239)) (node (lf 12148056197) (lf 53331750412305) (lf 8523833435) (lf 12148056197)) (node (lf 8781505959783715618958) (lf 15034196186) (lf 3178801) (lf 8781505959783715618958))) (node (node (lf 10268778629) (lf 4362575917) (lf 8121032805) (lf 136354743648356)) (node (lf 7969714099905612644488) (lf 118211393151111) (lf 1007699) (lf 7969714099905612644488)) (node (lf 15503646887) (lf 1080987069898670224) (lf 141304358985967) (lf 15503646887)) (node (lf 16174817457) (lf 140202833862871) (lf 3211615) (lf 16174817457))) (node (node (lf 7748434236364146507923) (lf 69823216672815) (lf 7584194605) (lf 7748434236364146507923)) (node (lf 999903581619568790) (lf 5436448837) (lf 2056403) (lf 999903581619568790)) (node (lf 1433773) (lf 119311441748167) (lf 141303956250817) (lf 1433773)) (node (lf 837769598330101906) (lf 123710025179297) (lf 117657408552976) (lf 837769598330101906)))) (node (node (node (lf 13221568645) (lf 105015642841255) (lf 1892455) (lf 126456051843126)) (node (lf 10256777044238822162438) (lf 35738289143856) (lf 140203907735783) (lf 10256777044238822162438)) (node (lf 123705863905425) (lf 14027448519) (lf 141303956283609) (lf 123705863905425)) (node (lf 7449485359) (lf 4501428942933745877018) (lf 3227941) (lf 7449485359))) (node (node (lf 1122313) (lf 16845856923) (lf 9076843046387410583718) (lf 2080894)) (node (lf 13745439023113) (lf 6778560517) (lf 508967238281003056) (lf 13745439023113)) (node (lf 125906229502117) (lf 7584096337) (lf 139654822838458) (lf 125906229502117)) (node (lf 62126769446929) (lf 53332690034775) (lf 3277119) (lf 62126769446929))) (node (node (lf 11745239183) (lf 499765) (lf 15638257893) (lf 139653412798566)) (node (lf 972865490711117960) (lf 126457663250566) (lf 679987) (lf 972865490711117960)) (node (lf 1035927981531652230) (lf 14698602707) (lf 9445881521099734106302) (lf 1035927981531652230)) (node (lf 1466419) (lf 17114603743) (lf 3178861) (lf 1466419))) (node (node (lf 3556941843) (lf 12953575611) (lf 132507057823949) (lf 3556941843)) (node (lf 1318945) (lf 7315497029) (lf 1728691) (lf 1318945)) (node (lf 3288703013) (lf 9076798002144061571270) (lf 1157564758855909568) (lf 3288703013)) (node (lf 29140413874196) (lf 9445746397716005126304) (lf 100065759117336) (lf 29140413874196))))) (node (node (node (node (lf 141838207991812) (lf 1098981675319574676) (lf 15504023779) (lf 125354526933016)) (node (lf 99516071190675) (lf 12953575599) (lf 130307430383788) (lf 99516071190675)) (node (lf 6509830161) (lf 14027432077) (lf 17114800375) (lf 6509830161)) (node (lf 7315365933) (lf 9076798001593970114710) (lf 3195139) (lf 7315365933))) (node (node (lf 4764917767) (lf 1107989974220062870) (lf 495453140528414758) (lf 125357211287616)) (node (lf 12282175639) (lf 141300197744817) (lf 140203773452495) (lf 12282175639)) (node (lf 55528894341157) (lf 13893165199) (lf 1121531563521933528) (lf 55528894341157)) (node (lf 12819243183) (lf 6510321755) (lf 3309863) (lf 12819243183))) (node (node (lf 1677795333) (lf 4362575931) (lf 66527500755045) (lf 136353804124246)) (node (lf 17593863946248) (lf 5839118407) (lf 141303419347121) (lf 17593863946248)) (node (lf 56628540137479) (lf 132506252353743) (lf 2089087) (lf 56628540137479)) (node (lf 106114751783057) (lf 69825364451415) (lf 3162443) (lf 106114751783057))) (node (node (lf 7674638256168252833928) (lf 1564735) (lf 16175145189) (lf 7674638256168252833928)) (node (lf 4093911061) (lf 57179973926920) (lf 2007251) (lf 4093911061)) (node (lf 96768164659336) (lf 52232641470487) (lf 141304358969585) (lf 96768164659336)) (node (lf 3691405331) (lf 9371954918371161194702) (lf 3342703) (lf 3691405331)))) (node (node (node (lf 2483101701) (lf 1499191) (lf 486445941139456068) (lf 139648178307096)) (node (lf 30238247673875) (lf 140200551866551) (lf 62129856897071) (lf 30238247673875)) (node (lf 10805780625) (lf 6376005711) (lf 17114783975) (lf 10805780625)) (node (lf 12684992677) (lf 136904298930329) (lf 3293443) (lf 12684992677))) (node (node (lf 13355786375) (lf 4501284810151336230938) (lf 128108608413863) (lf 139650862661696)) (node (lf 118209782161559) (lf 1153027620231151792) (lf 1080995317645164718) (lf 118209782161559)) (node (lf 12148121765) (lf 6510223439) (lf 1040507) (lf 12148121765)) (node (lf 16040452263) (lf 6510321741) (lf 3260715) (lf 16040452263))) (node (node (lf 10268778631) (lf 4362575925) (lf 8121032807) (lf 131956428636256)) (node (lf 119307280507017) (lf 56630687948871) (lf 9445818464106941382832) (lf 119307280507017)) (node (lf 11745419399) (lf 132506252353681) (lf 69827176546366) (lf 11745419399)) (node (lf 16174686381) (lf 123710025195735) (lf 3293515) (lf 16174686381))) (node (node (lf 14161207443) (lf 69823350956087) (lf 1941613) (lf 14161207443)) (node (lf 14966841505) (lf 1794253) (lf 2023635) (lf 14966841505)) (node (lf 127555161342088) (lf 51682885648406) (lf 141304358904001) (lf 127555161342088)) (node (lf 12550856883) (lf 436900847076114464) (lf 100065222246416) (lf 12550856883)))) (node (node (node (lf 4630814725) (lf 34088551858198) (lf 8707908163813707907236) (lf 117659958689846)) (node (lf 47832447000599) (lf 17114325175) (lf 69826438291503) (lf 47832447000599)) (node (lf 15100813457) (lf 7449862223) (lf 16577781943) (lf 15100813457)) (node (lf 1433647) (lf 136354476007576) (lf 3277079) (lf 1433647))) (node (node (lf 13355901063) (lf 12819325083) (lf 9076870068535266394310) (lf 1884262)) (node (lf 14429905047) (lf 1153027620096835744) (lf 62129856946225) (lf 14429905047)) (node (lf 15369412773) (lf 6510223437) (lf 8523833403) (lf 15369412773)) (node (lf 1450033) (lf 14832845004) (lf 3211569) (lf 1450033))) (node (node (lf 10268844169) (lf 532541) (lf 8121098345) (lf 139653278580836)) (node (lf 972865490711134356) (lf 127008023044231) (lf 1007667) (lf 972865490711134356)) (node (lf 15503515783) (lf 1080987069898653840) (lf 141304358887647) (lf 15503515783)) (node (lf 16174686353) (lf 15101321431) (lf 3293535) (lf 16174686353))) (node (node (lf 1220629) (lf 11732417495893935570990) (lf 7315693645) (lf 1220629)) (node (lf 999903581619568782) (lf 6241787981) (lf 2056371) (lf 999903581619568782)) (node (lf 1532079) (lf 122610110881943) (lf 141303956119745) (lf 1532079)) (node (lf 1482805) (lf 141302345490593) (lf 126453501706256) (lf 1482805)))) (node (node (node (lf 11074183301) (lf 855784546461073558) (lf 61029808365607) (lf 139650191573046)) (node (lf 10268893331) (lf 35738289143840) (lf 132507192058063) (lf 10268893331)) (node (lf 123708011454617) (lf 14966989007) (lf 141303956185305) (lf 123708011454617)) (node (lf 4228243495) (lf 14967070875) (lf 3309861) (lf 4228243495))) (node (node (lf 13745036271623) (lf 9224227824150620029082) (lf 9076870068535266164902) (lf 123159664394326)) (node (lf 18143619768329) (lf 1459221259950268420) (lf 508967238012370992) (lf 18143619768329)) (node (lf 125906229436549) (lf 6510223377) (lf 8188166236) (lf 125906229436549)) (node (lf 11215908654132681342992) (lf 69825498701915) (lf 3350935) (lf 11215908654132681342992))) (node (node (lf 13892706439) (lf 499757) (lf 136905372803303) (lf 136355548954736)) (node (lf 12550627475) (lf 5436399625) (lf 67076786634802) (lf 12550627475)) (node (lf 11879637157) (lf 14430134419) (lf 9445881521099733975230) (lf 11879637157)) (node (lf 3691421747) (lf 140202699612375) (lf 3309933) (lf 3691421747))) (node (node (lf 1677893637) (lf 140200686117051) (lf 132507057823917) (lf 1677893637)) (node (lf 2214797329) (lf 7315628109) (lf 9224480056518695862450) (lf 2214797329)) (node (lf 4094042157) (lf 8191327264458147414166) (lf 1157564758855778496) (lf 4094042157)) (node (lf 32988905898004) (lf 9445746397715736690848) (lf 105563317338136) (lf 32988905898004))))) (node (node (node (node (lf 1106053) (lf 1098977826827436180) (lf 15436906723) (lf 126454038577176)) (node (lf 99516071190661) (lf 140200686117039) (lf 1957999) (lf 99516071190661)) (node (lf 6510092321) (lf 15906480325) (lf 16712130791) (lf 6510092321)) (node (lf 11879686309) (lf 136904298930391) (lf 3227907) (lf 11879686309))) (node (node (lf 4765048839) (lf 9076653868811560468630) (lf 468430992672604198) (lf 126456722931776)) (node (lf 14429659287) (lf 141300197728433) (lf 140203773452463) (lf 14429659287)) (node (lf 55528894275589) (lf 16040845519) (lf 1153058410315186392) (lf 55528894275589)) (node (lf 16040468655) (lf 6510321755) (lf 3162411) (lf 16040468655))) (node (node (lf 1677860873) (lf 4094124085) (lf 7047274597) (lf 139652339056726)) (node (lf 17593863929864) (lf 6912925767) (lf 9445818464107210014928) (lf 17593863929864)) (node (lf 1324087980348203014) (lf 123709085573265) (lf 69827243532351) (lf 1324087980348203014)) (node (lf 132504104607919) (lf 69825364418639) (lf 3195211) (lf 132504104607919))) (node (node (lf 3025491222364862709779) (lf 35738356244535) (lf 16712016101) (lf 3025491222364862709779)) (node (lf 6241394709) (lf 57179973910536) (lf 2007219) (lf 6241394709)) (node (lf 127555161342116) (lf 47834326425623) (lf 141304358969569) (lf 127555161342116)) (node (lf 12282405043) (lf 1843297) (lf 3252619) (lf 12282405043)))) (node (node (node (lf 4630585349) (lf 34638307680295) (lf 486445941139456036) (lf 1474612)) (node (lf 47830433718291) (lf 17114325179) (lf 69826572574799) (lf 47830433718291)) (node (lf 12953329817) (lf 7449747535) (lf 17114783959) (lf 12953329817)) (node (lf 11611185293) (lf 136354476007638) (lf 3326211) (lf 11611185293))) (node (node (lf 11208351879) (lf 12819341499) (lf 131407143526599) (lf 1753174)) (node (lf 12282159251) (lf 1153027620231151776) (lf 1144046262788145326) (lf 12282159251)) (node (lf 11611185285) (lf 7583965263) (lf 1007707) (lf 11611185285)) (node (lf 16040583343) (lf 794717) (lf 3309867) (lf 16040583343))) (node (node (lf 84122371432581) (lf 4362575925) (lf 66528037642341) (lf 139653010145376)) (node (lf 119307817394325) (lf 56630687883271) (lf 9445818463007429755056) (lf 119307817394325)) (node (lf 15503581351) (lf 1080987069898670284) (lf 69827176415294) (lf 15503581351)) (node (lf 106114751766673) (lf 140202833862875) (lf 3342667) (lf 106114751766673))) (node (node (lf 12013756563) (lf 69823350956079) (lf 7584194661) (lf 12013756563)) (node (lf 855771900466610318) (lf 1794255) (lf 2023603) (lf 855771900466610318)) (node (lf 127555161325704) (lf 47834259308566) (lf 141304358772929) (lf 127555161325704)) (node (lf 12282388627) (lf 53332622835744) (lf 105562780467216) (lf 12282388627)))) (node (node (node (lf 10000343173) (lf 30239925518358) (lf 9003056068993060733092) (lf 123157516910646)) (node (lf 47832446984211) (lf 17114325167) (lf 13503521126143398363182) (lf 47832446984211)) (node (lf 15101075617) (lf 7449731087) (lf 16577650871) (lf 15101075617)) (node (lf 3288719399) (lf 1794139) (lf 3178789) (lf 3288719399))) (node (node (lf 13356032135) (lf 16845889723) (lf 9076870068535266394278) (lf 1966192)) (node (lf 118209782145159) (lf 6778626117) (lf 62129856716849) (lf 118209782145159)) (node (lf 15369281669) (lf 7583965261) (lf 17114816731) (lf 15369281669)) (node (lf 62126769446959) (lf 15034196172) (lf 3244337) (lf 62126769446959))) (node (node (lf 94567664820356) (lf 4094074925) (lf 132506789404901) (lf 131956831289446)) (node (lf 972861642219094152) (lf 126458200178887) (lf 811091) (lf 972861642219094152)) (node (lf 127005875364007) (lf 6107619411) (lf 141304358887615) (lf 127005875364007)) (node (lf 132504104607889) (lf 140202833862863) (lf 3318163) (lf 132504104607889))) (node (node (lf 1677893651) (lf 11732696719620923932718) (lf 7315693613) (lf 1677893651)) (node (lf 999903581619536014) (lf 7315529805) (lf 1859795) (lf 999903581619536014)) (node (lf 12483674284) (lf 119311441649815) (lf 141303419248833) (lf 12483674284)) (node (lf 32988906012708) (lf 9445746397716005191888) (lf 131951059927056) (lf 32988906012708)))) (node (node (node (lf 13221666949) (lf 1107989974220161190) (lf 56631493189671) (lf 1572928)) (node (lf 100615582834835) (lf 292768064666468384) (lf 132507192058031) (lf 100615582834835)) (node (lf 123708011454609) (lf 16040730831) (lf 9445854497302812360920) (lf 123708011454609)) (node (lf 7449468967) (lf 14698569883) (lf 3326245) (lf 7449468967))) (node (node (lf 1140924423) (lf 1548349) (lf 9076870067985174806694) (lf 125358687682646)) (node (lf 18143619751945) (lf 13691822212) (lf 508966138500743216) (lf 18143619751945)) (node (lf 1026919682631049348) (lf 7583965201) (lf 8188166204) (lf 1026919682631049348)) (node (lf 11216124826914795126800) (lf 53332690001999) (lf 3227973) (lf 11216124826914795126800))) (node (node (lf 927837190414786694) (lf 106115557187765) (lf 16175145191) (lf 139654083887216)) (node (lf 119859250946194) (lf 57179973926980) (lf 2023669) (lf 119859250946194)) (node (lf 15637733513) (lf 119861130453138) (lf 9445881521099197104318) (lf 15637733513)) (node (lf 3959857203) (lf 140202699579599) (lf 3211631) (lf 3959857203))) (node (node (lf 3556974613) (lf 106115691372719) (lf 132507057627309) (lf 3556974613)) (node (lf 4362346521) (lf 14027432133) (lf 16712114405) (lf 4362346521)) (node (lf 7315267629) (lf 9076798002144061571222) (lf 1157564758318907584) (lf 7315267629)) (node (lf 103915996881045) (lf 9445746396616225063072) (lf 1245208) (lf 103915996881045))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x892331c2c706d5 0x82a10ec21d09de 0x882100c20109ce 0x14b42a7422583ce) (w 0x9f414381768ccb 0xa1e269854e84fb 0x199e28783df06f5 0x1062334c3ab07d5)) (q (w 0x4aa20ac41509c6 0x16042c184198b2e 0x13e421b466b800a 0x254060466d89de) (w 0x19c6244854c8cdf 0x19ce27684f30ab1 0x85233ac0470189 0x136c1b6467789aa))) (q (q (w 0x19ee0ee82148cf3 0x29c33ec50f06fd 0x214043800a8cff 0x274051800a8d03) (w 0xdf427683828d07 0xe0e03f81f886fb 0x5da342c11101b1 0x36213dc27b050a)) (q (w 0x10042114285821e 0x14a426f85268d0f 0x14a62f585c68a4f 0x188a344c29702ed) (w 0x1a2e06c8111050a 0x1872346c4d706d5 0x872347c2890502 0xa541104691852a)))) (q (q (q (w 0x145c11046938a22 0x1a5e296854a8d2b 0xdac34cc4d30a95 0x1a76296854c8d37) (w 0x1a7e296826d0a9d 0x7ea350c1c902ed 0x175c2e646a383ba 0x1a960b882e90b5e)) (q (w 0x88a353c5090a45 0x142c29146a982a2 0xc4c18b869a8d57 0xc5e13282208627) (w 0x1a6e08782890565 0x16c60b885910b61 0x882356c4e50701 0x54410e46af8a22))) (q (q (w 0x1ace0a880388d63 0x19fa208c4d90821 0x12242a8467f87c2 0x1ade27382228d6b) (w 0x5da35cc1e70409 0x145421e46bb830e 0x52c10e46bd82a6 0x1b0614681768d7f)) (q (w 0x187a361c2810441 0x5ba362c631023a 0xf541be46c783a6 0x13b427d82228d93) (w 0x16be2d7817089db 0xff2365c5050a45 0x5ba366c11107b6 0xaca367c1c9025a))))) (q (q (q (q (w 0x7040b646d183a6 0xebc12d85408da7 0x1b5e23785428dab 0x18ca1f6c10507d9) (w 0x14b42a046d98826 0x15cc23786368db7 0x1b7629f861f0c66 0x187c36fc5690c75)) (q (w 0x1b8e12786da8dc3 0x120a372c5650c75 0xe741f246e7860e 0x3be07b80ef0642) (w 0x125c17485290bbd 0x16ac2f38586873b 0x6440b743e5800a 0x1ba624181918316))) (q (q (w 0xfc2375c53b09f9 0x93c29f46ed875e 0x1bc60ee81f68ddf 0xdaa379c23f0a7d) (w 0x77410946f58782 0x163e2c8858e8def 0x105c0c584c50dcd 0x131609a841302de)) (q (w 0x5da2c8c46d0a79 0x81c102828b031a 0x13f2373c1e7044a 0x7b40bb46f983da) (w 0x1bf6296853c8df7 0x148237fc26d0ded 0x141c29047018a02 0x1c1613286f68e07)))) (q (q (q (w 0x147a383c32105b1 0xf84383470989fe 0xcec1f8470b806e 0xc6c23f82f08e1b) (w 0x148223fc4cd0992 0x141c385855909c2 0x131a385c433085a 0x184a263c4cd0316)) (q (w 0xe44293470f82a6 0x1c4e29c81768e23 0x14fa38ac24f0541 0x14b436a471788e6) (w 0x140438dc60f0e33 0x18ec21685070a42 0x13fc290471d8e16 0x16462c884128e3f))) (q (q (w 0x161e2c485870009 0x132426683030909 0x162617d853c890b 0x1c860ab86fb0441) (w 0x13f2391c1e70405 0x7ac0054725846e 0x1ca60a781768e4f 0x5c2395c46f0a79)) (q (w 0x4ec39143e587ca 0x1cbe18382be8e5b 0x104c20b87318036 0x1cce2808135098a) (w 0x5c239ac4d503f1 0x134420645ab8b56 0x17262e482e88e6f 0x1c9a39cc25f02ed)))))) (q (q (q (q (q (w 0x82e10582050266 0xafc374c01b0dd1 0x13fc2098417060e 0x1cf60c682048e77) (w 0x31a037c06f03e5 0x1604002473f808a 0xa0415545818b06 0x1d0604a836e8b07)) (q (w 0xdc23a1c2830ab5 0x14b439547458116 0x1d1e0ee82168e57 0x1d261b784db042d) (w 0x1d223a5c4db06dd 0x1c3431b474d812a 0x95436d863b0aca 0x17fc085871d075e))) (q (q (w 0x11bc1d7853c8e9f 0x14b421887330c66 0x15cc31b842d0dc2 0x1cce38e874f0c3e) (w 0x31a3a7c2950ac5 0x1d3438747518102 0x1d4e2ff81410586 0x159430f86ff0c75)) (q (w 0x14ac36a47558ae6 0x5dc1b981f109fa 0x4dc09885250016 0x1d5401b84ff0e76) (w 0x158a0f8c1410c26 0x14fc29583e10e0a 0x18bc31d86e1049e 0x7c4319846f0e32)))) (q (q (q (w 0x53c30987550c6e 0x1c743a9862f02a6 0x10b40a085070c1e 0x7c639984310866) (w 0xa8236ac32505b1 0x13542a047058376 0x7e239dc1f90e67 0x7743a9c07f04b6)) (q (w 0x1d5e14080ee8eab 0xfaa3acc1db0441 0x54c308475b8782 0x1d7e038835e8ebb) (w 0x1bfa3b0c38b0a49 0x1bfc36e47638282 0x50431d852d04b6 0x1b760a9861309fe))) (q (q (w 0x1bc29d875f09f9 0x3be07780f1046a 0x3ec08387570c3d 0xb6419283af07d6) (w 0xdc28385250716 0x1b740f883e7085a 0x43c37f861e8a77 0xb64177832501de)) (q (w 0x50429286130716 0x3be0fa83e7006e 0xc8401b876105b1 0x10b4283853b01de) (w 0x3be36e81f10862 0x3bc1e087610c5d 0x1b740f8842d0a0e 0x7ce0f986ea81df))))) (q (q (q (q (w 0x8ee11d823909f9 0x8ec07a82330e49 0x29404e835f03e6 0x32c16c82ef064a) (w 0xdc28385250716 0x7d40f88431085a 0x1c1a065c0ef0dba 0x3bc065803706f2)) (q (w 0x11cc12c853e8197 0x32e065863a81df 0x7ce17485290ba5 0xa7a02fc1ab00bd) (w 0x15a430f41ab8376 0xdc36a42338196 0xa7e269836a8477 0xde608687050be1))) (q (q (w 0xde407b808b0e91 0x18dc08386f704ca 0x8ec12782c30282 0x8cc065856503e2) (w 0xdc383862f0e1e 0x1494272867e8467 0x13fc292423b8716 0x32c11d823286f3)) (q (w 0x32e0f8842d0a0e 0x183c119c5010a49 0x7c421685070716 0x27406f423b8196) (w 0x183a07ac0f701ea 0x98439c40cb8196 0xdc340820a885b 0xaa415180f48417)))) (q (q (q (w 0x140430f820b04be 0xb64192832105de 0xdc11d81f10196 0x3d61d7870c8197) (w 0x1b920f8c0cb020e 0x41c0f886370eb6 0x8ec31780cb075e 0xcec1d783e88197)) (q (w 0x18bc31d86370782 0x32e065871c83e3 0x18ea105c38d0a4d 0xe34119423b8e16) (w 0x95407f82a08863 0x18ec2b386308a53 0xe0a11dc0cb0476 0x8821c1c24f03ba))) (q (q (w 0xc0c264453b814a 0x135c2114303899a 0x10b236ac36f0cff 0x1b7615982af038a) (w 0xabc15a81cf04f9 0x1a9e1c386a68dd7 0x152a37fc33f05c9 0x15c429047078912)) (q (w 0x1c3e283845d0e17 0x141c22c84050875 0x1c9625381768e3b 0x140439cc5750d4d) (w 0xd6c1e6837a8e93 0x2c41ae83808eaf 0xf6c2ae475f8a2e 0x1d9620084248ec3))))))) (q (q (q (q (q (q (w 0x1d9e01a80370445 0x1a923b4c323095d 0x109a3b5c493092a 0x101421b476d89ae) (w 0x1dc601580d88edf 0xaca3b9c4890ec9 0x13442114775838e 0x1de61ea83fc8eef)) (q (w 0x19923bdc46f0a7d 0x22c111477d84ca 0x5c06a477f8282 0x11641bc478181b2) (w 0x117429347838a0e 0xaca3c3c5710f0b 0x10b413d87898346 0x73c13d478b84c2))) (q (q (w 0x6ca0e7c2af056a 0x1e2c13d81c500b6 0x16e0e78261085a 0x9e413f81d102ed) (w 0xdba0d9c2af056a 0xb1c1b841c58eda 0x1444141821e8f17 0x5c00c82008f1b)) (q (w 0x18dc24486348f1f 0x1e4e163836e8f23 0x10ea35dc1a50d75 0x13e41014795805a) (w 0xcfc173479789c6 0x138c27c82068f33 0x163e2c780048f37 0x1d0a3cec1c70859)))) (q (q (q (w 0x88a3a1c4e109be 0x9fc216479f82b2 0x10a23d0c2b50566 0xa4c36047a3858e) (w 0x140c09e82068527 0x8940d482228d83 0x145411247a583ce 0x1cf639e82068f4f)) (q (w 0x12fa33ec3d30cf9 0x100421347a9867e 0x1b9a3d6c2c70f57 0x1c4c2ad46e78f4a) (w 0x1ebe13d82b28f4b 0x69c38947b1822e 0x15742518712834f 0x1e740d947b38ac2))) (q (q (w 0x74415a41b38f42 0xa3c2ae47a184c2 0x15823dac71302ee 0x17a2afc55f09d2) (w 0x142c112402f805e 0x1be11c806e80bf 0x14ea11cc50b0e01 0x111c3d6453b8a16)) (q (w 0x1c8628a87208ac3 0x1dca0e7c113039d 0xf1c18947738886 0x16e089805a8627) (w 0x12262c5010989 0x1614002458d8b1a 0x162c580048b0b 0x5c22c5c5a702e1))))) (q (q (q (q (w 0x16b40b845a78b52 0x16a62e282e882e3 0xba22d6c5c705d1 0x173417445c58b96) (w 0xba62e782e88b8f 0x162a201c5d90805 0x17a42d4458b8bd2 0x16662f585988b53)) (q (w 0x169a2c2c5eb0b09 0x17ac2d645a78bd6 0x166e2f3859a8b5b 0x16fa2d1c5e70b45) (w 0x179c20145bf8bce 0x162f180048807 0x17120b8c5e302e1 0x175c2e045c58bc6))) (q (q (w 0x172e2eb85d48b83 0x171a2c6c5d70b19 0x16f42cf45c78bae 0x16f6390821c8b3f) (w 0xf92262c4670989 0x2a2e6c1e103be 0x10ea2e7c0a9013e 0x175e0a985d58a2a)) (q (w 0x104c0f4847d04c5 0x140c3cd8201040e 0x4fa131c465026a 0x7e22ecc16b030e) (w 0x7ac10345e383ba 0xa4c35745e7826a 0x6ec23787a88bd3 0xd6416485868bd7)))) (q (q (q (w 0x81a357c36d06e2 0x18ca390c1e70266 0x6240d3479b88a6 0x15743d4c55f034f) (w 0xf8414482b3055e 0x121c2a647ad8a1e 0x1ee604685868f6f 0xba23ddc2650555)) (q (w 0x1562198c3310672 0x165219cc4870772 0x852002c09b000a 0x2d4361409b83ca) (w 0xfaa2cac51703ce 0x136c10a47bd877a 0xe9e1d387bc8f7f 0x108a3dec0770b19))) (q (q (w 0x12e23e0c4010912 0x2443dc47c3862a 0x1f1624484b88f73 0x18cc3e3c52d0ef5) (w 0x9dc0b885ba8f93 0x78c26e41718452 0x1f2e298854084ef 0x143c2b147cd8492)) (q (w 0x6640cd854c8f9f 0x16a62d485d08fa3 0x17460cc81970431 0x1f2a3e9c17d0a85) (w 0x9421347cb848a 0xc4418a8422804b 0x9601180248fab 0x13323ebc4d90429)))))) (q (q (q (q (q (w 0xcb42e444cd8936 0x1f6e20080248fb3 0x14fa3eec2690539 0x5fc3e947378e6e) (w 0x1f7e05a82268fa7 0x11e23f0c5350a99 0x125a2eec5c70bba 0x9143ee44978bca)) (q (w 0x127c0ab84368fbb 0x1f9611f86da8fc7 0x1e923f3c4f10ac5 0x15b40e881c704fa) (w 0x1e9615d82e283a3 0x1eca3f4c3af07d5 0xef42e347b3852e 0xef42e447eb8786))) (q (q (w 0xf8431d43bd8786 0x1fb605a86928787 0x10b23f7c3230ac5 0x73c02d86dd035e) (w 0xcf42f8405b8226 0x1fc627a8206839f 0xfba3f9c05b0be1 0x6bc25647f58772)) (q (w 0x1fe629686708fef 0x1fb23fdc35d0015 0x159428f47fd83ce 0x11d420647ff8a0a) (w 0x50c1094801856e 0x51410b480384d6 0xc3c1858422900b 0x20262ef8498900f)))) (q (q (q (w 0x1092405c14b043d 0x14ac2688563090e 0x8ec21b480d8a82 0x8ee2828545086a) (w 0x10ac407c32305b5 0x14241c585228857 0x204619d83e88a47 0xbb61db82ed0765)) (q (w 0x1a5a1d9c08b0439 0x12b42ad43b78912 0x20562b386ca9027 0x1e7a40bc46f0975) (w 0x126c0e8479f8a2a 0xb416d41d18a1a 0xf461bf838107a2 0x1b2a3cac02b0f29))) (q (q (w 0x93c36b46cb8ad2 0x206e056837e9033 0xe02027c04f01b5 0x149a40ec0ad09da) (w 0xc8416d481f8aca 0xd741c0c38106fe 0x362411c5091043 0x2096025810d0146)) (q (w 0x1e84413c27d055d 0x5043b686629053 0x1e2c132808b043a 0x1db6163844d0cca) (w 0x20ae23e813b0825 0x20b621a80cb086d 0x20be2b284630a41 0x12b2418c2550db5))))) (q (q (q (q (w 0x10144164833864e 0x148241ac50708b2 0x163a41bc50708b2 0x1abc41cc08f0126) (w 0xc62357c5c905d2 0x123c16283138626 0x20ee2b4855c8633 0x1f4e12987d30541)) (q (w 0xb8241ec1010181 0x128c2af42e18656 0x20fe09a82008947 0x2106286849b0ab1) (w 0xf5e25083d70abd 0x1a6a2f3c5030bcd 0x352421c56d03a6 0xf6c2af4845821e))) (q (q (w 0x212612d85e2908f 0x31a2cdc59b0255 0x43c157484b808e 0x43402a80d0909b) (w 0x2146136829c909f 0x20ba429c24f0539 0x121c211482f89fe 0xe342ba852690ab)) (q (w 0x2166136867090af 0xdfa42dc11507f9 0x147a42ec37b006a 0x147e28483870ae2) (w 0x149a42cc52d10b1 0x1fdc2ae485f88c6 0x218628287f78ab2 0xaaa431c3c10d3d)))) (q (q (q (w 0x13cc42e486584f6 0x3fc14e486789d2 0x28c068486984aa 0x7ac1ae807290d7) (w 0xa82039c0a1010a 0x101420b486d8206 0x1c5e129871690df 0x12f242dc3db10b5)) (q (w 0x120a438c1bb067e 0x118429248738326 0x21de234852690eb 0x34a43cc24f03ed) (w 0xb6c1bd40d3814e 0x21f60a9816a90f7 0x126243fc50b06f1 0x14443a74881833e))) (q (q (w 0x220e141821c8e9f 0x352442c1530445 0xb440e48878222 0x7e240ec5170056) (w 0x222e110888983b6 0x22360f38503040d 0x140c09a8085040d 0x224607d80d8911f)) (q (w 0x8f2449c0a501a1 0x4d444640dd81ba 0x19e633c8216847b 0xdf41bf82d50ff5) (w 0x7a410147fb8a26 0x704350488d826a 0x225e28a821e912b 0x1be244cc50d0869)))))))) (q (q (q (q (q (q (q (w 0x143421e46f98a2a 0x9cc352489b8936 0x67c0a3489d84e2 0x175a44fc423084e) (w 0x2f41f748a1880a 0x45c3d640bd85ca 0x8d406f47ad8ade 0x113422a865681bf)) (q (w 0x195e052821c846b 0x3c22e6c5cd03f1 0x116c45040df81be 0x166e2cd85aa81e3) (w 0x12b2450c1830a85 0x7da0d8c1b10652 0xdba450c2591142 0x228e04c8217004e))) (q (q (w 0x1b02452c153043d 0x6240b248a7810e 0x202e13f880a9153 0x1aa2455c38d1029) (w 0x95414e46a9816e 0x22be07f80c0915b 0x1dba35fc27f0d7d 0x46c031476f82ae)) (q (w 0x1a641b648b1869a 0x13f421783848d33 0x22ce17d82de885f 0x1482291c5010a45) (w 0x22de23488b58aca 0x22e62b184f30709 0xaca45dc3871029 0x159c29048bd823a)))) (q (q (q (w 0xf0438348bf8a0a 0xf042a548c18a5a 0x15a438048c38a5a 0x29c3c087fa918b) (w 0x43c43248c78222 0x140c12f888c90cb 0x232607e80c6911b 0x1e84216827d0ee9)) (q (w 0xc8c16c47759052 0x117c0b64829886e 0x14c097816e9197 0x233e0f6821e919b) (w 0xffa468c50b0a49 0x14543b743ff863a 0x1484271823a8edf 0x234e2b2845d0936))) (q (q (w 0x88246ac05301b5 0xd341fe48d789ea 0x141446248d98236 0x234e28688d2918b) (w 0x1d923d5c4450f55 0x11143ed48db888a 0x20b6283882c8fb7 0x1aa241dc5051075)) (q (w 0x110c3e046a98a2e 0x17ae22885ea8f83 0x1dd2411c0091045 0xf1c18c47758ada) (w 0x10be289842e8633 0xd4e1aa82eb06a5 0xd5621c84eb0879 0x223a21cc505105d))))) (q (q (q (q (w 0xcbc18c443d83d6 0x1ef603e87bc8633 0x1482417c12703f5 0x23c1b7488f8a16) (w 0x237e16388dd86b2 0x1572470c469111d 0xb1c21148e3852a 0x30a473c40111cb)) (q (w 0xe2446c48e9812a 0x1c04448d987a6 0x174c1e540898012 0x79410b48eb8b5a) (w 0x21c02748ed812e 0x28404280d4809f 0x23c61d786da91df 0xcf4479c10507e1))) (q (q (w 0x23de2fc88f5875e 0x17da47cc1ad02c9 0x17de1f8833b067a 0x1f1204ec09d0015) (w 0x1c9421f47c588de 0x137c442443f8a1a 0xffc1fc472589ce 0x143c1e9838487ff)) (q (w 0x65c0cf84bc91f7 0x23fe144876091fb 0xdf2480c1530f19 0x152a481c033006e) (w 0x1532482c533078a 0xf1c35246778cee 0x114c16f4907878a 0x1340a8816c9213)))) (q (q (q (w 0x1494283861a9217 0xadc206490d91a2 0xe2c2ff490f8d4a 0x16940a449118c5e) (w 0x118446849138b1a 0x19b411147258e4a 0x54c22d8436922b 0x141430e4917880a)) (q (w 0x51a48cc88f0a42 0x21fa0a3c5ab0b46 0x41c3f4491b88ce 0x80c3c78726923b) (w 0x85c26c84248e4f 0x145c058837e8f1f 0x640b3491f86ba 0xb6c1be401982da))) (q (q (w 0x4433549218ff6 0xac2491c1f703f2 0x12e2492c1930316 0x249e247854b061a) (w 0x10ea494c12503ed 0x556289815505aa 0x24ae1df83bb0b91 0x884496c14b0df5)) (q (w 0x17a2497c50b043a 0x22122f4c21d125a 0x25410a48858a2a 0x145448b492d83ba) (w 0x24c601682d8922f 0x36a499c457086d 0x205a49ac0d900d2 0x11cc35248178912)))))) (q (q (q (q (q (w 0x15a4282855a926f 0x24ee16382de9273 0xd522adc50d0ab5 0xb0c3a2493d8586) (w 0x136c3a04745844e 0x25c1b6493f842e 0x250e05482d89283 0x362019c0330ee1)) (q (w 0x1efc3a04771815a 0x13b41bf4945812a 0x251e127829a89db 0x122433884d111c9) (w 0x25260f3821e8ce3 0x252e0c08185081d 0x8724a6c0a701a1 0x9944a3494f815a))) (q (q (w 0x25461438662928f 0x87a40bc443102d 0x22c113495389ce 0x2640e2495584ca) (w 0xa543b04957859e 0x13bc10149598a22 0x9941d9495b89be 0x257601b82da8767)) (q (w 0x14fa246c48d0d49 0x25436a495f8a5a 0xdc24b0c2c70912 0xcec163844b017a) (w 0x227c2c685a4817b 0x258e16387c08b4b 0xaca4b2c03105b5 0x23406049678502)))) (q (q (q (w 0x1db61e0876c811b 0xaf24b4c1df03ed 0x16324b5c58f0b86 0xf141b547db8fb6) (w 0x176a4b6c2c706ae 0x78400245db8b16 0xd0e2d48342800b 0x14f22d4c2690fc1)) (q (w 0x14fa4b7c52f0732 0x1a924b8c531048e 0x5fc25c497382fa 0x42c4294975897a) (w 0x25de2d385a090a7 0x11c429e82f50971 0x25de4bb814892f3 0x16ba4bdc23f1111))) (q (q (w 0xa724bec26f04d2 0x50410c497f8206 0x260e2b7869a9303 0x10924c2c26512a1) (w 0x99c352498789a2 0x262e0d084bc9313 0x10924abc14512ad 0x1bda212c19d0342)) (q (w 0x12f24c6c2650282 0xdba4c7c315061a 0xb3e41c858f059e 0x14fa23bc4770a7d) (w 0x108410c49918a62 0x264e0dd84be8843 0x265617482c90b1d 0x265e125812503f9))))) (q (q (q (q (w 0x264223bc25308ed 0xa0c1104245848a 0x26660ac843a9323 0x9e613c827f02ed) (w 0x8a42a7499b8442 0x14444c8499d8a6a 0x25a612389689323 0xcc417482fb097d)) (q (w 0x19e04b806685f7 0x24ca198c09706dd 0x12fe28684050936 0x24ce28882830ab9) (w 0xa7204dc0970135 0x1372075c0eb01ce 0x14c413b420f841e 0x6ce2bb81b284ef))) (q (q (w 0x23aa4cfc26b0b5d 0x77445149a1913a 0x74c3d087b09347 0x98413e47a18aee) (w 0x269e15982b5134b 0x7040e4842d104d 0x11f42094827934e 0xb924d3c4650262)) (q (w 0xa542f4403f807e 0x15724d4c0a50bd3 0x29414a869309ea 0xa5c25149ab8a22) (w 0x17406f80f6852f 0x9444f405d8146 0x128e26a81f681bf 0xa6a4d6c45b10dd)))) (q (q (q (w 0x26be0fb892302f6 0x26c604c82c906dd 0x157a4d9c1b101ed 0x26de25c89b5890e) (w 0x26b628181351359 0x1ac201ec03d0189 0x7340bb46b18152 0x4d439141c38386)) (q (w 0xa2c0bb47238a06 0x100444f428b8522 0xc8c2ac42918b42 0x54c1f188129373) (w 0x1a4c34889ab09ea 0x24a2409c511052a 0x7bc44249298496 0x221427c85d69377))) (q (q (w 0x26fe0ce8148937b 0x185a4e0c8ed0136 0x13443549c3822e 0xad40e4827a90d7) (w 0x22543d8484d909a 0x5340268164938b 0x271e059800a829b 0xb7a4e4c17b0541)) (q (w 0x4d443742f585ea 0x272e0c181f690df 0x1b4614085770da1 0x26f24e6c4910975) (w 0x16e413a49bd88be 0x29444345b98b4e 0x1184414843a910f 0x273e3b484369053))))))) (q (q (q (q (q (q (w 0x10b24e8c7670875 0x22a44ad49d39016 0x15c447048a9825a 0x256e0f389d291c3) (w 0x5dc0e6893102d9 0x175c0d787690646 0x13e410e84610cda 0x274e285822303da)) (q (w 0x1c0a471c3b911c5 0x127c21b49d588c2 0x275e026800a893f 0x6aa4ecc2f705bd) (w 0x28c34241ab8206 0x15c429340a3809a 0x104a4eec46913b7 0x11a438549df8e5e))) (q (q (w 0x27363e889cc8e17 0x21d24f0c4611219 0x1cc420948758a0e 0x101443789d5098a) (w 0x131609a84670a02 0x105c209801f0e5d 0x13ac2778207003f 0x1cc623889368e5f)) (q (w 0x45c3d8818d0569 0x20a4003813e831b 0x137c0b5816d030e 0x17640b6413f89c6) (w 0x21be144883a8bb3 0x1ed233ac1090ce9 0xe344ee47b38f66 0x20fc3cb801e926f)))) (q (q (q (w 0x22de28288b6907f 0x1cd612787350ddd 0x274a4f1c48706a9 0x129416c49e582a6) (w 0x3dc0d8856293cf 0x27ae0a9882893d3 0x178a4f6c28b125d 0x155c33649ef849e)) (q (w 0x27c60a98885043a 0x27c24f9c7670015 0x68c0ad49f588c2 0xde24fbc16f02d6) (w 0x8fc3dd437988ce 0x11e62ed84788f77 0xa9644a82a5119d 0x204a2edc3db1355))) (q (q (w 0x1c122f4c5e902e6 0x142c4f547058212 0x223a467c0b31027 0x4fa4f5c46709fe) (w 0x142c0a988130f2a 0x11844ea813f89c6 0xa5429d481393d6 0x27e6233871e93d7)) (q (w 0x141445584e111fd 0x1d0c0a5883293f7 0x139c270878d1266 0x20a628388288e87) (w 0x278a1f2c14507c9 0x14cc38348338586 0x99c4cf49e3878a 0x7b424f8176933f))))) (q (q (q (q (w 0x1454145822709f2 0x27fe00681fc93fb 0x17a2500c38d07f9 0xe4435545e9814a) (w 0x281600382be9407 0x12b2503c0690445 0x129c21b4a09835a 0x273e4e7843a9417)) (q (w 0x282a41fc135107d 0x282e28681770e52 0x20ca48ac5151229 0xa3c34448338282) (w 0xcce19983ee851f 0x1232344c0a501b1 0x26cc3a7448d8916 0xd7a4d9c295014a))) (q (q (w 0x229a038c071073e 0x15ac46c435f83ce 0x229e2b788fe873f 0x13b23f1c5150fc5) (w 0x79403344ed8a2e 0x7961ea88c680cf 0x2132004c00900b9 0x137c397405d821e)) (q (w 0x20fe281883e8e5f 0x1f82001c0031381 0x118409f47e184e2 0x213622388e6827f) (w 0x792033c35900cd 0xbbc00441e58712 0x1e8608b87a08013 0x105209fc4ff027d)))) (q (q (q (w 0x42442548c7857e 0x13a427a82268213 0x1164252823a9097 0x11fc50548d9880a) (w 0x9942a848e78386 0xd5427c8487044e 0xdb4161808b0876 0x15461e085150dea)) (q (w 0x282a37ac44d0c35 0xa4c44b84f903da 0x17044cf48ff82a6 0x7f409385cc9383) (w 0x2bc0054997932e 0x7e413287589417 0x11844474759853a 0x54c4fa89d2941b))) (q (q (w 0x6960d2817693a7 0xa723a8c0450ea1 0x222407f88af12aa 0x19b43a24889849a) (w 0x152c132848706aa 0xf042a884d3050e 0x4bc43e42878a2a 0x2bc005828b06ab)) (q (w 0x9442d7454b8166 0x14cc1cd42438486 0x1042128c3c506ae 0xe6e093882f0576) (w 0x2512208c1df03f1 0x25433b8487127a 0x19a299c0951302 0x104022891301c2)))))) (q (q (q (q (q (w 0x23a406085e3033a 0x2540ee892d042e 0x1546419869880cf 0x7f21a3c34705e1) (w 0x265234cc24b1392 0x1d1617382e5056e 0x223a417c2f305c5 0xfa419c46113a6)) (q (w 0xd5c1b6403f867e 0x24f61ac894091d3 0x19a41f783a70fb1 0x1f6604f89ba8cd3) (w 0x125a4a0c05313ad 0x95c0b844978b62 0x95e4da86d482e3 0x210241ec07f1079))) (q (q (w 0x1dfc2b04955879e 0x26d23bfc2c706e2 0x25144c0c6d504ca 0xee41b84995812a) (w 0x265604a8995136b 0x181a4ddc4871099 0xeb41f849c98202 0x134c3314335866a)) (q (w 0x267a4e9c707075b 0x283e150829d0372 0x3a607480e70bc5 0x15842d6819f1011) (w 0x90c5074809909a 0xb7c00782bc8487 0xd64198484d85ca 0x3c02485930b0a)))) (q (q (q (w 0xb1c4ab82df05ca 0xfbc16e83708093 0x108a16ec3351256 0x222216fc4d706c6) (w 0x24c335433180fe 0x30434c81fd03c2 0xd66126807f03f2 0xd641b1c9ff018d)) (q (w 0xfea1acc24d00fe 0x20e42e143fb822a 0x19dc2a3820e8b27 0x151e3df8792841f) (w 0x90a2e1c0450f49 0x90e07f88af0f7a 0x169616388df0b49 0x10a21acc0ff06b1))) (q (q (w 0x1b52108c6d50422 0x2544a2878b0a92 0xae402282e28cd7 0xf2c47585d30b0a) (w 0x1b541b88357062a 0xb1c04a89570e82 0x9b429943cb91be 0x1ef439f858c8ba7)) (q (w 0x54c28a89488cef 0x189c4e986288e7f 0x9b44a847a58782 0x6fc2c585b28f7f) (w 0x1dfe285877e9073 0x49c2d3824103ed 0x24a40a489130b42 0x1bdc04d82150132))))) (q (q (q (q (w 0xf043df412783ba 0x10d423f81768293 0x13c429b85390fc6 0x15b424d81d10ab6) (w 0x1adc48c41d18506 0x9060a9846113ea 0x145c1c586ad11a1 0xdec42e842a88ff)) (q (w 0x149c27084e50ab2 0xe1c1e98567102a 0xd741e8442b8a2e 0x156e272837a87a3) (w 0x1aaa356c2db0709 0xea42e446ab8a02 0xc3434647bf8b0e 0x22a4111468d900e))) (q (q (w 0x544044828b03ce 0x1c6431848078d62 0x1c944a88634902b 0x2a444c3c1014a) (w 0x22a6029804d1046 0x201c34088150c1d 0x222431788a901ae 0x222605287250c62)) (q (w 0x1a0430786851029 0x205605280d7100e 0x119c31b86d70c65 0x139c1d788d1116e) (w 0x93434286310d26 0x1a0430782850c3e 0x18ec05280d7100e 0x24dc4444685902a)))) (q (q (q (w 0x21fc31987730c6e 0x18ec132814102be 0x7bc349853b0446 0x1a14029804d0016) (w 0x142c05287250c6a 0x1a16234881e82bf 0xb62392c3af0dad 0x88c24e83770ece)) (q (w 0x1e2224ec4370876 0x217416d41a98352 0x1140ee80048ecf 0x30406381f90042) (w 0x15840a08222800b 0xde01b82268f13 0x24ca403c4df12a5 0x11c2f84815879e))) (q (q (w 0x21fe18d82f0903f 0x24ea2adc4df0ab5 0xb4444c48898896 0x11bc49142d1894a) (w 0x1f2c2d544a588e6 0xa0434a48a98fa6 0x13bc27d837a8d2b 0xe342b886aa89df)) (q (w 0x119c4b186329227 0x18ec28584310c6a 0x244c31b85011156 0x142c23084309227) (w 0xfd401949139226 0x1b9c11186811206 0x1aac489862f015a 0x14040f3850b071a))))))))) (q (q (q (q (q (q (q (q (w 0x240c076803287eb 0x2b4111805f0d02 0x2b4373850b03ce 0x2e4285862f1222) (w 0x79c4f540338a02 0x18d44c2853a80bf 0x18c431d83c103ce 0xce02f803307ea)) (q (w 0x88c37381590d01 0x140401981e7014a 0xe2c41940338a16 0x17e44284e710ea) (w 0x2c00e846110f9 0x17c054809f0192 0x8ec2ab88a4803b 0x149429384e309ce))) (q (q (w 0x17e31d850b08c2 0x2a406683550015 0x4fc41987d911fe 0xe2c31d803308c2) (w 0x6bc48a405f80be 0x3260b981570b7a 0x17c2a2836113c9 0x32c35b405f814a)) (q (w 0x18bc488847f0a4a 0x2e428580a500be 0xe34443405f88c2 0x7600e805f0c62) (w 0xee41e089ab0c75 0x2a02fc3c10dca 0x24bc0f781cd119a 0x29428586b10442)))) (q (q (q (w 0x6400540cd88d2 0x86c0e1890b01db 0x19210dc1ef03da 0x1540b7818f021a) (w 0x196195833d0be2 0x11a4032805f07dd 0x2944f68107039a 0x17c361861e80bf)) (q (w 0x142c23480cd0436 0x17e49b8631014a 0x2e402f891102bd 0x1c940c586d880bf) (w 0x14c097824f02de 0x26a40a8851d0016 0x139c27c81ef0bd2 0x18ec019860f13d6))) (q (q (w 0x7431a89111182 0x18c402f86370172 0x18ec348815f071a 0x7431a89111182) (w 0x18c405c805f0c6e 0x2822019c15f071a 0x13d441d8939064e 0x187c1418991043a)) (q (w 0x18c4460863b0066 0x2e40af838d1222 0x17c31b801d0c6a 0xf6c12b401d814a) (w 0xb1c2238567052a 0xce41b840338c66 0x235c3b0405f8daa 0x142c019808b052a))))) (q (q (q (q (w 0x8e440940338ace 0xcc31a806588c2 0x4fa019c3610ace 0x118448680cd8a02) (w 0xd841c8820d0c6a 0x10444f413f803a 0xb1c223840105ca 0xfbc15b892b0b46)) (q (w 0x42c237833b081a 0x8342b286e10c6e 0x10042a2801d0bfe 0x238c1f7415f888e) (w 0x18dc30f833b0216 0x280c34284e10e86 0xe4431885ff0a16 0x57c20d801d06c2))) (q (q (w 0x18cc0198631027e 0xe4423488d08067 0x230431b836107ce 0x4fe00e80330c76) (w 0x4fc27383c10efd 0x4fe019863b0c66 0x33631a83610199 0x18d4066820d13c1)) (q (w 0xd841f38391027e 0x258c31b40cd803a 0x18d20afc8e1027f 0x734145418f827e) (w 0x15840a088070032 0x18d4318815f031e 0x57c234813e82bf 0x18ec31989c70c6a)))) (q (q (q (w 0x2a09fc0cd0066 0x17c4059854b00a2 0x13e430f821f0cea 0x54c03288cf0aea) (w 0x142c045813f08c2 0x18c400e85ff06c2 0x57c0054065819a 0x11a4273822302a2)) (q (w 0x18c4285818f0e16 0xd84319806513ca 0x19606680330c76 0x7bc28580af0f11) (w 0x2792059c0650c66 0x18d2066c361015e 0xcc03280cd0166 0x1961c389dc8067))) (q (q (w 0x11aa059c07f115d 0x5ac0e98895111a 0x118c38f40cd82ca 0xd5c1cc836a827f) (w 0x63e17c82f482bf 0x1a920f9c1f30791 0xca445c421b8622 0x88607b850f064a)) (q (w 0x5160a282cb0851 0x157c27984a10d59 0x1b5212bc50f0aba 0xb2e24487f90766) (w 0xbd62d385b50379 0x1de2188c289136d 0xc041fc4329822e 0x14241c3837a8603)))))) (q (q (q (q (q (w 0xe2405386c88673 0x10d40d684ae86ab 0x112c3e241ad8876 0xf8443743b38676) (w 0xaba1fcc4e107eb 0x69e2af82b3034e 0x3bc12c81250945 0x96c03f873a824b)) (q (w 0x9744e686a4888f 0x11fe1d883a90492 0xf661ec81110011 0x22621e6c3cd10b9) (w 0x13c429b853911ce 0x15ac420849b08be 0xdbe269836e8943 0x14764c7848f0d2d))) (q (q (w 0x16c4398825d0a7d 0x249c23f877a8a77 0x11fe237852d0dfa 0x197a2c2c0790b09) (w 0x1042d245b181ea 0x15cc09f45a5808a 0x16f637d899a827f 0x6160c2817f0541)) (q (w 0x3122f4c3a507d5 0x1752048c0410122 0x96c0fe45d5880a 0x237c001467580fe) (w 0x1aae0ee88788d23 0x217a179c2f30579 0x15c41fb46ad8ae2 0xe2c11946b1868a)))) (q (q (q (w 0x1ade0e981668467 0x5f60be817b03f9 0x2482361c25510a1 0x15ac26646c987aa) (w 0x1b963f585ae8db3 0x12bc06589310da5 0x141c2aa81ad0afe 0x1bcc15a40cb864e)) (q (w 0x14b42378817036a 0xc9e1a58346835b 0x24521a3c487108d 0xd2e1bb80c90ed2) (w 0xbc22aac0b51109 0x1b9e1a286d38692 0x83a379c1170359 0x504165420f883e))) (q (q (w 0xc1c37442cb8852 0x4de09b8413082e 0x141c41684e30a49 0x1bee2b987848dd3) (w 0x20da385c57310ed 0x1042c3471f89fe 0x145c40d4743808a 0x1dfe2b688408ec3)) (q (w 0xc7c18d86730ccd 0xfb61a083ec863f 0x51a012c0251009 0x2c41114027804e) (w 0x23c2058c51703de 0x404376466784aa 0xef61de86688ce7 0x1722334c5370fed))))) (q (q (q (q (w 0x114425c46ed8e86 0x12ba3c4c46f0f0b 0x2042c244af835e 0x5c014800a8b0b) (w 0x29c14247c580d2 0x134401284a48fb3 0x178c03d85410a86 0x9612d81dd0892)) (q (w 0x692346c30b0d19 0x17620d2c22f0312 0x138c4148007009a 0xe2c28387030e02) (w 0x135c06f45d988c2 0x1fba06fc37106d6 0x89a16cc2d90642 0x14540ab876f035e))) (q (q (w 0x79c1178204844f 0x8bc03687a6845f 0x1e9a035c50300d6 0x8c411b86b900d2) (w 0x101428a806b09fa 0x187a034c50303ce 0x7c104406b84aa 0x5dc09d84130326)) (q (w 0x140c0f3840502ae 0x79c503406d80d2 0x822036c51500da 0x140c09d84130326) (w 0x5dc057822682af 0x1014034806d02ae 0x7c360406983ce 0x2742036c503027a)))) (q (q (q (w 0x79c202851502b2 0x101403680690016 0x140c415406983ce 0x145416a899880db) (w 0x9e4216872c827b 0x116c03441578a06 0xc541cc839c80d3 0x153c2a6819b096a)) (q (w 0x14b437782fd0536 0x1aea0acc24f0db6 0xbdc352422783da 0xa8414e85430332) (w 0x2322117c7d30f96 0x7c131423180fe 0x117c2028503026a 0x1eac4408686846f))) (q (q (w 0x8544df821684c7 0x134442a856284f3 0xae44ec439d8a56 0x16bc0c7858d0dfa) (w 0x14fa15cc4950ed6 0x94e129829b02fe 0x78c13b841d0425 0x151c1e282b906ca)) (q (w 0x255c16386650136 0x198c1ab82b884ef 0x9dc1388549127a 0x22ca13bc2c712ae) (w 0xae60c786fd05ee 0xd9633281a10d2d 0x21aa119c5090465 0x14dc40a441d821e))))))) (q (q (q (q (q (q (w 0x14ae05a8694896b 0xc7a1adc35b0799 0x145c3ef431f87be 0x55e13f8156879b) (w 0x74213fc10f0d11 0xf8c11041d18a22 0x5c612681708443 0x9021f1c44b0ce1)) (q (w 0x145424e42418a0e 0x113e227847e893b 0x4d444687290d6d 0x255223fc40500da) (w 0x12822a7c56b0a6e 0x68c21b44a187b6 0x19c628684f10e26 0x140c4d6813513bd))) (q (q (w 0x11fc11b4689880a 0x257c0c186f0846f 0x14b429d447f84b2 0x15cc380453b85d2) (w 0x150235bc4690d2b 0x23521ccc52f0732 0xc3c24b46b9810e 0xfa43b581a10966)) (q (w 0x85235dc6650d2e 0x802115c22b0452 0x118c28f4703810e 0xf5418087788a3f) (w 0x36401686c88e5b 0xd541c481110f02 0x21fc19c402d814e 0xbac433887a8d93)))) (q (q (q (w 0x1b6a3b7c4f309d2 0x1a5a072c0e501ce 0x5da187c30f061a 0x1e9e27c81ed134e) (w 0x1eae0ce81a10851 0xbce17282f305c5 0x1a4a3b3c7670ab5 0x22540b3469389ea)) (q (w 0x10fa3e5c135111a 0x54c24e42d985b2 0x127605c8390887f 0x1fc2266c56d0999) (w 0xd7433e47d389c2 0x23233ec3890142 0x38436d408d8f7a 0xf041d2825107d6))) (q (q (w 0x9461e0836481c3 0x16b43a1882f05c9 0xe9624c85df0bc2 0x147a24cc74b0429) (w 0x13943b3451f89fe 0x178612a87248bbf 0x1be038806f09f9 0x834120837701e1)) (q (w 0x1d0c06240718a8a 0x2dc16a89bc8483 0x74c05880190016 0x1e9a05bc45f02a6) (w 0xa4505474b89ce 0x12d62b784b48ecf 0x1be2339c33b0ce5 0x158a37cc1770e26))))) (q (q (q (q (w 0xfba219c3850866 0x8bc1f8432d865a 0x10a2117c3af04aa 0x14f20cdc1970336) (w 0xbde1d583e905ee 0x8ba1f7c26b0b15 0xa24110422f820e 0x10844a24221814e)) (q (w 0x19a2210c0950d3a 0x5fc17a442985de 0x34a17ac4b9097a 0xc944b240d38222) (w 0xd3c18e8008864b 0x12c0318061060a 0x1e74159400980b2 0x183a030c573055e))) (q (q (w 0x10b430740638eea 0xc16446860e855f 0x103218ec2f90b11 0x115c036434f8576) (w 0x9c4116440d880a 0x17720f1c53503c6 0xf920dbc6a5036e 0x77433d8217033a)) (q (w 0x96c1d78732833b 0x24ac199422d8ea6 0x96c4af433385d2 0xac014821c87cb) (w 0x10b62ca860e8053 0x257c0c1c18303f9 0xbdc35d453584b2 0x97412480e10dfa)))) (q (q (q (w 0x3861d7852d0db6 0x1b6a09cc1390e05 0x1a22124c6650f76 0x1d2c21f42f788b2) (w 0x14f620284590fc6 0x20ca2c4c01d0bfd 0x1c41a5458b919e 0x54c48d80f10b16)) (q (w 0x1c622c840509fe 0x184c038853d1235 0xddc2ab852680e3 0x221419188cf095e) (w 0x139c40385d7086e 0x54c230850709c6 0x175c1bb858a8697 0x155c10f837789f2))) (q (q (w 0x23440a9850713e2 0x87222cc461111e 0x54c283821f06ee 0xa2a1bbc46111a2) (w 0x13e40d28203030e 0x11640d787690bae 0x61e230834b06ee 0xd2c0da894706ed)) (q (w 0x61c30f84af8c1e 0x223c0a98507054a 0x5b20c3c4610696 0x54c0c380190ece) (w 0x1da42eb84f9110a 0xd2c22c8377035e 0x114437f418788c2 0x12bc31486250bde)))))) (q (q (q (q (q (w 0xec00b80510e7a 0x2bc2a5828b13e6 0xb0c4478153054a 0x141c230834b06ee) (w 0x5c00c8a0a802f 0x19b401a846102a6 0x54c0c386bd122a 0x275200bc46100e2)) (q (w 0x5c30940198ad2 0x64270886e802f 0x138c273843e80a3 0xce019862e815f) (w 0x18c40388787070e 0x149a0c3c613002e 0x11743098a0d015e 0x130c07640af802e))) (q (q (w 0x5c22e882d027a 0x184c05880af030e 0xca00bc55509f2 0x54c00b861300e2) (w 0x117434a40178c26 0xcec3c240718a0e 0x3b62808874815f 0x2ba09ec3bb11d1)) (q (w 0xee402840af88de 0x18dc19d83af07d2 0x4dc17b405191a6 0x61e28d8461080a) (w 0x49a0d7c8d30c6d 0x1f1c31b4127832e 0x65e12787830c66 0x15c4145c3af0c61)))) (q (q (q (w 0x93c48886db032e 0x15c44318630854b 0x15fc1c6819685ef 0xa6400b82a505ee) (w 0x17620cbc5450bfe 0x65c38f85270ec6 0x65e23085ff002e 0xa9619d84870f11)) (q (w 0x138c31986310476 0x18dc4ea871f0416 0x17fc0cb863b11a6 0x442c6420b88c2) (w 0x7e4494899f0132 0x1bdc10b88ed03ee 0x93c319809983ba 0x3cc086802e83ef))) (q (q (w 0x154c341806f01f2 0x4dc46c80cb0aae 0x5040fb8405106a 0xe2c28d81f5041a) (w 0x159c318891111a6 0x5c0cb863b0416 0xbe23085070bfe 0x1a0c018806f01f1)) (q (w 0x20a406585570aa6 0x101441a81370e3a 0x18c44698017041a 0x141c1c5851b0ace) (w 0x1784319403188c2 0x7d4017803100df 0x159c31888d30c6e 0x17fc0cb863b0416))))) (q (q (q (q (w 0x18c415286e8805f 0x1e0c319820b0ace 0x18ec4698637005e 0x18c2017c461032e) (w 0x141c30784310bc2 0xf0448e403188c2 0xc40d780cb8c76 0x18c407689110c66)) (q (w 0xbc30785ff0862 0x61a018c4610a0e 0x141c3808031046e 0xbc30780ed08c2) (w 0x141c35b81f0805f 0x1c6c23088570c62 0x215c31880510c76 0x17fc230802f0c3e))) (q (q (w 0x121c05786368063 0x1e0c37486fb0c66 0x215c31880310716 0xbc23085ff0c3e) (w 0xc6055800a805f 0x1461c683011401 0x1fea057c94b121d 0x2843fd40318062)) (q (w 0x269436e40318062 0x95431040f38dd6 0x3b6076860e81f3 0x18c209bc4c50c1d) (w 0x6be0768197870e 0x6bc076849d005d 0x167c38b812883e3 0x1364400840f05d2)))) (q (q (q (w 0xd3c237852d08a2 0x85426c846f08a2 0x9b434f83c7078a 0x1c3c45f86370c76) (w 0x18bc319809508c2 0x4dc0d7861f0c62 0x183c280802f002e 0x188c1c386208253)) (q (w 0x3140208242826f 0x7c42ba89d4835f 0x4a630785010252 0x18dc31983af0e55) (w 0x275400c863b030e 0x1404076812900e2 0x199c30f40198c1e 0x64469863b00e3))) (q (q (w 0x61c07641f18252 0x1184283860f0e02 0x3b4037863681db 0x6430f812903e2) (w 0x1be24787308033 0x5a076c1170e59 0x5e01780190eaa 0x14fa00cc1411135)) (q (w 0x177a017c2591396 0x4a6270855b1372 0x39c0fc418787a6 0x9540ee86c30db6) (w 0x7c61ea863e81cf 0x1d5a0fbc26707dd 0x3cc307420b8a12 0x14141e7842881e7)))))))) (q (q (q (q (q (q (q (w 0x1f4425e4215802e 0x11bc238884c846f 0xa9612d86d68477 0x161c49184750b91) (w 0x14bc03d80831146 0x15042f1854309a6 0xba60ee825b1142 0xba42a0830b053d)) (q (w 0x17444c5429f84b6 0x11404080c285ef 0xb7c107878e8603 0x25424487070cd6) (w 0xf1c139853a841f 0x1a5c34e87e112f2 0x1eca16fc52d120a 0x237c376430b87c2))) (q (q (w 0xd3e1d7873a8697 0x1d0a0f5c1eb0c1d 0x124411b437791be 0xb1c226866a846f) (w 0x3fc03f8698879f 0x1bbc0bd84a287df 0x5ee12581850542 0x96c307845b107d)) (q (w 0xd5c39880af0c66 0x12c43c8831909ae 0x11544ce823f0922 0xc7419b82e68497) (w 0x4b6096860e85cf 0x183a101c2030c1d 0x8943074207840e 0x816102860e844b)))) (q (q (q (w 0x183a12fc25f0c1d 0x824307426184c2 0x806100860e8413 0x183a042c0850c1d) (w 0x14043074087810e 0x10a6281860e881f 0x183a099c1330c1d 0x7a430741e783ce)) (q (w 0x4d609a860e83d3 0x183a09dc13b0c1d 0x1b3c30741ff83fe 0x10c6218860e887f) (w 0x183a11cc2390c1d 0x1e5c30744598d82 0x11862f3860e88bb 0x183a24ec7f30c1d))) (q (q (w 0x1ff4307405b80b6 0x1ce039860e8947 0x183a257c5230c1d 0x8f430744bd8d02) (w 0x10f621e860e847b 0x183a261c8ef0c1d 0x2314307404f809e 0x2260fa8088898b)) (q (w 0x183a0fac7270c1d 0x256c307435f86be 0x1406391860e89c7 0x183a281c8270c1d) (w 0x1e8430741b38366 0x146e397860e8a0f 0x183a291c73f0c1d 0x8cc30740cd819a))))) (q (q (q (q (w 0x149e3a4860e8467 0x183a0abc1570c1d 0x1b4307453b8d6e 0x1a6034860e80db) (w 0x183a29ec6b90c1d 0x1f4c307454b8f96 0x1556390860e8aa7 0x183a2abc6950c1d)) (q (w 0x4e4307406180c2 0x1036206860e8273 0x18e42adc0170c69 0x199418a81f28b17) (w 0x8c22cac52d0a9a 0xbfc20a4231808e 0x25ca17fc47b099e 0x12ec4b782290fa2))) (q (q (w 0x1a5c34e895f124e 0xba2114c52d12f2 0xa7c1f444bb875e 0xa7e1d784bb077e) (w 0x12ee29c81e909f9 0x13f613685070c3d 0xb742d186910e85 0x4043178095018a)) (q (w 0x19e42a8837085bb 0x83e224820e8aa3 0x15422cfc4550c6d 0x25429985d18a92) (w 0x15243eb80ae8bb3 0xdb2057c22b078a 0x1f2423780af0496 0x123c2ec845b0c66)))) (q (q (q (w 0x18d416f80950922 0x12c42cf852d041e 0xb2417040af8c5e 0x25dc1fe8743063a) (w 0x45c10b85ab1342 0x19c23f80790aee 0xf1c1e2861f03ba 0x13f413982710772)) (q (w 0x117c29985510ba6 0x18c41c983cf0c6a 0x254057863705ba 0x14b428c862f0172) (w 0x83e40f80c4815f 0x1a72115c4bd01a9 0xf742ac424b913a 0x1c4216ec50f0a6e))) (q (q (w 0xacc1f9869b07ea 0x1a1427082891076 0x15b40e98469116e 0x21a2170c6390c76) (w 0x46c027436d84da 0xf3e18d8778809f 0xbac17783b507fd 0xfc419e85f285d7)) (q (w 0xed62f18614867b 0x79a051c0a30979 0x1d940a082230dde 0xf7623784890a5a) (w 0x25021f9c1f70831 0x68437b43f583de 0x11bc2cd43fd833e 0x150445085430a62)))))) (q (q (q (q (q (w 0x7e426a853e87ff 0xd3e12d834e8833 0x105201bc035006d 0x1f9a09dc47d0276) (w 0x21cc100448f89d6 0x55e0ab821c89fb 0x150c2a084b30eed 0xb3433f836a8a63)) (q (w 0x3821dfc3bf0916 0x1cc411440e18782 0x14de26f85de8a67 0x15321ebc56b07ad) (w 0xc3448e43fd87fa 0x150429783f1045e 0xc361c686ac845f 0x12e21fdc34d07f5))) (q (q (w 0xe243b044b9865e 0x82c1ad82da8a83 0x261a105c509070e 0x8de244823711fa) (w 0xdec1fb876f10fd 0xbbc105435b89e6 0x8c33d420b802e 0x4cc10042ef8dee)) (q (w 0xf8e13683e28a87 0x222a4c0590979 0x143c1854009821a 0xff613983fc8617) (w 0x25e42d4826f120d 0x1c5c24487f9076e 0xf1c18943b78a5a 0x152a187c30f0926)))) (q (q (q (w 0xc4e22d83050e52 0xc4a2a5c26d02b1 0x10ea21fc45b087e 0x23ca21dc43713ce) (w 0x47446a43418682 0x1ee41de45518712 0x31c0608335008a 0x16a619f89928b3f)) (q (w 0x12ba265c7b70995 0x154431844af8ad2 0x2a2a8c62f010e 0x18c41c4811d0986) (w 0x3622a8c62f0aa2 0x18c408e8389009a 0x154631785510156 0x174e04281eb040d))) (q (q (w 0x92209cc2610271 0xf0c2f8863703ae 0xfa407d81050676 0xfc20ebc3b907d6) (w 0x73e07d8119039e 0x158a1f4c10f1299 0xdd415782a711f2 0x23542a1827d0aa6)) (q (w 0x2c09c813300a6 0x140c28780a10156 0x129c25582da8267 0x4e62878563070a) (w 0x4e41d0822105e1 0x15c240830907c2 0xd4c13082af0546 0x2c039835d07ce))))) (q (q (q (q (w 0x58413e82aa80af 0xb0402b8201025a 0x14c02a800b08c2 0xbb409980d1009a) (w 0x101a02bc3e70a06 0x7a428784bb085e 0x6c401c40738a72 0x1cc27b837302aa)) (q (w 0x58c29c850f0ac6 0xe60f4820302ba 0xe1416982d50959 0xf842b1803909ca) (w 0x22540e083050a72 0x53201cc50f0556 0xe415781ff054e 0x2ac02680d90512))) (q (q (w 0x15c04380850016 0x3ec2fb40398a06 0xebc01c80578232 0xe631785511086) (w 0x922039c6db0c75 0x236c23a84950dca 0x73c37e87cd04ba 0xebc31d86330c6a)) (q (w 0x117c232814100e6 0xe40e986c702ca 0x219208cc551075e 0x4ce1d78073047e) (w 0x74c08c8139825a 0x80208cc5510072 0x21604281d30272 0x74c04282610265)))) (q (q (q (w 0x1342a880390016 0x172042c11900a6 0x14642bc889504be 0x15c15a411987ce) (w 0x1b6c02d88f680af 0x8fc28c83e70af2 0x15e41d7811900ae 0xe4042851907ce)) (q (w 0x1e044eb40398aa2 0x29c3ec84c300af 0x194a042c38b021e 0xe404286610e56) (w 0x21432e41198c5e 0x21601c862f0232 0xe2c08cc50906f1 0x1740d482ae8267))) (q (q (w 0x250421f80cd021e 0x10f409a81330af2 0x18bc2a883e7010a 0x14ea02ec551075e) (w 0x18bc02e86390a12 0x12bc31c405d8072 0xe6317803900ba 0x17627084f50409)) (q (w 0x2c44a81eb01b9 0x150c20e827b10ca 0x176100805d025a 0xc4c39887910fc1) (w 0xc6431983a912be 0x18ec31b844f0db6 0xabc0ca86390c26 0xe42b785770aea))))))) (q (q (q (q (q (q (w 0x21602e8261047e 0x17412f82611389 0x97c44a4085810a 0xfb2066c05d0d36) (w 0x18ec2f883af0782 0x33404286310072 0x38432640dd80b6 0x9ec15981c70cbe)) (q (w 0x98401c810f055e 0x374066808500ba 0x17411f88f0819b 0x4e63c888c281bb) (w 0xaa4422853d0139 0xe3c20e805d019a 0x1b7c042803906c2 0x21431880dd019a))) (q (q (w 0x137c2aa85ce810b 0x174157880b0d7e 0x140a02ec08503ce 0xb1c16540858ade) (w 0x18ec11a809d8912 0x106c0d980850c6e 0x14ca066c039023a 0x1fe43f083c704e6)) (q (w 0x1124296870713c6 0x33430980dd8912 0x141c31b40cd8072 0x18ea066c0cd029b) (w 0x18e408e80cd010a 0xe34051805c819b 0x20942f840a3819a 0xe3c25e80cd91ea)))) (q (q (q (w 0xe4051863106c2 0x1df4030415580ba 0x23041e08637021e 0x55401c80a30c62) (w 0x1b2c067850280c3 0x103c030863b0dc2 0x18602e829902aa 0x28e1c780cd0c61)) (q (w 0x13421f40cd86c2 0x21431d844f0c66 0xe42c580cd023a 0x17425e80610c6a) (w 0xe41b080a3029a 0x1842ad805d097a 0x15a40d3883a8073 0x1f64411805680bb))) (q (q (w 0xe2c00b810f014e 0x5c050882280c3 0x3ec49240858716 0x1fa4264848504ca) (w 0x230c1e084870cca 0x24dc0e989110c62 0x2e4170870b08d2 0x102428c86370ae6)) (q (w 0x74c08787ae8147 0x4fc27f84eb134e 0x18dc2b980a30c66 0x1414460863a8147) (w 0x18bc051858b13f2 0x215c31885190266 0x230437040cd88ce 0x18bc42b8631019a))))) (q (q (q (q (w 0x162c14c813308ce 0x18ea066c0a30a32 0x1b1431881ad13f6 0x33431980a30532) (w 0xa92067c5190b16 0xe405180cf075e 0x18ba066c0cd0c66 0x12c400b813900c2)) (q (w 0x1b842ba86310146 0x1dfa030c299019a 0x28e1ef82d109e2 0x10dc1618141127d) (w 0x62066c095086a 0x9944a282190586 0x126c04a80cd091e 0x49c37b40198a1a))) (q (q (w 0x33e18a8496819b 0xa741f781990b99 0x31c06082a10042 0x1902093c07f049a) (w 0x115432c4139802e 0xa54291413f8896 0x12c08185f0829b 0x17c402c86b28097)) (q (w 0xb416b804b0206 0x2940f383d90f3e 0x40c42785f08097 0x18c4052804b097a) (w 0x79c354404b820e 0x12c07f85fe82ab 0x5761cc85e88097 0x21820b0c5670429)))) (q (q (q (w 0x137c0944163802e 0x61e28781868253 0x10ea037c49100dd 0x111413141958a1a) (w 0x6a62868432834f 0x9da0d8c2cd061d 0x5fc0db41b3889a 0x6de274835a82ff)) (q (w 0x105a0e3c44307b9 0x1c420e7c429026a 0x22d20f5c57308d2 0xeac19941ff8a0a) (w 0x163c2da88a9037e 0x20403c85850b0e 0x42c127815d132e 0x20e20aec8530332))) (q (q (w 0xb3c2f241998fa2 0xb1c40481a706ae 0xd3442d41a791be 0x18ec31885f10ad6) (w 0x117c0b442018726 0x4c40b4420582a6 0x2c40054215839a 0xd8c09340b180a6)) (q (w 0x49e07f807f049a 0x74c2bb8465099d 0x12e210cc34908f6 0x107c3a342218916) (w 0x92626b80950e82 0x25a40fc80110255 0x16642d3824703be 0x4be097816483bf)))))) (q (q (q (q (q (w 0x220a12ec1d502dd 0x188a054c0a902a2 0x21c22c425f8fb2 0x986190895c810f) (w 0x874111822702d9 0x200c06689ae843b 0x774177829b0136 0x54c465409b84d6)) (q (w 0x724029812e819b 0x13ec0f786f90016 0x2a40a984e709f2 0x4c351412f9202) (w 0x91c2084013802a 0x13d427c82d883df 0x2a40a9817302ea 0xa0c286812f1202))) (q (q (w 0x4be10e816a8153 0x1a1c34b84250435 0x14b4200876b0a9a 0xa0c0e982ac82e7) (w 0xb6c1ca837c82eb 0x4b609681668437 0x20f403f808b1115 0x1d7c130891e843b)) (q (w 0x98611885f8844f 0x53e22f814f093d 0x98e23281350829 0x170c172868d034d) (w 0x113416385a51002 0x131c33841a78802 0x1a8213bc49b0db2 0x157c1588539094e)))) (q (q (q (w 0x47c079427b8aba 0xc0c1a282f081e7 0x153c22f81d3099a 0x22c02f427d8936) (w 0x47e08f896680bf 0xa72151c4e70fd9 0xdc10d42a5862e 0x1d3c1be84fb0646)) (q (w 0x14441f0829506fe 0x7160a081c4806f 0x5940b6813508d5 0x219c407837a82db) (w 0x143c2ae855f09e6 0x75402a816e8437 0xa3c26087ce854f 0x98c09d84f10616))) (q (q (w 0x4ee23283e1039e 0x41c1d7806b045d 0x1f6c0ce41cf8c3e 0xa74133899f07e6) (w 0x8be355824f02f6 0x1a4a131c1cf0c61 0x99e1ed89b3014a 0x3dc279832511f5)) (q (w 0xaa628783d313d2 0x11cc0d0848b1311 0x6ec2d488710536 0x13ec07d82a48343) (w 0xe2405685410ee2 0x178c03a80d2855b 0xe244a082ad0c26 0x34e28783d30cfa))))) (q (q (q (q (w 0x454156c0b50551 0x18dc38285f104ca 0x3ec14a82ac8563 0x184a156c2b1053a) (w 0x17fc15682b18706 0x8aa069c24d01a6 0x444053802d05a6 0x187c069838906aa)) (q (w 0x3fc0d7422b84c6 0x99413582a90116 0x21a42f881150c6e 0x17fc38284a30c26) (w 0x187c06986370456 0x99a069c06b04c6 0x24f43df41158222 0x684024868d11d6))) (q (q (w 0x441ff815f031e 0x255c2f186f10136 0x17fc08a861303ba 0x18bc16383e70a8a) (w 0xd6208ac6370c6a 0xf6c14a839d0ef6 0x4541e586130a22 0xb1c11a83e70a8a)) (q (w 0x93c31b86350c5e 0x87c04581c4822b 0x79c14e8265044a 0xb1c30f85110096) (w 0x8ec23989c08343 0xeb20d7c33f0b52 0x12cc0af853f11d6 0x6bc02483370a62)))) (q (q (q (w 0xf2c16382110916 0x5b40a087a282bf 0x17c40248055096e 0x57c14d81b50376) (w 0x68430983cb0bfe 0x18dc1f385450a32 0x98c30f81150c6a 0x95411a80d30c5e)) (q (w 0x54442540d38c3e 0xa5405a895904ae 0x34c30983d30ad6 0x1ac4bf411584c6) (w 0xe7c10d85f104ca 0x57e1e9856b0712 0x16cc3de8109037d 0x9ac4cf81f70122))) (q (q (w 0x5e443480ff0a52 0x4540af85ff0616 0x98c069856b0962 0x51e0cf8146822b) (w 0x57e2b585db0c25 0x40c174868d0091 0x4403d822f01d2 0x2e412786ab0bc6)) (q (w 0x842024c44d0c5e 0x3420b6c265068e 0x17c402a88b10a92 0xa7414d8103036a) (w 0x1264045806b0222 0x15ac0af804902da 0x12631782c7089a 0x424278807f00d9)))))))))) (q (q (q (q (q (w 0xf6c4ac82970f6a 0x69c31984650402 0x17fc4ca86130a22 0x45431782c70092) (w 0x151428c8635089a 0x34c2b584b107ce 0xda024c61f04c6 0xde29580b509ea)) (q (w 0x1b614483e10435 0x11f446340d3872a 0x96c0eb880c8213 0xa0c4a783af0282) (w 0x1134318850f0c26 0xebc01241158c6a 0x18c4024811502bf 0x12208ac6370c6a))) (q (q (w 0x45428c8395006e 0xdc0af8612806f 0xde31a86310c6e 0xdc2b6884301a5) (w 0x18da01bc0490a32 0x18c4069c5ff0ce6 0x12401b8039022b 0x57c2b6806c82bf)) (q (w 0x146401b8039072a 0xde02487ad0092 0x151c2f182f702e1 0xa1406d808b00ea) (w 0x151413f8613021e 0x18c419d82e50076 0x5f2036c44d058e 0x66c38681bd017e)))) (q (q (q (w 0x16dc49582fb05f2 0xddc02083bb0b1e 0x17fc05e88dd008e 0x2224172800f00da) (w 0x18c414c833b077e 0x872007c44d058e 0x1a3c2888175047e 0x1a6c2ff89950c26)) (q (w 0x3c31b81d30ada 0x18bc31882c7089a 0x151428c838f0c6a 0x17a007c0370092) (w 0x7240e085bd0e26 0x11e28882830566 0xec43df84a50441 0x96c012808300f6))) (q (q (w 0x184c4ab81dd1092 0xb1c2b7811d008e 0x11a012c62f089a 0x17fc4ca8613022e) (w 0xb1c2b78637004a 0xbc2012c62f089a 0x12d431983d70432 0x265430981a70506)) (q (w 0x12c40e989830bfe 0x18d4163844d004a 0x1514007856f0c5e 0x18ca007c0370092) (w 0x1e3428081410ac2 0x9628881e709c6 0x2224172831d0695 0x11e163833b077e))))) (q (q (q (q (w 0xdc402383150749 0x1b5446f813d06de 0x184c04a874d0286 0x17fc163844d004a) (w 0x151431a862f0c62 0x1240078039006e 0x25407e80c4808f 0x3cc30985f1103e)) (q (w 0x18bc31a85ff004a 0x3c01c80470ade 0x166a007c049006e 0x178c35181ef04b2) (w 0x1e5401a812e804b 0x101422d85d5032a 0x13b201ac1530a1a 0x33201bc389015a))) (q (q (w 0x27c14689410386 0x54c3368915112e 0x1b4a023c49b08be 0x2104278827705a2) (w 0x1262a7856b07a6 0xbc202fc4550c11 0x126c2b682dd0146 0x7c18384fc80db)) (q (w 0x4d42148413082e 0x81a03dc40508b6 0x53c00f817703d2 0x101420681350852) (w 0xc0c036408388be 0x74c2b6849b08be 0x99404581a880db 0x13ec0a08213042e)))) (q (q (q (w 0x8240b481db09ea 0x62c0c982bf0036 0x105c00f83070906 0x116c09a84290826) (w 0x3a00fc00f080a 0x253c054409f829a 0xfa2051c28302a6 0xd3c2f8807500aa)) (q (w 0x18dc31883af0682 0xb2401f40a984c6 0x168c0018586807f 0x28c14f8612817b) (w 0x18c4054862f001e 0x8b42ff40a984c6 0x98a054c6310152 0x3c054806d80da))) (q (w 0x123c04989b4817f 0xa740bd826502ba 0xb0c0858715049e 0x226c21b85ff0c66) (w 0x54c023861f097e 0x12c4318850d03a2 0x3c054845f0936 0x23c0bf0c5e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1324114371378864147),(2,3173110225794890932244),(4,8855446058464407855239),(7,17114644601),(9,37936842579973),(11,2040039),(12,631422266376505425373113540633),(14,16711606425),(15,631421964034329521030907224116),(18,3689596541861561008132),(19,2619698896935045136423),(20,104465886683271),(22,123709488218265),(23,67073766473773),(24,8523395679932774555780),(25,136904500232375),(26,1148544913942167735),(27,8302034750496356745369),(28,12953264180),(30,144128933447737351),(31,508963938336120839),(35,1148541062563700789),(36,9408924972660920426711),(37,100609676443681),(39,8302007694811181654068),(40,77380439947316950245572761),(43,7969714099905612628105),(45,140750441553972),(46,9408960995957830828192),(47,1080947481573662744),(48,16711688345),(49,1148550409083945012),(50,136905372737751),(51,3763527634444456501268),(52,127008962437172),(53,1572925),(54,1148550411634606295),(55,4685981962510329921594),(56,12885942369),(57,17046405180),(61,131956899356724),(65,1108018014988312628),(66,136903627317395),(67,1031422181471461428),(68,10000326709),(70,14942110415278106107910),(72,30238717452295),(76,30528586971505176942649382),(77,3210026235790281318447),(78,6752080350259759079511),(79,140200014454836),(81,1148544911525994649),(87,963840147366273049),(88,7932924201696649879686),(89,35737684877334),(91,1085494518219284663),(94,14647174209519822618628),(95,1148541064711184437),(100,1044962119425319062),(101,139644487000129),(103,33854018585813373099032620),(105,16107372641),(110,4686017992406457835575),(111,88859885128365020432351286),(112,8523620439),(114,8523096085),(115,69823350890549),(116,51130982113313),(117,51131653275669),(118,9445746394417134674113),(119,67077793030189),(120,127008962560183),(121,9445881507352281227316),(122,7584096288),(124,117660629778493),(132,72846340952468085473050756),(138,16107962520),(140,136904567357655),(143,9445746381770603233425),(146,62129185398829),(147,4362510361),(148,77380661398322226495422679),(150,1044931882184392756),(151,9076843019995104592008),(153,136904567349401),(154,15369281588),(155,9187455935386055524416),(156,136903559790678),(157,9408924971010579005492),(159,136354877808745),(162,495453140528062471),(163,4095438422831675006982),(164,4685936918815998222391),(170,118209782014004),(171,8449478081103512387636),(172,572013232131653685),(176,1148554810285105371),(177,77380661420850671200747726),(185,314468205850280762412575965228),(189,35737685041184),(191,269901155030468521481835331633),(193,490925348289355796),(194,59927746158624),(195,77380661398322226696749271),(198,1153045212618424485),(199,57180846399558),(200,130307698565256),(203,136903762042976),(204,38387896282753508818911248),(206,255033179546553311831286497284),(210,12819341489),(211,311997464038493770610849005593),(213,508942496182009873),(214,77378373619194486019907685),(216,69825901289551),(217,38387859384786503334289452),(219,5192918373956085552022920720220375),(225,16174760113),(227,609121813219249705929973473345),(231,1572961),(239,1769969632695140396),(241,571990141984759834),(242,127008694263961),(243,12282388532),(244,12550823988),(245,9187564039377218183320),(247,3959857172),(248,1026944425064693846),(249,3542202753600629358668),(250,9002857874869355331636),(255,1148554810553671912),(257,1098981675118133300),(258,8892371075659052908680),(261,136904298946775),(263,79166984888342),(264,33249297426088228964261943),(266,8892375604547246407816),(274,1107989974219931700),(275,8486475169635688046739),(276,572019282465882216),(278,6509994009),(280,3556974609),(281,1121523864993734708),(282,131956831363177),(283,4685981958661636489263),(284,1153058409375260724),(286,125906363514932),(288,1787946645930033170),(289,34154552728566126377877510),(290,7248289851),(292,3800475183379724541977),(293,38387453461827544915828780),(296,69825498636335),(297,67074571878445),(302,1085495064552153224),(303,67707815860217117961617472),(304,1143993478645456921),(305,1835200),(316,10847144912743133528070),(317,5192928282312324474437675840405664),(318,9445881516150925041857),(323,70126220757660545743331415),(325,1835101),(327,17114325164),(328,118478567708927282362368006),(329,140200551833772),(331,1153061708514443439),(335,53332152868917),(337,140204175974583),(338,74355690216353873346920480),(339,1085495064552218769),(343,106115557081140),(344,100059920637977),(348,69825968316486),(367,4685981961960238538807),(371,549501283926122504),(373,1153045214162182304),(377,11953958589105315053572),(378,279807698175818434919547650064),(383,77380144830940816575168676),(384,29138736037893),(389,1153061708514386092),(390,1121528813736173721),(392,633902377326338758943018123344),(396,69826572378191),(399,9445881502405955821775),(403,123709689569425),(404,9445746394417134698689),(406,53332622827552),(408,9076622334260735811609),(410,6510190624),(412,9187491980683735875782),(414,7895855035226518110240),(416,62128917282833),(417,33853465129440271045066768),(426,123709488152729),(428,450407795855368217),(431,1031424930250530868),(434,8523595823),(438,69823350890521),(439,67625804152854),(444,136905708314840),(446,999917878962077846),(448,74357424381469331744276614),(460,6376087612),(461,468429890140667909),(466,20937612838342158098752097202355773458),(467,69825498669088),(473,572019281996062817),(474,7896026165962896482324),(475,4685981958661636546625),(478,1783495277937262624),(481,14967038078),(486,968378385771675814),(487,77379554463065167384600736),(488,609136020865042665324292497545),(497,4685981958110806810679),(498,8523710517),(505,30225543850852327656562692),(506,100617327681673),(508,1148554810620567745),(509,9445818456959444811921),(510,572024226576769071),(511,279802256386195085714495152132),(513,218259904036963),(519,16712114228),(522,1062977070777794724),(524,59377654865940),(528,4685936913316762279961),(530,468430992672546863),(532,16443547700),(533,1148554809278390455),(534,118210453495860),(536,9187586561774139416628),(540,140204444623077),(547,6174449689),(551,69827109462117),(558,124807187562548),(571,67076987822125),(572,33853944789819433645621292),(575,69822679785517),(582,34156250045217882449068076),(588,391851654649405462),(590,140750440792080),(592,140203907670241),(606,84122639843380),(609,7969961801733610037300),(610,1148554809747972148),(613,633898146602546530435076145214),(614,77077913376038258994585776),(631,999917878962077875),(640,125906699345972),(643,132506252222516),(653,1112516666678607924),(654,572019282062991408),(655,1121528813736173783),(659,1121520016703365172),(660,4362469401),(661,118210453495986),(666,69822545502228),(667,9039940546092263465166),(677,572013232131596341),(683,9187586566722411831348),(685,2039910),(704,213856219611140),(705,869298094457880736),(706,1769943792292634630),(708,16711606296),(709,983142),(710,222652312633348),(712,73753035317191151377662044),(713,1463717709329129476),(714,4685905389770248912958),(719,4685909874124798500884),(721,3252519),(723,216057927548972),(725,217707194990636),(726,216060075294796),(727,222105241501740),(728,1144046255203950624),(732,2361467000100808409132),(735,3252549),(736,3318085),(738,220458121805900),(739,222657145061452),(740,217709342736460),(741,3318111),(744,574473998380472134501881274390),(745,1098968479300739124),(747,1044962122311188663),(750,33853944789827131569438764),(753,32989040254996),(757,62129185497105),(811,104465886920857),(817,56631157776466),(818,8523595838),(823,391843406298685460),(825,7584096281),(826,3557064729),(827,1823975442948964358),(829,34088551882774),(833,10268893316),(837,7969682573058013659200),(843,8523726942),(845,1153061705292841113),(846,8523726910),(849,30240126828564),(850,3320765255823988736044),(851,1153058410180911319),(855,28413077566733106960080900),(856,75264524615086170844102863),(858,572019281996005438),(865,69823350890528),(866,88520954478656),(868,616562149832808971448243331276),(869,1148554810553467073),(870,9445881507353825247385),(872,1085491218207924384),(873,1085491219885859022),(874,4058752127208035762198),(877,8523579452),(881,69825162911797),(883,132506252427473),(887,67077457584181),(888,32989040255012),(889,77379554359433991134437477),(890,1035927977974374454),(894,8523710556),(900,9445854497302007029976),(901,136905372664001),(904,9445854489604888641688),(908,8523620405),(914,62129185759292),(917,69826572492892),(922,59377990410260),(923,486445941139210300),(924,1121530462735098049),(928,391858252256043033),(929,218254735982601),(930,2109620689871750406034878000857092),(936,29139205824517),(937,3557179417),(938,3691421721),(940,609121813218970453612662358036),(941,572010485164728352),(942,1040437078246555702),(949,38387490413869084560539692),(950,6752080354657738432599),(952,7969961814378463568008),(953,572019281996062758),(957,67077793423420),(965,56631157776406),(966,1148524020133937318),(969,56630687973398),(972,508963937061052424),(973,15301812329),(978,72544035543912610829885504),(980,77380661425339424065429681),(981,468430990793498671),(982,140202833797313),(984,1153045212618424492),(988,1787959290313760772),(990,222652782518278),(991,3431445720263561363460),(992,572019281996062790),(993,4169450606599095320655),(994,10134659209),(995,69826572492860),(1000,69827176046639),(1002,468430992672809039),(1006,69823350923296),(1008,69826370822199),(1010,12684615772),(1012,6510329888),(1013,1824027674583752780),(1018,122602056712224),(1020,69826572509246),(1023,9408961008055680303320),(1032,62128917299292),(1035,572019281996062768),(1036,508962289404616757),(1038,7969961814377993674887),(1040,74357424381469327717720198),(1042,118757524643975),(1048,8523579457),(1060,3691421716),(1065,436884902144024601),(1068,572019281995767863),(1076,4362584089),(1078,35738154827793),(1084,35737685082148),(1096,972861642218995745),(1097,824246703007891592),(1098,12953534641),(1099,1040435979809603750),(1104,50581092057133),(1107,1148555360443572417),(1109,1148554810553540761),(1110,4362584096),(1115,140204444647665),(1117,1148554810553540823),(1118,9445746381771072995481),(1119,1148554810553598177),(1120,572019281996030039),(1135,56630687506451),(1138,495453140528414807),(1146,794641),(1156,544991085618315332),(1163,130857387729079),(1165,136904567357623),(1166,6510329921),(1174,391847256133115929),(1178,972865490711109768),(1179,136905372737689),(1184,10268852361),(1185,7896134314484615553175),(1195,468430991934283783),(1199,8523710524),(1200,38387564205356126589870105),(1201,572019281996062807),(1205,3689691126247949647876),(1206,69825901322327),(1207,7248535643),(1208,7248240693),(1210,508967238012370989),(1211,3763397025106856566790),(1212,549501284328996941),(1213,103915861745684),(1214,1819524072808636460),(1216,5192928275054083547768540738609174),(1222,105014568083509),(1223,508963938873499696),(1231,1819489987813892140),(1232,237713202851774116047855476780),(1233,391858251249393671),(1240,47834259185671),(1245,131398552559703),(1249,869294794445946934),(1252,1035911484024823841),(1255,628947897750361596845895303334),(1261,1121528813937500376),(1271,35737819324436),(1275,8560325178182092259462),(1276,140754200477925),(1278,72846340961463739788607638),(1282,13691822215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722804,get4 s2722804 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722804 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x2fc317829f0c61 0xda023c0470c26 0x154449403787a6 0x1cd42f880750236) (w 0xd4319846f0bd6 0x11c051861f006e 0xde00781530c6e 0xdc2ff850d0661)) (q (w 0x1d4a051c00f02a6 0x187c3c680a983b6 0x54c01b85ff0146 0x7940074037801e) (w 0x268c4bb40a3808e 0x1dec04c897109a6 0x266127846f024a 0x3ac074817b07e5))) (q (q (w 0x18dc4f7801107fe 0x21e4317824f0136 0x93c04d809903ba 0x4631786370836) (w 0x229c34d87a904f5 0x15bc28683db0512 0x28c008861f0d8a 0x184c02383e7001e)) (q (w 0x1d542ff4011806e 0x128401b86130022 0x73a008c00f008e 0x11e31880378532) (w 0x187c01c86730bfd 0x18c431b8011008e 0x26e008809e8133 0xc61c4804f0061)))) (q (q (q (w 0xaec2d587b90485 0x1cdc13580910372 0x1ac43480ff0a52 0x17fc23782450532) (w 0x11542f585f10062 0x184c00f86330c6e 0x4404c83d30136 0x1f0c1b5401f801e)) (q (w 0x2f42e482c5065e 0x14bc15b82bb1362 0x11bc3bd873709a6 0x106c035807b0c66) (w 0x18bc14c8011001e 0x115404d8613003e 0x1eb404c401f8c6e 0x83a018c01f0c3e))) (q (q (w 0x3f4018862f012a 0x15bc2ff80f30be2 0x184c00f861f0072 0x7e00880990136) (w 0x7c22f804900d9 0x70c0964031801e 0x54c44b828d0526 0x11a024c45f03ce)) (q (w 0x11e007801f0942 0xcac31887f50031 0x18c266827d01f6 0xe40e9856d0bfe) (w 0x18bc22f80470c3e 0x7c02486130062 0x17ea008c00f0022 0x14fa00cc6110072))))) (q (q (q (q (w 0x8b430b401f82fe 0x1d0c17140318bf6 0x1260468676808f 0x44031c7190c75) (w 0x2363dc824080db 0x1b4a04cc2a3116d 0x6dc0b1409b8416 0x5841e983f7063e)) (q (w 0x27e1c380170ace 0x18ca051c9350015 0x184c05a8379038e 0x18dc04f863b0d86) (w 0x17fc1c380ff00ca 0x196284858b0c62 0x27c1fb86b10135 0x26e1c3856707a6))) (q (q (w 0x1961d783a300c9 0x18ea04fc9370c6d 0x162c00e861310b2 0x194318809b013e) (w 0x19631c83af0746 0x14da04dc0150579 0x5c19c83f70636 0x1a9c1ea84e5070e)) (q (w 0xe8c14586390aea 0x462032c0650c3e 0x2844a0409f870e 0x16aa050c0db01aa) (w 0x47a05ec24704b2 0xe1c08a40bf8aee 0x119c38440c58c72 0x112c2288650819b)))) (q (q (q (w 0x36e40c85fc81ab 0x3a6312872b0c59 0x3a437188190ca9 0x3ce371862881d3) (w 0x193c39583790c91 0xca407686c8822b 0x15d4105836103e2 0xde4272863b0e56)) (q (w 0x1ca076c5090e72 0xde40744073849e 0x194284811501da 0x18dc31c80d3018a) (w 0x10ac158861e81db 0x18c42b381870e72 0x36c3024115802e 0x159c0c380cd0e72))) (q (q (w 0x142400b81150c06 0x18e403280ed0c6e 0x2242062c0d3018a 0x25041c583f1014e) (w 0x184a066c33b010a 0x33431b401d803a 0x188c40c8648819b 0x18403280cd0c9a)) (q (w 0x33606286390266 0x18407480f30cbd 0x4a445540d38266 0x33406983d30ace) (w 0x18e41c5801700ca 0x65c38540c5818a 0x4dc4ed8622819b 0x11a41b08063019a)))))) (q (q (q (q (q (w 0x7fa031c639018a 0x33630f846907f2 0x18a069c1870ffd 0x18e0628639019a) (w 0x196031806500e5 0x1e42c6899f10a5 0x42c048875113de 0x1cc0bc830a80e7)) (q (w 0x1942b280990c26 0x18e31c80c500c6 0x159400b838701a5 0x19403184690c62) (w 0x18e2ff8639018a 0x29c1c0808901ad 0x11a44a0852509ca 0x5c042838b0a12))) (q (q (w 0x18e31c80c500c6 0x19d40f0809b008d 0xec42e485bf0ea6 0x178c0f78274808f) (w 0xd9433286af0102 0x30a032c5c50b76 0xd942dc407386d2 0x27f203cc3c50cca)) (q (w 0x10c2c6408582a6 0x88c1fa812e8087 0x22628a845f02a6 0x2407b81cb051d) (w 0x1052004c10d00b2 0x4c423e815b140a 0x1b4202cc465042a 0xbfc0844091823a)))) (q (q (q (w 0x26e38c86468133 0x1fa2061c44b12c1 0x18c04d80c58782 0x272069c5b1019b) (w 0x19cc32f40db8896 0x1832066c0cd0c1a 0x4044e486091182 0x5c031809b019a)) (q (w 0x18b204dc6310c72 0x41c06940cd8f4a 0x1843178631019a 0x18e400b80630136) (w 0x336031862e8137 0xa2440883b900b9 0x187a069c5fd075e 0x41c06980e980c2))) (q (q (w 0x26c07a80fb0202 0x26e31886370c72 0x6b2069c0e90bfd 0x1d5430940e99386) (w 0x3ce4fc803281db 0x18e428580630aea 0x3de2b389f881eb 0x3d607680f50c3d)) (q (w 0x1842ff41078136 0x41e08386390213 0xb1c24482110ff1 0x41e083861e8217) (w 0x18631480610c11 0x1fc12680630769 0x1fc3378612821b 0x436083810d01fe))))) (q (q (q (q (w 0x27401980f70c75 0x142c031855b0896 0x43431b80cd0c72 0x216430940f78136) (w 0x1441938350821b 0x5841ed86cd05d6 0x18ec088838d0ace 0x18e42ad810d0bfe)) (q (w 0x14607b81070136 0x3dc02885890c71 0x246c01940518c6e 0x3de309809b8722) (w 0x119c45f80db0c75 0x41e00e85fe81b7 0x2e403181eb0c3d 0x2cc07a863900a2))) (q (q (w 0x2ce30980cd012a 0x18c059850b01e5 0x18c07b40cd8c72 0x14406685710172) (w 0x2ce31c80b3041a 0x18e2066c19f084d 0x41a079c0b301a6 0x162c079863b0292)) (q (w 0x18e403180b30c5e 0x3d64c0849881e7 0x18c31789bb0ab1 0x141445b84e10aca) (w 0x2472031c0510c72 0x18cc03180f78772 0x3cc069855b0872 0x18e31c80510166)))) (q (q (q (w 0x18c4079c9370bfd 0x2cc028863900c6 0x18e080859e80a3 0x18c4059c06d00a1) (w 0x1fc12d8004820f 0x1f444c781f2800b 0x165403785b90d2e 0x111c0f784710752)) (q (w 0x1154296807f07ca 0x14429680ef0eaa 0x1407f810707ce 0x4402840058c76) (w 0x1ca002c00500df 0x172403280470e86 0x1f1c0fc847103c2 0xc6422a86db12be))) (q (q (w 0x14d403c825b00a2 0x19c0f7865b008f 0xaac0f6889480cb 0x11a039c281043e) (w 0x25ec10f404783de 0x54c08b828100e6 0x11c30e862d0a2a 0xd62023c06700ca)) (q (w 0x11e023873508de 0x1364077848d11c9 0x111c1d883a909aa 0x14422a81ef0ea6) (w 0x160028107008e 0x12023c59305e5 0x8c42f6400580fe 0x19e11885f480cb))))))) (q (q (q (q (q (q (w 0x1602880110009 0x18da023c0bb008d 0x33c34e4005800a 0x1a72039c5b90cca) (w 0x14d43b586a50f56 0x11340d8896d0572 0x2ee02881ef058e 0xd9c17140cf80fe)) (q (w 0x4c00684dd04f2 0x77401284030002 0x178c05e85a30d46 0x1600285fe801b) (w 0xc2012c0110c39 0xcac48440318eaa 0x11e4267840b0586 0x5e40e688790bae))) (q (q (w 0xf3404281db09f2 0x99423682fd016a 0x9bc13486ef0db6 0x15f4311824f02b2) (w 0x18f422f8153016e 0x146401887190c96 0x14b42a280050962 0x2fc033408580a2)) (q (w 0x18bc30f81d3016e 0x49c0768085000a 0x14d40f78072810b 0x1b6c1d183fa80e7) (w 0xd941dc825b00ca 0x18442bb807f00e6 0x1425880310eaa 0x1d7422f82868063)))) (q (q (q (w 0x19610686270c46 0x192c0a980a9112d 0x1ca05bc28104a2 0x83425880b700fe) (w 0xc4002808500ca 0x54c0c6816680cb 0x74c05f806708be 0xe6c3a240678aee)) (q (w 0x17741a1803b08a6 0x4841d881d5040a 0x1b6c4af85ef03c2 0x96c11887530cea) (w 0x8340f780790962 0xd941e380510a6a 0x189c1f3820d00e6 0x19403f84b100ce))) (q (q (w 0x49c00280850062 0x196008862c8063 0xc4033c06f0c75 0x1be008863a8063) (w 0x18f430b80a90a55 0x132a039c755045a 0xe5c4b7846d0dce 0x19942e584930792)) (q (w 0x14b42dc85af0d3a 0x13643a9407987ce 0x1e424a869d084a 0x113429a81ef0aee) (w 0x1fc3aa81d300a2 0x187c018800500e6 0x193c05f826080e7 0x74c3aa8025045a))))) (q (q (q (q (w 0x1cc028801100ca 0xbca012c127000a 0x16742c085c10082 0x8c0a340418b2e) (w 0x136c47284270f26 0x113409581fb09b2 0x672011c051058e 0x1a8c2f183010302)) (q (w 0x1ce0f788df012a 0x13644728147084d 0x540fe81fb04b2 0x1134000804505c6) (w 0x602881ef058e 0x8c12c81830831 0x1cc0d380010082 0x237c22682c703de))) (q (q (w 0x606784b100a2 0x1eac1ab87d50749 0x9243a0878b0daa 0xb1c2268095125a) (w 0xe9200ac05111be 0x135c1ab8315019a 0x11343c587930daa 0x8e02888df058e)) (q (w 0x24c02385850521 0x404080150046 0x113416384b1019e 0xc4002802500a2) (w 0x1fac19685c68003 0x17fa002c335074e 0x6cc12540018002 0x25b416382b90362)))) (q (q (q (w 0x198a00ac051089a 0x134c3df88e5062a 0xbc091818f09a2 0x255c37880971142) (w 0x14422682c703ba 0x25f4075402384b2 0x25b436d80bb0b8e 0x113416381b10572)) (q (w 0x2ea012c24f00a2 0xdbc017403181ca 0x8e16381dd0046 0x860608021018d) (w 0xbe31980f10c25 0x31c010808f0085 0x11bc1f240218182 0x10e4a180888083))) (q (q (w 0x222022c1e50001 0x54c32b4047814a 0x12a44a180c880e7 0x54c48b80f1139e) (w 0x11431740798a2a 0x184a022c1070c6a 0x11e0008637008e 0x63445e898d02cd)) (q (w 0x152c30f81d30aee 0x18c4023863708be 0x10431940478002 0x106028806f008e) (w 0xd4202845b00f1 0xc8c0218000806b 0x184c0178035122e 0x18ea017c4090002)))))) (q (q (q (q (q (w 0x10401780110a96 0xd6022836100a2 0x1ec404c805302dd 0x10e0e98577031a) (w 0x1e6401f801312d5 0xec02a82e70be2 0x4431d852d0002 0x19ea009c05108aa)) (q (w 0x4c068808b0ba2 0x115400682df00ea 0x168400180430c6e 0x14b423f83fd03be) (w 0xbc01a86c50c3e 0x102422d80110c76 0x431883610082 0xe31a8051008a))) (q (q (w 0x36028841b00da 0x612009c0230029 0x564af80250062 0x37c2d0896d0b59) (w 0x1a5c16384930572 0xf0414f861b0dea 0x12011c00d00a2 0x4c3094005820a)) (q (w 0x3c31d80230006 0x18d2007c051001a 0x3c028800d0eda 0x93c00a401380ce) (w 0x19c00980030c3e 0x5600686348007 0x113404e80910c6d 0x540018067001e)))) (q (q (q (w 0x14400080130c62 0x39c30940038c5e 0x144008863b0c3e 0x212403a80a0801f) (w 0x4e000810f0006 0x4c00ac3890c61 0x3c05980030002 0xf444a0400f8c26)) (q (w 0x3c0568517001a 0x1d62009c0030002 0x1dc406b80fb00ea 0x400780ad0a2e) (w 0x20844a040238006 0x188c1268023103a 0x3c0568517001a 0x9605980030002))) (q (q (w 0x4c345824d0045 0x400780ad004a 0x2cc00a80b30006 0x97a00ac0030002) (w 0x5400180010532 0x250411380b08047 0x340598023103a 0x360018001001e)) (q (w 0x408e80130ee1 0x3400a800f0006 0x41c48106801b 0xbd2000c003001a) (w 0x1f844ba85af000a 0xe19d8489046e 0x11b4002c45d0825 0x4283400d847e))))) (q (q (q (q (w 0x7240f48176801f 0x8fc15582030382 0x6f428e89a10732 0x1242da80fb01fa) (w 0x8a423985af0b4e 0x25e4139827104ca 0x4e00084550a5a 0xa200ac26510d1)) (q (w 0x5440b3816b034a 0x2c02989f68047 0xa60088638804b 0xbe1d788310c75) (w 0x9742f740298052 0x174c01288f5009a 0x146c04184290072 0xc60008465026a))) (q (q (w 0x59c11f802b03e9 0x17f40e986db02de 0x4d42148031075e 0x1832015c00108ca) (w 0xc600080650072 0x1882015c0110056 0xd600086010072 0x115403d80030c4d)) (q (w 0xe400c80010c52 0xac00880310002 0xc303403b8052 0xc400c805f00f6) (w 0xa401586090022 0x18aa001c0010076 0xa4001860b0072 0x64400240038002)))) (q (q (q (w 0x4d40b784290312 0xe430f40058002 0xdb431d40198002 0xc30980298022) (w 0x1b6c00686fc8007 0x10a409a8465075e 0x3600080110c76 0x15e424e83af0681)) (q (w 0x431b801107ce 0xe00680030c3e 0x4214845d0b21 0xe0018638801b) (w 0x8cc31780cb01a5 0xc000843908c6 0x4d43f2800c8057 0xebc00184630a5a))) (q (q (w 0x10e4306400d8002 0x36001802b001a 0x68c0ec80f70011 0x1a0c0b7800502d6) (w 0x1c026857f000b 0x174c28d80250a42 0xf9c214813508ce 0x5c30480610532)) (q (w 0x26000800d0006 0x421488b7005d 0x15cc2848710801b 0x118c30f80010aae) (w 0x341f380030172 0x2631b80030012 0x162c46081330c5d 0x134002400d8a32)))))))) (q (q (q (q (q (q (w 0x119c2e98025000e 0x5c1f38429026a 0x2406982990962 0x18ec00080030bfe) (w 0xc00485ff001a 0xc33980088007 0x75443685f08007 0x134035816f036a)) (q (w 0x4d423285d3004a 0xe430f841b0852 0x17fa002c0010bfe 0xa9c2f84007861a) (w 0x4d4035829d0206 0x42ff80390c3e 0x14136863508ae 0x187c003863900de))) (q (q (w 0x17fc31b86310072 0x892002c0010006 0x420740078002 0x3600084288013) (w 0x10c2012c00103cd 0x4157402b8002 0xc60008238805f 0x131201dc0010985)) (q (w 0x41af403f8002 0x10e000851a8083 0x1a2022c0010a4d 0x42ab40478002) (w 0x13600084bc8093 0x16a028c0010859 0x402740538002 0x16e0008156809f)))) (q (q (q (w 0xe202fc0010269 0x402540398002 0x18600085d28097 0x8f2032c0010a01) (w 0x409d40678002 0x1b6000815480d3 0x1ea03cc001010d 0x4041407b8002)) (q (w 0x15c402189f88003 0x206001863080ff 0x632c85130001 0x162041c36d0009) (w 0x73404c82ff0036 0x17c1858069052e 0x19842b583d308ca 0x147c20d808300de))) (q (q (w 0xa4000401b8102 0x20428f80050036 0x44057863a8003 0x1fa000c001000a) (w 0x18e4002c46500be 0x187a000c0810002 0x2040008011801e 0x2a000c6130c6e)) (q (w 0xdf427780ab00f2 0xee426884230586 0x6e24486b50a9a 0xd5408883cf0059) (w 0x151401c83890af6 0x425885190102 0x4fc00d40298bfe 0x184315865904da))))) (q (q (q (q (w 0x3401c83890266 0x4014860b00be 0x12c403d8081013e 0x2164000401b8002) (w 0x187c0a280128053 0x1a5c02f8003001a 0xa400087f90912 0x6c00084b1046a)) (q (w 0x27c31c40138c6a 0x12c403d80130102 0x11431c40138002 0x4e4322401b8c3e) (w 0x37403d86348053 0x4c31780010962 0x18ac1f18658805b 0xb4305803900f6))) (q (q (w 0x4c00084b10c5e 0xb400980ae805b 0x21642fe402d8c72 0x216409b40458c0e) (w 0x162a02cc5190052 0x15d402280590186 0x10c4fc83790056 0xb400b851908ce)) (q (w 0x204000800300be 0x1bc31c40018026 0x18ea009c0010007 0x4c2338081117e) (w 0x172000c001001a 0x4e1ed8289022e 0x8a000c0010c25 0x18dc2ff804d08ca)))) (q (q (q (w 0x4033806500be 0x30404582a48047 0x1d4032823f004a 0x96000804b00ce) (w 0x2a015c0010a2e 0x17c006804100c2 0x403685ff0002 0x6c43ee801e8017)) (q (w 0x1b6c15083b10752 0x12c204806f0a5a 0x402386350c5e 0x18c4062863a803f) (w 0x7c31c80050872 0x8fc31b802b0c5e 0x8c000804b00ca 0xbc0a58166800b))) (q (q (w 0x18dc30f846503a6 0x14000806500be 0x145c012800a800b 0x1d6c001400b8002) (w 0x26a00fc6310c5e 0x18c41d7801f003a 0x4005804b041a 0xc22483b6803b)) (q (w 0x18d4005862f0c72 0x36c0028001008e 0x3431a862f003a 0x2c0028001008e) (w 0x5943e2805a800b 0x187c01781c10296 0x4033806500be 0x2341de4001800a)))))) (q (q (q (q (q (w 0x1dc031833500fa 0xe42ff400580c6 0x1608080048017 0x98c00580510c26) (w 0x1431e400b8c62 0x98c14c800b006a 0x8fc0898582800b 0x74c47a86db0be6)) (q (w 0x18fc22783af0c86 0x18f400286150002 0x1631c800b04c6 0x18c2005c0010c65) (w 0x11a4024400d80e2 0x42200ec5090c6e 0x14006801d0ce6 0x14c19e401d8c62))) (q (q (w 0x190c2b983af0202 0x18f40068299006a 0x18f41d9801d000a 0x146400e80290c7e) (w 0x18c40708001000a 0xec02b80d8800b 0x141c48111014e 0xdb4006c5ff0c5e)) (q (w 0x2d400a8006803b 0x3400e86130a2e 0x1c0088004800f 0x662006c6370c5e) (w 0xa6c08180e303c6 0x1ac12988ad0db6 0x5614c826d0a5a 0xea403981730c69)))) (q (q (q (w 0x11dc36d82650762 0x14b403588ad0fba 0x2c00a86130096 0x17f200ac5ff0532) (w 0x1400a8019001e 0x54000879a802b 0x24c01e40158c72 0x25f40cc80210f7a)) (q (w 0x21a407f852904d2 0x2c006852d08ee 0x4600a80050022 0x1200ac26d0841) (w 0x162a00cc01101e6 0x14640068613002a 0x642b884690062 0x3c30f80050022))) (q (q (w 0x1942006c637000a 0x4006861910b2 0xa6407c895e801f 0x1c31f800d08de) (w 0x113c00640078002 0x1c00d800b8016 0x113c31f4011800a 0x56000800d0022)) (q (w 0x3431f85750de5 0x188400a86450052 0x40088005000e 0x1c4b1800c800f) (w 0x2e00586388023 0x15402788250145 0x17d4303838d0222 0x9b400882550356))))) (q (q (q (q (w 0x5600b800d000a 0x9bc13481b9004d 0x1f043fc88170ee6 0x5c00780150c36) (w 0x1942007c00d0016 0x1c00b800d0186 0x4431a40158002 0x186a008c017002a)) (q (w 0x34008861912c6 0x2c00b800f000e 0x42c006400f8002 0x400680d5000e) (w 0x3a2008c0170c6a 0x184430c861b0aea 0xf9c00580170022 0x4007800d000a))) (q (q (w 0x1c00583610066 0xe00180058002 0x1c92003c0050c75 0x18dc318863300d6) (w 0x1c45588b70532 0x17fc00080030012 0xb1c1ed80f48017 0x159c45d862f012a)) (q (w 0x18cc22180370c62 0x22dc31a86370c26 0xc0048017000e 0xca005c0010016) (w 0xc00386310856 0x187c00080370016 0x1c45b86368017 0xc42006c0030012)))) (q (q (w 0xfc22085690786 0x18cc23780030016 0xe4419d8001000a 0x1b2c01c800d0c62) (w 0x2c0018009000e 0x400980068003 0xb0006 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h36 h42 h44 h58 h59 h62 h64 h78 h79 h92 h100 h106 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u14 := (R (R (R Z3950 u42 42) u78 78) u106 106)
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u84 := (R (R (R Z4023 u20 20) u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2722804 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1335 u92 92),(R u57 Z2490 57),Z3930⟩,⟨Z473,(R u79 Z1585 79),(R (R Z2801 u117 117) u126 126),Z473⟩,⟨(R u14 Z790 14),(R u101 Z1933 101),(R u121 Z2976 121),(R u14 Z790 14)⟩,⟨(R u21 Z1081 21),Z2220,Z3317,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1390 u92 92),Z2613,Z4069⟩,⟨Z542,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2840,Z542⟩,⟨Z883,(R u101 Z1995 101),(R Z3100 u92 92),Z883⟩,⟨(R u21 Z1144 21),(R u101 Z2322 101),Z3500,(R u21 Z1144 21)⟩⟩,⟨⟨(R u36 Z150 36),Z1501,Z2647,Z4126⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z1762 u97 97) u100 100) u106 106),Z2887,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z936,Z2031,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z936⟩,⟨(R u84 Z1213 84),Z2388,Z3639,(R u84 Z1213 84)⟩⟩,⟨⟨Z400,Z1537,(R u84 Z2682 84),Z4166⟩,⟨(R u14 Z674 14),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u121 Z2931 121),(R u14 Z674 14)⟩,⟨(R u84 Z1027 84),Z2170,Z3262,(R u84 Z1027 84)⟩,⟨(R u57 Z1245 57),(R u79 Z2427 79),Z3821,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1339,Z2541,Z3936⟩,⟨(R (R Z510 u78 78) u106 106),(R u79 Z1589 79),Z2811,(R (R Z510 u78 78) u106 106)⟩,⟨Z794,Z1957,(R u121 Z3028 121),Z794⟩,⟨(R u85 Z1104 85),Z2256,Z3322,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1449 21),(R (R Z2619 u59 59) u179 179),Z4075⟩,⟨Z546,Z1648,Z2851,Z546⟩,⟨(R (R Z904 u17 17) u20 20),(R u101 Z2000 101),(R Z3104 u92 92),(R (R Z904 u17 17) u20 20)⟩,⟨(R u85 Z1166 85),(R u62 (R u14 Z2339 14) 62),Z3519,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z162 u20 20),(R u62 (R u14 Z1510 14) 62),Z2652,Z4133⟩,⟨Z593,(R u36 Z1774 36),Z2907,Z593⟩,⟨(R (R Z959 u17 17) u20 20),Z2051,Z3231,(R (R Z959 u17 17) u20 20)⟩,⟨(R u84 Z1219 84),(R Z2404 u15 15),Z3665,(R u84 Z1219 84)⟩⟩,⟨⟨(R u65 Z434 65),Z1557,(R u84 Z2691 84),(R u65 Z434 65)⟩,⟨(R u14 Z687 14),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2935 121),(R u14 Z687 14)⟩,⟨(R u84 Z1038 84),Z2188,Z3297,(R u84 Z1038 84)⟩,⟨(R u121 Z1268 121),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3866,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1358,(R (R Z2565 u58 58) u178 178),Z4050⟩,⟨Z520,(R u79 Z1596 79),Z2815,Z520⟩,⟨(R u79 Z810 79),(R u37 Z1969 37),(R u121 Z3038 121),(R u79 Z810 79)⟩,⟨(R u85 Z1109 85),(R (R Z2271 u100 100) u106 106),Z3328,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1482 85),Z2636,(R (R Z4115 u42 42) u106 106)⟩,⟨Z554,Z1656,Z2859,Z554⟩,⟨(R u84 Z922 84),Z2019,(R u62 (R u57 Z3112 57) 62),(R u84 Z922 84)⟩,⟨(R u85 Z1171 85),(R u62 (R u14 Z2349 14) 62),Z3525,(R u85 Z1171 85)⟩⟩,⟨⟨(R u84 Z179 84),(R u14 Z1514 14),(R u36 Z2659 36),Z4141⟩,⟨(R Z612 u92 92),Z1808,(R u57 Z2923 57),(R Z612 u92 92)⟩,⟨(R u84 Z970 84),(R Z2060 u100 100),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u84 Z970 84)⟩,⟨Z1223,Z2413,Z3689,Z1223⟩⟩,⟨⟨(R u65 Z450 65),Z1566,(R u62 Z2767 62),(R u65 Z450 65)⟩,⟨(R u79 Z772 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2939 121),(R u79 Z772 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3307,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u121 Z1280 121),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z3907 u42 42) u106 106),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2593,Z4057⟩,⟨Z532,Z1606,(R Z2830 u53 53),Z532⟩,⟨Z820,(R Z1983 u167 167),Z3052,Z820⟩,⟨(R u21 Z1131 21),(R u37 Z2278 37),Z3489,(R u21 Z1131 21)⟩⟩,⟨⟨Z139,(R u85 Z1490 85),Z2643,(R (R Z4121 u42 42) u106 106)⟩,⟨Z565,(R u36 Z1725 36),(R (R Z2880 u64 64) u184 184),Z565⟩,⟨Z926,Z2025,(R u121 Z3144 121),Z926⟩,⟨Z1197,Z2382,Z3608,Z1197⟩⟩,⟨⟨(R u79 Z331 79),(R u62 Z1518 62),Z2675,Z4151⟩,⟨(R Z616 u92 92),(R (R Z1813 u97 97) u100 100),(R u57 Z2927 57),(R Z616 u92 92)⟩,⟨Z982,(R u57 Z2080 57),Z3258,Z982⟩,⟨Z1232,(R u79 Z2417 79),Z3769,Z1232⟩⟩,⟨⟨Z462,Z1580,(R Z2776 u53 53),Z462⟩,⟨(R u79 Z776 79),(R u37 Z1910 37),(R u121 Z2943 121),(R u79 Z776 79)⟩,⟨Z1076,Z2214,(R Z3311 u126 126),Z1076⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2484,Z3917,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1336 u92 92),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3931⟩,⟨(R u14 Z476 14),Z1586,(R (R Z2803 u117 117) u126 126),(R u14 Z476 14)⟩,⟨(R u14 Z791 14),(R u101 Z1934 101),(R u121 Z2981 121),(R u14 Z791 14)⟩,⟨(R u21 Z1083 21),Z2221,Z3318,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1391 u92 92),(R (R Z2615 u59 59) u179 179),Z4070⟩,⟨(R u79 Z543 79),Z1636,Z2841,(R u79 Z543 79)⟩,⟨Z900,(R u101 Z1996 101),(R Z3101 u92 92),Z900⟩,⟨(R u85 Z1156 85),Z2329,Z3501,(R u85 Z1156 85)⟩⟩,⟨⟨Z152,(R u14 Z1503 14),Z2648,Z4129⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1765,Z2894,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z954,Z2035,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z954⟩,⟨(R u84 Z1215 84),Z2390,Z3641,(R u84 Z1215 84)⟩⟩,⟨⟨Z404,(R (R Z1550 u78 78) u126 126),Z2684,Z404⟩,⟨(R u14 Z675 14),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u121 Z2932 121),(R u14 Z675 14)⟩,⟨(R u84 Z1028 84),Z2181,Z3263,(R u84 Z1028 84)⟩,⟨(R u57 Z1248 57),(R u79 Z2428 79),Z3823,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1340 u92 92),Z2560,Z3937⟩,⟨Z512,(R u79 Z1591 79),Z2812,Z512⟩,⟨Z796,(R u37 Z1959 37),(R u121 Z3029 121),Z796⟩,⟨(R u85 Z1106 85),Z2259,Z3323,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1452 21),Z2626,Z4076⟩,⟨Z547,(R Z1653 u92 92),Z2852,Z547⟩,⟨(R (R Z906 u17 17) u20 20),Z2011,Z3105,(R (R Z906 u17 17) u20 20)⟩,⟨(R u85 Z1167 85),(R u62 Z2343 62),Z3521,(R u85 Z1167 85)⟩⟩,⟨⟨Z172,Z1511,(R u36 Z2653 36),Z4134⟩,⟨Z598,(R u36 Z1775 36),Z2909,Z598⟩,⟨(R u84 Z967 84),Z2052,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u84 Z967 84)⟩,⟨(R u84 Z1220 84),(R Z2406 u15 15),Z3666,(R u84 Z1220 84)⟩⟩,⟨⟨(R u65 Z441 65),Z1558,(R Z2694 u100 100),(R u65 Z441 65)⟩,⟨(R u14 Z690 14),(R u101 Z1889 101),(R u121 Z2936 121),(R u14 Z690 14)⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3298,(R (R u84 Z1039 84) u92 92)⟩,⟨(R u121 Z1271 121),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3868,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2589,(R (R Z4054 u42 42) u106 106)⟩,⟨Z521,Z1597,Z2823,Z521⟩,⟨(R u79 Z811 79),(R u37 Z1971 37),(R u121 Z3039 121),(R u79 Z811 79)⟩,⟨(R u85 Z1111 85),(R (R Z2273 u100 100) u106 106),Z3352,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1484 85),Z2639,(R (R Z4116 u42 42) u106 106)⟩,⟨(R u79 Z555 79),(R Z1657 u92 92),Z2862,(R u79 Z555 79)⟩,⟨(R u84 Z923 84),Z2020,(R u57 Z3117 57),(R u84 Z923 84)⟩,⟨Z1180,(R (R (R Z2378 u78 78) u106 106) u126 126),Z3545,Z1180⟩⟩,⟨⟨(R u84 Z181 84),(R u62 Z1515 62),(R u36 Z2661 36),Z4145⟩,⟨Z613,Z1809,(R u57 Z2924 57),Z613⟩,⟨(R u84 Z971 84),(R Z2062 u100 100),Z3239,(R u84 Z971 84)⟩,⟨(R u84 Z1226 84),Z2414,Z3752,(R u84 Z1226 84)⟩⟩,⟨⟨Z455,Z1571,(R u62 Z2768 62),Z455⟩,⟨(R u79 Z773 79),(R u37 Z1906 37),(R u121 Z2940 121),(R u79 Z773 79)⟩,⟨(R u85 Z1060 85),Z2198,Z3308,(R u85 Z1060 85)⟩,⟨(R Z1282 u81 81),Z2468,Z3908,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1378,Z2594,Z4058⟩,⟨(R Z538 u15 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2837,(R Z538 u15 15)⟩,⟨Z821,(R u101 Z1985 101),Z3090,Z821⟩,⟨(R u21 Z1133 21),(R Z2299 u173 173),Z3491,(R u21 Z1133 21)⟩⟩,⟨⟨Z141,(R u85 Z1493 85),Z2644,(R (R Z4123 u42 42) u106 106)⟩,⟨Z567,(R u36 Z1728 36),(R (R Z2881 u64 64) u184 184),Z567⟩,⟨Z927,(R u36 Z2028 36),(R (R Z3155 u117 117) u126 126),Z927⟩,⟨Z1202,Z2383,Z3610,Z1202⟩⟩,⟨⟨(R u79 Z334 79),(R u62 (R u14 Z1519 14) 62),(R u84 Z2677 84),Z4153⟩,⟨(R Z617 u92 92),(R (R Z1814 u97 97) u100 100),(R u57 Z2928 57),(R Z617 u92 92)⟩,⟨(R Z988 u81 81),(R u121 Z2102 121),Z3259,(R Z988 u81 81)⟩,⟨Z1235,(R u79 Z2418 79),Z3810,Z1235⟩⟩,⟨⟨(R u14 Z465 14),(R u79 Z1582 79),Z2791,(R u14 Z465 14)⟩,⟨Z777,(R u37 Z1911 37),(R u121 Z2944 121),Z777⟩,⟨(R u21 Z1077 21),Z2217,(R Z3312 u126 126),(R u21 Z1077 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2485,Z3924,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1337 u92 92),(R u121 Z2516 121),Z3932⟩,⟨Z488,(R u79 Z1587 79),(R (R Z2804 u117 117) u126 126),Z488⟩,⟨(R u14 Z792 14),(R u101 Z1935 101),(R u121 Z3026 121),(R u14 Z792 14)⟩,⟨(R u21 Z1085 21),Z2222,Z3319,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1392 u92 92),(R (R Z2616 u59 59) u179 179),Z4071⟩,⟨(R u79 Z544 79),Z1641,Z2849,(R u79 Z544 79)⟩,⟨Z901,(R u101 Z1997 101),(R Z3102 u92 92),Z901⟩,⟨(R u85 Z1157 85),(R u62 Z2332 62),Z3505,(R u85 Z1157 85)⟩⟩,⟨⟨(R u36 Z156 36),(R u62 Z1504 62),Z2649,Z4130⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u36 Z1770 36),Z2900,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z956,Z2045,Z3211,Z956⟩,⟨Z1216,Z2394,Z3661,Z1216⟩⟩,⟨⟨Z405,Z1553,(R u84 Z2686 84),Z405⟩,⟨(R u14 Z683 14),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u121 Z2933 121),(R u14 Z683 14)⟩,⟨(R (R u84 Z1036 84) u92 92),Z2183,Z3295,(R (R u84 Z1036 84) u92 92)⟩,⟨(R u57 Z1251 57),Z2429,Z3825,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1341,(R (R Z2562 u58 58) u178 178),Z3939⟩,⟨Z515,Z1592,Z2813,Z515⟩,⟨(R u79 Z808 79),(R u37 Z1960 37),(R u121 Z3036 121),(R u79 Z808 79)⟩,⟨(R u85 Z1107 85),Z2268,Z3325,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1470 u157 157),Z2630,Z4078⟩,⟨Z548,(R Z1654 u92 92),(R Z2855 u117 117),Z548⟩,⟨(R u84 Z920 84),(R u36 Z2016 36),(R u62 (R u57 Z3106 57) 62),(R u84 Z920 84)⟩,⟨(R u85 Z1168 85),(R u14 Z2344 14),Z3522,(R u85 Z1168 85)⟩⟩,⟨⟨(R u84 Z175 84),(R u14 Z1512 14),(R u36 Z2655 36),Z4137⟩,⟨Z600,Z1782,Z2910,Z600⟩,⟨(R u84 Z968 84),Z2057,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u84 Z968 84)⟩,⟨(R u84 Z1221 84),Z2409,Z3668,(R u84 Z1221 84)⟩⟩,⟨⟨(R u65 Z447 65),Z1560,Z2753,(R u65 Z447 65)⟩,⟨(R u79 Z760 79),(R u101 Z1891 101),(R u121 Z2937 121),(R u79 Z760 79)⟩,⟨(R (R u84 Z1040 84) u92 92),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3299,(R (R u84 Z1040 84) u92 92)⟩,⟨(R u121 Z1274 121),(R (R Z2459 u64 64) u176 176),Z3902,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2590,Z4055⟩,⟨Z522,(R u79 Z1598 79),Z2824,Z522⟩,⟨(R u79 Z812 79),(R u37 Z1972 37),(R u121 Z3040 121),(R u79 Z812 79)⟩,⟨Z1129,(R (R Z2275 u100 100) u106 106),Z3427,Z1129⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1487 85),Z2641,(R (R Z4117 u42 42) u106 106)⟩,⟨(R u79 Z557 79),(R Z1658 u92 92),Z2863,(R u79 Z557 79)⟩,⟨(R u84 Z924 84),(R u36 Z2022 36),(R u57 Z3118 57),(R u84 Z924 84)⟩,⟨Z1182,(R (R (R Z2380 u78 78) u106 106) u126 126),Z3546,Z1182⟩⟩,⟨⟨(R u84 Z184 84),(R u62 (R u14 Z1516 14) 62),(R u36 Z2664 36),Z4147⟩,⟨(R Z614 u92 92),Z1811,(R u57 Z2925 57),(R Z614 u92 92)⟩,⟨(R u84 Z972 84),(R Z2063 u100 100),Z3245,(R u84 Z972 84)⟩,⟨(R u84 Z1227 84),(R u79 Z2415 79),Z3755,(R u84 Z1227 84)⟩⟩,⟨⟨Z459,(R Z1574 u15 15),(R u62 Z2770 62),Z459⟩,⟨(R u79 Z774 79),(R u37 Z1907 37),(R u121 Z2941 121),(R u79 Z774 79)⟩,⟨(R u85 Z1066 85),Z2203,Z3309,(R u85 Z1066 85)⟩,⟨Z1288,Z2471,Z3911,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1388 u92 92),Z2607,Z4064⟩,⟨(R u79 Z539 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2838,(R u79 Z539 79)⟩,⟨Z822,(R u101 Z1986 101),Z3095,Z822⟩,⟨(R u21 Z1140 21),(R u101 Z2317 101),Z3495,(R u21 Z1140 21)⟩⟩,⟨⟨Z146,Z1496,Z2645,Z4124⟩,⟨Z570,(R (R Z1737 u33 33) u42 42),(R (R Z2884 u64 64) u184 184),Z570⟩,⟨Z929,(R u36 Z2029 36),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z929⟩,⟨(R Z1203 u20 20),Z2385,Z3613,(R Z1203 u20 20)⟩⟩,⟨⟨(R u79 Z344 79),(R u62 (R u14 Z1520 14) 62),Z2678,Z4162⟩,⟨(R u79 Z656 79),(R u36 Z1825 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u79 Z656 79)⟩,⟨(R u84 Z1016 84),(R u121 Z2106 121),Z3260,(R u84 Z1016 84)⟩,⟨(R u57 Z1239 57),Z2420,Z3816,(R u57 Z1239 57)⟩⟩,⟨⟨(R u14 Z470 14),Z1583,Z2792,(R u14 Z470 14)⟩,⟨(R u14 Z788 14),(R u37 Z1913 37),(R u121 Z2945 121),(R u14 Z788 14)⟩,⟨(R u21 Z1078 21),Z2218,(R Z3313 u126 126),(R u21 Z1078 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2486,Z3925,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1338 u92 92),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3933⟩,⟨Z499,Z1588,Z2806,Z499⟩,⟨(R u14 Z793 14),(R u101 Z1937 101),(R u121 Z3027 121),(R u14 Z793 14)⟩,⟨(R u85 Z1103 85),Z2255,Z3321,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1393,(R (R Z2618 u59 59) u179 179),Z4072⟩,⟨(R u79 Z545 79),Z1647,Z2850,(R u79 Z545 79)⟩,⟨Z903,(R u101 Z1998 101),(R Z3103 u92 92),Z903⟩,⟨(R u85 Z1159 85),(R u14 Z2333 14),Z3517,(R u85 Z1159 85)⟩⟩,⟨⟨(R u36 Z159 36),(R u62 Z1507 62),(R u36 Z2650 36),Z4132⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u36 Z1773 36),Z2906,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R (R Z957 u17 17) u20 20),Z2046,Z3227,(R (R Z957 u17 17) u20 20)⟩,⟨Z1217,Z2399,Z3663,Z1217⟩⟩,⟨⟨(R Z429 u137 137),Z1554,(R u84 Z2688 84),(R Z429 u137 137)⟩,⟨(R u14 Z684 14),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u121 Z2934 121),(R u14 Z684 14)⟩,⟨(R (R u84 Z1037 84) u92 92),Z2185,Z3296,(R (R u84 Z1037 84) u92 92)⟩,⟨(R u121 Z1265 121),Z2435,Z3854,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1352,(R (R Z2563 u58 58) u178 178),(R (R Z4039 u42 42) u106 106)⟩,⟨Z516,(R u79 Z1595 79),Z2814,Z516⟩,⟨(R u79 Z809 79),(R u37 Z1961 37),(R u121 Z3037 121),(R u79 Z809 79)⟩,⟨(R u85 Z1108 85),(R (R Z2270 u100 100) u106 106),Z3327,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1475 85),Z2632,(R (R Z4114 u42 42) u106 106)⟩,⟨(R u79 Z550 79),(R Z1655 u92 92),(R Z2856 u117 117),(R u79 Z550 79)⟩,⟨(R u84 Z921 84),(R u36 Z2017 36),(R u62 (R u57 Z3111 57) 62),(R u84 Z921 84)⟩,⟨(R u85 Z1170 85),(R u62 (R u14 Z2345 14) 62),Z3524,(R u85 Z1170 85)⟩⟩,⟨⟨Z178,(R u62 Z1513 62),Z2658,Z4140⟩,⟨Z604,Z1785,Z2911,Z604⟩,⟨(R u84 Z969 84),(R Z2058 u100 100),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u84 Z969 84)⟩,⟨Z1222,Z2411,Z3670,Z1222⟩⟩,⟨⟨(R u65 Z449 65),Z1562,(R u62 Z2764 62),(R u65 Z449 65)⟩,⟨(R u79 Z771 79),(R u101 Z1895 101),(R u121 Z2938 121),(R u79 Z771 79)⟩,⟨(R (R u84 Z1041 84) u92 92),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3300,(R (R u84 Z1041 84) u92 92)⟩,⟨(R u121 Z1277 121),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3903,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2591,Z4056⟩,⟨Z528,(R u79 Z1599 79),(R Z2829 u53 53),Z528⟩,⟨(R u79 Z813 79),(R u37 Z1974 37),(R u121 Z3041 121),(R u79 Z813 79)⟩,⟨(R u21 Z1130 21),Z2276,Z3488,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1488 85),Z2642,(R (R Z4120 u42 42) u106 106)⟩,⟨Z558,(R u36 Z1724 36),Z2869,Z558⟩,⟨(R u84 Z925 84),(R u36 Z2023 36),(R u121 Z3143 121),(R u84 Z925 84)⟩,⟨Z1191,(R (R (R Z2381 u78 78) u106 106) u126 126),Z3547,Z1191⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R u14 Z1517 14),Z2674,Z4150⟩,⟨(R Z615 u92 92),(R (R Z1812 u97 97) u100 100),(R u57 Z2926 57),(R Z615 u92 92)⟩,⟨Z980,(R u57 Z2076 57),Z3246,Z980⟩,⟨Z1228,Z2416,Z3756,Z1228⟩⟩,⟨⟨(R u14 Z460 14),(R Z1577 u15 15),(R u62 Z2771 62),(R u14 Z460 14)⟩,⟨(R u79 Z775 79),(R u37 Z1908 37),(R u121 Z2942 121),(R u79 Z775 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2205,Z3310,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2482,Z3914,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1389 u92 92),Z2610,(R (R Z4068 u42 42) u106 106)⟩,⟨Z541,(R (R Z1630 u64 64) u160 160),Z2839,Z541⟩,⟨Z823,(R u101 Z1987 101),Z3099,Z823⟩,⟨(R u21 Z1142 21),(R u101 Z2320 101),Z3496,(R u21 Z1142 21)⟩⟩,⟨⟨(R u36 Z148 36),Z1500,Z2646,Z4125⟩,⟨Z576,(R (R (R Z1760 u97 97) u100 100) u106 106),(R (R Z2885 u64 64) u184 184),Z576⟩,⟨(R Z934 u81 81),(R u36 Z2030 36),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R Z934 u81 81)⟩,⟨(R Z1205 u20 20),Z2387,Z3635,(R Z1205 u20 20)⟩⟩,⟨⟨(R Z349 u69 69),Z1527,(R u84 Z2680 84),Z4164⟩,⟨(R (R Z669 u69 69) u78 78),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u121 Z2930 121),(R (R Z669 u69 69) u78 78)⟩,⟨(R u84 Z1025 84),(R (R Z2112 u97 97) u106 106),Z3261,(R u84 Z1025 84)⟩,⟨(R u57 Z1242 57),Z2425,Z3820,(R u57 Z1242 57)⟩⟩,⟨⟨(R u14 Z471 14),Z1584,Z2795,(R u14 Z471 14)⟩,⟨(R u14 Z789 14),(R u101 Z1932 101),(R u121 Z2974 121),(R u14 Z789 14)⟩,⟨(R u21 Z1080 21),Z2219,(R Z3314 u126 126),(R u21 Z1080 21)⟩,⟨Z1331,Z2487,(R (R Z3929 u42 42) u106 106),Z1331⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
