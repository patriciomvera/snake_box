import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s2595119 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080144436) (lf 57349) (lf 57349)) (lf 1335331) (lf 1053962173398220994) (lf 1859763)) (node (node (lf 110511187370119) (lf 138553901154406) (lf 110511187370119) (lf 110511187370119)) (lf 15906218149) (lf 14698586323) (lf 3383707)) (node (lf 15944596496389) (lf 12685107355) (lf 123709890977949) (lf 3424597)) (node (lf 6789122479188201341064) (lf 1728707) (lf 15839543492) (lf 10201096216))) (node (node (node (lf 1409359877) (lf 14362001475) (lf 1409359877) (lf 1409359877)) (lf 12148088997) (lf 14832738445) (lf 17114816731)) (node (lf 42333143965709) (lf 16040583343) (lf 120960574849172) (lf 3326235)) (node (lf 117110136283283) (lf 103916399665309) (lf 9298167940976811344028) (lf 3514795)) (node (lf 119859250946194) (lf 7822338331541218279556) (lf 843817) (lf 10469531676))) (node (node (node (lf 13221798021) (lf 117661166649416) (lf 13221798021) (lf 13221798021)) (lf 127005338427527) (lf 16040714439) (lf 2089087)) (node (lf 96216999387271) (lf 12148170899) (lf 6241869907) (lf 3195179)) (node (lf 1677910035) (lf 8523341871) (lf 8523604059) (lf 3219847)) (node (lf 4228128795) (lf 127008023109831) (lf 8389501005) (lf 1335363))) (node (node (node (lf 13355901063) (lf 123159664394326) (lf 13355901063) (lf 13355901063)) (lf 1433773) (lf 123709085556937) (lf 17249067261)) (node (lf 82814444134824463330082835) (lf 846776247694688404) (lf 68725718605909) (lf 3350935)) (node (lf 117657945956486) (lf 17248493745) (lf 1585320401457348688) (lf 10939924496)) (node (lf 6509830169) (lf 936859236700815496) (lf 1144045712696787118) (lf 16912449571)))) (node (node (node (node (lf 1106053) (lf 117659824472116) (lf 1106053) (lf 1106053)) (lf 811043) (lf 7315529805) (lf 17114783959)) (node (node (lf 110510650499205) (lf 16912449643) (lf 110510650499205) (lf 110510650499205)) (lf 4228243495) (lf 14698569875) (lf 3457297)) (node (lf 46730922074117) (lf 9224227824150620029082) (lf 123709890928845) (lf 3408215)) (node (lf 828750302635278472) (lf 46734143692805) (lf 15839297700) (lf 117657945423896))) (node (node (node (lf 2483200005) (lf 15435874371) (lf 2483200005) (lf 2483200005)) (lf 11611185285) (lf 5436465223) (lf 1711436586065690716)) (node (lf 95117487743109) (lf 11879702697) (lf 1540278906820018198) (lf 3490079)) (node (lf 99516071190661) (lf 16980091061) (lf 1826911) (lf 3482023)) (node (lf 85837127537679366701088780) (lf 47833655336967) (lf 991273) (lf 117658213859356))) (node (node (node (lf 2617319431) (lf 15772221512) (lf 2617319431) (lf 2617319431)) (lf 1384489) (lf 16040714383) (lf 1720444884831944766)) (node (lf 1187857) (lf 1387141674136125476) (lf 14967087323) (lf 3375413)) (node (lf 5838675991) (lf 17114325167) (lf 123710025195735) (lf 3441021)) (node (lf 6375858203) (lf 8486430125394151096454) (lf 15906480301) (lf 14227767331))) (node (node (node (lf 22541666164743) (lf 14362280022) (lf 22541666164743) (lf 22541666164743)) (lf 1925295) (lf 1008921229322191048) (lf 3162371)) (node (lf 10403111059) (lf 170427658059798) (lf 53332555767837) (lf 3342663)) (node (lf 10330320810210796666888) (lf 1153025970829459632) (lf 1585320401323032608) (lf 13087408144)) (node (lf 53328528777233) (lf 647245) (lf 1007699) (lf 11274838056)))) (node (node (node (node (lf 1204359) (lf 15772057652) (lf 1204359) (lf 1204359)) (lf 1859747) (lf 14027432133) (lf 8523849851)) (node (node (lf 92919001391241) (lf 16912449656) (lf 92919001391241) (lf 92919001391241)) (lf 11879702695) (lf 1531274456545771540) (lf 3277077)) (node (lf 46732801122309) (lf 68723570860061) (lf 123709890863261) (lf 3391835)) (node (lf 3959660571) (lf 13758963909) (lf 1108016365720846534) (lf 15771828248))) (node (node (node (lf 10000343173) (lf 1925315) (lf 10000343173) (lf 10000343173)) (lf 3154452519) (lf 7449731143) (lf 141304224653533)) (node (lf 774704907479523460) (lf 11879653521) (lf 1108007568553951430) (lf 3309861)) (node (lf 117108525670533) (lf 103915996946589) (lf 53332690001999) (lf 3252619)) (node (lf 88521223397525) (lf 98531217785703672605851654) (lf 909419) (lf 10469965852))) (node (node (node (lf 9597689991) (lf 117661971955796) (lf 9597689991) (lf 9597689991)) (lf 97318121824393) (lf 53331750395977) (lf 141304358887647)) (node (lf 82209907429036952849055752) (lf 1387141674136010772) (lf 14967070875) (lf 3522869)) (node (lf 5838659603) (lf 12819308705) (lf 140202833862863) (lf 3359103)) (node (lf 10551960982613844508694) (lf 40136939708425) (lf 8523735119) (lf 15033720928))) (node (node (node (lf 22541666230281) (lf 15033262176) (lf 22541666230281) (lf 22541666230281)) (lf 4094009381) (lf 1008921229187940496) (lf 3260675)) (node (lf 7748434236364146507923) (lf 12416622745) (lf 68725718556749) (lf 3244363)) (node (lf 1261025489527685128) (lf 1153024871049330848) (lf 1013431976714698912) (lf 123154966773776)) (node (lf 123705863938201) (lf 1679555) (lf 2056439) (lf 117659019165736)))) (node (node (node (node (lf 1597587) (lf 13422362691) (lf 1597587) (lf 1597587)) (lf 10773096719422698307588) (lf 14832738501) (lf 8523833403)) (node (lf 6198790635083801870468) (lf 12819226791) (lf 120960574963908) (lf 3473689)) (node (lf 99516071190675) (lf 11658617006051033448476) (lf 139103053717661) (lf 3375457)) (node (lf 102265051635858) (lf 14295867589) (lf 1108016365720617126) (lf 10469269532))) (node (node (node (lf 11074117765) (lf 16913031292) (lf 11074117765) (lf 11074117765)) (lf 88859811084653856798556166) (lf 14966989007) (lf 1153060609606910140)) (node (lf 1171471) (lf 3557187603) (lf 1108007568553853078) (lf 3309863)) (node (lf 7822122132367603810436) (lf 516155) (lf 6510338127) (lf 3449251)) (node (lf 8117288054694580748428) (lf 113812943986823) (lf 1958123) (lf 11275624488))) (node (node (node (lf 10134610055) (lf 15772319828) (lf 10134610055) (lf 10134610055)) (lf 828755251310133384) (lf 6510223377) (lf 9445881521099197104318)) (node (lf 7674638256168252850312) (lf 103915996881045) (lf 1810525) (lf 3506487)) (node (lf 118207768879251) (lf 17248526521) (lf 1144037465621479630) (lf 3506559)) (node (lf 2214830105) (lf 110514274869385) (lf 131407143362735) (lf 1335403))) (node (node (node (lf 84122371432583) (lf 139653010145376) (lf 84122371432583) (lf 84122371432583)) (lf 11879686309) (lf 5704933395) (lf 3416479)) (node (lf 46730922074131) (lf 4228358203) (lf 105180088500219139439820828) (lf 3457357)) (node (lf 101715094462613) (lf 680003) (lf 1153045214430625952) (lf 10200834072)) (node (lf 10805780625) (lf 1794255) (lf 2056419) (lf 15771959336))))) (node (node (node (node (node (lf 155653) (lf 13087703092) (lf 155653) (lf 155653)) (lf 303139) (lf 1679437) (lf 1728691)) (node (node (lf 110512261111943) (lf 139653412798566) (lf 110512261111943) (lf 110512261111943)) (lf 15906349229) (lf 14295916691) (lf 3178761)) (node (lf 29139004497941) (lf 12819325083) (lf 139103053766869) (lf 3490133)) (node (lf 720660063086346376) (lf 1859779) (lf 15839543460) (lf 13087473688))) (node (node (node (lf 2483101701) (lf 14362894422) (lf 2483101701) (lf 2483101701)) (lf 11342749829) (lf 15906480269) (lf 17114816699)) (node (lf 9887797121270329483268) (lf 16040452239) (lf 1761367) (lf 3490077)) (node (lf 86321931657349) (lf 139100906021045) (lf 9298167940976811278492) (lf 3539297)) (node (lf 1286173) (lf 1630279) (lf 8121016393) (lf 13087506460))) (node (node (node (lf 7231862348606289805445) (lf 123158724870216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 783718705347707014) (lf 13893165199) (lf 69827243532351)) (node (lf 113809185431687) (lf 12550824083) (lf 6376087635) (lf 3244331)) (node (lf 47830433718291) (lf 1040447) (lf 6376054863) (lf 3375485)) (node (lf 4228128791) (lf 118211393151111) (lf 8389500973) (lf 1597603))) (node (node (node (lf 13356032135) (lf 126458199326806) (lf 13356032135) (lf 13356032135)) (lf 1417379) (lf 114912724066449) (lf 17249067233)) (node (lf 10134659219) (lf 846777897163456660) (lf 68725718605853) (lf 3547567)) (node (lf 117657878806662) (lf 17248493729) (lf 1585320401457348640) (lf 92368640737296)) (node (lf 6509830161) (lf 110514207752328) (lf 909421) (lf 16912769148)))) (node (node (node (node (lf 1204357) (lf 123157382692916) (lf 1204357) (lf 1204357)) (lf 1351843) (lf 6241755205) (lf 16577781975)) (node (node (lf 92919001325701) (lf 16913358972) (lf 92919001325701) (lf 92919001325701)) (lf 3154436111) (lf 8043744303020015894674) (lf 3358995)) (node (lf 46732801155093) (lf 1548349) (lf 139103322218709) (lf 3424599)) (node (lf 828750302635262088) (lf 11953832472922519257092) (lf 1892455) (lf 123155503644696))) (node (node (node (lf 4630683653) (lf 15436636262) (lf 4630683653) (lf 4630683653)) (lf 12148056197) (lf 6376005711) (lf 1711436586065690684)) (node (lf 95118293082253) (lf 11879702673) (lf 1540282755446259734) (lf 3522847)) (node (lf 117108257235077) (lf 12684992669) (lf 53332690034775) (lf 3359091)) (node (lf 85837127663781805736280084) (lf 56630687948871) (lf 598057) (lf 123155772080156))) (node (node (node (lf 4764803079) (lf 13422755912) (lf 4764803079) (lf 4764803079)) (lf 22542605918217) (lf 1712209) (lf 1720444884026638398)) (node (lf 44531361882121) (lf 1387141674136125460) (lf 14832853203) (lf 3391797)) (node (lf 1677910023) (lf 12819341497) (lf 140202833862875) (lf 3473789)) (node (lf 6375858199) (lf 8486466154191170060422) (lf 1135037413930401964) (lf 14228414548))) (node (node (node (lf 40133852209159) (lf 138552827412566) (lf 40133852209159) (lf 40133852209159)) (lf 1053944579064430754) (lf 941365585509941392) (lf 3187075)) (node (lf 12013723795) (lf 170428463366166) (lf 68725987057741) (lf 3457353)) (node (lf 10330320810210796666888) (lf 1153025970829459616) (lf 123710025212065) (lf 109960827043856)) (node (lf 53328528744465) (lf 630851) (lf 1007667) (lf 13087604776)))) (node (node (node (node (lf 1335431) (lf 12080578612) (lf 1335431) (lf 1335431)) (lf 1351717) (lf 14832771277) (lf 8389615707)) (node (node (lf 110511187435657) (lf 17046683768) (lf 110511187435657) (lf 110511187435657)) (lf 12819243183) (lf 1531270608053633044) (lf 3375385)) (node (lf 83418980732527781374738436) (lf 33538661785629) (lf 139103322218653) (lf 3178845)) (node (lf 6107144219) (lf 14295834821) (lf 1108016365720846502) (lf 10201530392))) (node (node (node (lf 11074084997) (lf 983107) (lf 11074084997) (lf 11074084997)) (lf 2751782919) (lf 7449862223) (lf 141304224653501)) (node (lf 918828891648401540) (lf 797232803100295312) (lf 999917328870719638) (lf 3162407)) (node (lf 117110136348821) (lf 139100905971885) (lf 69825498701911) (lf 3375481)) (node (lf 103914654638235) (lf 98531217821735768159698950) (lf 876643) (lf 138548935098396))) (node (node (node (lf 10134560903) (lf 123159530176596) (lf 10134560903) (lf 10134560903)) (lf 6789194545579406164104) (lf 6510223437) (lf 9445881521099734106334)) (node (lf 6493974569610265067656) (lf 101716973740197) (lf 14698569883) (lf 3359031)) (node (lf 188423) (lf 17248542905) (lf 140202699612375) (lf 3383707)) (node (lf 10551960982613844508686) (lf 44535120453641) (lf 8523735087) (lf 15435874339))) (node (node (node (lf 40133852274697) (lf 15772418144) (lf 40133852274697) (lf 40133852274697)) (lf 3020201997) (lf 1728595) (lf 3293443)) (node (lf 1220629) (lf 101716973658265) (lf 51132995575837) (lf 3260747)) (node (lf 1261025489527668744) (lf 1597507) (lf 1153045214564941984) (lf 9664659472)) (node (lf 10805813393) (lf 1794253) (lf 2023651) (lf 123156577386536)))) (node (node (node (node (lf 873787397950718084) (lf 13423370312) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517413531813) (lf 15906480325) (lf 17114833147)) (node (lf 7379382255801213173892) (lf 11745419407) (lf 120960574963860) (lf 3490073)) (node (lf 117108257235091) (lf 12685107381) (lf 139103053652125) (lf 3408225)) (node (lf 119857237680274) (lf 117111747289221) (lf 9076870067985174806694) (lf 10940022812))) (node (node (node (lf 13221601413) (lf 17046683715) (lf 13221601413) (lf 13221601413)) (lf 96218610196615) (lf 16040730831) (lf 1153060609606779068)) (node (lf 1140973575) (lf 483379) (lf 9076798001593970114710) (lf 3375401)) (node (lf 7822230220957683957892) (lf 8523341883) (lf 8523620447) (lf 3506553)) (node (lf 8117414157133615939732) (lf 127008023060679) (lf 1925347) (lf 12080021539))) (node (node (node (lf 11208351879) (lf 14228062292) (lf 11208351879) (lf 11208351879)) (lf 828759099802173576) (lf 123709085573321) (lf 9445881518900173848766)) (node (lf 7674638256168252833928) (lf 846777897163571364) (lf 53332555817045) (lf 3522871)) (node (lf 118207768879239) (lf 12685025441) (lf 1144036915530088654) (lf 3539327)) (node (lf 2214830097) (lf 114912455614601) (lf 140203773255855) (lf 1925283))) (node (node (node (lf 92918464454791) (lf 15435915366) (lf 92918464454791) (lf 92918464454791)) (lf 12685025453) (lf 6107619411) (lf 3449251)) (node (lf 29139004465171) (lf 4094124083) (lf 105181121517887267174711324) (lf 3359055)) (node (lf 88520954929289) (lf 811075) (lf 13060772241828601151522) (lf 10939990040)) (node (lf 123705863905425) (lf 1925327) (lf 2056403) (lf 11275272232))))) (node (node (node (node (node (lf 548869) (lf 109963242962996) (lf 548869) (lf 548869)) (lf 319523) (lf 5436448837) (lf 1126035161941164210)) (node (node (lf 84122371432581) (lf 983147) (lf 84122371432581) (lf 84122371432581)) (lf 15906218125) (lf 14698602707) (lf 3244301)) (node (lf 46731190542357) (lf 12550824091) (lf 121510733455517) (lf 3539285)) (node (lf 828750302635278484) (lf 1613893) (lf 15168209060) (lf 109961363914776))) (node (node (node (lf 4630585349) (lf 15033172035) (lf 4630585349) (lf 4630585349)) (lf 99517413499013) (lf 8707854109071898083468) (lf 2072701)) (node (lf 9887797121271134789636) (lf 8781505959783715618958) (lf 1540282755446358086) (lf 3522845)) (node (lf 99516339658901) (lf 12685058221) (lf 9298154428528259072156) (lf 3228003)) (node (lf 51129237020685) (lf 47834058006599) (lf 8121016361) (lf 109961632350236))) (node (node (node (lf 1105927) (lf 126457259802696) (lf 1105927) (lf 1105927)) (lf 1035920284480454790) (lf 16040845519) (lf 1720444884832075870)) (node (lf 113259362508934) (lf 837768498751226002) (lf 6376087579) (lf 3309867)) (node (lf 1677910023) (lf 8523341871) (lf 8523604055) (lf 3391869)) (node (lf 6375858209) (lf 127008023044231) (lf 16980484301) (lf 13422362659))) (node (node (node (lf 7305658333200028598407) (lf 14362173526) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532077) (lf 123709085556881) (lf 17249050849)) (node (lf 10403094675) (lf 170428463464486) (lf 53332555767885) (lf 3178821)) (node (lf 1253401) (lf 17248428193) (lf 12986944728738600452128) (lf 98965710602256)) (node (lf 18143888220177) (lf 114362699792520) (lf 909393) (lf 17046986878)))) (node (node (node (node (lf 1335429) (lf 126455917625396) (lf 1335429) (lf 1335429)) (lf 1368227) (lf 7315497029) (lf 3080313)) (node (node (lf 110511187370117) (lf 17046683755) (lf 110511187370117) (lf 110511187370117)) (lf 7449468967) (lf 1744981) (lf 3522835)) (node (lf 46731190509573) (lf 33539064504349) (lf 123709890928797) (lf 3490135)) (node (lf 1269787) (lf 11953868503918561476612) (lf 6913024039) (lf 126454038577176))) (node (node (node (lf 4630814725) (lf 1925187) (lf 4630814725) (lf 4630814725)) (lf 6641602578041397330052) (lf 7449747535) (lf 1711436586065559612)) (node (lf 112710479126669) (lf 11879686313) (lf 12617996332616565440534) (lf 3178789)) (node (lf 117110136316053) (lf 16980091053) (lf 69825498701915) (lf 3391859)) (node (lf 85837127663781805736280076) (lf 47834057990151) (lf 8120770601) (lf 126454307012636))) (node (node (node (lf 4764917767) (lf 138551887888456) (lf 4764917767) (lf 4764917767)) (lf 10920688686960707141640) (lf 53331750412361) (lf 141304358985967)) (node (lf 82209907356971112272592904) (lf 1387137825643986964) (lf 16846135515) (lf 3424565)) (node (lf 47830433718279) (lf 12819341473) (lf 123710025162959) (lf 3506557)) (node (lf 10551816850932691550222) (lf 8486466157489704943750) (lf 1957999) (lf 14362001443))) (node (node (node (lf 22541666164741) (lf 139652339056726) (lf 22541666164741) (lf 22541666164741)) (lf 1417261) (lf 1008921229322190992) (lf 3227907)) (node (lf 12013756563) (lf 1396149972701069334) (lf 53332555702301) (lf 3162443)) (node (lf 1261025489527685140) (lf 1153025970829394080) (lf 123709890896033) (lf 116557896908816)) (node (lf 88521223381137) (lf 12175328519692063703106) (lf 679987) (lf 109962437656616)))) (node (node (node (node (lf 1597575) (lf 138550545711156) (lf 1597575) (lf 1597575)) (lf 29140078370853) (lf 15906513101) (lf 8389615675)) (node (node (lf 110512261177481) (lf 139654889193596) (lf 110512261177481) (lf 110512261177481)) (lf 11879702671) (lf 1531274456545656852) (lf 3408153)) (node (lf 83418980840616371454885892) (lf 68723570810925) (lf 139103053717709) (lf 3277149)) (node (lf 10404369013426366930962) (lf 117111478853765) (lf 1071983720075411622) (lf 138548666662936))) (node (node (node (lf 13221568645) (lf 1597560) (lf 13221568645) (lf 13221568645)) (lf 6912548903) (lf 100949364644900102929432590) (lf 139104127525053)) (node (lf 918828892453732493) (lf 1466419) (lf 1108007568553951382) (lf 3211559)) (node (lf 117110136283269) (lf 139100905971869) (lf 6510338135) (lf 3408249)) (node (lf 121506572230805) (lf 118211393167559) (lf 1007723) (lf 139648446742556))) (node (node (node (lf 11208302727) (lf 126458065109076) (lf 11208302727) (lf 11208302727)) (lf 828759099802173604) (lf 6510223433) (lf 9445881521099734106302)) (node (lf 7674566190327676371080) (lf 103915996995749) (lf 16846119067) (lf 3408183)) (node (lf 712727) (lf 12819243169) (lf 140202699579599) (lf 3408255)) (node (lf 10551960982613844475918) (lf 12101424440460528091144) (lf 140203773452495) (lf 15436374118))) (node (node (node (lf 40134926082057) (lf 15033368672) (lf 40134926082057) (lf 40134926082057)) (lf 7315234853) (lf 5839167571) (lf 3326211)) (node (lf 15944596496403) (lf 12416524441) (lf 68725718556701) (lf 3293515)) (node (lf 88520954929301) (lf 565315) (lf 9445746397716005126304) (lf 139647641436176)) (node (lf 123705863938193) (lf 1925325) (lf 2023635) (lf 126455112319016)))) (node (node (node (node (lf 1089541) (lf 14227767363) (lf 1089541) (lf 1089541)) (lf 11611218085) (lf 13758931085) (lf 16980599003)) (node (lf 15944059559941) (lf 16040452263) (lf 117112082825364) (lf 3522841)) (node (lf 99516339626131) (lf 12685107357) (lf 9298167940976811344076) (lf 3440993)) (node (lf 119859250954395) (lf 13758931077) (lf 991335) (lf 92369446043676))) (node (node (node (lf 11074183301) (lf 17047249022) (lf 11074183301) (lf 11074183301)) (lf 127005338443943) (lf 14027448463) (lf 1139548160517701820)) (node (lf 3154255887) (lf 417811) (lf 1794139) (lf 3408169)) (node (lf 1237015) (lf 8523341883) (lf 69825364451415) (lf 3539321)) (node (lf 8117414157133615939724) (lf 118210990497927) (lf 2056427) (lf 12080930868))) (node (node (node (lf 13355835527) (lf 138552693194836) (lf 13355835527) (lf 13355835527)) (lf 828759099802157192) (lf 114912858284177) (lf 9408965512754617893054)) (node (lf 1204243) (lf 846777897163571348) (lf 68725987057755) (lf 3359035)) (node (lf 83573018345606) (lf 17248526513) (lf 1843297) (lf 83572547584016)) (node (lf 6509830173) (lf 114362699792580) (lf 1144045712696983758) (lf 983075))) (node (node (node (lf 110510650499207) (lf 15772467302) (lf 110510650499207) (lf 110510650499207)) (lf 15906250925) (lf 5839151123) (lf 3514795)) (node (lf 46731190509587) (lf 94905178124558541550665754) (lf 123709890978005) (lf 3375445)) (node (lf 101715631349909) (lf 1614019) (lf 1892579) (lf 92369177608216)) (node (lf 15100813465) (lf 1794243) (lf 2056371) (lf 138549740404776))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116560312827956) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 417827) (lf 6241787981) (lf 17114783975)) (node (node (lf 92918464454789) (lf 1925240) (lf 92918464454789) (lf 92918464454789)) (lf 1433647) (lf 14430134419) (lf 3326221)) (node (lf 29138736029701) (lf 16845856923) (lf 139103053766813) (lf 3359063)) (node (lf 828746454143238280) (lf 46734412161093) (lf 129757540286628) (lf 116558433779736))) (node (node (node (lf 2483134469) (lf 15033983072) (lf 2483134469) (lf 2483134469)) (lf 12148121765) (lf 1695823) (lf 68727731888189)) (node (lf 86321394720901) (lf 3288670225) (lf 1540282755446358038) (lf 3440927)) (node (lf 117108525703317) (lf 12685058205) (lf 9298167940976408625308) (lf 3285391)) (node (lf 85835946946058649289785356) (lf 56630687899719) (lf 991305) (lf 116558702215196))) (node (node (node (lf 1543577607) (lf 13422649416) (lf 1543577607) (lf 1543577607)) (lf 1035923583015338118) (lf 14966972559) (lf 1720444884832075838)) (node (lf 113261375774854) (lf 1482805) (lf 104576584825608357357961242) (lf 3326251)) (node (lf 204823) (lf 17114325179) (lf 8523604047) (lf 3416479)) (node (lf 4228079639) (lf 7896134315035445444742) (lf 16980484269) (lf 13423108168))) (node (node (node (lf 1122313) (lf 15772336214) (lf 1122313) (lf 1122313)) (lf 1433763) (lf 123709085524113) (lf 141304291885280)) (node (lf 14161191059) (lf 170428463464470) (lf 68725987057749) (lf 3227975)) (node (lf 18143619768341) (lf 855787295642878112) (lf 1585320401457250336) (lf 9664225296)) (node (lf 53328528777241) (lf 114362699776136) (lf 893009) (lf 98967321215016)))) (node (node (node (node (lf 1597573) (lf 12080472116) (lf 1597573) (lf 1597573)) (lf 1466531) (lf 100344827939109294114897932) (lf 2056315)) (node (node (lf 110512261111941) (lf 17047576702) (lf 110512261111941) (lf 110512261111941)) (lf 7449600047) (lf 1531274456545771588) (lf 3178773)) (node (lf 46732801187861) (lf 68723570860085) (lf 139103322218701) (lf 3539287)) (node (lf 1946378259) (lf 117111747322053) (lf 56631493189671) (lf 10201423896))) (node (node (node (lf 9463472261) (lf 1597547) (lf 9463472261) (lf 9463472261)) (lf 1368103) (lf 6375989319) (lf 1711436585126035516)) (node (lf 95118293049477) (lf 11879686289) (lf 122609976533143) (lf 3227941)) (node (lf 99516339626117) (lf 16980091037) (lf 6510338139) (lf 3539315)) (node (lf 85837127663781805736230924) (lf 56630687883271) (lf 893035) (lf 15771861020))) (node (node (node (lf 4765048839) (lf 139651399532616) (lf 4765048839) (lf 4765048839)) (lf 92919941079177) (lf 6510223439) (lf 141304358953199)) (node (lf 82209907429036952849072136) (lf 11363464594523139899412) (lf 14832853147) (lf 3506485)) (node (lf 5838675991) (lf 17248542909) (lf 140202833862871) (lf 3539325)) (node (lf 10551960966120767406094) (lf 1646665) (lf 8523735143) (lf 14362632278))) (node (node (node (lf 40133852209157) (lf 126458870415456) (lf 40133852209157) (lf 40133852209157)) (lf 3288702989) (lf 1008921229322158224) (lf 3252619)) (node (lf 14161240211) (lf 12416622761) (lf 68725987057693) (lf 3195211)) (node (lf 1261021641035644936) (lf 1153025970560958624) (lf 1153045214564942032) (lf 117657408552976)) (node (lf 10805813401) (lf 1695949) (lf 1666398938913718322) (lf 116559507521576)))) (node (node (node (node (lf 1335443) (lf 139650057355316) (lf 1335443) (lf 1335443)) (lf 29139809902597) (lf 14027432077) (lf 8523833435)) (node (lf 110512261243017) (lf 16040468655) (lf 121510330671253) (lf 3424537)) (node (lf 86321931657363) (lf 68723570810909) (lf 121510330736797) (lf 3318163)) (node (lf 120407060603027) (lf 13490495621) (lf 1108012517094375590) (lf 139648178307096))) (node (node (node (lf 10000375941) (lf 16912449603) (lf 10000375941) (lf 10000375941)) (lf 6912532487) (lf 14027448519) (lf 1153060609606910172)) (node (lf 918828892453707908) (lf 434227) (lf 1108003719927611542) (lf 3227943)) (node (lf 6641530511650192507012) (lf 1564735) (lf 69825498701903) (lf 3424633)) (node (lf 6936696433977169445004) (lf 127007486189767) (lf 1941739) (lf 11274616867))) (node (node (node (lf 13355786375) (lf 14227955796) (lf 13355786375) (lf 13355786375)) (lf 792726454291169416) (lf 53331750363153) (lf 9445881521099733975230)) (node (lf 7674638256168252850316) (lf 101716973625493) (lf 9224371956933029675162) (lf 3424567)) (node (lf 5838659591) (lf 12685090993) (lf 1008928926708973774) (lf 3441023)) (node (lf 1318945) (lf 114912455614661) (lf 140203773452463) (lf 1925155))) (node (node (node (lf 79791760605864921497911300) (lf 138553498501216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315365933) (lf 6107603027) (lf 3350935)) (node (lf 29138736029715) (lf 101716906541208) (lf 68725718491165) (lf 3342667)) (node (lf 84122774184073) (lf 581699) (lf 1153045214564843680) (lf 85772107743256)) (node (lf 15100813469) (lf 1695939) (lf 2023603) (lf 11275165736)))) (node (node (node (node (lf 872488965) (lf 14228676692) (lf 872488965) (lf 872488965)) (lf 99517145063557) (lf 15906611405) (lf 16980598971)) (node (lf 24740957921293) (lf 12819226767) (lf 990909030104334484) (lf 3244315)) (node (lf 117108525670547) (lf 16980091067) (lf 8265136760400524181660) (lf 3490145)) (node (lf 981886983818403986) (lf 14295801989) (lf 843849) (lf 98966515908636))) (node (node (node (lf 13221666949) (lf 116561655005256) (lf 13221666949) (lf 13221666949)) (lf 127004935774343) (lf 14966972615) (lf 1153060608667254972)) (node (lf 5301739535) (lf 12550840499) (lf 6376104027) (lf 3162411)) (node (lf 1677910035) (lf 516143) (lf 6376087639) (lf 3187075)) (node (lf 8117414157133615890572) (lf 127007083520135) (lf 1941613) (lf 1597475))) (node (node (node (lf 11208417415) (lf 139652204838996) (lf 11208417415) (lf 11208417415)) (lf 10994736881380318609442) (lf 123709085573265) (lf 141304359002337)) (node (lf 1543675923) (lf 828761849185206420) (lf 53332555816989) (lf 3178813)) (node (lf 117657945956498) (lf 17248526497) (lf 53332690051105) (lf 85771570872336)) (node (lf 2214797329) (lf 936859236700815496) (lf 1076488969238724782) (lf 1335416))) (node (node (node (lf 92919001325703) (lf 15436021862) (lf 92919001325703) (lf 92919001325703)) (lf 12684992677) (lf 14430150867) (lf 3547567)) (node (lf 46732801122323) (lf 12819341499) (lf 139103322218715) (lf 3391829)) (node (lf 101715094446217) (lf 1630403) (lf 15906414757) (lf 98966247473176)) (node (lf 15100813457) (lf 1925339) (lf 1859795) (lf 139649252048936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c7244bc3a70949 0x158c34bc6970e72 0x1c7608584e702da 0x2266097821f05c5) (w 0xd0c44dc6110c91 0x227e23a84a6913b 0x228631485e9091d 0xd1e1a3834904d5)) (q (w 0x15e2451c5e90c91 0x1c1c25548a58cc6 0x5c4453c6930d02 0x12aa455c5351153) (w 0x42c16548ad8a6a 0xbc416e48af856e 0x155425848b1864e 0x1d4c38348b38c12))) (q (q (w 0x22de3a986d2916b 0x22ee17388b98d26 0x42c45ec2b702da 0x230629d889c917f) (w 0x1c6c461c7470e89 0x231e2b18629118b 0x97c1a0823105c9 0x19bc35686c30432)) (q (w 0x1c334866d0cd6 0x17dc30085929193 0x23360a7816c9197 0x194a467c5cf0c8d) (w 0x662468c5f50bf6 0x1a4a0d8c1b101ca 0x235625388d3916a 0xb9a46bc07302e2)))) (q (q (q (w 0x1b6446cc6490bd6 0x1c3433d867d0eae 0x17b425348db8e16 0x237e15b82e691bb) (w 0x186c31b48e182aa 0x239623a849091c7 0x1d42473c6090969 0x19243a188e98ea6)) (q (w 0x23ae30885450c5a 0x11d4476c1550951 0x151446d84a691df 0x12e2478c47502aa) (w 0xed4259c4b30bea 0xe5424e44b98a9a 0x40c16548f3826a 0x22b60a488ac91eb))) (q (q (w 0x18da47bc299048d 0x1d4c39948f98be2 0x18ea47dc60d0ea2 0x126a47ec61b0cc2) (w 0x1d4c37e48ff825a 0xbd43fd49018e0e 0x241630d863a9207 0x1c62483c32911f9)) (q (w 0x242e3a889098ea6 0x1cac2f7490d8ace 0x198c2b9472b8d02 0x244639c86cc921f) (w 0x224a489c3bd00c9 0x1b2248ac8910cc2 0x1d1c37f4917916e 0xf8a48dc71b1233))))) (q (q (q (q (w 0x1cdc306491d8726 0x2424383491f8cf6 0x165a490c4a51213 0x1c8438f49238776) (w 0xb32493c565124b 0x12da494c6790d96 0x240c3c9492b8776 0x24be39c8700925b)) (q (w 0x1df2498c5e90c89 0x1262499c2f105de 0x186c31c4935871e 0x24e61de84b2926f) (w 0x197c482493b8a9e 0x1e7c09687a6920b 0x24fe2fb82dc927b 0x217a4a0c2ad04d5))) (q (q (w 0x250e3e58859068e 0xb324a2c38f0941 0x4b43f34947856e 0x4b440249498fde) (w 0x4b442d494b907e 0x19f4351494d9026 0xbc417a87e68d47 0x205c096885e929f)) (q (w 0x183433e873a92a3 0x1c5c37a471f8e3e 0x254e12f83ed0d8a 0x4844aac2c105b9) (w 0x25661de801a92af 0x18ea4adc3290c75 0x6a40d384d90616 0x97c33b86c6834f)))) (q (q (q (w 0x1b1e09381828353 0x257636587470e69 0x25864a3895f8c1a 0xda24b1c47f0935) (w 0x2596194821b068e 0x9aa4b3c3350c75 0x242c44e49698c3e 0x49c403496b8aca)) (q (w 0x126a49ec93d024a 0x10441f2496d8a32 0x9e4135496f87c6 0x25ce3a386ca92e3) (w 0x20d63ef88350035 0x1c0c4bac7210d9d 0x125448d856892ef 0x25ee390870292f3))) (q (q (w 0x202a4bec4e70f29 0xdfc4ac497f83fa 0x26060fe885292b3 0x9624c1c1fd10c1) (w 0x1cd24c2c20b041a 0x261e30684931232 0x152449c498988ea 0x263630b86489317)) (q (w 0x97a4c7c61d09ad 0x142c48246c58d8a 0x264e11f825a9323 0x135a4cac51312cd) (w 0x129a244c489032e 0x1c1c3a889979146 0x26662b387190d02 0x1b2c17386790da9)))))) (q (q (q (q (q (w 0x4940c5499b856e 0x13bc0d7499d83de 0x26662998998933f 0x26860f7832f06e1) (w 0xb2c488c9110e91 0x40c27783170c5a 0x269639c87489347 0x1602488c9110c59)) (q (w 0x26a620f89a78832 0x25124d5c4ef0c59 0xe4c24e49ad8a2e 0x26c60498182935f) (w 0xf9a4d9c1e90ac9 0x26de22589b580ce 0x12724dcc0930311 0x22dc3a149bb873e))) (q (q (w 0x26fe20a8580937b 0x270e23489c18822 0x16124e2c1230315 0x17b416549c78726) (w 0x272e10985829393 0x1d5c385c7390e15 0x273e30d8652939b 0x1b5e3ab87390dad)) (q (w 0x1b4c39cc15505d1 0x1d4446049d18d02 0x1cc433647518d02 0x27561c2858093a7) (w 0x275e10682490485 0x16042c282810b95 0x9f4140825c93b3 0xccc13549db8b96)))) (q (q (q (w 0x274c37843338646 0x18b24e9c3ed000e 0x18b24eec6790e8a 0x27862b489df918a) (w 0x1b4e34086d305d1 0x12924f1c2b70591 0x14ec2b349e58a66 0x27a62e2858093cf)) (q (w 0x27ae161861f0c09 0xb6a4f6c2b705c9 0x8842c149ef844e 0xa6e14d80c693e3) (w 0x19d24f9c90b0c91 0x1d443a146758cee 0x90e10682428cef 0x14ec3ac89250ac1))) (q (q (w 0x275424749f59182 0x1c36390870c93ab 0x1b941c549f78db2 0xfb4376838b8cd6) (w 0x255608e895493f3 0x27ee19b860f0c91 0x18124fec6110c51 0x43c24849ff8c3a)) (q (w 0x23142b44a0189d2 0x248649085629407 0x1292502c91b0ac5 0x11542b44a0788ea) (w 0x282e4ef85629413 0x9aa506c9090ac5 0x1c1c4564a0f8c46 0x27dc17446818d02))))) (q (q (q (q (w 0x7840a488aa8e0f 0x1a7633f869c9157 0x11642b349f782e6 0x284e082879e9423) (w 0x1242497c92f0e91 0x1c0c50ac62d0bd2 0x1b3c33d867d0e92 0x19b4003467d8d9a)) (q (w 0x1c04248466d8cde 0xb2c3a485ed0cf6 0x2792337c67d0c5a 0x19ee23a84911202) (w 0x1b3616685ed0921 0x158a380c44b13e9 0x1c40b847038a76 0x285e20686288e93))) (q (q (w 0x1b6a50cc0f30929 0x8f413546db8cfe 0x287608589469437 0x18b233fc67f0da1) (w 0x16fc31446778cee 0x287e33e82ca8da3 0x1b0c12f4a218bd6 0x288e2f486288d87)) (q (w 0x1bc41f64a258922 0x289e18d826a8de3 0xc86198832104d5 0x1d1424785e90c59) (w 0x160a198c6790dfe 0x121c4f54a298b92 0x1b2c3a3869493d7 0x28b608582cc9457)))) (q (q (q (w 0x28be0a38343117d 0x284a375c7290dd5 0x3b41624a138216 0x28c60f08a2e858b) (w 0x28ce22a84590ed5 0x125251ac0a7037d 0x279a37fc6790dfe 0x171c2c149e783c2)) (q (w 0x28e60a382ea946f 0x1a5251dc5eb0c91 0x19a40034a3d9232 0xd0c51c466b8cd6) (w 0x29062748490947f 0xe2e003838b0cd1 0x158a334c4e90ac5 0x1c1c2544a4383ce))) (q (q (w 0x16f62de8a0e948b 0x283e2488a3d02d9 0x291e10182071459 0x123a524c14705d1) (w 0x52c0b84a4b870a 0x4f4079816c949b 0x14cc50689e4949f 0x294e30d865494a3)) (q (w 0xb3252ac34311b5 0x1a0438c4a579456 0x296615b82e88d03 0x3cc52dc4d90935) (w 0x297e29a886c94bb 0x23aa530c39f0b09 0x1d1431448eb8686 0x41c0b94a638cf2))))))) (q (q (q (q (q (q (w 0x299e05580d694cb 0xb2c534c5eb0c59 0x19e4365874514d7 0x1a6c4ba82ca8cf3) (w 0x1d1609e82e88d97 0x25d625589090acd 0xf9a536c39f0941 0xe4c24c4a6f8726)) (q (w 0x1fc429987fe94e3 0x27de4fb872294e7 0x29d63a686cf14d5 0x19ea53bc45512e9) (w 0x60233dc10f09d2 0x105c2344a79827a 0x23c253dc0d901a6 0x43c50f48f18686))) (q (q (w 0x11fc25a4a1f862e 0xc1c182860494fb 0x170c18a862a94ff 0x2a0e04b818a9503) (w 0xb7a513c325144d 0x245c1654a858456 0x161420d8582950f 0x2a2e2d588429513)) (q (w 0x287a546c47f0939 0x13d43374a1f89ea 0x24bc3164a8f862e 0x43c27a88e51523) (w 0xaac5134a93862e 0x239254ac36f06d6 0x2a660828a9789ea 0x18e41b585c7068d)))) (q (q (q (w 0xd1a54dc61b0652 0x2a761b58371055e 0x124254fc6010b0d 0x13d42484a919522) (w 0x6440c989529543 0xa5c13d82b28323 0x12c20c9c36f06d6 0x152425842b38a9a)) (q (w 0x121c25b4aa3890a 0xdc413c82e2954b 0x18b4308889284f3 0x24042484aa78cc6) (w 0xcac1354aa9913e 0xe142c34aab863a 0x2abe292856e955b 0x12a2558c0550311))) (q (q (w 0x11d41d388e51202 0x62c01982de9567 0x151444e4ab58252 0x2ae62308578956f) (w 0x14042b94abb8a1e 0x2344e24abd8a92 0x64605e8190957f 0x2b060c480310309)) (q (w 0xdba561c12505c5 0xe8c2cb4ac58522 0x269439b4ac7845e 0x1cca4d2c62d0e6f) (w 0x273444f4ac9916a 0xc401982e29597 0x16b42d28844959b 0x2b462df8586959f))))) (q (q (q (q (w 0x25c24cac6651329 0x2b2c55b49718526 0x1ec2565c1550a8a 0x2b4e07981251542) (w 0x25c256ac0570b2d 0xdc416e82e3057e 0x2b66096849c95af 0x165a56dc60105b5)) (q (w 0x180416f4add8c0e 0x2b8623f8ad895bf 0x15e2571c2970ca9 0x19d40034ae5882a) (w 0x2b9e2a784b28ceb 0x2ba6185833706d5 0x239a575c3bf07c9 0x240b14aed8a9e))) (q (q (w 0x27342534aef8016 0x584008815e939b 0x586285849a82bf 0x9aa578c5290ae5) (w 0x2a82579c32d063e 0x15f42c84af5821e 0x2aa623a8aa895ef 0x1aaa57cc0350939)) (q (w 0xcdc32b46ab8dc6 0x2bee2f5860f05ce 0x161a57ec5c113f1 0x18e257fc6370bf2) (w 0xb7456b85fd0b6e 0x196a56bc32906d6 0x58a32cc6590be2 0x16c14d465b8582)))) (q (q (q (w 0x916106824480b7 0xf3214dc5b90bb9 0x16e42ef43cd86fe 0xf261bf83c88bbb) (w 0x122a1e3c37f078d 0xdf41d0448b8702 0x91e10682468743 0x17821e5c37f0795)) (q (w 0x16dc2e545df8b72 0x8b6105822c8b97 0xb122f0c20d11ed 0x82c4b842c5860a) (w 0x22c609288b091ef 0xe3211cc2050471 0xddc1d9438d86ea 0xec61bb83b08767))) (q (q (w 0x8622bdc5b30af5 0xbc44ce42198406 0x264e041899292e3 0x2a3a4cec5b713b5) (w 0x16bc57e49db821e 0x25961058964951f 0x1a464c2031191 0x19c400346738ce6)) (q (w 0x19c634580e0800f 0x97a070c68d01c1 0x1b0412f468b8d7e 0xbf636e82fc84bf) (w 0xfb2346c6ed07d9 0x1bcc1f646bf8dde 0x1b7637a83ec8d83 0x103a1f6c6f707d9)))))) (q (q (q (q (q (w 0x1bec21a440f8df2 0x131e38884c6886b 0x17ba2bdc7250af5 0x1cbc2f746ed8e5a) (w 0x19c63a986708bdf 0x10d217ec75305f9 0x1d1c26344358ea6 0x1bb63a386ec898f)) (q (w 0x103a344c7290d11 0x1c8434d440f8e52 0x1aa639086a88d37 0x382352c6e30d49) (w 0x1cfc35940e18dc6 0x1a2e39f868a8d67 0x97a346c73f0d19 0x1d0435f425f8e82))) (q (q (w 0x1abe39886ae8d7f 0x1b9a35bc7310d6d 0x1cc42bd46e38e62 0x1e39380068af7) (w 0x19ca360c7270d81 0x1c5c36e46738e2e 0x1a8637086a08dbb 0x6a343c6e10d0d)) (q (w 0xfdc00d46e19062 0xe061c0801a87ef 0x6a1bec37d0035 0x20bc00d46e78f7e) (w 0xdce1b9801a8ddf 0x6a1bfc37f0035 0xfc400d43838706 0xff61fe801a87e3)))) (q (q (q (w 0x6a379c7eb0035 0x207c00d46f59036 0x1be641c801a8def 0x6a37dc83d0035) (w 0x20ac00d47119046 0x1c863c1801a8e2f 0x6a392c8270035 0x1da400d47279006)) (q (w 0x6e3d1801a8e53 0x100200cc0190801 0x3c200472d8f86 0x5600a8400801f) (w 0x1b82200c7db0e59 0x83c16246e18fb6 0x1b9e10086e6858b 0xdca377c7d90ddd))) (q (q (w 0x8441c143738f82 0x826104857a8707 0x1bd22bdc7b90de5 0x1f2c37b46f38f8e) (w 0x1bde3f186f88deb 0x1c4237cc7e50df5 0x1f5438b46fb8f9e 0x1c5e3bd87208e23)) (q (w 0x1c9a390c7d10e49 0x1d8439447258f7a 0x6e3cd801a8e4f 0x2592394c375151d) (w 0x198454d472d85de 0x5400c88348e5f 0xb9a398c887001e 0x1d063ad873f8db6))))) (q (q (q (q (w 0x55415b8343156e 0x152c2a880148e8f 0x1d861a188e08ea7 0x1da611082c105bd) (w 0x1e0e08d812b0af5 0x12ac23e83a90cd9 0x14fc36e47a3894e 0x120c1be47bf8a86)) (q (w 0xae40c786708f87 0x7440c881d4831f 0x23820c8c1d5017e 0xdba3edc2b7150e) (w 0xa7c06947eb8692 0xf416d48038526 0x11e423b89d29037 0x208e51e8494903f))) (q (q (w 0x18fc31d827d12d1 0x19be510866e904f 0x9aa415c61b0cad 0x19b2417c2af0556) (w 0x14b44c648318282 0x113c22983ec9073 0x25962fd84b6907b 0x158a4b4c10102e5)) (q (w 0x107c28f498d8a5e 0xd0c0a388d893a7 0x221c41787729443 0x242c2b14a8f8fbe) (w 0x20e626d852d1072 0x124a54dc2bd05cd 0x18244154afd81e6 0x2c0e01684949603)))) (q (q (q (w 0x5b226dc4db1319 0x124209fc0f9027e 0x1c6448c88e91146 0x1cc2582c5630e36) (w 0x2c042228b078aa6 0xb9a584c60914a6 0x246445b84910bda 0x51c0b686950d26)) (q (w 0x1e00386909617 0x192a20ec41d016d 0xdca348c3430a76 0x126a586c121026a) (w 0x2c4628c8b0f8266 0x24dc584841f0c75 0xed44594b098c36 0x107c28187309627))) (q (q (w 0x2c5630d89370c76 0x12d258bc5151269 0x8cc1744b19827a 0x3c00a86f89637) (w 0x22406d4b1d911e 0x19844154b1f814e 0x2c8e05580d29643 0x1922592c4530ad1)) (q (w 0x1a4526433d867a 0x20c60a58830949b 0xb9a593c07502e1 0x23a446c4b29828e) (w 0x2cae39187190db6 0xc62596c4e70ad1 0x1b7e34683198dbe 0x18a2597c0f30935)))))))) (q (q (q (q (q (q (q (w 0x18543164b318b6a 0x123a188c3111667 0x24da59ac37906ea 0x3cc0b94b378cc2) (w 0x182c1dd84b09673 0x2cc62d78b309677 0x5ca003c0070229 0x1cf208ac06d0212)) (q (w 0xca449b4b3d8d3a 0x3e407a84fa967f 0x1bc4360866d0e2a 0xb842fe863a9683) (w 0x16c43224b438652 0xeec2c845b18b6a 0x2d1e23f849e968b 0x14dc2b3842d0c89))) (q (q (w 0x2c3e23f8b0e9693 0x24aa5a5c04106f9 0x92c1744b4d88fe 0x2d4607981ba969f) (w 0x12ca5a5c20b1695 0x148a5a9c13d0a52 0xdfa5aac49d0832 0x10244504b578032)) (q (w 0x1a5c0b84b59880a 0x3c00a86fa96b7 0x26ba5aec8670032 0x141c3984b5f8242) (w 0x23a43244b618a36 0x2d9623f8b3a96c7 0x23025b3c3bb07c9 0x4543364b698dae)))) (q (q (q (w 0x1bc208aca4d027e 0x2c72296c5370a5a 0x5a2526c88f0032 0x2c2a58ec6d90d36) (w 0x139c2b14b6b820a 0x83c10582da96db 0x2dc62fe82de96df 0x5cc5b9c6970acd)) (q (w 0xed41de8b5696eb 0x2dde41e856896af 0x23ca5bcc12106fd 0xa7412148f388fe) (w 0xf72121c5970b22 0x12725bdc3e5006a 0x246c2484b7d8242 0x206c16e4b7f8ac6))) (q (q (w 0x2e0615085dc9037 0xf7a5c1cb01139e 0x118c1ef4b8580a6 0x2e262438380970f) (w 0x2e2e2b1890b0c89 0x6fa5c6c6110c89 0x10ec2ef4b8f815a 0x2e4e0828aa09723)) (q (w 0xba25cacb351039 0x1b0c3398831046e 0x1c7c2b14b978d8a 0x2e6e29c85669733) (w 0x18325cec5530961 0x2e8648c8b9f8e6a 0x11041e44ba3966a 0x2e9e07481a0974b))))) (q (q (q (q (w 0x14825d4c4550ac1 0x15da290c52707e6 0x2bbc09d452788b6 0x234094818a9757) (w 0xd1c1928278975b 0x199456b42798cc6 0x2ec628584a0975f 0x12dc2a680570791)) (q (w 0x15456a4bb3896a 0x84c33f82ce95ab 0x23164628564976b 0x129a5dbc5e9094d) (w 0x1d52484c5631212 0x277644d861113ba 0x282a5dcc4ef062e 0x2bd418b8bbb8bd2))) (q (q (w 0x139c2b1871b1232 0x2efe3308a52977b 0xe025e0c6871079 0xe145684bc38102) (w 0x12d421f83c895a3 0x2f1e2e7864a978b 0x1fd25e4c155113d 0x62a5e5c7ed0b46)) (q (w 0x24225e6c18500a6 0x1612505ca0b0bd2 0x112c1f04bcf95be 0x280e501862e97a3) (w 0x2aa25e9c5f30b09 0x15fc24f4bd582aa 0xb742fe86030c7a 0x2f5e2be85828aff)))) (q (q (q (w 0x12da5ecc57d0b01 0xe4c2504bdb88fe 0x4d4090857a97bb 0x2f861d384aa97bf) (w 0x2f8e197851911f9 0x129a4f9c9f30ac5 0x17443224be5829e 0x50c0a6867497cf)) (q (w 0x2fa637883ed0f46 0x27ba5f5c47f0931 0x142c31f49ef864a 0x14ac23d890897db) (w 0x23ec3234bef89ba 0x2e1425c4bf18c22 0x125c284801508b6 0x12425c2c3bd09fa))) (q (q (w 0xb92261c4bf0986 0x12a25f9c205040e 0x2b243064bf5829e 0xddc5fbcbf51593) (w 0x42c4c34bf986f2 0x123a5fdc37506f2 0x184441b4bfd9742 0x2ffe33186651076)) (q (w 0x22dc3994c018ae6 0x30161738c038c1a 0xb2a603c57d0c09 0x57425a4c09856e) (w 0x303607484b49817 0x303e24c803f0935 0x5b2411c82302d9 0x139c59a4c118d3a)))))) (q (q (q (q (q (w 0xb741608b4a9827 0x40c0b64b4b85c6 0x4142748494982b 0x30660728372982f) (w 0x306e1bc837717e9 0xb2a60ec4f51669 0x43c500897792ee 0x19fc59782ca983f)) (q (w 0x2cbe15b860d0e7a 0x207260cc12b1831 0xcbc3d08c1f165e 0x2cbe15b83790616) (w 0x284260fcc190935 0x14ec3b38c2183c6 0x65c0df8373014e 0x124c3d080f303de))) (q (q (w 0x1cec48c89251402 0x307c40e860d0e6a 0xde459788fd1076 0x20dc26784d306ea) (w 0xb041158372965f 0xdca611c2dd05c6 0xca461181190252 0x20dc597880105e2)) (q (w 0x308e5d08c12965f 0x2cbc6118c1f1039 0x2422597c4d3099e 0x55460fc53503ba) (w 0x309e399860c984b 0xde46008c298e56 0x22d44774c2b86f6 0x30aa616c60d0e66)))) (q (q (q (w 0x2cbc41281fd056e 0x30be26884cf1066 0x30c626784d10ae5 0x2e8460e4c3383fa) (w 0x1cac15a88b10f42 0x309c308837b06f2 0x20ec41b88ff103a 0x200461986630cca)) (q (w 0x134c5978825185e 0xb82597c833099e 0xe401d85cb153e 0x26541b981bf015e) (w 0x1e840cb832703ee 0x246424980f3020a 0xdd41bc860d0e6a 0xe626784d507e6))) (q (q (w 0x126a057cbf91041 0xe44cac81d161a 0x4da01cc4cf09a6 0x126c24c80e5007e) (w 0x305254fc4cf09a6 0x7dc34e87a1028e 0x1834615873d03ae 0xe542504c1d856e)) (q (w 0x30744004c2f8262 0x20cc26784d10072 0x126a01ccb2f0f02 0x134c0cb83730262) (w 0x2bea54fca9f099e 0x30763048afb828e 0x2072619c5a71031 0x1e041638bfb153e))))) (q (q (q (q (w 0x20ea54fc833165e 0x265260ec611183a 0x265626784d31846 0x51c1a1853b03a1) (w 0x20ec306873d0d56 0x20044ca8837120e 0x784267818d153e 0x2cbc3c08039104a)) (q (w 0xddc47640399066 0x1ccc45a88ed86f2 0x208454fc60d132b 0x30d60498766965f) (w 0x164261bcac90951 0x30e630385d5076e 0x2b242524c3b8afa 0x8841714c3d8a52))) (q (q (w 0x168c4144c3f85e6 0x310e0f8819a9883 0x15c2622c0f3130d 0x2d12623c54d08b6) (w 0x31262be8b458c16 0x12a2625c59d1051 0x1fa2626c37906ee 0x31460458c4f8b5a)) (q (w 0x2072629c8ed1041 0x154432c4c559746 0x23b44808b3498af 0x310c0778c0c9203) (w 0x20842a786090aee 0x3c1b94c0d9202 0x13645d14c438032 0xe5c1ef4ba3903a)))) (q (q (q (w 0x12741c98c3298b3 0x2406480882098b7 0x31761808327033d 0x67262fc73b0c19) (w 0x239c41d4c618602 0x24942b185290a76 0x2482631c60d0e76 0x209463188210a6a)) (q (w 0xddc0c281d703fa 0x3a407784d906f2 0x3146628881898c7 0x3142632c1ef0335) (w 0xdcc632818b011a 0xe45d18c1918c6 0x318e30584b69747 0x182c1dd857d0485))) (q (q (w 0x16b42d288191052 0x2e8c17a8c678fd2 0x31a62d487e89747 0x18fa5d1cba3165d) (w 0x258c4104c6b865e 0x61a4cacc19132a 0x2340c54c19812e 0x2e52636c37318ca)) (q (w 0x7bc41287a109d2 0x3142637c81d03fa 0x62c074837318da 0x182c4954c51830a) (w 0x30062a78c009257 0x1984636c32f0c75 0x31ce633882098e3 0x22d462882f511da))))))) (q (q (q (q (q (q (w 0x2e8c4ca8c6f0e66 0x2bf439a89190072 0x1cd448c8995103a 0x18345d1837506f2) (w 0x104421c8c42932b 0x7f42bc85730942 0xbbc1714afd905a 0x2fe46394ba38442)) (q (w 0x31464ca87810442 0x317417082bf0341 0x319a639c03918a2 0x31cc07682df05de) (w 0x26543c080af18a2 0x319c177881a81db 0xc1445a8bf51042 0x4bc249819f0dfa))) (q (q (w 0x2c341b98c5d103a 0xddc07680f301ca 0x1e0401c837506f2 0x146431e40ed932a) (w 0x186c1968638860b 0x51c19b82e68c7b 0x18f62e3863c9037 0x6418085150c75)) (q (w 0x2c042aa819d0336 0x186c31e8be3068e 0x2c0641687c10cc2 0x30a2628cc610c75) (w 0x31761bd83790c1e 0x92c630c6af0431 0x190c05189ed0d0a 0x158c2b483130196)))) (q (q (q (w 0x24940b982cb034e 0x1a7433f86a50dda 0x1cf439a873b0db6 0x20940f3860d12c2) (w 0xde462884d90a16 0x6341f5837b000a 0x2fe44108b011076 0x207462e87a10206)) (q (w 0x312a002c2b717f6 0x169c09e88191256 0x183439e869d02da 0x14332882503ce) (w 0x207423f87a10206 0x165fc882117f6 0x32e072813106e5 0x11fc00285190936))) (q (q (w 0x2fe44108bfb103a 0x32c23f8c5a800b 0xb2a065cbf91042 0x1e84081831712be) (w 0x207400288370196 0x3b440082b717f6 0x164ca87810072 0x1c3a01ccba11541)) (q (w 0x15f44e340cb8e7e 0x69e1c9858881db 0x12da1f5c45f0aed 0x2ca2321c4b5087e) (w 0x1b6c4704685856e 0x1600288328e7f 0x265624d84190939 0x22ca580cb550935))))) (q (q (q (q (w 0x7842b14b558782 0xc1c18186569897 0x314615b86ec860f 0x1b6c62ec3430d09) (w 0xde415b85ef18cf 0x15d22f7c61106f6 0x14242504c7383ee 0x12c403084b498eb)) (q (w 0xf0e1e184b298ef 0x31e600885130335 0x177a63dc6a90db1 0x165c2c88241088a) (w 0x31fe21c801498fb 0x124a640c05f096d 0x320e1ba83790216 0x5c2642c60f0dd9))) (q (q (w 0x2e0432b4c8780e6 0xe4c2c04b818ca6 0x322e0a781709913 0x20ea646ca9f1065) (w 0x545898c8f8a76 0x126c26c84cf0ac6 0x324623f882d132a 0x20ea649c47f162d)) (q (w 0x66a64ac6610686 0x12644d784d1036a 0x207423f839318ee 0x20dc3338c230c12) (w 0x20cc2ae8011192a 0x1cca0dac8331866 0x74264ac60d0ea2 0x182463b852903c2)))) (q (q (q (w 0x1aac47488c11076 0x207439e873308fe 0x1a9a460cc230c1a 0x78429d81d1123e) (w 0x247e2f58c048d4f 0x20dc33086a71075 0x140c681b51182 0x20cc3c08c8d1042)) (q (w 0x187c26a819e836b 0x1e040a381b4833f 0x1a9e093896c836b 0x31140c148c188fe) (w 0x1344632837506f2 0x20641de80810966 0x30160ad80110b4e 0xef425984d10335))) (q (q (w 0x23046198c978022 0x32660ad8c05103a 0x326e0c18363030d 0xdec1bc82b71851) (w 0x6142678c649853 0xbc423f812d11fe 0x23fc611881c91ff 0x20dc3088c291002)) (q (w 0x56c41980111932 0x325a64cc83b1042 0x325e23f815b0d4e 0x206264ec3170595) (w 0x12dc1de83c51882 0x3106304815b08fe 0x3104602cc051039 0x323441081b51932)))))) (q (q (q (q (q (w 0x1e820dac833000a 0x2cd426c84e918da 0x186c30687351232 0x66a620cc23106e) (w 0x15c2688c650d8e 0x207423f84b711ce 0x56c00886091882 0x20dc64b8c328d8f)) (q (w 0x23fc4008c290c22 0x1b1c41d815b0022 0x6d44198005180a 0x2472363c833165e) (w 0x22d460d8821077a 0x2fac41048ff8e32 0x30162b184d917f2 0x1a740338b39135d))) (q (q (w 0x208439188ff08fe 0xe4c0f08bf9180a 0x23fe3c085a71032 0x18245f183070331) (w 0x1b6c60e8837191e 0x44614860d0e7a 0x78464843078a52 0x12ca59cc1331866)) (q (w 0x20641de8c91149e 0x2ce43d081e70b4e 0x1cf439d869d124a 0x14a418388010c1a) (w 0xc1e3c088ff015e 0x135630f84d50341 0x246459a84d912ce 0x2fec30688010e6a)))) (q (q (q (w 0x23fe61188370022 0x18ec31c84cf13a5 0x1c1435281ab0616 0x305c0f384e9020a) (w 0xdd447f87a1033e 0x20dc2ae8011031a 0x1e04183881d1846 0x20cc0da86c7000a)) (q (w 0xc1e00884d4836b 0xf8a26ac3010331 0x135431d46c7877e 0x2bc425244d58cca) (w 0xde41bb8733116a 0x15f411f8adc91ff 0x106c63f49d3877e 0x293e31b85790ae6))) (q (q (w 0x144c19783070c75 0x67c26a43078cca 0x133c63c419f8022 0x31da0cfc307033e) (w 0x18ea183c5f10bf6 0x67c00244d58366 0xb9a0cfc1b5104a 0x18fa0e8c1d118f6)) (q (w 0x7f42b94add95ca 0x3cc4d74ae58cca 0x2cd61798c6895e3 0x208259cc07f189d) (w 0x301609e815b189a 0x1e8460dc2b71939 0x207409681271002 0x1c2433f89190926))))) (q (q (q (q (w 0x62c60280f30e1e 0x16b43f482f50312 0x7f41ba83791672 0xcdc180836a9673) (w 0x62409e82e70332 0xbd46344c058022 0x184441d8663180a 0xb2c36488b70e56)) (q (w 0x20043d082b7062e 0xde4079812d024e 0x206404081fd06f6 0x11843a94c059672) (w 0x143460ec8a50ae6 0x20ec3318c310336 0xbc441088010e8e 0x30140c1818b02b6))) (q (q (w 0x2040fe8011105a 0x3072602cb391032 0x116c00a4c1d8cc6 0x307426c8511181a) (w 0x7f441686631862 0x20ec3088c28981b 0x2044b88801181a 0x301440e8b391032)) (q (w 0x60c178813a981b 0x56c4804c318312 0x30343d084f51862 0x20640408c05103a) (w 0x2400881fd1672 0x4140ec88229203 0x2ce609e837509ea 0x66c23f84cf14e1)))) (q (q (q (w 0x2ce440e801102be 0x209448087810f42 0x20cc0cf8837036a 0x262c0574b39800a) (w 0x1e040088b390336 0x20940cf88371202 0x2be0028833036a 0x14a41a188fb1135)) (q (w 0xef449d84b31076 0x24043c08bf91042 0x20042f7883a8337 0x20b42868b0f183a) (w 0xe441ef45ef83ee 0x54587c46111f7 0x246424784d9188e 0xde4416860d0e6a))) (q (q (w 0x7dc2f7881d06ea 0x173c5f845ef906e 0x20ec4148b398686 0x133c63b8c1d0c16) (w 0x57c2f784d309a2 0x7dc4808781105a 0x2bc0cd805300c2 0x6d4412819f106e)) (q (w 0x317a002c0051066 0x66e0b880af8d36 0x67e26c850d1729 0x1641980051865) (w 0x6ea0dac3271745 0x20043d081f7064e 0x320c26c80f3020a 0xdd41bc8b950926))))))))) (q (q (q (q (q (q (q (q (w 0x3cc4c445ef903a 0x24060968bdc9053 0x17be39a89190bdd 0x3c2602c1471821) (w 0x56408c82c1090e 0x12e44c58014981b 0x3046241849a9317 0x310a60ec1fd0f01)) (q (w 0xf0a620c82d002a 0x2c3c4c543c382b6 0x262e040815b077a 0x172a587c82d165e) (w 0x311e2c48c43850a 0x135a626c45b07cd 0x161462385f909fe 0xdcc094822b0086))) (q (q (w 0x1460684850a92 0x311e5878c4d1882 0x1614627c22118d1 0xf8c62383cd0afa) (w 0xf9a623cb0f189a 0x311e6238c4d88c2 0xb046278b3505bd 0x311c1cb83730232)) (q (w 0x120c4d74b0f961e 0x2c3c04b8c68966b 0x142f7860c961f 0x15f42c245ef891a) (w 0x2c3c2f78780988f 0x11fc5c284988bdf 0x2e145fb8820970b 0xde44168377161a)))) (q (q (q (w 0x14242ff89d8961b 0x2c3425089af1762 0x1e042f7881d0726 0x263a2f7c82d161e) (w 0x51c0b6498f8a92 0x17be2f78c32961b 0x20741ba83791889 0x31042a48820961f)) (q (w 0x14a420b8439094a 0xde41bb85730af2 0x1ccc41d88b50cc6 0x20dc614860d0c22) (w 0x140dd81b9065e 0x6e62f78b0f1002 0x67e0dc8ba1033d 0xdd41bc810f130d))) (q (q (w 0x1e840fb819e8373 0x17bc400881d0372 0x20dc4608780833f 0x20ec1a186110d0a) (w 0x22d425288210a9e 0x183439e87330db6 0xddc61585291852 0x67c28682b706f2)) (q (w 0x23060fb85ef1002 0x261e21c843b0cb1 0x3cc620848102c1 0xc2c1a382cb130e) (w 0x238c4828283082a 0x2082587c82d0f82 0x1e040fe88ff1802 0x20dc18b82cb0206))))) (q (q (q (q (w 0x1cf433f82b7161e 0x7f45278afc91ff 0x12840b087810902 0xc2c16580f30206) (w 0x20ec30888370c76 0x183c15b882d11fe 0x1834614873d0cfe 0xd0c3428c1c905b)) (q (w 0x23b4410854f1076 0x1b6c41685790ade 0x183439988b50e7a 0x23043d0819f17fe) (w 0x20b62f788011852 0x15da47fc45b1865 0x1e040fe88ff17fe 0xb2c41d81030aa2))) (q (q (w 0x20dc62083170c22 0x20b428584fd0a12 0x30a4306873d0cfe 0xadc0cf88c10f42) (w 0xf920cfc5ef1002 0x17ec31b45ef812e 0x104420a8499105b 0x23fe04683de9183)) (q (w 0x15e2527c1fd0aed 0xa0c2e54afd83fa 0x67e0cf8832961f 0xdca5c2c48518ed) (w 0x7ec2354bf78236 0x276e30889da97ff 0x192a600c4871255 0x49c4b1490d921a)))) (q (q (q (w 0x30ae15b88f4983b 0x26de0b989b70ad1 0x126407984d903c2 0x11fc34e8925135e) (w 0x208439e873b0726 0x308c5fc860d103a 0x67c41285a71032 0x146424c4c339066)) (q (w 0x169c40c839308fe 0x2fe44108c33106e 0x13645a84c459066 0x311440e8b950926) (w 0x75c0f387a1065e 0x20dc002837506f2 0x183439a89191866 0x2d46419819f104a))) (q (q (w 0x1fa43b381470e91 0xcd40dd8ba303e6 0x136440080f30f42 0x2e545fd8493182e) (w 0x141ba8379103a 0x1cf434e8c33106e 0x209430687351232 0x2e565a88833033e)) (q (w 0x126407984d9136d 0x2e541c9847f093a 0x1cec34e892516a2 0x2fe430688210e7a) (w 0x67c41285a71032 0x14a42b349b79066 0xfdc04083e296a3 0xe4c4d7812b0236)))))) (q (q (q (q (q (w 0x1f042d38819076a 0x11fc4db87811066 0x2e5628a85031882 0xcc5fccbf7135d) (w 0xf741f385ff0772 0x2fee1c985810b12 0x26bc019808117ed 0x162421b85ff07c6)) (q (w 0x2fde1c98bfb0b02 0x20404688d117f1 0xf741f184390876 0x8b44e34bf98726) (w 0x2b642f98097011a 0x10dc468865307ce 0x186c5fc843f0882 0x2fe65fb85c70726))) (q (q (w 0x1d9c049845d07cd 0x2fe441d8a5103d2 0xddc1c98bf70c62 0x169c40c84d906f2) (w 0x14643d08b951042 0x209428a85031882 0x26dc3c08833033e 0x294623f89ae8ecf)) (q (w 0x2045cac43907bd 0xdca5fbc15b0966 0x26ea1b9c15b02b2 0x182425a83730256) (w 0x1e042948c5308fe 0x183439988b5136e 0x20cc61486111076 0x116461a83e686e7)))) (q (q (q (w 0xe4c1b985610896 0x67c41285a71032 0x249426c89b70f02 0x1d9c41b860d0e76) (w 0x316c41943739066 0x26dc3c0847f025a 0x183439988b518a6 0xdce1b988011066)) (q (w 0x12c23b3c5350ac5 0x2ff440e4bf98792 0xdd41bc84d906e6 0x8fc12c43739066) (w 0x2ff62d3883297f7 0xdcc614c47f14e1 0x209441b8c23103a 0x2ff440c8833033e))) (q (q (w 0x3152597c833165e 0x67c412848d09d2 0x4b44b1419f9066 0x31bc19781ba904b) (w 0x1cd448c849301e6 0xde40dc860d0f42 0x30a440e800506ea 0x169c40c89b70f02)) (q (w 0x32344108b2f1066 0x30fc634400586e6 0x67c3d08335024a 0x30a440e80051002) (w 0x169c40c89b70f02 0x32344108b2f1066 0x121425a400586e6 0x6e608d8b34833f))))) (q (q (q (q (w 0x12621b9c0810311 0x197c47147818a16 0x4b416f47a18a16 0xd401f8186936f) (w 0x15661f98558965f 0x2ff6110811905bd 0xba2611c0970311 0x6437a4c3391ba)) (q (w 0x30d642c8015001e 0x12cc25a83c51711 0x48c37a4b898c16 0xa5c2ef4c41822e) (w 0x88415f82da988b 0x25061548940989f 0x281261bc475186d 0x314e2748a0103ba))) (q (q (w 0x2d3262ac6070b21 0xd044a94b4d8c16 0x1041164c5b8676 0x2e2e3088b8a98bf) (w 0x319607f81110ce9 0x1c5a634c4e70661 0x1e4400780150032 0x13fc242898e98df)) (q (w 0x116c2308014931f 0x53c46e82e698f3 0x9aa63dc8b5116e 0x18ec31b828305fe) (w 0x31fe0ec8c1485ff 0x320e01e803104a5 0x2e7630484851739 0x26ae30883171355)))) (q (q (q (w 0x323622b81e30acd 0x11d40a48ac9094d 0x24d62848934991f 0x1abc0ab8b1b0431) (w 0x2c6e36286c30ce6 0x1772648c2750c5d 0xb2264bc2a30892 0x230c4b983151922)) (q (w 0xba402784a89923 0x1cf439986db116a 0x10a41d84c9982ae 0x327e16086e6993b) (w 0x227a650c533132d 0x23840aa86d90e1a 0x329634d81729947 0x329e08c81290dcd))) (q (q (w 0x192057c0af02d9 0x29443e44ca98746 0x32b60f0816c9957 0x5ca498c931094d) (w 0x180c16f4caf80e2 0xccc6538b4a9963 0x9642c2823d047e 0x16a43db4ca78afa)) (q (w 0x5400c86e69967 0x1c1c2534cb5801e 0x32de29a889e8e0f 0x300c10382051491) (w 0x1f7465dc7791973 0x32fe2ff89c6997b 0x2e8a65ec2f11979 0x18343ee4cc1825a))))))) (q (q (q (q (q (q (w 0x25c1108ca69987 0x16743e287b70fa6 0x1f5c10085a70b52 0x1f7465d8cbd0fba) (w 0x32ee20d83a0994f 0x1ce265ec1fd06dd 0x62a662c207040a 0x19c5e84cc7825a)) (q (w 0x332627388e497a3 0x2ea2665c6070cad 0x169c3ee4ccd89ce 0x33462228014999f) (w 0x327a669c5a70f89 0x8f451382db159a 0x80412a825d047e 0x172a64fc2ef0fae))) (q (q (w 0x161464f8391055a 0x329c2be82210b06 0x1f7264fcccf0f8a 0x327e64f87b70b52) (w 0x313a5afc48316bd 0x1f72653c2ef0636 0x327c3e98cd58b3a 0xb3c18b8798993f)) (q (w 0x80c10380f3024e 0x1f1266bcc9f0f76 0x335e4b98cd7135e 0x1d9a66cc393093d) (w 0x33764928cdb83c2 0x96a66fc22304b9 0x257c5234ce18562 0x2582671c7dd148f)))) (q (q (q (w 0x339664f87bb0406 0xb22592c4e51649 0x1ccc6614ce792be 0x15e2662ccc5116e) (w 0x101c27d4ce98872 0x10a42f489e499d7 0x112c2b34b499692 0x33be273866e99db)) (q (w 0x33c617a808b0315 0xf8a65ac7d71969 0x3002679c397011a 0x12146684c0182b2) (w 0x2b5449584b312de 0x33cc60086e702b6 0x182c2be83bb0b22 0x1b9e66287cd0fae))) (q (q (w 0x1f74373859d0fa5 0x81c10287448dcf 0x1b9c66787c4840b 0x81660182048dcf) (w 0x1f22020c0410741 0x1eec3ee8519148e 0xc2c6734745993e 0x1eec3ee8203040e)) (q (w 0x17642c84c03993e 0x17141358cb50782 0x1f4c601863f0b8e 0x17e430f861d19aa) (w 0x1f343eb82010be2 0x1b9c3bc8745198a 0x804601863a8403 0x80637387790e8a))))) (q (q (q (q (w 0x8043cc810319c9 0x1eec3ee86e70ef2 0x143c56e4201993e 0x1d1623f81608bb3) (w 0x2c02100c2010fc1 0x32e43ee47d38256 0x1f2423f8cd68faf 0xb223f0ccc50f9a)) (q (w 0x1b6c33f8bf315d2 0x80c103860d0e7a 0x2b763ee8c9f0f76 0x2b72102c2050fb9) (w 0xbd46594add83de 0x1eec50f879915ba 0x1f741008207193e 0x1e6452387788f33))) (q (q (w 0x1e663ee8c9f0f76 0x330c39a85a70fc1 0x1f5c3bc87dd0402 0x1cd466142018f32) (w 0x338c3dd479992e6 0x25c64d47d7993e 0x1de41028ccf0f8a 0x80c4b080f30fae)) (q (w 0x1f7464f87bb0402 0x3cc66287cd1956 0x1eec1038203059a 0x1f746698799193e) (w 0x339423f8af08403 0x1f143bc87d70f92 0x8043db85ad0dce 0x80666287cd0fba)))) (q (q (q (w 0x310a101c37b0411 0x198431e42058846 0x82620988c0840f 0x63a1bdc2f317f9) (w 0x1984396418f81f6 0x1b9e3048b828c7b 0x11be23883ef08dd 0x11c62ca85f30b31)) (q (w 0x2d621bdc2c106f5 0x2543b9459589e2 0x20c41a45998ff6 0x38c552472d8ff6) (w 0x1e665678bca8ef3 0x273a1c5c2010715 0x141c4b347b78cbe 0x106c31f47bb8c3a))) (q (q (w 0x22dc45a8c328f8b 0x1f3609087688f93 0x1f5e0b688d3113d 0x17b4316892f1541) (w 0x53c0b747dd8bd6 0x230614b8b908fc3 0x4ea469c143094d 0x2de2497c0110012)) (q (w 0x121425d4967826a 0x13842474a478c12 0x80433a838b07da 0x13c450b848e954b) (w 0x61250bc8c31232 0x4640c242f385e6 0x7f40c54acf82b2 0x2ba6102804295bb)))))) (q (q (q (q (q (w 0x2b7c194839f0b0e 0x4b4045821f05c6 0x148c24f421f85e2 0x2bc61f883fd06fa) (w 0x181252fc53b14bd 0x1ec2326c64f0c9a 0xd0c4cb464f89de 0x94a5acc1550a8a)) (q (w 0x1fc4a0826b0476 0xb045808af107fe 0x88416f820f0c06 0xc94194831b064e) (w 0x87c178812d1982 0x7740f1875e843f 0x2de6674857295e3 0x18325c1c5e917cd))) (q (q (w 0x18c25949a5934a 0x15c2594b9180be 0xeec5514bcb80a6 0x14f43224aa38c16) (w 0x14fc253453d8c2e 0x1ba41d8453f8292 0x119422f800e97cf 0x2ff62e3863697e7)) (q (w 0x158a601c5ff093d 0x19aa621c567080e 0x80440f466b8402 0x19d61008674903f) (w 0x19ca336c2010cd9 0x80436246738402 0x64610081908d8b 0x1b0a0d4c2010351)))) (q (q (q (w 0x80434546c38402 0x97e100825e8d17 0x254a3d1c2010f45 0x80408a49538402) (w 0x2d061008b40822b 0x20c2003c201000d 0x8045cb48318402 0x2fa61008be8972f)) (q (w 0x319262dc20118b5 0x80458d4c658402 0x2c6e26485568403 0x326e08b81231069) (w 0x327e33986b90471 0x33ac360c6c10e29 0x210407688628e2b 0x32ce04882529957))) (q (q (w 0x1de03b866b0d05 0x1a0e10c86730d61 0x1c8265ac14f0fad 0x21cc00c800f002a) (w 0x330633a83ec9973 0x20ac2ea84c918dd 0x107c3308607177e 0x330e1948b37120e)) (q (w 0x1e34662c59d0f25 0x81c1a34cc39986 0x1e463bd87911986 0x1f12661c33711c1) (w 0x76451747c58832 0x1e94427883f199f 0x42c08187a699a3 0xa1414181be99a7))))) (q (q (q (q (w 0x286e1068a1a99ab 0x335e0ad8bcb0305 0x56c5c88bcb1225 0x1a3438984f89227) (w 0xb2c01486829723 0x2a406946838592 0x1622671c085105e 0xbc45d642298452)) (q (w 0x2fc414689ec99cb 0x13c42708c5b12a6 0x165a5f8c315061e 0x182c11f8ce7878a) (w 0x14c429586f099d3 0x13d40878a6a99d7 0x2d2535c8c312e6 0xe1c6604285850a))) (q (q (w 0xd401f818a99e7 0x4ac25043a18742 0xc41ef4cf5872a 0x127a67bc3950942) (w 0x53c1734cf9826a 0x1c1436d8cfb856e 0x24643664cfd866e 0x1b3639e87350cfe)) (q (w 0x212267fc0b3036d 0x1042c14d018b4e 0x16ec2db83f50b02 0x340e11785928083) (w 0x1364273863f1115 0x16dc644488b8b6e 0x34166808c898b76 0x1642683c0f3128d)))) (q (q (q (w 0xec2684c59300c6 0x1fe21d8c6f10dc6 0x62a685c5a50442 0x27b2686c18901c6) (w 0x8d451c4d0f846a 0x233e30888ce9473 0x5c251cc8b71471 0x42c0b74d1183be)) (q (w 0x184429d86449a27 0x170c4a94d158b9e 0x34660958adc9a2f 0x216268dc59d110d) (w 0x181c32a4d1d9912 0x22d44748b589a3f 0x1834690c73316b3 0x34960a787c89a47))) (q (q (w 0x349e39e86db147d 0x2f9a694c14f0955 0x169c4434be78cea 0x53c61b8d1c9a57) (w 0x17b45fa4d2d8746 0x34b42c84d2f85d2 0x16e42dd8b4510ce 0x181c5ac888e9a5b)) (q (w 0x2d1443388871a5a 0x16e42dd8d2b1092 0xffc6378d1b10fa 0x221c61383f507f6) (w 0x16ec2db8580911f 0xd6c4458cb89a57 0x3cc0c581fd06ca 0x34ac1c28493091e)))))))) (q (q (q (q (q (q (q (w 0x322442c82f5012e 0xfd41fd83ff111e 0xfd6306888686cb 0x16021fdcb451091) (w 0x219a1ffc58318be 0x21645a2836508ea 0x16a468288490ff2 0xfd439a89190b4e)) (q (w 0x16ec68d887d110e 0x48c0c043658b72 0x21260a884a687eb 0x2ac242cc607177d) (w 0x46c0c3488b80be 0x3941bf4ab182b2 0x10ac6604bbf807e 0x16ec2db89f098bf))) (q (q (w 0x23a451d82e48b6f 0x27c639e87330db6 0x303a644c47f0f01 0x1b82682c50b08fe) (w 0x19d43744d2b807a 0x34c608b86e09a5b 0x34ce30984e10c51 0xb6a69ac1491151)) (q (w 0x18c6404d378bee 0x34e61c983de9903 0x275269dc6110c55 0x4b416e49d59232) (w 0x16de2db87f89a7b 0x34fe22a85330ac1 0x1d026a0c1270309 0x1e40c4474191ba)))) (q (q (q (w 0x351636b88ce9a87 0xf226a3c10b0cdd 0x14cc6944d4980ba 0x10a45c184a49a53) (w 0x353608a86f09a97 0x19b26a7c2c705ed 0x2db2119c6c30466 0x137441e4d5183c2)) (q (w 0x26226a9c5630ace 0x13bc5214d55870a 0x139627285689487 0x53c02580491a5d) (w 0x8e412f86b49a5f 0x19942898c6a9aaf 0x29b60988a6c98d7 0x16da6acc91f1349))) (q (q (w 0x221a2dbc8870b52 0x34ac12e4d5b8b52 0x25c54189931a1a 0x7f468d887d06ca) (w 0x1fe444782f510e6 0x21ce4438d011ab6 0x3624c9c12505e5 0x55c3364d1b8126)) (q (w 0x35760aa87c89a57 0x35026afc12b030d 0x48c6984d4183de 0x264c4474d31911e) (w 0x97410989609327 0xd940798d3100fe 0x61444782f5110e 0xbd40f789931022))))) (q (q (q (q (w 0x223c6ad89938ff2 0x356e29a8c529a63 0x21cc23a87af1022 0x16de4338d310b6e) (w 0x16942d683fb10f9 0xfee44385bb0b72 0x91a3d7c88f1326 0x97443e8d0b125e)) (q (w 0x25c5a28c1904b6 0xd942dd82690b72 0xfec3fc82f5110e 0x16dc3d78041111e) (w 0x14d42534041891a 0x4f43068733116a 0x21cc44384750082 0x22c17a8cde84d3))) (q (q (w 0x56c0ac87f90dc2 0x104134886707f6 0x340468e888f06ca 0x34b464e4041910e) (w 0xd9664e84a484d3 0xe2a1fdc22f0b2d 0x27e22dbc02507a2 0x5bc217802507a2)) (q (w 0x102c44f84c30952 0xf4623a84910926 0x144c2b944c38292 0xdc22dcc1f70cca) (w 0x1e5a2ddc3290cca 0x1b863bf87950f22 0xdaa3d7c61b18e1 0x1caa3fcc63b13f6)))) (q (q (q (w 0x16ea395c5b50b66 0xcf2408c2f103fa 0x185c1f6433d8c32 0x10c632586490862) (w 0x185e15b82151191 0x186630c82f90c91 0x1244249840b0715 0x1e5457988fc8c97)) (q (w 0xb8a433c0410ef6 0x199443c487385e2 0x9f41b3487d8cc2 0x223e2fc8580910f) (w 0x232630385d70f6d 0xdaa497c1511535 0x10417881fd04f2 0x27ee2e3822c9327))) (q (q (w 0x9aa1a3c041068d 0x10431e426b8082 0xc8602083208c7b 0x289a4ecc04113b1) (w 0x1045554a278082 0x1cbe020872e9537 0x2bca47bc04111ed 0x1041994aab8082)) (q (w 0x2a560208a948667 0x2a72007c041001d 0x1044134a9d8082 0x20be020882e904f) (w 0x6200ac0410029 0x1043a940198082 0x9e602082788ea7 0x262a579c04116ad)))))) (q (q (q (q (q (w 0x10417f498b8082 0x2506020894085ff 0x2fca5a2c04118f1 0x1046714b578082) (w 0x1060208a1a97e7 0x289a444cb311111 0x7f44c9836f052e 0x1eaa50dc66305e2)) (q (w 0x15ca60cc1ef03fa 0x3c3924c7183ee 0xc66345831898f3 0x3276230845b1499) (w 0xd1a66fc2b71931 0xdbc1b88ce3864a 0x289c1a3836a9a03 0x340668082a9055a))) (q (q (w 0x1e2c08281b50f55 0x5463c41b581e6 0xab41a34d0b8032 0xb7a68ec36b06e2) (w 0x103a696c20f0416 0x16e4509440f8142 0x2502698c10b1016 0xb8c16e863d057e)) (q (w 0x15ea31ec32916de 0xdba6b0c00f0032 0xc7c6b1c3471282 0x35963308d1d065a) (w 0x16ee2dd8ca71281 0xb225e7c221179d 0x42c4054d678bd6 0x359c3164d698f16)))) (q (q (q (w 0x35ae2e28c6e9acf 0x1dfa6b6c23b04b1 0x35be5098777021e 0x34026b8c221188d) (w 0x4f461b4d738cc6 0xc741958d629aeb 0x202a18ec6631a3a 0x52463f4d638a6a)) (q (w 0x5cc5e885669aef 0x10fc220865297a3 0x11142ab4d79879a 0x192a2abc82b14a6) (w 0x5400d464b805a 0x2926bdc00f0032 0x29606680cf04de 0x131a066c41507c1))) (q (q (w 0x25c1f140cf8c26 0x124c32582cc84df 0x192e00a8d60898f 0x130a6b0c2890471) (w 0x35f634e8919116a 0x35fe39e87350e66 0x9726c0c22f05d9 0x360e1108ca71282)) (q (w 0x94a2ddcb6f0b75 0x33ca6c2c23b00fe 0x42433a4cf38712 0xc841704d8781f2) (w 0x27e61ba89f88643 0x1bc26c4c5d30c8d 0x9c410c46b78d6e 0x1b0c1a084308433))))) (q (q (q (q (w 0xb413886750cda 0xb34165840b0c32 0x10c600282b70926 0x186639e86db0ec1) (w 0x362e3d881050f25 0x36363da81050f2d 0x336a18cc2770631 0x139c24889190e36)) (q (w 0x364610e8a369b1f 0x1cc26c9c5010e61 0x23326cac45f08ca 0x365e23a8493147a) (w 0x242265bc155196d 0x1c341e84d9983c2 0x1b5436c89190d36 0x2b0e19a8ac29b37))) (q (q (w 0x313c56d8a3704d5 0x96412e82910666 0x35b2199c221012e 0xfc1be826b0e5a) (w 0xb6c2c28a370582 0x92462782e315b6 0xd9a51bc2210fbe 0x106c2e54c4f83e6)) (q (w 0x32ec2c14d6d8506 0x367e0278be69b3b 0x16142c1803f1975 0x113c1d58974807f) (w 0x139c5074cbb8a62 0x345e2e08d169b43 0x34b45e7876906f9 0x34b62748c24979f)))) (q (q (q (w 0x368e28085110031 0x1c926ccc5351b31 0x191a6d2cabf1a1a 0x12464f4da7851a) (w 0x2cbe5778b2e9b53 0x36ae2ea86070f6d 0x1cc26c9c5111b25 0x147a6d6c54b0aa2)) (q (w 0x2b6c01f4daf8992 0x13d43d54db19746 0x36d60f28a0e9b67 0x526dbc2211a6d) (w 0x143c6854db98772 0x1ac0b74dbb89fe 0x36fe1d184a49b7b 0x33ea6e0c5cd08e1))) (q (q (w 0xf1a6e1c14f1b36 0xe5c2c44dc58baa 0x11843984dc78446 0xe5c5748dc69b93) (w 0x25ec1e84ae98446 0x1b2436788b50d36 0x335666a85ca87a3 0x227c174842f1b3d)) (q (w 0x5b2254c4750952 0xa441234d9f9456 0xa462e88952848f 0x612574c08f15d1) (w 0x11642b44dcb81e6 0x363a6e7c1eb1b9b 0x28126c7c10b08ea 0x281650084e903ce))))))) (q (q (q (q (q (q (w 0x15821b2c3650ac1 0x1dca48dc4911236 0x7645074dd183be 0xc2c4574dd389ea) (w 0x1c140e2873e9bab 0x11d42488aa9141e 0x375e0a4873f8216 0x283a6ecc54b0e61)) (q (w 0x7dc18e4ddb829e 0x377654d8d1c863b 0x377e0f78a9b06e1 0xdba6eec1ef1bb9) (w 0x7bc6ee83490552 0xebc1d58cc09bbb 0x37061d18dc09bc3 0x131e4b98919098d))) (q (q (w 0x227a6f1c8f11125 0x14cc43a40cb8196 0x379631289150cca 0x379e27f850f0e61) (w 0x291611b83af1489 0x37a643a8abb1095 0x209a6f5c30b037d 0x37b64d0832f0552)) (q (w 0x2f56274853517a9 0x17141c8888f0c6d 0x37be18988ae911f 0x13642948c7110e9) (w 0x25cc6f786c49be3 0x1a543df8339067e 0x76463f84f3117e 0x20cc6eb8df10f62)))) (q (q (q (w 0xe146cb44f3829e 0x22fe29a8aa88f7f 0x14cc0aa89cd0d21 0x365e23a85cf139b) (w 0x1c3c31d867f1ba9 0x11d455484a709b2 0x85c30b4dd58216 0x29160ab8a448c2f)) (q (w 0x32a6f7c293104d 0x81c1a340cb8686 0x225a6f9c6571be3 0x225e37e88b50a6a) (w 0x186c32a84451055 0x37de26c88269beb 0x32ba3a4c1eb0e91 0x42c6e14caf83d6))) (q (q (w 0x33ce1ba8cf29b87 0x5242a281d90fad 0x32e2a280ca8faf 0x37e615b8d9b05d1) (w 0x27325a0c44f1681 0x28ac0b74dfb8b9a 0x107c26487309bfb 0x175c555893711fa)) (q (w 0xd1c41588591bea 0x24526ffc7df040e 0x5540654e0191e2 0x37fe3038dfe8197) (w 0x2b5a065c2b70195 0x1ec2701c1ef024a 0x11d46124e05984a 0x380c3d884e91c0f))))) (q (q (q (q (w 0xa4c6fb8aa89c07 0x20445d7836b01e6 0x55406588130652 0x37fc44987df0a8a) (w 0xa4e3c9887503fa 0x6021fac08d07e9 0x78c48448118102 0x22c415f8a8f02aa)) (q (w 0xad46c088ca9bef 0x1ec438788b10db6 0x2734612889f0b9a 0x232e23a833702aa) (w 0x27360f78d2d0f61 0x352c2f2853d0761 0x16122f2c56108a6 0x17924fdc58113f6))) (q (q (w 0x13445a88e90e36 0x19ec55486fd1232 0x14cc23a810f1402 0x199414945e589d2) (w 0x37fc449429390ea 0x189406589150cf7 0x144c6f64d4b90fe 0x1f7c1788e029b03)) (q (w 0xa4e3c982f10526 0x37b63328df710e9 0x8ac16080811069 0x37de17182dd0302) (w 0x37fe1cb822b0b09 0x37b43d88e0710e9 0xca423a88cb06ce 0x21fc332887505e2)))) (q (q (q (w 0x37b602f85969197 0x17dc6fb8835077e 0x1ec4458812512aa 0xbc419488cb09d2) (w 0x15f46ff866510ea 0x2732465c84b10fe 0x379443a88cb08ea 0x18941498665122a)) (q (w 0x1e4c6a5881310fe 0x2e8c110803e8527 0xf3c2d587fb0afa 0x204c19482931197) (w 0xa4e246887f1a96 0x2aac2648d6b126d 0x21646fa85d710ce 0x181c10383471056))) (q (q (w 0x1dec3c680cb0f2e 0x319437448678c4a 0xd9623a849106ca 0x1e72374c5a90fd9) (w 0x250412d49cd8b52 0x16a43ff4c65930a 0x35ae2d487b89a97 0x64007837d13f5)) (q (w 0x20ac6fa84c9002a 0x24dc20f8d6b1be2 0x15f46a5860711fa 0x2aac2eb88589bef) (w 0x352c6b588599be2 0xcdc6514d6b9bee 0x314c3da81ef06d6 0xbd423a84a314be)))))) (q (q (q (q (q (w 0x20ac264855698a7 0x155e3038df111fa 0x314e251855d18a6 0x308c6c08d0d1755) (w 0xbd443c81fd1506 0x7f42ab4bab812e 0x213a611c2f51aca 0x12346298c231756)) (q (w 0x26125d5c2c70946 0x164a4c2c7c7012e 0x15f442786070bae 0x2504020825b012e) (w 0x2eac196831f1556 0xb1c6b582f5130a 0x7f46ad886e9757 0xbd46ee8d650f5a))) (q (q (w 0x220c3ea85a90fea 0x11d443380cb1756 0x16a43be48678526 0x314e2d487e69757) (w 0x952651cd2d0f3d 0x8846c889410082 0x2612696c57d194e 0x2c6a4c2c77b05ea)) (q (w 0x1cbc4158df503fa 0x352c6f88607120e 0x1cbe6b582f116de 0x1cba58dc5a90fe9) (w 0x1cbe58d8d6b0652 0x128c6968c23102d 0xccc4064d5b85ea 0x96a6b5c2f5108a)))) (q (q (q (w 0x25040208805012e 0x356c196831f0652 0x1cbc4c282f51ad6 0x128c43388f10dc2) (w 0x34b2397c2930c4a 0x169c397486785de 0x32c6a5472f8526 0x1341344d5b8cc2)) (q (w 0x227c2b080df021a 0x22d4492849113ca 0x1cd4399873b1232 0x136274853308ea) (w 0x255409e88110af5 0x1e7444f81ef024a 0x14cc399804d116a 0x16a417887f30c1a))) (q (q (w 0x15f46ad8c531bfe 0x19846a586e90cca 0xca431983fe809b 0x2c6c2be804d065a) (w 0x1cbc14980051756 0xe5c1118c46809b 0x1e5c065877e81bf 0x2614433872f0cc2)) (q (w 0x372c218410d809a 0x227c1b2813d02a2 0x22d4474892513ca 0x1ccc39d867f1232) (w 0x183464c873d0e6a 0x9a62998475056e 0x1c2426c863113a9 0x4f4074889f0376))))) (q (q (q (q (w 0xd9623a8117030a 0x11c2134c1ef04d1 0x1c941df823f1bf6 0xbd423a81ef06ca) (w 0x199440585330afa 0x20144058ca301be 0xd9633284750196 0x2b242518a5f1791)) (q (w 0xd9443e866107ff 0x10c60208c6486cb 0x43417a8d2d06c9 0x1344c2872f0526) (w 0x179413487ac821b 0xbd404b8d83101a 0x1e34422886f1106 0x1dfa134c985000a))) (q (q (w 0x1e5c3c587770bca 0x17943d24365800a 0x25c421884f100a 0xd64020825b06ca) (w 0xd7418f832f0652 0x134134810d065a 0x19843328293000a 0x13614985a70e5e)) (q (w 0x34b444680cb101d 0x16a43fb82f51846 0x21ec3c787d90946 0x203a086c04d110a) (w 0x34b4134c6ed056e 0x16c43fb875505ea 0x21c444685a90a66 0x11d408686650cc2)))) (q (q (q (w 0x1e3c2d985b50fb2 0x436026888510f6 0xa4e17a80970861 0xa4c1acc5a90fed) (w 0x211c086832d063e 0x134442887b0f1e 0x13602688850b4e 0x22fa086c0cb1025)) (q (w 0x1ec426c8875021e 0x34746ee88fd03fa 0x1e4c0aa810d1126 0x24b419988130fbe) (w 0x1e4c02685a10ff6 0x21d2086c84b0fbe 0x43448a86651b2e 0x1342ce804d0c4a))) (q (q (w 0xb2c4e886c8821b 0x24b40878235056e 0xcbc3d8830b009a 0xcce08683291026) (w 0x35940fe8bd510e9 0x32c44985a10ff6 0x1f7c3c9804d0666 0x204c19787b1021e)) (q (w 0x1342ce810d0652 0x32c2cf804c8197 0x32e1248d4e809b 0x90a086c53509e5) (w 0x23c433d43338022 0xbbc51b436590fe 0x1ec450987d689e7 0xd922d8c329065e)))))))))) (q (q (q (q (q (q (w 0x24da1b2c6251c02 0x14d443a45e58b8a 0x1634642863a8c67 0x227c38384d90e12) (w 0x11d40a782b71552 0x16362a2804d0216 0x1634279c4f31025 0x37522c6c5a10ff6)) (q (w 0x436442810d029e 0x1634449861b09e6 0x13ce02685a10ff6 0xd9427986251c01) (w 0x16c402643659096 0x224c30d810c89e7 0xca4409804d09e6 0x281443a44f386ca))) (q (q (w 0x204c27986651bca 0xd9419783290f62 0x323a1b2c04d08ea 0x37c441544f38a8a) (w 0x54379458d8c0e 0x22ba2d8c019001e 0x220a10cca1d0432 0x9a233dc2ef1a5a)) (q (w 0x130c134c5b50b66 0x1ccc34e8919116a 0x16ce306873d0e6a 0x2dba2dac475153e) (w 0x42c2da472f85de 0xd9429a8c8e8faf 0x163444647d9809a 0x1efc623458d90f6)))) (q (q (q (w 0x287467d8213038a 0x23f23dfc8171106 0x332a408cdd709b2 0x186c408880d1be2) (w 0x16341e88d9b0f7e 0x14026814f0a52 0x14a43ec8d310b3a 0x1341b284f3191e)) (q (w 0x1f9440887bc87a3 0x1341b284f307a2 0x37c46658b1a87a3 0x16363ff861b0b3a) (w 0x376a33dc59d0cf5 0x18f426c81d701e6 0xbbc33d89071aca 0x163629484750b1a))) (q (q (w 0xf442c6872f0f71 0xd942d48c8f09e6 0x25ec26143d1809a 0x1b3c45a872b0d36) (w 0x11d415b88af0d92 0x16362ce880c8987 0x14261881710b2 0xc2c194832f1426)) (q (w 0x1341b283d109e6 0x1f0426187bc89e7 0xcbc1948a1309e6 0xf4602683d10616) (w 0x16d464785331ad1 0x19941b2804d02ca 0x6d46be44c387a2 0x1cd439987f310e2))))) (q (q (q (q (w 0x2a7c30685330e7a 0x130c2d48165191e 0xf443328365009a 0x19ec3eb8816836b) (w 0xd940268d4b0fca 0x6d60da83d10cc2 0xd9617782211b61 0x232c1e8c59f10fd)) (q (w 0x186c08688128987 0x43419484c2821b 0x189424689151126 0x169c47881b5009a) (w 0xe444f4404d836a 0x1960408064821b 0x294a0dac22f1b81 0x146c31b44c38bba))) (q (q (w 0x1b5c5e344f38b8a 0x1a40b845b59a1e 0x130e6fa84c28bbb 0xb2231ecdd90ae5) (w 0x48c51a467b842a 0x1efe26881a08e5f 0x3be07784d30915 0xa1201dc03b0839)) (q (w 0x49c62042858846 0x122e2a98a46883b 0x14fa269c379103d 0xdd41c5453f88f6) (w 0xe2e1bb8be686eb 0x360a2dbc3770b6d 0xbbc6b947c185de 0x1f661778d008faf)))) (q (q (q (w 0x30822ddc2ef0b75 0x13d43ee48118a76 0x207e0068bf28fbb 0x264a1d8c3770761) (w 0x16bc68b482b8cc6 0x22fe1bb8de090fb 0x2a920c8c1db0321 0x23b425448cb89a6)) (q (w 0xb8c28c857e8953 0x16da2bfc3350266 0xca42dd45b78096 0x207e0fc881e8b77) (w 0x3662476c31714d5 0x1d43f049378292 0xcd4092893e9327 0x275621b859093a3))) (q (q (w 0x3a4f2c45f0ed5 0x1a4a4f4c46108b6 0x85c16646d38da6 0x28d62a58b44940b) (w 0x149a31ecb790c79 0x18f46f38a378aa2 0x21d432f884b1bd2 0x291e2d0887e8c7b)) (q (w 0x1eb2529c45f0ae9 0x6463c4a6b821e 0x2a962a8854b0ea6 0x1ba25b7c5a90fe5) (w 0xefc1bf46e98b4e 0x4f41d18c36978f 0x2cf659e816c97ab 0x2112161c2c30611)))))) (q (q (w 0xf4c2b343098b3a 0x2f9e46a816c87a7 0xae40a18d9f0599 0x11f40a18be68573) (w 0x229e453816c97cf 0x271c4fd803d1761 0x192a5f9c57d0726 0x25b2611c5030a2a)) (q (w 0x5b24b6c11f0906 0x31962b38c418d2e 0x31e60f085350292 0x2dd2642c85911f9) (w 0x5bac07508aa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,207993875794555023565875363844),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(28,4612231000717047078932),(29,108313439338637),(31,1017930077441392789),(32,1040433780048076967),(38,16979255381),(45,13825794191),(50,60755828093969965861945479),(59,178283314408939000453610389508),(82,45199187740554295383354310704821764100),(87,544953148775776276),(101,101715026550825),(102,8744680039376146169992),(103,126035128804232467466305562),(111,127007083274373),(112,130869245464505973024653331),(118,127007888842916),(119,117661972979867),(134,139103389196489),(138,119996218156275477900427289),(159,1261054627055607827),(175,14362542231),(176,1139534415078768788),(199,15237379929192538488851),(200,47522051017484428944849675546773340177),(201,77380070854788595892617360),(205,544953148775776264),(207,1108007568822427798),(211,129756667912356),(212,1842030525603495980),(216,102265387180181),(218,127001042673703),(220,117111478493331),(232,3468267136524231065622),(256,421967749017640905964050751747907429482500),(257,26643054691),(258,16913375373),(259,17114833069),(260,1153060607123661005),(268,93098061391700600899706884),(271,1008923426667438233),(276,129755526832261),(278,810742502202318980),(281,2150098843603384418182525842767876),(284,10847144907794660253702),(289,9076838540037124849798),(290,126455112851590),(291,126455716831366),(303,1769972931565568044),(308,229260254863442),(309,102266259734690),(311,905332389907341465),(316,631417429160382261094790725780),(322,130302598054029),(328,2576140874392338474293128824471596),(329,8523301087845039808665),(333,139654017630414),(345,9076811512392852299974),(348,26296092093637178211598355),(353,9224227824150619832467),(354,12081062043),(377,6678482550991082406036),(382,124826092160020613624643610),(383,77380587633858430155210914),(386,9335178530960543547549),(387,138003609215111),(388,126457259958344),(392,1711436584052023325),(396,32947139568993738032529436),(398,9408852888674442166429),(400,54710461162168716744695956),(408,15385147558010427047996),(409,9076838540037124849811),(414,210015244501051),(419,140200551743650),(428,11275280491),(434,954873084783272105),(441,7416419867933875028103),(442,2804229396311381688324),(445,99517144965267),(446,887298196832829572),(447,896305396087570564),(448,950348591616016516),(449,124804368744580),(453,30830486416546749686530052),(454,1459212463857246212),(464,64080595611985659475263641),(472,262474119257666047147497807878),(473,12027736550504854511622),(481,999917328669024391),(483,963883583378350214),(484,1035941177416278150),(485,1035945575462789254),(486,1035945575865442438),(488,15436021833),(489,106389051217816168939388937),(501,9445746397715132317841),(502,15053020595190753755202),(504,923326993851793540),(506,60755311558116503454924933),(507,932334193106534532),(509,1108012517094375463),(510,986377388634980484),(511,1143980832315859029),(512,119860593524899),(519,1052281677784264068520481103889),(526,707149264137011284),(536,8523233532751117623432),(538,124825649582289029129879566),(567,123159329702032),(568,130857387475110),(580,9224371956933029240979),(581,1148538315932745878),(596,56830784619348350871534148931916283908),(601,122060220711062),(604,1013428127551529110),(609,77380661434359820144066734),(611,69287733488148979809861342941117825030),(617,32039670540121858879045636),(618,77380587633858428141805723),(621,1585320401255964704),(626,12986944723789992796192),(633,1153060609606656157),(656,1135030266232471708),(659,9445746397715132653728),(662,119688342092277903713206338),(670,1720444884026613847),(671,188022595969049),(683,633902378470208089328859971746),(684,1144037465621381325),(701,756685010740740136),(703,1139527816062607517),(710,126455917781044),(714,14021056788617746849869),(716,905298849701363728),(728,981897982156275784),(729,445694987358896561374414184468),(730,4685936917165052960809),(731,342312608973602825),(732,139103322226845),(733,1139534412930949280),(734,1148555905367113890),(741,138554371571884),(748,9445872500153832145056),(750,10330361346455935041543),(751,139654017433774),(752,126456656355462),(754,1153061709319610556),(759,936859236700594329),(779,51510160965148391581751650419803832326),(780,207266465374261),(793,123153356152919),(798,9408978976266580131912),(801,1108003719927685270),(805,981897982156013608),(806,9482775003198496850098),(807,702630269400391773),(812,1153061708313116862),(813,963869838073323654),(820,12986944728738130296861),(821,1751936540138848260),(822,1787965337157812228),(823,4612100396326377136148),(824,124824616366432827151122451),(825,1823994134176776196),(826,1842008532686258180),(827,4686036011752367030332),(828,15385147558008749203476),(829,11363464594523139973161),(830,11400650838089163833364),(831,3547445),(832,1589824000614776857),(833,6247145584145743035067464222392326),(834,170428463489049),(835,3350797),(836,3481873),(837,1751958533056086060),(838,14352044320389790793794),(840,210015244632161),(843,2892057),(845,3514649),(846,3547417),(848,3350811),(849,3514653),(850,3547421),(851,1139527817807241369),(852,3514655),(853,3547423),(855,3252517),(857,3186983),(859,10884056434532395089986),(863,14499618272979467206722),(864,12876304794493026664514),(865,1783483730447679532),(866,1819512527466643500),(867,1040442027995627655),(869,1265544484197122068),(870,13909259409475521249300),(872,1711498158918287452),(873,154484739457046),(875,3137847),(877,3547447),(878,14942340130748496445506),(879,17614096554156082120650568836170743836),(880,684616420914790424),(881,3252551),(883,77380661434351023514378446),(884,13423149177),(885,3481929),(886,1878068121400131634),(887,80273342496875),(888,14610298737421724516418),(889,900800198816596040),(890,954843394345042004),(891,1134987379439861884),(892,1143994578694602878),(893,963850593599782998),(895,1878051627853185044),(896,941322149498200156),(897,1585336894333091872),(899,3468379744108309430294),(901,3449175),(902,3514711),(904,1035908187637710950),(906,20605184100368234344513846969725632540),(907,684627416702812184),(910,309514329740841444447195701270),(911,2891897),(912,1008886589873487968),(914,810728206269186100),(915,657604719426961424),(916,37782953658532082641051652),(917,227056332455986),(918,7416248718502241697832),(919,66497856775238581711151237),(920,119860593524856),(923,3121529),(924,170430141186086),(927,3394592769462939885590),(928,14131746243216962732054),(930,1139534415213011092),(931,69827377684533),(932,10330613552982870114321),(936,227057674985569),(937,1148541615004549255),(944,170432825843765),(947,1585320401323089952),(948,828761848581095571),(956,1108003719121903763),(960,1139534415078768836),(961,7859069664260307075112),(968,1148557005348339736),(972,126457260343417),(976,1148557009039925461),(977,983027757818548728225922727940),(983,140204712886429),(987,9408979023553500029150),(989,1153060607526084765),(991,122608030015634),(992,99517145038984),(993,7859263343234412232836),(994,1153060606586691772),(996,1860038328989302806),(998,959367887847760019),(1001,623989487689469876100127727749),(1003,9408852887025174724768),(1004,9445881483161414942880),(1005,391847256468660244),(1006,4612068857384486019092),(1008,1261055726097432584),(1013,9445881484811152253088),(1020,7748514370367727721444221599604830),(1025,7047444454062500708488),(1032,193522570108945),(1037,170437120507929),(1039,6862968002277859770501),(1041,27808430103891370167156756),(1042,990910129817165977),(1043,77380587498732848208527522),(1044,671102870770851908),(1045,77077322882042025806602388),(1046,1153060608667254995),(1047,102266460979345),(1048,1787965337627713540),(1050,80273342496888),(1052,4685909893919564873760),(1054,15053020599039849799746),(1060,1540282755446358035),(1068,1148557008704086178),(1075,1139537711465832610),(1081,846776246755074196),(1086,37782953658532082238308398),(1091,8744612478233970319520),(1092,208924121587804),(1093,828754151395762311),(1095,1153060607593390281),(1099,12581143382363686453321),(1100,6936804533563372576901),(1101,1720444885033271358),(1102,210015244755038),(1103,1540282755446382614),(1104,114860497212369227316109380),(1105,1720444882952806462),(1106,1148541614803255456),(1107,28412966809682178847457300),(1108,28412966809682178847457288),(1109,436896997308571656),(1110,1540284404713701401),(1111,1387155418501259289),(1112,99517748977817),(1113,1148536116574019782),(1114,3383639),(1115,3383607),(1116,2547993),(1117,154485544861718),(1118,2287634973514098982932),(1119,262474421489161483201370275844),(1120,139654017458353),(1121,3416445),(1122,14056855885013754445856),(1123,37783433354953239219109920),(1124,9408979015306290380975),(1125,462804790350056340991316879557594156417028),(1126,1261055726567235604),(1127,1720444885033345086),(1128,1153061708313116883),(1129,12617996332616565071891),(1130,1265563178176757782),(1131,232759024547822918320613670929),(1132,14094708658023879393302),(1133,1544804497485185046),(1134,1540282755446104086),(1135,170428463489046),(1136,170430141284405),(1137,1153061709319864540),(1138,1531274456680013844),(1139,1148539965200285846),(1140,3383679),(1141,572025878327517244),(1142,1878069769794920477),(1143,188022327517254),(1144,8523538517),(1145,968391031363379333),(1146,11363464594523139842073),(1147,105015844151461),(1148,1153060609405583580),(1149,936861435925414024),(1150,140204712886460),(1151,7674750867053080682629),(1152,990909029500231833),(1153,101715094208552),(1154,1148557008301686972),(1155,140204712886453),(1156,29319919527919614859411478),(1157,3137889),(1158,38387453493361538668937248),(1159,1148541614937571488),(1160,1391681012522254396),(1161,8191322753158112985223),(1162,141295700902008),(1163,2548021),(1164,3416405),(1165,29319919527918515348176916),(1166,117111478861960),(1167,67628085788694),(1168,29319919527919614859722784),(1169,9076838540038265970854),(1170,3514721),(1171,15827743316089871400992),(1172,1878030185027371028),(1173,1040449725517078678),(1174,101712878960664),(1175,170430141284371),(1176,115465033918161135642271766),(1177,101716972601368),(1178,1013427028241260745),(1179,436899747228958745),(1180,999917328266346631),(1181,9408852905719019782279),(1182,689132662241525788),(1183,1112492474403037332),(1184,102266461036706),(1185,954868135906754644),(1186,990909029768831124),(1187,169328347742228),(1188,6198795141428650868776),(1189,7379386762146062336052),(1190,689132664657707060),(1191,101715093651496),(1192,9371635122109512581172),(1193,262470492037476332793191841836),(1194,846777897163399315),(1195,959370087072440467),(1196,7933005284632488460420),(1197,1153060609606779061),(1198,3088693),(1199,2531449),(1200,66524010545172),(1201,120960709206164),(1202,1130538760830238870),(1203,7859209291242790887558),(1204,10330320812410021150725),(1205,38388006895683750760939552),(1206,139102516387987),(1207,112713432350856),(1208,99516339658888),(1209,3416373),(1210,29319919505397767626555414),(1211,1535760461839351828),(1212,29319845709414273399390228),(1213,3514709),(1214,9297843613625530097688),(1215,810736453881167924),(1216,954851641957023828),(1217,963858841211764822),(1218,92919671881752),(1219,1153061706366836926),(1220,544983389372448788),(1221,1013428127148482695),(1222,1585320401323122720),(1223,1139534415481462938),(1224,1148557008301629628),(1225,10330568534579856220180),(1226,117112082899092),(1227,115465033918152339079282710),(1228,38386973832971928157290518),(1229,169878707675158),(1230,9298226478423836270728),(1231,703187724824897537175839735820),(1232,9445872477611897364633),(1233,37783433305389451108917273),(1234,563017031751532604),(1235,129757540491469),(1236,15168413901),(1237,14020097521897922011165),(1238,959379434061930644),(1239,117112082866324),(1240,7416311777694326096017),(1241,106389051217826614903808017),(1242,114362699776009),(1243,7859141737249454194841),(1244,7416419867933875028113),(1245,117112082432133),(1246,3121463),(1247,124258841370820),(1248,15168315597),(1249,1017936675115483336),(1250,6789122481387425824901),(1251,124259109773476),(1252,1387154318989631508),(1253,15839543333),(1254,92369446707228),(1255,9445881522749001547998),(1256,9335164991572211376281),(1257,1148544912062750855),(1258,9076870067985174896847),(1259,95668719894569),(1260,138553633374404),(1261,572025877857476637),(1262,4686035996358868451388),(1263,1589839396126556220),(1264,37783433305410893599178784),(1265,169328817643556),(1266,8301976199304294498320),(1267,1585336894332993561),(1268,1013429776953188485),(1269,9335160511064610136211),(1270,170428463489062),(1271,101167217918125),(1272,1697926884815781926),(1273,38387896215219308503482400),(1274,572025878663102544),(1275,1589788262325714952),(1276,32039854985043498058162180),(1277,9335070422577039343748),(1278,1711437685778645084),(1279,9335160511064878760114),(1280,12544222866021097578525),(1281,37782916796576829731733536),(1282,11363433067675876753413),(1283,1540282755446382662),(1284,1585320401322975264),(1285,309514329740872988338164072470),(1286,1544788004811014176),(1287,27808430166941764950343700),(1288,1585320401456857105),(1289,810733700538114069),(1290,114860497212360430753120276),(1291,15385147574503101579341),(1292,1531305793096949828),(1293,631421661655156530906915872916),(1294,1387155418031357977),(1295,562996686222671901),(1296,1720545490481430553),(1297,1711436585126035539),(1298,114860497212369227316109332),(1299,103915996954786),(1300,124258572673188),(1301,2531609),(1302,11363577184513824161817),(1303,572003885477265433),(1304,572010484694687769),(1305,109960827248721),(1306,9408852910117603582087),(1307,9445881507353221210272),(1308,1860043275113930777),(1309,1720444882952634419),(1310,2793753),(1311,170432825442329),(1312,12544222866021097381908),(1313,12987070831177568067609),(1314,463918595878305799),(1315,15436021801),(1316,170427658059801),(1317,1531332181376016466),(1318,1144034165945630846),(1319,1153045214564843673),(1320,118211795820692),(1321,77379554490089513927573649),(1322,188574767759382),(1323,1265540635704983572),(1324,170427859386390),(1325,117112082432093),(1326,117112081981461),(1327,139652338819167),(1328,124259109470341),(1329,1878069772278399068),(1330,10330415389651463372805),(1331,62870636653085369849487502),(1332,1711436584052031539),(1333,8486204891529061244949),(1334,120960574529669),(1335,117111948648584),(1336,120960574963913),(1337,9371909852130196578344),(1338,15790975927630359339028),(1339,29319919505393919335858198),(1340,6789122479188067024919),(1341,554659404659050867546205044872),(1342,1108007568553975958),(1343,1108009767241474203),(1344,1711436586065240109),(1345,7416419872882147139732),(1346,828761849185075333),(1347,1400652473018236948),(1348,15168282788),(1349,123158724870185),(1350,118211795779732),(1351,102266460635152),(1352,37783433282889047305846804),(1353,4612235505416387600413),(1354,77378263046846124922241169),(1355,12544348967910376710164),(1356,12544348967910376710169),(1357,103915527094429),(1358,77380661141591754940874897),(1359,8120885315),(1360,12544348966810663755796),(1361,1040455223679312073),(1362,9408852910117267865652),(1363,114857435503222301995532348),(1364,3468402264857574031380),(1365,139100905914530),(1366,129757540024389),(1367,5192920848324896149781944565596316),(1368,7933059319581075726472),(1369,31133234447846165530722324),(1370,6789217068524942598277),(1371,210015244755031),(1372,9445746396615486808224),(1373,9445872500153832251552),(1374,9445746396066401747101),(1375,7416419867934143488133),(1376,828750302635278469),(1377,9334881263145278742681),(1378,9445588750835305996448),(1379,1108012517093335079),(1380,2809977),(1381,69827377684565),(1382,846777897163235461),(1383,7932928713543084351635),(1384,124255820685381),(1385,841853936252770940528691421266),(1386,1108012517093875847),(1387,77380587336599412325744788),(1388,959382182505652377),(1389,1022420481855627428),(1390,1013411081496985736),(1391,1022418282630906004),(1392,968391031027835033),(1393,77380661420849018577494191),(1394,1139534415682830489),(1395,1148541614467629206),(1396,1135017618358567045),(1397,1040445876621869191),(1398,1148541614467727510),(1399,14362534021),(1400,85771571437601),(1401,65894390187793823386845316),(1402,12544348966810663952413),(1403,135255904018630),(1404,959382179284066437),(1405,93701196901652660139024409),(1406,1153045214430625945),(1407,9445872506202152796324),(1408,76170591758968490734878868),(1409,12544200348019940556805),(1410,314466089898014508338383159316),(1411,9408843898520101027960),(1412,77380661434342775029465208),(1413,3394583749617892139028),(1414,153933775577108),(1415,138554371571901),(1416,1139527817807437981),(1417,1148536116574019785),(1418,77380661434341676591579256),(1419,1139527817807634633),(1420,1108007568553951255),(1421,126455112474726),(1422,11474018942780788867080),(1423,62871559003799854209179781),(1424,1148557009710989502),(1425,53199119357155448965939336),(1426,1585320400853245984),(1427,10330505466592283009046),(1428,170428463464473),(1429,1589840493758890006),(1430,12987070831176964505632),(1431,963878634501906565),(1432,208915598762076),(1433,1711436584052031547),(1434,117111478452371),(1435,140204713017532),(1436,69827377963111),(1437,1040453574143393993),(1438,1697874653382623252),(1439,1153061709319864501),(1440,1382790498151249048522658191463833430554361860),(1441,9445872497403442266260),(1442,1013429776953188487),(1443,990910129817288852),(1444,7748752081750438496603893685411872),(1445,7268863942938726662278),(1446,1040449725718405270),(1447,11437206528223762104329),(1448,1585389670891126816),(1449,118210788319255),(1450,1148544913002610895),(1451,1013429776952729733),(1452,27717001303),(1453,1589788262325731336),(1454,981902380337037398),(1455,117111478722707),(1456,1139532215585316984),(1457,1860056473280430142),(1458,1040453574143418569),(1459,1040449725382860936),(1460,170982581968993),(1461,3394583749617892171801),(1462,12987070831177568526368),(1463,123156577591392),(1464,1130504673687797908),(1465,1265564827913945120),(1466,29319919442325929816432660),(1467,1010265461440143035058914607136),(1468,1153045214430617760),(1469,114362699792517),(1470,959382182505652371),(1471,29319919527918515347783700),(1472,77380661420849021262217422),(1473,1720444882952806479),(1474,1108007568822427783),(1475,7564070402610823307400),(1476,8523395679379461947524),(1477,38388006954232195318513696),(1478,1720444885033402462),(1479,66498484090639526938181777),(1480,2150173130585465956269840052797468),(1481,12544348966810663755801),(1482,8228180212511533465736),(1483,421967749342159459622477478531062644752388),(1484,544988887534764064),(1485,1585320400517718048),(1486,140202431144134),(1487,3407993),(1488,2793593),(1489,103366241099924),(1490,1076486768202145926),(1491,119859250946199),(1492,1585320401457348681),(1493,92369178271768),(1494,7416419879479216906373),(1495,76472859954220312709824660),(1496,1139534415078654100),(1497,609136020865038158979241525385),(1498,15975623494759893843988),(1499,1540298698834763798),(1500,38388006895683748747452445),(1501,37782510954696409440813088),(1502,37782510954692559136620573),(1503,7342691439533838475398),(1504,9924825746548594450498),(1505,63778253305456582278062212),(1506,609136020496080754009288392838),(1507,8523301094991194112132),(1508,188022797295701),(1509,122060220211335),(1510,828750302635262087),(1511,6789217063576334811268),(1512,58491711386937065727840588273484505108),(1513,16577495204),(1514,896299347095511125),(1515,15839584420),(1516,15839584452),(1517,1108003720128938134),(1518,120960574890132),(1519,7859128219301800099880),(1520,12618036868861838041110),(1521,140204712829085),(1522,1540282755446358041),(1523,3468379716618840866835),(1524,465523892125557326400555437718122614956036),(1525,120960709206212),(1526,9445872506202488479932),(1527,4612122917624860639254),(1528,421971239011997594219998423206643347464245),(1529,76473081499814376750088360),(1530,1540278906820018201),(1531,64987400661665223802036359),(1532,609136020754357694537387278470),(1533,8523224517304988532871),(1534,1153060609606779053),(1535,68009789020199388517245081),(1536,1040449724912705683),(1537,1022438075987951764),(1538,238046415101972),(1539,1126035162276708530),(1540,169328817643540),(1541,74357129229057800092663942),(1542,968373436022988947),(1543,120960574963845),(1544,120960574455955),(1545,1531292599292960835),(1546,10330415389651731947542),(1547,12544222866020157857817),(1548,88520954478620),(1549,1387177408263856148),(1550,990910129816969369),(1551,3579082729299630071830),(1552,193520556818449),(1553,9335047913926496157736),(1554,436899747228958749),(1555,3375225),(1556,120960709206217),(1557,1387141674135953433),(1558,66526292648006),(1559,990909029500035205),(1560,524934939445859105937755799684),(1561,12618969113984703447062),(1562,981901280825409620),(1563,544983389372465174),(1564,1148544913740783817),(1565,140203236384969),(1566,1004369243196244038),(1567,846776247090618516),(1568,1589788262325731348),(1569,1585320401457225760),(1570,139654017433777),(1571,15503753380),(1572,130857387614409),(1573,1585320401457348633),(1574,1013422629590696072),(1575,7010609525906457469073),(1576,1878068121400131637),(1577,98967321780276),(1578,1148548762367180998),(1579,9445881514501254799550),(1580,936859236700323973),(1581,314468809833471633322033012780),(1582,170432825565209),(1583,2150170653798360943369593620054020),(1584,1787953244006555652),(1585,1040449725517054102),(1586,29319919473846178935914516),(1587,238052790673433),(1588,15385147560759206117436),(1589,139104060448925),(1590,1153060609606779037),(1591,981897982155882520),(1592,1153045214564941981),(1593,9445746397716005126301),(1594,1013427027905642644),(1595,1108007568553951367),(1596,436896997979660308),(1597,1860038328989499417),(1598,76775866384068991396659335),(1599,1261037034668236822),(1600,1108003719927357575),(1601,6789194545579406041221),(1602,1148557008704340130),(1603,10330505461644010897425),(1604,1139534415213011140),(1605,1261055726567235592),(1606,1585320401457192977),(1607,544987237797503001),(1608,15385147558008279416877),(1609,1139528917520589001),(1610,69827377963105),(1611,16040902799),(1612,1697904893777821703),(1613,707149264137011320),(1614,9371959419221405409406),(1615,252559716987521837668862312452),(1616,115465033918153988346724374),(1618,1932061834005872648),(1619,12550840489),(1620,6124994650490130194503),(1621,7896165820435117293640),(1622,1261061223655587860),(1623,10330613552982870097937),(1624,950360688592978068),(1625,55617081717386495296479377),(1626,3468379745756368805908),(1627,188022998622293),(1628,1008926177124515936),(1629,3800466176182080241686),(1630,9445746380121402900633),(1631,117112149975204),(1632,262470492037476332790507159556),(1633,170437120811061),(1634,10201391128),(1635,7859141737248246145160),(1636,12544348973408069525524),(1638,12987070831177568526409),(1639,572003885477240857),(1640,76774611865821897657065497),(1641,954848886466486293),(1642,76171071383316655280201876),(1643,8191322730618124664967),(1644,990909030104375444),(1645,1585320401323089945),(1646,1932097572630618137),(1647,1697904893777846279),(1648,828755251309977736),(1649,1148522921024987298),(1650,905323041642455173),(1651,9076838540038265684103),(1652,1040455773166313607),(1653,119687567288493311217205314),(1654,1585381974309847072),(1655,4612122914324513988628),(1656,761196308224704645),(1657,262470492295739760873408970758),(1658,990909029500002437),(1659,8117526773515532419205),(1660,8117526774614708363397),(1661,1396163717401845785),(1662,1535832482132697113),(1663,4138077076589425978151056727736452),(1665,1108016365720846375),(1666,1139534415213011077),(1667,169334790332452),(1668,1108016365720846471),(1669,981897982156111924),(1670,828750302635253896),(1672,1261021641035620360),(1673,10330559516384411435016),(1674,1720444885033345121),(1676,8301994201055266668677),(1677,62871559003799853940744334),(1679,9445881521099197178046),(1680,25301082199),(1681,8523817047),(1682,1860038328989302809),(1683,207266464972825),(1684,12618144956902162350105),(1685,14647106643978392584196),(1687,12618969110132251762695),(1689,1711436585126027349),(1690,3468379737510031597576),(1691,1112492474403037348),(1692,959381083329708168),(1693,1711437685778645052),(1694,7859159753297432559769),(1695,12987079838376689066057),(1696,959367886237016214),(1697,6789122479188201316487),(1698,1400689311490039870),(1699,4612100396326377136153),(1700,1035941177416278159),(1701,139649252049017),(1702,46525130010744942251767831227258896409),(1704,12987070831177568526361),(1705,1010265462141159845005571407904),(1706,887275652884635668),(1707,262474118076930293647676858374),(1708,4612231004563995852822),(1710,227055460081702),(1711,7859141721854412128389),(1712,10847144917140509089798),(1713,1008905278953545780),(1714,9408978989464008540320),(1715,114859316620739711664037924),(1716,8264952076524132671509),(1718,138554371514557),(1719,810733705034899477),(1720,127006747828393),(1722,680110070025592902),(1723,1261055727976554521),(1724,633902378359595182179548192902),(1725,981897982155915292),(1727,113945169600282327395803156),(1730,55617081744409742328144007),(1731,15089819494548301324294),(1732,1720444884831682607),(1733,702645112807268373),(1734,9371648634557662142485),(1735,4612122915425703338009),(1736,139103388934313),(1737,1013431426018943096),(1738,1013429776952729720),(1742,8338883194402104443012),(1744,309514329408786528776199782420),(1745,1013431426018943123),(1746,4077219946676008323065723569094708),(1747,14093884496541143916583),(1748,252559716987521837668862337028),(1749,9408979015306290381007),(1750,1148541615004549240),(1751,8265145769249046364316),(1753,8264843975289668870229),(1754,227806659927573427674333478929),(1755,1112492474403037353),(1756,981896882443313287),(1757,9335065932723052249140),(1758,10330505457795518857223),(1759,1540340480276619346),(1761,32039744336098754963087385),(1762,77077839584549018143350918),(1763,129755862343813),(1764,8302016732800856170616),(1766,1585320401322639377),(1767,1585320401322582033),(1768,79172890533913),(1769,37782068178760806374227988),(1775,77378041649884595097936025),(1777,139646030504021),(1779,1139534415615606904),(1781,8117288054694178029629),(1782,9076838540037124710535),(1783,77380587498734498214191266),(1784,140204712648866),(1785,77380661434362020241326242),(1786,9445881522749001294014),(1788,2150150845246021596846513356718100),(1790,1391626030229389320),(1791,124258304303237),(1794,5755924636285153239122),(1795,436899747228983325)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2595119,get4 s2595119 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2595119 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe7c530803d0941 0xdb415588269947 0x77c2338772904f 0x21d4332850b0af2) (w 0x1a5c66d4ccb83ae 0x27de03a89f69a03 0x2ba687c6751079 0x2d242b34d178292)) (q (w 0x140c28a8c6e9693 0x13fc2878c349a3b 0xdac6f783709a5b 0x3406680816c9a63) (w 0x1cc2650cca11125 0x336a6a7c5030a2a 0x88c5304d5b89b2 0x144c3d34d6b8afa))) (q (q (w 0x29c44024d738a16 0x11f4395825e9afb 0xbe411c8c9f0d6a 0xa240118d2f04e2) (w 0x33ec17487e11812 0x1b6c34e867f116a 0x2584306873d0e66 0x97e0a78005056e)) (q (w 0x34a43e481b51261 0x202c0f38d16836b 0x2f8c642879f0a16 0x201c3de8d23102e) (w 0x162c026824904be 0x25845a7825e8e57 0x2a725a7c14f056e 0x348440b866110b2)))) (q (q (q (w 0x1f9c3de80710eca 0x1f840b681d7169e 0x183439e86db0d3a 0x53c2c5872b05ee) (w 0x22d447481b48e57 0x19220dac533029e 0x33ec2a286db0eb6 0x209c31d83370c1e)) (q (w 0x216c28587df0cca 0x35dc3d84649809a 0x75c3b98649065e 0x5bc039814f02da) (w 0x2d643494649829e 0xd0c63d46498c92 0x332c0b686930a8a 0x157442d86491096))) (q (q (w 0x32b2324c04d029e 0x1f9e3248875029e 0x21d43f381b50d25 0x22e467d46498c92) (w 0x37d40f3833702da 0x1ec42858d4f10ea 0x224c3038be3190a 0x1f7c42d8649122a)) (q (w 0x134395814f0c4a 0x3212324c72b1026 0x1a5c504472b8a16 0x209e07687848fcf) (w 0x183245ccabb18dd 0x37d468e46198c32 0x12aa5a7ccc3190a 0x2d660ab82e9009e))))) (q (q (q (q (w 0x258410985a7104d 0x1dfc02687870f26 0x120c24c46498c92 0x110400a83c6904f) (w 0x1041cc85970b26 0x17ec30f861d093e 0x29c41e3c57d0be2 0x156a656c50b0bf6)) (q (w 0x641be455b8902 0xe7c1cc8401002a 0xddc1bc84a49997 0x1ac1d488a886ef) (w 0x18ec2e38cac894b 0x7dc69848a998d6 0x108c5bc8c34995b 0x16e40dd81bf09a2))) (q (q (w 0xcbc6b981f718d6 0x5342ee44238f4e 0x12960a684a48b73 0x8022eec50b17b9) (w 0x19944544201842a 0x328210ac519065e 0x33ec46d86db0eb6 0xd0c299814f0c82)) (q (w 0x128c10a88a990ea 0x32b2650c04d10b6 0x22a4656c32f0cca 0x1343ef885b0a32) (w 0x18643d88ca105ee 0x22a6324810301e6 0x32862d38bdd1009 0x22a64548d231025)))) (q (q (q (w 0x1ed43cd872b0f55 0x1415b82008e57 0x345e2d388748403 0x1f9410a82f71959) (w 0x1cac5f1851910f2 0x40c45480f30946 0x169c42d42158c92 0x1cae244801885ef)) (q (w 0x217c429865f0845 0x22a4079804d042a 0xec210ac6490206 0x310c0b8804b089e) (w 0x52429f88ad0ace 0x162c25181e114be 0x22d449285a7111a 0x1cf4399873b0d3a))) (q (q (w 0x85445488930c1a 0x40c3cd8c848763 0x183439d89251ab6 0x1da211c1030f62) (w 0x108a3cdc0051a5e 0x85432483b117c6 0x310c0258b408763 0x14fc66d81710ace)) (q (w 0x5240f08535115a 0x1cec34e88b5124a 0x216c306873d0e66 0x18941d8881d10ae) (w 0x8543248107009a 0xec65b98170842b 0x78429a807508aa 0x120466c44238292)))))) (q (q (q (q (q (w 0x16025a0cc3b1a16 0x2d041c785c51806 0x2dce2ff810c9683 0x3cc2d38b411009) (w 0x205c02688070c92 0x192610a88131152 0x342c2d38c3b1009 0x201c32485030a2a)) (q (w 0x204c4548817009a 0x11ec2534649842a 0x19ac34781129153 0x11f44244113800a) (w 0x1e4c30c87968d1f 0x2d3a424c6490efe 0x1343c3877b0cc2 0x183439e86db0c0e))) (q (q (w 0x2124324877f0f26 0x21262948ae48ef7 0x1cf436d87610df1 0xbd43bd47618c1a) (w 0x11ac06080d29683 0x2fcc55583570076 0x120431d8bfd0f02 0x2de410480150c3a)) (q (w 0x4c5a086650af2 0x142c0bf817d0ec2 0x1dec093812b0236 0xc2c29487f88077) (w 0x30240fe866515ca 0x1994698417d8df2 0x1fc04086e882ff 0xec0be81fd0312)))) (q (q (q (w 0x1cf4399867f11d2 0x46c079850b0c1a 0x1f6a01dc77b0256 0xd0c31d817d8616) (w 0x2de410487310c3a 0x224c0fe86650af2 0x1dec28580f30076 0x19945bc8cca8077)) (q (w 0x5842408bb10a16 0xee3bd803b03fa 0x30412080791951 0x2aac23588db0956) (w 0x18ec538834302aa 0x14a4685861d0902 0x2b942bc8b790412 0x4ac392897f0cca))) (q (q (w 0x1ef43bd850b0236 0x204c650803b102e 0x5201dc50b0076 0x5fa060c4110876) (w 0x22d446e82cb0616 0x183439e87330cfe 0x5fc1a1817c86af 0x4c42483571126)) (q (w 0x46c0ba817902c6 0x4f428584a301e6 0x183452a889282eb 0x212425388b50e66) (w 0x142c0ba816108e6 0x5d601d813d0ef6 0x11ac40182ab06dd 0x2aac05b817702f2))))) (q (q (q (q (w 0x2ff40b086a714e2 0x18742408aef0c76 0x15e45bc82091a16 0x5d43de897f0cca) (w 0x1dec251850b0076 0x21d430c88788077 0x1e0201dc03b1016 0x64200838106fa)) (q (w 0xa645554175801e 0x12620bcc36f06e2 0x37d20bec5030902 0x8d43e442ab9be2) (w 0x1d865158c0886af 0xcfc6ab47f982da 0x28ae4c287b89093 0x40c365c6cb02d9))) (q (q (w 0x295615b814f03ce 0x1fb21abc15506ad 0x5542558357074e 0x21642ab4357916a) (w 0x2d060a787488aaf 0x2d3e177821b05b5 0x2ff63b980731095 0x181261dc2ef1b6d)) (q (w 0x83c10884010902 0xe0409b849e9943 0x100400c800f002a 0x31b2654c5c51996) (w 0x17ec24c4c6d8a32 0x34861a48c569a3b 0x229261dc3291875 0x1d4c0ba4d2383fa)))) (q (q (q (w 0x17142858ae50a96 0x7f45bc41758f42 0x176e2ed8d208ea7 0xc22690c5a70f09) (w 0x328464243098b4e 0x120453883090c0e 0x241c0ba85c51952 0x142c30d87a117c6)) (q (w 0x8842fe82da82eb 0x328619482ef12b6 0x36ac555859d0fa9 0x142c48285510bb6) (w 0x34c622d856e9a53 0x15ba6bbc0e3026d 0x2a1c67d4d8188c2 0x295e52b8992950f))) (q (q (w 0x332c654882d0f01 0x10041c0482d8a16 0x17ec27980151953 0x20b43c0896d14da) (w 0x2112416c50b1996 0x1fd2536c5ab0b42 0x29b653687ed0b3e 0x15a26c1c5511b55)) (q (w 0x1d044cb44ed89da 0x1d061a1815511b6 0x233246dc1dd1731 0x14cc3a04d9783ce) (w 0x11cc6df83de9b33 0x1fd26cdcb170126 0x1ffc42c8d9f8b3a 0x1d9a6d5c5a90f72))))))) (q (q (q (q (q (q (w 0x44a3b3c73b124a 0x181c6cf41138d1e 0x37c447e8c231bea 0x18326cfc7b90ffe) (w 0x24c1ef47678ece 0x36ac2d48d9e9b63 0x347668e863a9b3f 0x1e6a6cccd991b3d)) (q (w 0x365c3478a110042 0x1a7445a892502e2 0x1cf4399873b0db6 0x169c306814f0a66) (w 0x34761c98d1c8f37 0x15ec1ef83b90c95 0x33d40498d9b02fa 0x136422583930372))) (q (q (w 0x169c2b185670fda 0x36666cc8b6e9b37 0xf8a6cfccc31be9 0x15143a04dab8772) (w 0x13b622984ec9b6f 0x25a227dc6c109f5 0x22d45a4406d80da 0x1cec492873311d2)) (q (w 0x25a638f8c428d83 0xe4c4808cf513f5 0x24043cd877c9203 0x2c6c2be85810c62) (w 0x1fb41c987ff0b3a 0x15746cc86610b4e 0x11ec5f2877c8f37 0x159c3b187151b36)))) (q (q (q (w 0x22d44928a110ac6 0x1894399873b0d82 0x1ffc3fb87e9009a 0x3664251866114e6) (w 0x25a43cd860d0aba 0x3664251866114e6 0x36e41ef46c18aba 0x160431889008f37)) (q (w 0x1ba458d83930afa 0x1b062d486c092d3 0x118e231845d0c95 0x2eaa4fdc5ff0b0d) (w 0x36642ce896903c2 0x20f2360c6c10aba 0x137e2b3856309be 0xdc41b7829f1555))) (q (q (w 0xac404881f901b2 0x3a40b1496985ea 0x25c1f34a11847e 0x32cc3934a738726) (w 0x34009820b041a 0x5446954b49802e 0x30560a78c1497cb 0x32ce08380f70ce9)) (q (w 0x11b2695c0830f81 0x29cc6f88209130e 0x35940fc86610612 0x1574251855705ea) (w 0x1e322abc6610d82 0x169c4c24d9b8ef6 0x16746cd86c10aae 0x29cc4928cec8aaf))))) (q (q (q (q (w 0x2616306884f0e76 0x6e41c98bc707c5 0x26125e3cd6b012e 0x366c36085a70e82) (w 0x213a3a0c59d0aae 0x297c3a049858b4e 0x30522abc4a30aae 0x167439e87ad0d3a)) (q (w 0x19245f1858d0c1a 0x220a3a0c55702ca 0x167440686198c32 0x155c0b286490e82) (w 0x3b41058bc68aaf 0xbbc56d89c68c93 0x1d0618482210652 0x3b42d387c710cd))) (q (q (w 0x1b045e3c7410442 0x16743c645578aae 0x545b98b1699db 0x5f41f18437079a) (w 0xf361c9809714e6 0x186258bc59d0f59 0x79c58b859d17c6 0x1d042c683cd19da)) (q (w 0x155c36084a30612 0x1d062d387a48c33 0xac40c08a1104b5 0xc142e280b30122) (w 0xcbc1e381bf0376 0x7743a08519024e 0x1dec6c8864905ea 0x18645e3857d1ad6)))) (q (q (q (w 0x155c0eb86c10946 0xc1600783808167 0xf1e44185a3109d 0x155e40685a31009) (w 0x1dea072c0e5026d 0x186607686490442 0x1b061f3805707b9 0x2c6a4a8c9510f2d)) (q (w 0x3dc5f34a118b3a 0x5341d784aa9637 0x234e23e88d296e7 0x32820bacd2902e9) (w 0x32fc5384bc78cca 0x20c5a283e697cf 0x5f424182230e22 0xc241c98a7117ce))) (q (q (w 0x28442ce886f0a16 0x2d8c3994be78166 0x32fe2d3884296c7 0xe7c2c34d298166) (w 0x1a746454d9b8456 0xec33081749917 0xee6948be70166 0x11ac18f80910861)) (q (w 0x5d62bc817f0412 0x142c3748bc70075 0x18c46cc403b9a52 0x16043bd8bf31202) (w 0x2f9c30c857d0726 0x2cc5b7417f8076 0x2ce5f3803b0c32 0xe045a283bf07b9)))))) (q (q (q (q (q (w 0x2f74538817d0242 0x5fc11580b30a16 0xec07683930416 0x153c258403b97ce) (w 0x5f623f89ba8167 0x12c20bfc08d1abd 0x2724248431f88fe 0x1866085816c8863)) (q (w 0x6a60d4883d0ac9 0xba2119c2310465 0x3dc08382331062 0x25dc57a4631856e) (w 0xa645624831821e 0x240632f86e68533 0x3a418081b30331 0x11aa0d9c63b01d3))) (q (q (w 0x29c44bbc3f307f2 0x216c4ddc48109fe 0x2bd627f8ae4958b 0x18ea5e3ca2f10d9) (w 0x23245e34be78c3a 0x2f9c555859d10c6 0x1f3c3c4895b1012 0x13fc2b981d70c3a)) (q (w 0x2c3467648c9809a 0x163416886cf0d36 0x18ec2c2830b0426 0x12cc6b785f307ae) (w 0x75c0d9895b096a 0x2a8c26a856f0ae6 0x2bd44648485131e 0xb4627f85730c3a)))) (q (q (q (w 0x66425980110791 0x3a631d830101d2 0x15bc1f983f917fd 0x263a0ccc4ff0ae6) (w 0x13fc30e857309aa 0x13562d3884087af 0x6cc0cf48c9809a 0x263c074c0e90c16)) (q (w 0xb4423581f51192 0x15bc30e83f307f2 0x3a20d9c4ff0ae6 0x13fc2b9861d07f2) (w 0x21a4074c3d7131e 0x22ba168c1b3009a 0x256c4098c5d122e 0x2404449863b0616))) (q (q (w 0xb443c988691546 0x13427f861d07f2 0x6ce27f8ae50366 0x202426b83230361) (w 0x187401d848102c2 0x169c41f42d189fe 0x187431d82d10647 0x6cc07484ff0ae6)) (q (w 0x303c07284d681d3 0xb1c191848102c2 0x6644bb81f501d2 0x13fc2b9856f0c3a) (w 0xc040d840e58366 0x1874240816109ae 0x39431d885b09fe 0x6cc27f85730c3a))))) (q (q (q (q (w 0x3a62338ac481cb 0x2154551821510a1 0x2b943c388070b3a 0x119c4dd80e912b6) (w 0x13fc2b780e50366 0x13440440e58c3a 0x1cc41f40e9900e 0x13437a40738eda)) (q (w 0x10fc67b41998076 0x6ce1da84b08363 0x2cf2168c54d1a61 0x6ca180c60d03be) (w 0xb4439841b38a9a 0x19942d5884b111e 0x153429343d78ff6 0x1c60388d1087e7))) (q (q (w 0x30d2293c0190275 0x12c2464cb5d009a 0x16145e989778bfe 0x1ede30487b69377) (w 0x379c2d885ad0c95 0x90a562c4ff0a1e 0x12c425985ff02b6 0x182c562854d0782)) (q (w 0x15241eb4a6d94da 0x1ba433281fd0ae6 0xdf464443d794da 0x30d400a80190802) (w 0xfaa536c46516ae 0x320c05b43eb8a9a 0x25a40bc880308ca 0x26840c5832d1556)))) (q (q (q (w 0x2441b8836f1692 0x7f433280c90562 0x13fc29340b785ea 0x16ec2358afd0a16) (w 0xaa44d080b703fa 0x2de33283d705ea 0xa8414c85f90b25 0xbd433282a906de)) (q (w 0x23e45d9863703fa 0x4ec0ac8d0d090e 0x143c57e8209082a 0xaa44d085bb016e) (w 0x7f41eb82f50cca 0x43c4b98c08816f 0xadc17386f50daa 0xe0400d872502c2))) (q (q (w 0x6145e6813d02b2 0x268413385bb016e 0xdbc19b83710616 0xf5c17a86650552) (w 0x320c67840b783fa 0x19941548299016e 0x2de1eb82f503fa 0x2bfa064c54901c9)) (q (w 0x2aac20a84110416 0x199428785d915fa 0x169c2d8416183fa 0x32405b81610e62) (w 0x169c40240b78cca 0x26ea0bcc81302c3 0xbd45bc850b0742 0x15dc21b83ef07ae)))))))) (q (q (q (q (q (q (q (w 0x199405b854d03fa 0xf5c1fb8cf1007a 0x10dc259815902b6 0x15340fe86650aee) (w 0x82c4dd4267816e 0x15dc1d0843704ce 0xfbc5bc854d0a16 0x7f41eb82f5016e)) (q (w 0x16a432540b78cca 0x2dc1f98abb0e62 0x9bc0fe86650192 0x64200837d15e6) (w 0x32455d800f002a 0x19940fe80b707e6 0x2ce30480b2816f 0x1c42133c15d1255))) (q (q (w 0x1cc405b82670b3a 0x99e33280c907ee 0x542a68bcb07c9 0x2bcc133826f968a) (w 0x12e2133c6650192 0xa66009840102ba 0x2bcc133826f0701 0x199406480b70532)) (q (w 0x118402988fa84cf 0x17c44b2426f877a 0x1714196c6370533 0x199428783bd04de) (w 0x22bc138819084df 0x1b644b986a9145a 0x1c9415b8c5d0daa 0x82c0a383431686)))) (q (q (q (w 0x1be437a87270036 0x9bc1f887170dde 0x7fc0fb85290272 0x324c55d84610ade) (w 0x199413384030a1e 0x3c00dc0b7000a 0x240ae42678032 0x1252138c01b04df)) (q (w 0x1a740848173004a 0xe8638d89190e46 0xf5e2ea83c118a9 0x5b2200c3171855) (w 0x148a293c1710042 0x132e250849d0996 0x16ee3b280931009 0x18de66585090931))) (q (q (w 0xc5433d46ef8b62 0x8ac56f8a608cf7 0x11c01284d29007 0x5b40b984950922) (w 0x17dc30184b0808f 0xdfc1c084b089a7 0x23ee309887c91f3 0xc4627783110c5a)) (q (w 0x29da47dc61511f5 0x2a6c1b54965874e 0xadc543496983ee 0x13401d88529343) (w 0x202401d80e89377 0x29de0148c9e81d3 0x1eda379c5a70de5 0x169451547b78a9e))))) (q (q (q (q (w 0x167441a45a58b46 0x28ae0098017001a 0x233a543c5091571 0x16943ef4ab98686) (w 0x16d61a185b48b4b 0x2b16331854f0aed 0x2a26108820b1511 0x12aa572c5830b96)) (q (w 0x98c5724af5874a 0x161a131c2110416 0x337439d4ae5883e 0x24644618a2495fb) (w 0x1282512c60d0e6a 0x153c53e4aff8a1a 0x83449186f2961b 0x66437d860b0422))) (q (q (w 0x4c00b800d106a 0x26da106ca2b0faa 0x83e105820f05e2 0x302a106c20d04c5) (w 0x1cf2108c54f0c12 0x37ac315426398ce 0x1c42379c5bf040a 0x138431647d58c16)) (q (w 0x28ae3068834936f 0x271c491824f07c5 0x16742d8857b0e22 0xff41c185a70b52) (w 0xfc41fb837f06fa 0x136c5bb4b3d841a 0x2d262e086289687 0x165c2c8829d0bbd)))) (q (q (q (w 0xe0c2ce871116af 0x1f5410683f706fe 0x1c4641a86410b3a 0x1c9a3eac1e10c31) (w 0x115422c85b11b62 0xdfc1be83fd0896 0x16c610683f107ee 0x1bdc393c7af1af5)) (q (w 0x158426c84e709d2 0x16c4294873b124a 0x1c4437c854f1972 0x8341fe83f107ee) (w 0x2cf22d8c8350c1a 0x1c4437c88350c12 0x16c62d886f5167b 0x19a437b84d90e4d))) (q (q (w 0x1cec4928b6d0ac6 0x78459e86f51456 0x153c65c85b10e2e 0xfc41fe83f70a52) (w 0x12c438886f9041a 0x1824106838106fe 0x33622d8c7110df2 0xe0c4ec46f59ab6)) (q (w 0x16c45ae819906fa 0xfc41fb83fd106a 0x17ac4d24199841a 0xe9435b82388707) (w 0x16c62a68c7687fb 0x243a35bc54918ed 0x36dc449471183fa 0x39632f80e48e2f)))))) (q (q (q (q (q (w 0xf74393c9bf13b1 0x8b401983e0937f 0x27642c08281082a 0x1d260a387489457) (w 0x1bea59ec12b0939 0x2a425bbc07f0116 0x19f416785eb0bda 0x25cc4618d668cfb)) (q (w 0x20c618b88309523 0x16fc10981a7078d 0x23b442f8a910c5e 0x13bc18b87351186) (w 0x84c2df8bd70c1a 0x13bc18b8a910c5e 0x69e30687351186 0xf1e02684e71129))) (q (q (w 0xec2548c4eb0ad1 0xadc52b407580ea 0x36c21e80d28763 0x27625d9c1f314af) (w 0x14d44b24bc78afa 0x14c4226897497cf 0x2ffe07b8c9e97e7 0x5725cacb950965)) (q (w 0x12e41ef80e300a6 0x13f45798a4d193a 0x1f9623f87e5126a 0x5b2526c60d1125) (w 0x2d4e0f38bd116a6 0x3cc109894712a1 0x2d4a4a3c85f14a2 0x4843da86f9077a)))) (q (q (q (w 0x21e468388170266 0x24944a381650fca 0x1cf439d869d0cfe 0x30a41c98213149a) (w 0x217c528803d01e6 0x110422284b28fcb 0x224c3f28984928f 0x25466f682428fcb)) (q (w 0x293628b8505001d 0xace30583c10565 0x68257ecafd0c19 0x2df20d0c1bf099e) (w 0x11cc66f4b538906 0x145c144849f193e 0x1b6c4ec8cfb05d2 0x41c39e857d0f6a))) (q (q (w 0x220c079810301ee 0x16744b0860d0726 0xec109883b130a 0x205c15b8249029e) (w 0x2df60e284aa9077 0x21b442f82211075 0x8ca41dc8930fca 0x20ec6a54bd1861e)) (q (w 0xf4678483b9126 0xc5c4af89e2807b 0x205c24d850d0f6a 0x2f340b184830f9a) (w 0x21b401d88950426 0x2612605c1fd05ea 0x302c0c2491d923a 0x2472605c1fd05ea))))) (q (q (q (q (w 0x1be403f818900c2 0x7f401e8c0b0236 0xbd444987e510be 0x1dd201ec83b0f2e) (w 0x1be60488a5f191a 0x2d6418a830f1091 0x278c47085a30f92 0x9244468a5f056e)) (q (w 0x22d439e867f0db6 0x4f4436860d0e66 0x49c541884f0426 0x69c3da81ef05ea) (w 0xec44a821f102e 0x60248ec87910da 0x2a0c427891d0df2 0x24943da812703de))) (q (q (w 0x183440b873b034e 0xbd401e8879043e 0x1f94436803b112a 0x20ec3cb889310be) (w 0x2cf201ec8931a96 0x141424d41a7872a 0x1f960938afe8df3 0x371c1f384611339)) (q (w 0x48424d483b872e 0xca4587491d8906 0x126c01a87c2933b 0x14343f28bcd0316) (w 0x1c7c2b447c383e2 0x165627385950e3f 0x1f961f783f90a45 0x2bce57983b5001d)))) (q (q (q (w 0x248c39289eb0081 0x37c674860b1b22 0x27ae629858d0afa 0x132421c84131a15) (w 0x2cf60718a5095ff 0x22d46928ac70955 0xe6463a4ac7829e 0x30ae09181829817)) (q (w 0x195263ac2a3018d 0x104c1f341938326 0x327600481369907 0x337623a84e7126d) (w 0x29fa66fc9df0ac1 0xaec11940ef81de 0x7bc3f58dde94ff 0x27de4fb8a088fd7))) (q (q (w 0x28f64c98a3d11c9 0x34a6405897f1589 0x342a6adc1e30ad1 0x2bfc1ee4d5f8c6e) (w 0x15a257fcb650776 0x2bfc2c64d679882 0x2bfe0b083931852 0x35be5ce8b850791)) (q (w 0x19b263ac44918e9 0x3a26bdc06f00d6 0x182c57b49eb93d6 0x10ec21b89eb0aae) (w 0x27ac234455781d2 0x155e2ab8dbb0826 0x202c26c844b0e3d 0x1c7c0f0877e8e3f))))))) (q (q (q (q (q (q (w 0x1364380471f9016 0x1c062ab880b102a 0xd1c0cc8a9b0585 0x874111823d0526) (w 0xac417a825d04b6 0x314c2c689d3012a 0x1c0440b846908da 0xfe426684cf0e3e)) (q (w 0x104c3de851d0a42 0x18444d242938aae 0x1dfc5d08a988587 0x4ec54144698f3e) (w 0x25c4a7883b1a1a 0x314c28085a908d2 0x20240b0845b1a16 0x201c2ab88150826))) (q (q (w 0x342a234c2930ada 0x58428ec45b1546 0x104c149858d08d2 0x11a61c98bc68527) (w 0xa4c0b085570826 0x14ec4b542938b1a 0x15b646888b28aaf 0x2762380c43b086e)) (q (w 0x26bc1c9871f8bfe 0xa4e14988128f7b 0x1204149859f1af9 0x11644d9496b900e) (w 0x183448f8b629367 0x204a48fc343028e 0xac4fc49eb93d6 0xaae30482aa95ef)))) (q (q (q (w 0x2d8e33086091be5 0x6625e3c6610555 0xa742cb4d7d81be 0x177c30583bb0afa) (w 0x2041ef429b8536 0x24062a789009b33 0xbf25e1c08d1785 0x14ec48f42bb8576)) (q (w 0x15661f7855885fb 0x247e4528a350e21 0x28d62bb82930ae5 0x123a486c3431219) (w 0xf146314db199e6 0x120c08f8cd898c7 0x2bfe57f88129b73 0x5f257cc12b15f1))) (q (q (w 0x198c51a4dbb8256 0x14ec6254a358a9e 0x32760088c9c9897 0x2efe24c8bbf09ad) (w 0x321a6dfc1470efd 0x18845c04c8783d6 0x371e2d388129b83 0x195c17f82a1139d)) (q (w 0x11345cd42ff8c36 0x372e14f80c6889b 0x2802326c0eb0c99 0x1c8c33f810f1392) (w 0x177a4e4c71b1232 0x15f46c842a18542 0x2b9c243815c8bbf 0x3646304854f0962))))) (q (q (q (q (w 0x2994083802312c1 0x1e2408187a894cb 0x20dc01d881c9bab 0x1614530837c906f) (w 0x375c11581989baf 0x183439b89fc9baf 0x27fe24289fe8e6f 0xe76115839d0b0d)) (q (w 0x4be08e812f0331 0x161e3c3804d0f11 0x37663f7804d0fe1 0x1f7650f810f0fb9) (w 0x1ea26edcccb0b01 0x2144404886b143e 0x213450f87a49bbb 0x16ac4254a1f907e))) (q (q (w 0x378637487fb1bbf 0x379642d804d10d1 0x127424c85051939 0x13840674de98902) (w 0x4ac1fb40cf88ee 0x14243254deb8236 0xbe418c4ded89fa 0xfae0ff83ea8633)) (q (w 0x8ac16e82c10331 0x8341a34def85c6 0x2c363048b0c9be7 0x37de1738d6105d1) (w 0xbfa6fdc3c9096d 0x121c3924e018cbe 0x226c1478b8c9c07 0x13f42848730851f)))) (q (q (q (w 0x34b62858d2c9c13 0x3922edc6630bb5 0x99440f40e58a96 0x219e1068866903f) (w 0x2d3a397c1ed0e5d 0x14246c04b4f864a 0x200e09a88029b03 0x1ada705c1fd1589)) (q (w 0x155438046b7890a 0x32b62898cac8e03 0x1472536c45f14d9 0x15542b6451d88c2) (w 0x1f7618b87dc8adb 0xf3218cc5af0631 0xe945f943cd8c92 0xdde1bb87a28b5f))) (q (q (w 0x1c5215cc0f70571 0x23c41d4407880e 0x84610883ca8e2b 0x36c06a8295018d) (w 0xf2e4e98d7c852b 0x329c192804119d9 0x1846aa83e28f47 0x62c38a80f30332)) (q (w 0x25c17a81891a1a 0x1ff238ac1fd009a 0x30f42b8483b8b52 0x368c5ea818307b6) (w 0xedc1df8199022e 0x273450881fd0746 0x20ec23a82b71062 0xf6e38a8c53009a)))))) (q (q (q (q (q (w 0x181c2b8cacb1a95 0x28442be80110486 0x15c25f9c04d1076 0xf945a28501123e) (w 0xf6c5f981990102 0xadc41889cd03fa 0x314c026883b08ea 0x2f541f143db8e2a)) (q (w 0x23409183970306 0xadc41889cd07b6 0x13438a8c531076 0x6121edc1fd08ea) (w 0xefc0cc81191aea 0x2f322b8ca110746 0xe145f981991052 0x28442be8571137e))) (q (q (w 0x25c3e04571809a 0xbc467285710e2b 0xf6e10681fd07b6 0x15c61068d2b0331) (w 0x15c400882ef179d 0x247e2ce88809053 0x1f8434a89191532 0x9543d1823d162e)) (q (w 0xb6c4a0826b00ce 0x88465387c1169e 0xb0441480f3023a 0xf6c106804d0ae2) (w 0x23c3e0457185de 0x30da2b8c20d0ae2 0x1cf434e816f0b6e 0x1cd448c84910816)))) (q (q (q (w 0x16de4c484750c1a 0x1b1636e8d890d89 0x19c449781c90d1d 0x1b6c26388b502a2) (w 0x326439e87350e66 0x11d43bf82b70c1a 0x54423a85b282a3 0xf6c2b880f3000a)) (q (w 0x35fc3ca4151879e 0x27e2263c005009a 0x16dc44f8003085e 0x183439988b5186e) (w 0x124c20583cf0292 0x9a430684c709c2 0x246424883db0ae2 0x1bcc2c4400388ea))) (q (q (w 0x258460482130c4e 0xc3bb877f03ee 0x136430684c7152e 0x1342498491070a) (w 0x24644b9815107b6 0x11d42b882691186 0xadc0aa84a88007 0x16743bf80ff0222)) (q (w 0x1ccc45a873d0db6 0xbac0e2819a82a3 0x9a61c5804f0096 0x53c6478bf5085e) (w 0x11d40a8810901f2 0x22d439e86db0b3a 0xf3c001860d0e66 0xe5cf857107b6))))) (q (q (q (q (w 0x1b6c08480f904d1 0x323c39e8d7f085e 0x140a7860d186e 0xf6c5d583590b3a) (w 0x3022001c003079e 0xe8c6164151821e 0xd66019809884d3 0x123c2488b3115ed)) (q (w 0x10be5648bc887b7 0x31ca249c5a71099 0x292c6b844a98cc6 0x1f7439a81611232) (w 0x13d41848de10c1a 0x15c60078198898f 0x584110812f0641 0x1ce46f082b5056e))) (q (q (w 0x165c117823f047a 0x1cf43a086db04d2 0x181c249860d098e 0x8346f083090afa) (w 0x9a60018475009a 0xc860268acb0925 0x15f46b882211b39 0x9a41908984898f)) (q (w 0x9d44f142698006 0x1cf433f83151a76 0x243213ac7351186 0x153c70043218a76) (w 0x5c40a58d868b67 0x13922dbcd7b02e6 0x4a4678445188a2 0x189e18b88f489cb)))) (q (q (q (w 0xbe617d82f905cd 0xbee305857d1245 0x276239cc12910e5 0x2ac0de47a3883e) (w 0x18242a78c768fc3 0x23d608f8c109053 0x2436026803b10a9 0x2e32205c40b1691)) (q (w 0x1832216c42d0856 0x564078427584ea 0x2bcc1de837f032e 0xe7c601858481e3) (w 0x24c66341978446 0x170436f492385e2 0x18b431482f904ee 0x1ff401d87ee85f3))) (q (q (w 0x24be38085768dbf 0x30ba4c4c08d1855 0x13f453849f98a1a 0x250412a4a4b8902) (w 0x2a5e1778221194e 0x29e254cc2691121 0x14d42174ac981e6 0x10be4488a9910ee)) (q (w 0x2a660a782351bf1 0x19fc0b7824b1439 0x227c383870f0d3a 0xadc23a814f0216) (w 0x2bde1c88b868497 0x2d32598c7e30e29 0x182c1dd857d12a2 0xe4406685809693))))))))) (q (q (q (q (q (q (q (q (w 0x19d467584de819b 0x32c2003c0070cda 0x137e0968af90066 0x2be64488b310925) (w 0x124423b847919e5 0x56c1b94b31892a 0x23661a188d886e7 0x20ea5a7c5390de1)) (q (w 0xf9257cc89115f2 0x20f45484b878772 0x354c298852b07da 0x2e7e093818a9523) (w 0x36925d5c4591ab5 0x1dfc3cf85bb06e6 0x75c40281e103ba 0x26e60fc89b88b77))) (q (q (w 0x2afc68680610331 0xe6c2504bcf8312 0x2f562948d348737 0x2fce1cb808f07cd) (w 0x16025fac4150b11 0x16dc37847a38f46 0x1144226813f07da 0x149c45f444d89b6)) (q (w 0x1584204862888a3 0x234c228440989d6 0x14d40f088ad0292 0x16de2418cd888a3) (w 0xf6a226c1e10899 0xf6e69986290bd2 0x582608cc531025 0x2052615c81313d6)))) (q (q (q (w 0x309c40589eb0ea2 0x1d4640981611026 0xdd2613cc271025 0x124424783ad0056) (w 0x19244038475140e 0x24642c685a702c2 0xfa460885610e36 0x204c61388b50d1e)) (q (w 0xeb6405844f0a62 0x24f40f78a8302c1 0x139c277879f07d3 0x205460882f5075a) (w 0x202c40984a301d2 0x181c2be8ac6875b 0x53c25583ab101a 0x309c45a83ad0efe))) (q (q (w 0x202c3a888170a62 0x1ae42288d608757 0x17a423d84090dba 0x31ec25584a7009e) (w 0x924400880f0f92 0x1dfc0a783ab1822 0x1cd4461873d0d3a 0x1cec4928733116a)) (q (w 0x3a440a880b0c1a 0x202c29a88130946 0x9244a783e8875b 0x139c277879f1822) (w 0x3a440a880b075a 0xf6a1f4c8130946 0x1c642b084530bce 0x1c2445a89191186))))) (q (q (q (q (w 0x304432488071792 0x204c25180e9102a 0xfa41d683ab1016 0x16346b18dc7100a) (w 0x253c2dd43ab9026 0x3044124880b03c6 0x24942b183ab1012 0x205427383cf0e76)) (q (w 0x2bfc403880b13d6 0x204c30683ab1012 0x1134402417982f2 0x1dfc400880f13d6) (w 0x249439e869d100e 0x202457f860d0e76 0xeb6409880b0756 0x24941d68d511029))) (q (q (w 0x2bfc403860d0e76 0x1dfc1d588091016 0x2cb20bcc81302f2 0x205439d89250bce) (w 0x201c409860d075a 0xeac404880b15fe 0x2cb4504842b07b6 0x205427381790b2a)) (q (w 0x230c48c8807075a 0x183439d89250e6a 0x202c1d5880915fe 0x202c3bf81e11026) (w 0x163460083ca82f3 0x205c608881302c2 0x5e41d588090ea2 0xeae0a58dbc82f3)))) (q (q (q (w 0x1cd434e89191662 0x316c6c443ad8e7a 0x2a940bc43cb92a6 0x204c22d816087b7) (w 0x181c60343e982f2 0x120426b880d058a 0xfa4685862112d6 0x9a4403829307b6)) (q (w 0xa4e0bc88131012 0x5e4149846102c1 0x209c39242939026 0xe4c4e98bf30a12) (w 0x314c0b0858d08d2 0x2024134880701d2 0x205c14981791026 0x5e428e816081d3))) (q (q (w 0x204c2c6881301d2 0xf6e1fc8dc08527 0x3a42a781ff0aed 0x198c1498179102e) (w 0x28d21f4c179102e 0x205c0bc80e903ee 0x284c0f2816c889b 0x1cf434e844d0f3e)) (q (w 0x1dfc57f860d100e 0xa4c1f487651a52 0x205c0bc855d1026 0x30ac40a429381d2) (w 0x205c51a80e887d3 0x25fc6df40e982f2 0xa4c07481790aba 0x11841c783dc81d3)))))) (q (q (q (q (q (w 0xfa4312846902f2 0x6ca149c81302c2 0x14745ab8bf31c06 0x9a4404860b19d2) (w 0x5842be8293100e 0x19040bc881318a6 0x3a6409858d01d2 0x292c6af84830e49)) (q (w 0x202413488071ad6 0x5841dd83b7077e 0x3a40bc881318a6 0x3522074c8130b1a) (w 0x8fc54b41618886 0x16a42ce87f110c6 0x46409486fb0f9e 0x39451b88c882f3))) (q (q (w 0x3945ae42939576 0x1e842bc8b79082a 0x43c60d43e98a16 0x11362a587108887) (w 0x2daa247ca2701d1 0x329c074451d89ea 0x13fc2878b5c8b1b 0xca619480e88b77)) (q (w 0x1bda2f3c06307c5 0x2a5c12e80550f9a 0x88465389411006 0x156177803b0fc6) (w 0x16c635b85b10029 0x181c35bc6210cad 0x78429a80748d73 0x1b76274885c80eb)))) (q (q (q (w 0x1b1237bc95f115d 0x1b1644d86470866 0x1c964518b8318b5 0x36a23a8c555160d) (w 0x46c0cc4765867e 0x1e7e0ad8c628eff 0x278215ec2bd14fd 0x246418b8a010bd2)) (q (w 0x1e8627385690e36 0x1f8e435842f10b9 0x3172400c55307b5 0x1242401c6c9116e) (w 0x47c0cc480589ce 0x42c67748078262 0x202e5b48c5c9013 0x24a2406cdb710bd))) (q (q (w 0x18646d086950bda 0x98c30646198216 0x203e1098d0684c7 0x2562409c54f16c5) (w 0x205631085530912 0x2d6240bc30f1811 0x15ca413cc9f0a6a 0x2272451c1f70a1a)) (q (w 0xdd2494cc5d0dae 0x11e4206802d008a 0x201451284950332 0x3cc08b812312c2) (w 0x183439a891909ce 0xeec6cc8198881b 0x2040cc48059802 0x67a0c1c9890306))))) (q (q (q (q (w 0x1c420cfc6090aa6 0x14244a2493d89fa 0x25861b98198928b 0x6624b5cbad159e) (w 0x15f44df497f979a 0x26fe50883931313 0x94202814b18bd 0x15a40b9847908ee)) (q (w 0x290460b866902da 0x1a740f384e9020a 0x249439a89190e7a 0x25aa012c60d0e76) (w 0x2d2c546440585e2 0x274e0a3819a8cd3 0x2c024f5c4e91731 0x13bc1c14a07833e))) (q (q (w 0xe2a1c1c627062e 0x310c214804b08a2 0x14d45f788ad0ace 0x1cec4928733116a) (w 0x1cf434e852702e2 0x14e4023404b83c2 0x42c2738b6d0b2a 0x246439e869d03c2)) (q (w 0x1cec49287351186 0x18344ae8382808f 0xb4418f85248707 0xfbc1fc83b50a9a) (w 0x1e1c001878885a3 0xe2e08586cc8007 0x10a6436826910bd 0x1b363d482690f4d)))) (q (q (q (w 0x284e431826910a9 0x68619581a1036d 0x21ac3f180551075 0x6de57c879480ab) (w 0x1e9a112c2250e71 0x2eea39cc4e709de 0xfda41dcc1f03ba 0x24344314a358062)) (q (w 0x26ee4dd8860921b 0x12aa51bc54b0d71 0x23d40cc4a0d941a 0xf042b64a41985e) (w 0x11942bc456d8baa 0x1e9c02687a894ff 0x19d633a8a90954b 0x10ba03ac14900e9))) (q (q (w 0x10ba548c04d19ba 0xb8257fc04d1992 0x22a2583c2c10242 0x1524665452b8a56) (w 0x2bd657a8be89153 0xe6a5aec0f318f1 0x12aa1cdc00f149a 0x337a0abc1570752)) (q (w 0xf925b4c4dd0c26 0x2dae1f184710182 0x2a725d6c15b0331 0xaf41754bbb83f2) (w 0x315a15ec00505ce 0x17fc63e4bc98baa 0x2e225f4cc63078a 0x19a40744bad975a))))))) (q (q (q (q (q (q (w 0x1418a8bd08cd3 0x2eb40ac8b8897a3 0x2b3c566897e975b 0x7bc4b88125064e) (w 0xd0c0ee89f292e3 0x338c54a497f8a76 0x4445e84bf3953a 0x120437c40ff81fe)) (q (w 0x2bae56a8aea8df3 0xc124f4c9e916f5 0xc16230845b168a 0x2f461df8ad507c5) (w 0x2daa007c00f1951 0x15c25b5c05300be 0x368c2808571802a 0x642b845018a22))) (q (q (w 0x29fe0fa8a7e8ae3 0x251a608c9510965 0x30421e0c3c112a2 0x1874464494792ee) (w 0x17542aa89ce9193 0x3e00a800e92ef 0x15c200ac9191661 0x15c2608c5070a36)) (q (w 0x321428ac5030a2a 0x2cac4f34c1f8ada 0x279e0a3853b0686 0xfac5368d2d0af1) (w 0x319c3ad4a6d83fe 0x309e5ce85709657 0x2cb2615c4610ae1 0x1a5c6e74c2d9882)))) (q (q (q (w 0x35ec0b84c3d995e 0x11f40e486709883 0xec410b820106ee 0x22d400286c30c62) (w 0x22dc174823119f6 0x189a0e4c2b7029e 0x15c2100c1031bfa 0x15cc5bc82178a96)) (q (w 0x19ec0e4423194fe 0xcdc4d041c9856e 0xfbc21d8aae86ef 0xec61ed8b810ca6) (w 0x15bc2bb81f10a49 0x23d2318c3f907de 0x1d840b446718a1a 0xc5c48886268cf7))) (q (q (w 0xd0c6a2476189ea 0x120c1824a7f98ba 0xe4c5258a7107ce 0x15c45a28b86955f) (w 0x2e1e28c8c2e9703 0xf6a114c27d0451 0x2efc24d43db8c12 0x3a2281c61d0a06)) (q (w 0x4146da461d864e 0x35e467b4bbf88ea 0x315e380850098a7 0x86262dc5350fe5) (w 0x1a42339c6730d62 0x173c19046b19656 0x317e2e786b09657 0x273a52ac30b14a9))))) (q (q (q (q (w 0x18242aa88b30882 0x12642a98cca9167 0x11fc4598c2305fe 0x198401d87f10c12) (w 0x236a17fc7fb0f72 0x308e3fe84ef0a52 0x132e5ef89950995 0xe0c3be87831519)) (q (w 0x68c2ae84cb01d2 0x182423f8c770ffa 0x195c19b8d58951b 0x1e0c580849b099a) (w 0x15741c183170efa 0x12d409e8c770346 0x1ff4277860908fe 0x5741138b0698e7))) (q (q (w 0xd1c1928b4b05e2 0x2c0424d84cd0cae 0x2a3463980e917be 0x1fec0d1855d0f72) (w 0x182425a8c7705fe 0xd3c5a54a8d88fe 0x325c06c434f86a6 0x1fb43b1844b16ca)) (q (w 0x24945048dcf0ad2 0x18340cd873b00ce 0x24cc1b0836303ce 0x5721a9c4ef0ff6) (w 0x175c1e48b5f080a 0xd4c5a5835f144e 0x126c266834f0cba 0x1ee45ef84cb1602)))) (q (q (q (w 0xbfc3fe81a30aba 0x12d409e84b118ee 0xd3e546847f0c12 0x1fd43c1817d1759) (w 0x3a41c1859d0efa 0x1ff43fd87b9069e 0x182423f8c7705fe 0x1ffc17f87fb1846)) (q (w 0x2d545898798869f 0x1fec3ff847f069e 0x3ec64c8682869f 0x32444d28c090bd2) (w 0x1cf433f82b7062e 0x14c42b040fb8e6a 0x13bc07d4353889e 0x7743b340fb8c1a))) (q (q (w 0xd3c3f8836389de 0x1ffc3fd82ff0ffa 0x1341b1842e85ff 0x25ac3f6434f8ff6) (w 0x15a43b1845503f2 0x249417881dd1756 0x1834074877d0e76 0x1fdc3f487dd004a)) (q (w 0xd3c3f884e90ff6 0x107c6d78b6286c7 0x15743dc8b3f120e 0x237a1e4c61b0cc2) (w 0x280419b84731632 0x14a436d89191642 0x18344f5873d0e6a 0xf2407481dd0c12)))))) (q (q (q (q (q (w 0xd3c3f883630ffa 0x1fec3ff82ff0fde 0x13a446d42ff8346 0x146c155864a869f) (w 0x19843dc89070f76 0x299a1b1cbe31bb2 0x1d8c3be81ed055e 0x2eac34284490876)) (q (w 0x155419b8347139e 0x146c283864b1bea 0x182433087b909b2 0x1b6c1b180e91bb2) (w 0x183439d89250e7a 0x7b63d787fb17c6 0x30721b1c1271359 0x145c61443c98a2e))) (q (q (w 0x149c0228cc08997 0x51c14a84db027e 0x1fbc20183ef03c2 0x1d8c0f980ad0996) (w 0x1fa42258459089e 0x249439e869d0fee 0xbfc3ce860d0e76 0x78459644cd8ff6)) (q (w 0x24943fe84cb0fde 0x7b430684cd0e76 0x1fec3ff82ff0f3a 0x19c0f089d28997) (w 0x3a2265c7fb0996 0xc9e18583270dee 0x132e3fd84cb0dd1 0xbe402485eb1491)))) (q (q (q (w 0x4fc26d8bab00ee 0x230c36d84e7008e 0x5c439d89250e6a 0x1cf434e81e10a4e) (w 0x1fba023c1470c1a 0x1fb45798047063e 0x1fec3dc87f70fd2 0x15542d3864b084e)) (q (w 0x7b43fe86090c96 0x1fea03bc7fb0f3a 0x2e140ae413f8b4e 0xbe62828a7d0912) (w 0x2db4596842b008d 0x78409f82f90fde 0x59430487f70fd2 0x1ff4306873b124a))) (q (q (w 0x18843fd879d03da 0xbfc26580770aa6 0x2b407840478ffe 0x335c2588295163e) (w 0x118c049840d1626 0x1d8c41786e9079e 0x183439d89251756 0x7b43fe87b909ce)) (q (w 0x17ec0f786090ff6 0x22c407486230c42 0x2bcc37440778bfa 0x1fbc093831f132a) (w 0x1ee42fd862100ee 0x33d203bc6090ff6 0x1ba423f8b13149a 0x335c47381590af6))))) (q (q (q (q (w 0x34a078c47f024e 0x195c32e836118ea 0x237c2bd8337014e 0x62c4d8813d02b2) (w 0xf3c049840d19ae 0x1b6c03b86090dd2 0x24945d587630e7a 0x1fbc273860d0e76)) (q (w 0x1ff43fd81ef01e2 0x1014374407783da 0x7bc3fd807701d2 0x56c206818280ef) (w 0x24c14a80e90022 0x1d8c3f680ad080a 0x15845d5844b08aa 0x1cec49281ef09ce))) (q (q (w 0x1fba069c7fb0c1a 0x154c32580d30792 0x1df403b85290aaa 0x1e740f687fd008e) (w 0xff2023c7ff05fe 0x1fdc3f487ed06ae 0x34e09389ae80ef 0x1dc1e7804b0efa)) (q (w 0x17a4239833f0812 0x14ac2558c3305ce 0x1a3c46e8b59094e 0x32dc29a81550fde) (w 0x230c39e86db0fee 0x249439988b50e6a 0x7b43fe860d0e76 0x1e7402387f10ff6)))) (q (q (q (w 0x5ba023c7ff05fe 0x15da025c06f020e 0x7dc3ff806f8cc6 0x229203bc0470fe6) (w 0x1ffc03b85510a02 0x1de02387f303ee 0x154432584610dd1 0x11c3f987ff0a96)) (q (w 0x198c45140f18ff6 0x11c3f987ff027f 0x15ca0c1c07701e2 0x1fbc13487f118ae) (w 0x1fec03b80f10306 0x1fcc0fb87ff0cc6 0x2b143f94077808e 0x2292078c7ff008e))) (q (q (w 0x1fbc3ff85511bda 0x1fec02387f304d2 0x1fc43ff86630aee 0x3c602387f301e2) (w 0x2fcc49981d90a39 0xcdc23587dd01d2 0x20043fe86571546 0x1c0432584ff0c42)) (q (w 0x1e7433187b90826 0x18242a780f100ee 0x11c3f982690fe2 0x153c2b987ff0ff6) (w 0x198c3fd82690fe2 0x1de3ff80470fe6 0x118422d8a4b0c95 0x1dc3f781839bc2)))))))) (q (q (q (q (q (q (q (w 0x1de02387f301e2 0x3c602381830fe5 0x28442308aa30c95 0x9a43f887011bc2) (w 0x198c3fd80f10fde 0x3c602387f30ffe 0x28440f6c3bb128d 0x1fc42a786091bc2)) (q (w 0x1fcc3ff87fb04d2 0x2f441ac42f9808e 0x3b4303857d07ce 0x7fc3fd8a110726) (w 0x11c3f9807703fa 0x1ffc17c87ef01e2 0x1fc2023c7fb0dd2 0x254a03bc0471b6e))) (q (q (w 0xd140e0842d019e 0x158c2b0840904ee 0x18444fe889b134a 0x249439a88c309ce) (w 0x1ccc474833d0e76 0x3a2067c53b0c1a 0x11a450840f19266 0x49c4d686250ff6)) (q (w 0x2ee44a48a5084ef 0x1e7429d80770686 0x1de246804704ee 0x1dc3be82fd008d) (w 0xefc4df40778ff6 0x9de31287fb1422 0x14242bd891d0459 0x16044ec80330b92)))) (q (q (q (w 0xe4c076857d07ce 0x9dc3fd8a110306 0x1de31280770fe6 0x28420c1c3b517ed) (w 0x1dc36f87f11692 0x8b63fd8077891a 0xa6c222860b03d9 0x19043fd8a111892)) (q (w 0x4cc07441ed808e 0x33ac00f866c8267 0x290c4cf814d0286 0x1c6c351816d02e6) (w 0x40c33c8a750d2a 0xe64250401f89de 0x49407441438a2e 0x114c2e08a02824b))) (q (q (w 0xfe42a98d6e829b 0xb0616080e884ef 0x1c02178c2f101d1 0x2d3217cce0b0cc6) (w 0xb5c12d42ff82b6 0x1d3c50a434584ae 0x38c57643578e0a 0x1a940d740e781ce)) (q (w 0x3a21acc4f506ae 0x22c4074421b8436 0xb6e16d80e886c3 0x3a216fc2df01d1) (w 0xc6c07442dd85ba 0xc9619280e88637 0x3a2096c12d01d1 0xb8c07442e185c2))))) (q (q (q (q (w 0xf2644c80e885c7 0x4ea09bc2c7026d 0x474074413b858e 0x46608c80e8823b) (w 0x3a2090c12101d1 0x4d407441298252 0xb5e16b80e8826b 0x3a2177c2ef01d1)) (q (w 0xb5407442d385a6 0xafe15f80e885ab 0x3a2110c22101d1 0x8ac0744227844e) (w 0xb6616c80e88457 0xb1219ac33501d1 0x2b3407442c5858e 0x102656c80e887fb))) (q (q (w 0x3a2215cae101d1 0x2ad4074442d95a6 0x132e54280e88913 0x3a2266ca9501d1) (w 0x2b7c074450795b6 0x147658880e88a37 0x3a22f5cad701d1 0x1da4074464b8cb6)) (q (w 0x1a0e5af80e88cb7 0x3a2342c90701d1 0x2e8c074427984f2 0x1c1661f80e88dbf) (w 0x3a23b1cb4b01d1 0x3034074476792b6 0x1df647980e88ed3 0x3a23c1c82501d1)))) (q (q (q (w 0xbcc074437b86f6 0x87e10f80e885e7 0x3a23cccacf01d1 0x259c074479d8f9a) (w 0x1eee67280e88f73 0x3a23c8c79101d1 0x34dc07447cd99f2 0x1fb641580e88fd3)) (q (w 0x3a23fac2c71ad1 0x1f0407447f79436 0x1f5e3eb80e88f83 0x3a23ecc7d901d1) (w 0x24fc07447ff975e 0x20ae56180e8904b 0x3a244cc95501d1 0x219c074457f8afe))) (q (q (w 0xd961b280e890cf 0x3a2452c9d101d1 0x30ec07448b19bfe 0x23ce65080e891b7) (w 0x20b210ac2c70429 0x366c074482d858e 0x83e10780e8920f 0x35da3bdc2c70ef5)) (q (w 0x21cc0744933858e 0x24fe69e80e890e7 0x28aa48ec91d01d1 0x26740744947858e) (w 0x25565a980e89293 0x3a24abc95701d1 0x375c074439d873a 0x131e26380e892b7)))))) (q (q (q (q (q (w 0x37a24b3c2c71bb9 0x4bc074496b858e 0xb1e1638c9c825f 0x3a24cecdef01d1) (w 0x139407449239246 0x267e54b80e889cb 0x3a24d2caf901d1 0x32c407449b196e2)) (q (w 0x137e26f80e8937f 0x3a2202c40501d1 0x6dc074417982f2 0x15602a80e8836f) (w 0x3a24e7cb0701d1 0x1c540744225844a 0x25c64b880e88e2b 0x3a24e8cbf301d1))) (q (q (w 0xd1407449d393de 0x21a40a380ae81d3 0x10a427a82c2868b 0x378c43449eb8d9a) (w 0x764082834493df 0x2de4464863a868b 0x16a42f787f09193 0x43c17885ea8bdf)) (q (w 0x10fc2f745eb81e6 0x19942dd845b0aee 0x10fc1a28002887f 0x10fe28986cd10a2) (w 0x41608283ad0c19 0x8dc2148d8310c5 0x54c17382e90686 0x210459884910bda)))) (q (q (q (w 0x13642dd8427087e 0x246439e86db10ca 0x17ac428860d0e6a 0x10fc42081050f12) (w 0x199442887cf10ca 0x109c28986cd09b2 0x176446441058b76 0x23220a9c6650652)) (q (w 0x18fc2e281050cca 0x1b3211bc1050cca 0x8dc185832f02a2 0x1cf433f810502a6) (w 0x1b32082c8510c1a 0x7f40fb8587068a 0x1e22082c851020a 0x1b3442881fd068a))) (q (q (w 0x18744f5415383ee 0x1f5c0bc86df0616 0x54c08287e30f9e 0x2a0c26a417990a2) (w 0x1cf433f8c0901e6 0x151c5c642378c1a 0x20844328bf10ba2 0x1ccc474873d0db6)) (q (w 0xd0c2a086c4868b 0xd144fe85c1113a 0x54c4108237061e 0x1ccc47487351186) (w 0x10a413a86110c1a 0xadc4b382f5063a 0x214408287e302f2 0x1e220bcc8650f9e))))) (q (q (q (q (w 0x183439e817918ce 0x1dbc0a38300846f 0x198c40d836d0562 0x42c18582370852) (w 0x1b6c0a982b70dee 0x1e24428860d0e7a 0x4bc32d423782f2 0x1ad411c80450df6)) (q (w 0xf2446785410d7e 0x2e4c50b86cd064e 0xbac14684330bda 0x2194323889b05ce) (w 0x246439e86db1042 0x183439988e90e6a 0x5e43c4824910a2 0x1f5c214861105de))) (q (q (w 0x1f8c3e78153046e 0x1f5c2148343020a 0x51c3e78153046e 0x1fc2082c1790f12) (w 0x41608281538b52 0x15c20bcc1d9015d 0x185a11bc5050a2e 0x41c50242398676)) (q (w 0x2c3c44385ca84eb 0x17cc5e985830836 0xc0630889a2851b 0xc762ce846910c5) (w 0x3ea19dcbcd0df5 0x379c2d940fb800a 0xd163db86090baa 0x153c6c88bcb1701)))) (q (q (q (w 0x240422083ef0192 0xd141d6c7b70cbe 0x22442ee820d1bca 0xf2608189a0868b) (w 0x1ef2219c71f135d 0xd164a283450c4a 0x67221fc45b1855 0xc5c3ed4469899e)) (q (w 0x2a8c1ed44cf821e 0xf6e2a78577087e 0x364c55e8dc90af1 0x17fc4d7454187e6) (w 0xf9c02b87b912b6 0x27ea2ddc95507ba 0x4d4021849d040a 0x17664aa88350456))) (q (q (w 0x127a2eec51b0b09 0xe6430182d515ca 0xd241ad82a485ab 0xeec47f8804893f) (w 0x245442c863e8bd7 0x17be32087df1122 0x182c25885ff1871 0x294442545f38776)) (q (w 0x26d40b4461790d2 0x189c367869b028e 0x191e0f3884b056e 0x1cb40298b4d148d) (w 0x1df441a83bd07be 0x104c44886470242 0x3cc434884b1926 0x28e43494647892e))))))) (q (q (q (q (q (w 0x14c5a6816910fe 0x51c3ef83f70e5a 0x2c7462e416980ce 0xc40b4812107ef) (w 0xf7c1a1814700ce 0x1cc457988930872 0x3cc24b86470ea2 0x1324434884b0fbe)) (q (w 0x1ec430b816983ce 0x13242098730892f 0x13bc46289aa8c2f 0xed430b8c288c8f) (w 0x7f43dd461787c6 0x15f430389508d6b 0x1b1623f8b128d7f 0xf74163803106fd))) (q (q (w 0x2abc5ee8483060a 0x1c7e5258a710726 0x1ee6617811f07e1 0x18b20aec0e302b9) (w 0x2cf425c47bd937a 0x30a428484fd0032 0xf7c5e58a348033 0x153423f8393135e)) (q (w 0x8342b8843f15e6 0x64614850909fa 0x13fc2878af28033 0x32b4686813a8fb7) (w 0x260417a80971506 0x1fbc06f88670ef6 0x216c2ae87cb0b52 0x37e42d832310aa)))) (q (q (q (w 0x217c6c18d2d1209 0x21543bd8db70652 0x37e06f8850900b 0x206e1f98abb1869) (w 0xacc25c848704e1 0x2dea138c0b71b06 0x642410c3bb08c2 0x25cc3548c090626)) (q (w 0x334c62e86d50db2 0x1e9c0a3881d10ae 0x2641ef46a98686 0xca416e87c505de) (w 0x1de449580eb0d52 0x208400d8011090e 0x118442f856f0a52 0x34b461a85b30806))) (q (q (w 0x1db440d81f704e2 0x1f2c1dd8aa314da 0x1e1c42a860b0cca 0x66a075c0df016e) (w 0x19841b4407380e6 0x217c103885f1286 0x214419482ef1b6e 0x81e3e5858d1282)) (q (w 0x15f462483c116ad 0x1f2c1dd860b0e2a 0xf066db88510c82 0xf042d9c59d10a9) (w 0xe7405a43c190b6 0x7bc0fc8325050a 0xe5c43980430a36 0xbc411587bb011a))))) (q (q (w 0x19b462186f08087 0x10ba05ac10702ce 0xa6c6244167809a 0xe762fb82de850b) (w 0x18c2217c54f125d 0x1b343d845f788b6 0xcf414782908c63 0x774381428f971a)) (q (w 0x1dcc5478b228523 0x9940d046a984ca 0x25cc48c84308343 0xba40e389ec84cb) (w 0x1c7856e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,68009973514660070887989272),(2,67),(3,32154218092819401747196446038640175946032054583300),(7,981900731069595794),(10,1032474032692810695355735900166),(12,123709488275657),(13,76776124611458376775385220),(15,170158797699022537960076779590949470969881),(18,36573917189982056488345625),(28,4612231000717047078932),(29,139102516093015),(30,139649050722388),(31,1017930077441392789),(32,1040433780048076967),(33,905307647674196020),(35,11275321384),(37,10330505473188882989061),(38,16979255381),(42,1135024762164027444),(45,13825794191),(50,60755828093969965861945479),(54,10330361346456203501573),(55,1148541614937473184),(56,1261030437330010129),(57,524947028261189242980862730262),(58,3579060207452598640665),(59,959377232823787560),(82,45199187740554295383354310704821764100),(87,544953148775776276),(89,1148541614467727558),(90,32154218092820564943392167222132992806042644660230),(91,139103322169497),(96,1076480171736342663),(100,1153060607929049303),(101,101715026550825),(102,1017926229218082952),(103,38388007003776739223183426),(105,959382182841000089),(111,9335065928875163566164),(112,130869245464505973024653331),(114,140204712927451),(115,1148541614467227795),(116,6494015113552253222964),(117,9335065927774913740884),(118,127007888842916),(119,9076816015442857910427),(120,101708315557912),(125,37783396411919995588902941),(127,309517049491786097645614063637),(130,1013427578130604118),(134,139103389196489),(137,6936816843473492692218193844944900),(138,119996218156275477900427289),(140,84122639949876),(142,86321663205428),(144,117107988783156),(146,86321931657268),(148,84122639835188),(150,117108257234996),(151,86321663098932),(153,117108525670452),(154,117107988668468),(155,5756068780064155664437),(157,7822122130718134927413),(159,1148541614937514141),(161,117111746961556),(166,4612122918173945593888),(168,1387155418501259293),(169,117659019452502),(171,1540282755446284295),(174,83573018370182),(175,14362542231),(176,126457260597391),(179,8322211925),(180,37056713322434430626365430329612935193),(186,191585055178918763315793839047212048204095865073434777),(188,544951499508334612),(190,118211795386501),(191,7859218300090709098629),(193,7933032307332046069895),(199,15237379929192538488851),(200,47522051017484428944849675546773340177),(201,5192928283521803552254378946855056),(203,990909027352477829),(204,9798992004),(205,544953148775776264),(207,140202431144086),(208,6383294111765480226956),(211,959382182840967301),(212,479135186863251998781959667661245834952736),(216,67405731970289092424966277),(217,9076811512392852299977),(218,15238051006223510855705),(219,138546787024920),(220,117111478493331),(227,170427859386395),(228,68627642574071256218776735125933989913),(232,3468267136524231065622),(246,118210990243880),(256,37780887443024900887068680),(257,26643054691),(258,16913375373),(259,9335016388176865034292),(260,1153060607123661005),(262,163),(263,117108928356404),(264,5172583969359073119696188846784646),(266,9335092916379678318617),(267,1148541615004565708),(268,93098061391700600899706884),(269,95119098552372),(271,1008923425862000692),(272,11342749748),(274,846771847970201652),(275,11611185204),(276,107764019208325),(277,11074052148),(278,117111478616104),(280,77380661308244732228640913),(281,262463237744544753136515039236),(283,121510330744989),(284,51510160965148391766219091156899348486),(289,9076838540037124849798),(290,126455112851590),(291,126455716831366),(293,3468379745757778223129),(303,36573769570975876607320084),(305,69827108970521),(306,15384998935372755279892),(307,628950012817080541043446350025),(308,123703179010133),(309,102266259734690),(311,83573018345605),(312,9335092956520443928777),(314,11363433067675876794373),(315,9408947489558740263112),(316,631417429160382250649295945780),(322,1144041313375207625),(326,9298271506723528540320),(327,7748194943147759584626310600212524),(328,1585336894333091869),(329,633902378470181062233403498656),(330,62871743399174749788635270),(332,138003139313814),(333,1144045711421718729),(336,139654017433791),(341,9445881522746920919202),(345,1040455223410835663),(348,3209972179399069605907),(349,15237560078127516311578),(350,93695662009124756369096708),(351,12550823988),(352,12013690932),(353,572025880273715260),(354,12013756469),(355,702645114753835061),(360,633901471517561934779009015964),(361,101716839407668),(362,68312168044543788113362996),(363,101715899752500),(364,103914923008052),(365,846777896962129972),(366,846777896961998900),(367,828760198978109492),(368,846774597487591476),(369,846777896022474804),(375,12416524340),(376,12416393268),(377,6235720156976914792500),(379,14227767369),(380,1148541614467702937),(381,127008023060646),(382,69827109330969),(383,8523364153085175996551),(384,38388006895661207953580057),(386,68010121084113462272213138),(387,138003609215111),(388,15436677241),(392,7707625167344263710334683779022877),(396,4021673968383801278492),(397,12685107252),(398,76170222801564070000402518),(399,1108007568553976006),(400,572017632325795872),(401,116561655308372),(402,12684992564),(403,851266649356673049),(404,16980090932),(406,77380587570808036982833302),(408,15385147558010427047996),(409,9076838540037124849811),(410,139100905775156),(413,529893953305492266302565285974),(414,210015244501051),(418,77077322994643010936012920),(419,140200551743650),(423,544988887534706717),(425,1585320401323089999),(427,15938549880221713530900),(428,37782068079683264107937804),(432,97867072217140),(433,959379434061930649),(434,954873084783173684),(441,7933005276386017091719),(442,2804229396311381688324),(443,7047048082313535758356),(445,92919001407540),(446,887298196832829572),(447,896305396087570564),(448,950348591616016516),(449,4612231007312170688537),(453,13909259409475521249305),(454,1459212463857246212),(461,8043739796118229385349),(462,1112490274037334068),(464,13023815693936053395461),(469,1261048029516038151),(470,77078356088885530704027800),(472,42540468503563585849271541239979344028),(473,12027736550504854511622),(480,7822324794899114393652),(481,999917328669024391),(483,9371513496330056687701),(484,3210012724991264792601),(485,63473212966838806133918459002341507116),(486,9335016388728769028249),(488,15436021833),(489,106389051217816168939388937),(491,1148544913740849359),(493,9445881507353758081184),(500,633902378470181062233470271574),(501,1153045214095073425),(502,15053020595190753755202),(504,923326993851793540),(505,9445746393866841956512),(506,60755311558116503454924933),(507,38385350271765222957154312),(509,1108012517094375463),(510,846777894210412596),(511,1143980832315859029),(512,1387177408263856153),(514,968384431541919796),(515,2515281262251981731508037960089628),(516,959382182505422900),(517,1711436586065436741),(518,3184717162462432594576088660246581),(519,1052281677784264068520481103889),(526,707149264137011284),(529,436896997510029337),(532,9371959417022582866041),(533,968391031027605556),(534,841845473624351596392607268916),(535,9445881507353758130336),(537,9298118392033920450708),(538,124825649582289029129879566),(543,123709689569481),(545,1387177410411536413),(550,1148541614803345561),(552,6937277362911205783909408464011289),(561,8043721778971679006760),(564,121508518396059),(567,123159329702032),(568,130857387475110),(580,6789203547829985910836),(581,1148538315932745878),(583,103915527094324),(585,138551887888505),(587,4523524575492742461737030753255449),(591,77077802501888243615932558),(594,3468379739159299039239),(596,9408852909568586023069),(601,122060220711062),(604,1013428127551529110),(609,77380661434359820144066734),(611,8523350635137320648756),(613,828760197904244788),(614,77378263046835679427436596),(615,4612077878328374501405),(617,122060220711091),(618,117661166936150),(621,1585320401255964704),(623,7859141721853539688500),(626,761196308224581684),(630,1585320400316006429),(633,1153060609606656157),(637,2515281262251981731506388558430236),(640,123709890871453),(641,626464763342024317485643481222),(643,1022420481855488052),(650,139103053717710),(653,1022418281489924148),(654,1139527817807241268),(656,1135030266232471708),(659,1261025489527685125),(661,1540284404982276118),(662,119688342092277903713206338),(670,1720444884026613847),(671,188022595969049),(672,77379554458553868021375096),(683,4686035998008136040480),(684,139653010940109),(685,9371950409823395930318),(694,1153061707843297487),(696,14631420108),(701,756685010740740136),(703,1139527816062410804),(707,1139528367697231896),(710,12550742068),(714,940937193163787259717503000608),(716,905298849701363728),(722,10939588632),(727,3579060206902842753046),(728,9076811512392852275335),(729,126458065264724),(730,572013783833550889),(731,990909029499961491),(732,10330568516987066195975),(733,7859249834636835307572),(734,1148555905367113890),(741,138554371571884),(748,76170185831477341024354356),(749,140202833731759),(750,882806693041438772),(751,139103724478633),(752,126456656355462),(754,1153061709319610556),(755,905331288449286279),(757,8523364150336397279385),(759,9408902454112288735352),(761,9408879931166014693577),(763,633901470742785171235058294937),(779,552186245143338227159612326008),(780,309514329408655926586499080214),(782,12684861492),(787,11363757328498918924313),(792,1013427578130890780),(793,123153356152919),(795,8302016735000147902669),(798,9408978976266580131912),(801,1108003719927685270),(803,314474552489441279634735104029),(804,1040448625401208985),(805,963868736682508340),(806,77682892826202086195781779),(807,702630269400391773),(812,1153061708313116862),(813,828755250102034484),(820,64987621964039613358063668),(821,1751936540138848260),(822,1787965337157812228),(823,4612100396326377136148),(824,123709353599123),(825,6247192627680624563893411040509956),(826,58488567378209362856227501089109360644),(827,4686036011752367030332),(828,15385147558008749203476),(829,18135842793220184280825864),(830,37782326446705681499455508),(831,3547445),(832,1589824000614776857),(833,117111478444084),(834,140204712886324),(835,3350797),(836,3481873),(837,1751958533056086060),(838,14352044320389790793794),(839,188022797295635),(840,210015244632161),(843,2892057),(845,3514649),(846,3547417),(848,3350811),(849,3514653),(850,3547421),(851,1139527817807241369),(852,52291945363579514813087760),(853,3547423),(855,3252517),(856,572017632325574681),(857,3186983),(858,1013420427345698868),(859,9445881518899100082366),(860,9445881510652762874046),(863,1148544911861416087),(864,114362699776135),(865,1783483730447679532),(866,1148536116775346377),(867,1040442027995627655),(869,18135842874288826065534996),(872,1711498158918287452),(873,154484739457046),(875,3137847),(877,3547447),(878,9298113844446847803421),(879,103365435621428),(880,684616420914790424),(881,3252551),(883,77380661434351023514378446),(884,13423149177),(885,3481929),(886,1878068121400131634),(887,68010121093121211618623560),(888,14610298737421724516418),(889,7707939642804406692979977426542714),(890,871574170705340008386020433945),(891,544982288182976537),(892,120410818715796),(893,963850593599782998),(895,1878051627853185044),(896,1153061706769506511),(898,846769648947068980),(899,3468379744108309430294),(901,3449175),(902,3514711),(904,1148541614937571481),(906,905316444706906164),(907,17046634583),(910,309514329740841444447195701270),(911,557139516457718216305497276469),(912,1008886589873487968),(914,7748194937404919201580806190940204),(915,138553633415364),(916,37782953658532082641051652),(917,75566055071188231870718099),(918,7416248718502241697832),(919,8117414155484079988869),(920,119860593524856),(923,572025880273846364),(924,954848891298914397),(927,3394592769462939885590),(928,109961632751644),(930,1139534415213011092),(931,69827377684533),(932,1261061224729354257),(936,1148540514956050552),(937,1153045214430617753),(944,37783433251346255580471321),(945,7268863942936511954996),(946,252559717614711136174987091972),(947,1153060609606778932),(948,968358592548855860),(957,1139537709519003701),(958,968391031362986036),(959,959350843269759108),(960,1139534415078768836),(961,990910129816936500),(968,1148557003401363480),(972,7932928701997742448692),(973,65894131933376791251583111),(974,959367887042273332),(975,1040449725516685447),(976,37782510914157413711216669),(977,138553633513668),(983,140204712886429),(987,1148557009174143191),(988,544758000149532182776164556934),(990,1400688211776995388),(991,122608030015634),(992,92919605297204),(993,68009936495049693761577108),(994,1153060606586691772),(996,1860038328989302806),(998,8117526774614707970100),(1001,623989487689469876100127727749),(1002,10330613577174004998166),(1003,9408852880427635179572),(1004,9445881476563875397684),(1005,76472860120872193237770402),(1006,68725181423645),(1008,66497856833787026402918545),(1009,138552828133500),(1010,1135030266232430748),(1011,1265564827779670048),(1012,1112492474402897972),(1013,77380661123572958384857241),(1014,77077322882031579842117684),(1018,8264825944947502260245),(1019,631421661655156520460951388212),(1020,2213847997219260776468),(1023,76472859954209867215044660),(1024,9445881518899636953303),(1025,169883069751321),(1026,76472860080305155330465876),(1027,117108525670534),(1028,4612122914324513988633),(1029,572025878662783001),(1030,139652204519508),(1031,169335864860725),(1032,193522570108945),(1033,9408979025751650787490),(1034,5172559208745083154613084496306308),(1035,1387177408666705940),(1039,779206857906569349),(1041,27808430103891370167156756),(1042,1112492474402766900),(1043,3813849396033343076308049957252152272548413444),(1044,1148541614467727495),(1045,9334881253798960111668),(1046,633901772974222061043530793013),(1047,102266460979345),(1048,4612068869479248314397),(1050,80273342496888),(1051,558512880086581315),(1052,4685909893919564873760),(1053,309514329740872988338164047894),(1054,15053020599039849799746),(1060,262474118261451777580300820486),(1068,1148557008704086178),(1075,139103724445748),(1081,846766900167999540),(1086,37782953658532082238308398),(1092,208924121587804),(1093,828754151395762311),(1095,1153060607593390281),(1099,12581143382363686453321),(1100,846777895552704564),(1102,210015244755038),(1103,1540282755446382614),(1104,114860497212369227316109380),(1105,1153045214564884637),(1106,9335164991570600730676),(1107,28412966809682178847457300),(1108,8302039254097997709509),(1109,436896997308571656),(1110,1540284404713701401),(1111,1387155418501259289),(1112,124258303909940),(1113,9445881522746920943823),(1114,3383639),(1115,3383607),(1116,5192923324204827092540658623381528),(1117,154485544861718),(1118,2287634973514098982932),(1119,262474421489161483201370275844),(1120,139654017458353),(1121,3416445),(1123,37783433354953239219109920),(1125,462804790350056340991316879557594156417028),(1126,1261055726567235604),(1128,1153061708313116883),(1129,1540282755445891091),(1130,1265563178176757782),(1131,232759024547822918320613670929),(1132,1720545490481430550),(1133,139104798187572),(1134,1540282755446104086),(1135,170428463489046),(1136,170430141284405),(1137,1153061709319864540),(1138,1531274456680013844),(1139,1148539965200285846),(1140,3383679),(1141,572025878327517244),(1142,1878069769794920477),(1143,188022327517254),(1144,8523538517),(1145,1153060607593095220),(1146,120960574529683),(1147,105015844151461),(1148,74357129229031411410845828),(1149,4612240021110173220910),(1150,140204712886460),(1153,101715094208552),(1154,1148557008301686972),(1155,1062973771168653364),(1156,29319919527919614859411478),(1157,3137889),(1158,1139537163924217958),(1159,1148541614937571488),(1160,1391681012522254396),(1161,8191322753158112985223),(1162,141295700902008),(1163,2548021),(1164,3416405),(1165,29319919527918515348176916),(1166,120960574447668),(1167,138553901154425),(1168,29319919527919614859722784),(1169,7859218286896569524276),(1170,3514721),(1171,15827743316089871400992),(1172,572025878461456409),(1174,101712878960664),(1176,115465033918161135642271766),(1177,5756068781163868618805),(1178,1013427028241260745),(1179,436899747228958745),(1180,999917328266346631),(1181,9408852905719019782279),(1182,9408852909568518955161),(1183,7859159753297231028276),(1184,102266461036706),(1186,1013427027905683604),(1187,623990091525122823218403778613),(1188,130305819648052),(1189,7379386762146062336052),(1190,689132664657707060),(1191,101715093651496),(1192,9076838540037124849815),(1193,262470492037476332793191841836),(1194,117111142899764),(1195,959370087072161844),(1196,7933005284632488460420),(1197,8338887677107588087860),(1198,3088693),(1199,2531449),(1200,64987179224154252015452292),(1201,120960709206164),(1202,31133418946813199529541654),(1203,76170222797034074375888946),(1204,77379554345954532427841693),(1205,8080633278767754698805),(1206,139102516387987),(1207,112713432350856),(1208,968375085491757108),(1209,3416373),(1210,29319919505397767626555414),(1211,77380661434359820211380431),(1212,29319845709414273399390228),(1213,3514709),(1214,9297843613625530097688),(1215,572024229395660829),(1216,954851641957023828),(1217,963858841211764822),(1218,139651399532665),(1219,1153061706366836926),(1220,1135034113180876996),(1221,1013428127148482695),(1222,1585320401323122720),(1223,1139534415481462938),(1224,1148557008301629628),(1225,10330568534579856220180),(1226,117112082899092),(1227,115465033918152339079282710),(1228,38386973832971928157290518),(1229,169878707675158),(1230,846777894948618292),(1231,92919873945652),(1232,3210012724991264759828),(1234,138548733771828),(1235,129757540491469),(1236,15168413901),(1237,14020097521897922011165),(1238,959379434061930644),(1239,117112082866324),(1240,1130504672546816052),(1241,12986944728738600034321),(1242,114362699776009),(1243,14020088513048997437500),(1244,905324690440110225),(1245,1139533865389334624),(1247,950360687451996212),(1248,15168315597),(1249,1017936675115483336),(1250,6789122481387425824901),(1251,124259109773476),(1252,13023838211936069525533),(1253,15839543333),(1254,92369446707228),(1255,959370085729984564),(1256,77380661123565261669146676),(1257,101167016550452),(1258,9076870067985174896847),(1259,95668719894569),(1260,138553633374404),(1261,572025877857476637),(1262,4686035996358868451388),(1263,1589839396126556220),(1264,37783433305410893599178784),(1265,169328817643556),(1266,8301976199304294498320),(1267,69825498578969),(1268,1013429776416292997),(1270,170428463489062),(1271,139652339007573),(1272,1697926884815781926),(1273,38387896215219308503482400),(1274,572025878663102544),(1275,29319845655349634978226196),(1276,1013427027636887685),(1279,9335160511064878801074),(1281,37782916796576829731733536),(1283,5172638438418754747518206948327572),(1284,1585320401322975264),(1285,309514329740872988338164072470),(1286,29319919527919614054105110),(1287,27808430166941764950343700),(1288,15436415097),(1289,8486515701484524347494),(1292,1531305793096949828),(1294,1387155418031357977),(1295,76170148956014583069712434),(1296,1720545490481430553),(1297,1711436585126035539),(1298,4612231013362102345748),(1300,124258572673188),(1302,11363577184513824161817),(1303,572003885477265433),(1304,572010484694687769),(1305,109960827248721),(1307,9445881510652964200638),(1309,1720444882952634419),(1310,27808503967451399732797460),(1311,170432825442329),(1312,990909029500035206),(1314,463918595878305799),(1315,15436021801),(1316,170427658059801),(1317,123709756711113),(1318,995412629462950021),(1319,1153045214564843673),(1320,118211795820692),(1321,77379554490089513927573649),(1322,6973306156858378264601),(1323,7637744768020833730696),(1324,170427859386390),(1325,117112082432093),(1326,117112081981461),(1327,139652338819167),(1328,124259109470341),(1329,1878069772278399068),(1330,10330721645971466559493),(1332,1711436584052031539),(1333,8486204891529061244949),(1335,117111948648584),(1336,120960574963913),(1337,959381083329470617),(1338,15790975927630359339028),(1339,2068969201561778894193766430818310),(1340,6789122479188067024919),(1341,554659404659050867546205044872),(1342,1108007568553975958),(1343,572025879065436185),(1344,1711436586065240109),(1345,7416419872882147139732),(1347,9445746392767196111008),(1348,1679523),(1349,123158724870185),(1351,102266460635152),(1352,53332153114649),(1353,4612235505416387600413),(1356,2150190459932442673652468245798932),(1357,103915527094429),(1358,77380661141591754940874897),(1359,8120885315),(1360,12544348966810663755796),(1361,1040455223679312073),(1362,1139528367697264668),(1363,114857435503222301995532348),(1364,3468402264857574031380),(1365,139100905914530),(1366,129757540024389),(1368,7933059319581075726472),(1369,31133234447846165530722324),(1371,210015244755031),(1372,210015244755047),(1375,7416419867934143488133),(1376,828750302635278469),(1379,124830667713750492433276953),(1380,6789122479187260792853),(1381,69827377684565),(1384,124255820685381),(1386,1108012517093875847),(1390,1013411081496985736),(1393,77380661420849018577494191),(1395,1148541614467629206),(1396,1135017618358567045),(1397,9076838540037796208775),(1398,1148541614467727510),(1399,14362534021),(1400,85771571437601),(1401,8043748802220925706402),(1402,465523892125557326400481637227177852452868),(1403,923348437818286216),(1405,93701196901652660139024409),(1406,544988887400505369),(1407,1531277205459083284),(1408,76170591758968490734878868),(1409,12544200348019940556805),(1410,314466089898014508338383159316),(1412,77380661434342775029465208),(1413,3394583749617892139028),(1414,1148541614467752086),(1415,138554371571901),(1417,1148536116574019785),(1418,77380661434341676591579256),(1419,126454307168284),(1421,3468379728164182761491),(1424,1148557009710989502),(1426,1585320400853245984),(1427,10330505466592283009046),(1428,170428463464473),(1429,572013784035098656),(1431,963878634501906565),(1433,1711436584052031547),(1434,117111478452371),(1435,140204713017532),(1436,69827377963111),(1437,1040453574143393993),(1440,10330613578272711319569),(1441,1010265461440143035058579062816),(1442,1013429776953188487),(1443,990910129817288852),(1446,1040449725718405270),(1447,119687567288493311418531906),(1448,1585389670891126816),(1452,12618969113984703545351),(1453,1589788262325731336),(1454,671089676631277593),(1456,1139532215585316984),(1457,9408979025751449460898),(1458,1040453574143418569),(1459,1040449725382860936),(1460,4612122919274396909628),(1461,8523377657286786998407),(1462,12987070831177568526368),(1463,123156577591392),(1465,12618036868861837647879),(1466,29319919442325929816432660),(1467,7895967656007152246870),(1468,1153045214430617760),(1469,114362699792517),(1470,12617964798072049639446),(1471,29319919527918515347783700),(1473,1720444882952806479),(1475,1139527817203261573),(1476,8523395679379461947524),(1477,38388006954232195318513696),(1479,66498484090639526938181777),(1480,2150173130585465956269840052797468),(1482,64987400661665223802011784),(1483,421967749342159459622477478531062644752388),(1484,544988887534764064),(1485,1585320400517718048),(1486,140202431144134),(1487,7859141725703172726920),(1488,2793593),(1490,1076486768202145926),(1491,119859250946199),(1492,1585320401457348681),(1493,193520556802065),(1494,8523395679379461972100),(1496,1139534415078654100),(1497,7637744766371566289032),(1498,15975623494759893843988),(1499,1540298698834763798),(1501,77380661141591754940817553),(1502,37782510954692559136620573),(1503,27808503967427209403219985),(1504,9924825746548594450498),(1505,7785431311701242953865),(1506,609136020496080754009288392838),(1507,1148557007630491810),(1508,9445881510652964102334),(1509,122060220211335),(1510,828750302635262087),(1511,60755865068526755334267016),(1512,9076838540037326405767),(1514,8227639708527095914504),(1515,15839584420),(1516,15839584452),(1517,1108003720128938134),(1518,120960574890132),(1520,12618036868861838041110),(1521,140204712829085),(1522,1787976885251268612),(1523,3800466176181677588502),(1524,76775866384067341591953543),(1525,120960709206212),(1526,9445872506202488479932),(1527,4612122917624860639254),(1530,114912724025508),(1532,609136020754357694537387278470),(1533,8523224517304988532871),(1534,900799098364567561),(1535,16948995716527066676862577939511820292),(1536,1040449724912705683),(1537,1022438075987951764),(1538,238046415101972),(1539,1126035162276708530),(1540,169328817643540),(1541,123709353992340),(1543,120960574963845),(1544,139103053660317),(1545,1531292599292960835),(1546,10330568523584135995417),(1547,12544222866020157857817),(1548,88520954478620),(1549,1387177408263856148),(1550,990910129816969369),(1551,77380661434351572800413858),(1552,193520556818449),(1554,436899747228958749),(1555,1148536116305559750),(1556,120960709206217),(1558,309514329408777521576945041428),(1559,990909029500035205),(1560,524934939445859105937755799684),(1563,544983389372465174),(1564,1148544913740783817),(1566,3579082704007037354001),(1568,983009018693486852242999001106),(1569,1585320401457225760),(1570,139654017433777),(1571,15503753380),(1572,130857387614409),(1573,1585336894333091865),(1574,1013422629590696072),(1575,7010609525906457469073),(1576,1878068121400131637),(1577,2854842514969544029909340807686408023141564549),(1578,1148548762367180998),(1580,936859236700323973),(1581,1008898681883779112),(1582,170432825565209),(1583,572013784034877465),(1584,1787953244006555652),(1585,1040449725516660871),(1586,29319919473846178935914516),(1587,238052790673433),(1588,15385147560759206117436),(1589,139104060448925),(1590,1153060609606721693),(1591,981897982155882520),(1592,1153045214564941981),(1594,16040190086),(1595,1108007568553951367),(1596,436896997979660308),(1597,1860038328989499417),(1598,76775866384068991396659335),(1599,1261037034668236822),(1600,1108003719927357575),(1601,995408231081214088),(1602,1148557008704340130),(1603,10330613570575056158737),(1604,1139534415213011140),(1605,1950106469554921480),(1606,1585320401457192977),(1608,15385147558008279416877),(1609,1139528917520589001),(1610,69827377963105),(1613,707149264137011320),(1615,252559716987521837668862312452),(1617,124259579633797),(1618,1932061834005872648),(1621,7896165820435117293640),(1625,15089733919008555704326),(1626,3468379745756368805908),(1627,188022998622293),(1628,1008926177124515936),(1629,3800466176182080241686),(1630,9445746380121402900633),(1631,123158725075040),(1633,170437120811061),(1634,10201391128),(1637,119861063303365),(1638,12987070831177568526409),(1639,572003885477240857),(1640,76774611865821897657065497),(1641,954848886466486293),(1642,76171071383316655280201876),(1644,990909030104375444),(1645,1585320401323089945),(1648,828755251309977736),(1651,9076838540038265684103),(1653,119687567288493311217205314),(1654,126454038732824),(1656,761196308224704645),(1658,990909029500002437),(1661,1396163717401845785),(1662,1535832482132697113),(1663,4138077076589425978151056727736452),(1664,29319845718395081489301524),(1665,1108016365720846375),(1666,1139534415213011077),(1668,1108016365720846471),(1670,828750302635253896),(1671,262472608100405034158728986628),(1672,1261021641035620360),(1673,10330559516384411435016),(1674,1720444885033345121),(1675,15033172041),(1676,8301994201055266668677),(1677,62871559003799853940744334),(1678,9445872497405590053052),(1679,9445881521099197178046),(1680,109961364316184),(1681,1148541614803255449),(1682,1860038328989302809),(1683,207266464972825),(1687,12618969110132251762695),(1688,9445746397716005118153),(1692,959381083329708168),(1695,12987079838376689066057),(1696,959367886237016214),(1697,6789122479188201316487),(1699,4612100396326377136153),(1702,46525130010744942251767831227258896409),(1703,1139532216055480440),(1707,262474118076930293647676858374),(1710,227055460081702),(1714,9408978989464008540320),(1715,29319845686869884097708052),(1718,138554371514557),(1721,1139534415614607388),(1725,14647043593583743614985),(1728,9445746397715535339721),(1730,55617081744409742328144007),(1731,15089819494548301324294),(1732,1720444884831682607),(1733,702645112807268373),(1734,9371648634557662142485),(1735,4612122915425703338009),(1737,1013431426018943096),(1738,1013429776952729720),(1739,10330613578271906013204),(1743,767600205018370130256056737845),(1744,309514329408786528776199782420),(1747,14093884496541143916583),(1749,932355636938735751),(1750,1148541615004549240),(1752,56494339984085082871243868794341441542),(1753,8264843975289668870229),(1755,1040471),(1756,990909029500035219),(1757,118211795427461),(1761,32039744336098754963087385),(1762,77077839584549018143350918),(1765,113262516625542),(1766,1585320401322639377),(1767,1585320401322582033),(1768,79172890533913),(1769,37782068178760806374227988),(1770,7895909108658213396501),(1772,1139528367697362984),(1773,1062973771504853198),(1775,13422755881),(1776,1638568),(1778,139102583947384),(1779,1139534415615606904),(1781,7859245309593845407878),(1784,140204712648866),(1785,17114325164),(1786,9445881522749001294014),(1787,93702598165043754723098630),(1789,609136020496080757307890385030),(1794,5755924636285153239122),(1795,436899747228983325),(1796,1013431426489106552),(1797,1148541614467711129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2595119 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfbc1fc852516f1 0x382c20987108863 0x8842c446cd8a9e 0x139c08288608e07) (w 0x16b44204779891a 0x11540ee85688f77 0x20865778ac09037 0xb72415c2211055)) (q (w 0x19da42bc335024a 0x183443446778c22 0x8bc670876e910f 0x61409e8a591756) (w 0x1cec20686db124a 0x18343bc88610e7a 0xadc428810512ce 0x218c04b87150c92))) (q (q (w 0x21ac2d3859d1082 0x21b443487cf1aca 0x64a0a9c86902a6 0x1eea206c9b1073a) (w 0x21a409689bf135e 0xa0c31a85ca8c93 0x26fc1cf89070f9a 0x88428d82df05aa)) (q (w 0x2fec2d188628507 0x2ddc4e386fb1082 0x1c141bd851b0506 0xa0e434812d0442) (w 0xb5614186490fe1 0x1fc41bdc5ad10d1 0x1841f142838506 0x1bea324c1870a37)))) (q (q (q (w 0x26bc5e186490456 0xa0c42083930372 0xa0e09687cf05aa 0x2c1216ac2c105b9) (w 0x7740a9853b0686 0x3cc09287a909d2 0x4144308851030a 0x19260fc88690506)) (q (w 0x23a437dc53b11b1 0x221c39e87330db6 0x7e4324813d02a6 0x21a4141810510c2) (w 0x21cc115833a8c93 0x4941b0861d0582 0x1c160f48dcc8677 0x21843d4877989d2))) (q (q (w 0xcec3ddc73b124a 0x21a4141810510a2 0x21a430686490ede 0x21443dd860c8677) (w 0x1dbc4348283020a 0xa0e19d81ef0c92 0x55452c433b85e2 0x8345e18a6e8c93)) (q (w 0x104c29147bb8372 0x221e4938a748f9b 0x226e18b81dd0a6a 0x231618b84ef0cf1) (w 0xf8c20a8437001d 0x12042ff83930b02 0x1eec0dc820d1786 0x14245a2879a8f77))))) (q (q (q (q (w 0x20453883931496 0x1eec0d381b90332 0x145426487cc8f37 0xef40c184b307be) (w 0x26e20c1c08102b6 0x104c030846d05ea 0xf3453983e30fca 0x60c04086c71422)) (q (w 0x69c0dc81990f36 0xe4c3dd80d314e2 0x1ec444d8890879b 0x145443480f310ea) (w 0x13644d78409086e 0x6e40cc879b0306 0xf341c980d3034e 0xf8c3dd8a710896))) (q (q (w 0x69c0dc81990102 0x2041f383930f76 0x69c1c981b90332 0x14ec32340d38f76) (w 0x15a434b8d968307 0x1ec43c9887503ce 0xf8a0d3c0d310d2 0x3a0dcc3bd1796)) (q (w 0x1fe21e6c4830902 0xefc1f04409829e 0x1a5e04187c08c8f 0x1b4a363c53510d1) (w 0x20d2369c16d045e 0x27e433887bb8d82 0x21d4525843f0726 0x19c40ec87b08ce3)))) (q (q (q (w 0x2cd2338c0d30f26 0x23a449847e5823e 0x784338489b916a 0x662338c0d30f26) (w 0x1f6044807d0fca 0x21a40a48b5b19b5 0x19c4069879314a2 0x2326286887509b2)) (q (w 0x3cc0988c3d0e59 0x143443a87e51192 0x19c069879309b2 0x116463c472d8ee6) (w 0xe4c09887ba919f 0x128403e872d1b72 0x1cb603e83930e5a 0x12861c988c90941))) (q (q (w 0x20d40dc88cf10d1 0x1f9425080f30262 0x1cb421f843910ea 0x19c06987930726) (w 0x1f61fc807d0ee6 0x6e603e823717b9 0xe4c0868947138d 0x4c441a808300ae)) (q (w 0x4cc03e82371b72 0x25ac2b8410d8372 0x4cc0698393021a 0x36e40dc8131106a) (w 0x29c2086c07d046e 0x1f411b810d0bfe 0x166413a88be80fb 0x22ac467853f11ba)))))) (q (q (q (q (q (w 0x19c44281490a6a 0x25cc018813701ba 0x1c8c2768693116a 0x224410a887f0d3a) (w 0x19c40b98695118a 0x1f43d8810300ce 0x16da06ec0d30f26 0x23c6e7819909b2)) (q (w 0x1e4c11685990106 0x1c8c06e85a101a6 0x224410a887f0d3a 0x19c40b98695118a) (w 0x1f43d8810300ce 0x373a06ec0d30f26 0x1bd2068c0d1034a 0x43606987930906))) (q (q (w 0x1dcc22c82a701a1 0x1a2408681990112 0x1c02285b90d32 0x2214419848d09da) (w 0x3cc06e80670ce2 0x1f43d8810101ea 0x1c8a044c0d30f26 0x19c33880891916)) (q (w 0x20d2044c0d30f26 0x224c3038ad512aa 0x21fc2be81b51162 0x1a4c06e83930b42) (w 0x1e4c033808902e6 0x1772044c67101a6 0x88417788350242 0x2241168697011e)))) (q (q (q (w 0x2261c9820d01ba 0x224c6a783011121 0x5a425988e7076a 0x21a423f83cf056e) (w 0x1e4c1c9895501c6 0x30a403e87b101a6 0x346044886914a2 0x3440cc84971795)) (q (w 0x21a45288c290062 0x34c3c983cf0112 0x4dc2dd408980fa 0x34c1c9820d0062) (w 0x21d4525843f00fa 0x2ec421940318112 0x21d41c980311816 0x36b403740318112))) (q (q (w 0x19c46528a7480df 0x34c3c9810300ce 0x224418b849909b2 0x1f43d884830f02) (w 0x21d41c9803112aa 0x3d400340318112 0x1c646cb806d09da 0xe4c28d406d8d26)) (q (w 0x4840cc407d8062 0x1e8a044ca510efa 0x57a068c87f0afa 0x1f6069807d0112) (w 0x48466c841f1291 0x353a06ec48312ae 0x1b2071c6851872 0x15fc44987b1036a))))) (q (q (q (q (w 0xefc06689d901c6 0x160406e8835008a 0xe4c246857d1162 0x19c444287931066) (w 0x8343e087fb01a6 0x1f043fd8a470062 0x24e2036c031041a 0x30a40448133092e)) (q (w 0x1f4036886914a2 0x1b60698793079e 0x142c70483b90bb1 0xe4c525843f07be) (w 0x10fc2dd407d8062 0x1b443a80dd9496 0x372036c393041a 0x20d206ec393041a))) (q (q (w 0x273c07481350bce 0x172c587827d05c2 0x36ac41a40e3883e 0x353c17089cf026a) (w 0x180407180e98c6a 0xe4c1108703138e 0x112c0d340e38062 0x20d41f185bb077a)) (q (w 0x273c0798133026a 0x8340748b0f05c2 0x1f426c80310726 0x1a745a040e9883e) (w 0x11742b487730e46 0x1fec26c86710896 0x21d4069879301c6 0xedc523407d80fa)))) (q (q (q (w 0x353c434807d07c2 0x89c16b85cb14a2 0x1b4018839301d2 0x1f620f80e30ff6) (w 0x3a630082d3138d 0x1f42c0857d148d 0x1fec036839301d2 0x173c5c5407d81c6)) (q (w 0x16843fd40e38a66 0xb5c076887f05de 0x291c3fd406d80da 0x33421d83cc81d3) (w 0x256c1df8d0907c2 0x120c2fa8393041a 0x3a411089c6821b 0x1b466c8c03021a))) (q (q (w 0x1b603e80310726 0x21d4525843f07cd 0x1f3203ec0310726 0x29f2074c3df173a) (w 0xef41f3861702ba 0x34c1c98a510c12 0x53400f410d8062 0x21a408680e8803f)) (q (w 0x1e4c4198393003e 0xc4338888501a6 0x224403e855d00da 0x282a00fc1a309b2) (w 0x1e4c44881490a6a 0x21a4338807d01a6 0x7c3d882370d8a 0x14fc228401f89b2))))))) (q (q (q (q (q (q (w 0xe4c4ec857d10fe 0x22d4391869d110a 0x1b144348cdb0e32 0x3a6069879300fa) (w 0x170431485e9126d 0x1c6c46180e9021b 0x145c362886919b6 0x7c18b87b1046e)) (q (w 0x224403e80d30f26 0xf8a00fc4d900da 0x38c43480e9876a 0xe4c4ec857d10fe) (w 0x224403e80310ce2 0x8dc00f889309b2 0x345406840e38a2e 0x1ec44d5874311d2))) (q (q (w 0xe4c00f889301c6 0x7e448807d00da 0x14d446385e91241 0x343a068c3a31122) (w 0x14d4455897500d2 0x1fec15c80698292 0x66400e8131032e 0x13bc26e87b11b72)) (q (w 0x16fc1d183bf01a2 0x27642c08213019a 0x20cc1c9857d01da 0x22440188671110a) (w 0x7c614886900da 0x336069879300fa 0x1a6c49285270ce9 0x4c457487fa81a3)))) (q (q (q (w 0x41d7883500d2 0x21fc4428833008a 0x1f4448814917de 0x21a406680d30f26) (w 0x7c6dc86711852 0x25d40108d0e80d3 0x14d40a488ab114e 0x38e275810c8043)) (q (w 0x3463868b7301a1 0xebc034864f1419 0x33443f88910ce2 0x14d406987930292) (w 0x7c614886900fa 0x31e42258d3880d3 0x8433683a3020e 0x1d3407186f100d2))) (q (q (w 0xc4442883301a2 0x32ec5f7853500da 0x21a444886710292 0x1e4c03e801f1852) (w 0x2c6c066887f01a6 0x34c3c9806d0ce2 0x30a4434807d0a6a 0x41c453401f803e)) (q (w 0x34e42258c648043 0xc433880210746 0x1e4c036807d020e 0x34c3c9814901a6) (w 0x2e52010c07d0a6a 0x353c28c83b51266 0x844348a511852 0xc40698393003a))))) (q (q (q (q (w 0x353a00ec01f00da 0xc41c98c2901d2 0x40c6804021803e 0x21a426c85190f62) (w 0x1b403e801f0042 0xc606987930ce2 0x310c3ac853d09f5 0x129c48487190e1a)) (q (w 0x32ec29985cf1136 0x1b43388c1480d3 0x8443480d30f26 0x52403440cd8d26) (w 0x159c227840708f6 0x2f8c44985330ac6 0x123438c80cd0f62 0x189433888851066))) (q (q (w 0x1b410a887f00fa 0x21a40698793003e 0x2d7466c40698042 0x129c45f847308a6) (w 0x14ac29a88ad11a6 0x1f400e88850062 0x21a400f821510fe 0x1b403488b50042)) (q (w 0x21a40a480d30f26 0x7606987930042 0x2e3a010cc610a59 0x1dc37440318a2e) (w 0x10fc2b740698ff6 0x1a40f68dd880ef 0x23a42f1864480fb 0x183427387330e6e)))) (q (q (q (w 0x7b43f882690fe6 0x11c03e87fd0c22 0x11e03487ef0ff6 0x2a8c21f8aeb0485) (w 0x1f61dd860b0afa 0x11b2066c60b0665 0x118c21d803317ea 0x3461cb8b7b07c6)) (q (w 0x15ec5e880c115d5 0x182c2be80cd01a2 0x1f603e83bb1892 0x12ea023c0471bc1) (w 0x15f4294848512a2 0x11c03e83bb0c16 0x56c0c0407d9bc2 0x2b4424a407980f2))) (q (q (w 0x33630184b48183 0x1f63fd807d1421 0x1fc4023826918b5 0x1fec03487ef00fa) (w 0x1a650c82e0808f 0x23a403ec5cf0d21 0x197c072807681a3 0x17542b840778a9e)) (q (w 0x1dc3db83ad0a1e 0x3a62ce889281c7 0x9c42b8850f111d 0x32407180e91106) (w 0x224a074c1650cca 0x21b4026885f0076 0x314c1c0410d81d2 0x24d416385f50906)))))) (q (q (q (q (q (w 0x176c3988209128a 0x1a146428aab01ca 0x1f7c285899117c6 0x59430d86651bca) (w 0x1234026810481cb 0x5762ce890c829b 0x1f3c082850b190a 0x18344ae8c0882bf)) (q (w 0x1a143d7830b19a6 0x334c0bc4169920a 0x5e41038a1082f3 0x162c0a785131ae6) (w 0x57c0a6803b100a 0x594074810d01ca 0x3940af803b02d2 0xa4a072c0e9021a))) (q (q (w 0x3a6332878703fa 0xec3c4898307d1 0x19942ae814d01d2 0x2dc06480e281d3) (w 0x3a43c940e38cca 0x4340fe863c821b 0xf3c2ae80e301d2 0x134069885e81c7)) (q (w 0x38c3cb80b710da 0x167442d40e381ca 0x53443440e581be 0x34c07280e9809a) (w 0x161c01d879281cb 0x22e2072c0e50f12 0x3312086c0c907e6 0x12c20afc0e5016e)))) (q (q (q (w 0x18fc2f885fb0ad6 0x266c0a841698c72 0xcb41858329027a 0x31bc28785c50c7e) (w 0x57c3c683bb04e2 0x4340fb87770686 0x6405b87870192 0x396071866501ca)) (q (w 0x43633280c904cd 0xfda0afc00b04dd 0x236c66983e500ce 0x5e404c83e482f3) (w 0x6c00884870366 0x4f40eb81f702be 0x116c25c83f307d6 0x19942e2810d076a))) (q (q (w 0x3940b280e30c82 0x245c594401b8032 0xadc42d88af0686 0x1bdc2ce80ea8133) (w 0x5a418583290132 0x38c33283b507e6 0x26600d801901ca 0xca466988031811)) (q (w 0x434287863f0616 0x6400d8c6b0132 0x39407186410cca 0x2666db81048037) (w 0x6c6f2801b01c6 0x19941948d1c8037 0x20b2071c01b0a16 0x6c409b40eb9496))))) (q (q (q (q (w 0x120c1828d3118da 0x292c5ee80eb0bf6 0x142c071820d14e2 0x199407281650036) (w 0x75c18587f88037 0xaa46f040e3828e 0x22dc174822f054a 0x5b445e8693066e)) (q (w 0x187c10680e584d6 0x38c5f6863b0b8e 0x6c2238445028e 0x142c5bc81d7056e) (w 0x187c07240e38cca 0x19945f6863b0b8e 0x83428582b70036 0x2aac36982a481cb))) (q (q (w 0x51c072834d06b6 0x39610681d7056e 0x392075c9330965 0x38c2b7843d0876) (w 0x3cc332850b16f2 0x3960eb87f881c7 0x40c6ea803b0f61 0x18ec0a3830b01ca)) (q (w 0x38c24d85fb08fe 0x142c3a98b7903ee 0x1c5c43440e38cca 0x212c5f0886881cb) (w 0x126c21b80ea821b 0x341423f88a30ade 0x1e4c01d87890a9a 0x1994285875301c6)))) (q (q (q (w 0x3ae17a804681c7 0x3a441f85a301bd 0x3484071801b016e 0x3a63c980df8036) (w 0x37c07480b71bc9 0x38c6f240df81c6 0x1dcc2898a5281d3 0x75c0ec81df0f62)) (q (w 0x1f7c1558893145e 0x1994074854d10b6 0x169c074c0df01c6 0x77c4f28574826f) (w 0x3344517851303ee 0x5342a682ab109e 0x3a409b883f0f8e 0x6c33280e301be))) (q (q (w 0x213c30d881281bf 0x13442087c704c6 0x38e00d884b0036 0x210423f80c90ddd) (w 0x3a642586650076 0x210405b80e30f09 0x6c074883f009a 0xb144ff40e381be)) (q (w 0x32441640e9931e 0x4de2d380e28193 0x32605b86650191 0x17146358ccf0f61) (w 0x15f444980e90e62 0x167c43f860b190a 0x2dc42d8de70f26 0x37c07181370192)))))))) (q (q (q (q (q (q (q (w 0x240c0ba40c9841a 0x21fc3bd85df03fa 0x3784434859f0b56 0x19941068de51bce) (w 0x32407180df0036 0x152439840c9826e 0x16b41b2804681bf 0x324194885b107e)) (q (w 0x10ec4ea40e38036 0x4de2e2857081d3 0x1994064850b11e5 0xdec420414d81c6) (w 0xec38b41698036 0x26440a6804702d2 0x53607180c90652 0x1f1448e85b106f9))) (q (q (w 0x8340a68c891a0a 0x142c3b385f10bf6 0x324194866501c6 0x53600d8de081c7) (w 0xca40a6848d06c9 0x6e00d80e30192 0x212a064c1f91a35 0x22f2071c15b1272)) (q (w 0x5360f081470686 0x22dc4748da713d9 0x16a402341698682 0x5e630989b682eb) (w 0x267a0cbc4e71449 0x19aa020c58d0082 0x37da0a0c1410296 0x50452c8d130092)))) (q (q (q (w 0x12610c86ad0d66 0x216a0a0c22f1491 0x1eca0a5c89109ce 0x21a20d2c7390dba) (w 0x37142cb41a791e2 0x19fc02441b18b26 0x183439e86db0d3a 0x246446188a08093)) (q (w 0x2ce1dd80b2836b 0x1220dcc1fd19e1 0x1343b74049856e 0x88402341d98eda) (w 0xfbc1fc851e83db 0x82608586ca840f 0x74e2a380bf03a5 0x187418d84690ed1))) (q (q (w 0x1e0c107876306fa 0x85609682f10856 0x132441283290a45 0x7f402b8bcb17b6) (w 0x56c5e681871a82 0x10ac20c812d05e2 0xe7c10a422d8f06 0x90e19d842b045a)) (q (w 0x16b412ec25d008d 0x210c171835b10ea 0xbc40c580430456 0x345c42142678252) (w 0x132a133c267011a 0x8ac439426f8bfa 0x9e432b42718252 0x132a13cc54f0cc6))))) (q (q (q (q (w 0x13d43de82e7056a 0x1ec4149c6110686 0xc2c02385ad1126 0xe7413c83fd0c3a) (w 0xaae00680331362 0xaac3d28293109d 0x9e41fe861d0616 0x3401989b1073a)) (q (w 0x216c2d6883e84f3 0x62c4d2813d04f2 0x1ffc35a8047030a 0x4a413381b903fa) (w 0x90c19d82f1001a 0x7f43cc8198801b 0x187417141b985e2 0x9e619482dc84cf))) (q (q (w 0x6e417887990e41 0x1ada149c33b001a 0xaec4a942ab8c12 0x74c0d680a1013e) (w 0x1d3c3a186ab0d4a 0x21e430883430c5a 0xa1c25e84d10556 0x123c1a6835f033a)) (q (w 0x21c43e8830b0636 0x13d416e81d7031a 0x7bc0fc8c190ee2 0x1da442980050526) (w 0x4641608279134a 0xcec12181b90e42 0x21d2006c2f1001a 0x2fa45c440a18b3a)))) (q (q (q (w 0x4c050886f0c16 0x4e320815b0012 0xca4342841f166d 0x3c040896e835b) (w 0x67c00884b30aaa 0x21e40ad8609096e 0x3e43a8cbf0026 0x21d41e285a310dd)) (q (w 0x3400783bd1086 0x1b7c023400f8676 0x6e630082dc8027 0x56c0c4807f1bc1) (w 0x3c17881fd06e6 0x852006c33b001a 0x25c2007c2f109be 0x187443941d385e2))) (q (q (w 0xb0416f4215824a 0xc9411242438232 0xa4e14887a4844b 0x9e203cc0791339) (w 0xad617881190582 0xbc4096822d0cd1 0xae630189d2845b 0xc2215dc20d0f81)) (q (w 0x8341b283250082 0xaee04b82ba858f 0x5d42ae821f058e 0x13a43d242c7801a) (w 0x18444bf42d3907e 0x88410a88930f62 0x2caa16bc00d058e 0x21fc10a87b103ba)))))) (q (q (q (q (q (w 0x212c22a88670442 0xaec16b89a51126 0x1ec216bc00d058e 0xbc442d84e91056) (w 0x692173c55d043e 0xbc416b82e712e2 0x157410f82c70676 0x13a44bf42d7801a)) (q (w 0x246407e8db085cf 0x17a438d85d1160a 0xb9c14883211072 0x14ec44284e903ba) (w 0x33fa07ec34308aa 0x15c25d85590f7e 0x6041138603057e 0x854452885700f2))) (q (q (w 0x212c07e87b1024a 0x1142ae82f1080a 0x9c415a883502b6 0x1e6449822d10b6) (w 0x21fc305857d18f9 0x212c07185a112b2 0x1e40f787b101fa 0xad441a80450fbe)) (q (w 0x224c116885b04e2 0xcec16b8047001a 0xafc47b4079858e 0x8541b0837106d6) (w 0x216a07ec2f103de 0x1ec4308822d05ce 0x224c2ae866701fa 0x46416a4215934a)))) (q (q (q (w 0xcec03c8214856b 0x19da03cc2c7001a 0x269430e87b109de 0x1e4449830b0652) (w 0x12da03cc2c7001a 0x56c3ef884b12b2 0x56c41a4215906a 0x2e9432e42d582b2)) (q (w 0x10c26585fd09a6 0x4a4004860905e2 0x10e19287df068e 0x195c5e5835f0311) (w 0x12cc2fd848706fe 0xbc402182d511ce 0x1f7c19283470c12 0x222c02882a48087))) (q (q (w 0xd741af86510312 0xe8c032884a85af 0xc4405f84350b3e 0x1c6c38c88c30c5e) (w 0x13bc00284591366 0xa8c1b781f90ee6 0xa1c2e68297053a 0x15c24f818880cb)) (q (w 0xa64640895902c2 0xb5c03286550bf6 0x182417882d507e2 0xca44d2848f0616) (w 0x1f7c19283470f62 0x1da43a8852910fe 0x154c18d861d033a 0x26fc6fd40578086))))) (q (q (q (q (w 0x240c38033011a 0x194415240658252 0x26c4062819306ba 0xcc042817b048a) (w 0xd1c24782f10116 0xce0948009064a 0x94c05fc5a1008d 0x8ac4d88655053a)) (q (w 0xcc0c5835f06b6 0x155402b812900ca 0x1824178887f0086 0x1f7c1928347091e) (w 0xd7c1378d1e8067 0xc941a382f10316 0x1f7c24780330bae 0x16fc21240438252))) (q (q (w 0x212c22b846f1406 0xd401787730a42 0x10c042800f011a 0x2694277830b0aba) (w 0x1ec40ee87510652 0x347a007c0090c3a 0xfc463182d70bf6 0x6743b4800f05aa)) (q (w 0x187417885530ea2 0x175c19283470636 0x3e3ef848f0066 0x19642fe835f0911) (w 0x175c0078bad0cba 0x123c30482f10066 0x343ef8325068e 0x3e163833b00f2)))) (q (q (q (w 0x1ec407981dd12f1 0x288c216402f824a 0x1ec2019c9191186 0x1a144d240359036) (w 0x2eb2021c4d909ce 0x1d441a386e7044a 0x1a140d68b09040e 0x1f7c32089a5122a)) (q (w 0xba02bc1d3045a 0x17241718507155a 0x8b442d8455044e 0xae410a406585e2) (w 0x1cc2046c75100ca 0x20d41e180e300ca 0x23417882b5044a 0x182411282d5033e))) (q (q (w 0x1e4116885b0086 0xad4006833b058e 0x25ba032c2f1001e 0x1f7c425808112b2) (w 0x1d4400782f1056a 0xcec0048079058e 0x3160fc8d42811b 0x115401785ab0025)) (q (w 0xcc36f8de08027 0x4c1c284250b7e 0x1c6c062846f0162 0x56c04683cf006a) (w 0x189429082f10012 0x1d44032855d00ae 0x8b442d804303a6 0xcec03c800d001e))))))) (q (q (q (q (q (q (w 0x9c41f84013858e 0x1e43ef87510026 0x3c15a833b058e 0x2464216401385e2) (w 0x11cc01a81870e36 0x20d447380e31796 0x74c17882b50026 0x157402b827105aa)) (q (w 0x3c116885b0086 0xcec1638079001a 0x7bc0928bcc801b 0x4e1248de0801f) (w 0x20d2017c2410b35 0xbc413882b5001e 0x11d4273800d1c0a 0x3e006801d10b6))) (q (q (w 0xb72019c5fd05b9 0x164064403585e2 0x614425844b0c96 0x1dcc5478ccd0ac2) (w 0x242445a81e30e32 0x139c0aa8cb70a6a 0x1fb425182f110ea 0x11d40b388730416)) (q (w 0xd601a82bf001a 0x21d43d884e71849 0xda2021c47502ce 0x89c1a3826b15c6) (w 0xd40f7804280af 0x21cc10587ed001a 0xcc15f8056806b 0x21cc10582f1104a)))) (q (q (q (w 0x245400780128067 0x216c10f80470066 0x82c3f6864110ea 0x216a007c03510e6) (w 0xbc401a800f127e 0x3e36f80470b52 0x2662009c53510a5 0x5540ee883f08aa)) (q (w 0xec3d383430782 0xce00684a31376 0x17341d1802f04d5 0xc844ba8227133a) (w 0x20942cf845510fe 0x554299820b0372 0xd6069884a805f 0x21d43d881dd005e))) (q (q (w 0xbc413c82bf10b6 0x21cc007803d0066 0xbe4d2800d02ce 0x1d64492864f1a7d) (w 0xce0068533113a 0xcc021803510b5 0x381a019c875001a 0xf443c87b5078e)) (q (w 0x3c439800d0066 0x1b7c0ba402f805e 0x3c333402f805e 0xf2017c02f01fa) (w 0x34017804d1b6e 0xb72007c00f10e6 0xbc45e681850c96 0x3c0fe800d0946))))) (q (q (q (q (w 0x297c0d289f2801f 0x36dc43c402f8c22 0x2f6443f4033801a 0xba201ac24d046a) (w 0x1afc43f823514d2 0x22dc45a84ad0746 0xd435e86bb1186 0x10fc1c88579083e)) (q (w 0x14a42a58dad0426 0x198c3fb8659081a 0xa9c47588930692 0x216c3b9847509ea) (w 0x34251863102ea 0xca44d2861d0616 0x62c0498067008e 0x1a0c106848f027a))) (q (q (w 0x1ad400781850332 0xbc40fe8a83179a 0x15e13489ee806b 0x15a032c0351bc1) (w 0xbdc41f40578946 0xbc40b1879d00ae 0x2f340c2800d0946 0xd403281fd05e2)) (q (w 0xd410687d6806b 0x66201ac1fd00ca 0x1f645e684e5002e 0x36140cc401785e2) (w 0x88432d85dd165e 0x123c00684a305e2 0x3c00b835b041a 0x16a402140179bc2)))) (q (q (q (w 0xaec023861d001a 0x5e01a800f002e 0x282a021c20f0f95 0x4c39c806582aa) (w 0x1874185800d10a6 0x378203cc329134a 0x75c03c821f01a6 0xd1c01a82f106de)) (q (w 0x3c00b8043064a 0x2bc4277806480f3 0x187418588750f62 0x16a40068329134a) (w 0x25044178047006a 0xa5c32c85290636 0x10c1a3848f00f2 0x5e0078325002e))) (q (q (w 0x184429989df1365 0x1e9c42f876d0e72 0x16a42ab889280cb 0x2694277845903d2) (w 0xb0c3ba40798652 0xc2c27780790ee6 0x1ec203cc329134a 0x87c0238079139a)) (q (w 0x1874185800d00ca 0x21d2032c329134a 0x214c10f80470b52 0x13d4475406580ca) (w 0x3403cc8790f56 0x5c032861d0616 0x3c19489a5006a 0x14c45f28908811b)))))) (q (q (q (q (q (w 0x170c57f802b0d86 0x2464634861511f6 0x7a438d89e11406 0x1ed43ba870508b2) (w 0x2342738acb111a 0x34002806508ea 0xca44d2861d0616 0x123c1438017006a)) (q (w 0x1ed2015c00f041a 0x139c52f89dd184a 0x19603c84750946 0x7e440689231bc1) (w 0x7740174079801a 0x1e410f87a710be 0x133419b80650066 0xbc4106802b03f2))) (q (q (w 0x1874185800d0946 0xd40078329134a 0x7442d4017802e 0xbe2a184a68057) (w 0x16745b7804110dd 0x3c19287d110ea 0x36140b14033806a 0xbc417982210cb6)) (q (w 0xd7c1ae800d0946 0x3c00b820d091e 0x13bc41d401782ea 0x5c3d8853502aa) (w 0x269430e830b001a 0x3e019800f0652 0x5942d287d9017d 0x1674449866303fa)))) (q (q (q (w 0x5c3208056802f 0x1674007894d001a 0x169438a80be802f 0x167c4a5403382ca) (w 0x2bfa01ac00f0066 0xc244254041912e 0x102019c0330b16 0xd423a800f01e6)) (q (w 0x21d201ac033001a 0x5c01980350b46 0xce5d08afe802f 0x3cc01980390f55) (w 0x11d40b3800f024a 0x11a019c00d04d2 0x1f7c38a403580fe 0x1ec427a8e068073))) (q (q (w 0x59c00781250066 0xb641b34041801a 0x165c1508c45051a 0x15f422d84710d7e) (w 0x7f41f2888b1862 0xefc01c804110ea 0x4b409282f10102 0x4a441a800d009a)) (q (w 0xcc43f800f0232 0x131c6f0400d802e 0xcc00b887f001a 0x360078129025a) (w 0x216c0ba80430e29 0x5e007800d025a 0x216c00b85a71295 0x36007812d001a))))) (q (q (q (q (w 0x3e35181c70355 0x207c06d843d018d 0x2140fc8261055e 0xce069884c802f) (w 0xe63168a5d059d 0x1cc2020c8e91571 0x49c3e140438c6e 0xc5c277862e809b)) (q (w 0x1b3c45b800e80cb 0x1e7c1e8400f8d92 0x167c42540799096 0x20612c804680ff) (w 0xc2203fc07f10fd 0x1e606980790f3e 0x32e2042cc010331 0x140c579408d92de))) (q (q (w 0x2c61de847f1926 0x2fe2cf85a710fd 0x1dbc3b982690ed9 0x2c46828842818b) (w 0x11fc63b84b111f2 0x154c2aa85708193 0x466108831e81fb 0x372a092c167106d)) (q (w 0x343c8405980b2 0x4b600686e08253 0xe6a0b0c6091001 0x181c4bb41318262) (w 0x5d6304827682c7 0x59a0bdc5550be5 0x186c5b141879526 0x6761068bac8327)))) (q (q (q (w 0x256a00bc009002d 0x7d4118419f841a 0x6b62678166834b 0xaaa0d8c6070361) (w 0x189437941b9868e 0x74e1bc8724838f 0x11a105c2ad008d 0xaa4023420f8436)) (q (w 0x85615880468423 0x11a10dc2ef008d 0x244023421f84a2 0x25604a80468123) (w 0x11a04bc097008d 0x21c023408b8116 0x1ee03d8046810f 0x11a041c083008d))) (q (q (w 0x8f402342218476 0x8b611f8046844b 0x11a10ec21d008d 0x23c02342238446) (w 0x8c61278046811f 0x11a11dc255008d 0x96c023423d84a6 0x11e12b8046847f)) (q (w 0x1612120c4dd1319 0x25c1f1424583da 0x93607587ea8493 0x11fc304854f0231) (w 0x8bc6ae41198032 0x5bc01182cc849f 0x87411e4023820e 0x37e2a680de84a3))))))))) (q (q (q (q (q (q (q (q (w 0x27041c086c109a9 0x12642ff84831946 0x2fac4348a890732 0x36a129c5090732) (w 0x14406b4255842a 0x4cc133405181b6 0x198c6db898484af 0x39633180e509aa)) (q (w 0x16fc2be89cb0071 0x346201cc6110c56 0xec3c342598116 0x2dec0cc425b8f2a) (w 0x15f414d843b15d6 0x9861dd860b1892 0x32e2133cc010c82 0x2554390426f973a))) (q (q (w 0x293461742718efa 0x26b437c8cb884ef 0x141440a42798266 0x9de3628277173a) (w 0xa3611a82fb10dd 0xeec0bd8b9d0119 0x16a42ce809710de 0x23c0418198811b)) (q (w 0xa665e28bda852f 0xa6e2be822314c1 0x1264150c7cd07bd 0x2e7465c8c93071e) (w 0x222151c6c508fe 0x9ba151c2a3077a 0x9be362838f07b2 0x9c41de805317b5)))) (q (q (q (w 0xa96607893284e3 0x1824151826f04e1 0x9c6600826084df 0xa6203cc47f00f1) (w 0x91c040429988fe 0x844135424784ba 0xa9e0698cbe8547 0x214a00bc0a9002d)) (q (w 0x165c1d182a7186e 0x36dc43c86070afa 0x1922054c15510ea 0x1cf436d80a9045e) (w 0x2a643a800d0c1a 0x28605480a110dd 0x238a054c59d10dd 0x64c28a8553026e))) (q (q (w 0x31640cc4137978e 0xa9e24389131786 0xaa628784ff0ae1 0x11244598701054d) (w 0x1f6c2a787b70552 0x2fe203bc20d00ee 0xa9e304854f1052 0xaa60b086cd0ae1)) (q (w 0x9aa155c21b13a5 0xdb431185d70416 0x2742156c6570cb2 0x87451441ff83fe) (w 0x188c2b885d704d6 0x83432b86b90cb2 0x5c0dc42af8afa 0x1b340ce857108d6))))) (q (q (q (q (w 0x153c10682f91c16 0x6e617c82a8802f 0xa9a04dc09b04a1 0x11fc18f86590882) (w 0x7f41b842518a9e 0x28dc2b842a781d6 0x3ac65e42a99792 0xbe40ba85708563)) (q (w 0x13f421f42b58d9a 0x85a15cc5770ae6 0x85e54382b90aa2 0xae62e3821d0b05) (w 0xaee01a808b0331 0x9f613e828104b9 0xa0a140c0a110c1 0x30c2b84283929e))) (q (q (w 0x30e02880d9015a 0x366232845f0ae1 0x37cc1b540c38186 0xcbc0f782c78416) (w 0xb5e33080eb049a 0xdc211dc22f0475 0x198c0fb861d058e 0x82c15142c78436)) (q (w 0xa8e32b836d0c46 0x25a216cc1ef1389 0x1fac10582111be6 0x258216ec0eb0cc6) (w 0x2e6a173cabf1a1a 0x197c03b42ef889e 0x734297819480ef 0x1dc1d641cd83aa)))) (q (q (q (w 0x180403440778612 0x1a62c48583070a 0x662178c0250f59 0x18c12342f382b2) (w 0x7bc17340638102 0x8fa17ac0eb012e 0x130c32a8211053a 0x834330861b1be2)) (q (w 0x1ea43bc876e85ef 0x231444042f983f2 0xbd417b8a6b0f5a 0x21bc07580970c12) (w 0xbd465b886285eb 0x183439a8733116a 0xbd6184859d10de 0x198c13481b90209))) (q (q (w 0x13cc2b841b985ea 0x198430d8bc702c2 0x85402342f5841a 0x1cd401686fe808f) (w 0x183408580490716 0x21bc3c682f789ce 0x1417a859d1102 0x17942b842f58372)) (q (w 0x8343308bc702c2 0x21ec178878c8603 0xbd40dc80050b3a 0x363c43142f18152) (w 0x16740ae891f19da 0xbc605482f10372 0x149420f85f9134d 0x10fc0fb856f0762)))))) (q (q (q (q (q (w 0xeb42a7816107b6 0x198c13481050c12 0x6e618481b905e2 0x412178c215189d) (w 0x2c4c61342f584d2 0x22c4301839112b2 0x141c44c82db048a 0x7b410d820d0c3a)) (q (w 0x85404a825c860b 0x83c6f982f08623 0x941828b16841f 0x1674676886f10f6) (w 0x6e40068309000a 0x15c44d4856e860b 0xec4168843f0bf2 0xb1c2a7807702c2))) (q (q (w 0xc2430483050cc6 0x2a4443140778372 0x6e4006859d19da 0x1dc17a80770152) (w 0x8444b440778b66 0x13b20dcc1f706de 0x51c3ea42d183ce 0x8fc009824e860b)) (q (w 0x31d2009c09701d6 0x16c2c98597078a 0x9241cb808480b7 0x93e17d822d0776) (w 0x2e740bd896f0ae1 0xe0218dc3bb012e 0x2b9c4f4848716d6 0x2ce55183bb0166)))) (q (q (q (w 0x16f432e84af0311 0x3ac1b3820b043e 0x164c2c882251536 0x1daa10fc1ef0c0e) (w 0x1e9416987051776 0x154c608851e85a7 0x21640c98c850bca 0x58e3308163041a)) (q (w 0x1e1407582d705a5 0x21343308859060a 0x1a7403b820d0b4e 0x183439d89250e7a) (w 0x82c10e823a8327 0x28b45818048843b 0x37cc10e89ec8093 0x42c024421d866e))) (q (q (w 0x2eac3b540498f0a 0x87c2eb8a9b05e2 0x1b6c075821d01d6 0x183439d89250e7a) (w 0x169c50f80490afa 0x8340c9862509ce 0x1415b80770b16 0x1cd448c873d0cfe)) (q (w 0x1e52024ccbf0c1a 0xbec0b1822f1492 0xadc03b80490636 0x64e306873d0db6) (w 0xb940e181cb1731 0x139c17d822f05d2 0x183439e86db056e 0x64e03b80490326))))) (q (q (q (q (w 0xadc0a0c14105f5 0x1e2c306873d0db6 0x1dc024831b0326 0xb5c17c81528093) (w 0x1e220c9c64101d6 0x1a744928193060a 0x2184306873d0e76 0x12410681670fc6)) (q (w 0x246c56489088327 0x14d423a845903c6 0x54c0f789668387 0x3ac1408cb7056e) (w 0x183439988b50c4a 0x1417b878882a7 0x183439988b5196e 0x1fd412f88608397))) (q (q (w 0x64c0a981cb0f16 0x1dc2c586410092 0x198c18d80168093 0x237c0a38d2082a7) (w 0x15f41eb82af066e 0x2cc306873d0db6 0x198c17a854f02a6 0x1dc303820d0092)) (q (w 0x16fc1c281b48093 0x106c4a482e282a7 0x7b42c18585007e 0x12401fc21b0afa) (w 0x83c188419380ee 0x30e420d8c268397 0x15f40f685830b0a 0x72a107c1930776)))) (q (q (q (w 0x83a0e5c61d0436 0x1dba107c0770092 0x1cec0e589251b9e 0x1364012860d0f52) (w 0x59c096868510ca 0x156002864100aa 0xaac13e82c1052d 0x160c2c2841b0b96)) (q (w 0x4b610d857d03da 0x1240c980550c4a 0xfa02ac20f00ee 0x1544dd8193825a) (w 0x156107804900ee 0x15417a80b3007d 0x12603b820d0092 0x2c8202ac16300ed))) (q (q (w 0x37cc22c81e916a2 0x4c10a820b0eda 0x15442885a7107e 0x1834399873b124a) (w 0x181c10682d70f4e 0x4e024885300ee 0x12403b831b0645 0x55c3478c9e8397)) (q (w 0x14d46104157867e 0x296420e8a7883d3 0x165a107c22f045a 0x25c2be820f179e) (w 0x1e9c0f785a7107e 0x1b6c0e5885101f6 0x4c42e860d0e7a 0x214c03b860701d6))))))) (q (q (q (q (q (q (w 0x3dc3b240138092 0x169c0a0883e8397 0x1b6c15b878700ee 0x124009860d0e7a) (w 0x296414488268283 0x53c67d810701ee 0x22d40a0885104be 0x183439e87330db6)) (q (w 0x162c0098787056e 0x124429881d00ee 0xc8a0a0c01b0027 0x12403b820d0166) (w 0x62a10ec013041f 0x3cc2d3883f012e 0x3ac16e86311836 0x1574106821d1302))) (q (q (w 0x183439e867f0026 0x506024814110ba 0x14a43318bc9055d 0xa2464f804f0956) (w 0xcdc08380f714b2 0x214467d825f029e 0x22d40a08787043a 0x183439e87330db6)) (q (w 0x207403b86070b16 0x4ea009c0490026 0x4ee686818b1042 0x4b4009803f00ed) (w 0x15603b801300aa 0x4a434284d915f9 0x12442888530026 0x4c03b819300aa)))) (q (q (q (w 0x1ca094c20f00ab 0x4a4428814f025a 0x7fc3d3876d03ca 0x86c33182c70f0e) (w 0x83402a801b001a 0x4e009804900ee 0x1cac24583c50331 0x1262b886210ae2)) (q (w 0x198c0fe83db002d 0x4e2d48012802f 0x2c9417784db1a99 0x152039c1e100ab) (w 0x4b634e8129924a 0x30627380c1032d 0xaf419c833f0d85 0x1874097899c8283))) (q (q (w 0x64e0b18300825f 0x15f45e885d713ad 0x18241c88c4905f6 0x16541208b4e832f) (w 0x304c0f0811516da 0x83e1878b32822b 0x1ee03d80870331 0x324c07e80b10961)) (q (w 0x21e106847f0c12 0xe0c6148237162d 0x8345e340b1923e 0x8760f98a7a81fb) (w 0x1b1405880d319d9 0x2a41848013010e 0x22418480130032 0x11fc304830918ee))))) (q (q (q (q (w 0x88c12e40878026 0x198460f421f811e 0x203c2c242ab841a 0x301a157cccb168e) (w 0x188426b82c5858a 0x4c23f8609055e 0x8dc3a042af8afa 0xaac24982af0802)) (q (w 0x674690857d07ae 0x4c0438b650536 0x8b4673423792be 0x188460382c10332) (w 0x15f41eb85851996 0x21c11b829b03da 0x16a4009847f0c12 0x8343308136810f))) (q (q (w 0x4ae0958198846f 0xbca157cab10316 0xaba098cd410262 0xabe0eb8af10122) (w 0x5c407b81450169 0x1e1205ac1e102e6 0x26220b9c7951926 0xa82163cced0776)) (q (w 0x5fe0bf8cf5095e 0x4c0b982370065 0x21c2aa85530ae2 0x1dfc4ca40338b4e) (w 0x11fc2ce88450536 0x154c03c85a70ae2 0x5ce00980870aaa 0x25c558817f0331)))) (q (q (q (w 0x3ac0988173071e 0x15c42a7801300f2 0x189404385550aa6 0x1e141c782c68263) (w 0x154c2b880130262 0x18942d380870aaa 0x662019c5a90066 0x14e5ed83df00a6)) (q (w 0x104c24d87b91265 0xf8c1ee8b6b011e 0xe3c23f83bb169a 0x324c058808f841a) (w 0x19c02882948163 0x1e9405a81f3015a 0x8dc42683830482 0x15c451982ef042a))) (q (q (w 0x211c40c85550aa6 0x112c39e869d0b4e 0xcc39d89250ace 0x183404385290026) (w 0x154c2b880130162 0xcc0b280870aaa 0x332c62340518b52 0x15542a9830903da)) (q (w 0x21c01981e100a2 0x14a058c5a90026 0x255409987cd12b2 0x324c1c789950932) (w 0x78402880b10efa 0x4c23f86090066 0x15542a985710a9e 0x23a019c20d010e)))))) (q (q (q (q (q (w 0x154c2b880a9011a 0x169c01988430aaa 0x16a400980870a9e 0x14413c826e80a3) (w 0x15542d380331086 0xce00980870a9e 0x2612028c0ad04a9 0x340c4f840538066)) (q (w 0x14ec34883430b9a 0x182c2be873311d2 0x14e029860d0612 0x2fc043c01d1095) (w 0x46c3cf8198811b 0x153445440b188fe 0x4c66868198816b 0x2faa0b9c09705cd))) (q (q (w 0x29c0cc40b5816a 0x1ec0fa8a570186 0x36c0568570814f 0x1ec0fa8d95014e) (w 0x30e152849a814f 0x13d442d847f161a 0x14ec0f08b7482ff 0x1d6c096875883eb)) (q (w 0x8de4be8786825b 0x302440b831512a5 0x536081814c8483 0x7d442542558f62) (w 0x212c22a89e683eb 0xe32137c875003a 0x9bc3c94279805a 0x224c48a813684df)))) (q (q (q (w 0x834312826f026f 0x216c518879284df 0x355a150c87504de 0x1ebc44942a58516) (w 0x13a43d882a1058f 0x21d426c826f10b6 0x23a4540828e84df 0x184438d87191186)) (q (w 0xb4e4058890851f 0xb5e43a879304de 0xb7619581f30fc1 0xe3413c81070599) (w 0x405d80a484f3 0x9e41ea859f0766 0x1a644b986890dd6 0x1dcc5fe8c870d2a))) (q (q (w 0x51c15b83cf03c2 0x376c310872a8003 0x35c03d8205015a 0xf5c02d89c3043a) (w 0x7cc10a808d0afa 0x18243d884a30002 0x216c1e7868710ea 0x1a3437886e50dc6)) (q (w 0x2214294853907da 0x643a84551066 0x135c05c818d039d 0x1d44398821d0c42) (w 0x2d1c1f68399084e 0x1ac07982151966 0x5c40b6877300ce 0x1c8c34e86ab190e))))) (q (q (q (q (w 0x20cc44280010ace 0x78442d847f0f62 0x21d422a83cf028e 0x16e00f884a8003) (w 0x137427584d90002 0x13bc16b88930f26 0x9bc44884e710b6 0xcfc4a9400190ea)) (q (w 0x32cc3fc88bd061e 0x1fe2035c14707da 0xfb40358cb3062a 0x16ac02d406b828e) (w 0x444884e710b6 0x21fa000c87504de 0x30c5c4805b94fe 0x11fc3c984d9181e))) (q (q (w 0x22443d884f510b6 0x1ee10680010036 0x13d442d84d90169 0x1ec403d801b1122) (w 0x182c02d407b8002 0x11fc24d880718ee 0x6c44884d900b7 0x862052c4d9016a)) (q (w 0x362412040b98d5e 0x1b5436d89730eb6 0x24a462e83430a8e 0x42c41988850c22) (w 0x29442d84f109c2 0x1ec00d88911126 0x1ee00087931126 0x224426c817f0f61)))) (q (q (q (w 0x198c63880010036 0x426c807b0a9e 0x303c03c877e8003 0x1ee42d847f0936) (w 0x8fc0c0822d1935 0x1cbc048821505aa 0x5cc03f40a583de 0x13a43d881ef1206)) (q (w 0x21d426c800100f6 0x61409e82ec8177 0x34242c98c9b045e 0x1c8c19086db0b9a) (w 0x1dcc1a1881103c6 0x2ec305857d014a 0xadc19787af1126 0x240c0b9884b08aa))) (q (q (w 0x1ec27487b103de 0x21d426c80011122 0x2ee29d85b4814b 0x303c058887f026e) (w 0x136442d847f0936 0x35e10688910002 0x21fc0b9c2711bbd 0x13643d788930176)) (q (w 0x35c27487b11122 0x2960008875014a 0x62c0c281590575 0x1ec206bc0011206) (w 0x139c277885b183a 0x426c8875014a 0x1e412c877e814b 0xb5401a818882ff)))))))) (q (q (q (q (q (q (w 0x13d43d881231936 0x240c06b817f10b6 0x29405b889103fa 0x48e52380d78002) (w 0x48c00b817301ad 0x1e4a000c001014a 0x301439140a584aa 0x834642889281af)) (q (w 0x35a052c875014a 0x212a06bc10303ce 0x1c6c42d8a091852 0x224418b88c51012) (w 0x21d40f38001014a 0x2963c987b10206 0x21fc42d8c5f026d 0x2872091c20d0c4a))) (q (q (w 0x25cc45b8b97005a 0x1a5434984790626 0xce450782091046 0x2c2c0a38c7f067e) (w 0x415b8123026f 0x40c0f38833110a 0x1ec443a879310fe 0x23442d4123814a)) (q (w 0x28c2628bc082e7 0x116413980270356 0x2ef433e86a508a6 0x5cc1ab87a106b2) (w 0x2940918891062e 0x79c41988850002 0x1e4c3d8810310ea 0x415b8136804f)))) (q (q (q (w 0x40c0f38833110a 0x1e4c046885b10fe 0x224a051c7b110ea 0x212a052c2ab029a) (w 0x190406b8a09050a 0x6a206bc1e70002 0x11dc18987230a52 0x283c104869d1642)) (q (w 0xc1419b833f0672 0x35c4498b0b028e 0x20cc4428001056e 0x81c305810303ce) (w 0x21d405180a510b6 0x28e01387930f62 0x19e438d8a09010d 0x224418b810303ce))) (q (q (w 0x1ec401380a30a42 0x9e43a87930002 0x2f8c4498c5f10fd 0x319c391408790ea) (w 0x2f8c44980011412 0x173435840a39096 0xeec520805f08e2 0x21c0f080a3169a)) (q (w 0x21d45f188930a32 0x17c518885a80bf 0x1e4c01382c710ea 0x7840a388bc810f) (w 0x24543048df5066e 0x21c5b082a11126 0x216c08588750c4a 0x17e3c9802700be))))) (q (q (q (q (w 0x21e3c9887505a6 0x11e401688b7172d 0x208c30c8693067e 0x51c1828b0b141e) (w 0xadc41988850002 0xc54187810b10fe 0x784046885b1012 0x1e4c43a805f1122)) (q (w 0xbac14581cc805b 0x35ec34f86c3067e 0x230c6488171041e 0x3dc36d869d0d56) (w 0x28246b387230e36 0x28e0a382b708aa 0x2d9413b808f0ea1 0x221400080a31096))) (q (q (w 0x8343c981a31066 0x14e42298952811f 0x1c74616833f08ee 0xc540a38b0b141e) (w 0x216c0858809061e 0x20cc4428001011e 0xb40f088930f26 0x22440138793010e)) (q (w 0x3022013c87500be 0xc54361402d9222 0x27dc425405f861e 0x746ef8026810f) (w 0x84c6238a46811f 0x12542f68385145a 0x42c4b989190922 0x4148871b10b6)))) (q (q (q (w 0x272434a80728147 0x152052c10b04ca 0x64a02ac6950e36 0x28c44980a50616) (w 0x221400087dd1122 0x28e42d88751066 0x216c013810b03e9 0x232a052c8750f26)) (q (w 0x170423c81451232 0x1c7438d83a11706 0x312c09688c716fe 0x2941e781e10a76) (w 0x224c15088910c22 0x216c0858833110a 0x9c04788750002 0xcbc0c940a58f26))) (q (q (w 0x40f0808681af 0x216c0858875004e 0x5146b340878f26 0x102c3948375089e) (w 0x11e423b82750c52 0x124424a85ed0bd2 0x42c4b989191186 0xf3c0f0805503c2)) (q (w 0x29406b8891010e 0x23c42d80a30f62 0x1e4c41988850002 0xb2013c02710ea) (w 0x40c00088930c22 0x6c44883170f26 0x2c04d4087804e 0xd541a383510bc2)))))) (q (w 0x10bc1f582510232 0x20a40618e090ada 0x21c3048663161a 0x834013847f0f62) (w 0x17 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,118205553811509),(1,68009973514660070887989272),(2,67),(3,32154218092819401747196446038640175946032054583300),(5,532378599572008271806804172840),(6,1253428),(7,765074751786064146876942491668),(9,17114497145),(10,1032474032692810695355735900166),(11,1148544913673740441),(12,123709488275657),(13,2072801),(14,14295834744),(15,138552760934520),(16,21103644608692608973194857235114926084),(17,93097618525725993520513029),(18,36573917189982056488345625),(19,1008924524232507445),(21,13489864788),(22,4612235508163488948244),(23,1540278906820091926),(24,64382863906313925882445969),(25,17114521721),(26,84121834545192),(28,63144577353934109875366113957852389426),(29,139102516093015),(30,139649050722388),(31,1040448075577327656),(32,227057674985575),(33,8302016735000147902584),(35,747687707828879400),(36,42373828151974513280492233900371918980),(37,10330505473188882989061),(38,8301994201055870820505),(40,62871706505693199774842920),(41,118210922750049),(42,1029998152798707368943816015897),(43,139653076934741),(44,113262516691087),(45,36890539545522816826031576553244499993),(47,14610384314609596538926),(49,8486398591398317195304),(50,14020088505352818434077),(52,102767402377213166832230452),(53,20771337592410081520240224394729955334),(54,117111478222900),(55,9408852901870930493560),(56,1261030437330010129),(57,871594416375427377095166468121),(58,3579060207452598640665),(59,1148544363044741160),(60,118211795427463),(61,990910125790134356),(62,210015244574817),(63,15436677240),(64,828753601908244520),(65,110510113611816),(66,8523364146484884848772),(68,968391031362994228),(69,84121834528808),(70,15436783736),(72,84122371432488),(74,110510650499112),(75,110511187370024),(76,1013427578130653305),(80,123155570753623),(83,557138910629551180355967320104),(84,126458870571104),(87,544953148775776276),(88,8523364153081954738308),(89,9408879932815282086050),(90,1013432526470570197),(91,139103322169497),(92,119997251173936458742571012),(93,572013784034877481),(95,1884233),(96,841867537073961886136893349908),(98,1013427578130792464),(100,5132058763326517072273310118314056),(101,101715026550825),(102,1108007568553697430),(103,38388007003776739223183426),(104,227057674805345),(105,14295834777),(108,123709689569425),(110,123709353959476),(111,1013432526134935672),(112,130869245464505973024653331),(113,8191322726768625778760),(114,141302345416904),(115,1148541614467227795),(116,1108012517094465743),(117,12416393256),(118,127007888842916),(119,9076816015442857910427),(120,101708315557912),(125,37783396411919995588902941),(126,140204712845519),(127,309517049491786097645614063637),(130,1013427578130604118),(134,103371053684300245210218518),(137,6936816843473492692218193844944900),(138,517287690648353550209701380360840904253465),(142,86321663205428),(144,117107988783156),(146,68177841807427),(148,8701846998428679695807542055927833),(149,959350843269857414),(150,948294110205872270800473817113),(151,101165606944820),(152,6789122479187261702276),(153,117108525670452),(154,117107988668468),(157,529902416671704813840754606133),(159,1148541614937514141),(160,119695093600579740726640644),(161,117111746961556),(165,1135023662383767645),(168,1387155418501259293),(169,15385652018895737552981),(171,56826565858343750252771011286503055364),(174,139103657705593),(175,10201784453),(176,1153061707776221399),(177,9408979015306223214804),(179,8322211925),(180,1860056473280094255),(186,1148544363515273416),(188,1711436583985127484),(189,1148544913002586313),(190,118211795386501),(193,38388006895676051561906205),(195,549486988999696413),(199,15237379929192538488851),(200,47522051017484428944849675546773340177),(201,9408979011457328513212),(203,9408879927317052858409),(204,9798992004),(205,544953148775776264),(206,1040453574142926980),(207,1017930623573082164),(208,6383294111765480226956),(210,9445881507354093265041),(211,117656267980885),(214,391859900986597405),(216,77077544414125840653402246),(217,9076811512392852299977),(218,15385147566806989971524),(219,138546787024920),(220,77379554345954531622494248),(225,3732359554130909231241624115912721),(227,940906066828989230396113657978),(228,68627642574071256218776735125933989913),(229,16948995741287983082754509038550065156),(232,3468267136524231065622),(233,945824577319936425974219505708),(236,1139528367697166352),(244,193520556761105),(246,11073388584),(255,77380661308224941153460276),(256,37780887443024900887068680),(257,26643054691),(261,11879686184),(262,163),(264,11879702568),(266,11879456808),(267,9445881507353623863456),(269,12415565864),(270,554659404659050865896937603208),(271,905324691983474728),(272,96218475716648),(273,11074052136),(274,127005338427432),(275,11611185204),(276,107764019208325),(277,11074052148),(278,127004801294376),(280,91820295004200),(281,262463237744544753136515039236),(283,9298113859840010592280),(284,51510160965148391766219091156899348486),(285,828759099465596967),(286,6789194543930004275240),(287,828759099600601128),(289,828752501658509364),(290,124257967702056),(291,8486331026406911295528),(292,905332389907210280),(293,3468379745757778223129),(294,77380661087536464448921640),(295,1040449724912705576),(297,123709353992278),(299,959367886706810932),(301,5608368711287790272536),(302,828759099466383400),(303,36573769570975876607320084),(304,1144041313375166610),(305,69827108970521),(307,1040449724912705663),(308,123703179010133),(309,102266259734690),(312,1144041313375166617),(318,1067454278367510568),(320,123159664861280),(321,963854438668599336),(322,1144041313375207625),(326,67707778903685719900102695),(327,7160005064641861142331840312918069),(329,106392851526348218563264584),(330,62871743399174749788635270),(331,110510717607976),(332,74357424376964631934189702),(333,127007888285736),(337,5192928282311992288926410334273576),(338,262474118076921284249331556358),(339,9445746379021354213416),(340,9445881510652964077758),(342,42540468488702562094579928584464629800),(343,4361245482858188488694122246635553),(344,9445746380120865841192),(345,1040455223410835663),(346,9408875429215654707353),(348,139103388934184),(349,84122438541352),(350,93695662009124756369096708),(351,12550823988),(352,12013690932),(353,572025880273715260),(354,9224480049370796089397),(360,1585320400315981849),(362,968358042658701432),(364,828748653367722117),(365,846777896962129972),(366,990887036314665105),(367,828760198978109492),(368,846774597487591476),(369,846777896022474804),(376,7010609525905182302248),(378,1013427578130604117),(381,127008023060646),(382,69827109330969),(383,8523364153085175996551),(384,1148557008637190332),(386,1261061227682373657),(387,138003609215111),(388,15436677241),(392,905324691178266664),(396,4021673968383801278492),(397,9408879927316784029736),(398,76170222801564070000402518),(403,851266649356673049),(404,16980090932),(408,15385147558010427047996),(410,139100905775156),(414,210015244501051),(418,77077322994643010936012920),(419,140200551743650),(423,544988887534706717),(425,1585320401323089999),(427,15938549880221713530900),(433,959379434061930649),(443,7047048082313535758356),(448,950348591616016516),(462,1112490274037334068),(469,1261048029516038151),(470,77078356088885530704027800),(472,42540468503563585849271541239979344028),(484,3210012724991264792601),(485,63473212966838806133918459002341507116),(486,117112150016204),(488,15436021833),(489,106389051217816168939388937),(493,9445881507353758081184),(502,15053020595190753755202),(506,60755311558116503454924933),(509,1108012517094375463),(511,1143980832315859029),(516,3210003713942310035476),(519,1052281677784264068520481103889),(529,436896997510029337),(532,9371959417022582866041),(536,77380550627775895078961308),(543,123709689569481),(545,1387177410411536413),(550,1148541614803345561),(568,130857387475110),(583,103915527094324),(585,138551887888505),(594,3468379739159299039239),(596,9408852909568586023069),(640,123709890871453),(643,1022420481855488052),(650,139103053717710),(654,1139527817807241268),(661,1540284404982276118),(672,77379554458553868021375096),(685,9371950409823395930318),(696,14631420108),(703,1139527816062410804),(716,905298849701363728),(727,3579060206902842753046),(728,9076811512392852275335),(734,1148555905367113890),(741,138554371571884),(750,882806693041438772),(757,8523364150336397279385),(759,9408902454112288735352),(763,633901470742785171235058294937),(782,12684861492),(787,11363757328498918924313),(792,1013427578130890780),(793,123153356152919),(798,9408978976266580131912),(801,1108003719927685270),(803,8523332621290378952839),(806,77682892826202086195781779),(812,1153061708313116862),(822,1787965337157812228),(823,4612100396326377136148),(825,6247192627680624563893411040509956),(828,15385147558008749203476),(829,18135842793220184280825864),(831,3547445),(832,1589824000614776857),(834,140204712886324),(837,1751958533056086060),(840,210015244632161),(845,3514649),(846,3547417),(848,3350811),(849,3514653),(850,3547421),(851,1139527817807241369),(852,52291945363579514813087760),(853,3547423),(864,114362699776135),(867,117655798030431),(872,1711498158918287452),(875,3137847),(877,3547447),(886,1878068121400131634),(893,1720545490481455126),(898,1585320401322614801),(899,3468379744108309430294),(901,3449175),(902,3514711),(904,1148541614937571481),(907,17046634583),(911,557139516457718216305497276469),(915,138553633415364),(916,37782953658532082641051652),(920,119860593524856),(927,3394592769462939885590),(928,109961632751644),(930,1139534415213011092),(931,69827377684533),(932,1261061224729354257),(936,1148540514956050552),(944,37783433251346255580471321),(957,1139537709519003701),(973,123709353959577),(991,122608030015634),(994,1153060606586691772),(996,1860038328989302806),(1001,623989487689469876100127727749),(1006,68725181423645),(1009,138552828133500),(1011,1265564827779670048),(1012,1112492474402897972),(1020,2213847997219260776468),(1032,193522570108945),(1048,4612068869479248314397),(1050,80273342496888),(1052,4685909893919564873760),(1054,15053020599039849799746),(1060,262474118261451777580300820486),(1068,1148557008704086178),(1086,37782953658532082238308398),(1091,2535541389237231488941044099448852),(1092,208924121587804),(1093,828754151395762311),(1095,1153060607593390281),(1101,15237582622516214161430),(1102,210015244755038),(1103,1540282755446382614),(1105,1153045214564884637),(1110,1540284404713701401),(1112,124258303909940),(1114,3383639),(1115,3383607),(1117,154485544861718),(1118,2287634973514098982932),(1120,139654017458353),(1121,3416445),(1126,1261055726567235604),(1128,1153061708313116883),(1130,1265563178176757782),(1131,232759024547822918320613670929),(1134,1540282755446104086),(1136,170430141284405),(1138,1531274456680013844),(1139,1148539965200285846),(1140,3383679),(1141,572025878327517244),(1142,1878069769794920477),(1143,188022327517254),(1144,8523538517),(1146,120960574529683),(1150,140204712886460),(1153,101715094208552),(1157,3137889),(1158,1139537163924217958),(1159,1148541614937571488),(1162,141295700902008),(1164,3416405),(1170,3514721),(1172,572025878461456409),(1174,101712878960664),(1181,9408852905719019782279),(1182,9408852909568518955161),(1193,262470492037476332793191841836),(1195,959370087072161844),(1196,7933005284632488460420),(1201,120960709206164),(1202,31133418946813199529541654),(1206,139102516387987),(1207,112713432350856),(1209,3416373),(1210,29319919505397767626555414),(1212,29319845709414273399390228),(1213,3514709),(1218,139651399532665),(1219,1153061706366836926),(1221,1013428127148482695),(1225,10330568534579856220180),(1227,115465033918152339079282710),(1232,3210012724991264759828),(1240,1130504672546816052),(1242,114362699776009),(1244,905324690440110225),(1255,959370085729984564),(1260,138553633374404),(1261,572025877857476637),(1265,169328817643556),(1267,69825498578969),(1270,170428463489062),(1274,572025878663102544),(1283,5172638438418754747518206948327572),(1284,1585320401322975264),(1285,309514329740872988338164072470),(1287,27808430166941764950343700),(1289,8486515701484524347494),(1296,1720545490481430553),(1307,9445881510652964200638),(1309,1720444882952634419),(1310,27808503967451399732797460),(1311,170432825442329),(1314,463918595878305799),(1315,15436021801),(1316,170427658059801),(1317,123709756711113),(1319,1153045214564843673),(1322,6973306156858378264601),(1324,170427859386390),(1325,117112082432093),(1329,1878069772278399068),(1330,10330721645971466559493),(1339,2068969201561778894193766430818310),(1343,572025879065436185),(1349,123158724870185),(1352,53332153114649),(1356,2150190459932442673652468245798932),(1357,103915527094429),(1358,77380661141591754940874897),(1359,8120885315),(1360,12544348966810663755796),(1361,1040455223679312073),(1362,1139528367697264668),(1363,114857435503222301995532348),(1364,3468402264857574031380),(1369,31133234447846165530722324),(1371,210015244755031),(1372,210015244755047),(1379,124830667713750492433276953),(1386,1108012517093875847),(1390,1013411081496985736),(1397,9076838540037796208775),(1398,1148541614467727510),(1399,14362534021),(1402,465523892125557326400481637227177852452868),(1403,923348437818286216),(1405,93701196901652660139024409),(1408,76170591758968490734878868),(1413,3394583749617892139028),(1415,138554371571901),(1418,77380661434341676591579256),(1427,10330505466592283009046),(1428,170428463464473),(1429,572013784035098656),(1436,69827377963111),(1437,1040453574143393993),(1441,1010265461440143035058579062816),(1446,1040449725718405270),(1452,12618969113984703545351),(1458,1040453574143418569),(1459,1040449725382860936),(1460,4612122919274396909628),(1468,1153045214430617760),(1470,12617964798072049639446),(1475,1139527817203261573),(1480,2150173130585465956269840052797468),(1486,140202431144134),(1487,7859141725703172726920),(1491,119859250946199),(1492,1585320401457348681),(1497,7637744766371566289032),(1498,15975623494759893843988),(1499,1540298698834763798),(1503,27808503967427209403219985),(1508,9445881510652964102334),(1511,60755865068526755334267016),(1514,8227639708527095914504),(1515,15839584420),(1521,140204712829085),(1523,3800466176181677588502),(1534,900799098364567561),(1535,16948995716527066676862577939511820292),(1540,169328817643540),(1541,123709353992340),(1547,12544222866020157857817),(1558,309514329408777521576945041428),(1564,1148544913740783817),(1568,983009018693486852242999001106),(1572,130857387614409),(1574,1013422629590696072),(1576,1878068121400131637),(1578,1148548762367180998),(1582,170432825565209),(1595,1108007568553951367),(1597,1860038328989499417),(1601,995408231081214088),(1602,1148557008704340130),(1603,10330613570575056158737),(1604,1139534415213011140),(1606,1585320401457192977),(1610,69827377963105),(1613,707149264137011320),(1615,252559716987521837668862312452),(1621,7896165820435117293640),(1625,15089733919008555704326),(1626,3468379745756368805908),(1627,188022998622293),(1631,123158725075040),(1633,170437120811061),(1642,76171071383316655280201876),(1653,119687567288493311217205314),(1654,126454038732824),(1661,1396163717401845785),(1662,1535832482132697113),(1666,1139534415213011077),(1672,1261021641035620360),(1680,109961364316184),(1681,1148541614803255449),(1682,1860038328989302809),(1683,207266464972825),(1687,12618969110132251762695),(1699,4612100396326377136153),(1703,1139532216055480440),(1707,262474118076930293647676858374),(1715,29319845686869884097708052),(1718,138554371514557),(1728,9445746397715535339721),(1731,15089819494548301324294),(1733,702645112807268373),(1734,9371648634557662142485),(1735,4612122915425703338009),(1737,1013431426018943096),(1738,1013429776952729720),(1739,10330613578271906013204),(1743,767600205018370130256056737845),(1744,309514329408786528776199782420),(1750,1148541615004549240),(1753,8264843975289668870229),(1755,1040471),(1756,990909029500035219),(1757,118211795427461),(1761,32039744336098754963087385),(1767,1585320401322582033),(1768,79172890533913),(1769,37782068178760806374227988),(1773,1062973771504853198),(1775,13422755881),(1778,139102583947384),(1781,7859245309593845407878),(1784,140204712648866),(1785,17114325164),(1786,9445881522749001294014),(1796,1013431426489106552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2595119 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21e18b81030cf5 0x6c44887dd0f61 0x2e005885b004e 0x22443c980b500b5) (w 0x2c013850d0036 0x224c2a7813e80b7 0x16e005802700b6 0x125402f83890171)) (q (w 0x1a4c4b9891902d2 0x1844085802d0d2a 0x151c00a86d4811f 0x23c1d5892918ba) (w 0x6c448810b110a 0x212c3c9885b004e 0x5602d88930002 0x31c0b080090091))) (q (q (w 0x365423280591b26 0x19c06d86a91766 0x1dcc05588bb02de 0x82c0a38b0b03be) (w 0xa8c19b83470692 0x198c15b866f0616 0x42c00a86090a9e 0x1e4c000805b10b6)) (q (w 0x2c0fb801b1122 0x266ef820d004e 0x87c2c482290b95 0x56106826a8017) (w 0x123a024c20d0b79 0x83454d4059841a 0x23e1068a9c80b7 0x216204dc20d0701)))) (q (q (q (w 0x8346f840a3841a 0x2e61068c84814b 0x1c7a061c20d1bd5 0x83402640c7841a) (w 0x35e1068958809b 0x6e2064c20d0191 0x8341564119841a 0x4de106824c8247)) (q (w 0x2ca0a2c20d03fd 0x153c57d40b3841a 0x1d3c4498aa70c12 0x1d8436a867f0c22) (w 0x418b88ed02a2 0x9c00d88910f26 0x121c130414d856e 0x224c53f887f1676))) (q (q (w 0x1ec40fb85410cc6 0x1e4c00c885b029a 0x546013801b1122 0x224c0a885291251) (w 0x1ec40fb85410cc6 0x6c4488793029a 0x9e013801910b6 0x220a6c7dd10b5)) (q (w 0x182c05f4009804e 0x1c64068887e804f 0x14ec32185650c16 0x3f40be889305aa) (w 0x145406182af08fe 0x442d807b00f2 0x24481884b08aa 0x9cc01081d280f7))))) (q (q (q (q (w 0x8615b82cf035e 0xc340e985370795 0x17a423b80210626 0x1a9448c88e90922) (w 0x1c8c38d87190cfe 0x25e42b48389070e 0x40ee810f08aa 0x21d43d88833110a)) (q (w 0x58c1e840219096 0x1ec24680211126 0x866ef884b10ea 0xb5203dc11b0575) (w 0x11fc14c81750fa6 0x2c450340c38c12 0x7740c140b185aa 0x212c22a889101a3))) (q (q (w 0x221a0a8c7b110ea 0x2c0463b80f30a52 0xc5c00081750186 0x77423f86091122) (w 0x30e3d888750012 0x11fc0618dbb0161 0x212c43a84550012 0x22440a681511126)) (q (w 0x21fa010c7b10042 0x1c64474824f00fa 0x2429d80010aca 0x62c01b82d480fb) (w 0x7e410a89b901b6 0x25c22584590ee6 0xe44641888e806f 0xc6c0b080fd0ae2)))) (q (q (q (w 0xdc03e8893122a 0x1ec4481809703ba 0x1894004802110ea 0xc2c00782ca80fb) (w 0x77415b82350326 0x443f80bb1126 0x1f4015810f091a 0x3e3d888750042)) (q (w 0xae004802104ce 0x17ac20a84130bdd 0x28c5ce87310f8a 0xac449891502f6) (w 0x84312800f0776 0x121c473400f8012 0x91c11182d50332 0xae04b83cf01c6))) (q (q (w 0x25bc3918bb500c5 0xac29487510aca 0xdc04b8001056e 0x7442d810f0012) (w 0xdc0ee80d11126 0x168418b80091206 0x224a015c7b110fe 0x240c18d803701a2)) (q (w 0x9c400440378012 0x2e740cb873080c7 0xdc031c06302f6 0x3c448802b0776) (w 0x3e43a87b10042 0x184431680410e85 0x443f82b51126 0x8600480b71122)))))) (q (q (q (q (q (w 0x36ec60580df0339 0x110c604885b01e6 0x1d3c33f83170012 0x5c44986110c5a) (w 0x2dc44883170042 0x1ec400780090002 0x5e33183da8003 0x224400b89db1125)) (q (w 0x216c00480b703fa 0x1ec400780010032 0x27c04e82328003 0x5e14e823c801f) (w 0x6240c281170575 0xb5415d82d88043 0x594496802102b2 0x6004800103de))) (q (q (w 0x2004c87f0b42 0xeec031402b9bbe 0x600080090056 0x153405a85090ae1) (w 0xae243809a8013 0x224c0008db710d1 0x106101805e806f 0x4448801d1bc9)) (q (w 0x18e312801e80bf 0x21a426c8a5511f9 0x46f28be30f62 0x282203ec01b10ea) (w 0xe9c0f3807d0d02 0x6c43f87b110ea 0x22443bd8de517c6 0x4425803710d2)))) (q (q (q (w 0x175c02d407d8f26 0x7dc091809d8cb2 0x6c204fc6070cc6 0xfb4659857d008a) (w 0x20cc2af85af0812 0x21a40a7884b110a 0x17ec02140a38002 0x198c5e48a370cae)) (q (w 0x8bc19b80a310ea 0x21fc30382e919f6 0x4434814f056e 0x150c5c840438a52) (w 0x33aa051c8851066 0x3dc051855f1882 0x25cc34d8c090c4e 0x20cc02186d50db2))) (q (q (w 0xadc246884b110a 0x10e0008869029e 0x2ac3b98bfd1a21 0x1b6407981bf0d36) (w 0x37cc67d89a10656 0x1ec404f81f7066e 0x13ac27b85ab10ea 0x21fc42585290086)) (q (w 0x4434814f09b2 0x1dcc10980468087 0x321c4f1822d15aa 0x23d434986c90332) (w 0x1ec42be829b158e 0xdc303884b09de 0x21a43c9814f09b2 0xe6466a40478002))))) (q (q (q (q (w 0x1ec42c2858303ee 0x278c31380f30426 0x15f456386c91812 0x4434804710ea) (w 0x136401b86070c4a 0x212c2d58793056e 0x1f401b804300fa 0x21d2021c79310fe)) (q (w 0x14d429487b1027e 0xc5c000803710d2 0x2bd2023c07d0086 0x25cc34d870d0046) (w 0x355a051c6d50db2 0xcfc0f084a500ea 0x13ac05182e919f6 0xc3c0a782b708aa))) (q (q (w 0xcfc3454075862a 0x13e4051871319f6 0x228a051c14f056e 0x198c05184031b5a) (w 0x1ec4023807510ea 0x10c18b830f062a 0xdc43488851066 0x1f43c980011096)) (q (w 0x3cc0a14043891a 0xa2415480411812 0x19fc3768cfb066e 0x129c38787090db6) (w 0x221415b814f0e0e 0x198c43f800110d2 0x12fc26088750f62 0x10c26e84e30c26)))) (q (q (q (w 0x10601b807d0f26 0x5240ef88d502d5 0x15cc3b98bfd0a52 0x1ec433181f7034a) (w 0x42c23a84f510ea 0x21a4020885b0296 0x1f431287930002 0x362020c4d9006e)) (q (w 0x75c19b8575146e 0x8043fc89a117fa 0x21a40a782b70206 0x228c3d840438002) (w 0x3cc60540438086 0x1d600086c6808f 0x21d403a81e11415 0x1e4c0a7804100fa))) (q (q (w 0xf22051c00110d2 0x14345e487b1066e 0x2c600088691c12 0x19e40168709176d) (w 0x14a46d68047029e 0x28c33180b10086 0x10443f807d006e 0xb600088690f26)) (q (w 0x1f40168d4710b5 0x21a2016c7930082 0xb12021c0010c66 0x36416e86210902) (w 0x37cc45e81df0ee6 0x53c303809f066e 0x1434254800110d2 0x1a4c4b981c8808f))))))) (q (q (q (q (q (q (w 0x221402389930d2a 0x3442023c00110d2 0x1b643b98bfd0d36 0xcdc6f98cfb0156) (w 0x3cc0df84170552 0x14340fb84a9008e 0xdc29480430cc6 0x21a43c9814f1096)) (q (w 0x1ec4187830b0002 0x55a021c07d062e 0x31ec692804b0392 0x1c6434e867f116a) (w 0x12e187814f0e46 0x2f5423d83a500d5 0x2ff40ef88d7094a 0x212c44288330ee6))) (q (q (w 0x100c0008869029e 0x854053409f9b5a 0x23c018811f0196 0x1e4c2a58dad013e) (w 0xc60fb80370cc6 0x37cc0558dd103a1 0x63420b82a9066e 0x12a407981bb037e)) (q (w 0x14340fb8031008e 0x12c5d488750cc6 0xdc44288330086 0xadc020887f1096) (w 0x44348793029e 0xc5c3d8830f0616 0x283a016c07d005a 0x11d46e18aa9038a)))) (q (q (q (w 0x53c016885b0216 0x443488851066 0x212c2cf80410f26 0x363c00f885a805b) (w 0x7e00088691122 0x1ec4154831706ed 0xd144518d8101e6 0x1dec448802d0f26)) (q (w 0xdc331800110d2 0x7dc48780368063 0x1dec44888310f62 0xc442d8475056e) (w 0x2f22020c00110d2 0x1364280849119fa 0x11d441887b10082 0x2244018885b0216))) (q (q (w 0xadc00088690ef6 0xc601b86630f26 0x7dc3d889b5010d 0x53c10b838f03ae) (w 0x106331800110d2 0x77c3b9859900a1 0x20c465a87b103ae 0x216c08584750496)) (q (w 0x152c6d6843f0082 0x7c43a80310a52 0xb401b8793056e 0x21a443f877b1122) (w 0x85411f401f8002 0xb4031805e8063 0x150c0e2806a8083 0x19fc01186728087))))) (q (q (q (q (w 0x70438780e10d3a 0x2a640218cb5113e 0x53c44288331b86 0xadc23a8a450216) (w 0x13c4270800110d2 0x7c02f804110b6 0x216a00fc793005a 0x53c00f80410e7e)) (q (w 0x7e00088690f26 0xb2423e8a770f91 0x237425385d30596 0x1c6433f88b51136) (w 0x25d42b383a90e46 0x20cc449859f0a66 0x212c22a800110d2 0x1b6c6cf8d4e805b))) (q (q (w 0x21fc39180b90c0e 0x198429a8be70ace 0x21a44488de5005a 0xb642584550002) (w 0x265c164847d0471 0x22d447488dd094e 0x1c8c38c86db0cfe 0x14cc4ba85670752)) (q (w 0x21a444288331126 0x10642584550002 0x353c021c0a51be9 0x259443f80b90c0e) (w 0xb4020866100ea 0x443488911bca 0x7743d8402d9096 0x2f8c38b404197c6)))) (q (q (q (w 0x21a401681dd0f62 0x7400088911bca 0xb600088911bca 0xbb43b9822f0061) (w 0x1d6c14786db1022 0x27d444e834309d6 0x11545b488851066 0x21a415b85331096)) (q (w 0x84402d40318002 0x22744858c8c808f 0x7c01880910ee6 0x443485331096) (w 0x22d45db862c8063 0x2ea438d87191186 0x8b432681988097 0x11cc2be859718aa))) (q (q (w 0x25d445a83a3094e 0x115464681e30e32 0x89411f40518c0e 0x17e10a82f100b6) (w 0x1441b7804706d5 0x49c0c0805f0ee6 0x12c27787b103de 0x11e00f800110d2)) (q (w 0x4dc05580510ee5 0x37cc02d820b037e 0x60457780470692 0x1ec40f7812709b2) (w 0x4434804b09de 0x8c42c14047803e 0x17a40e3857d0362 0x1c6446188b5094e)))))) (q (q (q (q (q (w 0x2443b98c8d0e36 0x49c0f78047006a 0x12c26c84ef0f62 0x21a4425801f011a) (w 0xc601888930002 0xc442d84e70095 0x240c016884b00ea 0xc60008869003e)) (q (w 0x5e431783530e51 0x22d446183310e32 0x32dc55481110e12 0x4434853509ce) (w 0xd61e7801d10b6 0xd46ef802d0062 0x554434402d805a 0x872016c02d0002))) (q (q (w 0x545d3829f07f2 0xbc405581810606 0xc60f78091042a 0xcdc17682a503a9) (w 0x181c36d86ab1bea 0x15941d4887f0e46 0x10429a897512ca 0x1154448888502aa)) (q (w 0x23f426c884b0b56 0x1ec4189830d10d2 0x245458a82b717c6 0x3794016830b0c82) (w 0xd601b88910002 0x254c35580bd039d 0x78c0f485af0e46 0x6fc0c680310ee6)))) (q (q (q (w 0x13ac42d81270376 0x20cc26c84e709ba 0x7bc2ae884b110a 0xfec17640418a6a) (w 0x21f4023c33f0afa 0xe8c1d286070c52 0x129c255887f0bd2 0x230c45a810d0a56)) (q (w 0x1c8c38d87190db6 0xadc0aa80411752 0xdc425830b1066 0xc5c3d88315061e) (w 0x7c481802d006a 0x16ac00088690a6a 0x7600e80359096 0x10600088911bca))) (q (q (w 0x1dcc36d8cc305e1 0xc2c65b81c30e1e 0x216c273800110d2 0xd44818097173e) (w 0xb418b87b103de 0x1c1a01ac041003e 0x11d42738aa901fe 0xadc0aa801d10b6)) (q (w 0xb40008869110a 0x7601a804100ea 0xe2016c11b0255 0x230c2b98b790ab6) (w 0x1d6c3aa84d90cfe 0x224c55b88eb07a2 0x7f415b800110d2 0x7443a801b1122))))) (q (q (q (q (w 0x222c11e4035803e 0xe608d802d0576 0x183c3298607017d 0x8ec17640418c5a) (w 0x9fc020874f0db6 0xcdc6f9820b054e 0x1364704843b130e 0xadc2948711149e)) (q (w 0xd443481551206 0x7c425800101ca 0x21d400d8891062e 0x17fc6ed404b803a) (w 0x9fc6f940518932 0x7f415882a70072 0x104420a80508073 0x15cc2268b791b5a))) (q (q (w 0x7443a81fd0af2 0x17042074051803e 0x1d3c3a586ab0322 0xe424e83850082) (w 0xcdc6f9826d0416 0x36544c388d10ee6 0x1544037844b0876 0x136427e8e090a12)) (q (w 0x39401a804b00a2 0x240c44288331096 0x6c448831703fa 0x7c00e815510ea) (w 0x85a01ac00110d2 0x1e6c01a40398cc6 0xd600e8875003e 0x21d400d89db1121)))) (q (q (q (w 0x181c0234041803a 0xbc1d1887f10fa 0x1d3431788ef1566 0x1bf44bd86db116a) (w 0x23941ab86130c2a 0xc5c15b8833030e 0x55427a810f08ea 0x4ea017c00110d2)) (q (w 0x224c017884b012e 0x1ec401a885b0082 0x7c0fe89030002 0x7443a801b1122) (w 0x21d4481804c805f 0x4641058df2806b 0x15c0728041826e 0xf94460823e808f))) (q (q (w 0x12b42c7887f08e2 0x1b6c628870b05da 0x15143ad87550eae 0x224c3088ab70686) (w 0x11d400d8891056e 0x326c4458bcf02aa 0x216c02380970316 0xbc01a890310d2)) (q (w 0x7443a81fd0002 0x198c0204035803e 0x7443a802f006a 0x2a017c01f1206) (w 0x2e1cb8223189a 0xba01ac4651a45 0x142401a40418b56 0x106020884a806b)))))))) (q (q (q (q (q (q (q (w 0x105c0df834b0139 0x140433184a908d6 0x36b449e80d8808f 0xd60fe803500de) (w 0x6ba025c01b1121 0x63c35182e9001e 0x1b243678339116e 0x43c27a8443035a)) (q (w 0x85c18b885b08ea 0x7f400d86631122 0x221441982b702aa 0xbc00f800110d2) (w 0xdc020801d10ea 0x63d8877303b6 0xa5406a805d07bd 0x1bc21884210832))) (q (q (w 0x119c01a86631a46 0x7ec31e81fb0126 0x7443a801f0002 0x601b8041079e) (w 0x85c38885f70a01 0x348a007c1f10cc6 0x3c6d684610a22 0x7c401b83cf0c7a)) (q (w 0x7c00e88750002 0x82c2e540018082 0x2007c25d0b06 0xbf4000401d8b4e) (w 0xbe1318000803f 0x1ea201ac90d1101 0x217201bc7b30076 0x6c43540418036)))) (q (q (q (w 0x1461e78d20809b 0x15e441803310c5 0x16e44a803310d5 0x176430803310f1) (w 0x14d40f083d302e1 0x218202fc149115a 0x104429404d809a 0x18e00d88788083)) (q (w 0x1ae02d804d0066 0x1be14d8db90331 0x158c07984d912c5 0x4f429481e102da) (w 0xcc4278b4d16ca 0x1cf434e801d0002 0x217a03ac73b124a 0x1cf434e8075060a))) (q (q (w 0xbc02b80330c1a 0xbc02d80630002 0x132031c0010066 0x145200fc063003e) (w 0x181c33080b90086 0x7c000886d0026 0x7e031886310d6 0x34bc0278b7d0335)) (q (w 0x3dc52c8289193e 0x97c0a78cfb020e 0x22d439e86db024a 0x400f860d0e66) (w 0x10e17e8842803f 0x7c026c5a90001 0x21040b3883e803f 0x1d600d884280c7))))) (q (q (q (q (w 0x7c03ec59d0001 0x21e400c885e803f 0x213a043c033109e 0x1ea2046c8410066) (w 0x5c2047c7b50066 0x2ca453280af0396 0x1a740f081471492 0xadc306873d0db6)) (q (w 0x217a048c0050002 0x1f404840938026 0x24c129831c8123 0x740468625010e) (w 0x2d9a043c00100ba 0x77c21f8775012a 0x4c17a80af1546 0x51c043848d0216))) (q (q (w 0x234048805d003e 0x15a00fc001003a 0x4017801f00fa 0x13c5be8170803f) (w 0x97a017c1491a5e 0x16740008a9f17fe 0x2924011833f005e 0x1b6c0a482b719f6)) (q (w 0x1a7439988b50cfe 0x7c000860d0e7a 0xa1200fc0010b52 0x2d9c14b84870566) (w 0x40198aa3087e 0x7c3c4801d0f0a 0x8e00f800119da 0x8bc34886d713d9)))) (q (q (q (w 0xd0c62482fb0b9a 0x8c3c5801d0f0a 0x43c480330f2e 0x7c0008ced003e) (w 0x1b0403780c68047 0x292c4ec843f0a12 0xc01d857d0726 0x1e1400080230946)) (q (w 0x2001c01d003e 0x7c3c5800319da 0x1bc04186468007 0x16fc20f80650eee) (w 0xe4c2c089d90e4e 0x183439a88c30afa 0x1e1431280010006 0x1e5a017c01d003e))) (q (q (w 0xbc0098787019e 0xc00f878f000a 0x400f8ced0002 0xc0b3825a8007) (w 0xe000801f0046 0xa1413084870365 0x16a4001401f8c16 0x152400440038002)) (q (w 0x412004c29b033a 0x169c140884101a6 0x662011c0030002 0x5640ad82bb05b2) (w 0x276c3a080218042 0x1d424981fd01d6 0x26144218009107e 0x169c0118033049e)))))) (q (q (q (q (q (w 0x4c2004c0030002 0x2dc0fe80eb0016 0x218c18480971316 0xc000800910de) (w 0xc07580208013 0x866db80088017 0xc0c2807b0311 0x8b403085968047)) (q (w 0x13e0fe8002805f 0xbc04086070079 0xbe0168177045a 0x181c2a880e9149d) (w 0x126c27e8571130a 0x302c56e82bb0906 0x3ac01180e5005e 0x128c0698021009e))) (q (q (w 0x2400180a104d2 0x102010c57d0002 0x84009885f0e8e 0x2400180a104d2) (w 0xe418440218002 0xd40fe87471106 0x128c05080211426 0x8600180010012)) (q (w 0xbfc12483950109 0x34c00140238776 0x26c0748aea805f 0x2e1c2fa85ff079a) (w 0xdc1b186a712da 0xde001800110d6 0x34c000801d0119 0x7442640398006)))) (q (q (q (w 0xf600080390076 0xc0b28b590225 0xa439988b50db6 0x19fc15b82cb0592) (w 0x14d4000860d0e7a 0xa6010800101f6 0x554470884914b1 0x4306873d0db6)) (q (w 0x1b6c15b853516b2 0x183439988b50e7a 0xc3c18a80010042 0x162c24680390052) (w 0x169c4234029807a 0xc06980010052 0x8201ccdb70053 0xf6000858b192a))) (q (q (w 0x7bc00540418052 0x3234018876e809f 0xcbc0df81bb0a76 0x1574420886b0a32) (w 0xe4014858b0042 0x1cec49280eb0082 0x7bc09380010c1a 0xc0f7800b0006)) (q (w 0xda005c0010e82 0xe4001800b0046 0x74420400b8082 0x296c14940238072) (w 0x183439d8925003a 0x1e401681a30002 0x162c010802308fe 0x34c00580030052))))) (q (q (q (q (w 0x93c029400b8006 0x217c65b886c803b 0x183439988b50026 0x2c2c580210002) (w 0x18a014c03d0047 0x400580290b4e 0xc66db8022805b 0x664109822d0101)) (q (w 0xfd40798117059a 0x19fc07582b70302 0xc04b860d0e7a 0x76201bc02d0002) (w 0xb3438282130622 0x3ac15b810f09d2 0x1cec492873d0cfe 0x8400080030c1a))) (q (q (w 0xa43f1802d0b16 0xb6005803110a2 0x7bc01b813d0df5 0xa43f1802d154a) (w 0x1ccc36d88e90046 0x84001860d0e7a 0x74000800b0b16 0x42c580210006)) (q (w 0x34c00083090017 0xffc140401d8006 0x7403b885f0852 0x36dc00180010016) (w 0x41406782808043 0x21944288003000a 0x7403b802110da 0x572010c0010016)))) (q (q (q (w 0x7401087e30016 0x1674004401d8002 0x862ce88828013 0xe00e804f0005) (w 0x1eb4017834f10a9 0x4005853b00fa 0x2c00083090006 0x74019800b0042)) (q (w 0x2400040038002 0x134001801d0946 0x1e52001c00d0003 0x2602d800305fa) (w 0x167401a80ed0925 0x2425181ed0017 0x124a004c5a90002 0x2443b886b0032))) (q (q (w 0x24251800a8013 0x262d4800103da 0x3c4ab8ad50331 0xa6c122841b161e) (w 0x7b4305857d17ae 0xf8a005c0010436 0xe4c04483bd0106 0x1e2469080198002)) (q (w 0x7600180090076 0x6401d80430119 0x32430583088043 0x1d142858121016a) (w 0x400c80210aba 0x5200ec01d0012 0x2b5404040218422 0x169c00e4023845a))))))) (q (q (q (q (q (q (w 0xa62ce8caa803b 0x2401d801d03da 0x180c17040098002 0x409983350a3a) (w 0x16a42d38008803b 0x1e4a016c8910013 0xc6004802f8006 0x21fc1808b2b1125)) (q (w 0xca400c884b08aa 0x79c41a80230002 0x1fa417187b1026a 0x86c4e7857f0a0e) (w 0x7b401680090652 0x16c2011c0010062 0x48441a8399004e 0x21d43a28d051912))) (q (q (w 0x2400c884b0046 0x8e000802d08fe 0x24013c06d1bbd 0x224a011c0010046) (w 0x1c8c34285670a66 0x365c6b3869d09b2 0x3cc22a814f03ce 0x86c00e82e30f62)) (q (w 0xca4036884b03da 0x108c000801b10ea 0x212c434801b10ea 0xc3c9889100da) (w 0x2600080230012 0x7600082830f11 0x372011c5070b05 0x35b42c2402d8002)))) (q (q (q (w 0x7b4004862517ae 0x3b467640318002 0x14400081ed0f0a 0x1e4c2d480030f26) (w 0x6402140338006 0x40f6859d1956 0x23400c8028806b 0x6600081ed006a)) (q (w 0xa6160812105bd 0x6201ac21b04ad 0xd200cc0330b4e 0x7ac46640358002) (w 0xc442ee875f01e6 0xd410d87a50726 0x1a01bc00103da 0x66c44480f51a5e))) (q (q (w 0x13bc1688d970202 0x1b6c002862503ce 0x1cd4461873d0d3a 0x1cec4928733116a) (w 0x1e000814f0c1a 0x183439e869d006d 0x17c2468009000e 0x1ccc45a873d0d3a)) (q (w 0x64306873b124a 0x3b405440078066 0x1c65f800103da 0x2c59c8844800f) (w 0x243128841011a 0x36dc005c5a7005a 0x195410880168033 0x26c41ce80590692))))) (q (q (q (q (w 0x66c079806705c6 0x1e943b581e5119a 0x198c10d8035028a 0x169c000814f109e) (w 0x183439e869d0032 0xcc003802d0016 0xa2003c00103da 0x2b54007400b8002)) (q (w 0x9140cf841b0fd2 0x18942be8bd70062 0x7b410d800b0012 0x1b442580bf0002) (w 0x16a4003c001000e 0x1e0008007004e 0x260cc808b048d 0x65c1dd8b9d0e61))) (q (q (w 0x2e2d0887f02f6 0x3e000800d0f2d 0x1c0db823713e9 0x7b4188875d08b2) (w 0x88404040178002 0x22c414b8199002a 0x141c16082bf0572 0x7b400b832905b6)) (q (w 0x3c0788d210002 0x400380030026 0x343c9400f8b52 0x8a006c001001e) (w 0x7b412e827b04fa 0xbf442f400f8002 0x5600680070026 0x30200bc2fd0019)))) (q (q (q (w 0x86c171850701e6 0x1ed200cc00103da 0x22540128019064e 0x1cd448c8017111a) (w 0x1c00980150c1a 0x225200cc005001a 0x6400b888d022a 0x230c48c873d0d3a)) (q (w 0x183439d89250e6a 0x1c0068013002a 0x51c0f080ae8033 0xca410d82e301e6) (w 0x1ca011c00103da 0x640118017111a 0x1cf439d869d124a 0x3400280150c1a))) (q (q (w 0x8200ac0070026 0x20c15f825d001e 0x7b430e812f05b6 0x1a2007c0010436) (w 0x448c88c30da2 0xca43178890802f 0x162428385bf0616 0x230c60b8385048a)) (q (w 0x1dcc6e7871b1232 0x86c3d8831109d2 0x7b4003885b001e 0xac30240198002) (w 0x32010c0011162 0x288200cc0150032 0x5b40968693116e 0x8e0a381e10a76)))))) (q (q (q (q (q (w 0x96442800710b6 0x28ec350819503a1 0x4b441c883d067a 0x7841a189e70a76) (w 0x1401280f9028e 0x64442800710b6 0x960d18015001a 0x224443483350325)) (q (w 0x1c42d855d02ce 0x400a80251126 0x113c43e8a62804f 0xce434a85e908ee) (w 0x5b46d08c2d067e 0x7840a384e71616 0xae0f080548053 0xb62c281530b05))) (q (q (w 0xc60f0869b0251 0x216c17086010059 0x502016c001000e 0x27641c281b50b86) (w 0x5c43b9806715ee 0x2d0c391869d0e92 0x35c0228d870cda 0x51c27386250332)) (q (w 0xa407c810903c2 0x221401886d90056 0xaf2019c00710b6 0x18b414385c30632) (w 0x8430780490c52 0x51c01980110582 0x230c014810909ce 0x221401886d90056)))) (q (q (q (w 0x4304800710b6 0x4454888688023 0x8ac2d0887f0afa 0x3cc015802d044e) (w 0x2214002861d0052 0x224c0d1800d0032 0x216c01384e7004a 0x460008007002a)) (q (w 0x2244194819310d1 0x8c014889302ce 0x2214003885b0aba 0x446c580050002) (w 0x59400c800710b6 0x224a008c015001a 0x34194819313ce 0x4442584550aba))) (q (q (w 0x216c0b388691122 0x660008015000e 0x187417180f30051 0xa2011c0010436) (w 0x5940f680231b16 0x8e000800710b6 0x51c0f087e7164d 0x1c42d84e70046)) (q (w 0x5400880191096 0x1872002c005001a 0x416d400d8002 0x5600082e08023) (w 0xb0200cc00105c5 0x411340238002 0x9e0008328804b 0x22c2014c0010a0d))))) (q (q (q (q (w 0x44d8402b8002 0xc6000811c805b 0x86a019c00103d9 0x412140358002) (w 0x6000803e806f 0x3ac01b898b0011 0x23c443040098066 0xe60d3885a806f)) (q (w 0x1844161830b002d 0x14001878a802f 0x3c01581388077 0x405f402b800e) (w 0x8c0158843007b 0xd401480190022 0x140038033004e 0xa32008c03b02ca))) (q (q (w 0x349c3064027845e 0x21dc00880270076 0x2a2c0028875000a 0x4600288770022) (w 0x1cd40078db3002d 0x1400388530c1a 0x1443a80330022 0x459c886e8057)) (q (w 0x140158011000e 0x28fa008c00510ea 0x183439e86db004e 0x32fc002803b0022) (w 0xdc0028875000a 0x46002800710a6 0x16fc18580290b05 0x2202013c6290c5a)))) (q (q (q (w 0x6e008859d0036 0x1eb439a84f5002d 0x167442a800f0c1a 0x5e01980070036) (w 0x4443f8ab90095 0x230c013401b802e 0x1ec427a801b0eaa 0x12c3088035001e)) (q (w 0xcc003801710b6 0x1fc18480178022 0x7c0004017802e 0x443208007002e) (w 0x212a00bc5a90003 0x1684000401b803e 0xa400d887e8053 0x16ac00b80110c82))) (q (q (w 0x1c04c40018002 0x1f8a008c0010022 0x13d45df40179bca 0x3c1888631018a) (w 0x6e0198007006a 0x4400380010071 0x46049885a8003 0x2343cb801f0011)) (q (w 0x7e00e80070026 0x22014c05d10e9 0x212c44987930166 0x14014801d003e) (w 0x2a842f480268013 0x3c6c6808f09ea 0x2464461806b006a 0x4c046860d0e6a))))))))) (q (q (q (q (w 0xcc0008005000e 0x17fc010401d82ca 0x24ec57680cd0bf6 0x66200fc54f0c12) (w 0x57c016830701ce 0x198c01a800f0762 0x18242a783ad003e 0x7442588930166)) (q (w 0xa400380110066 0x40048165000a 0x21a4009886c8013 0x2600080070012) (w 0x3e009826910f1 0x212c017814f0035 0x59c251800f10ea 0x400880050012))) (q (q (w 0x1c01e4009800e 0x16a4004c009079e 0x224c005884a801f 0x16ac0048001001e) (w 0x4c3cb400b8012 0x4c214400f8f26 0x4001800e8037 0x4c43a4003800e)) (q (w 0x2ac023400f90f2 0x194c6f985d50342 0x642fe80230cae 0x340fb8663002a) (w 0x195c2eb80488027 0x2200acdf30cb2 0x14007801b148e 0x6600380010016)))) (q (q (q (w 0x15f461c85010ae5 0x28f200ec1f70cc6 0x4c2b980f309b2 0x21a40fb801d1096) (w 0x181c3318015004a 0x18c46c58dd28027 0x21a423a801702ca 0xc407787be802b)) (q (w 0x31405681bf037a 0x1444387869d00e2 0x4c2948dad113e 0x15f4303800d03ee) (w 0x53c00a88930032 0x3c005801b10d2 0x440018009000a 0x70002))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h15 h27 h28 h44 h52 h56 h58 h59 h64 h91 h96 h108 h114 h120 h122 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2595119 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4036,(R u1 Z3 1),(R u1 Z3 1)⟩,Z830,(R u101 (R Z1904 u69 69) 101),(R u121 Z2943 121)⟩,⟨⟨Z176,Z4152,Z176,Z176⟩,(R u85 Z1109 85),(R u121 Z2096 121),Z3341⟩,⟨Z470,(R u85 Z1481 85),Z2359,Z3710⟩,⟨Z612,(R u101 (R u65 Z1703 65) 101),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3926⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4083,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u114 Z924 114),(R u101 Z1940 101),(R u121 Z3143 121)⟩,⟨Z262,(R u85 Z1170 85),(R (R Z2169 u108 108) u122 122),Z3449⟩,⟨Z495,Z1532,Z2378,Z3763⟩,⟨(R (R Z670 u69 69) u79 79),Z1760,(R u56 (R u52 Z2654 52) 56),Z3947⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4104,(R u65 Z71 65),(R u65 Z71 65)⟩,Z981,(R u101 Z1996 101),Z3211⟩,⟨Z332,(R u121 Z1271 121),(R u37 Z2281 37),Z3519⟩,⟨(R u27 Z515 27),(R u27 Z1571 27),(R u15 Z2398 15),Z3868⟩,⟨(R u15 Z727 15),Z1808,(R u56 Z2767 56),Z3991⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4124,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1060 85),Z2048,(R u96 Z3294 96)⟩,⟨Z429,(R Z1339 u122 122),Z2335,Z3613⟩,⟨(R (R Z563 u79 79) u91 91),(R u96 Z1650 96),(R (R Z2456 u44 44) u64 64),Z3899⟩,⟨(R u15 Z784 15),(R Z1867 u116 116),(R Z2856 u120 120),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4040,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z849 1) 21),(R u37 Z1908 37),(R u121 Z3037 121)⟩,⟨⟨Z180,Z4158,Z180,Z180⟩,(R u21 Z1140 21),(R u121 Z2109 121),Z3395⟩,⟨Z474,Z1496,Z2366,Z3718⟩,⟨(R Z616 u108 108),Z1727,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3930⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4089,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u114 Z928 114),(R u37 Z1959 37),(R (R Z3179 u58 58) u64 64)⟩,⟨Z285,(R u96 Z1213 96),(R (R Z2194 u44 44) u59 59),Z3465⟩,⟨Z499,(R u96 Z1539 96),Z2382,Z3830⟩,⟨Z693,Z1774,(R u56 (R u52 Z2665 52) 56),Z3951⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4109,(R u1 Z91 1),(R u1 Z91 1)⟩,Z989,(R u101 Z2000 101),(R (R Z3234 u59 59) u64 64)⟩,⟨Z353,(R (R Z1310 u28 28) u58 58),(R u101 Z2304 101),Z3563⟩,⟨(R u15 Z519 15),(R u96 Z1588 96),Z2409,Z3876⟩,⟨(R u15 Z740 15),Z1814,(R u114 Z2798 114),Z3995⟩⟩,⟨⟨⟨Z149,(R Z4130 u124 124),Z149,Z149⟩,(R u85 Z1068 85),(R Z2058 u120 120),Z3317⟩,⟨(R u65 Z443 65),(R (R (R u27 Z1365 27) u28 28) u59 59),Z2342,Z3651⟩,⟨(R Z586 u28 28),(R u96 Z1654 96),(R (R Z2461 u44 44) u64 64),Z3905⟩,⟨Z792,(R u37 Z1873 37),(R u57 Z2924 57),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4045,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R u65 Z875 65) 85),(R u101 Z1932 101),(R u57 Z3106 57)⟩,⟨⟨Z184,(R Z4165 u124 124),Z184,Z184⟩,(R u85 Z1156 85),(R (R Z2140 u44 44) u58 58),Z3417⟩,⟨Z479,Z1510,Z2370,Z3735⟩,⟨(R u15 Z621 15),(R u114 Z1750 114),(R Z2641 u116 116),Z3935⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4094,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u27 Z941 27),(R u37 Z1970 37),Z3198⟩,⟨(R Z294 u69 69),(R u96 Z1225 96),(R Z2217 u108 108),Z3495⟩,⟨Z503,Z1543,Z2387,Z3854⟩,⟨Z698,Z1788,(R u37 (R u21 Z2716 21) 37),(R Z3958 u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4114,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1021,Z2022,Z3245⟩,⟨Z379,(R (R Z1314 u28 28) u58 58),(R u101 Z2317 101),Z3570⟩,⟨(R u27 Z528 27),(R u96 Z1638 96),Z2416,Z3880⟩,⟨(R u15 Z747 15),Z1822,(R u56 Z2814 56),Z4000⟩⟩,⟨⟨⟨Z158,Z4135,Z158,Z158⟩,(R u21 Z1081 21),(R Z2063 u120 120),Z3323⟩,⟨Z455,(R u96 Z1432 96),Z2346,Z3665⟩,⟨(R (R Z590 u28 28) u44 44),(R u96 Z1658 96),(R Z2483 u108 108),Z3909⟩,⟨Z816,(R u101 Z1890 101),(R u121 Z2935 121),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4079,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z906 u50 50),(R u101 Z1936 101),(R u57 Z3118 57)⟩,⟨Z188,(R u85 Z1166 85),(R (R Z2164 u108 108) u122 122),Z3436⟩,⟨Z488,(R Z1521 u32 32),Z2374,Z3758⟩,⟨(R (R Z665 u69 69) u79 79),(R u114 Z1755 114),(R Z2645 u116 116),Z3941⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4100,(R u65 Z67 65),(R u65 Z67 65)⟩,Z959,(R u101 Z1986 101),(R Z3206 u122 122)⟩,⟨Z300,(R u57 Z1245 57),(R Z2221 u108 108),Z3505⟩,⟨Z507,(R u27 (R u15 Z1565 15) 27),(R u15 Z2391 15),Z3861⟩,⟨Z719,Z1798,(R u101 (R u85 Z2742 85) 101),Z3982⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4119,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1039 u116 116),(R u56 Z2031 56),Z3261⟩,⟨Z404,Z1331,Z2329,Z3578⟩,⟨Z542,(R u96 Z1645 96),(R Z2432 u79 79),Z3885⟩,⟨(R u15 Z778 15),Z1848,Z2851,Z4007⟩⟩,⟨⟨⟨Z172,Z4140,Z172,Z172⟩,(R u85 Z1103 85),(R u57 Z2074 57),Z3331⟩,⟨Z463,(R u21 Z1449 21),Z2351,Z3675⟩,⟨Z594,(R u37 (R u1 Z1677 1) 37),(R Z2487 u108 108),Z3920⟩,⟨(R u96 Z820 96),(R u101 Z1895 101),(R u121 Z2939 121),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4037,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R u1 Z836 1) 21),Z1905,(R u121 Z2944 121)⟩,⟨⟨Z177,Z4153,Z177,Z177⟩,(R u85 Z1111 85),(R u121 Z2100 121),Z3351⟩,⟨Z471,(R u85 Z1487 85),Z2361,Z3713⟩,⟨(R Z613 u108 108),(R u101 (R u65 Z1704 65) 101),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3927⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4084,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u114 Z925 114),(R u101 Z1941 101),(R u121 Z3144 121)⟩,⟨(R Z270 u5 5),(R u85 Z1171 85),Z2170,Z3456⟩,⟨Z496,Z1533,Z2379,Z3764⟩,⟨Z671,Z1765,(R u52 Z2655 52),Z3948⟩⟩,⟨⟨⟨Z87,Z4105,Z87,Z87⟩,(R Z983 u91 91),(R u101 Z1997 101),Z3227⟩,⟨Z333,(R u121 Z1280 121),(R u37 Z2287 37),Z3521⟩,⟨Z516,(R u27 (R u15 Z1572 15) 27),(R u15 Z2400 15),Z3873⟩,⟨(R u15 Z730 15),Z1809,(R u56 Z2768 56),Z3992⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4126,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1061 85),Z2050,(R u96 Z3300 96)⟩,⟨(R u65 Z434 65),(R Z1340 u122 122),Z2339,Z3620⟩,⟨(R (R Z564 u79 79) u91 91),(R u96 Z1651 96),(R (R Z2458 u44 44) u64 64),Z3900⟩,⟨(R u15 Z786 15),(R (R Z1868 u108 108) u116 116),(R u56 (R u52 Z2860 52) 56),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4041,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R u65 Z862 65) 85),(R u37 Z1910 37),(R u121 Z3039 121)⟩,⟨⟨Z181,Z4159,Z181,Z181⟩,(R u21 Z1141 21),Z2112,Z3401⟩,⟨Z475,Z1500,Z2367,Z3719⟩,⟨(R Z617 u108 108),(R Z1735 u50 50),Z2594,Z3931⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4090,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u114 Z929 114),(R u37 Z1960 37),(R (R Z3180 u58 58) u64 64)⟩,⟨Z287,(R u96 Z1216 96),(R (R Z2195 u44 44) u59 59),Z3467⟩,⟨Z500,(R u96 Z1540 96),Z2383,Z3833⟩,⟨Z694,Z1782,(R u56 (R u52 Z2666 52) 56),Z3952⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4111 u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,Z992,Z2011,(R (R Z3236 u59 59) u64 64)⟩,⟨Z366,(R (R Z1311 u28 28) u58 58),(R u101 Z2307 101),Z3564⟩,⟨(R u27 Z520 27),(R u96 Z1633 96),Z2411,Z3877⟩,⟨(R u15 Z743 15),Z1815,(R Z2803 u120 120),Z3996⟩⟩,⟨⟨⟨Z150,Z4131,Z150,Z150⟩,(R u85 (R Z1075 u69 69) 85),(R Z2060 u120 120),Z3318⟩,⟨(R u65 Z446 65),(R (R (R u27 Z1366 27) u28 28) u59 59),Z2343,Z3656⟩,⟨(R Z587 u44 44),(R u96 Z1655 96),Z2465,Z3906⟩,⟨Z795,(R u37 Z1874 37),(R u57 Z2925 57),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4047 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,Z883,(R u101 Z1933 101),(R u57 Z3111 57)⟩,⟨⟨Z185,(R Z4166 u124 124),Z185,Z185⟩,(R u85 Z1157 85),(R (R Z2141 u44 44) u58 58),Z3432⟩,⟨Z481,Z1517,Z2371,Z3742⟩,⟨(R u15 Z622 15),(R u114 Z1752 114),(R Z2642 u116 116),(R Z3937 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4097 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u27 Z944 27),(R u37 Z1972 37),Z3199⟩,⟨(R Z296 u69 69),(R Z1231 u120 120),(R Z2218 u108 108),Z3498⟩,⟨Z504,Z1544,Z2388,Z3858⟩,⟨Z700,Z1791,(R u37 (R u21 Z2719 21) 37),Z3959⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4115,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1036,(R u56 Z2025 56),Z3258⟩,⟨Z400,Z1316,(R u101 Z2320 101),Z3572⟩,⟨(R u27 (R u15 Z529 15) 27),(R u96 Z1639 96),Z2420,Z3881⟩,⟨(R u15 Z748 15),Z1825,(R u56 Z2815 56),Z4003⟩⟩,⟨⟨⟨Z159,Z4136,Z159,Z159⟩,(R u21 Z1082 21),Z2064,Z3325⟩,⟨Z459,Z1434,Z2347,Z3666⟩,⟨(R (R Z591 u28 28) u44 44),Z1659,(R Z2484 u108 108),(R Z3915 u124 124)⟩,⟨(R u96 Z817 96),(R u101 Z1891 101),(R u121 Z2936 121),Z4025⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4080,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z920,(R u101 Z1937 101),(R u121 Z3132 121)⟩,⟨Z189,(R u85 Z1167 85),(R (R Z2166 u108 108) u122 122),Z3437⟩,⟨Z489,(R u96 Z1527 96),Z2375,Z3759⟩,⟨(R (R Z666 u69 69) u79 79),Z1756,Z2646,Z3942⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4101,(R u65 Z68 65),(R u65 Z68 65)⟩,Z968,(R u101 Z1987 101),(R Z3207 u122 122)⟩,⟨(R u15 Z305 15),(R u57 (R u27 Z1248 27) 57),Z2222,Z3508⟩,⟨Z510,(R u27 Z1566 27),(R u15 Z2392 15),Z3863⟩,⟨Z720,Z1799,(R u101 (R u85 Z2745 85) 101),Z3983⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4121 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1040 u116 116),Z2042,Z3262⟩,⟨Z405,(R Z1336 u122 122),Z2330,Z3579⟩,⟨Z547,(R u96 Z1646 96),(R Z2434 u79 79),Z3886⟩,⟨(R u15 Z779 15),Z1851,Z2852,Z4008⟩⟩,⟨⟨⟨Z173,Z4148,Z173,Z173⟩,(R u85 Z1104 85),(R u57 Z2076 57),Z3333⟩,⟨Z465,(R u21 Z1452 21),Z2354,Z3680⟩,⟨Z596,(R u37 (R u1 Z1678 1) 37),(R Z2511 u50 50),Z3921⟩,⟨Z821,(R u101 Z1896 101),(R u121 Z2940 121),(R Z4031 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4038,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 (R u1 Z842 1) 21),(R u37 Z1906 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z178,(R Z4156 u124 124),Z178,Z178⟩,(R u85 Z1112 85),(R u121 Z2102 121),Z3375⟩,⟨Z472,(R u85 Z1490 85),Z2362,Z3715⟩,⟨(R Z614 u108 108),Z1712,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3928⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4085,(R u1 Z39 1),(R u1 Z39 1)⟩,Z926,Z1957,Z3158⟩,⟨(R Z272 u5 5),Z1180,(R (R Z2191 u44 44) u59 59),Z3458⟩,⟨Z497,(R u96 Z1537 96),Z2380,Z3769⟩,⟨Z689,Z1770,(R u52 Z2656 52),Z3949⟩⟩,⟨⟨⟨Z88,Z4107,Z88,Z88⟩,(R Z986 u91 91),(R u101 Z1998 101),(R (R Z3232 u59 59) u64 64)⟩,⟨(R (R Z348 u69 69) u79 79),(R Z1282 u91 91),(R u37 Z2291 37),Z3524⟩,⟨(R u15 Z517 15),(R u15 Z1573 15),(R u15 Z2401 15),Z3874⟩,⟨(R u15 Z734 15),Z1811,(R u114 Z2796 114),Z3993⟩⟩,⟨⟨⟨Z139,Z4127,Z139,Z139⟩,(R u85 Z1062 85),Z2052,(R u96 Z3306 96)⟩,⟨(R u65 Z437 65),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2340,Z3632⟩,⟨Z565,(R u96 Z1652 96),(R Z2459 u64 64),Z3901⟩,⟨Z788,(R (R Z1869 u108 108) u116 116),(R u56 (R u52 Z2865 52) 56),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4043,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R u65 Z868 65) 85),(R u37 Z1911 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z182,Z4160,Z182,Z182⟩,(R u21 Z1142 21),Z2117,Z3410⟩,⟨Z477,Z1506,Z2368,Z3722⟩,⟨Z618,(R Z1737 u50 50),(R u52 Z2598 52),Z3933⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4092,(R u1 Z45 1),(R u1 Z45 1)⟩,Z930,(R u37 Z1961 37),(R (R Z3181 u58 58) u64 64)⟩,⟨Z288,(R u96 Z1219 96),(R Z2196 u59 59),Z3488⟩,⟨Z501,(R u96 Z1541 96),Z2385,Z3835⟩,⟨Z695,Z1783,(R u52 Z2667 52),Z3954⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4112,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1010 u28 28),Z2016,Z3239⟩,⟨Z375,(R (R Z1312 u28 28) u58 58),(R u101 Z2310 101),Z3566⟩,⟨Z521,(R u96 Z1635 96),Z2413,Z3878⟩,⟨(R u15 Z745 15),Z1817,Z2806,Z3997⟩⟩,⟨⟨⟨Z155,Z4132,Z155,Z155⟩,Z1076,(R Z2061 u120 120),Z3321⟩,⟨(R u65 Z449 65),(R (R u27 Z1367 27) u59 59),Z2344,Z3661⟩,⟨(R (R Z588 u28 28) u44 44),(R u96 Z1656 96),Z2476,Z3907⟩,⟨Z814,(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4048,(R u65 Z27 65),(R u65 Z27 65)⟩,Z894,(R u101 Z1934 101),(R u57 Z3112 57)⟩,⟨⟨Z186,Z4167,Z186,Z186⟩,(R u85 Z1158 85),(R (R Z2143 u44 44) u58 58),Z3433⟩,⟨Z484,Z1518,Z2372,Z3746⟩,⟨(R Z643 u5 5),Z1753,(R Z2643 u116 116),Z3938⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4098 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u27 Z945 27),Z1983,Z3204⟩,⟨(R Z297 u69 69),Z1235,(R Z2219 u108 108),Z3500⟩,⟨Z505,Z1545,(R u15 Z2389 15),Z3859⟩,⟨Z704,Z1796,(R u37 (R u21 Z2720 21) 37),Z3960⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4117,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1037 u116 116),(R u56 Z2028 56),Z3259⟩,⟨Z401,Z1319,(R u101 Z2322 101),Z3574⟩,⟨(R u27 (R u15 Z531 15) 27),(R u96 Z1640 96),Z2425,Z3882⟩,⟨(R u15 Z749 15),(R Z1840 u44 44),Z2849,Z4004⟩⟩,⟨⟨⟨Z161,(R Z4138 u124 124),Z161,Z161⟩,(R u21 Z1083 21),(R u57 Z2067 57),Z3327⟩,⟨Z460,(R u96 Z1437 96),Z2348,Z3668⟩,⟨Z592,(R u37 (R u1 Z1666 1) 37),Z2485,Z3917⟩,⟨Z818,(R u101 Z1892 101),(R u121 Z2937 121),Z4027⟩⟩⟩,⟨⟨⟨⟨Z35,Z4081,Z35,Z35⟩,(R u114 Z922 114),(R u101 Z1938 101),(R u121 Z3137 121)⟩,⟨Z258,(R u85 Z1168 85),(R (R Z2167 u108 108) u122 122),Z3439⟩,⟨Z491,(R u96 Z1529 96),Z2376,Z3760⟩,⟨(R (R Z668 u69 69) u79 79),(R u114 Z1757 114),(R u56 (R u52 Z2652 52) 56),Z3943⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4102,(R u65 Z69 65),(R u65 Z69 65)⟩,Z969,(R u101 Z1988 101),(R Z3209 u122 122)⟩,⟨(R u15 Z308 15),(R u57 (R u27 Z1251 27) 57),Z2276,Z3509⟩,⟨Z512,(R u15 Z1569 15),Z2394,Z3864⟩,⟨Z721,Z1800,(R u101 (R u85 Z2746 85) 101),Z3984⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4122,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1041 u116 116),Z2044,Z3263⟩,⟨Z406,(R Z1337 u122 122),Z2332,Z3589⟩,⟨(R (R Z559 u79 79) u91 91),(R u96 Z1647 96),Z2435,Z3895⟩,⟨(R u15 Z781 15),(R (R Z1865 u108 108) u116 116),(R Z2853 u120 120),(R Z4011 u124 124)⟩⟩,⟨⟨⟨Z174,Z4149,Z174,Z174⟩,(R u85 Z1106 85),(R u57 Z2080 57),Z3337⟩,⟨Z466,Z1470,Z2356,Z3707⟩,⟨Z603,(R u101 (R u65 Z1692 65) 101),(R u121 (R u114 Z2516 114) 121),Z3922⟩,⟨(R u96 Z822 96),(R u101 Z1898 101),(R u121 Z2941 121),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4039,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z847 1) 21),(R u37 Z1907 37),(R u121 Z3036 121)⟩,⟨⟨Z179,(R Z4157 u124 124),Z179,Z179⟩,Z1129,(R u121 Z2106 121),Z3380⟩,⟨Z473,(R u85 Z1493 85),Z2365,Z3716⟩,⟨(R Z615 u108 108),Z1723,(R (R u114 Z2592 114) u122 122),Z3929⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4086,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u114 Z927 114),Z1958,Z3168⟩,⟨Z284,(R u56 Z1201 56),(R (R Z2193 u44 44) u59 59),Z3463⟩,⟨Z498,(R u96 Z1538 96),Z2381,Z3823⟩,⟨Z692,Z1773,(R u56 (R u52 Z2664 52) 56),Z3950⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4108,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z988 u91 91),(R u101 Z1999 101),(R (R Z3233 u59 59) u64 64)⟩,⟨(R (R Z352 u69 69) u79 79),Z1288,Z2299,Z3525⟩,⟨(R u27 (R u15 Z518 15) 27),(R u96 Z1583 96),(R u15 Z2402 15),Z3875⟩,⟨(R u15 Z736 15),Z1813,(R u114 Z2797 114),Z3994⟩⟩,⟨⟨⟨Z141,Z4128,Z141,Z141⟩,(R u85 Z1065 85),Z2055,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u65 Z441 65),(R (R (R u27 Z1364 27) u28 28) u59 59),Z2341,Z3645⟩,⟨Z566,(R u96 Z1653 96),(R (R Z2460 u44 44) u64 64),Z3904⟩,⟨Z790,(R (R Z1870 u108 108) u116 116),(R u56 (R u52 Z2871 52) 56),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4044,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 (R u65 Z873 65) 85),Z1931,Z3105⟩,⟨⟨Z183,Z4161,Z183,Z183⟩,(R u21 Z1144 21),(R (R Z2138 u44 44) u58 58),Z3412⟩,⟨Z478,Z1507,Z2369,Z3724⟩,⟨(R u15 Z619 15),Z1749,Z2610,Z3934⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4093,(R u65 Z62 65),(R u65 Z62 65)⟩,Z936,(R u37 Z1969 37),(R (R Z3184 u58 58) u64 64)⟩,⟨Z290,(R u96 Z1222 96),Z2214,Z3491⟩,⟨Z502,(R u96 Z1542 96),(R u15 Z2386 15),Z3841⟩,⟨Z697,Z1785,(R u37 (R u21 Z2710 21) 37),Z3956⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4113,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1018,(R u56 Z2019 56),Z3242⟩,⟨Z378,(R Z1313 u58 58),(R u101 Z2311 101),Z3569⟩,⟨(R u27 Z522 27),(R u96 Z1636 96),Z2414,Z3879⟩,⟨(R u15 Z746 15),Z1818,(R u56 Z2811 56),Z3998⟩⟩,⟨⟨⟨Z156,Z4134,Z156,Z156⟩,(R u21 Z1079 21),(R Z2062 u120 120),Z3322⟩,⟨(R u65 Z450 65),(R u96 Z1431 96),Z2345,Z3663⟩,⟨(R (R Z589 u28 28) u44 44),(R u96 Z1657 96),(R Z2482 u108 108),Z3908⟩,⟨(R u96 Z815 96),(R u101 Z1889 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4049,(R u65 Z31 65),(R u65 Z31 65)⟩,Z897,(R u101 Z1935 101),(R u57 Z3117 57)⟩,⟨Z187,(R u85 Z1159 85),Z2161,Z3434⟩,⟨Z486,Z1519,Z2373,Z3756⟩,⟨Z651,(R u114 Z1754 114),(R Z2644 u116 116),Z3939⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4099,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u27 Z956 27),(R u101 Z1985 101),(R Z3205 u122 122)⟩,⟨(R Z298 u69 69),(R u57 (R u27 Z1239 27) 57),(R Z2220 u108 108),Z3501⟩,⟨Z506,Z1553,Z2390,Z3860⟩,⟨Z718,Z1797,(R u101 (R u85 Z2736 85) 101),Z3981⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4118,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1038 u116 116),Z2029,Z3260⟩,⟨Z403,Z1328,Z2325,Z3575⟩,⟨(R u27 Z532 27),(R u96 Z1643 96),(R Z2430 u79 79),Z3883⟩,⟨Z777,Z1845,Z2850,Z4006⟩⟩,⟨⟨⟨Z164,Z4139,Z164,Z164⟩,(R u21 Z1085 21),(R u57 Z2070 57),Z3328⟩,⟨Z462,(R (R Z1444 u91 91) u124 124),Z2349,Z3670⟩,⟨Z593,(R u37 (R u1 Z1672 1) 37),(R Z2486 u108 108),Z3918⟩,⟨(R u96 Z819 96),(R u101 Z1894 101),(R u121 Z2938 121),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4082,(R u1 Z36 1),(R u1 Z36 1)⟩,Z923,(R u101 Z1939 101),(R u121 Z3138 121)⟩,⟨Z261,(R u85 Z1169 85),(R Z2168 u122 122),Z3445⟩,⟨Z492,(R u96 Z1530 96),Z2377,Z3762⟩,⟨(R Z669 u69 69),(R u114 Z1758 114),(R u56 (R u52 Z2653 52) 56),Z3944⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4103,(R u65 Z70 65),(R u65 Z70 65)⟩,Z972,(R u101 Z1995 101),(R Z3210 u122 122)⟩,⟨(R u15 Z309 15),(R u121 Z1268 121),(R u37 Z2278 37),Z3517⟩,⟨(R u15 Z513 15),(R u27 (R u15 Z1570 15) 27),(R u15 Z2395 15),Z3866⟩,⟨Z723,Z1801,Z2753,Z3990⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4123,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2046,Z3293⟩,⟨(R u1 Z408 1),(R Z1338 u122 122),Z2333,Z3598⟩,⟨(R (R Z561 u79 79) u91 91),(R u96 Z1648 96),Z2439,Z3896⟩,⟨(R u15 Z782 15),(R Z1866 u108 108),(R Z2855 u120 120),(R Z4012 u124 124)⟩⟩,⟨⟨⟨Z175,(R Z4151 u124 124),Z175,Z175⟩,(R u85 Z1107 85),(R u121 Z2093 121),Z3339⟩,⟨Z469,(R u85 Z1475 85),Z2358,Z3708⟩,⟨Z605,(R u101 (R u65 Z1698 65) 101),(R u114 Z2586 114),Z3923⟩,⟨(R u96 Z823 96),(R u101 Z1901 101),(R u121 Z2942 121),Z4033⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
