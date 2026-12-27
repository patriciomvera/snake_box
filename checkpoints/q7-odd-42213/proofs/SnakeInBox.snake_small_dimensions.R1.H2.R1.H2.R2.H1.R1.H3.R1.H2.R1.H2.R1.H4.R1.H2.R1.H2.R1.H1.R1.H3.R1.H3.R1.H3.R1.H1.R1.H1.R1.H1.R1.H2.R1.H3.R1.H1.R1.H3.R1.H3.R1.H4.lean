import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087473688) (lf 57349) (lf 57349)) (lf 125906229469349) (lf 14027432133) (lf 7315693613)) (node (node (lf 42333143965709) (lf 16644374648) (lf 42333143965709) (lf 42333143965709)) (lf 16040452239) (lf 1761367) (lf 140754603065566)) (node (node (lf 117110136348821) (lf 125359358771296) (lf 117110136348821) (lf 117110136348821)) (lf 106115557138589) (lf 123709890928845) (lf 3424565)) (node (lf 52228882915343) (lf 97926681079912863791333380) (lf 141302345474265) (lf 3424613))) (node (node (node (lf 2483200005) (lf 13087506460) (lf 2483200005) (lf 2483200005)) (lf 792726454291169416) (lf 14966989007) (lf 7315726417)) (node (node (lf 113810124972175) (lf 109964048269376) (lf 113810124972175) (lf 113810124972175)) (lf 864788446912544912) (lf 119311441666201) (lf 3227907)) (node (lf 1761433) (lf 140200686117051) (lf 69825498701903) (lf 3178821)) (node (lf 53328528793617) (lf 4899528711) (lf 55531981545509) (lf 3539313))) (node (node (node (lf 9597689991) (lf 109961766567966) (lf 9597689991) (lf 9597689991)) (lf 128655344124076) (lf 53331750395921) (lf 2040037)) (node (node (lf 10109185075051814354963) (lf 15033983072) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 1564839) (lf 9150593986187708924056) (lf 3522833)) (node (lf 10268876937) (lf 35738356260913) (lf 123710025162959) (lf 3244363)) (node (lf 123705863954589) (lf 12101532530700077023300) (lf 1908841) (lf 3441021))) (node (node (node (lf 110510650499207) (lf 15033172003) (lf 110510650499207) (lf 110510650499207)) (lf 1433647) (lf 5839167571) (lf 8523833435)) (node (node (lf 46732801122309) (lf 15772221512) (lf 46732801122309) (lf 46732801122309)) (lf 1548349) (lf 51133398294557) (lf 3326245)) (node (lf 837756402579759250) (lf 1153027620096835744) (lf 53332690051153) (lf 3473751)) (node (lf 123708011454609) (lf 1925325) (lf 128108407095464) (lf 13087408144)))) (node (node (node (node (lf 1106053) (lf 123155503644696) (lf 1106053) (lf 1106053)) (lf 1026915284316102788) (lf 14832738501) (lf 1040495)) (node (node (lf 95117487743109) (lf 13087703092) (lf 95117487743109) (lf 95117487743109)) (lf 3288719377) (lf 188022797295686) (lf 140203706269886)) (node (node (lf 7822230220957885309074) (lf 139653010145376) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 851282596235411612) (lf 1008927827197329612) (lf 3309881)) (node (lf 10671579279) (lf 112713432342661) (lf 141302345441489) (lf 3359079))) (node (node (node (lf 10000343173) (lf 123155772080156) (lf 10000343173) (lf 10000343173)) (lf 1044931881915941000) (lf 16040714439) (lf 1657385143260479568)) (node (node (lf 26940249612297) (lf 125357211287616) (lf 26940249612297) (lf 26940249612297)) (lf 11289668610479358230546) (lf 123709622493337) (lf 3326211)) (node (lf 1302663) (lf 106115691307167) (lf 52232909938719) (lf 3342661)) (node (lf 35736342732817) (lf 98530627489893313900199942) (lf 13134568226422340206628) (lf 3375481))) (node (node (node (lf 1368199) (lf 125354929586206) (lf 1368199) (lf 1368199)) (lf 7315267629) (lf 6510223377) (lf 1876149)) (node (node (lf 29138736029715) (lf 1925187) (lf 29138736029715) (lf 29138736029715)) (lf 8120606745) (lf 6376087635) (lf 3326229)) (node (lf 972865490711117960) (lf 11806208975238779502624) (lf 140202833862815) (lf 3457359)) (node (lf 106113677910161) (lf 128107668971721) (lf 991337) (lf 3359103))) (node (node (node (lf 84122371432581) (lf 17046683683) (lf 84122371432581) (lf 84122371432581)) (lf 4228243495) (lf 5839151123) (lf 8255152189)) (node (node (lf 117108257235091) (lf 123159530176596) (lf 117108257235091) (lf 117108257235091)) (lf 35738221977629) (lf 53332555767837) (lf 3162411)) (node (lf 33537319477269) (lf 680003) (lf 1585320401457348688) (lf 3178845)) (node (lf 319523) (lf 1794243) (lf 909419) (lf 123154966773776)))) (node (node (node (node (lf 1597575) (lf 136349643374616) (lf 1597575) (lf 1597575)) (lf 11745435815) (lf 5436465223) (lf 8523735087)) (node (node (lf 918828891648401540) (lf 123157382692916) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318524493969) (lf 123709622509781) (lf 141303956119745)) (node (node (lf 10671562899) (lf 139653278580836) (lf 10671562899) (lf 10671562899)) (lf 35738356146207) (lf 1008927826794610844) (lf 3309887)) (node (lf 1318945) (lf 117111747289221) (lf 9445746397716005191840) (lf 3506535))) (node (node (node (lf 11074117765) (lf 136349911810076) (lf 11074117765) (lf 11074117765)) (lf 876603) (lf 1712209) (lf 1657384043480219696)) (node (node (lf 6493974569610265067656) (lf 139650862661696) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 29140480991253) (lf 136904298930377) (lf 3482023)) (node (lf 963857191877623942) (lf 17114325179) (lf 69825364418591) (lf 3293511)) (node (lf 53328528744465) (lf 927851487757353094) (lf 1062977070777794724) (lf 3473785))) (node (node (node (lf 40133315338247) (lf 139648580960286) (lf 40133315338247) (lf 40133315338247)) (lf 11879686309) (lf 123709085573265) (lf 25233924200)) (node (node (lf 46732801122323) (lf 16644595832) (lf 46732801122323) (lf 46732801122323)) (lf 4228358203) (lf 14967087323) (lf 3522841)) (node (lf 32437673615379) (lf 141300197728433) (lf 140202699579599) (lf 3391829)) (node (lf 106113677893785) (lf 8560226109437932765320) (lf 7047258185) (lf 3473791))) (node (node (node (lf 110511187370117) (lf 1597608) (lf 110511187370117) (lf 110511187370117)) (lf 11879702695) (lf 1531274456545771588) (lf 208915397312572)) (node (node (lf 86321931657349) (lf 136353669906516) (lf 86321931657349) (lf 86321931657349)) (lf 4094074925) (lf 6241820749) (lf 3326251)) (node (lf 6936696433977169445004) (lf 1613893) (lf 1585320401457250336) (lf 3408225)) (node (lf 55528894341157) (lf 5436448837) (lf 1958123) (lf 139647641436176)))) (node (node (node (node (lf 872488965) (lf 11275567132) (lf 872488965) (lf 872488965)) (lf 128104447402149) (lf 7449731143) (lf 131407344681134)) (node (node (lf 9961593097067841052678) (lf 136351522422836) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 106114751766673) (lf 123709622509769) (lf 141303889002688)) (node (node (lf 1302681) (lf 17047576702) (lf 1302681) (lf 1302681)) (lf 69823216607263) (lf 53332690034719) (lf 3473729)) (node (lf 18144022437905) (lf 47834058006599) (lf 827491) (lf 3441009))) (node (node (node (lf 7231862348606289805445) (lf 98966650126366) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925293) (lf 5436465169) (lf 811091)) (node (node (lf 7674638256168252850312) (lf 14228676692) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 33538661720085) (lf 9150593986187843240136) (lf 3178761)) (node (lf 1677893641) (lf 17114325151) (lf 105785658223678075989245982) (lf 3457353)) (node (lf 87046200935750735069642768) (lf 44535120453701) (lf 1612349146718289990) (lf 3219847))) (node (node (node (lf 40133852274697) (lf 1597475) (lf 40133852274697) (lf 40133852274697)) (lf 11611185293) (lf 123709085524113) (lf 140754200363224)) (node (node (lf 46730922074117) (lf 117661166649416) (lf 46730922074117) (lf 46730922074117)) (lf 12819341499) (lf 1810525) (lf 3326241)) (node (lf 120407194837147) (lf 1153027620231151792) (lf 8265145767599913156766) (lf 3539285)) (node (lf 123708011454621) (lf 12175328519692063703106) (lf 136904835899561) (lf 86871082516496))) (node (node (node (lf 110512261177481) (lf 15033761888) (lf 110512261177481) (lf 110512261177481)) (lf 12819226791) (lf 1531274456545656852) (lf 1720444884832075870)) (node (node (lf 117108257235077) (lf 14362173526) (lf 117108257235077) (lf 117108257235077)) (lf 106115557187765) (lf 105180088500219139439820828) (lf 3277107)) (node (lf 8117414157133615890572) (lf 46734143692805) (lf 141302345490649) (lf 3514795)) (node (lf 99517413531813) (lf 7315497029) (lf 7315693613) (lf 11275534360))))) (node (node (node (node (node (lf 155653) (lf 109961363914776) (lf 155653) (lf 155653)) (lf 125905424130181) (lf 14832771277) (lf 130307497500845)) (node (node (lf 9887797121270329483268) (lf 17047027838) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8781505959783715618958) (lf 1540282755446358086) (lf 140754603065534)) (node (node (lf 117110136283269) (lf 15033262176) (lf 117110136283269) (lf 117110136283269)) (lf 106115557073053) (lf 123709890928797) (lf 3506485)) (node (lf 52231030431771) (lf 97926681115943859833552900) (lf 141302345474257) (lf 3457381))) (node (node (node (lf 4630683653) (lf 109961632350236) (lf 4630683653) (lf 4630683653)) (lf 1044931881915957412) (lf 16040730831) (lf 7315726385)) (node (node (lf 927837190414786694) (lf 116561118134336) (lf 927837190414786694) (lf 927837190414786694)) (lf 3959857203) (lf 136903762043033) (lf 3252619)) (node (lf 1302675) (lf 12953575599) (lf 53332689936415) (lf 3195205)) (node (lf 53330676293663) (lf 5839118407) (lf 59930430971973) (lf 3359091))) (node (node (node (lf 1122439) (lf 116558836432926) (lf 1122439) (lf 1122439)) (lf 1417261) (lf 6510223433) (lf 2040021)) (node (node (lf 1220755) (lf 15301640259) (lf 1220755) (lf 1220755)) (lf 1556646) (lf 1794139) (lf 3358995)) (node (lf 14563877013) (lf 35738356260897) (lf 140202833862871) (lf 3293515)) (node (lf 88521357598865) (lf 12101532526851584983048) (lf 860261) (lf 3473789))) (node (node (node (lf 92919001325703) (lf 15301640227) (lf 92919001325703) (lf 92919001325703)) (lf 3288719399) (lf 6107603027) (lf 8523833403)) (node (node (lf 83417800140907063963435012) (lf 136352864600136) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4362575931) (lf 6241869853) (lf 3227943)) (node (lf 981871590655615122) (lf 1597507) (lf 53332690051105) (lf 3490135)) (node (lf 7084274890716363292816) (lf 1695939) (lf 1117020815994978472) (lf 109960827043856)))) (node (node (node (node (lf 1204357) (lf 125354526933016) (lf 1204357) (lf 1204357)) (lf 1026919682631049348) (lf 14832738445) (lf 909391)) (node (node (lf 95118293082253) (lf 109963242962996) (lf 95118293082253) (lf 95118293082253)) (lf 4362477585) (lf 14967054551) (lf 141304358969569)) (node (node (lf 7822230218758660702340) (lf 15301697636) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1564735) (lf 1008927827197329564) (lf 3178813)) (node (lf 12819095707) (lf 125908377215173) (lf 141302345375905) (lf 3408231))) (node (node (node (lf 11074084997) (lf 125354795368476) (lf 11074084997) (lf 11074084997)) (lf 385069) (lf 13893165199) (lf 1657385143260479536)) (node (node (lf 82208726765350394861289480) (lf 12885778496) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1482805) (lf 136903762026697) (lf 3350935)) (node (lf 14429708423) (lf 140200686117039) (lf 69825364451359) (lf 3162439)) (node (lf 53328528777233) (lf 118211393167559) (lf 13134550210374361710628) (lf 3408249))) (node (node (node (lf 1630343) (lf 10604077086) (lf 1630343) (lf 1630343)) (lf 4094009381) (lf 101553310987325458780586000) (lf 1745077)) (node (node (lf 46730922074131) (lf 1597547) (lf 46730922074131) (lf 46730922074131)) (lf 8120705049) (lf 8255168603) (lf 3375385)) (node (lf 17044376608787) (lf 106115691421873) (lf 140202699612375) (lf 3178833)) (node (lf 123705863954577) (lf 128107132035209) (lf 860233) (lf 3383707))) (node (node (node (lf 92918464454789) (lf 12080971828) (lf 92918464454789) (lf 92918464454789)) (lf 7449468967) (lf 1744981) (lf 7315628093)) (node (node (lf 99516339626131) (lf 125358553464916) (lf 99516339626131) (lf 99516339626131)) (lf 4362575925) (lf 6510321741) (lf 3195179)) (node (lf 85837127663781805736280084) (lf 811075) (lf 12986944728738600452128) (lf 3211615)) (node (lf 417827) (lf 1925339) (lf 876643) (lf 125353990062096)))) (node (node (node (node (lf 1597587) (lf 139648178307096) (lf 1597587) (lf 1597587)) (lf 11342766215) (lf 6376005711) (lf 8523735119)) (node (node (lf 918828892453732493) (lf 125356405981236) (lf 918828892453732493) (lf 918828892453732493)) (lf 106114751783057) (lf 119311441764553) (lf 141304291852512)) (node (node (lf 1253523) (lf 16643981419) (lf 1253523) (lf 1253523)) (lf 69823350956079) (lf 1826911) (lf 3350935)) (node (lf 18144022470681) (lf 125908377182341) (lf 9445746397716005126304) (lf 3285391))) (node (node (node (lf 11074183301) (lf 139648446742556) (lf 11074183301) (lf 11074183301)) (lf 10994736881380318609442) (lf 53331750412361) (lf 1007715)) (node (node (lf 7674566190327676371080) (lf 13422362691) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094074917) (lf 123709622395033) (lf 3514795)) (node (lf 1253401) (lf 140200551866527) (lf 69825364353055) (lf 3375433)) (node (lf 53330676293657) (lf 963880284776317062) (lf 7449944135) (lf 3506553))) (node (node (node (lf 40133852209159) (lf 1376291) (lf 40133852209159) (lf 40133852209159)) (lf 12685025453) (lf 123709085556937) (lf 17249018089)) (node (node (lf 29139004497941) (lf 17046683715) (lf 29139004497941) (lf 29139004497941)) (lf 4094124083) (lf 14832853147) (lf 3326235)) (node (lf 10404369013426501148690) (lf 141300197728417) (lf 122609976598687) (lf 3424597)) (node (lf 123705863938201) (lf 8560262138234951729288) (lf 66527500738633) (lf 3506559))) (node (node (node (lf 110512261111941) (lf 13423149128) (lf 110512261111941) (lf 110512261111941)) (lf 12819243183) (lf 1531274456545771540) (lf 1711434935858593852)) (node (node (lf 99516339658901) (lf 139652204838996) (lf 99516339658901) (lf 99516339658901)) (lf 4094074909) (lf 51132995575837) (lf 3522863)) (node (lf 8117288054694580748428) (lf 46734412161093) (lf 1585320401323032608) (lf 3440993)) (node (lf 55528894275589) (lf 6241787981) (lf 1941613) (lf 85772107743256)))) (node (node (node (node (lf 2483101701) (lf 98966515908636) (lf 2483101701) (lf 2483101701)) (lf 97318121824393) (lf 7449862223) (lf 7449976937)) (node (node (lf 87420906365063) (lf 139650057355316) (lf 87420906365063) (lf 87420906365063)) (lf 106114751733905) (lf 136904298930391) (lf 3162371)) (node (node (lf 14429708441) (lf 139654620758136) (lf 14429708441) (lf 14429708441)) (lf 11732417495893935505438) (lf 53332690001999) (lf 3506497)) (node (lf 35736342749209) (lf 5302198343) (lf 1876069) (lf 3457393))) (node (node (node (lf 2617319431) (lf 105563719991326) (lf 2617319431) (lf 2617319431)) (lf 1532079) (lf 53331750395977) (lf 811059)) (node (node (lf 7674638256168252833928) (lf 14362001475) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11363464594523139899412) (lf 8265118743802991411352) (lf 3227913)) (node (lf 2214797321) (lf 9371810785588751483038) (lf 123710025195735) (lf 3490121)) (node (lf 88521357631641) (lf 57729259987013) (lf 1612349146718289958) (lf 3375485))) (node (node (node (lf 9740205138888510980100) (lf 13422362659) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 15906218149) (lf 1008921229322191048) (lf 1040507)) (node (node (lf 46732801155093) (lf 123158724870216) (lf 46732801155093) (lf 46732801155093)) (lf 12685107355) (lf 53332555817045) (lf 3178789)) (node (lf 102814874558611) (lf 1153027620231151776) (lf 9371954918371161129118) (lf 3359063)) (node (lf 106113677861009) (lf 1695949) (lf 128108474212521) (lf 11275468816))) (node (node (node (lf 110512261243017) (lf 15302197348) (lf 110512261243017) (lf 110512261243017)) (lf 11745419407) (lf 121510330671253) (lf 1720444884832075838)) (node (node (lf 117110136316053) (lf 15772336214) (lf 117110136316053) (lf 117110136316053)) (lf 106115557187741) (lf 123709890978005) (lf 3309875)) (node (lf 1302559) (lf 55531042086981) (lf 141302345490641) (lf 3539297)) (node (lf 95119098552453) (lf 5167947789) (lf 893005) (lf 98966247473176))))) (node (node (node (node (node (lf 155655) (lf 116558433779736) (lf 155655) (lf 155655)) (lf 99517413499013) (lf 15906513101) (lf 130307833036972)) (node (node (lf 9887797121271134789636) (lf 105565196386356) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1450033) (lf 188022797295698) (lf 140754602934462)) (node (node (lf 6641530511650192507012) (lf 15772418144) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103915996946589) (lf 123709890863261) (lf 3522869)) (node (lf 10805829787) (lf 117111747322053) (lf 123709890896033) (lf 3506533))) (node (node (node (lf 4630814725) (lf 116558702215196) (lf 4630814725) (lf 4630814725)) (lf 1044928033423917192) (lf 14027448463) (lf 7315529777)) (node (node (lf 927837191354310790) (lf 117660629778496) (lf 927837191354310790) (lf 927837191354310790)) (lf 3557187603) (lf 123709622493385) (lf 3260675)) (node (lf 14429708435) (lf 12953575583) (lf 69825498701855) (lf 3227973)) (node (lf 35736342732825) (lf 5302181895) (lf 59930162274341) (lf 3391859))) (node (node (node (lf 11208302727) (lf 117658348077086) (lf 11208302727) (lf 11208302727)) (lf 3288703013) (lf 53331750363153) (lf 2039989)) (node (node (lf 1269907) (lf 15302418532) (lf 1269907) (lf 1269907)) (lf 4362510361) (lf 6376104027) (lf 3391763)) (node (lf 10805780617) (lf 4362592305) (lf 123710025162911) (lf 3342667)) (node (lf 106113677910169) (lf 12101532530700077023240) (lf 8121032805) (lf 3506557))) (node (node (node (lf 110511187370119) (lf 1925155) (lf 110511187370119) (lf 110511187370119)) (lf 4228259887) (lf 5704933395) (lf 8255283293)) (node (node (lf 86321931657363) (lf 139651399532616) (lf 86321931657363) (lf 86321931657363)) (lf 4094124085) (lf 53332555767885) (lf 3260711)) (node (lf 981886983952621714) (lf 565315) (lf 53332689952801) (lf 3539287)) (node (lf 8265006124671624773776) (lf 1794255) (lf 1925227) (lf 116557896908816)))) (node (node (node (node (lf 1597573) (lf 10201423896) (lf 1597573) (lf 1597573)) (lf 1368103) (lf 15906480269) (lf 909359)) (node (node (lf 112710479126669) (lf 116560312827956) (lf 112710479126669) (lf 112710479126669)) (lf 11215908654132681342992) (lf 14967038151) (lf 141304358969537)) (node (node (lf 7822230220957683957892) (lf 15772450916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35738356244511) (lf 1008927827197264028) (lf 3309885)) (node (lf 14966841503) (lf 117111478853765) (lf 9445746397716005191888) (lf 3424615))) (node (node (node (lf 13221568645) (lf 10469859356) (lf 13221568645) (lf 13221568645)) (lf 483375) (lf 16040845519) (lf 1657385143260282928)) (node (node (lf 114910844559501) (lf 15772155968) (lf 114910844559501) (lf 114910844559501)) (lf 4094074931) (lf 119311307448473) (lf 3416479)) (node (lf 1761439) (lf 140200686117023) (lf 69825364418639) (lf 3211591)) (node (lf 53330676293661) (lf 113812943986823) (lf 13134568224772871192612) (lf 3424633))) (node (node (node (lf 1122313) (lf 15771877406) (lf 1122313) (lf 1122313)) (lf 3020201997) (lf 123709085573321) (lf 136354744402100)) (node (node (lf 29139004465171) (lf 1925315) (lf 29139004465171) (lf 29139004465171)) (lf 171531867422744) (lf 6376087579) (lf 3408153)) (node (lf 32437673631771) (lf 141300197744829) (lf 122610245099679) (lf 3211601)) (node (lf 123708011454623) (lf 8560262142083443769540) (lf 8121032777) (lf 3408255))) (node (node (node (lf 110510650499205) (lf 12886278208) (lf 110510650499205) (lf 110510650499205)) (lf 7449600047) (lf 51132995624981) (lf 208915397443676)) (node (node (lf 117108525670547) (lf 14227955796) (lf 117108525670547) (lf 117108525670547)) (lf 4362575917) (lf 53332555702301) (lf 3244331)) (node (lf 85837127663781805736230924) (lf 1614019) (lf 1585320401457348640) (lf 3318163)) (node (lf 811043) (lf 1053962173398220994) (lf 1007723) (lf 15771762704)))) (node (node (node (node (lf 106662426886276) (lf 86871887822876) (lf 106662426886276) (lf 106662426886276)) (lf 95668787273862) (lf 7449747535) (lf 8523735087)) (node (node (lf 918828892453707908) (lf 12080472116) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751766697) (lf 136903762043093) (lf 141304291852480)) (node (node (lf 14429659283) (lf 16644923512) (lf 14429659283) (lf 14429659283)) (lf 69823350956063) (lf 53332690034775) (lf 3375425)) (node (lf 35736342749213) (lf 8412670172895966150788) (lf 9445746397715736690848) (lf 3375473))) (node (node (node (lf 13221666949) (lf 10603487262) (lf 13221666949) (lf 13221666949)) (lf 1433773) (lf 5436465225) (lf 1007699)) (node (node (lf 7674638247921714299016) (lf 13423370312) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094074901) (lf 136904298930329) (lf 3547567)) (node (lf 18143619751945) (lf 12819226783) (lf 105784551419033653416149022) (lf 3408201)) (node (lf 53330676293649) (lf 963883583311200390) (lf 7047012391) (lf 3539321))) (node (node (node (lf 13745036271621) (lf 12080021539) (lf 13745036271621) (lf 13745036271621)) (lf 15906250925) (lf 114912724066449) (lf 17249018073)) (node (node (lf 46731190542357) (lf 17047249022) (lf 46731190542357) (lf 46731190542357)) (lf 8254890043) (lf 14967070875) (lf 3440925)) (node (lf 87421711769747) (lf 141300197630113) (lf 140202699579551) (lf 3473749)) (node (lf 106113677893777) (lf 8560262142083443769480) (lf 8121032777) (lf 83572547584016))) (node (node (node (lf 92919001391241) (lf 14228455508) (lf 92919001391241) (lf 92919001391241)) (lf 11879702671) (lf 1531270608053633044) (lf 208914457788476)) (node (node (lf 117108525703317) (lf 123159664394326) (lf 117108525703317) (lf 117108525703317)) (lf 4094009373) (lf 6241820701) (lf 3178801)) (node (lf 8117414157133615939732) (lf 55530505183301) (lf 123710025212121) (lf 3473761)) (node (lf 10773132750418740527108) (lf 7315529805) (lf 893029) (lf 86871619387416)))) (node (node (node (node (lf 4630585349) (lf 105563585773596) (lf 4630585349) (lf 4630585349)) (lf 128104984289447) (lf 100949364644900102929432590) (lf 7449976913)) (node (node (lf 113809185431687) (lf 12885450816) (lf 113809185431687) (lf 113809185431687)) (lf 864788446912544936) (lf 123709622509721) (lf 3187075)) (node (lf 1253511) (lf 12953575611) (lf 69825498701911) (lf 3522881)) (node (lf 53328528793625) (lf 5839069255) (lf 59930162520133) (lf 3482023))) (node (node (node (lf 4764803079) (lf 10603749406) (lf 4764803079) (lf 4764803079)) (lf 1925295) (lf 5436448841) (lf 679987)) (node (node (lf 1204243) (lf 14362894422) (lf 1204243) (lf 1204243)) (lf 12148056213) (lf 9150562459341049888920) (lf 3326221)) (node (lf 1261025489527668744) (lf 1581121) (lf 140202833862875) (lf 3162443)) (node (lf 88521357631633) (lf 40136939708425) (lf 1612345847780524070) (lf 3391869))) (node (node (node (lf 9740205143286557491204) (lf 14227767331) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 15906218125) (lf 941365585509941392) (lf 1007707)) (node (node (lf 46731190509573) (lf 125357748158536) (lf 46731190509573) (lf 46731190509573)) (lf 12819325083) (lf 6510321755) (lf 3227941)) (node (lf 120407060603027) (lf 9445602264933595480224) (lf 9371950412022486253726) (lf 3408215)) (node (lf 123705863905425) (lf 1679555) (lf 136904835670185) (lf 98965710602256))) (node (node (node (lf 1155085) (lf 1376363) (lf 1155085) (lf 1155085)) (lf 16040452263) (lf 14832803989) (lf 1720444884831944766)) (node (node (lf 99516339626117) (lf 136353804124246) (lf 99516339626117) (lf 99516339626117)) (lf 103916399665309) (lf 123709890977949) (lf 3375413)) (node (lf 52229017165851) (lf 55531042021381) (lf 141302345490593) (lf 3375461)) (node (lf 125905692598437) (lf 7315628109) (lf 892973) (lf 105563317338136))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117657945423896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692565637) (lf 14027432077) (lf 1957999)) (node (node (lf 86321394720901) (lf 12080144436) (lf 86321394720901) (lf 86321394720901)) (lf 4362477615) (lf 188022327492678) (lf 1153061708313116862)) (node (node (lf 7822122132367603810436) (lf 136354475212896) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 864795044787617948) (lf 121510330736797) (lf 3211577)) (node (lf 10805829775) (lf 125907840344261) (lf 141302345474209) (lf 3539301))) (node (node (node (lf 9463472261) (lf 117658213859356) (lf 9463472261) (lf 9463472261)) (lf 1044931881915957384) (lf 14966972615) (lf 7047094321)) (node (node (lf 1187857) (lf 123158187999296) (lf 1187857) (lf 1187857)) (lf 3959840787) (lf 136904298930389) (lf 3293443)) (node (lf 1761427) (lf 17114341567) (lf 69825364451415) (lf 3293509)) (node (lf 53328528777241) (lf 5839052807) (lf 13134568226422340206660) (lf 3252619))) (node (node (node (lf 1171591) (lf 123155906297886) (lf 1171591) (lf 1171591)) (lf 4094042157) (lf 5436416017) (lf 1876181)) (node (node (lf 1220629) (lf 876611) (lf 1220629) (lf 1220629)) (lf 8120705077) (lf 6241869907) (lf 3522835)) (node (lf 14563877001) (lf 4362575921) (lf 140202833862863) (lf 3359055)) (node (lf 123705863954585) (lf 12101532530700077006856) (lf 7047258185) (lf 3539325))) (node (node (node (lf 110512261111943) (lf 16643981347) (lf 110512261111943) (lf 110512261111943)) (lf 7449485359) (lf 6107619411) (lf 8255283261)) (node (node (lf 99516071190675) (lf 117661971955796) (lf 99516071190675) (lf 99516071190675)) (lf 4094124061) (lf 6510321749) (lf 3309863)) (node (lf 1286173) (lf 581699) (lf 53332555735073) (lf 3391835)) (node (lf 303139) (lf 1925327) (lf 893035) (lf 117657408552976)))) (node (node (node (node (lf 1204359) (lf 15771828248) (lf 1204359) (lf 1204359)) (lf 1324083581831888902) (lf 1695823) (lf 8523735119)) (node (node (lf 95118293049477) (lf 117659824472116) (lf 95118293049477) (lf 95118293049477)) (lf 106114751783081) (lf 122060287959238) (lf 141304358772929)) (node (node (lf 7822230220957885309060) (lf 136354743648356) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 69823350956091) (lf 995415378645057692) (lf 3211583)) (node (lf 8191210140627843104910) (lf 125907571875973) (lf 8302034753247350751392) (lf 3457383))) (node (node (node (lf 10000375941) (lf 15771861020) (lf 10000375941) (lf 10000375941)) (lf 876591) (lf 16040714383) (lf 1657385142991847472)) (node (node (lf 114910844559497) (lf 136352327729216) (lf 114910844559497) (lf 114910844559497)) (lf 3557187621) (lf 136903762026649) (lf 3449251)) (node (lf 1761415) (lf 12819325087) (lf 52232641437727) (lf 3227975)) (node (lf 35736342700049) (lf 118210990497927) (lf 13134568226422339960868) (lf 3449251))) (node (node (node (lf 13745036271623) (lf 136350046027806) (lf 13745036271623) (lf 13745036271623)) (lf 7315365933) (lf 114912858284177) (lf 2039929)) (node (node (lf 46731190509587) (lf 16643981379) (lf 46731190509587) (lf 46731190509587)) (lf 171531867521048) (lf 104576584825608357357961242) (lf 3473689)) (node (lf 50029859676187) (lf 141300197744817) (lf 140202699612319) (lf 3375445)) (node (lf 88521223381137) (lf 7969930299079227113608) (lf 8121032805) (lf 3441023))) (node (node (node (lf 92919001325701) (lf 1376323) (lf 92919001325701) (lf 92919001325701)) (lf 91277957943850287122137102) (lf 51132995510293) (lf 208915397443644)) (node (node (lf 117110136283283) (lf 15772319828) (lf 117110136283283) (lf 117110136283283)) (lf 4362575901) (lf 6510321693) (lf 3309867)) (node (lf 121508719730837) (lf 1630403) (lf 12986944728738600452128) (lf 3375457)) (node (lf 1351717) (lf 1679437) (lf 1941739) (lf 136349106503696)))) (node (node (node (node (lf 1089541) (lf 10469269532) (lf 1089541) (lf 1089541)) (lf 97318121824421) (lf 6375989319) (lf 140203773255855)) (node (node (lf 43432789811215) (lf 15772057652) (lf 43432789811215) (lf 43432789811215)) (lf 97318390276241) (lf 119311441764505) (lf 141304291655872)) (node (node (lf 10671562887) (lf 17046683755) (lf 10671562887) (lf 10671562887)) (lf 69823216705567) (lf 69825498701915) (lf 3408193)) (node (lf 53328528793629) (lf 1630279) (lf 9445746396616225063072) (lf 3408241))) (node (node (node (lf 13221798021) (lf 11275583518) (lf 13221798021) (lf 13221798021)) (lf 1532077) (lf 6510223439) (lf 1007667)) (node (node (lf 7674638256168252850316) (lf 14227767363) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3557072917) (lf 136903761928345) (lf 3383707)) (node (lf 2214797333) (lf 17114325167) (lf 105785658228184424664121374) (lf 3424585)) (node (lf 87045020344130017658339344) (lf 1646665) (lf 7449894983) (lf 3187075))) (node (node (node (lf 40133852209157) (lf 12885426211) (lf 40133852209157) (lf 40133852209157)) (lf 12684992677) (lf 123709085556881) (lf 141303956185305)) (node (node (lf 29138736029701) (lf 116561655005256) (lf 29138736029701) (lf 29138736029701)) (lf 4228341787) (lf 122060556427418) (lf 3522845)) (node (lf 102815008792731) (lf 869299194305052832) (lf 140202699514015) (lf 3490133)) (node (lf 123705863938193) (lf 8560262142083443753096) (lf 136904835899593) (lf 85771570872336))) (node (node (node (lf 110511187435657) (lf 14362673238) (lf 110511187435657) (lf 110511187435657)) (lf 16040468655) (lf 12544200348022960848916) (lf 2089087)) (node (node (lf 99516071190661) (lf 125358687682646) (lf 99516071190661) (lf 99516071190661)) (lf 95507501207548606221221916) (lf 6241755165) (lf 3211569)) (node (lf 8117414157133615939724) (lf 55531042054213) (lf 141302345490653) (lf 3490145)) (node (lf 10773348923200854310916) (lf 6241755205) (lf 7315693645) (lf 10200834072)))) (node (node (node (node (lf 2483134469) (lf 10469531676) (lf 2483134469) (lf 2483134469)) (lf 128104984289417) (lf 14027448519) (lf 7449944145)) (node (node (lf 96217938927759) (lf 13087801408) (lf 96217938927759) (lf 96217938927759)) (lf 797232803100295312) (lf 136903762043081) (lf 3195139)) (node (lf 14429659271) (lf 106115691405471) (lf 53332690001951) (lf 3547567)) (node (lf 35736342749201) (lf 47833655336967) (lf 59930162520101) (lf 3506545))) (node (node (node (lf 4765048839) (lf 13087522846) (lf 4765048839) (lf 4765048839)) (lf 1925307) (lf 6510223437) (lf 1666398938913718322)) (node (node (lf 3422724115) (lf 15033172035) (lf 3422724115) (lf 3422724115)) (lf 103366241058964) (lf 9150593986187843141784) (lf 3326223)) (node (lf 10805780629) (lf 4362592317) (lf 123710025195679) (lf 3195211)) (node (lf 106113677910173) (lf 57729796874309) (lf 1612349146718060582) (lf 3416479))) (node (node (node (lf 92918464454791) (lf 14362001443) (lf 92918464454791) (lf 92918464454791)) (lf 8707709976289488437388) (lf 1008921229322190992) (lf 1007675)) (node (node (lf 46732801187861) (lf 13422649416) (lf 46732801187861) (lf 46732801187861)) (lf 104466222637210) (lf 6241869909) (lf 3309861)) (node (lf 102815008776339) (lf 1153027620231053472) (lf 1843297) (lf 3424599)) (node (lf 123708011454617) (lf 1794253) (lf 136355080077512) (lf 105562780467216))) (node (node (node (lf 24740957921293) (lf 1925288) (lf 24740957921293) (lf 24740957921293)) (lf 16040583343) (lf 990910679573102740) (lf 1720444884026638398)) (node (node (lf 117108525670533) (lf 139652339056726) (lf 117108525670533) (lf 117108525670533)) (lf 106115557138605) (lf 121510733455517) (lf 3391797)) (node (lf 52231030448159) (lf 97926090784102505085681668) (lf 123709890961617) (lf 3391845)) (node (lf 99517145063557) (lf 7315496973) (lf 7315693645) (lf 10201096216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120a48ec39d0905 0xafa48fc3a30a36 0x248607e8205060a 0x248e07e81ff057d) (w 0x1212492c65b0cf9 0x9640b8492788c2 0x18d4238425784ae 0x1f043aa89298cda)) (q (w 0x1e043c186af0d62 0x17d41bb85d10b5e 0xc8419582408d63 0x24ae31a867c8643) (w 0x1dfa496c68f0b2d 0x24c63cb892f8f7e 0x1d6a499c551091d 0x24de39989358f96))) (q (q (w 0x1dc449cc7bf0f79 0x15b449ec66d1277 0x25062ff84eb127f 0x19ea051c2810145) (w 0xb6c0b249438c12 0x11ca16dc17302f2 0x1f2c3e4494588c2 0x19f44a4c7bb128f)) (q (w 0x196c298894b8ce2 0x44408b8014929b 0x254649c8796929f 0x1b924a9c6290cda) (w 0xca412046e58f26 0x16642dc431f863e 0x222c255888c8653 0x12dc46b49559132)))) (q (q (q (w 0x12b44784957895e 0x20124abc95711c6 0x255c40888030956 0x12dc25a88da92b3) (w 0x241c25988e292b7 0x12c4404495d92b6 0x257e4ae88111006 0x258644584ad1119)) (q (w 0x258e3e487cb0f51 0x25963ad87cb0e9d 0x241c42781cd115d 0x1c043d786d492cf) (w 0x1adc3d1863e92d3 0x25ae3df87168f47 0x211a4b6c7b90e7d 0x21e24b7c1df038a))) (q (q (w 0x1dba4b8c8750952 0x25d63e489738f96 0x19624bbc68f0b21 0x1dbc2b849798d16) (w 0x25f62e4862e92f7 0x25fe35987770ae1 0xcb4342471b8e36 0x1e743b049818aaa)) (q (w 0x177432c49838f1e 0x261e31c85aa930b 0x1dc44c4c7bf0ea1 0x22bc2ec88a89317) (w 0x176c454498d90da 0x1d6a4c7c86d1142 0x1dc42b9497392e6 0x264e3a886ad1323))))) (q (q (q (q (w 0x25a60b689690575 0x1bf24cac9730905 0x1de43bb49978d6e 0x1c6e38d83488eef) (w 0x1d4a4ccc65b0cf1 0x11dc36a87538f5e 0x18d433c46d582da 0x228425988a69337)) (q (w 0x23942598908933b 0x21042598846933f 0x268e3e587149343 0x20924d2c7cb0f75) (w 0x9024d3c81b01f6 0xe1423f49a9852a 0x26b63e587949357 0x24c431849af8f12))) (q (q (w 0x1bbc3b687429363 0x222a4d9c23307b2 0xebc00a49b58c8a 0x26e60fc82be936f) (w 0x1bc611986ab0de1 0x269c07980f51119 0xf4c20083d4934f 0x26ee12882408803)) (q (w 0x5237fc7bf0dfd 0x12dc47e48d191a2 0x128c46c49bd8942 0x1d524dec9bd11c6) (w 0x11d44dfc7830f3a 0x3b423f49c18b56 0x202a4e1c3850a0e 0xcc412049c58b9e)))) (q (q (q (w 0x268e4d187c88663 0x17d430485c312a5 0x264c23c49c78cb6 0x272e3bc87569393) (w 0x273644881df1109 0x228a4dbc36f136d 0x22924e7c8e903be 0x229a4e8c8f503be)) (q (w 0x211a4e9c1d303a2 0x1eb24eac1d30376 0x26243d549d78f5e 0x276e3e5878893b3) (w 0x1bbc11949dd8efa 0x26b64d687c88ddf 0x57426b49df8cf6 0x27864ec865082bb))) (q (q (w 0x278e0e880f30291 0x45441fc83f0029 0x21124f2c11b023e 0x253e4f288bd129e) (w 0x524f2c4ef02d9 0x279e46a811d0226 0x19d24f4c7af0f81 0x13bc33849eb8bea)) (q (w 0x27be04380b093db 0xd5a4f8c4d90ce1 0x23ca4f9c27904e2 0x1ef24fac8a30d1a) (w 0x3c40a4496b92d6 0x27e60d187f493ef 0x1f3c4fdc7af0ebd 0x1cda4ffc48313fb)))))) (q (q (q (q (q (w 0xf143b98a018f5e 0x1a82502c5711407 0x1c3768a078f4e 0x95412d82289413) (w 0x281c3a0425b8c0a 0x15a2503c3d9000e 0x1ef4338493d927a 0x24ec3384a0b8d5a)) (q (w 0x1d02507c573141b 0x18cc2d44a118f4e 0x285628e84829427 0x285e3a887bf0e69) (w 0x1aa250cc9750cf9 0x18e42d346a98d56 0x1d443bf84710d57 0x1ddc2b4477f8d5a))) (q (q (w 0x24d43dd4a1b8fa6 0x1d8e3bc8762943b 0x15b433883431249 0x1abc3b787bb0f9e) (w 0x120c3ad875f0d6e 0xd0e273865b08c2 0x11d23afc65b0cd9 0x37c2394a1f8c72)) (q (w 0x196c3384a2189d2 0x289649d85729447 0x22824cac9950ad9 0x15b2513c8a906ee) (w 0x110c2b94a299316 0x28b606d89449457 0x15b2517ca0d0ad9 0x17f43374a3192e6)))) (q (q (q (w 0x28d63bc873a9467 0xc7a368c6b50da1 0x6fc1b0835f0606 0x28e62248570946f) (w 0x206a51dc37708e1 0x1d4c3e04a3d81aa 0x19c431a8472947f 0x1acc3e087571483)) (q (w 0x1abe38087030d5e 0x1a8635186a1000d 0x9e613c827106b1 0x2372351c2e10ce1) (w 0xddc44947018bea 0xfe433647039116 0x29162fa887a9487 0x1c12523c15702ed))) (q (q (w 0x282411946b58d6a 0x282616288a08e0b 0x8ca524c4430781 0x28fc23946ed8dda) (w 0x19b2526c66d1497 0x1d3c3dd84730c6a 0x294631985a6949f 0x9023a0c74107b1)) (q (w 0xbf41204a5385f2 0x22b440e8a55860a 0x25ae4b5867494af 0x11c452cc6350ce1) (w 0x296e35687510f7a 0x1dd43cdc79d0f35 0x297e2b9863114bb 0xf02530c5130d11))))) (q (q (q (q (w 0x135a531c3770ba2 0x1cd2532c54f02b2 0x1e7439c4a67925e 0x28f2535c6cf14d3) (w 0x11243f14a3d81b6 0x1d4423c4a6d8886 0x69c40e47518d5a 0x26243664a6f8366)) (q (w 0x1a7434d800694e3 0x1a7619283568d37 0xd5a539c4e908e5 0x15b253ac28505c2) (w 0xc9c3414a7789d2 0xd0e28e834294f3 0xd5a538ca7108e5 0x1d6c2434a7b8392))) (q (q (w 0x11cc35bc74f0d6e 0x14745188a1494fb 0x28562308a149463 0x19b2359c6b30f89) (w 0x1ab62fa86ad0f7a 0x15c23dec3390d11 0x220a53fc48912e6 0x29fa540c8770a3a)) (q (w 0x1e142d74a838886 0x1a40594a858ef2 0x13a44c98a20950f 0x1abc15d499388c2) (w 0xbcc0cb8a2e9513 0x2a362fa866c9517 0x2a3e2fe82f10cdd 0x1daa548c9fb0905)))) (q (q (q (w 0x14e44b6c3d912da 0x9ee13d80b08a73 0x12dc549c07b0291 0x2a5e179881c952b) (w 0x2a3254cc7330781 0xbfc5294a9b8f8a 0x19e44d6862a94a7 0x2a7e25a8658953b)) (q (w 0x13642d3837108fd 0x28fc2384aa18c66 0x1df2551c3770cea 0xc5433e4aa58f96) (w 0x28fc3384aa78a62 0x37c27a8aa9928a 0x277c3154aab85e6 0x2ab631c85b893bf))) (q (q (w 0xa4c5294aaf890e 0x2512558c35f06b6 0x2ad606a8ab389ea 0xd6c1b082990641) (w 0x1e743b08486956f 0xf1239cc3c30e72 0x27c05c4ab9888e 0x2af630486789577)) (q (w 0x26ca55fc4f508e5 0x1f22560c14d029e 0x26b43174ac3954a 0x1ebc3e74ac58cf2) (w 0x2c0048130958f 0x2b2e04581789593 0xd6c13b8253053d 0x27a43c04acd86be))))))) (q (q (q (q (q (q (w 0x16bc568c66f159f 0x2b560ec830895a7 0x234256bc53b091d 0x94415f4ad9824e) (w 0x150c342425186c2 0x25942394adb864e 0xc0c1204add924e 0x15243424adf85f6)) (q (w 0x2b8e368813c95c3 0x1e22538ca710279 0x16ec3378789934a 0x1c8a4d2c5990bea) (w 0x292c33847238f72 0x196c572c4f51497 0x2ba64c1848695cf 0x3545734aeb8b7e))) (q (q (w 0xf14535813c95db 0x2bbe0f782be94d7 0x26ca578c50f0b19 0x16f2579c6130c2a) (w 0x24dc1e14af58c72 0x2be63d7879895ef 0x16ea57dc78d0c56 0x2bec2dd4afd841a)) (q (w 0x196c30489a495f7 0x11841ce8a7c95ff 0x18242fa8afa94fb 0x27742d44b018b32) (w 0x2c0e498862a93bb 0xd7c1b0832315bd 0x2c1e31985b8960b 0x19ca584c4530b2d)))) (q (q (q (w 0x1ebc3c04b0b947e 0x2c3656785a88f03 0x5aa587c9bf0b4d 0x265c3e44b11829e) (w 0x265e563878c8f93 0x1e3a562c65b1589 0x13d453e478f8f3a 0x2c4e0c1816a958f)) (q (w 0x2c5629d84fd0b21 0xb0c138811d0429 0x2c6603889f6962f 0x2c6e17984f51299) (w 0x2b4a58ec5f50cdd 0x1d5a569c3770bea 0x1e0a542c5f5150a 0x2be439b47838f3a))) (q (q (w 0x2c7e138835e8e6f 0x2c8617f8a53063e 0xd6c1b08299063d 0xa4c04f82829647) (w 0xbfc5298b21063e 0xa641b042839646 0x2ac4195832114a6 0x27a43d64b2183c2)) (q (w 0x2c96328867113d3 0x24d43d44b278cb6 0x1944595c4891653 0x13d45934b2d873a) (w 0x2cc64b18650965f 0x2cce3288b290909 0xc741204b3588c2 0x2ce60ab82de966f))))) (q (q (q (q (w 0xb0a59dc9fd124d 0x2cc44924b3d864e 0xa401582be967f 0x2d0e0638aee9683) (w 0x11ca56dc68f15b5 0x2cfa4ecc65113b2 0x2a943ad4b458a62 0xddc24385ab0eb7)) (q (w 0x26ea552c599073a 0x1cec1e249bb84e6 0x2ca4328473b8ef2 0x2aee1a88aba8ef3) (w 0x16ba594c4f51061 0x14c459a4b4795de 0x2d2e22383c69693 0xc841af82770d05))) (q (q (w 0x1aa63548006969b 0x19d45a7c9e90ca1 0xb84185835a96a3 0xc8c58f82c296a7) (w 0x21345a488fa963f 0x25325aac1190242 0xcdc198494d862a 0x2d5e27a86708663)) (q (w 0x23c42fa84f50ce9 0x2d66324864b121e 0x19fa5adc27d0585 0x268e30483491346) (w 0x182431787370789 0x16642dd4b5d888e 0x2d864f08abe96bf 0x2be43d64b6388c2)))) (q (q (q (w 0x2be63d586508f5b 0x268e29883151345 0x2bba5b2c6090c55 0x181c3444aef85c2) (w 0xbbc27a894c96cf 0x1c7638f871c929b 0x18c25b4c30b0585 0x16642de4b6b888e)) (q (w 0x12125b7c39d16db 0x14c45538b7193fa 0xe745754b738cb6 0x11845764b758c12) (w 0x2de602482c296ef 0x11d25bdc9970cfd 0x1ebc3c64b7d950a 0x1ebe28985908f1b))) (q (q (w 0xc225bfc0df157d 0x2b72184c2350476 0x14c45484add88c2 0x25ac1a44a918f9e) (w 0x1acc33a496b8bea 0x196c56946b38eae 0x1ebe26c87ae8eaf 0x1a125c0c65b154d)) (q (w 0x28443924b838616 0x2e161c08a1187b2 0x24925c3c5f50bf6 0x9641044b898a62) (w 0x10bc05142098062 0xed61b783b48147 0xec230cc5f10c31 0xdb41ca43b186de)))))) (q (q (q (q (q (w 0xece1b783b2872b 0x83a302c5ef0c09 0x7ac154420f83d2 0xe0e1b283828553) (w 0xea21c0c3650701 0x79c0fa43a986ce 0xdfe1b2837e83eb 0x2dba0fbc1e703ed)) (q (w 0x17bc12d4b6f8b8e 0x2c863478b2084b7 0x2c02591c1c91645 0x170c57f4b018b86) (w 0x1d5e2e8875695ff 0x2b4a545c4ef1515 0x19145ac4ad38ba2 0x2e1e2f38b8696b3))) (q (q (w 0x2bca5bac5cb16e9 0x7241414af38bd2 0x26962e189a48507 0x1a5aec5cb16b9) (w 0x1a7c00346a78d4e 0x1e35280068d3f 0x302352c6c30181 0x1b1c06046c38d8a)) (q (w 0x1b1637482328183 0x9ba119c6eb0465 0x1be4154426f8de6 0xaa637d82a88d8f) (w 0xf62374c73d07b1 0x1d0c1ec46eb8e7e 0xf663a283d88de7 0x107237cc7470839)))) (q (q (q (w 0x1d9c267441d8e92 0x18fe3d2863e899f 0x1be2352c7cb0d49 0x1efc36146f98f96) (w 0x133e3df84ce8d87 0x107231fc7bf0c7d 0x1c7c36b441d8f3a 0x1b0638f86c08daf)) (q (w 0x9ba060c71f0181 0x1edc395426f8e3e 0x1b163db86c48df7 0x1a7a374c7b70dd1) (w 0x1ee4119469f8f72 0x1bae3dc86ea8467 0x1b7235dc7a70d75 0x1e9c37146dd8f4e))) (q (q (w 0x1c7e3d387248dc7 0x1a392c7a70e5d 0x1db439340078f26 0x1cae3b687308e4f) (w 0x1bca353c76d0d4d 0x1c4c35f46f38eda 0x1b8638986e08d7f 0x1b22369c7130da5)) (q (w 0x1c4c35e46c98e26 0x1b6638986d88d7b 0x52389c8cd0029 0xdb400a43e387c6) (w 0x1cbe42c801486db 0x52398c8cb0029 0xdbc00a436386c6 0xf761ee801486df))))) (q (q (q (q (w 0x521f4c3e90029 0x231400a473d90e2 0x1d0e45a80148e7f 0x523a2c8b90029) (w 0x235400a4747913e 0x1d9e45e80148e93 0x523b6c8010029 0x222400a47939182)) (q (w 0x1e963f080148f3b 0xfb200ac8210029 0x341f640138026 0x4600883ec801b) (w 0x2e1a1f6c5cd1659 0x171c55247a786ca 0x47408987468f6f 0x4400988d08f73))) (q (q (w 0xf5a3dfc915001a 0x44c1b647cb871e 0x44c46847e1823a 0x37c53e4801823a) (w 0x151c008482189ea 0x17d45b548598a7a 0xe7444548718516 0x11a41cf86a09113)) (q (w 0x1bca44fc4850912 0xf4a45ac52f0a52 0x44c08e87e106de 0x23ac2e988d69173) (w 0x23062e788ea917b 0x231617582ef1035 0x1a96152814b0d49 0x24e433a8aa11639)))) (q (q (q (w 0x21c42fa8797125e 0x474089873c9197 0x474089879c919b 0x19443d6863091ab) (w 0x2a862ea84470f5b 0xd7a552c7830b51 0xa6459b4b2d8656 0x2cde1b0835b0526)) (q (w 0xdfa5b5c4310175 0x8240bc4b878e42 0x18cc3364b8b857e 0x2e3649789390b52) (w 0x281e2328463140d 0xf1a5c7c0d508f1 0x7bc2d54b918886 0x11c40638639057e))) (q (q (w 0x2e4e4c4892f08f2 0x2e5614c82930481 0x2e5e21b843f07b1 0x18a25ccc0eb0e89) (w 0x14642b64b9b8bee 0x2e7e2898680973b 0x17a43154ba18c0e 0x1b443d04ba38bce)) (q (w 0x21240e487ea974b 0x2ea64ba856c974f 0x21425d5c12d109d 0x2e725d6c325064e) (w 0x24ac2394b9d89b6 0x1dc43b78989128e 0x152c3df492b8ada 0x2ec62ce87a2975f)))))))) (q (q (q (q (q (q (q (w 0x24ca04ac2990129 0x1cdc1e34bb38756 0x166430485b8976b 0x1d1a5dcc397176f) (w 0x2eee00680110026 0x2ea5dec0870175 0x15ca5dfc08700da 0xc5c33e4bc1887e)) (q (w 0x179c2f486289787 0x7b42d48862978b 0x106c3144bc783ce 0x2f2e096883a9793) (w 0x1f625e6c6090c51 0x169a5e7c1d5037e 0xd941b588c30bea 0x2f4e273857297a3))) (q (q (w 0x2f562f385ed0cdd 0x23ac5ebc65b1639 0x1c2e38582f697b3 0x1a4a16ac2d50d8a) (w 0x2f6e1b08357064e 0x2f762fa84e71719 0xb525efc3270d11 0xb5633a866d0bda)) (q (w 0x19c25f0c5ed0cd9 0x2f961738be38cbe 0x19ea5f3c12f15b1 0x11c25f4c26504ce) (w 0x1a125f5c36906ca 0x179c5f04bed8672 0x2fbe2cc863e97c3 0x1dfa5f8c2470ce9)))) (q (q (q (w 0x2f8a5f9c5ff06f6 0x98c5af4bf585c6 0x1e0c3d84bf784ce 0x2fee20d85b897f3) (w 0xfc41bf4bfd882e 0x30062cc85a697ff 0x300e2f685e90cf1 0x19e2602c3fd0b4d)) (q (w 0x301e2908571082a 0x302630082470cdd 0x167e332859f0f45 0xdb2605ca510cdd) (w 0x284c6044c0d806e 0x4439f4c0f8c02 0x2fc2608c00d0026 0xb4417b4bf18492))) (q (q (w 0x2eee4568bba9827 0x30562f385eb0b4d 0x1ec260bc6630cf5 0x4c1b74c198f1e) (w 0xfc41fa89289837 0x340088766983b 0xd6260fc8fb0026 0x280c2b94c21864a)) (q (w 0x16a431986729407 0x309656785a69847 0x309e2ff83f10cda 0x2d605d81870169) (w 0x61e23885a30cd9 0x28ba5d4cba91249 0x30ae2928c298cb6 0x30b629085170de5))))) (q (q (q (q (w 0x30be29085170e81 0x30c647985551085 0x18c2619c9471249 0x107c22d4c358bea) (w 0x2ac413f8a52986f 0xa0e0e48b230506 0x15ca558c4e70ad9 0x13bc2b644418882)) (q (w 0x17c434089189873 0x30f60ea83609877 0x2e4e5c982e114b5 0x30fe27385f50efd) (w 0x40e08081030029 0x306a620c92f0b4d 0x15ca1d7c3ab075e 0xfc42d34c1b972e))) (q (q (w 0x11541c483d69887 0x311e32e866c988b 0x31261d58553091d 0x312e200839507a5) (w 0x3112077c0ef0205 0x262c23c410380da 0x15b44c58472988b 0x1a0413f8618989b)) (q (w 0x1ddc2b64c4f8d0a 0x314e3038b5e98a3 0x31562b689750cf1 0x139c3584c578c12) (w 0x316e37081f498b3 0x169a62ec0d5157d 0x31861ba8c5f8bfe 0xea25fecbfd0ae1)))) (q (q (q (w 0xdec4944c63807e 0x319649c89890bfe 0x105620a84110b71 0x1ac3a34bfd97fa) (w 0xf044594c6780be 0x2da634c36706ca 0x15c2635c0b9004e 0x8441614c6d8a46)) (q (w 0x31c62a5848e98df 0x31ce1be80d908f1 0x18cc34486070b75 0x1ea449c89db0ce2) (w 0x2c9263ac6510f56 0x275c3284b258c6a 0x15b463cc77318ef 0x31f6175866e98f7))) (q (q (w 0x15a263fc4290761 0xf7c2854c818886 0x147c41b450b8a22 0x69c277893e8a23) (w 0x321622685949907 0x321e304865b12a5 0x2a72644c2ab0611 0x220a54ec6090cb6)) (q (w 0x9dc2fa8a9d0d06 0x94c14285c1053e 0x175c43d835b06be 0x322e28986910cb2) (w 0x151c646c6190d05 0x17d454e8883191f 0x17042898c8b0526 0x175c43d835f050a)))))) (q (q (q (q (q (w 0xc22645c6910cb2 0xf2c14f814902de 0x322c2ca859108b2 0xd6c32c835f04a6) (w 0x5be15584b30d22 0x21dc58c8b1b1031 0x190c09088cd10ea 0x322e49c8b1c8797)) (q (w 0xc541e54c918f9a 0xf2e259868b1106 0x854441827d0d05 0xb0c106804915fe) (w 0xf2c32c85d710f6 0x12cc0b7886d05d6 0x21aa0b7c119106e 0x5be0b783cb8c8a))) (q (q (w 0x2064649cb191199 0x10ac1da4c95832a 0xd401783cf0166 0x1dc4668121023a) (w 0x12cc22c80770292 0x1a2c4a68882992f 0x19642eb887a9933 0xbac27a8c9912d6)) (q (w 0x3dc43b887510d6 0x2064466812101f2 0x325418581491926 0x12cc08c816f106e) (w 0x326603888cc992b 0x325c3ed828b192a 0x48458d8876992b 0x21ac40c888310ea)))) (q (q (q (w 0x191458283270c86 0xa14348830b10fe 0xed264bc83710da 0x17d454e4427884e) (w 0x220c09088770a62 0x21ec2e08837064e 0x1a4425986590bae 0x17d432d89de9937)) (q (w 0x21b464b8c9a93bf 0x5be08c816f192a 0x21da64ac46113b1 0x3e443a4c978242) (w 0x1c443b81491636 0x324c40c88cd0242 0xb1c43683271106 0x3dc0a44b1b8616))) (q (q (w 0xbfc1284c9b80e2 0x2332128c68f0642 0x2c6c64ec86b1936 0x20dc0b788810966) (w 0x12cc64c81489637 0x32762598c9c9933 0x21d429884f515b9 0x233409080f910ee)) (q (w 0x2c5c1af4c9f818e 0x1a3c64f88829943 0x21b464988191942 0x22042598c9d058e) (w 0x326458d883702de 0x1704315416f8232 0x1a2c34186590c0e 0xc2c18a879b1106))))) (q (q (q (q (w 0x13d433a896b0f86 0x190c43d88750bea 0x2c6e14582ef0c82 0x13d42fa85cf16a1) (w 0x192c43d887505de 0x21b458d88810c92 0x20640ee87db03be 0x6440e3883703a6)) (q (w 0x8541614b518966 0xb1c5a8886a9933 0x1f6c4368b1b1102 0x7740ef88371032) (w 0x5bc0c881c703a6 0x1734328416f8966 0x2d463cd86289637 0x325a33fc7d30cfd))) (q (q (w 0x21cc322886b1042 0x32760e9881902de 0x2e4e1bb8b9315f1 0x13d45c9864910f5) (w 0xb1c43585cd193f 0x5bc4398c9d1102 0x74c40c81df10da 0x3286325886a993b)) (q (w 0x21d40ef886d058e 0x190c4404ca3993a 0x327443a8ca3194b 0x328e4a38942993b) (w 0xc5414583490e2a 0x329e34588830cb6 0x32a6435864b10e9 0xf7c26a845d0b1d)))) (q (q (q (w 0x1a416d817307ca 0x5244668113004e 0x2e4c40c84d901e6 0x5ec43985d3193e) (w 0x327e08c8836804f 0x21ec4358ca9004e 0x32ae1ce8486804f 0x32b632887a9126a)) (q (w 0x25c443b8caf88c2 0x21ec2e98027093a 0x21aa013c8730abe 0x19240134cb18c92) (w 0x32740b782c710d6 0x1e043558476804f 0x32ce33a87c10ea6 0x2ed44384cb589ea))) (q (q (w 0xe7439c4bb5888e 0x21d443d846106ee 0x196432185c10c82 0x1a43ed819f194e) (w 0x302a39cc4b5009a 0x2b1c43a4ca78bea 0x31c07880f91032 0x21dc41b87390292)) (q (w 0xbac46681210232 0x9c44084b50796 0x9e64e816f10e6 0xacc49387af0ce5) (w 0x1f142d385af0c66 0x1d544e589350f06 0xddc23084750e9e 0x11dc31a86728e73))))))) (q (q (q (q (q (q (w 0x1e143c189cb0f86 0xbcc65a46738b4e 0x47c39e80f11032 0x1914435873910ee) (w 0x1a440a480c70186 0x21b464e85e3096a 0x21ec1bb85f5004e 0x22022f1c16f10e6)) (q (w 0x1eac3478a9f0ca2 0x302c32d892f1106 0xddc2fa886d163a 0x12d434886588e73) (w 0xafc07988188f5f 0xacc336886b09ea 0x169c2d7863303de 0x24bc57c4a9f85c2))) (q (q (w 0x1f0439c8a9f15f3 0x178c3d7888118ee 0x21b40b7887306ee 0x178e43d85f5004e) (w 0x52439cc0f91199 0x178c54fc87512e2 0x2a7a2f1cc9d0abe 0x206254fcc9d0abe)) (q (w 0x484078887716c6 0x1a1263bc0c7119a 0x32de3478cb5864e 0x46441b8b491106) (w 0x127443b8b350a26 0x19044408c770292 0x21b464e85e3153e 0x1ebc44045e3804e)))) (q (q (q (w 0x178c54fc5c10baa 0x9c436816f10e6 0x5bc54f88728bc7 0x1a0263bc02710da) (w 0xc9c1af4cb998fe 0x2d761ce8b5c9977 0x1ea465ec9351239 0x32fe29884610ca2)) (q (w 0xf0c068839f0d3d 0x1d844c48a6908ea 0x118400b89270eba 0x190443d8377119a) (w 0xb3c322870710d6 0x134099886f10a6 0x20dc65f88810a62 0x5bc43985e30232))) (q (q (w 0x21cc54f8c97004e 0xb3e013886d02de 0x33c06e839f0e09 0x13d45f283c50bfa) (w 0x20642238aa116c6 0x294c18087db04c2 0x21bc429887f1642 0x28d43d5893910fa)) (q (w 0x2b7a34fc6510f66 0x21ac5bf8819163e 0xa14230887f0d3e 0x1eac4c4868f1976) (w 0xc9c1ad469f8ca2 0x2204439868f0d3e 0x13464e816f0c82 0x31dc013886d0bc6))))) (q (q (q (q (w 0x1f6a382c2cf1106 0x1a7c2fa8ab71542 0x327443f8cbb050a 0x21b434785e3009a) (w 0xb3c4418c77004e 0x1c1443d816f10e6 0x22042f087ae8d3f 0x21b40b787050d3e)) (q (w 0x107c247469f804e 0x32ec057845d0e0b 0x150c2ca85910806 0x1a3c34f8877093a) (w 0x32740b782cf1106 0x2be2f1802710da 0xb3e218839d0789 0xb3a34fc68f0b2a))) (q (q (w 0x3439e42cf809a 0x24b428088590026 0x1a7c29e8547059e 0x1ecc51a804d10fe) (w 0x31dc09088770ca2 0x21b464e816f10e6 0x25c443a85e3004e 0x1bb2013c55f015e)) (q (w 0xc6418b8b2705e2 0x14c45c484d9113e 0x5c016883708fe 0x214c0a088cd0232) (w 0x251c49a887d10de 0x32a42e686510f52 0x178c0b7887310ee 0x157c057897110ea)))) (q (q (q (w 0x48444080271106 0x9e05788750c86 0x1d04323894110f5 0x12141cc863508ce) (w 0x1dbc49a8489113e 0x11140d084d90ad6 0x21cc3ed847f0a3e 0x1c4034802d106e)) (q (w 0x233408c8877002e 0x21f443788530242 0x1ce40a4802710f2 0x2be49a8484805b) (w 0xe74244416f8ede 0x15ba2b5c935059f 0x147c64f45e39276 0x1c1e09088770d3f))) (q (q (w 0x121239cc2eb194d 0x309433a48598c6a 0x15b2496c2eb0bea 0x31e42b8416f82de) (w 0x2a7e28f8c9692e3 0x31ea550c51f1665 0x173c63d4ab789de 0x2a7c323887b09de)) (q (w 0x20dc0e888190322 0x282c3e64b21838a 0x13bc17989250cb6 0xb1c590886c9417) (w 0x21e401686431102 0x18d4545402d804e 0x71440c883716fe 0x18d45174b2183a2)))))) (q (q (q (q (q (w 0x1dc44c48b7f05e6 0x194263bc4e70ada 0x118424184710776 0x324c439812110ee) (w 0x275c5908c771032 0x1dbc3b98989126a 0x1c1c273856d0ee2 0xb443a802710f2)) (q (w 0x9f613e82148777 0x1c1e2ea844312e1 0x3c4590c0690291 0x65c0d088190fb6) (w 0x6444668119106e 0x9c43c83bb1927 0xb0c08e827c8777 0x5ba64bc68d14f2))) (q (q (w 0x48443b8a8108c2 0x22046498c9709ce 0x21d401388790776 0xad449543bb805a) (w 0x324c32d84e7145e 0x1494185802d10ea 0x9c43c8325106e 0xeee1dd83271106)) (q (w 0x110c495c39d14fd 0x327665e876e992f 0x1dc4653c93913d5 0x139c320887b0ada) (w 0x32f635e8b969953 0xb443a82eb1951 0x21e40d182c71102 0x2a7c1dd886d004e)))) (q (q (q (w 0xb664f802710f2 0x2b7a1ddc2b508e5 0x20a54fc303169a 0x147c0b74b4d8d7a) (w 0x21dc41b8461193f 0x324e09081191926 0x32a6145844914bd 0x9c43c84e71925)) (q (w 0x147c4954c9390ea 0xe6c2dc492b8886 0x29742b94cbf8c16 0x31e453b4cc18c5e) (w 0x21dc28f892694ef 0x330e08b811f106e 0x324a662cc790ae5 0xb6016886b0c96))) (q (q (w 0x5ba649c0430291 0x33265178cc78c6a 0xe7448e8ba10b71 0x333634f88789997) (w 0x10343024ccf804e 0x1284667887699a3 0x171459a4ccf805a 0x21d4667864910f6)) (q (w 0x21dc25b8881095a 0xf42667c02d0942 0x15a42e083710862 0x26243b78b3508e2) (w 0x20dc3ae89350a3e 0x19408b804b1986 0x1c841c0406588c2 0x289433a4cc38d36))))) (q (q (q (q (w 0x12846668876944b 0xa4c21580a4999b 0x10c405980bb07a2 0x11c42b4808706e2) (w 0x26243b788190fb6 0x24d406f85c10342 0x5bc59a88370eba 0x1c408c848515ba)) (q (w 0x21d42308065119a 0x22042508877095a 0x2882032c86b096e 0x15b440c87711312) (w 0x3334032819103a2 0x128443b846110f2 0x19643584ad10ea 0x275c666c5c90ca1))) (q (q (w 0x1ea46664cd38ee6 0x21b4273806499ab 0x2204667886b058e 0x21e425684b710ea) (w 0x15a2032c02d004e 0x20dc667c51f18f2 0x110c090811910ee 0x22042ea802710f2)) (q (w 0x1d0266bc06510e6 0x122400b8399113e 0x21f44378853119a 0x1ea449a81190a22) (w 0x21d424b88770ca2 0x335c27384dd09d6 0x17540138879005a 0x144603288731102)))) (q (q (q (w 0x139c437cc9d0ad1 0x21dc43a869f08c2 0x110c28884a3095e 0x21cc016802710f2) (w 0x2bd448e402780ca 0x18243b1867e805b 0x147c2b84065923a 0x1ea432845118346)) (q (w 0x1a7e2e98b928cff 0x15a431983bf0b79 0x296c3c7876f0ce2 0x1d743b089351272) (w 0xe742738461123a 0x9fe13f8b5a877f 0xf2a057c635015d 0xf2e1658881058a))) (q (q (w 0x186244fc0270ff2 0xddc5c748cd885a 0x1fe41648ca095eb 0x21d46528b8f804e) (w 0x12410a4b9389ce 0x1a3453c8b3d04fe 0x31ea64ec89f10da 0x4b441b8ca1833a)) (q (w 0x21d45c98b3510ee 0x1fe464e8881171e 0x327444085c5004e 0x32762e78c789727) (w 0x28da652c2e113d5 0x21ea17dc2fb172a 0x33665c98cd78c82 0x2e3e2738b8f10e9))))))))) (q (q (q (q (q (q (q (q (w 0x336444082c91961 0x9c3fc8b9310f6 0x30c024873c9727 0x28642b64cb18586) (w 0x1f4c0ce8c509433 0xc2c1928925106e 0x1944310856898a3 0x24e44eb87770cda)) (q (w 0x196c3e687cf0fa6 0x33665c98883171e 0x157c0c8869306b5 0x220c4408b8f18a2) (w 0x1fe444f886d1726 0x186c3284c51804e 0x24fc2b6877313ae 0x2e3c66c867918a2))) (q (q (w 0x22045c988830cb6 0x2e3c0d38a2e8c37 0xb8418088190cb6 0x2204164886b0c36) (w 0x227c43680270ff2 0x315a30dcb931106 0x2e4c441889f8cb6 0x314606d8472971f)) (q (w 0x12ea66cc60f0cf1 0x260c2dc4cdb8c86 0x21d266fc48919bb 0x186c670c64309ce) (w 0x251c55e4b8f971e 0x15c4672c76f19c7 0xd82674c44319cf 0x1eea675c1d5172a)))) (q (q (q (w 0x196c2b3866d19c6 0x26b64d686288acf 0x24f2671c609157a 0x291432d856719c2) (w 0x2e4c441861b171e 0x2916170869c8acf 0x159e30d86410acd 0x2b7a17dc2fb1645)) (q (w 0xcb41ad868704ee 0x21b230dca37037e 0x9c3fc83cb8796 0x2e3e19886849647) (w 0x2c725bccb791931 0x17d42e18599161a 0x14940968836961b 0xd5a540c8831502))) (q (q (w 0x1a125c9c1c9172a 0x149441b4c998d1a 0x338619383251106 0x2cf4670827d0d11) (w 0x2c8c2b38a810a26 0x2c8c5408b3d0092 0x7bc5c645678ace 0x31c3d582bf1503)) (q (w 0x173c2fa8c950ca2 0x19444f4866c9647 0x21dc56d88830cb6 0x21d42b388791646) (w 0x21ec2e785f50c96 0x27a632288810c92 0x2cfc298812f10ed 0xc9c1928883106e))))) (q (q (q (q (w 0x3ac658873d0616 0x20640ec8b8b01fa 0x173c4f484d909ea 0x192443d856710f2) (w 0x1914440864b10ea 0x220c3478a7893d3 0x9fc27a85c5164e 0xb841808a531032)) (q (w 0x220443d887513d2 0x21fc32286490c96 0x2d724f4c56710f2 0x1645a54b2380b2) (w 0x24d44ed8aae9697 0x2abc39983c4955f 0x32c6025848e96bb 0x196c27a82f31295))) (q (q (w 0xf1c50087ce9297 0x16422385d1124a 0x20641818ceb0fb6 0x190c43a83771296) (w 0x22042b388790d22 0xc9c441830b0592 0xc8c43f831d0482 0x9c3fc89e910d6)) (q (w 0x7641428b048fb7 0x17044a58819153a 0x21cc25886590bea 0x190c43a887f0fb6) (w 0x22042b388790d22 0xc9c441830b0592 0x9c3fc89e910d6 0x12144fe8abc8fb7)))) (q (q (q (w 0x1f6c66b494b88c2 0x27a443582c91102 0x19ea3edc0270ff2 0x17043048bb7132e) (w 0x21ec24783970cb6 0x1a4418586590c82 0x20dc29888770936 0x22041938883064a)) (q (w 0x1fe44f4886b0592 0x144c2b38879004e 0x76457847db8fb6 0x2bc6587847493fb) (w 0x8ec13c8ad5163d 0xb0c0248215046a 0x22042b388790d22 0x1fe44f4886b0592))) (q (q (w 0x249a13cc7db004e 0x1adc23a45678a26 0x9e41e546b788c2 0x2bd2013c0270ff2) (w 0x328c3dd427989ea 0x1aac23a43cb8cb6 0x27a61bb84788fb7 0x2b562cc85c30b51)) (q (w 0x137428a846702dd 0x28ac49d86749947 0x11ca66bc4eb0bf6 0x2f42264c4c50992) (w 0x338646185cf15f2 0xd841ad82dd1375 0x33ae348859085bb 0x1bc4fb4ced83be)))))) (q (q (q (q (q (w 0x33c60d3857299df 0x2faa679c5dd0761 0x13a423c4cf589ce 0x12d46764cf781aa) (w 0x33e60d08a3899db 0x33ee28f819702dd 0x33f607f838d08fd 0x163a100c201057d)) (q (w 0x16aa67fc541089a 0xb7415f4bf997f2 0x2fe65fc865085bb 0x1652680c6dd03ed) (w 0x2b0c2d34d0388a2 0x34164c48cf69587 0x15b2683c1a30ad9 0x181c2dc4d09833a))) (q (q (w 0x343633385a69a17 0x343e2d389310c51 0x17441e08a6717a1 0x34461b283671186) (w 0xd5a689c1b11471 0x114c2c74d15863e 0x346618082009a2f 0x181268dc5c50ca1)) (q (w 0x7740a4425d84ba 0x108421186869a3b 0x28ce1768a329a3f 0x348614584470c5d) (w 0x16e43c88a3518d1 0xdac1b386090b96 0x31043ae4c699166 0x349628f856c9a47)))) (q (q (q (w 0x5d2693c3b1091d 0x11c2694c1d101e6 0x34b62738d2b93c2 0x3352697c1191079) (w 0xda41b38487126a 0x233a66ac1211176 0x121a66accd50c82 0x48445d87798ef2)) (q (w 0x164a698c36906ce 0x34ce26c85130862 0x170c5e889bf19e9 0x190c45b4cf59186) (w 0x1de267accd519ea 0xd9c67a88cf0b9e 0x33d666a88c306d2 0x194269ac2b10c7d))) (q (q (w 0x34e65b68d379832 0x33d667a81211175 0x34be4a38b811a5d 0x22ca5e8c5c117a1) (w 0x52458c804d0786 0x34ee1b2836703a6 0xda406f84f508ed 0x3c469d4d3d86ca)) (q (w 0x44c1b18d3d103e 0x1e1451a89cb023a 0x22fc25a85c117a2 0x19144438cd519ea) (w 0x1eea3c2c643116e 0xbac32d8b1d1a5e 0x1ebc345889d11a6 0x191444387850cb2))))) (q (q (q (q (w 0x230c25a81211176 0x1e1667a88bf19aa 0x233c66a85cf1185 0x34c44674bd18f0a) (w 0x156a3c2cbd10f0a 0x65c55b4bd187be 0x33d62a1868099ab 0xb7a0afc15f05bd)) (q (w 0xc0440f415b82b6 0x34c603982249a5f 0x2ce269dc06d079d 0x3c43a243338666) (w 0xa3c4d44d3d81ca 0xd423d83949353 0x28840cb8a28872b 0x13141ec447b89d2))) (q (q (w 0x196c49f43fd87fa 0x9ac1074a2989ce 0x169a69fc5b90b7a 0xf026a0c5f515f2) (w 0x17ec21e866d07ee 0x139c32d8c549a87 0x32fe2e58cbe9a8b 0x351e0da81a30fb1)) (q (w 0x1aa24fcc1b313f1 0x296a6a4c0d101c2 0x4c3b64d4b89ce 0x3536407800d0022) (w 0x8826a7c3310d05 0x27b26a8c0330052 0x5224f6c65b05e6 0x18626a9c07b095a)))) (q (q (q (w 0xd6a6aac281085e 0x2a7e193868f153e 0x214a6abc763124d 0x139c0b74d598bb2) (w 0x11843db4d5b88c2 0x2dbc4c184888f6f 0x17744294d5d873a 0x358612982209abf)) (q (w 0x1ac643186b110b5 0x358e0f385d90bba 0x31ba6b2c4431405 0x110c4374d678646) (w 0x7a41ce85bc90df 0x35ae4ed8d6983da 0x217a6b6c1210fed 0x2b3c3364d6f8242))) (q (q (w 0x2b3e43185f5178e 0x7b40f486090b75 0x218c2fa8bc69ae3 0x35d6325885c9ae7) (w 0x218c2fa8af9178d 0x219c2e088530bb6 0x84c3974af98c8a 0x218c1bb8bf8978f)) (q (w 0x17040f681e70c92 0x19144338af910b6 0xb2c3fb4af99aea 0x35d628f8b3497f3) (w 0x35de08e81130e5d 0x13d459a851318e9 0x29545a4881710d2 0xb8416082110b8a))))))) (q (q (q (q (q (q (w 0x1bc42e82bf044a 0x20d432580f703fe 0x48408c8d7710be 0x218c57c886503d2) (w 0x2d2632288670c92 0x35e60ff80290449 0x1cbc02182bd0449 0x30c57c82c11af2)) (q (w 0x17d45c687aa857b 0x19242e488630ca2 0x3f442e881709ea 0xb0c024872f0c96) (w 0x219c0f380c3057a 0x2d245fc42bd8c8a 0x4c2397c64510ce 0x2f1a57cc213018a))) (q (q (w 0xc7416f82c3018a 0xafc0ff81f90482 0x215c15e886514a6 0x1cbc42b8d670e5e) (w 0x1a242898b32857b 0xaf615e88528e5f 0x35a24cdc99b0909 0x3dc15f4b499a6e)) (q (w 0x2dee5bd85ba978f 0x2fe630385130d0d 0x2b3a6bdc5131579 0x27746b44d599ab2) (w 0x214c2ec88630bea 0x79c2e08d5f10b6 0x147455e49dd83da 0x147433c4d5f8cb6)))) (q (q (q (w 0x13bc2b94d698cb6 0x35fe27389449afb 0x34526c0c4450ae5 0xbcc40b4d15838a) (w 0x7ac06380f50576 0x360e15e885503ce 0x205c0e88d5310a5 0x215417582f310ae)) (q (w 0x217437f8d83057a 0xe346bb4d8590b6 0x27c46c3c4ad08fe 0x361437f8d831272) (w 0x12224f8c85d10b6 0x17345a44d85926a 0x362632188669693 0x27c64f8885d1692))) (q (q (w 0x362e2e085d91ae5 0x363615e82c510a9 0x190c6c7c2c910cd 0x1fdc15e885510ba) (w 0x67469249f193e2 0xaf416388549a4b 0x218426c8c9e9b23 0x7140ef8d87106a)) (q (w 0xb243fb8d530322 0x215c31a82bd10aa 0xb243fb4d879b22 0x21546c38d831b27) (w 0x361e4298d89057a 0x361c42d85cd1b11 0x36560fd82289b0f 0x1bc11482031ae5))))) (q (q (q (q (w 0x334401c4d979aee 0x35cc1c982030b62 0x35dc0378d97052a 0xb2442987f71b06) (w 0x24bc6c382bd10aa 0x190c4338d9110ae 0x334637f885d13e2 0x2d2442d85db1ae5)) (q (w 0x219c4978d8710a6 0x1bfc42e89f10c86 0x2e2441a46ff99a2 0xc2c193832510d2) (w 0x1bfc3d58ccc93e3 0x357a37fc85d1b12 0x12dc3584b498f9a 0x21a434686590c82))) (q (q (w 0x1ebc43084e71692 0x1a12358c6ff03ce 0x144c28f88610d1e 0x1d7408c8927106a) (w 0xb1c42b83270dfe 0x16c25a4c2bd10aa 0x168c4318d770406 0x33462f983710b82)) (q (w 0x334408c8d751069 0x11cc23882b50cea 0x205c54f886109ce 0x2d244c4893916fe) (w 0x215c37f846110ca 0xaf442a8853058e 0x249c29888349693 0x196c31f875d0232)))) (q (q (q (w 0x7b40f58b4910d2 0x31da5a4c6ff08c2 0x218441a88170a3e 0x6440ef81c503a2) (w 0xb1c42b8b4919a3 0x2d2637f82bd10aa 0x334615e8cd110a9 0xbcc06f84f51511)) (q (w 0xaf442a81e703d6 0x79c0f58a889ae7 0xefa544c2bd10aa 0x52425a88610a3e) (w 0x35dc08c806f106a 0x31c54a885b03d2 0x219c37f8cd11512 0x1d5c42d43bf9692))) (q (q (w 0x17642ee886910c6 0x139c43087af153e 0x219c0f38865077e 0x35cc40b8cd11692) (w 0x1df46c543bf8dfe 0x19a443087a30f5e 0x19a60f681eb09ce 0x358c35889890775)) (q (w 0xaf442a83bf0cd2 0x2d2443386ff08c2 0x1df46b5885a8777 0xefe2e08d8b0bba) (w 0x19621ddc3bb10a5 0x1904433466993ba 0x316443146b19692 0x12dc430885b0d62)))))) (q (q (q (q (q (w 0x1bfc0f38669096a 0x3162334cb4910ce 0x1d5c43446b183ce 0x79c35888610d16) (w 0xbac5a488670dfe 0xaf442a83bb10ae 0x1eec58e46b18cd2 0x1a2c434865b0f46)) (q (w 0x20d23abc1ed03d6 0x2a540c881bb193e 0x35cc063881710a6 0x1d5c43084e71512) (w 0xbac23086b110b6 0xeec42b82bd10aa 0x19a437f8b4910ce 0xeec32088628777))) (q (q (w 0x215a1ddcb4910ce 0x2154348875705d6 0x199c2d64669857a 0x1ad43d187830576) (w 0x11d43ac874f0eaa 0x21540f681e703d6 0x159c34245ad857a 0x196c43489f10d1a)) (q (w 0x7ac49a89470f46 0x215c37f846103da 0x159e15e885505d6 0x19a4358c4b10cb1) (w 0x1ad42b382ba8cd3 0x139c23987590e9e 0xddc42d866910c2 0x218c42983bf0b5a)))) (q (q (q (w 0x11840f381eb0c82 0x1fdc15e885501b6 0x1fdc6c786ff0776 0x7ae15e88550776) (w 0x2f021ddc4b31525 0xb841ac43bf89ca 0x10842cb44e5850a 0x16b66c68d6c8acf)) (q (w 0xf4a334c1eb10be 0xb146b646ff872e 0x196c2738d588eaf 0x1a34348886910c2) (w 0x1fde321885d0b82 0x217c3fb875710ad 0x1d5e15e885503d6 0x35c43038a7910d1))) (q (q (w 0x362c3be89db0b76 0x1d5c334885710a6 0x7a60f681e90b82 0x196c27385c3159d) (w 0x1a34348886910c2 0x1904431864310ba 0x218462c885a83db 0x7b432c849b093e)) (q (w 0x217c0f3864110c6 0x7a4321885d03d6 0x79c2d6885683cf 0x25fa0f3c1eb10be) (w 0x1bc0a441e98892 0x364c0f58d6e83db 0xaf442a81e710ce 0x7ae4cb8abc83cf))))) (q (q (q (q (w 0x97215ec7850ffd 0x10241ca425d881a 0x10262e28b6c872b 0xaf2206c5c516bd) (w 0x126467f45ad8592 0x1d5e1808d288cd3 0x1a921fec5e707f9 0x170c5db40cd819a)) (q (w 0x1e162e888708d4b 0x309a3fbc4f118c9 0x74454f47ff87e6 0x20d62e78d40902f) (w 0x2ed2429c245181d 0x2c08748558ba2 0x13c460e41098212 0x19628e8064821f))) (q (q (w 0x215e1e980351895 0x216e44080790fdd 0x332a42ecd3508e9 0x330a42fc78b0eba) (w 0x11a4243486183ce 0x17641114863873a 0x19c451f8abe90cb 0x2892433c6370c7a)) (q (w 0x16e2434c4430bea 0x25fe2cc8871873a 0x121a4eec90d1821 0x18e44ec49f1873e) (w 0x2a4e01d820e9513 0x2a7e03182130449 0x17d45158b8d0ee1 0x1bac3b58536959f)))) (q (q (q (w 0x1dae31c8c608a6f 0x21841ec84df08e1 0x11c25a4c1e70d52 0x24e44c484f11486) (w 0x2c8607b8b209487 0x2db625481df0291 0x13bc22281ab1989 0x149428f88fe976b)) (q (w 0x211428e8850976f 0x18e42424bb7976e 0x303e4b984889783 0x474608c1130f25) (w 0x284e5098b1c983b 0x4400680130f49 0x159c2c84c278fda 0x15a44b989268acf))) (q (q (w 0xde4503497389ce 0x19ac2fd847308f2 0x9ac3174c5983ce 0xcb45704c6584c6) (w 0x330e1768670993f 0x19e2665c38d1a75 0x266a668c6610a4e 0x14a4242499b8a62)) (q (w 0x149c29689b299ff 0x11440064d2983ce 0xfcc2b64d3b88ae 0x79c5604d418ae2) (w 0x2bce0f38af29583 0x1a34dc1e70d35 0x79c503400783ce 0x1aa60f386a8940f)))))))) (q (q (q (q (q (q (q (w 0x1a9a350c1e70d41 0x79c37746a783ce 0x1bc60f386f08ddf 0x1b12376c1e70dd9) (w 0x79c11946c583ce 0xb560f382d48467 0x35224d9c1e71365 0x13442ac41e783ce)) (q (w 0x356621989b29a93 0x23f26b1c1211021 0x201a6b5c811092e 0x35ae6b58495095e) (w 0x35b64d983750b4d 0x35be47384a31009 0x35c607280f111a1 0x35ba6b9c12111f9))) (q (q (w 0x8a26b5c64f1ad6 0x20126b7c5dd00f6 0x35de3218d7589ce 0x2dea6c1c1130e85) (w 0x2dee2cc86090b86 0x16e02d869b0d71 0x1ae637686e3041d 0x31326c3c4430c5d)) (q (w 0x200226dc51509b6 0x443c94d8999de 0x362e4828013001a 0x363628e8b3b1ad1) (w 0x30e26c7c6a907b1 0x110c5c24c39835a 0x89c01582229b23 0x36c06988248447)))) (q (q (q (w 0x1ba43b484f89b27 0x81e10385b089f3 0x183c33c84130c51 0x1ec43cd87a9128e) (w 0x365e1cc84828ed3 0x366628d85150e81 0x363a6cdc3310d11 0x3740678d9d86e6)) (q (w 0xe642308ab308e2 0x139c6834d9f873e 0x3e4256847e9b43 0xa41e74da3871a) (w 0x24626d2c38d08fe 0x16c44864da7864e 0x36ae324890c9b53 0x246461d832d0ab1))) (q (q (w 0x1c4a6d6c3eb07ce 0x44c3894daf823e 0x30c0a44db1823a 0x13d42fa86729b67) (w 0x1946d6467385e6 0x23846c588fb08c2 0x12dc25a84a311de 0xfac1f383e1095e)) (q (w 0x2e7c48c40658616 0x36b632d8942973f 0xc9c48c8db58616 0xb2444b4db79662) (w 0x277e30489de9b73 0x369a6dbc5c91b6d 0x170c185828513be 0x36ee320890c9b4f))))) (q (q (q (q (w 0x369e6db89151b4e 0x36de2d8837108f1 0x24626d7cdb31b5d 0x1364338865b0d06) (w 0x36f61ad82e10be2 0x64449c86a306b5 0x14746b48d450f9a 0x1a8e47d84e70cb6)) (q (w 0x1ac26dfc5fd1365 0x1a3434146b18bae 0x370e1cb86a49b83 0x1eb26e2c0f916d9) (w 0x1a3c6c585f50892 0xa6c61382850d06 0x21fc1f083eb07ce 0x369c6e089150b92))) (q (q (w 0x17c434147ad8be2 0x12843e58dae9b8f 0x1c1c47085db00f6 0x144c2aa884d0342) (w 0x15623e5c5f10d12 0x24343e586890232 0x362c2f88dc1122a 0xf9c6138dc70d1e)) (q (w 0x15c23e5c3e107d6 0x19443d9877714c2 0x11243e58d4d0362 0xd543478d8b08be) (w 0xf9c14d8c271b8e 0x172443f83e107d6 0x17c46d38dc1122a 0x83416147ad8f5a)))) (q (q (q (w 0x36be07c81488f97 0x36c45aa806f11de 0x2d565aa88ee9b8f 0xf6412582d10de1) (w 0x31842d48b1d197e 0x24bc49c89db098a 0x1e5c3ca8c8704d2 0x166458089df0bea)) (q (w 0x111c4ee8ac50c5e 0x196447085c10bb2 0xfac1f383e1130a 0x196c30488c90bca) (w 0xb4426289b29b93 0x9a433685a90496 0x17d46308b1d197e 0x23242f285991602))) (q (q (w 0xf026e5c5cb0cb6 0x372c4ee4dcd873a 0x276c4a3867b0c82 0x1e5c3ca892f1272) (w 0x172c2238ac50c5e 0x18241f583e707c2 0x1a8c4774dcb8cb6 0x12c4255849f1b16)) (q (w 0xf846e48dcb11c2 0x1a8e30483eb07ce 0x21340e68dbd0b25 0x241424c88fb1336) (w 0x25f428984310892 0x24d44a3879b157a 0x1eac3d487b11272 0x245432d86090ca2)))))) (q (q (q (q (q (w 0x76428745938d46 0x2414323858d0b2a 0x17d42188449121a 0x2af45b2897d0a26) (w 0x1ea43d889470f36 0x196c30483eb07c2 0x24542e485930ca2 0x309c3d689190d46)) (q (w 0xf841f583e70536 0x164e1428da710fe 0x25f43cc89d71635 0x24542c988e1088e) (w 0x309c6d382850d46 0xf841f583e70536 0x1eb448c887f0c12 0x149401a894e8b27))) (q (q (w 0x12dc56283d70a3a 0x11242ee807b152a 0x372c6c5845f11c2 0xfac1f38c270d22) (w 0x1c4a351c60907c2 0x36cc1eb804b006a 0x1ec1dd84b307aa 0x111c48688e10bb6)) (q (w 0x2d944be85f50862 0x1a4c32887b10f36 0xf9c61386a3122a 0x246430483e107d6) (w 0x243432089148d47 0x1a8c3ccc5c30b92 0x1eb443f829b050a 0x23ba1aac59306aa)))) (q (q (q (w 0x1ddc321857309ce 0x11240d8862f0f3e 0xf9c1f086911b16 0x1a8e3cc860907d6) (w 0x17d448686491b71 0x19443d8879b16ca 0x24643cc86a3122a 0x1eb42c983551a9a)) (q (w 0xa1443f829b184e 0xd561f583e707c2 0x1c4a1f0c49b0cb1 0x2d5a2c9c0e701ee) (w 0x23ba351c2e10cb6 0x1eb6230879f8c96 0x17bc1b883771b51 0x1a2419c884c8bdf))) (q (q (w 0x253e2f885130a3e 0x4844cdc2cb101d 0x309e08c899a958b 0x369e14284310c61) (w 0xd546d4c2c71159 0x2c7431a872e9b73 0x1eac49c88fb0be2 0xeea6dec5c50ca2)) (q (w 0x36c448288e11af2 0x21343d681a31956 0xb2c0c8880f0672 0xa146de830b0692) (w 0x36e444b8355115a 0x24d43da871d11f6 0x35e62e286510f52 0x8fc11e8c270675))))) (q (q (q (q (w 0x35e41618355115a 0x16a41be81f4984f 0x248c6d8899a9af3 0xd5445682ef105e) (w 0x36ac61382e1112e 0x16a2613cdb9112e 0x309a6dcc24b049e 0x309e1aa88ad158a)) (q (w 0x17146dec6471219 0x372e2f88cf49b93 0x369a6e7c26d1365 0x203a6d3c3d70f36) (w 0x12d444b8dd1858a 0x374e45689790c8a 0x22b41628645112d 0x309c48a83551bab))) (q (q (w 0x68c08c884c9baf 0x11841ce894f132a 0x23bc47d88e109ce 0x203c32184a3096e) (w 0x22b46e989051bae 0x253e613891506aa 0x1f0c03a8da711c1 0x19d4407837106ee)) (q (w 0xbac2cc84e7125a 0x23bc2e185f5058a 0x190c1508897121a 0x8f411c86450c82) (w 0xd544568dd3120a 0x253e6138915129e 0x309e0bb802f02e9 0xcea4efc5c313bd)))) (q (q (q (w 0x8fc11e82c30232 0x253c1aa8dd7101e 0x128403b83d48677 0x4640908558929f) (w 0xb26d3c3eb07ce 0xcec43f402d873a 0x203c6d386808677 0xd5445685f10596)) (q (w 0x6344264dd38abe 0x1a0434188ad0346 0x30d20c6c3550be2 0x6342b887750f36) (w 0x238434085130886 0x24542ec85dd121a 0xa142f8887f1ba6 0x24320c6c33b0b82))) (q (q (w 0x1a626e9c5d90bea 0x63414e855f0bba 0x8f41aa82390676 0x6342af86989baf) (w 0x40423f4dd986aa 0x169c1758371112e 0x24bc41788ef0692 0x136427784e70e3a)) (q (w 0x297c2cc87a10f2e 0x195c6e9890d0c62 0x23842218dd90bb2 0x170445682851bae) (w 0x8e419d818d053a 0x1c4a080c23d06aa 0x374e6d9811719de 0x20bc6e986570d31))))))) (q (q (q (q (q (q (w 0x68c0d6880f109a 0x157c45681910366 0x374e6d386888caf 0x87c32b8b690201) (w 0x63411c823d053a 0x1bb2080c3550676 0x19b20c6c1f50dba 0x2ffc10fc65d09be)) (q (w 0x1d3439186eb0caf 0x941f884150896 0x1e6c2d485a70c62 0x1ec4497893913b6) (w 0x23242f287ab0f52 0x19442fa8599050a 0x17041db85db121a 0x192444b4723814e))) (q (q (w 0x177c3a6c8ad058e 0x2454150829d0e46 0xd5411e82390d16 0x1c8e08089050676) (w 0x23ba570c33915c1 0x1a043258513166a 0x22b42f882c7112e 0x23ec19d85c106aa)) (q (w 0x40448287231b96 0x298c30e897e97ff 0x24bc534878f0b4e 0x1184241875d0ec2) (w 0x23bc2cc839d06ee 0x1774321890d11c2 0x144c43f85c10bb2 0x23ec5ff89150d02)))) (q (q (q (w 0x40448287231b96 0x2132080c33b0be2 0x18aa391c315025a 0x21c44ed87950bea) (w 0x177447085c1050a 0x18242ec890d0b32 0x40448c833b10fe 0x23ec39189de97ff)) (q (w 0x21fc2ec890d17fe 0xcec1aa88ad050a 0x2d525ffc1011232 0x225c4078dd78c96) (w 0xcec2e082c70596 0xd544568bff122a 0x852080c1011232 0x22b2022c0450436))) (q (q (w 0xb210ac355158a 0x36f2016c93513b6 0x40410689db16de 0x173410a88fb0cfe) (w 0x12b44cd421591c2 0x86e1aa88ad042a 0x86c1e983711069 0xe5c11e8045042a)) (q (w 0x19443d489db0812 0x404106821d1b92 0x21fc323890d0b32 0x23ec1ce88e0842b) (w 0xf5210dc49d0966 0xa8414e8459043a 0x8f402283550472 0x4041068409072e))))) (q (q (q (q (w 0x23ec69b8b6e8543 0x171410688e10242 0x40416388971b56 0xa8219dc355115a) (w 0x36ac2e2833b1a6e 0xd5445682c7112e 0xa8410d8d388543 0xb1c44b8dab0b8a)) (q (w 0x4041068355115a 0xd5445689051336 0xcee1aa874c8543 0x1c4a33fc60d1365) (w 0x44407980390092 0x2134407882f015a 0x68c0d981ad0fda 0x17bc47083d1036a))) (q (q (w 0xe5c10b821511de 0x19443d489db0812 0xd5445682a10b8a 0x874106833b121a) (w 0xdc411e8101008a 0x18046e78348815b 0x19c433a80ad0cba 0x139c3fb8d4b17ea)) (q (w 0x84c2c982bf05c2 0xb2c10b8897101e 0x102420c8027058e 0x1c7449c89db16be) (w 0x19443da87ab0f52 0xa8419d890d0b8a 0x23242f2821511de 0x8341aa88ad050a)))) (q (q (q (w 0x191448a40ad8202 0x195448a4215815a 0x13d441742a1815a 0x1c4c47080f114fa) (w 0x5246d98857018e 0x23ec1da82a10c82 0x84c11e804507ce 0x40410e864311de)) (q (w 0x4840c880ad122a 0x24644bc8dd2808b 0x464160884d1346 0x22b414285f105d6) (w 0x225c080821d06aa 0x1140568915042a 0x245432a812111f6 0x2e7c48e4045815a))) (q (q (w 0x11c43a78935142a 0x139c230839d0bde 0x241447788fb11c2 0x12d425784a3096e) (w 0x24542f880450cb2 0x40410b821d015a 0x225c1aa88ad1ba2 0x19ba022c87f042a)) (q (w 0x64451840ad8cb6 0xe746e0835f1232 0x238403284e708c2 0x12dc48288ef11f6) (w 0x1143d784af0946 0x23ea032c6590be2 0x110c23088e1093e 0x196c2738c87149a)))))) (q (q (q (q (q (w 0x8561ce86b68203 0x126c47088fb06ee 0x170c08089050962 0x23bc48c85f501b6) (w 0x19043218a79121a 0x1944078645112e 0x2a8a032c6590be2 0x23ec47084e708c2)) (q (w 0x12d425184b7120a 0xb1417585f5101e 0x190c44b890d11de 0x19445686450c82) (w 0x18246c640658cb2 0x241434689190203 0x253a10bc0650d22 0x23843f689db1b86))) (q (q (w 0x10c422184490f76 0x85c4a9866d11f6 0x23bc2fa85c309ce 0x203c3208643121a) (w 0x1a4448286090cb6 0x85e032868d1232 0x7bc11ec5f515a9 0x31cc01f8a068543)) (q (w 0x276c3a986a516be 0x1f0421f8437149a 0x19b44a980db0f76 0x19142fa85c3112e) (w 0x23bc32084e7121a 0x196c30482170c86 0x1a343488919120a 0x85e03288c90bca)))) (q (q (q (w 0x238456a81ef1add 0x24b43e083770f02 0x17d42e185990cea 0x85c45682eb008a) (w 0x191444b80271b76 0xcee32188ef09ce 0x2bfc6d6820d16d1 0xd5658e87bb128e)) (q (w 0x1a2c48c85938cb6 0x22b4322889705d6 0x19419d8905042e 0x30fc3b840659b76) (w 0x17be35386e68677 0x157c34b46b79a7e 0x203c10b8dd48dcf 0xcec2b4406580ca))) (q (q (w 0x18e4438421786ee 0x1f3c4fd878d123a 0x339a19dc51d1ad2 0x20ba389c525033a) (w 0x139c10b474d89de 0x313c321851311de 0x176448685c107ce 0x1942ee88e10886)) (q (w 0x196c648867a842f 0xc9c6e0494f8c12 0xb444d949fb8be2 0x9a4604843d142b) (w 0x18a458e866d098a 0x32fc55e8dad0c56 0x251c3cb87c316be 0x1df4497878313b6))))) (q (q (w 0x190c47783770b4e 0x27ec48c86090cb6 0x243447085990bea 0x23242f285d90bba) (w 0x179643f80650b82 0x217a464c51d0ad1 0x24146e588fb08c2 0xddc2d3892f042e)) (w 0x23842e0864311de 0x24342fa85990bba 0x10bc0650bb2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(19,168),(22,15237479030928221741094),(34,1925297),(45,21763099804354644795244548),(50,16712032488),(74,61662338040781445480423556),(81,131401304367238),(86,208915732987964),(87,227057406296151),(90,7674638255618497020040),(96,15975249690491451768851),(102,15237379929192672763923),(119,959366236432547868),(128,69825498636373),(129,8560262140434175893637),(132,954862087519273109),(135,1711554781082427469),(173,855787295844049043),(174,999920078253432979),(175,855787295844065427),(183,3579091739247999860768),(195,940937193053034739880700846162),(198,32038674276312695781498884),(243,15089819494550180372486),(244,1932097572764385297),(245,197370861011038),(246,7969754636150751002757),(250,1315079681447600132),(251,1315106069726666756),(256,1031427680908943508),(259,8707908163811694452869),(260,125355601207437),(263,161631296610310),(266,391859901724917780),(267,1153061709051420841),(269,1058469622054068295),(271,208914457780309),(273,1044931881915957381),(281,1769972931565568044),(286,23891583012),(296,631420150497895528918162866324),(299,6383316631413488566420),(301,1067480668727222408),(302,1941645),(311,130870278536229392593764366),(316,12544240880419002884121),(317,53199193175658590463164552),(318,131402915176582),(319,1958063),(321,9445786914167115210897),(336,23892107365),(340,1819486138784964626),(350,548888),(359,188022797295689),(362,940867074248507772440150376476),(365,544759509646406076895413289100),(366,633896029395852145253445492884),(381,9445786914165638799505),(388,103915929854108),(399,1053948428495978655),(400,1148546560793501868),(404,1612349146718314566),(408,140203437580460),(409,1148521271623147677),(413,4685968447862351781961),(417,4685909891720541683777),(426,69827176472636),(433,80273342496835),(438,108311694327940),(439,109411205955716),(447,11953868503918762827780),(448,11953940561512800755716),(449,11953940565911115702276),(458,125359158239381),(468,12027664488512367419398),(471,70730204196258027646017668),(472,113263121064070),(473,117661167575174),(474,117661570228358),(477,8301940149613870915732),(479,1585320400853245984),(485,25569517630),(492,15053020595190753755202),(494,112709740839044),(496,1153058409375604951),(497,113809252466820),(500,120406322233476),(502,66526762426441),(510,15053034108739421585474),(512,8560262140434176327816),(516,1612355193830686758),(518,1612355194434920486),(522,1612345847780614223),(526,128452427041132916653998094),(531,122609909424262),(544,12986944727638081798161),(573,29319919496391666742583325),(612,1531276106215890964),(615,126035018123768025208995866),(621,29319808824936074953621524),(626,1153027620230111281),(636,2150173130585465956269840052797468),(645,123160135106716),(648,12986944724889504325663),(667,2555846082366163931527589801771038),(668,2555846082063747991168796903096350),(691,9445746396616225054880),(693,227055460081737),(713,8523653180),(719,124825612720333226129113125),(726,8120721461),(753,14056855885013754445856),(754,16712032449),(759,1328598175166021636),(770,15906472108),(780,16040706222),(781,77380661348778230601212061),(799,1878068121400131634),(811,940932356833184385908892803076),(820,8302025743298712903840),(825,257522057164249048368030130196),(831,274854728576339464525260996652),(845,1751936540138848260),(846,869298093987987615),(847,6678266345769281429577),(848,1787965337157812228),(849,1711471770773135389),(850,196821105025094),(851,1823994134176776196),(852,1842008532686258180),(853,13134568226422340083780),(854,229256362500188),(855,1391662868097105940),(856,1153058409174278345),(857,187473981046844),(858,3547445),(859,886396503815519383892395081732),(860,3910970977696532979718),(861,3252489),(862,3350797),(863,3350799),(864,3547409),(865,15384953880132746117139),(866,1751958533056086060),(867,1801471740275482642),(868,3350805),(872,3547417),(873,3350811),(874,1866192158128120523177374324523020),(875,3547421),(876,3350817),(878,3252517),(880,3350821),(881,3252519),(882,3285287),(883,141304291393633),(884,14352044320389790793794),(885,14499618272979467206722),(886,1783483730447679532),(887,1819512527466643500),(888,1842030525603495980),(889,14942340130748496445506),(892,124825649582289029129879566),(893,3187015),(895,8560262138234817019975),(896,125357748232264),(897,8412616116498780954676),(898,999917878962168015),(899,544988887534608416),(901,117268165960611931365933084),(905,4686022487208448221209),(909,240188780329896536974230421536),(910,3547457),(911,3252549),(913,1058464118455410751),(914,3252551),(915,3318085),(917,3318087),(919,77077802506362152267997266),(920,80273342496875),(923,3023177),(924,114861087413600143945506869),(925,15827774833589406449672),(926,92368775725188),(927,1026900988382969956),(928,14610298737421724516418),(929,900800198816596040),(930,954843394345042004),(931,864771401797632064),(932,1143994578694602878),(934,129203086041181),(936,1878051627853185044),(937,3449173),(939,8117436686676624883865),(941,2924887),(943,208915732987996),(945,3514711),(947,963850593599782998),(948,13909417055807135875151),(949,13134550210373355151433),(950,684627416702812184),(955,3514721),(956,544992735355617350),(959,126034501659974905484714052),(960,3449189),(961,3481957),(962,1657380193109024785),(964,3121511),(966,3449191),(967,3481959),(969,1008886589873487968),(972,1925225),(973,3481969),(974,810728206269186100),(975,15772065876),(977,1860053722890649650),(978,657604719426961424),(979,4021795574920931483652),(982,129204763680851),(983,1121523865665151129),(987,454911396825079844),(988,105563385004096),(990,140203706269855),(991,1117012568181407864),(996,3137845),(997,1556519),(1005,881516070650823149021578166292),(1008,13221699716),(1019,229254953082957),(1023,4501473983878291660877),(1024,136349710581880),(1035,9408893443612687442073),(1040,391859901724794909),(1050,66527232278596),(1055,711649014467035166),(1065,14021128834667986165805),(1066,3726571103049885032456),(1067,574473094970082794893888102536),(1068,188024743510103),(1069,1117003217701371920),(1070,8458606640825314068308624958464037),(1071,1030043493346199630818279309385),(1072,247610980104290664207699984388),(1073,188022327418899),(1074,9187509969790390550692),(1075,3394583748519655612436),(1076,3726679202635618680864),(1079,3579091739247999860809),(1080,13208364209916231737417),(1092,900818887359651892),(1103,572010485298987040),(1114,122407650373614628820762655),(1116,8560262138231931338884),(1118,8412670170691841892436),(1120,1026937271394050132),(1122,98966516015165),(1124,12987079838376689066064),(1125,4381527881579589086982023256965137),(1126,16040845486),(1128,1116972980930379896),(1130,98966315237428),(1166,1540282755446358089),(1167,1540284404713799759),(1168,99517413433477),(1169,846776247090651269),(1170,210015244501054),(1171,188022797295701),(1172,14021056779272367808580),(1173,436896997509955615),(1174,31435797993686593452908597),(1175,3416421),(1176,3023205),(1177,1148536666665377990),(1178,3383639),(1179,2810185),(1180,3416445),(1181,3121505),(1182,4501491996077509541968),(1183,4501491996077509541920),(1184,4501460470880117825568),(1185,210015244730430),(1186,1531274456680013844),(1187,3383679),(1188,3137917),(1189,572024229194293333),(1190,4685864854623413854237),(1191,69825766867004),(1192,3121521),(1193,4501501009324749324368),(1194,8006697641899207491636),(1195,977365239832674376),(1196,977347095474798616),(1197,1121515614495309896),(1198,977365239832772680),(1199,977347096280104984),(1200,8006697660041149349940),(1201,3137913),(1202,2810197),(1203,9150310206077084893214),(1204,1866130252360779871084523250941964),(1205,30528771438947013885296672),(1206,12950091770787864870978),(1207,869283249036984350),(1208,4464580493531580858400),(1209,436900846740611152),(1210,3137889),(1211,77077323035185857238147232),(1212,1148554809748234456),(1213,1855536379099480096),(1214,1657391190708453424),(1215,13208364209916433064009),(1216,1153061706769375391),(1217,2941271),(1218,1153058408301666473),(1219,13134550210373355077668),(1220,3416405),(1221,2892117),(1222,1049444274347475008),(1223,1049444273005068352),(1224,1873550777474744352),(1225,29319661241973535297241117),(1226,29319919527919614859722784),(1227,3137895),(1228,210015244632158),(1229,129202817802305),(1230,8006751703237483102272),(1231,9371923354684687646792),(1232,8006598580850152505374),(1233,38386604799000266108305439),(1234,549499634457215014),(1235,689132662241525788),(1236,1053948428160475305),(1237,8117540287063462060180),(1238,1724939137671037008),(1239,3023207),(1240,1607844447579144240),(1241,262470492037476332793191841836),(1242,136902620020788),(1243,968384434159108228),(1244,846776247359185044),(1245,1053947328648847525),(1246,977365239832690760),(1247,2924885),(1248,257522057164249056065618214932),(1249,7969952819276588228755),(1250,1026904286045216792),(1251,69825767112784),(1252,29319845709414273399390228),(1253,3514709),(1254,6641553030194527731764),(1255,7822144650911939199040),(1256,7895931627206777421888),(1257,725165861937872960),(1258,725165861937872926),(1259,3449209),(1260,4464580490782197825556),(1261,3383655),(1262,1026940575633997924),(1263,69825766866992),(1264,22885113960),(1265,7969862734086948462728),(1266,85837312131222542831747084),(1267,139648245465214),(1268,12544240884268099248148),(1269,208913988026428),(1270,1711437683899146269),(1271,53198639728292136364343429),(1272,1540278906820042759),(1273,869298093920936096),(1274,9482747966750613733440),(1275,7969714102104837128325),(1276,711652310518341665),(1278,42539859956989401428593370732172943521),(1279,1724930340168548422),(1280,3449161),(1281,257520848017045989606123896840),(1282,257520848090832965900962103304),(1283,262468981064678267941168398340),(1284,900825483422638105),(1285,4685909895567288737821),(1286,194071990337596),(1287,4501442453731889610784),(1288,11990861078954968186946),(1289,114861087431616193936982052),(1290,2150158270771006118244577354039340),(1291,2793801),(1292,38387896215219308503482400),(1293,1724931989905834064),(1294,3121495),(1295,1531278304836354068),(1296,12544222866021097578525),(1297,208915732856892),(1298,3984933619668022165536),(1299,8412616123095850721344),(1300,4685959436814605000736),(1301,1585320401322975264),(1302,12544200349122673680409),(1303,4501442454832206544928),(1305,208915397091373),(1306,3514697),(1307,9445786914166779666589),(1308,1585320401456857105),(1309,12544240884268099321929),(1310,810733700538114069),(1311,3121493),(1312,14021056770475804819476),(1313,1878068120527716429),(1314,869291495844470845),(1315,66497856896837421320347788),(1316,12101532540045925859396),(1317,4501419931885596278804),(1318,4501491993328126410772),(1319,1855542426279256084),(1320,13134635782615975370820),(1321,1053948428361834670),(1322,1053946228801650845),(1323,7084401004151520624668),(1324,208913383972924),(1325,1878051627853185084),(1326,3023201),(1327,32644834489262066062721056),(1328,140203706007647),(1329,12101519022650443767878),(1330,1148538865956675741),(1331,2924873),(1332,3481929),(1333,257515709381291294091886362632),(1334,109960827248721),(1335,864776896871931929),(1336,27808430166941764950327304),(1337,12544222866021097381908),(1338,869299192425062449),(1339,36573843403010710727557149),(1340,140754603065537),(1341,7121298999746992791697),(1342,414379000178745364),(1343,3579091736498750930976),(1344,15385327710792890228828),(1345,3579091736498281168928),(1346,1535784654316535844),(1347,62870046267194771252543621),(1348,4464580494630958309396),(1349,4501442454829589061661),(1350,208915397386332),(1351,208915396993069),(1352,14130777965448451899423),(1353,161631296610313),(1354,9187383865151929393300),(1355,864776894657568821),(1356,15200585535083281694788),(1357,235303676452956),(1358,572016533284044848),(1359,1044928033289609351),(1360,4464580493531111112735),(1361,32644723786275777512284220),(1362,15680218908594258329636),(1363,14093884496542821785631),(1364,4501419932985309233172),(1365,549486988999696413),(1366,1612349146718167110),(1367,1860047126223577158),(1368,1585320401457291296),(1369,1531271707766267924),(1370,1531271707766267929),(1371,4464580493531580465181),(1372,12101532526851584565256),(1373,5213094309532466471032427897823368),(1374,210015244730462),(1375,1531270608053313556),(1376,2150128559605231334346751075393563),(1377,14130692406402655993924),(1379,391859901724598292),(1380,117658348617861),(1381,66497856833787026402869393),(1382,77380070868302693309612176),(1383,31435797989182994160844832),(1384,196271013724220),(1385,4501460464281638633508),(1386,195720318328868),(1387,1013430327178879174),(1388,1117010914081538168),(1389,140202833797313),(1390,423388948346871828),(1391,1053948428361777309),(1392,140754602959007),(1393,1950076232515354632),(1394,4501388405037460594708),(1395,4685855845774556110868),(1396,197368176328774),(1397,4058752118411607195686),(1398,4685855845774556110873),(1399,99515734925349),(1400,267426484283635822124312592404),(1401,38387490355314592152240172),(1402,102762421323924269040902169),(1403,12654934849062871531528),(1404,7895967663704539095192),(1405,4058770142157039075366),(1406,1612380483202383970),(1407,69825766850598),(1408,69825766752294),(1409,1607845547359404080),(1410,9445786914166779674781),(1411,1612356293946572870),(1412,77379554481080115515695264),(1413,1535794550391144508),(1414,67076987781156),(1415,12581165904211053658180),(1416,703177750965524787600768081940),(1417,5760439563852157033776580529463316),(1418,77379554476576516559077533),(1419,104465484284057),(1420,7969898751339095335045),(1421,25233924169),(1422,208915397386300),(1423,140750441799840),(1424,7969808679346279424133),(1425,4685864848025203187729),(1426,544992735691169852),(1427,572023680109609020),(1428,1116978477548675157),(1429,207264250781766),(1430,9445881489758954578080),(1431,4686017987457447329821),(1432,25703686248),(1433,544992735825420370),(1434,544992735825420373),(1435,9445786914167584981137),(1436,855787295844065437),(1437,210562785665109),(1438,17114341542),(1439,572023680109625406),(1440,103366240837765),(1441,103366240018453),(1442,4686017987457581563935),(1443,881470134163100590107704205380),(1444,3791270980090854567143082680981641310079336452),(1445,12101532526851450413073),(1446,15089778950056423038980),(1447,25569468520),(1448,1914090322020597840),(1449,1153027618216861757),(1450,8670924561885655146600),(1451,1711434934314827805),(1452,1711467372256657437),(1453,16040575151),(1454,33249297354026786837020680),(1455,1612349146718314534),(1456,4464580486933705367572),(1457,4464580488033418321940),(1458,1657394489109315632),(1459,140202632265839),(1461,6493974569610130817105),(1462,8301994206003069091976),(1463,1612344197774909478),(1464,210562785665106),(1465,572004986935320607),(1466,572004986935386150),(1467,4685864854623078293529),(1468,12752109736),(1469,572012684321996838),(1470,31435797935134300738715668),(1471,1531270608053510173),(1472,1720444882482896927),(1473,140754602934335),(1474,2150183033198643116711202311913476),(1475,14315051745353585434628),(1476,1720444882482872351),(1477,564567155771003225575670390932),(1478,15385071003414905454628),(1479,1153061708044681388),(1480,12101532540045925842952),(1481,70729281746455554384191633),(1482,1053948428160475281),(1483,15053020599039849799746),(1484,64079746868077093224218708),(1485,13577299091390624038989),(1486,12986944727088862855199),(1488,140754602025055),(1489,202317321011248),(1490,3023129),(1491,8412584580857035210768),(1492,4685909895569302077472),(1493,136353871233054),(1494,106115690905630),(1495,77078171589914098054824056),(1496,124826092371712337643085874),(1497,1148536666665377993),(1498,4464580493530171154449),(1499,1144031963700273247),(1500,1612398076529279077),(1501,981897982156210240),(1502,62870636594536924620849285),(1503,62871559003799854209179781),(1504,188023132897367),(1505,14093884496543291498527),(1506,202317321011280),(1507,846776246755074181),(1508,13577290084190966644815),(1509,118210385412126),(1510,1657394489109315664),(1511,869283249304879120),(1512,9371954918370355814558),(1513,1585320400853270560),(1514,25502244924),(1515,208915732930620),(1516,14020552433291055759420),(1517,9150593972991958581408),(1518,15385052987366860038180),(1519,140203706269889),(1520,25502244956),(1521,208913383784507),(1522,208913383776285),(1523,136353871331448),(1524,1720444884831576111),(1525,186923151433795),(1526,140754602934431),(1527,1878068121601458226),(1528,208913383694381),(1529,15385052987366524493901),(1530,208913383825467),(1531,1612345847981678639),(1532,1153061705090981983),(1533,13208337185019731238982),(1534,108211847831765446487040032),(1536,1603340847951945796),(1537,210015244607582),(1538,107598235323386772811522116),(1539,115465402853049207104331808),(1541,114861087431616193937047612),(1542,108312969494662),(1543,194070111248454),(1544,1008890438164185184),(1545,95507501216557454743404572),(1546,1603340298196131908),(1547,1720444884026376251),(1548,3088743),(1549,1010265461440143035058914607136),(1550,123155571048544),(1551,981902380337037398),(1552,1153027620096835743),(1553,940942028239799860733904650276),(1554,14056905430107817787460),(1555,8117414157133615939717),(1556,4685909895569302061088),(1557,4685909894467642720287),(1558,122408425186410819356295234),(1559,119688342092277903713206338),(1560,8228216247351033626654),(1561,227057674731582),(1562,1657381844255637552),(1563,1008921229187940551),(1564,1585320401457127453),(1565,140753260757118),(1566,9445602263833278390417),(1567,15385052987366860038212),(1568,15385071003414905503812),(1569,107598382910851810973065293),(1570,1589821251701473300),(1571,208914457788507),(1572,972895730905194655),(1573,574473094970082794893887996036),(1574,29319919527918515347783700),(1575,140754602934478),(1576,12544200348022960726041),(1577,1612420065218306086),(1578,38387896273767753061204000),(1579,4686022487209388245024),(1580,56494400865974703510676314020347281414),(1581,1842000837849948164),(1582,1531270608053313561),(1583,13134550210374361784388),(1584,13134550210374361784393),(1585,12027664488512367419431),(1586,1657381842846081063),(1587,7084310912915574169664),(1588,109959686258755),(1589,7674638256168252850309),(1590,12986944721041146249247),(1591,12752117929),(1592,1148538315999994054),(1593,12544240884268098854917),(1594,631416522428840292863070142502),(1595,3579091735397427052573),(1596,23690420328),(1597,4464580493531580956704),(1598,1711434935858372661),(1599,131405062922374),(1600,1585320401457348681),(1601,4501491996077509025817),(1602,77379554490087314904653984),(1603,572016533284028496),(1604,103915594154037),(1605,229256362500156),(1606,1153061706165371054),(1607,9445881507354294861998),(1609,972865490711117959),(1610,4464580490782332067860),(1611,436900846740512800),(1612,1148554809076883646),(1613,7969898762884168753285),(1614,23690420325),(1615,1153061707440464031),(1616,36573843403010711197311001),(1617,53332421566496),(1618,208919893680220),(1619,229254953140284),(1620,32644834489262065055957009),(1621,188022327492681),(1622,544992735355617353),(1623,544992735355641929),(1624,122060287959175),(1625,267426484283608800525608779796),(1626,140754602934465),(1627,140202833854657),(1628,9445881505703483990150),(1629,1153061705292841120),(1630,9924825746548594450498),(1631,196819158687817),(1632,33249297399069380650074144),(1633,1711434934784630829),(1634,4464580493531446640672),(1635,4538335942979625869344),(1636,3579091739247999680544),(1637,65289853509024612403519621),(1638,3080313),(1639,36573843403009611350540319),(1640,1720444884026613847),(1641,2891897),(1642,4464580493531580456989),(1643,436891499952046112),(1644,1720444884831944783),(1645,9187487474335262245016),(1646,1544795152307732550),(1647,4058752124459726594118),(1648,15301812291),(1649,4686022493257373302864),(1650,194072326127710),(1651,4686022487209388146720),(1652,4686022487209388089376),(1653,75263934305763913476087968),(1654,9187491980684071280793),(1655,7969754636151019479173),(1656,12986944727638283100185),(1657,9187528000683587739782),(1658,1153061708313141463),(1659,12544222866020157857817),(1660,1585320401456848913),(1661,3579082729299630088221),(1662,8117540287063193264261),(1663,1540281106178916383),(1664,1787984030600568836),(1665,77379554490087314904318097),(1666,15385021453371428806681),(1667,12986944728738600329247),(1668,12986944728738600050713),(1669,1612420065218281542),(1670,107598936313174022259507261),(1671,33249445004552116728627268),(1672,125349694873667),(1673,1585320401456799761),(1674,70729281737441757120159897),(1675,68010268698602297154412704),(1676,8449478080004202143892),(1677,25233924197),(1678,8302007694811383079048),(1679,1153061706366836926),(1680,13577299091388744867857),(1681,12654952880505891864644),(1682,12986944727638752878617),(1683,8191327264457878995078),(1684,2576128491667288936085707345477676),(1685,4464580490782197825604),(1686,4464580493530976895044),(1687,869298644078583836),(1688,8560194566646207381637),(1689,9445746363622755115089),(1690,126035018141776923609833493),(1693,8634089656273022886021),(1694,7822126636516986896468),(1695,13209192872247667769350),(1696,1585320401457225760),(1697,114860054476998459374772294),(1698,4685968444013859741728),(1699,711647912471830561),(1700,8265145769249180598430),(1701,1878054376632254524),(1702,981897982155882520),(1703,1153061708313215148),(1704,792726454291046533),(1705,7859218291844841676948),(1706,1958031),(1707,235851553103957),(1708,17614238560735380151456110419145769004),(1709,436900846740611104),(1710,454915245249994790),(1711,210015244525655),(1712,6973648475517619568776),(1713,136353871233048),(1714,31435650392701960785756168),(1715,12953444521),(1716,1720444884026662999),(1717,1121515609998917656),(1718,32519615815150316170870776291770212797987491790892),(1719,9187383869000824160409),(1720,9150292209824074612856),(1721,136349710483542),(1722,954846690396577816),(1723,1121479876609286168),(1724,59156568543459506915619028903290896428),(1725,210021687222394),(1726,1585320400517333021),(1727,1531277205459083284),(1728,12986944727637813362705),(1729,900804047107293256),(1730,227055460081734),(1731,13577299091390355546160),(1732,74961370570743159851262072),(1733,1008926177124515936),(1735,262470492037476332790507159556),(1736,17614299425298071924046803258659323908),(1737,954848886466486293),(1738,8560081978854747472005),(1739,12617996332616565514313),(1740,119687567288493311217205314),(1741,1148548762568474796),(1742,17614096571487847391846150224063021060),(1743,56494339984085082945044353139148865565),(1744,12986944728738130567199),(1745,990909029500002437),(1746,66498890031625530464845957),(1747,129207650476185),(1748,129205502156853),(1750,25636626494),(1751,7969952794534355206277),(1752,15771836548),(1753,972865490711109768),(1754,25637150847),(1755,841870561897736514734740119572),(1756,13134550210374361653293),(1759,269902968419197943425664499758),(1760,1148554810150625470),(1761,196825937076325),(1762,8301994206003068993669),(1763,581897106694108076153393586280),(1766,12101532534548837507140),(1771,8670784950297206661224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c7431583411285 0x1e3c49c87950fa2 0x18242fa878b13b6 0xddc56143418cb6) (w 0x190c39188ef1b5a 0x18241a0897f11f6 0x17042fa82171232 0x177447085e5115a)) (q (w 0x1942ec890d0b32 0x169c53383c0842f 0x21fc32982168bcb 0x28fc51d406580ca) (w 0x27fc55e42178cda 0x18e43c688708e47 0x182455e87230f9e 0xddc23a487f873a))) (q (q (w 0x250e2f88a7891c3 0x2c9a4fdc4e70d3d 0x245417083010e9a 0x3246c7474d80ca) (w 0x27fe2908cd88193 0x19b2518c4590b1d 0x2e5a533c65d098a 0x2b0e2b6857109ba)) (q (w 0x2b1632f82e50cdd 0x266e032899b1229 0x250a5b4c65b1579 0x2da448c89438d1e) (w 0x1e6432887a9128e 0x22b40328915120a 0xddc41a499b9336 0x9243144b9f8b32)))) (q (q (q (w 0xce42ac4bff8c5e 0xf9c2f886831876 0x1e7a1f3c91907d6 0xfae0328915166a) (w 0x23bc0ce84e718f5 0x23ec096864b109a 0x1e64164889707d6 0x203c03289151336)) (q (w 0x156614386ee87d7 0x18a23cfc07d0175 0x24e42fd866d07e6 0x266e3d8879b0f56) (w 0x1a8e18086a3105d 0x20bc0ec8db506ad 0x24342fa866d09ea 0x192c47786a30c92))) (q (q (w 0x1bba351c65b008a 0xd7a187c313061e 0x17c45ef4313864a 0x24e44a386a28be3) (w 0x225c32887ab0f52 0x17c448c87990592 0x144c40782cb115a 0x1a8e032891507d6)) (q (w 0x14943a68c211099 0x246435189050d26 0x22b444b87990be2 0xfac28982cb0592) (w 0x19448a8045101e 0x1a8e2308a4287d7 0x24523a6c12111f5 0x203e1f580651bae))))) (q (q (q (q (w 0x2d5210dc21b07d5 0x19448a83eb0952 0x22b40ef80271b8e 0x24544078897058e) (w 0x20be48283eb00ca 0x52415f81d3060d 0x1de2183c06f03fe 0x1eb403289150436)) (q (w 0x36c407b83068437 0x8fc11c80270436 0x24144a1890507d6 0x225a10dc82f1232) (w 0x19448a821b1b52 0x20bc48c89051286 0x23ec09083ea8437 0x16ea10dc7990436))) (q (q (w 0x1a4c1af42398c66 0x19410d855f008a 0x76c51c87ec808b 0x11410d83eb0322) (w 0x8fe4078918808b 0xb1c456851d0089 0x246432887b30eee 0x245411f88970436)) (q (w 0xc2c492404580ca 0x19443d48947008a 0x246428e8065122a 0x19434c40458436) (w 0x11433b848107ce 0x17c2032c21b0abe 0x157c1f580651b4e 0x1102022c0450436)))) (q (q (q (w 0x9b42dd406589d6 0x10c41e7421b84d2 0xc1e1bb8986847f 0x1e641f580450e99) (w 0x106c209862e808b 0xfae1d3848687cf 0x17ec31844418d52 0x3014238410f821e)) (q (w 0x1b1c3d145f186f6 0x2fea363c5ed0462 0x1b1c3a089270746 0x24d423080070d42) (w 0x17d45b2400793b6 0x1b1a3a6c7b10f36 0x1a3c1ad46c78bd6 0x20cc3478b8e8ef3))) (q (q (w 0xafc18082ff1052 0x34bc15f4799808a 0x16ac06380d503de 0xd941b5889d08ea) (w 0x2a321b5c92f1312 0x197c33747ad89ce 0x203e34e88508fdb 0x20be0df81d9108d)) (q (w 0x1de2426c28506b9 0xef44304779864e 0x1a9c1544897803a 0x196c35183d8915b) (w 0x211a477c5270a5a 0x46442048fb8232 0x243617187ec920b 0xe661bc83991b1d)))))) (q (q (q (q (q (w 0x37427084f31b1d 0x104420c862889e7 0x24561b983d88833 0x2e1248cc6631785) (w 0xe741d1860919a2 0x198c168867c9287 0x261e0228d4e8cc7 0x1d02198c0450661)) (q (w 0x1bb251cc4f109be 0x11c2376c30d0622 0xfe433a4915922a 0xdcc1cf83989487) (w 0x11845aac4870733 0x2f7e2948bc381a2 0x18c25fdc1c71029 0x2e141f88c0587f2))) (q (q (w 0x14a407083e717be 0x2e5c60283d89813 0x308620b8486980b 0xaf423081e707b2) (w 0x324647d88089877 0x13ca66cccb51109 0x46441d44f3819e 0x77c128835a9a5f)) (q (w 0x1141904d37808a 0x90602282408643 0x28da18fc045063d 0x11452a4a37808a) (w 0x294e0228a5294ab 0x2c1256fc04515bd 0x1144dd4b05808a 0x36022800c9377)))) (q (q (q (w 0x2e5259bc045166d 0x1140084b95808a 0x4e02280128023 0xa0a128c04504a1) (w 0x1141d74283808a 0x2e3e0228b8e875f 0xb725c9c0451725 0x11417d42dd808a)) (q (w 0x186e022861a85f7 0x26a240bc045102d 0x11469d49a9808a 0x34560228d149a73) (w 0x2eda022c0451b35 0x353e4098d3b8232 0x294a6c6ca53057d 0x77c69b835f04ee))) (q (q (w 0x32ac5c24d9b8d1e 0x1fd26d3c023057a 0x25be4b78809039a 0x36a60e881df1051) (w 0x9461288d9b0d0d 0x26760a48cab1339 0xd5a6cdc4e71929 0x1a3c30d4dab850a)) (q (w 0x36d6006879c9b63 0x26ca6ddc1191029 0x24e45fa8cc30d46 0x371e32489009b7b) (w 0x2e34577caef0ce9 0xbde6dc82f69b93 0x1c2a5d8c6651761 0x9fc022470b8d8a))))) (q (q (q (q (w 0xafc1828a551b97 0x2244484882901e6 0x7fc6c64dcf9012 0x48c108876d1ba3) (w 0x366c09482c3018e 0x9c3fe87f5064a 0xdec22083d89ba7 0x11cc2388beb0196)) (q (w 0x7d26eac46118e6 0x17d45ee86750496 0x24d46ea4dd79272 0x19443d587a91312) (w 0x374c28a851b1bab 0x2c7c529835a9ba7 0x32444b7868f065a 0x2c7e3fe88130fea))) (q (q (w 0xdec6eccc210a6d 0x26241b5893508e2 0x118432887ab0f52 0x1ab635687aa86d7) (w 0x2c7c1b584cb0ca2 0xbe44d4436b9ba6 0xcb4347835f06b6 0x204c3fa880912de)) (q (w 0x52c060496f8ffa 0x2c7e49c8dc88183 0x1ff46e4ccb71011 0x181c57e4dd39baa) (w 0x147c2898dd29bab 0x374e1b585290a5e 0x3545c681ef0f31 0x194464a87ab018e)))) (q (q (q (w 0x374c40988b10bea 0xdae289836b0a3e 0x17d46e9c2b90ce9 0x19443d5893917ba) (w 0x375a6edc7fb1b36 0xdec3d58d990dba 0x3644438d2d0ca2 0x11846ed8d9b01b6)) (q (w 0x36c44484d9b86d6 0x325406d8a3d1072 0xdac2898db19b92 0xb243fe4d9b9b36) (w 0xb244094ddb910a 0x376a6efc89b1bbb 0xa3c56f4dc99b92 0x378e1af835b1bc3))) (q (q (w 0x7646f2c3270d1e 0x36c51e88911bcf 0x37ae1068b5e9bd3 0x147c6e48de91929) (w 0xdac6ed8ddf1b36 0x1eaa1b5c513004e 0x2c7e2fa8651163e 0x366e58f80c71929)) (q (w 0x17d45ee8dd31bad 0xdec6cc86dd1272 0x1eac4c4847106fa 0x4cc15e84610ca2) (w 0x2f226e4cc9506d6 0x17d453385370826 0x24e43cd847106f6 0xaf43d587b11312))))))) (q (q (q (q (q (q (w 0x372423086510266 0x77c1284bc986d6 0xbfc19042518d1e 0xd6a6e4c35f06c2) (w 0xa3c14a8a530642 0x37c5b14dc99b92 0x375e28f89cd1b52 0x1eac49c8dd31719)) (q (w 0x224464a85f50ca2 0x25964b28caa9ba7 0x1dfc33a82b90e05 0x19443d58939171a) (w 0x166c06383bb0bea 0x147c6eb8c951ba6 0xdac5e48d9b004e 0x374e2cc85aa8eff))) (q (q (w 0x28ec3aa8783056e 0x166c23088a1144e 0x37c40e89d30776 0x3254453886d018e) (w 0x147c3bf8d9b110a 0x36421b5c36b1792 0x1ddc1b28cc5077e 0xb523bfc6510f66)) (q (w 0x18a45f8826702d2 0x2e143d3810f0cea 0xf120b4c02306ca 0xd9406581350732) (w 0xb56324880a826b 0x1dfc2b28169026a 0x8c28a851b0556 0x24e44c484611a5a)))) (q (q (q (w 0x1e6c3d98a350f56 0x11844ec86510f62 0x73440a49d986d6 0x20a25e4c82f1052) (w 0x372268cc9011a32 0x2f2468c8d918d1e 0x25be063896f01aa 0x2fc4133865f0e15)) (q (w 0x43c35186750c52 0xe645c287a707e2 0xb5406a80cb090e 0x1e6c2388beb0046) (w 0x1ec44c48939126a 0x118432887ab0f52 0x25bc29785290556 0xc0441942d5804e))) (q (q (w 0x204c48880d50402 0xdac16a896f818e 0xb5664a89d9004e 0xcb45ed8b391351) (w 0xfe46df49d9837e 0x19c433a82610cbe 0x276259cc2e115be 0x1fcc2af80270c9e)) (q (w 0x1eac49c8b3901be 0x34b406f86510fe6 0x118415e87fb0fea 0x159409a816897d7) (w 0x24e451a879b0efe 0x1eac3d987b11312 0x36406d8d2d0ca2 0x147c28d851517d6))))) (q (q (q (q (w 0x36c46ef413588c2 0x34b6142836097d7 0x14bc2948c091672 0x24d43cd847117d6) (w 0x1ea43d889891272 0x1fcc0ec86510f56 0x20243fd868f01be 0x377c09a8513057a)) (q (w 0x2ce61b582d508c2 0x2fae00980111b69 0xd6c1b082950641 0x4d46f48b389813) (w 0xb546ef802706d6 0x1441e24135992a 0x1b640f38399036e 0xaf40878c05170a))) (q (q (w 0x14606880df0046 0x1cfc25c8cef1055 0x44408b83b71b3e 0x1204235884902d2) (w 0x24e409982bd0c9e 0x262423887b10f36 0x24d424381910f56 0x192423086510f52)) (q (w 0x11c4011877f0aca 0x145432887ab1312 0x11842af851f0a36 0x31c1288dc70556) (w 0x28c397410f8a26 0x26a40ab818f022e 0xcb40e883570536 0x273406f8da884a3)))) (q (q (q (w 0x444037879c85ab 0xedc25c81491926 0x31c235883902d2 0x2eb41ab41698322) (w 0x4cc02882850733 0x1e6c3d98a351272 0x8c3bf81910f62 0x19443d5898908e2)) (q (w 0xa240db472f88c2 0xfe41ec89b30db2 0x19c433a8bf10cbe 0x28d449c82bd00a2) (w 0x1dfc3d8879b0f66 0x1eac4c484710046 0xb8406f84610ca2 0x15940b481330e5e))) (q (q (w 0x1e6c23880230efe 0x1eac3d889891272 0x147c28d85150ca2 0x193c23084810abe) (w 0xdac09a8027021e 0x6de14283e682d3 0xf9e2898cb71121 0x1a3c42382511051)) (q (w 0xfe46ec42519812 0x11c433886750996 0x1ea44c48939126a 0x4cc15e86510f56) (w 0x1184289825105c2 0x1e9c15a867484a3 0x24e449a84711786 0x19443d587a91312)))))) (q (q (q (q (q (w 0x14a429780e108c2 0x37c09982bd04a2 0x43c0b482d507ce 0x43e09a802706d6) (w 0x1444198285146d 0x1594324889b01be 0x14545db86930efe 0x12042af851f0a36)) (q (w 0x24e448881330c9e 0x1ec43cd87b3146a 0x1eac4c484710046 0x43c1b581350ca2) (w 0x16041ad405188c2 0x14140488cef063e 0x26a40ab817502e2 0x77c1cc829b052a))) (q (q (w 0x132c5aa416990a2 0x20cc0b482e10ce2 0x226c06f80d117be 0x77c1dd88e50c92) (w 0x24d423880511212 0x1eac3d489891272 0x31c08789110ca2 0x4cc15e836b08c2)) (q (w 0x14664a8135004e 0x14445486491bb5 0x147c697410f86d6 0x22845ef8d2e826b) (w 0x24d4453889d0776 0x37c40e89d30f52 0x26242388649110a 0x31c32887ab08c2)))) (q (q (q (w 0x14409a886d1152 0x14664a810f06d6 0xc7c087c9a906ad 0xd6c18e89a882d3) (w 0x80c112425186c2 0x108c30c42d5841a 0xb0c0c28af886d7 0x20e20c2c24105be)) (q (w 0x11021ccc7f501b6 0xf9e23087fb0196 0x157c327833d0d31 0x1dfe04380388e5f) (w 0x20e2397c72f00a1 0x2be616389cd8232 0x1fd259cc2eb0ce9 0x147c28982cb17da))) (q (q (w 0x21225aac72f00a2 0x2d5408c8649163e 0x2d5664a80c70a3e 0x2be464a8bed0731) (w 0x14428f851316aa 0xb2c2408d4f0e5e 0x2c7c405472f80a2 0xb2c0284af98c92)) (q (w 0x2d5664a80c715f2 0x464424852f1b4d 0x1ea449a86491b36 0x19443d5898908e2) (w 0x2d540998c9508c2 0x2f7e0e983ba9787 0x192443d88dd1056 0xfe433a82ef1b8e))))) (q (q (q (q (w 0x2d545e1837b06e6 0x24e464a80c70e5e 0x19443d5898908e2 0x2be243dc46100a2) (w 0x2be664a80c70596 0x464482869f1091 0x36ec64881d30776 0x192457c8133004e)) (q (w 0x14a4265867105de 0x3254063872f10f6 0x14432887ab1272 0x202406d88908997) (w 0xb2c16387fa8d3f 0x2be6265805110f7 0x27aa5aac2cb0ff5 0x1c0c1dd81d3118a))) (q (q (w 0x9c163859b1122 0x2fb62308da69787 0x19d41dd81d31189 0x2fb41b983f91116) (w 0x22444e6852f0a52 0x11c42658bc30266 0x1ea449a84611312 0x31c32887ab1272)) (q (w 0x9c028872f192a 0x14602882c715f2 0x28f43f980df0ff5 0x132e06d880a87f3) (w 0x1bfc243472f9126 0x27545fd88288dff 0x28f603a814893ab 0x14257cc3a71875)))) (q (q (q (w 0x2d443d84bc389ce 0x7bc6e94b518ca2 0xb0c1068aea97db 0x14dc19c84170836) (w 0x34625f8c8bf108e 0x30c49787990542 0x84c32881310f56 0x5ec16588a7167a)) (q (w 0x120427a84f117e2 0x144262851308c2 0xa865e1880910f2 0x373a3ccc1ff1839) (w 0xa84099879909ea 0x2f0c028851310f2 0x1fd4165883a8543 0x2fc6165881c8f33))) (q (q (w 0x1e640e08bfb8fe6 0x301602884f51792 0x1d1a3bcc3010ef1 0x2954491876d0596) (w 0x4a416181230422 0x30143bc87990672 0x36445f84779804e 0x9c60287790fe6)) (q (w 0x6123bcc05109ea 0xafc0fc83311b96 0x1e661988c6e830b 0x2b525f8c30514ae) (w 0x24bc09e805503ea 0x19443da87ab0da2 0x90c32488a90bea 0x1d1c10982c30662)))))))) (q (q (q (q (q (q (q (w 0x248c0c280c701d6 0x12043fe87df17e2 0x1e6452a4c058322 0x28e20c2c185060a) (w 0x227460287998dba 0x144c02884f5004e 0x75c5e187790a5e 0x18aa602c2a103b2)) (q (w 0x19ac60ec2e30cfe 0x7e411082850692 0xb0c18583310486 0x1c7409882130086) (w 0x19443d8879b0f6a 0x262423a83651923 0x3ac60286510f56 0x13142308185018e))) (q (q (w 0x144c028802709e2 0xa843bc817b0a5e 0x6160c884811786 0x31416182130e8d) (w 0x5d415f82590662 0x16a212cc92302f2 0xdf431581f50b6e 0x88445482850bea)) (q (w 0xcc412181f90c92 0x1d1c10982c30086 0x96406380eb08ea 0x24bc49a879b090e) (w 0x1eac3d487b11312 0x22d449186df0ca2 0x614230889d17e2 0x1de40138cb717f6)))) (q (q (q (w 0xa8427a84f11786 0x966289805109b2 0xcdc1988a551371 0x295406281748b6f) (w 0xb0c10982110262 0x67c3ea4bf18b6e 0x7e411082971922 0x84c16180430662)) (q (w 0x3f416582bd0eda 0x61412c8bf101d6 0x5ec2978cb717f6 0x2f0c26284810ef2) (w 0xa8427a802709e2 0x616289805109b2 0x2954491839d0e85 0xb0c0898211090e))) (q (q (w 0x1ea449a80f30b6e 0x74c1dd811d0ca2 0xafa12cc46101e6 0xcc40fc87799ac2) (w 0x1a220a2c2c3028a 0x8345af86070582 0x4fc324882b028a 0x51632887a913b6)) (q (w 0x540fc806f0ef1 0x1de616181130662 0x208c3bc820d16dd 0x19241dd811d1056) (w 0x3dc08e80148ef3 0x1ea44ed877901ce 0x61412c81450ca2 0x14428984f5004e))))) (q (q (q (q (w 0x27c05841458542 0x96608c87fa830b 0x764150c2cb1109 0x1de46f282a08ef3) (w 0x2f0c448886b0ff6 0x51402884f51036 0xeec44484868ef3 0x24d40e9846110d6)) (q (w 0x206c3bc86510f52 0x1445e1889109ea 0x3c446a4bc3828a 0x13d440d87791786) (w 0x20220a2c14500a2 0x139c0a287798592 0xc344d94bc380a2 0x2fee16389d297e3))) (q (q (w 0x2144d98bf70155 0x7c40be818102a2 0x2e141528ad50d86 0x5c350805d0f4e) (w 0x4cc08e81130f26 0xf6435e86bb125e 0x304202ec3b7117e 0x120402e84b919de)) (q (w 0x1e4a02ec82910f2 0x88a042c0e501e2 0x1e4c1088bbf0792 0x5240898adf0972) (w 0x1fa414d807506ae 0x11d408e808500ba 0xf6419383eb03ce 0x12042358a390a6e)))) (q (q (q (w 0x1b0445f864f08c2 0x24d43d589890f6a 0x2fec32887a913b6 0x13140a284f11786) (w 0x139c27a882910f2 0x1ea449a8c2100a2 0x229a02ec4610ca2 0x144273805d058e)) (q (w 0x2fdc4d9405d828a 0x7040ec883a810b 0x1fcc6f387fc8157 0x5f6164814482a3) (w 0x5140be82c702a1 0x14427a802700ba 0x206440b886c82a3 0x77c0e9881c82fb))) (q (q (w 0x1bc078899c8303 0x24d43dc855f08c2 0x5f46f286510f52 0x32dc40e417d8302) (w 0x1740a8851302fa 0x14427a8145058e 0x5162cf8c0a80bb 0x234c29b81b7101d)) (q (w 0x25bc5f682be82a3 0x20cc18080c708de 0xd3c110417d89ea 0x1d2410980430586) (w 0x2b5422081ef017a 0x234c2308bb106fa 0x220c18082511246 0x226c27a883303b2)))))) (q (q (q (q (q (w 0x6de49a84e71212 0x7d431b824b0cdd 0xdf42fa8ad5036e 0x11d444d86491222) (w 0x24bc4c4846102fa 0xf643d487ab1272 0x54445a86df0a5e 0x76432887b10f36)) (q (w 0x13c426284e71212 0x13d4419830111a6 0x174441889b00a2 0x220c180892313ce) (w 0x226c02884f51066 0xcbc120415180ba 0x166469f417d866a 0x239448889f1073a))) (q (q (w 0x74c07983bb0c92 0x28e416586e31026 0x1ea449a89db1842 0x226c0a888b10ca2) (w 0x2424469888308c2 0x14427a883309ce 0x6de164815180ba 0x267c197ccef13cd)) (q (w 0x24d42308caa8a6f 0x204c65785368d77 0x242444181d9036e 0x14427a883309ce) (w 0xb1c458405180ba 0x14602e815100a2 0x2cd202ec157021d 0x4400a405180a2)))) (q (q (q (w 0x2242087c00d0026 0x379c44241519b8e 0x10141e841b79122 0x3f43b646c184b6) (w 0x2122361c7f301d6 0x302407c8411476 0x16843d140c1854a 0x2066306862a8b43)) (q (w 0x2cd2436c31d0481 0x2d1a441c0510a3a 0x2c7454682e108de 0x31c324880b0bea) (w 0xd9c22088ee92df 0x32c3d4893508c2 0x24bc49c896f01b2 0x14432887ab0cb6))) (q (q (w 0x1ea449a8461090e 0x364220496f8ca2 0x26a434e499d8196 0x21224cfc30102ae) (w 0x5d40f7899f047a 0x14c41808201057e 0x14432887ab125e 0x36b416882f6847b)) (q (w 0x20ac17bcb1d0b32 0x9c11e865b0c92 0x1ea44a38939125e 0x1bcc386847309b2) (w 0x2624230847506ca 0x19443d586a30a5a 0x14c45e485270cb6 0x1d3211ec05116c6))))) (q (q (q (q (w 0x1a7439f874d850a 0x21224cfc6490252 0x3f4324899f05ee 0x24e4497830101d6) (w 0x1bcc38687a9128e 0x1eac351852d06ca 0x2f24293865b0ca2 0x20aa17bc0510a62)) (q (w 0x1a76324869d0e9a 0x8446a880c30029 0x1a7417c8a531352 0x8f417b88150252) (w 0x26242308475004e 0x220c5e486510f56 0x1444b78b630a62 0x5a60ab8168847b))) (q (q (w 0x55417bc1290e8d 0x110217cc92302ea 0x2ec43008d29054e 0xb8452b866f04c2) (w 0x1924454837d05f2 0xd9449a865b08c2 0x2074298883b09b2 0x3ac07e82f6854f)) (q (w 0x20ec40e80ab054e 0xd94477823d114e 0x25bc23a847316c6 0x14c4441802708c2) (w 0x1eac35189391312 0x14432887a90cb6 0x8f60b481748157 0x1ea449a80d907cd)))) (q (q (q (w 0x1eac3fd888711de 0xa9e05580510ca2 0xbde1ab82950479 0x1e742fa80171285) (w 0xb843378123090e 0xbe609488870cb6 0x5dc01780c30f39 0xd5c17b829502d2)) (q (w 0x1364094832505f2 0x206c153847508e6 0x1fec41c81cd156a 0x11840558891110a) (w 0x26242988883004e 0x196c3d586a31272 0x19443d48947126a 0xa6c04840ab80a2))) (q (q (w 0x8f40b883570816 0x90211ec169063e 0x2ac59a42a78422 0x464089883e8157) (w 0x20aa17cc2bf03fe 0xc04597866f0bea 0x47432482f905c2 0x1eac49c865b0a62)) (q (w 0x245217cc0510ca2 0xbe21f3c4f30d52 0x4a440a44f3818e 0x3cc07380f7002a) (w 0x1442988b6305f2 0xbe6055802709e6 0x13ce02885311a5d 0x33e06e80cf07cd))))))) (q (q (q (q (q (q (w 0x37605582f909e5 0x2ac17cc5311399 0x21b2055c0dd00a2 0x2ac59a40dd8646) (w 0xf9e1bc8d9c8157 0x248452a817d18dd 0x4a43c944f39246 0x364354469d8246)) (q (w 0x2fc154486d8196 0x2fd43af859d0f46 0x196c011846f170a 0x13cc3f942a98de6) (w 0x13d44ce859d8eda 0x24d423082a908e2 0xaa61b3852d0a4e 0x220e5b182cb0b39))) (q (q (w 0x9c49c89890552 0x24d4243836711de 0x1eac35184610f52 0x14432d80ab0ca2) (w 0x1672154c1290246 0xe7c44180cf10da 0x149c01389890552 0x121c1b388ef0a5a)) (q (w 0x1eac23087a9126a 0x48c02880ab0ca2 0xb2c05540cf8252 0x14429880cf0fea) (w 0x4a4091876c819f 0xe7e304840c8553 0xc3c2cec6110cf5 0x24e42378cc31b7a)))) (q (q (q (w 0x196c35186f3128e 0x5441dd88dc9107 0x245605f8bee82a3 0x245407180211ba5) (w 0x4cc497864902a2 0x275432d89351956 0x11c427a851d0a62 0x26243d484611106)) (q (w 0x1b242968527004e 0x33c09982bd11de 0x14405586510f56 0x38e08c88488043) (w 0x21020a8c3770c92 0x54408c88470776 0x8423a8b6313aa 0x19443d5898908c2))) (q (q (w 0x9c02885310a3a 0x47441f4021819e 0x8407b80e70232 0x2cd406780510a62) (w 0x8417c80508043 0x2cd401080ab16aa 0x2ae1dd89048043 0x30ea067c2c70041)) (q (w 0x24d423a80db07d6 0x19443d587a91312 0x149c010846109e2 0x5462308d2b00a2) (w 0x20fa02ecadf00b9 0x2ac08e8b190186 0x205465788411342 0x14c428e84f513aa))))) (q (q (q (q (w 0x2102055c11900a2 0x37c4ea83bb195a 0x2ac08c8c95018e 0x14c428e802108c2) (w 0x14c428e88fb00a2 0xb2401040ab80a2 0xb843a683568d93 0x1b243fe8325163a)) (q (w 0x19443d5865b1272 0xb243b646c980a2 0x1b241c080170e9b 0x1c840948123019e) (w 0x14b432d86a30dd2 0x1ea435d83650a4e 0x14401086510f56 0x1aee308862a819f))) (q (q (w 0x33e0a880ab019d 0x33c0e681c11039 0xb1c230898916fe 0x33e01086510f56) (w 0x14c406782c90fe9 0x1de401080510156 0x14401080ab0a3a 0x1a8451c4021804e)) (q (w 0x11c406880e100a3 0x8459a40ab88ea 0xe7457b84828043 0x5463718740819f) (w 0x2e8a364c3f30781 0xdf445648839b56 0x1cc448580bd0b4e 0x20b417089230c92)))) (q (q (q (w 0x17b42f384f50cde 0x225446385eb0462 0x8c610785ba817b 0x8bc36386e58dca) (w 0xfac4ed85eb0bd2 0x2f464a48ad926a 0x203445680050196 0x14c442581290232)) (q (w 0x24e431f89470cf2 0x19443d587a9125e 0x17ac2f485ed08c2 0x2bf2002c02110fa) (w 0x2f2456c5eb0bd2 0x3254165880d023a 0x22ac37286c7017e 0x18fc4ed88ad167a))) (q (q (w 0x1eac3d4892f1272 0x8bc2f684610ca2 0x245c43e85eb0bd2 0xfaa002c021000a) (w 0x194400287a9126a 0x3cc5ef400588c2 0x19ec1858882817b 0x240c59e81d9122e)) (q (w 0xb8417584e71156 0x2dfc337866d105a 0x2fe2f485ed0bce 0x2fa117c2c91019) (w 0x1ec43cd89db115a 0x262449c87a9128e 0x118400286510f56 0x378458240058042)))))) (q (q (q (q (q (w 0x2fe0e8802184a2 0x2dfc27a82f31615 0x213c322883887d7 0x2342372c1190d8f) (w 0x1914441c1290246 0x28ec44548c789e6 0x1f0403988930ea6 0x94c511822110ca)) (q (w 0x5cc0b884d905c2 0x5f40c58257011e 0x4a4091879d0586 0x32ac4c18b6e84af) (w 0x2d7a477c88b10cb 0x190444986090682 0x7042308257041a 0x231c12bc0051132))) (q (q (w 0x204248ac005018e 0x19144a1c83101aa 0x1b94363891507f2 0x224248ac0050a62) (w 0x24544b7c9070c8a 0xb7a48ac51d000a 0x2344120899d818a 0xafc49181f9133f)) (q (w 0xb0c108821314aa 0x191452bc91b0b6e 0x235257ec00515ef 0x2c2e0e984b519de) (w 0x222419489831955 0x12c44c24b2f876e 0x224c3038b2e966b 0x32aa5a3c6410d02)))) (q (q (q (w 0x11845a34b639a46 0x22643458b351116 0x2bf444d8b47800a 0x1cc1b883d09747) (w 0x1e2c61f84290846 0x21945af86191116 0x1a2444986530c0e 0x226423086410d0a)) (q (w 0x97401c4653800a 0x1e725d8c5b104bb 0x48c10682110ca6 0x20e419c81290586) (w 0x2f0e5d188911136 0x2f0a5efc889155d 0x2e8c57b88910a3e 0xcc257bc513000a))) (q (q (w 0x2e8e161822104a6 0x16ec3c5893916b1 0xb0434485990c0e 0x7fc15f8ba3041a) (w 0x1924487880100de 0x246c418894305de 0x2f0e32280c7000a 0x2fb608c851f109d)) (q (w 0x27325f7c5131785 0x2d1c44889cd8a3e 0x2bdc5f7889b07f2 0x24560638513122a) (w 0x1b1a5f7c46116e5 0x13cc4414bfb918e 0x13ce0028bef109e 0x301608c8b73109d))))) (q (q (q (q (w 0x1423084f31286 0x95c36344f38c8a 0x31c002846116e6 0x2a543fd4c1189e6) (w 0x22246ad81910366 0x30444488343018e 0x142798899122a 0x206c4a686e48687)) (q (w 0x14279834307f2 0x114c1c483ce8687 0xed443288e312be 0x7fc15f8ba3041a) (w 0x1204400811d00de 0x1efc324890f0abe 0x250c2a3853d01aa 0x1184322891b1062))) (q (q (w 0x13ce5e180c7000a 0x241c27481ad02dd 0x13cc32284611062 0x13ce063800515fa) (w 0x9ac02985ef1525 0x221c5978865019e 0x2c2c3fd80cb01b2 0x222c002889908c2)) (q (w 0x1a2c4498b350e06 0x226c00288990c82 0x17be0d1816e819f 0x139c23081191072) (w 0x219644484888dcb 0x1b944484afd926a 0x356a585c0cf0dcb 0x2c2c5e1c7fb0366)))) (q (q (q (w 0xd0c27980cf1122 0x17d455140cf922a 0x13d44498b351116 0x2264320868b118a) (w 0x33c1fc86e51036 0x24541a184f31136 0x250a067c00508c2 0x191442788c70232)) (q (w 0x56c09843438a62 0xb0c10882130482 0x1d8c3e989250616 0x7e44008883124e) (w 0x120418082bf1246 0x28ec51f8a8c82b7 0x243c0ef83bb11c6 0x65c42743bb8c92))) (q (q (w 0xeec483811902de 0x56c418894309ea 0x31c23088af0cb6 0x378a1a1c6450686) (w 0x20e44178691064a 0xeee28e85311122 0x13ce0ec86910041 0x9b4372c24f0e15)) (q (w 0x2664338866d05a2 0x1c2e32d84e7124a 0x22446ab87c50fa6 0x22140b383bb09e6) (w 0x77c0f688d4905f 0x65c41c48c7896a 0x13a448ac11902de 0xfe417c88c71122))))))))) (q (q (q (q (q (q (q (q (w 0x2264442882f1036 0xbe606384610686 0x2cf440082111ba1 0x246c52b88af1286) (w 0x359c5294343818e 0xd0e3228342905f 0x6fc41c851f1ab5 0x1a340db80210322)) (q (w 0x24520dbc8851136 0x231c44884e9139a 0x22140db881b07f2 0x33c17c83431132) (w 0x33e0028461018e 0x142308b7317f5 0x196c1778ae485f3 0x1441884610687))) (q (q (w 0x215217cc0cf05f2 0x11d242ac37700b2 0x231e4c4892f1af2 0x1c5c3cb8c1d0691) (w 0x13c451c86dd118e 0x19fa463c5990bea 0x1e6c2d3862b06f6 0x25ac3aa82e30f06)) (q (w 0x14bc29488c708e6 0x24562cc85f508c2 0xe8c04b860b0839 0x137c3b088c70872) (w 0x1fbc48a8add124e 0x8844878285052e 0x90c0fc86490336 0x10c1858331109e)))) (q (q (q (w 0x234410982c31106 0x3cc07580fd1022 0x233c067846114ae 0x10e00282f91236) (w 0x2d7c20ec51316cd 0x10e63a789db15ba 0x13d455f820d0582 0x200403781ff1746)) (q (w 0x1924487800508c2 0x7fc40048c7800a 0x20c446382be922b 0x2002463c005122a) (w 0x231e00288c701ee 0x144c4ed8c530d11 0x13d421c8abe922b 0xce4161820d0873))) (q (q (w 0x14324890f08c2 0x641d38006939b 0x121c33a814b07fe 0x24d43e2816b02da) (w 0x1d3c4e585290dae 0x2afc5388add0eb2 0x2734427846109ea 0x192448788cf0b32)) (q (w 0x20c40d282ef000a 0x10e44874007800a 0xce4161820d0c92 0x11ac06181071592) (w 0x1441884610902 0x231c00388108297 0x1417c891b0086 0x16fa003c645019e))))) (q (q (q (q (w 0x10e3048dad132e 0x30c004811d020d 0x295c298815a820f 0xb0c1858b8882b7) (w 0xffe06e82c285f3 0x249c3b187d305f1 0x84c59e891b0a62 0x213c0ad80eb11a2)) (q (w 0x1418089231106 0x1c3228005115e 0x196c59e891a82b7 0xb8452986710422) (w 0x844109899e85f3 0x7e40ff80dd0586 0x272c3e282f9057e 0x243a17cc4f5157e))) (q (q (w 0x272c3e28649151a 0x246c32d84f5157e 0x41c46880f70296 0x20c417c846b0186) (w 0x19142308005115e 0x1e067800702b6 0x52e28e84e715b9 0x1a2c59a415b9122)) (q (w 0x1824597888a85f3 0x20e412b815a8873 0x23bc449415b96e6 0x34c212bc5d90bba) (w 0x2cd438148c78bba 0x262444884750d16 0x249c56e875d09ce 0x2264477c64108c2)))) (q (q (q (w 0x267e57b889b000a 0x33c4cf846102b5 0x231c21c415b800e 0x4640be810b03f6) (w 0xb0c4498b731072 0x11ac23080c30c82 0x1c002889902b6 0x147c5a388908217)) (q (w 0xce441c88ef0a26 0x226c00288990586 0x42e00380cf0216 0xa143208b011125) (w 0x224221cc0051132 0x23bc2898b470ca6 0x10e444d80051132 0xa401982570452))) (q (q (w 0x84410982c10f3a 0x56c061810b041a 0x1c44c80cf08c2 0x2a445c0410b800a) (w 0x272c3e289ea82b7 0x231427a8abf04af 0x206c23086411126 0x1c08580051132)) (q (w 0x1f14385410b819e 0x11cc3a789cb128e 0x13cc1dd889109ce 0x22142308167036e) (w 0x196c2fa8a4c836f 0x1184320889309ea 0x23ba1ddc0051132 0x226c1938c990a26)))))) (q (q (q (q (q (w 0x22140db881b0776 0x33c00388990216 0x254458e4007800a 0x44408b88d0819f) (w 0x248c4dc823c8217 0x13f43df41b78602 0xeee4cb8b5e847b 0x10e622884570f7d)) (q (w 0x3602199c3330481 0x147c2f74653836a 0x1efa385c84f0bdf 0x259451d48c78a9e) (w 0x6c43f748ef88c2 0x265e3048b0692a3 0x5ba4cfc28b12d5 0x7541ab49b98322))) (q (q (w 0x29465288a8c939b 0x295e39f81111091 0x295a548c9471b59 0xafa52bc849022e) (w 0xcea551c0f314aa 0x2fa435d433b8c12 0x2b26122862a8d77 0x146c21b83a314fd)) (q (w 0x2b960ce816e94ff 0x1e7257bc5fb1b7d 0x14140094b078222 0x2c3c2384b0b89fa) (w 0x272c3198a9a961f 0x17d454dc471161e 0x2d1e1968c98965f 0x1e72572c51f15c9)))) (q (q (q (w 0x2a6a5fdcb191b66 0x822ffc5ff06f6 0x141411e4a9b83b2 0x14f42a387be847b) (w 0x231e2ab88c69823 0x2612587c377161d 0x262442e4c1d896e 0x118465587b70eba)) (q (w 0x16aa3dbc59906ee 0x24bc31f84750562 0xb1440842b19312 0x14b422083fc8b57) (w 0x7cc2cf8927054a 0x2704578875d0e9e 0x196c23082b108ea 0x2d8a158c0db0b32))) (q (q (w 0x11841bb87b70c66 0x74c6c4459f8bea 0x16ac42ec55f12ba 0x272c3e28b3892bb) (w 0x25724e0cb7f09ea 0x17d44e088310b3e 0x25760028461000e 0x30860028b63921e)) (q (w 0x275454a8119101d 0x74c29b480f8abe 0x203c55385379066 0xadc5698dd308de) (w 0x17d44e0855f018e 0x1d4c3dd894708c2 0xbac58e87c10f02 0x163c2188bcc901f))))) (q (q (q (q (w 0x2e044ea89270a26 0x118400389c10abe 0x11d426c83770a6e 0x12d42af880f149a) (w 0x24d423085f51382 0x1f043a987bb128e 0xbac58e87c30f36 0x74c1974537800e)) (q (w 0x196c2fa89c11066 0x1c23084b50a6e 0x204c32d8b0c865f 0xabc2d084748a6f) (w 0x1f043a98537056e 0x204c32d8b1d0f76 0x14de1758461058a 0xcbc29b45a1800e))) (q (q (w 0xed229bc0070d16 0x203e1e983d7083e 0x337a4eac39d0d49 0x3082553c52d0746) (w 0x44c39f45378a6e 0x74c6778c9315a7 0x37c397882b096a 0x295a397c2ab018e)) (q (w 0x12d45b981d319de 0xd0e23083431056 0x1cbc1a182c51015 0x295e003868b1222) (w 0x295a586c2c5000d 0x203a29bcc210a6e 0x169c0f78371153e 0x295e2cc807b15aa)))) (q (q (q (w 0x1a525e6c119109d 0x2baa610c33d0cee 0x10d430e80ab0076 0x19c423783c10786) (w 0x26241ce82eb18fa 0x1d84534875d1272 0x5e2055c4611956 0x114110808f04a6)) (q (w 0x21c42de8607041a 0x2fc2575c39d0c66 0x34841a4860b0c1a 0x21c3f7819f0516) (w 0x11d45f8c3710072 0x2a3c33880ab09be 0x16042bc8aeb0d46 0x20c40e980f11b12))) (q (q (w 0x24e43c7879b16fe 0x1d743b0871d1312 0x32ac03782030eca 0xbac46784611002) (w 0x1408c884f000e 0xd222bcc00511c6 0x7dc14286dd0dda 0x5b40f7801f0452)) (q (w 0x17f438e86d70576 0x6543ac88670d5e 0x37c5bf84f51382 0x1ec2ed885d1062) (w 0x4644278579076e 0x1c175859b08c2 0xe3c2d84579800a 0x16aa376c5db0406))))))) (q (q (q (q (q (q (w 0x14dc610891b0af2 0x1efa2bcc007000a 0x974376485d88a6 0x204a12ec203071e) (w 0x190429b4867858a 0xe3c40745378af2 0x1ec2ed8801023a 0x118408c870a8af3)) (q (w 0xb14408870b89ce 0x1429b8907000e 0x288c50e892695d7 0x107250ec4e70a3a) (w 0xd24493862b0616 0x24bc38e89350f2e 0xa2c52b87870efa 0x2a540c881cf0fd2))) (q (q (w 0x167c46d895f0bba 0x4cc17580050902 0x1c2fa89c11052 0x270441480f108c2) (w 0x118448087930bea 0x24d437f4a57800e 0x21043dd85dd096e 0x167c0378b3906e2)) (q (w 0x212441f85f5165e 0x139c00384610bde 0x46408e811314ae 0x2bac29b833d0d2e) (w 0x295e28f8d068dff 0x32a2610c73514c5 0xb144044c3b836a 0x1bfc003853718a7)))) (q (q (q (w 0x11cc28a8af88a6f 0x24d43a98487124e 0x17d459c87bb0f82 0x139c2ff8007058a) (w 0xbac50e4af988c2 0x31be0f78ad4943b 0x14dc1628af91015 0xdba29bc0070dfe)) (q (w 0x3c407286ff8096 0x190429b4af990ae 0xec2de453795d6 0x29a43c786330786) (w 0x11844f887610156 0x24dc1e0403b873a 0xf6429784350906 0x137c237803b0d52))) (q (q (w 0x3441ce846109e2 0x14c44a5403b81c2 0x196c08c884f126f 0x241c457868f1236) (w 0x33bc40e494b800a 0x1d744c48b7f0302 0x20ec4588531124e 0x1a4425a868b0f72)) (q (w 0x24da4f8c11908c2 0x1a3448489378cb6 0x4644f888a7108e 0x5d24a5c0071296) (w 0x1a0c5c2f70316 0x14dc4a542f78b3e 0x62c1a882209297 0x29f45ba84d9041a))))) (q (q (q (q (w 0xbdc487820308c2 0x1c32d8aab1062 0x18ba4f8c0051106 0x163c6a88431050a) (w 0x144c26c820d0f2a 0xe7453e8b75155e 0x2bae230860910fe 0x2d76304839d16b9)) (q (w 0x1ac3f78c91888e 0x220c57589f1009a 0x196c555883103b2 0x14003868f1236) (w 0xedc25e881101b6 0x14003846b0902 0xc6430789b293e3 0x2a3c5c486791232))) (q (q (w 0x13c426f89390fa6 0x249c56e875d0ec6 0x183e32d80db0a62 0x88433cc78118dd) (w 0x2b7c33782110f82 0x13640c582e106a2 0x17d41f58a4d1062 0x220c039825d121e)) (q (w 0xd440b4817684bb 0x84456f4177852a 0xf3a575cd5106ae 0x160411e818f0856) (w 0x5dc0b485770b06 0xbc575829506a2 0x1cc12e8109006a 0xaac23583251106)))) (q (q (q (w 0x246c32d881101b6 0x259c4f888e30d1e 0x1a3c48d860f109e 0x118446788af1022) (w 0x252c29b8007000a 0x2dd416a88a882d3 0x97632d84610f6e 0x1f7a16ac7b71319)) (q (w 0x9740268c671922 0xb5409481230e8e 0x183c41d80050cb6 0x22743fe868b1162) (w 0x9763488537000e 0xf5c1e9844d0769 0x17d452682b106e2 0x1d1c32080731152))) (q (q (w 0x118424081290246 0x22c432d80db113a 0x26ca158c4b10bba 0x228216ac4f109be) (w 0x183c41d825d0562 0x1a2c44e87fd1162 0x14dc00381690d22 0x190448041699296)) (q (w 0x1448387b704bb 0x88a158c0070cb6 0x88e1a88adf0422 0x62c1ab802f02ed) (w 0x20a45e484d90446 0x1a7419283eb149a 0x1bb44804177908e 0x1a740bb85f30bea)))))) (q (q (q (q (q (w 0xac446d85dd108e 0x1a34484865b0c1e 0x22fc453869f1012 0x142308169120e) (w 0x252c29b80070556 0x5de1798aec82d3 0x62e2af86770d25 0x238c111c29b177d)) (q (w 0x68421884430fde 0x5bc4b988310322 0x2004427851f19f6 0xac627384610232) (w 0x20c21a8c377165d 0x15de17082f313b2 0x17cc2fa86ed121d 0x29f447185770cea))) (q (q (w 0x213c4e588830f8a 0x204406d8ae508e6 0x139c2af84610562 0xadc2d442b1800a) (w 0x1ede15986748aef 0x5a40c582b11235 0x1429b88af000e 0xac637381688317)) (q (w 0x6442218a951141 0x2b740b78973018e 0x1ff409a84e708c2 0x4d629b818b02d2) (w 0x1bc4344826106d5 0xf6432f82f107a2 0x17fc546867506e2 0xdae03985f5165e)))) (q (q (q (w 0x22a4376838f0d81 0x22842ee807306d6 0x48c19c874714fa 0x1f140c5889d0252) (w 0x14dc27384731396 0xe5c003846102d2 0x121c289851b0a2a 0x1d3c49a82b1124e)) (q (w 0x26243b88d251076 0x1c23080db08e6 0x14dc09a816909ce 0xac614d8bbc826b) (w 0x112440182230fa9 0xfe40c884310886 0x147456e816f12e6 0x464091876d1026))) (q (q (w 0x88e27384610252 0x1d0c3f1806f0561 0x4740898a951046 0x35a430e866c8563) (w 0x1f4c15888130cb6 0x10c422184491272 0x37c3ae87630322 0x249c0b78973018e)) (q (w 0x12041118bb715ba 0x1c27382ab08c2 0x5a40c581350d1a 0x24743198cdc8447) (w 0x2b72158c87f073a 0x11242b9436b8a3a 0x190448845378362 0x1b0633a85f50bff))))) (q (q (q (q (w 0x7245d6835705c2 0x214429b87f10536 0x1dc43e28d250296 0x139c23989891396) (w 0x88c373c0db08c2 0x1c0c581350d1a 0x1184602413582d2 0x28cc5f84169800a)) (q (w 0x262449c879b08ea 0x1d8427884df0e3a 0x32ac53e87650eba 0xbac46784610156) (w 0x2ae0028aab1062 0x14f42ba808f05b5 0x23e34186810662 0x18cc047860710e1))) (q (q (w 0x3c4677878f0156 0x32ac418876103a6 0x257448782031042 0x213c089800708c2) (w 0x14400806f0232 0x238c2bc8b62811f 0x4d4240808f12be 0x20440b4891b120e)) (q (w 0x23e00288af000a 0x17ba055c0050e15 0x23a0b4c4e708c2 0x1445788110156) (w 0x1c00288af058a 0x2ae05f8830811f 0x18620c5c1c50625 0x323c65a42238a8e)))) (q (q (q (w 0x37c573891b064e 0x944418830905c2 0x1a12184c2ab1536 0x77c184434b8696) (w 0x15e608c88108aeb 0x1bc6239898b0ad1 0x20442308575120d 0x147c23d80aa8aeb)) (q (w 0x20442308579109e 0x1409a80070aea 0x144c65a40ab811e 0x11840e6830888f7) (w 0x140478135000e 0xc2623083088aeb 0x53c1ec852f15b9 0x5b40b586a90102))) (q (q (w 0x1b5c060804f00aa 0x13d4179875914e2 0x78441887ef16fe 0x213c184819103b2) (w 0x233c09a84610aea 0x2ac06d808f000a 0x7241894055800e 0x14dc42787ef0536)) (q (w 0x11cc4c487711a4a 0x36c02a890709ce 0x1c230808f0156 0xd2a02ac005026a) (w 0x2072047c6830446 0x167c45040ab858a 0x88e19785a08183 0x202c488872f0685)))))))) (q (q (q (q (q (q (w 0x1ff2111c0070446 0xcbe11183098232 0x228432d853110fd 0xcbc11188b11076) (w 0x4d402a8641166a 0x1fd401d83508447 0x1c15e84611006 0x74c6778d828077)) (q (w 0x12d408e82f71046 0x2cd406f872f0076 0x1540038ae10c82 0x1f1439c403b826a) (w 0x11d43aa89cb0f06 0x1cfa197c46106ee 0x2b4a1a1cdb3023a 0x74c677834300c6))) (q (q (w 0x190419788211056 0x4743a1432f896a 0x74c677834b8226 0xcbc38089c11046) (w 0x190459a8461096a 0x1e0c3e28144865f 0x1d3c3aa89cb0c76 0xddc23a8b7d15e2)) (q (w 0x200c40583510bea 0x2cd4230803b065e 0x15400382eb0c82 0x310442f403b826a) (w 0x22a451385f50b32 0x1904111803b1142 0x15409a8461166a 0x51600382c50077)))) (q (q (q (w 0x289c2fa859915e1 0x190459a81451152 0x36c02a813508c2 0x2d7a01dc0070076) (w 0x181c10689271306 0x1a1434182c30a26 0x139c1a841458672 0x200c0b489048447)) (q (w 0x204a197c2f711b6 0x5a450e87f5028a 0xedc4c28c1d12be 0x4d40038005065e) (w 0x147c071416980aa 0x139c60e88dd10de 0x11840b489011016 0x38e09a80550c82))) (q (q (w 0x1ff44548c1d0181 0x190401d800701c6 0x20ea060c13500aa 0x22c40a28add0a3e) (w 0x51632d8a8c81c7 0x1f1432088a901c6 0x229c27384731396 0x30406d8b0d08c2)) (q (w 0xec02a8135000e 0x2b7423d88e48077 0xb8406384f515ce 0x33bc12881491046) (w 0x200c0ef834b00de 0x11844af898511b6 0x3022060c0050b3e 0x30400340e395be))))) (q (q (q (q (w 0x30602a803b026a 0x5a60e88adf06c1 0x302071c1d101c5 0x1aca111c4610446) (w 0x139c510832f85e6 0xcac147835e8697 0x40447280e381c6 0x1c041a5882303a2)) (q (w 0xcae2cd8461183a 0x32d453c82111199 0x233464c434b967a 0xa5414783211b82) (w 0x4041a5881286a3 0x1c06082230656 0x30602a803b026a 0x208c0bb834b11c9))) (q (q (w 0x1c46d846109e6 0x30402a803b026a 0x2f24010422385ee 0x11840bb860f1052) (w 0xd2c4844021917e 0x4d41118b350042 0x1c06080550076 0x4d41a586e68043)) (q (w 0x30401080550076 0x19dc3734021800e 0x2dfc05f882a8183 0x147c48e875d1312) (w 0x30740c588dd1092 0x62e23086411016 0x88e4058c1d11b9 0x1cbc2798ac71055)))) (q (q (q (w 0x8432089010446 0x1c09a80550076 0xcec320822285ef 0xbdc0108055026a) (w 0x24441a8818a8447 0x84111803b000e 0x190409a805505ee 0x5dc415418b80aa)) (q (w 0x1904480846109e6 0x62c01080550076 0x2cd446e4177800e 0x25945bf42239202) (w 0x24044888de71056 0x88a17bc64108c2 0x1c0bb82f70c82 0x8402a803b026a))) (q (q (w 0x19041a5891082ef 0x840c581770182 0x15401d8135000e 0xee0e880e28043) (w 0x1561d383a31b1d 0x18a2060c01b0785 0xa4412040e38e6e 0xb144574135852e)) (q (w 0x62e143862a82ef 0x8a2111c2e102f1 0x12d42ca42f780f2 0xac630482b08657) (w 0x15c219dc2b715a9 0x1a1223dc62914ba 0x1962216c683085a 0x20aa2bac4b70bae)))))) (q (q (q (w 0xbee3f5884905f6 0x29ca1f3c36507cd 0x15a22bcc81b07f2 0x1744487459f886e) (w 0x175e3b885688b43 0x12307c2770c31 0x172c01046e78b92 0x1734002470b9102)) (q (w 0x3400887428e3b 0x1714454472f8026 0x1ce65818ad48e6f 0x23523b2cb1913cd) (w 0x323242fc1cf1632 0x182c33f442d885a 0x5d408b8d708cff 0x135626a8164919b))) (w 0x1daa4a5c0f51a79 0x1a3c64f476b8ba2 0x25961b48a0692bb 0x4b9c46719fd)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(3,6235476935654773530676),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(16,761166618121920597),(19,168),(22,15237479030928221741094),(29,9445881489758484668569),(33,572014331978825766),(34,140203706269868),(40,262471398990104467993576652804),(42,262470492369517728869279481860),(45,21763099804354644795244548),(46,477902285560816614956411887771),(50,1585320400316006417),(66,487301963811348719686286759906399127740460),(71,633902377437019265721909518510),(74,61662338040781445480423556),(81,131401304367238),(85,864776893919100953),(86,208915732987964),(87,227057406296151),(90,7674638255618497020040),(94,8301940156211544694937),(95,1153027618821611673),(96,99135754459968184181366789),(100,17614096554156082120614521895129235460),(102,15237379929192672763923),(103,202868083433532),(110,12953575596),(113,1481744757793030224),(119,959366236432547868),(128,69825498636373),(129,8560262140434175893637),(131,116558702747783),(132,954862087519273109),(133,1116980129031028856),(135,981897982155915292),(154,102266461036689),(162,208915732930652),(165,572010484829167636),(168,10884056434532395089986),(173,4685864852974482235423),(174,999920078253432979),(175,855787295844065427),(180,9445602257236074406041),(183,3579091739247999860768),(187,1116998268757647385),(190,12819202207),(192,1013398437112578076),(194,53199193144132843315757192),(195,940937193053034739880700846162),(197,13577299093589848498223),(198,32038674276312695781498884),(219,58337349278956849164689556),(243,15089819494550180372486),(244,1932097572764385297),(245,197370861011038),(246,7969754636150751002757),(250,1315079681447600132),(251,1315106069726666756),(256,1031427680908943508),(259,8707908163811694452869),(260,125355601207437),(263,161631296610310),(266,391859901724917780),(267,36876222449880256695910473),(269,1612345847780466735),(271,208914457780309),(273,8117288054694178029629),(279,83571004760117),(280,108209708036477792544997382),(281,1769972931565568044),(284,1612356293946572838),(286,9150598491985956544632),(287,7969898772232433369169),(288,12483674284),(296,1153027620096778400),(299,187473511284796),(300,98966717235224),(301,1067480668727222408),(302,136904230862944),(311,130870278536229392593764366),(316,12544240880419002884121),(317,53199193175658590463164552),(318,131402915176582),(319,1958063),(321,1153027619626934417),(336,864790092622233625),(339,102266125492391),(340,87421376036888),(344,4685941420766358290505),(350,548888),(359,188022797295689),(362,262471398990104467996261335084),(365,544759509646406076895413289100),(366,77378373745324965554774164),(379,8560194570494699405457),(380,1148554809278275753),(381,77379665039883584414122000),(387,107598235323379625314820132),(388,105563787100184),(391,14905541226988472623148),(393,1153027619291398303),(399,106115691282591),(400,140200686117036),(404,1612349146718314566),(405,77380439947316950446899353),(407,1535786852735688733),(408,17114325164),(409,9408686249990872621213),(413,1603340847750225941),(416,1616862092194521153),(417,68916741432133767631241316),(421,140754602696873),(424,1148554807130595497),(426,69827176472636),(433,80273342496835),(437,4685909894469455093780),(438,108311694327940),(439,109411205955716),(447,11953868503918762827780),(448,11953940561512800755716),(449,11953940565911115702276),(458,125359158239381),(460,6641539518845151330325),(463,1612358493708001318),(468,12027664488512367419398),(471,8043748802220925706372),(472,113263121064070),(473,117661167575174),(474,117661570228358),(477,1724939137402576934),(479,1585320400853245984),(485,25569517630),(492,15053020595190753755202),(494,112709740839044),(496,1153058409375604951),(497,113809252466820),(499,262470492295739760873408970758),(500,120406322233476),(501,4501491989479634149405),(502,66526762426441),(508,810733705034899477),(510,15053034108739421585474),(511,12953419942),(512,8560262140434176327816),(516,1612355193830686758),(518,1612355194434920486),(522,1612345847780614223),(524,1657384043480211527),(526,140200484135007),(531,122609909424262),(534,140754602672302),(540,9150598490336890331256),(544,123625283020400502434316292),(573,33249445004549917436936224),(612,1531276106215890964),(613,8412399899736201928725),(615,126035018123768025208995866),(618,1004404982089474194),(621,29319808824936074953621524),(626,1153027620230111281),(633,1121520015226773661),(636,2150173130585465956269840052797468),(645,123160135106716),(648,12986944724889504325663),(667,1585320401322582033),(668,2555846082063747991168796903096350),(684,14905446628855839596588),(691,9445746396616225054880),(693,227055460081737),(698,1153058409174081689),(699,107598382910851810972835861),(700,841853634132009996717025542196),(713,8523653180),(718,1720444884831682607),(719,1585320401457348687),(720,1117018059967373385),(725,1116976278525190197),(726,8120721461),(731,9408699764637844086932),(747,1873550777609060432),(753,14056855885013754445856),(754,267426484283635819374929559620),(759,3579082729299630366751),(760,881516070503235683983752314957),(767,139654687866980),(770,15906472108),(775,16040706225),(780,16040706222),(781,9445881505703013900445),(799,1878068121400131634),(809,12986944727637813633041),(811,940932356833184385908892803076),(817,1720444882952626235),(820,8302025743298712903840),(825,257522057164249048368030130196),(828,231458271494245),(831,33551602609415338357899308),(845,1751936540138848260),(846,123155973701728),(847,8264952076524132671509),(848,1787965337157812228),(849,1878068120661958733),(850,196821105025094),(851,1823994134176776196),(852,1842008532686258180),(853,13134568226422340083780),(854,207266129944668),(855,1391662868097105940),(856,1153058409174278345),(857,187473981046844),(858,3547445),(859,886396503815519383892395081732),(860,3910970977696532979718),(861,115465993148859566548385839),(862,3350797),(863,3350799),(864,14020669547222265462844),(865,6678405983748827086872),(866,1751958533056086060),(867,86869472083998),(868,99135754550044025355288644),(872,3547417),(873,3350811),(874,1866192158128120523177374324523020),(875,3547421),(876,3350817),(878,3252517),(880,3350821),(881,3252519),(882,269902967459890680502558244892),(883,8120885333),(884,14352044320389790793794),(885,14499618272979467206722),(886,1062975419631083653),(887,1819512527466643500),(888,29319919527918515348176916),(889,14942340130748496445506),(892,124825649582289029129879566),(893,3187015),(895,13355860100),(896,125357748232264),(897,8412616116498780954676),(898,999917878962168015),(899,544988887534608416),(901,9150125550795177500745),(905,4686022487208448221209),(909,240188780329896536974230421536),(910,66526292648009),(911,3252549),(913,4686022485559650959430),(914,3252551),(915,3318085),(917,3318087),(919,981897982156275784),(920,80273342496875),(923,1026926276277772352),(924,4058770142157240401956),(925,15827774833589406449672),(926,92368775725188),(927,1026900988382969956),(928,14610298737421724516418),(929,900800198816596040),(930,954843394345042004),(931,864771401797632064),(932,1143994578694602878),(934,5608467797629438206005),(936,1878051627853185044),(937,3449173),(939,8117436686676624883865),(941,2924887),(943,208915732987996),(945,3514711),(946,76774759444280291689177214),(947,963850593599782998),(948,13909417055807135875151),(949,1603336998251765833),(950,684627416702812184),(955,3514721),(956,1008889887535661109),(959,59243416400319521383055493),(960,3449189),(961,3481957),(962,1657380193109024785),(964,3121511),(966,3449191),(967,3481959),(969,1008886589873487968),(972,10810269459887294103618),(973,3481969),(974,810728206269186100),(975,7674638256168252801037),(977,1860053722890649650),(978,657604719426961424),(979,4021795574920931483652),(982,1711434935388872789),(983,1121523865665151129),(987,1711427238203138085),(988,105563385004096),(990,140203706269855),(991,1117012568181407864),(996,3137845),(997,1556519),(1005,881516070650823149021578166292),(1008,13221699716),(1014,208914457526331),(1019,229254953082957),(1023,4501473983878291660877),(1024,136349710581880),(1031,70125667494969168989585542),(1035,1148541612990898329),(1036,1657384043479957551),(1040,391859901724794909),(1047,106115557138601),(1050,66527232278596),(1055,711649014467035166),(1062,9445602264933595349041),(1065,14021128834667986165805),(1066,3726625148994192613393),(1067,574473094970082794893888102536),(1068,188024743510103),(1069,1117003217701371920),(1070,74961702832839809687953528),(1071,65289410661041861532196916),(1072,247610980104290664207699984388),(1073,188022327418899),(1074,12618473765305162850356),(1075,1143997876692066357),(1076,3726679202635618680864),(1078,15089819494548301324294),(1079,3579091739247999860809),(1080,13208364209916231737417),(1085,98966248038465),(1087,4686022491057678901321),(1089,136350113235064),(1092,900818887359651892),(1099,247610980067397176060280905734),(1103,572010485298987040),(1110,196823789428840),(1114,122407650373614628820762655),(1116,8560262138231931338884),(1118,8412670170691841892436),(1120,1026937271394050132),(1122,98966516015165),(1123,9408956492908697215096),(1124,12987079838376689066064),(1125,4381527881579589086982023256965137),(1126,5030582332148317028609694952005752),(1128,1116972980930379896),(1130,98966315237428),(1136,12544240880419607224340),(1143,454914145738465353),(1149,123155570753566),(1154,109961431023646),(1158,208914457567291),(1162,124830999570429164743548966),(1164,1720444882952609823),(1166,1540282755446358089),(1167,1540284404713799759),(1168,99517413433477),(1169,846776247090651269),(1170,210015244501054),(1171,188022797295701),(1172,14021056779272367808580),(1173,436896997509955615),(1174,31435797993686593452908597),(1175,3416421),(1176,3023205),(1177,1148536666665377990),(1178,3383639),(1179,69824827531295),(1180,3416445),(1181,3121505),(1182,4501491996077509541968),(1183,4501491996077509541920),(1184,4501460470880117825568),(1185,9150287705672744869909),(1186,1531274456680013844),(1187,3383679),(1188,3137917),(1189,707149264137011284),(1190,4685864854623413854237),(1191,69825766867004),(1192,9150233644883486449689),(1193,4501501009324749324368),(1194,8006697641899207491636),(1195,977365239832674376),(1196,977347095474798616),(1197,1121515614495309896),(1198,140202833617055),(1199,977347096280104984),(1200,8006697660041149349940),(1201,3137913),(1202,32039670540121858879045636),(1203,9150310206077084893214),(1204,1866130252360779871084523250941964),(1205,30528771438947013885296672),(1206,12950091770787864870978),(1207,123153356161076),(1208,4464580493531580858400),(1209,188022595969055),(1210,3137889),(1211,77077323035185857238147232),(1212,1148554809748234456),(1213,1855536379099480096),(1214,1657391190708453424),(1215,13208364209916433064009),(1216,1153061706769375391),(1218,1153058408301666473),(1219,140754603065516),(1220,3416405),(1222,1049444274347475008),(1223,1049444273005068352),(1224,1873550777474744352),(1225,29319661241973535297241117),(1226,29319919527919614859722784),(1227,1612358493842243654),(1228,210015244632158),(1229,1697924137110798413),(1230,104466222637203),(1231,30528771438947013885165585),(1232,8006598580850152505374),(1233,38386604799000266108305439),(1234,549499634457215014),(1235,689132662241525788),(1236,106115355779241),(1237,8117540287063462060180),(1238,1724939137671037008),(1239,3023207),(1240,1607844447579144240),(1241,262470492037476332793191841836),(1242,136902620020788),(1243,968384434159108228),(1244,5940288492581551792210),(1245,105015844151461),(1246,977365239832690760),(1247,2924885),(1249,7969952819276588228755),(1250,1026904286045216792),(1251,69825767112784),(1252,29319845709414273399390228),(1253,3514709),(1254,7121298999746992775313),(1255,7822144650911939199040),(1256,7895931627206777421888),(1257,725165861937872960),(1258,1612358492365709385),(1259,3449209),(1261,3383655),(1262,1026940575633997924),(1263,69825766866992),(1264,22885113960),(1265,7969862734086948462728),(1266,85837312131222542831747084),(1268,12544240884268099248148),(1269,208913988026428),(1270,1711437683899146269),(1271,53198639728292136364343429),(1273,869298093920936096),(1274,9482747966750613733440),(1275,7969714102104837128325),(1276,711652310518341665),(1277,6678266345769616973897),(1278,42539859956989401428593370732172943521),(1279,1720444884831969359),(1280,3449161),(1281,257520848017045989606123896840),(1282,257520848090832965900962103304),(1284,900825483422638105),(1285,4685909895567288737821),(1286,194071990337596),(1287,4501442453731889610784),(1288,11990861078954968186946),(1289,114861087431616193936982052),(1290,2150158270771006118244577354039340),(1291,2793801),(1292,38387896215219308503482400),(1293,1724931989905834064),(1295,1531278304836354068),(1296,12544222866021097578525),(1297,208915732856892),(1298,3984933619668022165536),(1299,8412616123095850721344),(1300,4685959436814605000736),(1301,1585320401322975264),(1302,12544200349122673680409),(1303,4501442454832206544928),(1304,68010268698602296885641361),(1305,208915397091373),(1306,3514697),(1307,1153027619291390109),(1308,14610298739071461736514),(1309,12544240884268099321929),(1310,7969754636150751002769),(1311,3121493),(1312,14021056770475804819476),(1313,1711418441103614012),(1314,869291495844470845),(1315,66497856896837421320347788),(1316,12101532540045925859396),(1317,4501419931885596278804),(1318,4501491993328126410772),(1319,1855542426279256084),(1320,114861087431616193937244228),(1321,106115557138606),(1322,103915996954781),(1323,12986944727638753157151),(1324,208913383972924),(1325,1878051627853185084),(1327,32644834489262066062721056),(1328,140203706007647),(1329,12101519022650443767878),(1330,1148538865956675741),(1331,208914457813083),(1332,3481929),(1333,257515709381291294091886362632),(1334,109960827248721),(1335,864776896871931929),(1336,27808430166941764950327304),(1338,869299192425062449),(1339,36573843403010710727557149),(1340,140754603065537),(1341,7121298999746992791697),(1342,414379000178745364),(1343,53332153065504),(1344,15385327710792890228828),(1345,3579091736498281168928),(1346,1535784654316535844),(1347,62870046267194771252543621),(1348,4464580494630958309396),(1349,4501442454829589061661),(1350,208915397386332),(1351,208915396993069),(1352,27717001278),(1353,161631296610313),(1354,9187383865151929393300),(1355,864776894657568821),(1356,15200585535083281694788),(1358,572016533284044848),(1359,1044928033289609351),(1360,4464580493531111112735),(1361,815247201072816281),(1362,15680218908594258329636),(1363,4685968447862418890831),(1364,4501419932985309233172),(1365,549486988999696413),(1366,1612349146718167110),(1367,1860047126223577158),(1368,1585320401457291296),(1369,1531271707766267924),(1370,1531271707766267929),(1371,4464580493531580465181),(1372,12101532526851584565256),(1373,5213094309532466471032427897823368),(1374,210015244730462),(1375,1531270608053313556),(1376,2150128559605231334346751075393563),(1377,123323420585954960468361248),(1378,208914457518133),(1379,391859901724598292),(1380,13577299093589848334373),(1381,66497856833787026402869393),(1382,77380070868302693309612176),(1383,31435797989182994160844832),(1384,196271013724220),(1386,195720318328868),(1387,1013430327178879174),(1388,1117010914081538168),(1389,140202833797313),(1391,106115557081245),(1393,1950076232515354632),(1394,3579082729299630088217),(1395,4685855845774556110868),(1396,197368176328774),(1398,4685855845774556110873),(1399,14020340728922922254373),(1401,38387490355314592152240172),(1402,102762421323924269040902169),(1403,32947139699609123282173998),(1404,4706083593994918255748191616147592),(1405,4058770142157039075366),(1406,15237911423771919179828),(1407,69825766850598),(1408,69825766752294),(1410,1153027619291398301),(1411,6641544022997823684660),(1412,77379554481080115515695264),(1413,1013431426018943123),(1415,267426484283635825972804730953),(1416,703177750965524787600768081940),(1417,5760439563852157033776580529463316),(1418,77379554476576516559077533),(1419,104465484284057),(1420,7969898751339095335045),(1421,25233924169),(1422,208915397386300),(1423,6678387953955142148188),(1424,7969808679346279424133),(1425,4685864848025203187729),(1426,544992735691169852),(1427,572023680109609020),(1428,1116978477548675157),(1429,207264250781766),(1430,9445881489758954578080),(1432,25703686248),(1433,544992735825420370),(1434,1153058408905646249),(1435,1153027620096704657),(1436,1711427238203236405),(1437,210562785665109),(1438,17114341542),(1439,572023680109625406),(1440,103366240837765),(1441,103366240018453),(1442,4686017987457581563935),(1443,1148554809076883615),(1444,3791270980090854567143082680981641310079336452),(1445,12101532526851450413073),(1446,15089778950056423038980),(1447,25569468520),(1448,544996035299967056),(1449,1153027618216861757),(1450,810731503931105332),(1451,1711434934314827805),(1452,1711467372256657437),(1453,16040575151),(1454,4685941416917597757448),(1455,1612349146718314534),(1456,4464580486933705367572),(1458,1657394489109315632),(1459,140202632265839),(1460,25636626526),(1461,6493974569610130817105),(1462,8301994206003069091976),(1463,1612344197774909478),(1464,210562785665106),(1465,572004986935320607),(1467,4685864854623078293529),(1468,12752109736),(1469,572012684321996838),(1472,1720444882482896927),(1473,140754602934335),(1474,2150183033198643116711202311913476),(1475,14315051745353585434628),(1477,564567155771003225575670390932),(1478,15385071003414905454628),(1479,140754602934444),(1480,12101532540045925842952),(1481,7121298999747663880337),(1482,106115355779217),(1483,15053020599039849799746),(1484,64079746868077093224218708),(1485,13577299091390624038989),(1486,12986944727088862855199),(1487,66527232172105),(1488,140754602025055),(1489,9408690750841318310024),(1490,3023129),(1491,8412584580857035210768),(1492,4685909895569302077472),(1493,136353871233054),(1494,106115690905630),(1495,77078171589914098054824056),(1496,70126147029229947958919301),(1497,1148536666665377993),(1498,4464580493530171154449),(1499,1144031963700273247),(1500,1612398076529279077),(1501,981897982156210240),(1503,62871559003799854209179781),(1504,188023132897367),(1505,445704356902973991371409989684),(1506,202317321011280),(1507,846776246755074181),(1509,118210385412126),(1510,136349710483486),(1511,869283249304879120),(1512,9371954918370355814558),(1513,1585320400853270560),(1514,25502244924),(1515,208915732930620),(1516,14020552433291055759420),(1517,9150593972991958581408),(1518,15385052987366860038180),(1519,124828970383548359155310644),(1520,25502244956),(1521,208913383784507),(1522,208913383776285),(1523,136353871331448),(1524,1720444884831576111),(1525,981897982156111924),(1526,9150274177280133292119),(1527,572004987136647199),(1529,15385052987366524493901),(1530,208913383825467),(1531,1612345847981678639),(1532,1153061705090981983),(1533,4381498180692119082354278908608564),(1534,108211847831765446487040032),(1535,1657385142991847469),(1536,1603340847951945796),(1537,210015244607582),(1539,115465402853049207104331808),(1541,114861087431616193937047612),(1542,108312969494662),(1543,194070111248454),(1544,9408956494009484279928),(1545,95507501216557454743404572),(1546,1603340298196131908),(1547,1720444884026376251),(1548,3088743),(1549,1010265461440143035058914607136),(1550,1153058407294771353),(1551,981902380337037398),(1552,15348145979623324852294),(1553,940942028239799860733904650276),(1554,14056905430107817787460),(1555,8117414157133615939717),(1556,4685909895569302061088),(1557,4685909894467642720287),(1558,122408425186410819356295234),(1559,119688342092277903713206338),(1560,8228216247351033626654),(1561,227057674731582),(1562,1657381844255637552),(1563,1008921229187940551),(1564,1585320401457127453),(1565,3984965147614998175761),(1566,9445602263833278390417),(1567,15385052987366860038212),(1569,107598382910851810973065293),(1570,1589821251701473300),(1571,208914457788507),(1572,972895730905194655),(1573,574473094970082794893887996036),(1574,29319919527918515347783700),(1575,140754602934478),(1576,12544200348022960726041),(1577,1008889885857685557),(1578,38387896273767753061204000),(1579,4686022487209388245024),(1580,56494400865974703510676314020347281414),(1581,1842000837849948164),(1582,1531270608053313561),(1583,13134550210374361784388),(1584,13134550210374361784393),(1585,12027664488512367419431),(1586,1657381842846081063),(1588,109959686258755),(1589,7674638256168252850309),(1590,12986944721041146249247),(1592,1148538315999994054),(1593,12544240884268098854917),(1594,631416522428840292863070142502),(1595,3579091735397427052573),(1596,23690420328),(1597,4464580493531580956704),(1598,1711434935858372661),(1599,131405062922374),(1600,1585320401457348681),(1601,4501491996077509025817),(1602,77379554490087314904653984),(1603,572016533284028496),(1604,103915594154037),(1605,229256362500156),(1609,972865490711117959),(1611,436900846740512800),(1612,1148554809076883646),(1613,7969898762884168753285),(1614,23690420325),(1616,36573843403010711197311001),(1617,53332421566496),(1618,208919893680220),(1619,229254953140284),(1621,188022327492681),(1624,122060287959175),(1625,267426484283608800525608779796),(1626,140754602934465),(1627,140202833854657),(1628,9445881505703483990150),(1629,1153061705292841120),(1630,9924825746548594450498),(1631,196819158687817),(1632,33249297399069380650074144),(1634,4464580493531446640672),(1635,4538335942979625869344),(1636,3579091739247999680544),(1637,65289853509024612403519621),(1638,3080313),(1639,36573843403009611350540319),(1640,1720444884026613847),(1641,2891897),(1642,4464580493531580456989),(1643,436891499952046112),(1644,9445881505702140706868),(1645,9187487474335262245016),(1647,4058752124459726594118),(1648,15301812291),(1649,4686022493257373302864),(1650,194072326127710),(1651,4686022487209388146720),(1652,4686022487209388089376),(1653,75263934305763913476087968),(1654,9187491980684071280793),(1656,12986944727638283100185),(1657,9187528000683587739782),(1658,1153061708313141463),(1659,12544222866020157857817),(1660,1585320401456848913),(1661,3579082729299630088221),(1662,8117540287063193264261),(1664,1787984030600568836),(1665,77379554490087314904318097),(1666,15385021453371428806681),(1668,12986944728738600050713),(1669,1612420065218281542),(1670,107598936313174022259507261),(1671,33249445004552116728627268),(1672,125349694873667),(1673,1585320401456799761),(1674,7121289985950399848601),(1675,68010268698602297154412704),(1677,25233924197),(1678,8302007694811383079048),(1679,1153061706366836926),(1680,13577299091388744867857),(1682,12986944727638752878617),(1683,8191327264457878995078),(1684,2576128491667288936085707345477676),(1686,1153027620096704561),(1689,9445746363622755115089),(1690,126035018141776923609833493),(1691,633902377437019264621860823188),(1692,1013429776952729733),(1693,1144031963364728927),(1696,1585320401457225760),(1697,114860054476998459374772294),(1698,4685968444013859741728),(1699,711647912471830561),(1700,8265145769249180598430),(1701,1878054376632254524),(1702,981897982155882520),(1705,7859218291844841676948),(1706,1958031),(1708,17614238560735380151456110419145769004),(1710,454915245249994790),(1711,210015244525655),(1713,136353871233048),(1714,31435650392701960785756168),(1715,12953444521),(1716,1720444884026662999),(1717,1121515609998917656),(1718,32519615815150316170870776291770212797987491790892),(1719,9187383869000824160409),(1721,136349710483542),(1722,954846690396577816),(1723,1121479876609286168),(1725,210021687222394),(1726,1585320400517333021),(1727,1531277205459083284),(1730,227055460081734),(1731,13577299091390355546160),(1733,1008926177124515936),(1734,869294245563105428),(1736,9408852893623049855136),(1737,954848886466486293),(1738,8560081978854747472005),(1739,12617996332616565514313),(1740,119687567288493311217205314),(1744,12986944728738130567199),(1745,990909029500002437),(1746,66498890031625530464845957),(1748,869283249036984348),(1750,25636626494),(1751,7969952794534355206277),(1753,972865490711109768),(1755,841870561897736514734740119572),(1756,13134550210374361653293),(1757,85772174868508),(1760,1148554810150625470),(1761,196825937076325),(1762,8301994206003068993669),(1766,12101532534548837507140),(1769,1603338648727093284),(1770,1612420069446189154),(1774,1143997876692525109),(1779,1148541612990996637),(1781,1612380483202383973)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21824c1c5c916c9 0x170c1a0486186ca 0x225e1b388968683 0xd2a199ca550665) (w 0x149467c498b8d1a 0x27661b28b849383 0x2bda4f3c68f1a6d 0xd9c02a49f18bce)) (q (w 0x19fe2f4867e80ab 0x136a339c0df0ce5 0x172c43f44db88ce 0x1760df805c90ff) (w 0x1ce2158c5cb0561 0x174456747398b86 0x28764b28b48940f 0x225a4bfc5c712fd))) (q (q (w 0x6fc0db403d807a 0x225e2e78b1e836f 0x8252ec5e718b1 0x172c4714a738b86) (w 0x5241ca83ce9537 0x208c06f888a872b 0x2b4e2e28910959f 0x120a56ec8d516a9)) (q (w 0x45c5834ae18b66 0x2bc6321888c95d7 0x2bde04380ff02f1 0x5640c48d390165) (w 0x9ce13982409607 0x2c0a583c45307ad 0x1e720e0c0870382 0xb240bb4b0381da)))) (q (q (q (w 0x2c36390838282ef 0x20e258fc87b1131 0x181c3de4b2f833a 0x3a407c87929693) (w 0x2d8e04d80b296ab 0x2d963f7805911c5 0x2dd6161820d1ab9 0x2aba150c2c90541)) (q (w 0x11342c64b7d97f2 0xa6c1af4b7f894a 0x2e262e588a0970b 0x15b469281970fe5) (w 0x13b62768572977b 0x2f263f981ab0fa9 0xac2057c0af1579 0x2ba158c87f0c6a))) (q (q (w 0x10fc27640af928e 0x182c1d1832889db 0x2fc6601891690ff 0x1d0a5fcc0f508fd) (w 0x18246684c0580d2 0x31063f0847e9813 0x12b403d85db07ad 0x741c14c598716)) (q (w 0x3662633c3c50782 0x1ea2637cc670e3e 0xf42057c651015e 0x1fd2646c5db0716) (w 0x173445042a98552 0x32462e68802991f 0xfb25fcc4ad17f1 0xe9c2444c958a26))))) (q (q (q (q (w 0x32a62348484993f 0x1ade1ce88630d6d 0x2aba518c1d71461 0x18245574cad874e) (w 0xb7a661c39d195f 0xa6c53d431d863a 0x147415888a094f7 0x24d44ed86b699bb)) (q (w 0x14c02b876f0d6f 0xe74502857119df 0x6b40da87d699ff 0x34664d381489a0f) (w 0x30fe2e88377187d 0x2a8c148827b0441 0x1d40e7808703fe 0x150c24c848e84f7))) (q (q (w 0x348e2218bc48523 0x34ae1658adb1155 0x2252697c2c91129 0x293a698c2c90c92) (w 0x22b427380c713b6 0x20bc59e88ed057e 0x21f4455864b03fe 0x4bc39885e70596)) (q (w 0x242c2e288f9024e 0x34ac4818d311a5e 0x237a43ec91711f2 0x2de2456cbc50886) (w 0x1a3453c827f0696 0xb144558d2b864e 0x19044854d31922e 0xcdc21486189a6f)))) (q (q (q (w 0x1a2c3428681091e 0x225269ec49b0a86 0x244c6988d3f8c8a 0x1244247487d90fa) (w 0x48443e880c9a63 0x31f4455487d91f2 0xeac2474d4f912a 0xddc60a4d518932)) (q (w 0x355e096884a982b 0x356e3dd89db1b85 0x35862f685e70cda 0x2252675c1d919d5) (w 0x2f526b8c64505d6 0x33ac4558d711ab6 0x358426c84f5105a 0x34dc24d848f0936))) (q (q (w 0x346a5eac64311da 0x1d7c3e08ceb93ae 0x192c41688ed09ea 0x4bc48587311246) (w 0x2254455882f0c92 0x49c16482cb004e 0x20345ea89130bce 0x2f5647c887d0242)) (q (w 0x242c69bc3770ce5 0x20b447685c111be 0x190c32c89850c82 0xb14455869109e6) (w 0x203469f80270bd6 0x192468d890a8bd7 0x26643e789d71a5e 0x20342f485eb1226)))))) (q (q (q (q (q (w 0x4845ea85130916 0x1f3a2f5c8f910fa 0x14944858c0319d6 0x275e096884b0c92) (w 0x275e4eb86451225 0x2f565f885251aad 0x2f524ebc9d711f1 0x275c4814bd58cee)) (q (w 0x275c117889493af 0x23e42f5887d0242 0x14942f68ce8845f 0x275e096884b033a) (w 0x237a5f8c19d1aad 0x1f445ea49d793ae 0x190448586a50f1e 0x144c5144bd5872e))) (q (q (w 0x179c321848f11da 0x275c24f8bf117aa 0x17ac481822f1226 0x23e443e8121101a) (w 0x17ae2fa8a28845f 0x21f627782f3145d 0x1d124ebc5230add 0x1bc0318bd58226)) (q (w 0x25fc0f8867e97e3 0x1d84497878f15aa 0x18d432e84870eba 0xe742fa866f0fda) (w 0x15ac5d08aae8fdb 0x31843f64ce9873a 0x166467487bb0efa 0x22dc3458645111a)))) (q (q (q (w 0x1fb647388d70ba2 0x2e065c0894917b1 0x123c674ccb10761 0x34be164880499d7) (w 0x1f6e38187db1125 0x34fe0d7819b0fb1 0x355e40382c911f9 0x235a6adc53d1969)) (q (w 0x30026b0c7e500b2 0xddc6004d71925e 0x35462a08d509af3 0x321624c85411909) (w 0x360620f80110761 0x9a681c5411a05 0x8840134d838bb6 0x19e03380269b13))) (q (q (w 0x3732532c4ff14c9 0x49c1b64d8f8b96 0x1d6c48e4d9b825e 0x222a3adc4611af2) (w 0x1e9248ec7dd00ee 0x1dc03887d90222 0x1f8c0888c0480ef 0x52464980771082)) (q (w 0x30161b7848e80ef 0x22923e4c7c90cf5 0x10fc5cd4d9d800a 0x367e28e82b09737) (w 0x30e26d3c1191085 0x11145024c39981e 0x197c32e89f09b57 0x36d632088ea9b63))))) (q (q (q (q (w 0x239c28f820d1aba 0x357608c88430242 0x27d460e827d14f1 0x235c451811d11e6) (w 0x18241dd8d6884fb 0x190447585c304fa 0x83409088e71aba 0xd7c10e8b1684fb)) (q (w 0x23a44e786910f5e 0x87645182c104fa 0x21d45f881fb0441 0x17d42988a9d050a) (w 0x2cf447580dd11e6 0x1ebc2e086410586 0x4743a281191086 0x228c09088e70226))) (q (q (w 0x2cf4479427d843a 0x239c09989591b3e 0x74458243bb8242 0x282c54e8825050a) (w 0x23ac18588f30bea 0x170432082c3167a 0x228c322888d0cb2 0x9f4474851f043a)) (q (w 0x464421812111ce 0x874451864f0776 0x2c6210ec27d11d2 0xeee09988d712b2) (w 0x27b441281d11b3e 0x18246b487cd1272 0x9f4474821d13ea 0x1914446864f1146)))) (q (q (q (w 0x4743a2812111ce 0x18d463e421d8226 0x24e449a89f1090a 0x1dc43b78311061a) (w 0xa2c22485710e36 0x68c65182eb0a3e 0x13bc6638a8a84fb 0x9f43f281cf104a)) (q (w 0x9f60d1851f116e 0x13ac1dd80551505 0x11a45458a2f104a 0x147c00b88ed0c6a) (w 0x110c1dd430d9946 0x13bc3b788250a22 0xc3424285ef126a 0x9f40d1851f05d6))) (q (q (w 0x22340d1864f14fe 0x210c09088e70c8a 0x44c08e87450232 0xbe443a427d843a) (w 0xbac3208b8111e6 0xc3633f862885f3 0x23ac5c087ed11e5 0x23a417582f90c82)) (q (w 0x239c421821d04fa 0x191444681210232 0xbe6162880484fb 0x191444643bb84fa) (w 0x144c64c43bb8776 0x228c1938b7508d3 0x12221ddc8eb0776 0x122649a8aaf1742))))))) (q (q (q (q (q (q (w 0x17be0ec8adf06b5 0x23ca098c0c30261 0x266238dc3bb1b3e 0x14c415847ed8a26) (w 0x1a4414d8312939f 0x1f940e582c51146 0x210c2e38b5d088e 0xc4e13e88050a62)) (q (w 0xc4c02b80530d51 0x218c655876b07b2 0x1e44293877d0ec6 0x275466f8aa7155e) (w 0x201447688b70c12 0xe742e3859904fa 0x23a41dd88f311d6 0x191444688750e36))) (q (q (w 0x15442a58bea8627 0x1c6e24e85948777 0x319a364c3f70d91 0x14d23b1c5f50c4a) (w 0x136433a453592da 0xdc42d2847f0ed7 0x21d62828d168b4b 0x524b6c4171365)) (q (w 0x107c1d84a0b85e6 0x2a9e2808b089507 0x2662584cb2508e5 0x150c38d4b179662) (w 0x30fc2eb471b8d1e 0x1bdc1464b3189ce 0x110c59846f78466 0x2d7662285689663)))) (q (q (q (w 0x24a61b985fb1251 0x2e062dd8c630b71 0x2a925d0c4dd188d 0x1a4459a4aa58c66) (w 0x3116281847e97e3 0x182432d80cf0c55 0x2d82067c5f50b86 0x1d325b0c4f5164a)) (q (w 0x1d32623c5970952 0x311e3478c4703be 0xec421483270d0d 0x123a631c68f0a86) (w 0x4846a64cdf8936 0x357626f86709a2f 0x345a6dec6450f39 0xfa41ee83e30596))) (q (q (w 0x36f41628d169b7f 0xfa41f18dbf0f7e 0x2e7460d4dbf87ba 0x371e2fd866c9837) (w 0x24a26e4c3b90b4d 0x32fc4d94dcb89e2 0x32c06c86a69b9b 0x373e16488d08d4f)) (q (w 0x126424789470fd9 0x2e7c328872f0f52 0x192c32487450e7e 0x23442e4860906de) (w 0xf741f483e30c8a 0x139c32d86ac8fdb 0x1d1439f85c90ca2 0x1914325864911a2))))) (q (q (q (q (w 0xf8c1f487ed1b16 0x4843a646ad87ba 0x2e023f6c6ad0f3a 0x118c6e8c7410e4a) (w 0x276c21b8443087e 0x17d45278c87149a 0x36c27385c30b32 0x19043a2873f0cb6)) (q (w 0x1cc43f687bf0c86 0xf741f183e906c6 0x1824090876d0902 0x37aa3f6c6ad0f3a) (w 0x170c3e782c30f1a 0x1904289873f16d2 0x1824185836f19be 0xf741f187ed1b16))) (q (q (w 0x4843b68dcf07d2 0x1dba3f6c6ad0f3a 0x1d0c22185711866 0x14940ce8c05093e) (w 0x4b43b6883f0ab6 0x19dc1f183e90242 0x2b7a2adc55f0fda 0x262413c4c05813e)) (q (w 0x2fc43e680150e86 0x1db439e892509e6 0x19043a281210e7e 0x362c66f86430a26) (w 0x36fc5dd836f0ab6 0x1fb41ee83e907c6 0xd6c4dd836084f3 0x173c32489dc8ab7)))) (q (q (q (w 0x1fb654887a88e87 0xb2468b49bb8ca2 0x9e446886ad0f3a 0x9e61ee83e307d2) (w 0x1e72356c4e70ad1 0x1efa68bc2c90c92 0xfa41f18d170c82 0x345e090876d07ba)) (q (w 0x1dc45c8813b0ae5 0x139c61f8dd78e6a 0x1db41bb85d10886 0x376668b873f0242) (w 0xb246edc64b0f39 0x378632188d11bbf 0x11cc6f1c6351519 0x225c4c48939018e))) (q (q (w 0x1e7432884e70f56 0x9a6f2c2c90b9e 0x1a346f4c49f130a 0x1cbc6f287bf1bdb) (w 0x1d1468b873f1bb2 0x1d24090876d1bc2 0xf8c6df8bbb04f2 0x2b6c6c583dd07d2)) (q (w 0xfa41f18dbf1776 0x9e613c874907ba 0x1d5268bc54319bd 0x2a962398a4d154a) (w 0x13ac26e851b1365 0x18c4662857104ce 0x1d344684dd98c52 0xfa439784ab095a)))))) (q (q (q (q (q (w 0x19fa3a6c3dd07c6 0x18a40f8865d09ee 0x2b545628b1d0cea 0x1ec449789390f36) (w 0x378617985f50f56 0x19426f2c68f0695 0xf3c00a84311bc2 0x373c6a6807b17f2)) (q (w 0x1d3432188d10b9e 0xdb41b186470e7e 0xf8c1f4872f06de 0x2db23a6c73d07ba) (w 0xb245dd8d4d00f6 0x7446a94b6d858e 0x2ce46e78bbb1a9a 0x143432887ab1272))) (q (q (w 0x1cfc2e785f516da 0x190c323847d11a2 0xf741f183e90e5e 0x11f63a684d90e7a) (w 0xf341e9807908bd 0x23442e48020879b 0x1cf439889dd0c82 0x9e423e8c1f0e8a)) (q (w 0x1d361f183dd07d2 0x2eec32d898b0e91 0x139c06d82c5149a 0x12c425b8d8b0eda) (w 0x1d342cd85f50c9a 0x118439e82ab0e5e 0x9e423e8745183e 0x19361f183dd07d2)))) (q (q (q (w 0xfa413c86e7183d 0x11f43a283dd07c6 0x1db4162874688fb 0xf4c1e6807b17e2) (w 0x193423e87bf0bba 0x1cbc1b7836d0e7a 0xdbe1ee83e307d2 0x192c3a2447d9b7a)) (q (w 0x11f44688743000e 0xfa413c8c1f0e62 0xdbc3ce83dd07c6 0x1cc4010436f8e7a) (w 0xf741f18279183e 0x1cf41b785cb07d2 0x110c61f8c2088fb 0x16bc15c8c0a8c9b))) (q (q (w 0x2624497893911c2 0x190c3a2473d86ee 0x1824438447d88fa 0xbd435d89b28e87) (w 0x1d1e27b84e305ce 0x1d362338a670905 0x143a28ddf0ed9 0xf8c13c8c1f0baa)) (q (w 0x11f446883e907ba 0x252c23f498b86de 0x138c6c5810f0952 0x15a2087c4d909ba) (w 0x2772533c4430a2a 0x43c54689dd8c8e 0x143a2836d0cba 0x2c6c3d589390baa))))) (q (q (q (q (w 0xf741f18279183e 0xdbc23e88d107d2 0xe74633410f9316 0x2db62fd8d990e3e) (w 0x1cc4546866d0ad2 0x24e42ea800506c6 0x1ecc3bb8a350f56 0xf8c13c8c1f1636)) (q (w 0x11f446883e907ba 0x19fa5fcc36f0886 0x1cfc2fa8629158a 0x192c3ce8a8f0c8e) (w 0xd8c2218bf909d6 0x24e42ea80050e8a 0x2c6c3d8879b0f56 0xf741f18279183e))) (q (q (w 0xdbc23e88d107d2 0xbcc58e4bf9821e 0x191c07a873f002a 0x2c6c3d5893908fe) (w 0x362c254864b0f3a 0x143a2898b17f2 0x11f4468836f0baa 0xf741f18279183e)) (q (w 0x19c2610c36d07d2 0x308426c85031416 0x2fe46c5864b0f3a 0x24e42ea80050e8a) (w 0x9e460f8b1b0f56 0x23441f483dd07c6 0x2772505c36f08fa 0x5417986750bea)))) (q (q (q (w 0x24e42ea80050e8a 0x9e460f8b1b0f56 0x23441f483dd07c6 0x2db24eec36f08fa) (w 0xd8c39886750bea 0x1eac49c85d5000a 0x1ddc2218569146a 0x11f44688b1b0f66)) (q (w 0xf741f18279183e 0xd5a5b6c36f07d2 0x18c45dd8285065a 0x2db4170866705d6) (w 0x15a40c8851f107e 0x1ddc2ea84430ae6 0x2c6c3d8879b0f66 0x282c32d874906de))) (q (q (w 0x9e460f847d11a2 0x199e1f483dd07c6 0x362c5b6c4a91889 0xdb44ee894b0cce) (w 0xdbc2ea80050e8a 0x9e460f847d11a2 0x262c1f483dd07c6 0x175400287451bb6)) (q (w 0x307c23e88d106de 0xfa41ee83e304f2 0x26cc2b18d968ccf 0x18c40f882671bb2) (w 0x110c27585a90c52 0x12a43238d8b0e7e 0x24bc1b1873108fe 0x1ddc3d489350f56)))))))) (q (q (q (q (q (q (q (w 0x2c6c3d8879b0f66 0x197c31a8633021e 0x192c3ce8a0b0cca 0x1d144c5866709b2) (w 0x23441b785d5000a 0xf8c13c8c1f08fa 0x43e1b683e907ba 0x311c3478b8508b9)) (q (w 0x2eec1938d8b03be 0x5401382c709de 0x192c3ce810f01ea 0x196c3a4866709b2) (w 0x143a2898b1416 0xedc23e88d10baa 0xf7413c8c1f06de 0x32c2087c3e907c6))) (q (q (w 0x77c4bb43638a76 0xf8e31a848686db 0x11842388a171b1d 0x199e109822088fb) (w 0x2c3a1e8c45507a1 0x2cf2398c6350c66 0x1d1c58e473f8092 0x17d432d875f0ed2)) (q (w 0x1ea44a387ab1272 0x19b23a2c7b10f36 0x13d444b47478e62 0x844551882711ce) (w 0x7fc03782bf1746 0x223c32488f70c96 0x9c1658807058e 0x44c08e87668e93)))) (q (q (q (w 0x25de08987669297 0xc5449289751b41 0x239c47a8bb7108a 0xb2c40381190cee) (w 0x39c07b876692eb 0x201c07b87489317 0x25dc163888f0596 0x25d447f8749823a)) (q (w 0x223c32582cb100e 0x4744c54975858e 0x17145934977857e 0x239c05e882709ea) (w 0x23dc4bb82e10c96 0x322c3d540bd8c92 0x2f446c85d30ca2 0xb8432488f70cb6))) (q (q (w 0x252a05ec8ff12ee 0xb1c44780bd03fe 0x25d401382cb100e 0x2f616588070e92) (w 0x292a2e9c06116c5 0x1abc15d86370c7a 0x24bc18384708d5f 0x14c35b43079312)) (q (w 0x13ac2b946b780ae 0x2c24bac43b0e93 0x7544bbc0bb084a 0x27761498ade9317) (w 0x29ea505c40308bd 0x2c418f809f15be 0xa6c015803103f6 0x18de31b8b1c9497))))) (q (q (q (q (w 0x32495c19d1255 0x262e28384ff1316 0x2a8e28384ff0019 0x30e06180c502e1) (w 0x19d2587c4d302c9 0xe0a5b1c2f50bfa 0x18dc15d4b8587e2 0x1e1c3c186b50f86)) (q (w 0x343231bc5f515aa 0x3d45b647878c66 0xf5c229825a96db 0x1432376c38f0dda) (w 0x30a2286c3db07ca 0xeac0064bbb8a3a 0x100c5f543af875e 0x277a210c4d10842))) (q (q (w 0x19ba5a9c0cf16a6 0xd7c170830b0796 0x17d45a9828506c2 0x1c43543618cb6) (w 0x115c2288bea96a7 0x1f740198d1c97f3 0x1bc142828b0452 0xa0614080a48067)) (q (w 0x1ce24bcc4b512f1 0x1bc019822503de 0xd045af820d10d6 0x226c30485f50b86) (w 0x190444984b512f2 0x2ea019c7af110a 0x35e2017c149005e 0x9a4bcc7c10f02)))) (q (q (q (w 0x30860a48c1f80de 0x118410bc731042d 0x190c4468121111e 0x136444580330b82) (w 0x1cc632088930bea 0x1cc4614c5dd10d5 0x30a401947318066 0x150c65c8d169853)) (q (w 0x190c4468007111e 0x170400488950d16 0x223a622cc290066 0x22141a089d50242) (w 0x30a4445873119da 0x311444d86411126 0x774017473190d6 0x10c422382850fba))) (q (q (w 0x1cc42898ce3153a 0x1bc622889b0cb6 0x224c25a85f510d6 0x222c01985c10c82) (w 0x2b34341402f9852 0xbe01788d48067 0x20e2398c3410d49 0x198455e411b8236)) (q (w 0x1cb439286eb185e 0xefc5fe8dd08dd7 0x2b3609688388e5b 0x4b44474bfd8a4a) (w 0x68c08d87fa9853 0x24082411b8366 0x4bc093879c820b 0x2c8e1458b22985f)))))) (q (q (q (q (q (w 0x16442cb853b17f1 0x340c2828bea988b 0x31160eb8c4509fa 0x31fa623c69119e9) (w 0x150c2478c7f9962 0x21aa623c49b188e 0x321a623cc4717e2 0x1f7440d844709ea)) (q (w 0x2fc40f081d91116 0x170443585f506c2 0x223432088930d22 0x1a4424d86590c86) (w 0x1c2e3888a9917 0x190c446889517e2 0x21ac65cc6411126 0x224a645cc8b111e))) (q (q (w 0xe841e14ced8c8e 0xb5267ac46f10da 0x91456a4d03862e 0x9a686c5f91306) (w 0x37241944d1797e2 0x1eec3e089db0f02 0x32e44474d1d8b32 0x322c44d4c47988e)) (q (w 0x30a2623c027188e 0x224429288390a3a 0x2232645c899188e 0x1ddc321856909ce) (w 0x110c32d8abd0fa6 0x353632d8ce49973 0x311c4488c8b1971 0x2cc45784c8b9132)))) (q (q (q (w 0x19044498c471122 0x190461f88929973 0x139c44985c71bae 0x19043818c471122) (w 0x31fc3404d53876e 0x1fec2518c7f891e 0x2254003888f1aa6 0x171c65c8513076e)) (q (w 0x223434686411126 0x322c44d84430c86 0x21ac44c8c471122 0x1124672856e988f) (w 0x76c40d87dd09de 0x322e32d819103a2 0x20e440d8b1915d5 0x11242b781a10356))) (q (q (w 0x65c57588389973 0x269e44689a701f2 0x2e405983850129 0x10c40258047079e) (w 0x3d407c856f06de 0x31c1b5888d134e 0x1f7448e8db30292 0x14746458d4d1972)) (q (w 0x222c25b8121111e 0x12e2738af0808f 0x170c6004047808e 0x31321b5c5f5012b) (w 0x2da24d3c4e708c2 0x4dc5278aeb928e 0x190444985eb0bea 0x1fec321888d09ce))))) (q (q (q (q (w 0x222c68b8891008e 0x123a023c899188e 0x127c3dd89db1b86 0x2a3209bc6411126) (w 0x190444981370096 0x11c289851d111e 0x222c68b88910cb6 0xd62023c899188e)) (q (w 0x21aa025c6830c1e 0x222c346849f130a 0x22342e18b52826f 0x225432086431126) (w 0x226c09b888f0c1f 0x11e44c8c47008e 0x4de23084e715c9 0x19c2506ca0d0ad1))) (q (q (w 0x2b7c13086751b62 0x2cb40b44b5385c2 0x1dc4515416983a2 0x18d46264b2d987e) (w 0x1bac5c04c3f927e 0x311e4ed89470dd7 0x30924bcc9790e8d 0x174451d8a8d0c72)) (q (w 0xedc44987030bea 0x2c144ee8b368e07 0x30966748c7093bb 0x1a82140c42f0501) (w 0x63a217c05700a6 0x2b32350c357180a 0x10c46628c05833a 0x172409087fb09b2)))) (q (q (q (w 0x19fc696862e9917 0x231433688850bf6 0x11cc584863505c2 0x206c1fc8be516c6) (w 0x130c27d84fd111a 0x160c2c2844d17d6 0x24e43cd8c8b1122 0x19443d587b11312)) (q (w 0x100c26c8431110e 0x2212645c1210b92 0xe6c1f34cb98236 0xfe45444ce58742) (w 0xe5c54185b9023e 0xc2c1ae888499d3 0x2c9c6d682e1118a 0xa146748c711136))) (q (q (w 0x2f945b1867f0c5e 0x13f4446881b1252 0x10c444384c309f6 0x24e44c485c909b2) (w 0x1ea44a389db0f56 0x222c58d87b10f36 0xd762c285831916 0x18bc185884d1109)) (q (w 0x18246d682e11a42 0x1f74499889b164e 0xd745f58bf91b02 0x136421885830b0a) (w 0x1ea44a385c90806 0x222c58d87b10f36 0x30dc247435d9916 0x322c201842106ba))))))) (q (q (q (q (q (q (w 0x125c60287fa86bb 0x116c66283e50a12 0x322c1ae857f1122 0x172420184d90862) (w 0x6c45c987dc86bb 0x63c0ab81190ff6 0x64441c8b53065a 0x3314667840f084a)) (q (w 0x140c27f889117d6 0x108426c8431110e 0x223c002888d0806 0x19443d5893906ba) (w 0x20e2207c8850b92 0x331466781a704b2 0x2faa212c81b09b2 0x160c27d84979a3e))) (q (q (w 0x10c419384251122 0x223c002888d0806 0x103c44285c906ba 0x2fac2118680881f) (w 0x10842c184fb0b0b 0x223c002888d0806 0x125a340c5c906ba 0x109441c84ff0672)) (q (w 0x1a044488699199e 0x1364218840f067a 0x14446864f0806 0x103e2e4835d111e) (w 0x17ec31782891a51 0x18245f287dd157a 0x140c27d881b17f2 0x1d7c12788c91122)))) (q (q (q (w 0x24e44a387770f36 0x1eac3d487b30f62 0x226c32d8b270ca2 0x223c002888d081e) (w 0x225444385c906ba 0x222a1aec4d90862 0x2fe422687dd1646 0xbc3fd840317d6)) (q (w 0xd7444c8047110a 0x23141fc8aa8881f 0x103c27d84fd111a 0x221432d802f09b2) (w 0x103e1ae8899008e 0x123c0138cf30cb1 0x2faa212c3e51962 0x103c44784250e0a))) (q (q (w 0xd7444c84030842 0x19c2207c57f0b06 0x1f143a7893507c6 0x109623084731396) (w 0x1164449899f0fb9 0xc2c46284d90d62 0x1084207889b0d0a 0x13f440d81a50b06)) (q (w 0xbc3fd8047110a 0x222424bc35d1132 0x223446283f9084a 0x221426c84fb09fa) (w 0x2264448802f008e 0x100c210858506ba 0x2244207889b0b06 0x160e1db8a82884b))))) (q (q (q (q (w 0x31c42c184971115 0x223c3828beb1962 0x15fc207889b084a 0x103e20184211122) (w 0xe0a212c495091d 0x1664390866d0bf6 0x15c35b869b0c66 0x24e450183c100a6)) (q (w 0x218c3b98a010ee2 0x6cc2b9876f126a 0x222c44388890b96 0x4cc24084bb08d6) (w 0x11c442840f0abe 0x125e21884d906ba 0x117c6aa81bd031d 0x196c44d87bd0672))) (q (q (w 0x2b941ec88390d46 0x8c065891f0882 0x130c269847108e6 0x1424285846107ca) (w 0x125c1db84ab12aa 0x100c2108895110e 0x24d43b889890abe 0x10c426c85730ede)) (q (w 0x221444c840f0366 0xf3224bc35d008e 0x2b9441c8129076a 0x11841f2847106e2) (w 0x1774321888d0a12 0x21ac240855f09b2 0x15cc3b889890806 0x103c0d9843109b2)))) (q (q (q (w 0xd7402388851132 0x190c28443cd892e 0xf3422d849787ca 0x2264207855f0806) (w 0x157c24b43cd86ba 0xd7444c8403081e 0x217c321850a892f 0x100c22d845f096e)) (q (w 0xd7444c840f0abe 0xf361e687fb092e 0xf94212c4250a11 0x117e201845b186e) (w 0x100c1f2841f0849 0x103c2af845e884b 0x223c1ae88990842 0x2f4c446445f879a))) (q (q (w 0x46c3e287770c86 0x46e44c8047110a 0x3004314837b0cfd 0x1e2c4ed892f0f2a) (w 0x24c43c344978b86 0x19fc1a3837b0c62 0x19d417684970b72 0x17d454685c30b32)) (q (w 0x22145fa86411126 0x2bc444c8887008e 0x127c24783970236 0x10945f584c308be) (w 0x103c2af83cd111e 0x1084201835d1132 0x226208dc43109b2 0xa2c4d8435d8542)))))) (q (q (q (q (q (w 0x224c3ee85f51802 0xf36218864708b2 0x4746d180e906dd 0xf341b8847f10f6) (w 0x172408d83b7094a 0xf362cc883486df 0x2c22207c12110f5 0x19fc2dc442193c2)) (q (w 0x117e2e48898884b 0x125e2a6855317d5 0x2762255c1250f39 0x18245c044bb8046) (w 0x134e03c80268987 0x12ee23884bb08e5 0x1426292819d0ae1 0x18e424783970b71))) (q (q (w 0x153601f86b88a17 0x12aa2a9c3db17a1 0x10cc2b444ab8256 0x46c2c8457f8a42) (w 0x259423845838b2a 0x4ac41c458581b2 0x145425d4681833a 0x7a43d944bb88c2)) (q (w 0x7a6447851f0ca2 0x1e5a342c075004d 0x1e142fa869b9ae2 0x1a3c2c146a38b8e) (w 0x14644d945838a86 0x1ade4d786288d63 0x1e1e1a085c30651 0x31ea426c0ff1605)))) (q (q (q (w 0x1364283881b034e 0x125c650883890bf 0x172409087fb10be 0x136428986431132) (w 0x24a62808bea90c7 0x134443188910a82 0x24c61c88d9a90c7 0x11fc29d854117d6)) (q (w 0xe44255493390c6 0x16ba2a9c47f0aa6 0x26cc300866f0496 0x15b44a08c0709ba) (w 0x125c41c819d062e 0x1ddc4cc826d0aa6 0x1ecc4978939128e 0x194459f87ab0f52))) (q (q (w 0x224c32d89331122 0x218c23f864706e2 0x1fec44a88870a26 0x22642e486770242) (w 0x1c1c44544978c86 0x226423f8d9b071a 0x1fec0ce85250c86 0x99450a45538242)) (q (w 0x361c6d685fb0a2e 0x1d7c127860916d2 0xe2c445857f164e 0x22642e48895110e) (w 0x93e44884d90c86 0x136412781451125 0x1ea44a387ab1272 0x1ec43cd87b30eee))))) (q (q (q (q (w 0x93e3218899199a 0x224412785531599 0x9962928d08849f 0x93c23f84d9159a) (w 0x224466687b30eee 0x190c44c81210ff6 0x154e5468cec849f 0x19443d589390cb6)) (q (w 0x136432188990b92 0x135c06283e88aff 0xa821f4c3af071a 0x10c43ee858f03c2) (w 0x28d41e183c100b2 0xfa444586510f66 0x123c1b88cb1072e 0x1fec127857f08fe))) (q (q (w 0x190c44c85c90242 0x24c423f424f892e 0x2ff442f4497849e 0x93c24b85011122) (w 0x22642e481210ff6 0xbb418d424f8c86 0x266413686631366 0x1bcc388865b0cfa)) (q (w 0x15fe097884c892f 0x221c2d7c7450ca1 0x206c44985c9112a 0x226412786470afe) (w 0x3c082424f8c86 0x14ec2a08bea801f 0x15fe6e18d30820b 0x222c63c84430a11)))) (q (q (q (w 0x125444c85c90926 0x124444881210ff6 0x1dea127c839049e 0x4b4127450995c6) (w 0x19f656f8356849f 0x291a388c0870f39 0x1d161498b9515be 0x1e74058806b10d5)) (q (w 0x5cc56f8155013e 0x160a42fc84d02f2 0x160e127889b0922 0x20e4340874510bd) (w 0x6442c18891033a 0x12aa340c1210ff6 0x67441c8681010e 0x1fec0c885831122))) (q (q (w 0x1f740d3881b0242 0x6442c188910362 0x206a2c1c1210ff6 0x107c627468189de) (w 0x150c3478d310b1a 0x217e127889b0922 0x213423f838507d1 0xfa6249812f091e)) (q (w 0xc9c344860716a1 0x224c02384430bea 0x93c44d85c90c8e 0x222c42f8891008e) (w 0x1c1c02343e987d2 0x144c42f88910b06 0xe14426847e90c7 0x218c445812f0926))))))))) (q (q (q (q (q (q (q (q (w 0x224434083e90776 0x1364127889b10be 0xfa4321835c87d3 0x31b21aec1210ff6) (w 0x13ec49444338866 0x213632d887c8d03 0x218e49789391815 0x1a6e2e1869b0c55)) (q (w 0x17d43ed487d8c12 0x1f6e49789891126 0xddc2fa86ab11c1 0x2b2355c92f1312) (w 0x1d2a494c98314ea 0xa2c22583a90df6 0x338c54e803f0822 0x170c1a085bb0f0e))) (q (q (w 0x17d432d85990c12 0x104608e8bd48753 0x9ca225cd1b11d5 0x884129c2d904a6) (w 0x9ce22a85d28443 0xb6640380d3104d 0x43a1bfc01d06fd 0x211a075c0eb01fa)) (q (w 0xb0a2e9c7e9033e 0x1444746fb8662 0x1b923a5c88d1132 0x13746ac46e585a2) (w 0x1e1e6a0856d0ae2 0x4f44f88cf50cd9 0x5fc18c831707b2 0x36b44cd85330a56)))) (q (q (q (w 0x1eac49c865b16d2 0x1ecc51a87a9128e 0x16162c284789263 0x225406580d900a1) (w 0x9e2028c7fb110e 0x5c06cc127025e 0x1d2c028847512ca 0x1fec2c2864f08d6)) (q (w 0x2c6c3d58989112a 0x10f41cd83a10baa 0x13c44b240518772 0x15c09c847508f2) (w 0x28d43d58989078e 0x24c429a41398f66 0x379c44d860916d2 0x2afc239881b09be))) (q (q (w 0x1b444488887112a 0x251c3d589890f6a 0x17f460942798f52 0x226c10f8dad164e) (w 0x1a9c6f383e70e1a 0xfe406a80cb08de 0xdcc1bc896504f2 0xe6c0288139077a)) (q (w 0x1444388950742 0x1eac49c833d0baa 0x1fec58d87a9128e 0x1a22028c891004e) (w 0x63a065c6331a16 0x4844a5413982ae 0xef60ef871a84f3 0x1d0a237c5510e09))))) (q (q (q (q (w 0x179c37244758b96 0xc1e1bb83068b0b 0x2ef2372c1d50e89 0x171c68e47058a3e) (w 0x1bb603986ec8e1b 0xeca311c6230ec5 0x300c24b43b398c6 0x2cc13a80a4892f)) (q (w 0x12cc1ea40a58176 0x1714424427580f6 0x1d0e2f38d4e8e37 0x143a3a2cae11331) (w 0x34087476387b6 0x5560ac81550f6b 0x112498c2470159 0x8ee11b823b0c32))) (q (q (w 0x24ce4cc861d0ad1 0x2362139c08d04e5 0x150c658494b8242 0x260e1fb8dc692cb) (w 0x25c217bc29b05ed 0x25c622481a10a3e 0x16fe134826d0b7d 0xf0e1e28b850785)) (q (w 0x28f21f0c68b07c1 0x1d8c2ae49af83ba 0x12d4195859709a2 0x13462818cfc8657) (w 0x15760ac84fd09ad 0x203a3b1c0731b29 0xe1c1e841438286 0xce193803287a3)))) (q (q (q (w 0x11cc231846507cd 0xeb41ea49b188f2 0xf645cb8748875b 0x1d26561851b0a2a) (w 0x5221c0ca8d0701 0x36e405649e181ea 0x2b649c892f0c02 0x12ac09c8b9518d5)) (q (w 0x15541968beb0142 0x46c28384ff0fba 0x6742c181b11072 0x226c09087fb0322) (w 0x2cbc2b644ab849e 0x206a2c1c5130aaa 0x4843fd81a70956 0x32a255c3e91456))) (q (q (w 0x24e44ed8553064e 0xe5c32887ab0f52 0x12ac4458493091e 0x1fec2e483e90b06) (w 0x11c127889b0242 0xfa602385c918f2 0x167a255c4431989 0x19c433a8db10a46)) (q (w 0x1eac3d989390eee 0x11240d085728aa7 0x15a420e862e8b07 0x1ec43cd87b30eee) (w 0x128408f8bfa8b3f 0x2b5a50ac88b123a 0x21c251ecbeb0762 0x1ba45c34a478cfe)))))) (q (q (q (q (q (w 0x2aa60d98bd294eb 0x1bfe58c8db30dfd 0x1bbc4d987270cad 0x197c3d643f187e2) (w 0x17d45d089b314ea 0x139c1ae888c8caf 0xe461c8847e86bb 0x1c2e186411125)) (q (w 0x13d43598af48e4f 0x1f74622881b118a 0x223444985f510aa 0x11c44286430c82) (w 0x126c01787fb0c9e 0x222a359c60f111e 0x1ace43586b3166a 0x115c22883631479))) (q (q (w 0x28fc0a247ad97f2 0x1c0e449865b0e06 0x15140e587ad0b1d 0x249429982d48397) (w 0x251c519890d0b3a 0x298c39a87331272 0x10c45fc8ad7072e 0x17d432d8887112a)) (q (w 0x13640e58839062a 0x224c42a87dd0e06 0xbc3fd888b0c82 0x223c24d824f111a) (w 0x193c02388850c1e 0x1eb6359868b1136 0x1f6c58e80c70445 0x222c44985d11272)))) (q (q (q (w 0x88c3e689248447 0x163c2898105011a 0x75c41c83150f5a 0x136427a881b0396) (w 0x224c42a87dd0e06 0x11c442888b0c82 0x126c01787fb0c9e 0x226c127888d0cb6)) (q (w 0x183c44786b30d16 0x144c1f783a8805f 0xe5c56b8cdf17d6 0x354432088930e62) (w 0x157c3278047110a 0x223c1db889b0936 0xbc359868b0c1e 0x68c2928a18805f))) (q (q (w 0x193c0238cb8820b 0x22420e5c02f1122 0x412111c02f06ba 0x196c0968839062a) (w 0x22421aec89b020b 0x224c0e5802f165a 0x72e44582230c82 0x100424783bb0d2d)) (q (w 0x1774017864f008e 0x414448460f80e6 0x193c0238885005e 0x1d8c15341058446) (w 0xeec11d8135044e 0x170c61d87dd0206 0xeac082889b0bea 0x177403989850c1e))))) (q (q (q (q (w 0x22443278047110a 0x88c3208893005e 0x40c0e58af08207 0x102c0b84103985e) (w 0x40c435410582ea 0x190c393888c8207 0x22544358103111e 0x4d64dc8a948207)) (q (w 0x5d628f8c0f14ad 0x223443585cb000d 0x225425184af111e 0x22320e5c88b0206) (w 0x40c24a8223165a 0x221401788910366 0x2652153c64f008e 0x336a1d5c51508ce))) (q (q (w 0xbc0e581030902 0xeec153888e8777 0x222c44981cb0ff6 0xbc1ae8890854f) (w 0x88c3278047110a 0x36fa1aec3bb111e 0x16c40978203024e 0x1a2212dc5d904b6)) (q (w 0xb0c10884a38c32 0x16c2307c3310916 0xf6c30781fd0c06 0x28041e0837104b6) (w 0x28ac5018773009a 0x17641ae84430b96 0x1fec0d9888b0206 0x221401788910396)))) (q (q (q (w 0x88c153864f008e 0x96e43583bb111e 0x1bbc153c60d1981 0x19745078a33068e) (w 0x2fd443686a707b2 0x262449c89b11b96 0x110c2e58a2b0ee2 0x223412d83a10736)) (q (w 0xeec44784950446 0x22540e587fb0366 0x22140178891110e 0x222c081864f008e) (w 0x221425b8bc28397 0x25540178891008e 0x127c447864f076e 0x1562111c1030396))) (q (q (w 0x1e6c239862d0d4e 0x1dc43ba82ed1312 0x10fc2fd83bf144a 0x26ca12dc1b309ce) (w 0x19d4176833f04de 0x14dc31086270132 0x272c3b887c51552 0x12ec35f87591312)) (q (w 0x1184273825b07b2 0x1d4c25d40998a2a 0x2fd450787c1087e 0x170c04c865f05c6) (w 0x88c09b81b309ce 0xe9c1d185b50b66 0x22544358007110e 0x127c44784b70ff6))))))) (q (q (q (q (q (q (w 0x40c0e583b712aa 0x11c442802f1122 0xefc25d40998c9e 0x1d7449a89890ede) (w 0x26542e184870a36 0x6cc23084e70132 0x12dc3fd886b000e 0xbc4488047110a)) (q (w 0x223c32783b712aa 0x225408181cb093e 0x1d7c2c28670805f 0x14c45e040478cb6) (w 0x40e3478d5a8133 0x2c7a0e5c4ef19e1 0x96e0908223805e 0x226412d86e7111d))) (q (q (w 0x4843a5425b805e 0xbc666889884df 0x26e04d879c85db 0x22646b489631999) (w 0x2d121aec609005e 0xe5c0ba43bb862a 0x1c426c811b079e 0x222c4b0838d1b46)) (q (w 0x235441c851f07da 0x2234090888f0232 0x1fec017889904b6 0xbc44c88910542) (w 0xdc41e64071867a 0xdbc62c83cf1126 0x22641cb888900f6 0x19d208dc4a9005e)))) (q (q (q (w 0x206c4628a7509ee 0xdc456a8b6d004a 0x224c2cc88350bea 0x20e462c852f0a52) (w 0x22541db811906de 0x223c013887b110e 0x1eac49c892f081e 0x96c4468071199a)) (q (w 0x2b720bac02f1132 0x12a401389af01f2 0xa86017889910f6 0x5d4445878519d9) (w 0x226466687b10f36 0x1c415087dd005e 0x23520bac25b111a 0x2cac66642a19b46))) (q (q (w 0x48444780270236 0x226403881750446 0x1c612d888d005e 0x13ac2b483f50cd9) (w 0x258448e8d188237 0x1fec0c881a1032e 0x5d628f8d250ada 0x223415083ed1115)) (q (w 0xbc44c84d909ce 0x110c37381748447 0xbc44c82230ad2 0x2c7444941758a3e) (w 0xe5c5ed8c8d05c2 0x24e46c2829b00f2 0x1eac3d487dd0c6a 0x172466689711666))))) (q (q (q (q (w 0x9c2af8071110a 0x15c42188137111a 0x147c1f6888b033a 0xbc44c81750ff6) (w 0x1f742e481e88447 0x13bc40d822303aa 0x5d43fd819d1a4a 0x22642408071110a)) (q (w 0xbc22f4175805e 0x2264669817483d3 0x139c2c14175805e 0x96e3d987770447) (w 0xfa444681e90ca2 0x1c44428175111e 0x1e9a0f4c02f1132 0x98c01186751b0e))) (q (q (w 0x108449c879b0c1a 0x1ec452d8c750aa6 0x172466682e10f56 0x157c443829b17b6) (w 0x7a43ee802f1132 0x223c1f4888d09ce 0x1464291851302ea 0x2214292889b064e)) (q (w 0x2852011c86b00e2 0x65c3fd881b0886 0x7a42b68569033a 0x223c1f4888d09ce) (w 0x8c038888502ea 0x8e17687b30eee 0xbc44c8cd30ad9 0x75440d84e90322)))) (q (q (q (w 0x223c1f4888d0046 0x7a6038888502ea 0x19b42e4861d0e59 0x15e42b986350c72) (w 0x262449c89db0eee 0xbb43d587a90f66 0xbc44c8887112a 0x206c27481db0322)) (q (w 0x223401187dd03aa 0x22140ba888f07d2 0x12aa150c51900e2 0xbc44c82a10b9a) (w 0x75440d84e90322 0xfa444680230fba 0x1c44428175111e 0xbb2011c7dd03d2))) (q (q (w 0xfa4446802304b6 0x1c44428175111e 0x14da0bacacd0047 0x1fec3d9877709de) (w 0x206c0e487dd038a 0x22140118839037e 0x9ac54941e980e2 0x1c7c633897f16de)) (q (w 0x15846cc83c50dc6 0x1ea44ed8887112a 0xedc44486c9000a 0x22642e687b3146a) (w 0x22644478707005e 0x1ddc5158175005e 0xfb4447425b8f66 0xa86017889902ea)))))) (q (q (q (q (q (w 0x32c546898318dd 0x159428e83c11136 0x1444482a10a26 0x221c44a8175111e) (w 0x22140118839064a 0x276c3d5893900e2 0xedc3d98a350f52 0x96c01788990b9a)) (q (w 0xedc57e87a88543 0x30a412d82a10ac6 0x1ef212dc0231072 0x48c04d42a19aaa) (w 0x1aa422480170fba 0x144c64f8ca90ae2 0xd743a4889b0542 0x221c44a8175111e))) (q (q (w 0x1ea449a80231072 0x2da04dc7b30eee 0x1f745f5808d0dca 0x112440d854f0aae) (w 0x1364277889b0862 0x144c2b68b690ae2 0x8c41c8071110a 0x1ecc3bb87a9128e)) (q (w 0x35f440d417583d2 0x2c405c80870862 0xa4c14d8b788543 0x1ecc3bb806d0542) (w 0xc9409181290f3a 0x20e40f48071110a 0xa8612d888b0046 0x206c4358d6700b9)))) (q (q (q (w 0xa843ee853709de 0xc9404d8175031e 0x1c444280231072 0x1760f487b30eee) (w 0x27c09187110161 0xa6c03c8a7b15be 0x1c444283250252 0x206c0d887dd10d6)) (q (w 0x96c445805d034e 0x964011883903d2 0x8e17680231072 0x223a02ec07119b1) (w 0x1ea4127860917be 0xbc44c85c90ca2 0x150c432888e80f3 0x1a3c02e409b8a26))) (q (q (w 0x24d403c889b0136 0x8c44886510f52 0x22642e48071110a 0x1724137805d805e) (w 0xf1203cc02f1132 0x1f7402c844700a2 0x2214011889103c2 0x1ecc51a85c900e2)) (q (w 0x222c02e888d1636 0x1e43fd802f1132 0x2f94231842480b3 0x13d455f8a8916c6) (w 0x276c443881b07f2 0x262449c8dcb0f52 0xbc44c8b1b0f56 0xce4ee80328137))))) (q (q (q (q (w 0x340a0bac68f1bce 0x4b441c80470a66 0xc2c2df89290bfa 0x5d444d8b691b5a) (w 0x221c44a809b02ce 0x1c444280231122 0x1eac49c85c90e96 0x1e6c3d4894713b6)) (q (w 0x1744468b1b0f62 0x1e401788991116 0x2214011805100b2 0x222c017889900e2) (w 0x11e03c805d111a 0x27c44d989310c55 0x14ac29983170632 0x36b44cd812d1072))) (q (q (w 0x221c44a865b0c12 0x24e401788990b92 0x1e6c3d489470f56 0x19443d48aeb0f62) (w 0x11ac3a58adb1136 0x1c444280231122 0x14601788990b92 0x221442f8d510d01)) (q (w 0x11c011889100e2 0x29d202cc051111a 0x196c3048cd11336 0x21fc6f280251136) (w 0x24bc4ed894715aa 0x194441a87ab0f52 0x22642e48887112a 0x16444783b7005e)))) (q (q (q (w 0x1c444285f50b32 0x11c323889310d6 0x8c4488051111a 0xbe2898b688047) (w 0xf1a023c53116d1 0xf94627405180ae 0x18bc12486f680af 0x2aec52940598c52)) (q (w 0x1c62d888f680bb 0x1e656f86e50309 0x8a04dc2871365 0x18742eb4185858a) (w 0x139c2398a4d1312 0xa6418f8138831f 0x15445d741e1972a 0x93e4cb8abc83d3))) (q (q (w 0x283a12cc5010721 0x26241798a210c6a 0x96e27385730ee2 0x9be08b8111021d) (w 0x11ca150c54b00ad 0x3b408742ed89ce 0xb8435740ed81fe 0xdbe29f855c86bb)) (q (w 0x43c67e8c491545 0x496249812b024a 0x5762a5815d136d 0xf1e0ec85030b21) (w 0x9ba1e6c5011355 0xb7a1f4c2bf03fe 0x9a1fac241064e 0x49c087440f817e)))))))) (q (q (q (q (q (q (w 0x117e2ed86ec884b 0x201a255c113021d 0x23ca25dc8050dce 0x14a647f85198dce) (w 0x14be41386e71049 0x200a1e6c4a50799 0x118467d453f8592 0x154e17984208a9f)) (q (w 0x1ea44a385251265 0x24e43af87b30eee 0x156627386510f56 0x8a2aecac51365) (w 0xc644d945638c96 0x4b43fa4565862e 0x4bc093876c8af3 0x8161028bc68b67))) (q (q (w 0x16d627384ef1049 0xc6a2ebc00511d1 0x322119c2330e1e 0x285c23c40c981ae) (w 0xc6e13e880481af 0x116a2edc203004d 0x36c6bf44238846 0x183e4a38d688c07)) (q (w 0x235a313c2c5100d 0x28fc3a343138626 0x17d42e882168c5b 0xe5c289848e842f) (w 0x108a325c64d1662 0x1cd45a54407880e 0x1a064d68d688c9b 0x2bd20bac1d902e9)))) (q (q (q (w 0x18b62fa84f50c5a 0xca353c4e71659 0x1a408740338d1a 0x1aa60a48c930226) (w 0x1ace07a84af039e 0x36c3a7818f0c1d 0x196c28e84610c06 0x24bc49c8a12831f)) (q (w 0x2c3c0b8460f8bea 0xc4e18988e68d7f 0x1b9628284fd0019 0x2e62376c6450045) (w 0x61237bc82501fa 0x24e452847038c8a 0x308a387c5f5125e 0xe42388c5f505e6))) (q (q (w 0x28321c8c00d1546 0x1572393c4dd0cba 0x11b439e455d951e 0x17442fa870f0d56) (w 0x17d41bb886288db 0x1cf66dc8d6c8e5b 0x1e042d38639042d 0x169430745a78f82)) (q (w 0x169649c85f510c6 0x2f723a3c123021d 0x139c2fa893915de 0x13d406a8a4c8e93) (w 0x4600887b48e97 0x1d7e2828b0b09fa 0x512008c0130021 0xf02009c5f50b4e))))) (q (q (q (q (w 0x1e5c39a84350832 0x5cc043845c886b 0x2d0a0aac00902aa 0x1cb43558dd305c2) (w 0x11762e88377125e 0x4e1bb85d10025 0x2f5a2d3c5d10c59 0x114c00845d19272)) (q (w 0x1cb614d8c3c8c5b 0x23623b1c6e91619 0x19041f088dd14e6 0x2cd432188d711be) (w 0x8446b43e18d16 0x170469e864311b2 0xf861f085dd11be 0x23723cec54318fd))) (q (q (w 0xbcc5eb87ad8c82 0x29d23dac3e111ca 0x138c27b87bd804a 0x21fc04a85a9000e) (w 0x1c042e18599028a 0x22cc3da864111ba 0x1f3449c892f11be 0x196c55e87cf0f1a)) (q (w 0x1ed628983e111ca 0x13d427184190f79 0x51435280950b52 0x237438085c30b32) (w 0xfbc32088df1166 0x236429d85410e5e 0x24e43c6879b0f6a 0x1f343e787d1125e)))) (q (q (q (w 0x2394411865b157a 0x2f62271c51307c2 0x190c01182f316ae 0x23ca397c65b0c8a) (w 0x190c0118b3909ea 0x22c448886450bea 0x1ec433472f8e5e 0x8c04a837107ae)) (q (w 0x261432285f50af6 0x2fc42ee88b11222 0x251c3c08b690962 0x2fc439787bb0f82) (w 0xf8428984e30c82 0x2da44a48bd68e5f 0x20cc32288c50f6b 0x1904397881d1056))) (q (q (w 0x138c5f8851307c2 0xfc13186b889c7 0x1f342e888dc807f 0xf844728b690c82) (w 0x1bfc13a45d18a26 0x1ed440946b980f6 0x15f435c86411016 0x12c43818b350af6)) (q (w 0x144c1f085d10bba 0xbac37645d189c6 0x13cc45045d18ba2 0xfe01f8a9c89e7) (w 0x2a3c56286a516be 0x1e3401185f50b86 0x1f3c32288a91272 0x18245b486410f9a)))))) (q (q (q (q (w 0x2fc445588b10cb6 0x144c1f085d109e6 0xfcc33f44e389c6 0x612279c62b0c62) (w 0x842e188dd0c92 0x208a0c2c8d711be 0x17d41b0874b03b2 0x61445086910f5a)) (q (w 0x236446b84610cb6 0x193c24d84a712be 0x6161f088e50abe 0x129e46b88df14e5) (w 0x18ac3958245061d 0x1e6c5c08dad15aa 0x1f0c20a89470f02 0x5144a987bb0f82))) (q (q (w 0x17d430483410b32 0x28e2122c65b0b86 0xea420b8b810e4a 0x18242e1824509e2) (w 0x1a4445083410e62 0x166446f88b30abe 0xd0616289b4848b 0xf6c1f2841f13f9)) (q (w 0x22842478ceb06c2 0x23640c284e30682 0x239446b84a7048a 0x77c450434187c2) (w 0xe5c20f87310b2a 0x2364122848f19d6 0xd0440185c30042 0xf8447288df09c6)))) (q (q (q (w 0x190c3d688d7030a 0x1a440ef8360830b 0x10c41b88d0e848b 0x9d603d827507a6) (w 0x8c40582eb06a9 0xd0632d86450c82 0x170c398839704e9 0x9d630485990bea)) (q (w 0x20ac0e98b190685 0x212409088f7129a 0x1ec25888eb0232 0x12c42ee82750c82) (w 0x9d63218341030a 0x71c0b581831075 0x370c42b41838322 0x36cc086845f1152))) (q (w 0x2da46d68183152a 0x1eec36b89db128e 0x37c17986710f8e 0x196c03d881d09ea) (w 0x12c42ee8bf11146 0x10d8556 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,66527433515093),(3,6235476935654773530676),(6,119860593524869),(7,810733705035423879),(8,14631420108),(9,572012684187967561),(10,702641815212294172),(16,761166618121920597),(17,1474612),(19,168),(22,15237479030928221741094),(23,25637412991),(25,9408960980013234258077),(29,9445881489758484668569),(30,3689691127350883926025),(31,2576133446752619351913085368893479),(33,572014331978825766),(34,140203706269868),(35,210015244443679),(37,9445881496906921132220),(40,99135754491495030840303621),(42,32039855025575894636969988),(43,140754602934491),(44,7464199112992829002551229451452432),(45,21763099804354644795244548),(46,5213094309532466498054025662046344),(50,1585320400316006417),(51,13490004103),(56,71335183610391405943095382),(59,65287897906425674170875920),(60,4462608014786180301107984052879496),(66,487301963811348719686286759906399127740460),(71,633902377437019265721909518510),(74,195720318328900),(76,1540300898193563679),(77,2150158270771006118245676664365100),(81,131401304367238),(82,515045321926098099812703469702),(85,864776893919100953),(86,15385156571807825543213),(87,572023680109625431),(90,7674638255618497020040),(94,117655865049153),(95,1153027618821611673),(96,99135754459968184181366789),(97,846764701413171340),(100,2150158270771006118239077379776518),(101,108208269694890482143658054),(102,15237379929192672763923),(103,69825766850608),(107,1481734860644581396),(108,1761412),(110,12953575596),(113,1481744757793030224),(117,99516339626118),(118,117108525670534),(119,959366236432547868),(128,69825498636373),(129,140202833830081),(130,7564011834922329391252),(131,116558702747783),(132,954862087519273109),(133,1116980129031028856),(134,41376785435913659585115397132883853365),(135,9798992004),(141,14021110830164813267021),(146,968391031363199133),(152,963857191877648518),(154,41376298551605820681618147295674163282),(155,436896998315253785),(156,67102393593621030745907342),(161,574468863176239737494884647046),(162,208915732930652),(165,572010484829167636),(168,10884056434532395089986),(170,36558009417785308485768611325489086597),(173,4685864852974482235423),(174,631415919036265033522105000068),(175,855787295844065427),(180,9445881489758954430617),(183,3579091739247999860768),(186,140202833617053),(187,136352327180313),(190,12819202207),(192,1013398437112578076),(194,1121520015696535624),(195,940937193053034739880700846162),(197,13577299093589848498223),(198,32038674276312695781498884),(199,4685909891720541544473),(219,7121258456903845126292),(224,68007944125088694094856325),(229,1585320400517308441),(240,549703714644373313368162967694),(243,15089819494550180372486),(244,9408956492909435781240),(245,197370861011038),(246,7969754636150751002757),(250,1315079681447600132),(251,1315106069726666756),(256,1031427680908943508),(258,846776247359053957),(259,8707908163811694452869),(260,125355601207437),(263,161631296610310),(266,391859901724917780),(267,454914145604223049),(269,1612345847780466735),(270,1121512865716142144),(271,208914457780309),(272,7047507509406495703176),(273,1585320400852869137),(279,876630),(280,108209708036477792544997382),(281,32038895686787773401235486),(284,1612356293946572838),(285,140202632396987),(286,9150598491985956544632),(287,7969898772232433369169),(288,12483674284),(290,9187491964736655843429),(295,14094924830806664527942),(296,1153027620096778400),(297,12819341489),(299,187473511284796),(300,8302007727800557142149),(301,3579051200252001648669),(302,136904230862944),(306,12987079838376688607257),(311,10671562884),(313,61964864567030738534408327),(314,75263934067021996270034968),(316,10268737622),(317,6678482549341814923397),(318,136903425990740),(319,1958063),(320,131402243891334),(321,1153027619626934417),(328,1148541614467653830),(336,140754602909911),(339,31435650392705807600181280),(340,83571742326808),(344,69825297309769),(350,548888),(359,188022797295689),(362,262471398990104467996261335084),(364,7895909108658213396501),(365,544759509646406076895413289100),(366,77378373745324965554774164),(374,1531277205324840980),(379,8560194579840548241553),(380,954846689523933237),(381,77379665039883584414122000),(387,126034354072506568654004260),(388,105563787100184),(390,7464194160627692442395349006893100),(391,14905541226988472623148),(393,9187505487084370067540),(397,136903425425432),(398,106115490078874),(399,106115691282591),(400,140200686117036),(404,1612349146718314566),(405,348491351766784286677758356277472450019481),(407,1535786852735688733),(408,17114325164),(409,9408654724793481027741),(413,1603340847750225941),(421,140754602696873),(424,1148554807130595497),(430,6973283637760729841684),(432,1153027618217386085),(433,1013430327178879111),(437,23891583044),(438,77077323035185857238147225),(439,123709756268701),(447,11953868503918762827785),(448,940932357349697720823608549380),(449,11953940565911115702276),(456,65894427121817113412665477),(458,4624936624419614004798504805015688),(460,6641539518845151330325),(463,1612358493708001318),(469,3579082731498989207584),(470,70125667467950870095790215),(471,981902929958609095),(472,113263121064070),(473,9408852897472548708486),(474,117661570228358),(477,4686017987457581588511),(478,9408852905719489896601),(479,1585320400853245984),(481,6653432566578965862610439078215684),(483,77379554490087315307241629),(485,25569517630),(486,1013427027905683604),(488,70126147069782688925884552),(492,15053020595190753755202),(494,112709740839044),(496,1148554809278013512),(497,188024743452742),(499,262470492295739760873408970758),(500,6936791016166749577364),(501,4501491989479634149405),(502,66526762426441),(504,4237288607317242254776443090133720331729600516),(506,9408708775685725192346),(508,810733705034899477),(510,15053034108739421585474),(511,12953419942),(512,8560262140434176327816),(515,1076483470271250573),(516,1612355193830686758),(518,1612355194434920486),(519,140750441652377),(520,116558501281876),(524,1657384043480211527),(526,140200484135007),(528,4464580490782197645332),(529,1076483470271283400),(530,14429503620),(531,122609909424262),(534,140754602672302),(535,14647043593583743614985),(537,12986944720490987782175),(538,15348177515266009800772),(540,9150598490336890331256),(544,123625283020400502434316292),(549,1693478818444943444),(558,1878100557194502217),(559,8449622214435879067781),(564,1148554807130701919),(566,15385039467770274152501),(567,1148536666665394383),(570,1612358492164382793),(573,33249445004549917436936224),(574,3394592769464752218180),(580,15238163666583409057862),(587,7748194933777994114737284500135966),(593,1148539964596142254),(597,10268754052),(605,963886878691368984),(609,886463600268572292070825902152),(612,1531276106215890964),(613,8412399899736201928725),(615,126035018123768025208995866),(616,8302007727800288780421),(617,13490069641),(618,1004404982089474194),(621,3579078225700204052500),(625,1121520017240039496),(626,1153027620230111281),(630,1585320400316006429),(633,7464194160627803167890289442816044),(636,2150173130585465956269840052797468),(644,1589788262325714952),(645,108207052182773762571960403),(646,123160135065756),(648,12986944724889504325663),(652,1144030862041358423),(660,1144031967324389497),(663,963886878959804444),(666,2150173131189928875084353894891550),(667,1585320401322582033),(668,2555846082063747991168796903096350),(671,900803496478572597),(678,3911029531088892821543),(679,3579082729299831414813),(681,36573843380487762640871444),(684,4686017987458252840991),(685,9445602263833949544608),(686,63140804521182237807349739803839471662),(689,1744948),(690,2576128490155799620174094440693791),(691,9445746396616225054880),(693,227055460081737),(698,1153058409174081689),(699,107598382910851810972835861),(700,118207700779032),(703,108207162890259809505894501),(705,1585320401322631185),(706,32945590051500394952376348),(713,8523653180),(718,1720444884831682607),(719,933483865652408335587191947312),(720,1117018059967373385),(722,126038486647613025459937340),(723,454910296507785241),(725,1116976278525190197),(726,8120721461),(727,38387859362269055892865053),(729,118207701614616),(730,116558702321757),(731,9408699764637844086932),(735,1612345845901418543),(745,8264852992934283845665),(747,8265096174670315257943),(749,15369281669),(753,14056855885013754445856),(754,267426484283635819374929559620),(757,4685927911617213407264),(759,9445746381771072979101),(760,881516070503235683983752314957),(767,139654687866980),(769,12544222867120810532889),(770,15906472108),(775,1878058225996628004),(780,16040706222),(781,9445881505703013900445),(785,812186592784366797520699441201),(787,963853888912891957),(790,1013429776953229513),(795,454896551270318100),(799,1878068121400131634),(805,7969961769294258413641),(806,15348159483824331497489),(809,12986944727637813633041),(811,4237285884227863908458030425812358889289908228),(817,1720444882952626235),(819,792726454156722311),(820,8302025743298712903840),(825,31435797993682745162113053),(828,231458271494245),(830,7121298993149788815517),(831,4095582550115855319084),(832,38387453542906633269207120),(834,10268844169),(845,495455339417206832),(846,123155973701728),(847,8264952076524132671509),(848,4503172834296305397174594499199121),(849,454903699102769169),(850,196821105025094),(851,454916894383218720),(852,972865490711117969),(853,15385052987366054633492),(854,1585320401457291344),(855,3394583748519789887508),(856,17614238573113873849913672600012554271),(857,1121513415740956817),(858,3547445),(859,1616852746614145104),(861,115465993148859566548385839),(862,3350797),(863,4482878044082744748514611005898892),(864,14020669547222265462844),(865,6678405983748827086872),(866,1751958533056086060),(867,86869472083998),(868,12101532537847171063878),(872,3547417),(873,3350811),(874,1866192158128120523177374324523020),(875,3547421),(876,3350817),(878,3252517),(880,3350821),(881,3252519),(882,1013431426018943109),(883,8120885333),(884,14352044320389790793794),(885,34897343597547565584627031444828849370168161796162),(886,2039860),(887,1819512527466643500),(888,29319919527918515348176916),(889,14942340130748496445506),(891,7822234720708013490204),(892,124825649582289029129879566),(893,17114169510),(896,125357748232264),(897,16710639641),(898,106391228194838840603238431),(899,544988887534608416),(901,9150125550795177500745),(902,14056914439506095644745),(903,1878058225996890180),(904,940942028092212392394926358557),(905,4686022487208448221209),(909,1026907584580100126),(910,66526292648009),(911,3252549),(913,4686022485559650959430),(914,3252551),(915,436900847009005628),(918,9445602263832808628369),(923,1026926276277772352),(924,495455339417042980),(925,15827774833589406449672),(926,32519615815150316170870776291770212797987693215790),(927,17114341511),(928,14610298737421724516418),(929,1711473423597650027),(930,115465033918158386863202386),(931,10671407236),(932,126037195082769700555071573),(933,4501491989479633952793),(934,14021065786471555457094),(936,1878051627853185044),(937,3449173),(939,8117436686676624883865),(941,32644834507277564553896009),(943,123709890871453),(945,2150183033198864486649485104529412),(946,76774759444280291689177214),(947,963850593599782998),(948,13909417055807135875151),(949,208922041221180),(950,684627416702812184),(955,3514721),(956,1008889887535661109),(959,59243416400319521383055493),(960,3449189),(961,3481957),(962,1657380193109024785),(963,58488181990143065556479070402932736032),(964,3121511),(966,3449191),(967,3481959),(969,1008886589873487968),(972,10810269459887294103618),(973,3481969),(974,9445881507353825304776),(975,7674638256168252801037),(977,1860053722890649650),(978,657604719426961424),(979,4021795574920931483652),(982,136902620250184),(983,1121523865665151129),(986,69825767129148),(987,1711427238203138085),(988,105563385004096),(990,2150158272584468679683760567369765),(991,1117012568181407864),(996,1391682112034029630),(997,1556519),(1008,13221699716),(1014,25301082174),(1019,229254953082957),(1023,4501473983878291660877),(1024,136349710581880),(1031,70125667494969168989585542),(1035,1148541612990898329),(1036,1657384043479957551),(1040,391859901724794909),(1047,106115557138601),(1050,66527232278596),(1055,711649014467035166),(1062,4685909895566684586013),(1065,14021128834667986165805),(1068,188024743510103),(1069,1117003217701371920),(1070,74961702832839809687953528),(1072,30225949719762040749342724),(1075,1143997876692066357),(1076,3726679202635618680864),(1079,3579091739247999860809),(1080,13208364209916231737417),(1082,68010268680581851062206621),(1086,572016533082505264),(1087,1612345847981989967),(1089,136350113235064),(1099,815232904535515228),(1103,572010485298987040),(1110,1657434621216620641),(1114,122407650373614628820762655),(1116,8560262138231931338884),(1118,8412670170691841892436),(1120,1026937271394050132),(1123,9408956492908697215096),(1124,12987079838376689066064),(1125,4381527881579589086982023256965137),(1126,5030582332148317028609694952005752),(1128,1116972980930379896),(1136,12544240880419607224340),(1143,454914145738465353),(1149,123155570753566),(1154,109961431023646),(1158,208914457567291),(1162,124830999570429164743548966),(1164,1720444882952609823),(1167,1540284404713799759),(1168,99517413433477),(1169,846776247090651269),(1171,188022797295701),(1173,436896997509947417),(1174,31435797993686593452908597),(1175,3416421),(1178,3383639),(1179,69824827531295),(1180,3416445),(1181,3121505),(1182,4501491996077509541968),(1183,4501491996077509541920),(1184,4501460470880117825568),(1185,9150287705672744869909),(1186,1531274456680013844),(1187,3383679),(1188,3137917),(1189,109961431138376),(1191,69825766867004),(1192,9150233644883486449689),(1193,4501501009324749324368),(1195,977365239832674376),(1196,977347095474798616),(1197,1121515614495309896),(1198,140202833617055),(1202,1148541614534877319),(1203,9150310206077084893214),(1204,1866130252360779871084523250941964),(1205,30528771438947013885296672),(1206,2150170653798176453410861072367660),(1207,123153356161076),(1208,4464580493531110694929),(1209,188022595969055),(1210,1585320400316342304),(1211,7637744768020833730696),(1212,3984965149814021595209),(1213,1855536379099480096),(1214,1657391190708453424),(1215,1612349146516873289),(1216,1153061706769375391),(1217,208915397189701),(1219,140754603065516),(1220,3416405),(1221,4482939943200919493154118489407621),(1222,1049444274347475008),(1223,1049444273005068352),(1224,1873550777474744352),(1225,29319661241973535297241117),(1228,210015244632158),(1229,1697924137110798413),(1230,104466222637203),(1231,30528771438947013885165585),(1232,8006598580850152505374),(1233,38386604799000266108305439),(1234,549499634457215014),(1235,3579091736499086163988),(1236,106115355779241),(1238,1724939137671037008),(1239,8302007703607811670161),(1240,841831266642862133021270769670),(1241,262470492037476332793191841836),(1243,968384434159108228),(1245,69827109388350),(1246,977365239832690760),(1247,2924885),(1248,1585336894332592145),(1249,7969952819276588228755),(1250,1026904286045216792),(1251,69825767112784),(1252,29319845709414273399390228),(1253,3514709),(1254,7121298999746992775313),(1255,69824827432991),(1256,7895931627206777421888),(1257,725165861937872960),(1258,1612358492365709385),(1259,106389051208812818512216095),(1260,262473514794756239832910438404),(1261,3383655),(1262,1153027618217631889),(1263,69825766866992),(1264,7969952794534623781000),(1265,7969862734086948462728),(1266,85837312131222542831747084),(1267,77077322904563873509220500),(1268,12544240884268099248148),(1269,208913988026428),(1270,1711437683899146269),(1271,53198639728292136364343429),(1272,4021795574920528740398),(1273,869298093920936096),(1274,9482747966750613733440),(1275,7969714102104837128325),(1276,711652310518341665),(1277,6678266345769616973897),(1279,1720444884831969359),(1280,3449161),(1281,257520848017045989606123896840),(1282,257520848090832965900962103304),(1283,3726679202635618484256),(1284,900825483422638105),(1285,1008927826593300624),(1287,4501442453731889610784),(1288,11990861078954968186946),(1293,1724931989905834064),(1294,462801633311871894194208710472142482882564),(1295,1531278304836354068),(1296,12544222866021097578525),(1297,208915732856892),(1298,3984933619668022165536),(1299,8412616123095850721344),(1300,4685959436814605000736),(1301,1585320401322975264),(1302,12544200349122673680409),(1303,4501442454832206544928),(1304,68010268698602296885616785),(1306,3514697),(1307,1153027619291390109),(1308,14610298739071461736514),(1309,12544240884268099321929),(1312,14021056770475804819476),(1313,1711418441103614012),(1314,869291495844470845),(1315,59485062424637216827121102032084615212),(1316,12101532540045925859396),(1317,477895938368181711879936286853),(1318,4501491993328126410772),(1319,1855542426279256084),(1322,103915996954781),(1323,12986944727638753157151),(1324,208913383972924),(1325,1878051627853185084),(1326,6896289161862683844727422874451974),(1327,32644834489262066062721056),(1328,140203706007647),(1330,1148538315798208669),(1331,12986944727639021772873),(1332,3481929),(1333,257515709381291294091886362632),(1334,109960827248721),(1335,864776896871931929),(1336,27808430166941764950327304),(1338,2150158272584468679683760567369732),(1339,36573843403010710727557149),(1340,140754603065537),(1342,414379000178745364),(1343,53332153065504),(1344,15385327710792890228828),(1345,114912388505734),(1346,1535784654316535844),(1347,62870046267194771252543621),(1348,4464580494630958309396),(1349,4501442454829589061661),(1350,208915397386332),(1351,208915396993069),(1352,27717001278),(1353,161631296610313),(1354,9187383865151929393300),(1355,864776894657568821),(1356,15200585535083281694788),(1357,136352864600169),(1358,572016533284044848),(1359,1044928033289609351),(1360,4464580493531111112735),(1361,995412629462950021),(1362,267426484283608800526548107284),(1363,77379554463064067738771616),(1365,549486988999696413),(1366,1612349146718167110),(1367,1860047126223577158),(1368,1585320401457291296),(1369,1531271707766267924),(1370,1531271707766267929),(1371,4464580493531580465181),(1372,12101532526851584565256),(1374,210015244730462),(1375,1531270608053313556),(1376,2150128559605231334346751075393563),(1378,208914457518133),(1379,391859901724598292),(1380,13577299093589848334373),(1381,66497856833787026402869393),(1383,7379508363184359145493),(1384,196271013724220),(1385,1144039658134380649),(1386,195720318328868),(1387,1013430327178879174),(1388,1117010914081538168),(1389,140202833797313),(1391,106115557081245),(1395,4685855845774556110868),(1396,197368176328774),(1397,27717001310),(1398,4685855845774556110873),(1401,38387490355314592152240172),(1403,66498779238544706290983045),(1404,4706083593994918255748191616147592),(1405,4058770142157039075366),(1407,69825766850598),(1408,69825766752294),(1410,1153027619291398301),(1411,70125999545371894375547016),(1416,703177750965524787600768081940),(1417,5760439563852157033776580529463316),(1418,77379554476576516559077533),(1419,572023680512360542),(1420,7969898751339095335045),(1421,25233924169),(1422,208915397386300),(1424,7969808679346279424133),(1426,544992735691169852),(1428,1116978477548675157),(1435,1153027620096704657),(1436,1711427238203236405),(1437,210562785665109),(1438,17114341542),(1439,572023680109625406),(1440,103366240837765),(1443,1148554809076883615),(1444,140202632011887),(1445,12101532526851450413073),(1446,15089778950056423038980),(1447,25569468520),(1450,8265100695865148883040),(1451,1711434934314827805),(1452,1711467372256657437),(1453,16040575151),(1454,29319919527918515213860884),(1455,1612349146718314534),(1456,4464580486932228972564),(1457,208913383661597),(1458,9150485859658302169097),(1459,140202632265839),(1460,25636626526),(1461,6493974569610130817105),(1462,1013427027301343385),(1463,1612344197774909478),(1464,210562785665106),(1465,572004986935320607),(1466,855739460846542921),(1467,4685864854623078293529),(1469,572012684321996838),(1470,1022615853110874662035910221894),(1471,77379554490089514330611913),(1473,140754602934335),(1476,109964048539712),(1477,564567155771003225575670390932),(1478,15385071003414905454628),(1479,140754602934444),(1480,12101532540045925842952),(1482,106115355779217),(1483,15053020599039849799746),(1485,13577299091390624178253),(1486,12986944727088862855199),(1487,66527232172105),(1488,208914457829467),(1489,9408690750841318310024),(1490,3023129),(1491,8412584580857035210768),(1492,4685909895569302077472),(1493,136353871233054),(1494,106115690905630),(1496,70126147029229947958919301),(1497,1148536666665377993),(1498,4464580493530171154449),(1499,1144031963700273247),(1500,1612398076529279077),(1501,4685909894469454888992),(1503,62871559003799854209179781),(1506,202317321011280),(1507,846776246755074181),(1508,5756068777312087449624),(1509,118210385412126),(1510,136349710483486),(1511,869283249304879120),(1515,208915732930620),(1516,14020552433291055759420),(1518,15385052987366860038180),(1520,25502244956),(1521,208913383784507),(1522,208913383776285),(1523,136353871331448),(1524,1720444884831576111),(1526,9150274177280133292119),(1527,572004987136647199),(1528,1121520015763841193),(1529,15385052987366524493901),(1531,1612345847981678639),(1535,1657385142991847469),(1536,1603340847951945796),(1537,210015244607582),(1540,210015244476503),(1542,108312969494662),(1544,9408956494009484279928),(1546,13134563722822712729673),(1547,1720444884026376251),(1548,3088743),(1549,8276094660117651743199879682588703),(1550,1153058407294771353),(1551,10268778629),(1552,972865490711117957),(1554,77077212341208417008468168),(1555,8117414157133615939717),(1557,4685909894467642720287),(1558,122408425186410819356295234),(1560,8228216247351033626654),(1561,227057674731582),(1562,1657381844255637552),(1564,3579091736498079801373),(1565,3984965147614998175761),(1567,32644576221334235582300180),(1568,8117540287059971965060),(1569,107598382910851810973065293),(1571,4605276765218004650448295980090105824186794050),(1573,574473094970082794893887996036),(1574,29319919527918515347783700),(1575,140754602934478),(1576,12544200348022960726041),(1577,1008889885857685557),(1578,38387896273767753061204000),(1579,4686022487209388245024),(1581,1842000837849948164),(1582,1531270608053313561),(1583,13134550210374361784388),(1584,13134550210374361784393),(1586,1657381842846081063),(1587,6653432566578965862614287772098630),(1588,109959686258755),(1589,7674638256168252850309),(1590,12986944721041146249247),(1592,1148538315999994054),(1593,12544240884268098854917),(1594,631416522428840292863070142502),(1595,3579091735397427052573),(1596,23690420328),(1598,1711434935858372661),(1599,9445881505704557863112),(1600,1585320401457348681),(1601,4501491996077509025817),(1602,9445746393866841956512),(1603,572016533284028496),(1604,103915594154037),(1607,900825486711398464),(1608,900803496478842904),(1609,972865490711117959),(1610,122603667382345),(1611,436900846740512800),(1612,1148554809076883646),(1613,7969898762884168753285),(1614,23690420325),(1617,53332421566496),(1618,208919893680220),(1619,229254953140284),(1621,188022327492681),(1622,1860047126223577095),(1623,1860056472072413254),(1624,122060287959175),(1625,267426484283608800525608779796),(1626,140754602934465),(1627,140202833854657),(1629,1153061705292841120),(1630,9924825746548594450498),(1631,196819158687817),(1632,33249297399069380650074144),(1633,1860056472072413257),(1635,4538335942979625869344),(1636,3579091739247999680544),(1637,65289853509024612403519621),(1638,3080313),(1642,4464580493531580456989),(1643,436891499952046112),(1646,7379562390437774417984),(1647,1121520017173307590),(1648,15301812291),(1649,4686022493257373302864),(1650,32039855016567046115205138),(1651,4686022487209388146720),(1655,874017103422742146188581216265),(1659,12544222866020157857817),(1660,1585320401456848913),(1662,8117540287063193264261),(1663,17281951861533844799669552662561685529),(1664,1787984030600568836),(1666,15385021453371428806681),(1667,702640713217089569),(1670,13578406989544683249709),(1671,33249445004552116728627268),(1672,125349694873667),(1673,1585320401456799761),(1674,7121289985950399848601),(1675,136904298799297),(1677,25233924197),(1680,13577299091388744867857),(1681,1657383493724545097),(1682,12986944727638752878617),(1683,8191327264457878995078),(1685,17114800321),(1687,954846692007116853),(1688,1013431976379195590),(1689,9445746363622755115089),(1690,126035018141776923609833493),(1691,31435797993682745497657373),(1692,1013429776952729733),(1693,1144031963364728927),(1695,711647910324084761),(1696,1585320401457225760),(1697,114860054476998459374772294),(1698,4685968444013859741728),(1699,711647912471830561),(1700,8265145769249180598430),(1701,1878054376632254524),(1704,123709488226505),(1706,1958031),(1707,1117010365533306933),(1710,1711434934717685820),(1711,210015244525655),(1712,7822320286348798533641),(1713,136353871233048),(1714,31435650392701960785756168),(1716,1720444884026662999),(1717,1121515609998917656),(1719,9187383869000824160409),(1721,136349710483542),(1722,954846690396577816),(1723,1121479876609286168),(1724,13134568226422340100169),(1725,210021687222394),(1727,1531277205459083284),(1729,15638241481),(1732,96768164659336),(1734,869294245563105428),(1735,1477228511902638148),(1736,9408852893623049855136),(1737,954848886466486293),(1742,7896071221203576725568),(1743,69825498636361),(1745,990909029500002437),(1746,66498890031625530464845957),(1747,116558500888606),(1748,869283249036984348),(1749,257520848090801439051752808456),(1750,25636626494),(1751,7969952794534355206277),(1752,554002682785316910),(1753,972865490711109768),(1754,136903425556564),(1755,841870561897736514734740119572),(1757,85772174868508),(1760,1148554810150625470),(1762,8301994206003068993669),(1765,1711554781082394697),(1766,59485102989456423724620065657267273772),(1769,1603338648727093284),(1770,1612420069446189154),(1774,1143997876692525109),(1777,208913988026451),(1778,140202833617065),(1780,140754200223945),(1781,1612380483202383973),(1782,1148554808607187137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720983 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4340e98b190f71 0x1bb40c284b117e2 0x2fc413a87fd0c86 0x170c496410d830a) (w 0x244401181838b32 0x13d41b886410c8a 0x74c2c5883307ae 0x2fc445884b10bba)) (q (w 0x190c4798c1d00f6 0x22e401a880e84eb 0x48403d85dd023a 0x4344098275152a) (w 0xd60c284b107c2 0x2fc41f087031161 0x2c72086c035030a 0x24e456a82758566))) (q (q (w 0xe5c352878b125e 0x22943228023091e 0x196c2fa85c30042 0xd062588bf11156) (w 0xd041a1c6411151 0x43432187031146 0x138c0c28bf1006a 0x24d44a38744821b)) (q (w 0x1eec3a7818686ab 0x84230865b06aa 0x139c45588a50a3a 0xd560ce8bca830f) (w 0x180417284631365 0x28bc62686130c2a 0xd546a2893f1282 0x196c44e88ab01b6)))) (q (q (q (w 0x1ff21aac8a309ce 0x8c1aa83a98242 0x229c45181870c8a 0xd5608686411152) (w 0x254c3dd843f188d 0x18242fa85c3151a 0x2f2a1e9c65b0b32 0x229c0c383e18a4a)) (q (w 0x19044548355021a 0x27fc1e941879146 0x293c1178369128e 0x139c2fa818f149a) (w 0x5121aac0db0cb6 0x1e2c123893905aa 0x8343528b0115fe 0xc5c24782c3072e))) (q (q (w 0x144c299830b0632 0xfc21b4cb691b5a 0x18a4012841917ee 0x2a3c56286a50c56) (w 0x1e343cd809515aa 0x1f3c3e8892f1272 0x4b442383690f9a 0x196c2fa802111ea)) (q (w 0x22fc48186090b86 0xd56376810d06aa 0x13ac2b086b70dd5 0x16645b489ff07a6) (w 0xda62fa865b0b86 0x18ac20c8bf70ab9 0x1e6c5d086a51736 0x1f3c3e889390f1a))))) (q (q (q (q (w 0x191401183690f9a 0x43447488ed116e 0xf4e2fa865b0b86 0x25456a8ba10f79) (w 0x10fc21b892f1272 0xf4c6b486810f9a 0x182447485c30bea 0x4341aa88b711da)) (q (w 0x1494096884886ab 0x240408088f716d2 0x292c3a343f1821a 0x2e9c3f5812b05ee) (w 0x99429b882b1092 0x1f4c49c877713da 0x191401183f10f9a 0x23ac273810111ee))) (q (q (w 0x190408683551202 0x4d2095c1870bba 0x118428e814b018e 0x202c273812111ee) (w 0x61e3048368826b 0x61a17bc2bd101a 0xaf417b812111f2 0x17d433687bb128e)) (q (w 0x187c01042f78cb6 0x14746b488c91806 0x1f144a3877705ee 0x17d4273866d0f76) (w 0x4ac32081350cb6 0xf5c1b880948043 0x338c3e68431125e 0x17d432d85c316d2)))) (q (q (q (w 0xa141068b00826b 0x1ec2ee8d6f044a 0x276c6f5822685ef 0x2b5439c877d050a) (w 0x17d403d82f703de 0x240440486090b86 0x147409a42f78bba 0x23ac402807b07a6)) (q (w 0x4ac17b80210c12 0x862ee810d0c82 0x4ae23084e708e1 0x4d632c86410bc1) (w 0x81a17bc38d101d 0xc04011420784aa 0xc0650d8b6884ab 0xd562fa85fb18cd))) (q (q (w 0x61e0c389490289 0x26c213bc27718d5 0x31521b4c639197e 0xe6c37c43d38c6a) (w 0x105614080b087e3 0x16a220fc4230d11 0xeaa211c5f91592 0x3cc01143ab89ba)) (q (w 0xf942a58c2481e7 0x2da44a489ec88e3 0x12a407c8258894f 0x18445f4862e84b3) (w 0x158623783bc89c7 0x162e3ac87c71481 0x13d42c586d702d9 0xc1618280228ba3)))))) (q (q (q (q (q (w 0x8a0fcc1f90045 0xbfc01145e19242 0x3ee07d802285ff 0x8a15fc2bf0045) (w 0x3f401145f99246 0x39e073802281fb 0x8a07bc0f70045 0x7fc01146118c92)) (q (w 0xbf617e802283ff 0x8a105c2ab0415 0x2954011461393c6 0x187e5a080228c2b) (w 0x8a322cb590045 0xa0c01140ef81de 0x19265c580228507 0x8a340cc9b0045))) (q (q (w 0xb7401142018402 0x1ae63ab802285bb 0x422375cb210045 0x27ec01141098556) (w 0x1bfe4f380228df3 0x1a7a395c8970045 0xaac1cc469f8556 0x1cbe41780228733)) (q (w 0x8a1fcc2ab07f1 0xccc01146c38d86 0x1cc66c680228667 0x8a3a2cd910045) (w 0x6dc01145b78b6e 0x1d1e1558ace836f 0x1d0a13dc27b0045 0x3ac01147438556)))) (q (q (q (w 0x3e155800e81d7 0x8a155cbc70045 0x17401143e987d2 0x816102802280bb) (w 0x8a37bc6f70045 0x117401147498e92 0x11762e285ae8047 0x3794294861111ee)) (q (w 0x76429780271aae 0x22ec47c864f03be 0x17245a781448b5f 0x130a2e2c61111ee) (w 0x276c3a087250b32 0x1eac3d487690046 0x23dc2e485f50ca2 0x171426f84f10c22))) (q (q (w 0x23e43a285290cb6 0x9c2d788e71176 0x87c35d855c8987 0x24e432d85f50ed2) (w 0x1e6c3d489470f56 0x19443d587f70f62 0x239c45d88f90b8b 0x9e2392c5cf0a52)) (q (w 0x1d1601384b308be 0x15922a9c4f50aa5 0x21142b2c5330a56 0x372c5b48dad0232) (w 0x23e4547874511b2 0x196c3278d571176 0x1eac49c89890a52 0x172432887a9128e))))) (q (q (q (q (w 0x239c261872511ee 0xd7c644808e8e4b 0x1a3c40b832704a2 0x193c2618d570e4a) (w 0x1d9a047c0270b5e 0x42128c1290246 0x15a261c4ff0a0e 0x308202bc16509aa)) (q (w 0x274404784a901f2 0x59613c88f5067a 0x23dc1a5824511fd 0x23f443b86910c82) (w 0x1fe20b2c8f502ca 0x9161db8811021a 0xd2e45782c50ac5 0x91226ac1770ac5))) (q (q (w 0x304465b42458696 0x9a122c245079a 0x190c122410d821a 0xd2e226862c848b) (w 0x192415f84d91501 0x1134170860e889b 0x2fcc4d9444d8bea 0x17d449c821f05aa)) (q (w 0x314024810e85ab 0x141e2db82c30bf2 0x1c2fc8ad911f9 0x84402485c30c2a) (w 0x16be48985b70586 0x8f458a885d0b2d 0x23c211ecc850932 0x243c316c4f50c8e)))) (q (q (q (w 0x1c9632d8bd70ce2 0x1ff23a2c4931765 0x158c12c875782ee 0x3a43ab47b98c86) (w 0xf3409787b907ba 0x1fca1e6c5630c86 0x43c2688da30592 0x2344268883087bb)) (q (w 0x1264097856307ba 0x2b6c6ee43dd8c86 0x4bc0878da30ac6 0x190c56d891a8eaf) (w 0x2b5c1a547578eae 0x2f5a3dcc4991b4a 0xb2440586a50f12 0x368c2b1839705e6))) (q (q (w 0x4bc323810f0f72 0x1a923dec75707ba 0x1d5c1cb87250f12 0x158c1798647121e) (w 0x1ee432187bd07ba 0x190c09787bd11a2 0x5dc40843dd824e 0x1d5e16385628e4b)) (q (w 0x1c921e6c3dd079a 0x158c1e688d11b46 0x49c1ee812f0c86 0x163411d8694879b) (w 0x78c34a85908e4b 0x58439284590476 0x368c006853b09ae 0x1264096864309a2))))))) (q (q (q (q (q (q (w 0xf3409383dd1aa2 0x36093812f021e 0x140427d8d510021 0x940c6400d801a) (w 0x24e45c6870f17ca 0x77437541618bea 0x78e1798b56831b 0xf3649c86570e1d)) (q (w 0x153a1eec52f1061 0x244c38544d789ce 0x1afc0bc45018e3a 0x14062808d728a5f) (w 0xf6c1f2850f0acd 0xef4201836c8a1f 0x23c47a436d8a86 0x1f9a1dec46b09ce))) (q (q (w 0x6440ed8573088a 0x157c0b288a48807 0xddc2d288e68a9f 0x1f9c3c286a30f2e) (w 0x239a2b3c5cb135e 0x3c407c88271a6e 0x23dc17585990ace 0xd42e586ed0c82)) (q (w 0x153c25a8133004e 0x172c2cc8d368a9f 0x23f42a782788acf 0x172c2fa89788a9f) (w 0x52407c87668caf 0x1d40e181171b66 0x1a5608c88448387 0x139c35fc3710305)))) (q (q (q (w 0x1bb408e88e7101e 0x1774321807b11ee 0x23d446c89bd0c82 0x1c2e47e88a50a9e) (w 0x5aa387c4e70cad 0x21140d68ac1056e 0x182c35981c3104e 0x18a40f887e70c1a)) (q (w 0x1e043cd85a90f0a 0x1f1c3e087c30dae 0x23e4496867506ea 0xbac2e385991176) (w 0x1c3c47384430bea 0x1c2c32088f7114a 0x70e47e854f11ea 0x1acc07a88cb0fcd))) (q (q (w 0x239c0e184ef104e 0x153c47a82eb0e1e 0x190447b85c7114a 0x96a0e1c8fd0e16) (w 0x26421bac1ad0886 0xdc44228d4b0346 0x9e4101877f0232 0x2a7a03ac4e700ea)) (q (w 0x394357876703de 0x176403a80c701e2 0xbac273870f11ee 0x4cc6b58375104e) (w 0x110c45288fd0386 0x1d62a788f50e16 0xf941ef845b0149 0x3c408c808705b6))))) (q (q (q (q (w 0x3960e7800b0012 0x296c51d837100e1 0x18d42f987711312 0xbac5078a250ca6) (w 0x17641018445036a 0x1dc44c48a3b11ee 0x139c50786530c6a 0x9e422281b505d6)) (q (w 0x4cc47e81c31ad6 0x1c2c03a87e7114a 0x23f4376854f11ea 0xdc42ee880e80e3) (w 0x159c33988d9137a 0x1d647e85990b86 0x74405f865503d9 0x9e40378075104e))) (q (q (w 0x190408e88e711ee 0x23f403886ed0c86 0x3c403a882680e3 0x239c47b82790282) (w 0x1bb43218641023a 0x61a038c07111fa 0x21da03ac4e70e1e 0x1014302407180e2)) (q (w 0x70e16388a48283 0x9a0f6c50d0769 0x147444f420380e6 0xa6e14d802686eb) (w 0x24d44ed8aad0905 0xf7e28d860b0746 0x5e2202c5251231 0x1ab20bcc08701fa)))) (q (q (q (w 0xd8c1d844458886 0x319411c436395ae 0x276c30484e30763 0x1ec43cd87a9128e) (w 0x120e54983c488b7 0x8e65f482630471 0x142a131c21b1b99 0x142e30486351af6)) (q (w 0x167216ac2e305a9 0xa3c013454f8436 0x238c16788fc851f 0x6160c28872859f) (w 0x201229dc53b0f7d 0x242a1fccd9307f2 0xafa2cec8df182a 0x7ac352465383fe))) (q (q (w 0x19560ff802683d7 0x171c54246ad8556 0x2d82359c9e906ee 0x16dc161470b85de) (w 0x1ff416386108e3b 0x1c944e2870a8e4b 0x20143fe82c70d86 0x884161470b818e)) (q (w 0x1fcc27a872a8443 0x1cc11082110c2a 0x7fc15f8b9f1006 0x1c2c2d986111016) (w 0x201400280bd025e 0x1ff416385c9004e 0x1ce3fe82c70ac6 0x97c0fec1fd004d)))))) (q (q (q (q (q (w 0x97e1068b7a8443 0x190c40885c91375 0x16ce19388130616 0x1562385c6411021) (w 0x1fd42d988050b92 0x1c2c1938813064a 0x126422f80d88e4b 0x190440884bb004e)) (q (w 0x200c3f68b1a88bf 0x16cc392880908be 0x1c2c18583271026 0x24e427a814488bf) (w 0x36b40ec87cd0fe6 0x202c402869106c2 0x203415e85c48e17 0x13d41e58a8c8b8b))) (q (q (w 0x7e409787310d86 0x27142e280270cb6 0x1c2c40886e7100e 0x1eea1e5c80b100a) (w 0x171632d8a8d1866 0x1712385c9c50ab1 0xf2c404852509ce 0x16cc402845f1016)) (q (w 0xc9406e88130fea 0x1cc18583270646 0xf2e24c8a308647 0x1ac222fc65d1ab9) (w 0x35e2219c7870866 0xa142cf45b38b8e 0x5d41ab88090b3f 0x1bba2e2c1d5064e)))) (q (q (q (w 0x6ac2b946b1958a 0x2fbc47841ab8892 0x1bbe24e84a911fa 0x189a1e9c3d31899) (w 0x26b433d462780e2 0xef42b188e68e4b 0x1c413c80f70e56 0x2294398c61111ee)) (q (w 0x8a611480268f0f 0x9a398c1210e61 0x18c013478983f2 0x17662ec802680c7) (w 0x8121fac16307e9 0x1bac3f7420585fe 0x806100802685ff 0x1caa1f4c3e9004d))) (q (q (w 0x1b9c47488eb0b6a 0x210c31c8aa08f73 0x113449781b70b52 0x173c2fa84e70f56) (w 0x1cc40f7872b1a36 0x1b9c47541b783a2 0x173c0db85d6889b 0xafc37f844d0e62)) (q (w 0x1ee439886110ac6 0x18442b186ff0e62 0x243c2d78880836f 0x213c30884d71062) (w 0x1cc437f890707d2 0x158c47843e98dda 0x6de0db83e90dda 0xfa6474851f1085))))) (q (q (q (q (w 0x243c28e81970bd5 0x213c418891b11e2 0x1bb42b18611120e 0x1ee226bc1b70e62) (w 0x80439884d70ac6 0x102c39680908403 0x1ae40b880310412 0x18442ad82dd046e)) (q (w 0x1a4a018c1d1057e 0x80401881b70dda 0x6de08e84aa8123 0x184432442018ca6) (w 0xc601881df0b02 0x43c06186110411 0xc43098c930056 0x2440ef82bf0402))) (q (q (w 0x52401584aa8063 0x2440ef82bf1926 0x2941f281628057 0x1624120829f05be) (w 0xffc1ad835713e6 0x44c087820501ba 0x8240ef811d028e 0x24415f802b0c22)) (q (w 0x26a2015c2010062 0xc7c68a810f02be 0xafc0fc8653022e 0x243a015c0270056) (w 0x1a0413740318c8e 0x57e39780268123 0xaa0b1c31b11e1 0x32bc3d4402b82be)))) (q (q (q (w 0x43a100c651073a 0x3dc0738205823a 0xe542cb402b8056 0x12d409a42098966) (w 0x307446d426f8d1a 0x1a340998027006a 0x1c041978472853f 0x307401d87471046)) (q (w 0x9c346802b0c82 0xee230829f09ce 0x147c14fcbad1931 0x19dc230886f0a26) (w 0xaa16ec4e70076 0x9ba197c03b1042 0x2fc019426f86a2 0xce6d4868d1052))) (q (q (w 0x36a4019826f1975 0xec1db82dd065e 0x15ac54c40338d1a 0x10c4298882b06ee) (w 0x46419588150c82 0x11ac4118833073a 0xee3d785c10902 0xcc01d80bf0269)) (q (w 0xd84415403b896a 0x2c640db40bf9066 0x15d405f84b5026b 0x20a201dc0330076) (w 0xee6d4803b081e 0x9be4118d9f1065 0xb7601d8033081e 0x52c0638c930955)))))))) (q (q (q (q (q (q (q (w 0xcc05f87651632 0xec16e8575096e 0xb761ba8832817f 0x139c05f819103a2) (w 0xb7201dc0330076 0x6440e88da90b6a 0x1aa43eb40bf88d6 0xc0406384b70892)) (q (w 0x139c28e814b04de 0x2fc34888291066 0x4aa16ec0330076 0x262449c87290702) (w 0xe9c3e6843f03ce 0x367c3918abd0602 0x147432d84e708c2 0x4cc15e814b01c2))) (q (q (w 0x79e25b87648257 0x79c4728d3b10dd 0x1184240802b0256 0x139c16e8033017e) (w 0xac429888fa817f 0x84013412b8d22 0x2424095895b11b6 0xcf401d8691017e)) (q (w 0x2b9a010c03308d6 0x8406f82f308c2 0x159c086403b8056 0xec48486411222) (w 0xee01580210066 0x272c3e289ed0d81 0xbcc27a803b1442 0xcc230802b0042)))) (q (q (q (w 0xce01a80268043 0x1c201ac65b03c5 0x8632780210242 0xee348868d1211) (w 0x86010864304f9 0x19d205fc5dd004d 0x2a4a086c2f309de 0x9a095cc6502a2)) (q (w 0x2c6c4834151844a 0xb4460b41e78042 0x9f624e8560844b 0x283a06ac0d516c1) (w 0x36b2168c4ef034e 0x251c5628a8f04c6 0x1e5c3ca893913b6 0x321c31484eb09ba))) (q (q (w 0x110c32d85f50b32 0x321a131c5cb0c12 0x1b0a16ec5fb09d6 0x1852195c0c716c2) (w 0x1da197c2c30422 0x1be442288410942 0x210c424871b000a 0x3cc08c85630c22)) (q (w 0x1de08c8dbb0d8e 0x271400285631009 0x204409688070c22 0x1dc4fc83518dda) (w 0x6440d681a3036a 0x6d625284d080ef 0x14ba1c0c6ed1021 0x8dc182808b0186))))) (q (q (q (q (w 0x9044ce876c8187 0xcbc10880c30bf2 0x1fcc36185b70e3a 0xa5c0fc8666846f) (w 0x84c02f82c30662 0x67c3ea8027046e 0x6441a887f5032a 0x210c27a88ee83f3)) (q (w 0x1bac2b188491342 0x654422883f0c22 0x44c090811d0322 0x1de0fc80770232) (w 0x8de40a827b107d 0x9ec182c6ed07b9 0x1dc087827b8ac6 0x7e408e81210226))) (q (q (w 0xb0419783dc80ef 0xaac3768ba30242 0x1be0ff856300de 0x44c3d2819f107d) (w 0x1be08e811900de 0x1bc0d481950fb1 0x1be0fc811900ee 0x211442186e7109d)) (q (w 0x1be037802680ef 0x10420fcc2ff11a1 0x47400a87e116da 0xcbc2fc41ff8226) (w 0x211c34e833910f2 0x17e408742ab9052 0x48c0138339065e 0x158c42142ff8252)))) (q (q (q (w 0x2114376884f0dce 0x16241408276865f 0xbf402b84710d12 0xf2c0b982db0c2a) (w 0x21c07e854302f2 0x150c30b804480af 0xa0414e8c6a82e7 0x18540b886890a0e)) (q (w 0x13f43728d3902e6 0x21c061833100ae 0x49c097883f01fa 0xbfc69f832f0a86) (w 0x6cc0cd81a50556 0x15e19e819100de 0x205409685630609 0x1bc0cd81a500ae))) (q (q (w 0x6b40d1881480af 0x540ca883e80df 0x2112061c0f701ce 0x1da073c8430dce) (w 0x12d424e83dd032a 0x1a43ec40778952 0x3de40a883f0352 0x67c00a80690fad)) (q (w 0x52408980f7032a 0x30a00ac1911926 0x1dc00a80fb020e 0x1fbc37387e4802b) (w 0x46400a40778fce 0x213c0cf81f8802b 0x1b9c0ff40c38322 0x67c07340f784f2)))))) (q (q (q (q (q (w 0x3dc034856300ee 0x44c0a386ed0186 0x540b38121023a 0x22f41dd40698232) (w 0x14a405e86e71086 0x1844090811900ae 0x1a40a484b30952 0x30e00a80f30322)) (q (w 0x30c42786ef1235 0x4640348149096a 0x15c0c8801501e6 0x1e4c0d1883e802b) (w 0x1a66a385d280af 0x6540d1827b10f1 0x44c02b80690242 0x15e00a8119023a))) (q (q (w 0x211c0d68237106d 0x474089806900ae 0x5c200ac0150232 0x15e043861f0382) (w 0x54034c2cb00e5 0x6cc4b740c3867a 0x39e06180150702 0x115c22c875f02a9)) (q (w 0x27c07e8c6b08a2 0x48c0948271021e 0x15a04fc3350586 0x4a430a810f01fa) (w 0x204202bc09f0246 0x15c376884f0336 0x39c06180150322 0x30c00a838080af)))) (q (q (q (w 0x6bc37687ee813f 0x15e0618057013e 0x204204fc213004d 0x30c3768831034a) (w 0x4200ac01500ae 0xf1202bc54b0aa2 0x11941f3813b0742 0x11cc23c84c9197e)) (q (w 0x1eac4c485d51512 0x1ecc51a87a913b6 0x3bc37b40c39636 0x3be096825081cf) (w 0x1d0a079c5c310fd 0x6f413940f78bda 0x41e07f839081f7 0xdb20a3c4a5154d))) (q (q (w 0x171c3ad4155893a 0x5ce0ea89dc82e3 0x262a0bcc36514e9 0x6fc0f0419b810e) (w 0x6961338238833f 0x1e202ec35300b9 0x172405740798392 0x6a62fd8622815f)) (q (w 0x26a0d7c1c90d41 0xd04013409b8492 0x16cc3328d34837b 0x9c003859911de) (w 0x8541db859b0b3a 0x32ac3ae892f1ba6 0x1e1bb85c708c2 0x9a0e0c295004d))))) (q (q (q (q (w 0x7ec01341e1852e 0x1ee03d802683f3 0x9a035c06b004d 0x844013405f80be) (w 0x7fe10c802683f7 0x228a013c227004d 0x19f2108c8a90c8e 0x30645b7421381ba)) (q (w 0x8661058228842b 0x27a2113c6390b51 0x26241838d4b0572 0x2b7a11bc37709ce) (w 0xecc698423983f6 0x542124c00d0a86 0x250c588425183f2 0x18f436a42719062))) (q (q (w 0x6c00e801912d2 0x24bc11384728033 0x1e4412742279312 0x139c59c424f8fa6) (w 0x9de21b89d684e7 0x9e62ed838f1761 0x9ee00484ad05ed 0x2ae2140c5410a75)) (q (w 0xa5647187ef16ca 0x10605d8041016d 0x16ec2dc82690a99 0x251c4ed86091b5a) (w 0x2de2f382e505e2 0x81214bcc1f1b89 0x18c08742059b66 0xa5e0898297040a)))) (q (q (q (w 0x2ec0fd808b0425 0x33f2109c29b1b12 0x13fc0ae429d9546 0x5763a2829d18e2) (w 0x1ec16389d30291 0x9ec45c42ab81ea 0x44c606880e85ef 0x1ec161804903fe)) (q (w 0x8d42514049864e 0x14342058d490126 0x368c1c6803903b6 0x4745aa810f0292) (w 0x12408983270232 0x1de4483404980f6 0x32c54640938c86 0x1eac3d4893913b6))) (q (q (w 0xc5c2a640cb8b92 0x16e42dd8dad0d76 0x18243c587970f9a 0xab431b41ff8cb6) (w 0x142c3d14235855e 0x1ed2157c9db128e 0x36bc10242fd85e6 0xbfe0968846840b)) (q (w 0xc1632080071201 0x236c182864311d1 0xc1e1bb86a2860b 0x249a021c5cb0085) (w 0x2bec49a860714c2 0x170c1b585f50efa 0x4644238b731212 0x166410682c1050a))))))) (q (q (q (q (q (q (w 0x118448081510452 0x23a41b8838f006e 0x1204004827b101e 0x2fc03d8021114e) (w 0x12dc45c8305096e 0xde182807b017e 0x251c08c8047108d 0xdc48386510f52)) (q (w 0x11e01b89070b92 0xac25682ab0091 0x9ee64a86888093 0x181c55787a903cd) (w 0x12446d839d04f6 0x11c4848481064e 0xdc483800511d2 0x11e01b89070b92))) (q (q (w 0x229c01b82c7120d 0x1264808611008e 0x173c002875711d1 0x241c02388a70092) (w 0x1c0c4834037806e 0x11e01b88090596 0xca44cc821b12d9 0x196c2cc8af30cf6)) (q (w 0x18040f885a88093 0xbc43008ad103cf 0xaae090877884f7 0xc16004806b0829) (w 0xcbe2a189651a4d 0x9f415081550021 0x1a1c214832e82ab 0x9f62a184911a62)))) (q (q (q (w 0xa5e25481df052d 0x16542c884fb0695 0x14f4008432f894a 0x51e0a3832f0a8e) (w 0xa1405c84070161 0x2c63038d5512fa 0x18e0318c1f021d 0x228a197c2c900e5)) (q (w 0x172416383359b3a 0xd0601b88f48673 0xfc219cc1210671 0x287c2dd43518c16) (w 0xce619c832e86a7 0x1a21b2c3a50b71 0x1b9c05e836d8242 0x23404e80108703))) (q (q (w 0x42020c0410172 0x10404ec45708a2 0x2e630888488083 0xe045cf86111151) (w 0x252c03443818672 0xe061c086e71142 0xe041c8c36d1145 0x23ac1f18b1c872b)) (q (w 0x1eac49c839d0c22 0xb1c32887a9126a 0x235c1ca88e71146 0x1cf21d2c5c90702) (w 0x16642fa860d0e9a 0xece1ce897f01e6 0xb8c1d9861111d5 0x24e449a89db074a))))) (q (q (q (q (w 0x19443d587a9125e 0x22dc1ca88e7058e 0xe0446b88a311da 0x45c05143818b92) (w 0xe5607382be8147 0x154a1d2ccbf07cd 0x167c1ab43b381be 0x70414783328777)) (q (w 0xcce19681bf06ae 0x176c03581fb1b11 0xa6c2e2810f15be 0x110c2c187d5024e) (w 0xb2411b87f31016 0x1ddc3d5812f09ce 0x19443bc83b30f66 0x7041fa42378a7e))) (q (q (w 0x177c15f822901d6 0x49c32a861f03f6 0x57c06c8b3d0c22 0x28aa1e5c12f0c9e) (w 0x139c22184450186 0x1fd442388410732 0x19443d98777046e 0x4b41e58481045e)) (q (w 0x130423885c90702 0x202a061c64f0242 0x5d43f942378c22 0x5542e483b30592) (w 0x4b41e543998d1e 0x1a3c1cc82a10797 0x34ba061c3810186 0x30e06182a18242)))) (q (q (q (w 0xac26084710795 0xe661c0864f0186 0xe6406181030795 0x7444fb40c38702) (w 0x13a40cb85728733 0x4644228399104e 0x44c08e8063021e 0x1ddc1c0864f1aae)) (q (w 0x236422186510f66 0x23d406185c9000a 0x193c25c85c9000a 0x65c41243cb8186) (w 0x210c1f483990e0e 0x44c08e8119021e 0x110c1e2804d11d2 0x1ecc51a839d11d2))) (q (q (w 0x239c69785cd0ca2 0x193c25c83cb11ae 0x12221e5c0c30702 0x23c2e6839d0d1e) (w 0x1ea404786e711ae 0x1b9c46b85cd0ca2 0x30c1c083cb011e 0x184401188f68797)) (q (w 0x236432887ab000a 0xf2c06185c9000a 0x23ac10a844a87cb 0x239c59e8611041a) (w 0xf2c06183e511ae 0x10dc63640c38702 0x12cc0e98134842b 0xe066c18278826b)))))) (q (q (q (q (q (w 0x263c5ee8c7303e9 0x90c3c481e10452 0x306c28986e1171e 0x160c3ef84d31562) (w 0xedc327869909ce 0x20ec0ce8989113a 0x4843fe88a7025a 0x19443d587b30eee)) (q (w 0xce4061822f06da 0xdec62f43cb800a 0xcd605e833487cb 0x8da1e5c0050796) (w 0xe5c14842378242 0xc8c161820d0812 0x1ea44ed82370242 0xce41e580c30ca2))) (q (q (w 0x137c33584f2846f 0x11413f86148523 0x9fe07585e1057e 0x378a11bc2cb046d) (w 0x262449c8c5d09ea 0x194413f87ab103a 0x1ff408788a90caa 0x48409781270c22)) (q (w 0x17ec33a427f8a86 0xfc651c845f0e82 0xf2c19c823704fd 0xbb211bc005066a) (w 0x139c4c4893914b2 0x8de2e4823684ff 0x5c0bc43358722 0x104441a8d411946)))) (q (q (q (w 0x1ddc00a811907d2 0x16643d487b307be 0xedc30888eb0896 0x23b445183390186) (w 0x8dc47485c911ce 0x71c0484391866a 0x13dc0bc40918966 0x10420e3c0f30cba)) (q (w 0x94c6c443cb8caa 0x15f434442538582 0x83457d86070d06 0x1dc14582530586) (w 0x10443568681031a 0x23ac2cc85f50796 0x1ec1c884b30c22 0x228c19c80c30c9e))) (q (q (w 0x1a411b85c9066a 0x1f52034c2371146 0x23d203bc7f50446 0x7f437d418d8dce) (w 0x17cc2dd85b1041a 0x118c4c1866d0cfe 0xbc41b886350c72 0x9fc23c82ed05ca)) (q (w 0x1eac49c898909ce 0x88e32887a913b6 0x18cc430860b06c9 0x19d433885fb0f4e) (w 0x24e42738d4b08be 0x94e14d89cc846f 0x1dc22481bf0775 0x8dc17082530faa))))) (q (q (q (q (w 0x1ddc11180d101c2 0x1eac3d487b313b6 0xc9c15e84e70ca2 0x9a03bc2c90b36) (w 0xa6c26982530472 0xedc03b8778846f 0x1fca03bcd830242 0x48403b82c90766)) (q (w 0x1de2e480c300d2 0x1eac5c689390f6d 0x202c68d84e70bea 0x4843bc85c90592) (w 0x1de0348adb00ee 0x43c13c80c70445 0x16b403d8113023a 0x30c6c18077031a))) (q (q (w 0x1dc002864f1aae 0x18d415c84728447 0x2a342fa8bdd0cea 0x24e44c48005077a) (w 0x19443d5822311ee 0x1a403b818d000a 0xe3c0a182788447 0x88e2e482228287)) (q (w 0x88c11cc6e7011d 0x8a203bc06900ee 0xcca111c29b09a6 0x316c113427984aa) (w 0x65c60d82f50f56 0xcac63c8d1b0bea 0xaf440587f30fea 0x89e2da80c70056)))) (q (q (q (w 0xefc4ec8d050f55 0x64c10a8b9d0ca2 0xbb205cc0b91056 0x1eac4c489391bc6) (w 0x89c63c80b90ca2 0x1a406183b70b6a 0x2e60638481045e 0x276c0b0860d16bd)) (q (w 0xbd43288a4f0f56 0x20a42fa84f501aa 0x3f405c88091202 0x8342e482bf018e) (w 0xb0c30880170caa 0x57c09680d9045e 0x1dc01583270e7e 0x1a456d848100d2))) (q (q (w 0x3f603b86108173 0x31cc1e6824b0ce9 0x182c1de85f517ba 0xb0c106840d0c1a) (w 0x24e44ed83e5064e 0x1ea42cc8989125e 0x23e440388f70f56 0x172400286511176)) (q (w 0x2e411c818d01fa 0xedc03480770056 0x2e615080778186 0x25c442181191a5d) (w 0x8dc3f280b911ce 0x1dc47480c30b92 0x43a05cc069064e 0x44c08e81210286))))))))) (q (q (q (q (q (q (q (q (w 0x34bc07ecd8300f6 0x17ba0a1c0c300ee 0x6360ec835f051e 0x25c43f2829b177d) (w 0xe6447388430792 0x2e409081d10232 0x30c03d88e90b92 0x1dc089811d021e)) (q (w 0x17d408640b980d2 0x172432887ab1272 0x50c47580b9104a 0x1dc697807711d2) (w 0x82428783b48173 0x55425981df023a 0xd2c0ba868f00f6 0x2e469781558206))) (q (q (w 0x30c03480770286 0x39c0d384ec8173 0x7bc01282bf02f2 0x17d441a8ad51742) (w 0x276c3bb840d0c16 0x1ea43d9892f1272 0x2014476844b0f56 0x2cf4106873f0056)) (q (w 0x12a073c8eb0b32 0xd640e08b8f0a8e 0x39c474804b8d1e 0x2e4193815f0c22) (w 0x1a406183b700ee 0x1de1a0880880d3 0x2e6401864b1015 0x5ba061c37708d9)))) (q (q (q (w 0x39e28f84610342 0x50e450864b1151 0x2daa0b7c51f19f1 0x77e3158629050a) (w 0x355406c806d13dd 0xc9c11d8689172a 0x184212420983aa 0x3554022406180da)) (q (w 0x21c5df80b30532 0x184104844f01b2 0x137c279406183aa 0x62456f831c8413) (w 0x2d40598293172a 0xac40540b3837e 0x6261728be2816b 0x43a05ac0b51151))) (q (q (w 0x1ff202fc05f00d6 0x1a4327812109aa 0x2b14042421586da 0x17d461a81e7197e) (w 0x1374323880b0b32 0x21622182bd09d6 0x1f5403580b10d11 0x2142b985830322)) (q (w 0x49c087812d0fea 0x1204117812f064e 0x1eac49c892f042a 0x1ecc3bb87a913b6) (w 0x172432887b10f36 0x48440188090886 0x1a3c13e408580d2 0x8540348327010a))))) (q (q (q (q (w 0xa3c19384a2810b 0x1a40428562844f 0x21603485630592 0x8344058d83004d) (w 0x13bc3288c750196 0x89c16487f305e6 0x24c193848f072e 0x3410a81210406)) (q (w 0x124c3a280d9053a 0x158c2e48069010a 0x176c114408580d2 0x3622049c2031b06) (w 0xeba065c285009a 0xa740ae89b71386 0xf1a10ac7450926 0x3e408742278d1e))) (q (q (w 0x24e413a85a88473 0x49c16d423b925e 0x6440d087d5011a 0x130c07687070fea) (w 0x152c00885550a26 0x48409780850aa2 0x33543f9424b80d2 0x4843fa8c910496)) (q (w 0xedc04285550a26 0x92c09088088497 0x11fa125c0850a86 0x3b626180ed0916) (w 0x1a2125c2c90495 0x5e2125c24b0ac6 0x16a413b82b71622 0x1b5c3c0877706d6)))) (q (q (q (w 0x4343e387c10f8a 0x191c40585f50b32 0x1fcc00b82f309de 0x11ac09780ed01b2) (w 0x15543fa880d07de 0x92c0908803070a 0x2142a8854b0022 0x2a5a076c5c900d2)) (q (w 0x65c41d427585d6 0xf3a13ec06f103a 0x1fcc2698455042a 0x65c24983850faa) (w 0x4843fa88030342 0x155403480ed0022 0x92c04285510a96 0x158c16480690ac6))) (q (q (w 0x2142a182ab00d2 0x15e2042c0690ac6 0x4842bc40ed8a4a 0x92e0968842842b) (w 0x214214ec12d1081 0x7f411442a1825a 0xaae0e8835683fb 0x852160c5db0b61)) (q (w 0xb146b14215862a 0xbb6162880285b7 0xc218ec5cb1005 0xb140b1432b8b86) (w 0x58e16d864309ce 0x36424682030801 0x15e02b849f017e 0x150c2c6846f189d)))))) (q (q (q (q (q (w 0x48462942db8d16 0xa14114433382c6 0x202c18a894e866b 0xbac32082c50fea) (w 0x126c16d4339825a 0xd6619c886705b7 0x52408f80f1021d 0xd640e9811500c6)) (q (w 0x3c626c83330936 0x20ca08ac64305f1 0x314c16d84f50672 0x3c40b184d9022a) (w 0x21c08740f18242 0x17c0eb89770082 0x2ec04680108083 0x17c0eb84390082))) (q (q (w 0x48407885aa8083 0x228c27388a681e3 0x172c39d824e822b 0x58e3048724823f) (w 0x202a127c6430229 0x139c42142f984c6 0xc2c12f43338a4a 0x134c14d8237004e)) (q (w 0xce6389824a84bf 0x7ac5af82e5007d 0x23ac5ec85c30bea 0x24e43c68a8f0c82) (w 0x139c5b487cd0f9e 0x120411786090cb6 0xfc0968332807f 0xcce5fb854c807f)))) (q (q (q (w 0x7ac5af82e50522 0x190448087b50b86 0x24e43c6879b151e 0x2da43e687cf0fa2) (w 0x196c30488bf1206 0x1e34107835286b3 0x1f3c00083791312 0xaec33d81f70f9a)) (q (w 0x1b8c15182e5062e 0x28e429a89b30dba 0x627884df0cb6 0x1f22107c53305fd) (w 0x196c4d98001062e 0x627884df0a6a 0x30c10781ff0a69 0x17d445f89030902))) (q (q (w 0x16642e1865b04f6 0x2b145f484f2841f 0x24e43ca87d10aba 0x14cc0ff89db0f1e) (w 0x4b41cb88470d4a 0x83c46d849f091e 0x16642e185f504f6 0xd6428986411202)) (q (w 0x137c32d88bf1206 0x190c01f88e909e2 0x83e27388f2807f 0x3261cd83a10191) (w 0xa8e28985090ae1 0x181c09e8ba50c51 0x1cd2151c2a30d0e 0x32415b83c50c1e))))) (q (q (q (q (w 0x235c6b082a3056a 0x112445b8481045e 0x6742e185f50fca 0x210c47584eb09ba) (w 0xc9c6f684e7041e 0x19042da8173025a 0x93c321820f0d1a 0x32601f80f11aee)) (q (w 0x5cc3f486ab0c99 0x190448083770b8e 0x13d44148de911b6 0xec32188e901b6) (w 0xfc06488a71012 0x941c1403f81e2 0x6742248ce68193 0x5cc42787ef0a4a))) (q (q (w 0x20c407888af025a 0x2044349865b09de 0x83e33b803f120e 0x2bdc043806b00f1) (w 0x2d946d5424f837e 0x33f2151c8e30fde 0x38c14a42b78926 0x238c20d84170b42)) (q (w 0x5ec092824f0a72 0x191c46789130902 0x21c182868881c7 0x4f2092c1d50536) (w 0x1e5c368892f0aee 0x2d9c314417b8f42 0xad458e4305864e 0x1b4449c8633027a)))) (q (q (q (w 0xc143d0879702f6 0x191c48785f516ca 0x16841938125076e 0x11ea092c6471022) (w 0x38c3f781b116ce 0x246c2aa832d049e 0xadc47185a10886 0x144c09240e38c8e)) (q (w 0x67415b88e30886 0xa8a092c811109e 0x1bd420c828d014e 0x99c42986c51366) (w 0x24e43cd8ac5186a 0x15c43b88775125e 0x213c0ce812508f6 0x244c07888af01c6))) (q (q (w 0x13742758811119e 0x243c2fa820f1236 0xadc47185a10886 0x23c427788310c8e) (w 0x136401f890709ce 0x32c4541403f81b2 0x163c0068d31014f 0x84a071c1d90922)) (q (w 0x502092c5db00d6 0xe3c04985b10382 0x163c093810f0bb6 0x238c24c8d83025e) (w 0x1ac30481de8283 0x80c06c406b810e 0x20c20bdc38707ae 0x15fc47841df8c5a))))))) (q (q (q (q (q (q (w 0x2c743dd89db09ea 0x20c417981df121e 0x1ed2107c03f0cb6 0x77c487820f0a26) (w 0x77e48d883105e6 0x2a3c5b484e30001 0x1b3c49c89470f36 0x196c09e86cd0d96)) (q (w 0x47a000c60901b6 0x66400085330736 0x233c48987ef16ca 0xd8a000c5cb076e) (w 0x49402084510b12 0x2020c00b03b2 0x5ca000c7ef088e 0x1204000829b0082))) (q (q (w 0x166c07888af0abe 0xde40284001876e 0x60008be68083 0x213c26c80e311e2) (w 0x50407888af025a 0x22bc0ec891b09b2 0x1ac5f3405181e2 0x1cd43cb8b4b0fde)) (q (w 0x7642d083770186 0x17d426c80e311e2 0x1ae07888af121e 0x18242e186b71771) (w 0x163c3df843115ae 0x238c24c866910ea 0x14448785f500d6 0x22bc0ec891b09b2)))) (q (q (q (w 0x4427405181e2 0x632388f10a8a 0x12646c1845302f5 0xa0448d800111c6) (w 0x24bc56a400180a2 0x1ed455e82b30f9a 0x144c000890f0bea 0x246c32d81df00a2)) (q (w 0x22ba000c03f1022 0x401f80f115b6 0x337c053858c8003 0xbf441240518936) (w 0x208a035c8f311d6 0x20ac5b487cd0186 0x1ae03584f51066 0x29e58281c101b9))) (q (q (w 0x1ac08fc1d9031a 0x19046f480510a26 0x416d86910c86 0x1572028c4d9007e) (w 0x343c3c58bf70e1a 0x17d4061887d086a 0x19044548a270b32 0x227445588a11712)) (q (w 0xb6c458865b0c12 0x190c45184f109be 0x6f4454406b89b2 0x190c451806b0c82) (w 0x1ae26c82db1162 0x2d7c54e8ac50665 0x22a42e185f503d6 0x24e43c68a8f0c82))))) (q (q (q (q (w 0x144c5b487cd0f9e 0x22ac304865b00d6 0xb6c07880511162 0x48426c803f0002) (w 0xc9c5ad842c8003 0x28ac0c38030807f 0x12044f687c50eee 0x69c46789130002)) (q (w 0x19fc1d889b28063 0x17f44ed879b197e 0x1dd4319865d0cbe 0x335c5078a250ede) (w 0x244c47184431456 0x53c0bc4051919e 0x5ac1b5827707de 0x1b5c3c0877703d2))) (q (q (w 0x1f1c3e087c50d12 0x17d40fd810d0c32 0x1d14487884f0586 0x1441db8647025a) (w 0x246c06c8327002e 0x4478832b0062 0xbcc06981a71226 0x20c2668cbc8063)) (q (w 0x1124126801f02d6 0x31dc35786d7087e 0xc42c5825b0ba2 0x233c489800105e6) (w 0x20c40698907034e 0x2e8418640319022 0x196c2928c5680d7 0x2d9415a813c81e3)))) (q (q (q (w 0xb843bd82530da2 0xcac47180511456 0x674078891b064e 0x496000812d109e) (w 0x124c3a2815d020d 0x3c448d80d9024a 0x4b4427819d0002 0x11942318ce4824b)) (q (w 0x28041298473052a 0x1dc43b982e11312 0x172c51589c900a2 0x50648988e30886) (w 0x1194546898310c1 0x4f4239804f0c6a 0x1dc436889891272 0x112429b89c90ef6))) (q (q (w 0x246c06d80610fde 0x4427819d01e2 0x360c160404f876e 0x2a34336890f0be6) (w 0xe243b886351272 0x144c0f48ab1189a 0xc9c00b8141009e 0x36c078891b01b2)) (q (w 0x674000812511e2 0x281a027c12d109e 0xc2030c8690566 0x5dc4838811009e) (w 0x2c4c55e40319022 0x4b442781931b5a 0x1f1c3dd86d7128e 0x448d865b0ce2)))))) (q (q (q (q (q (w 0x13e179881101a6 0x20c402789650491 0x26c2027c0310922 0x1d4c2dc8cbf0742) (w 0x1f0430480f193b6 0xd42e586390f76 0x244c000891b15ce 0x20c40698adb05e6)) (q (w 0x204402788f10062 0xbc071404f91c6 0x5143dd89470a06 0xc40008647121e) (w 0x150c113402f809e 0xc4248802f1236 0x35c020402f809e 0x18e405b404186f2))) (q (q (w 0x262449c84730cda 0x162c32d86cd0d96 0xf42dc40b78da2 0x18e42328373027a) (w 0x2af4239847902fe 0x276c4a387530cf6 0xf630487bb0f82 0x1fbc5b281990279)) (q (w 0x22c11040d781b6 0x38e14d825301ba 0x19b417085f301ae 0x172c05b803d0ce2) (w 0x4c487812d109e 0x13c000891b0cb6 0xbc47880db11c6 0x13c0ba8811115e)))) (q (q (q (w 0x11ca017c031115e 0x1f3c4c4878d06d2 0x1812027cb690f9a 0x360c04985b1040e) (w 0x4961c785db01af 0x21d40978127021e 0x2b6c01841418932 0x5de2ed8bb082bb)) (q (w 0x1220bfc2030701 0x2b542e1837b03e2 0x244c48785f5012a 0x5fc5f34095919e) (w 0x5ac138814d012a 0x1b5c4ed89470f02 0x64c3e387bb0f82 0x20c408482f3006a))) (q (q (w 0x3447880db0002 0x213c0ae891b1022 0xaba04ac031025a 0x1eec2e18599046a) (w 0x196c000890f028a 0xa042bd817a831b 0x8f40c68d830282 0x57448d809503b2)) (q (w 0x23c406d8499115e 0x2044018802f001a 0x7f2006c1210b56 0xc7c1ad402f9b06) (w 0x148c04b83508063 0x372c4d940958886 0x25e4c489390312 0x18bc0f7820d0195))))) (q (q (q (q (w 0x18243598b5f1722 0x1d544ed8a690f36 0x110c1bb89e90e9e 0x182429283d28197) (w 0x5064058849033a 0x28dc0df81c10061 0x50626581408063 0x576292819d07a5)) (q (w 0xce20bdc2f305a1 0x201446b84430cb6 0x2f145ff8096831b 0x276c4a3879b034a) (w 0x1dbc3ba85210a2e 0x28ac1e98cc10ee2 0x25e2e586090886 0x1b7c0fb8a450d5d))) (q (q (w 0x321c14d8c2d0bfa 0x1f5c065830105ba 0x69c0d8882d102a 0x10404b819114de) (w 0x110c2e5860902ba 0x7bc3a98db6834b 0x1abc2f987c10bb2 0xbcc64389ed1016)) (q (w 0x172c0d287f30196 0x34000844318d2 0x7c4ec8cf68197 0x104c28b843f0ea6) (w 0x5ec3e086af0ba2 0x27b40d382f318aa 0x208c30481870cb6 0x32c40188b311be)))) (q (q (q (w 0x6341fc80010902 0x1f62065c00d092a 0x4b441d814101c6 0x1b7c0fb86af05c2) (w 0x179c2f985fd185a 0x195c18082dd190e 0x25c0ae80410362 0x110c06d86090b96)) (q (w 0x10407683008083 0x12540c6844318d2 0x18240ae829c8083 0x634020880301b6) (w 0x3400080cb092a 0x32e320880a8083 0x31a4162880d04c6 0x3402082ed0886))) (q (q (w 0x1f0431c80f08083 0xbcc01a8aed0f76 0x3b62e5860901b6 0x27c44a383191b59) (w 0x13c52e852b0e9e 0xe840298a6a81e3 0x13c29980f080a7 0xf40c4867100a6)) (q (w 0x196c32b812d108e 0x36c48188bf016e 0xbfa027c5cb190e 0x196c32b8671007a) (w 0xf62e580db016e 0x211c0cc80e30fd1 0x321c2f9804f025a 0x229c32b89010b96)))))))) (q (q (q (q (q (q (w 0x240c0768829058a 0x2ab2027c03d05c2 0x1e3423c84730772 0x36b43e687cf1312) (w 0x111c3f482530616 0x20a401e82e1009e 0x172c16288a701da 0x236c47480db0c12)) (q (w 0x402088091206 0xf6006849b092a 0xe92020c1a704b5 0x18e4231846500a6) (w 0x1dbc4c489db08e6 0x245c51589c90ee2 0x13e22185cb01b6 0x23cc027819d0541))) (q (q (w 0xf4409890911ca 0x3424d84950002 0x210c4c088a2807b 0x18205bc19d0366) (w 0x190442188eb033a 0x1c3c17d4061825a 0x254a071c68d0c82 0x118c2d8867f0be6)) (q (w 0x11cc1b883730c6a 0x2544d840f188f2 0x5cc4c480530fd6 0x20ac3b8876f1092) (w 0x172c0208a2b025a 0x1a9c240822f0886 0x36204ac68d0c82 0x62417880f10bb6)))) (q (q (q (w 0x1dc44c4893904fe 0x1c3c515898d1152 0x404a889d1712 0x2561628443001a) (w 0x69c0d880e31795 0x1841628095033a 0x40068495007a 0x281c15c8868812b)) (q (w 0x186a071c0db1b6a 0x210c61888a313ea 0x36c071819d0366 0x125400080951b26) (w 0x25601e8677001a 0x35ac006870f0195 0x2560068481012a 0x1f40f7805f0071))) (q (q (w 0x1744357837114da 0x208c17986730082 0x200c46b80db0212 0x139452f400b8016) (w 0x2c0b98a6d144a 0xb14450832701b2 0x2e2cc85c31006 0x2c0ce89811081)) (q (w 0x1a3432088dd0e02 0x200c005c2c51142 0x3424a8001012a 0x26fc1b5403d807a) (w 0x974020c37708f2 0xf446d88e90d3e 0x3424d84950002 0x190c0c688f2807b))))) (q (q (q (q (w 0x36c04b804e812b 0x4b43258848809f 0x110c688804f033a 0xf43208001012a) (w 0xbe4409404f801a 0x190402782bd101a 0x1904006404f801a 0xf9c0ce8052812b)) (q (w 0x118c2328849197e 0x2d7423989e90c72 0x276c3b8898900c2 0x1dd43cd8d230ede) (w 0x38a029c4430ad2 0x144c02980db016e 0x260432c8c7f0b82 0x34000868d0c86))) (q (q (w 0x13e04a804f007a 0x24e43cd8c6100d5 0x1dd417282f1125e 0x110c51588690ee2) (w 0x228a029c5f50b32 0x13c32182c50286 0x13e01e800d012a 0x25405c86431009)) (q (w 0x13e01e800d009e 0x120447281870f59 0x3446f88b30002 0x190c0054061809e) (w 0x34401800100c2 0x1c34643400b809e 0x1824027c5f5028a 0x172c45488b100c3)))) (q (q (q (w 0x190c006406b858a 0x23a4009825c812b 0x36c02040139212 0x2de4798911012f) (w 0x13c47580ed1055 0x2dc304822f023e 0x120434886410b96 0x13c320806a809f)) (q (w 0x18406540138026 0x40098813063a 0x4e04a800d0016 0x23a4480869f0081) (w 0x228c04b88a88083 0x104345879c809f 0x404a80130c82 0x4e005803d001a))) (q (q (w 0x34009818511b5 0x23aa005c1210016 0x22dc47688f3030e 0xf649c81fe8027) (w 0x5142fa827b107a 0x5042e1859900ea 0x1204117865b025a 0xb0c1a780268083)) (q (w 0x26dc2de8203041a 0x144c2478127072e 0x21444ed819d187e 0x16642fa812d149e) (w 0x204c48880db0b86 0x19046f480130082 0x2fc24f83b70902 0x1a5c6f440138c86)))))) (q (q (q (w 0x9ec01e8846804f 0x170c2cc81450bea 0x2424480865b025a 0x8bc01380130c82) (w 0x1a446f440138902 0x24e40ff8bca804f 0x16640a285f504f6 0x196c32088a90b86)) (q (w 0x4c01388b11156 0x34009800a804f 0xedc01940138002 0x9c009803d858a) (w 0x4e005800d0002 0x112013c9f51bd1 0x16f4303820d04a2 0x293c10189db0652))) (q (q (w 0x43c2e185990bea 0x49c45480db072e 0x1904013848f025e 0x19dc3fe864300ae) (w 0x9e6f6849f017e 0x16a461a81ef0669 0xf5c3c0879b0862 0x2ce41b887c10f86)) (q (w 0x16642fa81830406 0x49c405810f0b86 0x2fc1628641025e 0x4c0008027093e) (w 0x6090800d0016 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14429388853),(2,66527433515093),(3,55531176370249),(7,702645114753835061),(8,14631420108),(10,4362502177),(12,1866192151478474986872263139205125),(16,16711688345),(17,1878056575655551028),(21,12953264180),(22,15237479030928221741094),(23,1031434827399012488),(24,1153027620096696477),(25,136904297742360),(26,1711437683093839901),(27,123155570753623),(29,1157562006384918624),(30,1121520015762792501),(31,140754603073729),(33,571997289548595238),(34,140203706269868),(35,123151745474625),(36,520010942184133841545237447630269106831404),(37,1148541612991168700),(39,564564738066537076306915794969),(40,614078710204216353192728297504),(41,257522057127387088167654301728),(42,32039855025575894636969988),(44,7464199112992829002551229451452432),(45,21763099804354644795244548),(46,636364051456599902217600827444),(47,9799082121),(49,10268852361),(50,1585320400316006417),(51,13490004103),(52,17114497145),(55,711654509541597217),(56,117658012811350),(57,105563317805080),(59,123159664394264),(60,544751954929949145337651363976),(61,13490135177),(66,17114521721),(71,8301998720050741059670),(72,1013420427748515892),(73,125907571703941),(76,1540300898193563679),(77,2211045117290069552543044051877937),(78,123709689569425),(79,1368199),(81,1076447732384792719),(82,515045321926098099812703469702),(83,1153027620298031261),(85,864776893919100953),(86,15385156571807825543213),(87,69827109306455),(88,7464518537189818444488371958915152),(89,62871263779331831118266504),(90,1026875694917255192),(94,117655865049153),(95,16712016073),(96,99135754459968184181366789),(97,1878056575655551029),(100,11953940565911115702309),(102,15237379929192672763923),(103,69825766850608),(106,4464580486932228972569),(107,8449527630597031493765),(108,1761412),(110,12953575596),(114,554663635899333946507105730693),(115,3579082729299831414801),(117,86321663098932),(119,10671390806),(121,196819360079951),(123,208920095055925),(125,7564070381167729320071),(126,15369576601),(128,69825498636373),(129,140202833830081),(130,7564011834922329391252),(131,8043753310768690602117),(133,1116980129031028856),(134,1711427238538682397),(135,9798992004),(138,1008922877649199168),(141,14021110830164813267021),(143,140752589430941),(146,125907773235333),(149,61146637999042849184770863867315413001),(152,963857191877648518),(154,123708548292761),(155,436896998315253785),(156,67102393593621030745907342),(162,208915732930652),(163,9445881507353623863456),(165,572010484829167636),(168,127554490237064),(170,77077433729156699324424345),(173,4685864852974482235423),(174,314470019017608720323377831956),(175,12953559092),(176,8458027279446873034047286380167197),(177,4686022493257373188158),(178,963876433397809238),(180,9445881489758954430617),(183,1585320400987086865),(184,3984951635166513242185),(185,140750441652369),(186,140202833617053),(187,8560320682277972541573),(188,262470492258846274375459053572),(189,4501442447133007650841),(190,12819202207),(191,125907571474565),(192,1013398437112578076),(193,454914144463233077),(194,136904298790984),(196,208913383776309),(197,13577299093589848498223),(199,4685909891720541544473),(205,547233879785268492816664821893),(207,67102504229048926839382158),(212,99143871189497899886624817),(213,1585320401322614801),(215,549703715124060716878649311377),(218,1013427027636887685),(219,1253508),(224,12953460909),(225,963875881494429749),(227,487304788461404582746846463480691670884356),(229,1585320400517308441),(240,11879686289),(241,1711434934314770461),(243,13134550210374361587757),(245,572024229664112710),(246,8265136758200628117638),(250,1315079681447600132),(251,1315106069726666756),(252,11611185285),(253,1433767),(255,1030004500065183311855314370591),(256,572023680109568073),(257,13490004101),(258,972894628239057032),(260,7464194160627803145372291305963564),(261,1026915284114505781),(264,105559827841088),(265,62871263801851479327907976),(266,968343743235612696),(267,454914145604223049),(268,70126110045674205233578037),(269,1612345847780466735),(270,1121512865716142144),(271,208914457780309),(273,1044945627421900945),(274,1720444884026368059),(276,127555161325704),(279,876630),(280,108209708036477792544997382),(281,32038895686787773401235486),(282,55528894390292),(283,8560194579841957470353),(284,959350843269857414),(285,126035018186825017733169205),(287,7969898772232433369169),(288,12483674284),(290,77077322994643010936012920),(293,118211727753246),(295,66498779261062154672021637),(297,869299194304897169),(298,106115556941876),(299,187473511284796),(300,1013427027905290373),(302,136904230862944),(303,574464933872002439985723383902),(306,12987079838376688607257),(311,9371846795138343559196),(312,386601978054487695099226113023435073650719),(313,14020011938111033974837),(314,105563585749045),(316,1148524018523152436),(317,4501473983878291431469),(318,864778000343506977),(319,1878054376632188948),(321,1153027618150424628),(327,12953460911),(328,7464184253782647624913540830593068),(330,812163626551371781150496833561),(331,123709353894041),(333,12953460881),(335,9408960995957830303774),(339,31435650392705807600181280),(340,83571742326808),(341,7121298999746992775321),(343,1022603762376655272967083409458),(344,69825297309769),(350,548888),(351,103365100077108),(359,12618689956786088116318),(362,567608602404690195552485847705464129044524),(364,7895909108658213396501),(379,70125667494975766395035784),(384,572010485298987088),(387,454910296508080145),(388,105563787100184),(391,14905541226988472623148),(393,9187505487084370067540),(397,136903425425432),(400,140200686117036),(401,105013561991192),(405,136353737015401),(407,105563317805109),(408,17114325164),(413,1603340847750225941),(416,123159664861280),(417,136902083379264),(421,123709689569481),(426,812186592784456873911763148870),(430,6973283637760729841684),(432,1153027618217386085),(437,23891583044),(438,118210385879105),(439,123709756268701),(442,572010485164728352),(447,11953868503918762827785),(458,6936714435726596800540),(463,1612358493708001318),(468,118210385412120),(469,436899197473046560),(470,70125667467950870095790215),(472,111234383827305894398001199),(474,117661570228358),(478,7896075724802465906773),(481,6653432566578965862610439078215684),(488,70126147069782688925884552),(489,314470019017617731374547206164),(492,15053020595190753755202),(494,1117010369560412188),(495,1860043827218931791),(496,7932964712649061032000),(497,188024743452742),(498,13134550210374361849933),(501,4501491989479634149405),(502,66526762426441),(504,119697676144772602535624764),(510,15053034108739421585474),(511,12953419942),(513,7139938077158813469088756909391945),(514,1720444883153936415),(518,1612355194434920486),(526,140200484135007),(527,77077286141691661699842238),(528,4464580490782197645332),(529,111234309981779505667915821),(530,14429503620),(531,122609909424262),(535,14647043593583743614985),(537,479135186863207427197262271050928605102111),(544,123625283020400502434316292),(550,1026937271394009175),(557,1697926885487018031),(558,4686017988558032748573),(564,1148554807130701919),(570,1612358492164382793),(574,3394592769464752218180),(577,812177525656234231016815181863),(587,7748194933777994114737284500135966),(595,572010485298667549),(605,963886878691368984),(609,121510330744989),(615,126035018123768025208995866),(617,13490069641),(621,3579078225700204052500),(630,1585320400316006429),(633,7464194160627803167890289442816044),(636,2150173130585465956269840052797468),(640,1116976828281167945),(646,123160135065756),(648,12986944724889504325663),(652,1144030862041358423),(660,1144031967324389497),(667,1585320401322582033),(678,3911029531088892821543),(679,115465624213978092088868911),(684,4686017987458252840991),(686,63140804521182237807349739803839471662),(689,1744948),(690,314468810017930061362114166815),(691,454910296507981853),(705,1585320401322631185),(706,32945590051500394952376348),(713,8523653180),(720,1117018059967373385),(722,126038486647613025459937340),(723,454910296507785241),(729,1603340847750488137),(730,116558702321757),(735,1612345845901418543),(744,3136216726102398369804),(749,15369281669),(753,14056855885013754445856),(754,267426484283635819374929559620),(760,881516070503235683983752314957),(767,139654687866980),(769,12544222867120810532889),(775,1878058225996628004),(776,1876020),(778,103915527053364),(780,16040706222),(781,9445881505703013900445),(787,963836296726847541),(799,1878068121400131634),(802,1711433833125412893),(810,11074052148),(817,1720444882952626235),(828,231458271494245),(831,4095582550115855319084),(834,10268844169),(842,117658012532766),(845,495455339417206832),(846,123155973701728),(847,8264825944947502260245),(852,972865490711117969),(854,103364361756724),(855,3394583748519789887508),(856,122115527793020603333984300),(858,3547445),(861,115465993148859566548385839),(862,3350797),(863,887264658103738421),(866,1751958533056086060),(868,12101532537847171063878),(872,3547417),(873,3350811),(875,3547421),(876,3350817),(878,3252517),(880,3350821),(881,3252519),(883,8120885333),(884,14352044320389790793794),(886,2039860),(888,29319919527918515348176916),(889,14942340130748496445506),(896,125357748232264),(898,106391228194838840603238431),(901,564546601781296744871795875864),(903,55531847458889),(904,940942028092212392394926358557),(911,3252549),(913,4686022485559650959430),(915,436900847009005628),(923,1026926276277772352),(924,495455339417042980),(926,32519615815150316170870776291770212797987693215790),(928,14610298737421724516418),(932,126035977399500802584387636),(933,4501491989479633952793),(936,1878051627853185044),(937,3449173),(945,2150183033198864486649485104529412),(947,963850593599782998),(948,13909417055807135875151),(949,208922041221180),(955,3514721),(959,59243416400319521383055493),(960,3449189),(961,3481957),(962,1657380193109024785),(963,963854438668697652),(964,11611185204),(966,3449191),(967,3481959),(972,10810269459887294103618),(973,3481969),(975,7674638256168252801037),(979,4021795574920931483652),(986,69825767129148),(997,1556519),(1023,4501473983878291660877),(1024,136349710581880),(1031,70125667494969168989585542),(1036,1657384043479957551),(1050,66527232278596),(1062,4685909895566684586013),(1065,14021128834667986165805),(1068,188024743510103),(1069,1117003217701371920),(1076,3726679202635618680864),(1079,3579091739247999860809),(1080,13208364209916231737417),(1089,136350113235064),(1110,1657434621216620641),(1114,122407650373614628820762655),(1120,1026937271394050132),(1123,9408956492908697215096),(1126,5030582332148317028609694952005752),(1136,12544240880419607224340),(1154,109961431023646),(1158,208914457567291),(1162,124830999570429164743548966),(1167,1540284404713799759),(1171,188022797295701),(1173,436896997509947417),(1175,3416421),(1178,3383639),(1179,69824827531295),(1180,3416445),(1181,3121505),(1182,4501491996077509541968),(1183,4501491996077509541920),(1184,4501460470880117825568),(1185,9150287705672744869909),(1186,1531274456680013844),(1187,3383679),(1191,69825766867004),(1192,9150233644883486449689),(1195,977365239832674376),(1196,977347095474798616),(1198,140202833617055),(1203,9150310206077084893214),(1205,30528771438947013885296672),(1208,4464580493531110694929),(1209,188022595969055),(1210,1585320400316342304),(1213,1855536379099480096),(1215,1612349146516873289),(1219,140754603065516),(1220,3416405),(1225,29319661241973535297241117),(1229,1697924137110798413),(1231,30528771438947013885165585),(1233,38386604799000266108305439),(1234,549499634457215014),(1235,3579091736499086163988),(1241,262470492037476332793191841836),(1247,2924885),(1248,1585336894332592145),(1250,1026904286045216792),(1251,69825767112784),(1252,29319845709414273399390228),(1253,3514709),(1255,69824827432991),(1257,725165861937872960),(1258,1612358492365709385),(1261,3383655),(1263,69825766866992),(1264,7969952794534623781000),(1266,85837312131222542831747084),(1269,208913988026428),(1270,1711437683899146269),(1272,4021795574920528740398),(1274,9482747966750613733440),(1275,7969714102104837128325),(1280,3449161),(1281,257520848017045989606123896840),(1282,257520848090832965900962103304),(1284,900825483422638105),(1285,1008927826593300624),(1287,4501442453731889610784),(1288,11990861078954968186946),(1294,462801633311871894194208710472142482882564),(1297,208915732856892),(1298,3984933619668022165536),(1300,4685959436814605000736),(1302,12544200349122673680409),(1304,68010268698602296885616785),(1306,3514697),(1307,1153027619291390109),(1313,1711418441103614012),(1315,59485062424637216827121102032084615212),(1316,12101532540045925859396),(1318,4501491993328126410772),(1319,1855542426279256084),(1323,12986944727638753157151),(1330,1148538315798208669),(1331,12986944727639021772873),(1332,3481929),(1335,864776896871931929),(1336,27808430166941764950327304),(1339,36573843403010710727557149),(1340,140754603065537),(1342,414379000178745364),(1343,53332153065504),(1347,62870046267194771252543621),(1349,4501442454829589061661),(1350,208915397386332),(1351,208915396993069),(1352,27717001278),(1357,136352864600169),(1358,572016533284044848),(1362,267426484283608800526548107284),(1365,549486988999696413),(1367,1860047126223577158),(1368,1585320401457291296),(1369,1531271707766267924),(1370,1531271707766267929),(1371,4464580493531580465181),(1374,210015244730462),(1375,1531270608053313556),(1376,2150128559605231334346751075393563),(1378,208914457518133),(1379,391859901724598292),(1381,66497856833787026402869393),(1385,1144039658134380649),(1386,195720318328868),(1391,106115557081245),(1396,197368176328774),(1397,27717001310),(1404,4706083593994918255748191616147592),(1405,4058770142157039075366),(1408,69825766752294),(1411,70125999545371894375547016),(1419,572023680512360542),(1422,208915397386300),(1426,544992735691169852),(1428,1116978477548675157),(1435,1153027620096704657),(1436,1711427238203236405),(1437,210562785665109),(1438,17114341542),(1439,572023680109625406),(1443,1148554809076883615),(1444,140202632011887),(1446,15089778950056423038980),(1457,208913383661597),(1458,9150485859658302169097),(1460,25636626526),(1463,1612344197774909478),(1464,210562785665106),(1466,855739460846542921),(1467,4685864854623078293529),(1470,1022615853110874662035910221894),(1471,77379554490089514330611913),(1473,140754602934335),(1478,15385071003414905454628),(1483,15053020599039849799746),(1487,66527232172105),(1488,208914457829467),(1492,4685909895569302077472),(1493,136353871233054),(1494,106115690905630),(1498,4464580493530171154449),(1499,1144031963700273247),(1501,4685909894469454888992),(1503,62871559003799854209179781),(1508,5756068777312087449624),(1510,136349710483486),(1511,869283249304879120),(1515,208915732930620),(1520,25502244956),(1523,136353871331448),(1526,9150274177280133292119),(1531,1612345847981678639),(1536,1603340847951945796),(1540,210015244476503),(1544,9408956494009484279928),(1555,8117414157133615939717),(1557,4685909894467642720287),(1562,1657381844255637552),(1564,3579091736498079801373),(1565,3984965147614998175761),(1567,32644576221334235582300180),(1568,8117540287059971965060),(1569,107598382910851810973065293),(1573,574473094970082794893887996036),(1576,12544200348022960726041),(1586,1657381842846081063),(1589,7674638256168252850309),(1595,3579091735397427052573),(1598,1711434935858372661),(1600,1585320401457348681),(1601,4501491996077509025817),(1604,103915594154037),(1607,900825486711398464),(1608,900803496478842904),(1611,436900846740512800),(1612,1148554809076883646),(1614,23690420325),(1618,208919893680220),(1619,229254953140284),(1621,188022327492681),(1622,1860047126223577095),(1623,1860056472072413254),(1625,267426484283608800525608779796),(1626,140754602934465),(1627,140202833854657),(1631,196819158687817),(1633,1860056472072413257),(1635,4538335942979625869344),(1636,3579091739247999680544),(1637,65289853509024612403519621),(1638,3080313),(1643,436891499952046112),(1646,7379562390437774417984),(1648,15301812291),(1655,874017103422742146188581216265),(1663,17281951861533844799669552662561685529),(1664,1787984030600568836),(1667,702640713217089569),(1670,13578406989544683249709),(1671,33249445004552116728627268),(1672,125349694873667),(1673,1585320401456799761),(1675,136904298799297),(1677,25233924197),(1680,13577299091388744867857),(1682,12986944727638752878617),(1685,17114800321),(1689,9445746363622755115089),(1697,114860054476998459374772294),(1698,4685968444013859741728),(1711,210015244525655),(1714,31435650392701960785756168),(1716,1720444884026662999),(1722,954846690396577816),(1727,1531277205459083284),(1729,15638241481),(1732,96768164659336),(1735,1477228511902638148),(1737,954848886466486293),(1743,69825498636361),(1745,990909029500002437),(1747,116558500888606),(1750,25636626494),(1752,554002682785316910),(1757,85772174868508),(1760,1148554810150625470),(1770,1612420069446189154),(1777,208913988026451)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720983 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x238c47e8d9f1235 0x273c4b3400b8002 0x246c00088e311fa 0x7dc06480c0801b) (w 0x18f457484748027 0x1c7c00982bb0c76 0x1d0406982f30dba 0x1ccc54786c909f2)) (q (w 0x131429687bb0dfa 0x172c1ce82b11986 0x238c47e8913119e 0x166c48d865b0002) (w 0x5640d7402788d6 0x2ad42c78831013a 0xc9447884bd0536 0x1d3c4278027052a))) (q (q (w 0x330c28985310e66 0x23f42e5839d0562 0x204400088e309b2 0x9e48d800b120e) (w 0x2c7456286bb0e79 0x1eec3be87950fa2 0x330c262852d0f1e 0x196c15889d50b32)) (q (w 0x9c48785a10bea 0x244c467800b001a 0x238c45788fd1236 0x32b4118400d8002) (w 0x1b8c2ae87bb13b6 0x9a454840278e82 0xa242798afb0f2a 0x196c013822d0456)))) (q (q (q (w 0x10626f84f10c12 0x9044418157184d 0xc9456f83570382 0xa3c049888280af) (w 0x186298884f00ae 0x1ae1d1852d0e45 0x1d61fb83f31a1d 0x196c1d1852d03d5)) (q (w 0x18459d8b688127 0x13d4483883103b2 0x23f432388f1031e 0x2fda04ac4d90002) (w 0x9c54e87cf0f1a 0x182432d851d1ad2 0x24c2cc85c30bea 0x13e41798592812f))) (q (q (w 0x23f40498913119e 0x170c2cc80750002 0x153a04ec6090bea 0x18fc013878b0f9a) (w 0x27406d8461046a 0x196c48988cf012e 0x447e80931022 0x17d42e1859900ea)) (q (w 0x18fa013c91b0c12 0x30243da87cd055a 0x16640138527098e 0x447e8095121e) (w 0x22bc408891b0cb6 0x3640882c5001a 0x1eea013ca2d11e1 0x172c32d8671195e))))) (q (q (q (q (w 0x447e88e3073a 0x213c130805680eb 0x241c28182b10a62 0x10f40b140959b3e) (w 0x196c4d9823313e2 0x404a88fc812f 0x251c2df8dac812b 0x36c4a2874f13b6)) (q (w 0x20c404b809511e2 0x1d417982e505e2 0x149c296853112ce 0xac42e58d9f073a) (w 0x23f448988cf11c6 0x1d645788110002 0x2b543ff802502f1 0x17d42cc89c706d6))) (q (q (w 0x11ac323832b121e 0x9c1db865b1226 0x1d4c3c08b690a5a 0x23f43dd87c1128e) (w 0x49444140278002 0x251c5b480610a0a 0x241c42789670e9e 0x63c230893708e6)) (q (w 0x191c41888f101b6 0x514338890f05e6 0x22bc32d8811004e 0x447e800d00ea) (w 0x314447840279236 0x24e40a2890f0c8e 0x119c60487cd1312 0x447e8811004e)))) (q (q (q (w 0x2044162891b001a 0x13bc0d38050801b 0x220a013c8e30b96 0x1865b28051849e) (w 0xf143998b49155d 0x172c1ce84d900c2 0x213c28988e30886 0x107c63540618a3e)) (q (w 0x41c1ed80a1033e 0x29940df83271106 0x6c40308a0280eb 0xe7403a87ef16ca) (w 0x144c47184430b96 0x23f4483851f109e 0xbcc01340618002 0x94c0468078804f))) (q (q (w 0x1d402f84d9118e 0x6c43b787ef1902 0x238c1678c97126a 0x48c47e8907064e) (w 0x204400084bf001a 0x17c495884e80bf 0x12fc013883100c2 0x204400088fd120e)) (q (w 0x22ba013c8e3001a 0x34013805f996e 0x1f2c5b74027915e 0x1d843c78647121e) (w 0x23f40138513059e 0x3419388e30002 0x139c53e4027915e 0x29f40ba8b2880c3)))))) (q (q (q (q (q (w 0x23c406d8061120e 0x447e88e3004e 0x9e457800d1022 0x72414d84d30f3d) (w 0x112436b87ef13ca 0x43451287c70862 0x18606982f3034e 0x24f203ac1751061)) (q (w 0x1e622481b1198e 0x2cf2046ccc7127d 0x22bc0df805703f6 0x3426c84ef1062) (w 0x4f41bf836a812b 0x1dec3b886d1125e 0x84c181820a812f 0x75414d8253177e))) (q (q (w 0x15c43f7885b0862 0x24bc19d409d9a26 0x1c7c04e8771012e 0x67428f8a7f0e82) (w 0x13bc4188095109e 0x244c46784dd09d6 0x22bc19383b711fa 0x191c48785f508d6)) (q (w 0x4408800d004e 0x3e0078130812b 0x51c12281cd03b2 0x25404bc9070d1e) (w 0x40068027115e 0x13d403a8906812b 0x22bc04a88f109ce 0x21c0594075801a)))) (q (q (q (w 0x1b6441844f00da 0x6c41ab82e11449 0x15c3f7828f0892 0x15e0df832700a2) (w 0x28943b882b31719 0x1fbc22481b10a6e 0x20c402b84c300da 0x22bc28f884f00c2)) (q (w 0x342fa832b00ea 0x20440138647121e 0x220a02bc00111fa 0x216c028829b0336) (w 0x69c0ce8831109e 0x17d403c808d0fde 0x447e8647121e 0x204403a8057115e))) (q (q (w 0x9c0008097004e 0x3402028c00d115e 0x1abc1f8801f0bea 0x69c4f2810d16c6) (w 0x1f143ac86d705e6 0x118406d84731396 0x94c652890e80af 0x15c41882371b06)) (q (w 0x233c48f85370fde 0x3419380271226 0x1dc43a78935115e 0x11cc4e587c51312) (w 0x118403a881101b6 0x447e805111e2 0x17e2a4805e80af 0x6402d808100a9))))) (q (q (q (q (w 0x121c09e816d074e 0x213c4b98193019a 0x233c41882f300be 0x1d6436b86d11226) (w 0x36c239874f126a 0x5d400088fd08c2 0x1444788057120e 0x22bc01383b700ea)) (q (w 0x25ea006c00d1022 0x3200cc3df086e 0xfaa006c811058a 0x3e4085402788c2) (w 0x3202028c1c50292 0x15627789ed1276 0x28dc018828f15bd 0x46cf88fc8063))) (q (q (w 0x2fb447e405791c6 0x284202dc00d0002 0x18c431783550c16 0x191c2ef821880bf) (w 0x18600682ab0606 0x1b61a68acb0641 0x1fbc03680e500c1 0x17c14280a902d2)) (q (w 0x13ac277883101ea 0xf142b4804d09b2 0x24d4534879b0ede 0xe7416781910ec2) (w 0x244c467832b192e 0x1c9c02b891b001a 0x23f447184430abe 0x19c2026c46b0002)))) (q (q (q (w 0x1dbc49c893510b2 0x139c02bcc810ee2 0x238c02d804d11e2 0x13600088fd115e) (w 0x13bc08684490bc5 0x7440ed88310fde 0x147c102800d0322 0x144487884f0bea)) (q (w 0x23f400684ad0c8e 0x46400640618002 0x243c653875c80db 0x213c28f80fd124e) (w 0x18447884e700da 0x447e804d00f6 0x142026c00d115e 0x2782028c8f112ae))) (q (q (w 0x29c1ad4061895a 0x233203cc69300eb 0x20c40e882e109b2 0x34457804d05e6) (w 0x1a2405181388103 0x24d400082ce810f 0x21c2898c810ede 0x70412081570102)) (q (w 0xcb41ab8253051e 0x74400588e305c2 0x22bc02682f31062 0x68464b4081801a) (w 0x147c19382530fde 0xb844578081109e 0xbcc418800b11c6 0x2e00088fd009a))))))) (q (q (q (q (q (q (w 0xbcc12080871061 0xd5c14d828f0382 0xcb400681c505c2 0x246c4278081915e) (w 0x23f4289851d0a3e 0xc2043c04d0002 0x22bc2af80958d26 0x25e02682f31062)) (q (w 0x1bc40ab80c70209 0x118427382410892 0x231c14781c10fde 0x204155825300a2) (w 0x2c1db82e100f6 0x714043800111fa 0x1341798831001a 0x1464578097065a))) (q (q (w 0x1a4c45781d100e9 0xbcc41882e10abe 0x1fba03ac00d009a 0x139c193825301ce) (w 0xb8403d806111e2 0x213c00088fd0016 0xbcc41881d100a2 0x1d400688af009a)) (q (w 0x13607482388017 0x8a401c83930bbd 0x1a1407c81f90112 0x147c167403983c2) (w 0x14443b7893511fa 0x1b442788e30886 0x14600088fd0016 0x4746d181ed1995)))) (q (q (q (w 0x1ddc2b784311002 0x794277810d0f8a 0x46402d80011062 0x1ec25682050322) (w 0x157c005833d0bea 0x144323890f001a 0x13642f18b3880db 0x1fbc40084491b46)) (q (w 0x6442fa806d039e 0x16c005807b040a 0x191c487800d095a 0x68c664405180a2) (w 0x2f34036c2eb09ce 0x3402d805111e2 0x2e00088fd0016 0x1692028c68f028d))) (q (q (w 0x1e143cb805b827e 0x1fbc54d8647121e 0x12a4471820503ba 0xa5c457883105d2) (w 0x2c483800d11e2 0x206089806280eb 0x81203ac00d00ea 0x1d40e980818102)) (q (w 0x2c48388f10952 0x14040064075801a 0x213a03ac07511c6 0x1fbc14581911346) (w 0x21e259820503ba 0x13642c38b83133d 0x200412c8da31822 0xba43f780871236))))) (q (q (q (q (w 0x243c457819103ba 0x191c14b8119040a 0x1ec259800111fa 0x241c03a81351062) (w 0x1eea043c00d0016 0x246c01a853115d6 0x447e808711e2 0x46442781351062)) (q (w 0x3403a800b120e 0xd407e8154806b 0x1d40058907001a 0x2c1c06b4035810e) (w 0x2266c1838f0bb6 0x1fc18880f31581 0x65448988cf133e 0x2942158a8680ff))) (q (q (w 0x1fbc22c83cf03ba 0x1f41fd837100fe 0x1d4c0b6816b08ee 0x1eec3e086d713b6) (w 0x243c2fa8b390f8e 0x654400811d0112 0xd44578119109e 0x118406f84f505e6)) (q (w 0x4d4418808711e2 0x23f403a84b300f6 0x3400589070002 0xbcc2778a0e8017) (w 0x209c02a88d8801b 0x11c453403591fe 0x213402b88e480ab 0xd413782f309de)))) (q (q (q (w 0x110c00640758002 0x147432d882711b2 0x1d201ac8ff006a 0x1f600080350a3a) (w 0x172c27780530bfd 0x9bc03e88d311ca 0x14e0058001006a 0x36c42fd809b054d)) (q (w 0x34512851b0cbe 0xba403a84ef0756 0x22c41ce84430b96 0x9bc03e891711ca) (w 0x201c0d3803480eb 0x18cc6774035904e 0x367c409407d9aca 0x9bc02981a71006))) (q (q (w 0x4f201ac001006a 0x4c15d82a5085e 0x1ba43a086e10e42 0x2a3c5eb84f707fa) (w 0x1bf439986710cde 0x34c66187bb0d96 0x149c32d839d0b96 0xbcc5bb82b10a5a)) (q (w 0x1a72009c903117e 0x4ec39083c3002e 0x19c45eb84f70dd2 0x4c66187bb0e66) (w 0x149c2968b77108e 0xe74179865b0a62 0x23d441485cb0562 0x236c48488bf1206)))))) (q (q (q (q (q (w 0x4e000803500ee 0x1d201accdd1161 0xaf41378035035a 0x4cc0108071006e) (w 0x4e00580010026 0xbcc27788690685 0x11a402b40358042 0x72c03e817a806f)) (q (w 0x172c1ce8443034e 0x19fc1d8405389de 0x276c3cd8cbf13e2 0x18cc32e865f0bfa) (w 0x289466b876f0eea 0xbcc2778573001a 0x201c22185cb034e 0x1d600080711176))) (q (q (w 0x1f62cc846919fd 0x110c3208d1100a5 0x1e6c63285ba80a7 0x146c4f8867f13b6) (w 0x17f42fd876f0eea 0x15cc02b86330cbe 0x13bc00683ab144a 0x172c02982bd05e6)) (q (w 0xda029c443073a 0x1ff417984ef064e 0x4c02981a7035a 0x17a01bc0750016) (w 0x17ec04d8a010f36 0x197c28d87730eea 0x30e42b98a250bda 0xba4277800d0756)))) (q (q (q (w 0x4cc15e80351326 0xdc2e5839d0886 0x9f2006c00b00ea 0xdc010800d0232) (w 0x1f4415400d8016 0x172c221881f0c82 0x441380ab064e 0x18644c340358016)) (q (w 0xd7c64485570532 0x20543eb8b371932 0x6740d8868d064e 0x2c01a819114de) (w 0xde28f8dba806b 0x1dd4016879b0255 0x6450285710ede 0x172c1ce84430756))) (q (q (w 0x1aa408b804c8033 0x640c88d0700de 0x15c2da84eb095e 0x8440e8275006e) (w 0x207c41680350fe6 0x2c000800d104e 0x2d1c504400d8026 0x3324289851f1082)) (q (w 0x23640058803034e 0x6627782f30002 0x1c02016c51f1209 0x1dc449c810d0c82) (w 0x22840d684ef0ada 0x64016800b0042 0x400688d91046 0x1a3465a400d8026))))) (q (q (q (q (w 0x23d402a85130033 0x3400580130002 0x9741938b74806b 0x23d401a8047114e) (w 0x2c009800111b6 0x93415d400d801a 0x54c00182a50106 0x13b45cb86d30d7a)) (q (w 0xbcc0d381cb0356 0xb5c266852509de 0x27940b58b691b5a 0x1ad436b89470eee) (w 0x27b43e387bb0f8a 0x69c47c88bb11fe 0x13bc1798071100e 0x6445240038002))) (q (q (w 0x189a009c00b0002 0x190c47340198002 0x4c2898c77006b 0x201c0d380030032) (w 0x2c000807105b2 0x203401088aa8007 0x22c401088128027 0x202c01088a8809b)) (q (w 0x156321831a80a7 0x129a02bc30904f9 0x27d432c406f8a3a 0x9345a6407592b2) (w 0x112421f8b97003e 0x264c26d85d10d5e 0x7e27782f301be 0xedc05f864300e9)))) (q (q (q (w 0x1f610e880480eb 0x23ca03ac01f00e9 0x234c48b801f0c86 0x1fe17984ef1776) (w 0x27d401fc03f14f1 0xd9c2dc40839146 0x7c31986210c3a 0x1f145f081e3021a)) (q (w 0x264c13f89cb0f16 0x34c27782f30c06 0x20e3218082810f 0x13bc5dd807f010e) (w 0x1d203fc2c505e6 0x1fc15e801300de 0x1f1407b40758016 0x37c6bf801f1396))) (q (q (w 0x1d419e82bd00aa 0xc006800b00fe 0xa4c30c8dc0803f 0x2f243fa835f0aae) (w 0x8434683271932 0x65c037804d00ae 0x7c0c881a7035a 0xa7a001c00b0006)) (q (w 0x269c09b88330a26 0x16d44128d9306ea 0x7e162881d0c86 0xdc08c806d1029) (w 0x8440e86430636 0x209c005801f0fe6 0xd7200fc0030002 0x20946c9835703de)))))))) (q (q (q (q (q (q (q (w 0x190c14d82230b6a 0xc9401087f3017e 0x6740d888150fae 0xde0c880210fe6) (w 0x29bc13e81190fe5 0x2c001801f006e 0x170c6ea4003801a 0x240453c82c30b32)) (q (w 0xec4ed83270c82 0x2ad45bb874f1212 0x229c179864311d2 0x1dc47a8829008e) (w 0xe00580010006 0x159c006c64111ed 0x446c864311ce 0x334220401f8016))) (q (q (w 0x19744ae83d91082 0x1c4401383e503e6 0x1c042cc85c301e6 0x22cc46f88e511ba) (w 0x276c3c187c5158e 0x1d3c3aa89cb126a 0x118455a84f516ee 0x432186410626)) (q (w 0x9e00582f301a6 0x13a01bc6430015 0xdc45184f50c82 0x2c00f80271142) (w 0x1c4403401f8006 0x159c3208052804f 0x190c40180478636 0xdc023404f8042)))) (q (q (q (w 0x2c00f804f1142 0x27c2023c2c5003f 0x16f465f8b3904d6 0x197c4ed87c510e2) (w 0x1d3c4e586330cba 0x37c27a8ab31556 0xe742e586430636 0x401382bd0016)) (q (w 0x7c001800b0066 0x2ddc458401f808e 0x2294451868b0066 0x2fc3218d170cb2) (w 0x2c25883b70002 0x11e001801f05e6 0xa027c2c50065 0x11c00f800b007a))) (q (q (w 0x1904003882a803f 0x209468b8823007b 0x2c00088270c86 0x13c01e8824808f) (w 0x2c0008827006e 0x7c0018047103a 0x6ec03181488007 0x1904189401f8222)) (q (w 0x48c094810e807b 0x21043468030808f 0x113c1d6404f91ca 0x186a02ac0fb0022) (w 0x15e3fe87f50d1a 0x2282037c6471015 0x1fd2038c8030042 0x32010c83b0042))))) (q (q (q (q (w 0x23d447388d90e1e 0x3601b80010016 0x235a03acd9f04b9 0x1d403fc8db0202) (w 0x4dc018884880eb 0x17fc48088a90d1a 0x2c03a803d0c82 0x3401b80010006)) (q (w 0x23a4061878a80eb 0x182403f8d9f12fe 0x16cc4df88e0810f 0x401e846101b6) (w 0xdc00680750bea 0x4dc027403d8016 0xf446d88d71142 0x2c0068075010e))) (q (q (w 0x82006c0370006 0x144c28f80570232 0x367c230886f009a 0x9c038807d09ce) (w 0x2c000800d00ee 0xb14006c0370006 0x1f142fe8272807b 0x35fc35789cb03ee)) (q (w 0x291a027c4e705d6 0x19c40c485fd0c66 0x1d8449c878f04e6 0xdcc2e582eb0eba) (w 0x21bc28a844308fa 0x118465584e708c2 0x241202bc2bd0636 0x235c401802d00da)))) (q (q (q (w 0x3401b800b00ae 0x401e802700ee 0x3bc00b87a6801b 0x148428b89390cda) (w 0x14dc1e989c90ee2 0x8dc3f381b10892 0x18240ae8845064a 0xb627383b70cb6)) (q (w 0x2fc0168d2b11fd 0xdc47380db0006 0x23d4452800b0002 0x23aa016c00d0002) (w 0x8dc12f80dd005e 0x344c3f2829b09a6 0x147455e87d30eee 0x20c479402f8cb6))) (q (q (w 0xf605f88a3005e 0x1f6202bc2370fe1 0x1a34018835f0536 0x2fc5d68bcf00ae) (w 0x176c1e880d68063 0x121c0878397071e 0x15e26981290246 0x2fdc3154071817e)) (q (w 0x79c1f2867f1366 0x17d42cc85c31742 0x20ec3ef80711152 0x2f840c48031113a) (w 0x1dc43e2891f0a6e 0x24d44ed87830f36 0x1d3c3aa89891396 0x63c30184e7026e)))))) (q (q (q (q (q (w 0xc005803d08c2 0xc6016800d006e 0x17d42cc85c30081 0x22fc29686411202) (w 0xc9411b87e91206 0xf605f8937108e 0x118401e8b7116d1 0x29342fa825c807b)) (q (w 0x4cc34f865b007a 0xec01f403d88c2 0x23a4453803d1212 0xc005802d0062) (w 0x2872016c00d006e 0xe9c4c48939028a 0xc0439187cd087e 0x1ac6b480d101c2))) (q (q (w 0x196c304814b0a3a 0x232018c4e708c2 0x52401081910a3e 0x14c2fa8af9003e) (w 0x1ff403d84b70c82 0x139c00180bf1a56 0x1f40098031009a 0xaf40008027006e)) (q (w 0xb403b800b076e 0xb14009c00d0002 0xdc18d800a8043 0xc601082a8805b) (w 0x12dc03d86411895 0x5c24383970062 0xfc42fa86dd009e 0x1f1448f8a5704e6)))) (q (q (q (w 0x9fc4e5875d0ee2 0x118417580371afe 0xb400580bf09ce 0x403b80270026) (w 0xc60068021057a 0x1f043ea86790efd 0x60c59c8c3b06e2 0x5fc40585f50b86)) (q (w 0x139c3fa80470406 0xb40018031018e 0x4c010800100ee 0x1afc424403b801a) (w 0x7c08e8641101e 0x139c01d84b700f6 0xc01880c7017e 0x403b802d0016))) (q (q (w 0xc600680130042 0x7a01dc51f00d9 0x212c52684b7018e 0xc42f385ed101a) (w 0x139c23080030016 0x1dc013802d0076 0x3400980210002 0x1a4408f8002801b)) (q (w 0xdc451800d0016 0x7e348811e8027 0xc0058001114a 0x1c1a14021801a) (w 0x340098021003e 0x2c0c2800b0006 0x154213401f801a 0x1f7c2698a3107aa))))) (q (q (q (q (w 0x1ac526804109b2 0x36c23088ab113a 0x22a42e185990bea 0xdbc1a5865b0c82) (w 0x1a2c45889371076 0x229400980bf0cb2 0x2c2588d170002 0x600f800d0006)) (q (w 0x345c00081350ff9 0x34001800b003e 0x2009c0190003 0x7e0168019858a) (w 0xd2414386250905 0x1b8c379830f0086 0x6e407b85cb07e2 0x1b2469083fd0db2))) (q (q (w 0x1e545118c7d151e 0x330c38a87bb0e66 0xac40ad806b0a4e 0x157c0b385cb073a) (w 0x118415e82eb067a 0x7c01986090cb6 0x3400080130032 0x202a010c00b0006)) (q (w 0x75c3ea8641060e 0x1c2ff402d83a6 0x85c69985e48063 0x17d42cc837702e2) (w 0xde1ce85cb08c2 0x44c0db806313ed 0x190401b880b096a 0x7c01680310d16)))) (q (q (q (w 0x3400080130032 0xcc010800b0006 0x6006800b0032 0x101402c40038592) (w 0x203409687f51382 0x201c1638609128e 0x1ddc3cd8d9f08b6 0x110c3d487b30f62)) (q (w 0x324440488130ca2 0x2e00083b70006 0xe740008b7d07d9 0x4e1638000801b) (w 0x1ac200cc4dd14cd 0x1c7c5fb81a910a6 0x1d04379805f0ec6 0x350a00ec3c5003a))) (q (q (w 0xe746c7801d07c6 0x1ddc3cd801907be 0x24e449a89db146a 0x1ea43d987b1125e) (w 0x201c22186510f56 0xaf4648880d1012 0x1a4042846b0006 0x2e1db80010016)) (q (w 0x7e2dc854d0b75 0x1592010c1fb0585 0x36b44cd87f5151e 0x18240968b690cb6) (w 0xaf440380851026 0x251c3d58939101a 0xc64886510f52 0x802016c001076e))))))) (q (q (q (q (q (q (w 0x400183b71922 0x1a3c0064031805a 0x19443d4800b0ffa 0x419183b71922) (w 0xc0188813005a 0x9ea005c001058e 0x290c1e0400d8b32 0x18a2016c43b09d6)) (q (w 0x1eac49785f71886 0x23da018c7b10f36 0x2392019c911010a 0x23ca01bc8d9010a) (w 0x23c452403b80d2 0xc0968806807b 0x166411d81fe807f 0x202c4e285f5001a))) (q (q (w 0x203424c80890cb6 0xfc3fa80851026 0x440380d90406 0x3600580031006) (w 0x2144098609162d 0x202429285c9100e 0x204c01f87f5001a 0xc0008807010a)) (q (w 0xc420e8568801b 0x7cc0bc84eb087e 0x17d41b585a91742 0x24bc406800b0b32) (w 0x1ecc3bb87ab1272 0xc600180010646 0x11c10180ff02ed 0x8dc3ea89710fea)))) (q (q (q (w 0x1062e48000807f 0x151c5bf87c30ed5 0xe1460080110f06 0x3c23f401186e2) (w 0x5d4252867509b2 0x1a3c0088051039a 0x10419785f50206 0x400684810976)) (q (w 0x3e00580031006 0x11c40981ff0fe9 0x16a40da8175125e 0xbcc15982f10fe6) (w 0x200c24084bb101a 0x2c2fa85990082 0x4001800d065e 0x2f5c00788128023))) (q (q (w 0x4432887ab1272 0xc40480410002 0x3424084bb00de 0x1fd2007c0010006) (w 0x2c9438287d500ae 0x24d43f984ef0356 0x200c6c187b30eee 0x204c018880b0016)) (q (w 0x1ea41ef89471abe 0x104002800f0ca2 0x46001800d0002 0x360c191803f065d) (w 0x204c018880b0716 0x1ea41ef89471abe 0x14402800f0ca2 0x200c00680010082))))) (q (q (q (q (w 0x42005c00b0006 0xc00587f305e6 0x182005c1210007 0x147c1f6400d83a2) (w 0x400181191076 0x460408002801f 0x19443d5805b0005 0x22a2018c0110002)) (q (w 0x274c13a80310c8e 0x3c1a084a90022 0x40018c8f1142 0x368c620400f8026) (w 0x15b440e84d901ea 0x1ecc3bb851f156e 0x8140c880010ca2 0x71a018c003095a))) (q (q (w 0x276c58e867503e6 0x1eac3d489390c1e 0x16640008651106a 0x274c0c082750bea) (w 0x46441d80310682 0x22ac39b8211040a 0x12b41db800108d6 0xc007807b0c8e)) (q (w 0x12b417b400f8026 0x1074557403180f6 0x19443d4839d07da 0x66c072403f8002) (w 0x10454588228083 0x12143f186350536 0xfc420851f02de 0x1ddc3d489350232)))) (q (q (q (w 0x414b86510f66 0x44c0878063064e 0x20ca01fc003023a 0x64408682e100f2) (w 0x744ba85fb005a 0x6422183df1492 0x22b401f88e5073a 0x276c51a87770f36)) (q (w 0x1ecc3d8892f1272 0x193c32887ab0f52 0xd042358133057a 0x4001800f052e) (w 0x8fa00cc0010b92 0x13642868573076a 0x44c087838d1b46 0xd0403d800d023a))) (q (q (w 0x12b40088191052e 0x19443d987770006 0x76000800f0032 0x6400e85c10061) (w 0x70c00040198006 0xa6c020401d8032 0x2b140f38432805b 0x166461a85f517ee)) (q (w 0x68403286470066 0x464422802d0fce 0xa5c47c8133057a 0x44c031811d0ece) (w 0x24e449780370886 0x1ddc3d489db0f56 0x19443d8879b0f66 0x742e4800302ca)))))) (q (q (q (q (q (w 0x112016c0010032 0x320401c80b10a26 0x2ed427787e70806 0xa5c327802d104e) (w 0x44c031811d0ece 0x1ddc01b844311fe 0x19443d8879b0f66 0x742e4800302ca)) (q (w 0xf3a016c0010032 0x76c28683b51416 0x341c68da30022 0x1d9c031802d095a) (w 0x7408e82970226 0x2ba008c0030032 0x3c14b83410a3a 0x3e00880010006))) (q (q (w 0x251c08c8bb716d1 0x23642e686510f52 0x59400886770002 0x3c0018013114a) (w 0x209c5db84a68033 0x6403d800d0232 0xc00988a502ca 0x3600780110cee)) (q (w 0x400680690a31 0x2bc2988da6801f 0xc373800f001a 0x156434a400f8002) (w 0x4001834111fe 0x1a4009803d0b92 0x3c00688e70002 0xe30880018016)))) (q (q (q (w 0x201a005c0010ac5 0xe52006c0010f0e 0x42da84ef04aa 0x4600082be801f) (w 0xb32009c00103e9 0x437640198002 0xb60008614803b 0x1612018c0010c89)) (q (w 0x402e40338002 0xe60008748806f 0x95201fc0010505 0x407540418002) (w 0x8e00080228087 0xaa022c00102c1 0x432a402b8002 0x560008014808f))) (q (q (w 0x1ab2026c0010f11 0x413c404f8002 0x14e000809080a3 0x2d202ac00102bd) (w 0x53c26740018002 0x198429584e108c6 0x16600e88f080af 0x14e4088053109d)) (q (w 0x23fa01dc03b11e1 0x14a202dc8fd00d2 0xbd42b2405d80d2 0x36b45b4899b01aa) (w 0x18243d489470cb6 0xcf4039881080bf 0x18e18a8baa80c3 0x1961b6800b11e1))))) (q (q (q (q (w 0x194035c0bd11f9 0x1b600588a280cb 0x1ac452406580ca 0x2ea4136803280d7) (w 0x14946158d451452 0x4b441d8115033a 0xce453846b02ce 0xf84001873714ed)) (q (w 0xea40198a6f103a 0xce032836d114e 0xc5429284e71751 0x241c00a812d109e) (w 0x1ac0328033115e 0x7040268d888067 0xac005880480cb 0x4bc023842480d7))) (q (q (w 0x3c64e826480df 0xc475812f00de 0xcc035800b0496 0x3c00588e8801f) (w 0x1dc42d18750801f 0x1fd2035c56d127e 0xc015812d0e16 0x1bc021801080e3)) (q (w 0x2122039c041025e 0x24e43bb8265028a 0x1d600187ab0f66 0x11ac03985b5199a) (w 0xcc007812d00e2 0x10c22e8828801f 0x4bc02a806f0022 0x3c48088bf1206)))) (q (q (q (w 0x1172007c0030066 0xc47c88f71176 0x346c04a807480e3 0x19dc1de8071104e) (w 0x3400588e711ee 0x3c01988f5067a 0xb9c024400f8006 0x20c402b89db128e)) (q (w 0x1dbc615860100d6 0x28a406380430ee2 0x444a08ab109ce 0x674292805511e2) (w 0x2eac097800b00de 0xac4088913119e 0xc483890f0cb6 0x74019800f11fa))) (q (q (w 0x125c04c80ac801f 0x2e84331811b1366 0x1ddc13685e917ae 0x2c5c49c8935128e) (w 0x1ea43d98769167e 0x338468d85cf0f56 0xc2fa865b0a3a 0xc226890e8067)) (q (w 0x23c400a8a2880af 0x15c2fa8033115e 0x74007800b0a3a 0x1eec4a38d5e80d7) (w 0xcf40008d75028a 0x2542038c0030056 0x23c44188a2902e6 0x15c2fa80331906))))))))) (q (q (q (q (q (q (w 0x196c28e86770d26 0x3c035800b00e2 0xc08088ea8067 0x209405f802e80af) (w 0x320c6cf810100fe 0x147432d80570bea 0x1ac00580710066 0x74483402f801e)) (q (w 0xcc2e780048067 0xbc480800b11d2 0x220a007c003001e 0x4a40218011008e) (w 0xbc010802c805f 0x22bc0158810805f 0x9e05e80268057 0x253a019c12100c1))) (q (q (w 0x85402bc9df068e 0xc01381211016 0x18c02b890e804f 0x33a030c0030596) (w 0xcfc4ef4063868a 0x18c02b406b868e 0x74030405780d6 0x18402b88f680c3)) (q (w 0x4a013c003004e 0x243a02bc6c50db6 0x22ba030c003003a 0x108c02b4063803a) (w 0x170c18b821b06fa 0xdac56a86090b32 0x251c3c0879b1b5a 0x1eec3e087c313b6)))) (q (q (q (w 0x10c41884f5028a 0x1bc02a80590022 0x18c00e8bab0016 0x1842fa822f025e) (w 0x169c01a4059804e 0x960128056806b 0xffc032802901b1 0x87c16980488053)) (q (w 0x276c4a382af17ae 0x1ea44cd8939015a 0x228424c86510f56 0x196c3048599173e) (w 0x17d439b88ab113a 0x9c007806d1152 0x17c32840498006 0x442488eb1056))) (q (q (w 0x92000c0031186 0xdac56a86bb044a 0x91c49787950fa2 0x2c043c589db0f1e) (w 0x196c30489a5073e 0xa410680010bea 0x172411780110086 0x2c097806f00aa)) (q (w 0x1640138049025a 0x4005803c8003 0x209a012c00f004e 0xd8446c81d9006a) (w 0x9447e86911a2e 0x447b800d114a 0x6001800f004e 0x16646868225003d))))) (q (q (q (q (w 0x276c49788ed0c12 0x1aec3d5893917ae 0x17d432d87b10f36 0x19443d4894711d6) (w 0x4373800b1182 0x24dc000400d8006 0x1f3414382d4803f 0x253c4ef88af0486)) (q (w 0xc2c192817d1b5a 0x14c3a583dd005e 0x24c2e1801f109e 0x233c4898481001e) (w 0x118448785f50cb6 0x4006800b11e2 0x1e2c4ea400f8006 0x23c400788e30046))) (q (q (w 0x3448780010016 0x204a000c01d0006 0x360008807010a 0x34005812100b5) (w 0x2b4c002400d8002 0x34005803b00d2 0x82002c0010006 0xb2c002400d866e)) (q (w 0x3e0238be6800b 0x7e021802d0021 0x140058be700b5 0x19fc0c540218002) (w 0x16a40a6824d00ae 0x1e6c138816b02da 0x1f0c1bd86d70f02 0x19d465987c70f82)))) (q (q (q (w 0x244c00a85c30bea 0x213c4878599119e 0xcc0998943025a 0x7c41884f505de) (w 0x3402d812f001e 0x1448d800b0076 0xc0008021002e 0x249c2f888b4801f)) (q (w 0x24d43a987810e12 0xc43dd87c10032 0x166446789130b86 0x4644278461121e) (w 0x13c016883105c2 0x3c00688111002 0x1448d800b0076 0x4a00bc0030002))) (q (q (w 0x1ce41d1837d0f32 0x19fc3ca8aaf0d36 0x137c2fa82e30522 0x2434104401389e2) (w 0x1c5c38c89390f36 0x4e2fa80130692 0xb8c02b879b1031 0x25ac55287550036)) (q (w 0x17d4009847314e2 0x54406382850b82 0x90c02680111b12 0x19c161830b0662) (w 0x233c4898015013e 0x1c471801708c2 0x2c01d890f001e 0xc00080051236)))))) (q (q (q (q (w 0xcc416f8240800f 0x43c00f80c5009a 0x246c006802d000e 0x2ad2003c001000a) (w 0x20c417784f504ae 0xec00b890f000e 0x400780050016 0x27ac48740078006)) (q (w 0x1f1427a82ef0006 0x7c4188ab51396 0x340038009008e 0x1448d800b0076) (w 0x740008017001e 0x4005803a800b 0x1eac3068044800f 0xbd44ed8651081a))) (q (q (w 0xa42108a4f041a 0x4406385cf0bea 0x20cc27a805500de 0x1bc02a80110086) (w 0x1c235805d025e 0x22c448d89171222 0x60018001000a 0xfc196803706ad)) (q (w 0x216c427829b0392 0x6ac69284310fde 0xac45780010396 0xe2004c4ef000a) (w 0x18d423980c70b86 0x243c4c48939151a 0x11ac034890709ce 0x2e0018001000e)))) (q (q (q (w 0x94c05d808b0641 0x216c218829b03aa 0x1dc42c185730fde 0x104427819d0016) (w 0x1401588af00a2 0x11ac034890709ce 0x2afa005c001000e 0x364c489391bc6)) (q (w 0x250c61f8915149d 0x4cc5d5800b033a 0x17d459e820d064e 0x238c273802b0b86) (w 0x1445789070e1e 0x1c2358069121e 0x22005c0030002 0x250c418800d0ee2))) (q (q (w 0x23f409b884f00a2 0x139c38788e30016 0xac099890f120e 0x11ac0348005115e) (w 0x12c0018001000e 0x1a4457832700aa 0x14000800708d6 0x3a)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h44 h51 h56 h58 h59 h62 h64 h75 h81 h91 h115 h120 h122 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3927,(R u1 Z3 1),(R u1 Z3 1)⟩,Z924,(R u101 Z1932 101),(R u62 Z2771 62)⟩,⟨⟨Z262,(R Z4031 u20 20),Z262,Z262⟩,(R u85 Z1171 85),Z2170,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z504,Z4133,Z504,Z504⟩,Z1538,Z2366,Z3566⟩,⟨Z739,Z1735,Z2473,Z3778⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3948,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1036 u92 92),(R u101 Z1986 101),(R u56 Z2871 56)⟩,⟨⟨Z335,Z4067,Z335,Z335⟩,(R Z1232 u120 120),Z2258,Z3321⟩,⟨(R u91 (R u75 Z548 75) 91),Z1583,Z2390,Z3632⟩,⟨Z786,(R u51 Z1775 51),Z2551,Z3832⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3969,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2026,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R Z429 u11 11),Z4086,(R Z429 u11 11),(R Z429 u11 11)⟩,(R u91 (R u75 Z1384 75) 91),Z2275,Z3399⟩,⟨(R u75 Z593 75),Z1608,Z2413,Z3665⟩,⟨Z807,(R Z1839 u44 44),Z2647,Z3876⟩⟩,⟨⟨⟨Z174,Z3999,Z174,Z174⟩,Z1129,(R u57 Z2067 57),(R u57 Z3117 57)⟩,⟨⟨Z479,Z4109,Z479,Z479⟩,Z1500,Z2336,Z3496⟩,⟨(R Z665 u69 69),(R Z1658 u92 92),Z2437,Z3721⟩,⟨Z823,(R u101 Z1892 101),(R (R Z2696 u115 115) u120 120),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3931,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z932 u81 81),(R u101 Z1936 101),(R u56 (R u51 Z2811 51) 56)⟩,⟨⟨Z285,Z4037,Z285,Z285⟩,(R u56 Z1192 56),(R (R (R Z2195 u11 11) u44 44) u59 59),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z508,Z4140,Z508,Z508⟩,(R Z1551 u126 126),(R Z2376 u126 126),Z3586⟩,⟨(R u75 Z761 75),Z1751,Z2478,Z3784⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3952,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1041 u92 92),(R u101 Z1996 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z370,Z4071,Z370,Z370⟩,(R Z1256 u27 27),Z2262,Z3327⟩,⟨(R u91 (R u75 Z555 75) 91),Z1587,Z2395,Z3641⟩,⟨Z791,Z1787,(R Z2563 u58 58),Z3858⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3973,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u21 Z1080 21),(R u56 Z2031 56),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z462,Z4092,Z462,Z462⟩,(R u28 Z1410 28),(R u37 Z2287 37),Z3420⟩,⟨(R Z617 u92 92),(R Z1630 u64 64),Z2418,Z3684⟩,⟨Z811,Z1861,(R u56 (R u51 Z2652 51) 56),Z3880⟩⟩,⟨⟨⟨Z178,Z4015,Z178,Z178⟩,(R u21 Z1140 21),(R u57 Z2080 57),(R u62 Z3168 62)⟩,⟨⟨Z489,Z4115,Z489,Z489⟩,Z1512,Z2342,Z3517⟩,⟨Z683,(R u37 (R u1 Z1677 1) 37),(R (R Z2456 u44 44) u64 64),Z3742⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1898 101),(R u37 (R u21 Z2716 21) 37),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3937,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u91 Z967 91),(R u37 Z1959 37),(R u56 Z2815 56)⟩,⟨⟨(R Z296 u69 69),Z4041,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1214,Z2250,Z3309⟩,⟨⟨(R u75 Z539 75),Z4147,(R u75 Z539 75),(R u75 Z539 75)⟩,Z1561,(R Z2381 u126 126),Z3611⟩,⟨Z777,Z1756,Z2484,Z3791⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3958,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1057 21),Z2011,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z400,Z4078,Z400,Z400⟩,Z1296,Z2266,Z3335⟩,⟨(R u75 Z560 75),(R u91 Z1592 91),Z2401,Z3649⟩,⟨Z795,(R Z1814 u115 115),(R Z2590 u113 113),Z3862⟩⟩,⟨⟨⟨Z148,Z3980,Z148,Z148⟩,(R u85 Z1103 85),Z2046,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z469,Z4098,Z469,Z469⟩,(R u21 Z1449 21),(R u101 Z2304 101),Z3439⟩,⟨Z630,Z1647,Z2425,Z3708⟩,⟨Z815,Z1867,(R u56 Z2659 56),Z3884⟩⟩,⟨⟨⟨Z182,(R Z4021 u20 20),Z182,Z182⟩,(R u85 Z1156 85),(R (R Z2138 u44 44) u58 58),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨⟨Z496,Z4121,Z496,Z496⟩,(R u62 Z1518 62),(R u62 Z2346 62),Z3525⟩,⟨Z718,Z1712,(R (R Z2460 u44 44) u64 64),Z3759⟩,⟨Z901,(R u37 Z1906 37),(R u101 (R u85 Z2742 85) 101),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3943 u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1019,(R u37 Z1970 37),(R (R Z2855 u115 115) u120 120)⟩,⟨⟨(R Z322 u5 5),Z4047,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1222,Z2254,(R (R Z3316 u120 120) u126 126)⟩,⟨⟨(R u91 (R u75 Z544 75) 91),Z4161,(R u91 (R u75 Z544 75) 91),(R u91 (R u75 Z544 75) 91)⟩,Z1573,Z2386,Z3617⟩,⟨Z782,Z1770,(R u57 (R u51 Z2490 51) 57),Z3828⟩⟩,⟨⟨⟨Z87,Z3964,Z87,Z87⟩,(R u85 Z1064 85),(R u56 Z2021 56),(R u57 Z2926 57)⟩,⟨⟨Z404,Z4082,Z404,Z404⟩,Z1305,Z2270,Z3351⟩,⟨(R u28 Z579 28),(R u91 Z1598 91),Z2408,Z3656⟩,⟨Z799,Z1819,(R (R u51 Z2615 51) u59 59),Z3868⟩⟩,⟨⟨⟨Z159,Z3990,Z159,Z159⟩,(R u85 Z1108 85),Z2055,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z474,Z4104,Z474,Z474⟩,(R u85 Z1475 85),Z2329,Z3475⟩,⟨Z648,(R Z1654 u92 92),Z2430,Z3715⟩,⟨Z819,(R u37 (R Z1888 u5 5) 37),Z2688,Z3897⟩⟩,⟨⟨⟨Z186,(R Z4025 u20 20),Z186,Z186⟩,(R u85 Z1166 85),(R (R Z2143 u44 44) u58 58),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z500,Z4127,Z500,Z500⟩,Z1527,Z2351,Z3559⟩,⟨Z723,Z1727,Z2467,Z3763⟩,⟨Z920,(R u37 Z1911 37),(R u56 Z2766 56),(R Z3922 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3928,(R u1 Z5 1),(R u1 Z5 1)⟩,Z925,(R u101 Z1933 101),Z2798⟩,⟨⟨(R Z270 u5 5),(R Z4033 u20 20),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1180,(R (R Z2191 u44 44) u59 59),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z505,Z4135,Z505,Z505⟩,Z1540,Z2368,Z3569⟩,⟨Z740,Z1737,Z2475,Z3780⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3949,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1037 u92 92),(R u101 Z1987 101),(R u56 Z2872 56)⟩,⟨⟨(R Z349 u69 69),Z4068,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1242 57),Z2259,Z3322⟩,⟨(R u91 (R u75 Z550 75) 91),(R u91 Z1584 91),Z2391,Z3633⟩,⟨Z787,(R u51 Z1782 51),Z2553,Z3833⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3970,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,Z1076,(R u56 Z2028 56),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4087,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z2276,Z3401⟩,⟨(R u75 Z595 75),Z1609,Z2414,Z3668⟩,⟨Z808,(R Z1842 u44 44),(R u56 (R u51 Z2648 51) 56),Z3877⟩⟩,⟨⟨⟨Z175,Z4001,Z175,Z175⟩,(R u21 Z1130 21),(R u57 Z2070 57),(R u57 Z3118 57)⟩,⟨⟨Z480,Z4111,Z480,Z480⟩,(R u62 Z1504 62),(R u62 Z2339 62),Z3501⟩,⟨(R Z666 u69 69),Z1659,Z2439,Z3722⟩,⟨Z824,(R u101 Z1894 101),(R Z2699 u120 120),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3932,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z934 u81 81),(R u101 Z1940 101),(R u56 (R u51 Z2812 51) 56)⟩,⟨⟨Z287,Z4038,Z287,Z287⟩,(R u56 Z1202 56),(R u75 Z2203 75),Z3296⟩,⟨⟨Z509,Z4142,Z509,Z509⟩,Z1553,(R Z2378 u126 126),Z3598⟩,⟨(R u75 Z762 75),Z1752,Z2481,Z3786⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3953,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1044 21),(R u101 Z1997 101),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z374,Z4073,Z374,Z374⟩,Z1288,Z2263,Z3328⟩,⟨(R u75 Z556 75),Z1588,Z2398,Z3642⟩,⟨Z792,Z1796,(R Z2565 u58 58),Z3859⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3975,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u21 Z1081 21),Z2033,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z463,Z4093,Z463,Z463⟩,(R u28 Z1413 28),(R u37 Z2290 37),Z3432⟩,⟨Z619,Z1634,Z2420,Z3689⟩,⟨Z812,Z1863,(R u56 (R u51 Z2653 51) 56),Z3881⟩⟩,⟨⟨⟨Z179,(R Z4017 u20 20),Z179,Z179⟩,(R u21 Z1142 21),Z2117,(R u62 Z3178 62)⟩,⟨⟨Z491,Z4116,Z491,Z491⟩,(R u62 Z1513 62),(R u62 Z2343 62),Z3519⟩,⟨Z694,(R u37 (R u1 Z1678 1) 37),(R Z2457 u44 44),Z3752⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1901 101),(R u37 (R u21 Z2719 21) 37),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3939,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z970 91),(R u37 Z1960 37),(R u51 Z2823 51)⟩,⟨⟨(R Z297 u69 69),Z4042,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1216,Z2251,(R (R Z3311 u120 120) u126 126)⟩,⟨⟨(R u91 (R u75 Z541 75) 91),Z4156,(R u91 (R u75 Z541 75) 91),(R u91 (R u75 Z541 75) 91)⟩,Z1562,Z2382,Z3613⟩,⟨Z778,Z1758,Z2485,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3960,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2016,(R u57 Z2923 57)⟩,⟨⟨Z401,Z4079,Z401,Z401⟩,(R u28 Z1299 28),Z2267,Z3337⟩,⟨Z565,Z1595,Z2402,Z3652⟩,⟨Z796,(R Z1815 u115 115),(R u51 Z2600 51),Z3863⟩⟩,⟨⟨⟨Z150,(R Z3981 u20 20),Z150,Z150⟩,(R u85 Z1104 85),Z2048,(R u122 Z3089 122)⟩,⟨⟨Z471,Z4101,Z471,Z471⟩,(R u21 Z1452 21),(R u101 Z2311 101),Z3449⟩,⟨(R Z644 u5 5),Z1648,Z2426,Z3710⟩,⟨Z816,Z1868,Z2661,Z3885⟩⟩,⟨⟨⟨Z183,(R Z4022 u20 20),Z183,Z183⟩,(R u85 Z1157 85),(R (R Z2140 u44 44) u58 58),(R u62 (R Z3183 u58 58) 62)⟩,⟨⟨Z497,Z4123,Z497,Z497⟩,(R u62 Z1519 62),Z2347,Z3543⟩,⟨Z719,Z1723,(R (R Z2461 u44 44) u64 64),Z3760⟩,⟨Z903,(R u37 Z1907 37),Z2753,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3944,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1021,(R u37 Z1972 37),(R u56 Z2860 56)⟩,⟨⟨Z331,Z4049,Z331,Z331⟩,Z1225,Z2255,Z3317⟩,⟨⟨(R u75 Z545 75),Z4166,(R u75 Z545 75),(R u75 Z545 75)⟩,(R Z1574 u27 27),Z2387,Z3618⟩,⟨Z783,(R u51 Z1771 51),Z2541,Z3829⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3966,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1066 85),Z2022,(R u57 Z2927 57)⟩,⟨⟨Z405,Z4083,Z405,Z405⟩,(R Z1313 u58 58),Z2271,Z3353⟩,⟨(R u28 Z582 28),Z1603,Z2409,Z3658⟩,⟨Z804,Z1821,(R (R u51 Z2616 51) u59 59),Z3873⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3993,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u85 Z1109 85),(R Z2058 u120 120),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z475,Z4105,Z475,Z475⟩,(R u85 Z1481 85),Z2330,Z3488⟩,⟨Z650,(R Z1655 u92 92),Z2432,Z3716⟩,⟨Z820,(R u101 Z1889 101),Z2689,(R Z3900 u20 20)⟩⟩,⟨⟨⟨Z187,(R Z4026 u20 20),Z187,Z187⟩,(R u85 Z1167 85),Z2161,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z501,Z4128,Z501,Z501⟩,Z1529,Z2356,Z3560⟩,⟨Z724,Z1729,Z2469,Z3764⟩,⟨Z921,(R u37 Z1912 37),(R u62 (R u56 Z2767 56) 62),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3929,(R u1 Z9 1),(R u1 Z9 1)⟩,Z926,(R u101 Z1934 101),(R (R Z2803 u120 120) u126 126)⟩,⟨⟨(R Z272 u5 5),Z4035,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1182,(R (R (R Z2193 u11 11) u44 44) u59 59),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z506,Z4136,Z506,Z506⟩,Z1543,Z2370,Z3570⟩,⟨(R u75 Z751 75),Z1749,Z2476,Z3782⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3950,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1039 u92 92),(R u101 Z1988 101),(R u56 Z2875 56)⟩,⟨⟨(R Z352 u69 69),Z4069,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1245 57),Z2260,Z3323⟩,⟨(R u75 Z551 75),(R u91 Z1585 91),Z2392,Z3635⟩,⟨Z789,(R u51 Z1784 51),Z2560,Z3835⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3971,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1077 21),Z2029,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4088,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R u28 Z1406 28),(R u37 Z2278 37),Z3403⟩,⟨(R u75 Z596 75),(R u28 Z1611 28),Z2415,Z3670⟩,⟨Z809,(R Z1843 u44 44),(R u51 Z2649 51),Z3878⟩⟩,⟨⟨⟨Z176,Z4006,Z176,Z176⟩,(R u21 Z1131 21),(R u57 Z2074 57),(R u62 Z3166 62)⟩,⟨⟨Z486,Z4113,Z486,Z486⟩,(R u62 Z1507 62),Z2340,Z3503⟩,⟨(R Z670 u69 69),(R u37 (R u1 Z1666 1) 37),Z2444,Z3724⟩,⟨Z827,(R u101 Z1895 101),Z2700,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3934,(R u65 Z23 65),(R u65 Z23 65)⟩,Z936,(R u101 Z1941 101),(R u56 (R u51 Z2813 51) 56)⟩,⟨⟨Z288,Z4039,Z288,Z288⟩,(R Z1203 u20 20),(R u75 Z2214 75),Z3297⟩,⟨⟨Z510,Z4143,Z510,Z510⟩,Z1556,(R Z2379 u126 126),Z3603⟩,⟨(R u75 Z769 75),Z1753,Z2482,Z3787⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3955,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1050 21),(R u101 Z1998 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z395,Z4074,Z395,Z395⟩,(R u28 Z1289 28),Z2264,Z3331⟩,⟨(R u91 (R u75 Z557 75) 91),Z1589,Z2399,Z3644⟩,⟨Z793,Z1798,(R Z2566 u58 58),Z3860⟩⟩,⟨⟨⟨Z141,Z3976,Z141,Z141⟩,(R u21 Z1082 21),Z2042,(R (R u122 Z2998 122) u126 126)⟩,⟨⟨Z465,Z4094,Z465,Z465⟩,(R u28 (R (R Z1418 u20 20) u27 27) 28),(R u37 Z2291 37),Z3433⟩,⟨Z621,Z1636,Z2421,Z3690⟩,⟨Z813,Z1865,(R u51 Z2655 51),Z3882⟩⟩,⟨⟨⟨Z180,(R Z4019 u20 20),Z180,Z180⟩,(R u21 Z1144 21),Z2124,(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨⟨Z492,Z4118,Z492,Z492⟩,(R u62 Z1515 62),Z2344,Z3521⟩,⟨Z697,(R u101 (R u65 Z1692 65) 101),(R (R Z2458 u44 44) u64 64),Z3756⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2720 21) 37),Z3913⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3940,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R (R Z985 u81 81) u115 115),(R u37 Z1961 37),(R u51 Z2824 51)⟩,⟨⟨(R Z298 u69 69),Z4044,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1219,Z2252,(R (R Z3312 u120 120) u126 126)⟩,⟨⟨(R u75 Z542 75),Z4157,(R u75 Z542 75),(R u75 Z542 75)⟩,Z1563,Z2383,Z3614⟩,⟨Z780,Z1763,Z2486,Z3826⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3961,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1060 85),(R u56 Z2017 56),(R u57 Z2924 57)⟩,⟨⟨Z402,Z4080,Z402,Z402⟩,(R u28 Z1300 28),Z2268,Z3339⟩,⟨Z576,(R u91 Z1596 91),Z2404,Z3653⟩,⟨Z797,(R Z1817 u115 115),(R u51 Z2604 51),Z3864⟩⟩,⟨⟨⟨Z152,Z3983,Z152,Z152⟩,(R u85 Z1106 85),Z2050,(R u122 Z3090 122)⟩,⟨⟨Z472,Z4102,Z472,Z472⟩,(R u21 Z1456 21),(R u101 Z2317 101),Z3454⟩,⟨Z645,Z1652,Z2427,Z3712⟩,⟨Z817,Z1869,(R u56 Z2664 56),Z3895⟩⟩,⟨⟨⟨Z184,(R Z4023 u20 20),Z184,Z184⟩,(R u85 Z1158 85),(R (R Z2141 u44 44) u58 58),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨Z498,Z4124,Z498,Z498⟩,(R u62 Z1520 62),(R u62 Z2348 62),Z3545⟩,⟨Z720,Z1724,Z2462,Z3761⟩,⟨(R Z904 u20 20),(R u37 Z1908 37),(R u62 (R u56 Z2764 56) 62),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3946,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1022,Z1983,(R u56 Z2862 56)⟩,⟨⟨Z333,Z4065,Z333,Z333⟩,(R Z1230 u120 120),Z2256,Z3318⟩,⟨(R u91 (R u75 Z546 75) 91),(R u91 Z1580 91),Z2388,Z3619⟩,⟨Z784,(R u51 Z1773 51),Z2547,Z3830⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3967,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1068 85),(R u56 Z2023 56),(R u57 Z2928 57)⟩,⟨⟨Z406,Z4084,Z406,Z406⟩,(R u122 Z1334 122),Z2273,Z3380⟩,⟨(R (R Z587 u11 11) u44 44),Z1606,Z2411,Z3661⟩,⟨Z805,Z1822,(R (R u51 Z2618 51) u59 59),Z3874⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3995,(R Z165 u20 20),(R Z165 u20 20)⟩,(R u85 Z1112 85),(R Z2060 u120 120),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z477,Z4106,Z477,Z477⟩,(R u85 Z1487 85),(R u62 Z2332 62),Z3491⟩,⟨Z651,Z1656,Z2434,Z3718⟩,⟨Z821,(R u101 Z1890 101),Z2693,Z3901⟩⟩,⟨⟨⟨Z247,(R Z4028 u20 20),Z247,Z247⟩,(R u85 Z1168 85),(R u122 Z2162 122),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z502,Z4130,Z502,Z502⟩,Z1532,Z2359,Z3563⟩,⟨Z728,Z1732,Z2471,Z3775⟩,⟨Z922,(R u37 Z1913 37),(R u62 (R u56 Z2768 56) 62),Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3930,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z928,(R u101 Z1935 101),Z2806⟩,⟨⟨Z284,Z4036,Z284,Z284⟩,(R u56 Z1191 56),(R (R (R Z2194 u11 11) u44 44) u59 59),(R Z3262 u123 123)⟩,⟨⟨Z507,Z4138,Z507,Z507⟩,(R Z1550 u126 126),Z2373,Z3582⟩,⟨(R u75 Z755 75),Z1750,Z2477,Z3783⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3951,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1040 u92 92),(R u101 Z1995 101),(R u56 Z2878 56)⟩,⟨⟨Z353,Z4070,Z353,Z353⟩,(R u57 Z1254 57),Z2261,Z3325⟩,⟨(R u91 (R u75 Z554 75) 91),(R u91 Z1586 91),Z2394,Z3639⟩,⟨Z790,(R u51 Z1785 51),(R Z2562 u58 58),Z3854⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3972,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u21 Z1078 21),(R u56 Z2030 56),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z459,Z4091,Z459,Z459⟩,(R u28 Z1407 28),(R u37 Z2281 37),Z3410⟩,⟨(R u75 Z600 75),(R u28 Z1617 28),Z2416,Z3680⟩,⟨Z810,(R Z1844 u44 44),(R u51 Z2650 51),Z3879⟩⟩,⟨⟨⟨Z177,Z4011,Z177,Z177⟩,(R u21 Z1133 21),(R u57 Z2076 57),(R u62 Z3167 62)⟩,⟨⟨Z488,Z4114,Z488,Z488⟩,(R u62 Z1510 62),(R u62 Z2341 62),Z3505⟩,⟨Z671,(R u37 (R u1 Z1672 1) 37),Z2450,Z3735⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1896 101),(R u37 (R u21 Z2710 21) 37),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3935,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z957 u20 20) u27 27),Z1958,(R u56 Z2814 56)⟩,⟨⟨Z290,Z4040,Z290,Z290⟩,Z1213,(R (R Z2217 u105 105) u123 123),Z3300⟩,⟨⟨Z511,Z4145,Z511,Z511⟩,Z1557,(R Z2380 u126 126),Z3608⟩,⟨Z774,Z1754,Z2483,Z3789⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3956,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1052 21),(R u101 Z2000 101),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z398,Z4076,Z398,Z398⟩,(R u28 Z1290 28),Z2265,Z3333⟩,⟨(R u91 (R u75 Z558 75) 91),(R u91 Z1591 91),Z2400,Z3645⟩,⟨Z794,Z1800,(R Z2567 u58 58),Z3861⟩⟩,⟨⟨⟨Z146,Z3978,Z146,Z146⟩,(R u21 Z1085 21),Z2044,Z3052⟩,⟨⟨Z466,Z4097,Z466,Z466⟩,(R u28 (R (R Z1419 u20 20) u27 27) 28),Z2299,Z3436⟩,⟨Z622,Z1641,Z2424,Z3707⟩,⟨Z814,Z1866,(R u56 Z2658 56),Z3883⟩⟩,⟨⟨⟨Z181,(R Z4020 u20 20),Z181,Z181⟩,Z1154,Z2135,(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨Z495,Z4119,Z495,Z495⟩,(R u62 Z1516 62),(R u62 Z2345 62),Z3524⟩,⟨Z716,(R u101 (R u65 Z1698 65) 101),(R Z2459 u64 64),Z3758⟩,⟨Z883,Z1905,(R u101 (R u85 Z2736 85) 101),Z3915⟩⟩⟩,⟨⟨⟨⟨Z35,Z3941,Z35,Z35⟩,Z1016,(R u37 Z1969 37),Z2852⟩,⟨⟨Z309,Z4045,Z309,Z309⟩,Z1220,Z2253,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R u75 Z543 75),Z4160,(R u75 Z543 75),(R u75 Z543 75)⟩,Z1569,Z2385,Z3615⟩,⟨Z781,Z1765,Z2487,Z3827⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3963 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1062 85),(R u56 Z2019 56),(R u57 Z2925 57)⟩,⟨⟨Z403,Z4081,Z403,Z403⟩,(R u28 Z1302 28),Z2269,Z3341⟩,⟨(R u28 Z577 28),(R u91 Z1597 91),Z2406,Z3654⟩,⟨Z798,Z1818,(R u51 Z2606 51),Z3866⟩⟩,⟨⟨⟨Z156,Z3987,Z156,Z156⟩,(R u85 Z1107 85),Z2052,Z3095⟩,⟨⟨Z473,Z4103,Z473,Z473⟩,(R u21 Z1461 21),(R (R Z2325 u105 105) u125 125),Z3458⟩,⟨Z647,(R Z1653 u92 92),Z2428,Z3713⟩,⟨Z818,Z1870,Z2687,Z3896⟩⟩,⟨⟨⟨Z185,(R Z4024 u20 20),Z185,Z185⟩,(R u85 Z1159 85),(R Z2142 u58 58),Z3211⟩,⟨⟨Z499,Z4125,Z499,Z499⟩,Z1521,(R u62 Z2349 62),Z3546⟩,⟨Z721,Z1726,Z2464,Z3762⟩,⟨(R Z906 u20 20),(R u37 Z1910 37),(R u56 Z2765 56),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3947,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1034,(R u101 Z1985 101),(R u56 Z2865 56)⟩,⟨⟨Z334,Z4066,Z334,Z334⟩,(R Z1231 u120 120),Z2257,Z3319⟩,⟨(R u75 Z547 75),Z1582,Z2389,Z3620⟩,⟨Z785,Z1774,Z2548,Z3831⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3968,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1073 85),(R u56 Z2025 56),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u1 Z414 1),Z4085,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1335 u89 89) u92 92),Z2274,Z3390⟩,⟨(R u75 Z592 75),(R u28 Z1607 28),Z2412,Z3663⟩,⟨Z806,Z1830,(R (R u51 Z2619 51) u59 59),Z3875⟩⟩,⟨⟨⟨Z173,Z3997,Z173,Z173⟩,Z1128,(R Z2061 u120 120),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z478,Z4108,Z478,Z478⟩,(R (R Z1496 u89 89) u125 125),(R u62 Z2335 62),Z3495⟩,⟨Z656,(R Z1657 u92 92),Z2435,Z3719⟩,⟨Z822,(R u101 Z1891 101),(R (R Z2694 u115 115) u120 120),Z3903⟩⟩,⟨⟨⟨Z261,(R Z4029 u20 20),Z261,Z261⟩,(R u85 Z1170 85),(R Z2165 u105 105),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z503,Z4132,Z503,Z503⟩,Z1537,Z2362,Z3564⟩,⟨Z734,Z1734,Z2472,Z3776⟩,⟨Z923,(R u37 Z1915 37),(R u62 Z2770 62),Z3926⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
