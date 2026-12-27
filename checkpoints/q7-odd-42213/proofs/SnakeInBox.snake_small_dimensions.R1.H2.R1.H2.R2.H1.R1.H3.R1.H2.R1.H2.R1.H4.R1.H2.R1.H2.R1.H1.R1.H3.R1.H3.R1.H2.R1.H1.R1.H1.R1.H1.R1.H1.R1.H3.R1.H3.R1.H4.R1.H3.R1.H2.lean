import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s2553613 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 15101321437) (lf 1638484) (lf 9518817198302440767492)) (node (lf 26940786647049) (lf 8389615707) (lf 26940786647049) (lf 26940786647049)) (node (lf 95507501207548606221221916) (lf 3506487) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6510223439) (lf 13087408144) (lf 6510223439) (lf 6510223439))) (node (node (lf 4765048839) (lf 1908841) (lf 15772336214) (lf 4765048839)) (node (lf 7315267629) (lf 140754603065566) (lf 7315267629) (lf 7315267629)) (node (lf 140200686117039) (lf 3293515) (lf 140200686117039) (lf 140200686117039)) (node (lf 188022797295698) (lf 1335416) (lf 188022797295698) (lf 188022797295698))) (node (node (lf 5704687637) (lf 1941613) (lf 1015928) (lf 5704687637)) (node (lf 4362477613) (lf 3449251) (lf 4362477613) (lf 4362477613)) (node (lf 1459208065340948484) (lf 3440993) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 68725987057749) (lf 876596) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 1368227) (lf 1657385143260479568) (lf 1368227) (lf 1368227)) (node (lf 1387141674136010772) (lf 3309863) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 1794243) (lf 3449251) (lf 1794243) (lf 1794243)) (node (lf 69825364451415) (lf 1638595) (lf 69825364451415) (lf 69825364451415)))) (node (node (node (lf 1597575) (lf 1892455) (lf 1925320) (lf 1597575)) (node (lf 10920940892388331913224) (lf 68727731888189) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 4362592315) (lf 3440961) (lf 4362592315) (lf 4362592315)) (node (lf 123709085556937) (lf 10469965852) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 2751602697) (lf 8121032745) (lf 15033368672) (lf 2751602697)) (node (lf 1433647) (lf 140203706269886) (lf 1433647) (lf 1433647)) (node (lf 175926223028272) (lf 3375445) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101255881) (lf 11274838056) (lf 15101255881) (lf 15101255881))) (node (node (lf 2293780) (lf 8523735143) (lf 2293780) (lf 2293780)) (node (lf 106114751733905) (lf 3490067) (lf 106114751733905) (lf 106114751733905)) (node (lf 56630687883271) (lf 3342691) (lf 56630687883271) (lf 56630687883271)) (node (lf 105180088500219139439820828) (lf 17046683700) (lf 105180088500219139439820828) (lf 105180088500219139439820828))) (node (node (lf 10773096719422698307588) (lf 1007699) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 20804255782) (lf 3195179) (lf 20804255782) (lf 20804255782)) (node (lf 5436448837) (lf 3187075) (lf 5436448837) (lf 5436448837)) (node (lf 6376054863) (lf 14362894422) (lf 6376054863) (lf 6376054863)))) (node (node (node (lf 1409359877) (lf 13208364209916567371814) (lf 15033172052) (lf 1409359877)) (node (lf 6789194545579406164104) (lf 1711436586065559612) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8523358271) (lf 3227973) (lf 8523358271) (lf 8523358271)) (node (lf 6107619411) (lf 1638563) (lf 6107619411) (lf 6107619411))) (node (node (lf 10109185075051814354963) (lf 15638012073) (lf 15436021862) (lf 10109185075051814354963)) (node (lf 4228243471) (lf 3187075) (lf 4228243471) (lf 4228243471)) (node (lf 9445602264933595480224) (lf 3359063) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8255152219) (lf 12885426228) (lf 8255152219) (lf 8255152219))) (node (node (lf 51131384569883) (lf 8523735087) (lf 51131384569883) (lf 51131384569883)) (node (lf 3557187603) (lf 3490073) (lf 3557187603) (lf 3557187603)) (node (lf 13490512069) (lf 3457393) (lf 13490512069) (lf 13490512069)) (node (lf 1826911) (lf 117660629778496) (lf 1826911) (lf 1826911))) (node (node (lf 56628003282983) (lf 679987) (lf 56628003282983) (lf 56628003282983)) (node (lf 1548349) (lf 3457327) (lf 1548349) (lf 1548349)) (node (lf 7315497029) (lf 3416479) (lf 7315497029) (lf 7315497029)) (node (lf 140202833862871) (lf 1925187) (lf 140202833862871) (lf 140202833862871)))) (node (node (node (lf 4630683653) (lf 130857454854310) (lf 983124) (lf 4630683653)) (node (lf 1925307) (lf 1720444884832075870) (lf 1925307) (lf 1925307)) (node (lf 516143) (lf 3162443) (lf 516143) (lf 516143)) (node (lf 1531274456545771540) (lf 15436374118) (lf 1531274456545771540) (lf 1531274456545771540))) (node (node (lf 3557007381) (lf 876643) (lf 1925240) (lf 3557007381)) (node (lf 1450033) (lf 3293443) (lf 1450033) (lf 1450033)) (node (lf 680003) (lf 3277149) (lf 680003) (lf 680003)) (node (lf 53332555817045) (lf 688180) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 319523) (lf 7449976913) (lf 319523) (lf 319523)) (node (lf 33538661720085) (lf 3309861) (lf 33538661720085) (lf 33538661720085)) (node (lf 1679555) (lf 3252619) (lf 1679555) (lf 1679555)) (node (lf 53332690001999) (lf 15772155968) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 6912532487) (lf 3080313) (lf 6912532487) (lf 6912532487)) (node (lf 68723839311917) (lf 3506485) (lf 68723839311917) (lf 68723839311917)) (node (lf 7449747535) (lf 3441023) (lf 7449747535) (lf 7449747535)) (node (lf 193520556818524) (lf 1015875) (lf 193520556818524) (lf 193520556818524))))) (node (node (node (node (lf 1335429) (lf 9445746397716005126304) (lf 14362935382) (lf 1335429)) (node (lf 10920940892388331929636) (lf 8389615675) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 106115557187741) (lf 3522871) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510223437) (lf 9664364560) (lf 6510223437) (lf 6510223437))) (node (node (lf 1122313) (lf 8121032807) (lf 14362280022) (lf 1122313)) (node (lf 4094009381) (lf 140754603065534) (lf 4094009381) (lf 4094009381)) (node (lf 105565935583406) (lf 3342667) (lf 105565935583406) (lf 105565935583406)) (node (lf 188022327492678) (lf 1335420) (lf 188022327492678) (lf 188022327492678))) (node (node (lf 46732801187861) (lf 8389501005) (lf 17046683768) (lf 46732801187861)) (node (lf 4362477609) (lf 3514795) (lf 4362477609) (lf 4362477609)) (node (lf 1630279) (lf 3490145) (lf 1630279) (lf 1630279)) (node (lf 68725987057741) (lf 1925172) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 1351717) (lf 1657385143260479536) (lf 1351717) (lf 1351717)) (node (lf 170428463464486) (lf 3457321) (lf 170428463464486) (lf 170428463464486)) (node (lf 1925339) (lf 3473785) (lf 1925339) (lf 1925339)) (node (lf 6376087639) (lf 688195) (lf 6376087639) (lf 6376087639)))) (node (node (node (lf 1335443) (lf 56631493189671) (lf 1638520) (lf 1335443)) (node (lf 97318121824421) (lf 68726792364093) (lf 97318121824421) (lf 97318121824421)) (node (lf 4362592303) (lf 3522881) (lf 4362592303) (lf 4362592303)) (node (lf 5839167571) (lf 11275624488) (lf 5839167571) (lf 5839167571))) (node (node (lf 110512261177481) (lf 15638257865) (lf 139653010145376) (lf 110512261177481)) (node (lf 4228243495) (lf 141304358772929) (lf 4228243495) (lf 4228243495)) (node (lf 175926223011888) (lf 3391829) (lf 175926223011888) (lf 175926223011888)) (node (lf 1835208) (lf 13087604776) (lf 1835208) (lf 1835208))) (node (node (lf 18790645768) (lf 7449927759) (lf 18790645768) (lf 18790645768)) (node (lf 797232803100295312) (lf 3375385) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12027664488512300269574) (lf 3359079) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 105181121531399715726917660) (lf 13087801408) (lf 105181121531399715726917660) (lf 105181121531399715726917660))) (node (node (lf 10773132750418740527108) (lf 1007667) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1573049) (lf 3244331) (lf 1573049) (lf 1573049)) (node (lf 6241787981) (lf 3219847) (lf 6241787981) (lf 6241787981)) (node (lf 8523604055) (lf 15033172035) (lf 8523604055) (lf 8523604055)))) (node (node (node (lf 2483101701) (lf 13208337187768711561254) (lf 15435874388) (lf 2483101701)) (node (lf 10994736881380318609442) (lf 1711436585126035516) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 516155) (lf 3293509) (lf 516155) (lf 516155)) (node (lf 5839151123) (lf 1335380) (lf 5839151123) (lf 5839151123))) (node (node (lf 3556941843) (lf 1925227) (lf 15436054630) (lf 3556941843)) (node (lf 7449600047) (lf 3195139) (lf 7449600047) (lf 7449600047)) (node (lf 9445602263833815416992) (lf 3424599) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6376087635) (lf 548916) (lf 6376087635) (lf 6376087635))) (node (node (lf 123708011454621) (lf 140203773452495) (lf 123708011454621) (lf 123708011454621)) (node (lf 483379) (lf 3522841) (lf 483379) (lf 483379)) (node (lf 8560226109437932765320) (lf 3482023) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 53332690034775) (lf 123158187999296) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 2751782919) (lf 1666398938913718322) (lf 2751782919) (lf 2751782919)) (node (lf 68723839311931) (lf 3375413) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315628109) (lf 3441021) (lf 7315628109) (lf 7315628109)) (node (lf 140202833862863) (lf 1597547) (lf 140202833862863) (lf 140202833862863)))) (node (node (node (lf 4630814725) (lf 1071984270166769830) (lf 1015892) (lf 4630814725)) (node (lf 1053944579064430754) (lf 1720444884832075838) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 8523341871) (lf 3195211) (lf 8523341871) (lf 8523341871)) (node (lf 1531270608053633044) (lf 1335403) (lf 1531270608053633044) (lf 1531270608053633044))) (node (node (lf 5704491029) (lf 1007723) (lf 1925244) (lf 5704491029)) (node (lf 3288719401) (lf 3326211) (lf 3288719401) (lf 3288719401)) (node (lf 811075) (lf 3318163) (lf 811075) (lf 811075)) (node (lf 68725987057755) (lf 14362001460) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 417827) (lf 7449976881) (lf 417827) (lf 417827)) (node (lf 1387141674136125476) (lf 3326245) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 1925325) (lf 3375481) (lf 1925325) (lf 1925325)) (node (lf 6510338135) (lf 12885884992) (lf 6510338135) (lf 6510338135))) (node (node (lf 88859811084653856798556166) (lf 25233924200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 33538661785629) (lf 3522869) (lf 33538661785629) (lf 33538661785629)) (node (lf 6375989319) (lf 3539327) (lf 6375989319) (lf 6375989319)) (node (lf 1585320401457348688) (lf 1597564) (lf 1585320401457348688) (lf 1585320401457348688))))) (node (node (node (node (lf 1597573) (lf 13060772241828601151522) (lf 15436677222) (lf 1597573)) (node (lf 10920940888539839889416) (lf 8523833435) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 106115557073053) (lf 3178813) (lf 106115557073053) (lf 106115557073053)) (node (lf 6510223377) (lf 15771762704) (lf 6510223377) (lf 6510223377))) (node (node (lf 2751537159) (lf 7047274537) (lf 126458870415456) (lf 2751537159)) (node (lf 7315234853) (lf 140754602934462) (lf 7315234853) (lf 7315234853)) (node (lf 1581121) (lf 3178833) (lf 1581121) (lf 1581121)) (node (lf 188022797295686) (lf 17046986878) (lf 188022797295686) (lf 188022797295686))) (node (node (lf 46732801122309) (lf 8389500973) (lf 17046683772) (lf 46732801122309)) (node (lf 3288670225) (lf 3547567) (lf 3288670225) (lf 3288670225)) (node (lf 56630687948871) (lf 3514795) (lf 56630687948871) (lf 56630687948871)) (node (lf 68725718556749) (lf 983092) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 29140078370853) (lf 1657385142991847472) (lf 29140078370853) (lf 29140078370853)) (node (lf 20804255794) (lf 3522857) (lf 20804255794) (lf 20804255794)) (node (lf 1053962173398220994) (lf 3506553) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 8523604059) (lf 1597524) (lf 8523604059) (lf 8523604059)))) (node (node (node (lf 1597587) (lf 61029808136231) (lf 17047289982) (lf 1597587)) (node (lf 101716705222821) (lf 1711436586065690716) (lf 101716705222821) (lf 101716705222821)) (node (lf 532543) (lf 3547567) (lf 532543) (lf 532543)) (node (lf 6107603027) (lf 1335348) (lf 6107603027) (lf 6107603027))) (node (node (lf 1187857) (lf 15638257833) (lf 15435915366) (lf 1187857)) (node (lf 3154436111) (lf 17249059040) (lf 3154436111) (lf 3154436111)) (node (lf 106115288670369) (lf 3490133) (lf 106115288670369) (lf 106115288670369)) (node (lf 6376104027) (lf 11275165736) (lf 6376104027) (lf 6376104027))) (node (node (lf 2293768) (lf 7449927727) (lf 2293768) (lf 2293768)) (node (lf 434227) (lf 3408153) (lf 434227) (lf 434227)) (node (lf 12027736546106338197510) (lf 3457383) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 123709890977949) (lf 13423345728) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 1368103) (lf 811091) (lf 1368103) (lf 1368103)) (node (lf 4228358203) (lf 3309867) (lf 4228358203) (lf 4228358203)) (node (lf 7315529805) (lf 3342715) (lf 7315529805) (lf 7315529805)) (node (lf 8523604047) (lf 15033983072) (lf 8523604047) (lf 8523604047)))) (node (node (node (lf 4630585349) (lf 13208364209916567142438) (lf 876628) (lf 4630585349)) (node (lf 1925293) (lf 2089087) (lf 1925293) (lf 1925293)) (node (lf 8523341883) (lf 3227975) (lf 8523341883) (lf 8523341883)) (node (lf 51132995624981) (lf 14362632278) (lf 51132995624981) (lf 51132995624981))) (node (node (lf 5704425491) (lf 893035) (lf 139653412798566) (lf 5704425491)) (node (lf 91277957943850287122137102) (lf 3227907) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 565315) (lf 3490135) (lf 565315) (lf 565315)) (node (lf 8255168603) (lf 1597492) (lf 8255168603) (lf 8255168603))) (node (node (lf 123708011454609) (lf 140203773452463) (lf 123708011454609) (lf 123708011454609)) (node (lf 417811) (lf 3178789) (lf 417811) (lf 417811)) (node (lf 876623) (lf 3359091) (lf 876623) (lf 876623)) (node (lf 69825498701915) (lf 126456722931776) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 6912548903) (lf 25233924200) (lf 6912548903) (lf 6912548903)) (node (lf 68723570860085) (lf 3391797) (lf 68723570860085) (lf 68723570860085)) (node (lf 5436465223) (lf 3359103) (lf 5436465223) (lf 5436465223)) (node (lf 1843297) (lf 983107) (lf 1843297) (lf 1843297)))) (node (node (node (lf 2617319431) (lf 127558852591782) (lf 17046683732) (lf 2617319431)) (node (lf 3288703013) (lf 1720444884831944766) (lf 3288703013) (lf 3288703013)) (node (lf 1040447) (lf 3244363) (lf 1040447) (lf 1040447)) (node (lf 1531274456545656852) (lf 1925283) (lf 1531274456545656852) (lf 1531274456545656852))) (node (node (lf 3556941829) (lf 1941739) (lf 17046683755) (lf 3556941829)) (node (lf 4362477615) (lf 3350935) (lf 4362477615) (lf 4362477615)) (node (lf 1630403) (lf 3375457) (lf 1630403) (lf 1630403)) (node (lf 68725718605909) (lf 15033172020) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 811043) (lf 7315726417) (lf 811043) (lf 811043)) (node (lf 1387141674136125460) (lf 3162407) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 1695939) (lf 3408249) (lf 1695939) (lf 1695939)) (node (lf 6510338127) (lf 12885917760) (lf 6510338127) (lf 6510338127))) (node (node (lf 1384489) (lf 25233924200) (lf 1384489) (lf 1384489)) (node (lf 68723570810925) (lf 3359031) (lf 68723570810925) (lf 68723570810925)) (node (lf 7449862223) (lf 10939924496) (lf 7449862223) (lf 7449862223)) (node (lf 193520556818512) (lf 17046683715) (lf 193520556818512) (lf 193520556818512))))) (node (node (node (node (lf 1335431) (lf 129757942939812) (lf 1638507) (lf 1335431)) (node (lf 10920940892388331929608) (lf 114248139091603012690067514) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1564735) (lf 3350935) (lf 1564735) (lf 1564735)) (node (lf 12396644407632502292496) (lf 10469408796) (lf 12396644407632502292496) (lf 12396644407632502292496))) (node (node (lf 2751537157) (lf 66527500754985) (lf 15772418144) (lf 2751537157)) (node (lf 7315365933) (lf 1153061708313116862) (lf 7315365933) (lf 7315365933)) (node (lf 175926223028284) (lf 3211601) (lf 175926223028284) (lf 175926223028284)) (node (lf 122060220711062) (lf 11274715176) (lf 122060220711062) (lf 122060220711062))) (node (node (lf 10134634630) (lf 1957999) (lf 10134634630) (lf 10134634630)) (node (lf 106114751766697) (lf 3383707) (lf 106114751766697) (lf 106114751766697)) (node (lf 56630151012359) (lf 3228003) (lf 56630151012359) (lf 56630151012359)) (node (lf 68725718556701) (lf 1015860) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 29139809902597) (lf 1657384043480219696) (lf 29139809902597) (lf 29139809902597)) (node (lf 20804157478) (lf 3162411) (lf 20804157478) (lf 20804157478)) (node (lf 1679437) (lf 3539321) (lf 1679437) (lf 1679437)) (node (lf 69825364418639) (lf 14362001475) (lf 69825364418639) (lf 69825364418639)))) (node (node (node (lf 873787397950718084) (lf 13208364209916567371846) (lf 14362001492) (lf 873787397950718084)) (node (lf 128105521225897) (lf 1711436586065690684) (lf 128105521225897) (lf 128105521225897)) (node (lf 4362592303) (lf 3178821) (lf 4362592303) (lf 4362592303)) (node (lf 5704933395) (lf 12886237248) (lf 5704933395) (lf 5704933395))) (node (node (lf 3422724115) (lf 128108608430249) (lf 15772467302) (lf 3422724115)) (node (lf 7449468967) (lf 3162371) (lf 7449468967) (lf 7449468967)) (node (lf 9445602264933595545760) (lf 3539285) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6241869907) (lf 15771959336) (lf 6241869907) (lf 6241869907))) (node (node (lf 18790645768) (lf 8523735119) (lf 18790645768) (lf 18790645768)) (node (lf 3959857203) (lf 3424537) (lf 3959857203) (lf 3959857203)) (node (lf 127008023060679) (lf 3285391) (lf 127008023060679) (lf 127008023060679)) (node (lf 123709890863261) (lf 12885590080) (lf 123709890863261) (lf 123709890863261))) (node (node (lf 3154452519) (lf 811059) (lf 3154452519) (lf 3154452519)) (node (lf 8254890043) (lf 3326251) (lf 8254890043) (lf 8254890043)) (node (lf 6241755205) (lf 3391869) (lf 6241755205) (lf 6241755205)) (node (lf 140202833862875) (lf 15436636262) (lf 140202833862875) (lf 140202833862875)))) (node (node (node (lf 2483200005) (lf 130857454854342) (lf 1925204) (lf 2483200005)) (node (lf 1925295) (lf 69826438225983) (lf 1925295) (lf 1925295)) (node (lf 8523341883) (lf 3342663) (lf 8523341883) (lf 8523341883)) (node (lf 1531274456545771588) (lf 15033720928) (lf 1531274456545771588) (lf 1531274456545771588))) (node (node (lf 46732801122323) (lf 909419) (lf 983147) (lf 46732801122323)) (node (lf 16040452263) (lf 3252619) (lf 16040452263) (lf 16040452263)) (node (lf 581699) (lf 3178845) (lf 581699) (lf 581699)) (node (lf 1810525) (lf 1638452) (lf 1810525) (lf 1810525))) (node (node (lf 303139) (lf 1144045712696787118) (lf 303139) (lf 303139)) (node (lf 33538661834789) (lf 3227941) (lf 33538661834789) (lf 33538661834789)) (node (lf 12175328519692063703106) (lf 3391859) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 6510338139) (lf 12885778496) (lf 6510338139) (lf 6510338139))) (node (node (lf 6912598055) (lf 25233924200) (lf 6912598055) (lf 6912598055)) (node (lf 68723839311925) (lf 3424565) (lf 68723839311925) (lf 68723839311925)) (node (lf 6376005711) (lf 3383707) (lf 6376005711) (lf 6376005711)) (node (lf 1585320401457348688) (lf 1597560) (lf 1585320401457348688) (lf 1585320401457348688)))) (node (node (node (lf 4764803079) (lf 130857387475110) (lf 14362173526) (lf 4764803079)) (node (lf 4094042157) (lf 1720444884026638398) (lf 4094042157) (lf 4094042157)) (node (lf 140200686117051) (lf 3260747) (lf 140200686117051) (lf 140200686117051)) (node (lf 1761367) (lf 983075) (lf 1761367) (lf 1761367))) (node (node (lf 5704425477) (lf 1958123) (lf 17047576702) (lf 5704425477)) (node (lf 3288703017) (lf 3416479) (lf 3288703017) (lf 3288703017)) (node (lf 1613893) (lf 3408225) (lf 1613893) (lf 1613893)) (node (lf 53332555767885) (lf 15435874356) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 1351843) (lf 7315529777) (lf 1351843) (lf 1351843)) (node (lf 1387137825643986964) (lf 3211559) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1925327) (lf 3424633) (lf 1925327) (lf 1925327)) (node (lf 8523620447) (lf 1638467) (lf 8523620447) (lf 8523620447))) (node (node (lf 26940786663461) (lf 8523849851) (lf 26940786663461) (lf 26940786663461)) (node (lf 68723570810909) (lf 3424567) (lf 68723570810909) (lf 68723570810909)) (node (lf 1712209) (lf 9664102416) (lf 1712209) (lf 1712209)) (node (lf 193520556802128) (lf 17047249022) (lf 193520556802128) (lf 193520556802128))))))
set_option maxRecDepth 65536 in
private def p2553613 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd02143c23b050d 0x7e4167c2cf06c2 0xd0602081c10092 0x474223c27f0539) (w 0x112e0c581a08893 0x11361468269032d 0x47e08f81210135 0x692090c2690539)) (q (w 0x10406e444f83b6 0xddc1984451819a 0x84c13780e688a7 0xbf61bb82fc88ab) (w 0x33402480e50596 0x112222cc04108af 0xdc41b7444983be 0x116e124829a86df))) (q (q (w 0x39222ec4530595 0xde4180829d04d6 0xccc19a82c10586 0x117e13881a08667) (w 0xdd2230c0cd01c9 0x62c0d1446386ee 0x119e01c80dc88cb 0xdd61ba837706b5)) (q (w 0xddc194446984f2 0xddc19e43298662 0xb1c1aa8272867b 0xd561118264858f) (w 0xcc2235c3710655 0x53c10e4331867a 0x11b61a28342867b 0x38a237c2690531)))) (q (q (q (w 0x37a056c0b1015a 0xb0c1b240b1819a 0xc821a1c34304f2 0x24c0ab82ed0676) (w 0x24c15e82ee88e3 0xbd41b8835c85df 0x2c423ac27908e7 0x11e61b882f488ef)) (q (w 0xe861d083f7001d 0xfde196834505f1 0xd7a23dc3450659 0x9dc184c30906c2) (w 0xd7223fc12908fb 0xddc1a5448188d6 0xdde138819a8697 0x682176c2ed0125))) (q (q (w 0xd841b941218242 0x121613880dc8907 0xbfe1bc836105fd 0xbac1b0c3590569) (w 0xd8418e43798002 0x36a1b0c1570002 0x3340714487819a 0xaee15e82ba8913)) (q (w 0xaf618083450669 0xac6158830f0281 0x39a180c1570632 0xb1416942bd857a) (w 0xc3e01d838685a7 0xcb414882690331 0xbe416082c306e6 0x2160c45105ee))))) (q (q (q (q (w 0x66215ac2b7056a 0xa3215bc0df04e2 0xb1417242c382e2 0xbde162830285cb) (w 0x39a181c0410161 0xb1417d432d84e2 0xbee1bc8092858b 0xa32175c2eb0125)) (q (w 0x55a19ac19904d2 0xd4c1a8431d863a 0xbd41b882cc86a3 0xc3e020830e85eb) (w 0x6721b9c0410095 0xa7215fc2bf0656 0x11ac166429d84d6 0xb8e1a982e28657))) (q (q (w 0xabe00082b1055d 0x122158c2bd0345 0x3a215ec1990656 0x334073432b821a) (w 0xcb619681a286f3 0xa3a1c3c03d009d 0x83a245c24501fa 0xa62246c1a304da)) (q (w 0x71c0cc448f8492 0x95612a809a838f 0x662248c1f10549 0x26a194c44b0652) (w 0xd3204dc103020a 0x50c10e410386a6 0x120c1af410580da 0xd7e13a834d8522)))) (q (q (q (w 0x114c1ad448384fe 0xdd61ba82748927 0x125613a84930341 0xdd422344978316) (w 0x9d4240819886eb 0x12660c582290903 0x9d215dc2bb0001 0x924131449b86b6)) (q (w 0xc2e186830a893b 0x71a062c0c50705 0x62c19441c78086 0x9e41848128861b) (w 0x95e11f82568653 0x50203dc05900f5 0x4dc0a54141826a 0x53609b814c8297))) (q (q (w 0x1a2102c2390409 0x15c035406980ae 0x1ae15c800080af 0xc2000c2b30001) (w 0xb9c04940318592 0x24e17480928567 0x55a05ac2f10169 0xc6c0ab42b98632)) (q (w 0xb9e18f81568593 0x55a174c32102ad 0xd1c10241578646 0x8161a4820485e3) (w 0xa1a139c35704e5 0xdc4139428786da 0x2d61a980b484e7 0xc2168c34505a1)))))) (q (q (q (q (q (w 0xda416e4031868a 0xace1b482b285bb 0x215cc3690571 0xdac049400186d6) (w 0xb261b582c88127 0xc4216bc35905ad 0xd6418a431186b2 0xbc61ac82f0862b)) (q (w 0xc4a173c34f05cd 0xcec03543138676 0xba619d82e880d7 0x3a16dc30705b5) (w 0xfcc007415d82ba 0x4f609e800e860f 0x3a0acc159001d 0xeac007416182c2))) (q (q (w 0xc6e1f0800e8633 0x3a18fc3e5001d 0xfec00743218796 0xcee1ff800e8647) (w 0x3a1a2c3e9001d 0xfb4007434787de 0xd3e1da800e8693 0x592007c381001d)) (q (w 0x140b2400d801a 0x260048164800b 0x8120b2c39b060d 0x174178420580ba) (w 0xbc61c5831880bb 0xc7a183c3910635 0xe3c19043198726 0xc7e1d183228637)))) (q (q (q (w 0xd12190c3a50675 0xe641a34323872a 0xd161cb83488677 0x3a1a3c38d069d) (w 0x11f4095400f86fa 0x446088847e8693 0x33e06880cf05f5 0x3921a7c10d01c9)) (q (w 0x11821a9c37b05ee 0x11cc06e4357823a 0x49a1acc0cd04ee 0xba21b4c2770612) (w 0xd3a1b5c1e903c6 0xc2413c436d819a 0x63c0c683608613 0x11ac1bb80dc86c3))) (q (q (w 0x60c0ab437188f2 0x75c0fc43778302 0xdee06982fa83af 0x6721bec0d501c9) (w 0x6e40eb43818036 0xe0e01a80488373 0x6641c7c27101c9 0xb34165846b05fa)) (q (w 0x1cc07342cb8092 0xe560c181fe80e7 0x7fa1d5c0250099 0xc1408043b58382) (w 0xa3411d80ef0566 0x8ec14640ef8526 0xf8614182908797 0xf9609c8135032d))))) (q (q (q (q (w 0xf2a192c2b90649 0x27c14943cb846a 0xf8607983e0813f 0x13e013803f009d) (w 0x49a1f4c14f042d 0x27a079c0f30212 0x40c1b1409f8142 0x5b422640a184f6)) (q (w 0x3e417d410382d2 0x14004832285f7 0x65a1f6c421001a 0xbfc22443ef831a) (w 0xe0c02782b485ff 0x7040fc43f38756 0xffe1bb81fe87f7 0x39a224c0210295))) (q (q (w 0xbb4035844d80f2 0x5e40ba820e88e7 0x127e0ee81fc82f3 0x11ac250c35d04f1) (w 0xd7e134835e8947 0x1202252c46d06c9 0x90410344a78316 0x7e419881a08953)) (q (w 0x12ae124829e8663 0x1236229834b0919 0x6ec0e981910661 0x9fc234829a83a7) (w 0xdf403b837a8537 0x662198c0e901ca 0x9e20d9c1ad0366 0x4dc0d1837b8926)))) (q (q (q (w 0xbf41ad44938272 0x12be07284ad84f2 0x122258c0cd01b9 0x7041f244b385a6) (w 0xe601c804887cb 0xf921fbc3f701b9 0xd6c13c43e58946 0xd6c22984648947)) (q (w 0x124c1f3446584f2 0xf961f283e287cf 0x9e20f9c1f3054d 0xb5c034449386ca) (w 0x286050820e896b 0x9ca25bc2f708c1 0xbdc1ab44b9819a 0x12f602982028977))) (q (q (w 0x12ba25fc2f701cd 0x11a422344af84d6 0xb442494469823a 0xf9a260c04d0927) (w 0xd9a1efc3df0352 0x4aa1f3c27b0966 0xf7c1fa412b8612 0xc241f283ea8613)) (q (w 0x7e2184c3f907ea 0x5fc10143df83b6 0x7c415043e583a2 0x12ce020804887f3) (w 0x55a261c45f01cd 0x11c2262c173035a 0xaea263c1150236 0x392264c037008a))))))) (q (q (q (q (q (q (w 0x132e22982fd08be 0x682067c0cf01b9 0x1a21bdc18b06f6 0xbac03582d700e6) (w 0x29414942d785da 0xdbc23c80fd01b6 0x39c01081a2899b 0xd9c1ad82f708a6)) (q (w 0x124e2498048899f 0x125615481d10929 0x126a237c46f0341 0x12fc1b3449b85fa) (w 0x16c02c80e6897f 0x9e202cc39f095a 0x8a413b405b897e 0x6fe0df8394873f))) (q (q (w 0xb0223ac47501b5 0x126c24444ad8382 0x17609d805c897f 0x131209dc13b0409) (w 0x7140814205846a 0x8d602c82ae8207 0xabe17e84530985 0xbf6024845d0895)) (q (w 0x117613a84a503fd 0x8d40ab81bd032d 0x39a252c0590576 0xb0c0cb44c381aa) (w 0xb0e1b7846b038a 0x65c148801905f5 0x1641b7846b0332 0x131604e805685f7)))) (q (q (q (w 0x13460f5811d0241 0x95610f823f04a9 0x24002800d001d 0xd3413c400f870a) (w 0xe1607c8290869b 0xa1614281e10531 0x682237c1eb08dd 0xc5c0a641e383c6)) (q (w 0x7f40b581f889a7 0x602c800083f3 0xaea1b0c05906c1 0x16415a42bb80b2) (w 0x1ae02c806a856b 0xbba176c05905d9 0x16417542ef80b2 0xace02c82b285d7))) (q (q (w 0x3ba049c0590125 0x16423840ef80b2 0xfce02c83f288e3 0xcc2239c05908e5) (w 0x164263433180b2 0x33e02c80ce898f 0xb5a264c0590991 0xb8403d405980b2)) (q (w 0x1ac17642d780d6 0x1a403582d889ab 0x14004834489af 0x55a1a2c427001a) (w 0x3641af44d98576 0x8421afc1c1033a 0xbdc1a580e704de 0x118226dc36706b6))))) (q (q (q (q (w 0xcdc0e444dd820e 0x5c26b41c98572 0x122219bc0db01ba 0x131c238829b015e) (w 0x3f407a81c5037a 0xa640bb82608913 0xd441ad8463049e 0x12dc19744df86c6)) (q (w 0x11ac15b432f820e 0xade1b3835d058a 0x12de13a84b706cd 0x54410344e1820e) (w 0x8fc10c82170116 0x8a41d7408b847a 0x22e11084090116 0x10e404584e10871))) (q (q (w 0x9fc22d408b8786 0x86623083c282a3 0xd1222dc49b020e 0x88c22d449b83be) (w 0x22e21c808b085e 0xd7e0e0835f032d 0xa040cc80d90521 0x6041af8301031a)) (q (w 0xaa40e881f70306 0x3661a282ad0382 0xdc19381b30591 0x7c13684a5030e) (w 0x84414c824302ee 0x127413f8265042a 0x7d4155843f0492 0x57c0ad823f01b2)))) (q (q (q (w 0x10ec1f8823302c6 0x118c23683510872 0xd8c235836f0696 0x19c1ae835b06ca) (w 0x10e4041808704ee 0x2e403a83c3082e 0xb41d782250116 0xb604b80950196)) (q (w 0x10e206cc325030d 0xb4171836304fa 0xa62016c3af044a 0x61e124827f03be) (w 0x61c10ac2a3087d 0x9d41ad8463047e 0xa9a0c3c43b0872 0xa4413f843f0402))) (q (q (w 0x4bc078823f036e 0x8fc15142018876 0x9941f28298855b 0xab421f824904fe) (w 0xdbc23183510402 0xe7c1ae835b06c6 0x61c21380550876 0xc020c3c439044a)) (q (w 0x126414281970032 0x9241f882330316 0xfb40d484088403 0x5dc10181b70402) (w 0xa64121817f03a2 0x92413f849d04ca 0x57c0ad82ad087e 0xd74235822502c6)))))) (q (q (q (q (q (w 0xd8c1a8835b08c6 0x10e420b83af073e 0x6040ea84c68403 0x99414c8243048a) (w 0x92413f8151093a 0x85411283f10466 0x118c1a88201068a 0x10ec1cf835b06c6)) (q (w 0x8fc05c8187025a 0x22c0b1815f02b6 0xebc04b80950196 0x11c2016c439005a) (w 0x125c20b40cb848a 0x11740e08416825b 0xab41558345030a 0x58c0af80c9001e))) (q (q (w 0x10e4111802d02b6 0x1082045c43b0116 0x61421381a908de 0x114c231835106aa) (w 0x92413a835b06c6 0x10fc21c82230872 0x57c064800f0116 0x2e4016815b02c6)) (q (w 0x1041f3400f8812 0x114c23184d0805b 0x8ac204408b86b6 0x134a064c00f085e) (w 0x70406c41518576 0x3661f88233037a 0x85c0a18465082d 0x56e11f83e90842)))) (q (q (q (w 0x10bc06484090872 0x11fc21c400f801e 0x118c14e80e28193 0x38e1b3835b05ee) (w 0xd9c17b838f0345 0x121a0afc35b08a6 0x1041b8416380c6 0x58c103813f082e)) (q (w 0x3dc21d4163847a 0xd741b382c502c6 0x58e00783d904f2 0x61e11f81f10551) (w 0xf620b1c1630785 0x8fc1fc41d5821a 0x80e02082fc8403 0xd220b1c1630871))) (q (q (w 0x2e406442158146 0x3c0b1822107b2 0xa32007c00f03aa 0x36a064c281037a) (w 0x934238406380c6 0x756076847082c7 0x11ca11ec45f06a5 0x442124c03d0066)) (q (w 0xebc06184390452 0x6f408b84708223 0xa4408bc3f10466 0xa16127825104fe) (w 0x28c044802901b1 0xfc411981bd08e2 0x7140ea402982d6 0x96c146828f037a))))) (q (q (q (q (w 0x8cc1ba8299049e 0x36613f843907e2 0x75612181c50519 0xa641ba836f0509) (w 0x118c1ae843b04fe 0x10e4114827d06b6 0x3b41f982ea850b 0xfc41198245050a)) (q (w 0xa64128837505a6 0x118c1b3843b04fe 0x10e4114827d06b6 0x99c0768028850b) (w 0x10e4114828d051e 0xa412182848053 0xdd414c8251049e 0xd6c231836f05ca))) (q (q (w 0x10ec13f836306a2 0x8a413e836706ba 0xfcc18e40298872 0xc14020810084a3) (w 0x8cc23882b30366 0x794128410187e2 0xb4c0f2c3f10466 0x10e4114827d06ce)) (q (w 0xec0d942518052 0xfc411984710202 0x5dc12782648203 0x93c0ea8250849f) (w 0xd8c1a8836f0052 0x9f41ae843b04fe 0xebc20b84390452 0x10e408b84828053)))) (q (q (q (w 0x45c0768100822f 0x96c121829b03da 0x10ec05f80bb01b2 0xdbc1ad846308d6) (w 0x10e4114827d06ba 0xa340e281e48203 0xb4c06c810109be 0x9fc1ad846306de)) (q (w 0x9f41b3835d0876 0x2fc05d84390452 0xebc0888029082e 0xf6415582a08053) (w 0xad2080c0c301b3 0x9417584950326 0x43c02680f3004e 0x10e41f88233047e))) (q (q (w 0xd9c08382d30616 0x9c0c38420804f 0x41c1514027820e 0x4aa079c23f0996) (w 0xa421f802701f2 0x10ec1d7822904fa 0x1082013c4270872 0x3ce155820101e6)) (q (w 0xd6c079802707b1 0x109c21c822904fa 0x4a41d78029087e 0xd9c07983d90616) (w 0x10e4114827d06b6 0xebc014843f084e 0xd6c07983d90186 0x10fc1d7822904fa)))))))) (q (q (q (q (q (q (q (w 0x9e21c84270052 0x10fc11f81070551 0x9c079c1d10052 0xebc114847e81f3) (w 0x8fc06c80f90872 0x9c0e88029087e 0x9c0e88101084e 0x10fc1d7823f084e)) (q (w 0xfec20b40278052 0x9f41b2846d0876 0x9c1d782290053 0xbdc10c80f30872) (w 0xebc114827d06ce 0x8b410d40278872 0x9c11f848f085e 0x4b206cc26900da))) (q (q (w 0x10fc12a842f0446 0x684036814301b2 0x114c23182af034a 0xe7404a827906b6) (w 0x131a04ac4390132 0xa3c0e281bd048a 0x10e41f882330906 0x90c0ab40d984fe)) (q (w 0x66414682ef031a 0xf0c020848901fa 0xbdc1f8823301b2 0xd741b7846b06ce) (w 0x46c13f843904f2 0x11a421d40d9822a 0x41c0c3843f0872 0x3ce04a8421084e)))) (q (q (q (w 0x61a07cc22f02b5 0x80415580990246 0x118c223843f012e 0x10ec213827906b6) (w 0x3cc21c80950842 0x88c1f4842e812b 0x25e21c823f0442 0xa621c80290129)) (q (w 0x10840e080410619 0x10241e18097082e 0xa6014843b012a 0x2560b5817304c1) (w 0x25e00f801d0659 0x98204cc0210575 0xdbc121828d02d6 0x3ce1b1835106ba))) (q (q (w 0xa5c079848b098d 0x8cc13f81e703c2 0xdbc21d802907e2 0xd9c17b846106ba) (w 0x3dc031809081e7 0xa9c15583d901d6 0x41c21f806d0046 0x118407980e7009a)) (q (w 0xb4c16283c3019a 0x108413e836705ee 0x744013800f047e 0x109c21c843b0052) (w 0xa2c1c08068801f 0x36415984df05aa 0x9c03e82330236 0xd74235843b04fe))))) (q (q (q (q (w 0x10407e80f501ca 0xb1417b84510606 0x10e421d827706ce 0x8e20b83c3019a) (w 0x3dc093847d0871 0x61c155810707b2 0xf0c011843f0402 0x3e21d8427001e)) (q (w 0x10fa011c1df0051 0x8fc08380230552 0x1184007802903a2 0x9f41b382f70786) (w 0x3e4204400f8872 0x9c0078223085e 0x62c161400f8872 0x9e17b836c8047))) (q (q (w 0xbaa014c08b04f9 0x11415a4063896a 0x246012804a8117 0x36600f8021010d) (w 0x3ae0be817704c9 0x3ce041821500ad 0x5b41028235032d 0x3cc106835504c6)) (q (w 0x52403582bb05b2 0x62c22581a301d6 0xd74235836705ca 0xd401f835b08a6) (w 0x9ec1b183510186 0x3e60d882c681e7 0x40617383390395 0x36615d80d90345)))) (q (q (q (w 0x4460de82810699 0x21208ac10b0661 0x131401281a30042 0x21616d80d90576) (w 0x99c05d809f01dd 0x36600a8234813f 0x12c0bd80150601 0x112c0d980158346)) (q (w 0x62c0cc819b02de 0x45e14580e081df 0x4d422983c10029 0x8e406882c6802b) (w 0x12c07780d90476 0x6cc0488453002a 0x6640cd816f026a 0x11ac1b382d30316))) (q (q (w 0x125c13d835b06ba 0x94079814c802b 0xb4c0d1817b009a 0x114c1d98085062e) (w 0x9ec1b382e506b6 0xec4020818b006a 0x24600a8041092e 0x65c0b48171013d)) (q (w 0x5ec0f18157038a 0x24409283c70346 0xd41d983c1010a 0x62c00a80410076) (w 0xdbc235836705ca 0xd441ad845306ba 0x13c24b827b06c6 0x5613d836705a6)))))) (q (q (q (q (q (w 0x114c1b382d301dd 0x1041d683a906b6 0xd742358015074e 0x5c044403b84f6) (w 0x8e416340178022 0x2ec175404f8476 0x43c1754085817e 0x5bc11a40898212)) (q (w 0x47a048c1990336 0x3c04d409f801e 0x1600780048137 0x32004c00f0011) (w 0x34c163400d801e 0x15e0528056801f 0x11c2007c283001d 0x10424040bf8226))) (q (q (w 0xf22079c3b101b3 0x33426740d981b2 0x32a087c4c90213 0xa4c054828302e2) (w 0x26e078809b0522 0x23c04684a904c5 0x44404d408d8172 0x31c04f408f81e2)) (q (w 0x23204dc12f0266 0x2361538131048e 0x12bc01080230469 0x26c046810701d2) (w 0x68c09f817b011e 0xdbc2298351032e 0xd6c1b182f708d6 0xaac029836706ba)))) (q (q (q (w 0xf1c1de838d04f6 0xfc01a80410766 0xec0e881db061e 0xee253818b01b2) (w 0xee01d818b01e5 0x542029c18b021d 0xf8404b82fb022a 0x62c0d1836f070a)) (q (w 0x82c177813a811b 0xdf426182730216 0x2640d1402f805e 0x55c086832b06fa) (w 0x8c135834e811f 0x114c0bd81a28047 0x2660c5827506b6 0x68c017808d0099))) (q (q (w 0x26404781b5070a 0xd9c16982f70612 0x65c00c835b08a6 0xf84253818b08d6) (w 0xec13a835d06de 0xd9c17b803b0046 0x1ea011c27506ba 0xdb41e3402f8416)) (q (w 0x9d41b382f70046 0x1041de40238076 0x23612382a68077 0xe0c01f80970575) (w 0xb4c2298049009a 0x9ec1b3835b05ee 0xc24047c1e902ae 0x26601181ad038a))))) (q (q (q (q (w 0x8c0d681c5011d 0x2fa047c3b3078e 0x11841ac811901fa 0x9d41b382f700a6) (w 0x23c0e283eb02ae 0x7a401181c1035a 0x6b40f481008137 0x11ac0c5819b02de)) (q (w 0xe41f5827b06ba 0xec13d836705a6 0x26c047802303b6 0xb7c01782c68073) (w 0xdc0298001050e 0x44c0b7819b008a 0x40407381a30232 0x5404c81e908c2))) (q (q (w 0xe40fa8023035a 0xc24066818b0212 0xd74235836705ee 0x23c13b835b08a6) (w 0x3ec01884d68003 0x3740cd801b00a2 0x11ac00080430162 0xd9c1ae8365058a)) (q (w 0x9dc08480cd0612 0x8c00a818b011e 0x6c0484001892e 0x2f4194401581c2) (w 0xbe055807a8047 0xb4c235845301dd 0xc61b3835d06b6 0xe601a803f0575)))) (q (q (q (w 0x201dc1350601 0x29406d40018052 0x14605180688053 0x2029c4bb06cd) (w 0x12e41ae40698782 0x8e411d818b04ea 0x54a000c0690002 0xcfc1ef4069827e)) (q (w 0x23e0e0819908d6 0x2460e681cf0019 0xb5a04cc0010789 0x11ec077409b803a) (w 0xbcc17c845305a2 0xdc204fc04108a2 0x1b407340a98036 0x7140de84708163))) (q (q (w 0x2fe0c281fe817b 0x23e020818b011d 0xaf2044c4b50111 0x1142063c0410316) (w 0x44c23c82ef01fa 0x12cc22c82cd0232 0xbf41fa81e902ae 0x10406381c5037a)) (q (w 0x26604c80010882 0x136204fc0f7013d 0x1352065c149028a 0x52415840d980f2) (w 0x541b840ef80f2 0x116200ac47908d6 0x8a41d340f3820e 0x9cc06683c081f7))))))) (q (q (q (q (q (q (w 0xc0c02884508203 0x8ec11c810080a3 0x42e12581628203 0xd8206dc06501b5) (w 0x4dc0a8410f8272 0x32e09b80ca8223 0x1292085c2370215 0x19c06f410f821e)) (q (w 0x46e0a083ee822b 0x12208fc2230809 0x2741334123859e 0x13c049409d814a) (w 0x1ec16b82df0326 0x4c04b80a301da 0x39c02584b10156 0xb4c162845308c2))) (q (q (w 0x9e41b3835b05ee 0x13e18480cd08ee 0x692029c05304f1 0x16203dc0e70042) (w 0x16618480cd00ca 0x12c2032c1930341 0x9ea049c04905ea 0x41c046409789b6)) (q (w 0x2361ad815f091a 0x23422981d10349 0x8f4090408d86b6 0x28e0f5811d0666) (w 0x48601e80330575 0x872092c22307a9 0x282093c14f045e 0x12140cc40a1844e)))) (q (q (q (w 0x4b60ee81fa8257 0x10e02183f7038d 0x1002097c10d06d1 0x34400a41338352) (w 0x44024401584e2 0x3f406d4011809a 0x34c00e84d481a3 0x3940748011009a)) (q (w 0xbdc1be82d30046 0xf42011c27906ce 0x3dc23a40d38002 0x22e01b808a81b7) (w 0xde01b818f0331 0x39a09ac22704f5 0x11c0d3413780ea 0x844224820e808f))) (q (q (w 0x2c02083188273 0x50e1c680070006 0xd74235836f0669 0x214075414984f2) (w 0x60418882f103ee 0xec0a082210462 0x63409f801b040e 0x11b41a88199033a)) (q (w 0xd941b182b708d6 0xe441cd805f06ba 0x90c12082c101ea 0xd1c1c981c10292) (w 0x2c00183a10286 0xe8413c83a3000e 0x17e003800b0006 0x4741d282ab0921))))) (q (q (q (q (w 0xc1a09fc0e5020e 0x49c1c541438352 0x88c11483990722 0x2c00183a100c2) (w 0x1040274061800e 0xe4c00082230452 0xc00383470742 0x33409f41278016)) (q (w 0xd9c17b805f072e 0xc8c030834704ee 0x2c00183a1024e 0x3dc1d1405f800e) (w 0xe8402f831b025e 0x49c1918061068e 0xe003800b0006 0xe82003c1bd0521))) (q (q (w 0x6e41ff400b84f2 0x88c10e833a80bf 0x186001813d0442 0x8e09480c10045) (w 0x87410b80b704ad 0x5640a1849a816f 0x306001816102ba 0x91c10f806d01c5)) (q (w 0x304255829f0676 0xe8408e813d04f2 0x2dc19d40c18006 0x57409e82210446) (w 0x2de1d082950006 0x9dc1ad84630181 0xc7a05bc0b70742 0x2c1b2846d07f6)))) (q (q (q (w 0x7440f883450632 0xc0ac816102ba 0x4f402380b70642 0x33402d400b8006) (w 0xe8404c806100da 0x2c1f6831902ca 0xc0ae815902c2 0x3fc0214003868e)) (q (w 0x10e06681368017 0x7fa023c2c5090d 0x16e0e081030686 0x114c15781050349) (w 0x17e177805e80c3 0x65a04cc0190075 0x4c23b406980d2 0xeea05bc387007a))) (q (q (w 0x3061dc83c50002 0x38e072802f01cd 0x40413c83090061 0x7c26040318316) (w 0xdec0d1817b0222 0x88c0c5803f006a 0x9e41ad84530002 0x262018c4a10062)) (q (w 0x2660cb81990796 0xa07bc2ab0979 0x3fc2334003800a 0x3fe115833c800b) (w 0xd6c17b834b08a9 0x89c03a813506ce 0x40e01884408203 0x1c612680710421)))))) (q (q (q (q (q (w 0xa32065c0110195 0x4160e181f702da 0x76c22780650195 0x464076805e8197) (w 0xf04148828d014e 0x11b41ae836f0766 0x7041e2827d06ca 0xc44042405f878e)) (q (w 0x26400c80eb0282 0xa041418199032e 0x3fc1df401984d2 0x3a203ac06d00ea) (w 0xbdc1e0801900be 0xd741b7846b06ce 0x3ec13e836306a2 0x1d41e381c1078a))) (q (q (w 0x16a00cc3a7076e 0x9f41ae836f08d6 0xa34134809880bf 0xc4c08d40858192) (w 0x15c16a82d90572 0x97c04380830026 0x640fb8181010a 0xf1c0e0807500be)) (q (w 0xb941d983c1076e 0xd741b7846b06ce 0x3ec13e836508da 0x3ec06083c5074e) (w 0x661e283bd0772 0x18202bc4a30789 0x5141db83bf045e 0x76402b8453034a)))) (q (q (q (w 0xba02bc3bd0032 0x41417482e10196 0x68401082690322 0xf0415784cb034a) (w 0x15c00c807d0766 0xd741b7836705a6 0xd94236835b08a6 0xf141e383bd04f2)) (q (w 0xf1a017c3bd03b6 0x9e41b2846d07f6 0x15e1de83b9078a 0xefc138814f00d1) (w 0x13400e809701ce 0x96412e810f0462 0xac0bf82f70766 0x6405f837f076e))) (q (q (w 0x5dc0248035007e 0x15c1b2846d076a 0x11ac02d83c10382 0xb4c1ae836f078e) (w 0xee41e2827906ce 0x21401783bb077a 0x15c02d83b502ee 0x11ac1dc83c70382)) (q (w 0xd94236835d06de 0x661e283bd04f2 0xee2015c06d01fd 0xbe1e283bb0062) (w 0x6401781a9076d 0xbe08c809a8033 0xd5a01ac0410959 0x3d4258405785fe))))) (q (q (q (q (w 0x3d4141834c80b7 0xb5c0ed807a80bf 0x39c05580d880c3 0x442034c0cd08c2) (w 0x7e40ba801f0196 0x76c0e9844f03fa 0xd94236835b08a6 0xd9c1698011009a)) (q (w 0x1d61b9841c80db 0x38203dc041056d 0xcc19b407d814a 0x7bc152408381ba) (w 0x21e12981f2810b 0x734001c0090005 0xa004c1cf0122 0x48c1da4003801a))) (q (q (w 0x2460898460801b 0xa607e8029051d 0x98c133816b0215 0x1940368278812f) (w 0x76c13c835b08a6 0x26605680b480db 0x6420780410925 0x11403384768137)) (q (w 0x11405480e0814b 0x1161b382c506ba 0x4aa053c03d0229 0x12fa054c47908d6) (w 0xa3a056c0af0166 0x45c03d40af84d6 0x2ce1b382c50082 0x7c00e82230425)))) (q (q (q (w 0xec0cb84c104da 0x55c024803f0072 0xd74235836705a6 0x7e13c835b0696) (w 0x1a01fc22307cd 0x7407140078502 0xb5416e837906e6 0xbdc16982c500a2)) (q (w 0x76066827906ce 0x1c2024c07909b1 0x19c02c4051844a 0x19e0dd81d680b3) (w 0x9ec078804706cd 0x12c00980de808f 0x6040964013807a 0x68c10583788097))) (q (q (w 0x3d402c407184da 0xb1417b84770962 0xa02cc27906ce 0xf3a001c087010a) (w 0x434011408581a6 0x6bc07c40238612 0xd9c1858022816b 0xf3420380bf84fa)) (q (w 0x10b401140c1823e 0x7e0dc801e8193 0x6415584dd0549 0x47c13a836705ee) (w 0x3060d581f10182 0x30408f80010805 0x60424f40c18802 0x34e0c784b88197))))))))) (q (q (q (q (q (q (w 0x1e418b8039007d 0x8dc11c82110272 0xd2c184800102aa 0xc2c011827506b6) (w 0xc2c064827506ce 0x7a011c27506ce 0xf541eb804b037e 0x11b418483dd0382)) (q (w 0x8c1e9827506ca 0x420f80be803f 0xa2c04b4001810a 0x6a400f4023837a) (w 0x322000c0010182 0x49413c83670616 0x2fa000c0010446 0xf3c2098223082a))) (q (q (w 0x88c01640018002 0xd7400d82be803f 0x9e4020801d00f6 0x7c21984250382) (w 0xc40d4809a8037 0x64060801b003f 0x39c06580488037 0xfc01e8033019a)) (q (w 0xf8c20a81bb0386 0x106c1b2846d05ee 0x104c111827706ce 0xfc20940318036) (w 0x113404140398036 0x13341b382c505ee 0xfe066827706ba 0xcc01f80f500d1)))) (q (q (q (w 0xc42668039007a 0x10441f184150836 0xd9c17b835d019a 0x6c209822304ee) (w 0x16c07e80628063 0x72201cc35908ee 0x11ca024c0b5012a 0x12401f84cd01ea)) (q (w 0x51410680390066 0x1c407380130156 0x6a42078461011a 0xb142298351000a) (w 0xd6c1b182f705a6 0x33413b836706ba 0x104c11183e3082a 0x106c15581f50182))) (q (q (w 0x6400d80010062 0xb4c06680128003 0x7413c8367058a 0x3fa002c0010412) (w 0x1400c40138162 0x6e019802e800b 0x33400080130801 0x1413c836705ee)) (q (w 0xde405580608027 0x13c230803d0066 0xbdc2298013081e 0x33413c836706b6) (w 0x10441f180010412 0x22406d401d800a 0xaac152402f819a 0xa40e8802f079e))))) (q (q (q (q (w 0x4240108269034a 0xcc1bc80ab05ae 0x11840278107007a 0x114c20d8013081e) (w 0xd6c17b82c506de 0x33413c836706ba 0xf8c20a80010412 0x600c8005003a)) (q (w 0x1600082290059 0x3a009c08b019d 0x13240ca82eb0276 0xad2007c4b10026) (w 0xa24175805d01a6 0x262007c00f01ea 0x1bc05680bb0232 0x9f41b382f706c6))) (q (q (w 0xbaa009c0cd0452 0xc2401b82b500be 0x1cc009800f003b 0x11ac18482f706b6) (w 0xb1406880a506ba 0x334114827d06ce 0x160028018801f 0x104a010c1c30729)) (q (w 0x35408080e70056 0x100418a82b50296 0x19c1d580cb063a 0xf8c20a80110042) (w 0xd9c16982f7033e 0x8a413b836508da 0x1400084110836 0x106a008c0050266)))) (q (q (q (w 0x10440368021800a 0x14008840f082a 0x1ac00b80588053 0xc0b3836b00ca) (w 0x41c17680430826 0x8a425b80130122 0xaac17b807305ca 0x3340688027079e)) (q (w 0xd9c1ad8453058a 0x442078021073e 0x14000841507c6 0x1fc02340118052) (w 0x12dc08383790262 0xd9c17b82290172 0xaac0628055073e 0x400880c3079e))) (q (q (w 0x600c8029000a 0x10a422081c10831 0x3d408c8470800b 0x55c090809308ae) (w 0x48407e80928023 0x102a008c1570022 0x11c2002c0050352 0x4640c681dd0306)) (q (w 0xb2c15e8341001a 0x10401a80f501fa 0xfd421b80050832 0x102c0d484290882) (w 0x361368198800b 0x110c00280a30845 0x5e06384188027 0x108c220808f0831)))))) (q (q (q (q (q (w 0x3cc0014021800a 0xaac20580f70312 0x110400583890026 0x108c20c818b019a) (w 0x21a001c3db000a 0x6dc0048199065e 0x62c00583890006 0x108c22084190082)) (q (w 0x4c15580cd000a 0x80c20c400387b6 0x84214800303a2 0xe00284230862) (w 0xfd417e81e90021 0x62c0778041086e 0x6f40028423019a 0xc2208419038a))) (q (q (w 0xe0028423002e 0xc20c809f0205 0x14211843707ea 0x372002c0530007) (w 0x421a4009815e 0x4600084448017 0x922009c0010855 0x421e4017819a)) (q (w 0x9e00083fc8043 0x2607e807d0011 0x4600180530021 0x132014c0010819) (w 0x39405b84930036 0xd9c17b82d301ce 0xc2400180cd04f2 0xae000841c8037)))) (q (q (q (w 0x2741bb844d0575 0xc1118309019a 0x5c01980fd090e 0x19c05b849300ee) (w 0xbdc07380e50226 0x11b41b382c505a6 0x9e41b1835106ca 0x15c0108309019a)) (q (w 0x5e00d80110006 0xdbc1b382c50011 0xac001400986ba 0xa400b8013003e) (w 0x282009c0050006 0x42c1378015028e 0x1c06e81c50076 0xdbc054804506e2))) (q (q (w 0xb1402d800906ba 0xc114827d06ce 0x204011801c800f 0xd742358075004a) (w 0x16c004836306a2 0x84013800b000e 0x107402080df014e 0x1416980110002)) (q (w 0x8a413e8367058a 0x3200ac0030026 0x8a405d80510046 0x5e4130400d8006) (w 0x2cc0de80bd0216 0x9c406b81990586 0x3400a826b04de 0x9c010800b000e))))) (q (w 0xd6c1a5835d08d6 0x16c004836306a2 0x14000841d0082 0x8a413e8367058a) (w 0x1e00180110026 0x10740038209001d 0x8400980110002 0xc8003000a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2553613 : (runProg 5 (evenMask 217) (s2553613,get4 s2553613 0) p2553613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h16 h27 h28 h36 h44 h56 h58 h59 h64 h91 h108 h114 h120 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u27 (R u15 (R u12 Z518 12) 15) 27)
  have u76 := (R u12 Z565 12)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2553613 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u108 Z2462 108),(R (R Z4103 u36 36) u106 106),(R (R u1 Z18 1) u5 5)⟩,⟨Z1001,(R u57 Z3111 57),Z1001,Z1001⟩,⟨Z1521,Z3578,Z1521,Z1521⟩,⟨(R u56 Z2019 56),Z3905,(R u56 Z2019 56),(R u56 Z2019 56)⟩⟩,⟨⟨(R u1 Z104 1),Z2647,Z4128,(R u1 Z104 1)⟩,⟨(R u21 Z1080 21),(R (R Z3258 u123 123) u125 125),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1588,Z3668,Z1588,Z1588⟩,⟨(R (R (R Z2193 u11 11) u44 44) u59 59),(R Z4012 u124 124),(R (R (R Z2193 u11 11) u44 44) u59 59),(R (R (R Z2193 u11 11) u44 44) u59 59)⟩⟩,⟨⟨(R u12 Z475 12),Z2753,(R (R Z4165 u124 124) u126 126),(R u12 Z475 12)⟩,⟨(R u56 Z1197 56),Z3333,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z1735 u36 36) u50 50),Z3760,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨Z2341,(R Z4044 u90 90),Z2341,Z2341⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R u56 Z2880 56) u64 64),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R Z1314 u28 28) u58 58),Z3505,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨(R u101 Z1898 101),Z3861,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2394,(R Z4080 u36 36),Z2394,Z2394⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2594,(R Z4109 u36 36),(R u65 Z27 65)⟩,⟨(R Z1015 u28 28),Z3168,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u15 Z1556 15),Z3616,(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨Z2048,(R Z3958 u124 124),Z2048,Z2048⟩⟩,⟨⟨(R u12 Z158 12),(R u56 Z2665 56),(R Z4138 u124 124),(R u12 Z158 12)⟩,⟨Z1129,(R (R Z3263 u123 123) u125 125),Z1129,Z1129⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z3707,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u108 Z2254 108),Z4020,(R u108 Z2254 108),(R u108 Z2254 108)⟩⟩,⟨⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R u56 Z2811 56),(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44)⟩,⟨Z1225,Z3408,Z1225,Z1225⟩,⟨Z1785,Z3774,Z1785,Z1785⟩,⟨Z2351,(R Z4049 u90 90),Z2351,Z2351⟩⟩,⟨⟨(R Z906 u50 50),(R u57 Z2924 57),(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z3519,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59)⟩,⟨(R u37 Z1906 37),Z3866,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u15 Z2400 15),Z4084,(R u15 Z2400 15),(R u15 Z2400 15)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z2616 u59 59),(R Z4115 u106 106),(R u1 Z37 1)⟩,⟨Z1036,(R (R Z3181 u58 58) u64 64),Z1036,Z1036⟩,⟨(R u15 Z1563 15),Z3635,(R u15 Z1563 15),(R u15 Z1563 15)⟩,⟨(R u57 Z2076 57),(R Z3994 u36 36),(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩,⟨⟨(R Z429 u11 11),(R u114 Z2689 114),(R Z4151 u124 124),(R Z429 u11 11)⟩,⟨(R u21 Z1143 21),Z3318,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨Z1656,Z3716,Z1656,Z1656⟩,⟨(R u37 Z2284 37),(R Z4035 u90 90),(R u37 Z2284 37),(R u37 Z2284 37)⟩⟩,⟨⟨Z681,(R u56 Z2815 56),Z681,Z681⟩,⟨(R u57 Z1245 57),Z3437,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z1846 108),Z3829,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2382,Z4069,Z2382,Z2382⟩⟩,⟨⟨Z943,(R u57 Z2928 57),Z943,Z943⟩,⟨Z1500,Z3540,Z1500,Z1500⟩,⟨(R u37 Z1911 37),Z3875,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2414,Z4092,Z2414,Z2414⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z2642 u113 113) u123 123),(R (R Z4121 u106 106) u124 124),(R u1 Z44 1)⟩,⟨(R u85 Z1073 85),(R (R Z3232 u59 59) u64 64),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u27 (R u15 Z1570 15) 27),Z3661,(R u27 (R u15 Z1570 15) 27),(R u27 (R u15 Z1570 15) 27)⟩,⟨(R (R Z2140 u44 44) u58 58),Z4004,(R (R Z2140 u44 44) u58 58),(R (R Z2140 u44 44) u58 58)⟩⟩,⟨⟨(R u12 Z471 12),(R u37 (R u21 Z2719 21) 37),(R Z4157 u124 124),(R u12 Z471 12)⟩,⟨Z1182,Z3325,Z1182,Z1182⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3746,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2330,(R (R Z4039 u90 90) u106 106),Z2330,Z2330⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R u56 Z2862 56),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1305,Z3495,Z1305,Z1305⟩,⟨(R u101 Z1890 101),Z3854,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2387,Z4074,Z2387,Z2387⟩⟩,⟨⟨(R u27 Z956 27),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1515,Z3569,Z1515,Z1515⟩,⟨(R u37 Z1961 37),Z3883,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z4099 u126 126),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2485,(R Z4104 u36 36),(R u65 Z22 65)⟩,⟨(R Z1011 u28 28),(R u57 Z3112 57),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1529,Z3579,Z1529,Z1529⟩,⟨(R u56 Z2025 56),(R Z3907 u106 106),(R u56 Z2025 56),(R u56 Z2025 56)⟩⟩,⟨⟨Z141,(R u56 Z2652 56),(R Z4130 u124 124),Z141⟩,⟨(R u21 Z1081 21),(R (R Z3259 u123 123) u125 125),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R (R Z1600 u79 79) u91 91),Z3670,(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨(R (R (R Z2194 u11 11) u44 44) u59 59),(R Z4014 u126 126),(R (R (R Z2194 u11 11) u44 44) u59 59),(R (R (R Z2194 u11 11) u44 44) u59 59)⟩⟩,⟨⟨Z478,(R u56 Z2767 56),(R Z4166 u124 124),Z478⟩,⟨(R u56 Z1200 56),Z3337,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z1765,Z3762,Z1765,Z1765⟩,⟨Z2343,(R Z4045 u90 90),Z2343,Z2343⟩⟩,⟨⟨Z883,(R (R u56 Z2881 56) u64 64),Z883,Z883⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z3512,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨(R u101 Z1901 101),Z3862,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u15 Z2395 15),(R Z4081 u106 106),(R u15 Z2395 15),(R u15 Z2395 15)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2610,(R (R Z4111 u36 36) u124 124),(R u65 Z31 65)⟩,⟨Z1016,Z3178,Z1016,Z1016⟩,⟨(R u27 Z1558 27),Z3619,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2067 57),Z3982,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨Z186,(R u114 Z2676 114),Z4140,Z186⟩,⟨(R u21 Z1140 21),Z3300,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z3708,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R (R u108 (R (R Z2275 u76 76) u106 106) 108) u124 124),Z4021,(R (R u108 (R (R Z2275 u76 76) u106 106) 108) u124 124),(R (R u108 (R (R Z2275 u76 76) u106 106) 108) u124 124)⟩⟩,⟨⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R u56 Z2812 56),(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44)⟩,⟨(R Z1231 u120 120),Z3432,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z1787 u36 36),Z3784,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2353,Z4066,Z2353,Z2353⟩⟩,⟨⟨(R Z908 u50 50),(R u57 Z2925 57),(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u91 91) u124 124),Z3521,(R (R (R (R Z1443 u76 76) u90 90) u91 91) u124 124),(R (R (R (R Z1443 u76 76) u90 90) u91 91) u124 124)⟩,⟨(R u37 Z1907 37),Z3868,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u15 Z2401 15),Z4085,(R u15 Z2401 15),(R u15 Z2401 15)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z2618 u59 59),(R Z4117 u106 106),(R u1 Z38 1)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z3184 u58 58) u64 64),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u27 (R u15 Z1565 15) 27),Z3639,(R u27 (R u15 Z1565 15) 27),(R u27 (R u15 Z1565 15) 27)⟩,⟨(R u57 Z2080 57),(R Z3996 u106 106),(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩,⟨⟨(R u12 Z462 12),Z2700,(R Z4152 u126 126),(R u12 Z462 12)⟩,⟨(R u21 Z1144 21),Z3319,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1658,Z3719,Z1658,Z1658⟩,⟨(R u37 Z2287 37),(R Z4036 u90 90),(R u37 Z2287 37),(R u37 Z2287 37)⟩⟩,⟨⟨Z819,Z2849,Z819,Z819⟩,⟨(R u57 (R u27 Z1248 27) 57),Z3439,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z1867,Z3830,Z1867,Z1867⟩,⟨Z2383,Z4070,Z2383,Z2383⟩⟩,⟨⟨(R u27 Z944 27),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1504,Z3563,Z1504,Z1504⟩,⟨(R u37 Z1913 37),Z3876,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2416,Z4093,Z2416,Z2416⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z2643 u113 113),(R (R Z4122 u106 106) u126 126),(R u1 Z45 1)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z3233 u59 59) u64 64),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u27 Z1571 27),Z3663,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2141 u44 44) u58 58),Z4007,(R (R Z2141 u44 44) u58 58),(R (R Z2141 u44 44) u58 58)⟩⟩,⟨⟨(R u12 Z472 12),(R u37 (R u21 Z2720 21) 37),(R Z4159 u126 126),(R u12 Z472 12)⟩,⟨(R u56 Z1189 56),Z3327,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3756,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2332,(R Z4040 u90 90),Z2332,Z2332⟩⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R u56 Z2863 56),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,⟨(R (R Z1310 u28 28) u58 58),Z3496,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨(R u101 Z1892 101),Z3858,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u15 Z2389 15),(R Z4076 u124 124),(R u15 Z2389 15),(R u15 Z2389 15)⟩⟩,⟨⟨Z959,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z959,Z959⟩,⟨Z1517,Z3570,Z1517,Z1517⟩,⟨(R u37 Z1969 37),Z3886,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z4100 u126 126),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2511 u50 50),(R Z4107 u36 36),(R u65 Z23 65)⟩,⟨(R Z1013 u28 28),(R u57 Z3117 57),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1540,Z3598,Z1540,Z1540⟩,⟨(R u56 Z2031 56),Z3913,(R u56 Z2031 56),(R u56 Z2031 56)⟩⟩,⟨⟨(R u12 Z149 12),(R u56 Z2654 56),Z4134,(R u12 Z149 12)⟩,⟨(R u21 Z1083 21),(R (R Z3260 u123 123) u125 125),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1606,Z3689,Z1606,Z1606⟩,⟨(R (R (R Z2195 u11 11) u44 44) u59 59),Z4016,(R (R (R Z2195 u11 11) u44 44) u59 59),(R (R (R Z2195 u11 11) u44 44) u59 59)⟩⟩,⟨⟨Z479,(R u56 Z2768 56),(R Z4167 u126 126),Z479⟩,⟨(R u56 Z1201 56),Z3339,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z1782,Z3763,Z1782,Z1782⟩,⟨Z2346,(R (R Z4047 u90 90) u124 124),Z2346,Z2346⟩⟩,⟨⟨Z894,(R (R u56 Z2884 56) u64 64),Z894,Z894⟩,⟨(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z3515,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3863,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u15 Z2398 15),(R Z4082 u106 106),(R u15 Z2398 15),(R u15 Z2398 15)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2613,(R Z4113 u36 36),(R u65 Z32 65)⟩,⟨Z1026,(R (R Z3179 u58 58) u64 64),Z1026,Z1026⟩,⟨(R u27 (R u15 Z1559 15) 27),Z3620,(R u27 (R u15 Z1559 15) 27),(R u27 (R u15 Z1559 15) 27)⟩,⟨(R u57 Z2070 57),(R Z3984 u90 90),(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨Z353,(R u114 Z2677 114),Z4148,Z353⟩,⟨(R u21 Z1141 21),(R (R (R Z3311 u120 120) u124 124) u126 126),(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨Z1649,Z3713,Z1649,Z1649⟩,⟨(R u37 Z2278 37),Z4028,(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩,⟨⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R u56 Z2813 56),(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z3433,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z1788 u36 36),Z3789,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2359,(R Z4067 u36 36),Z2359,Z2359⟩⟩,⟨⟨Z936,(R u57 Z2926 57),Z936,Z936⟩,⟨(R u21 Z1449 21),Z3524,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u37 Z1908 37),Z3872,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u15 Z2402 15),Z4086,(R u15 Z2402 15),(R u15 Z2402 15)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z2619 u59 59),(R Z4118 u106 106),(R u1 Z39 1)⟩,⟨(R u85 Z1064 85),Z3211,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R u27 Z1566 27),Z3645,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2124,Z3998,Z2124,Z2124⟩⟩,⟨⟨(R u12 Z463 12),(R u37 (R u21 Z2710 21) 37),Z4153,(R u12 Z463 12)⟩,⟨Z1154,Z3321,Z1154,Z1154⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3722,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2290 37),(R Z4037 u90 90),(R u37 Z2290 37),(R u37 Z2290 37)⟩⟩,⟨⟨Z823,Z2850,Z823,Z823⟩,⟨(R u57 (R u27 Z1251 27) 57),Z3488,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u37 Z1880 37),Z3833,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2385,Z4072,Z2385,Z2385⟩⟩,⟨⟨(R u27 Z945 27),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1507,Z3564,Z1507,Z1507⟩,⟨(R u37 Z1959 37),Z3880,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2435,(R Z4097 u124 124),Z2435,Z2435⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z2644 u113 113) u123 123),(R Z4123 u106 106),(R u1 Z91 1)⟩,⟨(R u21 Z1077 21),(R (R Z3234 u59 59) u64 64),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u27 (R u15 Z1572 15) 27),Z3665,(R u27 (R u15 Z1572 15) 27),(R u27 (R u15 Z1572 15) 27)⟩,⟨(R (R Z2143 u44 44) u58 58),Z4008,(R (R Z2143 u44 44) u58 58),(R (R Z2143 u44 44) u58 58)⟩⟩,⟨⟨(R u12 Z473 12),(R u101 (R u85 Z2736 85) 101),Z4160,(R u12 Z473 12)⟩,⟨(R u56 Z1191 56),Z3328,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3758,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2335,(R Z4041 u90 90),Z2335,Z2335⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R u56 Z2871 56),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R (R Z1311 u28 28) u58 58),Z3498,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨(R u101 Z1894 101),Z3859,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u15 Z2391 15),(R Z4077 u126 126),(R u15 Z2391 15),(R u15 Z2391 15)⟩⟩,⟨⟨Z989,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z989,Z989⟩,⟨Z1518,Z3572,Z1518,Z1518⟩,⟨(R u37 Z1972 37),Z3899,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z4101,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u114 (R Z2590 u113 113) 114),(R Z4108 u36 36),(R u65 Z26 65)⟩,⟨(R Z1014 u28 28),Z3129,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1553,Z3613,Z1553,Z1553⟩,⟨(R Z2033 u36 36),(R Z3944 u90 90),(R Z2033 u36 36),(R Z2033 u36 36)⟩⟩,⟨⟨(R u12 Z155 12),Z2656,Z4136,(R u12 Z155 12)⟩,⟨(R u21 Z1085 21),(R Z3261 u125 125),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z3690,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2222 u105 105) u123 123),(R Z4017 u90 90),(R (R Z2222 u105 105) u123 123),(R (R Z2222 u105 105) u123 123)⟩⟩,⟨⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z2806,(R (R (R Z559 u76 76) u79 79) u91 91),(R (R (R Z559 u76 76) u79 79) u91 91)⟩,⟨Z1219,Z3341,Z1219,Z1219⟩,⟨Z1784,Z3769,Z1784,Z1784⟩,⟨Z2348,(R (R Z4048 u90 90) u126 126),Z2348,Z2348⟩⟩,⟨⟨Z897,(R (R u56 Z2885 56) u64 64),Z897,Z897⟩,⟨(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z3517,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59)⟩,⟨Z1905,Z3864,Z1905,Z1905⟩,⟨Z2399,Z4083,Z2399,Z2399⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2615 u59 59),(R Z4114 u106 106),(R (R u65 Z34 65) u69 69)⟩,⟨Z1033,(R (R Z3180 u58 58) u64 64),Z1033,Z1033⟩,⟨(R u15 Z1561 15),Z3632,(R u15 Z1561 15),(R u15 Z1561 15)⟩,⟨(R u57 Z2074 57),Z3988,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨(R u1 Z414 1),Z2683,Z4149,(R u1 Z414 1)⟩,⟨(R u21 Z1142 21),Z3317,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1655,Z3715,Z1655,Z1655⟩,⟨(R u37 Z2281 37),Z4029,(R u37 Z2281 37),(R u37 Z2281 37)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u56 Z2814 56),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u57 Z1242 57),Z3434,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1799,Z3823,Z1799,Z1799⟩,⟨Z2370,(R Z4068 u106 106),Z2370,Z2370⟩⟩,⟨⟨(R u27 Z941 27),(R u57 Z2927 57),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u21 Z1456 21),Z3525,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u37 Z1910 37),Z3874,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2411,Z4090,Z2411,Z2411⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z2641 u113 113) u123 123),(R Z4119 u106 106),(R u1 Z43 1)⟩,⟨(R u85 Z1068 85),Z3231,(R u85 Z1068 85),(R u85 Z1068 85)⟩,⟨(R u15 Z1569 15),Z3651,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R Z2138 u44 44) u58 58),Z4000,(R (R Z2138 u44 44) u58 58),(R (R Z2138 u44 44) u58 58)⟩⟩,⟨⟨Z469,(R u37 (R u21 Z2716 21) 37),(R Z4156 u124 124),Z469⟩,⟨(R u85 Z1168 85),Z3322,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3742,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2329,(R (R Z4038 u36 36) u90 90),Z2329,Z2329⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z2856 u120 120),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1293,Z3491,Z1293,Z1293⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3835,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R u15 Z2386 15),Z4073,(R u15 Z2386 15),(R u15 Z2386 15)⟩⟩,⟨⟨(R u27 Z954 27),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1513,Z3566,Z1513,Z1513⟩,⟨(R u37 Z1960 37),Z3881,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z4098 u124 124),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z2646 u113 113) u123 123),Z4127,(R u1 Z92 1)⟩,⟨(R u21 Z1078 21),(R (R Z3236 u59 59) u64 64),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1583,Z3666,Z1583,Z1583⟩,⟨Z2170,(R Z4011 u124 124),Z2170,Z2170⟩⟩,⟨⟨(R u12 Z474 12),(R u101 (R u85 Z2742 85) 101),Z4161,(R u12 Z474 12)⟩,⟨(R u56 Z1195 56),Z3331,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z1712,Z3759,Z1712,Z1712⟩,⟨Z2340,(R Z4043 u90 90),Z2340,Z2340⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R u56 Z2875 56),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R Z1312 u28 28) u58 58),Z3500,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u101 Z1896 101),Z3860,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u15 Z2392 15),(R Z4079 u36 36),(R u15 Z2392 15),(R u15 Z2392 15)⟩⟩,⟨⟨Z990,(R u57 Z3106 57),Z990,Z990⟩,⟨Z1519,Z3575,Z1519,Z1519⟩,⟨Z2011,(R Z3901 u90 90),Z2011,Z2011⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z4102,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2553613 ok2553613)
