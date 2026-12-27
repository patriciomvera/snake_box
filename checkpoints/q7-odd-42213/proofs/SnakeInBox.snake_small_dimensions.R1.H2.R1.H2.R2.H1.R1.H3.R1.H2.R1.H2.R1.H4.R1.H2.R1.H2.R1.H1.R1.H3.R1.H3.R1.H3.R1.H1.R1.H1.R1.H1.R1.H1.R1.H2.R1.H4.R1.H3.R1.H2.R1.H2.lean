import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s2715732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16643981347) (lf 57349) (lf 57349)) (lf 11745419407) (lf 132506252353743) (lf 1974385)) (node (node (lf 113261375774854) (lf 136352864600136) (lf 113261375774854) (lf 113261375774854)) (lf 4094074925) (lf 123709622493385) (lf 8389607532)) (node (lf 17593662603272) (lf 46734412128261) (lf 140202833862871) (lf 3309861)) (node (lf 8412490009117514285188) (lf 972891882211803272) (lf 66527500755017) (lf 116557896908816))) (node (node (node (lf 1409359877) (lf 16644374648) (lf 1409359877) (lf 1409359877)) (lf 132503030800529) (lf 5704933395) (lf 1153054011731837104)) (node (node (lf 12013723795) (lf 14362173526) (lf 12013723795) (lf 12013723795)) (lf 851282596235411612) (lf 14967070931) (lf 69827176415294)) (node (lf 103914654638221) (lf 8412670170696942895236) (lf 141302345490593) (lf 3195197)) (node (lf 97318121808009) (lf 1925339) (lf 68727060930661) (lf 13087506460))) (node (node (node (lf 4764803079) (lf 139650057355316) (lf 4764803079) (lf 4764803079)) (lf 32988905898004) (lf 14295916741) (lf 2056419)) (node (node (lf 46732801187861) (lf 15772450916) (lf 46732801187861) (lf 46732801187861)) (lf 8523341855) (lf 14295867549) (lf 141304358969585)) (node (lf 2214830097) (lf 127008023060679) (lf 486445941139456068) (lf 3178833)) (node (lf 1925307) (lf 6376005711) (lf 139104127590605) (lf 12080021534))) (node (node (node (lf 4899020805) (lf 16107044931) (lf 4899020805) (lf 4899020805)) (lf 4228358203) (lf 122610110881991) (lf 140754200477912)) (node (node (lf 2080563207) (lf 16913358972) (lf 2080563207) (lf 2080563207)) (lf 565315) (lf 69825498701903) (lf 3260675)) (node (lf 1466531) (lf 57729796874309) (lf 495453140528414758) (lf 3342701)) (node (lf 8707709976289488437388) (lf 62127843434569) (lf 110621361578709332567638062) (lf 12080930868)))) (node (node (node (node (lf 9518817198302440767492) (lf 12080971828) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452239) (lf 132505178579145) (lf 508967238281003088)) (node (node (lf 7674638247921714299016) (lf 123159530176596) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8389107757) (lf 1008925627905638600) (lf 8389492796)) (node (lf 2147647496) (lf 97926681115943859833552900) (lf 1008928926708973774) (lf 3309863)) (node (lf 10847144907794593103878) (lf 647235) (lf 66528037642313) (lf 126453501706256))) (node (node (node (lf 4630683653) (lf 13087703092) (lf 4630683653) (lf 4630683653)) (lf 3557187603) (lf 14430150867) (lf 1153054011597390000)) (node (node (lf 7748434236364146507923) (lf 138552827412566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228341791) (lf 16980386011) (lf 141304358953199)) (node (lf 52231030448159) (lf 56630151028807) (lf 17248821409) (lf 3227973)) (node (lf 876589) (lf 7315529805) (lf 68727060930605) (lf 123155772080156))) (node (node (node (lf 10134560903) (lf 14228676692) (lf 10134560903) (lf 10134560903)) (lf 846776247694688404) (lf 14564368533) (lf 1859763)) (node (node (lf 117108525670547) (lf 139653278580836) (lf 117108525670547) (lf 117108525670547)) (lf 17047216302) (lf 1008926177527169180) (lf 141304224751841)) (node (lf 6509830173) (lf 118211393151111) (lf 486445941139210276) (lf 3244383)) (node (lf 7315267629) (lf 7449862223) (lf 9298240007368015970476) (lf 14227767326))) (node (node (node (lf 110512261111943) (lf 16912449603) (lf 110512261111943) (lf 110512261111943)) (lf 12819341499) (lf 9076798002144061571270) (lf 8389615675)) (node (node (lf 5838659591) (lf 138554572243056) (lf 5838659591) (lf 5838659591)) (lf 1614019) (lf 52232909938719) (lf 3178761)) (node (lf 55528357404677) (lf 468418346611163144) (lf 131407143297191) (lf 3342703)) (node (lf 3288719375) (lf 62127843418185) (lf 132507192058031) (lf 13422362659)))) (node (node (node (node (lf 1597573) (lf 14228455508) (lf 1597573) (lf 1597573)) (lf 3288702993) (lf 132506252353737) (lf 141303419363565)) (node (node (lf 1204243) (lf 15772319828) (lf 1204243) (lf 1204243)) (lf 95509714816837451367415836) (lf 1794139) (lf 17249050861)) (node (lf 102814874558611) (lf 125908377215173) (lf 6510329936) (lf 3244331)) (node (lf 127005338427527) (lf 12175328519692063703106) (lf 909419) (lf 136349106503696))) (node (node (node (lf 11074084997) (lf 123157382692916) (lf 11074084997) (lf 11074084997)) (lf 12148170899) (lf 14430134419) (lf 811091)) (node (node (lf 5704425491) (lf 15033262176) (lf 5704425491) (lf 5704425491)) (lf 1040447) (lf 16980336797) (lf 9445881521099734106302)) (node (lf 18144022470673) (lf 56630687948871) (lf 106993846205060452603936802) (lf 3227975)) (node (lf 1433773) (lf 15906513101) (lf 110016382146554406048989228) (lf 15771861020))) (node (node (node (lf 13355835527) (lf 15033983072) (lf 13355835527) (lf 13355835527)) (lf 4161159190) (lf 52232641470535) (lf 16712130791)) (node (node (lf 117110136348821) (lf 136354877866086) (lf 117110136348821) (lf 117110136348821)) (lf 4094042145) (lf 1135030265628426396) (lf 1157564759124345056)) (node (lf 6509830161) (lf 8486466154191170060422) (lf 1062975421309026468) (lf 3342687)) (node (lf 11879686309) (lf 14966972615) (lf 62129856897103) (lf 15435874334))) (node (node (node (lf 756683911430455428) (lf 116561655005256) (lf 756683911430455428) (lf 756683911430455428)) (lf 12550824091) (lf 9076798002144061472918) (lf 17114833147)) (node (node (lf 5838725143) (lf 139654889193596) (lf 5838725143) (lf 5838725143)) (lf 1613893) (lf 69825364418591) (lf 3211535)) (node (lf 99517413531813) (lf 119311039013063) (lf 1108012517094375590) (lf 3277179)) (node (lf 7449468967) (lf 53331750363153) (lf 140203773452495) (lf 15033720928)))) (node (node (node (node (lf 1335443) (lf 15436415078) (lf 1335443) (lf 1335443)) (lf 97318524493969) (lf 8855446076609906966728) (lf 141303419347153)) (node (node (lf 10134659219) (lf 139652204838996) (lf 10134659219) (lf 10134659219)) (lf 103915996946589) (lf 1827035) (lf 2089087)) (node (lf 1286173) (lf 125907840311429) (lf 17248821471) (lf 3178801)) (node (lf 92919941079177) (lf 1695939) (lf 1958123) (lf 10940022812))) (node (node (node (lf 13221666949) (lf 15772057652) (lf 13221666949) (lf 13221666949)) (lf 33538661720085) (lf 5704925252) (lf 2056439)) (node (node (lf 5704491029) (lf 138553498501216) (lf 5704491029) (lf 5704491029)) (lf 8523341883) (lf 16980385997) (lf 9408965512754617893054)) (node (lf 270367) (lf 98531217821735768159698950) (lf 59930162520133) (lf 3195211)) (node (lf 1433763) (lf 1941709) (lf 132507057823917) (lf 139648446742556))) (node (node (node (lf 1122313) (lf 15436636262) (lf 1122313) (lf 1122313)) (lf 16711590057) (lf 47834259308566) (lf 16577781975)) (node (node (lf 1237015) (lf 16108052592) (lf 1237015) (lf 1237015)) (lf 34088887386144) (lf 53332690034719) (lf 3187075)) (node (lf 417827) (lf 57729259987013) (lf 57731273252903) (lf 3228009)) (node (lf 11611185293) (lf 16040714383) (lf 69826438291535) (lf 16643981342))) (node (node (node (lf 918828892453707908) (lf 126457259802696) (lf 918828892453707908) (lf 918828892453707908)) (lf 4094124061) (lf 136903762043093) (lf 17114816699)) (node (lf 14362534022) (lf 55531042054213) (lf 105785658223678075989245982) (lf 3293467)) (node (lf 125905424130181) (lf 7969930299079227113608) (lf 66527500755045) (lf 11275468816)) (node (lf 11879702695) (lf 101553901350691461298487312) (lf 9372026984762366017742) (lf 15436374118))))) (node (node (node (node (node (lf 548869) (lf 16644333688) (lf 548869) (lf 548869)) (lf 16040452263) (lf 123709085573265) (lf 62129856946225)) (node (node (lf 26939175854089) (lf 138551887888456) (lf 26939175854089) (lf 26939175854089)) (lf 4094074909) (lf 136904298930389) (lf 68727664902204)) (node (lf 2147663892) (lf 55531042021381) (lf 140202833862863) (lf 3326245)) (node (lf 1368103) (lf 647245) (lf 66528037642341) (lf 117657408552976))) (node (node (node (lf 2483101701) (lf 16912810108) (lf 2483101701) (lf 2483101701)) (lf 1466419) (lf 6107619411) (lf 1085498367919390896)) (node (node (lf 14161207443) (lf 15772336214) (lf 14161207443) (lf 14161207443)) (lf 1135011022429847708) (lf 16846151899) (lf 69826371108926)) (node (lf 6936696433977169445004) (lf 8412670172895966150788) (lf 15101272273) (lf 3277117)) (node (lf 11342749833) (lf 1053962173398220994) (lf 62129722662989) (lf 109961632350236))) (node (node (node (lf 2617434119) (lf 13422362691) (lf 2617434119) (lf 2617434119)) (lf 12148170917) (lf 14295916693) (lf 2056403)) (node (node (lf 46732801122309) (lf 131956697071716) (lf 46732801122309) (lf 46732801122309)) (lf 69823216607263) (lf 16980287645) (lf 141304358969569)) (node (lf 270365) (lf 118210990497927) (lf 486445941139456036) (lf 3293521)) (node (lf 1053944579064430754) (lf 7449747535) (lf 139104127590573) (lf 548894))) (node (node (node (lf 4899086345) (lf 16107724912) (lf 4899086345) (lf 4899086345)) (lf 4094124083) (lf 119311441649815) (lf 2056315)) (node (node (lf 253975) (lf 17046683755) (lf 253975) (lf 253975)) (lf 581699) (lf 53332689936415) (lf 3293443)) (node (lf 1859747) (lf 57729796874249) (lf 468430992672604198) (lf 3211631)) (node (lf 1433647) (lf 62128917192783) (lf 110621361574202983892762670) (lf 548899)))) (node (node (node (node (lf 1106053) (lf 1376323) (lf 1106053) (lf 1106053)) (lf 1450033) (lf 114912724066449) (lf 508967238281003056)) (node (node (lf 7674638256168252850316) (lf 125358553464916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8389107741) (lf 1117015867454570708) (lf 17249050875)) (node (lf 1269787) (lf 117111747322053) (lf 1144037465621479630) (lf 3326247)) (node (lf 96218610196615) (lf 745551) (lf 13282160193960349040712) (lf 9664552976))) (node (node (node (lf 4630814725) (lf 109963242962996) (lf 4630814725) (lf 4630814725)) (lf 483379) (lf 14698586323) (lf 1007715)) (node (node (lf 1220629) (lf 139652339056726) (lf 1220629) (lf 1220629)) (lf 8523341883) (lf 15101288605) (lf 141304358887647)) (node (lf 2287540397372235497486) (lf 56630687899719) (lf 9445746397715736690848) (lf 3293509)) (node (lf 876591) (lf 7315497029) (lf 68726792429645) (lf 125354795368476))) (node (node (node (lf 11208302727) (lf 14362001475) (lf 11208302727) (lf 11208302727)) (lf 3422871575) (lf 14295802005) (lf 1728691)) (node (node (lf 117110136283283) (lf 15435915366) (lf 117110136283283) (lf 117110136283283)) (lf 4228358193) (lf 1135030266031145116) (lf 141304224686305)) (node (lf 270353) (lf 127008023044231) (lf 129757741859012) (lf 3277151)) (node (lf 4094009381) (lf 14027448519) (lf 9298226494919463764140) (lf 14362001438))) (node (node (node (lf 110510650499205) (lf 16913031292) (lf 110510650499205) (lf 110510650499205)) (lf 12685107355) (lf 8191327264458147414166) (lf 8523833435)) (node (node (lf 712727) (lf 139654083887216) (lf 712727) (lf 712727)) (lf 1630403) (lf 69825364451359) (lf 3211529)) (node (lf 55528894275589) (lf 468418346611146760) (lf 1108016365720846534) (lf 3252619)) (node (lf 7449485359) (lf 62128917192781) (lf 140203907735759) (lf 13423108168)))) (node (node (node (node (lf 1204359) (lf 14362673238) (lf 1204359) (lf 1204359)) (lf 7583703085) (lf 123709085524113) (lf 132507192107217)) (node (node (lf 1543675923) (lf 131955623329876) (lf 1543675923) (lf 1543675923)) (lf 103916399665309) (lf 6376087635) (lf 17249050813)) (node (lf 119857237680274) (lf 117111478853765) (lf 6510329888) (lf 3260715)) (node (lf 783718705347707014) (lf 1695949) (lf 876643) (lf 138548129792016))) (node (node (node (lf 13221568645) (lf 125356405981236) (lf 13221568645) (lf 13221568645)) (lf 12550824083) (lf 14698569875) (lf 811059)) (node (node (lf 46732801122323) (lf 15772418144) (lf 46732801122323) (lf 46732801122323)) (lf 4228243487) (lf 15101239501) (lf 9445881521099733975230)) (node (lf 2214846493) (lf 56630687883271) (lf 15504023779) (lf 3293511)) (node (lf 1417379) (lf 1679557) (lf 110016824881924623630434348) (lf 131951865233436))) (node (node (node (lf 11208417415) (lf 15301640259) (lf 11208417415) (lf 11208417415)) (lf 3355754518) (lf 52232641372183) (lf 16712130775)) (node (node (lf 117110136283269) (lf 138553901154406) (lf 117110136283269) (lf 117110136283269)) (lf 34088887386144) (lf 1826911) (lf 1157564758855909600)) (node (lf 123705863938193) (lf 8486466157489704943750) (lf 129757741613220) (lf 3309923)) (node (lf 12685025453) (lf 16040714439) (lf 62129856897071) (lf 876574))) (node (node (node (lf 86321394720901) (lf 117661166649416) (lf 86321394720901) (lf 86321394720901)) (lf 16845856923) (lf 9076798001593970114710) (lf 16980599003)) (node (lf 5838659591) (lf 46734412161093) (lf 69825364353055) (lf 3277077)) (node (lf 125905692598437) (lf 114912455614601) (lf 1108016365720617126) (lf 85771570872336)) (node (lf 4228243471) (lf 62127843385361) (lf 140203773452463) (lf 15301640227)))) (node (node (node (node (lf 1597587) (lf 1376363) (lf 1597587) (lf 1597587)) (lf 132503030849705) (lf 1728595) (lf 141303419347121)) (node (node (lf 10403094675) (lf 123159664394326) (lf 10403094675) (lf 10403094675)) (lf 139100905971885) (lf 1794259) (lf 69826438225983)) (node (lf 10805813403) (lf 125908377182341) (lf 15101321377) (lf 3211569)) (node (lf 11879653543) (lf 1794255) (lf 1925347) (lf 11275567132))) (node (node (node (lf 13221798021) (lf 131953475846196) (lf 13221798021) (lf 13221798021)) (lf 32988906012708) (lf 5704925204) (lf 2023651)) (node (node (lf 3556941829) (lf 139653010145376) (lf 3556941829) (lf 3556941829)) (lf 69823216705567) (lf 15101173917) (lf 141304359002361)) (node (lf 6509830175) (lf 118211393167559) (lf 59930430971973) (lf 3244363)) (node (lf 1532079) (lf 15906480269) (lf 139104396091597) (lf 286750))) (node (node (node (lf 1140924423) (lf 876611) (lf 1140924423) (lf 1140924423)) (lf 1474728) (lf 51682885550102) (lf 2039929)) (node (node (lf 2080563219) (lf 16643981419) (lf 2080563219) (lf 2080563219)) (lf 4161142816) (lf 53332690001999) (lf 3195139)) (node (lf 811043) (lf 40136939708425) (lf 56631493189671) (lf 3178861)) (node (lf 15906218149) (lf 8781650092566125265038) (lf 69826438291503) (lf 16912449566))) (node (node (node (lf 9961593105863934074886) (lf 13422649416) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8389107771) (lf 123709622509769) (lf 16846119099)) (node (lf 2214780949) (lf 46734143692805) (lf 123710025195735) (lf 3326235)) (node (lf 125906229502117) (lf 936859236700815496) (lf 57731273498697) (lf 98965710602256)) (node (lf 12819243183) (lf 123709085573321) (lf 8855513644349823500462) (lf 1335403))))) (node (node (node (node (node (lf 155655) (lf 16912769148) (lf 155655) (lf 155655)) (lf 12819226767) (lf 132505178595473) (lf 62129856716849)) (node (node (lf 44533509398537) (lf 139651399532616) (lf 44533509398537) (lf 44533509398537)) (lf 8389107765) (lf 136903762026697) (lf 8389607484)) (node (lf 1476558856) (lf 97926090784102505085681668) (lf 140202699612375) (lf 3211559)) (node (lf 6912598055) (lf 630851) (lf 62129454227529) (lf 123154966773776))) (node (node (node (lf 4630585349) (lf 17047027838) (lf 4630585349) (lf 4630585349)) (lf 434227) (lf 5839151123) (lf 9445818464107209818288)) (node (node (lf 12013756563) (lf 131955757547606) (lf 12013756563) (lf 12013756563)) (lf 1564735) (lf 14698569883) (lf 141304358985967)) (node (lf 34636831121431) (lf 1630279) (lf 17248821457) (lf 3350935)) (node (lf 11879653513) (lf 1679437) (lf 62129722662957) (lf 116558702215196))) (node (node (node (lf 4764917767) (lf 13423370312) (lf 4764917767) (lf 4764917767)) (lf 12148170901) (lf 117112149942421) (lf 2056371)) (node (node (lf 83418980840616371454885892) (lf 136354743648356) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819316910) (lf 16980222109) (lf 141304358904033)) (node (lf 6509830173) (lf 127007083520135) (lf 468429893160960036) (lf 3277139)) (node (lf 3288703013) (lf 6375989319) (lf 130307497500845) (lf 1597470))) (node (node (node (lf 9740205138888510980100) (lf 16643981379) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8254890043) (lf 135804250415255) (lf 8523849851)) (node (node (lf 5838725143) (lf 17047576702) (lf 5838725143) (lf 5838725143)) (lf 680003) (lf 69825498701855) (lf 3326211)) (node (lf 1351717) (lf 468418346611163204) (lf 495453140528185382) (lf 3244399)) (node (lf 3288719399) (lf 53331750412305) (lf 140203907735783) (lf 1335363)))) (node (node (node (node (lf 1204357) (lf 1597608) (lf 1204357) (lf 1204357)) (lf 3288719377) (lf 132506252353741) (lf 508967238012370992)) (node (node (lf 7674638256168252850312) (lf 126458065109076) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 68723570810909) (lf 1117012018962530504) (lf 16980599021)) (node (lf 10404224882845128286226) (lf 125907840344261) (lf 1843297) (lf 3162411)) (node (lf 127005338443943) (lf 876623) (lf 1925227) (lf 15771762704))) (node (node (node (lf 9463472261) (lf 116560312827956) (lf 9463472261) (lf 9463472261)) (lf 417811) (lf 14295916691) (lf 1007699)) (node (node (lf 1946329107) (lf 125359358771296) (lf 1946329107) (lf 1946329107)) (lf 516143) (lf 16980336853) (lf 140203773386943)) (node (lf 1318945) (lf 47833655336967) (lf 1859683) (lf 3342661)) (node (lf 876603) (lf 14027432133) (lf 68726792429613) (lf 126454307012636))) (node (node (node (lf 13355786375) (lf 14362894422) (lf 13355786375) (lf 13355786375)) (lf 4228177943) (lf 972894631594852500) (lf 1126035161941164210)) (node (node (lf 99516339626117) (lf 15772467302) (lf 99516339626117) (lf 99516339626117)) (lf 4228358177) (lf 1135030266031079580) (lf 141303956250849)) (node (lf 6509830161) (lf 7896134315035445444742) (lf 129757741858980) (lf 3293535)) (node (lf 7315234853) (lf 14966989007) (lf 1957999) (lf 15033171998))) (node (node (node (lf 110512261111941) (lf 17046683715) (lf 110512261111941) (lf 110512261111941)) (lf 12819325107) (lf 9076798002144061571222) (lf 8523833403)) (node (node (lf 5838659603) (lf 138555109113976) (lf 5838659603) (lf 5838659603)) (lf 1728707) (lf 69825364418639) (lf 3227913)) (node (lf 10773132750418740527108) (lf 114912455614661) (lf 1108016365720846502) (lf 3187075)) (node (lf 4228243495) (lf 53331750395921) (lf 140203907735727) (lf 14228414548)))) (node (node (node (node (lf 1335431) (lf 15033761888) (lf 1335431) (lf 1335431)) (lf 7583703057) (lf 132505178546321) (lf 132507192107185)) (node (node (lf 3422724115) (lf 136353669906516) (lf 3422724115) (lf 3422724115)) (lf 139100906021045) (lf 8255168603) (lf 16980484285)) (node (lf 119859250954395) (lf 125907571875973) (lf 53332622835744) (lf 3309867)) (node (lf 1035923583015338118) (lf 1679555) (lf 1007723) (lf 139647641436176))) (node (node (node (lf 13221601413) (lf 126455917625396) (lf 13221601413) (lf 13221601413)) (lf 837768498751226002) (lf 8043744303020015894674) (lf 679987)) (node (node (lf 1946329093) (lf 131956428636256) (lf 1946329093) (lf 1946329093)) (lf 8523341871) (lf 16980386005) (lf 9445881521099197104318)) (node (lf 53328528793629) (lf 98530627489893313900199942) (lf 8634112179769926238370) (lf 3342663)) (node (lf 1532077) (lf 15906480325) (lf 139104396091621) (lf 136349911810076))) (node (node (node (lf 13355901063) (lf 15302418532) (lf 13355901063) (lf 13355901063)) (lf 4161060886) (lf 51682885648454) (lf 17114783975)) (node (node (lf 810733704834072708) (lf 139653412798566) (lf 810733704834072708) (lf 810733704834072708)) (lf 4161241136) (lf 53332690034775) (lf 1157563659344281824)) (node (lf 303139) (lf 1646665) (lf 1892455) (lf 3342691)) (node (lf 15906250925) (lf 13893165199) (lf 69826572574799) (lf 1925150))) (node (node (node (lf 95118293082253) (lf 123158724870216) (lf 95118293082253) (lf 95118293082253)) (lf 1548349) (lf 123709622509781) (lf 16980598971)) (node (lf 10134634630) (lf 55530505183301) (lf 105784551419033653416149022) (lf 3293461)) (node (lf 99517145063557) (lf 119311039013001) (lf 9076870067985174806694) (lf 9663922192)) (node (lf 7449600047) (lf 62128917192721) (lf 131407143362735) (lf 15302156388)))) (node (node (node (node (lf 873787397950718084) (lf 1925288) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318390276241) (lf 5839167571) (lf 132507057660081)) (node (node (lf 12013707411) (lf 125358687682646) (lf 12013707411) (lf 12013707411)) (lf 139100905971869) (lf 2056411) (lf 69827176546398)) (node (lf 10537361549) (lf 7822338331541218279556) (lf 123710025179345) (lf 3244337)) (node (lf 11342766217) (lf 1925327) (lf 2056427) (lf 98966515908636))) (node (node (node (lf 1543577607) (lf 136351522422836) (lf 1543577607) (lf 1543577607)) (lf 32988906012692) (lf 46734747664404) (lf 2023635)) (node (node (lf 5704425477) (lf 126459138850916) (lf 5704425477) (lf 5704425477)) (lf 4228243487) (lf 16980385949) (lf 141304359002353)) (node (lf 53328528793617) (lf 127007486189767) (lf 57731139018789) (lf 3293515)) (node (lf 1925295) (lf 1695823) (lf 139104396091565) (lf 1335326))) (node (node (node (lf 4899020807) (lf 1925187) (lf 4899020807) (lf 4899020807)) (lf 2031796) (lf 423386199232135190) (lf 17249018103)) (node (node (lf 188435) (lf 16644923512) (lf 188435) (lf 188435)) (lf 4026925088) (lf 69825498701911) (lf 3227907)) (node (lf 1351843) (lf 44535120453641) (lf 61029808136231) (lf 3244397)) (node (lf 15906349229) (lf 1712209) (lf 69826438094895) (lf 17046683678))) (node (node (node (lf 113811198713999) (lf 15772221512) (lf 113811198713999) (lf 113811198713999)) (lf 68723570860085) (lf 136904298930391) (lf 9372081034554964132026)) (node (lf 2214780937) (lf 55530236715013) (lf 140202833862875) (lf 3178789)) (node (lf 125906229436549) (lf 972888033719779464) (lf 66528037642343) (lf 9664225296)) (node (lf 16040468655) (lf 132505178595529) (lf 9372026984762365821102) (lf 1925283))))) (node (node (node (node (node (lf 548871) (lf 17046986878) (lf 548871) (lf 548871)) (lf 16040583343) (lf 123709085556937) (lf 62129722499121)) (node (node (lf 97317584773257) (lf 117661971955796) (lf 97317584773257) (lf 97317584773257)) (lf 4094009373) (lf 136904298930377) (lf 68727664902204)) (node (lf 2147663880) (lf 97926681079912863791333380) (lf 140202699579599) (lf 3227943)) (node (lf 6912532487) (lf 745549) (lf 66527500738633) (lf 125353990062096))) (node (node (node (lf 2483200005) (lf 12080144436) (lf 2483200005) (lf 2483200005)) (lf 3959857203) (lf 102157552558725185994768402) (lf 1153054011731607728)) (node (node (lf 14161240211) (lf 136353804124246) (lf 14161240211) (lf 14161240211)) (lf 516155) (lf 15101288661) (lf 141304358985951)) (node (lf 52229017165847) (lf 47834058006599) (lf 15101206689) (lf 3178821)) (node (lf 792726454291169416) (lf 5436448837) (lf 68727060930637) (lf 117658213859356))) (node (node (node (lf 4765048839) (lf 14227767363) (lf 4765048839) (lf 4765048839)) (lf 12148056213) (lf 14564368581) (lf 1859795)) (node (node (lf 99516339626131) (lf 138553766936676) (lf 99516339626131) (lf 99516339626131)) (lf 17047216314) (lf 1135030266031145164) (lf 141304224751857)) (node (lf 53328528777233) (lf 127008023109831) (lf 486444291670442020) (lf 3211615)) (node (lf 4094042157) (lf 7449731143) (lf 8855504637150434525356) (lf 13422362654))) (node (node (node (lf 110510650499207) (lf 16644595832) (lf 110510650499207) (lf 110510650499207)) (lf 4501284810151336230938) (lf 118211661586583) (lf 8389615707)) (node (node (lf 188423) (lf 136355548954736) (lf 188423) (lf 188423)) (lf 811075) (lf 69825364451415) (lf 3350935)) (node (lf 55528894341157) (lf 468414498119122952) (lf 127008828350631) (lf 3285391)) (node (lf 4228259887) (lf 53331750395977) (lf 132507192058063) (lf 1597603)))) (node (node (node (node (lf 1335429) (lf 13423149128) (lf 1335429) (lf 1335429)) (lf 7583703087) (lf 123709085556881) (lf 508966138500743216)) (node (node (lf 7674638256168252833928) (lf 14227955796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723570745373) (lf 1117015867454554312) (lf 139105067180221)) (node (lf 10404368998033204142098) (lf 112713432342661) (lf 53332689952801) (lf 3195179)) (node (lf 127004935774343) (lf 876635) (lf 893035) (lf 131951059927056))) (node (node (node (lf 10000343173) (lf 117659824472116) (lf 10000343173) (lf 10000343173)) (lf 12550840499) (lf 14698602707) (lf 1007667)) (node (node (lf 3556941843) (lf 126458870415456) (lf 3556941843) (lf 3556941843)) (lf 516127) (lf 14698586269) (lf 9445881521099734106334)) (node (lf 2214846493) (lf 56629748359175) (lf 6913040483) (lf 3211591)) (node (lf 10994736881380318609442) (lf 1712333) (lf 68726792233005) (lf 10469859356))) (node (node (node (lf 10134610055) (lf 15033172035) (lf 10134610055) (lf 10134610055)) (lf 4161159206) (lf 1761367) (lf 17114800375)) (node (node (lf 117108525670533) (lf 131956831289446) (lf 117108525670533) (lf 117108525670533)) (lf 4228259873) (lf 1135026967093543068) (lf 1157564759124410592)) (node (lf 794657) (lf 8486430125394151096454) (lf 125909249589412) (lf 3318163)) (node (lf 7315365933) (lf 16040730831) (lf 69826572574823) (lf 15301640222))) (node (node (node (lf 110512261177481) (lf 17047249022) (lf 110512261177481) (lf 110512261177481)) (lf 16845889723) (lf 9076770979996205891734) (lf 114248139091603012690067514)) (node (node (lf 2080563207) (lf 139654620758136) (lf 2080563207) (lf 2080563207)) (lf 1859779) (lf 52232641437727) (lf 3260681)) (node (lf 10773348923200854310916) (lf 110514274869385) (lf 1071983720075411622) (lf 3219847)) (node (lf 3154436111) (lf 62128917192777) (lf 132507191861423) (lf 14362632278)))) (node (node (node (node (lf 1597575) (lf 15302197348) (lf 1597575) (lf 1597575)) (lf 11216124826914795126800) (lf 132506252353681) (lf 141303419363537)) (node (node (lf 1812127763) (lf 138552693194836) (lf 1812127763) (lf 1812127763)) (lf 139100906021021) (lf 549490837693284378) (lf 1153060609606910140)) (node (lf 981886983818403986) (lf 125908377247941) (lf 6510215200) (lf 3326251)) (node (lf 11342766245) (lf 1794253) (lf 1941739) (lf 10469228572))) (node (node (node (lf 11074183301) (lf 12080472116) (lf 11074183301) (lf 11074183301)) (lf 1482805) (lf 1744981) (lf 67076786634802)) (node (node (lf 3557007381) (lf 136354475212896) (lf 3557007381) (lf 3557007381)) (lf 8523341855) (lf 15101239453) (lf 9445881518900173848766)) (node (lf 2214846481) (lf 98531217785703672605851654) (lf 1876069) (lf 3162443)) (node (lf 1925293) (lf 13758931085) (lf 132507057823949) (lf 138548935098396))) (node (node (node (lf 13356032135) (lf 15435874371) (lf 13356032135) (lf 13356032135)) (lf 34088216215574) (lf 51682885648406) (lf 17114783959)) (node (node (lf 954848892909928580) (lf 16107044971) (lf 954848892909928580) (lf 954848892909928580)) (lf 4161241120) (lf 69825498701915) (lf 3162371)) (node (lf 319523) (lf 44535120453701) (lf 61029942616135) (lf 3211625)) (node (lf 12684992677) (lf 16040845519) (lf 69826572574767) (lf 16107044894))) (node (node (node (lf 112711552966797) (lf 125357748158536) (lf 112711552966797) (lf 112711552966797)) (lf 4094124085) (lf 119311441764553) (lf 17114816731)) (node (lf 14362534034) (lf 42336097181701) (lf 105785658228184424664121374) (lf 3277083)) (node (lf 125906229469349) (lf 972891882211819716) (lf 62129454243941) (lf 10939924496)) (node (lf 4058562945784431820814) (lf 101553901283135817486237712) (lf 140203773255855) (lf 15435874339)))) (node (node (node (node (lf 1089541) (lf 16107503728) (lf 1089541) (lf 1089541)) (lf 132503030833321) (lf 6107603027) (lf 1153054011731837136)) (node (node (lf 10403111059) (lf 126458199326806) (lf 10403111059) (lf 10403111059)) (lf 139100905906333) (lf 1794203) (lf 69827176546366)) (node (lf 12684861595) (lf 8412634141899923931268) (lf 141302345490641) (lf 3309873)) (node (lf 11879653541) (lf 1794243) (lf 1941613) (lf 10469531676))) (node (node (node (lf 2617319431) (lf 138550545711156) (lf 2617319431) (lf 2617319431)) (lf 29140413874196) (lf 5704810516) (lf 2023603)) (node (node (lf 5704687637) (lf 15301697636) (lf 5704687637) (lf 5704687637)) (lf 8523341871) (lf 16980287693) (lf 141304359002337)) (node (lf 6509830175) (lf 113812943986823) (lf 59930162274341) (lf 3342667)) (node (lf 1532067) (lf 5436465223) (lf 132507057627309) (lf 1376286))) (node (node (node (lf 1140924421) (lf 1597547) (lf 1140924421) (lf 1140924421)) (lf 2031784) (lf 119311441748167) (lf 17249018073)) (node (node (lf 5838659603) (lf 16912449643) (lf 5838659603) (lf 5838659603)) (lf 1597507) (lf 53332690001951) (lf 3252619)) (node (lf 1368227) (lf 57729259986953) (lf 495453140528414790) (lf 3309933)) (node (lf 15906218125) (lf 53331750412361) (lf 110620845065368920025317422) (lf 1376419))) (node (node (node (lf 95667176464518) (lf 131954818023496) (lf 95667176464518) (lf 95667176464518)) (lf 68723570860061) (lf 136903762043081) (lf 2072701)) (node (lf 17593662603272) (lf 55531042086981) (lf 123710025162959) (lf 3227941)) (node (lf 6641602578041397330052) (lf 972891882211819656) (lf 62129454243913) (lf 13087408144)) (node (lf 12819226791) (lf 114912858284177) (lf 9372022478413690945710) (lf 16107462768))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb5a337c5950cdd 0x23d609988f3855e 0x40a47bc32b08a9 0x199435048f9817e) (w 0x115a47ec2c111f7 0x76409148ff883a 0x18b421c41d983ae 0x18b435049018d02)) (q (w 0x241626f845a9207 0x894483c0bf0479 0x195c28384689213 0x158c31982529217) (w 0x243e27288fc921b 0x244631f86490ad9 0x1a7a489c0eb0205 0x5c42e349158b9e))) (q (q (w 0x11141da824902ee 0x190c35744458c96 0x18c08346438c7a 0x24663178250922f) (w 0x18d422b491b8d42 0x247e1128250923b 0x107421d492181e2 0x249632b846c9247)) (q (w 0x11ac2368659069d 0x24a63328684924f 0x1162495c1a30491 0x13c422b492d81e2) (w 0x11c2497c41d01e2 0xcec235c46b0c7a 0xc4c226447189fe 0x8f2499c0d31263)))) (q (q (q (w 0x3944824935816e 0x24de0ff8194920b 0x20ec41f85b51065 0x24ee297855e9273) (w 0x20f441584851059 0x24fe3b78738927b 0x19444a0c6bb0cc1 0x22bc45d88b9116e)) (q (w 0x251631885449287 0x15c24a3c5b50a95 0xd0423749498682 0x2536332869c9297) (w 0x10f24a7c62d0d39 0x199434f4951883a 0x2556338869692a7 0x5c40bb88c10385))) (q (q (w 0xac4350495782ba 0x22b24adc66512b3 0x89411f495d8af2 0x7cc0f7824e92bf) (w 0x193c32988aa83df 0x220c35d888483e7 0x1c543a7873c92c3 0x70a4b1c1af0722)) (q (w 0x259e2cc89658bda 0x724b4c0cb0039 0x1b9c38b496b8686 0x18cc2a24717835e) (w 0x25be2e786a292db 0x25c625784c10745 0x25ce1be83ad06fd 0x219e40188670039))))) (q (q (q (q (w 0x1a824b5c2eb12d5 0x12c41d149758cd6 0x25e631a843c92ef 0x187a38ac715035d) (w 0xecc1d1497b876a 0x14ac1e8897d8932 0x2606481845692ff 0x1f163de87c50039)) (q (w 0x260e1a3833d10e5 0x94a4c2c2b104a9 0xe8c24e864d0446 0x21f40c1844d0766) (w 0xa0c11e498781b2 0x1e8c4158989844a 0x26400e80cf01a6 0x57c49389870156))) (q (q (w 0xa3434249278852 0x262e112823c930f 0x34c4b4498d851a 0x2ac4c6882b12d3) (w 0x12fc1d98883089a 0x25c43d184990746 0x249c0af887d0852 0x1944175834d10e2)) (q (w 0x1a22493c56700ae 0x2dc4c4498d8b42 0xe0401882489313 0xc2c25f83af0546) (w 0x10ac21683a3003a 0x1274326498f8c96 0x741d182311323 0x263c22683130616)))) (q (q (q (w 0x1641c0498f92d2 0x25f4226499387ba 0x128c353867c92fb 0x93a353c1bd0376) (w 0xa1449449958562 0x266610a82dc932f 0x153a4cdc68b0c99 0x19ec326499d8622)) (q (w 0x6ec4b8898e933f 0x57c12c81930362 0xfbc28a498f890a 0x268e14286849343) (w 0x177c1c8893f0ec5 0x25c61758970934b 0x269e4ca862f12b1 0xadc16d49a989ba))) (q (q (w 0x93a4d6c13f1357 0x19c435749af844a 0x26ce3b586dc9363 0x17224dac0090e22) (w 0x26de2a5854f03b6 0xa6e14a829b0385 0xe4400489b30e75 0x95e15782569367)) (q (w 0x8ea4dcc31b136d 0x1dac39d49bb844a 0x26fe26e8454937b 0x145a4e0c2f90871) (w 0xbc421c49c382a2 0x271e2e0854a938b 0x15324e4c2b105b5 0xac44d749cb8b82)))))) (q (q (q (q (q (w 0x8cc33a864c939b 0x2746319824e939f 0xa7e14b829f0385 0x1a824bbc4c512ed) (w 0x1b9c37249d389ca 0x1b9e11880a88dcb 0x8d44eac6770c99 0x342e481b50da2)) (q (w 0xe8c4db842f063a 0x18c42a049d784b2 0x1a024edc43913b3 0x199434049dd8b3e) (w 0x2786339864c93bf 0x26524f1c0c10875 0x279e11289e58306 0x134c4f4c14f0a25))) (q (q (w 0x27b609d851293d7 0x26ba4f7c2f9087d 0x268c41d49f1854a 0x894142823c93e7) (w 0x20cc4fbc0bf13eb 0x27ee1f7851693f3 0x167c2d0854d13f1 0x16fc1d149f98d02)) (q (w 0xbac31386210796 0x27f44fc89f293fb 0x70c12c81970336 0x19dc33c81ff0326) (w 0x1abc35b859d0cc6 0x15c0af865113d6 0x187a4f9c5670ad2 0xb124fcc62703aa)))) (q (q (q (w 0x1abc35b867903fe 0x1984242834d07a2 0x27fe02b82eb110e 0x1adc500c4610cc1) (w 0x281611282529407 0x28043574a0781c6 0x7fc162826f1403 0x19824ffc9ff1406)) (q (w 0xa1416b4a0988f2 0x283607582549417 0x1ac41e886770a11 0x12842844a0f8d6e) (w 0x9b4357864d07a2 0x283c0ff82c504de 0x143432889ff089e 0x172a137c5670ad2))) (q (q (w 0x224a250c61f13f2 0xdc624283710c4e 0x27fe0fc819b0325 0x70a137c9f304dd) (w 0xa1416e49f38cf2 0x9644e6882e941f 0x28460c1815f0326 0x22ac508818d1025)) (q (w 0x3ac22d4a1180ae 0x26a250ac4dd1427 0x12144074a178306 0x286e2d486829433) (w 0xb7250ec0e5020d 0x180c3414a1f8416 0x288e26f87dc9443 0xc945088a151426))))) (q (q (q (q (w 0x9644e6882c9423 0x282444c88110306 0x284613786511422 0x41a512c90f0f91) (w 0x53c4e44a2781b2 0x28ae48787c09453 0x167c2d086211075 0x28a61058a28945b)) (q (w 0x145a517c0b90f39 0x28b44ef4a3187ba 0x15a412c819b1082 0x65c4ee854c945b) (w 0x159c42088330cca 0x28b612c89f7145a 0x1b7636f86dd0011 0x28441378a2d1049))) (q (q (w 0x28ce48787be8dbf 0x9bc5088a2d0dbe 0x1b7e2d0868084df 0x153c2cf82f11201) (w 0x9d43424a118a9a 0x20bc48287c0945b 0x21dc2d0887e920b 0x28de4d48812946b)) (q (w 0x107451cc0eb08b1 0x28f627287ca9477 0x10bc4cf4a3f89ba 0x20ac17c88329483) (w 0x291631a89949487 0x3640814a478872 0x1d8c3b786da9493 0x13842c885df0012)))) (q (q (q (w 0x256434f815901ce 0x2f4158824f04aa 0xb84522843b0162 0x15540c981e3148e) (w 0x199402b818302be 0x1a6433f86d10c02 0x290a522c26f0a1a 0x18d421c82f10a9e)) (q (w 0x9640cb82b1049e 0x159c0c189a3148a 0x1a02522c3410cca 0x2ac21f4a478756) (w 0x29360c681c29497 0x6ba527c0bf12bd 0x27ec40f49b5936a 0x294e0a7880f14a3))) (q (q (w 0xfc428b4a558d82 0x19e4119864c94af 0x1b044fd883a94b3 0x20ac420814f14b7) (w 0x297e1f7836494bb 0x1a02388c711035d 0x1a02530c43b0c5a 0x18ac2a04a638c5e)) (q (w 0x1cee39d839094cb 0x70a533c90f0f8d 0x2362534c2990526 0x239446086c1131a) (w 0x29b6316868494d7 0x29544124a6f8872 0x27ea52ac34104b2 0x295452e4a71829e))))))) (q (q (q (q (q (q (w 0xd0413789f7148a 0x295605f843e948b 0x231c41f8a5d85f2 0x1aec36088e894e7) (w 0x23c436388ea94eb 0x27ec4b04a7594ea 0x28024b0c14f14ea 0x22144418a018ce2)) (q (w 0x9645008a7294ef 0x57c50181ff0326 0x9644124a7380ae 0x2fc53dc84114f3) (w 0x29cc46482f9087e 0xb124b0c96114ee 0x9644114a73836a 0x29f607187da94ef))) (q (q (w 0x258253fc2591081 0x25861a085690ca2 0xe8c0e185c50a99 0x64c33b8679032e) (w 0x280c23081ff0d5e 0x15c0af82eb0cc2 0x153c1da89d69503 0x275e0af81970a9a)) (q (w 0x23c454086c11046 0x143432882eb11c2 0xd1c1a085670ad2 0x70c21889ce9507) (w 0x2a160bc8173003a 0x63454286910a99 0xbac35d88e5104a 0x159c02b815f0ca2)))) (q (q (q (w 0x2a1621b89611506 0x2fc543c2f1087d 0x9640cb88410a9e 0x2a0c5428a01104a) (w 0x159c2b4865112c2 0x53c28a4961886e 0x2a1627287be9507 0x23e2544c14f0a2d)) (q (w 0x197c2364a8b81c6 0x28be05f8a2e951b 0x1f02547c0a50469 0x60c4c28a9181c6) (w 0x2a5610a89c89527 0x2a4e0c189cd1525 0x2a4a545c13b1515 0x2a4e522896104b2))) (q (q (w 0xfbc542ca851505 0x2a661118248952f 0x2a4c5228a9712c1 0x2a6e2e1854c952f) (w 0x203a54ec0e304a9 0x2a5e5498341152e 0x207a54fc2231329 0x117c550c6610d8e)) (q (w 0x19cc54f864c9547 0x207c31085bb0746 0x60c32882eb0cbe 0x7e40de83470ad2) (w 0x2a5c02b815f0326 0x159c52289611526 0x2a9631786a0953f 0x2a5c3288a9f1541))))) (q (q (q (q (w 0x2a4c54b8aa31526 0x2a743ed4a938ca2 0x2254bc2b10306 0x258236bc6d90dae) (w 0x4ec3ed46d9952e 0x2a5e1608a9c92c3 0x1b665228a930db1 0x2fc522c14f1225)) (q (w 0x22a453b883f1527 0x5142894a778db2 0x2a8633286de953f 0x27ca551c4d30a25) (w 0xc9451d49f38b3a 0x27dc12c882e954f 0x204c36c8a77154e 0x41a53bc6d9154e))) (q (q (w 0x4ec50e4aa781ce 0x2a4c4e688aa9553 0x2102549c6bb0306 0x2aae0c1882f1352) (w 0x952556c9a91049 0x9645564aaf855e 0x1aec5498aab0306 0x204a556c6d914ee)) (q (w 0x2aac5568ab184b2 0x1b6453b86bb1526 0x2aae33886b09527 0x64c0ff8a371156) (w 0x15c0c1815f04b2 0x2ab61418908946f 0x28dc41789770f4e 0x15a417580eb1146)))) (q (q (q (w 0x2a4c3308489067a 0x10dc36c865114ee 0x57c4ff49778a1a 0x26160c1898493ff) (w 0x22ac55582a504a9 0x116251bc1830ca2 0x261451b8ab3883a 0x2a4c2b4832512ee)) (q (w 0xd3236cc6d914ee 0xbac4438977890a 0x28de1a38812930b 0x28dc4c28a091021) (w 0x194433086d900ae 0x28dc50b8824946f 0x15a40ff818d1556 0x12144084a178ca2))) (q (q (w 0x29de0308108946f 0x15c0af8a170325 0xdc41e5834c942f 0xdc617586010c4e) (w 0x3ac11282570fb9 0xf444d88a151082 0x113c19282eb069a 0x134c4d8889884af)) (q (w 0x95c2428a131352 0x60c1928a1704b2 0x198436c856900ae 0x121444342578ca2) (w 0x265444c4a178682 0x20b45008a93844a 0x60c2868489156b 0x198412b8a170ad2)))))) (q (q (q (q (q (w 0x2ade32882590db2 0x26c44558a3d1505 0x261443983d107de 0x15a402b8ab708f2) (w 0x1b643308257142e 0xdc445249858ca2 0xdc45048ab486e3 0x60c12c819b130a)) (q (w 0x198436c856900ae 0x204a1b8c2570ca2 0xdc4408898588f2 0x194433086d904ae) (w 0x2a0c27287c884af 0xd041a3892707de 0x22640c189a9110e 0x197c36388930d76))) (q (q (w 0xe8a1b8c6d904ae 0x12b44d4c2350382 0x11344cd83b30142 0x12b44d4864c9337) (w 0x266c04c868b097e 0xd1c23c842908da 0x159c0af865105d6 0x266e2698a3f0d17)) (q (w 0x269a4d4c14f1341 0x95c1b881831336 0xd044d488849337 0x285e1928a131156) (w 0x134c3458a231155 0x1aec53a8371142e 0x1a2e12b867f1336 0x29e24c7c33d131d)))) (q (q (q (w 0xbac4c7499b8d76 0x263e2b380570ca2 0x11341d984ad0745 0xbac1a684790852) (w 0x288e26e8a82942f 0x285c1f783471026 0x207440f898f101e 0xbac0af805712d2)) (q (w 0xdc4345899b04b2 0x94a12bc2570d8e 0x3ac1b8c4590c6a 0x263e19288130d17) (w 0x1ae411189951049 0xecc1d1849d0c9a 0xd1c214897d089a 0x159c2b4818305d6))) (q (q (w 0x64c0ff898f103a 0x1944411826f0cbe 0x57c02b89690306 0x25a612b825905d6) (w 0x20424bec31b0a9d 0x1b644b4898f84b2 0x266e05d810892d3 0x285e0c183250d15)) (q (w 0x275a51ec6c11525 0x28f4448850d05d6 0x134c28a49d78306 0x28fc4f886b8947f) (w 0xa14341814f0cc6 0x222c2d08a251132 0x28f444983ef13ae 0xd041a388711022))))) (q (q (q (q (w 0x20b41378a17110e 0x15a40c18651112e 0x25a412b86d90ace 0x8f4317868493af) (w 0x65c2a68a6a93e3 0x25c40de85970326 0xa142b3805702be 0x1ae43318684944b)) (q (w 0x60c32889af054a 0x28f61e882850ad2 0xd1c51e868b1155 0x275c0c18325144a) (w 0x38c3cb4a2593ce 0x9541578796947b 0x24d45128183147a 0x11b2512c225050a))) (q (q (w 0x2dc4d484d31492 0x10a444189710f6e 0x19441a0834708f2 0x95c470814f13ae) (w 0x284c26f87da9353 0x29d44d48a3d9152 0x279c12b8325144a 0x2dc146823c9353)) (q (w 0x1efa51fc225144b 0x3943df4a6b8276 0x204c26e882494f3 0x2a4e09d87c09507) (w 0x25a419289a91209 0x28f255ac347120b 0xc941a38ab504de 0x28244bb426f84ae)))) (q (q (q (w 0x21024bbc2eb0cc2 0x514145892914b6 0x20e44b8879d107e 0xd3423c89271352) (w 0x1b644b4825705d6 0x15c4eb826f12ee 0x24144bb42578ca2 0x95c1a0805704de)) (q (w 0x11b212bc9d70ca2 0x9c4326426f8852 0x24fc3a3427384e6 0x241627c86d98722) (w 0x2052493c5a10f9d 0xf44330834d090e 0x64c0ff8a030d6e 0x24fe02b82eb02be))) (q (q (w 0x20ba4b4c68b1135 0x1adc1528a0d135e 0x25a4243834d07a2 0x60c33082eb064a) (w 0x854507497780ae 0x275e24386609353 0x95c49f825912ed 0x1f324bbc5690ca2)) (q (w 0x1a0a51ec501153a 0x2ad62d08a5b850a 0x22d441888b9115a 0x2a0433089fd08fa) (w 0x1674331867713e6 0x57c0c18a3d0d5e 0xd1c50182a51402 0x24fc12c818d12ee)))))))) (q (q (q (q (q (q (q (w 0x159c02b865113fe 0x19822b3c2570ad2 0x28ec44c493f8ca2 0x24fc23e84831156) (w 0x95c2b388bb064a 0x25de25b87b88acf 0x8f448480b71132 0x22ec36488f1050a)) (q (w 0x2806112856704ae 0x153c501c3b50a99 0x28065008a7a947b 0x2fc3d489711111) (w 0x25c612b88b3016e 0xb72540c4290899 0x20c255bc28b0286 0x60c4b44ab984b2))) (q (q (w 0x159c50086c3064a 0x96440a496984ae 0x159c50086c31577 0x25c411e4abd84ae) (w 0x2af44188285044a 0x25a41a386bb1172 0x95c2b38a010d86 0x189c1d886208acf)) (q (w 0xd1c19e848892d3 0xcac278845a92e3 0x1164318855e9403 0x2afe05c8922957b) (w 0x15c2560c5cf0d39 0x70a561c6510a66 0x13fc2344ac58be6 0x10bc27d8468958f)))) (q (q (q (w 0x2b2e218846e9593 0x17f2566c52f0ac1 0x176c4b14acf87a6 0x18c42b14ad18bb2) (w 0x2b5627888fc95a7 0x14aa56bc62b0abd 0x1a0a56cc40109fe 0x2b4c22c4adb8b42)) (q (w 0x2b76195845a95a7 0x9ba56fc3250ac5 0x14c0c9426f88ea 0x16d434b4ae183fe) (w 0x2b9627888fa95c7 0x1ac2573c04d0ae1 0x19542b84ae98c82 0x2bb6208862695d7))) (q (q (w 0x2203cc3bb00f1 0x19542b646e58dca 0x2bc6280846a95df 0x2bce29986590ae1) (w 0x2bd61f985cf0c19 0x249257bc34506fd 0x173c3054af98a02 0x2bf6145892895f7)) (q (w 0x158a57fc417011d 0x4c07b4b018a5e 0x14cc2b540f781f2 0x1acc2f689f281f3) (w 0xa2c3d64b038d6e 0xa2c3d14b0591a6 0xa943594b079106 0x2c26317866304a2))))) (q (q (q (q (w 0xc1c1c889bd0e51 0x1ad431c86b6937b 0x220c17c88c68d6b 0x2b860af8ae08d6f) (w 0x19f211ac1610469 0x16642ff467d8b3a 0x17e62cc85f88bff 0x17ea1a9c2eb06a5)) (q (w 0xbac1a745fb8b32 0x14d61778534869f 0x10d21a6c2eb0699 0xba4191443585da) (w 0xc76174831c8647 0xc8218fc2e9063d 0x11ec238432185d2 0x64e0af819288e3))) (q (q (w 0xd420cac15f0329 0x16642fe435185d6 0x171e2cb85c68bfb 0x172a2e4c5970b91) (w 0x5740c045cb8b2e 0x5fe0ae817e8303 0x282249bc15f126d 0x9c45474a098ca6)) (q (w 0x2b3e2cc8ace951f 0x16c22d9c58f0b65 0x55c0c445b18b1e 0x109e17284268313) (w 0xc1a184c2e10611 0xb8c19a430785c2 0xce61718338866b 0x5b219bc2e3066d)))) (q (q (q (w 0x16442f0416d82aa 0xc1617083048bc3 0x177a2f1c5910bc5 0x164c29845df8b22) (w 0x5560aa816e8a63 0x2aba0b7c0e51401 0xba44bf4a0181e2 0x27f60db89fc92ff)) (q (w 0x2b42222c5970889 0x15fc57a4aaf8b22 0x1b8e371800895a3 0x2236dc6db0011) (w 0x1c340d740098dc2 0x1c3638781ae8dc3 0xe420d7c713035d 0x1ce41c8470f8e6e))) (q (q (w 0x1cde39e83908e27 0x109a1c8c73f0721 0x1d5429844278e8a 0x14c63a985308e73) (w 0x1b82337c7710cdd 0x1db438746e18eda 0x1c863b787208e1f 0x1c3236dc76f0db5)) (q (w 0x1dbc389470d8ede 0x1bb63b586ec8e27 0x1c1a37fc76b0dfd 0x1dac39447078ed6) (w 0x1cc63b587308e53 0x1bba39ec76b0eb1 0x1d9c00446ef8ece 0x6be3b381ae8013)))))) (q (q (q (q (q (w 0x1be237ac74f0de9 0x1d3c39546f98e9e 0x1cce3a787328e57 0x1d3239fc74f0e85) (w 0x1d3c37147438e9e 0x1cde3a787368dc7 0x1bea381c7250e05 0x1c9438546fb8e4a)) (q (w 0xe661cc801c8e17 0x72176c2ed0039 0x217c00e42e985d2 0xb7e16f801c8e4b) (w 0x72175c2eb0039 0xe5400e42ef85de 0xe7e1cf801c872b 0x723a2c80d0039))) (q (q (w 0x211400e474d90aa 0x1d4e424801c8e9f 0x723aac86b0039 0x218c00e475990de) (w 0x1dae426801c8ecf 0x723b6c8590039 0x20a400e476f90a2 0x1dfe3bf801c8ee3)) (q (w 0xe8a00ec7a10039 0x1f9c1d1401b8036 0x4600883a28f43 0x1e8200bc0170745) (w 0x58c29a43a38ffa 0x1e860b08a8e8a6b 0xb7a392c7fb0e49 0x58c17742df8fca)))) (q (q (q (w 0x1ce60ad873885df 0x1d120adc15b0a61 0x1fd43a645318fbe 0x1d363f5874e8e8b) (w 0x1d523a7c7ed0ea5 0x201c3ac4753900a 0x1d663ff87668eab 0x1db23b3c7ef0ed5)) (q (w 0x1fc43b7476b8ff2 0x1dbe3f087708edb 0x723b8c7770efd 0x167c2a8401d8f32) (w 0x24823bfc6890eef 0x25b411d47e7855e 0xa0c14287b6901b 0x8a411389b49053))) (q (q (w 0x10441888380908b 0x5c00d88669093 0x942426c8dd0022 0x187a428c2af01e2) (w 0x5a42ac5b7081a 0xdfa42cc4fd0a06 0xeac4b1485f8822 0x150c2a2858f0392)) (q (w 0x20ac195883490c7 0x1acc10382c490d7 0x1b72437c6711362 0x115c22d8425065a) (w 0x13bc274873692db 0x20ec2e7883489df 0x2bd610a82da951f 0x2c2e41d85831065))))) (q (q (q (q (w 0x2c36464858311d5 0x2c3e44285871191 0x2c463e785870f8d 0x2c4e2c1858910ed) (w 0x2c56463858311d1 0x2c5e2bc8583119d 0x2c66142828b0f39 0x20ca58dc2af0f8d)) (q (w 0x220a58ec82b0b0e 0x244258fc8c70b0e 0xa2c47a49118bca 0x2c8e2e6869e9643) (w 0x1132592c22304a1 0x18ac3404b2788ee 0x107c4d94b298a86 0x2e421f49b38842))) (q (q (w 0x2cb64bc823c9657 0x1b72597c6710d65 0x135c4ba4b3181ba 0xf8c1f5839092eb) (w 0x25e04b810e9667 0x1aba59ac4d90a25 0x246a59bc5cd09a6 0x26d259cc2c101c6)) (q (w 0x16443054b3b8456 0x3ec1284b3d8b1e 0x2c965928248967f 0x3745a0c22d04a1) (w 0x2d16055843c9687 0x2cba5a3c4d70a25 0x36c0814b498cae 0x18d41284b4b8162)))) (q (q (q (w 0x2d3e0718102969b 0x1c8e14881af0e45 0x1a82379c0090de5 0x13943514b5189a6) (w 0x34c16f4b538582 0xcec4854b558196 0x2d6605686e296af 0x2d6e29785cf0abd)) (q (w 0x11b25aec62f049d 0x5c3aa4b5f81b2 0x23a5b0c8e50022 0x145a039c07300d6) (w 0xaec35043eb87d6 0x2d962a188c896c7 0x2d7a598c0e71661 0x5643f4825308ee))) (q (q (w 0x9425afc42902ae 0x16842a04b6781c6 0xb9c429886916d3 0x1a0c46f4b6b85c2) (w 0x2ca25b6c58f0b2a 0x16543404b6f8b42 0x1a14333890496e3 0x8ac31b4b739252)) (q (w 0x2dde334868496eb 0x195c35c427f84fe 0x12bc260884c96f3 0x2dee214847716ae) (w 0x2df60f381eb0d3d 0x2dfe17282e10871 0x163c387875b0b65 0x7945ae8b7c9703))))))) (q (q (q (q (q (q (w 0x1b8438c4b5d83ce 0x1d0638787409707 0xd042344b8587ee 0x7242d94b878cb2) (w 0x2e2e07187c89713 0xa418286e50e59 0x130c3dc430585c2 0x10a423b846c971b)) (q (w 0x2e4635e89b0971f 0x2d225c9c5930a85 0x80c14d4b958d7a 0x9525cbc15f0b32) (w 0x2dc25ccc1e703ca 0x71c3444b718b1e 0x16ac17f89da9737 0x2dde13d8b76973b))) (q (q (w 0x16ac1d38a650d01 0x1bce37980c4973f 0x2b325d0c0450ac5 0x150a5d1c1eb03ca) (w 0xbfc4d94ba58a5e 0x2e9e5bf843b087e 0xf145d4c3c90abd 0x2e860218ba09757)) (q (w 0x189a38ec6dd0e39 0x14bc2a04bad8bca 0x2e2438b8760975f 0x164434e4b898b1e) (w 0x19b43504bb18b2a 0xd042b54bb38556 0x2e825dbc5e5176b 0x9d416b4ba18a5e)))) (q (q (q (w 0x2e4e2c78b929773 0x1bca5ddc2ab05ad 0xec1744bbd8126 0x9ec15482d6977f) (w 0x7a60f4812a9783 0x9225e1c3f106d5 0x5c3a24bc58156 0x2e6a5e3c0110036)) (q (w 0xe9c21c4b9b8392 0x1ae42f286d49793 0x11dc4a54bcb8d66 0x17942b94bcd8852) (w 0xedc1914bcf8cae 0x2efe0ae8bbe97a3 0x276a5e9c4d308d5 0x2f4a5eac3a70752))) (q (q (w 0x13843504bd3864a 0x2f6614582dc97af 0x2f6e2c785930a81 0x94a5eec66d0d3d) (w 0xecc2664bdf81c6 0x17ac4d84be1889a 0x2f9600d82ea97c7 0x2f9e1d383a91201)) (q (w 0x26d25f4c7690bbd 0x9ec5dd4beb8512 0x2fb615a82da9777 0x6c00880170ecd) (w 0x2ddc4b14bef9146 0x11cc323856a97e3 0xb5a5f9c3410bca 0x1ae25fac27b054e))))) (q (q (q (q (w 0x15ac5708bf78c82 0x19642f28bcf17e6 0x10a42394ae18682 0x2fee20f843897f3) (w 0x1a1a03dc6f100f5 0x7140e385430c56 0xbf41b346878392 0x11dc2148b868de3)) (q (w 0x2ff639a8334970f 0xdfa5ffc0e3020d 0x10244264c018682 0xecc18f4c0387fa) (w 0x340658c05889a 0x302629d8680980f 0x1a5a605c3c10a25 0x30360e1829b0b7a))) (q (q (w 0x11b4234805501e9 0x30462728512981f 0xc7a609c017177d 0x305622683b30022) (w 0x179435786410ad9 0x19042b54c178d82 0x305c2f282570d5e 0x135c39b4c178d82)) (q (w 0x135c39d4c1989c2 0x260c2b94c1b89c2 0x6c5b049838bce 0x1b045044b6191ca) (w 0x2a761578a9c983b 0x276a60fc6bb12a9 0x183a610cc1f0b3e 0xf2c20c4c238b42)))) (q (q (q (w 0x309e05c8b4e984b 0x11ca614c3ed0a2d 0x276a615c0d9064a 0x34c00e4c2d8b42) (w 0x3443cb4c2f81a2 0xcec1a18be49863 0x6c00b875897cb 0x32c1754c3391b2)) (q (w 0xabc272891a986b 0x30e62148932986f 0xc3e205830f0701 0xb7261dc6670d01) (w 0xc8c1be4c3d8512 0x32c6174c3f92e6 0xbac25783a2985f 0xac448d4c41803a))) (q (q (w 0x15ac10181929887 0x1ac1874c458ae2 0x2334257801a80d7 0x166c29a430f8f5a) (w 0xdfc01983768a6b 0x31261918376988f 0x1a22625c0cb0899 0x81c2fd4c4d84ea)) (q (w 0x2d265a489b1189f 0x2452628c3b9183d 0x127433e4c538cca 0x315e21882ec98ab) (w 0x128262cc32306f1 0x1b043304c5b8bd6 0x38c3e54c5d8c9e 0x31861e785fc98bf)))))) (q (q (q (q (q (w 0x2f0a631c2c50d71 0xf1428a4bc380c6 0x1c0c0b64c6586ca 0x15041c882fd18cf) (w 0x1a2431586670396 0x3192634c6811652 0x1a1c61e4c6587be 0x31ae05c843a8d0f)) (q (w 0x17945e7819b0c45 0xe41244c6d8682 0xed42e5832303ba 0x2f12637c37b0c46) (w 0xa9416b810304ea 0x195c5f986b901b2 0x2e6416d4bf38bca 0x2fc407182af18e3))) (q (q (w 0x13643e84bf1920a 0xf0442b87f717e2 0x31ce5b885130a2e 0x38c0ab815904a5) (w 0xb5a63ac90517e2 0x2fc41578c778512 0xd740834bf1920a 0x31ee26c87d898f3)) (q (w 0x31f61568ba305b5 0x2ea263fc2af0fb1 0x16ac2a04ba98652 0x2dfc4234c8185ea) (w 0x188c11087749907 0x179434c8c72990b 0x321e28b83dd190a 0x18dc2af824b18f1)))) (q (q (q (w 0x17346438acd0a5e 0x13643338493190a 0x8dc6348c750b3e 0x2e7c1ee8b710d32) (w 0x145c1f885130782 0x157c6394c698d0e 0x167c31185cd0bca 0xb9c3be85410442)) (q (w 0x1a1c63482e305c2 0xfc45cf83dd0d32 0x13643e34c698a2e 0x1fa44218bf118e7) (w 0x144c5cf83c118d2 0x1b5434c8b710a2e 0x31a612f850d0d9e 0x8c4488818f10cd))) (q (q (w 0x3440b68249003e 0x1ed40b288950e06 0xa2c2a384390722 0x18b433382750512) (w 0x167c34086890c56 0xd843c882210c46 0xf741f383f107be 0x179443288db046e)) (q (w 0xfc62c3857b11a2 0x321607182af04a1 0x92412781831221 0x97c1f88516990f) (w 0xa940b28c8687e3 0x2c1c06886b90a8e 0x18bc331862b04ea 0x2f9c340868910e2))))) (q (q (q (q (w 0x31cc5f883a70b56 0x145c28984d30782 0x210c2bc88790bca 0xfc444087e910f6) (w 0x195c34c86d518d2 0x1f3a1f8c50d0d9e 0xf9c1ef8bf109b2 0x214c43b85170a26)) (q (w 0x1a641f888bf0fe6 0x2ea21f8c50d0d9e 0xca41b247e98a5e 0x31a654e87d89753) (w 0x2eac28a4c738306 0xc3c02a8c409757 0x2e3c2608b5708d2 0x10a423b8c39170e))) (q (q (w 0x1f42187c1190cae 0x136426383b918da 0xc3c6418c750922 0xf745b886990a1a) (w 0x2e7c343851309a6 0x17842af430f8a2e 0x11a438b83250ed2 0xd54214847716be)) (q (w 0xcd6023833496bf 0x1da42f0855f159a 0x18dc0ac87170e6a 0x320c63a86670926) (w 0xd542978c7d16be 0x1a1c2698b7716e2 0x2c145908b728d0f 0x2d7e5b888570f5a)))) (q (q (q (w 0x65c320864917e5 0xd042f28bcf0ad6 0xc3c45e4bf38cae 0xc3e28984d317e6) (w 0x2f92343cb9f0d0d 0x30e423484c1095e 0x1d7a620c42908ee 0x1cae2d883070e56)) (q (w 0x10ec1448c6d8052 0x124c5fd8b730d02 0x2f9c5f884d90cce 0x1fcc4298c411116) (w 0xc3c34387f51182 0xd5432b86990c02 0x144c269851716e2 0x22f45cf8b5e861f))) (q (q (w 0x1a241d48b7296bf 0x214c3d5828b1642 0x18041878b5f0d0e 0x145c5b886570d32) (w 0xc3e28984d317e6 0x2fc43338c0917f5 0x1fe4620888d17ce 0x22f43fb8857119a)) (q (w 0x31b2343c4d316e2 0x1a143fbc43b039e 0x199c2498bfb0d02 0x31044458be717e2) (w 0x1fd446087f310a6 0x2dc41aa86870af2 0x16b463a468789a6 0x1a1434486670b56))))))))) (q (q (q (q (q (q (q (q (w 0x2dc445e8857160a 0xea40e48c748fe7 0x1a1434482dd0cce 0x15e442987ab0516) (w 0x2fcc18786870fe6 0x2dc428b851309a6 0xc3e32b86990c02 0x300c06380cd073d)) (q (w 0x19245348c6f0492 0x66c0c6818f033a 0x17945e7856b032e 0x237440186570682) (w 0x61c54e468796f6 0x2d3c05e80b10dca 0x2ff23f9c391120a 0x157c5668717008e))) (q (q (w 0x1fca566c52f18fa 0x200434c8c7b17ce 0x2dec44a886511b6 0x16ac17f89008fe7) (w 0x144c3f985169003 0x1a1e187868711a2 0x1fce48285ab0d11 0x1fcc5afc6670d09)) (q (w 0x219446d86991642 0x1a1c3da828b118a 0xfc43678513061e 0xc3e12f850d0daa) (w 0x85a1f8cc0b0a2d 0x6540d346879706 0xab40c2824e8fe7 0x2cc40c3825296e7)))) (q (q (q (w 0x2dee38a87110dc6 0x157a187c3f1061d 0x2eac5c1c3c3077e 0xc3e0a7830e973f) (w 0xb8c17083651085 0x234016808a9757 0x2f3e2f28622805b 0x14525f8c21105b9)) (q (w 0x14142344bf389c6 0x30260e6816c97fb 0x10fa5dbc657176d 0x15b2605c303017a) (w 0x1a642b585678ace 0xe5c2654c418c9e 0x137c3df44cb89a2 0x606188818089a3))) (q (q (w 0xb5a47bc62d11ed 0x173c4a64c6d8562 0xb1c0dd82c898df 0xb261e88352858f) (w 0xd9a63ac5a10c15 0x12c5734c7b85f2 0x321e2db862895cf 0x183a644c2851319)) (q (w 0x137c2894c8b87ea 0x1744194855e991b 0xadc272896e991f 0x324e26f88fe9923) (w 0x206264ac0f111fd 0x60264bc80f0b02 0x1c9c18341818626 0x137c28847278dae))))) (q (q (q (q (w 0x16e40bd854c9933 0x32762c4881e9937 0x327e2b582570ad9 0x152a650c5330a99) (w 0x10a42374ca38a66 0x329e23f880e994b 0x327a654c2f91655 0x115a655c6510a66)) (q (w 0x175434e4cad81d6 0x32c60e68b80995f 0x32ce23f834106ed 0xdea65ac64f165d) (w 0xbe42a24cb79462 0x32ee20886289973 0x32f629785770a85 0xb7265fc4d50a25))) (q (q (w 0x2cea660c2891736 0x9541288b43030a 0x11ec208852a9677 0x3316249843a9987) (w 0x331e17282e31471 0x2dae429858316d5 0xb8417280bf0879 0x332e299864c9993)) (q (w 0x202a666c0f508d9 0x33464138ccf84b2 0x334e05c81450205 0x40a66ac259104d) (w 0x33660a28cd7816e 0x1f0a66dc14f0205 0x331c4254cdd8276 0x338615782da99bf)))) (q (q (q (w 0x1a7a671c4f108b9 0x89431b4a219442 0x199417382e519cb 0x1f0c0788ce299cf) (w 0x2d3a671c2e505c6 0x162452f4ce9825e 0x1f0a52fc2e105c6 0x28e44254ceb81c6)) (q (w 0x210c677c47719db 0x33c617282e314be 0x33be17282e319dd 0x209a679c2af0f85) (w 0x20c03d4cf59992 0x41c09582890e1a 0xb6c16b8bc11732 0x1c42d87e30712))) (q (q (w 0x1f0c0718139055e 0xb8c496407b8216 0xcf42b5408385ca 0x24b632a85f10257) (w 0x33de32a85e50d5d 0xb9467cc26516e9 0x19645da4cfb85ce 0xb94171845c99fb)) (q (w 0x17ac28186b488bb 0x6c00882de99ff 0xa2c47a87c29a03 0x12d425b88690f3e) (w 0x11ba681cb7f108e 0x76c0bf4d058cb2 0x252e32c894a9a0f 0xdf2684c3110899)))))) (q (q (q (q (q (w 0x311c6244d0b8682 0x343637f81549893 0x343e04d80cf05bd 0x1f0a49ac2251269) (w 0x1ec4344d11990a 0x71c2c18b8880f7 0xb5c2a2854719f6 0xb9c17087e305b6)) (q (w 0x214c0f18b89870a 0xabc09c81770386 0x1f0c12f816502e2 0x1f9414e81110492) (w 0x26c33f865b10ba 0x7a416d4cfb814a 0x5940bb88531712 0x38c135824904be))) (q (q (w 0x42c3e18115055e 0x50c052809b0cb6 0x14cc4ce409b8f3e 0x42e1888552814b) (w 0x19fc24f8cfb0135 0x894688409b80f6 0x26c5c4c82703d3 0x9240ba825e8137)) (q (w 0x924324854e99f7 0x344e261879e9a23 0x209a67dcb5519f5 0x9c41358cfb1312) (w 0x196c24f8119022e 0x26c16f8b7f108e 0x1ec5bf88471a26 0x45e26181128137)))) (q (q (q (w 0x209c05f8ceb0205 0x45c423814f199e 0x45e24f809b10ca 0x213c089c4bd0225) (w 0x14aa08bc49f022e 0xf4423742718806 0x11e42364ccf88da 0x2fc4894d138ca6)) (q (w 0x345e4f4884e9a2b 0x320a68cc4d309fe 0x27c0538d191a26 0x345a68cc85d0036) (w 0x134c5464d178972 0x34641dc8d170d2e 0x337c04f80a70ca6 0x11f45a8846c951b))) (q (q (w 0x27c0538ce31096 0x274c3e14b518562 0xac45a8884f10da 0x8945b349d390da) (w 0x274a671c2c116a3 0x2a3431c86630ce2 0x274e35d8cb48c73 0x45414e8909104d)) (q (w 0xf4400d84bf108e 0x29c42e846d08de 0x194c1358275013e 0x9ae14e8cf4822b) (w 0x211c1358b2b0f3d 0x337c170811508f2 0x219424f81170c72 0xecc22641158136))))) (q (q (q (q (w 0x21a451f8cd0822f 0xa1411d426b8f3e 0x2184110808e8c73 0x1df428b8a7107ba) (w 0x8dc12d814f14ae 0xcc08d811d19a2 0x343c22683131086 0x26c432811504d6)) (q (w 0x33b208dc84f05be 0xb94171811b0852 0x4761a3890a8237 0xb8c08d847919d9) (w 0x46e04d886505ca 0x212c07584df08b9 0x344a22ec84f08f2 0x20c436884b0a0e))) (q (q (w 0x117408b801b121e 0x46c053809f0f86 0x127c42e826b1a1e 0x454434809b10ca) (w 0x282a04fcc83109e 0x25ca08dc2af027e 0x17342af426b8682 0x21a46738cd088bb)) (q (w 0x45604d8865022a 0x243e361864f0cc1 0x219404f811510da 0x11f466f41158136) (w 0x26c432809f022a 0x11a402a846c8137 0x27e009811280ab 0x44e157813f05b5)))) (q (q (q (w 0x194c214847900a9 0x202c0f48cd4822b 0x16411081a683d3 0x2a36158891494af) (w 0x15ac0c883d70bf9 0x10bc00b4cb58ae2 0x25cc237846b079a 0x14c329847f06fe)) (q (w 0x1b343304cd18096 0x32d466ac65308fa 0x14c23e8af108d6 0x32d6329834b0ae2) (w 0x11ba673c5b50a99 0x19945464ced80a6 0x1abc62786b299eb 0x152a687c64f189f))) (q (q (w 0x13744ad4d178622 0x346e055823c9a33 0x1f0a593c429164d 0x5c5ab886d09ca) (w 0x217408b849f0a26 0x320c0a784770852 0x2ac663884b0136 0x297c10b4d1d99b6)) (q (w 0x71c11586e10e32 0xb6c16b82511732 0x3474421806319e6 0x219442d87e3020e) (w 0x33ae675814f03d2 0xd14299818f15d5 0x26c24f809e95d7 0xb5a04dcceb109e))))))) (q (q (q (q (q (q (w 0x63c579409f8286 0x160442b8af38696 0x1ee04d807a99d7 0xabc04dc13905ad) (w 0x34765c3885699e7 0x340642e80171a01 0x172268fc1fb0c49 0x10b46844d2183be)) (q (w 0x3496299854e9a47 0x349e17082e306cd 0x15ca694c2b105a9 0x286a695c6590682) (w 0xac41284a1b8512 0x3ac697c2251a5b 0x8541f9860c9a63 0x34ce0ee85c887e7))) (q (q (w 0x310a69ac42f00a9 0x15c2621c4d301b2 0xd043298c4519a2 0x11a426986a299a3) (w 0x3641284d378562 0x34ee2998cd09a73 0x34f6338829d15c5 0x1a1a69fc3fd0c4d)) (q (w 0x33ea343c85b0fc6 0xabc64282231772 0x213c0a781e90f86 0x33ee5bf88471a06) (w 0x6242f085791599 0x1c143b1806310a6 0x1c34405868702ee 0x41c13a81c70492)))) (q (q (q (w 0x8ac16d8b9919e6 0xabc61b8c85153a 0x8c405480d90f86 0xe245aa8cfb05be) (w 0x1ec003885b0fc6 0x53c0f488650c02 0x10a42278d03109e 0x5a003cb7f108e)) (q (w 0x63c08b89830932 0x215c6778659170e 0x15142c385791086 0xb8442e817710a6) (w 0x113c0f4886505ce 0x211c40581650852 0x252a03dc00716fe 0x15e4421885719de))) (q (q (w 0x5dc42985450b0e 0x2ac66d80d91016 0xb9c170816500f6 0x340c42781e910ca) (w 0x1ee5bf88470852 0xd0c0348a3106fd 0xe26681884f19de 0x16cc33f830f0c51)) (q (w 0x5b411087030ec2 0x167c1ee877d039a 0x15045d58bc30a8a 0xb8400188530b0e) (w 0x340c427838505ce 0x8dc30081e910ca 0x215a001c843089e 0x69c0c1818f0ac6))))) (q (q (q (q (w 0x2f0c02c877d0442 0x210c0018ceb1a4e 0xb9c17082e30712 0x7a44328b7f108e) (w 0x1c681884f029e 0x2e2466f880b00f6 0x4244c985168007 0x34240558cdd000f)) (q (w 0x212c67883110852 0x210c5bf8cc7108e 0x213c001886114be 0x1ee0f488651a06) (w 0x144c5ad84d31a39 0x1e7c5ab814510da 0x10a425684c31a02 0x212c6418cf1097e))) (q (q (w 0x214c2c18cc716d6 0x218452f884300f6 0x340c42782e30006 0xdda001c1e910ca) (w 0xcec1fe807b8622 0xc3e0b2855283d3 0xdfa1c2c5ef0c41 0x17ac3134389867a)) (q (w 0x1f0e1a784688efb 0x152a3f1c42f08d9 0x341c2a548578c8e 0xe02432c6470a9e) (w 0x7c42f049838822 0x297e1cb850a9327 0x2f8a566c5010d5d 0x16042af4b558a06)))) (q (q (q (w 0x2e2614e824896d7 0x1b141c9840118b5 0x2f8e48e82529757 0x5c008801b0e9d) (w 0xd2c62b4c5b9122 0x315e32c846b08da 0x94c15380931369 0x17f24dac24f16e6)) (q (w 0x1341a94c8383fa 0x33761bb838107a6 0x2f3266fc6550ad5 0x19542b94bcd8cb2) (w 0xafc4b14ceb8bca 0x120c3304cef8572 0x33ee01d817e99e3 0x1b92647c57f191d))) (q (q (w 0x1b9a680c0b30186 0x5a681c42d0196 0x233a683c3fb080e 0x94268ec5810b12) (w 0x30ca693c0eb123a 0x8d2619c8d90022 0x8f2122c09d048a 0x10bc5fe4845908a)) (q (w 0x19944c34bfd8cae 0x350609e8514930f 0x17ea686cd0d0e21 0x11626a1c20907b2) (w 0x35160798253008e 0x26026a3c3bf066d 0x30e26a4c4f1056e 0xa2c16b4c3988ee)))))) (q (q (q (q (q (w 0x35226a6c1431a97 0x107421c4d4981ca 0x253e4a784569a9f 0x354621484771a11) (w 0x5640ab8bdf0f75 0x179432a8aaa82af 0x1eee1fa89c282b3 0xd925dac5331769)) (q (w 0xed418e4d538756 0x199426e869c9aab 0x35660a081089aaf 0x15b46adc3d30699) (w 0x323609d8c8c9abb 0x317269fc5eb1a7d 0xec41c04d5f890a 0x358e1d8854a9ac3))) (q (q (w 0x27a26b2c5e51881 0xa0c1204d6789ba 0x35ae01d831c9ad3 0x35b62dd840d0c51) (w 0x1ce0a9841300e5 0x1ce20adc2e702b5 0xeec69042e785ce 0x344e2148d128e73)) (q (w 0x21220acc6bd02b1 0x15e458048498902 0x2e862bc8ba09603 0x327a60bc655182d) (w 0x11fc1354c9f8ca2 0x34863288cca84d7 0x7a269ec6bd1a79 0x15dc5ad41e988ee)))) (q (q (q (w 0x2e962bc8ba496b7 0x2d225d5c39d1755 0x160c5b44b498cae 0x30f61098c3c96d3) (w 0x15ca5e5c6551795 0x301a2b7c56f0c76 0x1bc3c84573885a 0x15e43c44c079042)) (q (w 0x1a44334d6f8f0e 0x2645654d719042 0x55c05a8b589597 0x2d6600d8c12816b) (w 0x1c9a609c16b047d 0x1afc4d8472782ae 0x35d607588fe9ae7 0x35aa39fc73f0ebd))) (q (q (w 0x37c22c4d6b8766 0x35e61958d77884a 0x9440c2826116f5 0x1c726bdc15704a6) (w 0x1a1e0ab82170d0e 0x1c761308263049d 0x7ac0f389d10ac1 0x14bc195855e93a3)) (q (w 0x35fe07581049afb 0x10ea5e3c8c1178d 0x37c22b4d818c62 0x1c4c3a384f69b07) (w 0x361e43688e31b0b 0x15026c4c32b08b1 0xbd631882f50b46 0x11ca61ac0d31869))))) (q (q (q (q (w 0x94a6c5c657085e 0x10e26c6c0ed045a 0xa45f54d8f948e 0x55c21d84390d0a) (w 0x36460a3851697d7 0x364e27284df1155 0x364c3e584dd0fb9 0x230c2c3887e9b27)) (q (w 0x1a943264b139626 0x168465e46a98d52 0x365626f87d4997b 0x51e3ba81470f2d) (w 0x51c09a813d0ee5 0x15d42cc8ac4828f 0x7342d945758caa 0x2b1631885450a82))) (q (q (w 0x32ba6cbc6bb1361 0x124c2134caf8c5a 0x36661448684884f 0x11aa5f8c14b17e1) (w 0x2b226cdc049009a 0x253a6cec6590682 0x115a6cfc0e509e2 0x1a7a6d0c0e509d2)) (q (w 0x1cd419b4da39232 0x10405e86e51b4b 0x55c5a581070206 0x36a6180843c9b4f) (w 0x1c4c36d8dab817a 0x2d0c02383370e5e 0x28e46d3812904aa 0x39420e88ff09d2)))) (q (q (q (w 0x161c1b2412982ae 0x36b611389069b4f 0x3946d7c139020d 0x36ce36386609b63) (w 0x55c5574db58ca6 0x218e0ab8862955f 0x2236bc1570dad 0x55c36d400982ae)) (q (w 0x26ce0ab89b28db7 0x1b72372c1570dc9 0x55c37146dd82ae 0x1c560ab87148dc7) (w 0x1c4238bc1570e2d 0x55c370471182ae 0x1c360ab870c8dc3 0x25b20d7c157035d))) (q (q (w 0x55c5d3496d82ae 0x258e0ab8962974f 0x1bca391c1570e45 0x55c5de46f382ae) (w 0xc160ab8304977b 0x2dea598c1571661 0x55c59d4b7b82ae 0x26d60ab89b49677)) (q (w 0x2112677c15719dd 0x55c680484582ae 0x55e0ab8d0c9a03 0xdf204dc2b70135) (w 0x1c240c44d0d8626 0x29444f4db78dc6 0x1c526dcc873113a 0x1bf40aa4dbb8dc6)))))))) (q (q (q (q (q (q (q (w 0x2e1410889629b7b 0x76c0e886229b7f 0x19436b86e883a3 0x365e3278d968dd3) (w 0x18326e0c4ed0d45 0x194446a4dc387de 0x5c3b64dc58c9e 0x371e459801b0022)) (q (w 0x37262dd84090c3d 0x18a26e5c6e50721 0xebc1bc4dcd8b6a 0xc2c08b802f1b9f) (w 0x199c2d589629ba3 0x374e34286890cd2 0x375609b81410f2d 0x29326ebc0b70f49))) (q (q (w 0xd3c2354a4d82be 0xf043044dd998ae 0x40a6edc5d50d3a 0xa826eec13901ca) (w 0x8ea6efc1b10376 0xd2c2b84de182ce 0x379632c818f1bc7 0x379e26d84d50e75)) (q (w 0x27c26f4c1eb0bbd 0xbcc6e549f18182 0x89407582509bd7 0x166c2cb8d169bdb) (w 0x165c2ce86969a2f 0x37c6055895e9bdf 0x37ce39d8731066d 0x2aba6fac5cf18e9)))) (q (q (q (w 0x37de34f88fb09d6 0x1ac26fcc5a912c5 0x9526fdc8e50c9e 0x2dc3d84dfd8d36) (w 0x345c43e4dff847a 0x2b7647f8add1122 0x1b72700c5090d71 0x1f52701c73b008e)) (q (w 0x19543584e059a92 0x381670288a29c0f 0x2f8a704c3250add 0x1b946d24e0b81d6) (w 0x238426187b09b4b 0x238463a88d89c1b 0x15b450b856a98eb 0x153467d854a942f))) (q (q (w 0x166c2cb81b719f7 0x384602981929c1f 0x1f52709c2750491 0x385e16d8e15827e) (w 0x372a70cc1391355 0x255c2a64e1b8782 0x165c0e081bd1182 0x2a941274e1d8b36)) (q (w 0x38860cd881c9c3f 0x3ac711cb4d1471 0x196470288e49c4b 0x1664710856d0caa) (w 0x195435c4e058b36 0x167415282b111ca 0x4e416d4e218b32 0x2e0c5b989629c4f))))) (q (q (q (q (w 0x18ac33583a9039e 0x2bec3068bdd0c5e 0x16342be85cf122a 0x3814466820b10ba) (w 0x52c3c64afb8562 0x2bee57d88d90442 0x82c1588d2905b6 0x38ae15b87d49c53)) (q (w 0x31d2716c2af0fa9 0x1ec42ae84bd0442 0x50c12a88b30f1a 0x3894075814f0296) (w 0x38742bc8e2d05b6 0x228c70288cd0416 0x38a4472865718eb 0xa0c1428e0c9c5f))) (q (q (w 0x12546e9866e9c1b 0x116422b86370662 0x94c0c386dd084a 0x6bc388852f10ba) (w 0x9344da466f8b1a 0x59c0b5866f01e6 0xb5411d823d054e 0x2dcc105885d0b1a)) (q (w 0x19be70288cd044a 0x10e401480b30db9 0x224420e8d451246 0xa0413b8e0d0e22) (w 0x2dcc42e858d0cde 0x19be70288cd044a 0x8ec7068d4f1121 0x15342a5816505e2)))) (q (q (q (w 0x20e4112866f1182 0x239432b88a31c5e 0x19be2cd85971c52 0x166c2cb819f0a99) (w 0x383405f8890936b 0x2e7c5d089b29ba7 0x374c21d814f0206 0x21742c6830305fe)) (q (w 0x3814466852f0af2 0x12f44598e0d1122 0xa0c3d8828511c2 0x38a611c843e9ba7) (w 0x14bc2bc8dd30a8a 0x224470288cd1182 0xab44b14dd39c1a 0x374e4da8dd29c5f))) (q (q (w 0x16642ce85010d71 0x38c471588e49c63 0xb741528e151166 0x19bc1058dd305aa) (w 0x18b409284569ba7 0x1f541428adb05ba 0x1afc46c84d311c2 0x239435886c50d72)) (q (w 0x16642ce82a51c56 0x12f447041258416 0xb5414182850f62 0x385a092c20b024a) (w 0x385609288b30416 0xa947158e0111c9 0x374c45181251c2a 0x16642ce89b51182)))))) (q (q (q (q (q (w 0x49633783a1073a 0x20e21cec02702d9 0x150a092c12518ea 0x22ca1d0c1cb039e) (w 0x1f54162813f1c62 0xb6c0e081bd11ca 0xb6c57d820b1c5a 0x38b416a820b1c5a)) (q (w 0x496092866f0416 0x16642ce86571599 0x1aec1628aaa8cdf 0x193c0e081bd0b32) (w 0xa1412c8838936b 0x53c16e89b511c2 0x26d609288dd0416 0x1b0c566c2c50d61))) (q (q (w 0x16642ce89b51166 0x237432781c1037a 0xcac51c49b5824a 0x228c43e8afb883a) (w 0x120c23e84871122 0x3814466812511ba 0x374e0a782da98eb 0x1c5a514ca291165)) (q (w 0x28a2700c2770502 0x28a64da88e518ea 0x2fc32989231145 0x385610582da98eb) (w 0x236447085771be9 0x1e3445982210d92 0x198470a814b029e 0x153441c88c118ea)))) (q (q (q (w 0x166c2cb819f04b2 0x31d670288cd0416 0x34a26fac0e30fa9 0x96410588391c1a) (w 0x28a41588c751122 0x49446e89b511ca 0xccc0798ad2824b 0x496092881c936b)) (q (w 0x1f52514c6ff0e21 0x15c6764ad38272 0x33b638b876898eb 0x8ea702c48110bd) (w 0x174c4b14e1782ca 0x166c2cb854c9c57 0x6f43278acc9c67 0x2b362ce85990382))) (q (q (w 0x23941588bb91bdd 0x1ec2566c8e1159a 0x50c4598e35897a 0x2b364708acd029e) (w 0x167415282b11bf5 0x28244514dfb8b32 0x37ec4838ded1122 0x96441c8285044a)) (q (w 0x1a0a566c81d159a 0xac43514dfb8cca 0x327c46685cf09ba 0x1b1c46c859b0b32) (w 0x1b2445986bb11ca 0x96440e4e37959a 0x88c2618dfe9c73 0x228c214864d1c1a))))) (q (q (q (q (w 0x19742cd859d1c6e 0x37fe5668e391072 0x11b4706c41b0875 0x23e406c851309a6) (w 0x53c71c8839017e 0x37fc448865f0cba 0x228c56686c91166 0x38b416b4dff9c6e)) (q (w 0x238471c8839050a 0x22cc71bc14f1bfe 0x233271dcacd0d86 0x2ad441c4e3d99ea) (w 0x38ec47286651c72 0x1b3446c8dff11c2 0x2ad65668e371166 0x383c0cb856d1c79))) (q (q (w 0x2ad44608e331c72 0x38dc45986cd11b2 0x238432e8e3b11ca 0x166c2cc8acd1bfe) (w 0x2ad627287d48cbb 0x2b362d285a312c5 0x10f2028c051069d 0x1845984dff85f2)) (q (w 0x38ce0578b7a9c1f 0x224271bcb310e21 0x40a71cc165149e 0x30242a04e3b81ba) (w 0x176434e4c098a8a 0xf745444e3d89c2 0x4942cb85990c46 0x37d40834e3f91b2)))) (q (q (q (w 0x105c3c680630296 0x4942cb85990c46 0x2fc17c8b2c8f1b 0x390e380816c9c83) (w 0x22ca722c2f917f5 0xfe23c6c8d90f1a 0x38fc3c643f98e82 0x104454488b28e83)) (q (w 0x165c2cc862307ba 0x23643a0887d024a 0x1d061f38516824b 0x18402e86db0e35) (w 0xaac5ee478d842e 0x38fe0f8871691b3 0x38c2723c0e50fa9 0x3a43724e318cae))) (q (q (w 0x38b469340df81be 0x38b456982da9c93 0x19be35f866e9c97 0x387c48c80430311) (w 0x2ecc2e7870d0e0a 0x84c2c686a10d46 0x23947168125041e 0x71c4b1466f8cde)) (q (w 0x392433788a29c9b 0x19be47088b31c96 0x1664560856f1199 0x39263168183024a) (w 0x182c0e3802b1af5 0x168456d8b690a86 0x15f456e855d1182 0x39244728575119a))))))) (q (q (q (q (q (q (w 0xc943168631084a 0x116c22b891d0306 0x1ff40db80eb17c6 0x21742cd858d0382) (w 0x197446e81250cde 0x19bc47e87d4836f 0x22cc1528e3111ca 0x15422bac1b71146)) (q (w 0xb523eac8c112ae 0x38c23fec2890426 0x23ec48ec8e5058a 0x19bc45981c1037a) (w 0x6de2ba81b71146 0x15d630681c90c11 0x20e2337c165149d 0x21f468b854d1c72))) (q (q (w 0x160c2c488c11c3a 0x6de4f481b69183 0x38d256ec14f1415 0x12d44484d178172) (w 0x23840a18e349af7 0x37d40814e319166 0x22cc4708d171c62 0x345e45988e11af6)) (q (w 0x2c405e80410db9 0x3ac4898a39020e 0x21742c6841d1bce 0x195c6314d7b836e) (w 0x16642ce86970da6 0x18042cb81c1037a 0x9d428681b709a6 0x49432e8e2d05ae)))) (q (q (q (w 0xfac6bd88a3029e 0x345c4708125029e 0x10401f837098c7 0x36540db437181d6) (w 0x2e3a6cacd171af7 0x193443e82231a72 0x37bc369865714e2 0x167471682d704ea)) (q (w 0x6dc26986010b36 0x10a40a781250a1a 0x22446ca88a30cba 0x1b4e68b88e118c6) (w 0x95243ec0470dc9 0xac42738d8f1c06 0x1b4c42e858d0cca 0x6dc1e280eb083a))) (q (q (w 0x3612470c0bd0162 0x1f52631c85d0b1a 0x30ec5fd85a105e2 0x166c2cb81c1037a) (w 0x1f5609286d3103a 0x363c36d862f1a89 0x238427b8c630e8e 0xf14369885d0272)) (q (w 0x2c40db841d1472 0x228c49187d5017a 0x7d45cd871491c3 0x182430786691232) (w 0x1cec5f385a71b1e 0xf141b886e30dba 0x2f40758a39020e 0x6dc42e858d0162))))) (q (q (q (q (w 0x1b4c41c87d5083a 0x391c08147d5824a 0x20e445188e10faa 0x238638687048fab) (w 0x175c02381890456 0x314c4a9825504a2 0x19941588a1b1c4a 0x2e6e09286d30b1a)) (q (w 0xf2471282cf0c19 0x1a22167c3c1078a 0x2c9268bc5a7059a 0x168413a82cd12ae) (w 0x6f43338c3b0d0a 0x494369881d0382 0x2c9648c868092af 0x255c63185a71a2e))) (q (q (w 0x2e6c16787b101a2 0x3ac0db81390286 0x3872167c1250da6 0x1b4c40e8c3b0b42) (w 0xf2455e47b1824a 0x388463188cd078a 0x1bca4abc4d3055e 0x318e16b8b430516)) (q (w 0x35e41448bf100c9 0x1d2c36d870d0dde 0x23341c184f70e8e 0xa9c1568e2112ae) (w 0xdc43d88c63055e 0x2e6c08181070042 0x134c42e858d01d6 0x224416786d3036e)))) (q (q (q (w 0xb3e45187d51072 0x9722c6c5a70d01 0x197416786ef846e 0x1d2e1e28364859f) (w 0xb6c3d8c6030d01 0x38b434f86d3024a 0x1d2a3eac6d30cca 0x2b4c3ea474b8782)) (q (w 0x22cc0e081bd123a 0x23840c441bd859e 0x6f455a81b68383 0x1f566bd81bc859f) (w 0x228c32b86d50d5d 0x167416788e50faa 0x6dc26986010b32 0x1b4c0de850d0cfe))) (q (q (w 0x1c520dbc65d024a 0x6da0dec2b50556 0x20742cd85971182 0x49632e88dd024a) (w 0x363a0dbcad71229 0x19b448a42ab883a 0x165e32c826e859f 0x15822ccc18304a9)) (q (w 0x13544b1459b8c56 0x19760c389b48b3b 0x1b4e0f681f50ac1 0x257a3eac2f91289) (w 0x52c57a481d82ca 0x217635f8b2e9073 0x1b94448c33308b1 0x12f446948a381be)))))) (q (q (q (q (q (w 0x230645788b38f5a 0x2532466c2ff0871 0x23762768455078e 0x122a472c0c70151) (w 0x24761be837b0822 0xcda4a2cd4708a9 0x1b9439a83911c8a 0x26d62d6868292af)) (q (w 0x366455ac2ad1675 0x12f4115882317d6 0x379c24a88150c6e 0x228c46686dd0722) (w 0xf14663852f0666 0x3ac47f841d1472 0x2e43cd80b1017a 0x3692569c81b1246))) (q (q (w 0x28e41e28cc71382 0x2f407588ff083a 0x2b5e56989230162 0x2b5c19681290f7d) (w 0x23fc1e2881b15a6 0x107466380eb1472 0x2b5e334868295a7 0x1a7a5cdc60911ad)) (q (w 0xd6c3934c638562 0x2f2428b4d17804a 0x368c2ae82549793 0x36943a384f70562) (w 0x183a69cc3c50db6 0x2474032881f042a 0x203c37583a70756 0x1041ad86db1a2e)))) (q (q (q (w 0xbc43df8db100b2 0x202c22784370cb6 0x248c05880bd15a6 0x107453c8459064a) (w 0xe4248ec41d0872 0x18bc6c74a799792 0x2f2607287c095a7 0x351e14081670481)) (q (w 0x26d26bdc0bf1245 0x10441bb49b58512 0x2b5e13d8ad69b2b 0x18da1fcc3f906d5) (w 0x2d8a6f7c5950b26 0x175c3514b638cda 0x17942998cde9beb 0x387639b815a9c07))) (q (q (w 0x388645684bd0f55 0x1c42716c5b50aa5 0x1542718c2a90566 0x9a44b24e358d2a) (w 0x75c31d8b031362 0x16d4716854b02ba 0x75e092867115c6 0x195429985e50ad9)) (q (w 0x2d060768b4092cb 0x70a71cc02106d5 0x4944bf41c3824a 0x26e609289b892ff) (w 0x29a214fc125053d 0x4944db4a69824a 0x128609284a0936f 0x4214dc1250535))))) (q (q (q (q (w 0x49400b4011824a 0x6e092801a802f 0x303242cc12510b1 0x49460a4c0d824a) (w 0x2f960928be4982b 0x34ea668c12519a1 0x4946834d3b824a 0x2d660928b589a0f)) (q (w 0x237a092c1251499 0x25943fc4a4d96e2 0x57c3fa88070ffe 0x2dd63348b749c8f) (w 0x3612724c0110edd 0xab438a4e4b878a 0x4400d87529c9f 0x394620383fb1a0e))) (q (q (w 0x394e20383fb16c1 0x4400d80170ed5 0xbfc45183909cab 0x10ec21c8b7f0162) (w 0x2704094841d1816 0x1f02041c41d0106 0x13a40414129817e 0x395e1128d448107)) (q (w 0x6c724c0171c91 0x5cc2dc854c9cb3 0x5cc2dc85529cb7 0x1dfe13a877e9cbb) (w 0x19242cf8c4d0491 0x14c2626c54f0aa6 0x21ba72fc0110036 0x1ae2730c63f045e)))) (q (q (q (w 0x259e322822f12ce 0xb6c36e80f31731 0x1c52731c2ad1682 0x398e7318b771982) (w 0x2462732c2850d11 0x399e1558689059a 0x39a6372804108b1 0x53c05880df020e)) (q (w 0x135426d8391083a 0x107421c802916fe 0x10e41d58e669cd7 0x18bc11d4e67883a) (w 0x39ac1d38a889cdb 0x39ae491841d0872 0x2c40728e691b61 0xc6c28391083a))) (q (q (w 0x2fac55a8da49b63 0x2ddc21c837106b6 0x2ad620e84591b32 0xd6c4418e5106f5) (w 0x3ac178810700b2 0xdea734ca39064a 0x1adc728ce5100de 0x28e419282f10a6e)) (q (w 0x22e4734814b0f26 0xb9a35bc41d0872 0xab429c855b0e2e 0x2545a08d8d0c6e) (w 0x2d0443e8458812b 0xe4415780f11402 0x1d0c73145399b0a 0x3ac27b8e670e92)))))))))) (q (q (q (q (w 0xa4155862f10a2 0x107421c83870706 0x1d0e1e28a388707 0xd5c306487d883a) (w 0x7c46d289570b62 0x1b745f58b3b0eba 0xb341688255008e 0x116404a8ab5020e)) (q (w 0x30ec5af8d9901d6 0x39ac43e8539092a 0x107421c80290006 0x39ac1c18b771246) (w 0x234a04ac9230006 0x3944441832b1a4a 0x52c463879302ee 0x36c42488e690d6e))) (q (q (w 0x22e421c802905e2 0xf1419289231cd6 0x107404a88231472 0xccc6798d3886af) (w 0x14cc12488d304ea 0x231c0bb854f0c92 0xd5c1c382ff05e6 0x208c0588a3901d6)) (q (w 0x10e41788029012a 0x39ac20e89230156 0xa0438a43578006 0x2fc41f438384ee) (w 0xd5c21d80950d6f 0xa2c3cd4095883a 0x1d7605f883086af 0x14fc43ece6d0d09)))) (q (q (q (w 0x88c495837c8a7f 0x1074297863712af 0x36944ab8d44956b 0xa7455a8875064a) (w 0x10dc24588750f52 0x247432d841d089e 0x12f43cb448b864a 0x20c24a848b12af)) (q (w 0x25451c83c50a72 0x2ac60589c10006 0xbc421d80b10172 0x39ac20e843905fe) (w 0x122e0a587728107 0x12560bb829d1a21 0x35ca55ac8ad0f52 0x18242a785cd0c76))) (q (w 0x12f43d587b302ee 0x14e41d383ab156a 0x10ec01480ab09a6 0x25420e843905e2) (w 0x13a44ab8ab48a73 0x9d3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(3,7969898771126277111828),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(22,7674638256168252850309),(40,1035941177416278159),(42,9076798002144061571207),(53,972890232943943813),(57,8301940153461960220805),(60,1067447680156934276),(61,8449581680390435315910),(65,3671428135724769484079778981666901),(74,76166975692666954295468117),(75,10404368998033204142103),(77,8523317279),(79,4161241117),(82,1040457422299799716),(90,1823994134915096582),(111,1842020080779714564),(123,1753239),(124,1108016365720871110),(133,1062975420436652196),(137,6509953055),(138,1121518367436087431),(139,972894631594926228),(141,68725986730015),(142,9408879927867479834831),(146,1040433780048076967),(148,98961750999061),(149,9076870067985174880457),(163,85771571437601),(170,1315106069726666756),(171,32040223829836485148057604),(172,1148557009375518910),(173,222108194734179),(182,1315079681447600132),(183,572013783363952671),(191,810742502202318980),(192,7859218307238809895077),(196,1324114368627269638),(201,95668787273862),(202,126455515504774),(215,1806001728584532012),(219,38387564232378275183771710),(222,1819524075560099884),(224,32040297616812779986280454),(225,102266259734690),(232,1085498366040055973),(235,77380661434357071298150596),(236,6383316631413488566420),(244,8892362086054467592393),(247,3355828239),(249,136905774579798),(282,102266662445202),(290,12483715221),(299,1121523314164293729),(309,9187518998432538239112),(311,9076811516241478590614),(312,77379554490087314904318097),(313,1108009767241474203),(319,8389091357),(333,1139514621721690274),(335,1139514621251829917),(341,563017029469773901),(355,2080959),(356,1035950524204638342),(359,572019281995743291),(367,80273342496835),(371,224307217989731),(372,887298196832829572),(373,896305396087570564),(374,950348591616016516),(375,124804368744580),(378,4169432590550513066057),(386,25390246441303524251942918),(387,11953940561512800755716),(388,11953940565911115702276),(391,129757741613093),(398,954875284611965060),(399,1026932878649892996),(400,1026937276696404100),(401,1026937276964839556),(410,12027664488512367419431),(411,12027736546106405347334),(412,12027736550504854511622),(422,963883583378350214),(423,1035941177416278150),(424,1035945575462789254),(425,1035945575865442438),(427,92369446740029),(440,5838544903),(449,1819512527668027438),(450,9445818463005751771311),(452,8523368653936427344008),(456,15053020595190753755202),(458,923326993851793540),(460,932334193106534532),(462,1315079681447600149),(463,986377388634980484),(464,468429893160902701),(465,119860593524899),(501,62128917159968),(504,6510207008),(505,508967238012313617),(508,1248986028123200653213149531296884149048180744),(531,14757823148216879308818),(538,981902380739747986),(546,594282855571058041966338416809),(558,1076417492459208774),(565,999917878962077846),(568,1013428127551529110),(581,85771570913308),(586,76473007582216098384421012),(592,77380550699847784177729740),(613,138553499222172),(616,92365487071319),(628,344398325081421062191997158215113197150236),(631,122407650373614628820762655),(664,92368775725188),(666,15436906723),(668,12806758871363778262394021847331270726927113450151369756917788),(671,4612176966316739493941),(691,75264709141078651300274302),(695,130857387475110),(697,8412688192242479177875),(698,508967238012370989),(710,68727664943181),(715,8523409194030192042134),(716,11207688214),(717,554003234286264358),(718,17614238573116594006839822205619388460),(728,13429734148748914294828),(729,13429788193594314162220),(739,1080994217999302828),(740,1135039063399170220),(741,1135037413527748780),(751,13503521126143398363182),(752,13503584177088541343790),(753,13503584176538181550126),(764,1144046262788341966),(765,1080995317645164718),(766,1144046262788145326),(767,1144045712428351662),(796,68723033915428),(801,1153061708313116883),(814,57181517570055),(823,11073658933),(830,1144052860663316666),(835,2271773491464582780496249394085892),(837,5839044646),(851,1157563659545469103),(852,9482775003198496850098),(858,1153061708313116862),(859,1135006070466060309),(873,468430992672546863),(875,1751936540138848260),(876,12950091770787864870978),(877,1769950938648330244),(878,1787965337157812228),(879,68727664943205),(880,1751958533056086060),(881,1823994134176776196),(882,1842008532686258180),(883,7748447747163028619411),(884,21763099804354644795244548),(886,3252489),(887,2031669),(888,3837377671030823256069),(889,207993875794555023565875363844),(890,3318037),(892,3318043),(893,3350811),(895,3252517),(897,3350821),(899,3252519),(901,3350823),(902,1769972931565568044),(903,14352044320389790793794),(904,1783483730447679532),(905,14499618272979467206722),(906,1819512527466643500),(907,1842030525603495980),(910,4094124070),(912,3219773),(913,307041168527758110209454997532),(914,80273342496875),(915,247610980104290664207699984388),(916,3252549),(917,277331515718200808123054522372),(920,3252551),(921,3318087),(923,14942340130748496445506),(924,138554573168781),(925,14610298737421724516418),(926,3252585),(927,2990417),(928,53331481927712),(929,52232641462351),(930,1026900988382969956),(933,468426593351049284),(934,900800198816596040),(935,954843394345042004),(937,1134987379439861884),(938,1143994578694602878),(940,1080944183911415920),(942,1008905279020638229),(947,963850593599782998),(949,1035908187637710950),(950,1008886589873487968),(951,810728206269186100),(952,657604719426961424),(955,1031448572636463213),(958,9445881516149381390512),(959,8449626707039584813181),(966,2271810634803806764752605657825289),(976,12081062043),(984,563017031214817329),(989,7584096273),(993,4990042282019735149658621567631494),(994,80273342496798),(1002,3837377677628765970468),(1009,9076798003793396162710),(1011,5838905375),(1012,3837386693624919089225),(1017,69519728665474378209755270),(1019,2271899776763833106577235863183421),(1022,68727060545581),(1024,68726255427661),(1030,3837377668281373466660),(1038,11073396756),(1044,138548934582325),(1052,7583809553),(1058,2150098844208105591415719610859524),(1060,8892362091552025682056),(1062,1117012568181407864),(1064,5838880799),(1066,9445818464106740195533),(1067,129757741736132),(1068,1148541615004549255),(1070,9408979023552627589310),(1071,8892344072204908544136),(1073,17282012711237326575327518455906025508),(1074,8449559153044570308740),(1075,1116972980930379896),(1077,8486403092793753395252),(1079,9445881522749001416890),(1086,68723503702052),(1096,463918595878076423),(1105,123616465476733269268643844),(1113,1035951617675673628),(1120,1035896090862026780),(1126,55531042127949),(1132,8523726907),(1134,572025877991931983),(1136,1328620168083259436),(1138,63475284052849770200481939),(1145,4026794015),(1146,4026785821),(1147,553999385324347465),(1148,46732801212438),(1149,69827377741886),(1150,69827377741855),(1151,51682885672982),(1152,68726725189700),(1153,69825297276990),(1154,2555846082063747991168796903096350),(1155,46733271146546),(1156,5704745013),(1157,9408812373322977894598),(1158,468430990793293846),(1159,140204444491992),(1160,1148550411634237606),(1161,5838733332),(1162,572024230469492798),(1163,40134322077713),(1164,8254898198),(1165,69825297104918),(1166,756671264831758421),(1167,4161183766),(1168,47832916992031),(1169,5839167508),(1170,9408839395470833500310),(1171,1026889442101403678),(1172,8523849788),(1173,6936791021115222950025),(1174,1148544913740783817),(1175,69824827531295),(1176,7969952822025367224453),(1177,7969952822025367494789),(1178,4026966045),(1179,126456656355462),(1180,8744567407048492089396),(1181,495453140528439366),(1182,8006697641899207491636),(1183,140754200355032),(1184,1148557009912512728),(1185,67707815459380807133347936),(1186,807167736690847856388574085126),(1187,1139543212245663940),(1188,9076838540038265970854),(1189,8523368657784919367830),(1190,69827377872990),(1191,572017632124526614),(1192,47834460618772),(1193,69827377872958),(1194,1153061709319864508),(1195,139103320653852),(1196,8523825246),(1197,8523849822),(1198,8412724170455587283040),(1199,3557064724),(1200,138546787393569),(1201,262470492037476332793191841836),(1202,1148550411634647206),(1203,5172623588276476207135381280620706),(1204,1153054011731583152),(1205,7933005284632488460420),(1206,119989355976491107170304004),(1207,572019281996005438),(1208,8523404687681584226503),(1209,972890232944377992),(1210,69825498669118),(1211,1144038014705451036),(1212,46733808001044),(1213,9445818464105330745541),(1214,1031448573777313925),(1215,77379554463061318557016224),(1216,572008835561537558),(1217,8892344072204908527752),(1218,1121515618522431574),(1219,69827377405981),(1220,434205),(1221,4026966036),(1222,68727060865084),(1223,136903426220116),(1224,1108009767845642418),(1225,13503584177088541343783),(1226,8523235366),(1227,8523849781),(1228,62126433763345),(1229,29139205685253),(1230,1031448573777617060),(1231,9076816018191502762162),(1232,508960090515644448),(1233,8389607477),(1234,2271904730338006202848682145497134),(1235,8523595814),(1236,563012079385313297),(1237,69822209851423),(1238,69825498316831),(1239,4161183782),(1240,9445881522749001547998),(1241,262468981064678267941168398340),(1242,68727664844845),(1243,9298240002969432588484),(1244,76171182104325592368906373),(1245,4026966052),(1246,2150183033198643116711202311913476),(1247,572010484829143110),(1248,55531042127945),(1249,6510215185),(1250,13221142610),(1251,1139536614974398660),(1252,8523218976),(1253,1139536614974398628),(1254,8523259942),(1255,9335160511064274591891),(1256,468430989384081446),(1257,1148557009912316094),(1258,9408947487359716966578),(1259,1153058410315129033),(1260,486445941139333188),(1261,486445941139349572),(1262,15905824890),(1263,8523849836),(1264,9335160511064878760114),(1265,46734747541533),(1266,11208220722),(1267,11208220725),(1268,794718),(1269,1826913),(1270,6510329887),(1271,55531042054164),(1272,562996686692458525),(1273,1148555905367113890),(1274,8389042196),(1275,8389304373),(1276,1153054011731607725),(1277,62128917127200),(1278,77380144857956366622785709),(1279,11879637126),(1280,5838782495),(1281,1031448573240713380),(1282,3557081110),(1283,3557081119),(1284,140754200223957),(1285,68723637919776),(1286,5838979110),(1287,68723033899040),(1288,1031448570488660053),(1289,6308945990),(1290,69825498636358),(1291,1108016365720846423),(1292,1121515618522431560),(1293,68727664943149),(1294,47830903545864),(1295,11878760480),(1296,38388007008284184792236081),(1297,69825498636368),(1298,68723033915421),(1299,10133700616),(1300,1319612968828518444),(1301,810717760304455732),(1302,12684599418),(1303,98966516178965),(1304,14026547232),(1305,92367500583009),(1306,8855464086055177527368),(1307,1121515617717125204),(1308,5839142982),(1309,5839167558),(1310,125909249663140),(1311,8389042205),(1312,9076816018191838306482),(1313,8412616116498780954676),(1314,6510272532),(1315,68727664648261),(1316,10133700628),(1317,9999917124),(1318,2064491),(1319,5704687652),(1320,1080956276055810080),(1321,131954818482273),(1322,5704810549),(1323,8892091843135501639689),(1324,9408947487359112798355),(1325,68727664902197),(1326,55531042054197),(1327,1144037465621381325),(1328,68726725189652),(1329,8389492787),(1330,554002134774620228),(1331,900789752851865672),(1332,851279847053607069),(1333,11275083809),(1334,8389287996),(1335,68725181546556),(1336,7584096329),(1337,12819218605),(1338,1157562001888608368),(1339,40134322061317),(1340,8275485590897981956027835883208736),(1341,139654687866932),(1342,16912449559),(1343,1144051205892194356),(1344,972895731307806868),(1345,1144031964371361887),(1346,92367500353616),(1347,13221142548),(1348,794704),(1349,53332018634783),(1350,69827176570983),(1351,8855473082259450224692),(1352,12080021527),(1353,98962556485665),(1354,69826571927569),(1355,8523137055),(1356,846776246755033139),(1357,1139536614974136484),(1358,311327),(1359,6510329885),(1360,69827377897573),(1361,14966071328),(1362,69825297104947),(1363,2147549191),(1364,53332152672264),(1365,9445881522749001547966),(1366,5704687645),(1367,314470321470415540720478142508),(1368,136903560437846),(1369,47834460635158),(1371,8389001245),(1372,1121519463859748916),(1373,136904231526496),(1374,4058752127208035762198),(1375,5839167517),(1376,572024230469492830),(1377,1121523316177813670),(1378,901257829432703996034072281156),(1379,74357239914028594649227462),(1380,9076811514592278274246),(1381,9076770979995400183955),(1382,2292182188181463838263381710028846),(1383,1144046262788087982),(1384,4685981958109867147281),(1385,562996688169050163),(1386,69827377684511),(1387,8389492795),(1388,77380144799408473029337248),(1389,563017031214735420),(1390,68725986803765),(1391,896273507364388902),(1392,77077913371529712034717864),(1393,9445872513900143747260),(1394,572025877991768095),(1395,1108012517093875847),(1396,9445881518900173889726),(1397,9408879935013365555335),(1398,9445818464106471563440),(1399,1148548762367180966),(1400,9408852906269715513494),(1401,1040457422433755271),(1402,62126567981073),(1403,8523368653936024158343),(1404,9408852906269715611798),(1405,56630687998025),(1406,8523849757),(1407,72846082459336082153635976),(1408,544992186539229222),(1409,633902378211998707192077582498),(1410,1135033560404377661),(1411,1135017067729715261),(1412,9445881518899099295766),(1413,8855464075059792781364),(1414,9372026978707803414633),(1415,9371972920119112179817),(1416,1026930674324283422),(1417,1080989268317249641),(1418,9298240002412830990441),(1419,1080990362527146085),(1420,98966516506685),(1421,13422362687),(1422,8412616116501197168692),(1423,9298185943824139755625),(1424,8388861981),(1425,131400163344446),(1426,68726725001238),(1427,968391031363502228),(1428,563009334029361188),(1429,5704810525),(1430,382843355748802580),(1431,9445881522749001416894),(1432,218257487486980),(1433,123314603042287727034376258),(1434,53332421115935),(1435,9445881521099733065823),(1436,8523595807),(1437,262474420603605160077153058820),(1438,62129588469808),(1439,34088216174613),(1440,5838979091),(1441,507923),(1442,81919321194564),(1443,69825498669088),(1444,633902378470248625024578281678),(1445,46731391918099),(1446,5570543638),(1447,2147737620),(1448,4161183775),(1449,69826371133471),(1450,77380661434359820882550991),(1451,9408812373322977894601),(1452,981897982156251301),(1453,572019281996062790),(1454,8523227183),(1455,8389353532),(1456,1144034165945630846),(1457,69825297080351),(1458,76775201828339497806086180),(1459,4161159199),(1460,4612231016111485501508),(1461,4464607518428148342854),(1462,16912310332),(1463,563012082808430628),(1464,1024107),(1465,6912622639),(1466,68726054076475),(1467,1024059),(1468,9408965508355497582782),(1469,2150190453584585924434242635448324),(1470,69827176046639),(1471,696387),(1472,307042983687519092713074475052),(1473,468430992672694351),(1474,2271892346101135253292025345753104),(1475,1040453574143418569),(1476,9334867750697129189524),(1477,14227767319),(1478,1144053407868239900),(1479,9076798001594171465878),(1480,9408979023553701462238),(1481,58830852235300),(1482,9408979020803647135934),(1483,1139542110049312935),(1484,3288719382),(1485,8854932610720404930640),(1486,563007134804648013),(1487,3837386691975785865248),(1488,544992186538844167),(1489,468430992873758767),(1490,544994935452770340),(1491,32040260844939413081341956),(1492,3837386682078973206596),(1493,9408974517204422500559),(1494,9445881516150924902576),(1495,486445941273698372),(1496,8523702366),(1497,8523595835),(1498,9076870067985376272585),(1499,9408924972110828986569),(1500,12684083232),(1501,69827377455136),(1502,207993875794555024665588318212),(1503,108312969494662),(1504,68723436421151),(1505,468427692459982865),(1506,846776247694688277),(1507,1026940575633997924),(1508,98961885397015),(1509,631425591586668718407550746814),(1510,1040449725718405270),(1511,9408924974859943542960),(1512,1026937276494618756),(1513,972895727079120967),(1514,468429892288651341),(1515,572024229395554366),(1516,68722698223645),(1517,58830852235332),(1518,69826370846779),(1519,3355754527),(1520,623989487689483388551901184148),(1521,51682885287958),(1522,65894390187793823386845316),(1523,68725181653069),(1524,15053047628335000698926),(1526,69822209974304),(1527,981902380337037398),(1528,4026900497),(1529,436893149621911583),(1530,8389091360),(1531,9408947493957323702462),(1532,9076798001594171441302),(1533,6107603012),(1534,1148538315999994054),(1535,2147737608),(1536,8523368657784785150088),(1537,9150670547930928717944),(1538,68916741670855888258367620),(1539,1117003217701371920),(1540,88255422209552704338296836),(1541,6778691589),(1542,633901773896662832675353378978),(1543,9076798002144061571218),(1544,69825498185759),(1545,454892702778163205),(1546,564566552341255224669725327508),(1547,9408961006405741690977),(1548,122408425186410819356295234),(1549,119688342092277903713206338),(1550,1148554810352132309),(1551,1148557009912430780),(1552,631425893780959848112539213892),(1553,4612194982366664065072),(1554,8855446076609772716231),(1555,46731391918109),(1556,53331481591825),(1557,9076798001593969074199),(1558,4612194982366664106052),(1559,959366236432547868),(1560,959366236431695900),(1561,1080983771162443888),(1562,7859209291242790887558),(1563,69825498177558),(1564,968391031363379333),(1565,8389492827),(1566,68727060406304),(1567,68916741666347340694356100),(1568,1148554810150936802),(1569,14966513791),(1570,9076838540037124849798),(1571,972891882211819653),(1572,68916741666351189388239046),(1573,7969952822025031950483),(1574,8449491590802748637309),(1575,633902378359595187678180262094),(1576,1148557009912176828),(1577,572025879736934462),(1578,139654890217658),(1579,69823657410009289765077124),(1580,4624924243810295344893577338617988),(1581,981901280825409620),(1582,140204444623064),(1583,14362001431),(1584,1144046262788169902),(1585,8523825262),(1586,3837359659931050475552),(1587,1842000837849948164),(1588,16643981350),(1589,5704925213),(1590,8523317280),(1591,572025879736934494),(1592,34088014839830),(1593,16644366456),(1594,9076770979996205637767),(1595,68723637854240),(1596,364831706756415510),(1597,3837377677628094857224),(1598,468430992873742368),(1599,16643981375),(1600,4612154448320548937801),(1601,1144046262788145329),(1602,409631),(1603,9445818459157528420528),(1604,68727060865077),(1605,4169450606599229276177),(1606,6510272543),(1607,508963389319012425),(1608,572019281996029983),(1609,436896998315253782),(1610,51682885672991),(1611,1035937876733272169),(1612,53332153073695),(1613,1085493419445756077),(1614,1080956277666685001),(1615,1121527164602957921),(1616,129757876101284),(1617,129757876101316),(1618,9076770979996407218326),(1619,1121515618656649288),(1620,55531042054173),(1621,1121527164602982497),(1622,6308946002),(1623,572019281391935567),(1624,307042983687519092713074475045),(1625,9187518998432739565764),(1626,9187519004481194483847),(1627,7416482938118726230048),(1628,3837377684775725768740),(1629,9445818463006959935664),(1630,563012082741321764),(1631,53332421566496),(1632,8388976672),(1633,77380144799411771564171424),(1634,52232909922324),(1635,712771),(1636,5704802357),(1637,9224480049372071608498),(1638,74357129233564152391417990),(1639,9076770979996205965462),(1640,9187519004480523280552),(1641,53332018438166),(1642,136905372737751),(1643,29139205857302),(1644,53329870954518),(1645,6509740052),(1646,72241804197143180798927044),(1647,1148548762367180998),(1648,3221487647),(1649,8523259935),(1650,67076786634805),(1651,1139543212245663908),(1652,2080612372),(1653,1148550411634393254),(1654,1652879341253935148),(1655,314468809833471633322033012780),(1656,1153058410315129045),(1657,491551),(1658,69827377897575),(1659,9445881521099398504670),(1660,53881573187643),(1661,8707894651362471149736),(1662,1071983720075550921),(1663,9445881516150522241214),(1664,15089819494550180372486),(1665,959366236768223379),(1666,8523368657784919343254),(1667,1013429776953188487),(1668,8449581680390569533588),(1669,8523368657784315347080),(1670,7969952817077363474565),(1671,633902378359608698477062373582),(1673,1121518367436087446),(1674,47834460495904),(1675,247610980067397176060280905734),(1676,69827377766487),(1677,81917643235378),(1678,1080990362527146057),(1679,77380144857966262831538351),(1680,9224493560170953719986),(1681,8449581680389965119635),(1682,127008962543780),(1683,6308945982),(1684,8523317296),(1685,1071983719337238694),(1686,8523235350),(1687,8523259926),(1688,8523538485),(1689,1135039063399170237),(1690,9076798003793396162695),(1691,74356907868128918664896622),(1692,130684215305685465001102418374960080797700),(1693,9187519006129790722216),(1694,9408979020804116619421),(1695,9445881516149314232496),(1696,436900846270406673),(1697,131957436235919),(1698,47834259144711),(1699,55528894341140),(1700,8523538463),(1701,68723637747741),(1702,8389115933),(1703,5839167556),(1704,1031442526463664276),(1705,4021858626415561875526),(1706,1067469673342738564),(1707,572025879535558743),(1708,15944260919304),(1709,1076477972109123718),(1710,609136323133382041686701817990),(1711,1148554810352115913),(1712,8744729581171271827592),(1713,1031448573509214404),(1714,1148554810352263394),(1715,8523620439),(1716,29139474292756),(1717,116561655931045),(1718,9445872508951267483824),(1719,8486529173794392449040),(1720,9150490364358582894712),(1721,9408979023553500029150),(1722,6308946005),(1723,5839044627),(1724,56630687899667),(1725,5839167541),(1726,4058752127208975425609),(1727,5838635016),(1728,6644473876),(1729,51682885648403),(1730,2555846082366163931527589801771038),(1731,628911624662493794067850821662),(1732,463918595878494230),(1733,9408839397120100843670),(1734,5838782483),(1735,563017029335531597),(1736,53331682893841),(1737,139652338819167),(1738,8892344072204908544196),(1739,1148557009912447198),(1741,999917878961578119),(1742,8523409192380991725769),(1743,69826371051551),(1744,50033618206751),(1745,69826370846742),(1746,252563344724350999821138575364),(1747,4464566973385440542788),(1748,382851053470777349),(1749,46734747738117),(1750,46733271195701),(1751,2080555016),(1753,1139547611433148632),(1754,1139547611097399511),(1755,30830043577577798159613956),(1756,64685390401004481809137736),(1757,262463237744553761983627837444),(1758,1747451633954234372),(1759,152464114477142015958780081212700852887598),(1760,572017631654699070),(1761,4169459613798484222000),(1762,136905774579814),(1763,1008926177124515936),(1764,9445872508952139899081),(1765,262470492037476332790507159556),(1766,9445872508951535943856),(1767,7969916788280345002120),(1768,65289853518034010883276933),(1769,6510067760),(1770,10469253137),(1771,954848888547090453),(1772,4503229787095005882048728666259588),(1773,4686022496006420889679),(1774,5838725140),(1775,103915929854108),(1776,454896551270432813),(1777,9076838540038265684103),(1778,1040455773166313607),(1779,119687567288493311217205314),(1780,13503521126143398363185),(1781,17614096571487847391846150224063021060),(1782,5838979125),(1783,7181320242),(1784,9999654948),(1785,2150187984958800258232302042628102),(1786,572019281391763503),(1787,21104030036374498170841165133007650847),(1788,20771479616327491572077834781940203566),(1789,69827377856572),(1790,572018181947047958),(1791,454910297112125460),(1792,1842030525804879918),(1793,1148550411634647238),(1794,8892344070555641102472),(1795,9445881521099197178046),(1796,130857387212871),(1797,6308945958),(1798,14160666644),(1799,1787969188669874185),(1800,95668787273879),(1801,815249400095998013),(1802,11878776864),(1803,90713736257586),(1804,8523218975),(1805,2150170653798360943369593620054020),(1806,262474119626695511910847709250),(1807,69825297104934),(1808,1139536056761974812),(1809,47833453936662),(1810,5839044670),(1811,4161142815),(1812,382843355815911461),(1813,18777597050402363529304283675741339692),(1814,1139543212245418148),(1815,262470492037476332793527484460),(1816,1783483730783207455),(1817,17614360195764928003663795611616059396),(1818,9335083949869669785764),(1819,32038969451239472898433028),(1820,3837283095438514364421),(1821,2147647507),(1822,572024229798355023),(1823,15089936610131060293671),(1824,454910296508039221),(1825,1819482839713095684),(1826,55531444805705),(1827,734156016010969188),(1828,8043708269822869651508),(1829,2555846082366163931526489954598942),(1830,2150158270771006118243477641109550),(1831,1819512527802286124),(1833,9371959419221405409406),(1834,1035947774888738918),(1835,47834259169287),(1836,981897982156111924),(1837,1085493419445690537),(1838,1085493417432424617),(1839,981897982156013702),(1840,9445881522747390468275),(1842,8389492789),(1845,477434893191274581),(1846,67623992074276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715732,get4 s2715732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e435e81d71c41 0xc04a84d309d2 0x10ec05c80ab1cd6 0x13a620e843905e2) (w 0x125646484950f71 0xbc424a874309d1 0x10ec21c80ab0172 0x247404a841d0106)) (q (w 0x125619684588107 0x5c008801b0f89 0x14e6297854489d3 0x75a48ec8510fb9) (w 0x12f451741d78d7a 0x20c21d8e6b0eba 0x1ad2041c095083a 0x3cc24a40958b9a))) (q (q (w 0x1256112891c81e7 0x349248ec27b05ad 0x87c0e14ab582ee 0x4bc0814beb8436) (w 0xf441e986ae9a23 0x7f414d4d9986a6 0x10246e486970c52 0x17b43124db18b76)) (q (w 0xebc14a829b17d6 0x372633885bb0d2e 0x72728c0170edd 0x398e008801b002e) (w 0x3782733cba305b1 0x20c6ba4de18502 0x397e00b8e5e8107 0x39a6156820f05b5)))) (q (q (q (w 0x2d04735c1ed0311 0x3ec2894e6f9b1a 0x13746ba4e7189ba 0x39d649787c09ce7) (w 0x39de41d89390c41 0x1c143898dab0db5 0x15740f880470312 0x107422c8da304aa)) (q (w 0x37ae17d8dea9b57 0x38e273ccad50f7d 0xcdc2ef843d07d2 0x1b6c39987690602) (w 0x1c14384870b0e26 0xf1c2ae81f10312 0x3b43518e1f0cd6 0x115402282b112b2))) (q (q (w 0xc0604188ff083a 0x256605880bd0dc9 0x36aa71cc1c505b9 0x2d0466384ed09ce) (w 0x922041c0830562 0x3ac0414dab94d2 0x39ee2eb869e8107 0x20c22a82e30601)) (q (w 0x35243e04083883a 0x39f62eb860a8603 0x20a73fc1cb02a9 0x2e4c45f4e8196e2) (w 0x1eba5c9c16502ee 0x2ac05c8249053a 0x3a0c6ee87d29d07 0x18dc1118e8111be))))) (q (q (q (q (w 0x2e4c2c9841d0b2a 0x2e4e041881b106e 0x164c2ca841d19c9 0x15c2041cb930106) (w 0x2b3c2b64b939aba 0x357605c87b499cb 0x1ee2740c4df0fb1 0x2e43d44e838172)) (q (w 0x39c673888fe9d0b 0x1f0209ac1350f81 0x5cc54d4e87991a 0x3a262f4856c9537) (w 0x1004745c4ab1099 0x3a36362852b0976 0x3a3e09c80eb122d 0x140c27e84bb1099))) (q (q (w 0x3612746c1531d1a 0x31e428b47438e86 0x31e6075814f1472 0x1074748cd5d0875) (w 0x86c2f786249d27 0x270274ac29b0d2a 0x85416c4e97883a 0x3a6653286de85b3)) (q (w 0x3a6e2a683b50b91 0x307a74ecad50fa1 0x15b22e3cc510b8e 0x11c6d24e9f8b9a) (w 0x153401c8d549d43 0x18bc34f40398a9e 0x174c0c285609aab 0x37e62d38df88ba7)))) (q (q (q (w 0x3a8e25584bb0035 0x964752c92f0fb1 0x3a3c3ec4ea78106 0x22042468e8d0f22) (w 0x23bc45b844f086e 0x244a246c0831d26 0x1e440a582490156 0x86c110891114d2)) (q (w 0x1794576819b033e 0x244636282591006 0xa2444880bd1675 0x33cc09c82af169e) (w 0x123448888d10fb2 0x3ac74888ef116e 0x123620e808304b2 0x3a4424684bd11d9))) (q (q (w 0x20c12c88b7083a 0x1c040b68b28891b 0x13be05e85a109de 0x40a448c03f0dd1) (w 0x30ec3a149118272 0x33cc14484ee8e87 0x13be2d0841d0e86 0x31fc2d080eb1649)) (q (w 0x182a3a1c08304b2 0x3a4a1e1c60f0786 0x1d0c4768b25897a 0x22dc753848d11ce) (w 0x96404188c50006 0x23fc0418e80891b 0x123612c848d01d6 0x52c1058c07034d)))))) (q (q (q (q (q (w 0x23423a1c2d705aa 0x10e41788afb156a 0x2bee12c8083083a 0x60c1118e130e85) (w 0x31323a1c25504a2 0x1d0a59dc43905e2 0x4e43ec474382ee 0x3a06055843a989b)) (q (w 0x964075841d0e86 0x96457d888118fe 0x3a9447747438106 0x12363a1848c95f7) (w 0x36da3a1c1390f81 0x1640834e8d807e 0x13bc41d89831d1f 0x353c17887c109e2))) (q (q (w 0x121c20e88cd0e86 0xc0758e971056 0x20c246883d1062 0x20cc20e843b1a4e) (w 0x39d442044ef891a 0x121c330864f119b 0x20f43648e971056 0x20c4277883f0106)) (q (w 0x1f02277c48d1066 0x12342778e91855e 0x3a4e18e89b689df 0x41a752c48d1ce9) (w 0x1dec753c0630296 0x3ac41d84171d53 0x19042998d0e9d57 0x1b0c2078403136e)))) (q (q (q (w 0x3ac75586011d52 0x134c47f4d0f9082 0x362441a4ea981d6 0x3a8c7284eab8a66) (w 0x67c0bc86270bd6 0x12ac25d89b70a9e 0x19fc21c82f11a1e 0x210420e8ea90d86)) (q (w 0x343c25e883e9a1f 0x3ac20e8a2f1d56 0x3a9421d8083107a 0x13bc2468831083a) (w 0x121c48788cc89df 0x20f441884ef1056 0x12347438083091a 0x13be2008e94891b))) (q (q (w 0x23362f886551ae5 0x2bb2687c4bb1d15 0x154a576c5ed0436 0x339a728c5b7061a) (w 0x12642644e878a66 0x12ac7518e489d17 0x3a9603183689c93 0x3aae0e181251d11)) (q (w 0xa7c5f585ed1ced 0x180433f87e1052e 0x12a425c8e58852f 0x2d161788b449cef) (w 0x168417c8a6515b5 0x39f61078e7c95b7 0x1f6a756c05d0209 0xc9422a4eaf925e))))) (q (q (q (q (w 0xe041e583529d63 0x17342b74eb386fa 0x3ade2f8834c9d6b 0x153a757ceaf11e1) (w 0xf147504eb98c76 0x107422c88ff04a6 0x38be1538e2e9d43 0x2fc75dcddd0fb5)) (q (w 0x3afe0ea85c89d7b 0x94a760c4351a41 0x1b747184ec38306 0x3b160cd86269c63) (w 0x26624a2c9450a21 0x18c08049998296 0x3b2609c88f89d8f 0x372a765c7071bcd))) (q (q (w 0x36ea6e5c3330662 0xc9475a4ecd830e 0x2bd60a88af49d6b 0x3b3e25484b91099) (w 0x3702645c2151915 0xa9c7274dc18baa 0x3b4615b896e9c9f 0x25ba769c0230481)) (q (w 0x35b41914ed58562 0xddc0d181a519ce 0x35b6208885f188e 0x3b5e0758ec90fb9) (w 0x3b660ae8ce70ffd 0x19c435883d7165d 0x356e6ad8c44965f 0x55a76dc13b0205)))) (q (q (q (w 0xb846f54edd8396 0x344605c8d109bd7 0x239a76fc5e70add 0x153a770c8c50b0a) (w 0x15c2771c31502fa 0x340439a4ee580a6 0x251620e843b128a 0x340645a85831159)) (q (w 0x3a1a773c5f30ad9 0x5e46924ee982ee 0x33942b84eeb862a 0x4400b874c99cb) (w 0x15e440c4eed8036 0x293c73f89089ddf 0x257c29e89509cff 0x15f445e453d8106))) (q (q (w 0x9d448449519186 0x14f605f853c9de3 0x33da76fc33d1dbd 0x4947734ea99d52) (w 0x271a773c6550386 0x179c5b049c7861a 0x74c3104ef38bca 0x179c09545bd8b7a)) (q (w 0x3bd62f7861e8257 0x5fa77bc1430f51 0x60c75a4ef98016 0x152c6b5854c9df7) (w 0x16d43638ae30c82 0x48e0ef81229dfb 0x275a2fdc5fb1555 0x1b8c1c14eff8ca2))))))) (q (q (q (q (q (q (w 0x3c0e0058d5a9e03 0xa822fdcb2f0bf5 0x1a6c30642a184d2 0x3c1e10783829e0b) (w 0x10d2715c5d11c55 0x3672053c0a7094a 0x14146c544a588f6 0x2ed632c8bb49b17)) (q (w 0xbd25aac6bf16a9 0x58c76c42f58b0a 0x26ce17289b29b3b 0x1c9a6d0c4231b41) (w 0xb8c6d2472785c2 0x345e1718d169b4b 0x2bb26e4c6bd1b91 0xb844de4aed8d8a))) (q (q (w 0x26f61718df285c3 0x37e24b3c63f12cd 0x163c5664df38b1e 0x372e1718dca959b) (w 0x38aa6fcc0e31d91 0x6144e84e2b8b22 0x39be0028e6e93a3 0x13ba14bc6bd052d)) (q (w 0x1b2c6b644ef8d96 0x331e6638ea09adb 0x35f269cc2e31a71 0x10468b4d7d8af6) (w 0x27c614689f09a2f 0xa5a4b3c16112cd 0x1b2477f4297853a 0xa942698d269d43)))) (q (q (q (w 0x3b26338815919ee 0x32343df4ed98d76 0x3c266f5843c9dff 0x2102785cdf90f99) (w 0x37e43e34ed79dae 0x3c3e19f837a9e1b 0x244a788c17719cd 0x18c0844f138286)) (q (w 0x243c4124f158296 0x101c1fd80109e2f 0x3c6e1dc89549e33 0x1e6a78ec1430205) (w 0x1641bd4f1f8172 0x2e43cc4f21820e 0x3c960ff89649e47 0x13240fd84990d69))) (q (q (w 0x34f42da8db10c42 0x19c4571829b0bda 0x17c462044c98d7a 0x3bfc40a4db18a66) (w 0x248c25e8f1e9e4f 0x11c6d24f299e4e 0x2f40758a3904aa 0x24fa795cb41083a)) (q (w 0x193c4a04f2d8d8e 0x394649875c9e5f 0x28bc25e89230252 0x164434f41299246) (w 0x2e43d64c938b2a 0x3ca412c81289e63 0x84c10787169e67 0x3cde64687d89e6b))))) (q (q (q (q (w 0x3ce679988b71e66 0x2c9679c8f331649 0x39c2777ceef102d 0x161c40b4e7189ba) (w 0x32744074f33901e 0x3ce632d825e993b 0x107422b80451289 0xa6c2f6861e928b)) (q (w 0x1af42648ae30822 0x337a264c5b50ce2 0x3caa758c4d31d62 0x35d44918f3b89da) (w 0x161c4a284549e7b 0x232443688411b26 0x22ec041841d089e 0x2fac4fe8ee6928b))) (q (q (w 0x17947588cf693fb 0x10744a286710d7a 0x3692758cb250aaa 0x24c1ac8029077a) (w 0x126421d84390a12 0x134c22b8455008a 0x19044a286bd19ee 0x20c20e844f1d62)) (q (w 0x39da049cb250aaa 0xc946758183135e 0x2d5415284d308aa 0x19c40ac8cf70caa) (w 0x107404986cb1dae 0x23242bc88d48127 0x20cc2bc88348a13 0x25764ae88ae928b)))) (q (q (q (w 0x1f3a29ec53d1649 0x24c4a2853d0fce 0x39d2049cb250106 0x353a049c0931a62) (w 0x14cc2a5853d85e2 0x3c0273ac0930b6a 0x2dcc11d80b30186 0x2354112895f1cae)) (q (w 0x2ce001841d11c6 0x1af44aa82751375 0xbc471681650166 0x39d404985b51a9e) (w 0x395e3f387cc8167 0x18a2758ca2f1245 0x3b5e16e820b1462 0xa5c13a879d0292))) (q (q (w 0x210441886bd12aa 0x24c2da85370166 0x155c22a40939e52 0x1a8c15b87c08167) (w 0x20c20e89bf0aae 0x20d4049883109ba 0x24e6bd8b251cea 0x24e04984bd1d61)) (q (w 0xa5e26d83711b49 0x35d40758a39020e 0x107405880bd029e 0x232445d85870aaf) (w 0x248c2aa8b250106 0x19c435e8ea89ceb 0x15e43934e759cea 0x145c0208557074e)))))) (q (q (q (q (q (w 0x3ac51c8c79020e 0xa404180b1029e 0x1c9e20e843b0872 0x2c940418e7512ba) (w 0xac479d8d7498f3 0x39c44568e758b0e 0x31e404185551246 0x15e43d54e71964a)) (q (w 0x26fc2ac87d09e77 0x1374158892f1c3e 0x107463c8e7112ba 0x38b24dfcb250106) (w 0x24c20e8177138a 0x1fe24dfcf29137e 0x21e263cc7f50af2 0x22f2738c5870af2))) (q (q (w 0x3cfe73888770b02 0x58c40385e515dd 0x12f47414aef82be 0xbbc1758cde9d07) (w 0x140c42c801b0022 0x179467b8dc909fa 0x1b2c5778e830ce2 0x20c73a8e2090b3)) (q (w 0x155405c8b250a1a 0x26fc4918f2910b2 0x3cec46048598126 0x19fc25e8f131b93) (w 0x20c42c89bf0a1a 0x12f46e44e75964a 0x39d405c850d0cfe 0x26fc592808310b2)))) (q (q (q (w 0x6c00882ee90b3 0x2b8c2778dc9802e 0x339c25484b90c82 0x1b2c42c81771b3a) (w 0x3ca43008093137e 0x15542ab89228127 0x20c58984ef86aa 0x254242ccb250126)) (q (w 0x37743eb4951962e 0x1f3a4dfc0830b06 0x2c9404989bf1bba 0x2c3432a885c937f) (w 0xf1479582a50562 0x26fc6ba8a3909a6 0xd5420e88591a02 0x24c4a885551626))) (q (q (w 0x20d242ccb250106 0x1f5a4dfc83b0afa 0x14f455a4b178afa 0x3ca409488590a7b) (w 0x3a0e39388b49ceb 0x3a0c2be8557115d 0x94a2abc0831a3a 0x1ecc2ac829d1532)) (q (w 0x233c07580b91472 0x248c0558177083a 0x20c79488590252 0x3a0e59280931cea) (w 0x2f414e8a99198d 0x15f479880b101d6 0x2ac68e81771d06 0x3ca442c81291246))))) (q (q (q (q (w 0x2c940498e750106 0x21fc2be88788127 0x216624286608253 0x211254cc6c71041) (w 0x2c966a3824102d6 0x397a6a3c6c919e1 0x1d3a73ac4ad097e 0x3c00a87990986)) (q (w 0x1af445d4e838032 0x3c1c16d4f298d96 0xf146d24f0785ae 0x12a425c8c5a9e57) (w 0x12b425f884c9e77 0x7ee0fd81c29e83 0x130c25684bf1cc5 0x14cc0bc897c9e87))) (q (q (w 0x12d425e87a49e8b 0x9e414387149e8f 0x108c33584969e93 0xbd439d449789ce) (w 0xbd622b896d0846 0x368c2e68e091c49 0x25b6075859901d6 0x36da704c65b04b9)) (q (w 0x37bc3864f4b884a 0x6246db8705084a 0x8c1b881cb04c2 0x94c6bf898b03da) (w 0xc112895f1bda 0x3bec4a74f4d81d6 0x1dba77dca1517c6 0x19446a34f4f8192)))) (q (q (q (w 0x336c6ee87cc9a8f 0xafc7a54f5181d6 0xc6938be308ae 0x351c3e44f4b81d6) (w 0x37760498ddd0fb2 0x38e61408e390481 0x37767048ddd1ea1 0x382626e80eb1df5)) (q (w 0x262a77dc65110b1 0x11c22d4f538502 0x3d5e6a487cc9eab 0xe8c00b801b05d1) (w 0xb5a7acc31b062e 0xb9422a4f5b829e 0xe9c1b342e385c6 0x2f8c7aa8f4a9ebb))) (q (q (w 0x38244184f4b81d6 0x974049882d1a8e 0xa944904f559a62 0x3d7e09c87cc9243) (w 0x3d861128c850f99 0x1f727b1c2251909 0xa5c22c4f658276 0x32143ec429788ae)) (q (w 0x1f727b4c2251ecf 0x351c7aa88bb191a 0x26843d94f5584ba 0x1e5c26f813b0f46) (w 0x137c490815889bf 0x3bec26187a90f2e 0x2dc6a38f550d76 0x1f220acc25d1bba)))))))) (q (q (q (q (q (q (q (w 0x137e112809310a2 0x12fc72c415982b2 0x24c25a882c9243 0x32344184ddd82b2) (w 0x5643e08ddd1df7 0x248625689209bbb 0x139c7aac42308ad 0x360e2128d829ed7)) (q (w 0x21027b6c2150ef1 0xf3c00b43018602 0xa0c16b4f6f875a 0x2fa638b8be89ee3) (w 0x16d418888571a11 0x3dce05b891290af 0x31e27bac0eb19b1 0x3c422d4f779b3a))) (q (q (w 0x1e4403188809ef3 0xe8c215864c9ef7 0x29ca7bec16102c6 0x17ac6cb4a738362) (w 0x3e063208ae29eff 0x203c268832b1425 0x2062268c64f10b2 0x134641284d11db2)) (q (w 0x20c227ec4fd19ed 0x1c5276cc1431ee6 0x18cc1158863038a 0xabc6428da105a6) (w 0x213c0f18f490f9a 0xb4e1de81431162 0x189c45783cd19ed 0x9240b2819f174a)))) (q (q (q (w 0x30344aa822f0b3e 0xdc405a82d30536 0x213c08180ab020e 0x1fc407581430ce2) (w 0x12fc6e342d38bd6 0xe140e14863895a 0x190433a8a9b17d6 0x50448b43858b6a)) (q (w 0x4a668e8128922f 0x2524aac0b70f71 0x3ac7128abd054a 0x303604c80d4812b) (w 0x3ac66bc14319ad 0x130c3d488151572 0x3e0e1d182ec9573 0x207c407857f1031))) (q (q (w 0x233628188cc9f0b 0x3c442886351b11 0x254269845a90a3 0x3c44c0409581d6) (w 0x14bc5cf49818582 0x4fc0a487969f0f 0x6c1778e349f13 0x12b400b80111eb2)) (q (w 0x23dc5604e35897e 0x1efc26e898091ef 0x2b0619f837c9303 0xb7416b82131c9d) (w 0x2ec65d888e29f17 0x32b27c6c2810e19 0x17343114cad8846 0x1a740fa85de9f1f))))) (q (q (q (q (w 0x115c02289bc8bbf 0x114c790404588aa 0xf9c1c84f21864a 0x3e2c7348f489f23) (w 0xc9c17a4f938e6e 0x163c2c88b9a85eb 0x3e567a48f8a9737 0x1af457182751dad)) (q (w 0xc2276bc5b50ce2 0xc261b48365004a 0x3e4a1c4c3ff0711 0xcac04a4f9787d6) (w 0x2ec05786e49f33 0x14541ae845a9f37 0x379a7cec7411bce 0x3e7403285131852))) (q (q (w 0x2b436e86db0dd6 0x1bae08387d30042 0x1bac7cec4c30f2d 0x41c1b88c8d0006) (w 0x145a375c0eb19b6 0x53c3754f9f9666 0x1c2639987088dd7 0x157a399c31106f5)) (q (w 0x1522228c63108a2 0x22127d0c023004a 0x15e43e74fa38b12 0x3e9e2c487c69f4b) (w 0x3a542f583cd1361 0x36745718e350c76 0x19c430081771e22 0x156422d4e358d7a)))) (q (q (q (w 0x11143264e9597c6 0x19547738295045e 0x3e8c47542958ce2 0x3c467d387d6888b) (w 0x3e8e3d185890f65 0x22127d3c01105d9 0x20aa7d4c8d50b02 0x1b827d5c8350b02)) (q (w 0x55437e86d710b6 0x79c113822901d2 0x8f40818e390482 0xa0c05b82dd05ae) (w 0x89e769810882ab 0x55614180b702aa 0x12d4114c6eb1029 0x3b4e05a8f4890b7))) (q (q (w 0x3eb61c0804d06ed 0x157a5a6cb4d1b11 0x3b62229c62b08a6 0x130c43187a905a6) (w 0x1bac4568f291176 0xff4204801085a7 0x3dc60a18f709db3 0x12d43758f5705a5)) (q (w 0x1843784faf90b6 0x3ec601483668de3 0x1bac7d784b512b9 0x3c7405a8f949f5f) (w 0x3ac32e8fb38286 0x14bc2e984c30f52 0x22d437588b1109e 0x3ebc4a884b50dd6)))))) (q (q (q (q (q (w 0x3ebc25a88ac9f5f 0x50c0aa4faf8dd6 0x17ac2de82a082ab 0x2af412685648b7b) (w 0x2454229896e9f6b 0x130c3d444538b9e 0x14dc0aac1551f6f 0x3d5c45d4fb98dd6)) (q (w 0x3ef67d98fb69f77 0x3ac32e868b030a 0xcac37588b1109e 0x14b42e98fbc9f7f) (w 0x19747df8875133a 0x213c71a88b501d6 0x3ee441881771162 0x38d63758fbb0dd6))) (q (q (w 0x38b40bb81551061 0x160445a88750622 0x14dc3758e350afa 0x2af434d845a82ab) (w 0xe0234dc0eb1c4a 0x1841b34e358346 0x36143a386db05ee 0x108c2c883c909ee)) (q (w 0xc55e845b055e 0x3ac32e8b4d1472 0x55217bcd790656 0x55642d8faf096a) (w 0x1bac0aa84b5115d 0x108e47a87d082ab 0x55217ac2f508b5 0xdc47d9465d9bba)))) (q (q (q (w 0x3ac45a81071cd2 0x22c4427814305a6 0x1bac7ab86eb0452 0x25b2169c6eb1f6e) (w 0x3ca4764485b8562 0xb4c680885b1176 0x1efa169c1550dd6 0x12d41694b4d99e6)) (q (w 0x2d453b86e285a7 0x3b2612381a694ef 0x3ca63fa85870fd5 0x2ad42a682951f75) (w 0x2a6c32e8ee902ee 0x14cc37587f10452 0x55625a815505a6 0x23dc41242299042))) (q (q (w 0x205440c8a83103e 0x1b8438c4295889e 0x1aec14a42d3842e 0x205450a84d08cbb) (w 0x1142375c2290656 0x134c6cb8d890b9a 0xcac14a80eb08b6 0xa563758f850452)) (q (w 0x8a2228c1551532 0x206414a84510cba 0x382414ac4b5101e 0x134440a4451902a) (w 0x114611486c708a2 0x294a268ca71103d 0x8a61148ab908a2 0x41a228c2b11049))))) (q (q (q (q (w 0x351c14a465d81d6 0x8a60aa88210452 0xa562c282f91859 0x1bae280847b08d1) (w 0x23de46b83ef1735 0x11a2541c47d121d 0x20da54cc42908ea 0xbe45ed4ab994b6)) (q (w 0x36262f380f89a8f 0x2dae2c9859116d5 0xe4c20485ff03a1 0x4fc4794ee98362) (w 0x3ebe2cf8a5a9f0b 0x64a713c2af1c4d 0x3ee62b6856b00ae 0x2eba7ddc6bf1691))) (q (q (w 0x2cb27dec2f90af6 0x1f22596c0c10506 0x30ac1b44fbf91e6 0x58c3264c2b820e) (w 0x4e43ba4fc182c2 0x24c4174fc38296 0x5544084fc5905a 0x554049874e9f8f)) (q (w 0x3c00a87ef1f93 0xcec2344fcb8032 0x3f3e17c8bae9f9b 0x3f327e8c0931025) (w 0x205a7e6c4ff08f6 0x2f946ca4ca99952 0x6c0088c3305d2 0x20427e9c47b002e)))) (q (q (q (w 0x24c62d4fd19fa2 0x195c6b94fd597de 0xf2c00b834e9faf 0x9c627f82709fb3) (w 0x11aa375c6570dd5 0x2c07a4fdb81ea 0x13842ea86a29fbb 0x17c41a38cde9fbf)) (q (w 0x253475a84549fc3 0x41c010810288ab 0x61c199868a9d6b 0x5a60b485428d17) (w 0x3f8e6608b770e21 0x217632b850110b9 0x40c084803d174d 0xcc0d34ba79816))) (q (q (w 0x3e27f2c1790a9e 0x15c4b240f98ca2 0x944d94fe79c06 0x42421f843b007a) (w 0x1042b14fe98206 0x158e5d08107007e 0x3fae106820f1709 0x41c115803f1b75)) (q (w 0x31c412882551d6a 0x192c2344dbb9686 0x21743aa4fed8c7e 0x18a27f7c2a50562) (w 0x1f22367cbcf0d9e 0x2cdc22d4bcf827e 0x3ebc2a94abd957a 0x90411e81650c5e))))))) (q (q (q (q (q (q (w 0x5544444b37850a 0x4ec5a74faf8126 0x57c0b185709fe3 0x1fbc32c83411fe7) (w 0x141c2828e589feb 0x20bc0aa8fc49fef 0x3fee366893e9ff3 0x2b647fec4ab0745)) (q (w 0x1aec2fd4fff8976 0x6429845fb8c9e 0x3f02800c015001e 0x12ec7fe50038852) (w 0x57c00a8b929ffb 0x2c644944b9382c6 0x401e3389002a00b 0x3f5a36cc6d909e9))) (q (q (w 0xac46d14fd78a02 0x3df633b8f7ca013 0x1532805c2b70f79 0x2ea2806c16302ba) (w 0x195c8034ba99706 0x141428383a2a00f 0x19c435e8ae2a01f 0x5742da8550a023)) (q (w 0xcbc2b2455182c6 0x5744ce4565830e 0xb04629501382c6 0x405e536843aa02b) (w 0x28f60b1815d1479 0x42280cc54d0b92 0x14c2707c1031c1e 0x3c00c901b84b2)))) (q (q (q (w 0x407e3f0901d802a 0x58c0ae81b32031 0x1f846178248a033 0xe6c1cb8f7c985f) (w 0xbcc2d389009efb 0x134c4f687c49203 0x3f6c00a800f0032 0x29c43f584770676)) (q (w 0x640078fc90ece 0x12b41d14fdb802a 0x3c43384bf1fb6 0x1f827edc0150032) (w 0x2ac05f8f231712 0x1ef25c4c15d02c2 0xcd42af50218276 0x38c3e243358ac2))) (q (q (w 0x40845c481032047 0x1fb400a8019001e 0x26344024fdb9fb6 0x53c73450219fb6) (w 0x1f847099020a04b 0x384e055815d02c2 0x384c59482390d11 0x3f6c40285830b42)) (q (w 0x5400c800f10ce 0x384c80c87f49c27 0x1faa709cfdb0c02 0x154a810ca712026) (w 0x167c0ae843f05e2 0x1fd481087ed14c2 0x40867ed88051c26 0x3e8464580dd0dd1))))) (q (q (q (q (w 0x53c0818109007a 0x40842c185a10fca 0x219c7ed88051c26 0x29c400a8019001e) (w 0x3fd2709d01d1917 0x1bc3b84fa19bba 0x641058215034e 0x57c0ae8015001e)) (q (w 0x1fac3ef82dd1fb7 0x407a810c14f14e2 0x322c4029021050a 0xac42fd8806a03f) (w 0x1f7a2fdc1b9054a 0x374c53887eb1fb6 0x1fac7098fa09fb7 0x17ec7ed4e1394e2))) (q (q (w 0x407c70986011916 0x322e6fc87bc8bf7 0x2b3a709c50104dd 0x18042b68571121e) (w 0x19440dc816302be 0x3e862fd87f108fa 0x9643b787e70f79 0x647d087ef2002)) (q (w 0x1daa7d0c015001e 0x3c00c8fa119ea 0x32143de4fa1802a 0x27dc678874e9fb7) (w 0x3e8440386c30c9e 0x5400785fb0fe2 0x201480e876f0032 0x3e8600a800f0032)))) (q (q (q (w 0x9d4142828b185d 0x30be0ae801502c2 0x17ec3f884b51f41 0x3e8464587ec9f43) (w 0x6400780150ede 0x5400780192036 0x92425a80d69917 0x57400781610032)) (q (w 0x9d47f782d681af 0x1d9c2fd87f101ae 0x50c64588671f92 0x3c00c8015003a) (w 0x6cc0df82a281af 0x3c4c00e42a381ae 0x5740b082490156 0x5400c800f0546))) (q (q (w 0x5740b08bc49917 0x2be415888069f43 0x10a40818d4b01b2 0x20142fd87f108ea) (w 0xa8c7d0814301ae 0x5400e8c8b0ece 0x1fb2645c00f0032 0xa2c7d08c8b202e)) (q (w 0x7406b88050546 0x35e00a8019001e 0x4062151ccf30f79 0x298a645c67f0c02) (w 0x643a28fdb0b42 0x1f127d0c015001e 0x322c7d04fdb8272 0x1fc425e88049917)))))) (q (q (q (q (q (w 0x35e06b8c8b0bf6 0x34a2645c6591291 0x288633282b11442 0x641528fdb05ad) (w 0x1ef2694c015001e 0x129c1d14fa19a92 0x2fc7a64fef8966 0x201425e8798a003)) (q (w 0x1dbc15182850506 0x5400c800f01ae 0x333206bc5fb0fe2 0x3cba151c5010cae) (w 0x1c946dd45fb88fe 0xb6c109902305be 0x1aec50447999fb6 0x1e6415787c4999b))) (q (q (w 0x2c405e86e28f33 0x15ac10185fc9fb7 0x11e422650198ae2 0x40761428998a037) (w 0x5b437e85d30dc1 0x31122e9c02b0742 0x13fc02a501f8ca2 0x408e27d8054a043)) (q (w 0x19dc33c89fd19bd 0x1b1467b85e50c82 0x337e316845893fb 0x358e1bb8d63136d) (w 0x399a813c0af0db5 0x1bca369c52f0da6 0x399e0018b411bda 0x30ce61980110f31)))) (q (q (q (w 0x40a62038d070036 0x360a815c33d1891 0x10e2765ce6f1d96 0x29dc7ca47d58faa) (w 0x29fc477502d81ba 0x36261a38d8894ff 0x219253fca7f1049 0x16dc2a5502f8622)) (q (w 0x40be8178d08a063 0x116a31cc2250c71 0x10a480d503389b6 0x130c31c88f0a037) (w 0x5946b4503582ca 0x29fc81a87b9016e 0xf447ac4a7f9132 0x10a462b846f0932))) (q (q (w 0xf5c2344d698cb2 0x11aa81ac6590ad6 0x210281bc3d307ae 0x1f7441281771ec6) (w 0x3b967728c44a073 0x40ee26084af0021 0x2b1e32c8347158d 0x40f646a85090a71)) (q (w 0x40f281fc03b1809 0x41064648499170e 0x410e46481652079 0xf5c1bf81990add) (w 0x2d648218b87079a 0x40fc185904117ca 0xbc42148165100e 0x18cc64241998076))))) (q (q (q (q (w 0x2c3c17887dd0a8a 0x23240b2819908ee 0x2d6681e88c88333 0x2ac40e82471081) (w 0x29fc44c8199048f 0x2d820ccc8252072 0xff4204881d8932 0x11dc1a08b8706ee)) (q (w 0x40f65878b0d0a12 0x66421482470899 0xe846dd42479132 0x38c67982af0c66) (w 0x40fe43688e3190a 0x41060e781c905b9 0x22ec0a7903f0fb9 0x40f4464824708ea))) (q (q (w 0x226453f90390332 0x91e02e8aa68333 0x90605b828d0481 0xdea553c42d1895) (w 0x1a22033c34500ce 0x2d92147c28f0b52 0x1a0c420862b02ee 0x21024ddc1651376)) (q (w 0x2ca473288c902ee 0x1bcc6bf4b6582ca 0x2d0412a804706b6 0x39ba625c0eb1c4a) (w 0x91c37187051af2 0xab41668e4f0e1a 0x39aa17ec2fd1896 0x94c07982ad11c2)))) (q (q (q (w 0x1554319863104a2 0x23244718b590a8a 0xbf614582fc91c3 0x199c48c83271c5d) (w 0xbf4536868508b2 0x23242d685ab11c2 0x21b4471823702ee 0x2d945bb80eb02ca)) (q (w 0x22ac0aa88f1104a 0x2c3c53f88990332 0x18e44208177110a 0x22ac44c815511e2) (w 0x20940b28a7f0332 0x238629d868885fb 0x151e341862b0a8d 0x35fc0a18e6f0189))) (q (q (w 0x39ac0008371020e 0x393c38686f50e0a 0x94415682a704a6 0x23842a340c581d6) (w 0x18e406282890b5a 0x298c47845478af2 0x664455889902aa 0x3d9451846f594fe)) (q (w 0x67c70288bb0d9e 0xa2c3dc80d11256 0x167c42088f104ea 0x116419286f50d0a) (w 0x151c111862f0c6a 0x196c4718b0d0a12 0x21040bb88c901d6 0x22640aa88f10c72))))))))) (q (q (q (q (q (q (q (q (w 0x59453f81991156 0xc12284c2fd104a 0x8b437a85450b56 0x21040bb88c90c66) (w 0xdc466d82fd06aa 0x18e44128f65020e 0x23c428480eb02ca 0x664455889902aa)) (q (w 0x3e1c4b1430594fe 0x2ca42d685ab018a 0xc1412882a7055a 0x21b44718f65197e) (w 0x21040bb88c901d6 0x22640aa88f10c72 0x59453f81991156 0x188a182c509104a))) (q (q (w 0xbc44c18cdd0342 0x314208855516b2 0x167c2d085ad11d6 0x21040bb88c911c6) (w 0x22ac0aa88f10c72 0x20940b28a7f0332 0x226418288bb0902 0xa24062454785fa)) (q (w 0x238c2a389bb174a 0x18e442081771192 0x22ac44c815511e2 0x20940b28a7f0332) (w 0x365447540c58a12 0x11642d082f1064a 0x18cc31a86f50a8a 0xc1445d8481018a)))) (q (q (q (w 0x5dc46482fd0a12 0x3ac41286391082 0x22640aa88f102ca 0x31653f81991156) (w 0x66612e86c91411 0x365217ec4fb0fc5 0x18641c043058682 0x151e23f8db48a13)) (q (w 0x14cc6e2856701f1 0x1b3e3628bac8acf 0x133237acbe70a2d 0x42470c3930736) (w 0x40aa48ccbe50676 0x15ac80c8393079e 0x26fc5c3882a9377 0x396253fc6010b12))) (q (q (w 0x2c3624c83cd075e 0x3962594c4a71cb1 0x26da207c40f0806 0x2d6631d84b30622) (w 0xb5a040c2090101 0x15fc55e4b659632 0x20d4327882b10d6 0x193c6ee885901d6)) (q (w 0x15fe41f86bb0ce2 0x35f255ecccd107d 0x5145518d970b9a 0x377441a84c30f3a) (w 0x196c241893d1062 0x20fc55e882f086e 0x24f641f8f2f1066 0x15fc41d85bd15c5))))) (q (q (q (q (w 0x193c2618921165e 0x20bc41f86bb0ce2 0x1f022bfc93d157a 0x4644168a2f1fe2) (w 0x17dc6cb45bd8afe 0xa7c2588e590a0e 0x307c2de879d098a 0x20fc2bf8fc50fc2)) (q (w 0x1f0409f89fa8b7b 0x17ec41585371272 0x17de41f857f1f8a 0x16f2490c2070385) (w 0x2a0c41845bd8bee 0x20fc2bf8fc50b7a 0x15fc5418fc48b7b 0xa7c61045f7907e))) (q (q (w 0x3fdc5dc8c509273 0x53c15281bb10de 0x15fc7e285f71062 0x24f641f86bb0c9e) (w 0x161449c8b2b0f39 0x20ac41987e11076 0x17ec2de882d1486 0x16f62bf883f1f8a)) (q (w 0x12c47fb8f7f1cb1 0x2d3c3e045fb898a 0x24f42de85fb145e 0x15fc7e2814f105a) (w 0x16f62fb8831107e 0x20c43e080e319a5 0x20fc7e285bd10ba 0xa7c3ce857f105a)))) (q (q (q (w 0x1f844e98ff718a2 0x20fc2bf8fc50b7a 0x17dc2628dde8bef 0x16f44e98ff718a2) (w 0x15fe41f857f1f8a 0x41c75a8af50dd1 0x16f641380e31686 0x30da2fbc6c90cc1)) (q (w 0x24e63e085fb81c6 0x24e4420493d9062 0x2c06a457f8afe 0x10042068e589487) (w 0x20fc25a8fc4957b 0x19825d6c57f1062 0x2eb45f2c65308fa 0x20fc2bf88310d92))) (q (q (w 0x2eb632986608aff 0x308656c84bb1c91 0x30de031814b17fd 0x18a431381dd1241) (w 0x12cc594492184d2 0x2b6623a8ad91653 0x1b62625c32f06cd 0x4f43e04cd3824e)) (q (w 0x16842bb8bae827b 0x193c5748c9e9afb 0x365623f8c5c95d3 0x15ac2b6805713fd) (w 0x321e2048c869b8b 0x3962054c2330151 0x2b1c18284a50616 0x7a45944ddf8852)))))) (q (q (q (q (q (w 0x377e23a8ddf128a 0x2ca2717c4b31cb1 0x11d46ef8fab158e 0x128c3264b298852) (w 0x128e04c809d08da 0x35a46efc0a10c99 0x10a4251844d093a 0x362224ec5330cb2)) (q (w 0x16dc65144a38cb2 0x128c72c8f591ad3 0x37947a2876f093a 0x162429988091076) (w 0x36263f0882b1f56 0x2e1c1a08b0d06ed 0x12bc6c8879c9c93 0x1054204877b1cb2))) (q (q (w 0x4227b2c1e907ba 0x164037877b029a 0x35440558f650702 0x39244df88090622) (w 0x41a6c4cd890622 0x164037877b029a 0x10a44a580d91802 0x1dec6a087c09c93)) (q (w 0x134c72483dd082a 0x2c2c4a28809170e 0x1f024a2cd89163a 0xd8c28a4d4197fe) (w 0x251423b882b1a82 0xd8e3e084e50276 0x210252cca591dcd 0x1dbc72d8a5906c6)))) (q (q (q (w 0x202441d8de51e8a 0x2c742c486590a66 0x251423b882b1f56 0x38ba1b1c4290fc2) (w 0x26fc53f8ac709f6 0x20c423a8b291076 0x40d21b1c42906c6 0x3fdc49244fb868e)) (q (w 0x2ff469a834e8edf 0x251647e87c0869f 0x1b72040c3d90101 0x26fa52cc06100ba) (w 0x20ea53fcfab0822 0x105c594c82b0b12 0x4f428b4d418826 0xffc09ec8310ef6))) (q (q (w 0x3b1a6c4c3dd07f6 0x28bc3bd80d90262 0x100c235882d0f3a 0x20ac29184b5097a) (w 0x3fe41e58d89161a 0xf7409f85168263 0x4c63e081311062 0x1e741ee81350a2d)) (q (w 0x20c41d78e590962 0x1dea098c1311cee 0x20c209ac4151b22 0x36264188a931462) (w 0x36467018fe70699 0x38be20c8fab163a 0x5040318bc90201 0x2af4255879d145e))))) (q (q (q (q (w 0x1dec41585891076 0x20b44178d891a82 0x12ac55f879c8203 0x20bc08083fb1cb2) (w 0x4066c4882d075e 0x2f261fd84a51cb1 0x1f8c3ce80d9122d 0x162441d8abd1842)) (q (w 0x40432c8bc91056 0x149c53f8d410ef6 0x2c346c485250a46 0xfec5944101875e) (w 0xebc2538e59157a 0x28ac42049178202 0xebc72c83cb1c06 0x245c4188131107e))) (q (q (w 0x3eac41585891076 0x288c4204a2b963a 0xf74515839b1c5e 0x20bc48b8831075e) (w 0x26da1b1c10106c6 0x288e58583110a66 0x1e741b183af026a 0x20c409883dd095e)) (q (w 0x26fa515c101122e 0x12bc3ce8a2b026a 0x40448b883107ba 0x288c4df413586c6) (w 0xd8c09a8e5907fa 0x40609883af0202 0x4d64188c990f81 0xebc1ee8e5907f6)))) (q (q (q (w 0xd8e5868b87105e 0x20bc1b184a70269 0xd8e58683dd170e 0x20c448bca930a2d) (w 0x20c4178bc91447 0xebc1ee8363105a 0x1c1473543638202 0x11aa515c25304a2)) (q (w 0x28744174a7f944e 0x1dec031813714fe 0x20ac58683cb0806 0x362429187c106c6) (w 0x196452487e2826f 0x28bc041812f105e 0x129c255882d0f3a 0x362429181371cb2))) (q (q (w 0x4041d78b0d0f82 0xd8e58c88f4826f 0x422201c3dd122d 0x169c715855f1a2e) (w 0x18c421086810dbe 0x50421d843f0c5a 0x1e74517827f051e 0x124425384ab105a)) (q (w 0xfec2098e590ef6 0x209c41d84031062 0x404098883f075e 0x4f20a0c137106a) (w 0xf740a084150822 0x506179843e827b 0x108419783291bd5 0x18c21d843f06d2))))))) (q (q (q (q (q (q (w 0x1dec248882d145e 0x105c55e8ad91842 0x20c429285230a4e 0x4041ee88370806) (w 0x4f44158137106a 0x157c5178d808a4f 0x401442045a7864a 0xa3c71585a717fa)) (q (w 0x20b43ce890104fe 0x209c24884a70956 0x20ac293883b0202 0x20fc09b8835027a) (w 0x190c485427f8262 0x210454783f2851f 0x3f641e7877b051e 0x149413f8e59081e))) (q (q (w 0x20ec08083af161a 0x4dc09e882b0a4e 0x242c67a884084ff 0x30941cd84c70852) (w 0x20ec1d7827f0832 0x4dc41a813d0a4e 0x288a098c131107e 0x4c61ee81310a46)) (q (w 0x1dec415886b1d49 0x129c72c840f07f6 0x20c41683af07ba 0x4dc0808131105e) (w 0x4c441783dd026a 0x2b4449f88348203 0x20ec3bd882b042a 0x396455e840f07f6)))) (q (q (q (w 0x20f42918525075e 0x3ac441641318202 0x4c609884a70956 0x20f40988bad105d) (w 0x4c629185250202 0x4d61e783cb051d 0x148c098890f1081 0x100c080883d1062)) (q (w 0x11e421484688203 0x191c4db41318ca6 0x4f66848311026f 0x2a74083803f0b79) (w 0x14bc5b4427f855e 0x6de2e781b687e7 0xb82201c4e1174d 0x24641bb42e18052))) (q (q (w 0x103e23b84bf0622 0x3212292c7a10c99 0x80c2b8452784c6 0x17f432c83410a66) (w 0x15fc12e45a78bf2 0x14047dd45bd8cfe 0x190e1c98a5e8bf3 0x1f0236fc6571721)) (q (w 0x1b7a3cec4d31672 0x10e236fc5eb0a0e 0x177c35047a185e6 0x1a741e383648bbf) (w 0xb7241ec4e107be 0xf7c2884917829e 0x3412511c4e1143b 0x53c6364a5f8696))))) (q (q (q (q (w 0x1a419f873294ff 0x134c4a288409527 0x20fc237846b0cae 0x10a423b83430b7a) (w 0x20c47028a8e928b 0x2104160893912a6 0x16f441f86570cb2 0x25143e080490686)) (q (w 0x16f43ce80548b7b 0x1e76214882b08ee 0x3fdc185810106f1 0x16f402a879d1082) (w 0x11dc1a189450092 0x258a080c4291056 0x134c4ad45bd89b2 0x24e63328c628f3b))) (q (q (w 0xbaa4a2c0cf1e9d 0x4c408a8d130132 0x2af60e58548951f 0xe4475a82470dc9) (w 0x290e0098a4295a3 0x29fc56cc1c705b5 0x2c2e0a782b11b76 0x41a586c677189d)) (q (w 0x71c6dd4b1d94b2 0x2eb61ef8bf29723 0xc7254dc5331535 0x37fa01ac035076e) (w 0x276617c85a113b2 0x68c2b8836f1a49 0xdbe3288533033a 0x15b40d386111d7d)))) (q (q (q (w 0x2fce05d90269793 0x189c357867917d5 0x9a40e981fa97d7 0x2bc421880f483a7) (w 0x7ee32b850108d2 0x266c05d802312bd 0x30960c18e9e9843 0x38c2627c0b70f4d)) (q (w 0x211a06dc0db01c2 0x2642682c86902aa 0x10cc4cf49918866 0x15340ee8248933f) (w 0x3a1c3ff4d1782f6 0xba26a0c15d01ae 0x1d626c4c54f12fa 0x36240be87598f32))) (q (q (w 0x38be06b87fe9b13 0x1d624f0c42f13c1 0x8ea718c0c7019a 0x3d642a54e499052) (w 0x327664e88209cb3 0x39de44a8093114d 0x10ac22684af1485 0x2b3c0dd867c9d3f)) (q (w 0x3ac617c89da9d4b 0x3afe17582e906f9 0x1a240f383a912c5 0x33045bb82dd05ae) (w 0xcdc3848e6a9d8f 0x39ae6a487c88e13 0x3a1a6acc0b71ab1 0x35ae2da8ca31ad6)))))) (q (q (q (q (q (w 0x1ffa3fccaef0ff1 0x3fba577c0d715de 0x3a1e23b842916ae 0x1fc47a7cc2f1eb5) (w 0x3a1e80388051d0e 0x20147b2cc2f1a51 0xa9474387ef1f92 0x3a1e00a800f0032)) (q (w 0x3ff42f5833b051d 0x1ffc362850108f6 0x2d142a74f7f81ae 0x20c20e8c790492) (w 0x2d160b1815d02c2 0x1bd41e08bc51fd1 0x1fc40a785130a2e 0x745a287671efe))) (q (q (w 0x9d4142828b0fc2 0x5400781610032 0x1a6457787fb02ba 0x2d1674387ed1a52) (w 0x36725e2c0d71eed 0x38347e04d2981ae 0x2e243b386571b3b 0x2d1440280930ce2)) (q (w 0x3c00c8e870fda 0x2e246ce4b45802a 0x1d9c32b90070fda 0x3c00c86711f92) (w 0x16047234d9d802a 0x1fe2706c0d70b0e 0x1fe606b87ff0d32 0x264e58089931275)))) (q (q (q (w 0x264c1978959087d 0x2ea41c887130ec6 0xbe45ce8e450a5e 0x92413a8a6e865f) (w 0x10fc05580bf0fc2 0x3a1e0ae8b9d82c2 0x2fc3f0877f0491 0x58c0ae81610156)) (q (w 0x1ddc530416185e2 0xbc40b0816302ba 0x38343fc832f0fea 0x1a643f287fb01ae) (w 0x1fac6ce88051d0e 0x1b147ff801c82c3 0x1fc4096814308ea 0x1fb46178f4f05ae))) (q (q (w 0x3c00c82a502c2 0x201406b87ff002a 0x3d943f641619b3a 0x38340b087ef0106) (w 0x2d143f58d9d100a 0x11c73341618d32 0x389448982551d6a 0x156412a416381d6)) (q (w 0x384a197c0eb1c4a 0x10846ff47778cae 0x1bf438086d71fb6 0x1ae23bfc05d00c2) (w 0x1176331862b08ba 0x1f966f48b5d19d9 0xa2416a81c90d05 0x277c1d48d528d07))))) (q (q (q (q (w 0x23ec0fa894c8feb 0x35e06b8e4683eb 0x3cea2a8c5511c5d 0x12d443147f9896a) (w 0x159e2aa85668ff7 0x25123ffc6c1127d 0x19442b5486381a2 0x29862179022928b)) (q (w 0xc1203dc48500f5 0x141c09a430588f6 0xe166948384826b 0x24825a2c58718f5) (w 0x141c147492183a6 0x1c260238708851f 0x3f4a5f4c59117d1 0xc9c8194c7b8746))) (q (q (w 0x1f5617c87d499db 0x3faa638c2ad18e1 0x3f8a6a9cdbf0356 0x19444dd4dbf96e2) (w 0xa8e15183509377 0x158a171c2e305e9 0x5247cb42f58af2 0x384e5b88ec68ac7)) (q (w 0x391e441858111a5 0x2bae5758eeb1d7d 0x231a733cfa50fa1 0x234a743c8d30af2) (w 0x2c5c3e84ec78afa 0x21f42cf830e962f 0xc3e14282f11cca 0x331a43ecec711d1)))) (q (q (q (w 0x2f40588d170446 0x248c2e480eb0156 0x5dc55a854d061a 0x14cc474857d06aa) (w 0x20c0498b1510fa 0x2c5435b8eba962b 0x3ce44fb8b158126 0x104c4e2837a9d77)) (q (w 0x160c3c78ec780de 0x1e3c76387868f1f 0x369402081070296 0xf1449180bd0162) (w 0x3ac55988ff064a 0x107404189510aaa 0x1a123c3cf3906aa 0x18bc12a8107059a))) (q (q (w 0x369466380470082 0xf1449180bd0162 0xd54559855511fe 0x2cea3c7cf39162a) (w 0x10ec0bb841d0156 0x1074041878f137e 0x1e1c75d8f39162a 0x2bb4534478781d6)) (q (w 0x1c4a3c7c7b711e2 0x400442044ed89da 0xaac27384ec937f 0x20fc41b86651aea) (w 0x284a276c0030126 0x380c4fe832509a6 0x14f42aa8aef137e 0x400427649bf8f0e)))))))) (q (q (q (q (q (q (q (w 0x1e1c300858b0eae 0x15541aa80830a6e 0xb82276c9bf0a7a 0xb8621c843b16e2) (w 0x35a229ec58f1571 0x2ec40224757861a 0x30ec3fb8bfa808b 0x1fde20e838716be)) (q (w 0x5c00882eb1c05 0x20924dfcb610036 0x14cc3c389bf125a 0x2ae642d8aef09da) (w 0x188c2b681f91f71 0x1e1c3ab8ab8962b 0x1b1433b84fc9573 0x4e41448dba89fb))) (q (q (w 0x2ec667982af1677 0x10ec3178d4512b1 0x361c27b8d8f0ea2 0x35d455983c51762) (w 0x238c436841d0a1a 0x3516075809311e2 0x216c55c84fd1049 0x1f6a276c78709da)) (q (w 0x3cf2497c92f0126 0x2ae604182b1065e 0x363469c80bd1245 0xcbc2ac8333055e) (w 0x3ac5598d750106 0xcbc25587ac865f 0x124427683550a1a 0x326c0e14d69957e)))) (q (q (q (w 0x5dc1248649045e 0x2ac05c86b70f1e 0x2cc4a646b7900a 0x2bb435b89228167) (w 0x24c411892f11e2 0x1fdc6a246b78f0e 0x1e1c30083550d8a 0x23523c7c6b70a6e)) (q (w 0x1fdc276850d065e 0xd543c386010a6e 0xcbc72a492f8d6e 0x13b4286892f1a7e) (w 0x1adc3fb8c871ad2 0xd543c386010a6e 0x31c46df478f8f1e 0x1e242c5814b0e7a))) (q (q (w 0x1fdc04180eb065e 0x14dc35b84ed0a1a 0x8841aa87870c02 0x372a197c7870f1e) (w 0x2f4058825315a6 0x1fdc55989230ab2 0x206c075841d0106 0x18041aa832f1032)) (q (w 0x1adc27685370f0e 0x13b61448bf0865f 0xcbe19783551571 0xdec0a5806f1add) (w 0x27141928eef1e42 0x104420e8ab311fe 0x162e041832f0f0e 0x1fdc35bc53b17f5))))) (q (q (q (q (w 0x399a39ec0831876 0x20c197858b01ca 0x162e4bd84a081cb 0x15b23c4c85b01c9) (w 0x195432089f303f2 0x27e43c7cea903f3 0x23242f286c50d9e 0x2bbc19787870822)) (q (w 0x1b3a197c0e50f12 0x10442f286c50f1e 0x3943c48aef0f0e 0x28e45d88e4a8f1f) (w 0x107428680eb1aea 0x180439e886d11c6 0x23c440083550f0e 0xcbe19780930f12))) (q (q (w 0x1b144fc47898f1e 0x3943c4832f0bca 0x2f1a072c7870822 0x103477689bf0b0e) (w 0x179427e89f90802 0x6ce0d986c50d32 0xc7400580330fe5 0x39740b98629081a)) (q (w 0x325c79f821f0b72 0x6ce36281b10366 0x3a52197ce0d0fd5 0x20c2c087c701e2) (w 0x32543e8478781ca 0x325458847878f0e 0x134c28187871b22 0x1e1e04180e5089e)))) (q (q (q (w 0x1ad47998f2513e5 0xcbc2f289fd19ee 0x39223c4c6c50d32 0x1e3e11280930956) (w 0x5940bb8a4f1f55 0x19dc3578eb910b7 0x10042068017063a 0x1b143c48f3f192e)) (q (w 0x20c07281b30f0e 0x153a436c00b086e 0x16dc31d831d10b6 0x2c436861f17d6) (w 0x1b143c48f3f192e 0x6cc34c832f0f0e 0x216e21b808301ca 0x21b672a85811dd9))) (q (q (w 0x189c102822100fd 0x3eaa03fc40107b6 0x325c0b281770f1e 0x20c072886d1e7e) (w 0x8144e2854e840b 0x21b433b86af0c76 0x216c1a8885500fe 0x1b1420e844f0d6a)) (q (w 0x1e1c3c48f3f192e 0x20c07284370366 0x1e8c2c087ac80ff 0xd4420e89e286a3) (w 0x3a0412446b58106 0x107425586b51f56 0x1e1c3c485eb10da 0x17b40e1826d04d2)))))) (q (q (q (q (q (w 0xcbc21b81b300fe 0x81404180e50d32 0x1e1c3c4807f0bd6 0x20c07284370366) (w 0x257c0608350840b 0x5940bb8fab0956 0x17ac4368f3f192e 0x10dc0d9878900fe)) (q (w 0x9a604180e50f0e 0xcc30a800b0fe5 0x9a475c854d063a 0xcbc1028b030c76) (w 0x3cfc64b86c50d32 0x10dc0d987870f12 0x1fc2f680e50106 0x3eac060895e80ff))) (q (q (w 0xd442a9816502ee 0x1fc2db84bb0766 0x1e1c3c48c971e7e 0x39404184370366) (w 0x220c2c488e880ff 0x2ca44e28ab48183 0x2c4c32d8c9d13e2 0x3c478841b38252)) (q (w 0x1fc1928ab301e3 0x36aa102c08301ca 0x89459481771c62 0x2c4c32d8c9d0446) (w 0x9a4078825284d3 0x15c40c1818f031a 0x3040d98fa3040a 0x2c4c09485330caa)))) (q (q (q (w 0x1a64197807f193a 0x20c20e865b0126 0x43424b407f81ca 0xae40ad86f90e6e) (w 0x9a46f7824f0c6e 0x10740c1818d1b1a 0x19942aa85371c5e 0x327456a80031f46)) (q (w 0x3040948b130cb6 0x18da078c0830126 0x3a6a086cdef1c3a 0x2ca40d88ab502ee) (w 0x139c086822504d2 0x38bc00180f108aa 0x2c4c2998537193a 0x6cc7d181290aaa))) (q (q (w 0x237433282ab0cb6 0x107404180930182 0x11542788f1081e3 0x30422280f1031e) (w 0x196c0498c9d0252 0x2c42060c083083a 0x180439e804509e2 0x199415585550182)) (q (w 0x2c7c03f8b0f11ba 0x107407280930106 0xe4427385de81e3 0x2564491410d8ed2) (w 0x161c45f8853021a 0xaac20e88dd01e2 0x2c3c0498b1f0cca 0x30430085550106))))) (q (q (q (q (w 0x2aca086c0e500fe 0x434074c32d01d2 0x13c43e340f181e2 0x23741558045021b) (w 0x3a444287f70cca 0x1fc0608601083a 0x3c429b855501ca 0xaac4de8a38808b)) (q (w 0x22143fb866511ba 0x304300841d10f6 0x3c429b855500fe 0x10e2022c0e5008a) (w 0x10740228a3906b2 0x1fc75740458106 0x391a022c093008a 0x1147d480931d3a))) (q (q (w 0x39403f80830b02 0x21e408680b28183 0x1147d48e470182 0x24c20e80e500fe) (w 0x37cc4ef40458106 0x12941868c7a80ff 0x2ce30083050946 0x2274060c0931115)) (q (w 0x41c073895881cb 0x256471d40e98212 0x3a4030805d0dca 0x4360e2854281e3) (w 0x27240adc2131b75 0xc542a741b38562 0x98c1308250840b 0x1964299894884c7)))) (q (q (q (w 0x195c280805484d3 0xd662ac8cc6862b 0x2232222c5591471 0x1c4222ac09302aa) (w 0x3f1c411449794b2 0x150e0ce837e89cf 0xf5c2e581b10bfd 0x1ec0d284a11976)) (q (w 0x1044241893f1c0a 0x3d8c3ed407b8966 0x26cc52c8c4a8bbf 0x107c2108ba90e76) (w 0x1ad66fc87da8c2b 0x52c54a46f9912e 0x9642ef883e8f0f 0x17cc4f947899046))) (q (q (w 0x1e3e1d98c488be7 0x12ec48c47f386ee 0x20fe0a687928fef 0x23b2429c55d129d) (w 0x22e242dc789008a 0xa5a436c85b0a26 0x228c0838ab306be 0x29e4041841d01be)) (q (w 0x2c443684db09aa 0x21a446f8923017a 0x23b442d88b9083a 0x37e42d88b912c2) (w 0x3b2a14bc2811451 0x2acc2ac87090f42 0x10740768d8d1682 0x2c74940ed8106))))))) (q (q (q (q (q (w 0x14cc80c8c450726 0x1b042f28ae88ab3 0x37c12c857e90b7 0x37aa06fc8231d7a) (w 0x10fc21d841f0842 0x228e160891a90db 0x158a46ec0b51c75 0x42402f82171fbe)) (q (w 0x1b8437180b50e32 0x27244ba8b5d1e92 0x9e414380e701ba 0xac40a78a7f1616) (w 0xc6108f00850f 0x237c53e8b0a8ac7 0xc143491b8006 0x1e8c5e687a4850f))) (q (q (w 0x1da47cf8de8925f 0x23645eb81890e16 0x25d439182650e3a 0x2c2c0738563038e) (w 0x2d0c4e48b5d0006 0xa1c0a78a7f0562 0x37cc34042658aaa 0x254c13d8bd70fca)) (q (w 0xc2aa82650cca 0x71c158897516ba 0x99653f814f1392 0x2c2c2b1c0e30fa1) (w 0xdfa132c2650006 0x15e45d7470b867e 0x320431889c08e3b 0x144c26a8f9e8fcb)))) (q (q (q (w 0x77c1dd85ca9293 0x7d626e81f48777 0xda23b4ce3f0ed1 0x1d943898a591eba) (w 0x2cca2f0c5e10ec6 0x24e23b1c5a11876 0x15bc420894d8b9a 0x15fc22c832519d6)) (q (w 0x374a4b0c0eb0306 0x1c5c4a4497b841e 0x25ec0a7891d0ffa 0x25ee41b88270afe) (w 0x3ac083803f1419 0x1941958188937b 0x83c38886ed0e0e 0x41c48e82db042a))) (q (q (w 0x3ac41b89bd1d6a 0x3ac711857f0512 0x1d0c16b80eb04aa 0x317418047439d22) (w 0xc063a1883b0906 0x3ac20e844504a9 0x258412a44458562 0xac4075841d1076)) (q (w 0x20dc2468445106a 0x1116180882d0e86 0xc061808a3b1059 0x1b342aa89d710d5) (w 0x3b12246c7431076 0x1ffc2f28ceb0a3a 0xc94246883513fa 0x1d0c41d86cd0fc2))))) (q (q (q (q (w 0x111442083010c9e 0xf4c25043019012 0xc0466a882e888b 0xc045f2882e891b) (w 0x210470c87c08603 0x1c52250c3010d86 0x1ec4631451d9fb6 0x123441d84a10cca)) (q (w 0x15fc18086c31082 0x36413f87c08603 0xd543f089190fc6 0x1b447fb8831029e) (w 0x19fc30086530cc2 0x26da13fc3010afe 0x20b420d8647138a 0x3fdc13f813108d2))) (q (q (w 0x19fc30086610da2 0x9fe18086530afe 0xddc0d183b10aa5 0x3d2246c30d12e6) (w 0x2bd43bd44a1801a 0xc04418840b0e87 0xe0403787428f63 0xc343e082af0f62)) (q (w 0x9fe180883104fe 0x45c080886316c9 0x4fc1aa857f0852 0x40615783011062) (w 0x9ac0b68cbd1069 0x2f4387806f0dfa 0x30f427184d90ef6 0x20b44f68af5169e)))) (q (q (w 0x20cc41388370202 0x4fc1d2857f04fe 0x1f0415783011062 0x210407a876e8203) (w 0x246441a842f16b6 0x20cc3f083250682 0x2c006810104fe 0x1dbe6be857e8e87)) (w 0x19842348ff70da1 0xc042bf867f0c8e 0x77b8ca6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(3,7969898771126277111828),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(22,7674638256168252850309),(26,116561655931021),(28,8449626715836416032917),(34,123703179010133),(40,1035941177416278159),(42,9076798002144061571207),(51,8523332621290379026567),(53,972890232943943813),(57,8301940153461960220805),(60,1067447680156934276),(61,348491351827690944771328031130307094167721),(63,314474553079719074496292274222),(64,16040190086),(65,66527433515093),(73,16979255381),(74,9445881440825787473990),(75,10404368998033204142103),(77,8523317279),(79,4161241117),(82,1040457422299799716),(83,117661972979867),(84,7748474768760792842387),(89,8892371100951109099721),(90,1823994134915096582),(96,1139536064278200407),(98,139649050722388),(107,89618654216292),(109,32038969473756370651242500),(111,138546787311701),(114,1139536064413335652),(116,1842018981268160520),(118,299613529620342024400431235091),(120,1842018981738201120),(121,47834259333127),(123,1753239),(124,1121527164602982598),(128,5050854846393564094520653538795572),(133,1062975420436652196),(134,3984965149814423953453),(137,6509953055),(138,1121518367436087431),(139,972894631594926228),(141,68725986730015),(142,9408879927867479834831),(145,71635791567149200395419796),(146,1040433780048076967),(148,1080990367828877417),(149,9076883578784056991945),(152,1121518367436087494),(154,9445881502405955821775),(155,9298240002968425955524),(158,623994323798590216689807859860),(160,46734412161044),(163,85771571437601),(170,139102516093015),(171,32040223829836485148057604),(172,1139537711398051893),(173,34156065411128564165902358),(176,140200551669881),(177,391859351230611484),(180,3984965149814423920645),(182,1315079681447600132),(183,572013783363952671),(191,810742502202318980),(192,7859218307238809895077),(196,1324114368627269638),(201,95668787273862),(202,126455515504774),(204,1139534415213011124),(215,1806001728584532012),(217,4685981959758664695830),(219,4685981958661636407358),(222,1819524075560099884),(224,32040297616812779986280454),(225,102266259734690),(232,1085498366040055973),(233,105016045478050),(235,9408979020804116955332),(236,6383316631413488566420),(244,8892362086054467592393),(247,3355828239),(249,136905774579798),(250,572025878663061551),(252,77078282337941328869294242),(253,9408852906269715513478),(258,1031448572972007557),(275,270245116848013317),(276,1139527817136242775),(282,102266662445202),(288,68723033800733),(290,12483715221),(291,4899209223),(299,1121523314164293729),(305,4094124054),(306,69826102739041),(308,1040457422434017446),(309,9187518998432538239112),(311,9076811516241478590614),(312,77379554463065167384281233),(313,1108009767241474203),(319,5050887033137185904192932400734260),(323,69826102698013),(327,77380661366789332052598982),(330,563012082606973001),(331,10810269442293295915054),(333,1139514621721690274),(335,1139514621251829917),(336,860291444757594268),(337,5172583969359294525661622545039494),(341,563017029469773901),(355,2080959),(356,1035950524204638342),(359,572019281995743291),(361,33853833920188962826453008),(364,508940846780121105),(367,80273342496835),(368,309515236287632218775406346312),(369,279806489139381418888288976900),(371,224307217989731),(372,887298196832829572),(373,896305396087570564),(374,950348591616016516),(375,124804368744580),(378,4464575992131244785671),(379,4649047937567345533001),(382,9076811514592278274198),(384,136904298627124),(386,8892371098751414640836),(387,11953940561512800755716),(388,802216581217963559589350285382),(391,125902470553653),(394,9408852906269715611783),(398,954875284611965060),(399,1026932878649892996),(400,1026937276696404100),(401,1026937276964839556),(407,900809544128471145),(410,807170154911494033511581073480),(411,12027736546106405347334),(412,12027736550504854511622),(422,963883583378350214),(423,5172623584951930333818784113606856),(424,8486403079601895841820),(425,1035945575865442438),(427,92369446740029),(428,17447882224784108490119921025115373572),(433,810733703222517789),(439,9187519006128850935945),(440,5838544903),(449,1819512527668027438),(450,77380587638373577205080233),(452,8523368653386268418184),(456,15053020595190753755202),(458,923326993851793540),(460,932334193106534532),(462,1315079681447600149),(463,986377388634980484),(464,468429893160902701),(465,119860593524899),(477,138554371768461),(481,508966138500735024),(501,62128917159968),(504,6510207008),(505,4612231016111619743812),(508,1248986028123200653213149531296884149048180744),(513,314468810239385581783198466068),(519,626466878925324163788406595746),(529,126450682789917),(531,14757823148216879308818),(538,981902380739747986),(546,633901471333108000992504938695),(552,17047027775),(553,38387564205356126589927447),(554,1139537157682937943),(558,631423777164660360175984369734),(565,999917878962077846),(568,1013428127551529110),(581,85771570913308),(582,8449581675991919018153),(586,139646433157173),(587,262465353659940037060821401609),(590,4685803661178187157829537433280644),(592,10134536325),(593,1085494519158989007),(594,1040455223679312073),(612,631425893485996649898248151202),(613,138553499222172),(616,131952670416969),(623,139102448705589),(627,756672915240050772),(628,119860593524766),(630,8388976657),(631,1040442021351448661),(637,8523413694331284504783),(638,1148550411634614491),(644,77682376308355324911845512),(654,262468980437398880948345544710),(658,9224480046622017224859),(659,4094124063),(664,92368775725188),(666,15436906723),(668,468430992873914404),(670,98964436107371),(671,4612176966316739493941),(673,7969930299079226892455),(675,1139547611097391305),(680,139103590449315),(683,72544035688024499699752981),(684,42208100642530242586653884802213134504),(689,15435874327),(690,495453140528209927),(691,1121527164602982526),(695,130857387475110),(697,8412688192242479177875),(698,508967238012370989),(703,136901278269492),(709,77380550699847784177729733),(710,68727664943181),(715,8523409194030192042134),(716,11207688214),(717,554003234286264358),(718,17614238573116594006839822205619388460),(723,76775645059170552631640265),(728,13429734148748914294828),(729,13429788193594314162220),(734,17614238573113873849913672600012554271),(739,77078356174462170833584300),(740,1135039063399170220),(741,1135037413527748780),(745,153825244228833980577620628319598318878757),(751,16912449589),(752,1405099412452998472800808536927540671334957074),(753,13503584176538181550126),(761,9408970012505484394658),(763,1139547611433017560),(764,77078356133924276428005582),(765,8523620383),(766,1144046262788145326),(767,1144045712428351662),(778,144297005627753963531376739884114643533828),(796,8389042212),(801,139653010940109),(814,5838733320),(823,11073658933),(830,1144052860663316666),(833,68727664525357),(835,2271773491464582780496249394085892),(837,6912925703),(845,572014334193623110),(851,1157563659545469103),(852,9482775003198496850098),(858,138546787295285),(859,490950090522583125),(871,9408924972110761820336),(873,3837386693622570016800),(875,1751936540138848260),(876,2150173131189928875084353894891550),(877,1769950938648330244),(878,1787965337157812228),(879,1148557009375387855),(880,1751958533056086060),(881,1823994134176776196),(882,1842008532686258180),(883,7748447747163028619411),(884,21763099804354644795244548),(885,9408852905719624179910),(886,3252489),(887,2031669),(888,468429891483254789),(889,207993875794555023565875363844),(890,563003285440143392),(892,138552693194805),(893,3350811),(895,3252517),(897,3350821),(899,3252519),(900,3763487111394867273767),(901,7969930302377962832007),(902,1769972931565568044),(903,14352044320389790793794),(904,1783483730447679532),(905,14499618272979467206722),(906,1819512527466643500),(907,1842030525603495980),(910,544994935452770372),(912,3219773),(913,307041168527758110209454997532),(914,80273342496875),(915,66526963753045),(916,3252549),(917,277331515718200808123054522372),(920,3252551),(921,8449568166842304348296),(923,14942340130748496445506),(924,138554573168781),(925,14610298737421724516418),(926,37783396479476191304785992),(927,2990417),(928,53331481927712),(929,41376602901654868062706602867143090228),(930,1026900988382969956),(933,468426593351049284),(934,900800198816596040),(935,954843394345042004),(937,1134987379439861884),(938,1143994578694602878),(939,1085494519158907081),(940,131951194325124),(942,1008905279020638229),(945,1010196855158174859230102298690),(947,963850593599782998),(948,13540410107939457957927),(949,1035908187637710950),(950,1008886589873487968),(951,75262273607840591084290100),(952,657604719426961424),(955,1148541614467752086),(957,5050914271142633143050948700438580),(958,9445881516149381390512),(959,10810246937490305335305),(963,8523751441),(964,16913473660),(966,2271810634803806764752605657825289),(967,68916741666351189186887877),(972,80273342496881),(974,14966317181),(976,46734747738185),(989,7584096273),(993,4990042282019735149658621567631494),(994,80273342496798),(1002,468429892288585764),(1009,9076798003793396162710),(1010,4612154448319676522569),(1011,5838905375),(1012,3837386693624919089225),(1017,8412688191693260398790),(1018,4686036001855420047430),(1019,68010121102123462600966301),(1020,139103322095700),(1021,139102516789344),(1022,68727060545581),(1023,1148554810352263384),(1024,68726255427661),(1030,3837377668281373466660),(1038,1144036914724700286),(1044,138548934582325),(1052,7583809553),(1054,38387896246746154290192452),(1055,1134986279256858657),(1058,2150098844208105591415719610859524),(1060,8892362091552025682056),(1062,1117012568181407864),(1064,56630687899679),(1065,38387195225429858958237718),(1066,9445818464106740195533),(1067,76473450452711899523522708),(1068,1153058410315030729),(1069,9408961006405741428833),(1070,1148557008301646014),(1071,8892344072204908544136),(1074,8449559153044570308740),(1075,1116972980930379896),(1078,3911092592480604028934),(1079,9445881522749001416890),(1086,9298240003512342618217),(1096,21763099898931336951439364),(1105,69825296850966),(1113,1035951617675673628),(1120,1035896090862026780),(1126,1148557008704381135),(1132,8523726907),(1134,14942159954874275618822),(1136,138553499181212),(1138,63475284052849770200481939),(1145,4026794015),(1146,4026785821),(1147,1080922741421121609),(1148,46732801212438),(1149,69827377741886),(1150,69827377741855),(1151,51682885672982),(1152,563012081533165641),(1153,69825297276990),(1154,2555846082063747991168796903096350),(1155,46733271146546),(1156,5704745013),(1157,9408812373322977894598),(1158,468430990793293846),(1159,140204444491992),(1160,2080555028),(1161,5838733332),(1162,572024230469492798),(1163,6510051376),(1164,8043748802220925706402),(1165,138546988941409),(1166,68723637968928),(1167,4161183766),(1168,9445818447611515347106),(1169,5839167508),(1170,9408839395470833500310),(1171,1026889442101403678),(1172,8523849788),(1173,6936791021115222950025),(1174,1148544913740783817),(1175,69823398885340540826091548),(1176,7969952822025367224453),(1177,7969952822025367494789),(1178,4026966045),(1179,126456656355462),(1180,8523849838),(1181,495453140528439366),(1182,123157382946868),(1183,140754200355032),(1184,1148557009912512728),(1185,67707815459380807133347936),(1186,1121527164602958022),(1187,1139543212245663940),(1188,123314603042287726832926752),(1189,8523368657784919367830),(1190,16040059005),(1191,572017632124526614),(1192,1080990369707925609),(1193,69827377872958),(1194,1144000075715223573),(1195,139103320653852),(1196,1842018981268070406),(1197,8523849822),(1198,8486529217774857560160),(1199,3557064724),(1201,262470492037476332793191841836),(1202,1148550411634647206),(1203,77077913330979720920457388),(1204,1153054011731583152),(1205,7933005284632488460420),(1206,127002116546622),(1207,572019281996005438),(1208,8523404687681584226503),(1210,69825498669118),(1211,1144038014705451036),(1212,46733808001044),(1213,75262273607837291609833524),(1214,1031448573777313925),(1215,77379554463061318557016224),(1216,92367500353623),(1217,8892344072204908527752),(1218,1121515618522431574),(1219,69827377405981),(1220,434205),(1221,4026966036),(1222,68727060865084),(1223,136903426220116),(1224,1108009767845380243),(1225,7423673912400549873440004898406470),(1226,8523235366),(1227,8523849781),(1228,7583793169),(1229,29139205685253),(1230,1031448573777617060),(1231,9076816018189959184531),(1232,508960090515644448),(1233,8389607477),(1234,2271904730338006202848682145497134),(1235,8523595814),(1236,563012079385313297),(1237,69822209851423),(1238,69825498316831),(1239,4161183782),(1240,9445881522749001547998),(1241,32039670540121858879045636),(1242,68727664844845),(1243,9298240002969432588484),(1244,76171182104325592368906373),(1245,42208039780443430966429943704715862214),(1248,55531042127945),(1249,6510215185),(1251,1139536614974398665),(1252,8523218976),(1253,1139536614974398628),(1254,8523259942),(1255,9335160511064274591891),(1256,57181517258799),(1257,1148557009912316094),(1258,9408947487359716966578),(1259,1153058410315129033),(1260,37783101295547712356818964),(1261,486445941139349572),(1262,15905824890),(1263,8523849836),(1264,9335160511064878801074),(1266,11208220722),(1267,11208220725),(1268,794718),(1269,1826913),(1270,6510329887),(1271,55531042054164),(1273,1148555905367113890),(1274,8389042196),(1275,8389304373),(1276,1153054011731607725),(1277,62128917127200),(1278,77077913371531361771659426),(1279,11879637126),(1280,5838782495),(1281,1031448573240713380),(1282,3557081110),(1283,3557081119),(1284,140754200223957),(1285,68723637919776),(1287,68723033899040),(1288,1031448570488660053),(1289,6308945990),(1290,69825498636358),(1291,1108016365720846423),(1292,1121515618522431560),(1293,68727664943149),(1294,53332622827593),(1295,11878760480),(1296,69827377897532),(1297,69825498570825),(1298,68723033915421),(1299,10133700616),(1301,1765467132377874438),(1302,12684599418),(1303,98966516178965),(1304,14026547232),(1305,92367500583009),(1306,8855464086055177527368),(1307,1121515617717125204),(1308,5839142982),(1309,5839167558),(1310,15369609379),(1311,8389042205),(1312,9076816018191838306482),(1313,98966516703367),(1314,6510272532),(1315,68727664648261),(1316,10133700628),(1317,9999917124),(1318,2064491),(1320,1080956276055810080),(1321,131954818482273),(1322,5704810549),(1323,8892091843135501639689),(1324,1787969188669833225),(1325,68727664902197),(1326,55531042054197),(1327,8523368657784918950023),(1328,9076811514592278274183),(1329,8389492787),(1330,554002134774620228),(1331,900789752851865672),(1332,851279847053607069),(1333,11275083809),(1334,8389287996),(1335,68725181546556),(1336,7584096329),(1337,1564845),(1338,1157562001888608368),(1339,122406432757871135072337926),(1341,139654687866932),(1343,8523620412),(1344,972895731307806868),(1345,140204444491991),(1346,92367500353616),(1347,13221142548),(1348,794704),(1349,53332018634783),(1350,69827176570983),(1351,75263823593770421912248452),(1352,12080021527),(1353,69218862422775455957721223),(1355,8523137055),(1356,9076811516241478590662),(1357,1139537714687090857),(1358,311327),(1359,6510329885),(1360,69827377897573),(1361,14966071328),(1362,69825297104947),(1363,972894630655205523),(1364,53332152672264),(1365,9445881522749001547966),(1366,5704687645),(1367,314470321470415540720478142508),(1368,136903560437846),(1369,47834460635158),(1371,8389001245),(1373,136904231526496),(1374,3984965149812410785837),(1375,5839167517),(1376,7969925795479465033863),(1377,1121523316177813670),(1378,901257829432703996034072281156),(1379,8523409190731657134287),(1380,9076811514592278274246),(1381,9076770979995400183955),(1382,279807395833728110513388732462),(1383,1144046262788087982),(1384,2150158270771006149771422066720786),(1386,69827377684511),(1387,8389492795),(1388,34088954470432),(1389,37783101295547712356819004),(1390,68725986803765),(1391,896273507364388902),(1392,77077913371529712034717864),(1393,9445872513900143747260),(1394,572025877991768095),(1395,1108012517093875847),(1397,5172586446448298875487359958401160),(1399,15503483006),(1400,9408852906269715513494),(1401,1040457422433755271),(1402,62128917037073),(1403,8523368653936024158343),(1404,9408852906269715611798),(1405,1144050652847726677),(1406,8523849757),(1407,72846082459336082153635976),(1408,544992186539229222),(1409,633902378211998707192077582498),(1410,1135033560404377661),(1411,1135017067729715261),(1412,9445881518899099295766),(1414,633902378211994207992644591822),(1416,1026930674324283422),(1417,1080989268317249641),(1418,609139345890752032264712487080),(1419,1080990362527146014),(1420,98966516506685),(1421,13422362687),(1422,14647043593584213409810),(1423,9298185943824139755625),(1424,8388861981),(1425,131400163344446),(1426,262473816140686350512724017158),(1427,968391031363502228),(1429,5704810525),(1430,46733808017437),(1431,9445881522749001294014),(1432,218257487486980),(1433,123314603042287727034376258),(1434,53332421115935),(1435,1031432075196407828),(1436,8523595807),(1437,37782842869972452495319062),(1438,62129588469808),(1439,34088216174613),(1440,5838979091),(1441,507923),(1442,4464566976134219612168),(1443,69825498669088),(1444,633902378470248625024578281678),(1445,46731391918099),(1446,1376316),(1447,2147737620),(1448,4161183775),(1449,69826371133471),(1450,9408979023553701355727),(1451,9408812373322977894601),(1452,76171440408283870276526281),(1453,572019281996062790),(1454,8523227183),(1455,8389353532),(1456,1144034165945630846),(1457,69825297080351),(1459,4161159199),(1460,4612231016111485501508),(1461,544994385696727110),(1462,16912310332),(1463,563012082808430628),(1464,1024107),(1465,6912622639),(1466,68726054076475),(1467,1024059),(1468,9408965508355497582782),(1469,2150190453584585924434242635448324),(1470,69827176046639),(1471,696387),(1472,307042983687519092713074475052),(1473,468430992672694351),(1474,2271892346101135253292025345753104),(1475,1040453574143418569),(1476,139099160354837),(1477,14227767319),(1478,1144053407868239900),(1479,9076798001594171465878),(1480,32038969469262118080741398),(1481,1108012516289085603),(1482,9408979020803647135934),(1483,1139542110049312935),(1484,3288719382),(1485,131948576833616),(1486,738679957475729476),(1487,3837386691975785865248),(1488,544992186538844167),(1489,468430992873758767),(1490,544994935452770340),(1491,3911164653923268296724),(1492,3837386691974577856580),(1493,9408974517204422500559),(1494,436892599463444511),(1495,486445941273698372),(1497,8523595835),(1498,1071983720276877513),(1499,9408924972110828986569),(1500,12684083232),(1501,69827377455136),(1502,207993875794555024665588318212),(1503,108312969494662),(1504,68723436421151),(1505,468427692459982865),(1506,1139537160501665897),(1507,1026940575633997924),(1508,349852148866651581191082690796977967628424),(1509,631425591586668718407550746814),(1511,116554742792225),(1512,1026937276494618756),(1513,972895727079120967),(1514,468429892288651341),(1515,572024229395554366),(1516,68722698223645),(1517,58830852235332),(1518,69826370846779),(1519,3355754527),(1520,623989487689483388551901184148),(1521,51682885287958),(1523,68725181653069),(1524,33854018585804027250196524),(1526,69822209974304),(1527,981902380337037398),(1528,4026900497),(1529,1769950940997263366),(1530,8389091360),(1531,9408947493957323702462),(1532,9076798001594171441302),(1533,6107603012),(1534,1148538315999994054),(1535,2147737608),(1536,8523368657784785150088),(1537,9150670547930928717944),(1538,68916741670855888258367620),(1539,1117003217701371920),(1540,88255422209552704338296836),(1541,6778691589),(1542,810733704968315012),(1543,9076798002144061571218),(1544,69825498185759),(1545,454892702778163205),(1546,564566552341255224669725327508),(1547,9408961006405741690977),(1548,122408425186410819356295234),(1549,119688342092277903713206338),(1550,1148554810352132309),(1551,1148557009912430780),(1552,3557031941),(1553,4612194982366664065072),(1554,1108012517093662759),(1555,46731391918109),(1556,53331481591825),(1557,4990022472863264538348701790502920),(1558,4612194982366664106052),(1559,117108928127037),(1560,959366236431695900),(1561,8855419053362740609158),(1562,7859209291242790887558),(1563,4899201041),(1564,968391031363379333),(1565,8389492827),(1566,68727060406304),(1567,68916741666347340694356100),(1568,1148554810150936802),(1569,14966513791),(1570,9076838540037124849798),(1571,972891882211819653),(1572,68916741666351189388239046),(1574,16643981345),(1575,963856087936049173),(1576,1148557009912176828),(1577,572025879736934462),(1578,139654890217658),(1579,69823657410009289765077124),(1580,4624924243810295344893577338617988),(1581,981901280825409620),(1582,140204444623064),(1583,14362001431),(1584,1144046262788169902),(1585,8523825262),(1586,3837359659931050475552),(1587,1842000837849948164),(1588,16643981350),(1589,5704925213),(1590,8523317280),(1591,572025879736934494),(1592,3154378774),(1593,16644366456),(1594,9076770979996205637767),(1595,68723637854240),(1596,1035953269560516713),(1598,468430992873742368),(1599,16643981375),(1601,1144046262788145329),(1602,409631),(1604,68727060865077),(1605,1040455773166575782),(1606,6510272543),(1607,508963389319012425),(1608,572019281996029983),(1609,8523702334),(1612,53332153073695),(1613,1085493419445756077),(1615,1121527164602957921),(1616,129757876101284),(1617,129757876101316),(1618,9076770979996407218326),(1619,1121515618656649288),(1620,1026913079722057757),(1621,1121527164602982497),(1622,6308978775),(1623,572019281391935567),(1624,307042983687519092713074475045),(1625,9187518998432739565764),(1626,9187519004481194483847),(1627,7416482938118726230048),(1628,3837377684775725768740),(1629,9445818463006959935664),(1631,53332421566496),(1632,8388976672),(1633,77380144799411771564171424),(1634,52232909922324),(1636,5704802357),(1637,9224480049372071608498),(1638,1148557009912258773),(1639,9076770979996205965462),(1640,9187519004480523280552),(1641,17614218290707897344691027106951602199),(1642,136905372737751),(1643,3557007382),(1644,53329870954518),(1645,6509740052),(1646,72241804197143180798927044),(1647,67625804152854),(1648,3221487647),(1649,8523259935),(1650,76775866424604137023193254),(1651,1139543212245663908),(1652,2080612372),(1653,1148550411634393254),(1654,436896997912944662),(1655,314468809833471633322033012780),(1656,1153058410315129045),(1657,491551),(1658,69827377897575),(1659,9445881521099398504670),(1660,53881573187643),(1661,8707894651362471149736),(1662,1071983720075550921),(1663,9445881516150522241214),(1664,8855464099249048592480),(1665,959366236768223379),(1666,558512880086581315),(1667,1013429776953188487),(1668,8449581680390569533588),(1669,8523368657784315347080),(1670,7969952817077363474565),(1671,1117016416471720056),(1672,46731324792854),(1673,1121518367436087446),(1674,47834460495904),(1675,8449626698792509481108),(1676,69827377766487),(1677,81917643235378),(1678,1080990362527146057),(1679,77380144857966262831538351),(1680,9224493560170953719986),(1681,8449581680389965119635),(1682,127008962543780),(1683,6308945982),(1684,16980418723),(1685,1071983719337238694),(1686,8523235350),(1687,8523259926),(1688,8523538485),(1689,1135039063399170237),(1690,9076798003793396162695),(1691,74356907868128918664896622),(1692,15952663001182307739230251070636736516),(1693,9187519006129790722216),(1694,9408979020804116619421),(1696,139103724937379),(1697,131957436235919),(1699,481942341511979081),(1700,8523538463),(1701,68723637747741),(1702,8389115933),(1703,5839167556),(1704,1031442526463664276),(1705,18611342099260499994968271632409772081),(1706,69826370846771),(1707,572025879535558743),(1708,29139004432392),(1709,609138741169542762574323712134),(1710,1116978477548609557),(1711,1148554810352115913),(1712,8744729581171271827592),(1713,623994323798635254335147655364),(1714,1148554810352263394),(1715,8523620439),(1717,9335137995816192082120),(1718,5132046385135418986504954857439401),(1720,9150490364358582894712),(1721,9408979023553500029150),(1722,6308946005),(1723,5839044627),(1724,56630687899667),(1725,5839167541),(1726,563012082741321796),(1727,5838635016),(1728,6644473876),(1729,6308945939),(1730,2555846082366163931527589801771038),(1732,594280438199043157025853948038),(1733,1148538315932745878),(1734,5838782483),(1735,563017029335531597),(1737,139652338819167),(1738,1148554810352132297),(1739,1148557009912447198),(1740,633902378359595182179548192902),(1741,999917878961578119),(1742,140204712419449),(1743,69826371051551),(1744,6107619359),(1745,69826370846742),(1747,4464566973385440542788),(1748,382851053470777349),(1750,46733271195701),(1751,2080555016),(1752,1148554809681158351),(1753,1139547611433148632),(1754,1139547611097399511),(1755,30830043577577798159613956),(1756,64685390401004481809137736),(1757,3911007015289644908566),(1758,1747451633954234372),(1759,217711691284512),(1760,572019280922140734),(1761,4169459613798484222000),(1762,1108016365720846513),(1763,1008926177124515936),(1764,124809201172684),(1766,9445872508951535943856),(1767,7969916788280345002120),(1768,65289853518034010883276933),(1769,6510067760),(1770,10469253137),(1771,954848888547090453),(1772,4503229787095005882048728666259588),(1773,4686022496006420889679),(1774,139103724535895),(1775,9224480046622016987283),(1776,55528894382125),(1777,9076838540038265684103),(1778,1040455773166313607),(1779,119687567288493311217205314),(1782,5838979125),(1783,7181320242),(1784,9999654948),(1785,309519165997544756919495245870),(1786,572019281391763503),(1787,21104030036374498170841165133007650847),(1788,5704687647),(1789,69827377856572),(1790,572018181947047958),(1791,454910297112125460),(1792,1842030525804879918),(1793,1148550411634647238),(1795,9445881521099197178046),(1796,127002116628567),(1797,6308945958),(1799,1787969188669947924),(1800,95668787273879),(1801,37782252641724884629028896),(1802,11878776864),(1803,90713736257586),(1804,8523218975),(1805,2150170653798360943369593620054020),(1807,69825297104934),(1808,1139536056761974812),(1809,47833453936662),(1810,5839044670),(1811,393247),(1812,382843355815911461),(1813,279808000370424893023302664236),(1814,1139543212245418148),(1815,1966243),(1816,1080963426908545158),(1817,17614360195764928003663795611616059396),(1818,7969930299079092674725),(1819,32038969451239472898433028),(1820,29140078297108),(1822,572024229798355023),(1824,454910296508039221),(1825,1819482839713095684),(1826,55531444805705),(1827,9298194951023394496617),(1830,2150158270771006118243477641109550),(1831,222108462866476),(1832,1085493418036633764),(1833,9371959419221405409406),(1834,1035947774888738918),(1835,123151745474613),(1836,8707894651365021622478),(1837,1085493419445690537),(1839,119860593524904),(1840,9445881522747390468275),(1841,981897982155915292),(1842,8389492789),(1843,1035953266741813278),(1844,7583686688),(1845,116556756082772),(1846,67623992074276),(1847,161635055099923),(1848,1035937873579024485),(1849,69825498636373),(1850,139102516789416),(1851,1139547059529613432),(1852,92367500582999),(1853,572024230469156911),(1854,572019282331631663),(1855,1315106072478261252),(1857,139099160346652),(1858,1008892084881104917),(1859,9298194966416557285481),(1860,9076883578784056729766),(1861,1008928926306238620),(1862,30830043577577798159638532),(1863,9194176534),(1865,623994323798635252136325742724),(1867,55531176370249),(1868,4612194984565888819268),(1871,8080646798915438805127),(1872,1139547610426384585),(1873,123708883837075),(1874,76776087835077566113988807),(1875,4899127313),(1877,609139345632452554493869236386),(1878,40133650972679),(1880,486445941139349577),(1881,69521204585161854402232454),(1882,2147663877),(1883,77077839584549018143350918),(1884,135805055565988),(1887,65289410579971019784634500),(1888,5071218964876397398796687138766994),(1889,11207589910),(1892,6678514081137148731528),(1894,2150190453584585906418744278794244),(1895,1139547060267761784),(1896,572019281996005407),(1897,32038969464750270773895174),(1898,69826572509278),(1899,9408979020804115931168),(1900,1085487370991116421),(1901,53328394502164),(1902,32040223843353881234153476),(1903,1085494517682479270),(1904,9150666049822886010953),(1905,1031448572972146821),(1906,9076838540037124849815),(1907,77077544414110445611589794),(1908,76775681912113108325081253),(1909,1040457421494231173),(1910,981897982156275784),(1911,1035953269896061033),(1912,12684271669),(1913,8892407130847169839230),(1914,9445818463005819134127),(1915,123155772080161),(1916,810742502202318983),(1917,1008905278416388127),(1918,76473745654667421163258044),(1919,11275083863),(1921,609138741169542762574323712133),(1922,38387564205351728073662512),(1923,14905478176593488027680),(1924,2150158272886847717547753259286534),(1925,123151745458229),(1926,109956867620917),(1927,7674777890300112208007),(1928,1080973869852729374),(1929,5838708756),(1930,4899110929),(1931,1121520016770269310),(1932,1013429776953188485),(1933,1153061709319610556),(1934,1946337300),(1935,92369446412309),(1936,62871559093836107930460192),(1937,89620667342869),(1939,15033761879),(1940,1026930677142986857),(1941,30831113605845255811284996),(1942,1139547611097522392),(1943,140204713124056),(1944,1035913683047981077),(1945,1026930677478531177),(1946,1842034377115516977),(1947,136347495702615),(1948,1376377),(1951,1035953272043544681),(1952,1139547059462455416),(1953,139102516789276),(1954,1040457422299537541),(1955,139103321096220),(1956,1819512527667970077),(1957,572013234078015492),(1958,56080931921940),(1960,15033098260),(1961,3557138452),(1962,51683154124822),(1963,123153825923159),(1964,1031444175731146949),(1965,6510067772),(1967,15033172001),(1968,15033172021),(1969,434207),(1971,16643981362),(1972,16643981365),(1973,69825095983126),(1974,92368641335345),(1975,1076480171736342663),(1976,4161183773),(1977,47832312840221),(1978,53332152852509),(1980,51682885550111),(1981,1117002668415320073),(1982,1148553159608279203),(1983,9408852905719019888797),(1984,9445872508951536099516),(1985,65894242622850078675615876),(1986,6510051359),(1988,10469777441),(1989,1819516378978680864),(1990,14499618257035206238254),(1991,1085497266528452719),(1992,1010191112170163810792387452994),(1993,279806488733480985624857280541),(1994,14905478176592414113821),(1996,9445881440825787473993),(1997,1842008535035191302),(1998,139102515347484),(2000,10939785303),(2003,65894242622850079749456006),(2006,972891882211803271),(2007,1139533859148005463),(2008,3837251568588701106181),(2009,34156065411119766730620934),(2010,4058752127208035762239),(2011,1139533865322020892),(2012,9076870067985174610088),(2014,486445391383535689),(2015,116553870180384),(2016,137455463973027),(2017,1179681),(2021,139102583545977),(2022,9076811512392852299977),(2023,3984965150914137202761),(2024,139102583947432),(2026,9335034403677772824780),(2027,1148557009174143191),(2029,1824004582758588422),(2030,10134634629),(2032,1148544913740849359),(2034,8449626696043126374533),(2035,1148550411634647175),(2036,3911092592480805453844),(2038,999917878962077875),(2039,123709354000547),(2040,6509813780),(2041,135255433986211),(2042,127007083225174),(2043,9408843898519966613556),(2045,1121528813870391512),(2046,123708883886237),(2049,1126035161202991267),(2050,98966516523133),(2051,1148557007630540963),(2052,8523726870),(2053,10939785279),(2054,15839568035),(2055,1148540514956050595),(2056,1148557009375502524),(2057,125908377215139),(2058,572025879736934431),(2059,68725181480980),(2060,76775866424604137023455430),(2061,1121514519011033236),(2062,68727060471825),(2063,9187519004479382159494),(2064,74357239914028594649227399),(2066,7584096303),(2068,8855450585157538005193),(2070,2292174750566298643892207100289030),(2071,567041827846181653771925487748),(2072,1085493419445952708),(2075,1076479072627450006),(2077,117111814070405),(2080,7315234848)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26ec2f88bfd0021 0x1dbc41a877b193e 0x1d0c1be82f10626 0x1804180883100da) (w 0x1d0e080827f1066 0x13ec2348ff72031 0x1dec6f287990862 0x1dbe30086530682)) (q (w 0x30fc051806901e9 0x194c098846b08d2 0x3fdc47e88408147 0x27523bdc57f09a6) (w 0x10bc3f188410142 0xd0c48c8b5b0f32 0x14d43bd80a3064a 0x1d0c3e0876f106a))) (q (q (w 0x1f8413f88330202 0xc0449e40a38ca6 0x40641d8c5d1082 0x2a3c60240a38146) (w 0x27ec415427f8852 0x28c1808831029e 0x2672051c8090202 0x40632388650062)) (q (w 0xa9c1568c3d0e2d 0x20dc41d894912f6 0x28c417857f104e 0x1d0e1808831029e) (w 0x20c468c8c5d1081 0x1d0c051882f0602 0x29c29240a38afe 0x136c1ef8514814f)))) (q (q (q (w 0x1f041808efa8a2b 0x2cd41ef8ad08a4b 0x2d3c0588a890e82 0x209c41b8a910f82) (w 0xc04418814f1056 0x14944178479105a 0x16c461d43018146 0x20ba2bfc7610722)) (q (w 0x28c180847f0a4a 0xc068208dfa8147 0x302202dc05b0db9 0x37fc030877f0c62) (w 0x15a435c45258212 0x3844ac474388e6 0x1cec52c8109020e 0x1a02070cb4b0722))) (q (q (w 0x16c40f281eb0b36 0x258c1598c7d05b6 0x1cdc3af8bc11982 0x1d045d680e08ec3) (w 0x384c28b40e1966a 0x1a023bdc28b0edf 0x1cca3d8c5110752 0x382399c41500de)) (q (w 0xab437040e18276 0x331401483068f83 0x202626b8df28fc3 0x1e23bdc1490ef5) (w 0x50c292407983be 0x33cc0718b3a83bf 0x28e051825c904f 0xdaa12ece450afd))))) (q (q (q (q (w 0x39c756482b80c2 0x5b2417c86d105b 0xe6c586477f8efe 0x3ac6fe8e0a9063) (w 0x38c09c81b29067 0x1461ea8050906b 0x14441bc3a31231 0x338c3e5405187aa)) (q (w 0x21061e2855e9077 0x218e25484b917dd 0x2dea435c05706f9 0x408400b48fd81ba) (w 0x14cc64d493d94c2 0x8ac15c826692c3 0x554060466d8cda 0x240c6578cee8183))) (q (q (w 0xaf615e8e8c9207 0x25ce45480df112d 0x20c24bdc55d1429 0x33c49849bd8a0a) (w 0x26fe09d87d69263 0x27164088a091025 0x25fc164804d1305 0x28943d3497f8822)) (q (w 0x6145ae81f693ab 0x7be15f81ef0bb6 0x3b320fbc3ab0e55 0x89448f825303da) (w 0x195c28287e28757 0xcfe19f837693c7 0x941d380e71c35 0x145c0848421083e)))) (q (q (q (w 0x10ec59585130206 0x145a4f8c1450172 0xfc45d34a0d8782 0x28a61dc85ca87e3) (w 0x293e19d84ff07b5 0x375a53cc28d1bf5 0x204253ec0a3145e 0x11444c4a91808a)) (q (w 0x1143d24a959156 0xbf41d14ab58f4e 0x227c022888c9573 0x2b4e2cf8a7895a3) (w 0xea41fb873f0b61 0x1cfe48c847287ef 0x227a574c02f0731 0x3ebc44d445588aa))) (q (q (w 0x306060889c95db 0x7642a681dd0245 0xd2c7728a5e8247 0x2c2e6e2862683b3) (w 0xc742a6817d19f5 0xd341c989b70b92 0x15b42b581b10322 0x36b20c8c5331f72)) (q (w 0x267c00d4b0d84ee 0xc6c1dc8ca2933f 0x348218dc5331372 0x10624dcc6770866) (w 0x11fc6854419879e 0x2ca623e8814961f 0x205218cc3190021 0x1b2444d4b2b8d86)))))) (q (q (q (q (q (w 0x2b543e44b3b9bba 0x34825b2c8871132 0xa3a24dc67b0936 0x3b9233dc5f1068e) (w 0x13fc563846b0c8e 0xa2438b4ba7868e 0x1e9404987a69763 0x11fc1a089ba979b)) (q (w 0x2fae323894a97cb 0x196c43a847f1285 0x12ec25580109287 0x17943208e069897) (w 0x66c4b44c7b9aca 0x131462d4c818ade 0x37744394c5b8962 0xd1c2b74c879106))) (q (q (w 0x185c6304c958bce 0x407c101804b06fe 0x258a64bc5331586 0x1b2449f4be797ce) (w 0x32be4cc8794993b 0x32f653d8df90fb9 0x2072663c2590145 0x1214135837f079a)) (q (w 0xd0465e8899170e 0xf5c08b881c99df 0x6743aa856f1596 0xd04677806900da) (w 0x12143288b870852 0x22aa40eccbd1132 0x964051881d092a 0x8c40658248903b)))) (q (q (q (w 0x207640e882499df 0x342e12c89f50145 0x287e0a78285143d 0x60c68cce8f034d) (w 0x8944788a1f04a6 0x287e12c80a31bba 0x314412814f01d6 0x135626a8f549a7f)) (q (w 0x35162538ac71829 0x30546b4c0f5199d 0x19446a286d1095a 0x112c602800b001a) (w 0x22642238441103a 0x32244784c15997a 0x351612c80a31bba 0x25da6b7c5a11d31))) (q (q (w 0x361e47886d10516 0x30544558d451049 0x32ba60ac8eb1192 0x20940ce8d870112) (w 0x2b3c2fe8ac307b2 0x17240d881d518c2 0x159c2a686910e72 0x22640628c150a66)) (q (w 0x24fc47583b3197a 0xf6665e8899088e 0x24fc53a8d0b1049 0x226422383d90c02) (w 0x18442a643d9997a 0x32f406285330ace 0x1cdc72782d68acf 0x1a142d685ab0cce))))) (q (q (q (q (w 0xef414280031cca 0x53c05b87b92076 0x301441282590146 0x22ec53a85671192) (w 0x238c3008ffb127e 0x112c2208447103a 0x159e1ec8cbd1132 0x1b44348c4b712a9)) (q (w 0x130c4aa4acf8cfe 0x32f444c8acf11e2 0x24fc53d856707b2 0xf6665e8899088e) (w 0x19446788d3f1175 0x32f444c8a091156 0x142c1eb856e8acf 0x10a43288c750696))) (q (q (w 0x11e42b385190932 0x1ee24aaccbd1132 0x25543aa80c9153e 0x9fc26985191176) (w 0x314692881d100e 0x11e41ec901b0ace 0x22ea13fccbd1132 0x344c2698519153e)) (q (w 0x207406c8cd8903b 0x34c05180cf0f72 0x159c1ec901b04fe 0x2d82067ccbd1132) (w 0x22ec56384a70966 0x22642148479019e 0x3dcc05140cf997a 0x22ac0a1882504b2)))) (q (q (q (w 0x32f444c8977019e 0x32f40628a1e84ff 0x9fc45d80eb029e 0x33e41280cf1156) (w 0x41a13fcec30add 0xab41298db7007e 0x53c07580031bda 0x155405d80af044a)) (q (w 0x1c5a01fc0eb19b6 0x53c0018949204a 0x331a1ecc14f17ea 0x3dbc1bf4567807e) (w 0x25561be856f103b 0x1f2a4bbc2af0f91 0x173469b4a1f8126 0x279e4f38ac294f7))) (q (q (w 0x14144f0826d13a5 0x19d41198d2084db 0x19d409282688ceb 0x2a6c0068431063a) (w 0x11fc53d856e824b 0x3f7253dc6510682 0x148c5854acf801a 0x148e49f85330ca2)) (q (w 0x2c2e0d885fd1f71 0x2bda501ca031a49 0x3642cc4af795ce 0x282a2ccc46f0ade) (w 0x2fac6684c15855e 0xbe44084caf88fe 0x130c3d34cbd901e 0x34fe20583809a17))))))) (q (q (q (q (q (q (w 0x24fc36489e91029 0x3344323846909a6 0x3f44328834104b2 0x13bc4084d4584b2) (w 0x96440980a304b2 0x325c07c44ef8146 0x312c75182ea992f 0x361e78c8c469897)) (q (w 0x35144b982591cf1 0x351606780a31562 0x351264bcc971891 0x24fc12c84ef1656) (w 0x27ac23444ef8146 0xd0412c8cd10c8e 0x82404549eb8ca2 0x22a104cc830bfa))) (q (q (w 0x15bc70889ff0402 0xedc02480710412 0x361c659837f192e 0x12945d3851f0a42) (w 0x27ac40a8ffb1506 0xd04657864708d2 0x24fc12c84ef19a2 0x317a104c0a30ca2)) (q (w 0x129c00b43b781d6 0x6a277c2090966 0x3fec2778759094e 0x28c10489330966) (w 0xf6c03e819289df 0x1c428c894d0ade 0x3a843c4893f04b2 0xfec1bf890f019e)))) (q (q (q (w 0x25342b7407d867a 0xcf41bf807d0096 0x1e2449984ef07f6 0x82448780cf1d42) (w 0x341c7d3404b8146 0x4203ec40707f6 0xbb480f84b3067a 0x10ac216807d15ee)) (q (w 0x3fec717804b0c8e 0x82405182590ca2 0x1f67b682dc8097 0x22d44528aa90fad) (w 0x92413a8fc300fa 0xebc1c080590062 0x407c19e801100d6 0x191c325825905da))) (q (q (w 0x110c21684290856 0xdf2035ce2f0882 0x3e0a03ec34515ce 0x364c28944078022) (w 0x2bf43d44443829e 0x130422184ef8f12 0x3cb436080cf080e 0x1f480f806b067a)) (q (w 0x10ac214842d0882 0x194449f82590c8e 0x1d9c50a8aee80d7 0x2a9c61a84438eda) (w 0xbaa28fc325089a 0x340a221c3250886 0x110c00d849f01ee 0xd041a2851f0616))))) (q (q (q (q (w 0x147e0358933067a 0x6c15783d70b31 0x204c5c384990f7e 0x2a9c185865104b2) (w 0xd5e1ab88228a43 0x60207bc44f01ed 0x47c0c98cef0362 0x1aec2f88be10ade)) (q (w 0x127c00d8e09019e 0x2aec29080f70dce 0x4c55380cb0616 0x147c035893f04b2) (w 0x28c12c8efe81ef 0x15bc40e8b0e823f 0x2e1c63a80490932 0x9644098531195e))) (q (q (w 0x1ac08f86511266 0x82402580f70a3e 0x28c12c88150146 0x14c4aa404b8096) (w 0x3bfc409406b8092 0x208a08fc81501ef 0x206c409881f07b2 0x82635586428303)) (q (w 0xd5c228809f0f35 0x12d436184b704b2 0x5c61943d9927e 0x127e78e879a88a3) (w 0xf6428fca531029 0x90c24d452184b2 0x40346508e590386 0x258429985e90c22)))) (q (q (q (w 0x208c1ab89288937 0x24fc36080cf0b33 0x96402585211e5a 0x134c09845218146) (w 0x204c72f83470a26 0x33c12c814f1c12 0x2c52321c93f0d82 0x3ee41e581b11452)) (q (w 0x11321e5c5e70ad6 0x191c1248c050076 0x24a413a83cb0c92 0xf6432187891b8e) (w 0x1b04067865104b2 0x179c24d403b927e 0x24fc01d88151956 0x3d6201dc3d904b2))) (q (q (w 0x24fc4db86d11b62 0x47408f43cb8a66 0xf2c2b984510882 0x130401d86d104b2) (w 0xf6426180d1095e 0x474540811e823b 0x4761ec80d104b2 0x114408e867b01ed)) (q (w 0x34401d83cb0ae6 0xf6426184af0982 0xf6412c881504b2 0x204c6b38814823b) (w 0x333c7ee8c04823f 0x474067811f0852 0xec1e5857308a2 0x130c06884af0982)))))) (q (q (q (q (q (w 0x96432883d90a42 0x207a01dc04b0146 0x204440b8823052a 0x12ac228411d901e) (w 0x114208fc4bb1d46 0x30dc3df43cb8036 0x3c0c74943d98ef2 0x33a220c5330322)) (q (w 0x204c411890f1cf2 0x29c440a44519fa2 0x12c407881f08a2 0x114605182590076) (w 0x11aa24dc259101d 0xc6469245219dca 0x278c62b864382fa 0x8c407a467b9b62))) (q (q (w 0x19ec1a584670d52 0x194462086ab0a42 0x14cc49f82591c5e 0x1a9c7528fb88a43) (w 0x376411884311a42 0x38bc17e86430eb2 0x194412c8ba7127e 0x3ee233dc533196a)) (q (w 0x3484752867d0376 0x1d647498231072e 0x19f632885590a66 0x15341cb8b0b0b91) (w 0x119c33e817d0c86 0x15645d38cb50cf6 0x194429985210da2 0x114408e893f04b2)))) (q (q (q (w 0x28c12c804b0076 0x964025851e8077 0xec051893f0d92 0x12e2fd87be8077) (w 0x33c12c8ffb102a 0x28c01d893f0d82 0x4760718dae8077 0x14cc6b2894d019d)) (q (w 0x5f4366852282fb 0xec2448d6b0f12 0x11462998a0282fb 0x34842f98ea50ab1) (w 0x10d4228817b0486 0x4c5c98441072e 0x194429982591ab6 0x12a43468ec0886b))) (q (q (w 0xc746928ca30486 0x4c00584350972 0x96432885331ab6 0x90c7e881908487) (w 0x1224051865104b2 0x20520bec17d0076 0xec2438191998e 0x11f455d417d82fa)) (q (w 0x5f601d80a302fa 0x28c12c8b290075 0x121c24d80a28487 0x28c5588e970076) (w 0x10d46638816886b 0x5f6121817d0322 0xa941588c7b019d 0x28c0be898e8323))))) (q (q (q (q (w 0x17c428389b082fb 0x8b407986f28487 0x2aea079c0030c6a 0xec051817d0906) (w 0x10d66638eff02fb 0x1efa220c9850075 0xd2c5618183152e 0xec21a84410912)) (q (w 0x119e0be83550a1a 0x118c175827311c9 0x190c2338c4508be 0x19440e1822f1482) (w 0x128c05189610a66 0xec21a84410912 0x32ac2f483550a1a 0xc74692427382fa))) (q (q (w 0x9cc007815d147a 0x9ce1aa84350882 0x144c27080f10721 0x53c158880112ea) (w 0x205c40d88231022 0x11040be800304e6 0x1d041c84273886a 0xef422fc0f10883)) (q (w 0x271472f881b12ea 0x1314258814f0562 0x5f400182730d8e 0x13440be4273886a) (w 0x5f413984d0886b 0x33c42d843484e7 0x9ce663817d04e6 0x25a221accc70869)))) (q (q (q (w 0x14142838e5f1c2a 0xa940a78d271026 0x17943608cc704e6 0x10d40be8c1709a6) (w 0x101e00b8406886b 0x10d41634463933e 0x39bc58e427384e6 0x5f40a780030aaa)) (q (w 0xc39d870701d6 0x33b465f87411036 0x204c0be814f01d6 0x208c49c80ce858f) (w 0x32ac6b58d650b9a 0x1e6c1aa8ca90a66 0x11e4408817d04e6 0x53c528803b058e))) (q (q (w 0x2bf43d3427382fa 0x331c13942c79152 0x2864663881084e7 0x10d601d8273198e) (w 0xec233cca71025 0x11fc452449b84e6 0x11fc441451f90fe 0x305c40f452192e6)) (q (w 0x27a4067856709a6 0x126c0be84351ce6 0x60221ac0a304b2 0x19fc300814f187a) (w 0x964227817d086a 0x11e443941818146 0x331c24d4435890a 0x11fc44341818302)))))))) (q (q (q (q (q (q (q (w 0x126a291c43510e2 0x60421b85210126 0x28c12c803b04e6 0x5f42b38a368303) (w 0xec13981810a46 0x148c0be8c8d0f8e 0xee01d82730302 0x5f629084851105)) (q (w 0x31445e684b10795 0x89448382750506 0x12641e541818076 0x60224dcc5104e7) (w 0x29cc2e341818be2 0x32ac555890704ea 0xec11286510302 0x3bb20c0c6010d76))) (q (q (w 0xa0c62887a30962 0x11fc121890704ea 0x10d411286510302 0xec11b81590a46) (w 0x3bb221ac0cf0d76 0x1b7c23085051902 0x11862f286bb08fe 0x11840a78b4f0f95)) (q (w 0x10d428f8c1704b6 0x8dc0ac8523017e 0x226a21ac0cf0076 0x56433f8c87090e) (w 0x250a230c03b046e 0x155421a846108fa 0x3c3429144358cfe 0x11fc01d823702b2)))) (q (q (q (w 0x147e3378d2488c3 0x11840ac883b0869 0x272221ac03b046e 0x2d0c0738db703ca) (w 0x53c1588d2f132a 0x89400185551826 0x8dc0ac889d017e 0x7c46e144618076)) (q (w 0x2974443452183ca 0x227421a889b0906 0x148e01d823702b2 0x226c3d383b719b1) (w 0xec11b81590906 0x143429145598986 0x10d41aa85590912 0x56433788868a47))) (q (q (w 0x34922acc03b046e 0x221c05f8559150e 0x148c01d823702b2 0x65c77c81928ab3) (w 0x64e1e985f51586 0x328c6928bef0b86 0x32ac22384ad097e 0x5642ac84831136)) (q (w 0x111e291803b046e 0x64e01d82370325 0x148e21586731995 0x148c72c85c117dd) (w 0x10b433a4235846a 0x15663d7886c8a47 0x17ce25884c50795 0x23e44c480e70ab1))))) (q (q (q (q (w 0x29c44494559829e 0x144c27085590c87 0x2a6c77380cf029e 0x29f46a08533086a) (w 0x11e401d82370be6 0x8dc12d4559888e 0x156433dc03b0ce7 0x10d41aa8d6a8ab3)) (q (w 0x222233ec44708f2 0x19f42ac868d9e16 0xec223847d08f2 0x17f413683ca8ab3) (w 0x194467d8fb90b82 0x6d4299803b046e 0x26243d446a78376 0x17f465585f30dcf))) (q (q (w 0x11f401d865104da 0x19f42ac81bb0a66 0x10c433a426d888e 0x1144651817905d2) (w 0x2bcc13683cb0b82 0x350422385590d4e 0x279c067426d8cfa 0x111c23c847d12e2)) (q (w 0x9b61368db10076 0x3e322acc2770381 0x62416b870504ee 0x27342908d2f01ce) (w 0xec2aa814f0562 0x222c21a8585111e 0x11f423c888904da 0x111c23c8893088e)))) (q (q (q (w 0x17064e6803a8313 0x11e44c48c5b0f49 0x17040c18c950076 0x10d20c4c4470312) (w 0x170601d818914ba 0x17044568a8b0f9d 0x624136844708fa 0x29644cd41898076)) (q (w 0x266a2e0c0e70dba 0x1774351467580c2 0x170460d873b0e22 0x374158814f0006) (w 0xa0452e88bf0282 0x8f447c897504ee 0x2fc112814f0562 0x2d0c0738db68283))) (q (q (w 0x11f478545c19a5e 0xea2eec03b088e 0x1f3a21ac43514ba 0x12c43d58145169e) (w 0x10d47788c51178e 0x9b401d80bf0bba 0x62406786bb0486 0x3362136c651088e)) (q (w 0x10d662d87a51716 0x62406786bb0486 0x9b423e88890ca2 0x62601d844708f2) (w 0x90e4e685210b81 0x155479780cf0562 0x3cb444985850006 0x2f3c01d86750312)))))) (q (q (q (q (q (w 0x191c4f28a7a84db 0xd0479789bb019e 0x14dc112826d10e2 0xec11b8159110e) (w 0x24fa136c1891e5a 0x9d463644478312 0x9b6261826c8a43 0x170625684bf0795)) (q (w 0x90a2eec9890f4d 0xac400185850cea 0x24bc6218b868487 0x26243d982430f46) (w 0x33c2ee814f0aaa 0x3cb413684470d76 0xec11b81590312 0x90c4c487a48487))) (q (q (w 0x2222121c03b04da 0x9b61218189193a 0x111c36489891f6d 0x90e01d824304da) (w 0x14cc136c4fb0b81 0x1b2459d88ad0852 0x3cb401d8237088e 0x262401d45dd8312)) (q (w 0x19f426187aa8cfb 0x12b45878bee8d4f 0xc444e3836f0326 0xec11b8159014a) (w 0x8d20c9ca9b0a66 0x17f41a681bb0026 0x1d9a009c5332032 0x33940e1818f0a46)))) (q (q (q (w 0x56432880130bea 0x3cb4717803b046e 0x3d1454d85330312 0x10a413640138326) (w 0x14cc655825b0026 0x177422386bb0d4e 0x624796803b046e 0x64e5a987c88027)) (q (w 0x32ac2e68f2f019e 0x222c0c48c9d1112 0x3b0a009c2430026 0xd1c81b8ac301b2) (w 0x6ee0c4803b044a 0x10dc092866f08a1 0x95c6418fe50eb2 0x4c65581bb2032))) (q (q (w 0x2bcc29986511e5e 0x3cb401d823704b6 0xec009851f0312 0x7040f18ce4824b) (w 0x39c4d785550306 0x3d4c48388f904ee 0x494450814f0562 0x19442998f2f019e)) (q (w 0x3cb411b8159044a 0x4c01d80bf0312 0x4942308012824b 0x5644528181019e) (w 0x624796803b046e 0x1f1a0c0c013086e 0x2fac5f241bb9516 0x49421b81891e5a))))) (q (q (q (q (w 0x1aec47c80d90302 0x4c01d814f088e 0x1aec06781410376 0x494009803b088e) (w 0x111c3648f0a824b 0x4e092803b0026 0xf3c6308bfd0795 0xdbc0c6837f0c2e)) (q (w 0x34ec5da8269091a 0x221a092c93f0682 0xedc47c8889007e 0x3b9c2658123025a) (w 0x26e4053809d0466 0x19444db83cb0622 0x1a9449681250026 0xdbc57585331882))) (q (q (w 0xec11b893f04b6 0x358465140a79c5e 0x96c1b780a7061a 0x4c368803b046e) (w 0x142465140a7927e 0x8dc12d836f127e 0x185c07c41238076 0x8cc4cf40f986da)) (q (w 0x640c0ceab0283 0x3e457b837f0886 0xdbc7758e5b0246 0x29c3ab812b04b6) (w 0x1944299893f024a 0xb1a053c03b046e 0x4c25784ef1c12 0xb1a07cc7ff019e)))) (q (q (q (w 0xd0407c4123948a 0x67430b837e81f3 0x96c07c89450ae2 0x194449f803b046e) (w 0x62672b889a81f3 0xd8c3d341bb8076 0x6ec01f88a90f96 0x8dc80c8bfd095e)) (q (w 0x3e432880130076 0x6ee4ea88a881f3 0x1e2411aca250f51 0x12bc121c1bb0ace) (w 0x89411b825b04af 0x3e41a080130076 0x6c00680a70646 0x1134122899081f3))) (q (q (w 0x226a122c4330ca2 0x221a136c8891af6 0x25cc01f827793ee 0x2c3a163c0130076) (w 0x9b21b7cc8b033a 0x96c1b782c7858e 0x9141b7c03b046e 0x194400d814101f2)) (q (w 0x506163803a81f3 0x9160a0834117f9 0x10ce4a286171891 0x1b442198341058d) (w 0xdbc1918011048a 0xec49f80a70026 0xec1128242848b 0x4421589310026))))))) (q (q (q (q (q (q (w 0x3e41a083450886 0x91401d823704b6 0x6746868ebe8487 0x90c7f98571031e) (w 0x8dc07c825b048a 0x311207cc6510076 0x24b4368424395ee 0x194449f80f90256)) (q (w 0x338c3e640f98026 0xec6e38bfd019e 0x134c1ee83cd0a22 0x5041a084691892) (w 0x3e432380a70ca2 0x8941eb827e814f 0x11a44a580d90076 0x3722122c6510682))) (q (q (w 0xd0423482450932 0x95a13fc6470ca2 0x96c009803b044a 0x8dc6e480a704fe) (w 0x8d2053c0f90076 0xec11281bb0ace 0xa1416c41bb8026 0xec01f8783029e)) (q (w 0x8d480e8784846b 0xe241e686b9054a 0x17c42b7819d06fe 0xec11b825b0da2) (w 0x24fc32886410026 0x3e4053833d04fe 0xff42a142358c02 0x229212bc33d1dbe)))) (q (q (q (w 0x96c12b88b50ace 0x3e413f803b046e 0x4c3c48235014e 0x3e60098788814f) (w 0x8d6645819d04d5 0x95e18583af1965 0x27409186a9019d 0x10b408b80ab0192)) (q (w 0x67403685710886 0x1f464f893f0026 0x29c11a81410616 0x53c4d4407d8ca2) (w 0x102c01f8783114a 0xc2c03e83810812 0x29c01d82350282 0x13040dd403f81f2))) (q (q (w 0x3e4053825700fb 0x15bc355850a813b 0xd041358469033a 0x1944323809d0282) (w 0x24fc05383970726 0x1bc69f403f807e 0x1ffc4cc88b4813b 0xec1428d2f019e)) (q (w 0x9b4185809d0f0a 0x3ac07c80a70076 0x29c11a803f1136 0x674104856e807f) (w 0x29c1a0826b08d2 0xfc328893f0c8e 0xfc03e8140807f 0xfe33d80f9014e))))) (q (q (q (q (w 0xec3f38d7b0f91 0x1f4484888680fb 0x4c3c4803b050a 0x12dc69887a680fb) (w 0xfc48780cf1312 0xf2a03ec07d0076 0x95c21482451ff6 0x29ea04ec03f094a)) (q (w 0x26ec067819d0c8e 0x8dc7fd890f04b6 0x49404e8c3f0076 0xd0401f84a51b0e) (w 0x3cac22b403f80fa 0xf14384825080fb 0x8942aa845908ae 0x276075803b06aa))) (q (q (w 0x5f423f848504ed 0xec1aa8013007e 0x3ac04e8252814f 0x27601d8225014e) (w 0x107444485671021 0x1214243809d014e 0x2843cc403f807e 0x1aa435581151a26)) (q (w 0x14cc18d8cab127e 0x180421484790026 0x184424e8e58813b 0x32ac2518af30ea6) (w 0x4c40285331e8a 0xec11b825b127e 0x35a481d40a188f2 0x11e4328800d0016)))) (q (q (q (w 0x36476d400d8852 0x3243a98a5f0fb6 0x4c01f8c050156 0x29e006842908f2) (w 0x284474809d0da1 0x4c23c80a7127e 0x4c35a409d8a1a 0x27400988970076)) (q (w 0xea04ec0130f6e 0x6a050c09d13ee 0x3bca053c49d0982 0xbac1ca839f1a6e) (w 0x10a42e680a70eb2 0x38bc308900c814f 0x398c1dc8e5881f3 0x3e4053801d093a))) (q (q (w 0x10a47a28a0909f6 0x2bcc299865108f2 0x1aa41198ee681f3 0x184474986d10b8a) (w 0x385c2a641158a66 0x1d3c21881150247 0x2bcc01f803b044a 0x45600985330fda)) (q (w 0x15a46d88bfd0631 0xcc3088bc90da2 0x5e469284510a9a 0x4c328893f022a) (w 0x20404441158a66 0x75410a80818f02 0x224c20c85c905ba 0x64416b41258a1a)))))) (q (q (q (q (q (w 0xd4019865f024a 0x5e469284510a9a 0xec142814f0026 0xd601f8cab0a66) (w 0x128c72d85b70301 0x68c04041258a66 0x11441d8820b042a 0x224c749873905ba)) (q (w 0x53c0098651024a 0xfc3f68cab0a66 0xd40918af30e9e 0x89457980f9022a) (w 0xec14280a10a1a 0x96c6558533013a 0xd633e803b046e 0x2064bb8add0075))) (q (q (w 0x45623c87ff0fad 0x4543e78c890075 0x27415882af019e 0x28401a808115ba) (w 0xd601d867d013a 0x4c3c489970075 0x20448780ce8103 0x2424444408188fa)) (q (w 0x2860c18cea813b 0x22b401f8e4110e9 0x4c3c4803b050a 0x3468d8c04822b) (w 0x45444484790852 0x89404087a9050a 0xec0098789007e 0x3e40ec80a68103)))) (q (q (q (w 0x194423c8429001a 0x36c4620809d0a66 0x1ea43f880810a66 0x4c3c4803b050a) (w 0x3449480ce801b 0xec0098789050a 0x2a0c4cb80ce801b 0xd43c4800d0076)) (q (w 0x22a2006c67d0026 0x221c01d801313ee 0x19f43d384b7001a 0x30543e54035801a) (w 0x4c454803b029e 0x3600680351136 0x28aa01ac28518d9 0x41c081805d17e6))) (q (q (w 0x155407582250006 0x33a040c03b001a 0xec241890f006a 0xd468a8870806b) (w 0xd6006803f0076 0xfc43a85670019 0x2044078081006a 0x159c3df4035807e)) (q (w 0xd601a813b001a 0x19443618cf10f91 0x34c448480cf0f9a 0xec01a82850fce) (w 0x1f9c3e4400d801a 0xee3f387c6806b 0x36009800d0f11 0x28a009cc850f95))))) (q (q (q (q (w 0x21ca01fc25913ee 0x33c4438847d1af6 0x1b0c32782590146 0x35ec13b4081921e) (w 0x9640518cf11506 0x3cbc3c486c30c9e 0x9dc01a8081090e 0x2a0c2438f2f0f12)) (q (w 0x193c67882590146 0x1eb2040c6c30102 0x3467a8b19126a 0x27612c87890146) (w 0x1ee412c8a3f0145 0x2763c48081013a 0x20404e895b11d5 0x23aa04ec78909a6))) (q (q (w 0x29e3c480810f3a 0x2d640f98d7b1131 0x14644eb40cf8102 0x331c64488c9019e) (w 0x33e0408789014e 0x262c05f84b71119 0x331c14280cf19ea 0x29c04e8789001a)) (q (w 0x3467a8878813b 0x1e24040809d110a 0x3b54442409d814e 0x204006887910fe) (w 0x3b5444f40a789a6 0x33e26988a51156 0x24c25a8d311131 0x19840518653019e)))) (q (q (q (w 0x1b24053848704b2 0x276040800d013a 0x12d46b6851b12fd 0x346da86610c76) (w 0x1e22053c6cd090e 0x2d9404e80a7007e 0x335404080a70f12 0x172c65d403f813a)) (q (w 0x260a067c1fd0362 0x1044313858b034a 0x3e406785fe81f3 0xf4425980691092) (w 0xfc504807b0592 0x2040068487014e 0x1f1a01fc09d0d9a 0x221412c80a319c6))) (q (q (w 0x1f1a01fc03f0102 0x1ee6638225190a 0x331a04ec9970f11 0x27dc3c440a79af6) (w 0x96425480a3019f 0x394c253889901f3 0x20403d84870702 0x394c1b68ac8822b)) (q (w 0x3e41d98b608247 0x194c091837f0676 0x22aa07cc899090e 0x226407c80a7814e) (w 0x3e608a808100f6 0x129c25a844516c1 0x121c366841110be 0x49625a87888247))))))))) (q (q (q (q (q (q (q (q (w 0x23ac00688d51afa 0xc2c18888c90246 0x1ec08a82f101f2 0x2fc07f40f98102) (w 0x10c423680a301b2 0xfc053865304b2 0x1a43aa8059090e 0x1bc3ca814b00da)) (q (w 0x29e040807b01f2 0x3640758d131155 0x12dc3dc80b701fe 0x29c44c82590146) (w 0x16403787950296 0x20403d803f01f2 0x262425e8bcc807f 0x33c36486610ca6))) (q (q (w 0x206663807b090e 0x29e12c8d310145 0x275c3668cf51125 0x221c32985f70f12) (w 0x34040888d014e 0x1ee01f807b090e 0x4012040c1430915 0x1ec01f8259096e)) (q (w 0x1c2a01fc07b024a 0x394203dc3cb1a0e 0x29e204830d1c6a 0x1f02067cf171029) (w 0x12ec72f40f9854e 0x3fe23e82710956 0x1efa08ac6571061 0x48e40d880b01c2)))) (q (q (q (w 0x49632984291f99 0x138c5c2805b0e75 0x145c0708b351696 0x277202dc13b0a26) (w 0x50635786250cc6 0x41c37a8eb500b5 0x2ffa02dc13b01c6 0x14ec170417d8276)) (q (w 0x60620e82ab0d02 0x604317835904a5 0x248c0768ab30052 0x309a076c0831a9e) (w 0x2d438a412f825e 0x6140c3851c8303 0x676091880e8323 0x20820d2c3010379))) (q (q (w 0x20820ddc819001a 0x6f624384811522 0xc941b68f8f1275 0x3744565853083b3) (w 0x373a0f9c429022e 0x329418581f30092 0x11dc5ab86571cbe 0x7ce23b8bfd0852)) (q (w 0x2d3a104c0e31221 0xabc41342338156 0x9160558208846b 0xa14068c0d10145) (w 0x3fa12bc67f06ae 0x12e472f40ff82a6 0x17b468f86b084b3 0x20446ca819c84b7))))) (q (q (q (q (w 0x91612287be833b 0x67423c8429022e 0x6745198824833b 0x64454e419d9046) (w 0x29b4635426b969e 0x1efc5e0826a84db 0x3440c881b1016 0x207c0a7826b987a)) (q (w 0x6764088823033a 0x10a408b82571699 0x3dc411819d08f2 0x206c40580e0833b) (w 0x95e40787bf1022 0x20946ca826b103d 0x208c40882570096 0x377c298425794d6))) (q (q (w 0x397c1a1867713c6 0x2d5c18981f30a6a 0xd3a135c4291aa2 0x294a138c39b0a0a) (w 0x406c135847918ba 0x914329825708f2 0x20920cec00d033a 0x6760ce804b8096)) (q (w 0x422118c2310145 0x67407b4245829e 0x9ae78282da84af 0x9de46f8155111d) (w 0x9fe19585810d35 0x38e2155c0931cd5 0x39b2163c143016e 0x410416e8a5b038a)))) (q (q (q (w 0xa6405141c58502 0x5c60b880a28533 0x352124c2490145 0x33405140d5846e) (w 0x31e06380a2819b 0x28a065c0cb0145 0x5d405140d381a6 0xb6649580a282eb)) (q (w 0x28a117c22f0145 0x5dc05142938526 0x5ee0bd80a282ef 0x28a0bfc23702fd) (w 0x29a4051429d853a 0xa6e14d80a285c3 0x28a180c5730145 0x2e5c051431b9266))) (q (q (w 0xd6661880a2869f 0x21921b6cd3d0145 0x30e4051436f846e 0xe5e61a80a28713) (w 0x28a1cdc2370eb9 0x259c05143b19cc2 0x102e11b8a2e87a3 0x56220ccee30145)) (q (w 0x13240514159846e 0xa8611b82a08867 0x28a222c2371819 0x8dc0cc4447954e) (w 0x114611b853c8333 0x28a230cd890145 0x326c05144879a2e 0x123611b8e9e8917)))))) (q (q (q (q (q (w 0x290a24ece310145 0x8dc1b144c9846e 0x40611b810086c7 0x40ba265ccef0145) (w 0x25840514237846e 0x28e76480a289df 0x27245ae8f49013d 0x304a27dc1430562)) (q (w 0x2232284c30312f2 0x229a285c895001a 0x2e4417451195f6 0x81629982048a33) (w 0x146e29785cf0669 0x1a7c47d83c90db1 0x331436c451d8cca 0x148e6628cd28a3f))) (q (q (w 0x14c625784c10795 0x16dc31483ad0aa5 0x3b541f58c18875b 0x393229dc9070706) (w 0x182c61d826116fa 0x16344a98dfb1bb6 0x24c3e4453d8cca 0x287c3e4454382aa)) (q (w 0x1b0c32789d68acf 0x3f5c2f88ece8ad3 0x7ec6cd807a8ae7 0xf4c1c984a90a02) (w 0x1ee7eb847b0bf2 0x23b425a8e770ae6 0x4dc68441fb8ad2 0x7ec33f813c826f)))) (q (q (q (w 0x231209ec4b30902 0x1ed414588e7131a 0x4f625b81fb027a 0x7ee33c822f0c99) (w 0x1b0c2b4c64f19e1 0xfec814413d827a 0x15ce1ab8b4c87f7 0xa4c124458b8cfe)) (q (w 0x129408a4293845e 0x14042958cc307f6 0x11843238d08822b 0xddc1c0804d072e) (w 0x195c5fc458d888e 0x177613d8bb08b8b 0x8fc0c2802302ad 0x2d5a0abc22504a6))) (q (q (w 0x1f3a2fac42908ee 0x26407a45fd99c6 0x18466be88ec8bff 0x168c389872f0a35) (w 0x13cc275871d0b1e 0xfce1f988f08a37 0x3d417e883708dd 0xbf623d8fcd127a)) (q (w 0x11be4778ce30fb1 0x1c7413e858f0755 0x8fc0b3816b1316 0x338c3cb416b844a) (w 0x5ae0b580b70f72 0x5ac3ed8ce311e1 0x5ac2fe88c882d7 0x37da0b5c46f0006))))) (q (q (q (q (w 0x31b21d5c22b0cca 0x23d43dc446f9f86 0xb6413a846f0fba 0x5ac7f6885f00de) (w 0x10a406c844d05e2 0x246409285f509fe 0x354423d84b70122 0x129c00d84710132)) (q (w 0x97c25a84b30032 0x12cc253801b024a 0x132c0b2853882d7 0x2c1449442d985e2) (w 0x12d40b588d511a6 0x11ec56385f5096e 0x10a425984a70036 0x22f455088ce82d7))) (q (q (w 0xb62237c8d311aa 0x199434282751a5e 0x1f3c80a88c285b3 0x146c4b742d985b2) (w 0x231c3ed88e90582 0xb66178800305b2 0xfce46483f311d5 0xb664a882f105b2)) (q (w 0xb64462861111cd 0x1134178816b08de 0x2b1c06c80991aa2 0x6c09285f508e2) (w 0x10a423d8355089e 0x5ae25984a7096a 0x2a8446283111ac5 0x17d447388ef11da)))) (q (q (q (w 0xde46cd8ae885b3 0x10a41888d090a37 0x146e225851a8b1f 0x17d416c900907e5) (w 0x11341788e2f0b1e 0x293c2e6846f0852 0x11341898759009e 0x36431d858f0a36)) (q (w 0x11c427f8ac71f9a 0xfec48c81250bea 0x10a423d8e2f0796 0x5ac25984a7096a) (w 0x3d4024885e809f 0xcec238804f02d6 0xba41bb412588f6 0x5c7f7801105d6))) (q (q (w 0x5ac0278411024a 0x13e23d84a70966 0x1d6c37186f10b61 0x2abc37087151876) (w 0x15740c3822b0fea 0x254c2ed825504a2 0x393a092c5811686 0x1bcc3718ed317e2)) (q (w 0x5ae7128d77055a 0x43216cce6b110d 0x1414357410d8392 0xbf20e4c6570cee) (w 0xbf631f864b0462 0x211c44782350f91 0x37e04980de8627 0x2ce21f9c5a71769))))))) (q (q (q (q (q (q (w 0x2ad43da446f89a6 0x146e186903089ff 0xb5c69782630e45 0x76c0bf42638562) (w 0x3ae42a5844d006e 0x22a22c7c63b0c7a 0x16c614282831a16 0x30ea2fec1770aa5)) (q (w 0xe021c3c3870e56 0x3e46de46119db2 0x2aac0e9862081f3 0xa141878a6e83a7) (w 0x4ce09987ca861f 0x23ba30bc3af0999 0x18863da88ed130e 0x18fe40a81470a2d))) (q (q (w 0x13346e485b51cb1 0x197e4e187728ca3 0x1e12337cd590f25 0x19ba33dc7a91ab2) (w 0x19ec32f8059147e 0x10541fe8651095a 0x1641ee83af0822 0x197e188837d06ee)) (q (w 0x13342158df11a11 0xd4c052875702ca 0x197c227815511c2 0x2cdc3db466f8a1a) (w 0x2ac0f483111e86 0x12b4328467b9aa2 0x7a60f484bf0cfb 0x19ec003c145000d)))) (q (q (q (w 0x5161888d510156 0x51462780070f4d 0x2bb2003c3110cde 0x5941204145896a) (w 0x23841a980a50cdf 0x51432f88b90f52 0x3f0c0844145800e 0x2ac0bf867b80de)) (q (w 0x152c684803103b6 0xc4431d863d1d72 0xbaa31ec84900b2 0x29409580310036) (w 0x5fa052d0130a66 0x19ea095c1d10346 0x21c313467b80b2 0x14a404540878a56))) (q (q (w 0x19ec03880870c36 0x2ac095855300f2 0xb2480982eb1a46 0xf54188841119ba) (w 0x12cc31e80a506a6 0x197c0a28849094e 0xbc0808d08810f 0x21c052c31100da)) (q (w 0x152a043c1451092 0x249431d88bb15a6 0x13c2148311171e 0x4ae0d0817e8203) (w 0x1264266866f1ca1 0x2942228101028b 0x1ea40f488b91aa2 0x6860038087009e))))) (q (q (q (q (w 0x4066a880990201 0x18640e48a791175 0xdc2a9859f0c26 0x185c24c8101073e) (w 0x22e43d481a10702 0x21c6a8804f03d2 0x1e1889013000e 0x186450481c90c41)) (q (w 0x18441c085530c26 0x3544188802f006e 0x2a3c4928620810f 0x35448098087088a) (w 0x7a40a240878852 0x29c0bf4101809e 0x29e7288c5d1dd2 0x29c47681010f69))) (q (q (w 0x185c72883810062 0x7a40438499099a 0x197c188804f0682 0x9043da4031800e) (w 0x21e00388ed02ca 0x3acc0e8812b0c45 0x564601803707a6 0x12b442b85b51e82)) (q (w 0x229c32f8311010e 0x23b201bc031000e 0x1ed401b8e2d147e 0x2162003c0070622) (w 0xd5401f86cd0b1e 0x1b1c30f40378622 0xf4c01b88e10b6a 0x34759835306e6)))) (q (q (q (w 0xc4432f8031000e 0x146c42484cc800f 0x215c11b864700d2 0x2c264848d1a12) (w 0x2a4a003c311000e 0x101c1b782ed07fa 0xc61889013085a 0xde00b83fd067d)) (q (w 0x267420a81a300e1 0xbac177837d06ee 0x404c0188d090192 0x1c26084af006e) (w 0x29430840318622 0xc4400384af0062 0xdc20c8398800f 0x34242578647080e))) (q (q (w 0x111c80980d10982 0x1942018c311000e 0xe541cc83770822 0x1c223901305d6) (w 0x3eb2038c0310622 0xc6a01bc0370812 0x1c2043c4190c8e 0x1c0438311006e)) (q (w 0xc41ee863e806f 0xe7c7d68415094e 0x1c2239013010e 0x28a038c0370622) (w 0x15c03885fd0c3a 0x21c1cf8fad009a 0x10ac68484472026 0x1361888007006e)))))) (q (q (q (q (q (w 0x4246ea81470f09 0xc4026837d00b2 0x10ac68480ab094e 0xdc1cf8fad082a) (w 0x1c2239013010e 0x29ac28b40078622 0x18e201bc3dd0063 0xdc026c17702ca)) (q (w 0x15e24c86ae806f 0x277c28b814d0f29 0x184c30c805700e3 0x154c3208dc90b3e) (w 0xf7401b8eb9133a 0xc441fe8409082a 0x15e261867c806f 0x20fc0aa814d0f05))) (q (q (w 0x11dc20a80371462 0x12bc3d44037800e 0x9f40ab4087816e 0x262c4af8d7f0396) (w 0x14dc04380eb1e9a 0x2bb445c8dc71162 0x10241fe80371136 0x21e003848108ee)) (q (w 0x3ad41b88d3902d5 0x382c0758913020e 0x69c0c18a011b1a 0x5dc2fe861d0296) (w 0xc4421b8355010e 0x1e14458884f06ea 0x371c248889b082a 0x10241fe803708ee)))) (q (q (q (w 0x2052043c0070902 0x21c0038481006e 0x21e11a87cc806f 0x22e4052c8b1109e) (w 0x120423b8aed014f 0x1a47874101800e 0x11dc4ef88a88257 0x5162da859f000e)) (q (w 0x234a0a3c59f13bd 0x382c50a894f0aba 0x13740a380eb1c12 0x51608085b5028a) (w 0x382c50a88531e95 0x16c405d84dd01d6 0x17f4112895f0476 0x594080800708ee))) (q (q (w 0x51618881450aa6 0x11dc0a289811025 0x4020a2c101000e 0xf5c02b41479dfe) (w 0x12fc0eb86bd0c3e 0x1c24083110b6a 0x11dc0a3881280af 0x18ec5fb4147800e)) (q (w 0x53611a87ca8297 0x228445580571152 0xc01b800708ee 0x3f0c0834057828a) (w 0x1ccc02c815781d6 0x11dc0a582c906f6 0x4ac2998057000e 0x17ac1888037028e))))) (q (q (q (q (w 0x164037815682b3 0x36620abc057028e 0x55c1bd81a70c36 0x11dc0958159126e) (w 0x18ec0a38037000e 0xc442a985330c82 0x40464680568257 0x1a24145879682af)) (q (w 0x37240ab87db095e 0x39442a9859f0256 0x4ae188805702aa 0x4ac646804d0fb5) (w 0x15c0aa81470202 0x143c39980708257 0x337c22b83251e42 0x40401b86810c5a))) (q (q (w 0x3142a9859f01d6 0x5144788311086e 0x4ac0a3805702aa 0x234c1408b7a806f) (w 0x60c4b28a4d009a 0x281411d81ed04c2 0x257c05780bb1bda 0x3140b281550006)) (q (w 0x5dc1128437028a 0x3ac01b8147133a 0x3cdc45b403780ae 0xdc4538481009b) (w 0x1e0038477090a 0xde3498ef50535 0x348a02bcd490fb1 0xfd464c40718192)))) (q (q (q (w 0x22dc3dd8c06818b 0x32600388e70902 0x32403889311ae1 0x130c4db40718c8e) (w 0x1c18880710982 0x1f640628c0680e3 0x9ca062c00711ce 0x3ae41dc8b8f199e)) (q (w 0x10a400383110216 0x35c404c81a308ee 0x229c6a8802f1042 0xbc6b84099818a) (w 0x12cc25a8136805f 0x1c2408311005e 0x3562017c099116e 0x111c03887b500b2))) (q (q (w 0x22dc2408311005e 0x1d62017cc070132 0x1c6a883890196 0x1124435886680e3) (w 0x92426580a301a6 0xee42e48d3303aa 0x112456088668133 0x3d0412484cb01a6)) (q (w 0x267432480990d2a 0x1c18881770bfa 0x253a017c821005e 0x37c273409989ba) (w 0x3160d282d68147 0x125a064c4b7093d 0x2adc660810703ce 0x2b40a18b771a96)))))))) (q (q (q (q (q (q (w 0x13c407880b1036 0x1e6a080c4b51046 0x3640648101096e 0x12d425b85988193) (w 0x3260648777104a 0x1efa080c6c519fd 0x4ae405881b046a 0x28e06488130146)) (q (w 0x3de4193807f1349 0x367c27882c30576 0x1fe5728da102de 0x3c9a064ccad1349) (w 0x10437241378146 0x51e0bd8248828b 0x2a7a0abc4e516c5 0x199c28b877b0782))) (q (q (w 0x1b7c73a41598d0a 0x208c09b881309a2 0x28c40a880f0256 0x5ae05188150096) (w 0x7cc0b7c4ad1231 0x4ac41184bf0fbe 0x4de09b881302d6 0x209405185fb1029)) (q (w 0x36d2051c7bf026e 0x4de051882108f2 0x139409b8ed1103d 0x28c410800d1032) (w 0x333441241378f7e 0x208425a8815026e 0x194c4a041378146 0x67423c80ce82d7)))) (q (q (q (w 0x5ee0518821026e 0xd5c0bd89291045 0x20840ce8815096e 0x3c5a09bc1370146) (w 0x4dc4098ad50906 0x12d441180a31042 0x4dc07b40a38f7e 0xb52051c0a3102a)) (q (w 0x3de109860b039e 0x208a09bcb5f12c5 0x2964084412b8256 0x5fe15a8df482f7) (w 0x11ec05983fb0485 0xd0432c8533094a 0x6761f086088167 0x13ea0d0c00d04bd))) (q (q (w 0xd920d1c14314ee 0xb5a0d2c2f307ce 0x13cc1c841cb95b2 0x1cbc19a41d189d6) (w 0x2f7434f870d0c56 0x7a609f876083af 0x206c28c41ed920a 0x397c1de80a31022)) (q (w 0x162c41184b90952 0x4aa0f9c79b101e 0x176c4a9412b897a 0x7ce09581f2846f) (w 0x10e4d78043123d 0x7a626c84e303d1 0x20440f981231029 0x3fa2091c80f0146))))) (q (q (q (q (w 0x22420f9c43f074e 0x47454e8ce1010a 0x7cc05880bd0f7e 0x206c0a785130782) (w 0x204409183551016 0x922018c0310146 0x39e4067423b9496 0x37c02281bd1042)) (q (w 0x205409180a31022 0x335412f40cf8062 0x33c4098031102a 0x6f4546881e837b) (w 0x204c05988190cca 0x48c0188815019e 0x36468887be8167 0x12a43cd8e5f08e2))) (q (q (w 0x2cc41184bd0972 0x33c40980a31022 0x2ce0918031102a 0x2cc4128a8304bd) (w 0xc440a80cf1026 0x399429f8a6e8167 0x131472f4123850a 0x9062a38256837b)) (q (w 0x2f545c18b351709 0x202c40d8eef0a2e 0x206429780a31022 0x6f2121c0b3102e) (w 0x30a40f441bd8dbe 0x2b8440c82431dde 0xd54059851309a6 0x17ec412814f0c02)))) (q (q (q (w 0x206c40582411042 0x6f625881bc83d3 0x17ec41281e91046 0x12f440a41e98f7e) (w 0x17740e8424183d2 0x7ac40082d70d42 0x4e433289ab12a6 0x205c405881b056e)) (q (w 0x208c05188110166 0x7463df88250482 0x7ae48c85eb051d 0x1b1425d84ab1cbe) (w 0x7a440a847b03a2 0x24643f941d18fbe 0x28c3ef84bb0956 0x308a0f4c47b0166))) (q (q (w 0x12a440c88230aee 0x104c1fd8f6d094a 0x2cc40b81e907ba 0xa720f4c1d1103e) (w 0x744283849b0ce6 0x9060f4881504ae 0x76c121c0ab0491 0x307c2e386730876)) (q (w 0x242c14f8fed0836 0x365c5a4820707a6 0x119c35d824113a6 0x2cc3ef800d04ae) (w 0x20540e88355089e 0x97c051881103d2 0xb740f38b2483a3 0x12a0edc14f1eb6)))))) (q (q (q (q (q (w 0x7a440a404b83a2 0x30c284404b8096 0x12c538880e83a3 0x208c2d08fbc83d3) (w 0x7a440a847d0bee 0x203c40b80a31022 0x2cc00688190ca6 0x7a679c88210096)) (q (w 0x7a440f81bd04ad 0x7a40de881e8483 0x97e3a58a1c837b 0x9c0b686fd0e1e) (w 0x200421f87d50512 0x6f4411812314de 0x9044108f3317f6 0x205c65e880b1036))) (q (q (w 0x2044025880f0166 0x8e463341238146 0x2fec21f8391004e 0x3ccc2d585ad0faa) (w 0x20844ef89291446 0x202c40d882304ae 0x203c0598817197a 0x1b5a0dec0a31022)) (q (w 0x69437e836b0082 0x10845c0816d17aa 0x27040e781a5804e 0x2fec4ed8a230faa) (w 0x73e0e78abc8483 0x90633f8241087d 0x90412bce290fa9 0x2e045ea8a848483)))) (q (q (q (w 0x20340b389db1446 0x2cc40b8bfb1016 0x27020b3c0a31022 0x276c511843f034a) (w 0x1f540e6867f17f6 0x3ccc12081671d62 0x2cc40b8cbd1016 0x28c408880f03d2)) (q (w 0x48c41281bd0cfe 0x32f42a241678096 0x205c2bd852f0146 0x2064025880f0166) (w 0x6960b38821001a 0x167c34b86450475 0x204465e829d1f9e 0x7a440f86c70146))) (q (q (w 0x2cc40b857b037a 0x3440c804b101e 0x48c41281671042 0x2954408412382ca) (w 0x32f40d281230146 0x12c05988170146 0x59e25e88228247 0x12c65e871d0b56)) (q (w 0x205405988170146 0x3fc1ec41a58246 0x69441080ff8d9a 0x12c40781a11032) (w 0x48c40a81e9103e 0x3ccc2bd81ba8343 0x69640780b3102e 0x7a440f80ff101d))))) (q (q (w 0x3fe0258123102a 0x6ee05e8fdb1c85 0x6f67538f151742 0x10f407e841f07f1) (w 0x14e45d081bb0a4a 0x18520ddc52f1752 0x41621e81050046 0x41405e86150871)) (q (w 0x202c40d81bd0376 0x14bc0d0812303d2 0x69429c81cd101e 0x12c65e871d1022) (w 0x205c07f88210146 0xff8166 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,67),(3,132506520821961),(4,1805979735667294212),(6,2040039),(8,119860593524869),(9,14362001458),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(22,7674638256168252850309),(23,9150616501986083668020),(24,1376353),(26,116554071703605),(27,626470506366834265832272707636),(28,8449626715836416032917),(29,109957001838645),(31,136904298537032),(33,4161183751),(34,123703179010133),(37,118210990243997),(38,136354475212887),(39,123709488275657),(40,8486484176836352336015),(42,9076798002144061571207),(43,136347965653079),(45,37783064411064565169143839),(51,8523332621290379026567),(53,69823509836049005923197063),(56,8449577176790337634356),(57,8301940153461960220805),(60,130302598029444),(61,77078356133924276428005577),(62,2069021205924941992424633714917380),(63,314474552821451145566434639903),(64,10470162465),(65,66527433515093),(67,1008875043122053186),(73,16979255381),(74,9445881440825787473990),(75,10404368998033204142103),(76,572017632325853206),(77,8523317279),(78,138555176247349),(79,4161241117),(80,1148550411634393127),(81,1745064),(82,15033409632),(83,16913268832),(84,7748474768760792842387),(89,1876136),(90,1823994134915096582),(96,1139536064412590180),(98,14905541237436584525856),(99,86321663205428),(100,18611443550928946961350890222418149422),(101,117107988783156),(102,86321663090740),(103,1376343),(104,117108525670452),(105,117107988668468),(106,702643465285042229),(107,89618654216292),(109,32038969473756370651242500),(111,8322211925),(112,3911146639524423548959),(114,1139536064413335652),(116,1842018981268160520),(118,170161290184081084143004460156245917581334),(120,1842018981738201120),(121,215426956971326925026759974916),(123,508967238012223533),(124,3911160138226731360260),(127,968366289398325300),(128,1148550411231813822),(133,1062975420436652196),(134,468429893160804397),(137,6509953055),(138,77380661308242536896733344),(139,972894631594926228),(141,68725986730015),(142,253960),(143,131956496515229),(145,118208775561313),(146,172884214037719771400895046905768081457174),(148,1080990367828877417),(149,15100870813),(151,5704507421),(152,1121518367436087494),(153,117653515804701),(154,9445881502405955821775),(155,2535563667321644988466722431680556),(158,77077876451015018109108344),(160,5192928282312693481392688195829885),(162,15089756444153048276996),(163,8449455560357066211380),(165,1148548762098712766),(166,963839046848266306),(170,139102516093015),(171,69825498406943),(172,4612122903879153352733),(173,34156065411128564165902358),(176,140200551669881),(177,391859351230611484),(179,123706333700220),(180,3984965149814423920645),(181,1148557009912266967),(182,1315079681447600132),(183,76472491149955874713821346),(184,95119098552372),(186,92919806599220),(187,125905424130100),(189,14647043593584213393426),(190,6509813768),(191,69826572435503),(192,262463237744553761984366157830),(196,123159664394293),(200,262474421304599456974683562005),(201,954832947373678676),(202,126455515504774),(204,1139534415213010997),(206,4169459615997977288777),(208,118208775561293),(209,38387305811307161349931014),(210,13423149161),(215,1806001728584532012),(217,4685981959758664695830),(219,4685981958661636407358),(224,32040297616812779986280454),(225,102266259734690),(226,68723033874464),(228,1153061708313092311),(229,4161118240),(231,468429891147636781),(232,55531041890309),(233,5192928284428498146678623201370274),(235,172881721430971722680908198335741566500908),(236,4888645082934460398743382972489829),(237,262473817284411508529240899590),(239,2109620688360076568632737348689940),(245,42540468476319232471564049845004607650),(246,11510719343019883405950589554763493702521819070530),(247,69825900986415),(249,3911092594130207113236),(250,572025878663061551),(251,33853944789817235360546820),(252,77078282337941328869294242),(253,9408947487359112798260),(258,1040457421494190213),(260,253972),(275,270245116848013317),(276,1139527817136242775),(279,12550823988),(280,12013690932),(281,9999482911),(282,68726590816287),(283,572025879065509935),(285,6936777502614121644084),(289,846774597486805013),(290,6509723656),(291,4899209223),(292,846774597487591476),(299,31435797935129352936595509),(300,1139534415414280360),(301,633902378359595188228338614447),(302,555361594274298058086255763462234984431660),(303,468427692862677060),(305,314474250589811576729480953878),(306,69826102739041),(308,1040457422434017446),(309,38387564205351728073539616),(310,68725181480989),(311,9076811516241478590614),(312,77078097834465200302645448),(315,558512881428783188),(319,572023680042459209),(323,69826102698013),(329,842263300809064500),(330,563012082606973001),(331,10810269442293295915054),(332,103915459944500),(333,1139514621251829812),(334,139100905775156),(335,1139514621251829917),(336,860291444220592181),(337,5172583969359294525661622545039494),(341,139102449033303),(350,252559717614706628177313210372),(355,3557138461),(359,572019281995743291),(361,33853833920188962826453008),(364,117661972291668),(367,80273342496835),(368,851275997957562420),(369,279806489139381418888288976900),(371,224307217989731),(372,887298196832829572),(373,896305396087570564),(374,950348591616016516),(375,124804368744580),(378,4464575992131244785671),(379,4649047937567345533001),(382,8302003219252859265076),(384,8412688192242478899252),(386,8892371098751414640836),(387,11953940561512800755716),(388,802216581217963559589350285382),(391,125902470684725),(393,14228103252),(394,9408852906269715611783),(396,1031444175261311109),(398,954875284611965060),(399,1026932878649892996),(400,1026937276696404100),(401,1026937276964839556),(407,900809544128471145),(410,807170154911494033511581073480),(411,12027736546106405347334),(412,12027736550504854511622),(422,963883583378350214),(423,1139542110049198132),(424,8486403079601895841820),(428,959348637736091676),(433,702630264903557149),(438,9408979020804116422708),(440,5838544903),(449,1819512527668027438),(450,77380587638373577205080233),(451,309518863434052960236723339268),(452,968391031362986036),(456,15053020595190753755202),(458,923326993851793540),(459,7859209280796557885492),(460,932334193106534532),(461,1008859098793811989),(462,1315079681447600149),(463,986377388634980484),(464,468429893160902701),(465,119860593524899),(469,2576175535806227546357594484736031),(470,9445818459157326856356),(472,9445881522747390451764),(475,1753111),(477,138554371768461),(481,508966138500735024),(485,131956026753228),(488,77077913330979720786182196),(501,62128917159968),(504,3911164660520807825428),(505,76775645023141755612676297),(507,277331515718223329419927584784),(509,1080987620258488521),(513,314468810239385581783198466068),(517,85767611654165),(519,626466878925324163788406595746),(524,1031448572971753524),(529,126450682789917),(531,14757823148216879308818),(537,631425893485996649898247995444),(538,9335007377674243571765),(544,1010191112170163809142784409632),(545,69823731187969588181647492),(547,972894630654926900),(552,68727664894005),(553,38387564205356126589927447),(554,1139537163924217958),(558,631423777164660360175984369734),(559,262472608100423055157999714336),(560,594280438199043146579419643956),(561,609134811680946110720869097650),(565,999917878962077846),(567,14966317087),(568,1013428127551529110),(579,8449626697142906290228),(581,1085493419445690420),(586,139646433157173),(590,1080950232232017972),(592,10134536325),(593,1085494519158989007),(594,1040455223679312073),(613,959370085729984564),(618,53332421566486),(623,139102448705589),(628,119860593524766),(630,8388976657),(631,1085494519158644788),(638,1148550411634614491),(639,9150598488138068492316),(645,116556286443604),(648,1144050659156230229),(650,436896997912944672),(654,21104029996758301810123584488713207838),(655,17614218290706688381977924330357768212),(656,12684615712),(657,144295676237469191225163156114291038543892),(659,4094124063),(664,131955691208861),(666,15436906723),(668,468430992873914404),(669,172882219891467664330856289539106498002976),(670,314474553079809162984198832194),(673,139096341798942),(675,1139547611097391305),(680,139103590449315),(683,72544035688024499699752981),(684,262474118187642284387105824774),(689,15435874327),(690,495453140528209927),(691,139102583947294),(692,1153061709051338965),(695,130857387475110),(697,16912810140),(698,508967238012370989),(703,8275532637153536987395295413813292),(710,4868345346704247114937856376979508),(715,8523409194030192042134),(717,554003234286264358),(718,17614238573116594006839822205619388460),(723,76775645059170552631640265),(729,13429788193594314162220),(734,17614238573113873849913672600012554271),(736,139104328786126),(738,9408839394920943370390),(740,1135039063399170220),(741,1135037413527748780),(745,153825244228833980577620628319598318878757),(750,1842040974185308206),(751,16912449589),(752,1405099412452998472800808536927540671334957074),(753,13503584176538181550126),(761,139104328728733),(762,1148536116775346377),(763,1139547611433017560),(764,77078356133924276428005582),(765,8523620383),(767,10134659206),(778,144297005627753963531376739884114643533828),(779,1135030266031120540),(796,8389042212),(801,1080980465311711305),(814,5838733320),(822,69823015378970),(826,40135731445765),(833,68727664525357),(835,2271773491464582780496249394085892),(837,6912925703),(838,123159530176565),(840,9371959416467055091733),(858,138546787295285),(859,490950090522583125),(871,9408924972110761820336),(873,3837386693622570016800),(876,2150173131189928875084353894891550),(877,1769950938648330244),(878,1787965337157812228),(879,1148557009375387855),(880,1751958533056086060),(881,1823994134176776196),(882,1842008532686258180),(883,123155772080181),(884,21763099804354644795244548),(885,9408852905719624179910),(886,3252489),(887,2031669),(889,207993875794555023565875363844),(890,563003285440143392),(892,138552693194805),(893,3350811),(895,3252517),(897,3350821),(899,3252519),(900,3763487111394867273767),(904,1783483730447679532),(905,14499618272979467206722),(906,1819512527466643500),(907,1842030525603495980),(910,544994935452770372),(912,3219773),(913,307041168527758110209454997532),(914,80273342496875),(915,66526963753045),(916,3252549),(920,3252551),(923,14942340130748496445506),(925,14610298737421724516418),(926,37783396479476191304785992),(927,4990022473770143847950149580243094),(928,53331481927712),(929,42374213577181429352227435052864430230),(930,1026900988382969956),(933,468426593351049284),(934,900800198816596040),(935,954843394345042004),(937,1134987379439861884),(938,1143994578694602878),(940,131951194325124),(945,1010196855158174859230102298690),(947,963850593599782998),(948,13540410107939457957927),(949,1035908187637710950),(950,1008886589873487968),(951,37782510936674313209085984),(952,657604719426961424),(955,1148541614467752086),(958,9445881516149381390512),(959,2048733841840828639861489692385284),(963,8523751441),(964,16913473660),(966,2271810634803806764752605657825289),(967,68916741666351189186887877),(972,80273342496881),(976,46734747738185),(984,563017030140936269),(989,7584096273),(993,4990042282019735149658621567631494),(994,80273342496798),(1008,802215372107708032169250717765),(1009,9076798003793396162710),(1010,4612154448319676522569),(1011,5838905375),(1012,3837386693624919089225),(1018,4686036001855420047430),(1019,68010121102123462600966301),(1020,139103322095700),(1021,139102516789344),(1022,68727060545581),(1024,68726255427661),(1028,21104030014093391627327606410210394158),(1044,138548934582325),(1045,468418346611146757),(1046,4899110919),(1049,69826438160422),(1050,572019282197102623),(1052,7583809553),(1054,38387896246746154290192452),(1056,4058752127208774164559),(1058,2150098844208105591415719610859524),(1062,1117012568181407864),(1064,56630687899679),(1066,9445818464106740195533),(1068,1153058410315030729),(1070,1148557008301646014),(1073,1139534415145844822),(1075,1116972980930379896),(1078,3911092592480604028934),(1079,9445881522749001416890),(1086,9298240003512342618217),(1105,69825296850966),(1113,1035951617675673628),(1120,1035896090862026780),(1126,1148557008704381135),(1132,8523726907),(1134,14942159954874275618822),(1145,4026794015),(1146,4026785821),(1147,1080922741421121609),(1148,46732801212438),(1149,69827377741886),(1150,2150190453584585924434242635489284),(1151,51682885672982),(1152,563012081533165641),(1153,2576145826152643252826559937527852),(1154,2555846082063747991168796903096350),(1156,5704745013),(1158,468430990793293846),(1159,140204444491992),(1161,5838733332),(1162,572024230469492798),(1163,6510051376),(1164,8043748802220925706402),(1165,138546988941409),(1166,68723637968928),(1167,4161183766),(1168,9445818447611515347106),(1169,5839167508),(1171,1026889442101403678),(1172,8523849788),(1174,1148544913740783817),(1179,126456656355462),(1181,495453140528439366),(1187,1139543212245663940),(1188,123314603042287726832926752),(1193,69827377872958),(1195,139103320653852),(1196,1842018981268070406),(1197,8523849822),(1198,8486529217774857560160),(1199,3557064724),(1201,262470492037476332793191841836),(1202,1148550411634647206),(1205,7933005284632488460420),(1206,127002116546622),(1207,572019281996005438),(1209,138552828133500),(1210,69825498669118),(1213,4685972950912223338535),(1214,1031448573777313925),(1220,434205),(1221,4026966036),(1222,68727060865084),(1224,1108009767845380243),(1225,7423673912400549873440004898406470),(1226,8523235366),(1227,8523849781),(1228,7583793169),(1232,508960090515644448),(1233,8389607477),(1234,2271904730338006202848682145497134),(1235,8523595814),(1237,69822209851423),(1238,69825498316831),(1241,32039670540121858879045636),(1242,68727664844845),(1246,77380661402831324217827543),(1247,131948912320545),(1248,55531042127945),(1251,1139536614974398665),(1252,8523218976),(1253,1139536614974398628),(1254,8523259942),(1255,9335160511064274591891),(1256,57181517258799),(1260,37783101295547712356818964),(1261,486445941139349572),(1263,8523849836),(1264,9335160511064878801074),(1265,1148538315999994006),(1266,11208220722),(1270,6510329887),(1271,55531042054164),(1272,477434892520013853),(1273,1148555905367113890),(1274,8389042196),(1275,8389304373),(1276,1153054011731607725),(1277,62128917127200),(1278,77077913371531361771659426),(1283,3557081119),(1284,140754200223957),(1285,68723637919776),(1286,53332689936416),(1287,68723033899040),(1288,1031448570488660053),(1289,6308945990),(1290,69825498636358),(1291,1108016365720846423),(1293,68727664943149),(1296,69827377897532),(1299,10133700616),(1300,138554371768492),(1302,12684599418),(1306,8855464086055177527368),(1308,5839142982),(1309,5839167558),(1310,15369609379),(1312,9076816018191838306482),(1315,68727664648261),(1316,10133700628),(1318,2064491),(1323,8892091843135501639689),(1324,1787969188669833225),(1326,55531042054197),(1328,9076811514592278274183),(1329,8389492787),(1330,554002134774620228),(1331,900789752851865672),(1335,68725181546556),(1336,7584096329),(1337,1564845),(1338,1157562001888608368),(1339,122406432757871135072337926),(1343,8523620412),(1344,972895731307806868),(1345,140204444491991),(1348,794704),(1354,9371959417022582866041),(1355,8523137055),(1356,9076811516241478590662),(1358,311327),(1359,6510329885),(1360,69827377897573),(1361,14966071328),(1362,69825297104947),(1366,5704687645),(1370,8301998720048258031644),(1371,8389001245),(1372,609134509375722245167246499990),(1375,5839167517),(1378,901257829432703996034072281156),(1379,8523409190731657134287),(1382,279807395833728110513388732462),(1383,1237125),(1384,8486515701484524347494),(1387,8389492795),(1389,37783101295547712356819004),(1390,68725986803765),(1391,896273507364388902),(1393,9445872513900143747260),(1398,1139533865389334624),(1399,15503483006),(1400,9408852906269715513494),(1402,62128917037073),(1403,74357461319994025059098759),(1404,9408852906269715611798),(1406,8523849757),(1407,72846082459336082153635976),(1408,544992186539229222),(1409,633902378211998707192077582498),(1410,1135033560404377661),(1411,1135017067729715261),(1412,9445881518899099295766),(1414,5704736821),(1416,1026930674324283422),(1417,1080989268317249641),(1419,1080990362527146014),(1421,13422362687),(1422,14647043593584213409810),(1423,9298185943824139755625),(1424,8388861981),(1425,131400163344446),(1427,968391031363502228),(1430,46733808017437),(1431,9445881522749001294014),(1432,218257487486980),(1433,123314603042287727034376258),(1434,53332421115935),(1438,62129588469808),(1439,34088216174613),(1440,5838979091),(1441,507923),(1442,4464566976134219612168),(1443,69825498669088),(1445,46731391918099),(1447,2147737620),(1448,4161183775),(1449,69826371133471),(1450,9408979023553701355727),(1453,572019281996062790),(1454,8523227183),(1455,8389353532),(1459,4161159199),(1460,4612231016111485501508),(1461,544994385696727110),(1462,16912310332),(1463,563012082808430628),(1464,1024107),(1465,6912622639),(1466,68726054076475),(1467,1024059),(1468,9408965508355497582782),(1470,69827176046639),(1471,696387),(1472,307042983687519092713074475052),(1475,1040453574143418569),(1476,139099160354837),(1478,1144053407868239900),(1480,32038969469262118080741398),(1482,9408979020803647135934),(1484,3288719382),(1485,131948576833616),(1486,738679957475729476),(1487,3837386691975785865248),(1489,468430992873758767),(1490,544994935452770340),(1492,3837386691974577856580),(1493,9408974517204422500559),(1494,436892599463444511),(1495,486445941273698372),(1497,8523595835),(1498,1071983720276877513),(1499,9408924972110828986569),(1500,12684083232),(1501,69827377455136),(1502,207993875794555024665588318212),(1503,108312969494662),(1504,68723436421151),(1505,468427692459982865),(1506,1139537160501665897),(1509,631425591586668718407550746814),(1512,1026937276494618756),(1513,972895727079120967),(1515,572024229395554366),(1516,68722698223645),(1517,58830852235332),(1519,3355754527),(1520,623989487689483388551901184148),(1521,51682885287958),(1523,20771337592412197324946041076980236332),(1524,33854018585804027250196524),(1526,69822209974304),(1530,8389091360),(1533,6107603012),(1536,8523368657784785150088),(1538,68916741670855888258367620),(1539,1117003217701371920),(1540,88255422209552704338296836),(1541,6778691589),(1543,9076798002144061571218),(1544,69825498185759),(1546,68723033767967),(1549,119688342092277903713206338),(1550,1148554810352132309),(1552,3557031941),(1554,1108012517093662759),(1555,46731391918109),(1556,53331481591825),(1557,4990022472863264538348701790502920),(1558,4612194982366664106052),(1559,117108928127037),(1563,4899201041),(1565,8389492827),(1566,68727060406304),(1571,972891882211819653),(1573,8301962684104816435334),(1574,16643981345),(1577,572025879736934462),(1578,139654890217658),(1580,4624924243810295344893577338617988),(1582,140204444623064),(1585,8523825262),(1586,3837359659931050475552),(1588,16643981350),(1590,8523317280),(1591,572025879736934494),(1592,3154378774),(1593,16644366456),(1595,68723637854240),(1596,1035953269560516713),(1598,468430992873742368),(1599,16643981375),(1602,409631),(1604,68727060865077),(1606,6510272543),(1607,508963389319012425),(1608,572019281996029983),(1609,8523702334),(1616,129757876101284),(1624,307042983687519092713074475045),(1627,7416482938118726230048),(1628,3837377684775725768740),(1630,954873083440439365),(1631,53332421566496),(1632,8388976672),(1634,52232909922324),(1635,16711491636),(1636,5704802357),(1637,9224480049372071608498),(1642,136905372737751),(1643,3557007382),(1644,53329870954518),(1645,6509740052),(1650,76775866424604137023193254),(1651,1139543212245663908),(1652,2080612372),(1653,1148550411634393254),(1654,436896997912944662),(1657,491551),(1658,69827377897575),(1659,9445881521099398504670),(1660,53881573187643),(1662,1071983720075550921),(1664,8855464099249048592480),(1666,558512880086581315),(1671,1117016416471720056),(1676,6494015113553259003926),(1678,1080990362527146057),(1683,6308945982),(1684,16980418723),(1685,1071983719337238694),(1686,8523235350),(1688,8523538485),(1690,9076798003793396162695),(1691,74356907868128918664896622),(1697,131957436235919),(1699,481942341511979081),(1700,8523538463),(1701,68723637747741),(1702,8389115933),(1704,1031442526463664276),(1705,18611342099260499994968271632409772081),(1706,69826370846771),(1707,572025879535558743),(1710,1116978477548609557),(1711,1148554810352115913),(1715,8523620439),(1719,563012082808430660),(1721,9408979023553500029150),(1722,6308946005),(1723,5839044627),(1724,56630687899667),(1725,5839167541),(1728,6644473876),(1729,6308945939),(1730,2555846082366163931527589801771038),(1731,8302016736648811298949),(1733,1148538315932745878),(1734,5838782483),(1735,563017029335531597),(1738,1148554810352132297),(1742,140204712419449),(1745,69826370846742),(1747,4464566973385440542788),(1748,382851053470777349),(1753,1139547611433148632),(1754,1139547611097399511),(1755,30830043577577798159613956),(1756,64685390401004481809137736),(1757,3911007015289644908566),(1759,217711691284512),(1760,572019280922140734),(1763,1008926177124515936),(1766,9445872508951535943856),(1769,6510067760),(1776,55528894382125),(1777,9076838540038265684103),(1779,119687567288493311217205314),(1783,7181320242),(1788,5704687647),(1789,69827377856572),(1791,454910297112125460),(1792,1842030525804879918),(1793,1148550411634647238),(1797,6308945958),(1799,1787969188669947924),(1804,8523218975),(1807,69825297104934),(1808,1139536056761974812),(1809,47833453936662),(1810,5839044670),(1811,393247),(1813,279808000370424893023302664236),(1815,1966243),(1817,17614360195764928003663795611616059396),(1819,32038969451239472898433028),(1822,572024229798355023),(1824,454910296508039221),(1827,9298194951023394496617),(1831,222108462866476),(1832,1085493418036633764),(1834,1035947774888738918),(1842,8389492789),(1843,1035953266741813278),(1844,7583686688),(1847,161635055099923),(1848,1035937873579024485),(1851,1139547059529613432),(1853,572024230469156911),(1854,572019282331631663),(1855,1315106072478261252),(1857,139099160346652),(1858,1008892084881104917),(1859,9298194966416557285481),(1860,9076883578784056729766),(1861,1008928926306238620),(1882,2147663877),(1883,77077839584549018143350918),(1884,135805055565988),(1889,11207589910),(1897,32038969464750270773895174),(1899,9408979020804115931168),(1902,32040223843353881234153476),(1904,9150666049822886010953),(1915,123155772080161),(1918,76473745654667421163258044),(1923,14905478176593488027680),(1924,2150158272886847717547753259286534),(1928,1080973869852729374),(1929,5838708756),(1930,4899110929),(1933,1153061709319610556),(1934,1946337300),(1935,92369446412309),(1937,89620667342869),(1939,15033761879),(1940,1026930677142986857),(1943,140204713124056),(1944,1035913683047981077),(1946,1842034377115516977),(1947,136347495702615),(1951,1035953272043544681),(1953,139102516789276),(1955,139103321096220),(1960,15033098260),(1963,123153825923159),(1964,1031444175731146949),(1965,6510067772),(1967,15033172001),(1968,15033172021),(1969,434207),(1971,16643981362),(1972,16643981365),(1973,69825095983126),(1976,4161183773),(1978,53332152852509),(1981,1117002668415320073),(1982,1148553159608279203),(1983,9408852905719019888797),(1984,9445872508951536099516),(1986,6510051359),(1988,10469777441),(1989,1819516378978680864),(1992,1010191112170163810792387452994),(1993,279806488733480985624857280541),(1994,14905478176592414113821),(1996,9445881440825787473993),(1997,1842008535035191302),(1998,139102515347484),(2000,10939785303),(2008,3837251568588701106181),(2009,34156065411119766730620934),(2010,4058752127208035762239),(2011,1139533865322020892),(2014,486445391383535689),(2015,116553870180384),(2016,137455463973027),(2017,1179681),(2021,139102583545977),(2022,9076811512392852299977),(2026,9335034403677772824780),(2027,1148557009174143191),(2029,1824004582758588422),(2032,1148544913740849359),(2035,1148550411634647175),(2036,3911092592480805453844),(2039,123709354000547),(2040,6509813780),(2042,127007083225174),(2046,123708883886237),(2049,1126035161202991267),(2051,1148557007630540963),(2052,8523726870),(2053,10939785279),(2054,15839568035),(2055,1148540514956050595),(2056,1148557009375502524),(2057,125908377215139),(2059,68725181480980),(2070,2292174750566298643892207100289030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2715732 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fc0e886150879 0x2044405881b01fe 0x6840518cbd101e 0x69405988170a5e) (w 0xce45a240ff8096 0x1cbc60480010046 0x107c1c887130e06 0x2d12000c6311972)) (q (w 0x1dfa082c36b077e 0x73400081050046 0x206c3188cb90a82 0x203c22788111016) (w 0x2cc40b80a3197a 0x206400688210342 0x10e402581a501fe 0x205c0518cbd1022))) (q (q (w 0x29ba07fc04b0166 0x28c65e8811050a 0x3fc02580b3102e 0x12e091881502ce) (w 0x3ac47f84db01d9 0x4ac79340ed81be 0x962025c04b1026 0x36423885730952)) (q (w 0x204478f81430206 0x204c025879b0146 0x12e423140cf819e 0x21bc29a81fb1482) (w 0x2d547eb83b10bca 0x77a07fc5010cae 0x69459681058172 0x202c067880f197a)))) (q (q (q (w 0x28c40880b3102e 0x2052025c04b0f36 0xf2a018c04b0062 0x12e4254886d077a) (w 0x28e17c82568097 0x2ce426800d1ca9 0x33e43d8d47117d 0x50c1238b430345)) (q (w 0x12f455a41238562 0xc44382f9020a 0x33cc2b341058b0e 0x3c4c1238c711da6) (w 0x9dc0758f470286 0x39473b81050126 0x19fc0018cc7096a 0x41606e8a7681cb))) (q (q (w 0x4ae4438df90f95 0x39607284b509be 0x4a051c0a31c81 0x3940184013844a) (w 0x173c2cd891481cb 0x5ce0b9803082cf 0x6862898bad0b79 0x68e28089fd0061)) (q (w 0xdac1b280210289 0x21a407087da8043 0x22aa0a2c88311be 0x15c20d2c8990126) (w 0x1baa0ddc56d1d6e 0x190434b41bd8682 0x7462da86c70a9a 0x331a0efccc70061))))) (q (q (q (q (w 0x14ea009c0310026 0x7a60a7822503de 0x4ce25e81330f4d 0x189455685ef0535) (w 0x1e9c20082dd0416 0x16d43f784bd10c6 0x12d444382750d96 0x2c8c31241338266)) (q (w 0x218c1c2803083df 0x4ce365813315c6 0x3142ee8b7d17d9 0x30a45a387370722) (w 0xc2062c66502a2 0x5c4018417582ea 0x63e0c7803082e3 0xc20bbc1770061))) (q (q (w 0x2414289418d831a 0x144444a42418e82 0x96601f803084af 0x282139c0cd0491) (w 0x389412a80a1864a 0x3ac50b814b054a 0x92213ec6550bca 0x17a4695428f872e)) (q (w 0x5be25f816e8577 0x42406e80e70dd1 0xf245f442c38206 0x18bc5528c630593) (w 0xb1c0f3884485e7 0x40c16e803d05ae 0xb1e05b82830212 0x3d7a18dcf1d0f6d)))) (q (q (q (w 0x53c77b4327829e 0xcfe0a187b48673 0xd4e3d381551569 0xf2a1abc41b0e7d) (w 0xda21b7c5050a0e 0x11c455c436994b2 0xecc191437388f6 0x29221c0c04f06eb)) (q (w 0x3dfc1b9812d1e46 0x11ec32b86c5022a 0x277c2cf854c822b 0xc343a981150eaa) (w 0x13c3a783811a52 0xba45df82ef0eb2 0x167c6178dfa822b 0x454174831d201a))) (q (q (w 0xdce1748755147a 0x2a621c0ca3d05d1 0xc7421484750546 0x45432b85010702) (w 0x339c1b987528547 0xdce5df82ef0eb2 0x57c3ac89650545 0xc7a151c37305d2)) (q (w 0x45415183210966 0x1c9403f87bc822b 0x3943a983a505be 0x1d9c18583170e9a) (w 0x3e6203fc2e9022a 0x57c675876b0af6 0xc2c3a68393069a 0xc5c3a281150ece)))))) (q (q (q (q (q (w 0xba403f88070d8a 0x69c018407f8eb2 0x4547d087668547 0x584433432185d2) (w 0x1d647f78c5d0202 0x1d520b0c48105d2 0x1fc18f81610642 0x586362856880ff)) (q (w 0x584433832f0129 0x201c06b86c50656 0x14dc809874d0642 0x1d9c174875900fe) (w 0xd5412c407f822a 0x1144018a3d063a 0x4543b3807f0e9e 0x1fe03f837505d2))) (q (q (w 0x1d6c26b8bb30dc1 0x145a04ac5b31702 0x31f45cf80950752 0xb7c3928799029e) (w 0x1c7429c81cd0a5e 0x1d543a282f10ed6 0x1db43b38375200e 0x256174880500fe)) (q (w 0x1a7c4ba8b7d1349 0x20f41d2900b1ba6 0x400c3a6831f0cc6 0x2542aa86591fea) (w 0xbc416f87250f32 0x1d9c1ba90070eaa 0xba4402807f0eda 0x2f147fa8f28812b)))) (q (q (q (w 0x2561748805012a 0x35e7948ff518f1 0x1dc40188a5706cd 0x1d642b88bc3064a) (w 0x57c5df82f105de 0x1d3403f876d05d2 0x35c3b386591fea 0x2d7c389411585d2)) (q (w 0x30bc16e82170e36 0x1e640b0c14f18fa 0xdd417482df0e4a 0x2ebc2d58539039a) (w 0x1d345e1852f1752 0x1db43a2876b05e2 0x403c234425980fe 0x3140ec88070cae))) (q (q (w 0x2e7c16e81610416 0xc2c23b814f185e 0x7342cf85ab04b2 0x1dac2978539175e) (w 0x1d6404a80d7022a 0xbc416f87250f32 0x1d1403f876d05d2 0x2561ba87670852)) (q (w 0x6fc3ac8c5d18a9 0x194c2148fc108f2 0x200c1ba867f05d2 0x4561748767012a) (w 0x1d6408a8db51009 0xba404a880308f2 0x346204ac76706ea 0x30bc48b820b01d6))))) (q (q (q (q (w 0x2efc0aa8753029e 0x1db41ba82e902be 0x456018809500fe 0x359c3f58d5f100d) (w 0x69c110877100c6 0x1db40af8bbf00b2 0x1d641ba809500fe 0xba408a88030062)) (q (w 0x45432e8094822b 0x1fe03f876d029e 0x29bc21f82750485 0x4566738804812b) (w 0x1fc5df82ef0eb2 0xbc43a78b9d05d2 0xba20b0c2e9177e 0x167c3448161185e))) (q (q (w 0x454174807f201a 0xba45df82ef0eb2 0x17c71b407f80fe 0x374c3b883a104c2) (w 0x69c105822105ba 0x1d64081810900b2 0x4560a782df0e4a 0x2ac5c48b270fd9)) (q (w 0x53c63e811482c3 0x12e41d141158a5e 0x104425483770676 0x58408a876d08f6) (w 0x151c3b5886701ae 0x57c0ae87591fea 0x113c03f85510e8a 0x8842cf81ee822b)))) (q (q (q (w 0x18c43b88541082e 0xbe46ff8f150c5a 0x1b2c805874f1712 0x113c06b8759096a) (w 0x4546ce87550e9a 0x35e03f85510e8a 0x3c540848a570ee1 0x53c0af815d0eb2)) (q (w 0x4543a680d70eda 0x3a0a0aec7530062 0x1db40ae8b89050e 0x1c946ce875501ae) (w 0x27ba06bc7530062 0x1b1c504874f1712 0x4543a680d71006 0x1fc2a887450eb2))) (q (q (w 0x2cba06bc0310ea6 0x12fc7be83a3058a 0x1b1c0df81b90c9e 0x1db4072803e822b) (w 0x1fb408a87551ace 0x1d9c7e580931006 0x15443ac803101ae 0x1f1201fc75300fe)) (q (w 0x331c11440d78bf6 0xe7c0aa884d090a 0x1d4c01f83950732 0x36cc3278754822b) (w 0x1d6408a87fb1ace 0xe543a98155109a 0x45601f8399073e 0x35622684c301a9))))))) (q (q (q (q (q (q (w 0x120c3b68cd91e85 0x213408a80eb01aa 0xe64176807f02aa 0x1d4c01f8395073e) (w 0x364551846a81ab 0xbac54080ab19b6 0x12d43b6803f029e 0x3543b3875300fe)) (q (w 0x17141438754822b 0x2a8c0aec2eb0e4a 0xfc0a78cdb01b2 0x130c00e84b50eda) (w 0x57e06a87670ea6 0x1d5435e81fb10dd 0x11940838a591836 0x144c269815d01b2))) (q (q (w 0xbbc392851707ce 0x1db43ac814f05be 0x45423b874d096a 0x1d9c261801d015a) (w 0xbb43a9815f01aa 0x251c3ac401d807e 0x3d0a06ac07f05de 0xa0c7a14115816e)) (q (w 0x424081803d03b6 0xb7c39280d50e8a 0x45425a876d029e 0x1d4c01f8399003a) (w 0xb5c11c843c803b 0x1d7c7278549158a 0x1d0463287371702 0x8946f082f917f6)))) (q (q (q (w 0x3565b98382807b 0x743a78df90f89 0x57606f8d04822b 0xfea0afc0df04ed) (w 0x6401f41618822 0x69e2ca8450807f 0x9c20dcc6571379 0x3ff462541bf8cae)) (q (w 0x7660038432839b 0x11820edc00d1795 0x1cf406f41ef9c5e 0x8e6809840e8453) (w 0xd8a121c5911349 0x161456d42598232 0x6ee32a81ba84c3 0x1d0a138c5791325))) (q (q (w 0x1af40e942778caa 0xde34a803683a7 0x155a07fc6bf01fd 0x14bc17a42e9808a) (w 0xb96172890285eb 0xc210ec21d0061 0x884018421f843e 0x86e10d80308443)) (q (w 0xc210cc2190061 0x1bc018419b8336 0x1a6034803080df 0xc20c5c18b0061) (w 0x1b4018417982f2 0x67e0cf803080db 0x1782018c1970061 0x88c64241978b22))))) (q (q (q (q (w 0x195c338864d0f8a 0xbb417780d70eaa 0x741cc839f1faa 0x35e3a9803f072a) (w 0x4e470c8b910135 0xb5a04dc2b101c6 0x1f1218fc2db1722 0x1db407f87550136)) (q (w 0x1d6416f872501ae 0xe641cf8fd5022a 0x743a9803f072a 0x1d6403f82ef128e) (w 0x5dc2a7401d8ea6 0x2bbc175856a80ff 0x1d5417787590bca 0x3fe2d7868881af))) (q (q (w 0xb4a08ac65501ad 0x8d43e242eb96fa 0x7600e872505be 0x95411581f105e5) (w 0x2d7c3b742df84a2 0x2412177c5170782 0x36fa179cc3b13be 0xc8617a8c7d0dba)) (q (w 0x32208ac1150ea9 0x355c50a87b1078e 0x32633284dd03ea 0xac463189b505bd) (w 0x54c57f41f58cca 0x89c16342df8442 0x237c0a180b70506 0x86c0e1422790d2)))) (q (q (q (w 0xc5c2a94283843e 0x17440ce42c78b6e 0xc5e63f82d6833b 0x1cec39683e10611) (w 0x18402e8a590dca 0xcee25383ca8613 0xf3c57b8c470039 0x19645da85330b4e)) (q (w 0x444054434d8682 0x1f341938c148153 0xdf2088c8b703be 0xa940ed436380d2) (w 0xd140c7856e86e7 0x14cc0bc897c86eb 0xb046aa8b6686ef 0x25bc5e981b68583))) (q (q (w 0xe060f881c086fb 0x7421c2c32516b5 0x8fc45c827502ca 0x74611289f5047a) (w 0x8f6015802912bd 0x8fe22c83c508ad 0x211211bc2b5046d 0x21d2002c005015e)) (q (w 0x15f42c088b5000e 0x96a15ac8af12ba 0x16ec78d829b075e 0x13146e3425b8ce2) (w 0x2bb436f87a90962 0x7221c9c9891172 0x5401f43958bda 0x2ea4658403f801e)))))) (q (q (q (q (q (w 0xe662978fbd0a72 0x189a1cfc5e506e9 0x391a09ac5eb026a 0x3a221d1ce87000e) (w 0x6c00e43a5831a 0x12a4008c011002e 0x3e0467340178972 0xfc0bb80370037)) (q (w 0x87c31443a78cfe 0x5dc2a943a98b72 0x140418a87c28773 0x1da413843bf8cae) (w 0x7e2138cb011276 0x7e62f286cf13f2 0xf1e44b80a3118d 0x45e1cb81170675))) (q (q (w 0x4219dc4010021 0x7821eac4a70966 0x1d60b98075043a 0x5ce2e181730a99) (w 0x3c1a10ec8f710f5 0x3cd41c843d78e6e 0x30c11e843e87b3 0x23e414088fc8187)) (q (w 0x24240a78b0d1842 0x894001887916e6 0xa067b187c8847b 0x1f5a1fac32713f5) (w 0x87400183f501c2 0x38c18f43f58252 0x1f1c1fcc003055e 0xfee094821d029e)))) (q (q (q (w 0xc1e05e830717f5 0x56a1fac3f507f5 0xc08982af01c6 0x190c438415b829e) (w 0xfe43e643f587ea 0xfd41fdc3271162 0xe665fd839887eb 0xe621fecb1b05ad)) (q (w 0x69c46f439985f2 0xf426287aa880f 0x19fc3008ed7019e 0xf60a78aad1992) (w 0x4211ec87b0479 0x8f436f81bf007a 0x28c76b889c807b 0xfd411e803d029e))) (q (q (w 0xf6041865b091e 0x6fc11ec25b0021 0xfc35e86570dbe 0xe6406044098cfe) (w 0x212c0a78ed70e82 0xf4204889f10e6 0x123c1fa86010cfe 0x90201ec0830cb6)) (q (w 0x180402d80f104ba 0x1bd45b880030106 0x145c28983c11982 0x2f419081f68483) (w 0x3fa45fd8c3b0162 0xf04120887903da 0x1bd466085170a26 0x2dc400180830c02))))) (q (q (q (q (w 0xf434c8145064e 0x134c581403d87ea 0xd441d48921153e 0x1b7c00884c5075e) (w 0xcbc79f86bd2022 0x5160df86570d32 0x227c0dfc58110e5 0xc3c72380df028a)) (q (w 0xe412441459e7e 0x364236864b0c8e 0x15fc13a871718e2 0x145c26983c105de) (w 0x2ddc28986f51982 0x391c001832716e2 0x39c430086570812 0x196c247814502ee))) (q (q (w 0x6fc22a41ed9e7e 0xd841fb41bf8126 0x93c1118a63012a 0xab416d820d03ca) (w 0x145c1e0857f0e2e 0x2dfc28986f51982 0x53c04acb7116ee 0x7b40df8e4703ef)) (q (w 0x3cfc738814502ee 0x180432d848f007a 0x1fa44b1403d87ea 0x2d7c15380f90a26) (w 0xa1450581c50e82 0x18e4013822516e6 0x1f22013c58113ea 0xfe43e440f9991a)))) (q (q (q (w 0xf601e814f111e 0xe4c52e830f1159 0x51420480a6828b 0x1604041889b091e) (w 0xf444488af10ea 0x1eda01ec65b07ea 0xa5c73f4145844e 0x237c0618b0d1212)) (q (w 0xf1a0dfc537097a 0x8945b981bf097a 0x30c76e41bf8252 0x257c4c58b0d0146) (w 0x2dcc0df840b0f5e 0x22cc0948aad044a 0x28e4fb803d155a 0x1e8a061cd81191d))) (q (q (w 0x21741528f71097a 0x27dc02288731106 0x1e2051c03d0146 0x82c34b808b005a) (w 0xb5414d812d0102 0x350c10383cf05ae 0x21747eb84bd054a 0x38bc35f86710bf2)) (q (w 0x3e541238104805b 0x33cc01687da80f3 0x5dc1d88248805b 0x3ef405580b91c42) (w 0x1a5c2b2859f0096 0x1afc3388fd70b9a 0xfe2040c5010a1a 0x4163ed808b8272)))))))) (q (q (q (q (q (q (q (w 0x4a401682750102 0xd7408e87d2805b 0x4a40168b9b16d6 0x42402e804a805b) (w 0x12f43d68f310286 0xb601688d31196 0x2e478e8e6900f1 0x25cc25e83530286)) (q (w 0xb445288a11096 0xb6051803d008a 0x40c109806101b5 0x4e416b82dd0212) (w 0x36c58e87108097 0x2f0405e82b30426 0x2d2c02582d705ba 0x12e33f8b6d0272))) (q (q (w 0x1bdc1b582fb0011 0x181c128810f01fa 0x19a456b822b04ce 0x265a1800316be) (w 0x2744388832906d1 0x8640e140798006 0x4dc1f0860c8103 0x2d7c33f8b6d1c56)) (q (w 0x94a051c9010006 0x18bc22e860b0aba 0xa940518a1b0b52 0x1e206dc2ad054e) (w 0x22c3ba407987c2 0x18b40ce8f08821f 0x16a407d80e701ba 0xb7405180db1436)))) (q (q (q (w 0xa9c5af867f16da 0xef408f40a3855a 0x14043e880a307b2 0x24040018b5f0cae) (w 0x19fc5b6808b054e 0x180c2b240a38252 0x4da004cad70012 0x22c136800900f2)) (q (w 0x2404001867f16da 0x83c5a182d70ffa 0x22c05187d105aa 0x1f5c094867f16da) (w 0x2633f8b6d0116 0x1e7c3d9804b0f2d 0x157a004c26d0012 0x164c5cd88cb06ba))) (q (q (w 0xc11a811d0b22 0x1c447ed8e0e80f3 0xb2c1238b3d1c9e 0x28e00182ad059a) (w 0x1c543888fdb02f5 0xc734824701b7 0x20b4061886c823f 0x3ec0c882548187)) (q (w 0x47c00180c3025b 0xa2413d80a31686 0x1e43e887d30187 0x274406d41378252) (w 0x2d0c001824705b6 0x1e409b87d681b7 0xb4094803d0012 0x212c02587ca8013))))) (q (q (q (q (w 0x22840618045114a 0xb400488a515a2 0x2601e80450252 0x21ec016c08b0f8d) (w 0x1f22004c0090097 0x3e52061c00919e6 0x50c3058a77041e 0x3d1c2cf8b430aca)) (q (w 0x3f5c34b82a50b9a 0x225c35f867110ba 0x4de4498847111e 0x9d409b80790f91) (w 0x21c4094803d0186 0xbda03cc009111a 0xf4446850d0d32 0x244388079110e))) (q (q (w 0x1b7c00b40098252 0xf400486b500f3 0x25cc09980e48187 0x11400480c310e6) (w 0x412061c9f7007a 0xf403c813791be 0x1dc0f040798012 0x5c433b80110b7e)) (q (w 0x1b140808b030d66 0x1df203bc6570a02 0x5dc1d680110802 0xa6403b41018d8a) (w 0x172c2f5862482f7 0x12ec20b810109d2 0xb5c16a8fc30416 0x1b1458182a50956)))) (q (q (q (w 0x5ea0cec6570a02 0x1e5c0ce821f14e6 0x30c0048cf304da 0x5ee03c867f007a) (w 0x6ac030805d0d0d 0x8d408e8c371c4e 0x17ac0a0419d8006 0x12ec20b822109d2)) (q (w 0x1f420a0c6c51f86 0x6743e9814101b6 0x180415284ab1686 0x1da06dc6570a02) (w 0x1b1406d8b03043e 0x8d203bc6570a02 0xc03b87970f5e 0x9d4144828b04f6))) (q (q (w 0x30c01e800902f6 0x72004c04b00f2 0x3e00c800f002a 0x56465808b0fa1) (w 0x2400a85810095 0x22c3e54009801e 0x24025c8a10033 0x1f22004c03d008a)) (q (w 0x1de447803d8116 0x196c37740098012 0xa9c1098e3280f3 0x8947ad89171316) (w 0x30e0a78c211cd2 0x399203ac5c300e9 0x8fc27b40db8b56 0x80c1b78b788283)))))) (q (q (q (q (q (w 0x131403a81c303fe 0x1bc33881770546 0x6ae145826c82f7 0x4428283b113c1) (w 0x1af40ec825b0a6a 0x1c520dfc6570dbe 0x26cc7ed8f8b19f2 0x2e9418185a50586)) (q (w 0x39a429780030a72 0x8c16141e185ea 0x5ea011c0030212 0xa7403a8e2f0102) (w 0x44283835680eb 0x3640128d8b087a 0x42408182c30686 0x1d414980ab093a))) (q (q (w 0xc9c3e78177098a 0xc32b83550eea 0x1d63dd86011c5e 0x1d400189f10f2d) (w 0x3e2c1d0839c80eb 0x7840118fdb0e02 0xc9c1f58b9f05ea 0x22c03a852f0006)) (q (w 0x1e43dd800906aa 0x2a7c1488f5a8047 0x82408184f9049a 0x1cc439089590e92) (w 0x53c0c3872f0e6a 0x16442c98561066a 0xe340d681a9071e 0x41203ac0030106)))) (q (q (q (w 0xd5434c80750046 0x1f32011c0790012 0x8c1fd40758116 0x1f845fd4023802a) (w 0x36fc1e0872912c6 0xfac2898c3d0a2e 0x19fc52680031cd2 0x2061aa832716ee)) (q (w 0x5ee29785d316d1 0x53c37f8e691b7d 0x30b4015828902da 0x2045b785a10d12) (w 0x1e4004802307f6 0xae04587d68047 0x4dc0df808191ae 0xa41c3403f807e))) (q (q (w 0xf0448281f317f6 0x2a2428986f51982 0xd5434c814f0116 0x19fc52680030106) (w 0x2c419087d08053 0x53c0458c0b07e2 0xfc33f8a4d0052 0x2401183fb0006)) (q (w 0x20c025402380f2 0x22011c0230053 0x12ac3fb403f80f6 0x3c209806f06fe) (w 0x2f9c307416d88f6 0x8ea0c3cc3b0786 0x154c2a682f10c92 0x61c0f6c59f03c3))))) (q (q (q (q (w 0x854276827504f6 0xc04587751332 0x1e2a0c3cfc31cd2 0x5b40c38b3d042a) (w 0x22c3cb418782ee 0x6ac0c387af03ff 0x80e4c687ce830f 0x1f3c2d0817b1749)) (q (w 0x22c101827b002a 0x2409b818716e2 0x1e40118601007e 0x240df803e82f7) (w 0x1f5a01fc00f00f2 0x218446b88e9046a 0x12ac0f58010830f 0x1b1423d800f0976))) (q (q (w 0x36420d8af883d7 0x1edc05c831b0876 0x6ac11a87968407 0x7ac001820316e2) (w 0x11ec0bd803f030e 0x8e01480230012 0xa6011857d0029 0x53c46b83f9162d)) (q (w 0xfe43ed417b916a 0x61e45c88df029e 0x2560bb809507f5 0x257473388bf00b5) (w 0xbca04ac327012a 0x2a241e089050d6e 0x232c0a7851300b6 0x14dc2bc880112ba)))) (q (q (q (w 0x1a640018187012a 0xa40bd81bf089e 0x3c00480790046 0x8d42be88d68053) (w 0x21f40018b17002a 0x278c2ff8248812b 0xbf4267892114c2 0x5dc1d48e511606)) (q (w 0x7ac208847b0cae 0x399a0bdc5010d8a 0x5ec7438b71046a 0x8c03c80950006) (w 0xa401f8009001e 0x22bc393889e8053 0x22941748922807f 0xa4011803f0afa))) (q (q (w 0x5ee2bc889c812b 0x61e049845506da 0x227a076c22901d9 0x25745b880ed02f6) (w 0x1d4427b41ab8006 0x8a4199833112b2 0x22c6ba8a3b1246 0xfc0fb88b11136)) (q (w 0xc0d5853702ee 0x25cc30083550d32 0x8c03c8009030e 0x5ea01fc0950052) (w 0x3c049845503b2 0x226c742892282f7 0x180429b817703ee 0x18041aa81ab12e6))))))) (q (q (q (q (q (q (w 0x25401f817b12e6 0xa401180790012 0x5ec0a68972807f 0x2284425857d114a) (w 0xa401f804515a2 0x1dc03c80090046 0x8e28280108013 0xa605f8ff10fa1)) (q (w 0x156201fc27503d9 0x3e140f280430396 0x281c09f82af0226 0x2566fc87d68087) (w 0x273c08a81790409 0x5cc00881c3085e 0x6340c78533138e 0x1ac176413f84d2))) (q (q (w 0x6f45788d870862 0x1ae23d84a50682 0x4fa021c0430fb5 0x195434c8533125a) (w 0x5e649685f2827f 0x5ee29981771421 0x1af412d81c90021 0x29c446141878dbe)) (q (w 0x29c401641ab90ee 0x2fec632845e837b 0x6fe43f82f9029e 0x141469a84a10fc5) (w 0x3f844e583cb063a 0x195429981770a9e 0x33c0de81be8393 0x6ae58980030356)))) (q (q (q (w 0x2c4c0d580cf00e9 0x1e432d848f0392 0x29c444141ab8012 0x6ae0d588b911d2) (w 0x6fe45f815b0f9d 0x9ca0e4c3ff0be5 0xecc2a2832302ca 0x14b40e4837b05e2)) (q (w 0xd0403781790c92 0x3c00481ab027e 0x6fc0878079053a 0x3c004813f0f76) (w 0x1bc65b41658356 0xc17889f10ee6 0x2a7c5068f9282f3 0x2fec0ff83eb0006))) (q (q (w 0xd040b2814f02f2 0x5960d580090f76 0xf74178806f06f5 0x5945cd8bdb0f16) (w 0x4fc1a087bb037e 0x59600780090356 0x6fa0bcc08b0f9d 0x6ac09f81650b06)) (q (w 0xb6a09fc00f0012 0x1cdc0748e4f010a 0x53c00183e50722 0x4fc040408587da) (w 0x63c08a40e987f6 0x4da08ac269040a 0x28d417940e981d2 0x8d428986f507c6))))) (q (q (q (q (w 0x113c0a78a8914e2 0x4fe33f8a4d0006 0x270417c825f0001 0x4fc43f88c30fca) (w 0x2934001844f1626 0x1d8c18340018cfe 0x1c5c0f989630e52 0x1bd466083e31b7e)) (q (w 0xc0a78a891cd2 0x4fe33f8a4d16ee 0xd5409f805b0fad 0x1554526817b0002) (w 0x19fc00180790012 0x22c4043400181d2 0xc074800102cb 0x17940c381368003))) (q (q (w 0x27cc1b940e98caa 0x82c10f821b1ba6 0x241461d859f0c46 0x1bd41ee84d30782) (w 0x53c544805b0a26 0x179430080030d32 0x61c227805b949a 0x3c07486550bca)) (q (w 0x3a6004800100f2 0x42f28187014d 0x3c004865500f2 0x37c025400181d2) (w 0x29c4439404b8002 0x5ec5898083114a 0x293407688a4814f 0xc1aa813f0cfe)))) (q (q (q (w 0x1e4004804b014e 0x5ec68040a78002 0x226c57688b90106 0x403c8009014e) (w 0x3a60458566814f 0x3c33f872700b5 0x12e0258009014e 0x226c6ba84d304f9)) (q (w 0x2400080a70096 0x12e46680168003 0x16e0048001026e 0xa8c1628acf04ed) (w 0x6d40ea8677085e 0xc7401983190362 0x153c7f083b50b92 0x36413b40a78a9a))) (q (q (w 0x60c1278253054a 0xa8c11186450c96 0x77418e80330492 0xe41da85c903aa) (w 0x14cc0bb854d0a9e 0x33c0bc413f8012 0x47a0bdc06b1626 0x28c0588633167e)) (q (w 0x27645b4828904f6 0x33c0bd82f904c2 0x33c015806b1626 0x33c016806b1626) (w 0x16c09f806b1626 0x3c280806b0096 0xb600080790012 0x11400488cd10c5)))))) (q (q (q (q (q (w 0x212c0a6404b8002 0x11402589731142 0x8f2016c02d0002 0x402025c6c516aa) (w 0x16e27e89650336 0x10344fc8a290c3d 0x12c02d8bab0022 0xb42f284fd0d8a)) (q (w 0x1e40048655001e 0x39bc36e40018002 0x2bc15e40098e0e 0x38c5ef8eb5020e) (w 0x89409d8ff116a2 0x60008076805b 0x51a025c1fb0385 0x8bc520405b8532))) (q (q (w 0x28e3a081a080ef 0x2e5436f825b0045 0x3732011c6570d7a 0x17b414d40cf8d7a) (w 0x47e32b9011030e 0x1b1427e88550021 0x29c43eb413f8bca 0x51e094821d0116)) (q (w 0xc941ae8a270b89 0x5ee031878c829b 0x51c43f815b0f8d 0x51e1fd8129043a) (w 0x12fc1b7816f08d1 0x11dc71784290cae 0x30e14280c282df 0xde20cdc105002a)))) (q (q (q (w 0x185c4b5875900d2 0x38bc1c484470a62 0x6861e5830b08ee 0xc045819b0fad) (w 0x1d4000816f080e 0x684000816f080e 0x17d40b786d50372 0x51e000865b028e)) (q (w 0x12fc36f84ad0021 0x1d0415389628337 0xb5c5af8b1b03ce 0xa140018a0f038a) (w 0x56614581588343 0x5ea0d5c2590f51 0x31946158025000a 0x9c3e8400587be))) (q (q (w 0x2b740d08b1b175a 0x53c2038003020a 0x40cd840700ea 0x66c0004025828e) (w 0x1d60a38137004f 0x9c20dac1770545 0x2ddc28b8cc1029a 0x434c852f173e)) (q (w 0x420dfc581029e 0x416381c9895e 0x1240da41d582ee 0x1261a4847300a6) (w 0x30ac5de814d1f61 0x195c21b81070212 0xa3a029c0010852 0x2241ed808d0242))))) (q (q (q (q (w 0x80420281b107a2 0x6d43ba8195126e 0x124029805900c6 0xa4c14181d50bd6) (w 0x91c0df87cf02ee 0x1f1c3cb858101a2 0x180421486570116 0xc0a781590002)) (q (w 0x2d0c0ce4049802a 0x21ec3e98089855e 0x180402481ad0352 0x940a380750093) (w 0x22c404388b880eb 0x9c0018075010f 0x198c4d14027828e 0x36448f82a516f2))) (q (q (w 0x35cc20381050eee 0xefc32b8a9907a6 0x40a384750852 0x24340c28fb280eb) (w 0xc46988df0f6e 0x9243338a2c8243 0x24411881770612 0x35bc56780f5180a)) (q (w 0xfa402e812116e2 0x36421b836506ce 0x11d454082f1096e 0x24609480030852) (w 0x3d644182350f8d 0x204001809110f6 0xf4c6b98075072e 0xefc18a8a99064a)))) (q (q (q (w 0x195c0a3877708ea 0x1d600780010852 0x1d4000804f028d 0x2460a4815880eb) (w 0x2e1c1fd821d0379 0x874015800100ea 0x403a8b8707f6 0x3d600180f48243)) (q (w 0x45a0a3d02d1f65 0x11d418a8a99158e 0x45e00784290cae 0x35c0a4c18f1bc5) (w 0x3d6433b8ccb0462 0x5dc2998fe10a9e 0x45c0908b1306ee 0x1a6403a8b8700f2))) (q (q (w 0x1d600084290cae 0x2462013c00f004d 0x35e00784af0982 0x1e5c1428f8911e5) (w 0x1a1422e8422822f 0xa347c482d7054a 0x6ac3e64117822e 0xc9406b8145022e)) (q (w 0x195c013847708d2 0x403a819b0852 0x10e46f8042822f 0x6840e282ad0009) (w 0x53c1428add05ba 0x10c203802d0f8e 0x66c30084290cae 0x2e1c03a85550006))))))))) (q (q (q (q (q (q (q (q (w 0x40cd80870002 0x1603a81170006 0x35c118899117c1 0x11a429a896b072e) (w 0x11dc003838900aa 0x3c0cd84290cae 0x1d40028027005b 0xe944f940278002)) (q (w 0x3c2f281db0296 0x92432281da8087 0x1560b88a730532 0x6b40d4808910f5) (w 0x72043c13b07f2 0x70c14980a902ea 0x1a1c23981e30696 0xb6c0e58b4301b2))) (q (q (w 0x10c152891d063e 0x66c30084290cae 0x3c00080d100ea 0x344030806300aa) (w 0x244123879700a6 0x21c3e987c7064e 0x66c09b80030c02 0x1d40028027170e)) (q (w 0x66c09b81650002 0x1600080750006 0x399a013c8dd14ed 0xe8c01280070236) (w 0x1415a80750336 0xb402440258002 0x1d40cd83a3004a 0x3c0008005056a)))) (q (q (q (w 0x13bc0c6804a804b 0xb600789650a66 0x2d0c0d4817b10f5 0xabc11a8c710226) (w 0x22c409d80e3020e 0xb43008b11046a 0x2c7c32b80010852 0x945c38079005a)) (q (w 0x10a432b8003000a 0x1600080750336 0x1abc33c82830269 0x68a012c3bf0bd6) (w 0x11d40128043801e 0x1d400286c5009e 0x3c00084290cae 0x961238026800b))) (q (q (w 0x141c28284bf0021 0x9e09b8001000a 0x140426983270a25 0x9c28080a5000a) (w 0x21ec07a4005800a 0x2eec06282ea804f 0x16542c88c628093 0x14e0a783d68097)) (q (w 0x2ccc1ec8e0105b9 0x1a8a02ac14f07c6 0x7a203ac4e10bb2 0x1f1a043c2b11926) (w 0x22643c85cf16a6 0x152052c2851f7d 0xf8c02982b30552 0x1560cc88ac80a7))))) (q (q (q (q (w 0x20aa054cff10fb1 0x2d3c3ec40d785f6 0x45e4fd88808227 0x72208dc0e30fb1) (w 0x331448241218982 0xfac289851707c6 0x14a09ac0bf029e 0x53c1f58517166a)) (q (w 0x4ee2fd87d880a7 0xa7a0a2c00f0385 0x3c170414b801e 0x5660078918829b) (w 0x74a0b2c00f0b19 0x3c01b4171801e 0x5d6007825a806f 0x7e20bdc00f0505))) (q (q (w 0x3c035418f801e 0x61e007818680d7 0x47a011c00f0045 0xcfc18b400f801e) (w 0x65647a87d8823f 0xac407889750721 0x30443eb4199829e 0x254321419b937e)) (q (w 0x1bbc23c814f13f6 0x210c02987c6812b 0x14e04a887f10f6 0x14c23e84790d19) (w 0x66c47540538dde 0x1bba0cdca71012b 0x66e0cd805302d6 0x53c14288f30fad)))) (q (q (q (w 0x29c40d0c8e9033b 0x34044419b8336 0x22140cd86ef10fe 0x53c1fe40898336) (w 0x5ac44181a3850a 0x66c37780530112 0x194c2fb8f608113 0x194c1c28d3682d7)) (q (w 0x27ba0cdc5cf0852 0x1bba0d4c8890736 0x5ae044805302d6 0x1b444cb869113e9) (w 0x6ae3c486530cc2 0x1e24377890f0221 0x14c044816b0356 0x297446441118dde))) (q (q (w 0x27dc44641ab9132 0x33d44fb8898835b 0x1e2400681ad835a 0x6f608886ef02d6) (w 0x6f40dfc9f71125 0x444377816b0f12 0x70e4fb8888837b 0x1e2408881bd121e)) (q (w 0x22402986ef02d6 0x5641e6813080a7 0x12fc25685c10472 0x130c014888c8113) (w 0x1bbc00689890f5a 0x2245a987ce8053 0x4462e7847f0336 0x173c0c98003010d)))))) (q (q (q (q (q (w 0x21e02986ef0222 0x4d2088c9891719 0x238c08888991bf2 0xc2278029010e) (w 0x66c04480548053 0x22bc45d868d08fe 0x1bbc029800d0052 0xa436886608053)) (q (w 0x1bbc029847f0ca6 0x17dc0d687888053 0x194c0068029009e 0xa602986ef08fe) (w 0x15601480951169 0x13c2fb81bf0f11 0x11fc329802900aa 0x1f6a014c0530dde))) (q (q (w 0x17d4298882911e6 0x27d402ac47f1e5e 0x21e0a78d510156 0x1eaa044c5f50a61) (w 0x1544fa80b71912 0x1b9c044814f010e 0x29202aca830112 0x21e0a786f913ee)) (q (w 0x22602a847f1e5e 0x2a0c04481c31171 0xa402a847f1e5e 0x22d202ac6ef00a6) (w 0x2a0c79780550342 0x1bbc029847f0052 0x23544cb88d28053 0x29fc37180d480a7)))) (q (q (q (w 0x40c08480dd00c2 0x53c12388f111be 0x23c202ac9f5044a 0x23cc3ee40619236) (w 0x25614289970113 0x220a030c14f00c2 0x22ea05bc885132e 0x36d4030809d813a)) (q (w 0x3bf2030ccd508f2 0x265c63688d304ea 0x226206ac00d11aa 0x3e4206ec90914fe) (w 0x2a244ba807501e2 0x225c47888df0562 0x3bf41428003029e 0x53c06a80dd04ea))) (q (q (w 0x148477e40d580c2 0x221443889f71106 0x356030814f01aa 0x22241cd8cd503a1) (w 0x18666a806101aa 0x1b8c1c181851399 0x15433a80af14fe 0xc0a788df048e)) (q (w 0x14e4cb800d00a6 0x14c47882850111 0x53c23c8db5016e 0x22f452e888c80a7) (w 0x2262fd87c880ab 0x22454483e70331 0x156158805500ea 0x1544478a5d117d))))) (q (q (q (q (w 0x144a02ac003001a 0x21dc43880bf0806 0x14c0a7805510f6 0x6ac442405580c2) (w 0x184029805500eb 0x2fc4f788c680a7 0x27dc441405593ee 0x335404e40b790e2)) (q (w 0x35623c8db5013b 0x11f445681a910e9 0x14c06a80611b6a 0x1e244cb807481bb) (w 0x18402980d501ba 0xa82029c0290dde 0x67c2a9406194e6 0x3a2c1d783b3019e))) (q (q (w 0x17b40a58061172a 0x194c77e85b502e2 0x225a030cc1d0a1a 0x21a03ac14f014a) (w 0x40a030cc1d00c2 0x27bc3e740878ac6 0x10d405f8df90f8e 0x15403a40a58dbe)) (q (w 0x307403080a5016e 0x156377802900a6 0x15460e8cd50d19 0x14e377802900a6) (w 0x53c04a85470bbd 0xa40298547013a 0xa40298d950dde 0x3e6c12240298dde)))) (q (q (q (w 0x136c6f3839114b2 0x4a029c14f197e 0x335a02acf690052 0x1e5a030c029076e) (w 0x18401487a70fce 0x3da43c484c300c3 0x4c06f80f8812b 0x25444480291ed2)) (q (w 0xa47b4801301be 0x1e2425e8060813b 0x7204ecf69013a 0x1f42036c06d00d2) (w 0x30a052c14f182a 0x3400180a5034e 0xa40c4809d1ed2 0x14c07f8710814b))) (q (q (w 0x2fd405d80af0dba 0x894489824716e6 0x258a029c14f050a 0x22d2057c2251bc2) (w 0x12dc04e80a5033a 0xa4095806180c2 0x2740308034813b 0x2f8a01ac09d1af6)) (q (w 0x18626e809912f6 0x3ac6768cbf0881 0x27669880548133 0x225c44c84891e5d) (w 0x2740148355012a 0x33645c640299ed2 0x15407588f11176 0x193c42c803a812b))))))) (q (q (q (q (q (q (w 0xee02a8f69012a 0xa401d80f91111 0x284a014c055013a 0x238c45d832b00a6) (w 0x26201dc00311aa 0x53c1238f9b034e 0x3d447b080550006 0xef4057405380aa)) (q (w 0x2324156812101b6 0x2fd465f87b9012b 0x53c7ba80071416 0xd447188bb110a) (w 0x26602980550006 0x193c42c81a310e9 0x14e7b480530132 0x19fc02980751111))) (q (q (w 0x1252014c09d0052 0x1542418c5d1a62 0xa41408f69006a 0x14e6bd80548053) (w 0x1c04a40298052 0x22145fa82d70f72 0xec0a78cd9197e 0x22ec471828501d6)) (q (w 0x14c04e8a751132 0x1b04300800d0006 0xd47b480290d9a 0x1a72006c07900aa) (w 0x234a014c5d509c2 0x318c471403588aa 0x1d4201dc5950b22 0x1b6427a83e90042)))) (q (q (q (w 0x1f72010c74b17f6 0x1445440538116 0x355c458405591e2 0x143ee40758b22) (w 0x1445d40798f96 0x103419d40959136 0x228400288e28133 0x2960458078813b)) (q (w 0x21e401a804f1119 0x21fc0278892806b 0x2de0af88a0815f 0x210205dc0010349) (w 0x318c0eb86a30c56 0x221205fc2b10096 0x2262061c873000a 0x16ac5d740cf8002))) (q (q (w 0x12dc3cb40d5948e 0x1c5d583d481b7 0xd342188fcc81bb 0x3c623d865907e6) (w 0x1004281818f19ed 0x90a07cc6c5027e 0x3403b40ff83e2 0x1fc7ac8077828a)) (q (w 0x14cc27784a3074a 0x1c8a081c00d0cb2 0xa1c53f8265059e 0x65a088c00d0562) (w 0xab47da8d7909aa 0x33b42c0832b1c4a 0x10b4221412b81d6 0x380c32a8377005a))))) (q (q (q (q (w 0xd8a016c00d1fce 0xc4403884770686 0x3641be4071801a 0x4c62e782b12012) (w 0x332a09ac44b0491 0x4fe11884cb0d1e 0x30c43a85fb0f8d 0x4dc25a807102aa)) (q (w 0x4d600681348297 0x12d4158833905ad 0x192409a82750986 0x5dc2da83b919ce) (w 0x3e1403c4159801a 0x4d413a8159012a 0x16d467383b90c92 0x340bb8155096a))) (q (q (w 0x130c08887b2826b 0x9946e981cb13a2 0x56602582b1029e 0x22c0ac80db1f6d) (w 0x566001804b0246 0x7ba09fc00d027d 0x14cc650813f0292 0x10a40bb8d1d0cb2)) (q (w 0x274052413f801a 0x4fc0aa81590293 0x4d60a58137026a 0x4d40aa80b70031) (w 0x340ef4019826e 0x6409bc8ed026b 0x52e1118f66827f 0x3409a81770492)))) (q (q (q (w 0x2ac67487d882d7 0x4fc26187b502d6 0x47a0b5c019026a 0x640b58275053a) (w 0x66006813f026a 0x59208fc4b5116d 0xc44253848102c2 0x2474175413f801a)) (q (w 0x374c0a78683018a 0x31633280030562 0x1c0618a6710e9 0x1c443f41618032) (w 0x20220b0c161114a 0x21ec43a853d0052 0x228429e40298cca 0xa408580710b3e))) (q (q (w 0x173c63782b9057e 0x5dc001801918a6 0x99443a4029801a 0xa46dc807110f6) (w 0x340b081770a6e 0x21d42fd8f108053 0xa42be8db900e2 0x58430081770a6e)) (q (w 0x2740ad4029801a 0x584014809500f2 0x12c06280188053 0xfec00c86651c7a) (w 0x40c465826480e3 0x235c13240c580e2 0x22d2062c071018a 0x1c406288af0206)))))) (q (q (q (q (q (w 0x2284132889a818b 0x374a038c071018a 0x53c3418bd70092 0x12633280030562) (w 0xc062c23500f1 0x1c404e80190217 0x56e67a826480e3 0x18041aa8019043a)) (q (w 0x1c401483fb0b12 0x584538809482c3 0x322014c02900e2 0x1f34075800300c2) (w 0x18600c8d4900ea 0x6d43d1829302f5 0x1c60068177000e 0x1b541888eb91611))) (q (q (w 0x18dc038887f11d6 0x60c26987090ab6 0x36346c18d77047e 0xdc4379822d084a) (w 0x3ad40b180ab00b2 0x53c0488cdb020e 0x5dc001867f086e 0xa403080eb0032)) (q (w 0x37bc39d4071801a 0x3cc3798009084a 0x14540838eb500ba 0x53c0488cdb0e82) (w 0x3ac26a80030256 0x64030805d801a 0x1c60148071086e 0xb415a82f7115d)))) (q (q (q (w 0x22ec45a800710ea 0xa4227806100e2 0x1cdc2ee8f8a805b 0x10946f7823f1292) (w 0x3ad41b886f3045a 0x336c73483eb020e 0x1354001814f0122 0x10dc030c00d01d6)) (q (w 0xfec01680290032 0xb6583809e8053 0x30c25b82b10f46 0x1c600c867f000e) (w 0x10dc03880af1149 0x167c61d851c80e3 0x18ec192854d0fea 0x1e9c23a826f08d6))) (q (q (w 0x134c09280d9096e 0x12c04d895b0d06 0x5dc00186650562 0x3400c80710a1a) (w 0x88c1ac824880eb 0x9ec5f481f1049e 0x5dc03a892904ea 0x1a0c001804b0136)) (q (w 0x199463183c90562 0x3400c814912b6 0x1e9c081835080eb 0x1c41aa8075096e) (w 0x27c158807880e3 0x640388b210516 0x9a038c0290102 0x1e00c867f000e))))) (q (q (q (q (w 0x1e003813f10fd 0x1644115832d0701 0x34b4711868304aa 0x199413f82b118c6) (w 0x160417b407581d6 0x1f7407c801480f3 0x64003807500f2 0xabc0b140078a1a)) (q (w 0x1e659080758272 0x20400c8437000e 0x2c12003c02900e2 0x167c1248ca101a2) (w 0x13d431b8c3b0446 0x6bc3a882e7084e 0x9d413d85dd0baa 0x20d46298b431cf6))) (q (q (w 0x28844ad8c631436 0x14dc332804b0562 0x5dc001867f086e 0x3e2a038c00d0032) (w 0x1c40a44025804a 0x19fc07a40718a1a 0x1d406d409190f6 0x92038c071086e)) (q (w 0x1c4145814316da 0x4fc001867f0122 0xa400380190c02 0x31ca012c11b000f) (w 0x8840da4029800e 0x1c600680591ef6 0x1c40a78025020d 0x1c01788e70052)))) (q (q (q (w 0x9600388b7001a 0x94014c14f022d 0x3400388b7005e 0xbe1458194804b) (w 0x9425b87b50032 0x12dc43a4007800e 0x4d400340198f46 0x9600681e0800f)) (q (w 0x34494803f13bd 0x122c324805a807f 0xa740124071801a 0x24600681770b6a) (w 0x1c9c0008d671131 0x40448898815f 0x1c7c10b40c3800e 0x2144ac8fdb1666))) (q (q (w 0x144c28b84e103e6 0xb5c5ae81c701ce 0x12c4e48b47063e 0x292042c14f0562) (w 0x404280a591c6 0xc05780070186 0x354c16d40af800e 0xf041578b3517ea)) (q (w 0x1f640a785131512 0x30e0a788db1852 0x301c1108c730369 0x239c44080c30f22) (w 0x3843ec40c3801a 0x1c44a80c30193 0x4ec47740c391b6 0x37c47688a7001e)))))))) (q (q (q (q (q (q (w 0x239c00388950186 0x3e0578003001a 0x51410c818b0545 0x5cc0368791003a) (w 0x19241188af50832 0xa743ec8249055e 0x340bb829311da 0xc340dc84c680db)) (q (w 0x1924118854f022a 0x340bb80070492 0x323415788a71772 0x23bc300850d0fb2) (w 0x1b433f86d50cfe 0x180428680a90156 0x2bc007813b029e 0x1b46ae80a880db))) (q (q (w 0xa40578007112a 0x3e09a80af001e 0x922009c0df0025 0x34068406d801a) (w 0x2ae00680ca8153 0x8ba057c00d01a5 0x3414e40c3801a 0x346006814c8197)) (q (w 0x1c8a069c00d0601 0x3437940e1801a 0x3d6006834e81e7 0x3022081c00d0761) (w 0x342434115801a 0x31e00680c6822f 0xa4a066c00d0199 0x3401b411b801a)))) (q (q (q (w 0x1fe006807e806f 0x5d209fc00d02ed 0x34080414d801a 0x58600683a68203) (w 0x61a011c00d0045 0x3402d4165801a 0x9ec14482c8801b 0x16e49488fb12a6)) (q (w 0x1ea404f82750049 0x16d4444813f0122 0x1c00088bb0562 0x4fc01f4025801e) (w 0x22d401288b91112 0x3c00380011176 0x9409a88b6804b 0x10040b04025801e))) (q (q (w 0x1c44b86cb0ff2 0x58625e81048123 0x1b2c00d8037002d 0x4fc208804b020a) (w 0x94025816082d7 0x6c13a809e82c3 0x4fc44187a30d96 0x5c2008036813f)) (q (w 0x5e09f86cb0036 0x5ac04f81230f6d 0xac446f800302c2 0x5c476844f00aa) (w 0xc4a00bc02519aa 0x5c00dc007007e 0x64454b4037827e 0x24a45a78bc10512))))) (q (q (q (q (w 0x2bf43da403f8272 0x113c04e80c480ab 0x3dec08e87d8813f 0x5141ca8100818b) (w 0x4fc038811b02f6 0x1f6462682330d8a 0xcfc089407199aa 0x23bc03881019aba)) (q (w 0x1c01b809f112a 0x5c0128cd50006 0xde066801c802f 0x454a82ab0265) (w 0x4fc00d4071800e 0x454a807112e6 0x1c600b8025000e 0x25cc09980930121))) (q (q (w 0x4d412b4091800e 0x5c0388699000e 0x3360c8843a813f 0x2fd4157841d18ee) (w 0x44e15780eb04aa 0x3e446887d9189a 0x225446d88a711de 0x27c0488007026a)) (q (w 0x94001801700e2 0x254c2c8851c802f 0xf2407f8a96804b 0x19943508953004a) (w 0x5e00b8080804b 0xfea038c13511cd 0x1e844b14081801e 0x18b43358329030a)))) (q (q (q (w 0x3dc48a81b702ce 0x2462e788d90562 0x21a04fc57d0261 0x230444680b90286) (w 0x1c043c47b013e 0x6c0408017001e 0x18bc642401b827e 0x23443ec82b1122a)) (q (w 0x4d400b801b013f 0x61404880be8037 0x12c0b380f70f92 0xb0400380030562) (w 0x36a2048c0170b9e 0x1d1c3a886db12b2 0x157c1e286d909ea 0x39c315862d0cd6))) (q (q (w 0x368c34f8b4312de 0x24205cc5cf0582 0x6c00b86010252 0x5a00dc015089e) (w 0x6e00d8135013e 0x19b437d80971a59 0x258c1c8822b04f6 0x514061806c8123)) (q (w 0x27e04d87c6812f 0x2a5a05fc00310f6 0x1b62061c2c1184a 0x444d383e90922) (w 0xc941a3818306ca 0x17342ea856b0ada 0x38da07cc659089e 0x3e407b900911b2)))))) (q (q (q (q (w 0xec06182b11cfa 0x3c00180bf0b12 0x7c178859f0cb2 0x4fc2a683b5063a) (w 0x20434c80f1000e 0x14cc03f80170c02 0x1dc059401f8036 0x15ac2b68347031a)) (q (w 0x25a03bc6590aaa 0xa8a04bc0f5031a 0x1dc04b8ce503fa 0x4d400f88ed02e6) (w 0xc7401980390cb2 0x1c09f854d076a 0x1804040869901e2 0x6c299807f002e))) (q (q (w 0x339411189e4803f 0x19fc2e481b1022e 0x153403f83b5003e 0x14cc32c80f10072) (w 0x1804003813f0036 0x6e0408699002e 0x1f2a00fc00705b1 0x7c02288a10136)) (q (w 0x7e00d80810006 0x4e4b980131ced 0x1c00d869904ad 0x225200dc135003e) (w 0x25445b401f819e 0x1c00080528067 0x20e203bc01b013a 0x5c0b6879118fe)))) (q (q (q (w 0xbe01787b480ff 0x180403d813700fe 0x6c477806b002e 0x3c01980771102) (w 0x4455407b8036 0x6c003807b114e 0x402288ba80f7 0x1fe09c8112808b)) (q (w 0xc3ec88db01be 0x3c00d801f008a 0x343a040c07b000e 0x2564778533125a) (w 0x13fc04a808111a1 0x11445b8881157e 0x7c007807b089e 0x33203dc0070036))) (q (q (w 0x321431a8cf30512 0x4e4040cbf5153a 0x236c04ac8d10fb2 0x25c29980a6812f) (w 0x4fc00b86010006 0x229c2808355003e 0x12f409b800700f6 0x1dc00d803311de)) (w 0xa7801e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17114497145),(1,67),(2,17114521721),(3,1876181),(4,14647174209520560816132),(6,1031422182813835412),(7,1876065),(8,14631420108),(9,963886876812312661),(10,1884262),(11,1876080),(12,959376678235734044),(13,1876095),(14,9798992004),(15,136353669955668),(16,10323037394718441284941709041398854974782417575954),(17,1148557009375387838),(18,21104030011615395891656518512518119486),(19,16913072200),(20,1117002666804650081),(21,16107044970),(22,9298059818841827426333),(23,136349911851128),(24,1368229),(25,1117015861346697302),(26,69521536221187227937046600),(27,86321663197318),(28,8449626715836416032917),(29,2080875),(30,14227947604),(31,38388006936221094739722271),(33,1148550411634614487),(34,7821987007332795211861),(36,572025879669850209),(37,1040491),(38,136354475212887),(39,123709488275657),(40,8486484176836352336015),(41,17046683754),(42,1116978478018699384),(43,136347965653079),(45,4686036006255144189998),(46,311998673296395308764418965577),(48,563012082338553940),(51,8523332621290379026567),(52,13490004103),(53,1148544913673740489),(54,103366039732372),(55,13490069641),(56,16107110512),(57,8301940153461960220805),(58,47834393206812),(59,15368921174),(60,68725315895327),(61,16644874312),(62,2069021205924941992424633714917380),(63,37782843036619384214274079),(64,37782843036618283427299359),(65,66527433515093),(66,69825498619970),(67,38219868953355450349146077629239926880),(68,116556756164692),(69,868383),(72,172884213733429149520914540795885496025116),(73,16979255381),(74,74961886881396846458740802),(75,9150620957201763311682),(76,132506252427473),(77,69826102444063),(78,69277353599062),(79,900789751576592450),(80,1148550411633352743),(81,2150175600420029868130521273597983),(82,139646433435734),(83,136354811060310),(84,14295474325),(85,14295408787),(87,14295408773),(90,1823994134915096582),(91,117656066662507),(92,21103786607845476321378113791602475070),(93,1139528367697019001),(96,1139536064412590180),(98,136352864796792),(99,10537312403),(100,74957828512119591644241986),(101,16980091037),(104,12685000861),(105,1026939476592099475),(106,4612235514763444789325),(107,468421095860019205),(109,123709352558620),(110,9408974517204221075657),(111,8322211925),(112,37480611392548597035008028),(114,1139536065151549513),(116,139102583947370),(118,299615343341157876767220367426),(121,25389877308237277976117252),(128,136349911810133),(129,1153061709319749811),(130,16912449642),(133,567522280646459478),(134,468429893160804397),(135,9664544784),(136,38387970074259794784796716),(138,10773366968939539103748),(142,253960),(143,1139547059461750880),(144,14295875741),(145,572015431691812893),(146,172884214037719771400895046905768081457174),(149,311997464038493768411825905730),(150,2150190459327278769558703166464021),(151,5704507421),(152,7969961783588983472231),(154,249),(155,16912449656),(157,136347965653089),(158,77077876451015018109108344),(159,1876133),(160,7099155351185709521707718259490838),(163,279806488106237627428247937030),(164,8456708182),(165,16644464760),(166,9445881522749001572557),(170,139102516093015),(171,69825498406943),(172,76473413487117223825571913),(173,572025879736959073),(174,68177841807427),(175,68177841971287),(177,391859351230611484),(178,9408979023553701462231),(180,3984965149814423920645),(182,1013428127148515473),(183,9408979020253421543625),(188,15301689444),(190,6509813768),(191,69826572435503),(192,262463237744553761984366157830),(198,15503581351),(200,262474421304599456974683562005),(217,4685981959758664695830),(221,77077544414125840653402246),(224,32040297616812779986280454),(230,1013423179211972742),(231,468429891147636781),(245,9408924968811555791005),(250,4686036006255144509462),(270,1080973868913197153),(272,16174686353),(282,68726590816287),(283,69827377815599),(287,47834259382294),(291,4899209223),(305,314474250589811576729480953878),(306,69826102739041),(309,38387564205351728073539616),(318,1148550411634589783),(323,69826102698013),(330,563012082606973001),(349,8892371093252916764838),(361,33853833920188962826453008),(367,8892344039765556953224),(369,279806489139381418888288976900),(370,314470926044023834573554679852),(386,8892371098751414640836),(393,14228103252),(395,136347495399456),(398,954875284611965060),(400,2535600813381837659179323104575492),(411,12027736546106405347334),(415,136349911810081),(440,5838544903),(442,130857387499655),(446,534855082268683806469490794558),(463,1148550411634417799),(469,2576175535806227546357594484736031),(477,138554371768461),(481,508966138500735024),(492,279806488733480985624857493553),(501,62128917159968),(509,1835104),(553,38387564205356126589927447),(565,999917878962077846),(567,14966317087),(638,1148550411634614491),(639,9150598488138068492316),(645,116556286443604),(650,436896997912944672),(655,17614218290706688381977924330357768212),(657,144295676237469191225163156114291038543892),(659,4094124063),(666,15436906723),(673,139096341798942),(695,130857387475110),(698,508967238012370989),(715,8523409194030192042134),(718,17614238573116594006839822205619388460),(740,1135039063399170220),(750,1842040974185308206),(753,13503584176538181550126),(761,139104328728733),(762,1148536116775346377),(765,8523620383),(833,68727664525357),(837,6912925703),(873,3837386693622570016800),(877,1769950938648330244),(879,1148557009375387855),(880,1751958533056086060),(886,3252489),(900,3763487111394867273767),(904,1783483730447679532),(963,8523751441),(967,68916741666351189186887877),(1022,68727060545581),(1024,68726255427661),(1049,69826438160422),(1052,7583809553),(1064,56630687899679),(1105,69825296850966),(1120,1035896090862026780),(1149,69827377741886),(1161,5838733332),(1165,138546988941409),(1171,1026889442101403678),(1172,8523849788),(1193,69827377872958),(1195,139103320653852),(1197,8523849822),(1201,262470492037476332793191841836),(1206,127002116546622),(1209,138552828133500),(1226,8523235366),(1232,508960090515644448),(1237,69822209851423),(1238,69825498316831),(1242,68727664844845),(1252,8523218976),(1260,37783101295547712356818964),(1261,486445941139349572),(1264,9335160511064878801074),(1270,6510329887),(1271,55531042054164),(1277,62128917127200),(1308,5839142982),(1324,1787969188669833225),(1330,554002134774620228),(1336,7584096329),(1360,69827377897573),(1371,8389001245),(1375,5839167517),(1382,279807395833728110513388732462),(1391,896273507364388902),(1406,8523849757),(1410,1135033560404377661),(1417,1080989268317249641),(1432,218257487486980),(1440,5838979091),(1441,507923),(1447,2147737620),(1454,8523227183),(1455,8389353532),(1462,16912310332),(1466,68726054076475),(1470,69827176046639),(1484,3288719382),(1487,3837386691975785865248),(1489,468430992873758767),(1499,9408924972110828986569),(1501,69827377455136),(1512,1026937276494618756),(1516,68722698223645),(1524,33854018585804027250196524),(1530,8389091360),(1533,6107603012),(1536,8523368657784785150088),(1539,1117003217701371920),(1543,9076798002144061571218),(1555,46731391918109),(1556,53331481591825),(1565,8389492827),(1574,16643981345),(1580,4624924243810295344893577338617988),(1585,8523825262),(1588,16643981350),(1592,3154378774),(1598,468430992873742368),(1608,572019281996029983),(1632,8388976672),(1642,136905372737751),(1645,6509740052),(1657,491551),(1658,69827377897575),(1662,1071983720075550921),(1671,1117016416471720056),(1683,6308945982),(1685,1071983719337238694),(1686,8523235350),(1700,8523538463),(1701,68723637747741),(1702,8389115933),(1710,1116978477548609557),(1715,8523620439),(1723,5839044627),(1730,2555846082366163931527589801771038),(1734,5838782483),(1735,563017029335531597),(1747,4464566973385440542788),(1755,30830043577577798159613956),(1757,3911007015289644908566),(1759,217711691284512),(1760,572019280922140734),(1783,7181320242),(1797,6308945958),(1804,8523218975),(1807,69825297104934),(1810,5839044670),(1811,393247),(1851,1139547059529613432),(1882,2147663877),(1889,11207589910),(1897,32038969464750270773895174),(1904,9150666049822886010953),(1934,1946337300),(1947,136347495702615),(1963,123153825923159),(1973,69825095983126),(1998,139102515347484),(2052,8523726870),(2059,68725181480980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2715732 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1c00d8101003d 0x25203bc077014e 0x25646d80df0006 0x340dd82231d85) (w 0xed418e85c90016 0x14cc2a680390a9e 0x180455f84ff012a 0x22dc049813f002e)) (q (w 0x113c03d835511de 0x6c00f804501d6 0x4d403b8007001e 0x25cc05d8012800f) (w 0x3602580488017 0x17ec3e982871f39 0xfec044800d1236 0x85c02f8108801b))) (q (q (w 0x39c59887191da6 0x9e46dd87110dc2 0xb5c5ae804b038e 0x72007c2b11392) (w 0x992009c0ab015e 0x160c158847706fa 0x1c3e787d30f8e 0x1f4c0d940178bf6)) (q (w 0x53c00b80d90006 0x56c08840178bf6 0x9ac109820f0096 0x5c1f785891342) (w 0x5e09d800d029e 0x5fc10980ef0381 0x228c0ab8c911c3e 0x6e15884e5135a)))) (q (q (q (w 0x3400b888f0f92 0x228400d87ca802f 0x361fd800d002e 0x341fd80030109) (w 0x5e0c682ba801b 0x276a00dc0c7006d 0x3200ec2ff0b46 0xde6b3800d826a)) (q (w 0x1c46280c1118d 0xdc7ab800c8073 0xde2c18082801b 0x5e2007c143001d) (w 0x1f3a024c007117e 0x363c291404b846a 0x265412a80fb0c6a 0x14345ae81f105b6))) (q (q (w 0x256c1e482b1001a 0x35202fc66518c6 0x16c4b180778af2 0x23ec5be83c909d6) (w 0x2eec15b89ab12a6 0x1ee0248665136a 0x7d412880770755 0x19944da807b024e)) (q (w 0x1ee024895b0562 0x1c21480d3181d 0x1a6401d808a810b 0x3c4ab87da8113) (w 0x3e00680890006 0x2f45ba812d0641 0x16c28f841f0a5e 0x353402f88010122))))) (q (q (q (q (w 0x23ec1e4800d0a1a 0xc4a9859100f6 0x1245a186650d06 0x92c56f405b8562) (w 0x124c06c863708d6 0x1dc00c8091024a 0x14342978afd046e 0x1ec47d83c909a6)) (q (w 0x1a0c00189530b22 0x11d402482b10cca 0x3402d8313009e 0x2c1406c859680ef) (w 0x12dc03b892903ea 0x23ec269805b0626 0x19fc1588049001a 0x2d7c13d8be880b7))) (q (q (w 0x17c34180250716 0x14344a985911002 0xc1588049001a 0xb400c40258cca) (w 0x94189804f096e 0x19fc02d85790b0e 0x3428682b1001e 0x2284074400f8092)) (q (w 0x3c454800d096a 0x212c03d87ca8033 0x3e00780191142 0x3c7200cc4bd026d) (w 0x225400c87b51aba 0x4dc09a80e3096a 0x3400781350fb2 0x9609a88a68033)))) (q (q (q (w 0x13c1a0878f0609 0xb6003847b0822 0x31a470c82110321 0x2d3c3ec88db0006) (w 0x31345fa816d0f22 0x15401688d10fb2 0xb6006804f112a 0x188a01fc003007d)) (q (w 0xb7c1dd8d0f0bce 0x105c110811d00b2 0x225401f88d1018a 0x236c33f800d096e) (w 0x6400787d9005a 0x352c3da402d800e 0x640078c4d005a 0x940068cd50562))) (q (q (w 0x3c0384019801e 0x1574712400f8032 0x4024158883303ea 0x6600780eb0092) (w 0x352400c85430fb5 0x15c0074019801e 0x3002007c1350032 0x13c043841300de)) (q (w 0x3c006850d08f6 0x660078787021e 0x11d40ac81310069 0x3c300800d086e) (w 0x21e409188c0804b 0xec012803d0172 0xac434c800d0a1a 0x11bc3e34025801e)))))) (q (q (q (q (q (w 0x3423a8159010a 0xb632c800f0c02 0xb9201ac003013d 0x7421c8bfb0042) (w 0x26c2c181cf087e 0x1a64006850d0076 0x95200ec2f9001e 0xdac02080fd1b6e)) (q (w 0xbe45a180d71b4e 0x181c5328c628043 0xb5410780210c0a 0xd417c801d05ae) (w 0x942aa802d007a 0xac45a181050032 0x1242c1803b0006 0x98a00cc00f0d32))) (q (q (w 0x84c09c820f01c6 0x12d444a812f001e 0x3409b88db1c4e 0x30ea00cc0190fb2) (w 0x1d4411a84f5124e 0x175c2ea89290bba 0xac447d89530b22 0xc007800d0a1a)) (q (w 0x3609a80070032 0x1f2c00688a10115 0xac4229400d801a 0x173c2c1800d2012) (w 0x342278039001e 0x370400740198cb6 0x2b340b4401d801a 0x18cc11581c11b6e)))) (q (q (q (w 0x34b412a80470bae 0x3ac7128f6b2012 0x2d0400c815f02ba 0xe40078583003a) (w 0xac432d800d089e 0x64550800e8033 0x744b688bc803b 0x640078cf5001a)) (q (w 0x1f62006c0070562 0x3609a800d0112 0x3e00384bb18b1 0x12a00cc00717a1) (w 0x1401c8007117e 0x1c00188c51192 0x40c4f0401d801a 0x1b7c0a686ad0022))) (q (q (w 0x195c0b280230d7a 0x8600681488023 0x840aa815f0209 0x447180528047) (w 0x1932011c00d0046 0x155429a84290296 0x229c32b88ed0ce2 0x1c006802311de)) (q (w 0x83c10980e0804b 0x309c6798e270a4e 0x1f64626801111ce 0x23bc46d85550a6a) (w 0x3400f88a711da 0x460128023000e 0x39dc08f80231e6e 0x8c4768011089e))))) (q (q (q (q (w 0x3404e810b0023 0x1ed414583168047 0xcc0a78121004b 0x23bc453804f0bea) (w 0x53c040402d801a 0x7c46d80030fb2 0x340088023005a 0x3c2558050806b)) (q (w 0x54c20984bb011a 0x82c3c88c0700e6 0xb41578e271072 0x7ac473847b0aaa) (w 0x229c47780350066 0x1f6400680110046 0x357480b400f8046 0x3400f87b50516))) (q (q (w 0x44016800f006b 0x18c0be400f8046 0xb45d182d2805b 0x15ec6798e270512) (w 0x443ec814f17ea 0x3c00e888111b6 0x8c4408a710046 0x11d40424039801e)) (q (w 0xcc280800f0cae 0x8c47788a70072 0x25c008400f801a 0xc007801f0aaa) (w 0x1672007c00d0046 0x2e7c61485131982 0x15e42978bf518fa 0x1bb46df402382a2)))) (q (q (q (w 0x10946f7802300ca 0x3ad409580f3045a 0x18466d8c7d020e 0x1a2c0758083029e) (w 0xfea011c00d0af2 0x20c03a803981b6 0x15e400181190046 0x2fd408681808047)) (q (w 0x2adc78e8b6d0da6 0x19fc297828b0286 0x8c03c87970af2 0x20c00180eb0d16) (w 0x15e4041801f0af2 0x34007801d0022 0x2a406e813c803b 0x23bc008867f009a))) (q (q (w 0xbc006800f003a 0x1fa011c01d0022 0x8c00f88db0006 0x3400e8011001e) (w 0x3a008c01d0fb2 0x74008888110a2 0x292007c01d0fb2 0x161c0764011801a)) (q (w 0x10dc0418045006e 0x1c00688c911c6 0x34030805c803b 0x23c411a87dc8047) (w 0x4400e801f02aa 0x46006800311c6 0x134c70580a108b5 0x1c2200ec0eb04fa))))))) (q (q (q (q (q (w 0x10946bb8d8d047e 0x3ad40b1837101e6 0x3ac0a78cdb020e 0xc03a8039003f) (w 0xde1aa8001086e 0x94c31a807d1471 0x3ad405683711b6e 0x50c78e810718e2)) (q (w 0xd5400180eb006e 0xde0088021001e 0x1c441f785e30ae9 0xa9c00488e90eca) (w 0x58c6388eb50046 0x7c10e82470a2a 0x3458980eb029e 0x2dc082401f800e))) (q (q (w 0x5540134005800a 0x30ec0a040238002 0x2417184250e92 0x91c4898eb501e6) (w 0x2600685a101d6 0x349c1f48c3b1b09 0xb44166860f0786 0x16840048689001a)) (q (w 0x1d43e787d30056 0x2c4c0028023000e 0x55400a801d003e 0x1c0018001086e) (w 0x8401b8011001e 0x51c00e88c28003 0xd6c08a88bf117a 0x28e411f833706be)))) (q (q (q (w 0x1cbc12986330c6a 0x2d436d8db70e02 0x31c475a80ad06e2 0x40a18f1d020e) (w 0x84001800f01d6 0x482000c0070022 0x2e6416940058bea 0xb5c5fa8e270512)) (q (w 0xb415780e3029e 0x180400088db0fb2 0x19542f2816511da 0x10c01980051102) (w 0x446888ef114e 0x23b4017800d001e 0x229c32a85e502ca 0x3c00088d111de))) (q (q (w 0xc40364009801a 0x192406880118036 0x2edc00b839f1a56 0x32444040158bca) (w 0x142c46d8003002a 0x234402180330012 0x447788a7001e 0x23b40048035001a)) (q (w 0x234432a85e502ca 0x445388ef001e 0x83c0514009801a 0x53c5fa8e270ffa) (w 0x130c47687d9055e 0x12dc00280331102 0x229c47788db0006 0x34000800911ce))))) (q (q (q (q (w 0x15bc3248010800b 0x461a08cfd06ea 0x23bc00485f10be5 0x229c47680cb0022) (w 0x34000800f11a2 0x2fd41ec8e268023 0x27b426c84e3029e 0xc00883eb0fb2)) (q (w 0x24473814f11b6 0x2447380290002 0x2c452c40118002 0x83c388810713b2) (w 0x38c5fa8e270ffa 0x3b843ec8c4d055e 0x12f403588ed1102 0x1428580110066))) (q (q (w 0x23bc46288db0006 0x239c453800f11a2 0x3400380010012 0x142c61387d88007) (w 0x229c477800f02de 0xc19f87b50012 0xca002c00d0002 0xcfc47384b513f6)) (q (w 0x1444080090006 0x26006800111da 0x242858d5d13dd 0x231447680051102) (w 0x1c0008003001e 0xe0008003005e 0x389a002c0011e6e 0x2643ec86270416)))) (q (q (q (w 0x23442f286c509fa 0x1445b88ef001e 0x2f62004c00d0002 0x12d43c888ed042a) (w 0xd14034837f0826 0x12043da833f0026 0x234447784b7027a 0x239c00288b7001e)) (q (w 0x4600680010012 0x400284b7116d 0x220407288ed004a 0x22dc001844f0022) (w 0x31340038001000a 0xcf40e640118002 0x23c00c837b00ce 0x301c209815300e6))) (q (q (w 0x389c10582150f22 0x1445b88d11102 0x442858abf0f6a 0x244738003001e) (w 0x2c14a80010fb2 0x3c008850b089e 0x244738003118a 0x4d400680070002)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h27 h28 h32 h44 h58 h59 h64 h79 h92 h96 h110 h116 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2715732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4011,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1167 85),Z2045,Z2859⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4111,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u32 Z1511 32),Z2260,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z1730,Z2414,Z3495⟩,⟨Z932,(R Z1870 u116 116),Z2655,Z3907⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4031 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1227,(R u57 Z2074 57),(R Z2907 u116 116)⟩,⟨⟨(R u65 Z446 65),Z4127,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1547 u96 96),(R u101 Z2313 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z711,Z1762,Z2471,Z3599⟩,⟨Z1027,(R u101 Z1901 101),Z2764,Z3948⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4049,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u110 Z2148 110),(R u121 Z2939 121)⟩,⟨⟨Z478,Z4143,Z478,Z478⟩,(R u27 Z1572 27),(R u110 Z2373 110),Z3295⟩,⟨(R u12 Z788 12),Z1799,(R (R Z2562 u58 58) u178 178),Z3689⟩,⟨(R u85 Z1073 85),(R u37 Z1960 37),Z2796,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4095,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u21 Z1449 21),Z2201,(R (R Z3099 u116 116) u122 122)⟩,⟨⟨(R u12 Z517 12),Z4159,(R u12 Z517 12),(R u12 Z517 12)⟩,(R u37 (R u1 Z1666 1) 37),Z2390,Z3323⟩,⟨(R u85 (R u65 Z873 65) 85),Z1830,(R (R Z2616 u59 59) u179 179),Z3817⟩,⟨Z1128,Z2017,Z2830,Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4017 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1171 85),Z2049,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z402,Z4115,Z402,Z402⟩,(R u32 Z1515 32),(R Z2271 u76 76),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1737,(R Z2430 u79 79),Z3505⟩,⟨(R Z959 u20 20),(R u37 Z1878 37),Z2664,Z3911⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4037,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u57 Z1245 57),(R u121 Z2093 121),(R Z2911 u116 116)⟩,⟨⟨Z455,Z4131,Z455,Z455⟩,(R u32 Z1556 32),(R u110 Z2358 110),Z3242⟩,⟨Z734,Z1771,(R u110 Z2477 110),Z3635⟩,⟨(R u21 Z1048 21),(R u37 Z1908 37),Z2768,Z3952⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4082,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1339 u122 122),(R u110 Z2156 110),(R u121 Z2943 121)⟩,⟨⟨Z492,Z4147,Z492,Z492⟩,(R (R (R Z1604 u79 79) u91 91) u96 96),(R u110 Z2377 110),Z3302⟩,⟨(R u32 Z793 32),Z1809,(R (R Z2567 u58 58) u178 178),Z3753⟩,⟨(R u21 Z1080 21),(R u37 Z1972 37),Z2803,(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z177,Z4099,Z177,Z177⟩,(R u85 Z1475 85),Z2217,(R u57 Z3112 57)⟩,⟨⟨(R u12 Z521 12),Z4163,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u101 (R u65 Z1692 65) 101),Z2395,Z3351⟩,⟨Z902,(R (R Z1843 u44 44) u164 164),Z2639,Z3825⟩,⟨(R u21 Z1132 21),Z2023,Z2839,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4023 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u32 Z1196 32),Z2054,Z2887⟩,⟨⟨Z406,Z4119,Z406,Z406⟩,Z1525,Z2276,(R u110 Z3198 110)⟩,⟨Z650,Z1752,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3521⟩,⟨Z981,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2716 21) 37),Z3915⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4041,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1271 121),(R u121 Z2106 121),(R u57 Z2926 57)⟩,⟨⟨(R u12 Z463 12),Z4135,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u32 (R u27 Z1560 27) 32),(R u110 Z2365 110),Z3259⟩,⟨Z779,Z1782,Z2511,Z3645⟩,⟨(R u85 Z1060 85),(R u101 Z1934 101),Z2776,Z3956⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4086,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2181,(R u121 Z3027 121)⟩,⟨⟨Z504,Z4151,Z504,Z504⟩,(R u32 Z1620 32),(R u110 Z2381 110),(R Z3314 u96 96)⟩,⟨(R u32 Z797 32),Z1815,(R Z2592 u122 122),Z3757⟩,⟨(R u85 Z1103 85),(R u101 Z1995 101),Z2812,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4103,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1490 85),Z2221,(R u121 Z3132 121)⟩,⟨⟨(R u27 Z531 27),Z4167,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1712,Z2401,Z3384⟩,⟨Z920,Z1849,(R Z2644 u116 116),Z3870⟩,⟨(R u21 Z1142 21),Z2029,Z2849,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4027 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1214,Z2058,Z2899⟩,⟨⟨(R u65 Z434 65),Z4123,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1543,(R u110 (R u101 Z2304 101) 110),Z3211⟩,⟨Z671,Z1757,(R u110 Z2464 110),Z3545⟩,⟨Z1018,(R u101 Z1894 101),(R u101 (R u85 Z2742 85) 101),Z3942⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4045,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1305,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨⟨(R u12 Z472 12),Z4139,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u27 Z1566 27),(R u110 Z2369 110),Z3263⟩,⟨(R u32 (R u12 Z783 12) 32),Z1791,Z2547,Z3663⟩,⟨(R u85 Z1065 85),(R u110 (R u101 Z1939 101) 110),Z2792,Z3960⟩⟩,⟨⟨⟨Z141,Z4090,Z141,Z141⟩,(R u92 Z1435 92),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3039 121)⟩,⟨⟨Z512,Z4155,Z512,Z512⟩,(R (R (R u32 Z1630 32) u64 64) u160 160),Z2386,Z3318⟩,⟨(R u21 (R u1 Z847 1) 21),Z1821,Z2604,Z3795⟩,⟨(R u85 Z1108 85),(R u101 Z2000 101),Z2823,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4107,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1503 32),Z2252,(R u121 Z3144 121)⟩,⟨(R (R (R Z563 u76 76) u79 79) u91 91),Z1726,Z2408,Z3447⟩,⟨Z925,Z1866,Z2649,(R Z3900 u20 20)⟩,⟨(R u85 Z1156 85),Z2035,Z2853,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4012,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1168 85),Z2046,Z2863⟩,⟨⟨Z359,Z4112,Z359,Z359⟩,(R u32 Z1512 32),Z2261,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1732,Z2416,Z3496⟩,⟨Z936,(R u37 Z1873 37),Z2658,Z3908⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4032 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1235,(R u57 Z2076 57),(R Z2908 u116 116)⟩,⟨⟨(R u65 Z447 65),Z4128,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1550 u96 96),(R u101 Z2316 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z718,Z1763,(R u110 Z2472 110),Z3602⟩,⟨(R u92 Z1029 92),(R u101 (R Z1904 u69 69) 101),Z2765,Z3949⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4079,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u92 Z1316 92),(R u110 Z2150 110),(R u121 Z2940 121)⟩,⟨⟨Z479,Z4144,Z479,Z479⟩,Z1573,(R u110 Z2374 110),Z3296⟩,⟨(R u32 (R u12 Z789 12) 32),Z1800,(R (R Z2563 u58 58) u178 178),Z3694⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1961 37),Z2797,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4096,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u21 Z1452 21),Z2205,Z3105⟩,⟨⟨(R u27 (R u12 Z518 12) 27),Z4160,(R u27 (R u12 Z518 12) 27),(R u27 (R u12 Z518 12) 27)⟩,(R u37 (R u1 Z1672 1) 37),Z2391,Z3325⟩,⟨(R u85 (R u65 Z875 65) 85),Z1837,(R (R Z2618 u59 59) u179 179),Z3820⟩,⟨Z1129,Z2019,Z2832,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4020 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1182,Z2050,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z403,Z4116,Z403,Z403⟩,(R u32 Z1516 32),(R Z2272 u76 76),(R u110 Z3187 110)⟩,⟨Z618,Z1749,(R Z2432 u79 79),Z3506⟩,⟨Z968,(R u37 Z1879 37),(R Z2670 u20 20),Z3912⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4038,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u57 (R u27 Z1248 27) 57),(R u121 Z2096 121),(R u57 Z2923 57)⟩,⟨⟨Z459,Z4132,Z459,Z459⟩,(R u32 Z1557 32),(R u110 Z2359 110),Z3245⟩,⟨(R Z745 u143 143),Z1773,Z2486,Z3639⟩,⟨(R u21 Z1052 21),(R u37 Z1911 37),Z2770,Z3953⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4083,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u27 Z1355 27),(R u110 Z2161 110),(R u121 Z2944 121)⟩,⟨⟨Z495,Z4148,Z495,Z495⟩,(R u32 Z1608 32),(R u110 Z2378 110),Z3304⟩,⟨(R u32 (R u12 Z794 12) 32),Z1811,(R (R Z2588 u116 116) u122 122),Z3754⟩,⟨(R u21 Z1081 21),(R u101 Z1985 101),Z2804,(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z180,Z4100,Z180,Z180⟩,(R u85 Z1481 85),Z2218,(R u57 Z3117 57)⟩,⟨⟨(R u27 (R u12 Z522 12) 27),Z4164,(R u27 (R u12 Z522 12) 27),(R u27 (R u12 Z522 12) 27)⟩,(R u101 (R u65 Z1698 65) 101),Z2398,Z3352⟩,⟨Z903,(R (R Z1844 u44 44) u164 164),(R Z2641 u116 116),Z3854⟩,⟨(R u21 Z1133 21),Z2025,Z2840,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4024 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1197 32),Z2055,Z2888⟩,⟨⟨(R u1 Z408 1),Z4120,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1532,(R u37 Z2287 37),(R u110 Z3200 110)⟩,⟨(R (R Z666 u69 69) u79 79),Z1753,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3522⟩,⟨(R Z983 u91 91),(R u101 Z1889 101),(R u37 (R u21 Z2719 21) 37),Z3916⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4042,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1280 121),(R u121 Z2109 121),(R u57 Z2927 57)⟩,⟨⟨Z469,Z4136,Z469,Z469⟩,(R u32 Z1561 32),(R u110 Z2366 110),Z3260⟩,⟨(R u32 Z780 32),Z1785,(R u121 Z2516 121),Z3649⟩,⟨(R u85 Z1061 85),(R u110 (R u101 Z1936 101) 110),Z2777,Z3957⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4087,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2188,(R u121 Z3028 121)⟩,⟨⟨Z505,Z4152,Z505,Z505⟩,(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2382,(R Z3315 u96 96)⟩,⟨Z818,Z1817,(R (R Z2593 u116 116) u122 122),Z3773⟩,⟨(R u85 Z1104 85),(R u101 Z1996 101),Z2813,(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z284,Z4104,Z284,Z284⟩,(R u85 Z1493 85),Z2222,(R u121 Z3137 121)⟩,⟨(R u27 Z532 27),Z1723,Z2402,Z3417⟩,⟨Z922,Z1851,(R Z2645 u116 116),Z3896⟩,⟨(R u21 Z1143 21),Z2030,Z2850,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4028 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1215,Z2064,Z2900⟩,⟨⟨(R u65 Z437 65),Z4124,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1544,(R u110 (R u101 Z2307 101) 110),Z3231⟩,⟨(R u110 Z701 110),Z1758,(R u110 Z2465 110),Z3546⟩,⟨(R u92 Z1020 92),(R u101 Z1895 101),(R u101 (R u85 Z2745 85) 101),(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4046,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨⟨(R u12 Z473 12),Z4140,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1569,(R u110 Z2370 110),Z3291⟩,⟨(R u12 Z784 12),Z1796,Z2553,Z3665⟩,⟨(R u85 Z1066 85),(R u101 Z1941 101),Z2793,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4091,(R u12 Z146 12),(R u12 Z146 12)⟩,(R (R u92 (R (R Z1441 u76 76) u91 91) 92) u96 96),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3052⟩,⟨⟨(R u12 Z513 12),Z4156,(R u12 Z513 12),(R u12 Z513 12)⟩,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2387,Z3319⟩,⟨(R u21 (R u1 Z849 1) 21),Z1822,Z2610,Z3810⟩,⟨(R u85 Z1109 85),Z2009,Z2824,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4108,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u32 Z1504 32),Z2254,(R u121 Z3150 121)⟩,⟨(R u12 Z566 12),Z1727,Z2409,Z3449⟩,⟨Z927,(R Z1867 u116 116),Z2650,Z3901⟩,⟨(R u85 Z1157 85),Z2042,Z2855,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4014,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1169 85),Z2047,Z2869⟩,⟨⟨Z372,Z4113,Z372,Z372⟩,(R u32 Z1513 32),Z2263,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1734,Z2420,Z3500⟩,⟨(R u27 Z954 27),(R u37 Z1874 37),Z2659,Z3909⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4033 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 (R u27 Z1239 27) 57),(R u57 Z2080 57),Z2909⟩,⟨⟨(R u65 Z449 65),Z4129,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1553,(R u101 Z2320 101),Z3239⟩,⟨Z730,Z1765,(R u110 Z2475 110),Z3613⟩,⟨(R u92 Z1032 92),Z1905,Z2766,Z3950⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4080,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u92 Z1317 92),Z2152,(R u121 Z2941 121)⟩,⟨⟨Z484,Z4145,Z484,Z484⟩,(R (R (R Z1600 u79 79) u91 91) u96 96),(R u110 Z2375 110),Z3298⟩,⟨(R u12 Z790 12),Z1801,(R (R Z2565 u58 58) u178 178),Z3703⟩,⟨(R u21 Z1077 21),(R u37 Z1969 37),Z2798,(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4097,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u21 Z1456 21),Z2206,(R u57 Z3106 57)⟩,⟨⟨(R u12 Z519 12),Z4161,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u37 (R u1 Z1677 1) 37),Z2392,Z3327⟩,⟨Z883,(R (R Z1839 u44 44) u164 164),(R (R Z2619 u59 59) u179 179),Z3821⟩,⟨(R u21 Z1130 21),Z2020,Z2837,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4021 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u32 Z1190 32),Z2051,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z404,Z4117,Z404,Z404⟩,Z1519,(R Z2273 u76 76),(R u110 Z3192 110)⟩,⟨(R Z639 u5 5),Z1750,Z2435,Z3517⟩,⟨Z969,(R u37 Z1880 37),Z2700,Z3913⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4039,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u57 (R u27 Z1251 27) 57),(R u121 Z2100 121),(R u57 Z2924 57)⟩,⟨⟨(R u12 Z460 12),Z4133,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u32 (R u27 Z1558 27) 32),(R u110 Z2361 110),Z3257⟩,⟨Z777,Z1774,Z2488,Z3641⟩,⟨(R u21 Z1057 21),(R u101 Z1932 101),Z2771,Z3954⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4084,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u27 Z1358 27),(R Z2167 u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z502,Z4149,Z502,Z502⟩,(R u32 Z1609 32),(R u110 Z2379 110),Z3307⟩,⟨(R u12 Z795 12),Z1813,(R (R Z2589 u116 116) u122 122),Z3755⟩,⟨(R u21 Z1083 21),(R u101 Z1986 101),Z2806,(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z183,Z4101,Z183,Z183⟩,(R u85 Z1484 85),Z2219,(R u57 Z3118 57)⟩,⟨⟨(R u27 Z528 27),Z4165,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u101 (R u65 Z1703 65) 101),Z2399,Z3353⟩,⟨(R Z904 u20 20),Z1845,(R Z2642 u116 116),Z3866⟩,⟨(R u21 Z1140 21),Z2026,Z2841,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4025 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1202 32),Z2056,Z2889⟩,⟨⟨(R u1 Z414 1),Z4121,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1533,(R u37 Z2290 37),(R u110 Z3204 110)⟩,⟨(R (R Z668 u69 69) u79 79),Z1754,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3524⟩,⟨(R Z988 u91 91),(R u101 Z1890 101),(R u37 (R u21 Z2720 21) 37),Z3917⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4043,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1282 u91 91),Z2112,(R u57 Z2928 57)⟩,⟨⟨(R u12 Z470 12),Z4137,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u32 Z1562 32),(R u110 Z2367 110),Z3261⟩,⟨Z781,Z1787,Z2537,Z3651⟩,⟨(R u85 Z1062 85),(R u101 Z1937 101),Z2790,Z3958⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4088,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3036 121)⟩,⟨⟨(R Z506 u76 76),Z4153,(R Z506 u76 76),(R Z506 u76 76)⟩,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2383,(R Z3316 u96 96)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1818,Z2594,Z3774⟩,⟨(R u85 Z1106 85),(R u101 Z1997 101),Z2814,(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z287,Z4105,Z287,Z287⟩,Z1500,Z2250,(R u121 Z3138 121)⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z1724,Z2404,Z3418⟩,⟨Z923,Z1862,Z2646,(R Z3897 u79 79)⟩,⟨(R u21 Z1144 21),Z2031,Z2851,Z4002⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4029 u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1220,(R u57 Z2067 57),Z2901⟩,⟨⟨(R u65 Z440 65),Z4125,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1545,(R u110 (R u101 Z2310 101) 110),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u110 Z706 110),Z1760,Z2466,Z3547⟩,⟨(R u92 Z1023 92),(R u101 Z1896 101),(R u101 (R u85 Z2746 85) 101),Z3944⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4047,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨⟨(R u12 Z474 12),Z4141,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u27 Z1570 27),(R u110 Z2371 110),Z3292⟩,⟨Z786,Z1797,Z2557,Z3668⟩,⟨(R u85 Z1068 85),Z1958,Z2794,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4092,(R u12 Z150 12),(R u12 Z150 12)⟩,(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96),(R (R Z2196 u59 59) u171 171),(R u92 Z3085 92)⟩,⟨⟨(R u27 (R u12 Z515 12) 27),Z4157,(R u27 (R u12 Z515 12) 27),(R u27 (R u12 Z515 12) 27)⟩,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2388,Z3321⟩,⟨(R u85 (R u65 Z862 65) 85),Z1825,Z2613,Z3813⟩,⟨(R u85 Z1111 85),Z2011,Z2826,(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z336,Z4109,Z336,Z336⟩,Z1507,Z2255,Z3155⟩,⟨(R u12 Z570 12),Z1728,Z2411,Z3488⟩,⟨Z929,(R Z1868 u116 116),Z2652,Z3904⟩,⟨(R u85 Z1159 85),Z2043,Z2856,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4016,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1170 85),Z2048,Z2875⟩,⟨⟨Z396,Z4114,Z396,Z396⟩,(R u32 Z1514 32),Z2266,(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1735,Z2425,Z3501⟩,⟨(R u27 Z956 27),(R u37 Z1875 37),Z2661,Z3910⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4036,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u57 Z1242 57),Z2086,(R Z2910 u116 116)⟩,⟨⟨(R u65 Z450 65),Z4130,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 (R u27 Z1554 27) 32),(R u110 Z2356 110),Z3240⟩,⟨Z731,Z1770,(R u110 Z2476 110),Z3632⟩,⟨(R Z1038 u116 116),(R u37 Z1906 37),Z2767,Z3951⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4081,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u92 Z1328 92),(R u110 Z2154 110),(R u121 Z2942 121)⟩,⟨⟨Z491,Z4146,Z491,Z491⟩,(R (R (R Z1602 u79 79) u91 91) u96 96),(R u110 Z2376 110),Z3301⟩,⟨Z792,Z1808,(R (R Z2566 u58 58) u178 178),Z3752⟩,⟨(R u21 Z1078 21),(R u37 Z1970 37),Z2802,(R Z3969 u79 79)⟩⟩,⟨⟨⟨Z174,Z4098,Z174,Z174⟩,(R Z1470 u157 157),Z2211,(R u57 Z3111 57)⟩,⟨⟨(R u27 (R u12 Z520 12) 27),Z4162,(R u27 (R u12 Z520 12) 27),(R u27 (R u12 Z520 12) 27)⟩,(R u37 (R u1 Z1678 1) 37),Z2394,Z3328⟩,⟨Z901,(R (R Z1842 u44 44) u164 164),Z2636,Z3823⟩,⟨(R u21 Z1131 21),Z2022,Z2838,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4022 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u32 Z1191 32),Z2052,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z405,Z4118,Z405,Z405⟩,Z1520,(R Z2275 u76 76),Z3193⟩,⟨(R Z640 u5 5),Z1751,Z2444,Z3519⟩,⟨Z972,(R u37 Z1885 37),(R u37 (R u21 Z2710 21) 37),Z3914⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4040,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z1268 121),(R u121 Z2102 121),(R u57 Z2925 57)⟩,⟨⟨(R u12 Z462 12),Z4134,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u32 (R u27 Z1559 27) 32),(R u110 Z2362 110),Z3258⟩,⟨(R u12 Z778 12),Z1775,(R u57 Z2490 57),Z3644⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u110 (R u101 Z1933 101) 110),Z2773,Z3955⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4085,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2170,(R u121 Z3026 121)⟩,⟨⟨Z503,Z4150,Z503,Z503⟩,(R u32 Z1614 32),(R u110 Z2380 110),(R Z3313 u96 96)⟩,⟨(R u32 (R u12 Z796 12) 32),Z1814,(R (R Z2591 u116 116) u122 122),Z3756⟩,⟨(R u21 Z1085 21),(R u101 Z1987 101),Z2811,(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z186,Z4102,Z186,Z186⟩,(R u85 Z1488 85),Z2220,Z3129⟩,⟨⟨(R u27 Z529 27),Z4166,(R u27 Z529 27),(R u27 Z529 27)⟩,(R u101 (R u65 Z1704 65) 101),Z2400,Z3355⟩,⟨(R Z906 u20 20),Z1848,(R Z2643 u116 116),Z3868⟩,⟨(R u21 Z1141 21),Z2028,Z2842,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4026 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1205 u20 20),Z2057,Z2893⟩,⟨⟨(R u1 Z417 1),Z4122,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1536,(R (R Z2299 u46 46) u173 173),(R Z3206 u122 122)⟩,⟨(R Z669 u69 69),Z1755,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3525⟩,⟨(R u92 Z1017 92),(R u101 Z1891 101),(R u101 (R u85 Z2736 85) 101),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4044,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1288,Z2117,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u12 Z471 12),Z4138,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u32 Z1563 32),(R u110 Z2368 110),Z3262⟩,⟨(R u12 Z782 12),Z1788,Z2541,Z3661⟩,⟨(R u85 Z1064 85),(R u101 Z1938 101),Z2791,Z3959⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4089,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R u27 Z1367 27) u59 59) u155 155),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3037 121)⟩,⟨⟨(R Z507 u76 76),Z4154,(R Z507 u76 76),(R Z507 u76 76)⟩,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2385,Z3317⟩,⟨(R u21 (R u1 Z842 1) 21),Z1819,Z2600,Z3794⟩,⟨(R u85 Z1107 85),(R u101 Z1998 101),Z2815,(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z293,Z4106,Z293,Z293⟩,(R u32 Z1501 32),Z2251,(R u121 Z3143 121)⟩,⟨(R (R (R Z561 u76 76) u79 79) u91 91),Z1725,Z2406,Z3446⟩,⟨Z924,(R Z1865 u116 116),Z2648,Z3899⟩,⟨(R Z1154 u151 151),Z2034,Z2852,Z4003⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4030 u20 20),Z35,Z35⟩,Z1221,(R u57 Z2070 57),(R Z2906 u116 116)⟩,⟨⟨(R u65 Z443 65),Z4126,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1546,(R u110 (R u101 Z2311 101) 110),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u110 Z707 110),Z1761,Z2469,Z3550⟩,⟨(R u92 Z1026 92),(R u101 Z1898 101),Z2753,Z3947⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4048,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u121 Z2938 121)⟩,⟨⟨(R u12 Z475 12),Z4142,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u27 Z1571 27),(R u110 Z2372 110),Z3293⟩,⟨(R u32 Z787 32),Z1798,Z2560,Z3670⟩,⟨(R u85 Z1069 85),(R u37 Z1959 37),Z2795,(R (R Z3963 u20 20) u79 79)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4093,(R u12 Z152 12),(R u12 Z152 12)⟩,(R (R u92 (R (R Z1445 u76 76) u91 91) 92) u96 96),Z2198,(R u92 Z3097 92)⟩,⟨⟨(R u12 Z516 12),Z4158,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1659,Z2389,Z3322⟩,⟨(R u85 (R u65 Z868 65) 85),Z1828,(R (R Z2615 u59 59) u179 179),Z3816⟩,⟨(R u85 Z1112 85),Z2016,Z2829,(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u79 79),Z4110,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,Z1510,Z2257,Z3158⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),Z1729,Z2413,Z3491⟩,⟨Z930,(R Z1869 u116 116),Z2653,Z3905⟩,⟨(R u85 Z1166 85),Z2044,Z2858,Z4010⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
