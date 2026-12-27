import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15302197348) (lf 155655) (lf 155655)) (lf 132503030800529) (lf 972894631594852500) (lf 16846119099)) (node (node (lf 1812127763) (lf 16107724912) (lf 1812127763) (lf 1812127763)) (lf 68723839311931) (lf 12913153249393756520526) (lf 3195179)) (node (lf 10403111055) (lf 1728707) (lf 62129454243941) (lf 3539287)) (node (lf 483375) (lf 13758931085) (lf 131407143362735) (lf 105562780467216))) (node (node (node (lf 4630814725) (lf 126455917625396) (lf 4630814725) (lf 4630814725)) (lf 33538661720085) (lf 9076798002144061472918) (lf 1720444884832075870)) (node (node (lf 3556941829) (lf 139652204838996) (lf 3556941829) (lf 3556941829)) (lf 106115557073053) (lf 17114587343) (lf 3522869)) (node (lf 1297089473536032784) (lf 954875284410613892) (lf 893035) (lf 3424613)) (node (lf 7315365933) (lf 14027448463) (lf 13577312604388730732592) (lf 117658213859356))) (node (node (node (lf 13355835527) (lf 15772074038) (lf 13355835527) (lf 13355835527)) (lf 1396149973036613654) (lf 1794203) (lf 3260675)) (node (node (lf 3691175955) (lf 139653010145376) (lf 3691175955) (lf 3691175955)) (lf 69823216705591) (lf 13134568226422340206628) (lf 3522881)) (node (lf 95119098552453) (lf 5436399685) (lf 110016382146554406048989228) (lf 3342703)) (node (lf 7449600047) (lf 7583965201) (lf 2023635) (lf 12885426211))) (node (node (node (lf 112710479126669) (lf 138551351017536) (lf 112710479126669) (lf 112710479126669)) (lf 105565331554472) (lf 16980287693) (lf 3522841)) (node (node (lf 172041) (lf 16912449643) (lf 172041) (lf 172041)) (lf 17114325167) (lf 13208364209916567371846) (lf 3457357)) (node (lf 127005875364007) (lf 1794255) (lf 69826572574823) (lf 3375485)) (node (lf 11215908654132681342992) (lf 5839151123) (lf 16577781943) (lf 16107044899)))) (node (node (node (node (lf 1335429) (lf 16107503728) (lf 1335429) (lf 1335429)) (lf 3959857203) (lf 1540282755446358086) (lf 208915598884972)) (node (node (lf 14161191059) (lf 16913031292) (lf 14161191059) (lf 14161191059)) (lf 68723839311925) (lf 123710025162959) (lf 3326251)) (node (lf 122058542629014) (lf 6778626117) (lf 132506789404901) (lf 3293535)) (node (lf 1532077) (lf 1695823) (lf 9372026984762365821102) (lf 16644177936))) (node (node (node (lf 13221666949) (lf 16644472884) (lf 13221666949) (lf 13221666949)) (lf 11363464594523139899412) (lf 136904298930391) (lf 140204578824383)) (node (node (lf 46732801122309) (lf 15772336214) (lf 46732801122309) (lf 46732801122309)) (lf 139100905971885) (lf 123710025179345) (lf 3473719)) (node (lf 811043) (lf 5839118407) (lf 1941739) (lf 3359079)) (node (lf 12684992677) (lf 16040845519) (lf 1085498367919390896) (lf 10469859356))) (node (node (node (lf 7305658333200028598407) (lf 139650191573046) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819292311) (lf 15101288661) (lf 3416479)) (node (node (lf 5838921751) (lf 16644866148) (lf 5838921751) (lf 5838921751)) (lf 12953575611) (lf 1062977070778040516) (lf 3375433)) (node (lf 125906229502117) (lf 7046995977) (lf 132507057823917) (lf 3457393)) (node (lf 11879702671) (lf 132505178595473) (lf 1859795) (lf 1597603))) (node (node (node (lf 11745239183) (lf 14362001475) (lf 11745239183) (lf 11745239183)) (lf 4228358203) (lf 1135030266031145164) (lf 3326235)) (node (node (lf 1270064576834273307) (lf 16644964464) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 4362592317) (lf 13208364209366475784230) (lf 3342673)) (node (lf 8486285992611741450374) (lf 1679437) (lf 69826572574767) (lf 3473789)) (node (lf 132503030849705) (lf 14698602707) (lf 136905708339416) (lf 16912449571)))) (node (node (node (node (lf 1597575) (lf 100067638165556) (lf 1597575) (lf 1597575)) (lf 12282405043) (lf 119311441748167) (lf 208915598770236)) (node (node (lf 14161240211) (lf 123159530176596) (lf 14161240211) (lf 14161240211)) (lf 68723570810909) (lf 15101321423) (lf 3244337)) (node (lf 237585) (lf 55531042086981) (lf 132506789404841) (lf 3440993)) (node (lf 1532067) (lf 6375989319) (lf 62129856946225) (lf 10940022812))) (node (node (node (lf 2617319431) (lf 12214362166) (lf 2617319431) (lf 2617319431)) (lf 12148056213) (lf 136354476007638) (lf 1148555359906676926)) (node (node (lf 117110136283283) (lf 139652339056726) (lf 117110136283283) (lf 117110136283283)) (lf 9298023808194401632412) (lf 6913040483) (lf 3440955)) (node (lf 1859747) (lf 6912794631) (lf 1941613) (lf 3506535)) (node (lf 8707709976289488437388) (lf 6510223439) (lf 1007699) (lf 138548935098396))) (node (node (node (lf 73733) (lf 117660629778496) (lf 73733) (lf 73733)) (lf 16711606453) (lf 14698586269) (lf 3383707)) (node (node (lf 14429642899) (lf 131956831289446) (lf 14429642899) (lf 14429642899)) (lf 140200686117039) (lf 1062977070777794724) (lf 3490121)) (node (lf 30239724199943) (lf 1477237857751449608) (lf 139104127590605) (lf 3359091)) (node (lf 16040452263) (lf 132506252353681) (lf 17114800375) (lf 14362632278))) (node (node (node (lf 1187857) (lf 15301640259) (lf 1187857) (lf 1187857)) (lf 12819325107) (lf 1826911) (lf 3178789)) (node (node (lf 14698127515) (lf 17047683198) (lf 14698127515) (lf 14698127515)) (lf 12953575601) (lf 131407143297191) (lf 3473749)) (node (lf 11342766217) (lf 7315496973) (lf 140203907735783) (lf 3383707)) (node (lf 106114751766697) (lf 186922681647172) (lf 8389615675) (lf 12080971828)))) (node (node (node (node (lf 1089541) (lf 116560312827956) (lf 1089541) (lf 1089541)) (lf 12282388627) (lf 9076798002144061571270) (lf 139105000063164)) (node (node (lf 5704425491) (lf 15772319828) (lf 5704425491) (lf 5704425491)) (lf 139101174472891) (lf 17114587355) (lf 3391797)) (node (lf 532497) (lf 117111747289221) (lf 136904835899561) (lf 3228003)) (node (lf 7315267629) (lf 100949364644900102929432590) (lf 13577312605488510992432) (lf 105563585773596))) (node (node (node (lf 11208302727) (lf 123157516910646) (lf 11208302727) (lf 11208302727)) (lf 34638307581975) (lf 12765696389844703002650) (lf 3187075)) (node (node (lf 810733704834072708) (lf 15772418144) (lf 810733704834072708) (lf 810733704834072708)) (lf 69823350956091) (lf 1876069) (lf 3277119)) (node (lf 55528894275589) (lf 127008023044231) (lf 68727060930637) (lf 3342701)) (node (lf 4228243495) (lf 7583965261) (lf 679987) (lf 12080021539))) (node (node (node (lf 9887797121270329483268) (lf 12885778496) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12953493673) (lf 15101239453) (lf 3375385)) (node (node (lf 14429905047) (lf 16107044971) (lf 14429905047) (lf 14429905047)) (lf 17114325179) (lf 61029942616103) (lf 3244363)) (node (lf 10847144907794593103878) (lf 1695949) (lf 8855504637150434525356) (lf 3252619)) (node (lf 1450033) (lf 5839167571) (lf 17114783975) (lf 15302156388))) (node (node (node (lf 936845489248256140) (lf 876611) (lf 936845489248256140) (lf 936845489248256140)) (lf 16845856923) (lf 69825498701911) (lf 3227943)) (node (lf 10537361549) (lf 680003) (lf 9076843046387410583718) (lf 3408215)) (node (lf 15637815465) (lf 15906513101) (lf 140203907735727) (lf 3506559)) (node (lf 132504104607917) (lf 186922681532436) (lf 16980599003) (lf 1597608))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15436415078) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132504104607889) (lf 1761367) (lf 9372081034554964132026)) (node (node (lf 82814444134824463330082835) (lf 2031683) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 68723570860085) (lf 12913288357932669026382) (lf 3244331)) (node (lf 12819030159) (lf 1859779) (lf 7047274597) (lf 3359067)) (node (lf 10994736881380318609442) (lf 1941709) (lf 140203773255855) (lf 116557896908816))) (node (node (node (lf 9463472261) (lf 12080472116) (lf 9463472261) (lf 9463472261)) (lf 1387141674136125476) (lf 9076798001593970114710) (lf 1720444884832075838)) (node (node (lf 5704425477) (lf 123159664394326) (lf 5704425477) (lf 5704425477)) (lf 139101174472877) (lf 1843297) (lf 3359031)) (node (lf 303139) (lf 1026932878448541828) (lf 909419) (lf 3457381)) (node (lf 7315234829) (lf 14966972615) (lf 1085498367919587536) (lf 123155772080156))) (node (node (node (lf 11208417415) (lf 131953610063926) (lf 11208417415) (lf 11208417415)) (lf 11437260579116744491030) (lf 16846151899) (lf 3293443)) (node (node (lf 5838659603) (lf 126459138850916) (lf 5838659603) (lf 5838659603)) (lf 69823216672815) (lf 13134550210374361710628) (lf 3547567)) (node (lf 125905692598437) (lf 4765294601) (lf 110016824868412175078228012) (lf 3375473)) (node (lf 91277957943850287122137102) (lf 101553901350691461298487312) (lf 2056419) (lf 12886237248))) (node (node (node (lf 918828892453707908) (lf 139650862661696) (lf 918828892453707908) (lf 918828892453707908)) (lf 136351657132200) (lf 14295867549) (lf 3162395)) (node (node (lf 153933104447496) (lf 16913358972) (lf 153933104447496) (lf 153933104447496)) (lf 9371810785588751548590) (lf 13208364209916567371814) (lf 3490125)) (node (lf 127005338427527) (lf 1925327) (lf 62129856897103) (lf 3391869)) (node (lf 11216124826914795126800) (lf 14430150867) (lf 16577650871) (lf 16107462768)))) (node (node (node (node (lf 1597573) (lf 2031784) (lf 1597573) (lf 1597573)) (lf 3557187603) (lf 1540282755446358038) (lf 1711436586065690684)) (node (node (lf 10403111059) (lf 17046683715) (lf 10403111059) (lf 10403111059)) (lf 68723839311917) (lf 140202833862871) (lf 3457327)) (node (lf 122058542629006) (lf 6778691653) (lf 136904835916005) (lf 3318163)) (node (lf 1925293) (lf 5436465223) (lf 9372022478413690945710) (lf 138548129792016))) (node (node (node (lf 13221798021) (lf 138550545711156) (lf 13221798021) (lf 13221798021)) (lf 1387141674136010772) (lf 136904298930389) (lf 1148555360443678942)) (node (node (lf 83418980840616371454885892) (lf 131955757547606) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 139100905906333) (lf 15101272273) (lf 3506487)) (node (lf 1351843) (lf 6912860231) (lf 1958123) (lf 3408231)) (node (lf 15906218149) (lf 16040714383) (lf 1085498367650955440) (lf 15771861020))) (node (node (node (lf 1122313) (lf 12885450816) (lf 1122313) (lf 1122313)) (lf 12282290327) (lf 16980386011) (lf 3449251)) (node (node (lf 47832446984211) (lf 138553766936676) (lf 47832446984211) (lf 47832446984211)) (lf 140200686117051) (lf 1062977070778040484) (lf 3408201)) (node (lf 125906229436549) (lf 1477237857751449668) (lf 139104396091597) (lf 3482023)) (node (lf 16040468655) (lf 132506252353741) (lf 1859763) (lf 14227767331))) (node (node (node (lf 13892722831) (lf 14362894422) (lf 13892722831) (lf 13892722831)) (lf 4228341787) (lf 1008926177527169180) (lf 3490077)) (node (node (lf 1270064576834265106) (lf 138554572243056) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 4362575921) (lf 131407277777095) (lf 3375445)) (node (lf 8486322024707295297670) (lf 5436448837) (lf 69826438291535) (lf 3506557)) (node (lf 106114751783057) (lf 14430134419) (lf 2056315) (lf 16912769148)))) (node (node (node (node (lf 1335443) (lf 105565196386356) (lf 1335443) (lf 1335443)) (lf 12550840499) (lf 122610110881991) (lf 16980599021)) (node (node (lf 7748434236364146507923) (lf 125358553464916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 95507501207548606221221916) (lf 17114603743) (lf 3309873)) (node (lf 532509) (lf 55531042021381) (lf 136904835915945) (lf 3490145)) (node (lf 1053944579064430754) (lf 7449731143) (lf 62129856913457) (lf 11275567132))) (node (node (node (lf 2617434119) (lf 13087719478) (lf 2617434119) (lf 2617434119)) (lf 846776247694688404) (lf 136354476007636) (lf 1148553160883421374)) (node (node (lf 117108525670533) (lf 125359358771296) (lf 117108525670533) (lf 117108525670533)) (lf 9298023808193998979228) (lf 106993846205060452603936802) (lf 3277117)) (node (lf 1351717) (lf 56630687883271) (lf 68727060930661) (lf 3539303)) (node (lf 3288719399) (lf 7583965263) (lf 1007667) (lf 139648446742556))) (node (node (node (lf 139273) (lf 123158187999296) (lf 139273) (lf 139273)) (lf 12953510057) (lf 16980336797) (lf 3244301)) (node (node (lf 118209782145171) (lf 16644882534) (lf 118209782145171) (lf 118209782145171)) (lf 17114341567) (lf 1892455) (lf 3539273)) (node (lf 56628540203047) (lf 1477237857751433224) (lf 139104127590573) (lf 3391859)) (node (lf 16040583343) (lf 1080987069898670284) (lf 16712130791) (lf 15033172003))) (node (node (node (lf 792713258540826760) (lf 15302418532) (lf 792713258540826760) (lf 792713258540826760)) (lf 12819325083) (lf 53332690034775) (lf 3227941)) (node (node (lf 981886983818403986) (lf 139654889193596) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115624304816) (lf 9076870068535266394310) (lf 3490133)) (node (lf 11879653541) (lf 12249124497688531337228) (lf 132507192058063) (lf 3408255)) (node (lf 97318390276241) (lf 186922681647124) (lf 8523833435) (lf 12215189558)))) (node (node (node (node (lf 2483101701) (lf 117659824472116) (lf 2483101701) (lf 2483101701)) (lf 12550824083) (lf 8191327264458147414166) (lf 2089087)) (node (node (lf 46732801122323) (lf 131955623329876) (lf 46732801122323) (lf 46732801122323)) (lf 103916399665309) (lf 140202699579599) (lf 3424565)) (node (lf 794641) (lf 125907840311429) (lf 136905372803241) (lf 3342691)) (node (lf 4094009381) (lf 14027448519) (lf 111225344864161882050265136) (lf 10469531676))) (node (node (node (lf 13355786375) (lf 125356540198966) (lf 13355786375) (lf 13355786375)) (lf 1396149973036711974) (lf 1827035) (lf 3195139)) (node (node (lf 954862087519248530) (lf 131956428636256) (lf 954862087519248530) (lf 954862087519248530)) (lf 35738356211759) (lf 59930430971941) (lf 3350935)) (node (lf 10773132750418740527108) (lf 963883583311200390) (lf 68727060930605) (lf 3211631)) (node (lf 3154436111) (lf 62128917192781) (lf 1666398938913718322) (lf 12080930868))) (node (node (node (lf 86321394720901) (lf 15772155968) (lf 86321394720901) (lf 86321394720901)) (lf 16711688373) (lf 16980385997) (lf 3408153)) (node (node (lf 963870385950048390) (lf 16108052592) (lf 963870385950048390) (lf 963870385950048390)) (lf 12819292335) (lf 57731273252903) (lf 3260747)) (node (lf 127005338443943) (lf 1679555) (lf 9298240007368015970476) (lf 3449251)) (node (lf 62126769446959) (lf 6107603027) (lf 17114783959) (lf 15436374118))) (node (node (node (lf 936845489248256136) (lf 1925187) (lf 936845489248256136) (lf 936845489248256136)) (lf 9224227824150620029082) (lf 69825498701903) (lf 3309863)) (node (lf 12684861595) (lf 811075) (lf 9076870068535266164902) (lf 3424599)) (node (lf 15637749897) (lf 14027432077) (lf 132507191861423) (lf 3539327)) (node (lf 132503030833297) (lf 117112149942421) (lf 16980598971) (lf 14228455508))))) (node (node (node (node (node (lf 1106053) (lf 1376363) (lf 1106053) (lf 1106053)) (lf 1466419) (lf 52232641470535) (lf 2072701)) (node (node (lf 10134659219) (lf 2031811) (lf 10134659219) (lf 10134659219)) (lf 35738221977645) (lf 123710025195735) (lf 3260715)) (node (lf 104463940632718) (lf 1613893) (lf 7584161895) (lf 3211615)) (node (lf 1433773) (lf 1679501) (lf 9372026984762366017710) (lf 117657408552976))) (node (node (node (lf 13221568645) (lf 15772057652) (lf 13221568645) (lf 13221568645)) (lf 1387141674136125460) (lf 123709622509781) (lf 1720444884831944766)) (node (node (lf 5704687637) (lf 125358687682646) (lf 5704687637) (lf 5704687637)) (lf 139101174472861) (lf 193520556818512) (lf 3408183)) (node (lf 319523) (lf 1026937276495052932) (lf 876643) (lf 3506533)) (node (lf 11879686309) (lf 16040714439) (lf 1085498367919587504) (lf 125354795368476))) (node (node (node (lf 13355901063) (lf 16644489270) (lf 13355901063) (lf 13355901063)) (lf 12282388647) (lf 14698569883) (lf 3326211)) (node (node (lf 3691175943) (lf 15301697636) (lf 3691175943) (lf 3691175943)) (lf 11732417495893935570990) (lf 13134568226422339960868) (lf 3227973)) (node (lf 125906229469349) (lf 5436399625) (lf 139104396091621) (lf 3408241)) (node (lf 11879702695) (lf 132506252353743) (lf 2056403) (lf 548899))) (node (node (node (lf 9731956871) (lf 14227767363) (lf 9731956871) (lf 9731956871)) (lf 136352328220840) (lf 16980287645) (lf 3195163)) (node (node (lf 1270046982634954770) (lf 17046683755) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 1581121) (lf 13208337187768711561254) (lf 3359055)) (node (lf 127005875298439) (lf 1794243) (lf 62129856897071) (lf 3416479)) (node (lf 106114751783081) (lf 14698586323) (lf 16712130793) (lf 2031651)))) (node (node (node (node (lf 1204359) (lf 16912810108) (lf 1204359) (lf 1204359)) (lf 3959873587) (lf 1540278906820018198) (lf 208915598884924)) (node (node (lf 12013723795) (lf 17047249022) (lf 12013723795) (lf 12013723795)) (lf 68723839311901) (lf 15101321431) (lf 3178801)) (node (lf 122058542596238) (lf 5704818693) (lf 128108608659625) (lf 3375457)) (node (lf 1433763) (lf 6376005711) (lf 1974385) (lf 139647641436176))) (node (node (node (lf 7231862348606289805445) (lf 139650057355316) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12148170917) (lf 123159866687700) (lf 1148555360443678910)) (node (node (lf 99516339626131) (lf 16644751446) (lf 99516339626131) (lf 99516339626131)) (lf 9298023808194401697964) (lf 123709958062288) (lf 3522871)) (node (lf 1368227) (lf 6912925767) (lf 1925347) (lf 3424615)) (node (lf 15906349229) (lf 8781650092566125265038) (lf 1085497268139327664) (lf 131951865233436))) (node (node (node (lf 1140924423) (lf 13087801408) (lf 1140924423) (lf 1140924423)) (lf 9076653868811560468630) (lf 15101288605) (lf 3514795)) (node (node (lf 47832446984199) (lf 139653278580836) (lf 47832446984199) (lf 47832446984199)) (lf 140200686117047) (lf 1044961022799544484) (lf 3424585)) (node (lf 6641602578041397330052) (lf 1477224662940811272) (lf 139104396091565) (lf 3506545)) (node (lf 12819226791) (lf 123709085556881) (lf 1728691) (lf 14228414548))) (node (node (node (lf 11745222791) (lf 15033172035) (lf 11745222791) (lf 11745222791)) (lf 94905178124558541550665754) (lf 1135030266031079580) (lf 3277089)) (node (node (lf 10537361555) (lf 139654083887216) (lf 10537361555) (lf 10537361555)) (lf 1441187619047702576) (lf 128108608413863) (lf 3391829)) (node (lf 11342766245) (lf 7315529805) (lf 69826438291503) (lf 3539325)) (node (lf 132504104607919) (lf 8043744303020015894674) (lf 8523849851) (lf 17046683683)))) (node (node (node (node (lf 1597587) (lf 12080144436) (lf 1597587) (lf 1597587)) (lf 12148170899) (lf 119311441649815) (lf 139105067180221)) (node (node (lf 1220629) (lf 126458065109076) (lf 1220629) (lf 1220629)) (lf 95509714830349899919622172) (lf 140202699612375) (lf 3326257)) (node (lf 794653) (lf 97926681115943859833552900) (lf 136905372803301) (lf 3514795)) (node (lf 1417261) (lf 5302181903) (lf 62129722695729) (lf 98966515908636))) (node (node (node (lf 4764917767) (lf 116560447045686) (lf 4764917767) (lf 4764917767)) (lf 1499191) (lf 6376087635) (lf 9408965512754617893054)) (node (node (lf 117110136348821) (lf 126458870415456) (lf 117110136348821) (lf 117110136348821)) (lf 1564735) (lf 15504023779) (lf 3309885)) (node (lf 29140078338053) (lf 127008023109831) (lf 62129722662989) (lf 3178861)) (node (lf 4228259887) (lf 62128917192783) (lf 811091) (lf 1376291))) (node (node (node (lf 92918464454791) (lf 125357211287616) (lf 92918464454791) (lf 92918464454791)) (lf 16711688375) (lf 15101239501) (lf 3391763)) (node (node (lf 12282159239) (lf 138553901154406) (lf 12282159239) (lf 12282159239)) (lf 12819325111) (lf 57731273482279) (lf 3162443)) (node (lf 56628540137479) (lf 745549) (lf 130307497500845) (lf 3506547)) (node (lf 16040452239) (lf 1008921229322190992) (lf 16712130775) (lf 15033720928))) (node (node (node (lf 936828446616682632) (lf 15435874371) (lf 936828446616682632) (lf 936828446616682632)) (lf 16845889723) (lf 69825498701915) (lf 3309861)) (node (lf 1286173) (lf 565315) (lf 9076870068535266394278) (lf 3539285)) (node (lf 11342749833) (lf 14027432133) (lf 132507192058031) (lf 3441023)) (node (lf 132503030833321) (lf 1531270608053633044) (lf 8523833403) (lf 12886278208)))) (node (node (node (node (lf 4630585349) (lf 123157382692916) (lf 4630585349) (lf 4630585349)) (lf 6863008549520194945170) (lf 9076798002144061571222) (lf 69827243532351)) (node (node (lf 3557007381) (lf 16644735060) (lf 3557007381) (lf 3557007381)) (lf 139100906021045) (lf 14967038159) (lf 3473717)) (node (lf 794689) (lf 125908377182341) (lf 1117024664621465828) (lf 3375461)) (node (lf 3020201997) (lf 14966989007) (lf 13577312605488510795824) (lf 13087506460))) (node (node (node (lf 10134610055) (lf 126456051843126) (lf 10134610055) (lf 10134610055)) (lf 1396149973036711958) (lf 1794259) (lf 3227907)) (node (node (lf 954862087519248516) (lf 16644833376) (lf 954862087519248516) (lf 954862087519248516)) (lf 69823350956087) (lf 59930162274341) (lf 3375425)) (node (lf 10773348923200854310916) (lf 1035941177349128326) (lf 68726792429645) (lf 3244399)) (node (lf 7449468967) (lf 7584096337) (lf 2056439) (lf 12214255651))) (node (node (node (lf 95117487743109) (lf 131954281152576) (lf 95117487743109) (lf 95117487743109)) (lf 16711590057) (lf 15101173917) (lf 3473689)) (node (node (lf 188437) (lf 2031723) (lf 188437) (lf 188437)) (lf 140200551833775) (lf 61029808365607) (lf 3293515)) (node (lf 127005875314855) (lf 1794253) (lf 9298226494919463764140) (lf 3187075)) (node (lf 62126769446957) (lf 5704933395) (lf 17114783927) (lf 1335403))) (node (node (node (lf 936845489248239752) (lf 1597547) (lf 936845489248239752) (lf 936845489248239752)) (lf 1548349) (lf 69825364451415) (lf 3326247)) (node (lf 12684861581) (lf 1614019) (lf 9076870067985174806694) (lf 3473751)) (node (lf 8560081976655523119240) (lf 1679557) (lf 140203773452495) (lf 11275468816)) (node (lf 106114751733905) (lf 14564368581) (lf 17114816731) (lf 14362673238))))) (node (node (node (node (node (lf 1204357) (lf 1925288) (lf 1204357) (lf 1204357)) (lf 3691421747) (lf 52232641372183) (lf 68727732019261)) (node (node (lf 12013707411) (lf 16912449603) (lf 12013707411) (lf 12013707411)) (lf 35738221977629) (lf 140202833862875) (lf 3309867)) (node (lf 122056126677134) (lf 5704884293) (lf 7584161893) (lf 3244383)) (node (lf 1417379) (lf 15906480269) (lf 8855513644349823500462) (lf 123154966773776))) (node (node (node (lf 13221601413) (lf 131953475846196) (lf 13221601413) (lf 13221601413)) (lf 1387137825643986964) (lf 136903762043093) (lf 1720444884026638398)) (node (node (lf 46732801187861) (lf 126458199326806) (lf 46732801187861) (lf 46732801187861)) (lf 103915996946589) (lf 15101321433) (lf 3424567)) (node (lf 417827) (lf 1630279) (lf 1007723) (lf 3539301)) (node (lf 15906250925) (lf 13893165199) (lf 8892402629997261095088) (lf 126454307012636))) (node (node (node (lf 13356032135) (lf 138550679928886) (lf 13356032135) (lf 13356032135)) (lf 12819292327) (lf 16846119067) (lf 3350935)) (node (node (lf 5838659591) (lf 131956697071716) (lf 5838659591) (lf 5838659591)) (lf 11732696719620923932718) (lf 128108474179749) (lf 3342661)) (node (lf 125905424130181) (lf 7047012361) (lf 132507057823949) (lf 3441009)) (node (lf 12819243183) (lf 123709085573265) (lf 2056371) (lf 1335363))) (node (node (node (lf 113809185431687) (lf 14228676692) (lf 113809185431687) (lf 113809185431687)) (lf 1531963) (lf 16980222109) (lf 3244315)) (node (node (lf 1270064574820999186) (lf 17047576702) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 35738356260913) (lf 13208364209916567142438) (lf 3178833)) (node (lf 6715398561535624495238) (lf 1053962173398220994) (lf 69826572574799) (lf 3441021)) (node (lf 97318524493969) (lf 14295916691) (lf 16712016089) (lf 2031779)))) (node (node (node (node (lf 1335431) (lf 17047027838) (lf 1335431) (lf 1335431)) (lf 3691405331) (lf 1540282755446259734) (lf 1711436586065690684)) (node (node (lf 12013756563) (lf 117661971955796) (lf 12013756563) (lf 12013756563)) (lf 68723570810925) (lf 140202833862863) (lf 3211569)) (node (lf 999903581216882830) (lf 6778560517) (lf 136905372803303) (lf 3408225)) (node (lf 1532079) (lf 7449747535) (lf 62129856946257) (lf 10469269532))) (node (node (node (lf 1105927) (lf 105565330604086) (lf 1105927) (lf 1105927)) (lf 12685058213) (lf 136354006221012) (lf 1148555360443547838)) (node (node (lf 117108525670547) (lf 138552827412566) (lf 117108525670547) (lf 117108525670547)) (lf 9298023808194401697948) (lf 1859683) (lf 3391803)) (node (lf 1466531) (lf 5839052807) (lf 2056427) (lf 3457383)) (node (lf 15906218125) (lf 1712209) (lf 1007715) (lf 16644276252))) (node (node (node (lf 73735) (lf 116561118134336) (lf 73735) (lf 73735)) (lf 12282405033) (lf 16980336853) (lf 3547567)) (node (node (lf 12282159251) (lf 15772467302) (lf 12282159251) (lf 12282159251)) (lf 12953575599) (lf 1062975421309026468) (lf 3457353)) (node (lf 1368103) (lf 1477237857080344584) (lf 132507057627309) (lf 3539313)) (node (lf 11745419407) (lf 132505178579089) (lf 1126035161941164210) (lf 14362001443))) (node (node (node (lf 13892968591) (lf 15033983072) (lf 13892968591) (lf 13892968591)) (lf 16845873339) (lf 1135026967093543068) (lf 3293473)) (node (node (lf 12550643867) (lf 16913465468) (lf 12550643867) (lf 12550643867)) (lf 12953575613) (lf 127008828350631) (lf 3424597)) (node (lf 11879653543) (lf 7315497029) (lf 110620845065368920025317422) (lf 3359103)) (node (lf 132503030849681) (lf 1744981) (lf 8389615707) (lf 17046986878)))) (node (node (node (node (lf 873787397950718084) (lf 13087703092) (lf 873787397950718084) (lf 873787397950718084)) (lf 12550856883) (lf 118211661586583) (lf 16980484285)) (node (node (lf 3556941843) (lf 14227955796) (lf 3556941843) (lf 3556941843)) (lf 106115557187741) (lf 14967070935) (lf 3375413)) (node (lf 6509797393) (lf 125908377247941) (lf 132506789388457) (lf 3539297)) (node (lf 3288702989) (lf 7449731087) (lf 13577312605488510992464) (lf 100066027552796))) (node (node (node (lf 4765048839) (lf 117659958689846) (lf 4765048839) (lf 4765048839)) (lf 34638307680295) (lf 8255168603) (lf 3162371)) (node (node (lf 117110136283269) (lf 15033262176) (lf 117110136283269) (lf 117110136283269)) (lf 35738356244535) (lf 8634112179769926238370) (lf 3211583)) (node (lf 55528894341157) (lf 127007486173319) (lf 62129722662957) (lf 3309933)) (node (lf 7449485359) (lf 6510223437) (lf 811059) (lf 1376419))) (node (node (node (lf 92918464454789) (lf 126456722931776) (lf 92918464454789) (lf 92918464454789)) (lf 16711606441) (lf 16980386005) (lf 3277077)) (node (node (lf 14429642887) (lf 139653412798566) (lf 14429642887) (lf 14429642887)) (lf 140200551866551) (lf 61029942616135) (lf 3195211)) (node (lf 10846928735012479320070) (lf 12175328519692063703106) (lf 9298240007368016167116) (lf 3539315)) (node (lf 8781505959783715618958) (lf 1728595) (lf 16712130743) (lf 15301640227))) (node (node (node (lf 7674638247921714299016) (lf 15436636262) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550824091) (lf 53332690001999) (lf 3211559)) (node (lf 10478020865789331144716) (lf 581699) (lf 8781695141208057757862) (lf 3359063)) (node (lf 15637749925) (lf 1712333) (lf 140203907735759) (lf 3473791)) (node (lf 106114751766673) (lf 1531270608053633044) (lf 17114833147) (lf 1376323)))) (node (node (node (node (lf 2483200005) (lf 125356405981236) (lf 2483200005) (lf 2483200005)) (lf 1482805) (lf 9076770979996205891734) (lf 69826438225983)) (node (node (lf 5704491029) (lf 138552693194836) (lf 5704491029) (lf 5704491029)) (lf 139100906021021) (lf 17114587351) (lf 3506485)) (node (lf 6510092305) (lf 1026937276964839618) (lf 1080992019110461608) (lf 3391845)) (node (lf 7315234853) (lf 16040730831) (lf 13577312605488242360368) (lf 116558702215196))) (node (node (node (lf 11208351879) (lf 12214689846) (lf 11208351879) (lf 11208351879)) (lf 1396146124410372118) (lf 2056411) (lf 3252619)) (node (node (lf 1237015) (lf 138553498501216) (lf 1237015) (lf 1237015)) (lf 69823350956079) (lf 13134568226422340206660) (lf 3408193)) (node (lf 99517413531813) (lf 1035945575395639430) (lf 68726792429613) (lf 3285391)) (node (lf 4228243471) (lf 6510223377) (lf 2023651) (lf 12215148598))) (node (node (node (lf 95118293082253) (lf 16644571200) (lf 95118293082253) (lf 95118293082253)) (lf 16711688361) (lf 16980385949) (lf 3490073)) (node (node (lf 188425) (lf 2031851) (lf 188425) (lf 188425)) (lf 17114325175) (lf 61029808136231) (lf 3342667)) (node (lf 127004935774343) (lf 1695939) (lf 1957999) (lf 3219847)) (node (lf 62126769446929) (lf 6107619411) (lf 16577781975) (lf 1925283))) (node (node (node (lf 1543675923) (lf 16107044931) (lf 1543675923) (lf 1543675923)) (lf 35738222026805) (lf 69825364418639) (lf 3162411)) (node (lf 846763051944411276) (lf 1630403) (lf 1908841) (lf 3490135)) (node (lf 385069) (lf 15906480325) (lf 140203773452463) (lf 98965710602256)) (node (lf 132504104607913) (lf 14295802005) (lf 17114816699) (lf 15033761888))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x189247ac32d0811 0xf6420548f78bda 0x18242d883f091f3 0xb2c168819291f7) (w 0xb462d886248597 0x124408680450759 0x1c7a0e3c1c70396 0x23fe3a288fd8eca)) (q (w 0x81c480c0a50449 0x176c24d84189207 0x241e3b886f6920b 0x1dc435149098d92) (w 0x24363b287629217 0x4f2487c6090e1e 0xc31b86390ce2 0x244e2b086229223))) (q (q (w 0x24562e085c50c55 0x189448bc5b30479 0x192c32687750d56 0x102a48cc6fb0dfe) (w 0x81c11e491b8b72 0x247e1ec83f2923b 0x1dba490c5db0839 0x24963b089238ee2)) (q (w 0x106e20d85c10841 0x1824210c90d0e89 0x27411249278b2e 0xb2416781929253) (w 0x24b625884e09257 0x1bdc497c7710dd5 0x19443a885ba9263 0x24ce3b286be8ea3)))) (q (q (q (w 0x1b5a49ac57903ad 0x1dc438649378ebe 0x24c41fa49398ede 0x24f617081929277) (w 0x18ba49fc75b0d35 0x1d2c37e494185a6 0x242c34b49438e5e 0x251e3b286ec928b)) (q (w 0x146442a49498e1e 0x1a5a4a5c7f510be 0x1c54389494d8ca2 0x24ce49986988e27) (w 0x1bba4a7c5ed0c41 0x1a7c11349518eb6 0x18824a9c6f30c9a 0x255e20489558b62))) (q (q (w 0x18624acc5ed0c45 0xaf4312495b8bee 0x19924afc5ed12bb 0x7c40c946658ebe) (w 0x6fc0dd823a92c3 0x6fe10382268377 0x258e2e885d51161 0x19aa4b2c7710e85)) (q (w 0x1c2c36e466b8c9a 0x259e0c183570d0e 0xe561ca839712ad 0xe5e0c186470d11) (w 0x1a62344c5610c4d 0x221400b49578eca 0x1c5434f48858fce 0x254c1fa49698de6))))) (q (q (q (q (w 0x1c8c3a586f092a7 0x130c4b6c3f512d7 0x25c6076809292df 0x1bca16bc2d70325) (w 0x25a41fa49738e2a 0x1ca63b8872892eb 0xfd24bbc45306cd 0x1a1c0c149798b72)) (q (w 0x25964b2876e8d0f 0x8724bdc2d10815 0x97c12d8167031e 0x24fc3b3497d825a) (w 0x18344bfc225127f 0x1d9a4c0c09d0522 0x24fc30649838eb6 0x261e0ae87fc930b))) (q (q (w 0x173a4c4c2bd0475 0x193c3b6498b8c02 0x263e2dc8224931b 0x15bc1ab89370e75) (w 0x1bee3ad86fa8e77 0x264620489378eea 0x182a4c9c75b0d99 0x18aa4c6c6ad131a)) (q (w 0x1d6c35349958bee 0x189411d86a78eea 0x26663ac863c932f 0x156a4cdc0030d06) (w 0x267626484cd0356 0xaa614e82a90325 0xd5c00189990db1 0x243e48784a49333)))) (q (q (q (w 0x26724cfc7610c15 0x81c11149a1863a 0x26963b1860a9347 0x10224d3c5af0981) (w 0x1d9436549a988f2 0x154426549ab8dda 0x26be2db823a935b 0x64a4d8c2070475)) (q (w 0x25da14fc29f0556 0x9cc171497788ce 0x1b22139c10d020e 0x191c32242e39216) (w 0x191e10a80928c8b 0x1c7c1f885b5097d 0x173a38fc6490dda 0x111c30149b3842e))) (q (q (w 0x22c20b897d0b9e 0x105e023810b021a 0x111e3bc87130949 0x1bfa4bec9070ec1) (w 0x26de35589b58e2a 0x173a4dcc2bd1361 0x10b42f449bb8bf2 0x26fe2f6860c937b)) (q (w 0x18324e0c49f0c55 0xc2c42a49c38ec2 0x271e17f833a938b 0x2726023849f0746) (w 0x20bc4e5c25f0fe5 0x273e12f87fc939b 0x1e024e8c27d05e5 0x10b24e9c11b00f6)))))) (q (q (q (q (q (w 0x21724eac5e90826 0x47442a49d7823a 0x194435189b093b3 0x47440949db8ec2) (w 0x27624edc9db13bb 0x182429885330996 0x47441749d993b6 0xd9a4ecc9d913b7)) (q (w 0x16ac2d2839b0a9e 0x27644eb454f85fe 0x97c0b6816f0a9e 0x7340b3819304ba) (w 0x17ac2fe85ff056a 0x272431586330a5e 0x11c0a7812d0ba6 0x272627784f109da))) (q (q (w 0x18ca4ecc0a5123d 0xfbc251824713aa 0x16ac0d385a293ab 0x174c4ea89c893bf) (w 0x18aa4e4c4f109da 0x104c2f449d58826 0x109c2f449e18c66 0x279608e884e93c7)) (q (w 0x91c0b3825f13c6 0x11c09689e1039a 0x27a608e885093cf 0xcec1d1863305a6) (w 0x279e02382ff13ce 0x5bc0b8811d13a5 0x73412382d302ce 0xe9c1cd83a30c66)))) (q (q (q (w 0x11c09682ff0676 0x1fea4e9c9e70806 0x13c44e949e784ba 0x15724e9c5d309da) (w 0xcea4efc5a313be 0x5bc0b349eb8746 0x27ac31941c5838a 0x27264e489d293d7)) (q (w 0x27a24e9c5ff0325 0x261c096816704be 0x261c0ad87fc930f 0x26dc11f4987808e) (w 0x324103840f13db 0xc9c23c87f313df 0x27ba4f8c7f1101e 0x96c4f849f388f2))) (q (q (w 0x182a4fac14f04aa 0x4743fa49f78a76 0x14c432489a493f3 0x261c4fa89f8934b) (w 0x27ee38a86d093eb 0x204a4fec5910c15 0x11e408e882f13de 0x280608e886293ff)) (q (w 0x97412f89ff93fe 0xc9c4c389f502ba 0x97c4f24987829e 0x1986327866093eb) (w 0x278c501c9f50ff5 0x272427685d3130e 0x281618583f8930f 0x1e52503c30b07e1))))) (q (q (q (q (w 0x97c4ee4a09813e 0x28364a887669417 0x14c4182860907f2 0x2812507c4cb099a) (w 0x28463b3864b0dde 0x14c429985a510b9 0x283c42a8a110c12 0x13bc27885ed023a)) (q (w 0xfca509c4ed014a 0x1bcc50ac60d0b62 0x1a7c325864d0ece 0xa24481864d8d36) (w 0x282c0528a1310c6 0x5bc0b6825f04ba 0x1834508883a8d37 0x20bc2f68289141e))) (q (q (w 0x97c0b6869b1092 0x282c052815d09de 0x215234dc4ed04ba 0x18f400146f384be) (w 0x9f4481463d8c7e 0x192c37783f28c7f 0x183411287670b72 0x1a6c407464b8c9a)) (q (w 0x26a2377c9871392 0x26a61ec83f31262 0x1df2508c3af0b45 0x285e1018a138236) (w 0x63c0e781cd082d 0xa243fa825502ce 0x1ff42f484130c96 0x1bbc2f689a9100e)))) (q (q (q (w 0x4b42e98327014a 0x181427784ed008e 0x105e4e489870d36 0x16942d583790ab9) (w 0x26a612d89f88ddf 0x3bc0844a198fe2 0x1a6c20b8a189437 0x183220bc9c9130e)) (q (w 0xfa44c5469b84fa 0x262e185881e930f 0x272605282890c95 0x182250cc30b1075) (w 0x2541fc436f86de 0x1ab632786ac943b 0x6fa50fc15b0325 0x193c35041bf814a))) (q (q (w 0x1a864cd81828c9f 0x20024cdc2550fe9 0x288e42a8a2184be 0x1822512c25f0fe1) (w 0x46c3c04a278a62 0x1de03b811d1453 0x16cc515c64d0449 0x272414480a5145b)) (q (w 0x28c63fa87f1145f 0xfca341c6830305 0x28d63048a33941a 0x1fd251bc5af097d) (w 0x1b641ab4a3984ba 0xa9c14d81928db3 0x1d263a587489477 0x28f618585070695))))))) (q (q (q (q (q (q (w 0x27562fb89d50bd1 0x203a51fc11d10c1 0x2032520c82d04ba 0x132a521c82b04ba) (w 0xd9c0c98a458aaa 0x59c2fe85ff02da 0x104c0e682470c56 0x4b417f85e913c2)) (q (w 0x1d9432d4a47808e 0x2941134a498d32 0x216c4bb87989497 0x1b3a4bbc11d022a) (w 0x293632e86cf8e96 0x872504c0a51411 0x17c0d8408f811e 0xbfc12f8976949f))) (q (q (w 0x3bc13d4977866a 0x294e4bb89f894a3 0x43252ac0530ef9 0x9540b381cf039a) (w 0x294c2f48413082a 0x13b4023812d0ba6 0x154c265497792ee 0x295e08a879894a7)) (q (w 0x251c32d4a59823a 0x18e431b800294b7 0x218412f880c8c6f 0x42252ec11d0c73) (w 0x25dc52e4a5f81da 0x1bb41f94977882e 0x241c34b46ed8c92 0x298e4f6840c94c3)))) (q (q (q (w 0x274a532c0c9040e 0x296c1f949d38a5e 0x48c0938a4a94cf 0x29ae4e7885094d3) (w 0x1bac32886f70819 0x574407465187e6 0x29be07680da94db 0x18b2538c25d0ff9)) (q (w 0x4b40e24a738bee 0xfbc4bb89bc838b 0x25de27684a30ba6 0xcec1d1899513fd) (w 0x974201832705fe 0x11c0a789f902ba 0x27924dec5d309e2 0x109c4f449ff92ee))) (q (q (w 0x174c2f489bd13fe 0x27c43fe49bd89da 0x1fec53985e9084e 0x96c12a8167039a) (w 0x4b42e989bd04be 0x13c42768047029e 0x9443f949bd92ee 0x10342dc823e93e3)) (q (w 0x26a612e89a893ff 0x27fa53ac31d0999 0x280a351c6a30dee 0x27cc42346f792ee) (w 0x4745354977915e 0x29de02f807893e7 0x29e611285b30c19 0x192632486990ec6))))) (q (q (q (q (w 0x203a331c75d0cc5 0x25c234cc7fd08f2 0xb6431a4763815e 0x29ee12b880c92e3) (w 0x23cc31982d3147d 0x20ac53d814f12ee 0x174c1d18335082e 0x26a44de84f1064e)) (q (w 0xbfc4f1833a882f 0x26a612b87f092ef 0x13b437b841712ed 0x29e220bc5d3008e) (w 0x28aa37bc76b0d3e 0x18224bbc291014e 0xf8c20e49bd8a66 0x9e413b85ce9457))) (q (q (w 0x14ec147860a84f3 0x25c62ff897094f3 0x90c53dc9b70819 0xabc0c482b28487) (w 0xace4f089ea855f 0xbfc0968167039a 0x132c45949e1808e 0x1d8430585310a66)) (q (w 0x32414486a30ee2 0x20e4451881d10a6 0x27ae1ec8a648d47 0x1ec3c189c90efd) (w 0x27ac41749c98232 0x2724428884f1026 0x10ac19d839b074e 0x17a417f83270d46)))) (q (q (q (w 0x29941ec889a8677 0x209c42188ab0856 0xf6444f46a39176 0x211c457842b14ca) (w 0x1a8c19d88bf1056 0x17dc4e985e90a9e 0x53c29785eb0bfa 0xcee0238327025a)) (q (w 0x18aa351c9450449 0x5b419d89c98926 0x9740ad825f02e2 0x13bc20b81c513c2) (w 0x11c27885d309da 0x228c4f7881c94cb 0x18ac2388a651072 0x714193814f0676))) (q (q (w 0x97c0ad825d008e 0x105c4f0816d02e2 0x174c27684ef09e2 0x25fe4bf860a8677) (w 0x14cc10380a50512 0x214c44888bf1166 0x10a445d8839103a 0x274c52385e90a9e)) (q (w 0x18ac29785eb0bfa 0x27544f1812d093e 0x56c12f833b066a 0x174c0e289e104ba) (w 0x13c427784ed008e 0x91c159433b882e 0x11c17f85d30676 0x17a2159c4f109da)))))) (q (q (q (q (q (w 0x27ac450433b8ba6 0xcec214842b1162 0x23044248a41064e 0x13b420b82b3029e) (w 0x132a159c2b314da 0x13be26684ed86fe 0x1ffa4eac3e30801 0x44c3d149e184ba)) (q (w 0x29062db84c093d7 0x291e48f8a0d0c19 0x29962d583790b49 0x1382536c3350859) (w 0xd4253ec40d0b6a 0x1bc0854a7f8782 0x2a0e034807a9503 0x167a542c5610c41))) (q (q (w 0x1d6c3ba4a8792ca 0x142c25a84f89513 0x26ac1a94a8b8ba6 0x260e4c18720951b) (w 0x1062547c4890831 0xfca548c3e9090a 0x2a5647c8a939262 0x64a54bc7150e61)) (q (w 0x209a54cc2970542 0x124c3174a9b8ae2 0x2a7e18284ce953b 0x1832550c9c507e9) (w 0x2a8e2f68a339466 0x2a8a368ca970da1 0xe942c44a97813e 0x2426484834e9547)))) (q (q (q (w 0x1d1a552c4b509e9 0xcb43284aa78eb6 0x23fc2cc465187b2 0x1c5439884e49553) (w 0x138237fc6ff0b6e 0x1bfc1214aab8b5e 0x28343074243881a 0x1d6c39043f787ee)) (q (w 0x1c864b584be8dff 0x1cb24a6c94d0edd 0x24bc3b74a899512 0x1cbe3a5872e8edf) (w 0x12b2497c48d0959 0x182a556c3c50912 0x157c3154aaf8a66 0x1c8e3a587229563))) (q (q (w 0x13e2366caa70d99 0x28aa553c14f064e 0x151430c4a2b884a 0x2ad619688aa9567) (w 0x168255bc03b09f1 0x18b2210c6090842 0xf041a94ab98b86 0x18e1c380629577)) (q (w 0x1082322c6450005 0x1a40864abd8bda 0xb5e16e82d6957f 0x15842cf86cd06a1) (w 0x12c427142dd8782 0x2b0e13785ce9583 0x1682360c6c30d81 0xf4403e46c38782))))) (q (q (q (q (w 0xcb425884e4958b 0x2b262f58618958f 0x18b2565c06b0759 0xfc0394acd93a6) (w 0x1d6c3964acf8072 0xa8c14c81928e5b 0x2b4605383f28eb7 0x2a52569c4b509e5)) (q (w 0x15e44e94a9587b2 0x18ba56ac6330c5e 0x16cc2f5823d056a 0x25c449e8ad495af) (w 0x18ba49ec5d90ae2 0x2b664e9819305b2 0x18c631885bd0c65 0x872319c30b1195))) (q (q (w 0x14bc301421d825e 0x162e295858a8c07 0x16122c3c52b0b0d 0xbfc19e45858a56) (w 0x12de18184b6867b 0xfb218fc2fd063d 0xbf419043ed8602 0xc8e17e83228643)) (q (w 0x59a192c2fd0649 0x4b40b54167825a 0x5a6096816882d7 0x162219fc2ff067d) (w 0x14a42ab45898a56 0x156629485588aaf 0x15722adc5290ab5 0x4ac0a645298a52)))) (q (q (q (w 0x15762ea89e2829b 0x2a8a047c277011d 0x14842a142778a56 0x150629085408a87) (w 0x5620abc12502ad 0xbd418a4159824a 0x4ee091813a862b 0x12ca2b7c5230add)) (q (w 0x48c09e44b38a4a 0x232e2818ac6827b 0xe520c5c18b0a9d 0x7240e3439588fe) (w 0x72628282dc838f 0xa16ec1231221 0x18ec001454f8c86 0xe32080028c77))) (q (q (w 0x60a041c6550105 0x1a040c146418cfe 0x60e34281828c87 0x9b20e1c68b0385) (w 0x1ac413646558d5e 0x19fe36a835684db 0xd5a340c6d706ad 0x1b741ab46858db6)) (q (w 0xd5e36f83568d17 0xdca357c6e306e5 0x1b941cc43738dc2 0x10e638184388733) (w 0x12ca358c7190965 0x1d4c2dd44b38e36 0x1b5e3ab85ba8dab 0xe622ddc7550b75)))))))) (q (q (q (q (q (q (q (w 0x1dc421c43998ee2 0x20e3b280828873 0x1b5232ac7650ca9 0x1d2c0e146d58eca) (w 0xdce3a583728387 0x1aba32fc7150cbd 0x1d7432046af8e2a 0x19fe3ae867e8c83)) (q (w 0x190a31dc75f0c75 0x1d7c34046438ebe 0x19ce3ac86728d03 0x1b1233cc7590cf1) (w 0x1d6435846c58eb2 0xe39f80028d63 0x1a120c1c73f0305 0x1c2c33746858e7e))) (q (q (w 0x1b6e38587088cdf 0x1a2a2a7c70b0a9d 0x1aec334468b8e16 0x19f635d867c8cd3) (w 0x5a34ac6bb0d29 0xc0400b435f86be 0xbf617e80168603 0x5a35dc87d002d)) (q (w 0xc0c00b42ff85fe 0xd6e1ad80168607 0x5a1b2c365002d 0x21cc00b46dd8ff2) (w 0x1b8643380168dbf 0x5a371c84d002d 0x223400b46e59112 0x1c2644080168e07)))) (q (q (q (w 0x5a385c86b002d 0x21dc00b47159066 0x1c6e43780168e33 0x5a39fc817002d) (w 0x541b340178f3a 0x1d2e3e48366802b 0xd9a005c00b06cd 0x1f7c3a540118022)) (q (w 0x12de09884b686cf 0x1aea047c12f011d 0x4c418146bb8fba 0x12ce09484b28607) (w 0x1b72358c1290d61 0x1f6436f46dd8f6e 0x1b863e686e08dbf 0x1b92371c7c30dc5))) (q (q (w 0x1fbc38146e58fd6 0x1c263f187088e07 0x1c52385c7d10e15 0x1f6c38c47158f7e) (w 0x1c6e3ea871a8e33 0x5a39fc7bb0e7d 0x82435040178f22 0x54442474b8416)) (q (w 0x1d4e46f800b0022 0x5743aac5e109f1 0x1d66356823c8eaf 0x14cc361475d8ef6) (w 0xcb441046c383be 0xf84197863c8ebf 0x1e523b2c40b081e 0x23e23b8c289051a))))) (q (q (q (q (w 0x81411e479d9232 0x13042d786088f93 0x26623eec8fd121a 0xfe23efc3dd07b6) (w 0xef41a947f9813e 0x251c4bc8224902f 0x28b4325483392ae 0x21362fb862e8c97)) (q (w 0x7ae0fb81eb0325 0xd5a433c0c10c79 0x39a1dac3b50776 0x84c52840818102) (w 0x157c238862a8777 0x1a8610686a090d7 0x8541f580d10125 0x1e22049c0ad01da))) (q (q (w 0x8563f388df03d6 0x25406e87c90465 0x1a2c39b85428f93 0x21ce107823c90df) (w 0x127c42648778182 0x176c426487d8bb6 0x22262dc823c9103 0x2202446c0650219)) (q (w 0x195a488c49f05a6 0x127c20c40038006 0x25e636683528caf 0x266624e84970ea5) (w 0x278e258856109c1 0x2c00880150dc5 0x29462d9823a945b 0x2232551c2d305e5)))) (q (q (q (w 0x17c039488d81ae 0x1f5a56dc065158f 0x2b7609181290982 0x12fa433c0c510cd) (w 0xbec43888870a66 0x17b4557487185ea 0x2b8644f889315bf 0x9a416381830d71)) (q (w 0x2b962f8860c95c7 0x2b9e06880d71109 0x2ba60da81b70c45 0x29460da81b314a2) (w 0x1b9a346c6410d19 0x744154467f8cfe 0x2b92373c12d0a56 0xc0554aeb8502))) (q (q (w 0x2ae24f88628007 0xce019803509c9 0xb7c2ed849f0c5d 0x18f434840358bee) (w 0x2bb624f88f28d23 0x12fa577c5710b55 0x28dc3054af18962 0x2bd61d8835095e7)) (q (w 0xd4a57bc02b05f9 0x4ac57b4af9877e 0x2bee06c824c95ef 0x28b257ec4710835) (w 0xdb438f4a2d90b6 0xc9c57e436b86d6 0x23cc576894095fb 0x1cf639e856e9283)))))) (q (q (q (q (q (w 0x2bb62908525097d 0x265257fc5f50c45 0x15344ad4b018aee 0x2c1607c80789607) (w 0x2c1e03583c900f1 0xf242b983350759 0xbca584c49d00d6 0x2c2e1698ad503f2)) (q (w 0x2c3602f854d0361 0x2c3e2ba816109e9 0x5400580110e15 0x9f44df4b119152) (w 0x2c562e186349627 0x1d4a58bc3db07e1 0x106a58cc46708a6 0x2b5258dcae71332))) (q (q (w 0xb2c5664b1d8596 0x18c2566c1f903da 0xc3c1a74b1f85a6 0x2c8e4c184be9643) (w 0xc8a592c20305e5 0x2c4593c40106fa 0x17ec30c4b29800e 0x2cb600583229657)) (q (w 0x15c431585c309e9 0x170c2794b2f8a1e 0x15c420b8b318c56 0x1cca597c50f165e) (w 0xb8456a4b338d5a 0x11ec23a868a966b 0x125c24e8a2c966f 0x2cee1cd83d29673)))) (q (q (q (w 0x2cf60fc81ed0325 0x2cfe21185c909f1 0x8f238fc5330e3d 0x18225a0c6bd1216) (w 0x7440b34b438bde 0xfe25a2c4f909e6 0x14b425b4b479292 0x14b60e98586896f)) (q (w 0x256a440c881132a 0x10fc3014b498706 0x2d361f583009697 0x18b25a7c57713bd) (w 0x1ca5a8c57905c2 0x17442f44b5380ca 0x2be60298af896ab 0x12fa5abc09f07e5))) (q (q (w 0xd2a5acc3090a7a 0x23ea5adc2f705ea 0x24344a3853d0622 0x1a3634681e296bb) (w 0x2d7e15d81530475 0x153c4338155047d 0x13825b0c6870d06 0x1b8a1c5c38f0716)) (q (w 0x1ec03e806500b6 0x1ec0118078871f 0x2d8e24a84188047 0x13d25b2c19f0275) (w 0x174430d84f30566 0x2d9e144860a8567 0x13ac5b4c3a50679 0x21400582fe96d7))))) (q (q (q (q (w 0x11420084550892 0x2dbe1de84a496db 0x2dc62b085ed124d 0x10225b9c6d50ee5) (w 0x25e43614b7588e2 0x16d41fb46c38782 0x16c44b643f78b5e 0xfde1fb860f097e)) (q (w 0x183e4da87790c45 0x25b62ec85711599 0x7224bccb6b0c55 0xe455b41c9865a) (w 0x1c34483840a8073 0x16c42054ab7894a 0x14cc5918610959b 0xe8c19e4b238512))) (q (q (w 0x17541f5841f083a 0x158c19584e096ef 0x2dee4c1861096f3 0x2df62a481490995) (w 0x105e279841709e9 0x13225bfc4b50995 0x107a5c0c50b096a 0xebc2d44b8387c6)) (q (w 0xc2c3fc4b858a62 0x2e1e196840e8ff3 0x174c28584b5082d 0x30c06386449713) (w 0x2e2e36c83570eca 0x159c19483950731 0x13821cac923120e 0x2e3620783999286)))) (q (q (q (w 0x11aa5c7c94309c9 0x25942cb4b9186b2 0x2e4e2e8884c92cb 0x7225cac30b12dd) (w 0x14c55d41c980a6 0x241c3948a7c9577 0x2e5e544862294fb 0x13025ccc72107e9)) (q (w 0x1a82260c4b10a02 0x90411e887702a6 0x494093823a8d43 0x2e76064840c9737) (w 0x8925cfc4b50b9d 0x44c3cd4ba1840e 0x2e9612f87f69747 0x9743fb4ba79096))) (q (q (w 0xcf25d5c8151753 0x4744254bad8a26 0x11e415e8918975f 0xbb44fe86229763) (w 0x1d4435f87730ec2 0xbe410382890daa 0x27f615e85ed05f6 0x2ece17c82f71739)) (q (w 0x18c25dac9690449 0x7540864bb78af2 0x1a6c1194bb98c62 0x2ef6037810c9777) (w 0x2efe2ec85710c55 0x81c14487511385 0x18c24e1c2fb05f2 0x25d41124bc1891e))))))) (q (q (q (q (q (q (w 0x2f0e053822492eb 0x5325e2c5df083d 0x12445de4bc78356 0x2f262498630977b) (w 0x2f2e2bb84a10c61 0x154c2fb82a30c31 0x2f3e339813c979b 0x21b25e8c7590e01)) (q (w 0x17dc5a84bd3823a 0x21b422f8ba296a3 0x220c5d2884b175e 0x2ebe1e384ac9747) (w 0x10725eac64f0e4d 0x10025ebc5d5084e 0x2f4c5d34bd986fa 0x21c443f4ba79106))) (q (q (w 0x270e2f689c297a7 0x138439889fb16b5 0x174c28785e896b7 0x2f76285833a97b7) (w 0x2e9442589c31755 0x20c44418ba3110e 0x270c5aa888a9387 0x29449d4ba59106)) (q (w 0x10ac43488651766 0x2eae17a82f90852 0x21d42b8850b17a5 0xad4316855f09c2) (w 0x1b54397823d0bd6 0x1be437e86ad11fa 0xbec17c82f70e02 0x3245ce84ff0ba2)))) (q (q (q (w 0x2ac25d9c2f905ee 0x1ca43a884e10bd6 0x2ac617d82f905ee 0x1c7443885190fed) (w 0x122c27f85d11562 0x20541038bb310d2 0x21a643f88751062 0x21a2438c64f044d)) (q (w 0x2e943fb85130a36 0x2e8c41888151756 0x220c5d389c31116 0x1072418c8831752) (w 0x109c434c419008a 0x240a43fc5d507c6 0x17542f4488b8512 0x2ac621485e89387))) (q (q (w 0x15142654ba38baa 0x2e9e19084cc974b 0x23fe25f88ff0b2d 0xaca5d4c5550299) (w 0x14b43174bab8b86 0x2f4e2e88bb38c56 0x21a25efc2910449 0x1b525f0c5bd0b8a)) (q (w 0x81c5ef4be3840e 0x2f9634b822297bf 0x1332595c5451655 0xe7c3184be7896a) (w 0xa2c4fb4be9873a 0x2fae15e823c93ef 0x2fbe0648bed840e 0x156a5f8c4930959))))) (q (q (q (q (w 0xfa44344bf3835a 0xbdc2828b5a97eb 0x16725adc56105f6 0xa24111459d8e92) (w 0x2fe64ab822297ef 0x2dea368c6d109c1 0x18403e4b7b8a66 0x38a5fec3cf17f7)) (q (w 0x176c5a84a5b94b6 0x21e43e2868c96a3 0x1f162bb85aa8d1b 0x107243cc33d0831) (w 0x2f1c2644bff87d2 0x123c5804c01899a 0x177416f824c9603 0x3016064882e9807))) (q (q (w 0x2d3e1ac83c5169d 0x1b82603c91b047d 0x2264008800b002a 0xeee16c83ba9813) (w 0x7bc0c989d31476 0xce45a641fb83f6 0x2d362ef841b083a 0x2582605c1cb0b11)) (q (w 0x1764279496183ca 0x13dc2ef89c6981b 0x17844d94c0f89ea 0x15c42ec84fa9367) (w 0xb0416189669823 0x305621585e89827 0x6a460bc02b0299 0x6f40ab41a98992)))) (q (q (q (w 0x1d5a60cc4e109ca 0x14145bc4c1b896a 0x26c054864496f3 0x32448d823c983b) (w 0x1bd260fc9071216 0x1d2c1124c218d5a 0x176c1f48b628e97 0x306e2868c1a96c7)) (q (w 0x18425e7cbcf0d05 0xeac2c34c23833e 0x308c111458783aa 0x308e4868957051e) (w 0xab60c2818f0559 0x309615e847912f5 0x2fda613c25d0f69 0x130a5fbc123024e))) (q (q (w 0x1f5c09481230616 0x30a6238840a8253 0x102a552c1611549 0x32411f495592aa) (w 0x27b64f6840a9857 0x21f2616c14914a5 0x29ca5cdcb9b056a 0x2e6c3e74c2f8bb2)) (q (w 0x262411f87ed0192 0x18c23f6c127024a 0x188a5cdc55f08e2 0x30ce15e8c318d4e) (w 0x2a1261ac37f0641 0x1be45ce4c3788e2 0x49c0928c2a9873 0x17b423c86209877)))))) (q (q (q (q (q (w 0x309e61387e4987b 0x13d461fc3a5138d 0x2b7429987e09883 0x13fc28c851b0fae) (w 0x309c5fb87b88faf 0x2b7612f87b48fc3 0x1f043da825f0fc9 0x1ed25fbc9570fc2)) (q (w 0x31163f28c4384ae 0x4946228c2b0f79 0x4965fb86a5024e 0x30ea5fbc5710565) (w 0x1ee409181bf128a 0x6bc2ac4945984e 0x310c3de4559870e 0x1ee24a2c7e5128a))) (q (q (w 0x1f2a534cc2714d2 0x4943f4894508ae 0xa1c232878e824b 0x2b7408e87c08f1f) (w 0x1ee2092c1250fa6 0x1d6a3c7cc270f1e 0x79c54149458af2 0x2a962f08aa495bb)) (q (w 0x2fda092c1250fc9 0x4743e94bf78a1e 0x97c3e047d39746 0xc1404a84009857) (w 0x4942ae87ce9877 0x1f845ea87d69887 0x1a943c78bf88faf 0x1ef43eb87e90fda)))) (q (q (q (w 0x49c12f82570f82 0x1ee43da8c430246 0x14640944123984e 0x49e09187cb09fe) (w 0x49c09287d30f9d 0x30ac34e87230f6a 0x29a43e541258f6a 0x48e3f281250246)) (q (w 0x16942d6839f0b15 0x49e0158320824b 0x173a094c3d10959 0x9e404780f10c06) (w 0x1ac617d86b0811f 0x2f5a17dc2fb0965 0x176459744b387c6 0x105e2e984168f1f))) (q (q (w 0x2e7a3dac5d10c5d 0x14044f147b98ba6 0x1f060068b768f7b 0x21ba1b1c363169d) (w 0x176c44047cb8a42 0x1b0e28386c28f9f 0x2f21cac47f0729 0x13ea05dc0bb000e)) (q (w 0x2ca205ec4f70b7e 0xecc1ca44f787ce 0x13ee09c8226872b 0x8aa3e9ca8d07e1) (w 0x241c60347d792d2 0xdf409347e19216 0xf84061840c8fcb 0x130a3f6c32d0fd3))))) (q (q (q (q (w 0x1942437c22717aa 0x16e451948818192 0x1a3434849e38b66 0x138a346c12303c6) (w 0x6dc0da8691935e 0xac2638322836b 0xcb427044c797b2 0x173a519c4b1135f)) (q (w 0x102a2eec5f70bba 0x1c142414a698186 0xcb420646818d02 0x2ca629a84be951b) (w 0x8fa597c5b50612 0x108a465c8cb1666 0x8fa5a7c5db07d2 0xfc25bbc0cb041e))) (q (q (w 0xdbe486894706de 0x167a4d3c9a7155d 0x2a725cfc1b3037a 0x6643e54bd585a6) (w 0x18323e5c5970b3e 0xb845404bd78516 0x81c5a082ec9503 0x2a1c3134b41857a)) (q (w 0x17cc23e8620950f 0x11f423f896697b3 0x1b041764bf98246 0x8244804c078eda) (w 0xf341e3800a9203 0x18de0918636984f 0x1f7a31dc1230c75 0x48c32247df8246)))) (q (q (q (w 0x18f6091863c8c8b 0x1a1a2a7c1230a9d 0x48c1cb46878246 0x1a0e0918682872f) (w 0x190a320c1230c81 0x48c0c146438246 0x1d9609187648307 0xa4b3c12312cd)) (q (w 0x48c57140038246 0x219e091886695c7 0x1a825b0c12316c1 0x48c5c546a18246) (w 0x304e0918c129717 0x30723a5c1230e95 0x48c5e74c1d8246 0x153c33d81588247))) (q (q (w 0x30ae2a78686979f 0x13d2621c6710279 0x57625a815d0a1a 0x55a622c3bd11d1) (w 0x26520abc6830cf2 0x21244238c478ba2 0x312e1de859e9893 0x235a5cac4b11729)) (q (w 0x1c6a626c5d10ba6 0x22e400a800b0022 0x31463228356989f 0x15b41618c311361) (w 0x17e42354c3182a6 0x251453945f98c32 0x29ce29e8966928b 0x314e052809d0f3d))))))))) (q (q (q (q (q (q (q (q (w 0xb7250fc12d143d 0x7e1118225003e 0x177c0af833909f1 0x11dc23986d898ab) (w 0x31660db856e98af 0x31425e1c2871785 0x32411e4c5b860e 0x49c2654c5d840e)) (q (w 0x5762f0815c824f 0x244a62fc50909e9 0xc141fc4c618bda 0x319610e85ce98c7) (w 0x175443f83e310f1 0x31a629d896698cf 0x18b2635c5b7135d 0x31be4738c6d8ba2))) (q (q (w 0x31c6403825f11bd 0x1f82639c5d90c59 0x3242074c758192 0x31e6014832098ef) (w 0x305e2658c170991 0x1b5263dc3e10da9 0x2fc3ac46b18d62 0x114020827298fb)) (q (w 0x11e45d8840e84e7 0x32064448b9c98ff 0x190a641c429138d 0x244a642c6770336) (w 0x47442d4c87857e 0x22e2638cc711913 0x14ac2978c711392 0x24cc17649c98ba2)))) (q (q (q (w 0x31c643488789267 0x259a645c2df1539 0x95c4034c8d8aca 0x324612f8806991f) (w 0x1eaa454cba31151 0x47408988b908be 0x238c649cc9110b6 0xad415e8c6e992b)) (q (w 0x3222295c52b0a5e 0x116444c452f9922 0x209414488411206 0x1eac29788b904ba) (w 0x3254648885b0226 0x317445447ab991e 0x22e43d586971216 0x14ac12e88250a5e))) (q (q (w 0x323c4208c9110b6 0xf645cc452b900e 0x189a297c0a50616 0xaf45d8891b0eba) (w 0x7a3d5c4790192 0x81c112823d00fe 0x26e44fb8aaf02aa 0x193c35685ed0512)) (q (w 0x31843b9890d0ef6 0x137c4cb407f857a 0x11e45d88c7f1236 0x226606482bd0f56) (w 0x14ac46d851b100d 0x23d42da89ae9153 0x30f43ba86fb0e5a 0x11e425248b988f2))))) (q (q (q (q (w 0xb9c48948db877a 0x1d0c3bb8aaf0b32 0x1cac394872f121a 0xb9e2f685610a66) (w 0x8ea4cbc0a51065 0x3f403c49f7840a 0x14dc29a896681fb 0x246448d875c98df)) (q (w 0xaf4064895f0ebb 0x18245068a069233 0x26464c88a849237 0x1dd42da872d135d) (w 0xcb42b08a851322 0x239e4e488e69323 0x20924e4c0a50c95 0x974467884100fe))) (q (q (w 0x14ac43d851304ae 0x324442d88a911ce 0x2aba295cc9311c6 0x10419e4825980e) (w 0x14ae29588069083 0x294403c30b07e9 0x21ee15a8c5c90b7 0x12fa454c47918ed)) (q (w 0x1882467c4c316ca 0x20ca471c47b0ad6 0x2c5a419c0a50616 0x190439a48e78616) (w 0x19fe33f83c2941b 0xf9c10c80cf0ec5 0xae615c8afe8433 0x19123b1c1bd072d)))) (q (q (q (w 0x182a58bc0c3018e 0x271a5b2c5f10506 0x17b45424c07808a 0xa2c0ee82ec98ef) (w 0x167c0cc859698ff 0x323e32186769913 0xe361c683910695 0x562648c0d91455)) (q (w 0x178c6484c93991e 0x2aae55589129923 0xf641b74c958ac2 0x325e0a784e686df) (w 0x18f264cc5af09c5 0x14ac46f40a98152 0x1914199840c8a57 0x73c0b448df962e))) (q (q (w 0x300c16f810d007e 0x5a618883f0807f 0x78a01fc493007d 0xf6440341cf8d2a) (w 0x124c16f86308d2b 0x14fc3054c038ae2 0x113422e8a2c8a7f 0xb1e35b82c69937)) (q (w 0x236264ec5f10c15 0xaf43114c9f8b2e 0x10341a180e29943 0x328e07781048687) (w 0xf641a1c34307e9 0x329e1978644994b 0x52c36e4ca986ae 0xa540c186b29957)))))) (q (q (q (q (q (w 0x1ace19483568307 0x2c2e58582a115a9 0x11fc2f6836f06ad 0x4dc1154cad88fa) (w 0xa2c29f4caf850a 0x32c61408c9c8a7f 0x3146186832918a1 0x1d42659c16509f1)) (q (w 0xd5a65ac5270a4a 0x12d46064cb78be6 0x32ee2848cb98ae2 0x32f6459845f0f49) (w 0xbca65fc45f0f2d 0xcbc6284cc1854a 0x15c462f4c51860e 0x132262fc5d9096a))) (q (q (w 0x32c4394cc38a12 0x21ce2a9814c8197 0xb2a661c4b51985 0x14ac0c942cb8a56) (w 0x24ae295892a8327 0x1bba4d0c52b1341 0x14ac14f46ef8a56 0x28ee2958a3a853f)) (q (w 0x2a624cec52b1339 0x14ac4ef4a998a56 0x24f6295893c93bf 0x1d6a16bc52b05ad) (w 0x14ac154475b8a56 0x2b662958ad88553 0x7aa005c52b0015 0x14ac00841eb8a56)))) (q (q (q (w 0x5629580148023 0x2cb258ec52b1639 0x14ac59e4b2d8a56 0x2db62958b6c967b) (w 0x25824b6c52b12d9 0x14ac0fd49618a56 0x309e2958c2683f7 0x251250fc52b143d)) (q (w 0x2c39f452b8a56 0x331615d8686928b 0x331e00580150e29 0x1c62664c0150dc9) (w 0x332e00580150022 0x3042666c55f0b55 0x24c45464ccf8a22 0x384628835099a3))) (q (q (w 0x2a62628c2f50132 0x7fc3188aa30af2 0x444a24cd385a6 0xd4266ac015128b) (w 0x1524268404d809a 0x1b7266bc5170286 0x2eda66cc00b002a 0xb840c94bb785c2)) (q (w 0x3376052881099b7 0xb2019c0331831 0xa243084c1980b6 0x33862d9822299bf) (w 0x2f9a671c39705f5 0x446644ce58a1a 0x29440e4cc98016 0x334197840c99cf))))) (q (q (q (q (w 0x33a625884c2819b 0x209a5dcc2e11771 0x29440f4ceb814a 0x33be2298c4e99db) (w 0x1ca262c5330989 0x7d40c94cf180d2 0xb540c94cf383d2 0x114c51642d585b6)) (q (w 0x12642508a2c85b7 0x33de008873e99eb 0x2a7267cc1591361 0x12846274cfb8b8e) (w 0x25841794cfd8932 0x169267fca9901de 0x3406288857103ea 0x331a66cc01119b1))) (q (q (w 0xa1416e4cc78022 0x6e40ac42dd8042 0x2dde5bb80cb1a07 0x26405180cd0c89) (w 0x2640518ca69a0b 0x341e4a38806994f 0x316a684c27b0325 0x28c3224c5b861a)) (q (w 0xbd462d4d0b8132 0x343e2b486229a1b 0x88a5f3c14517cd 0x286c0c9419f833e) (w 0x2ba41764d1185aa 0x34562b485989a27 0xb1268bc2fb0da9 0x4f268cc6430d6e)))) (q (q (q (w 0x33c4424d1b8336 0x310427c4d1d81aa 0x13d268fc5131883 0x27c3d74d2184ee) (w 0x24b44a18a8c813f 0x1b0a4a1c8210ebe 0x42a361c30b00a6 0x50c5294d238b0e)) (q (w 0x95c127882894a7 0x349e02987889a4b 0x32b44da8d0507e9 0xf6435286ab128e) (w 0x15d62ba84f49a0b 0xf14694c44d0ea5 0xfd2695c4ad08ba 0x274c1dd4d2d94b6))) (q (q (w 0x11743a943bb8326 0x123e695848f090e 0x2e72697c1fd0f11 0x44c3d74b8f971e) (w 0x11e45d888f89a63 0xf646688a069a67 0x34d608d878899a3 0x197c69bc9b51949)) (q (w 0x34e635286ab128e 0xc8256dc05515b5 0x34c442f4d3b86fa 0x28de51b89bc9a7b) (w 0x34fe289857f0565 0x28da1ddca3b0775 0x1bc44b987230ed6 0x132a6a0ca070a66))))))) (q (q (q (q (q (q (w 0x2a726a1c4cd186a 0x28426a2c23d056a 0xcb4519834b0abe 0x34565748d149423) (w 0x1d626a3cd0b06ad 0x8f23acc6f50b6e 0x24dc4894d498d4a 0xa461a4d4b951a)) (q (w 0x38a61ac4cd0996 0x5541214d4d8096 0x2dcc57f42438666 0x2b6a5b9c5f5041a) (w 0xc9c5ce4adb83e6 0x15940a984e29a9f 0x31a629c8c688acb 0xaf448c8d050481))) (q (q (w 0x24245464d518192 0x526a9c8210ebe 0x32b26aac44d08ba 0x90c02886f90c8a) (w 0xf644108d53151a 0x246468280cb0192 0x1ab443b4cad857a 0x2a34121870118b6)) (q (w 0xfc2121c0c907b2 0xb4c3da47218e42 0x32469988128f6b 0x6c52d4c5b9022) (w 0x6f43114a5b87ea 0x44c69587ae9a0b 0x11c420183ef085e 0x6f429e8bf89a67)))) (q (q (q (w 0x188c3048aeb17ae 0x1ab4491876b0482 0xaf437a86eb12e6 0x1e741ec8a070bda) (w 0x2f3a6a9c0c9057a 0x117c4774d57973e 0x217c4188d311aa6 0x2324692884504b2)) (q (w 0x123a6a9c25d117a 0x100c1f7848f885e 0x217c69888f1117a 0x35026acc25d04b2) (w 0x34c26adc3d90616 0x356c6aec8ef08be 0x22f46a98d5911d2 0x974464825910be))) (q (q (w 0x281c49880cc9aa7 0x1d64261493187b2 0x4746a944c387e2 0x1d6612e825910be) (w 0x123a6a9c1190f11 0x741fa448f8806 0x355c1204d5981c6 0x13c35687490d42)) (q (w 0xfc43e986f50de2 0x156c0ca80a30132 0x2f9c26583af060a 0x234c28684b5095a) (w 0x3241ec85ed1a96 0x6564748605028a 0x1a043e484370d35 0x25cc1dc86ad0ed6))))) (q (q (q (q (w 0x3841f887d30dea 0x5ec0bc807a8d03 0x156c15382328d37 0x1a6c26684d10b96) (w 0xf1c0358681060a 0x96442f81190f12 0x2544748605028a 0x65412e88bd0712)) (q (w 0xf64226845d0ea6 0x65612e8471117a 0x1434340c4b5141d 0x194411e88d30b66) (w 0x32469981951a72 0x96442f8d31028a 0x974201842f117a 0x15403a419587de))) (q (q (w 0x42c04580f901b6 0x1d4c1e3806b021a 0x4643c4844d08ba 0x34c420188bd08e2) (w 0x217c4188195056a 0x22e12e884504b2 0x3e610285b31775 0x17bc62883b318d1)) (q (w 0xaec174860d0c22 0x2bac47480f9047a 0x2434367848f07e2 0x23c404a86ad128e) (w 0x2a5438086f90dfa 0xfbc04588f91232 0x514064883107b2 0x211412c885f1a62)))) (q (q (q (w 0x217c08e825d117a 0x27a045c25d04b2 0x357445e409f88be 0x160c31a40f9823a) (w 0x1d6404580f8832b 0x349412c825d10be 0x33419789088117 0x1a864848b9c891f)) (q (w 0x4ea3acc031179d 0x904261815902fe 0x1ab439186750cf6 0x24c437a86f10a9e) (w 0xf641858cd1140e 0x20c404c80a302ff 0x22c69288110192 0x38c028817e8987))) (q (q (w 0x1bd4356866110ee 0x20c41ec84c307e6 0x207c69288110192 0x117c3ca417f8116) (w 0x1f2641584c38226 0xc2c4a18d411535 0x18c4415855f07b2 0xaf441684931726)) (q (w 0x32440f817f056a 0x97c4098d251022 0x5fe045881d1052 0x1f4e54589071a9d) (w 0x1dfa484c3211339 0x53c3e949318232 0xfc46a88cad0dd6 0x342a3e9c82907b2)))))) (q (q (q (q (q (w 0x174c51a8d1f005e 0x2e04266853102da 0x90c1ab8821096a 0x17b43e98305060e) (w 0x97c409883107b2 0x11fc414817f0a32 0x2044064879d08fa 0x90e201808b1a4a)) (q (w 0x1f223cec45f1411 0x20a412f88130486 0x1d7a121c08b103a 0x2e740a783271516) (w 0x1bac35689070482 0x24c23e4c0c90dea 0x2f4a3e9c82707a2 0xf1c4ce85c3096a))) (q (q (w 0x1f4c2c68931079a 0xe6454647d3905a 0x18ac410875f0abe 0x250e2e184af096a) (w 0x16ac2bb8d5519ed 0x26742668173028e 0xc143e9844d08ba 0x124c3e4860507e2)) (q (w 0x204c416851907b2 0x117c41547d384be 0x282424989430fa6 0x20b42e880c907b2) (w 0x90c3e483f31052 0x3494408882907b2 0x90e0bf808b103a 0x30aa3e9ccd715a9)))) (q (q (q (w 0x241c3b580cd17ae 0x26724a1c6eb12e6 0x250c1f883050fa6 0x282404c80a308ba) (w 0xadc3dd883107b2 0x17ac2e184930576 0x17dc415817f0a32 0x174440e82b5153a)) (q (w 0x204412182bd105a 0x20a412f88131a4a 0x34fc56c47d38116 0x194450788210286) (w 0x17ac2fb882b0fa6 0x174454e84930b86 0x90c15a82bd105a 0x1eec40e817f0a32))) (q (q (w 0x204c69288110192 0x474045882904be 0x22c414825f1026 0x5fe59a8ad88117) (w 0x11aa121c45d1a51 0xc2c39047d38876 0xa842bc86ee8e43 0x35544a245799532)) (q (w 0x31ac11e4943889a 0x1c0437e86ad0e5e 0xafc6894945951a 0x2b5602780e29537) (w 0x2940454b35818e 0x2f9e2af80bc9777 0x2d9a615c32d0f79 0x34e462e4c518b22))))) (q (q (q (q (w 0x32b615e8c6b8192 0x329267bc57d138d 0x1a7c483865f12e6 0x344e4818ca58d2e) (w 0x344a694c65b01c5 0x34ce0528d138192 0x2b026a0c6cb1479 0xc45314b97972e)) (q (w 0x2f0a018c32f091e 0x47445f448f92d2 0x353e1f687b89a97 0x188a6a8c14f047d) (w 0xdbc3bc8a791826 0x26d423f847d0ec2 0x26441968a7d0df2 0x17b41ec8561151a))) (q (q (w 0xe5c68b865a9aaf 0x345e161828f01c6 0x2941ec85331469 0x1b546944d5b8bda) (w 0xe5c0be82fb0096 0xb0c0a7828f0266 0x8fc48181bf0582 0x34e4652850d18ba)) (q (w 0x355c4698d5b1192 0x17b444180a507b2 0x296a694c08b040e 0x1904338813d0042) (w 0x357612f885294b7 0x8fc571c1b915c5 0x15026b0cc5d1abf 0x95c4174a0d941a)))) (q (q (q (w 0x30f42c78a349ac7 0x1a1a2c7c3d90bda 0x163c2524d658cde 0x1bac4a389230e1e) (w 0xe622c7c3d907e6 0x264419688f50b5e 0x163e23c858e8733 0x286a47ac3cb0641)) (q (w 0x5bc2d54a1b85b2 0x217c51788ee9acf 0x17646914d698116 0xfcc4a484a49ad7) (w 0x90e24882429293 0xa445da4d2b9a56 0x81c69587af15a2 0x2941ec8253108a))) (q (q (w 0x34ae1f78403085e 0x1824252855f1709 0x2e162f68479187a 0x2a8c31fc63f1089) (w 0x1bd432781ff04a6 0x25cc3b58b8511e2 0x1bac49189470e1e 0x22f41ec80a507e6)) (q (w 0x23bc04581ff1a56 0x14c68b4b859ad2 0x99c3c48903047a 0x25840fe8ca51a72) (w 0xf646948d5b1aae 0x17b405287e71106 0x2114064808b040e 0x2f52133c8f104a6)))))))) (q (q (q (q (q (q (q (w 0x1d4c2fe84411ad6 0x18c4256837717d2 0x42a68bc2d30926 0x10bc68b4cff99fe) (w 0x23bc20183ef04ce 0x99e5c288e91ad2 0x7f4129863f05e5 0x193c08d878905a6)) (q (w 0x163c1f988f10dea 0x2e144748267117a 0x22c1ec8d69014a 0x163e12b826791de) (w 0x13e4139832716e9 0x146c20185751a3e 0x28bc04542738ba6 0x12bc0a782728c7f))) (q (q (w 0x1ab44838751047e 0xfcc42b86f50dd6 0x20bc60282071102 0x2942f683d90c7e) (w 0x9ce2c7808b04ce 0x212405282891a25 0x22c2c7827310c6 0x2dd61938cb884e7)) (q (w 0x284441e8d011279 0x1cac2db8b990a62 0x286441989750d96 0x1efc05283d91076) (w 0x10345ba883c92eb 0x28461ec8a93151a 0x265c257872b135d 0xc14265883d0abe)))) (q (q (q (w 0x50c2a48d010b4a 0x2ee456c81f519ae 0x1efc0528a11017e 0x174428d849312ea) (w 0x2941338d1304ae 0x25d604582890116 0x34cc1478d391ac1 0x25d441782070192)) (q (w 0x99c0458257014a 0x1a92139c2730c36 0x25d662e86ed8dda 0x34cc05283d905d2) (w 0x218412b8847132f 0x9ce133808b04e6 0x241c11f8aa71739 0x1bac25785130d5a))) (q (q (w 0x2a845cc88570dea 0x2941ec830b19a2 0x174425c80c9040e 0x99c2998d5b10c6) (w 0x9cc31f882f10ba 0x296a139c08b0b1e 0x6fc62e823f0372 0x329469c8283051e)) (q (w 0x81c06482731a66 0xf642c7863f105e 0x3172139c08b014a 0x3246998d3905d2) (w 0x9cc4308257108e 0x9ce133808b014a 0x317411f828f15c5 0x11e435686f78dee))))) (q (q (q (q (w 0xfcc54a86f512e6 0x214c10380a50192 0xf642c7863f105e 0x22fa2c7c2730116) (w 0x9ce139858f147e 0x9ca2c7c5d31a3d 0x1a22133c26704be 0xc9c5f342739512)) (q (w 0x26be5e888f88c7f 0x29411282dd1495 0x2846129885e85bb 0x292e225845b0ea5) (w 0x1eba52dc2b71989 0x117c1334a89822a 0x2a4e08e8d31117a 0x240a5bac45f1179))) (q (q (w 0xba43808b858c9e 0x32410388f9135e 0x44c5ba87ae85d3 0x28465498a1096eb) (w 0x7f44e8c2b513a1 0x193c3c48c5d1206 0x1ebc37a81110d5a 0x2941ec845f07e6)) (q (w 0x66c0c14b99917a 0x21125e8c2691773 0x22c1338a111732 0x33fa508ca9310be) (w 0x334c179858703ca 0x21342ec8631054a 0x11c423c88f105a6 0x34bc17941e58fce)))) (q (q (q (w 0x7944d7811b056a 0x32408a87af054a 0x28441298845040e 0x99c0458a9310be) (w 0xefe1df83508b0f 0x12924d7c7430b2d 0x1ab45f64a118e1e 0xe662b083989527)) (q (w 0x20e45f3c113197d 0x99c2c382571973 0x2eec0458cad04cf 0x32fe08987969777) (w 0x16825ddc11d1775 0x251c1f845a185d6 0x331a669c6f9198b 0x15f466bc44b08b6))) (q (q (w 0x212441c8c49107a 0x19ec0194c498c0a 0x30c063854f0e56 0x12c46688139198a) (w 0x2941ec8b950616 0x2c0466b40c3865a 0x20e42498c48972b 0x20f2624c2571092)) (q (w 0x10b42f482570a26 0x128c20183ef189a 0x20ec28c85e8989b 0x20c442480c30ba2) (w 0x128c626842d04ae 0x22c20183ef04ce 0x22c4cb8bbb0b0e 0x99e23382da8187)))))) (q (q (q (q (q (w 0x2a5216dc4791529 0xad44ba4587814a 0x161c4bac4710c5e 0xf644cbc5f70ba2) (w 0x2944404a95814a 0x95c626c82f1777 0x562662c08b04be 0x6fc16082c3190a)) (q (w 0x1ab43278c5d047e 0xc2c55080310dea 0x81c05283d90972 0x141904c859a66) (w 0x33944d6858f19af 0x6fc11f8133029e 0x329469c84b5135b 0x215c2898c8510aa))) (q (q (w 0x29420183ef198a 0x95c4178207180a 0x218a642c08b04be 0x20bc6028c85132e) (w 0x22c052825f04ae 0xc9c531499787b2 0x321627a84f3029e 0x18bc5e6cbcd0595)) (q (w 0x33fe61f8b44998b 0x161a680c7491895 0x347e23c8d138192 0x1fc2694cd130fe5) (w 0x4dc6474d2b84b6 0x6fc16082c302b2 0x1ab43278c5d047e 0xc2c1fa80310dea)))) (q (q (q (w 0x81c06480a507b2 0xc9c0a78a8a8063 0x196c4a3891e82b3 0x48a647c0a501c6) (w 0x14416082c30336 0x32946478c5d037e 0x32469980311a72 0x95426980a50fe6)) (q (w 0x200c44087f28063 0x34ac12a8031014a 0x32454a4031932e 0x323e12a87f2952b) (w 0x265c697c80f152a 0xc64cb8d2b0062 0x1ffc2fb85d117a9 0xc43fa4d2b901e))) (q (q (w 0x97c4024031932e 0x34a2018c03110b2 0x1fc423c825504be 0x97c697825f04b6) (w 0x265e12d825f0fe2 0x1fd2694c50510ad 0x347c4174d2f932e 0x347e4cb8d2f04ae)) (q (w 0x204a697cd630fe9 0x265c68f8a399472 0x28e454a8d2e9a3f 0x265e4cb8d1f10c6) (w 0x241c07183471739 0x2a5637a86eb0cc2 0x1fcc064830b07ea 0x9da68fc3d9014a))))) (q (q (q (q (w 0x2a2c26581cb0a8a 0xad40a7813305e6 0x9f462e823f037e 0x12d469c8ca5190a) (w 0x200410380c91a66 0x29468f88030fe6 0x97c12d83d90fe2 0x186c01884ff04aa)) (q (w 0x1fc45dd87f2990b 0x95412f825b190a 0x292652480e2990b 0x32144cb825f1a55) (w 0x29454a8aa0932f 0x95c409882f180a 0xf6425c87f504ba 0x34e465289ac952b))) (q (q (w 0x29425a840307de 0x20bc60289ad840e 0x1fd412e82571026 0xc427f8a9510aa) (w 0x31344094a95932e 0x215c3fa825d04ae 0x200a4cbc997152a 0x30e254ac5d304be)) (q (w 0x187426d84d517c6 0x161c69c8c5d047e 0x1fc406480a5040e 0x96c12f880f0fe6) (w 0x2a542eb85d107b2 0x1942018c9970062 0x9744098587814a 0x3242e988570fea)))) (q (q (q (w 0x265c2eb8031105e 0x1b603681928063 0x187626488730999 0x30ba439c2591015) (w 0x15fc27a49978afe 0x2a8669084f8952b 0x7965cc81e51511 0x1d6c15182cb132d)) (q (w 0x7960f28d12932f 0x2a260df8d1b1205 0x2cac59e4b998ce2 0x94c0f288449657) (w 0xc443988291016 0x21ce10085ac83cb 0x17640c98a1f1529 0x152e2a585ac952b))) (q (q (w 0xc601881e510bd 0x1e9a0f2c1ef1505 0x168a0f7c8b508be 0x6942d6457b8af6) (w 0x3016002814c9507 0x2a0e60b8a830995 0x69660b81a50995 0x336a31fc14f0c7d)) (q (w 0x248c4ae42d985b2 0x13243f284ca985f 0x14542a28ab30b86 0x313608987929873) (w 0x1302642c50916fd 0x170c60b4aa99552 0x336e0028cfe994b 0x1872503c3d9140d))))))) (q (q (q (q (q (q (w 0x344e002861d8642 0x1ffa68dc2071785 0x3134018845f023a 0x4740184d1f8062) (w 0x34ae2bf8aa49a43 0xfb2646c5631919 0x9ec048c091088a 0x89213dc2171366)) (q (w 0x111610382bd1266 0x2a02499c495169d 0x141c5974a818942 0x2c3e2f08b0e965f) (w 0xb9a3efc2f90fbd 0x109c63342e78a02 0x2cfe2ef8b3e969f 0x31ba633c52118d1))) (q (q (w 0x148c6464c698a42 0x6d60a981b498df 0x2642585c2d31615 0x45bb49918a0a) (w 0xe6628283988003 0x2aa25b9c2c116e5 0x140c5194aa98a02 0x15e615285789467)) (q (w 0x23025bbc45f0f25 0x17dc4ba4c8d823a 0x207446082e90ba2 0xba601883d91a42) (w 0x31224bac32109a1 0x128c5ca88430a0a 0x30c27f85e9085a 0xfbc424883f0ba2)))) (q (q (q (w 0x2e5612b80310806 0x2e741a38aed0185 0x1bac37889070e46 0xf6418588071a5a) (w 0x44c65e4aed8192 0x19440f74c498062 0xc40648113135a 0x44c3ca41ef8a32)) (q (w 0xba40f784c2935b 0xc45768d211892 0x21ca0f7cd1f172a 0x348465c42e987a2) (w 0x247a261c03104ae 0x2bb415e881f0f92 0xc41ec84c3195a 0x347c12e8d1f03de))) (q (q (w 0x16f42e3824c83df 0x16f608e88bc8987 0x4745ba47c98062 0x34420f7c03103de) (w 0x1392439c2d5157e 0x17cc4b344e59666 0x2e3c2db8a62957f 0xb840ca4aed8192)) (q (w 0x15f415941958942 0x316a5c7c4b50a16 0x2f6c4104b95814a 0x22c283850319d6) (w 0x29468f81ef1046 0xfbc2018ced085a 0x2e544164c4983de 0x10b412b8b55014a))))) (q (q (q (q (w 0xfbc2018c490a32 0x339c01882e51a3e 0x9740f7879d03de 0x1e763e480319a3e) (w 0x1e74018809f03dd 0x27e15e87f28063 0x6a625a81a91909 0x7be679818b1529)) (q (w 0x4400a800b0605 0x1f2605f8bec8f3b 0x32bc11581390e95 0x2e5622b87fe8e97) (w 0x3c40808c2700e9 0x1244035810c8203 0x112c22d8c089893 0x32b608e885e98b7))) (q (q (w 0x2f2657c3b90b2d 0x144c60a4cb9938e 0x117c3cf4cbd8ba6 0xbfc3ab4ceb88ae) (w 0x16c08047578606 0xc241dc86ae8203 0x14d465746af8a6a 0x9325eccbd906ae)) (q (w 0x892657c2d7042e 0x18fc4aa42098412 0x33ce45487e119db 0x33aa68fc5d31829) (w 0x32f44274d218226 0x119452c4cbd90be 0xc46904d2d90a6 0x224265ec031197a)))) (q (q (q (w 0x44c08e87a308ca 0x213a699ccbd0062 0xc465e8d331a5a 0x241c4918cf2997b) (w 0x1892679c4790192 0x22f2696c6ad0ef6 0x1ebc22b8d33822a 0x32f412f889d08ca)) (q (w 0x8d41304cbd8062 0xc422b87fa9aaf 0x11943c94d5b997a 0x4543c94d63822a) (w 0x35ae6b187fe9ad3 0x356c65e80310ff6 0xa140ee8444997b 0x4400a82fc9ab7))) (q (q (w 0x35b618e831706ce 0xd4c1a883091951 0xbdc17c84089953 0x1d941c9873c85ef) (w 0x202a17cc40f12aa 0xe4e422825384a6 0x255420581c105a1 0x32461242f985f2)) (q (w 0x2ec4353897a8e7b 0x25ee23c82bd17da 0xbe6483892305f1 0x213c612c25f0ff5) (w 0x35c604e87ae9adf 0x35ce12f8c8d10c5 0x311a6bac25f101d 0x163c3db4c478942)))))) (q (q (q (q (q (w 0x9c01280749aef 0xf0402640758646 0x11f41ef840a809b 0x13f41d580488817) (w 0x14c454f4049866e 0x2a7e1438cea89fb 0x6a249ac0691269 0x14aa0d4c5450a12)) (q (w 0x173a151c2a30596 0x4c41b382cb87ca 0x15dc623452b825e 0x2ace2e18ab2988f) (w 0x13921fec3fd0991 0x1396531823f0b6a 0x1f6a6a8cd5109f1 0x13923edc13117ee))) (q (q (w 0x2efa576caed0b72 0xb4c5e54d79890e 0x113c2308c4e9797 0x21ee356887a9af7) (w 0x3172576c0c915d9 0x141440146a38d46 0x34a442e4d7d9012 0xf1424884ac9a53)) (q (w 0x35fe2dc8a8c8923 0xe626c0c16d1515 0x15ba1ccc9910b62 0x327a2b7c6210382) (w 0x35424c8c5210a46 0x191264fc327080e 0x13826a8c0a1012e 0x75a202c5b5080a)))) (q (q (q (w 0xdd42644d8380de 0x2c826c2c3d306f2 0xf845344b2180a2 0x29f411c84e687c3) (w 0xe6442e42398e52 0x35aa534c47910ae 0x2ccc11e4d8788ae 0x1ffa599c5b9080a)) (q (w 0x2ec45664d8994b2 0x226623c80c91132 0x189204fc09f101d 0x1c7a566c5f50582) (w 0x11a238fc5070616 0x3fc1bb84ab0882 0xef44c84bb180fa 0x95c402499191b2))) (q (q (w 0x36362148b549b17 0x363e1f184250831 0x2b4a6c5cd8b11b9 0x263c1f94ad38ae6) (w 0x362e6c5883e931f 0x248c3b68c510c45 0x89422286970c9e 0x1842628c5ed040e)) (q (w 0xdc402c4d91921a 0x28cc09b8c6e80b3 0x1bf447e872f0982 0x16c42f7840d0df2) (w 0xcb4299860b193a 0xdc63b0871d16b2 0x1c761618153172d 0x13d4279804702cd))))) (q (q (q (q (w 0xa44053897e972f 0x197c4b98d3692ff 0x29c5da8ad0993b 0x4bc09885ce95a3) (w 0x2064018881a976b 0x364e02987829a6f 0x2bc2129c25504a5 0xe942d44d958616)) (q (w 0x1fec01887fc9b2f 0x2c440188c089b33 0x36762ed89949b37 0x367e1cd80110679) (w 0x189a5d7c489175d 0x7a6d0c47b0ace 0x2bb26d1c53b0a66 0x2fe2199c1550666))) (q (q (w 0x21326d2c28b0502 0x5f26d3c5db0916 0x36a60a384cd004a 0x317e65d804718bd) (w 0x36ae17f83010831 0x20926d6c25f0db9 0x20d2412c2bd0bda 0x150a6d7c8370062)) (q (w 0x1fea2a1c3970e72 0x11e41cc4db18a26 0x36d628584cc9b67 0x319a6dbc2570ff5) (w 0xdc26dcc5f10bde 0x103a1b8c5030962 0x21ae4838a7d10d6 0x2c82645c5d71915)))) (q (q (q (w 0xcc6ddc73113f6 0x1a8e10386a28067 0x36f6096813109f1 0x1b72600c5151801) (w 0x146436e4dbf8a26 0x370e06186dc9b83 0x31026e2c5451909 0x3106098812d001e)) (q (w 0x14aa6e3c48b1b39 0x4ac265452b8bfa 0x12f43084dc98262 0xe2c195834a897b) (w 0x4ac2a284ce8717 0xcf449944cf8262 0x26e04d80a89267 0x2a60aa833109cd))) (q (q (w 0xcf26e5c3dd07e5 0x4ac2774dcd8736 0x132c2ad84ef8262 0x374612b87149b9f) (w 0x374e38a82570db9 0x4c6eac25d0db9 0x103a6ebc00f0012 0x97c3db4dd98652)) (q (w 0x1f9c08e87c31bb7 0x4ac0c38dce9bbb 0x1c7c5084dcf8262 0x190c34781e09423) (w 0x373e6e08dce9bbf 0x1292508c3bd1421 0x2e42004b47968e 0xd841ae852a9bc3)))))))))) (q (q (q (q (q (q (w 0x2bfe1608afe8a57 0x23ea6f1c2c318cd 0x13ea6f2c3070a72 0x4e44ab88fd1482) (w 0x29865308b9c9483 0x1e4604e84590f21 0x379e20c8dcd125d 0x13d427c8b5504ed)) (q (w 0x634098812d0b1a 0x37743ea84290ba6 0x3c00480131b7e 0x3c09681311aee) (w 0x1d9c37f8d948263 0x1f1c03f8dd09aef 0x1b8c3db81310e32 0x3c00480131bb6))) (q (q (w 0x1a743918d949b7f 0x4c38c82891206 0xdc26e8c00f0012 0x1f4419680c910d6) (w 0xa243e38bb507c6 0x95c38a8dd10dc2 0x4c438c85010a66 0x1edc6df87ef0ba2)) (q (w 0x3c0048ddb0dc6 0x1e4411243718026 0x17ac557876d0c9e 0x81c6e886e106e2) (w 0x37743ea82570e2a 0x14cc09887190a02 0x376c37187b70512 0x1cfc00780090026)))) (q (q (q (w 0x2400987eb1bae 0xdd403e4131801e 0x1f621b8c3210702 0x4c2c681311b9e) (w 0x5a098c00f0012 0x376c371845f0226 0x3c0988ddd0faa 0x1b72098c0130012)) (q (w 0x4c4442424f849e 0x4c60098009001e 0x1cfe24585db1bcd 0x1e462ea84290831) (w 0xc0417f848d110a 0x47462747c78262 0xd6c1af83650f8e 0x37044ce47c78262))) (q (q (w 0xc0417f86568fb3 0xd0425f46578bb6 0x264051854e8683 0x13cc0e8858890d7) (w 0x109c2004bb589f2 0x36b66d68a2c9b7f 0xd941af87530f8e 0x28b23e3c13106b6)) (q (w 0x13c6864dc184be 0xfcc1fc80e307ba 0x1a9435589470cbe 0x26f26e7c0a5123a) (w 0x127c3da4dd18b62 0x376e24587909baf 0x33826eec05f01fd 0x29e653c828f026e))))) (q (q (q (q (w 0x1f62670c5191339 0xc417e83030b1a 0xd6c1af87c71622 0x35023ecc13106ca) (w 0x370a38fc3bd0e3e 0xd7c3e38b110d76 0x141c098836506b6 0xd7c3ec86df1b5a)) (q (w 0x1aee098836506b6 0x1b7e21584591bc1 0x1b7c627811d1b81 0xc046ea86bb0dc2) (w 0xd941ad835f05fa 0x259a180c6dd0262 0xc0444246bb9a2a 0x1b7e24488688603))) (q (q (w 0x30323e3c48510d1 0x170c2fe85ff03de 0x7be5df85710a22 0xb2a3ecc5b10819) (w 0x16bc39042cb8bfa 0x2c4630487218b62 0xd3c1b583310fbd 0x18ea1b5c30b06a6)) (q (w 0x31740014c0d812e 0xe11a88310196 0x32e1ec8a611205 0x8a632689e30451) (w 0x2b4a326c29115a1 0x131c2004a61866a 0x2b465a585ce898f 0xe8603e83a100e5)))) (q (q (q (w 0x14545a5c5470991 0x36b63ec86089a83 0x203c6e0c25f10c5 0x88c2d98aae9b87) (w 0x1c9c391864f0ed2 0x36fa111c5330982 0x11546cf44c187c6 0x35b2393c4ad0892)) (q (w 0x2d3420f843b0746 0x10621d1c5df07c6 0x36fe2ef84f30752 0x37561d283a90835) (w 0x378623184510015 0x2a3e2ef8335151d 0x8ae04e82910455 0x36d2242c48517fd))) (q (q (w 0x125c6b64db5896a 0xd641b0846c9bcf 0xe741bb8cd488db 0x2a9c2074de98876) (w 0x2a9e064890718ea 0x33526f5c5190fe1 0x2f226f6c3cd078e 0x1c8448d4bc98abe)) (q (w 0x37be04588188e43 0x1ef26f8c48d1035 0x95c40842e785ce 0x37d61cf84ac9be7) (w 0x37ce41682bd1be5 0x36aa2a5c3cf0a95 0x2d365a680d701a2 0x1a46356872d0d21)))))) (q (q (q (q (q (w 0x3352505ca0b0fe1 0x24ba6d5c3c50796 0x204c08c877f1bda 0x20ac214844b04be) (w 0x37de3f88a0b103a 0x20ac6fb84571a6d 0x722505ca0b103a 0x37342564d3783be)) (q (w 0x175424486df0f22 0x37ac2f446df8852 0x2ebc22e8cd49bd7 0x11643ca4df7889a) (w 0x1b0c40c8df98226 0x37dc4d64dfb9416 0x207c4098dfb0efe 0x250a6f5c5d51bd6))) (q (q (w 0x37ac4138aad08ba 0x376a4a1c813135a 0x26b62e28be116d6 0x206a6edc48b0852) (w 0x208c214842b1bde 0x1bfc1a0892c9bd7 0x12c43b087670e52 0x14cc2808af08683)) (q (w 0x2896512882895e3 0x2ae62e88ab9082d 0x2c2a6f7c09104f1 0x1a443ba4df7893e) (w 0x2c42348c6230ef6 0x1d7447b4b119aee 0x35de078810a8ebb 0x1d7623c80c90eb9)))) (q (q (q (w 0x13cc27a80470389 0x7b43ad8b2a808f 0x107422185ce83db 0x173a043c085010e) (w 0x100421f83a3011a 0x12d42ef83e3010e 0x2362ef8a60810f 0xe8e5b18bf50679)) (q (w 0x110e028804f0c79 0x298665d8c5f138d 0x2412595cd230c69 0x14cc2104c5f922a) (w 0x20845ee881f0a0e 0x209c3bf81df0392 0x12ac1d78dab1bda 0x282c51288130bda))) (q (q (w 0x282452341c99052 0x112422688190ee2 0x289440985ed0392 0x206a0e4c8291416) (w 0x289441481c91286 0xb7c40841c98956 0xfcc3758907173a 0x14cc1fb41df87b2)) (q (w 0x207c4c588270a0e 0x77c3af8bdd17b6 0xf641f989730ed6 0x18bc40c87711412) (w 0x37a421f8449089a 0x12ac51288131416 0x20740e4882d0ba2 0x37b449841df9052))))) (q (q (w 0x2074512881303be 0xe7c1cd8c5e83bf 0x18ac5b58b5487ef 0x335421f8bf516c6) (w 0x17440ef881b07ee 0x207425581c9105a 0x72641483771bd2 0x175421383e30831)) (w 0xd8421fc46903bf 0x11a61bb83d31676 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11438305440071300866067),(1,6287762404088583343477207077011460),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(15,6247229765882061438279230744051718),(17,936845489248256133),(24,16979255381),(25,5963285946135329002508511487385605),(26,140204712845495),(28,9076843046387410083975),(31,77077507516117049700319382),(35,74357719601440902302056625),(36,609136323133350497794323972231),(38,12101573076290661130247),(44,9887945740058032709636),(49,1067447680156934276),(54,837764099563708551),(58,8412652158497456267406),(59,62871226962396630691676257),(63,314474553079777614694311190581),(64,1270064574820999191),(65,126033542186047456325828627),(67,4685803661178187157829537433280644),(69,6235476935654773530676),(70,8892375605650516533455),(71,5152356035464600899818151333830811),(72,117661972979867),(73,118209647976595),(77,14647097636781151133702),(79,1144014372185055295),(84,13208364209916567019527),(85,1004420927289540672),(93,116560313417877),(94,1071984270166769830),(97,6235476935654773530689),(101,3210116313280722427957),(102,1540278906819895303),(124,16644014145),(126,7674696811760307019918),(128,68007870329103000978653317),(145,32040223829836485148057604),(146,76775681939149551442460846),(147,71335183677961896250147013),(148,1085491220154351761),(152,1335409),(157,1315079681447600132),(158,1315106069726666756),(166,810742502202318980),(171,32038674285319895036256262),(172,1121523316176773159),(174,1071983720276615337),(179,819750800968704134),(180,1531279404348096589),(181,1035927981531652230),(191,9408947495606255190178),(193,307041168638452088749129302044),(197,72846562326915467196104877),(201,102266259734690),(202,1148555360443424943),(207,11363685274753373192237),(210,71335183677961894102442152),(212,76473450461726243993059496),(218,108210298305266000844955695),(221,1396146124410445839),(223,1387155418165714980),(225,128452426897000134244352014),(226,100067437764742),(227,8301971695703124467847),(228,114911045484596),(231,15089941082393800966160),(239,1121518367436087494),(242,1085481871150817416),(245,869296994543485073),(246,9335137994714264248482),(247,9408924972110560174242),(253,77077913146324988097437841),(260,1387141674538803220),(266,1116998822943662096),(268,117110270566547),(270,837769598330101906),(273,37783101291044111051563044),(276,4612068857384620294164),(277,1387177408263913501),(284,1022571721747150195295640870967),(289,136354543165597),(295,824258247410106500),(297,1581239),(307,1139523968308584512),(310,126941712344346214680379418),(313,13245334264205454065726),(315,1144046262788087982),(316,1108009767241474203),(317,5071174397523272421231499501068471),(335,1139514621251829917),(337,77078356160951919358484642),(340,1139514621721690274),(342,1135012671898681519),(343,1135012671898681500),(345,9408961004756541432034),(348,1720444884026400827),(355,14462814842529937571886),(357,9408947487359716991154),(360,1720444882952806462),(362,105015642783906),(363,1148522920622260386),(364,140200551743650),(365,4685909891720541290516),(366,51177306289150289358004946477890289670),(369,2695479),(371,38388006967746293205090369),(372,8892393620598513016977),(379,188022797295683),(380,8376949636931804880066890956980228),(381,224307217989731),(382,887298196832829572),(383,896305396087570564),(384,80273342496881),(385,124804368744580),(394,11953940565911115702276),(399,125358554316997),(400,116561924366468),(401,125358017388676),(402,125358554259588),(409,468430991934283783),(413,136904768807128),(414,126457663250566),(415,126458200121478),(416,115154243088435586265817169),(417,846853755896435892690528419860),(427,15053020595190753755202),(429,923326993851793540),(431,932334193106534532),(433,77078319244940828349309135),(434,986377388634980484),(435,119860593524899),(437,567645488522145479256512805552442396704772),(439,15385147574503235821645),(440,7822306793146197016708),(441,15680218895398507937804),(453,108210962388052657274740804),(454,1477237858758156356),(455,515041091276020755919761637440),(457,16644579382),(458,1860056472676393039),(459,1842030525603495980),(460,572019281996005463),(464,932341889620869256),(465,631423777459952433327488295118),(474,123314603042287727034376258),(477,9408654724793481052317),(479,12101532540045724098568),(496,188022797295635),(502,981902380739747986),(507,9408839395470833492175),(510,8707908163813708079317),(514,108202919607636519708975187),(517,1540300897656692758),(523,9187550532977523703905),(525,999917878962077846),(528,37783433377477285340905520),(540,15237560095721782919194),(543,623997043697243933215636947142),(545,218257487446025),(546,38385793119740276307787796),(547,210562987049040),(564,76171514195257416134353105),(566,138553499181212),(578,9076811514592278274198),(583,12581062299975925776413),(584,132506252411087),(601,1121518367436087446),(603,15436906723),(606,14020088501502648746021),(608,1121514519011033236),(609,1130507972356915350),(610,107599010140684363212816420),(611,8597155632980245651604),(615,1139543212245418147),(626,257522661221262924919569956886),(630,8560320698774472663204),(631,127558718431395),(635,1026939476591943827),(637,11363649242107861958661),(638,1031448570488528965),(660,1135037413527748780),(661,1148553159608279203),(662,1080995317645164735),(663,32644834507279763577151541),(671,14020088513049668362285),(672,13429734148748914294828),(673,307042076882518952194490089516),(677,9335137996364336988305),(679,1823994134176776196),(683,1135039063399366860),(684,131957302001805),(685,1135039063399170220),(686,136904768676053),(690,108203030288100962167349295),(695,7748786679091591283086777245089855),(698,74357830281905344559308966),(700,5172611206156221633643797888123037),(701,8892393620597372477615),(706,1144046262788341934),(707,463918596079656982),(708,1144046262788145326),(709,1144045712428351662),(711,75264155684703894810968198),(718,15680241429891399680048),(720,111225344855152482161532989),(733,1927607717301207090),(734,16644833345),(750,9408979012556504359090),(764,76473265962750964663812252),(769,1144052860663316666),(775,1544804499364626494),(782,5132024103121443089840328007811204),(792,140203706269886),(793,1135032458745126981),(795,1751936540138848260),(796,138555176222784),(797,1769950938648330244),(798,1787965337157812228),(799,1044962114592628775),(800,1751958533056086060),(801,1769972931565568044),(802,1842008532686258180),(803,7748447747163028619411),(804,1878069768117198868),(805,562996686692458516),(806,4612068869479248314397),(807,3547445),(808,463918596079403028),(810,126035017979635242799349786),(811,77076990962235442539315332),(815,3514649),(816,3547417),(817,3186971),(818,3219739),(820,3350811),(821,3514653),(823,3318049),(825,3252517),(828,3252519),(830,3350823),(831,2271892347914856037619194541916176),(832,574474002143846637213561036820),(833,1783483730447679532),(834,14794766178158820032578),(835,1819512527466643500),(836,14093884491596093440062),(837,14942340130748496445506),(838,2271773491464582780496249394085892),(840,314473646274736963220564008998),(842,1531279404482338836),(844,1144031964371361887),(845,1049453073729200270),(848,31435281412782840919547912),(849,3210012724991399206932),(851,3137847),(854,3547447),(855,1932106369327538188),(856,126045163959114853190877234),(857,123314344715807602564980802),(861,285879952189649323800356369704677015495351146732011564),(864,3547457),(865,4612194980716322758673),(866,3252549),(870,3023177),(871,3481929),(872,12138453053641413378118),(874,1878068121400131634),(875,1945622115810689074),(876,14610298737421724516418),(877,3318111),(878,92368775725188),(879,9187514500331140169935),(880,954843394345042004),(881,864771401797632064),(882,1134987379439861884),(883,1139542110049312935),(886,170979763044372),(887,76171219038349435975631020),(889,1121521662883037248),(891,4772781443558411813265804578406124378594131988),(893,3449175),(895,3449189),(897,1143994578694602878),(900,1080944183911415920),(901,963850593599782998),(905,3514721),(906,819735405523927094),(908,1035908187637710950),(909,1008886589873487968),(910,314473646274736963223181254703),(911,4612194980717128228934),(912,4612172464368527253586),(913,3481957),(915,8486515705882840047815),(916,3383655),(918,3449191),(919,3481959),(925,2271904730338006202848682145497134),(926,115465033918153988346748983),(927,77077507516135194125549702),(932,3481969),(933,51177428023221085793878941840464576518),(936,1860053722890649650),(937,136354073264332),(938,8560329705973257527462),(939,574474000446768720772995268740),(940,30830043577577798159638532),(941,1139516821281816738),(942,4686035998007800348727),(943,1035926876180766772),(945,15089936610131060293671),(946,119998505593084561080893444),(951,3137877),(967,9408961006405741690977),(968,9187491980683735875782),(974,124809201172684),(981,4685968444013389815863),(986,1148555360644874433),(988,9224493560170953719986),(990,13208440776058035019846),(992,9187514495383337353363),(994,9408924972659376775344),(995,74357239927539943622721671),(996,11437661439067005837365),(997,500916249433740747871160036878566971506754),(999,77078356133924276226678990),(1001,1008928926306238620),(1003,1535760461839237140),(1004,1540298698364862486),(1005,1148554810351706214),(1006,15385147566807795408932),(1007,32039670540121858879045636),(1008,15237433991081509568534),(1010,14228693157),(1012,188022327394323),(1014,188023401275411),(1020,186923755413533),(1027,1531279404348096532),(1035,12101573076292473487368),(1042,314474553079768606944965091376),(1048,1491011),(1049,1878056575655444533),(1056,126457663250575),(1062,1148557009710989502),(1069,1531279404348096565),(1075,1787965339640979460),(1076,9076798002144061571207),(1077,1824004582758588422),(1079,257522057164172478927826354196),(1080,1950087779065298964),(1081,67102135271651103778979985),(1083,170428463505427),(1084,609136020754362200886062203014),(1085,1950163647850799157),(1086,140204712845502),(1087,1121518367436087431),(1088,463918596079673364),(1090,136349240836228),(1092,1396161518378606614),(1093,11363757346092111814709),(1094,999917327528108167),(1100,4685936918815998222391),(1108,12618144956902162350135),(1116,38388006954236044213231703),(1125,31133566489222998084861974),(1127,881501563393400308432514744324),(1133,1585336895406874711),(1135,1012738319093439253098075930628),(1137,14093884496543895789647),(1139,186923755462741),(1146,8892344070006422151300),(1147,1720444885033271358),(1148,1540282755446382614),(1149,14021056788619290386500),(1150,3416421),(1151,279807698323500494243930701892),(1152,1387155418501308469),(1153,1387155418501275701),(1154,9408812373322977894598),(1155,3383639),(1156,623994323909329235074583462020),(1157,3383607),(1158,3416445),(1159,4612235516962065334352),(1160,140204712845505),(1161,14093884496544566927422),(1162,140203706269907),(1163,1396183508611162134),(1164,4686035996358532931639),(1165,4612235516962333696082),(1166,1396149973036736534),(1167,186922815889428),(1168,9408839395470833500310),(1169,3383679),(1170,3137917),(1171,37783433377478385121165392),(1172,1387141674136125469),(1173,106115691282594),(1174,13208364209916567396422),(1175,123709555400912),(1177,77077507489113046001041542),(1178,77077913186856835860447377),(1179,3137879),(1180,3137889),(1181,1544781406935744532),(1182,9408924972110560198818),(1183,3121461),(1184,76171551115762211568468092),(1186,272378244514514778272236494870),(1187,3416405),(1188,3579091735399373602836),(1189,128105990357056),(1190,3137845),(1191,1720444885033402462),(1192,3449173),(1193,25692699239112873404039188),(1194,115465033918161135642271766),(1195,3416373),(1196,1720444885033402430),(1197,140204713017532),(1198,14093884496543291547703),(1199,14093884498192558989367),(1200,869296994543542434),(1201,136905774579798),(1202,14130714927699797540944),(1203,262470492037476332793191841836),(1204,2793781),(1205,2924885),(1206,9408924972108614082722),(1207,257522057164249056065618214932),(1208,1148553160883421371),(1209,3514709),(1210,71335183677954199131553924),(1211,562996686222671901),(1212,77078245480483081000902790),(1213,38386973832963681350492182),(1214,3121495),(1215,37783433354946639397535773),(1216,563017027187785757),(1217,3121509),(1218,169882936098876),(1219,9076816018191838306482),(1220,11437553318590417354790),(1221,1026919676791791668),(1222,1400688211777126460),(1223,12545173125540996358164),(1224,1657456611449176161),(1225,3449161),(1226,1148557009711120606),(1227,9408979015304142626978),(1228,136354408882380),(1229,136901479956544),(1230,76171182117838041390874820),(1231,1855551774141546556),(1232,623994323909329235074650570885),(1233,1387141674270367780),(1234,1878131345130995772),(1235,7708197100478707265419444872511524),(1236,136901480054836),(1237,2793801),(1238,5172635970095348083144870864814295),(1239,15200626083974951534672),(1240,1396149973036736550),(1241,9224412492627606724791),(1242,3514711),(1243,2810167),(1244,11437553318590417379366),(1245,9335160511064878760114),(1246,1711436586065731685),(1247,208915733127228),(1248,1148555360443678935),(1249,136904768684247),(1250,1026926273861558336),(1251,117661570228358),(1252,68725181481013),(1253,136902151159862),(1254,136901411995702),(1255,136903560536150),(1256,106114683756605),(1257,1148555905367113890),(1258,972895731307806868),(1259,131954281152609),(1260,186922815889461),(1261,105565330874422),(1262,105565196656692),(1263,76171219038349435975893196),(1264,136904231526496),(1265,562996686692442132),(1266,116561118240852),(1267,136903426220116),(1268,117660629868630),(1269,123155772080193),(1270,28412966863738020437475350),(1271,3468379737511575330854),(1272,136901345738806),(1273,136903559749718),(1274,1121512866789990484),(1275,1396214294936739878),(1276,12886278241),(1277,3514697),(1278,38388006967726499579748405),(1279,103374594950228148538884118),(1280,139650862661729),(1281,136903425531988),(1282,186923755413524),(1283,186923755429973),(1285,136901278269492),(1286,277331515939669825596911108140),(1287,574473397570256365456716374036),(1288,4612194980717128302677),(1289,11275468897),(1290,14021056788617746677780),(1291,1085473624948015201),(1292,1026920776303419446),(1293,1148539963320803478),(1294,186926976639044),(1295,1040433780048076967),(1296,136904500060260),(1297,136904499298368),(1298,12953485364),(1299,208923115102330),(1300,105562780737600),(1301,9076811516241478590614),(1302,981897982156210240),(1303,68725181521973),(1304,864790095776948309),(1305,1612349146651205719),(1306,4612235516961259929620),(1307,940942028867029695485772079172),(1308,136902083084340),(1309,851279847053607069),(1310,12101573074642400837702),(1311,138551351017569),(1312,126034501659974902866935813),(1313,138555176222772),(1314,8560320698774472466596),(1316,169876023050248),(1317,139104865755342),(1318,2695449),(1319,71333560125763489279221905),(1320,14094708658021262041135),(1321,9335097462319832473769),(1322,11275468809),(1323,105563586043968),(1324,12886179937),(1325,14905446628856175190060),(1326,138555176222817),(1327,999903581418209427),(1328,9408924972111030304974),(1329,26297162157928486757777430),(1330,1085498367650930864),(1331,154487088627732),(1332,72544035543912610829885504),(1333,136903559659584),(1334,8523404687681584226503),(1335,7896026205001935413382),(1336,136903560437846),(1337,20771398479259925572409333558976823340),(1338,8560320698775009263749),(1339,7674638263315883761806),(1340,114859316620751259287593005),(1341,1400667318371532822),(1342,124825649627337670324174870),(1343,12101573076290661130248),(1344,140201625510042),(1345,596758434119231254397359390888),(1346,14093884496544566927454),(1347,314470926191642825358326612016),(1348,93098061459272188503171076),(1349,1121523316177813670),(1350,1540287703248683030),(1351,8523409190731657134287),(1352,9076811514592278274246),(1353,15975452360722967076886),(1354,631419546256495266526410383522),(1355,4686035991410395021341),(1356,869298643609600157),(1357,115464222261428487545389103),(1358,1148555360443572414),(1359,9335065857397042421813),(1360,628947897750361596845895303334),(1361,140200686092464),(1362,8781695141208258961583),(1363,1022612829947960112727198457911),(1364,34156213174254881670037540),(1365,7748766872050630666602952947974206),(1366,1085491219751690447),(1367,14020088513050473963580),(1368,1121531562716569815),(1369,1139543212245672124),(1370,1080981565830127687),(1371,3579091736498885230614),(1372,77078208550965587410927713),(1373,1477242807164370961),(1374,38388006967749042185568304),(1375,2576170584952838601561957374214188),(1376,13208364209916567396390),(1377,9076816013242291151026),(1378,8892344050210917417096),(1379,6494033123002691993736),(1380,139104060145787),(1381,8781650092566125265041),(1382,1720444882952609847),(1383,792725353370058887),(1384,76776087812551869449322674),(1385,74357830281905344760897734),(1386,153933104447495),(1387,93701159967618915289718806),(1388,9408947485157673500834),(1389,779215654804922503),(1390,936844941103079560),(1391,14020097521898996146236),(1392,940910600596194861120471334972),(1393,38085074315869460290175015),(1394,208915598377019),(1395,136353871487108),(1396,1720444884831576111),(1397,208915598417979),(1398,3837386685926659776550),(1399,9408924972660920287408),(1400,13134644792563942072388),(1401,940942028867007175288410374204),(1402,12101532540046328512520),(1403,108312969494662),(1404,1477237858892283921),(1405,9076766462650871070886),(1406,972895727079120967),(1407,1720444884026351671),(1408,9408979023553701355727),(1409,1148557009375166637),(1410,7674638254519656521870),(1411,1085481321462112396),(1412,1085494518219399313),(1413,77078097884006443927224477),(1414,626470504595802700874704461969),(1415,8892375605650314944687),(1416,4612172464368661602389),(1417,208919893893245),(1418,9408947493957323702462),(1419,1842020080779714564),(1420,139104865599645),(1421,9150557956290641444996),(1422,77078097884006443927306402),(1423,140203706269889),(1424,1477237859160735749),(1425,309519165813126866773551358005),(1426,1085473625820594321),(1427,8412688192243149996164),(1428,107598567378292548068548676),(1429,631424986976148929156377723034),(1430,1026940575633998021),(1431,1603343596529541197),(1432,77078097870501145153880262),(1433,2231322579063200234040884197777430),(1434,153937466523655),(1435,122408425186410819356295234),(1436,1004420928095387712),(1437,1080987069898653895),(1438,1085473625552068770),(1439,70126220933327874010955926),(1440,38385793119740276307787798),(1441,208915598770267),(1442,609136625549358428175966994566),(1443,3579091735399239286804),(1444,140204712763580),(1445,8892375604550803497156),(1446,74357461301979627019059332),(1447,9187514498681872752846),(1448,1148557009375387823),(1449,792713258406576263),(1450,140204444549336),(1451,186922681647133),(1452,13134644787616005505101),(1453,572019281995890755),(1454,1878069770868924493),(1455,11437445232199360462895),(1456,421967749342159459622661963987299036446724),(1457,1148538315999994054),(1458,1711436585125765173),(1459,14020088513050138124341),(1460,131407076188294),(1462,4564077015301645584507787325751447),(1463,193521630584926),(1464,38388006967749042185756752),(1465,4685968444562810036279),(1466,139104864698433),(1467,139103321784348),(1468,1612350795918622799),(1469,1607853794032132156),(1470,8892375604550803300525),(1471,1062977070912282788),(1472,1121526065091354820),(1473,9076770979996407218326),(1474,1950105371922587701),(1475,1540287703718486038),(1476,1121527164602982497),(1477,6936846556150277352341345514569732),(1478,272378244514564324466885181462),(1479,1148554809681158351),(1480,1008926177527193756),(1481,1148557009912316094),(1482,139102516478048),(1483,609138438975003871658447847592),(1484,117277168147375130702946308),(1485,140200484135007),(1486,1540278906820018231),(1487,13577312602188096593959),(1488,1387141674270367764),(1489,136904768757975),(1490,9335137996365948010660),(1491,70126147164364328817426564),(1492,71637304344289428509073540),(1493,9408970018003512787175),(1494,9187528000683587739782),(1495,1013428677844263057),(1496,41875083675052245073436103541651505288),(1497,77078245480486929828659406),(1498,628947897750361596845895565510),(1499,140203907596463),(1500,307041168638452088749129244700),(1501,463918596079673397),(1502,1013423728363954326),(1503,1148555360108077278),(1504,1148548761964372158),(1505,11363577191111095369757),(1506,8523368657784919343254),(1507,1067452079008948356),(1508,140202833592431),(1509,140203907473601),(1510,9408979014204631015586),(1511,30830043577577798159613956),(1512,307041168638461097597651427356),(1513,77078245493997728710770894),(1514,1148555360443572417),(1515,1711436586065338413),(1516,4549872033103966266778950729452905511210565698),(1517,136905372786904),(1518,136904701681880),(1519,11363757329598631878676),(1520,1130525566757953671),(1521,15385134050509878386741),(1522,1855516035382657060),(1523,1139534412997206070),(1524,140201759989950),(1525,11437553318590417354774),(1526,11437553318590417379350),(1527,11437553330685716389941),(1528,140202833805520),(1529,1135039063399170237),(1530,9076798003793396162695),(1531,1148554810352263394),(1532,2576128491667288936085707345477676),(1533,7674768869354344947848),(1534,8892253978219175354504),(1535,9076798003793396162710),(1536,616566985794377865346520776836),(1537,1148550411634614455),(1538,810742502202318983),(1539,117661570228375),(1540,981901280825409620),(1541,1144046262788145329),(1542,14499438108649581494276),(1543,71939646596776409689276550),(1544,9408924972660920205478),(1545,2576128490155799620174094440783916),(1546,1121531562716569813),(1547,71335183677961894102401192),(1548,59243416400319521383055493),(1549,1040457421293019305),(1550,15089819494550180372486),(1551,1860038328989499447),(1552,2793783),(1553,1878069767647412269),(1554,136903426318420),(1555,1013429776952729733),(1556,1540353673946349590),(1557,13208440776058035019863),(1558,9335097462319832539309),(1559,15237582629113283747895),(1560,4686022490505305563183),(1561,11474446838077608960055),(1562,8560320698774942154901),(1563,14094316844858177626215),(1564,9335174030110769184956),(1565,972894631593811989),(1566,14093884498193632993367),(1567,131406002446470),(1568,1108013067185864867),(1569,1747451633954234372),(1570,136355548766289),(1571,1148557009912471759),(1572,1013423728363749521),(1573,13577312605488242499632),(1574,11275567169),(1575,1008926177124515936),(1576,2576175538828136249009048058765332),(1577,116558701961237),(1578,8560329705974398263431),(1579,119687567288493311217205314),(1580,13503521126143398363185),(1581,1139534415011627092),(1582,1396163717401862197),(1583,77077802650529574596239558),(1584,14093884498193834369086),(1585,186930197864468),(1586,619044376919470616649068347538),(1587,309519165997544756919495245870),(1588,279807395833728110513388732462),(1589,3210116308882340356116),(1590,1148555360645005502),(1591,279808000370424893023302664236),(1592,74357424408491479600349390),(1593,1148555359906750654),(1594,1860038328989442086),(1595,14093884498193834369118),(1596,116561924366485),(1597,15385134050510213890067),(1598,1950141655940522034),(1599,11806479219254303899693),(1600,103374594950228149008785430),(1601,9187491977934352736390),(1602,1085497268072390820),(1603,115457101795693092269465647),(1604,13577312605488242360365),(1605,1148555360644898999),(1606,139653010145345),(1607,136902151045174),(1608,1013431976379195575),(1609,32040297616812779986280454),(1610,945894393560867997995703517246),(1611,13208620918393929523270),(1612,13208422760010325221414),(1613,1013423178742210624),(1614,1932092074602184724),(1615,51512574883901990418802218112551149618),(1616,14093884496544365289527),(1617,855786744074911886),(1618,75868803088981791333515432),(1619,15089828512196003905557),(1620,3657466509564609364549745593785629328673931268),(1621,8449424029661579591814),(1622,16644571233),(1623,631423775873356776761120276630),(1624,1711436585125814331),(1625,74357498236005667501957255),(1626,227056332455986),(1627,123315119627687931564097602),(1628,71939646596769812619509894),(1629,1148550411634647238),(1630,16980435031),(1631,100066027642934),(1632,1139516821348941981),(1633,1085497268072390852),(1634,631425893818114613765943599266),(1635,981897982156128310),(1636,1135026966690889852),(1637,1035947774888738918),(1638,1085495067505197167),(1639,9408924972108949561510),(1640,463926292795531286),(1641,188571949088836),(1642,981897982156111924),(1643,116561924366471),(1644,119860593524904),(1645,4990064567963310287404147288637573),(1646,819754093932625941),(1647,1711436585125814325),(1648,623997044287571273169042440361),(1649,32040297805993102333558828),(1650,1040457421158686884),(1651,1008905279020638229),(1652,13134550211474074664996),(1653,139103321096220),(1654,63477573957288180182837350397078986774),(1655,9335061420876953264224),(1656,792729751416569992),(1657,124830151204862002941583415),(1658,1148540514217754688),(1659,9408915964910768808070),(1660,767611684168092490135570333702),(1661,1148553160010743987),(1662,1148541065248735328),(1663,4990064567963310287404147288637574),(1664,15680241429891131383856),(1665,1324114369768120326),(1666,14093884496541143916583),(1667,1878056575655624724),(1668,619027450555899340452879679642),(1669,1842018981268070406),(1670,32039855016569794759639046),(1671,14093884496544566591535),(1672,67102135280663800927461526),(1673,5132024103121443089840328007811207),(1674,945897415875457571913424764975),(1675,9408956502255955804353),(1676,32038895686787773938122796),(1677,11363577191111229612061),(1678,136351724003460),(1679,1121523866068066517),(1680,139103321096257),(1682,12282306612),(1683,16644177929),(1684,1080990367291875392),(1685,9408884439714383716527),(1686,1400689311288639550),(1687,136902083084342),(1688,16644276289),(1689,16644833309),(1690,16644178017),(1691,4685981958110806810641),(1692,1400667318572466196),(1693,14228693124),(1694,16644571292),(1695,9408961000907847622825),(1696,9187564042126802657476),(1697,8560320698774942154884),(1698,767599902602416249109203009558),(1699,262470492295739762522475110406),(1700,1873531533537984534),(1701,138553498501185),(1702,153940821983252),(1703,5071218964876397398796687138766994),(1704,1842008535035191302),(1705,16644177985),(1706,123708883837075),(1707,105565197238327),(1708,102769025226775806978719749),(1709,38387564029689350561570836),(1710,1121519463859748928),(1711,51510140682738183651674896389533696022),(1712,421971072473048146018559333621012361478166),(1713,139102516478049),(1714,1301598570319036460),(1715,8892402627796626907303),(1716,11275567201),(1717,139103255044264),(1718,1031444175731146949),(1719,136903425425472),(1720,136349911261205),(1721,1144051209583534206),(1722,139654688415870),(1723,999919526551462030),(1724,9408965510005369086171),(1725,1139533865322922080),(1726,131956831748201),(1727,1540287703248429078),(1728,9187519006128649609381),(1729,8781582528674029494438),(1730,72544109497576526230200526),(1731,16980287656),(1732,123158188589212),(1733,876598),(1734,1148554809748234455),(1735,9076811516241478590662),(1736,229256563884092),(1737,116557896908809),(1738,13134568226422474448981),(1739,8892393607403165769904),(1740,139102583947432),(1741,9335034403677772824780),(1742,1148557009174118615),(1743,1035947775090065607),(1744,14093884491595690663998),(1745,51177813418727112107920468847133605894),(1746,21104029996757999467943174895263260718),(1747,1148557008301646014),(1748,70126147164344535259332741),(1750,114860570999345521818648598),(1751,1139528367697477686),(1752,1121524415823773780),(1753,572019281996030039),(1754,1121523316177797284),(1755,136903426236500),(1756,37783470270965980770877486),(1757,1616849447609221125),(1758,1108013067185733795),(1759,574474002033400409435856822470),(1760,1144051205892194368),(1761,139654687866944),(1762,1139543212379906212),(1763,1148557009174143191),(1764,129757943210147),(1765,186922681139219),(1766,126457864577158),(1767,262470492295739754825155780630),(1768,1711436585461653587),(1769,1121476580557750326),(1770,1076479072627450006),(1771,1148555360644817089),(1772,1540282755446333462),(1773,77078282387485326575411415),(1774,6936754980772325261457),(1775,32038895664264827462058000),(1776,117111814070405),(1777,21104030014093391368996621587340279863),(1778,14021056788619625930829),(1779,8449613206687674122437),(1781,75263934283223921951834164),(1783,9076816015442857910427),(1784,1013432523785158708),(1785,76775976834818505972375604),(1786,1076484020899610831),(1787,77078097884002595636527261),(1788,1013427026226847796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xddc1b0839b087d 0x1dc651289dc887f 0x248c55541c98392 0x3312498c5610e52) (w 0xc9c27049438bb6 0x27761eb85b50832 0x1f3a48bc9171941 0x126c6ce4a098916)) (q (w 0x14240464a478aee 0x15be2b78624811b 0xec623d83b10949 0x189625a850d18a9) (w 0x2c720e4c1c90959 0xa8c5814aab8bb6 0x2f12555c5db1556 0x1dc440e4b6b8672))) (q (q (w 0x12cc04282fe978b 0x2daa43fc1df10fe 0x19403c4b6b81ae 0x33162fe8bb298ab) (w 0x348e47e890d15e5 0x294a6cec1d30b11 0xc82529c4b50a1a 0x3032013c0270702)) (q (w 0xb246514c0d8142 0x29540714ca383d6 0x37a604e87a09b57 0x17341938c9715f5) (w 0x36606c841d0836 0x191a2e6c5b510dd 0x74c126424b8496 0x191e2f08161154a)))) (q (q (q (w 0x3425a8c3f0ea9 0x8bc6a14afb87d6 0x171400384b504f6 0x13d2117c3eb07ce) (w 0x1784117824715f6 0x34c4e3422f896a 0x1d5427a824d074a 0x8bc2e78275001a)) (q (w 0x34e2f084b50422 0x92c05882311869 0x1784117827901a6 0x2c461a40d3896a) (w 0x52426581ad0466 0x84425a81610326 0x3672117c0d30026 0x8c431484cb0a92))) (q (q (w 0x191c12685cf0326 0x4c10880850112 0x13d43aa83a501a6 0x2162f084b5045e) (w 0x52426581ad0465 0x64c06786468113 0x4c06980850112 0x2b0a042c211096a)) (q (w 0xd84119819307da 0x132c4e38c350a92 0x1322069c0050296 0x191c2c485451a76) (w 0x1d5427a8045066e 0x12d410885e102ca 0x1b84018870a845f 0x1f8a117c085045e))))) (q (q (q (q (w 0x8c609581311b8a 0x1d52125c5bd10bd 0x5845528581138e 0x52c61a82330552) (w 0x84425a822f000a 0x156c14e8192845f 0x30d418d80890466 0x52c06984cd0996)) (q (w 0x2a94096816505fe 0x12d42f084f509e6 0x3422069c0850422 0x15fc16b80910552) (w 0x30b411785dd0bee 0x2460698211096a 0x12d40a48c350111 0x10f41f6412d8422))) (q (q (w 0x11412682750b9e 0x12d42f081650eaa 0x1b72117c0850422 0x64c042822f0eae) (w 0x10f4005422f825a 0x156c13785730b9e 0x132c61a831b0466 0x64c117814b099a)) (q (w 0x34c10884b50bc2 0x1d52048c12d0122 0x5842c08647180e 0x34c10884b50122) (w 0x24412887e68123 0x35b45a580108123 0x93413a85cf07ca 0x84427889c7008a)))) (q (q (q (w 0x12d45878b7d0326 0x15cc2f080911882 0x133453a82fc81a7 0x52c60d86dc845f) (w 0x34c27c8165045e 0x24462084b5010a 0x52c11740d38bc2 0x13d4279816505fe)) (q (w 0x2446208085096a 0xc0438442758bc2 0xcde117814b0603 0x52404483fb0999) (w 0x9dc31482d70b9e 0x1d540228647049a 0x84425a833702ca 0x17840488c41010a))) (q (q (w 0x22613a80d304ea 0x21411781451955 0x241274091896a 0x32ca048c0850122) (w 0x156a069c5e10672 0x132c005829d0ae6 0xa457b831b0466 0x1332117c4b505fa)) (q (w 0x64c4c3822f1956 0x13cc6de8161025a 0x8442f084f91836 0x2240698091010a) (w 0x18542ad422f896a 0x64c2e781610aea 0x8cc005898707d2 0x13342658c350636)))))) (q (q (q (q (q (w 0x178409682ff0296 0x34c04880850422 0x2241178335096a 0x4ac2778ba6810b) (w 0x34c04880850012 0x1f8a042c4b50112 0xfa44dd40898262 0x1434285880a8123)) (q (w 0x1622042c08501a7 0x42096c60306c2 0x33ea098c57d0596 0x18a4126421185be) (w 0x306c405422f8b9e 0x93e18081651516 0x9d64bb80a713c5 0x155414ecd6d0991))) (q (q (w 0x13ac2bf8193085e 0x934316821704aa 0x12d42f082cd0986 0x50c6578192849b) (w 0x17842868ce51a56 0x10bc6b682650597 0xce4022824d010a 0x1e4a126c1650022)) (q (w 0xb363fd880d12ee 0xacc1f68211045d 0x1784126842b0a16 0xce40448165096a) (w 0x846180824f008a 0x35b46da8bc71701 0x844218842d04ae 0xc041278339010a)))) (q (q (q (w 0x23bc4bb87ae8423 0x22b2126c89d1052 0x992127c89d0062 0x1ff2132c08517ba) (w 0x84413242d7997a 0x84412a880a8423 0x9966b682ca8423 0x85c26581431529)) (q (w 0x1784165822f06fe 0xfb40ae850d096a 0xce4022821104ca 0xc0400881650112) (w 0xa745d48db482bb 0x84628584b51ada 0x8be1c383811701 0x99613b818f0c05))) (q (q (w 0x1de41768d0f1b49 0x1be44da86c106de 0x22a165c5ed0e02 0x248c5f68ca10b26) (w 0x2abc3b687610d5a 0x336217fc5ed104a 0x371218dc44908aa 0xcde2a28cc30fca)) (q (w 0xce611e8d03047d 0x18dc43583dd100d 0x13c02886710cea 0xbb40cc860a8703) (w 0x7044a743e58516 0x1f5c1fa41c191ee 0x112422a875287cf 0x32453d824087f7))))) (q (q (q (q (w 0x3bc08544c387b2 0x13c63ed808889d7 0x316a267c4cf0111 0x115c6bd450d88ae) (w 0x17762498cfc8b27 0x324202cc1a300b1 0x142456941a3891a 0x18561f487c68bc3)) (q (w 0x1fa1fbc49b07ed 0x14842a1407f93fa 0x18a619a8dbe8a87 0x317a316c5df1699) (w 0xe7421f46378936 0x9d61488274887f 0xd0217bc2f70ec9 0xbd416e43418a06))) (q (q (w 0xbd639f833e85bb 0x20aa323c50717b1 0x17f46bc4671814a 0x1cfe24981ee8e13) (w 0x3b43aac00b0601 0x11f42b7475781e2 0x1d9665b874106ae 0x224a3e3c5ef0c19)) (q (w 0x26f23ebc8a50062 0xa4449447db8bda 0x176c24588688fc7 0x209628a8ba28fcb) (w 0x136c26c860f1739 0x183e1bb892e89b7 0x212441782e71075 0x150c2cb42e7908e)))) (q (q (q (w 0x21a436f8bac8a87 0x10a424585d10f22 0x2f4a36fcd8d0a26 0x1b7c2e289151bea) (w 0x3634130851b0a26 0x10a4245821f046a 0xfdc25646df85ca 0x11743c8ccc907ef)) (q (w 0x24a62458429089a 0x10a422a84490f21 0x1b7c52147918916 0x12cc242846e8dbf) (w 0x18c24bbc4290baa 0x3634124862f1bb6 0x11ba4ddc48b0baa 0x25023c8c9290f22))) (q (q (w 0x21824a0c61b0baa 0x1e442fe89410dbe 0x24a44bb89bb108e 0xddc25646df8916) (w 0x10a424586df0f23 0x24a652680e28dbf 0x2a324a0c0531576 0x218249dc3d91276)) (q (w 0xd24071497784be 0x198412e86711276 0x227c1ec8a8d0e02 0xaf459989448693) (w 0x1ab43bb89169377 0x245e15e87330e5e 0x278e05f8327125a 0xe043ef885b119d))))))) (q (q (q (q (q (q (w 0xd3c29a83b3009e 0x27ec6ca8b21147a 0x1cac398894711fa 0x31a242dc4b1125a) (w 0x32843448d95086e 0x1ca449187230aca 0x2dcc40386eb0de2 0x10de15e84b10ac2)) (q (w 0x328420f8c7d0ef5 0xaf42dc85b107ae 0x216c193832b086e 0x221c47086330ce2) (w 0x10de25c85050ac2 0x227c25989e303bd 0x14142b085d5086e 0x116408987b0886f))) (q (q (w 0x203412f88610acb 0x8f44ee86ec90b7 0x158415e8207122e 0x1bac16e83f48ddb) (w 0xf5c19389310d2e 0x304062841d0836 0x141421b86ed017e 0x19c415e85d5040e)) (q (w 0xe1403e42dd9056 0x2b742c48cc9008e 0x106c61385c9066a 0x18b402b8485083a) (w 0x18cc1fc43858fd6 0x9f407f802919ca 0x240c080805b0266 0x255c4a387b1037e)))) (q (q (q (w 0x2fc11e86a50226 0x144c3168057070a 0x227c33882dd11aa 0x81c3f5858d10b6) (w 0x20ac24684290baa 0x1b7c47982bd04ba 0x95c423825f10c2 0x146c5d14029901a)) (q (w 0xa408c878a85bb 0x97c43082dd11d6 0x19c469c4029901a 0x21845f7885b113e) (w 0x32412e882b04be 0x95c4238029115e 0xa146714385901a 0x240c15b82bb0b76))) (q (q (w 0x1aac34f8c5d15ae 0x124c1a48c9d0a0e 0xfbc1ec86710186 0x81c12f886111c2) (w 0x22bc064825d1056 0x203412b88470052 0xa161c288f30ba2 0xa141c2c565113d)) (q (w 0xa16406825f10c2 0x203412f838510c1 0x2fbc39f88f2870b 0xd2464e88d50d56) (w 0xe141f786710186 0x22bc064828511d6 0x218441588470052 0x203412f825d04ae))))) (q (q (q (q (w 0x274a014c7eb11c2 0x271c5da42858afe 0xe1601488ee8693 0x2d141ac80051211) (w 0x2caa20ec4b5176a 0x2ae221bc5fd01e2 0x126431745658ae2 0xe146a546338bfa)) (q (w 0xe1640688ef12ee 0xfcc1ed83dd1a19 0x2d243e9467187f2 0x6bc1c385288dbf) (w 0x1bb623c81c0870f 0x2bd23c5c53d1235 0x17b465047b18652 0x2f43f5c82d0abe))) (q (q (w 0x1dcc2068327199e 0x28944098a0b0df2 0x216e4c583f09057 0x8042d58aef0fd5) (w 0x4743bf881d07a2 0x282c4da87790232 0x1fae4088a251026 0x207460a885b1031)) (q (w 0x2f4416855f0f56 0x1fac2068327199e 0x251c2e98a251026 0x2044064814f1056) (w 0x1fae23c89188f57 0x3202415c4d30ebd 0x324a42dc90b120e 0x248c1208d0f18c2)))) (q (q (q (w 0x207a443c5ed1216 0x1d7c283815f1516 0xb2c206815f864e 0x116440c808b07b2) (w 0x32440a88231232 0x207450587f11022 0x204c08987950ee2 0xb2c206475f944a)) (q (w 0xb2e06483d91232 0xd1c1ab8ca701c5 0x206404582cb1bca 0x246423f847d08b2) (w 0x204406488151046 0x1dc440e8a0b0fe2 0x204c17581130f2a 0x1bac32c8761144a))) (q (q (w 0x30d40b88bb08597 0x17c56d81430b1e 0x12d469f8ad903e6 0x141c282881f1042) (w 0x124c0e48deb09fe 0x18143dd85d108b2 0x332470c4031416 0x241c443881907b2)) (q (w 0x238441682cb08b2 0x208c13e82810516 0x282c3f888110192 0x4643bf8771103a) (w 0x289440981130f2a 0xcbc1b78d468517 0x90426186a51a72 0x208425a858f029e)))))) (q (q (q (q (q (w 0x22c20188150a0a 0xa2c17f881f0bda 0x11fc3f888230192 0x204c505891908fa) (w 0x267a165c811144a 0x1d7c0af859510b6 0x204406485ed0596 0x208c3f8808b0516)) (q (w 0x6b45bf415f9416 0x2b6440f88210286 0x238415685070a0a 0x57c41685d10926) (w 0x208c3dd808b09fe 0x207450587f10c0a 0x1e5408c877f0ee2 0x57e51288130226))) (q (q (w 0x1e540af84591031 0x204c3b8881d0226 0x37ca0afc9a9144a 0xa2e512881316aa) (w 0x14146f542ad8a32 0x28946fc88128597 0x207c280808b1032 0x20840af82cb055a)) (q (w 0xa2c0af42ad9046 0x2912145c2ad0a26 0x2b643198cd50286 0x20b469f8493171e) (w 0x204440f82bd096a 0xa2c6f582570a0e 0x1eec15685d30a26 0x57c15a8a251026)))) (q (q (q (w 0x11c40e4415f8fe2 0x2d54408882d1232 0x204c505842b04ae 0x57c413851b144a) (w 0x135c3bd8ca08517 0x136c12084c30d5a 0xab615e80c907b2 0x1d941978d0b1939)) (q (w 0x1aac356836f0ef6 0x1eaa165c5ed0d4a 0xb2c120814f1516 0x209c28d8815064e) (w 0x11fc15e80c907b2 0x17b415688211232 0x208c04588111416 0x1d8a165ca251026))) (q (q (w 0x8f43b28ca1041a 0x1ab41b7877907ca 0x1be44da86bd0ec2 0x103442d84c30e02) (w 0xaf423f82ad0596 0x57c40a85ed1232 0x206404583d91416 0x289440988230516)) (q (w 0x1cfa156c8110192 0x20b40af88270f76 0x21ac6ac42cb855a 0xf9434186870c7a) (w 0x1b54107820d046e 0x251c0aa815309aa 0x2f24274420f921a 0x90411f82b50b6e))))) (q (q (q (q (w 0x16cc2f58d44846f 0xb2c4108237041e 0x1b0435686610e5e 0x2e7438086f90dfa) (w 0x22c1ec8a0b102a 0x204c411828b1032 0x174440880c9144a 0x359a045c2ad105a)) (q (w 0x2f6c2b88ccf0952 0xc9c415882103de 0x57c413851b0f76 0x95c156882d0116) (w 0x7246f8808b8fe2 0x22e045881b0852 0x2f120afc86b0d0d 0x21fc593408b8116))) (q (q (w 0xe2c1b541c987c6 0x8de5c78a60841f 0x1ce41ab85411685 0xab601381b08517) (w 0x6ce0d981b709cd 0xb2e252836d0c11 0x18a15dc2bb0c81 0x1441a94063835e)) (q (w 0xbfe0628ad4835f 0x331209dc3810275 0x6646ef436b86c2 0x20a20ccc5970b3e) (w 0xe9c420408b8116 0x29e0538bde86db 0x2df212cc2590115 0x18ba1c0c4b50a12)))) (q (q (q (w 0x19521c5c5d90bfa 0x13562fa820d0582 0x136e16c84a10215 0x13aa273c3b10ce1) (w 0x7de0f581f71256 0x20341de85330b35 0x22a2274c8091002 0x12541b5459589be)) (q (w 0x2cc057830086d7 0x8fc65a8ae28b37 0x32462e828f05b6 0x1ab41ec82071742) (w 0x247c37586f50c9e 0x152409242db814a 0x496178892b059e 0x1ce63fd855d0ff9))) (q (q (w 0x1ff43f982db0ff5 0x6d40e1473f8ffe 0xb0c0dd856d02a6 0x54c52881c2836b) (w 0x6ee16181bb0ada 0x31ea0e1c6ad1111 0xa94592420b8416 0x1d8e05288948ebf)) (q (w 0x1fca3b8c25f13b5 0x47441c477f84ba 0x132c18b855a8f2b 0xc5e28584b51b6a) (w 0x32f441b47ab829a 0x2423ddcbdd084e 0x331c0c787f1843a 0x145a28a6d04ee)))))))) (q (q (q (q (q (q (q (w 0x36bc25a861d000e 0x16240c28c169023 0x12d440883590aa2 0x331c22987d29023) (w 0x2f344cb884d1692 0x1efe3df85d3171e 0x96c3df83371021 0x105c25185d304be)) (q (w 0x2f743dd850b096a 0x10a46d747bb93b6 0x2f743dd88390856 0x11e02385aa8f77) (w 0x305a3dfc02b11e9 0x156c19084cb0296 0x58c4e38359133a 0x2e5c27a84f3030a))) (q (q (w 0xa24325414b896a 0x97c0458cdd105e 0x20d43dd884704ba 0x1fcc5ee88390856) (w 0x1eee517882e82c7 0xfe20b1c77102c5 0x16b42c447d39356 0x614190835906ea)) (q (w 0x13240d28c170056 0x58e0b187f28057 0x2e02408c27f1201 0x12d44d0831d0706) (w 0x25c00f48138a16 0x156c60b401f844a 0x23ac517889a902b 0x206e1cf83d29033)))) (q (q (q (w 0x21412b81a91871 0x47412b87f48353 0xd2240ec16304aa 0x6ac0a68359000a) (w 0x174c5c08db5133a 0x1ffa0a6c50b096a 0x20745ee81ab8852 0x207e2d98b668693)) (q (w 0x1dac26582250a62 0x1bd44b981330c9e 0x2941ec83f507ce 0x9142e748218512) (w 0x1c0c483ed0c06 0xd641b08321102a 0x2142158c83029a 0x142c27a816509e6))) (q (q (w 0x2f743ff84b50ba6 0x208e01488be82cb 0x1ee2413c3a51905 0x1c09683ed048a) (w 0xd8440a89090312 0x13e45da816106b2 0x21428584b50ba6 0xdfc40a412d8856)) (q (w 0x4b413b8185182e 0x21428584b5029a 0x4b65ee81650ffe 0x14484835d02b9) (w 0xacc5c78827001a 0x536215850b096a 0x24220aec4870715 0x20843fd41618016))))) (q (q (q (q (w 0x1324182808b0fea 0x22431789d30aaa 0x5740b084930856 0x10ac0a684f9048e) (w 0x4b45c78d2b0ffe 0x2f7428584b50ba6 0x207412a88230692 0xd243fe8163010a)) (q (w 0x6a2096c34905ae 0x12d42a28bdb07fa 0x10ac3ff414d8a16 0x58649f8b6682bb) (w 0x13ac00583a70bc1 0x180413d4165889a 0x129c0b282af08de 0x10a416a8085096a))) (q (q (w 0x152409581930ffe 0x2e046da8c011a82 0x2c3c12a80850ba6 0x5740a684b50a16) (w 0x132c3df8a828257 0x180421e87b882cb 0x26cc13780fe8353 0x37bc0d483ed08de)) (q (w 0x31e41908217000e 0x5942a485470326 0x174c21480271882 0x12d42858b0f010a) (w 0x57409587ff029a 0x20740b1812d17b6 0x20ba042c16304ae 0x1dc441c40ff84be)))) (q (q (q (w 0x141c390412b84ae 0x5361ec812d8a66 0x28452086cb102d 0x5762838051061e) (w 0x20dc28380c301fd 0x4ac2158429106a 0x210c042883b107e 0xf5c20c40ff84ae)) (q (w 0x2844096832708e2 0x28641fa412b8e3e 0x2cd43a5416399ba 0x3fc289833a82cb) (w 0x6a61bd881a81ff 0x85e2be83350c6d 0x2bca122c0ff0fe5 0x1bc44b987230ed6))) (q (q (w 0x16c40b08224848f 0x201a0b0c2890b72 0x14cc283830b048e 0x1dac40f8224848f) (w 0xa2437a89730c9e 0x2940b0824684df 0x1fea0b0c5330512 0x20040b0827b88b2)) (q (w 0x21407f82451336 0xb56128808a855f 0x1fd2157c245055e 0x1e4c12a82d78226) (w 0xabe15780ff048a 0xabc01480ff16ed 0x1e7c01887a0855f 0x3fc16b82ae861f)))))) (q (q (q (q (q (w 0x1aca157c24504a6 0xabc40442d79a16 0x1ec465442af81fe 0x95407f89f88693) (w 0x24344d34245848a 0x1ffa1bdc53311fa 0x3fe07f82af048a 0x91641c82570ffd)) (q (w 0x2fdc2b885c318e5 0x30c25d83e6855f 0x58c130828904de 0x20ec41f808b19ba) (w 0x1dfc4178a1907b2 0x20d441b80851396 0x143c60a8daf0052 0x2e8c12285d301fe))) (q (q (w 0x9be12280ff0a1e 0x16cc54d8c03101d 0x1dcc3278165044a 0x20cc37a86bf0cb6) (w 0x20143fb88010d2a 0xa414480a50ffa 0x2146db8d990fea 0x94404585d3182a)) (q (w 0x95407f850f048a 0x143c1228ba304ae 0x276a042c26f01fe 0x299207fc0851396) (w 0x3fa0b2c0bd02de 0x9544fc426f84ae 0x216042826f01fe 0x3fe2b983350179)))) (q (q (q (w 0xb6a128c2511461 0xc41c2826f945e 0x240c1448dc085b7 0x3240528c9d0d3e) (w 0x9740458031070a 0xe2e40788b1010a 0x344a1d3c0070fe1 0x9dc2c48b4506b2)) (q (w 0x10a419d4277896a 0xe2e40785130716 0x203c4798a2f1b81 0x203c1c58d7287cf) (w 0xff612e808a8717 0x77a0d6c1ad0a51 0x28da21ec335093a 0x11be29988fd121a))) (q (q (w 0x3232243c25b0115 0x174c4078513182a 0x35d4431838b1142 0x129e32787e28717) (w 0x157c25dcbab0c69 0x12942cb82b508e2 0x1a94387874518ba 0xd22294c0850ba6)) (q (w 0x3a404184431252 0x11dc62b83570cd2 0xc242d88ab7022a 0x2d0c4de86110442) (w 0x24343ee846f16ca 0x14cc283815d0a52 0x32411a8831077a 0x33d2041c085040e))))) (q (q (q (q (w 0x15c43c7820114ca 0x974045808310ba 0x46c3c088590a26 0x8862318a2c81d3) (w 0x11be1c58451171e 0x105c553855f135d 0x2e2a294c0850ba6 0x3a442a45559bb2)) (q (w 0x296465e886108de 0x128c201842d0716 0x3a42898b5481d3 0x1aac37b40e98716) (w 0x12ea237c2070192 0x12ee2e9857d0942 0x2e822dcc06b158d 0x47407445e18512))) (q (q (w 0x18060dc875881d3 0x18b2074c25f01d1 0xef44874637893e 0x1ace29984790bda) (w 0x2fc31386a717d9 0xaf420c841f08e2 0x2441388b92883f 0x86c3dc46f7892a)) (q (w 0x3074338421b8bf6 0x20c44a38be305f6 0x12ac02342fb846a 0x12d404282350ba6) (w 0x2f02023cbdd0a16 0xc2c691471f8afa 0x2f0c3d247218a66 0x16d4096474b9126)))) (q (q (q (w 0x1bfe3b386ff097e 0x4c6098835d0421 0x174c5c7858104ed 0x8462858085046a) (w 0x14cc69184bd06f5 0x69c0d24277921a 0xdee2768db4834b 0x8d42e98cff0565)) (q (w 0x2fd44bc44bd810a 0x1fea276cb63092a 0xb8408547598616 0x28ec6ee477180d2) (w 0x2b407687710776 0x43e076810e815b 0x302c2c481d500f1 0x1ec6250862a8eff))) (q (q (w 0x21423dfc9f90ffd 0x1fd23eec7a10226 0x116412e87f1989a 0x1d560088754902b) (w 0x362440ac25b1029 0x206e045825d04b6 0x131c11980fb1501 0x174c0ca85c50b8e)) (q (w 0x2f7427b87550676 0x114423180b517b6 0x171c263823281f7 0x1284263c62b122a) (w 0x2242e980fb1476 0x13dc3aa857d0676 0x118c05a8bdb17ba 0x1acc42a40fb88a2))))))) (q (q (q (q (q (q (w 0x1ffc08e885d10c2 0x3ec1c5843d0ffa 0x2f6c5ee84f70eaa 0x206c232845108c6) (w 0x22c12e881504b6 0x22c12e87be81f7 0x36640a6880c89ef 0x355422687548f7f)) (q (w 0x543aa481588ba 0x14cc37f87da8eab 0x1134613892e8dff 0x1e4c3be848d0c5a) (w 0x13dc04481130232 0x13de045825d0fea 0x202427b87bf0ff9 0x3ec28587fb1002))) (q (q (w 0x242207dc08b04ba 0x13de25a814b19b6 0x1efe40485071001 0x22c12d80fb0675) (w 0x5645ce40fb97b6 0x1dd435686fb0482 0x32415e8ca10ef6 0x70c3bd4159810a)) (q (w 0x56615e8ca102b2 0x1ff404280c91936 0x3240ac41c38bda 0x70c3ee87f5010a) (w 0x17b412e855f0ae6 0x3ec2168bf70716 0x208c023808b096a 0x11e07d842d066e)))) (q (q (q (w 0x56628584b506f5 0x1ee414282650839 0xfb40ac8149045a 0x3462084f706ba) (w 0x142c25a825d19fe 0x70e2e98085046a 0x8b422586131a9d 0x116c1908db51702)) (q (w 0x33fc00680050386 0x174c25a8085046a 0x21420e1c25d0a16 0x52a116c84f0062) (w 0x174c12e81c31b32 0x142c0458085046a 0x11e02380fb085a 0x22c023842913c1))) (q (q (w 0x6ac07d404781f6 0x3ea0a5c08b04ba 0x33620d5c14b085a 0x117422689df0ae6) (w 0x70e287860507a2 0x1a545ce80cd05ad 0x251c5ae890711ce 0x8d4418865b0cb2)) (q (w 0x30443df426587b2 0xe2c120825d029e 0x233c3b28a5b09fe 0x16cc2db878b0a7e) (w 0x19d433d812d0672 0x134c0518d0b10d6 0xc2c1ec80c90116 0x1ab41978329064e))))) (q (q (q (q (w 0x1c8c37589230dea 0x281c4b9876b0de2 0xa1604282351062 0x202429985a1048d) (w 0x30c3c9877d0386 0xa140718347068a 0xf6450386f10e92 0x32413281190226)) (q (w 0x66c09d40c3810a 0x141c26287210d42 0xc2c47e82351062 0x1be44a386950146) (w 0x28e1ec80c9081a 0x4ee045825d1011 0x9743c981c30ef9 0x46406180a30276))) (q (q (w 0x28e04281130116 0x28c29085271235 0x22c5388a3907b2 0x208c0188a708147) (w 0x2002051c08b0146 0x11c0d580a307fa 0xabc1c540478296 0x28e04282b5057a)) (q (w 0x11e045804713cd 0x30e429842910a1 0x4ee2be849b1329 0x22c023842b13c1) (w 0x11e045825b01f6 0x3ee18585070dfd 0x52e23985ef121d 0xff424389f9008d)))) (q (q (q (w 0x6ae2b38c66808f 0x1de43048de30c45 0x17b411a88310ed6 0x1bac491897315fe) (w 0x91e5a487548387 0x187212ec0070439 0x32f44e74265874e 0xb5e65e89e9050b)) (q (w 0x30c089845f061d 0x228c2158d9904be 0x2812194ccbd05ae 0x4744514345814a) (w 0x12d40938b8086bb 0x30140b341278a16 0xe942c08a8b02da 0x11c10f8085046a))) (q (q (w 0xe9e1338a5886f7 0xfb622984670ea9 0x107612f811d074d 0x11c10f8d570109) (w 0x187412e87b8898b 0x104460b85510c26 0x174c2c48bb5030a 0x11c10f8085046a)) (q (w 0x142c25a8329084e 0x250c4cb86de84bb 0x1074262825d0bee 0xca4213842907da) (w 0xcda12ecb890462 0x1e8a19bc329084e 0x104c0898301021e 0x2ed40ea8da9082a)))))) (q (q (q (q (q (w 0x64c6078c0b1b3a 0x189454a8a1f10a6 0x12d42e9825f14a6 0xcdc12e82310a16) (w 0x1d52087c3290852 0xdf45c0425d84ca 0x174c087825d0aa2 0x11c10f8085046a)) (q (w 0x142c25a8329084e 0x1bdc3aa410f866e 0x305c5cb85510b12 0x87c04282350ba6) (w 0x62428584b5008e 0xfb44f5425d831e 0x1bdc2c48b8910a6 0x63c25a84290ba6))) (q (q (w 0xcdc087825d04be 0xfac10d418f8652 0x5645c0814705fa 0x18940c787550aa2) (w 0x8c4194810f04ba 0x30841fa410f866e 0x224442980a51372 0x63c0e28076831f)) (q (w 0x36d41828027004a 0xf5c1f58301028e 0x2e3c1c58085046a 0xeac1cf8a8b029e) (w 0x13cc108862504be 0x12d42e9842914da 0x87c21383370a16 0x1de194810f008e)))) (q (q (q (w 0x9e43dc82710215 0xeac0c985fb00ee 0x13cc2a981d10752 0xd6453681271516) (w 0x12d42858231021e 0xca421384290ba6 0x109c4fa889080ef 0x109c3fd83290852)) (q (w 0x474448410f8652 0x33645848a12831f 0x4543c9845308ce 0x97c3ff825f0652) (w 0x1e1a0e2c3290852 0x313a0e8cb090232 0x27ac22981d108ce 0x71408a81d190a6))) (q (q (w 0x28a2108c3290852 0x114c2338a2d1612 0x47410883290f32 0x714194842903a2) (w 0xf7468386a4838b 0x19e4433863d0672 0x254a0e8c2351062 0x196c56a42118b9a)) (q (w 0x1a0c419886703a2 0x20c416082c31772 0x4dc0528207046a 0x247417183528437) (w 0x1f7a118c0c5009e 0x1dec4038da1165e 0x1a94356894711fa 0xd4c3668b9e84bb))))) (q (q (q (q (w 0x8f44d880df179e 0x86c118825d10ee 0xef408a82351062 0x81c05285070422) (w 0x141c10dc2110272 0x216442a89c510ba 0x8c608e80a5040e 0x86a12ec1390421)) (q (w 0x201440488010eb2 0x8c417280a5040e 0x86e118825f0f7e 0x109c03b810f038a) (w 0x21402386050652 0xee436c423189a6 0xe345cf88670be6 0x1d244c48bed1a1e))) (q (q (w 0x1bc435689230d9e 0x20c450286f50dd6 0xc2c1088139046a 0xaf410380a50a0e) (w 0x1aac32f80e284cb 0x219c0e88bed009e 0x29410382351062 0x251c1ed880683a3)) (q (w 0xee41d987730db2 0x15a41328a870c4e 0x20c413f82eb0d06 0x84409b82bd046a) (w 0xc2c2838207014a 0x9c60628bce84cb 0x76c4c48bed10ee 0x99441984450d4a)))) (q (q (q (w 0x4e442982bd03a2 0x141c3ff821104be 0x22cc45b88bb0616 0x43c05281c50462) (w 0x81c11a883109a6 0xca42148085008e 0x9c44d8410f80ee 0x25cc40383dd047a)) (q (w 0x20cc48186a50d3e 0x8d4418827f056e 0x1e8a0e2c0a5040e 0x9f41438b4919de) (w 0x1a7c4b983f883a3 0x214c0e8890303b7 0x22cc18587ff04be 0x4ec03b8429010a))) (q (q (w 0x174c194810f0716 0x47403bc047014a 0x4ec48883a683a3 0x174c194810f0716) (w 0x224203bc07703a2 0x109c03b84291406 0x144c13040778652 0x87c04282350676)) (q (w 0x280a087c077008e 0x97c3c941d188ca 0x1d52118c11514b2 0x8c2132c44f08c2) (w 0x44c42741d183a2 0x1dc6d8833a84e3 0x43c12f8b9484f3 0x2f720e8c1d104f2))))))))) (q (q (q (q (q (q (q (q (w 0x16c4617427980ee 0x18b44a9869708e2 0x81c00c813909f6 0x11c269821a84ff) (w 0x1dc5ed8605010a 0xe2c13c81d107de 0x13b44cb82468437 0x2d542fb813b021e)) (q (w 0x2242e982d70436 0x36aa09dc07717b6 0x106c05f821b94ce 0xcd42448baf07ae) (w 0x2943aa8247951e 0xa143ff860f0896 0x1dc5ed804704be 0x1de087813b03a2))) (q (q (w 0x2fb2087ca2f111d 0x2a9a09dc5ed1866 0x240c34b890b193e 0x1ff20e8c2070196) (w 0x302213cc7fb0196 0x10a4242860f175e 0xa16448888f0f06 0x3ac0c0826b19f1)) (q (w 0x199c33b805901ee 0xc34433863b0ca6 0xfe42d883db12fe 0x30406282850c9a) (w 0x134c08880e3017e 0x27411a88310ba6 0x197c34b890b0522 0x1f8c34f89730cd6)))) (q (q (q (w 0x81c03b81151046 0x247202cc085008e 0x7406f823f0c02 0x134c32683f907ba) (w 0x242c04e82351062 0x1f8c34f89730d2e 0x760428047040e 0x743fd825f04e1)) (q (w 0x1dc08a882300b2 0x11546b68b2c803b 0x363c5158b6d0892 0x2a3c5ed80890ba6) (w 0x1ff202cc48d07c6 0x2292075cb550a26 0x1644558adf17ba 0x81c3f1864f0eda))) (q (q (w 0x2f6c0238291010a 0x3ac1c540f7803a 0x3ae00e805901ee 0x1db414885330c21) (w 0x1dc41187e30c9e 0x3de0428047040e 0x3dc45988130c6d 0x1f5403b8bdb1176)) (q (w 0x18b424b829c84e3 0x12d428588130a62 0x163407b88b30c16 0x1f54327876d0522) (w 0x9c41c5843d0bda 0x81c03b88230fc6 0x22ea07bc047010a 0x3ac45180f717b6))))) (q (q (q (q (w 0x3ae03b8823003a 0x3ac21584271145 0x378200ec115003a 0x1dc51f40eb887a) (w 0x9c603b8a5c81ef 0x3de406825f01ed 0x28a20d2c1a505e5 0x1c01281a7071e)) (q (w 0x338448481270ab6 0x1e28584b500ee 0xc040c980d11435 0x1c0ac81470286) (w 0x15fc3e183ef0c4a 0x12d45c78d851712 0x28bc05584a30a16 0x1dfa003c61b008e))) (q (q (w 0x24241bd822f1b0a 0x17b450781470286 0x46c00387810716 0xfbc25180770fea) (w 0x2e2425a850b014a 0x1e0238a2f0b1a 0xec421a83071825 0x253c31183f307f2)) (q (w 0x1a7c49189730e26 0x283c09982270d2e 0x21745fb838b0bda 0x157c4e4828f000e) (w 0x20c425a850b1712 0x2940428207046a 0x1e0238a2f10b2 0x182423a82c314e5)))) (q (q (q (w 0x17b41d8894f0c46 0x105c5fb855f0716 0x49e04282351062 0x1b6460988671239) (w 0x18242dd853d07b6 0x8d441885ed0762 0x1dac4a3870f0d5a 0x4dc10384fb12e6)) (q (w 0x281437a864f037e 0x2ac3c74159814a 0x49c25781590716 0x1c3c375892310b2) (w 0x4dc4b9876b128e 0x193c4818283037e 0x2945178a050dea 0x69e2898047010a))) (q (q (w 0x69c42e8dd10259 0x1fd450289730ed6 0x28bc3cc800710aa 0x1e1388047014a) (w 0x2c9c0578b6b0dc5 0x4b621380eb07c6 0x189437180870441 0x12d4285862904c2)) (q (w 0x109c1f180eb025a 0x8d442787990f86 0x1c023821f010a 0x21e285855c800f) (w 0x1a096c0eb0c6d 0x1e4a003c01d023a 0x2c9c5b58301015e 0x1e4a057c3e3084e)))))) (q (q (q (q (q (w 0x97c5ed80af01d6 0x2022057c087084e 0x20043fd812b17b6 0x97c05782710ba6) (w 0x34343678816834f 0x129433884750de2 0x2002110c3bd0762 0x8be3fd880901f6)) (q (w 0x1c3c3b584af024d 0x251c4b981591246 0x29450288050dd6 0x2144e48283051e) (w 0x8bc3fd8801008e 0x9c41c5825f0bce 0x13a2093c1a7015e 0x18c43df81d90abe))) (q (q (w 0xb4c24f82af05e6 0x2e8413e825f00ee 0x1bd4378864f0e92 0x21402380a5140a) (w 0x2bc6128a21024e 0x2a640d289d2824f 0x87c2bf8dd705a6 0x69628584b5008e)) (q (w 0x11c10f802b0995 0x1db2015c50b096a 0x283c304813310e2 0xe2c01585ed0a62) (w 0x142c25a8085040e 0xae02380a51712 0x2e2412f81a50f25 0xaa0d2c089024e)))) (q (q (q (w 0x2bc13881a504be 0x6960578c25024e 0x2fdc12f802b0ff5 0x12d40578271034a) (w 0x1e00e8007024e 0xae5d783d70435 0x1134307824719b1 0x1e4c2148047014a)) (q (w 0x2f72057c25f0ffe 0x97c3ff41278852 0x69e22c8c24834b 0x10a40d380590f3d) (w 0x162057c0af034a 0x2f6c3d641a78852 0x1e940d3879f02c2 0x69e21480470f32))) (q (q (w 0x217210dc42917b5 0x8be42a884f01f6 0x9fc06281c50d19 0x2fb443b8a510a7e) (w 0x242c491876d0616 0x1a5c3278119118e 0x294481844518a2 0xa2404485ed09a6)) (q (w 0x37454941c5857a 0x226c6288ae10eda 0x8bc14482bd038a 0x1dc41180850436) (w 0x71621480af008e 0xe2c10b8bdb1029 0x2bc0d38429038a 0x10a402c80771046))))) (q (q (q (q (w 0x25744a68ba080b3 0x7245938471012a 0x21421383e301d6 0x3ae2f680470512) (w 0x3ac0d3c9c91121 0x214c14487d50716 0x3ae03b8823008e 0x26c4209814f1821)) (q (w 0x2fdc2e180a3177e 0x144c45d86a517b6 0x2143ff81611066 0x208c02382891166) (w 0x109c09640a380ee 0x214c07580a31122 0x2bc02c87d50f46 0x16404381a680b3))) (q (q (w 0x11c05788530512 0x16409380771046 0x273c003c01d000e 0x1dc51788ae80b3) (w 0x164428888f008e 0x743d08459000e 0x24fc5d0401d800e 0x27cc45140598c16)) (q (w 0x1e003801d010f 0xa2400ec25f10b1 0x142c68f40a3808e 0x2a841d28130815f) (w 0x62410e81851516 0x87c03b80050f56 0x142c67f800d008e 0x174c25a80070806)))) (q (q (q (w 0x1e62075c085046a 0x4b612f812788b2 0x1f8a098c2890de5 0x1ea20d3c09d1492) (w 0x74404e889708b2 0x1c2e980a300b2 0x149c2908047010a 0x22dc08e801c8147)) (q (w 0x201425a850b0146 0x1c34252401d918a 0x28e1de8cf308f2 0x36140218ca300f5) (w 0x1df4075803900ca 0x2e3c3c987fb0fea 0x28c1c580e9097a 0x174c25a850b1712))) (q (q (w 0x128c2c680890806 0x214023826f022a 0x288c08d811d000e 0x16444c64039823a) (w 0xa245a08bef0276 0x240a021c5ed0192 0x29464e869f0262 0x22cc2898c151126)) (q (w 0x21406485d31002 0x28e01c8007008e 0x213c0528c9d08dd 0x1c06485d3182a) (w 0x338a075c047010a 0x16ec14782830586 0xf6464e81d118d6 0x32410384d3014a))))))) (q (q (q (q (q (q (w 0xa4409341318bda 0x1a920e4c047038b 0x5b411f84cb134a 0x2a9c5f2416d829e) (w 0x43418b84710266 0x114020818503a6 0x2a2c55084f50b1e 0x4c442781c902da)) (q (w 0x1fd4075861b0bda 0x1dc10385d310a6 0x11c04280c90806 0x10628584b5000e) (w 0x97c3fd80af0ffd 0x21402385d30262 0x11628584b5000e 0x10ac484845d0599))) (q (q (w 0x12f45ee87ff000a 0x81c022838b04be 0x100c03b8085008e 0x11628584b5000e) (w 0x174c60a88150f3d 0x1d52057cb8f0a16 0x4c622880eb88c6 0x2e3c05788910f46)) (q (w 0x44c02181d10716 0x142c02280410512 0x7401c80a3096a 0x163402380850ba6) (w 0x15f4075401d800e 0x1e8c1c584510566 0x21402381130086 0xe66ae80070b1a)))) (q (q (q (w 0x10600386b301d1 0xe444881611ab9 0x205201cc01d008e 0xe2c15980458afa) (w 0x213c08980430f3e 0x1c042825f029a 0xe400e80470b1a 0x16404e812c8147)) (q (w 0x10c2f6801d0a66 0x1c2158b550716 0x10c0e28085008e 0x10ac12f8b550716) (w 0x11c02080390146 0xe600e8007010a 0x174c0a68c150ff5 0x28e01c801d000e))) (q (q (w 0xef429480830d31 0xe440280a30ffe 0x14cc0038403008e 0xe2a01cc01d0a0e) (w 0x1c02386b30106 0x1c92041c805003a 0x1fec25f80a5193a 0x20c3ff8c150eb2)) (q (w 0x21400380c90ba6 0x742838533008e 0x1f6a041c039095e 0x14cc25f87230ed2) (w 0xa4402c40a38a0e 0x10043cc8095015f 0x10c051830508b2 0x97c5aa838b0bda))))) (q (q (q (q (w 0x1c02380850856 0x12bc2e4801d0a66 0x18aa051c0830072 0x1e7c1c58493008a) (w 0x174c42781130086 0x16340038047010a 0x20c051825f0b86 0x141c01c84af0a5e)) (q (w 0x11c003801d0a66 0x28e12f8082808b 0x1e743b6887b0975 0x11c042846319be) (w 0x1e8c1c58451000e 0x28c42981130086 0x10429780451122 0x21401c84af0106))) (q (q (w 0x141c2998047000e 0x9ec3c94039803a 0x47408981610ffe 0xe4289801d008e) (w 0xb4c38f88148083 0x144c02087f50b1a 0x17ac5ea40438072 0x1e4c04e829100b2)) (q (w 0x11c04285d30086 0x1043fa801d0a66 0x2ba021c0390a26 0x1bfc3fd4045813a) (w 0x1143c984590eb2 0x11c021838b0bda 0x742838533010a 0x1082021c0390a26)))) (q (q (q (w 0x16413e82f303b2 0x20e29983bd0a0e 0x17ac2d88c290f69 0x20c04280070192) (w 0xe2c169846f136a 0x201402187ff0d66 0x2140238007003a 0xe428980410fea)) (q (w 0x8fc53c8ae28107 0x193c486827718ba 0xd2436986cb0d5a 0x1acc041809701c2) (w 0x1ffc1de815d0296 0x144c40280410086 0x81c11a88310072 0x1c02380850192))) (q (q (w 0x7600e85070a66 0x2034074897b12ed 0x7407b88228073 0xe4411401d80ee) (w 0x1c0648077008e 0x144c4044039810a 0x2022020c01d0a1e 0xce2021c85d04be)) (q (w 0x14402782f7136e 0xe2465c40838192 0x1d940a780a38abe 0xcbc3bc89ef187a) (w 0xbdc31e89b5005e 0x20c426983970d06 0xb040648403046a 0x1d84165875d0586)))))) (q (q (q (q (q (w 0x33cc38684790bda 0x182a057c0a1012e 0x38a075c28f033e 0x32426980af0106) (w 0x19dc341865908f2 0x1d8434b80eb0c86 0xb0c10385ed19e6 0x2164041c75d0582)) (q (w 0x201404140af8fd6 0x11c02080af04be 0xe400e8007010a 0x1be44b983428107) (w 0x1b5c36a85bb0cc2 0x305444b80a507b2 0x149446c88b70a1e 0x21406482070ba6))) (q (q (w 0x2be0038047003a 0x1944e38d811b69 0x1ec2b98027070e 0xf442d585ad00fa) (w 0x1dc3fd8d930402 0x174c60a80070806 0xa3c64940f78096 0x8fc48182c10586)) (q (w 0x3274355869f18ba 0x134c071804f01ee 0x11c04280c9040e 0x17b404180af000e) (w 0xf4466640f78072 0x2d043c1813b03b2 0x2946b782890232 0x214064804701ee)))) (q (q (q (w 0x305400380390716 0x11fc17d40f78ba6 0xf6440388f9019a 0x241c5f78d6f014a) (w 0x196c32c89471216 0x11c2698c1501ee 0x20c05780850192 0x174c01c838b0bda)) (q (w 0x24344df40af800e 0x3361448bef0d4a 0x11c05781a510a6 0xe41c58083010a) (w 0x3ac0e74083800e 0x4644ab890d0e82 0x1a9423f81b718b2 0x2d045f789190276))) (q (q (w 0x202412f885d0512 0x11c10384d30106 0x17b400e80850192 0x104003838b0072) (w 0x186c07488088107 0x2be00e80070106 0x2bc2b282d304c1 0x11c10f823501d2)) (q (w 0x1c041861b010a 0x5942ee40af8082 0x103c1938571015e 0xad462e86ab136a) (w 0x2efc2388047055e 0x2140648bf70b86 0x3a60418041000e 0xe741ea8387159d))))) (q (q (q (q (w 0x16ac53285a50952 0x3a4130816712da 0x103c1938c11039a 0x11c462e86ab136a) (w 0x170c1578bbf056a 0x8dc5fb8bdb0ae2 0x1dc023821f046a 0x13c404280c90806)) (q (w 0x10400384d30106 0xa2412f885c80ef 0x3274404869f1206 0x22ec60a889b014a) (w 0x174c02080af00ee 0x7404280070192 0x18c2003c0470072 0x10a42e8862f135a))) (q (q (w 0x1404591401d8916 0x35c37140398962 0x4dc554404181a2 0xaea023c1dd0a6e) (w 0x17545484077856e 0xfc2e38c8a8107 0x200c3288007017e 0x29416a403f800e)) (q (w 0xe643fe403f807e 0xefa042c471091a 0x3252057c77d14aa 0x139a074c77b0e66) (w 0x251c39487130152 0x165c3a287430e9a 0x20246be8561077a 0x1ffa07bc803100a)))) (q (q (q (w 0x2c2c00e8793022a 0x17543db849f05a6 0xe242318cd8803b 0x82c1ef864506ae) (w 0x31b42f585fd0daa 0x31743f182b50f26 0x1fdc12d808b040e 0x1c4018333100a)) (q (w 0x23f43678b591642 0x1be437e86ad0c9e 0x2e34207855f0e02 0x1ff46c3832d101a) (w 0x200425884ff003a 0x11c400388030a2a 0x129c3c9412d991e 0x281437a849f1616))) (q (q (w 0x52e05282070f6e 0x15246a083750b59 0x17fc58e8cd9167a 0x2f2c16986330b86) (w 0x17443db8dd7093e 0x96c045814b1002 0x52e20187390ba2 0x2aac5a4849519b1)) (q (w 0x17443db8a470546 0x20340a58c8e829b 0x19045cc414b829a 0x54c3ac830d0d3e) (w 0xa3c531893b193a 0xf641c280a50506 0x20143fd8d9904f2 0x1ff419680c9040e)))))))) (q (q (q (q (q (w 0x103c2388b0a829b 0x24d454c415d8f6e 0x8fc15a814f164a 0x80c064820718ba) (w 0x1ab408d877d090e 0x17443db815d0e02 0x3240038803065a 0x1ffc6b487ff0ffa)) (q (w 0x69c0948a5482bb 0x10ac0968457101a 0x200c103814d182a 0x1ff406485d1000e) (w 0x532094c48702ba 0x1e4c12d808b08b2 0x1c401815d0252 0x740a54129991e))) (q (q (w 0x17d4341401d8252 0x1ab43948751036a 0x1bd437586f110ce 0x25bc40381370272) (w 0x1fdc25885030eb2 0x1fec0528207100a 0x1b3c10788068253 0x196432e89470e52)) (q (w 0x4b628184b10cb6 0xd4c19583b70fbd 0x251c502414b869e 0x4a4062814b0d96) (w 0x4e4402812d01c6 0x1d64258820710de 0x4a628187fb014a 0x294096c94707f1)))) (q (q (q (w 0x1df408b87928297 0x1edc59e8203052e 0x5761038980822f 0x95412d87f30116) (w 0x7440785ed02cb 0x35ac40641678f26 0x2c94586892a82db 0x84452a81330406)) (q (w 0x22c1038129014a 0x1edc12a825b1396 0x200c281801d101e 0xa943fd8759000e) (w 0x1ffc0b681150f26 0x7540854129901a 0x162c21d844103a6 0x16941bb839f19b2))) (q (q (w 0x14542a281ed0b5a 0x1edc40681291002 0x284a094c01d000e 0x9f4092816d964a) (w 0x96c04580a50c96 0x1ffc00e80070f6e 0x7a0cfc5150252 0x3ac592815504fa)) (q (w 0x22c3be820713de 0x193c486825b0236 0x22a438086f9024a 0x67c39c8479065a) (w 0x200428a82550fe6 0x1c40187b70fee 0x1ffc00e880f0bda 0x157c45c401f8252))))) (q (q (q (q (w 0x1c40186ef0e72 0x1a405741258c0a 0x53c37e81d70d9e 0x32446588a90abe) (w 0x2be281832d1172 0x35c0688de10db9 0x1a40858105093a 0x1ff41f1808f1426)) (q (w 0x2a6409285e5015e 0x1edc08b82ef0542 0x12dc40185030c0a 0xfbc003801f0972) (w 0x1fcc12d808b040e 0x7440787ff04aa 0x2b42047c12902ce 0x17541f180d1043a))) (q (q (w 0xad4164875d0ffa 0x5b440787f30c0a 0x1c00f84b9096e 0x743ff825504b6) (w 0x3192057c08f0252 0x12cc24b87c10c06 0x1ff42ea83e3084e 0xbcc15a82c90eba)) (q (w 0x1fcc04780af142e 0x203c302825504b6 0x12dc09487ff003a 0x23e003801f0972) (w 0x96c4e581590115 0x12c404787fb04aa 0x20143ff8129003e 0x7440780071006)))) (q (w 0x7e5568cd8803b 0xebc1e88a5506a5 0xc2c0a586cb125e 0x10a441288010a06) (w 0x1c40183ef029a 0x22c12a87f3003a 0x8f84b6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11438305440071300866067),(1,6287762404088583343477207077011460),(3,2040039),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(14,1121528813400367272),(15,72846082648518057526919336),(17,936845489248256133),(19,14228693133),(20,138555177050236),(21,4564077015906145392289799079116820),(24,16979255381),(25,5963285946135329002508511487385605),(26,140204712845495),(28,37783101291044111588532277),(31,77078208492391849991528533),(32,968379483135443008),(33,136905304703040),(34,4612235516959246426141),(35,34156213151735781605679149),(36,609136323133350497794323972231),(38,12101573076290661130247),(44,37783433354932895636430868),(49,130302598029444),(54,837764099563708551),(58,8412652158497456267406),(59,14352044306644888641580),(63,38388006967746290789048373),(64,1270064574820999191),(65,9187491979034535583942),(66,8302039228253702332519),(67,136904231796822),(68,1966243),(69,1474612),(70,1085494519158989007),(71,1121528811319787605),(72,9335160511064878801074),(73,118209647976595),(77,14647097636781151133702),(79,1144014372185055295),(81,70126220897272134661693519),(83,11363757346091440709661),(84,13208364209916567019527),(85,1004420927289540672),(86,77077212170041940461641873),(93,116560313417877),(94,1071984270166769830),(97,9187455935386055524416),(101,3210116313280722427957),(102,4686035992508765757493),(105,15638257893),(108,59487942833848150993293425239011426407),(116,130568674500338612504674366),(117,114859316620756203868667949),(123,4868347808074042559925033244221460),(124,16644014145),(125,572025879736918101),(126,7674696811760307019918),(127,8892375605649576943782),(128,68007870329103000978653317),(135,7896161295393939267637),(145,32040223829836485148057604),(147,1013427027032145948),(149,609131789255329249003517517909),(150,229253879201812),(152,131955691208861),(157,38388006954214600514904086),(158,1315106069726666756),(166,7896161319034580033589),(171,32038674285319895036256262),(172,2576175536713844392406683654479925),(174,563017027322028061),(175,262468980437398880948345544710),(176,4612194980716322758709),(177,102767107202295185338417206),(178,9187347835802805551133),(180,1531279404348096589),(181,1035927981531652230),(191,9408947495606255190178),(193,307041168638452088749129302044),(197,72846562326915467196104877),(199,123159530078273),(201,102266259734690),(202,1148555360443424943),(204,61146779990770191806619569453269368848),(209,123709488275639),(211,4611924736697375571976),(212,1080995317242536077),(213,2576175538829833561149505236582446),(214,1135037413527748797),(215,1477237857751433221),(217,13208337187766832341039),(218,8620910540316525224013882622099503),(221,1052364497245899770231578312751),(223,1387155418165714980),(224,1720444885033271343),(225,844313494799597097621960376375),(227,8301971695703124467847),(237,169880251301908),(239,1121518367436087494),(242,1085481871150817416),(245,869296994543485073),(247,9408924972110560174242),(251,67102504229050576106823822),(253,77077913146324988097437841),(260,1387141674538803220),(261,15385134050510213914643),(266,1116998822943662096),(267,1148544913069760719),(268,117110270566547),(270,837769598330101906),(272,479138676411289202032531414872952448024582),(273,37783101291044111051563044),(276,4612068857384620294164),(277,1387177408263913501),(278,1139528367697559616),(280,16711385185),(284,1022571721747150195295640870967),(289,136354543165597),(290,136904230830134),(293,16644833472),(294,9298276022417515315250),(295,139104865665236),(296,9187343340452401094741),(297,1581239),(300,12953395252),(302,257522056684557133011377881093),(306,139104328786126),(307,1139523968308584512),(310,126941712344346214680379418),(313,13245334264205454065726),(314,68725181423645),(315,15385147569556574478396),(325,67798335410198960808309684846675378220),(334,71335183677961896652873934),(335,1139514621251829917),(340,1139514621721690274),(342,71334445664062866655125668),(348,1720444884026400827),(355,14462814842529937571886),(357,114860939934234693262360653),(360,1720444882952806462),(362,16711606324),(364,140200551743650),(365,436896998315450421),(366,1121528813467656361),(371,5152356030023180206816579912515638),(372,8892393620598513016977),(378,77077507516135193789915270),(379,14648255077280829849604),(380,8376949636931804880066890956980228),(382,887298196832829572),(383,153935319040007),(384,131951194325124),(385,124804368744580),(391,1139528367697264668),(394,11953940565911115702276),(397,123709354000552),(399,125358554316997),(400,116561924366468),(401,125358017388676),(402,125358554259588),(409,468430991934283783),(414,126457663250566),(415,126458200121478),(416,14056914439506230026321),(418,186923755413557),(427,15053020595190753755202),(429,923326993851793540),(430,123159664312385),(431,932334193106534532),(433,77078319244940828349309135),(434,986377388634980484),(435,119860593524899),(437,9408947495057036632279),(438,15436669071),(439,15385147574503235821645),(440,7822306793146197016708),(441,15680218895398507937804),(448,1085494519158710445),(450,2064508),(451,138554371768461),(457,16644579382),(458,1860056472676393039),(459,1842030525603495980),(460,572019281996005463),(464,932341889620869256),(465,631423777459952433327488295118),(472,193522570109007),(474,123314603042287727034376258),(477,9408654724793481052317),(496,188022797295635),(498,114859759342613973703311405),(499,9372081033448203657269),(502,139104328728733),(507,9408852909568317645007),(509,136354543083726),(510,16711491636),(514,108202919607636519708975187),(517,1540300897656692758),(525,999917878962077846),(527,40878142403238244656329596767354413109),(539,631423777828923345248166854813),(540,15237560095721782919194),(543,9298280532616561696975),(545,218257487446025),(547,210562987049040),(564,76171514195257416134353105),(566,138553499181212),(567,8681183309035657821827841908973588),(579,16711688244),(583,12581062299975925776413),(584,132506252411087),(601,1121518367436087446),(603,15436906723),(608,1121514519011033236),(609,3210116313280856645670),(611,42374132427736578579893967428821360788),(615,139103590449315),(618,15385156547615750807578),(621,9408771817283609903246),(626,257522661221262924919569956886),(629,999903583431532686),(631,127558718431395),(637,11363649242107861958661),(638,1031448570488528965),(646,139103322095700),(661,1148553159608279203),(662,1080995317645164735),(671,14020088513049668362285),(672,13429734148748914294828),(673,500916249433740747871159991840370332123180),(677,9335137996364336988305),(679,1823994134176776196),(682,6936846556150277352340245331492868),(683,1135039063399366860),(684,131957302001805),(685,1135039063399170220),(686,136904768676053),(695,945896811412547764048678862926),(698,74357830281905344559308966),(700,5172611206156221633643797888123037),(701,8892393620597372477615),(706,1144046262788341934),(707,463918596079656982),(709,1144045712428351662),(713,139102516789344),(714,846789374361613980964590379047),(717,1080981019094589574),(718,15680241429891399680048),(732,7637744775168464658568),(734,16644833345),(752,11363757335096324431892),(764,76473265962750964663812252),(775,123709555400909),(778,9076811514592278274183),(790,8523395679932774629508),(792,140203706269886),(793,140204243116222),(796,138555176222784),(797,1769950938648330244),(798,1787965337157812228),(799,1044962114592628775),(801,1769972931565568044),(802,1842008532686258180),(803,555404300916011507175164883964768922746946),(804,1878069768117198868),(805,562996686692458516),(807,3547445),(810,126035017979635242799349786),(811,77076990962235442539315332),(815,3514649),(816,3547417),(817,3186971),(818,3219739),(820,3350811),(823,3318049),(824,12544263398417475207174),(825,3252517),(828,3252519),(830,3350823),(831,2271892347914856037619194541916176),(832,574474002143846637213561036820),(833,1783483730447679532),(834,14794766178158820032578),(835,1819512527466643500),(836,14093884491596093440062),(837,14942340130748496445506),(840,314473646274736963220564008998),(842,1531279404482338836),(844,1144031964371361887),(845,1049453073729200270),(849,3210012724991399206932),(851,3137847),(854,3547447),(855,1932106369327538188),(856,126045163959114853190877234),(861,285879952189649323800356369704677015495351146732011564),(864,3547457),(865,4612194980716322758673),(866,3252549),(871,3481929),(872,12138453053641413378118),(876,14610298737421724516418),(877,3318111),(880,954843394345042004),(881,864771401797632064),(882,1134987379439861884),(883,1139542110049312935),(886,14093884498192760496175),(893,3449175),(897,1143994578694602878),(900,1148550411634614491),(901,963850593599782998),(905,3514721),(906,819735405523927094),(908,1035908187637710950),(909,1008886589873487968),(910,314473646274736963223181254703),(911,1148544913673674942),(913,3481957),(915,8486515705882840047815),(916,3383655),(918,3449191),(919,3481959),(925,2271904730338006202848682145497134),(926,115465033918153988346748983),(927,554661822953438980568051613749),(932,3481969),(933,762639980793634386975482355762),(936,1860053722890649650),(937,136354073264332),(938,131956026753228),(939,8855365009064546492550),(940,116559507660869),(941,1139516821281816738),(942,4686035998007800348727),(943,9335137974922853458065),(945,1035944469373296661),(951,3137877),(952,1148539962515472529),(965,4612235513112969232461),(968,123709958062285),(970,123157516656694),(984,1148555360443678927),(986,1148555360644874433),(989,7084369448161830682677),(990,13208440776058035019846),(994,9408924972659376775344),(995,208915598630972),(996,11437661439067005837365),(997,500916249433740747871160036878566971506754),(999,77078356133924276226678990),(1001,180875367579668),(1003,1139536064413335652),(1004,1540298698364862486),(1005,1711437685778686053),(1007,32039670540121858879045636),(1008,15237433991081509568534),(1009,1387177408264028189),(1010,9408852906269715611783),(1012,188022327394323),(1014,188023401275411),(1016,12886278300),(1020,186923755413533),(1032,1387155418836852789),(1034,131956496515229),(1036,9298239993615932203061),(1041,138555176222816),(1042,1121528813736173783),(1048,1491011),(1069,15237402456538739040278),(1076,9076798002144061571207),(1077,1824004582758588422),(1079,257522057164172478927826354196),(1081,67102135271651103778979985),(1083,170428463505427),(1084,609136020754362200886062203014),(1086,140204712845502),(1087,75263823593770421912248452),(1088,463918596079673364),(1090,136349240836228),(1093,11363757346092111814709),(1094,999917327528108167),(1100,4685936918815998222391),(1108,12618144956902162350135),(1133,1585336895406874711),(1135,1012738319093439253098075930628),(1137,14093884496543895789647),(1147,1720444885033271358),(1149,14021056788619290386500),(1151,279807698323500494243930701892),(1153,1387155418501275701),(1154,9408812373322977894598),(1155,3383639),(1157,3383607),(1158,3416445),(1160,140204712845505),(1161,14093884496544566927422),(1162,140203706269907),(1163,13245334262553636167702),(1164,4686035996358532931639),(1166,1396149973036736534),(1167,186922815889428),(1168,9408839395470833500310),(1169,3383679),(1170,3137917),(1171,37783433377478385121165392),(1173,106115691282594),(1175,123709555400912),(1176,124826276857169123924820030),(1177,77077507489113046001041542),(1179,3137879),(1180,3137889),(1182,9408924972110560198818),(1184,4169432572404477100049),(1186,272378244514514778272236494870),(1187,3416405),(1188,3579091735399373602836),(1189,128105990357056),(1191,1720444885033402462),(1192,3449173),(1194,115465033918161135642271766),(1195,3416373),(1196,1720444885033402430),(1197,140204713017532),(1199,14093884498192558989367),(1200,869296994543542434),(1201,136905774579798),(1202,14130714927699797540944),(1203,262470492037476332793191841836),(1204,2793781),(1205,2924885),(1206,9408924972108614082722),(1208,1148553160883421371),(1209,3514709),(1210,71335183677954199131553924),(1214,3121495),(1216,563017027187785757),(1217,3121509),(1218,169882936098876),(1219,9076816018191838306482),(1220,11437553318590417354790),(1223,12545173125540996358164),(1224,1657456611449176161),(1225,3449161),(1226,1148557009711120606),(1228,136354408882380),(1230,76171182117838041390874820),(1233,1387141674270367780),(1240,1396149973036736550),(1242,3514711),(1244,11437553318590417379366),(1245,2576138397908276694651119149178902),(1246,1711436586065731685),(1247,208915733127228),(1248,1148555360443678935),(1249,136904768684247),(1250,1026926273861558336),(1252,68725181481013),(1254,136901411995702),(1255,136903560536150),(1256,106114683756605),(1258,972895731307806868),(1259,131954281152609),(1260,186922815889461),(1262,7261711771709979369254528056352851),(1266,116561118240852),(1269,123155772080193),(1270,28412966863738020437475350),(1271,3468379737511575330854),(1272,136901345738806),(1273,136903559749718),(1275,1396214294936739878),(1276,12886278241),(1279,103374594950228148538884118),(1280,139650862661729),(1281,136903425531988),(1282,186923755413524),(1284,77078356133924276428005582),(1286,277331515939669825596911108140),(1290,14021056788617746677780),(1294,186926976639044),(1297,136904499298368),(1299,208923115102330),(1303,68725181521973),(1304,864790095776948309),(1305,1612349146651205719),(1306,4612235516961259929620),(1309,851279847053607069),(1315,1148557009375387855),(1317,139104865755342),(1319,71333560125763489279221905),(1323,105563586043968),(1324,12886179937),(1325,14905446628856175190060),(1327,999903581418209427),(1328,9408924972111030304974),(1330,1085498367650930864),(1332,72544035543912610829885504),(1333,136903559659584),(1335,7896026205001935413382),(1339,7674638263315883761806),(1342,124825649627337670324174870),(1343,12101573076290661130248),(1346,14093884496544566927454),(1348,93098061459272188503171076),(1350,1540287703248683030),(1355,4686035991410395021341),(1356,869298643609600157),(1358,1148555360443572414),(1359,9335065857397042421813),(1360,628947897750361596845895303334),(1361,140200686092464),(1366,1085491219751690447),(1368,1121531562716569815),(1369,1139543212245672124),(1370,1080981565830127687),(1373,1477242807164370961),(1374,38388006967749042185568304),(1375,2576170584952838601561957374214188),(1376,13208364209916567396390),(1378,8892344050210917417096),(1379,6494033123002691993736),(1380,139104060145787),(1381,8781650092566125265041),(1382,1720444882952609847),(1394,208915598377019),(1395,136353871487108),(1396,1720444884831576111),(1397,208915598417979),(1398,3837386685926659776550),(1399,9408924972660920287408),(1400,13134644792563942072388),(1403,108312969494662),(1404,1477237858892283921),(1406,972895727079120967),(1407,1720444884026351671),(1408,9408979023553701355727),(1409,1148557009375166637),(1410,7674638254519656521870),(1411,1085481321462112396),(1412,1085494518219399313),(1414,626470504595802700874704461969),(1416,4612172464368661602389),(1417,208919893893245),(1418,9408947493957323702462),(1419,1842020080779714564),(1420,139104865599645),(1421,9150557956290641444996),(1423,140203706269889),(1425,309519165813126866773551358005),(1428,107598567378292548068548676),(1432,77078097870501145153880262),(1435,122408425186410819356295234),(1436,1004420928095387712),(1437,1080987069898653895),(1439,70126220933327874010955926),(1440,38385793119740276307787798),(1441,208915598770267),(1443,3579091735399239286804),(1447,9187514498681872752846),(1448,1148557009375387823),(1449,792713258406576263),(1450,140204444549336),(1451,186922681647133),(1453,572019281995890755),(1455,11437445232199360462895),(1456,421967749342159459622661963987299036446724),(1460,131407076188294),(1463,193521630584926),(1464,38388006967749042185756752),(1465,4685968444562810036279),(1466,139104864698433),(1468,1612350795918622799),(1469,1607853794032132156),(1473,9076770979996407218326),(1474,1950105371922587701),(1475,1540287703718486038),(1477,6936846556150277352341345514569732),(1478,272378244514564324466885181462),(1480,1008926177527193756),(1485,140200484135007),(1486,1540278906820018231),(1487,13577312602188096593959),(1488,1387141674270367764),(1490,9335137996365948010660),(1497,77078245480486929828659406),(1499,140203907596463),(1501,463918596079673397),(1502,1013423728363954326),(1508,140202833592431),(1509,140203907473601),(1511,30830043577577798159613956),(1512,307041168638461097597651427356),(1515,1711436586065338413),(1520,1130525566757953671),(1523,1139534412997206070),(1524,140201759989950),(1525,11437553318590417354774),(1527,11437553330685716389941),(1528,140202833805520),(1529,1135039063399170237),(1532,2576128491667288936085707345477676),(1533,7674768869354344947848),(1534,8892253978219175354504),(1535,9076798003793396162710),(1542,1769950940997263366),(1545,2576128490155799620174094440783916),(1546,1121531562716569813),(1547,71335183677961894102401192),(1548,59243416400319521383055493),(1551,1860038328989499447),(1553,1878069767647412269),(1557,13208440776058035019863),(1560,4686022490505305563183),(1562,8560320698774942154901),(1563,14094316844858177626215),(1564,9335174030110769184956),(1565,972894631593811989),(1569,1747451633954234372),(1570,136355548766289),(1571,1148557009912471759),(1572,1013423728363749521),(1573,13577312605488242499632),(1574,11275567169),(1576,2576175538828136249009048058765332),(1577,116558701961237),(1578,936845489248239751),(1582,1396163717401862197),(1584,14093884498193834369086),(1585,186930197864468),(1587,309519165997544756919495245870),(1590,1148555360645005502),(1591,279808000370424893023302664236),(1592,74357424408491479600349390),(1594,1860038328989442086),(1595,14093884498193834369118),(1599,11806479219254303899693),(1602,1085497268072390820),(1603,115457101795693092269465647),(1604,13577312605488242360365),(1606,139653010145345),(1607,136902151045174),(1609,32040297616812779986280454),(1612,13208422760010325221414),(1614,1932092074602184724),(1616,14093884496544365289527),(1618,75868803088981791333515432),(1622,16644571233),(1624,1711436585125814331),(1629,1148550411634647238),(1630,16980435031),(1631,100066027642934),(1632,1139516821348941981),(1637,1035947774888738918),(1640,463926292795531286),(1641,188571949088836),(1643,116561924366471),(1644,119860593524904),(1647,1711436585125814325),(1651,1008905279020638229),(1652,13134550211474074664996),(1653,139103321096220),(1654,63477573957288180182837350397078986774),(1656,792729751416569992),(1658,1148540514217754688),(1659,9408915964910768808070),(1664,15680241429891131383856),(1666,14093884496541143916583),(1669,1842018981268070406),(1670,32039855016569794759639046),(1672,67102135280663800927461526),(1674,945897415875457571913424764975),(1675,9408956502255955804353),(1676,32038895686787773938122796),(1677,11363577191111229612061),(1678,136351724003460),(1680,139103321096257),(1682,12282306612),(1683,16644177929),(1684,1080990367291875392),(1686,1400689311288639550),(1687,136902083084342),(1688,16644276289),(1689,16644833309),(1690,16644178017),(1691,4685981958110806810641),(1694,16644571292),(1700,1873531533537984534),(1702,153940821983252),(1704,1842008535035191302),(1705,16644177985),(1706,123708883837075),(1709,38387564029689350561570836),(1711,51510140682738183651674896389533696022),(1712,421971072473048146018559333621012361478166),(1713,139102516478049),(1714,1301598570319036460),(1716,11275567201),(1717,139103255044264),(1719,136903425425472),(1720,136349911261205),(1723,999919526551462030),(1726,131956831748201),(1727,1540287703248429078),(1729,8781582528674029494438),(1733,876598),(1734,1148554809748234455),(1735,9076811516241478590662),(1736,229256563884092),(1738,13134568226422474448981),(1739,8892393607403165769904),(1740,139102583947432),(1741,9335034403677772824780),(1743,1035947775090065607),(1745,51177813418727112107920468847133605894),(1746,21104029996757999467943174895263260718),(1747,1148557008301646014),(1750,114860570999345521818648598),(1753,572019281996030039),(1756,37783470270965980770877486),(1757,1616849447609221125),(1761,139654687866944),(1763,1148557009174143191),(1764,129757943210147),(1765,186922681139219),(1766,126457864577158),(1767,262470492295739754825155780630),(1769,1121476580557750326),(1770,1076479072627450006),(1771,1148555360644817089),(1776,117111814070405),(1779,8449613206687674122437),(1780,963856087936049173),(1787,77078097884002595636527261)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112422a849119b1 0x7404787fb0856 0x1e4c088877c803b 0x12b422c831b078e) (w 0x124c042880e811f 0x22c0a6842b011e 0x100c12a825b0fe6 0x7440480071006)) (q (w 0x1c39381de810b 0x2fc015408f8852 0x20c20d841919b2 0x22c2ea8429014a) (w 0x18546e6402b84b6 0x23c3fd802b1b3e 0x10a4497848d0c1e 0x1c04287fd0baa))) (q (q (w 0x2162238c768057 0xa4c19880a50ce1 0x78408a81810366 0x1d243068c4b0236) (w 0x1ddc4a3890d0e5a 0x17b42b087730eea 0x11ec2828b710a76 0x323a047c3bd010a)) (q (w 0x1ad40478c611826 0x11ec23a8b370d26 0x2dc429d8539010a 0xef43fe84270ff6) (w 0x20143fb8db30a0a 0x1ffc003880305ca 0x23e00e88090056 0x9a435a81150529)))) (q (q (q (w 0x2ba468040af8c46 0x4541fc81830de2 0x294057868b060e 0x323a057c62304d2) (w 0x1fdc05781a101ee 0x238c28282e5100a 0xac3ff8a8508ea 0x202400388030ac2)) (q (w 0x1d3a057c0a5003a 0x95462587f3170a 0x1ffc15282f303b2 0x7440485050056) (w 0x2bc6b480071006 0x1ffc31182b5101a 0x1c40185610056 0x121c057c01d1012))) (q (q (w 0x1ff421387fb011e 0x200c01587ff1b66 0x41600e8809000e 0x66c5cf81150305) (w 0x1d24113822509c6 0x1bac378864f0e52 0x22c05283f30dea 0x16bc2d885f504b6)) (q (w 0xb9440281050b66 0xef4282808f0ac2 0x36cc3fe84270ff6 0x1c401802b0ffe) (w 0x882082c01d1012 0x21dc05480a501be 0x1fcc04582b51b9e 0xa9412a825b05e6))))) (q (q (q (q (w 0xec423a81150f26 0x1c4c62581d9094a 0x1de4356872d0e92 0x4143bd87750eee) (w 0xef43fe84270ff6 0x15844028db30a0a 0xac3ff80071006 0x23c406801d1012)) (q (w 0x37e0158d6a811f 0x2e742078b9b0809 0xb4c12a87f30192 0x23c40786fb0e5a) (w 0x35f421387fd065a 0x1c401801d0ff6 0x12942388b1e820b 0x23c40785970abe))) (q (q (w 0xac3ff8d7d077a 0x1c44003801d1012 0xa7208bc1050e8e 0x31b42f384a10b86) (w 0x174416986330c62 0x2004298808f101e 0x37c40681170a66 0x49600e88090ff6)) (q (w 0x305c06484af1719 0x9542f382a10fe6 0x23c4078aa304b6 0x1ff408a8793065a) (w 0x20042988803084e 0x312c0ec81170a66 0x37c40681250abe 0x4143a3802b0ffe)))) (q (q (q (w 0x202400387fb1afa 0xa846524129803a 0x2a8c3da825b0bce 0x312c0ec812908e2) (w 0x14cc40081250abe 0x4143a381170a62 0x37c40681150f26 0x202400387fb1afa)) (q (w 0x203c01587ff003a 0x1cfc0454105811e 0xac172825504b6 0xc4406840307de) (w 0x24444064117820a 0x23c488880e824b 0x2a22094c1170ffa 0x59e2a7814b8cea))) (q (q (w 0x5b66eb85ff03d5 0x9f408d82f30efa 0x4a440689c905a6 0x45c3fe825b0116) (w 0x1edc047880f020a 0x2a8a047c02b0ffe 0xed42ce410582da 0x28d430483db0ed2)) (q (w 0x251c1ed83f2822f 0x31dc0428773076a 0x78408b8539166e 0xe5c34386430d1e) (w 0x203c2b085ed1862 0x1fdc11a873f020a 0x200c17287b7100a 0x2943be83ef000e)))))) (q (q (q (q (q (w 0x2724141828f04fa 0xac3ff801d1012 0x1ffc08d8487191e 0x7dc58241058056) (w 0x12840358be90216 0xb4c228846319b2 0x45408d87930efa 0x1fec01587ff0f6e)) (q (w 0x3f41794117820a 0x11c41de808481fb 0x1df403580fd03ee 0x202400388030f6e) (w 0x203c01587ff003a 0x11442318cd9022e 0x1ffa07ec1050ff6 0x1e4a094c02b0236))) (q (q (w 0x203c2f680fd02ca 0x1a6207ec129022e 0xebc042847108d2 0x1ffc40480071006) (w 0x33620b2c80f0c0a 0x118c2288a7700d6 0xb2449581eb1ad2 0x4a43be816501fa)) (q (w 0x7401587ff0f6e 0x3f608b81050ff6 0x4e44374105824a 0x1c28f41178626) (w 0x23c2ea85e9003a 0x1cb40548670824b 0x2bc3b98775128e 0xa9429886190bd6)))) (q (q (q (w 0x13fc402846b01ee 0x1fec05285d50bd2 0x1c40185611ac6 0x41440782550fe6) (w 0x7401587ff1012 0x2034047825b0116 0x2be1c4835901fa 0xec425284750f95)) (q (w 0x3de1de87110e8e 0x2a42da8b790ce1 0x3dc4a8872d07e6 0x13fc40287f706d2) (w 0x2942ea84b90bd2 0x200c2b08d630ff6 0x203c12a87f3000e 0x1ffc0928809020a))) (q (q (w 0x96c045801d0056 0x7607e880d011e 0x7600e80af19b1 0xd841f4849718e1) (w 0x23c00385d5003a 0x7406f8d98803b 0x265200ec0fd101a 0x176c24d8905074a)) (q (w 0x23e1018bfa8057 0xb4c24f80d114bd 0x2be2e284008153 0x38a06fc01d1015) (w 0x902028c0510142 0x5540af40f782a6 0xec6e640fd82a6 0xdb402f8a7700e6))))) (q (q (q (q (w 0x83407e88808077 0x1ab45768c7f047a 0xcb41ec840d0e02 0x1c40541058192) (w 0x2d404541259006 0x17c5838cd8816b 0xeec0fd844d08ba 0x1df43c98493176e)) (q (w 0x1be44a3811916ae 0x1edc0a68b9d0116 0x200c196801d0fea 0x1ff43fd83d9000e) (w 0x53624f817e8253 0x27c20afc01d13f1 0x12541d141658192 0x1943ab416d86c2))) (q (q (w 0x3124084810d08ba 0x60607a8cea82ff 0x60e37a876d1429 0x22a0cdc2a70115) (w 0x87c10e413f827e 0x696119808a833f 0x22a05cc21f0171 0x2dc04540b18162)) (q (w 0x6ce109808a816f 0x22a0e2c29b0115 0x5240454145828a 0x72610f82628293) (w 0x22a0e6c21f1461 0xaa404541cf9476 0x24e049808a83a3 0x2ea0eac6e70115)))) (q (q (q (w 0x87c67340bb843e 0x7ae1dd808a83b3 0x58a0f6c21f0499 0xe040454163843e) (w 0x2b6056808a83ef 0x22a0fdc4c70115 0x1c44a408b82ca 0xdd42684165913a)) (q (w 0x1fe2101c5470b5a 0x18642988d9512d6 0x8462f68980841f 0x22bc089845f0f41) (w 0x84e451885100fe 0x173a10dc09d0d45 0x69210ec5ff0366 0x88a0e2c1b3038a))) (q (q (w 0x103a10fc28f026e 0x248c48387e119da 0x8be01883848443 0xfda119c2910c19) (w 0xcac33842378916 0x1e2410a8ac6848f 0x251c4c742158312 0x117c457424d92ae)) (q (w 0x95614382890f42 0x1aa4348872f1931 0x96e15e89b90ac2 0x98628285331621) (w 0xa7a03bc0771885 0x17dc30c83ed032a 0x98e3918ce8832b 0x1342134c9cf1159))))))) (q (q (q (q (q (q (w 0x2c52137c5490292 0x15ec0e842718b7e 0x241c23c895484f3 0x57c405427b9246) (w 0x692142c7ff04ff 0xac13241498292 0x1ffc22c87f08057 0x996405801d02be)) (q (w 0x76405801d0fe1 0x7742cc81a105d9 0x37e06f87f48343 0xcf20eec3b30b2d) (w 0x175421480830c2a 0x3662f180d88107 0x35f4094803f0fe5 0x1ffc3fe87fb000e))) (q (q (w 0x3362094c26502be 0x1c1b58791046e 0x20a0afc5d50852 0x412041c00706c2) (w 0x2f5c2a08a5b0a0a 0xc1c68685ef1686 0x1b044a3890d07e2 0x21ac38086f90e6e)) (q (w 0xf644408b9d0132 0x9444064099865a 0x9943fd82e508be 0x4a404f8240820b) (w 0x1fcc04c833302aa 0x2a3438086ad020a 0x20143fe83d90116 0x33641c484b90fee)))) (q (q (q (w 0x1c401845d089a 0x117c40681cd1016 0x9943fd82e5003a 0x19c457580fc8117) (w 0x251c4868c7f0133 0x1dec3b981550d82 0x17b42b08c610d22 0x1fdc402880f013e)) (q (w 0x57c3f982650ff6 0xb5440480071006 0x22c24488251afa 0xb940e6880b000e) (w 0x117c40682650ff6 0x11742268cd90712 0x7614280df003a 0x692045c09b0ce1))) (q (q (w 0x30dc4ee409b943a 0x1ffa04fc5610b62 0x147c2ea827f1562 0x202c00e858d000e) (w 0x53414f8b02820b 0x492094c5db16a2 0x49600e88010a06 0x414404845d003d)) (q (w 0x9fc3ff84290106 0xf64669401f9016 0x19f401988de820b 0x11f423f878b06ae) (w 0x1fcc01f880f0bda 0x2e742048a8d0fd2 0x1d64092832d020a 0xf6411787f7100a))))) (q (q (q (q (w 0x202c00388030962 0x7c3fe82650ff6 0x3134142801d1002 0x2e443e7401d81be) (w 0x7e2ea800706d6 0x72019cb871159 0x37e127803f84be 0x5d422f806309a1)) (q (w 0x1ec34d8023004e 0xf1c03581fd00f2 0x117c08887ae80c7 0x18c082c78900f3) (w 0xfc22b82350392 0x18c01f88c880c7 0x141c05f894080c7 0x5bc4748789167e))) (q (q (w 0x4460ff81fd02f2 0x8c28389410f11 0x2b9c08188e9073e 0x2cfc07f80bd017e) (w 0x4b43524023866a 0xb207fc30b014a 0x22142ac845f0176 0x17241f586190092)) (q (w 0x14440bd81770b8a 0x53c05f80230846 0xbcc15a823b123a 0x12e418f82070eb6) (w 0x4442ef80ff06b2 0xc2c00e87e7066a 0x93c44e8489014a 0x360a011c06308ae)))) (q (q (q (w 0x8c2c0815b059e 0x93c24483350222 0x227400e830b014a 0x3ca011c06308ae) (w 0x1bc5de810b01a2 0xbcc66082990eb6 0x412024c48906c2 0x1f9c127804903fa)) (q (w 0x1e22024c457003a 0x12ac03c83ad00d6 0x106c16780230b0a 0x12415a891d017e) (w 0x18c44e80ff1222 0x1be22b824f0912 0x157c375892315fd 0xf142a685a90ce2))) (q (q (w 0x1b441a740798712 0x15840be83270096 0x1e4474851d00de 0x53c0a9815516c2) (w 0x24ac178823b10ee 0x4cc09b8049056a 0x12c4281886f022e 0x23c407f802311a6)) (q (w 0x81c11a88311222 0x93c46e87e70972 0x227400e830b014a 0x8e01f806308ae) (w 0x1263a980071995 0x9a401180310a19 0x1be0118a4a80c7 0x1bc03cc2dd0039)))))) (q (q (q (q (q (w 0x183c3aa406380c6 0x8c52584290896 0x8e22b80df00c6 0x8c031c2590039) (w 0x604089879e8047 0x1194698406f8062 0xff4011885f0177 0x8b206fc3fd049e)) (q (w 0x123c3d040f388ae 0xc2c052845f07f2 0x115c3eb806f111e 0x37c103802301e6) (w 0xe6206fc01d00df 0x3ce06485611376 0x1bc207fc5db0299 0x2814185850304c6))) (q (q (w 0x248c68289b0820b 0x2212088c2c31216 0x45e00e805700aa 0x72092cd250039) (w 0x155c0d8412d8286 0x57e28b801c829b 0x5be24581ef0039 0x122c12489151241)) (q (w 0x375429641778852 0x1c21481770492 0x5e62818d9482ef 0x13e20c0c64f1a35) (w 0x21720e4c4f519ee 0x243447d41cd9032 0x170c30c41ef928e 0x8b62a285150996)))) (q (q (q (w 0x1e1211dc51501bd 0x1bc2a2811905d2 0x8c11d8851003a 0x8ee12b801c80df) (w 0x1be0378249906e 0x2d52128c3fd0039 0x1bc1ae4259885a 0x94c41b406f94d6)) (q (w 0x2a7404342638046 0x76a043c5d10bee 0x76e2688903060a 0x50c6f4888f04aa) (w 0x117c22b85190aa6 0x20dc16c801d01be 0xd7404387d105be 0x21e00e83fd14d6))) (q (q (w 0x20da0a1c9650c45 0x228c131821304ae 0x21c458801d13e6 0x1c453806f1156) (w 0x21e456806f84a2 0x72109c5110039 0x146400e413f827e 0x5160a2801c84ab)) (q (w 0x720adc15b0039 0x17b4119426392c2 0x996486860c8467 0x29844b6839b0b55) (w 0x9a62848cbb0ae2 0x13d4193814f13fd 0x270213fc0c909e6 0x6c2142c5f70bb6))))) (q (q (q (q (w 0x14cc5b841f983f2 0x2dc2143c505077a 0x34b448e42938a72 0xa5e28288d2852b) (w 0x1e1a14cc11d13d5 0xd54240429b823a 0x7428d85a2853b 0x63418080070b16)) (q (w 0xdd41ac888505fa 0x30520c6c61b06fe 0x743f385d10a36 0xc0417e818d0fde) (w 0x5f60be801c831b 0x7414fc25f1109 0x6360c683228543 0xac40d285ed0089))) (q (q (w 0x1b942988715002e 0x37242eb845907fe 0x1f9c28a8c15174a 0x61c57b83030602) (w 0xbf41508191025e 0x174460a4017831a 0x5c3f788850a2a 0x5e17e8301031a)) (q (w 0xc0428a84ef0641 0xc9417e80170fce 0x4743e14017802e 0x61e28d801c825f) (w 0x474371418d9386 0xbf400e87e704be 0x1c6a00bc0170e36 0x4bc38d4191823a)))) (q (q (q (w 0x7418087e705ba 0x14ac6238366825f 0x1c6a12fc5d108c2 0x97c381889901be) (w 0x1c12b87190e2a 0x1c2c01887e70f9a 0xc043e1801d025e 0xa7c3728017099e)) (q (w 0x4742c9412f803a 0xd7c37282a10dc6 0x61c2ae4257825e 0x7416e819084bf) (w 0xd946cd87530602 0x4bc1af835b0dca 0xfc371419184ae 0xd943a9819104af))) (q (q (w 0x646097835f06b6 0xa6a097c013025d 0x1c5a7429b8232 0x5b62ed816c853f) (w 0x8ba047c3cf011d 0xaac58642a386de 0xa9e2908a0c854b 0x1cea154c56d0e39)) (q (w 0x4c05642af8a46 0x6ae2b481aa815b 0x31420e4c5d90391 0x126421b42b18512) (w 0x65604481948567 0x7213cc61704f1 0x7cc00e41f183e2 0x7d60fa801c83e7)))))))) (q (q (q (q (q (q (q (w 0x720a0c1410039 0x7fc00e41fd83fa 0x806100801c83ff 0x720f4c1e90039) (w 0x15c00e41e783ce 0x15602a801c80af 0x720bdc17b0039 0x5c400e4147828e)) (q (w 0x5ce0b9801c82e3 0x83a00ec1750039 0x51426641758a06 0xd1215bc15f041f) (w 0x28bc12b42bb928e 0x1b8212bc8850322 0x2214180825704be 0x122c17a8d8e84af))) (q (q (w 0xb2621283e30bb6 0x10042e081870bd1 0x5c18080b9110a 0x10ac442401788b2) (w 0xa843714017802e 0x5e00b871b023a 0x1c6405cc32d0195 0xa2412b870b000e)) (q (w 0x374c0c880170dc2 0x944442803f0dc6 0x8045624017910a 0x2f3a12bc05b0323) (w 0xa8601b832d00a2 0x284071801b044d 0x7d4096817c8037 0x7cc02b807c859b)))) (q (q (q (w 0x372c2a742d580ba 0xfc42b42d790d6 0x7a40c942dd800e 0x349c53f41e983ea) (w 0x3241c942df8f12 0x7762b181dc85c7 0x319c10384350ea1 0x6e401b81570722)) (q (w 0x318454284e309c2 0xa3c49187290ac2 0xde30385210506 0x12ca0abc18716a9) (w 0x2cc43f42e5893e 0x2c8c0ab88ba8167 0x140c258803f10a6 0x34432b831d1166))) (q (q (w 0x21a405989d5060a 0x22d42e887d5093e 0x94417283e3000e 0xf8c0154157917a) (w 0xb965bd8af08057 0x24c2174c31d13a9 0xbae491868915fa 0xc9c23882730f79)) (q (w 0x9ce2ea8b830966 0x3b4077806d002d 0x8b2036c109021a 0x89c45f827d0266) (w 0x3be10385e1044a 0x822084c643058d 0x1f6464342098506 0x191c15c8b17072e))))) (q (q (q (q (w 0x1cbc4da87430eee 0x30ac02387310e52 0xe6423f8561065a 0x17c02a8b52808f) (w 0x15b44ac422d83e6 0x1fb422142b9857e 0xb1e1cd8d96857f 0x4ba177c5db1bed)) (q (w 0x15d2097c009001e 0x5a178c21302b6 0x2e0058011002a 0x20d2008c45b0896) (w 0x56427802304a6 0x2e9217ac1e90b51 0x51413c82fb9566 0x4be302812f02be))) (q (q (w 0x21e2163c2c70831 0xbf62ed848b0fca 0x64a10bc425042d 0xbcc2ff857f03e2) (w 0x2a0f8c62f0c62 0x2bbc5328303878a 0x15c4384821303fe 0x1124556800a862f)) (q (w 0x6c218dc4250c1e 0xc7e096805f03e6 0xc8e2a9812d0995 0x17145f08b690831) (w 0xc962ed862f0c62 0x9be0af826f01fd 0x1ec03080670ea9 0xf1c3aa406798aa)))) (q (q (q (w 0x42194c067079a 0x1ac00543379602 0x2c1e287c48673 0xcee0af81450406) (w 0x39c2f8820d0ca9 0x78c34786650c86 0xcde2ed833681cf 0xcf615a8bc90471)) (q (w 0xd0e169849f0649 0x18bc17985ff04c5 0x15244ba426385a6 0xc7e2a9831e868b) (w 0x1de03b853319bd 0x26a188c3111651 0x134426583050b96 0x6c41bc83d28137))) (q (q (w 0x6c602f807d0742 0x4ac42a434983e6 0x17c0f9807c8257 0x14c418281ee86ab) (w 0x2cc20f7c4cb041e 0x7cc2dc435b8bb2 0x136197804c86bf 0x24f41ad81e90315)) (q (w 0x15c42ec849312e2 0x75a0c5c7090426 0x56c170806903ce 0x31bc2a140698afe) (w 0xd8611b8a0886b7 0x261a0a4c19b0291 0x9f4527419b8366 0xd9e1418ae486cb)))))) (q (q (q (q (q (w 0xe7c16c81f314ed 0x2ecc317862b00d6 0x15c180436b8112 0x4fc1a4430180aa) (w 0x22417082d9039e 0x5140af817c8113 0x24007801685c3 0x3e0b780098026)) (q (w 0x1ea009c11d0155 0x2a03dcbfd0672 0x8045fe807b0792 0x74152892a80f7) (w 0x7f4229875f00f6 0x9c268416f8012 0x9e2a4812d03f2 0x7e61128bd1044d))) (q (q (w 0x1b2152cb5b10e9 0x2402d805f05b2 0xd26644835a8673 0x20d212ec31304b9) (w 0x8ec42143138476 0x4b415684d086b7 0x379a156c1f50a92 0x1f24175436f893a)) (q (w 0xc7a175c2bd1216 0x51c0be42ab8556 0x740b98370863f 0x14c426584c9028e) (w 0xdac2e185eb00b2 0x2a02cc255000e 0x1e5a0b9c3c7079a 0x68c42243718476)))) (q (q (q (w 0xde60f38cf086eb 0xd220a1c5610285 0x248c3a481b515fe 0x1a5c34e890b0e52) (w 0xfc42943498ac2 0xb3e16782f286f7 0x1eba010c0210629 0x28411343819a66)) (q (w 0xe4a010c3150042 0x19cc54442278046 0x6be18681ae8717 0x2b9c02d80570741) (w 0xe360fe806b021a 0x15c59d84331635 0xe34495821514ee 0x46c3c481fd00d6))) (q (q (w 0x2c6445e8465093a 0xe3e004838108ce 0x193c49181f905a1 0x16c438b870d0222) (w 0x7e61038949094a 0x259c630892506cd 0x11d423d8c1305a3 0xa4c5b880850a76)) (q (w 0x30c444188dd188a 0x23a414b85ed11d2 0x15c10a439191a6 0xe34211892b15ce) (w 0x4c44cc833500d6 0xf8c2ef878908c6 0x6c21cdc11b0012 0x12d40968aa102e2))))) (q (q (q (q (w 0x23a407d88c901a6 0xbcc167892b0c36 0x9f408d878903fa 0x177c1cd889d1392) (w 0xe3c47783810722 0x1f20d8c009117a 0xc043a9806106ee 0x2a415981fd071a)) (q (w 0x46c3c4849f05a6 0x23c42ed88bd0702 0x2a640f840618362 0x1e2424f82d300d2) (w 0x23c42ed80610236 0x2445e83810362 0x5bc69a40618726 0x1f61c08061117a))) (q (q (w 0x2a054c9851741 0x6c6231816f88a2 0x46c3c4805f160e 0x852159c1ff117a) (w 0x2c6c20d80570206 0x243c4892b1332 0x23c0bd8a64842b 0x17c583858b042a)) (q (w 0x10cc08d87890076 0xbcc167892b0566 0x17b4054827d03fe 0x1841c082ef11e2) (w 0x2403e88ef117a 0x26641c6816e8077 0x40c179416f88c6 0x2ffc02d805700e6)))) (q (q (q (w 0x7fc4cc800b0c5a 0x16e0048b090bbe 0x2324310876f1409 0xe0c2d384d10abe) (w 0x18b4238837d003a 0x16c1e7808f00ae 0x2c240d8889d0866 0x9f40ff811b0f12)) (q (w 0xbbc47885ed0152 0x1f447788bd0702 0x24030803b0426 0xa0c1478682803b) (w 0x17c58387528077 0x118c0b7892b08a2 0x29444e811b0f12 0x1840ff88bd003a))) (q (q (w 0x92c1c980090702 0x17b40548374803b 0x23bc148809d11e2 0xb2202dc01d044e) (w 0x16c3f283fb042e 0x7421283e30f5e 0x2de4198867080b7 0x186394895109c2)) (q (w 0x89c47782750f5d 0x16e02d889d003a 0x1ce02d84590039 0xfe401d830d0715) (w 0x19644ab89470222 0x17b405280a90cb6 0xc343e981ae80fb 0x38c0608167011f))))))) (q (q (q (q (q (q (w 0x220c3c48d270782 0x40e44e80a505fe 0x1a1c1fc830d05ad 0x1a5c34f811112e6) (w 0x19bc33a416f814a 0x81c00d8a890242 0x4840888d64835f 0x59c18683f90dd6)) (q (w 0xbfc0b781af0182 0x1a0414b41af814a 0x6bc038810309fe 0x6fc09988c90946) (w 0x3ec03e82ff02de 0x2940548283051e 0x217c11388ef0bda 0x227446e8883003a))) (q (q (w 0x18242da80368207 0x19644a3890d07e6 0x19840c185ed0cb6 0x23c40818392806f) (w 0x1cc02d80f511d2 0x9f4131405b90be 0x16c2ed848b0c96 0x23bc039889d014a)) (q (w 0x2400e885f044e 0x1ce004819280b7 0x73a081c0091255 0x2454c41838012) (w 0x6c600481d08327 0x7aa0e7c00912d9 0x2468841d18012 0x856004857883d7)))) (q (q (q (w 0xb6210bc00910e5 0x2426d424b8012 0x3fe00480fe84c7 0x9a213ac00904f1) (w 0x2409442698012 0x1b6004806c8253 0x2ca13cc00905dd 0x240f840b38012)) (q (w 0x7a600481e883e3 0xbd2137c00904dd 0x240c542b38012 0x89c18d81ec8013) (w 0x81c02d801d10be 0x13ec31e803a8317 0x193c088887705fe 0x1bd437586ad0cc2))) (q (q (w 0x192c103830b07f2 0x40a088c5ed014a 0x444464815f004e 0x192c13e888311ba) (w 0x9e15a889d014a 0xbcc013827911e1 0x2274052864b04fa 0x89c477818b0636)) (q (w 0x217c02d81ff003a 0x34c4013c85f0726 0x40e00e845f00b7 0x1164088ca2f1139) (w 0x7402d810311de 0x24e41d8401d804e 0x2964061402791c6 0x52a02dc403007e))))) (q (q (q (q (w 0x11d41038b370692 0x6d457f81988207 0x1ab439489230e92 0xfe437a86eb0de2) (w 0x7e408d8103060e 0x8ec4178103840e 0x215c2b088591096 0x2941de808f000e)) (q (w 0x23c2b081028297 0x12e469780a5077a 0x216442580f50c0a 0x782081c00710ae) (w 0x2b042cf8693173e 0x14d43948749166e 0x1bac37881370236 0x28140828b4711fe))) (q (q (w 0x62e42a89c50962 0xef405285610206 0x213c694885710ba 0x1c01f884b10b2) (w 0x10a41bd805b084e 0x20445b0405b9b86 0x81c356864f10ee 0x1bd412380e88207)) (q (w 0x356c0aa81530206 0x8ec41c82bd04b6 0x224405288b710da 0x1c45a8505084e) (w 0x6ec55f40e98852 0x204465082071ab6 0x1ab432789231072 0x1bd437586f10476)))) (q (q (q (w 0x23c1fc83b90766 0x22dc43680e9061a 0x22d42b08505014a 0x10a42138891000e) (w 0x74214811d1176 0x74214805b191a 0x304c61882d080b7 0x14ec23a8253106a)) (q (w 0xa4c5b88085004e 0x227c28283bd0bda 0x213c43288971136 0xbfc0b740e9912a) (w 0x27320ddc0a51512 0xa0c0dd81ed8476 0x2cdc33a813d0452 0x2dc401b85210a76))) (q (q (w 0x9842f680850526 0xb74282808f0c72 0xef415283bd014a 0x10c003842701d2) (w 0x21602d811d003a 0x1d843b385b500c1 0x2941488233152e 0xea030c5050ac2)) (q (w 0x17b40dd8c310ce6 0x28bc1bd40e98506 0x109c0428891117e 0x21602d801d0852) (w 0x16c04283e71141 0x296202dc01d084e 0x2444055878106d6 0x1754003811b023a)))))) (q (q (q (q (q (w 0x21600e85f70c36 0x92c036413d80b6 0x1b60a3812d0082 0x13446378531124d) (w 0xc1418385b107b6 0x21da0ddc3f907e6 0xbfc0b380c11abe 0x1bd435686610c9e)) (q (w 0x20bc103806d0376 0x252c42a8283051e 0x9844e4823b011e 0x21840558a591a52) (w 0xfc425885910ae 0x280c30d8007023a 0x4f400e842700b6 0xfc0e6406d877a))) (q (q (w 0x74213813d00da 0x1b40528a0280db 0x652036c01d084e 0x127c125801f0aa6) (w 0x20e2055c5d510fa 0x256c13e8903006a 0x193c39181790a62 0xc2c1fc86f50de2)) (q (w 0x1c45a80ab1166 0x10a4213889103b2 0xfe44b58af0806b 0x28bc06140ab8616) (w 0x224401a88bf007e 0x10a4213840300da 0x7201ac05b003a 0x47442b405b807e)))) (q (q (q (w 0x4743cc406d800e 0x30423289e48183 0x216415e81428183 0x14842938d8b11ca) (w 0x16c08a80c0827b 0x4740a588628183 0x62a0a1c4b9022a 0xef42b08b5b023a)) (q (w 0x50c50080a50a0a 0xef4282813d0182 0x181400e805b00da 0x17a2060c05b13ae) (w 0xa1c42a413d84aa 0x275c500811d10c2 0x175403680c1027a 0x16e02d8035003a))) (q (q (w 0x175409e406d810a 0x30600e8035010b 0x740a1c0070685 0x10020a5c05b006a) (w 0x118c234836d00ea 0x4c3c081df0166 0x128c003811b14b2 0x141c461401387c6)) (q (w 0x47400941678a0a 0x4ac42740138c36 0x52c009811d10c2 0xd400e85d50182) (w 0x275a009c06d00b6 0xd402d80130286 0x245c3de4013803a 0x107c1398327017e))))) (q (q (q (q (w 0x15841f185d5057a 0x22d442988c1048a 0x1c04284571166 0xac22b88bb007e) (w 0x117c08987a68057 0xfc0038857116a 0x14c4564875080b7 0xc440bc87df04fa)) (q (w 0x1c8c17f890316f2 0x1bc4330864f0e52 0xfe412e86f50dd6 0x21544e280a50962) (w 0x1c0b3884f10b2 0x117c3a5406d840e 0x76450240c19166 0x281454f412b9122))) (q (q (w 0x117c6294143844a 0x1bac060812b0286 0x1c0b382eb0d2e 0x5cc25640c1840e) (w 0x20c08c878d091a 0x1b603680c11182 0x1b441c8be7105d 0xac042805b007e)) (q (w 0x7401a80130476 0x1eb40c086f480b7 0x210c185845f07f2 0x29412a823b118e) (w 0x22ec42e889b0bd2 0x1b601585d5007e 0x7c3e7839f06a9 0x21f4142824b0f0e)))) (q (q (q (w 0x214c0038119093e 0x16c5aa817b06c2 0x1c01f802b00da 0x7e0098035003a) (w 0x2a413280dd1a91 0xa2410385ed057a 0x2de46dc8cde8057 0x1a94395876d16be)) (q (w 0x2a4324864f0b5e 0x16e14482070bc2 0x14cc3ed834116e1 0x218c42b806d8ac2) (w 0xe2041c16710aa 0x235c466805b1876 0x20c401f80830056 0xe61f18007046a))) (q (q (w 0x30645a81a31079 0x363c19381a305cd 0x1d844918c7708e2 0x68c4244143937e) (w 0xa2406082450286 0x21401c803f0106 0xe641185d5000e 0x217401581a31085)) (q (w 0xe445d88ed007e 0x8dc17e40399046 0x11b424f829e810b 0x21400e882302ae) (w 0x7c01c83e3000e 0xe600e80350026 0x235c46180fb1129 0x30605280aa810b))))))))) (q (q (q (q (q (q (q (q (w 0x22520a1c8a1119a 0x23a0a5c857145e 0xa3c07481af0782 0x18401b80a90506) (w 0x1fc4278859014a 0x218a01bc5050bda 0x20d2030c8a1145e 0x52c03080370f76)) (q (w 0x1c25c823b1062 0x3640b18834806f 0x318404f8471056a 0x1ca4491895118ee) (w 0x158403f87610ece 0x2141448143137e 0xfc01b81670106 0xd441185d5000e))) (q (q (w 0xe400e8013003e 0xfc517885c806f 0x7c41180371136 0xde01c801d0026) (w 0x2aa030c25516a9 0x22d444888b303b2 0x213c06088548107 0x314c11b8814810b)) (q (w 0x58441a408f80b6 0x52c042808f1076 0xc9401f81771062 0x1c03080830916) (w 0x210c4b4888a8107 0xc2c0bb885d07f2 0x2944638325007e 0x22ec44d80610916)))) (q (q (q (w 0x208c01c80370106 0xd400e8007003e 0x1d8c15840138026 0x42200fc2bd00fe) (w 0xe2413340358372 0x1a7c17f89730ce2 0x93411287990cb6 0x30e4052827d022a)) (q (w 0x21640c68427109e 0x25d201bc207007e 0xa2c30483690a62 0x6fc4b981330ed6) (w 0xe5c00c816f0116 0xa3c01d80e905fe 0x2944e4807d0506 0x216442584b9109e))) (q (q (w 0x662f680271862 0x1304020836f0965 0x2ce2013c42705d2 0x6401380b308c6) (w 0xdc43082110f32 0x215c0c3858d040e 0x218c6978007007e 0x209401f8853007e)) (q (w 0x17e41e482668033 0x14c4100854b0b5a 0x2be40bc827d0f02 0x193c36787231206) (w 0x271450286f50de2 0x109c281884f014a 0x61c01f818d10aa 0xb7431c80278946))))) (q (q (q (q (w 0x1d426040378032 0xa7c059843f00d6 0x46c3c084631672 0x564108884f0f32) (w 0x128c01f885910c6 0x7416e84b1040e 0x6401b8a23004e 0x6600e801305ba)) (q (w 0xde29883650f31 0x6600e801903d9 0x100c01f80c30319 0x6600e80130032) (w 0x1a7c268897318c5 0x9f407f8903025a 0x20bc0138c390a8a 0x218442780a50476))) (q (q (w 0x61c2ae82dd007e 0x4b413e81da804f 0xe605282ad0a92 0x240c0bc80370f01) (w 0x193c3918af9014e 0x1bd437881330d96 0x140c50281050576 0x7d401c8855138a)) (q (w 0x34bc42780a501fe 0x1c013803f10ae 0x2d52013c1870aba 0x64013803f0186) (w 0x4c00e8403030e 0x16c42b58ca08033 0x25cc17f83f30ce2 0x1a5c34f89230cbe)))) (q (q (q (w 0x209445a88b701de 0x22440ec8245000e 0x209412f811d1182 0x20d45178846804f) (w 0x6d409b8102806f 0x97443786ad0e52 0xaf437a86eb0de2 0x140c18581d9040e)) (q (w 0x224441c812b0962 0x230445a886d116e 0x634214823b1166 0x47412f8027000e) (w 0x9e00c8013003a 0x10644a8a2f11a9 0x67c00680d11265 0x16b41bb846b0122))) (q (q (w 0x4a40c481f50a9a 0x3611d8a4701fe 0x3fa030c11d0031 0x145411d88390072) (w 0xe612f88251122 0x175400383370019 0x222c122400d830e 0x22cc09586f50c9e)) (q (w 0x344118d8d1122 0xe425b825f030e 0x9c00c8061000e 0x22f2006c01d0026) (w 0x32f411388d31b66 0x2562009c00d115a 0x217a00ccc5d0d4e 0x23c447488ef0026)))))) (q (q (q (q (q (w 0xc740a38c188027 0xc0406a8d1d0b36 0xaac10b401d8432 0x11c408987af003a) (w 0x93c14b80f3108a 0x234c69b87890732 0x3445688e9197a 0x23c447780131192)) (q (w 0x28cc6dd8046803b 0x2374441832d003a 0x32f44698561052e 0x23a400688ad11de) (w 0xe4a009c01311e2 0xb1200ec61f18ba 0x2e2c0508ba10412 0x1a1435c81c111ee))) (q (q (w 0x4841e0834c804f 0x1f8c01082a10886 0x3174161823f0002 0x94c42282070192) (w 0x193c33086ad10be 0x19e43b389930eda 0x1a1433686d90d8a 0x1d841ca88dd1106)) (q (w 0x3445688e911e2 0x101c071400187de 0x14c02682df1aa2 0x34456888300e2) (w 0x1d9c4c9876d0cc2 0x211402281208043 0x217c013802104a6 0x248c483876d0c9e)))) (q (q (q (w 0xd5c3b5871311b6 0x237444186850cda 0x17b43068761072a 0x141c00688ad11e2) (w 0x400988e90a66 0x18343b5871311b6 0x23a447880130bda 0x165a000c00d115a)) (q (w 0xee429c885f003a 0x3445688f111d2 0x2840ce8122803b 0x317416189a30582) (w 0xc1442283730152 0x237427f899d04a6 0x1da4302800d115a 0x18343b6864f0d5a))) (q (q (w 0x14e41b488f10bda 0x232425a88e90772 0x211406482208043 0x23c445680d304a6) (w 0x217c010801d004f 0x1d243b0876d0d5a 0x23c42f6860d0ed2 0x2a200ec8c9001a)) (q (w 0x94c3478845181a 0xd4c0cb804f03c2 0x1abc68a8abd1576 0xee400e85070612) (w 0x217c44180010a72 0x264c3b0892311a6 0x1dac3b487490ece 0x23c400985ed0c1a))))) (q (q (q (q (w 0x276444e400191d2 0x18343b389510002 0x4c2f6800d115a 0x15a400c400191e2) (w 0xa0c23f8bf91826 0x24dc4a74019851e 0x1442b3803b05ee 0xa5432c8c130586)) (q (w 0x21140648019004e 0x22b446e888304a6 0x217c47885ed11d2 0x2324147800d11a6) (w 0x1aea00ec0010026 0x1da449183950e92 0x141c29989bd0ec2 0x22b446e8883003a))) (q (q (w 0x3447885ed11d2 0x4c000828f0506 0x8622c87ae803b 0x236c45e80278522) (w 0x14e4304876b0e26 0x22b447488f10bda 0x400e8013001a 0xe540e18392803b)) (q (w 0x247c51a86eb0356 0x7444e80a507b2 0x22b444180010506 0x4c2f688e9001a) (w 0x8aa000c85f11e2 0x199431d80e5026a 0x31c1628d190d6e 0x23dc0e0826b0192)))) (q (q (q (w 0x248c21c840b07c2 0x1db43b0864f120e 0x11f42f688dd1106 0x7600688ad07be) (w 0xb0c37c86b10075 0x81c06482950816 0xe4c1ef847d0bda 0x237400e87db0c1a)) (q (w 0x217c00985ed11d2 0x34456800111e2 0x1d841718a7c8003 0xa5c2b085ed0c1a) (w 0x34456832d09a6 0x319c1dc8b70803b 0x11f42f68c310032 0x741c9828308fe))) (q (q (w 0x23744418399052e 0x134c42f800d115a 0x23a447880130002 0x44408980208003) (w 0x4009811d117a 0x119411383808003 0x217c477824f0027 0x15fc0c94019801a)) (q (w 0xb4c2ec81f10c62 0xe63d78471003b 0xee06482071ac1 0xe6000803910bd) (w 0x197c4da801b0aa9 0x11e35286ab12ae 0x662026c25310bd 0x18d41a38b9f0abe))))))) (q (q (q (q (q (q (w 0x17c43ec823f01c6 0x196c37c87450bd6 0x1924054811b0d4a 0x13e1de80c9040e) (w 0x38413f84ff06a5 0xc1435286cb0df2 0x9c42f580af04ca 0x254098857d0c6a)) (q (w 0x4543d783bd0bb2 0xb4c238884511d2 0xb4c027800d115a 0x23a445688dd08e2) (w 0x211400685d910be 0x31d41b38034809f 0x1c344868c23183e 0xef402784a50e1e))) (q (q (w 0x23a446e88bd0862 0x234c00c80010c36 0x344568845040e 0x1ebc15a821a806b) (w 0x22b41fd84590e3e 0x234c0008035001a 0x272444e4035908a 0xe201ac019006a)) (q (w 0xea01cc0190522 0x13e14787170d5a 0x22f400e84930001 0x237401c804f16de) (w 0x217c000861b11d2 0x34456884511a6 0x6401a82910f5e 0x1f6200ec85f04a6)))) (q (q (q (w 0x324054846f136a 0x14e46c886ca806b 0x3544070835706a2 0xcb446e8883006a) (w 0x141400688ad0666 0x26d46d64039877a 0x319c35286ab121a 0xe4141828f0076)) (q (w 0x2374441847308ee 0xcb457681530192 0xe6282800d115a 0x237401a84591ae1) (w 0x22f400688ad065a 0x6400e88450072 0x9c47480010c36 0x430d8039117a))) (q (q (w 0x211400e88e90032 0xd44070846e8003 0x9e282832d077a 0x2e8404b8da30c21) (w 0xad40fe82f304fa 0x24343678c5d05be 0x1be437e86ad0c9e 0x220c00080330e02)) (q (w 0x81c196801910be 0x3445683330192 0x23a400e8505108a 0x42c3889c8003) (w 0x3445688450192 0x474000c04d003a 0x34c422c88bc8033 0x2a3200cc0010032))))) (q (q (q (q (w 0x761ef87c712fa 0x120c3828c0d00b5 0xccc14480c9003a 0x8bc5178000803b) (w 0x344568019113a 0x4e009885e8003 0x6c26e820b16c1 0x81c11f8acd01d6)) (q (w 0x664a7890d0bda 0x193c3bc86ed0726 0x1be44da86ad0cc2 0x220c23c80330e02) (w 0x4c477885f11ba 0x6e00688ad11a6 0x23c42f6815d0f5d 0x22f41c9845911de))) (q (q (w 0x23c4009885f0036 0x4541fd88bc8027 0x114423187528037 0x45e5801b0f5e) (w 0x11a009c85f0026 0x324c11f89ed07be 0x1c3416582ff01d6 0x8843b086590d2e)) (q (w 0x17b410384d30426 0x1d7416082c308f2 0x53c10980a28037 0x1de44f7856f129e) (w 0x1d044da802f065e 0x1a0c1cb82f70c7a 0xbe43b0869701d6 0xb0400d80a1012e)))) (q (q (q (w 0x17b423c875d0586 0x6e10384d30b1a 0x73c55182130429 0x1ebc00d88f104d2) (w 0x23744418845022a 0x22b465e88ef0002 0x217c0098253001a 0x14c41e885ac8037)) (q (w 0x40d380451a4e 0x17b44228021040e 0x23bc109800103fe 0x3400088ad197a) (w 0x94c000831711e2 0x217c009801b117a 0x240c0ff89d08027 0x3274355869f18ba))) (q (q (w 0x29442f8001108a 0x2274129800d115a 0x217c171885f0026 0x1ea009c00d115a) (w 0x16f4009401b822e 0xbe22b824e8043 0xce4778021001a 0x7aa01acd310025)) (q (w 0xe61aa81e51a3a 0x243404b80eb01cd 0x1a9435181b712ae 0x2fbc15e8b410276) (w 0x17b414482070192 0x241c6bf82248077 0x38c32d865912ae 0x864228801a808b)))))) (q (q (q (q (q (w 0x6e00080a5113a 0xa2407186490cb5 0x45c0358d54808f 0x13610b835514ee) (w 0x211400d8047017e 0x22b446e847d0076 0x11c4019800d0b1a 0x841e8803501ea)) (q (w 0x4c08c87890402 0x1164217401b8002 0xe2023c3d117e2 0xec025884504ae) (w 0x11c478847d0036 0x237408c878907a2 0x42c6800d115a 0x11c401980210026))) (q (q (w 0x354a00dc03501ea 0x45c12b4039808e 0x132023c0cf1a3a 0xf4410080470486) (w 0x246442281190f12 0xcc0068001115a 0x8401a801b0026 0x6c01c88f08037)) (q (w 0x840098001001a 0xc641e94001806a 0x1740a083a1005a 0xc7a009c1f305aa) (w 0x335c268401b82be 0xb34096854902d6 0x80c1a2402182be 0x23bc113885e805b)))) (q (q (q (w 0xd601f80008067 0xe63d1811306f5 0x218a023c5ed02b9 0x8c4000404d94d2) (w 0x29aa01cc0010072 0x52027c001001a 0x13c117801588ae 0x401c84a31046)) (q (w 0xf7c2b1848280a7 0x8e4023840f0e0e 0xcb402282bf151a 0x1a8c0648d2910ae) (w 0x2745d08697120e 0x128c003803f0522 0x14c0218831139a 0x8ec01c804f0002))) (q (q (w 0x1eca022c1130002 0x37c079825516aa 0x1c3d387a10a0a 0x8ec3cb830f0856) (w 0x3425188230f5a 0xe401a87990002 0xcf434b4053808a 0xa02dcba10d46)) (q (w 0x9dc2a786a514b6 0x88c09c805b012e 0x174409e87a5043e 0x1e6c03f83330f66) (w 0x10ac1f782890f52 0x1c3d38505065a 0x343d0823b0f2e 0xe00080350f32))))) (q (q (q (q (w 0x1e7c00380b90f4d 0xc1b887990512 0x14c000800d0f42 0x1143d68039006a) (w 0xe603788ae8007 0xc01f846510c1 0xe41178d6f0002 0x474022c00d0002)) (q (w 0x16e232800280a7 0xde403381a903ad 0x92c275807303ce 0x208a02ec22d00ca) (w 0x114000805b023a 0x1140298890808b 0x340008039045e 0xa422f8002808b))) (q (q (w 0x2022c001008a 0x36cc1bd405385ba 0x14e027800100a6 0x92c1318a6f0219) (w 0x16e035805d06be 0x1b2408582b510b5 0x12c180835101da 0x4c411a806b00b6)) (q (w 0x139408d814f0f02 0x34a4228832d077a 0x81c064803f009a 0xc16e8007001a) (w 0x13602784710002 0x13400080351a5d 0x1d244c88026809b 0x103c37e89b50d9e)))) (q (q (q (w 0x34bc282832d0192 0x14c16e804d006a 0xdec0008045009e 0x13608e80278002) (w 0x1b242f080e106a1 0xecc2b18a7d0d2e 0xcb403f80c9003a 0x9c122801d8a0a)) (q (w 0x400388b5008a 0x13400688a310da 0x87c1dc831480a7 0x1dc1a8834f0d8e) (w 0x17844d180e11aa2 0x2434367891d00a2 0x1bf435686610c9e 0xccc20787010df2))) (q (q (w 0x141419682890192 0xfbc029824500a3 0x1c45a8045004e 0x228c45b886d0002) (w 0x10a013c00d009a 0x9c45d8001023a 0x922013c00308b2 0xea026c001001a)) (q (w 0xee48c847d0232 0xfc42982db109d 0x9c000823b139a 0x8ec01b4053809e) (w 0xcb408e88910196 0x1c30280410512 0x9c029810f0002 0x213a01bc00d008a)))))))) (q (q (q (q (q (w 0x2732020c027006a 0x13c00082dd1776 0x411d804100a7 0x258c24980588083) (w 0x4003801f1162 0x58445280370006 0x10414481190f0a 0x9c44780a5008a)) (q (w 0x142001c04d001a 0x219444b84a3003a 0x41898007112a 0x1140208037004e) (w 0x1140208a2f0006 0x2ad4065835a8007 0x10c144800711a2 0x3445580271136))) (q (q (w 0xe0008003008a 0x20da00ec11d009d 0x228c60a85d70056 0xe40018187003a) (w 0x34447804f0002 0x258c60a835c803b 0xc0c3804f003a 0x76000800d111e)) (q (w 0xe41f7810f009d 0x7600e8001001a 0x214c430846514ad 0x7e0008d6f006a) (w 0x241c13d85950fc1 0x54014402788f2 0x6200ac001003e 0x196434b86ad0ef2)))) (q (q (q (w 0x9c38086f9136a 0xcb461880c91152 0x215c42c882f08f2 0x17b4003803510a6) (w 0x411d8831003a 0xf245654019802a 0x33d4005833f0aee 0x1e0403d846300aa)) (q (w 0x4003800d0236 0x1e6443184510006 0x35bc01a8853022a 0x49a00cc0190002) (w 0x175c431882f008e 0x213c2158c1516aa 0x61c00a8019006a 0x8ec02980010006))) (q (q (w 0x119441140158002 0x44c01d80198f46 0x1cf445b80030b1a 0x1aac4da86ad0ef6) (w 0x400a801d17de 0x26d43bd873d1122 0x545f786ab0d5a 0x47400c401f803a)) (q (w 0x6600080150226 0x2282013c11d0029 0x61c006801904b2 0x36000801f0006) (w 0x197c2288d4d00f5 0x178434f82990536 0xf242d540198192 0x804231800b0aee))))) (q (q (q (q (w 0x9c3d1829b08a2 0x61c6468019013a 0x54000801d0006 0x7c00a800d031e) (w 0x52006c0150f2a 0x11643d940199a42 0x10ac5aa80cd0226 0x740008003030e)) (q (w 0x15dc005401f802a 0xf44100844d0b56 0x228408c878308ba 0x225c089803b0f3e) (w 0x163400c8823003e 0x400a8003030e 0xe00e800d0946 0xc41a8459197d))) (q (q (w 0x411d8015001a 0x54517822e8003 0xbea000c001003a 0xf2c181400382be) (w 0x6b424482c6801b 0x40cd40158016 0x18a00ec0730033 0x4092401f8002)) (q (w 0xa60008250804f 0xae0008063195a 0x2dd201ac0bb11dd 0xde42f88ef195a) (w 0x42de806310bd 0x349c10082e08073 0x34f201dc0010096 0xe422c8041803e)))) (q (q (q (w 0x26a021c0290073 0x44a3890d144e 0x11e00f885e808b 0x27da025c00103dd) (w 0x402581a50d4a 0x1ec2026c043186a 0x40d2404f8aee 0x14e00080b480a3)) (q (w 0x2da02cc0010161 0x40d9405b8002 0x186000818280bb 0x24a031c0010361) (w 0x40ea40678002 0x1be00081d080d7 0x7ea038c00103ed 0x405640758002))) (q (q (w 0x1f600081c480ef 0x9d203fc0010439 0x410740838002 0x22e0008144810b) (w 0xcea047c001027d 0x413740918002 0x25600082b68127 0x22204bc001025d)) (q (w 0x40a440898002 0xac01488bc8003 0x14341e280968137 0x20a04bc043113e) (w 0x22c0018011078a 0x26c41288ef02be 0x7 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1031422182813835412),(1,132506520838268),(3,2040039),(4,140203907670241),(5,14631420108),(6,132506252427473),(7,1148550411634614487),(9,594278926561973130694759612549),(10,2810228772911527038830683820603204293363212464),(11,9798992004),(12,1108009767845683387),(13,8892362064610836152453),(14,9076816018191838199980),(15,193),(16,4888630236116949358356905478955144),(17,139103321989175),(19,183),(20,249),(21,97),(22,596757225082654586642122440836),(23,139104865755350),(24,16979255381),(25,136354542354496),(26,136353737048129),(27,16644571260),(28,2031829),(29,1117025214108319753),(31,2040001),(32,2031772),(33,213),(34,1032512118911000350415265939541),(35,2031680),(36,119860593524838),(37,126039077015523863183728725),(38,38552257109167519868346313357849452582),(39,1148555360443703503),(40,103366039732372),(41,14295474325),(42,9731907719),(43,9731907717),(44,14295408787),(45,14295408773),(46,1532083),(48,12685000861),(49,16980091054),(51,14429692051),(52,140203236122769),(53,139104261480615),(54,4686036006805034557541),(55,140199410892957),(56,132506655170733),(57,12483674284),(58,5172623587370187814928462820901012),(59,1148539961307455633),(60,136905372737751),(61,1085487367500996744),(62,102815344337044),(63,1148553160078016699),(64,1270064574820999191),(66,127558718603460),(67,16980295766),(68,77077876446499320901017736),(69,1876133),(70,1085494519158989007),(71,1417381),(72,9408924971011250274480),(73,1148550411500314820),(74,132506520928452),(75,1085493419378180180),(76,34714455183451492333983620275410664878230837977094),(77,224),(94,1071984270166769830),(105,15638257893),(111,1139536065151549495),(123,11437445230550092996630),(124,16644014145),(125,572025879736918101),(126,2150190459327278751542655389589525),(127,140203907539116),(128,68007870329103000978653317),(166,5111761500255376765756093939089548),(173,15503581351),(175,16175145189),(178,14227914836),(180,1531279404348096589),(182,1148544363515281623),(184,1368201),(185,123709689569425),(186,76473782309395511649148957),(188,1603340847884836949),(190,1044931881714614408),(191,72543851211614501198807185),(200,1085491214986346632),(208,911220587149068666456068571181),(227,8301971695703124467847),(228,77077581330138584218648710),(238,13577312604388730921039),(244,16174760113),(249,11879686289),(250,16174686381),(256,16174686353),(257,8892375604549393973412),(265,16175145191),(279,8322211925),(295,139104865665236),(299,8892344039765556920453),(310,126941712344346214680379418),(331,136354877808745),(334,12913153249393488019533),(337,1878068120661958733),(339,33853944789819433645621292),(340,38387896246749454301323311),(343,277332120254960645426268094510),(345,1085498367919390906),(348,14093884498193162969135),(367,12102181084233475096646),(370,4612194981816908152892),(376,1108018014988288175),(382,77077507516135194125549774),(384,131951194415241),(400,116561924366468),(401,1139538264443338925),(404,594279228977908990835833241735),(409,468430991934283783),(412,9408839363030877872269),(426,936843840786145416),(427,15053020595190753755202),(433,77078319244940828349309135),(444,96216999362696),(450,2064508),(451,138554371768461),(498,114859759342613973703311405),(603,15436906723),(609,3210116313280856645670),(618,15385156547615750807578),(638,1031448570488528965),(671,14020088513049668362285),(672,13429734148748914294828),(685,1135039063399170220),(734,16644833345),(792,140203706269886),(799,1044962114592628775),(802,1842008532686258180),(817,3186971),(820,3350811),(824,12544263398417475207174),(831,2271892347914856037619194541916176),(835,1819512527466643500),(837,14942340130748496445506),(840,314473646274736963220564008998),(842,1531279404482338836),(854,3547447),(864,3547457),(865,4612194980716322758673),(871,3481929),(877,3318111),(893,3449175),(918,3449191),(932,3481969),(952,1148539962515472529),(1010,9408852906269715611783),(1034,131956496515229),(1042,1121528813736173783),(1048,1491011),(1069,15237402456538739040278),(1083,170428463505427),(1094,999917327528108167),(1157,3383607),(1158,3416445),(1161,14093884496544566927422),(1164,4686035996358532931639),(1169,3383679),(1186,272378244514514778272236494870),(1187,3416405),(1192,3449173),(1196,1720444885033402430),(1199,14093884498192558989367),(1203,262470492037476332793191841836),(1217,3121509),(1220,11437553318590417354790),(1225,3449161),(1258,972895731307806868),(1297,136904499298368),(1350,1540287703248683030),(1360,628947897750361596845895303334),(1395,136353871487108),(1398,3837386685926659776550),(1417,208919893893245),(1465,4685968444562810036279),(1468,1612350795918622799),(1499,140203907596463),(1525,11437553318590417354774),(1529,1135039063399170237),(1532,2576128491667288936085707345477676),(1562,8560320698774942154901),(1599,11806479219254303899693),(1602,1085497268072390820),(1616,14093884496544365289527),(1624,1711436585125814331),(1640,463926292795531286),(1669,1842018981268070406),(1675,9408956502255955804353),(1684,1080990367291875392),(1688,16644276289),(1705,16644177985),(1723,999919526551462030),(1735,9076811516241478590662),(1746,21104029996757999467943174895263260718),(1747,1148557008301646014),(1763,1148557009174143191),(1776,117111814070405)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720983 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x150404086630e69 0x243458980448023 0x4641e140458bda 0xc3418386450dd2) (w 0x137c01d834f06a2 0x20c40a7815509b2 0xee021889d0056 0x1a1c15386db0539)) (q (w 0x19c2041c3e50c12 0x20c3b3895101ba 0x9044c480c5041a 0xae44ac856b0076) (w 0x17b401584b912be 0x1a9443b86cb11ba 0x10c201889d008a 0x57c001809b104a))) (q (q (w 0x1143b982bd0116 0x22c0af8003113a 0xee04d88250086 0x227401d80450d7d) (w 0x22c0af80030086 0x9b2001c09b104a 0xa04658823d0022 0x940104011841a)) (q (w 0x2edc0fa802d0406 0x22c02180ff0126 0xc478848b02be 0xe04d882509a6) (w 0x1cc2a380190091 0x2342ef82f1190a 0x22c46984b500e2 0xe04d88250006)))) (q (q (q (w 0xe140438031012d 0xf940088bf88033 0x1af43b086ad0546 0x1c0437c86fb02a6) (w 0xcb454684c310b6 0xf6406485ed057a 0x4648c847d0226 0x1cc012815b0035)) (q (w 0x151c03e832103d2 0x1c46428095186a 0x34c400888d3096a 0xa444e88dd115a) (w 0x10c25c808b02be 0x26c00180191062 0x465db806e8007 0x1e24100844d0121))) (q (q (w 0x23c408987af0232 0xe04d80030052 0xc00f802910bd 0x6601488e88007) (w 0x15c12b40038006 0x8601488448037 0x8c01b40038006 0x8e04d802911de)) (q (w 0x1354334808117d5 0x259c1ab820d0502 0xd2c25784fc805b 0xecc1958b7903ba) (w 0x1d243ba872d1326 0x3f433840378eee 0x68401b80988077 0x1b044a3890d0e92))))) (q (q (q (q (w 0x1dec3b9877702aa 0x20c415e89130d22 0xc2f6856111ba 0x8c0238043113a) (w 0x22c00188d3052e 0x17402840238052 0x74024403780e6 0x13cc27a833502b6)) (q (w 0xda00ec5df09a6 0x5f201bc06b02b6 0x7401b8aa10396 0x177c01488ef0646) (w 0xdfc1908025186a 0x186c021808b0996 0x34c04280030b1a 0x13200ec023096a))) (q (q (w 0x53c44e885f057a 0x156c5f981851542 0x2141bf801d0c0a 0x177c069801f0996) (w 0x22c0148023096a 0x186c001858d0086 0x215c01f88d2803b 0x1e241e388148047)) (q (w 0x246408c8471095a 0xe14217858d1a62 0x10c02388ad049e 0xa400e809b0006) (w 0xd541bc806e803b 0x9618081730672 0x2b9c03781010ee1 0xc040b9802506aa)))) (q (q (q (w 0x9622680670916 0xc01bc58d1aa6 0x7445e88f1115a 0xfe02080470056) (w 0x8f42b1820d0075 0xccc117894518fe 0x1ab4360832d15da 0x2a3437c89470e02)) (q (w 0x1ba01dc0c907b2 0xca40058355038e 0x36c01e8d7702e6 0x117401d82b502fe) (w 0x1b3c16f80770602 0xcb454686fd0926 0x1634418829711a6 0x32446e83d90806))) (q (q (w 0x8fc02586a48077 0x40e48205029e 0xdfc190855b000a 0x34c2658c35099a) (w 0x44c3d7803b096a 0x8bc04580030b1a 0x100c47888bd0062 0xac00e889d0192)) (q (w 0x217a000c03f0086 0x23c421780011a2e 0xac01f8403117a 0x10c00e80030b1a) (w 0x601380210052 0x15408380f100f5 0x5a001c0d700ca 0x2322002c05900b6)))))) (q (q (q (q (q (w 0x5e200ec0010052 0x5a010c6091306 0x22b2001c01b0006 0x1234001401b8052) (w 0x34c404d8d5300ce 0xe04d8079008e 0x6a015c53d0c11 0x26a001c0190006)) (q (w 0x18fc4ac401988b2 0x242c491885b0482 0x6600c8d308037 0x216c12084df12b1) (w 0x78a018c90b1246 0x1a2c17686930232 0x1bac29f81691b4a 0xaa401886bd0ec2))) (q (q (w 0x17b415e80c9003a 0x246423e847f07b2 0xe1c0c8403b8006 0xf4410081710b4e) (w 0x4641938789017a 0x157c15781bd0986 0x246423e847f12b2 0x84c00d87610056)) (q (w 0x2374441803b11a6 0x9c42280c9057a 0x7c42f8039113a 0x100c01788ef0bda) (w 0x400e809b0006 0x5446858694807b 0x1dcc3568241005a 0xac1ab803d0ef6)))) (q (q (q (w 0x6c3b086eb0a7e 0x11f401d88d30426 0x2274089891908fe 0x32444188dd0072) (w 0x23bc00e85ed057a 0x26c0018403005e 0x9c422801f10be 0x136426b84c2805b)) (q (w 0x2fe435680f68077 0xec6508b730ef6 0xc43b0853f0056 0x17b415e80c90962) (w 0xc48c83d9003a 0x19fc197834c8063 0x1a5408c80e11a16 0x1bac01583570616))) (q (q (w 0x234c00d87610d92 0x246423f847d0062 0xb427f8039113a 0xaf401788ef0bda) (w 0x7c422885f0192 0x7404d84a3004e 0x220c46e80030806 0xe01488e90052)) (q (w 0x227400180fb1191 0x34c4000809b08b2 0xcc00dc02901f2 0x232200ec0290136) (w 0x1b2015c0011446 0x217c00380231a52 0xc00d802b0b1a 0x2322001c01d003e))))) (q (q (q (q (w 0x18c0ba40078002 0x371c22f81d30f5e 0x227408e88bd1b4e 0x17dc00388ad006a) (w 0x6e00188ef11e2 0x6c20180df0b79 0x6e000884511de 0x3784009858300dd)) (q (w 0x2244468631002e 0x19c24f80530602 0xd8c00a80748027 0x363c1d2835903d2) (w 0x1f9400285db0916 0x56000842507c6 0xc1400a82e511d1 0x5b4146800513aa))) (q (q (w 0x1fc3d782fd0fca 0x12dc22c83e3084a 0x6c302800709a6 0x22b408e88bd0bb6) (w 0x16000800311e2 0xacc2f585310041 0x2c0c48577009e 0x113422e8011001a)) (q (w 0x23a424585db000e 0x2274456801b006e 0x47445e88f1000a 0x2272002cd310006) (w 0x21140648cd10032 0x160138007000a 0x14469800f0b79 0x1e00188ad11e2)))) (q (q (q (w 0x22f4009811f0f11 0x1c45688f108b2 0x943c4400b8006 0x22f422f88ef0d86) (w 0x23240058165023a 0x23a4456800511e2 0x34c40018001000e 0x1400488d2800f)) (q (w 0xc08e88bd11e2 0x7cc02f814c8013 0x1bc030845d011e 0x2408c878900d2) (w 0x47445e88d311e2 0x44c3d78403049e 0x400380050032 0xa402380290006))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h12 h16 h20 h28 h36 h44 h58 h59 h64 h79 h92 h100 h110 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4026 u20 20),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1227,(R Z2167 u122 122),(R u121 Z3150 121)⟩,⟨⟨(R u1 Z417 1),Z4096,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1504,(R Z2404 u15 15),Z3519⟩,⟨(R u79 Z761 79),(R u101 (R u65 Z1703 65) 101),Z2648,Z3724⟩,⟨(R u21 Z1050 21),(R u101 Z1938 101),Z2851,Z3903⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4043,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1305,Z2221,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u12 Z473 12),Z4123,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1540,(R u79 Z2428 79),Z3570⟩,⟨(R u16 (R Z801 u15 15) 16),(R Z1760 u100 100),(R u37 (R u21 Z2710 21) 37),Z3778⟩,⟨(R u21 Z1085 21),(R u101 Z1988 101),(R Z2885 u64 64),Z3951⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4060,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1366 u28 28) u59 59),(R u110 (R u101 Z2311 101) 110),Z3323⟩,⟨⟨(R u12 Z515 12),Z4140,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1566,(R Z2563 u58 58),Z3619⟩,⟨Z921,(R u36 Z1819 36),Z2776,Z3825⟩,⟨(R u21 Z1144 21),(R u36 Z2030 36),(R u121 Z2937 121),Z3987⟩⟩,⟨⟨⟨Z288,Z4077,Z288,Z288⟩,(R u92 (R Z1441 u76 76) 92),(R u110 Z2372 110),Z3439⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4158,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,(R u79 Z1599 79),(R Z2615 u59 59),Z3675⟩,⟨Z980,(R u101 Z1895 101),Z2811,Z3873⟩,⟨(R Z1203 u20 20),(R u57 Z2080 57),(R u121 Z3040 121),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4030 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 Z1242 57),(R (R Z2191 u44 44) u59 59),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4100,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1513,Z2413,Z3525⟩,⟨(R (R u79 Z773 79) u80 80),(R u36 Z1724 36),Z2674,Z3755⟩,⟨(R u85 Z1062 85),Z1958,Z2856,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4047 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1313 u58 58),Z2255,Z3252⟩,⟨⟨Z479,Z4128,Z479,Z479⟩,Z1544,Z2466,Z3577⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1770 36),(R u101 (R u85 Z2736 85) 101),Z3784⟩,⟨(R u85 Z1107 85),(R u101 Z1998 101),(R Z2909 u128 128),Z3955⟩⟩,⟨⟨⟨Z139,Z4064,Z139,Z139⟩,(R u92 Z1373 92),(R u110 Z2356 110),Z3331⟩,⟨⟨(R u12 Z522 12),(R Z4145 u60 60),(R u12 Z522 12),(R u12 Z522 12)⟩,(R u79 Z1582 79),(R Z2588 u122 122),Z3652⟩,⟨Z927,(R u36 Z1834 36),Z2792,Z3829⟩,⟨(R u85 Z1158 85),Z2047,(R u121 Z2942 121),Z3992⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4083,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1449 21),(R u110 Z2376 110),Z3449⟩,⟨⟨(R (R Z642 u5 5) u15 15),(R Z4162 u60 60),(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,(R u16 Z1609 16),(R Z2620 u59 59),Z3696⟩,⟨Z985,Z1905,Z2815,Z3877⟩,⟨Z1215,(R u121 Z2102 121),(R (R Z3099 u122 122) u128 128),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4034,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u121 Z1265 121),Z2198,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4115,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1519,(R u79 Z2417 79),Z3547⟩,⟨(R u16 (R u12 Z788 12) 16),Z1729,Z2680,Z3760⟩,⟨(R u85 Z1069 85),(R u37 Z1969 37),Z2863,Z3942⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4051,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u92 Z1328 92),(R (R Z2274 u76 76) u100 100),(R Z3261 u128 128)⟩,⟨⟨Z495,Z4132,Z495,Z495⟩,Z1550,(R u57 Z2490 57),Z3593⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1775 36),Z2753,Z3791⟩,⟨Z1128,(R u36 Z2016 36),(R u57 Z2924 57),Z3959⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4069,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u92 Z1424 92),(R u110 Z2362 110),Z3341⟩,⟨⟨(R u79 Z551 79),Z4150,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1588,(R Z2593 u122 122),Z3658⟩,⟨Z953,(R (R u36 Z1843 36) u44 44),Z2796,Z3833⟩,⟨(R u85 Z1168 85),Z2057,(R u121 Z3026 121),Z3998⟩⟩,⟨⟨⟨Z353,Z4087,Z353,Z353⟩,(R u85 Z1484 85),Z2382,Z3488⟩,⟨⟨(R u79 Z648 79),(R Z4166 u60 60),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u92 Z1637 92),Z2639,Z3712⟩,⟨(R u92 Z1023 92),(R u37 Z1915 37),Z2837,Z3881⟩,⟨Z1219,(R (R (R Z2138 u44 44) u46 46) u58 58),(R u57 Z3112 57),(R Z4017 u20 20)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4039,Z35,Z35⟩,(R u121 Z1277 121),Z2217,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u12 Z463 12),Z4119,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1530,(R u79 Z2424 79),Z3564⟩,⟨(R u16 (R u12 Z794 12) 16),Z1756,Z2688,Z3769⟩,⟨(R u21 Z1080 21),Z1983,(R Z2881 u64 64),Z3946⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4056,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1358,(R Z2299 u46 46),Z3318⟩,⟨⟨(R Z506 u76 76),Z4136,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1557,Z2541,Z3610⟩,⟨Z903,Z1811,Z2767,Z3817⟩,⟨(R u21 Z1140 21),(R u36 Z2023 36),(R u57 Z2928 57),Z3983⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4073,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 Z1431 92),(R u110 Z2368 110),Z3432⟩,⟨⟨(R u79 Z557 79),Z4154,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u79 Z1595 79),Z2601,Z3665⟩,⟨(R Z959 u20 20),(R u101 Z1889 101),Z2802,Z3854⟩,⟨Z1182,(R u57 Z2067 57),(R u121 Z3036 121),Z4002⟩⟩,⟨⟨⟨(R Z403 u80 80),Z4091,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u85 Z1493 85),Z2388,Z3501⟩,⟨(R u110 Z706 110),(R u37 (R u1 Z1677 1) 37),Z2644,Z3718⟩,⟨(R u92 Z1033 92),(R u101 Z1934 101),Z2841,Z3885⟩,⟨Z1223,(R (R (R Z2143 u44 44) u46 46) u58 58),(R u121 Z3137 121),(R Z4021 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4027 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1228,Z2170,Z3155⟩,⟨⟨Z429,(R Z4097 u60 60),Z429,Z429⟩,Z1507,(R Z2406 u15 15),Z3521⟩,⟨(R u79 Z767 79),(R u101 (R u65 Z1704 65) 101),(R u36 Z2650 36),Z3733⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u110 (R u101 Z1939 101) 110),Z2852,Z3907⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4044,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1310 u28 28) u58 58),Z2222,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u12 Z474 12),Z4124,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1541,Z2435,Z3572⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1761 u100 100),(R u37 (R u21 Z2716 21) 37),Z3780⟩,⟨(R u21 Z1086 21),(R u101 Z1995 101),(R Z2906 u128 128),Z3952⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4061,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1367 u59 59),(R u101 Z2316 101),Z3325⟩,⟨⟨(R u12 Z516 12),Z4141,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1571,(R Z2565 u58 58),Z3620⟩,⟨Z922,(R u36 Z1822 36),Z2778,Z3826⟩,⟨Z1154,Z2035,(R u121 Z2939 121),Z3988⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4078,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u92 (R Z1444 u76 76) 92),(R u110 Z2373 110),Z3441⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4159,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,Z1601,(R Z2616 u59 59),Z3677⟩,⟨Z981,(R u101 Z1896 101),Z2812,Z3874⟩,⟨(R Z1205 u20 20),(R u121 Z2093 121),(R u121 Z3041 121),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4031 u20 20) u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 Z1245 57),(R (R Z2193 u44 44) u59 59),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4101,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1515,Z2414,Z3540⟩,⟨(R (R u79 Z774 79) u80 80),(R u36 Z1726 36),Z2675,Z3756⟩,⟨(R u85 Z1064 85),(R u37 Z1959 37),Z2858,Z3916⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4048,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1314 u28 28) u58 58),Z2261,(R Z3258 u128 128)⟩,⟨⟨Z484,Z4129,Z484,Z484⟩,Z1546,(R u110 Z2472 110),Z3578⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1771 36),(R u101 (R u85 Z2742 85) 101),Z3786⟩,⟨(R u85 Z1109 85),(R u101 Z2000 101),(R Z2910 u128 128),Z3956⟩⟩,⟨⟨⟨Z141,Z4065,Z141,Z141⟩,(R u92 Z1375 92),(R u110 Z2358 110),Z3333⟩,⟨⟨Z528,Z4146,Z528,Z528⟩,Z1583,(R Z2589 u122 122),Z3653⟩,⟨Z929,(R (R u36 Z1839 36) u44 44),Z2793,Z3830⟩,⟨(R u85 Z1159 85),Z2051,(R u121 Z2943 121),Z3995⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4084,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1461 21),(R u110 Z2377 110),Z3456⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4163,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,(R u16 Z1620 16),Z2626,Z3707⟩,⟨Z988,(R u37 Z1906 37),Z2823,Z3878⟩,⟨Z1216,(R u121 Z2106 121),Z3105,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4035,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1268 121),Z2201,(R u110 Z3192 110)⟩,⟨⟨Z455,Z4116,Z455,Z455⟩,Z1521,(R u79 Z2418 79),Z3550⟩,⟨(R u16 (R u12 Z789 12) 16),Z1732,Z2682,Z3762⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1970 37),Z2866,(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4052,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1339 u122 122),(R (R Z2275 u76 76) u100 100),(R Z3262 u128 128)⟩,⟨⟨Z503,Z4133,Z503,Z503⟩,Z1552,Z2511,Z3602⟩,⟨Z883,Z1785,Z2764,Z3792⟩,⟨(R u21 Z1130 21),(R u36 Z2017 36),(R u57 Z2925 57),Z3960⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4070,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u92 Z1425 92),(R u110 Z2365 110),Z3375⟩,⟨⟨Z554,(R Z4151 u60 60),Z554,Z554⟩,(R u79 Z1589 79),Z2594,Z3660⟩,⟨Z954,(R (R u36 Z1844 36) u44 44),Z2797,Z3835⟩,⟨(R u85 Z1170 85),(R Z2058 u100 100),(R u121 Z3027 121),Z3999⟩⟩,⟨⟨⟨(R Z400 u80 80),Z4088,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u85 Z1487 85),Z2383,Z3491⟩,⟨⟨(R Z669 u69 69),Z4167,(R Z669 u69 69),(R Z669 u69 69)⟩,(R (R Z1656 u80 80) u128 128),Z2641,Z3713⟩,⟨(R u92 Z1026 92),(R Z1931 u46 46),Z2838,Z3882⟩,⟨Z1220,(R (R (R Z2140 u44 44) u46 46) u58 58),(R u57 Z3117 57),(R Z4018 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4040,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1280 121),Z2218,Z3211⟩,⟨⟨Z469,Z4120,Z469,Z469⟩,Z1532,Z2425,Z3566⟩,⟨(R u16 (R u12 Z795 12) 16),Z1757,Z2691,Z3774⟩,⟨(R u21 Z1081 21),(R u101 Z1985 101),Z2882,Z3947⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4057,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1363 u28 28) u59 59),(R u110 (R u101 Z2304 101) 110),Z3319⟩,⟨⟨(R Z508 u76 76),Z4137,(R Z508 u76 76),(R Z508 u76 76)⟩,Z1558,Z2554,Z3613⟩,⟨(R Z904 u20 20),(R Z1813 u100 100),Z2768,Z3820⟩,⟨(R u21 Z1141 21),Z2025,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3984⟩⟩,⟨⟨⟨Z284,Z4074,Z284,Z284⟩,(R u92 Z1433 92),(R u110 Z2369 110),Z3433⟩,⟨⟨(R Z562 u76 76),Z4155,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u79 Z1596 79),Z2604,Z3666⟩,⟨Z969,(R u101 Z1890 101),Z2803,Z3861⟩,⟨Z1191,(R u57 Z2070 57),(R u121 Z3037 121),Z4004⟩⟩,⟨⟨⟨(R Z404 u80 80),Z4092,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1496,Z2390,Z3505⟩,⟨(R u110 Z707 110),(R u37 (R u1 Z1678 1) 37),Z2645,Z3719⟩,⟨(R u92 Z1035 92),(R u101 Z1935 101),Z2842,Z3886⟩,⟨Z1224,Z2152,(R u121 Z3138 121),(R Z4023 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4028 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1235,Z2181,Z3158⟩,⟨⟨(R u65 Z434 65),(R Z4098 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1511,Z2409,Z3522⟩,⟨(R (R u79 Z771 79) u80 80),Z1712,(R u36 Z2653 36),Z3752⟩,⟨(R u85 Z1060 85),(R u110 (R u101 Z1940 101) 110),Z2854,Z3908⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4045,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1311 u28 28) u58 58),Z2250,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u12 Z475 12),Z4125,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1542,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3574⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1762 u100 100),(R u37 (R u21 Z2719 21) 37),Z3782⟩,⟨(R u85 Z1103 85),(R u101 Z1996 101),(R Z2907 u128 128),Z3953⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4062 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 Z1369 92),(R u101 Z2320 101),Z3327⟩,⟨⟨(R u12 Z520 12),Z4142,(R u12 Z520 12),(R u12 Z520 12)⟩,(R Z1574 u15 15),(R Z2567 u58 58),Z3635⟩,⟨Z924,(R u36 Z1825 36),Z2790,Z3827⟩,⟨(R u85 Z1156 85),Z2045,(R u121 Z2940 121),Z3989⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4081,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u92 (R Z1446 u76 76) 92),(R u110 Z2374 110),Z3443⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4160,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1606,(R Z2618 u59 59),Z3680⟩,⟨Z982,(R u101 Z1898 101),Z2813,Z3875⟩,⟨Z1213,(R u121 Z2096 121),(R u92 Z3087 92),(R Z4011 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4032 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1248 57),(R (R Z2194 u44 44) u59 59),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4102,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1516,(R u79 Z2415 79),Z3545⟩,⟨(R (R u79 Z775 79) u80 80),(R u36 Z1727 36),Z2677,Z3758⟩,⟨(R u85 Z1065 85),(R u37 Z1960 37),Z2859,Z3917⟩⟩,⟨⟨⟨Z87,Z4049,Z87,Z87⟩,(R u92 Z1316 92),(R (R Z2271 u76 76) u100 100),(R Z3259 u128 128)⟩,⟨⟨Z491,(R Z4130 u60 60),Z491,Z491⟩,Z1548,(R (R Z2486 u80 80) u128 128),Z3579⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1773 36),(R u101 (R u85 Z2745 85) 101),Z3787⟩,⟨(R u85 Z1111 85),Z2009,(R Z2911 u128 128),Z3957⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4066,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1393,(R u110 Z2359 110),Z3337⟩,⟨⟨Z532,Z4147,Z532,Z532⟩,Z1586,(R Z2591 u122 122),Z3654⟩,⟨Z930,(R (R u36 Z1840 36) u44 44),Z2794,Z3831⟩,⟨(R u85 Z1166 85),Z2052,(R u121 Z2944 121),Z3996⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4085,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1470,(R u110 Z2379 110),Z3472⟩,⟨⟨(R u79 Z645 79),Z4164,(R u79 Z645 79),(R u79 Z645 79)⟩,(R (R Z1628 u28 28) u64 64),Z2630,Z3708⟩,⟨(R u92 Z1017 92),(R u37 Z1908 37),Z2824,Z3879⟩,⟨Z1217,Z2112,(R u57 Z3106 57),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4036,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1271 121),Z2205,Z3193⟩,⟨⟨Z459,Z4117,Z459,Z459⟩,Z1524,Z2420,Z3551⟩,⟨(R u16 (R u12 Z790 12) 16),Z1737,Z2684,Z3763⟩,⟨Z1076,(R u37 Z1971 37),Z2872,Z3944⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4054,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1341,(R u37 Z2287 37),Z3263⟩,⟨⟨Z504,Z4134,Z504,Z504⟩,Z1553,(R u121 Z2516 121),Z3603⟩,⟨Z900,Z1808,Z2765,Z3810⟩,⟨(R u21 Z1131 21),Z2019,(R u57 Z2926 57),(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z173,Z4071,Z173,Z173⟩,(R u92 Z1427 92),(R u110 Z2366 110),Z3403⟩,⟨⟨(R u79 Z555 79),Z4152,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u79 Z1591 79),Z2598,Z3661⟩,⟨Z956,(R u37 Z1875 37),Z2798,Z3840⟩,⟨(R u85 Z1171 85),(R Z2059 u100 100),(R u121 Z3028 121),Z4000⟩⟩,⟨⟨⟨(R Z401 u80 80),Z4089,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u85 Z1488 85),Z2385,Z3495⟩,⟨Z671,(R u37 (R u1 Z1666 1) 37),Z2642,Z3715⟩,⟨(R u92 Z1029 92),(R u101 Z1932 101),Z2839,Z3883⟩,⟨Z1221,(R (R Z2141 u44 44) u58 58),(R u57 Z3118 57),(R Z4019 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4041,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1282,Z2219,Z3227⟩,⟨⟨(R u12 Z471 12),(R Z4121 u60 60),(R u12 Z471 12),(R u12 Z471 12)⟩,Z1533,(R u79 Z2426 79),Z3568⟩,⟨(R u16 (R u12 Z796 12) 16),Z1758,(R Z2694 u100 100),Z3775⟩,⟨(R u21 Z1082 21),(R u101 Z1986 101),(R Z2883 u64 64),Z3948⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4058,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1364 u28 28) u59 59),(R u110 (R u101 Z2307 101) 110),Z3321⟩,⟨⟨(R Z511 u76 76),(R Z4138 u60 60),(R Z511 u76 76),(R Z511 u76 76)⟩,Z1560,Z2560,Z3614⟩,⟨(R Z906 u20 20),(R Z1814 u100 100),Z2770,Z3821⟩,⟨(R u21 Z1142 21),(R u36 Z2028 36),(R u121 Z2935 121),Z3985⟩⟩,⟨⟨⟨Z285,Z4075,Z285,Z285⟩,(R u92 Z1435 92),(R u110 Z2370 110),Z3436⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R Z4156 u60 60),(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,Z1597,Z2607,Z3668⟩,⟨Z971,(R u101 Z1891 101),Z2804,Z3866⟩,⟨Z1197,(R u57 Z2074 57),(R u121 Z3038 121),Z4007⟩⟩,⟨⟨⟨(R Z405 u80 80),Z4093,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1500,Z2394,Z3506⟩,⟨(R u110 Z717 110),(R u101 (R u65 Z1692 65) 101),Z2646,Z3721⟩,⟨Z1038,(R u110 (R u101 Z1936 101) 110),Z2849,(R Z3900 u20 20)⟩,⟨Z1225,(R u110 Z2154 110),(R u121 Z3143 121),(R Z4024 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4029 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1239 57),Z2188,Z3167⟩,⟨⟨(R u65 Z440 65),Z4099,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1512,Z2411,Z3524⟩,⟨(R (R u79 Z772 79) u80 80),(R u36 Z1723 36),(R u36 Z2659 36),Z3753⟩,⟨(R u85 Z1061 85),(R u101 Z1941 101),Z2855,Z3909⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4046,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1312 u28 28) u58 58),Z2252,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z478,Z4126,Z478,Z478⟩,Z1543,(R u110 Z2462 110),Z3575⟩,⟨(R u21 (R u1 Z847 1) 21),Z1765,(R u37 (R u21 Z2720 21) 37),Z3783⟩,⟨(R u85 Z1106 85),(R u101 Z1997 101),Z2908,Z3954⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4063,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 Z1372 92),(R u101 Z2322 101),Z3328⟩,⟨⟨(R u12 Z521 12),Z4144,(R u12 Z521 12),(R u12 Z521 12)⟩,(R Z1577 u15 15),Z2583,Z3641⟩,⟨Z925,(R u36 Z1828 36),Z2791,Z3828⟩,⟨(R u85 Z1157 85),Z2046,(R u121 Z2941 121),Z3991⟩⟩,⟨⟨⟨Z333,Z4082,Z333,Z333⟩,Z1447,(R u110 Z2375 110),Z3445⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4161,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1608,(R Z2619 u59 59),Z3689⟩,⟨Z983,(R u101 (R Z1904 u69 69) 101),Z2814,Z3876⟩,⟨Z1214,(R u121 Z2100 121),(R u92 Z3098 92),(R Z4012 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4033 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 Z1251 57),(R (R Z2195 u44 44) u59 59),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u65 Z449 65),Z4114,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1518,Z2416,Z3546⟩,⟨(R u79 Z776 79),(R u36 Z1728 36),Z2678,Z3759⟩,⟨(R u85 Z1066 85),(R u37 Z1961 37),Z2862,Z3941⟩⟩,⟨⟨⟨Z88,Z4050,Z88,Z88⟩,(R u92 Z1325 92),(R (R Z2273 u76 76) u100 100),(R Z3260 u128 128)⟩,⟨⟨Z492,Z4131,Z492,Z492⟩,Z1549,Z2488,Z3591⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1774 36),(R u101 (R u85 Z2746 85) 101),Z3789⟩,⟨(R u85 Z1112 85),Z2011,(R u57 Z2923 57),(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4068,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u92 Z1422 92),(R u110 Z2361 110),Z3339⟩,⟨⟨(R u79 Z550 79),Z4149,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u79 Z1587 79),(R Z2592 u122 122),Z3656⟩,⟨Z936,(R (R u36 Z1842 36) u44 44),Z2795,Z3832⟩,⟨(R u85 Z1167 85),Z2053,(R (R u121 Z2945 121) u122 122),Z3997⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4086,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1482 85),(R u110 Z2380 110),Z3473⟩,⟨⟨(R u79 Z647 79),(R Z4165 u60 60),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u92 Z1633 92),Z2636,Z3710⟩,⟨(R u92 Z1020 92),(R u37 Z1911 37),Z2829,Z3880⟩,⟨Z1218,Z2117,(R u57 Z3111 57),Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4037,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u121 Z1274 121),Z2211,(R u110 Z3204 110)⟩,⟨⟨(R u12 Z462 12),Z4118,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1529,(R u79 Z2421 79),Z3563⟩,⟨(R u16 Z792 16),Z1755,Z2686,Z3764⟩,⟨(R u21 Z1079 21),(R u37 Z1974 37),(R Z2880 u64 64),Z3945⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4055,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1352,(R u37 Z2290 37),Z3317⟩,⟨⟨Z505,Z4135,Z505,Z505⟩,Z1554,Z2537,Z3608⟩,⟨Z901,Z1810,Z2766,Z3816⟩,⟨(R u21 Z1133 21),(R u36 Z2022 36),(R u57 Z2927 57),(R Z3982 u20 20)⟩⟩,⟨⟨⟨Z179,Z4072,Z179,Z179⟩,(R u92 Z1429 92),(R u110 Z2367 110),Z3417⟩,⟨⟨(R u79 Z556 79),Z4153,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1592,Z2600,Z3663⟩,⟨(R Z957 u20 20),(R u37 (R Z1888 u5 5) 37),Z2800,Z3841⟩,⟨Z1180,Z2064,(R u121 Z3029 121),Z4001⟩⟩,⟨⟨⟨Z402,Z4090,Z402,Z402⟩,(R u85 Z1490 85),Z2387,Z3500⟩,⟨(R Z696 u46 46),(R u37 (R u1 Z1672 1) 37),Z2643,Z3716⟩,⟨(R u92 Z1030 92),(R u110 (R u101 Z1933 101) 110),Z2840,Z3884⟩,⟨Z1222,(R (R Z2142 u46 46) u58 58),(R u121 Z3132 121),(R Z4020 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4042,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1288,Z2220,Z3231⟩,⟨⟨(R u12 Z472 12),Z4122,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1536,(R u79 Z2427 79),Z3569⟩,⟨(R u16 Z797 16),(R Z1759 u100 100),(R Z2696 u100 100),Z3776⟩,⟨(R u21 Z1083 21),(R u101 Z1987 101),(R Z2884 u64 64),Z3950⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4059,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1365 u28 28) u59 59),(R u110 (R u101 Z2310 101) 110),Z3322⟩,⟨⟨Z512,Z4139,Z512,Z512⟩,Z1562,(R Z2562 u58 58),Z3615⟩,⟨Z920,(R Z1815 u100 100),Z2771,Z3823⟩,⟨(R u21 Z1143 21),(R u36 Z2029 36),(R u121 Z2936 121),Z3986⟩⟩,⟨⟨⟨Z287,(R Z4076 u60 60),Z287,Z287⟩,(R u92 Z1438 92),(R u110 Z2371 110),Z3437⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R Z4157 u60 60),(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,(R u79 Z1598 79),Z2613,Z3670⟩,⟨Z972,(R u101 Z1894 101),Z2806,Z3868⟩,⟨Z1202,(R u57 Z2076 57),(R u121 Z3039 121),Z4008⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4095,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1501,Z2399,Z3517⟩,⟨(R Z718 u80 80),(R u101 (R u65 Z1698 65) 101),Z2647,Z3722⟩,⟨(R u21 Z1044 21),(R u101 Z1937 101),Z2850,Z3901⟩,⟨Z1226,(R u110 Z2161 110),(R u121 Z3144 121),(R Z4025 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
