import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s2721028 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12080930868) (lf 155653) (lf 155653)) (lf 3154436111) (lf 14027432081) (lf 8255135803)) (node (node (lf 13758734477) (lf 15436636262) (lf 13758734477) (lf 13758734477)) (lf 3422871575) (lf 12839492374438441861196) (lf 3260675)) (node (lf 18143619768341) (lf 12953575611) (lf 130307497681061) (lf 3350935)) (node (lf 10773348923200854310916) (lf 1712325) (lf 140203773452463) (lf 3309929))) (node (node (node (lf 4630683653) (lf 16912769148) (lf 4630683653) (lf 4630683653)) (lf 35737416622097) (lf 1744981) (lf 14020088513050138345532)) (node (node (lf 7674638247921714299016) (lf 139652204838996) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 136901614182553) (lf 53332690034775) (lf 3358995)) (node (lf 12684845197) (lf 141300197744817) (lf 13208364209916567142438) (lf 3342663)) (node (lf 6912532487) (lf 1925339) (lf 1007715) (lf 3449251))) (node (node (node (lf 4764917767) (lf 17047027838) (lf 4764917767) (lf 4764917767)) (lf 12953460905) (lf 14967038151) (lf 1720444884026638398)) (node (node (lf 46732801155093) (lf 126459138850916) (lf 46732801155093) (lf 46732801155093)) (lf 68723839311925) (lf 140202699579599) (lf 3227941)) (node (lf 999887088542466190) (lf 1728707) (lf 1958123) (lf 3539285)) (node (lf 828759099802173576) (lf 15906611405) (lf 2056419) (lf 3506559))) (node (node (node (lf 92919001325703) (lf 116561118134336) (lf 92919001325703) (lf 92919001325703)) (lf 1387141674136125476) (lf 1794139) (lf 17249067201)) (node (node (lf 117110136283269) (lf 16913465468) (lf 117110136283269) (lf 117110136283269)) (lf 139101174472877) (lf 106993846205060452603936802) (lf 3326257)) (node (lf 15101075617) (lf 56630151012359) (lf 139104127393965) (lf 3195235)) (node (lf 7315234853) (lf 14966972559) (lf 16443416757) (lf 105563317338136)))) (node (node (node (node (lf 1597573) (lf 14227767331) (lf 1597573) (lf 1597573)) (lf 91277957943850287122137102) (lf 15101206673) (lf 16980598971)) (node (node (lf 9731956871) (lf 16912449603) (lf 9731956871) (lf 9731956871)) (lf 170427658059798) (lf 14832853205) (lf 3416479)) (node (lf 1261025489527685128) (lf 17114341567) (lf 1099004218327990436) (lf 3473729)) (node (lf 99517145063557) (lf 647245) (lf 16040960209) (lf 3162479))) (node (node (node (lf 10000375941) (lf 12886278208) (lf 10000375941) (lf 10000375941)) (lf 97318524493969) (lf 1531274456545771540) (lf 9445872513900345131228)) (node (node (lf 1204243) (lf 14362173526) (lf 1204243) (lf 1204243)) (lf 4228358203) (lf 69825498701903) (lf 3277079)) (node (lf 846764701211852940) (lf 7121298999747529801888) (lf 1071983720075411622) (lf 3260747)) (node (lf 127004935774343) (lf 6241787981) (lf 811059) (lf 3309947))) (node (node (node (lf 10134610055) (lf 116560312827956) (lf 10134610055) (lf 10134610055)) (lf 434227) (lf 1843415) (lf 9445881521099733975230)) (node (node (lf 10268876947) (lf 139653278580836) (lf 10268876947) (lf 10268876947)) (lf 11658900736126696767532) (lf 9371954918371161194702) (lf 3309863)) (node (lf 1318945) (lf 55531042021381) (lf 68726792429645) (lf 3473751)) (node (lf 10994736881380318609442) (lf 5436465223) (lf 1859763) (lf 98965710602256))) (node (node (node (lf 9731907717) (lf 126456722931776) (lf 9731907717) (lf 9731907717)) (lf 1387141674136010772) (lf 14967087323) (lf 17249050849)) (node (lf 1677910023) (lf 16980091061) (lf 57731139264549) (lf 3506485)) (node (lf 303139) (lf 14430101703) (lf 69826438291503) (lf 3424613)) (node (lf 15906250925) (lf 53331750412305) (lf 17114783975) (lf 117657945423896)))) (node (node (node (node (lf 1335443) (lf 15033172003) (lf 1335443) (lf 1335443)) (lf 12819226791) (lf 5704933395) (lf 2072701)) (node (node (lf 13892706439) (lf 117661971955796) (lf 13892706439) (lf 13892706439)) (lf 106115288703129) (lf 15101305037) (lf 3383707)) (node (lf 1269787) (lf 1581121) (lf 61029942616135) (lf 3178821)) (node (lf 125906229502117) (lf 1695949) (lf 17248919729) (lf 3342703))) (node (node (node (lf 13221666949) (lf 14362673238) (lf 13221666949) (lf 13221666949)) (lf 11879702673) (lf 121510330671253) (lf 9335178535360133824700)) (node (node (lf 10403111059) (lf 139652339056726) (lf 10403111059) (lf 10403111059)) (lf 12819341499) (lf 12913288357382577635406) (lf 3490073)) (node (lf 990895282450497676) (lf 9445602264933327044768) (lf 197919140266084) (lf 3211601)) (node (lf 92919941079177) (lf 5167947789) (lf 2056437) (lf 3416479))) (node (node (node (lf 13355901063) (lf 126455917625396) (lf 13355901063) (lf 13355901063)) (lf 417811) (lf 2040021) (lf 141304359002361)) (node (node (lf 117110136283283) (lf 138553901154406) (lf 117110136283283) (lf 117110136283283)) (lf 139101174472891) (lf 1585320401457348688) (lf 3260715)) (node (lf 53330676293649) (lf 15369609413) (lf 16980484325) (lf 3211615)) (node (lf 1925307) (lf 7449731143) (lf 16712114405) (lf 126453501706256))) (node (node (node (lf 10268844169) (lf 138551351017536) (lf 10268844169) (lf 10268844169)) (lf 134702322458773) (lf 1810525) (lf 17249018049)) (node (lf 5838659591) (lf 4362592315) (lf 59930430971973) (lf 3424567)) (node (lf 1351843) (lf 14430036103) (lf 13503584176538449985582) (lf 3359079)) (node (lf 15906349229) (lf 1712335) (lf 17249018041) (lf 10201423896)))) (node (node (node (node (lf 1409359877) (lf 1925283) (lf 1409359877) (lf 1409359877)) (lf 16040583343) (lf 14295916691) (lf 68726792364093)) (node (node (lf 44533509398537) (lf 14227955796) (lf 44533509398537) (lf 44533509398537)) (lf 136901614280857) (lf 16980353237) (lf 3293455)) (node (lf 1532059) (lf 1441187619047702560) (lf 61029808136231) (lf 3342661)) (node (lf 8412526040113556504708) (lf 1695939) (lf 130857723101360) (lf 3424627))) (node (node (node (lf 1543577607) (lf 1376363) (lf 1543577607) (lf 1543577607)) (lf 106114751766673) (lf 1540282755446358086) (lf 69826438225983)) (node (node (lf 46730922074131) (lf 15772418144) (lf 46730922074131) (lf 46730922074131)) (lf 35738222026805) (lf 15101321423) (lf 3244315)) (node (lf 14966595739) (lf 680003) (lf 909419) (lf 3391829)) (node (lf 6789194545579406164104) (lf 15906513101) (lf 2056439) (lf 3359103))) (node (node (node (lf 13745036271623) (lf 138550545711156) (lf 13745036271623) (lf 13745036271623)) (lf 1482805) (lf 1843353) (lf 17249067257)) (node (node (lf 99516071190661) (lf 16912449643) (lf 99516071190661) (lf 99516071190661)) (lf 106115557138605) (lf 15101321437) (lf 3457327)) (node (lf 1843361) (lf 125908377182341) (lf 16980484269) (lf 3440993)) (node (lf 4094042157) (lf 14966972615) (lf 16980549845) (lf 10200834072))) (node (node (node (lf 11611021453) (lf 14362001475) (lf 11611021453) (lf 11611021453)) (lf 9002839869819446395028) (lf 53332555767885) (lf 3187075)) (node (lf 14429642899) (lf 69823350956079) (lf 13134568226422340206628) (lf 3391803)) (node (lf 1351717) (lf 8486466157489704943750) (lf 17114718415) (lf 3506535)) (node (lf 3288719399) (lf 15101206733) (lf 8389615707) (lf 139648178307096))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12885426211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449468967) (lf 1843409) (lf 114248139091603012690067514)) (node (node (lf 918828891648401540) (lf 1925187) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228177943) (lf 139103322218715) (lf 3293443)) (node (lf 10330320810210796666888) (lf 140200686117051) (lf 1099008066820260036) (lf 3375425)) (node (lf 99517413531813) (lf 1613961) (lf 140203773255855) (lf 3342697))) (node (node (node (lf 4630814725) (lf 17046683683) (lf 4630814725) (lf 4630814725)) (lf 35737416605713) (lf 51132995510293) (lf 1711436585126035516)) (node (node (lf 7674638256168252850316) (lf 123159664394326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 864792845361676440) (lf 69825498701915) (lf 3391763)) (node (lf 14832607393) (lf 106115557171377) (lf 131407143297191) (lf 3162443)) (node (lf 10847144907794593103878) (lf 1053962173398220994) (lf 1007699) (lf 3187075))) (node (node (node (lf 4765048839) (lf 105565196386356) (lf 4765048839) (lf 4765048839)) (lf 11879653521) (lf 9076798001593970114710) (lf 14093884496544365527102)) (node (node (lf 46732801122309) (lf 15772450916) (lf 46732801122309) (lf 46732801122309)) (lf 68723839311917) (lf 14967038159) (lf 3309861)) (node (lf 999903581619568790) (lf 1859779) (lf 1925347) (lf 3359063)) (node (lf 828759099802157192) (lf 14832738445) (lf 2056403) (lf 3539327))) (node (node (node (lf 10268778631) (lf 117660629778496) (lf 10268778631) (lf 10268778631)) (lf 1387141674136125460) (lf 6376104027) (lf 17249050873)) (node (node (lf 1237015) (lf 17047683198) (lf 1237015) (lf 1237015)) (lf 16980123837) (lf 15504023779) (lf 3375413)) (node (lf 12953329817) (lf 56630687883271) (lf 9298226494919463764140) (lf 3309923)) (node (lf 7315365933) (lf 16040714383) (lf 17114800375) (lf 10201096216)))) (node (node (node (node (lf 1204359) (lf 14228414548) (lf 1204359) (lf 1204359)) (lf 11879702695) (lf 1728595) (lf 17114816731)) (node (node (lf 11745239183) (lf 16913031292) (lf 11745239183) (lf 11745239183)) (lf 170428463366166) (lf 16980353243) (lf 3449251)) (node (lf 1261025489527668744) (lf 17114325179) (lf 1099008066820014244) (lf 3506497)) (node (lf 125906229469349) (lf 745549) (lf 17248936145) (lf 3211631))) (node (node (node (lf 11074117765) (lf 1376323) (lf 11074117765) (lf 11074117765)) (lf 11879702697) (lf 1531270608053633044) (lf 9445872513900345131196)) (node (node (lf 1543675923) (lf 15772336214) (lf 1543675923) (lf 1543675923)) (lf 4094124083) (lf 69825364451415) (lf 3375385)) (node (lf 990879889287708812) (lf 9445602264933595545776) (lf 1108012517094375590) (lf 3293515)) (node (lf 783718705347707014) (lf 7315529805) (lf 679987) (lf 3342715))) (node (node (node (lf 11208351879) (lf 117659824472116) (lf 11208351879) (lf 11208351879)) (lf 3959857203) (lf 2040023) (lf 9445881521099197104318)) (node (node (lf 99516071190675) (lf 15435915366) (lf 99516071190675) (lf 99516071190675)) (lf 11658900734477227950124) (lf 1843297) (lf 3162411)) (node (lf 35736342700049) (lf 11953868503918561476612) (lf 68726792429613) (lf 3490135)) (node (lf 1532077) (lf 6376005711) (lf 1728691) (lf 13087408144))) (node (node (node (lf 92919001325701) (lf 12885778496) (lf 92919001325701) (lf 92919001325701)) (lf 101716973625493) (lf 14832853147) (lf 17249050817)) (node (lf 47830433718279) (lf 16980091053) (lf 59930162520133) (lf 3522869)) (node (lf 319523) (lf 15503843527) (lf 69826438094895) (lf 3457381)) (node (lf 12684992677) (lf 53331750395921) (lf 17114783959) (lf 123155503644696)))) (node (node (node (node (lf 1597587) (lf 15033720928) (lf 1597587) (lf 1597587)) (lf 11745419407) (lf 6107619411) (lf 68727732019293)) (node (node (lf 13892968591) (lf 123159530176596) (lf 13892968591) (lf 13892968591)) (lf 136902151184565) (lf 16980386013) (lf 3178761)) (node (lf 155037179535378) (lf 35738356260913) (lf 61029942616103) (lf 3227973)) (node (lf 125906229436549) (lf 1679555) (lf 17248690353) (lf 3482023))) (node (node (node (lf 13221798021) (lf 15033761888) (lf 13221798021) (lf 13221798021)) (lf 106114751766697) (lf 9003002017000365523092) (lf 9445872510601273245884)) (node (node (lf 7748434236364146507923) (lf 125359358771296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819325083) (lf 140202833862875) (lf 3522841)) (node (lf 990895282853150860) (lf 9445602263833815416992) (lf 24160051302) (lf 3244369)) (node (lf 101716705222823) (lf 7315628109) (lf 2007267) (lf 3441021))) (node (node (node (lf 13356032135) (lf 12080472116) (lf 13356032135) (lf 13356032135)) (lf 12550840499) (lf 1745049) (lf 17249067261)) (node (node (lf 10268876933) (lf 139653412798566) (lf 10268876933) (lf 10268876933)) (lf 12685107381) (lf 1585320401457348640) (lf 3309867)) (node (lf 1319065) (lf 15369674949) (lf 15906676941) (lf 3318163)) (node (lf 1053944579064430754) (lf 7449862223) (lf 16712114389) (lf 16644177936))) (node (node (node (lf 11342585993) (lf 139650862661696) (lf 11342585993) (lf 11342585993)) (lf 6936804533563976614036) (lf 53332555817045) (lf 17248821441)) (node (lf 10256777027746147745798) (lf 69823350956091) (lf 57731139018789) (lf 3473719)) (node (lf 1368227) (lf 15503777927) (lf 17114718439) (lf 3408231)) (node (lf 15906218125) (lf 14027448465) (lf 1153058410315284664) (lf 15771828248)))) (node (node (node (node (lf 2483101701) (lf 2031651) (lf 2483101701) (lf 2483101701)) (lf 16040452239) (lf 14698602707) (lf 1711436586065690716)) (node (node (lf 82209907429036952849072140) (lf 15772319828) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 106115288604825) (lf 16980353229) (lf 3326223)) (node (lf 1794203) (lf 11806208975238779502624) (lf 13208364209916567371846) (lf 3211591)) (node (lf 1368103) (lf 1794255) (lf 1153052362329948336) (lf 3506547))) (node (node (node (lf 2617319431) (lf 1925288) (lf 2617319431) (lf 2617319431)) (lf 12953460909) (lf 1540282755446358038) (lf 1720444884832075870)) (node (node (lf 46732801122323) (lf 16644833376) (lf 46732801122323) (lf 46732801122323)) (lf 68723839311931) (lf 17114603743) (lf 3277083)) (node (lf 10805764239) (lf 811075) (lf 876643) (lf 3424597)) (node (lf 828759099802173604) (lf 14832738501) (lf 2023651) (lf 3383707))) (node (node (node (lf 13745036271621) (lf 139650057355316) (lf 13745036271621) (lf 13745036271621)) (lf 33538661834773) (lf 16711950489) (lf 141304358969569)) (node (node (lf 12147925125) (lf 16913358972) (lf 12147925125) (lf 12147925125)) (lf 12953559221) (lf 9445746397716005126304) (lf 3178801)) (node (lf 10805780625) (lf 8412670172895966150788) (lf 15906480301) (lf 3490145)) (node (lf 7315267629) (lf 16040714439) (lf 16980549813) (lf 10939990040))) (node (node (node (lf 13758505101) (lf 14362894422) (lf 13758505101) (lf 13758505101)) (lf 9002857884217955877012) (lf 68725987057749) (lf 3195139)) (node (lf 14429642887) (lf 8523341883) (lf 13134550210374361710628) (lf 3178813)) (node (lf 55528894341157) (lf 1630405) (lf 17114718383) (lf 3539303)) (node (lf 4228259887) (lf 1712333) (lf 8389615675) (lf 1376291))))) (node (node (node (node (node (lf 1106053) (lf 12886237248) (lf 1106053) (lf 1106053)) (lf 4228243471) (lf 15101206673) (lf 17114833147)) (node (node (lf 25839664226311) (lf 2031683) (lf 25839664226311) (lf 25839664226311)) (lf 170428463464486) (lf 15101305051) (lf 3326211)) (node (lf 1261025489527685140) (lf 12953575599) (lf 1099008066820260004) (lf 3408193)) (node (lf 95119098552453) (lf 1712265) (lf 9372022478413690945710) (lf 3309933))) (node (node (node (lf 10000343173) (lf 17046986878) (lf 10000343173) (lf 10000343173)) (lf 1369121227842879504) (lf 1531274456545771588) (lf 141304224522429)) (node (node (lf 7674638256168252850312) (lf 125358687682646) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1116994424494424216) (lf 53332690001999) (lf 3522835)) (node (lf 12684796045) (lf 141300197728441) (lf 1108016365720846534) (lf 3195211)) (node (lf 96218610196615) (lf 1679437) (lf 1007667) (lf 3219847))) (node (node (node (lf 10134560903) (lf 12080144436) (lf 10134560903) (lf 10134560903)) (lf 12953460881) (lf 1761493) (lf 9445881521099734106334)) (node (node (lf 10182836929063844724740) (lf 16644866148) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 68723570810925) (lf 17114587351) (lf 3326245)) (node (lf 999903581619568782) (lf 1613893) (lf 2056427) (lf 3408215)) (node (lf 385069) (lf 15906480269) (lf 2056371) (lf 83572547584016))) (node (node (node (lf 11342520455) (lf 123158187999296) (lf 11342520455) (lf 11342520455)) (lf 1387137825643986964) (lf 8255152219) (lf 141304224751841)) (node (node (lf 1677910035) (lf 139654889193596) (lf 1677910035) (lf 1677910035)) (lf 12685058221) (lf 1876069) (lf 3391797)) (node (lf 12953329809) (lf 12027664488512300269574) (lf 1957999) (lf 3375461)) (node (lf 11879686309) (lf 8781650092566125265038) (lf 16712130791) (lf 13087473688)))) (node (node (node (node (lf 1335431) (lf 14362001443) (lf 1335431) (lf 1335431)) (lf 12819243183) (lf 5839167571) (lf 17114816699)) (node (node (lf 13892722831) (lf 17046683715) (lf 13892722831) (lf 13892722831)) (lf 1396149972701069334) (lf 139103322218709) (lf 3514795)) (node (lf 12416393367) (lf 17114325167) (lf 1892455) (lf 3522881)) (node (lf 125905424130181) (lf 745551) (lf 17248936113) (lf 3285391))) (node (node (node (lf 13221601413) (lf 1597608) (lf 13221601413) (lf 13221601413)) (lf 106114751783057) (lf 12544200348022960848916) (lf 9445872513900345000124)) (node (node (lf 82814444134824463330082835) (lf 16644751446) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8254890043) (lf 69825364418639) (lf 3408153)) (node (lf 990895282853200020) (lf 9445602264933595545760) (lf 1108016365720617126) (lf 3342667)) (node (lf 1035923583015338118) (lf 6241755205) (lf 1666398938913718322) (lf 3375485))) (node (node (node (lf 13355835527) (lf 123157382692916) (lf 13355835527) (lf 13355835527)) (lf 3557187603) (lf 1761433) (lf 9445881518900173848766)) (node (node (lf 12147925139) (lf 15772467302) (lf 12147925139) (lf 12147925139)) (lf 106115557187765) (lf 53332690051153) (lf 3195179)) (node (lf 53328528744465) (lf 11953940561512599404548) (lf 13429720636300764741676) (lf 3539287)) (node (lf 1925293) (lf 7449747535) (lf 9224480056518695862450) (lf 117657408552976))) (node (node (node (lf 11342520453) (lf 15772155968) (lf 11342520453) (lf 11342520453)) (lf 134702591025317) (lf 14967070875) (lf 141304224555201)) (node (lf 5838675991) (lf 9298023808194401697964) (lf 59930162520101) (lf 3359031)) (node (lf 417827) (lf 13893165191) (lf 13503584176538450182222) (lf 3506533)) (node (lf 11611185293) (lf 1513254010252525584) (lf 16577781975) (lf 125354526933016)))) (node (node (node (node (lf 873787397950718084) (lf 15436374118) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040452263) (lf 5839151123) (lf 68727732019261)) (node (node (lf 927837190414786694) (lf 125358553464916) (lf 927837190414786694) (lf 927837190414786694)) (lf 101716973658265) (lf 139103053717709) (lf 3227913)) (node (lf 155037179789339) (lf 35738356260897) (lf 57731273252903) (lf 3260741)) (node (lf 6641602578041397330052) (lf 1794253) (lf 140753462198480) (lf 3359091))) (node (node (node (lf 7231862348606289805445) (lf 15302197348) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318390276241) (lf 1761367) (lf 2089087)) (node (node (lf 1220629) (lf 126458870415456) (lf 1220629) (lf 1220629)) (lf 9224227824150620029082) (lf 15101321435) (lf 3162395)) (node (lf 10805797007) (lf 565315) (lf 24160051300) (lf 3342673)) (node (lf 101716168335497) (lf 14027432133) (lf 2007251) (lf 3506557))) (node (node (node (lf 7305658333200028598407) (lf 15772057652) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12148170899) (lf 16711852185) (lf 141304359002337)) (node (node (lf 12147957909) (lf 2031723) (lf 12147957909) (lf 12147957909)) (lf 139100906021045) (lf 1585320401457250336) (lf 3326251)) (node (lf 1319057) (lf 14295801989) (lf 15906676909) (lf 3375457)) (node (lf 1417261) (lf 14027448519) (lf 16712114357) (lf 138548129792016))) (node (node (node (lf 11342651529) (lf 14227767363) (lf 11342651529) (lf 11342651529)) (lf 9002857885867424759972) (lf 68725987057755) (lf 9482770506747171569856)) (node (lf 10268893331) (lf 4362592303) (lf 59930162274341) (lf 3506487)) (node (lf 1466531) (lf 127008023109831) (lf 16040911055) (lf 3424615)) (node (lf 8707709976289488437388) (lf 15101206735) (lf 2056315) (lf 16644243480)))) (node (node (node (node (lf 4630585349) (lf 2031779) (lf 4630585349) (lf 4630585349)) (lf 8781505959783715618958) (lf 14430134419) (lf 1711436586065690684)) (node (node (lf 82209907429036952849055752) (lf 16644735060) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 136902151184553) (lf 9298167940976811344076) (lf 3457297)) (node (lf 12550627475) (lf 1441187619047604256) (lf 13208364209916567371814) (lf 3227975)) (node (lf 3154436103) (lf 1925327) (lf 140753461969072) (lf 3539315))) (node (node (node (lf 4764803079) (lf 2031784) (lf 4764803079) (lf 4764803079)) (lf 11879686289) (lf 1540278906820018198) (lf 1720444884832075838)) (node (node (lf 29138736029701) (lf 138553498501216) (lf 29138736029701) (lf 29138736029701)) (lf 68723570860085) (lf 14967070935) (lf 3326235)) (node (lf 14966841499) (lf 1614019) (lf 1007723) (lf 3473749)) (node (lf 792726454291169416) (lf 15906480325) (lf 2023635) (lf 3408255))) (node (node (node (lf 1188959098322862084) (lf 12885450816) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 29140480991253) (lf 2039961) (lf 141304358969537)) (node (node (lf 14295408773) (lf 17046683755) (lf 14295408773) (lf 14295408773)) (lf 139101174472885) (lf 1859683) (lf 3211569)) (node (lf 12953329817) (lf 1630279) (lf 139104127590605) (lf 3514795)) (node (lf 4094009381) (lf 13893165199) (lf 16443547861) (lf 11275534360))) (node (node (node (lf 112711552868493) (lf 15033172035) (lf 112711552868493) (lf 112711552868493)) (lf 9002857885867424645268) (lf 68725987057741) (lf 3227907)) (node (lf 963853893275631750) (lf 8523341871) (lf 13134568224772871192612) (lf 3277117)) (node (lf 55528894275589) (lf 1712327) (lf 16040714415) (lf 3211625)) (node (lf 7449485359) (lf 14027432081) (lf 8523833435) (lf 1376419))))) (node (node (node (node (node (lf 1335429) (lf 1597603) (lf 1335429) (lf 1335429)) (lf 7449600047) (lf 1712273) (lf 16980599003)) (node (node (lf 1216014783430647814) (lf 2031811) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 170428463464470) (lf 139103053766869) (lf 3350935)) (node (lf 1261021641035644936) (lf 140200686117039) (lf 1062975421309026468) (lf 3440961)) (node (lf 125905692598437) (lf 114362498449544) (lf 17248936173) (lf 3342701))) (node (node (node (lf 11074084997) (lf 12080971828) (lf 11074084997) (lf 11074084997)) (lf 106114751783081) (lf 12544200348022960848916) (lf 139104127525053)) (node (node (lf 7674638256168252833928) (lf 126458199326806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1116998273120665752) (lf 69825498701911) (lf 3178773)) (node (lf 14832607373) (lf 141300197728433) (lf 1108016365720846502) (lf 3244363)) (node (lf 127005338443943) (lf 5436448837) (lf 811091) (lf 3277179))) (node (node (node (lf 11208302727) (lf 13087703092) (lf 11208302727) (lf 11208302727)) (lf 1466419) (lf 16711868629) (lf 9445881521099734106302)) (node (node (lf 10182981044251920580612) (lf 138553766936676) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 11658630518499585720364) (lf 17114587343) (lf 3211559)) (node (lf 999903581619536014) (lf 55531042086981) (lf 1941613) (lf 3424599)) (node (lf 876591) (lf 1695823) (lf 1859795) (lf 10939924496))) (node (node (node (lf 92918464454789) (lf 125357211287616) (lf 92918464454789) (lf 92918464454789)) (lf 11363464594523139899412) (lf 6376087635) (lf 141304224751809)) (node (lf 47830433718291) (lf 139100905971885) (lf 59930430972003) (lf 3424565)) (node (lf 15101075617) (lf 12027736546106338197510) (lf 69826438291535) (lf 3391845)) (node (lf 12685025453) (lf 1712209) (lf 16712130775) (lf 116558433779736)))) (node (node (node (node (lf 1597575) (lf 14362632278) (lf 1597575) (lf 1597575)) (lf 16040468655) (lf 6107603027) (lf 16846119099)) (node (node (lf 11745222791) (lf 17047249022) (lf 11745222791) (lf 11745222791)) (lf 106115288703145) (lf 139103322218701) (lf 3547567)) (node (lf 6789122479188201341064) (lf 1144019871287689390) (lf 57731273482279) (lf 3547567)) (node (lf 99517413499013) (lf 12175328519692063703106) (lf 17248919761) (lf 3309935))) (node (node (node (lf 11074183301) (lf 14228455508) (lf 11074183301) (lf 11074183301)) (lf 12953460911) (lf 1531274456545656852) (lf 9445872513899808129212)) (node (node (lf 10134659219) (lf 138552827412566) (lf 10134659219) (lf 10134659219)) (lf 94905178124558541550665754) (lf 12913288357932669026382) (lf 3424537)) (node (lf 990895282853200012) (lf 9445602264933595480224) (lf 197919140266084) (lf 3178833)) (node (lf 101716168335525) (lf 7315497029) (lf 2023669) (lf 3391869))) (node (node (node (lf 11208417415) (lf 125356405981236) (lf 11208417415) (lf 11208417415)) (lf 483379) (lf 1843413) (lf 9408965512754617893054)) (node (node (lf 14295408787) (lf 16644882534) (lf 14295408787) (lf 14295408787)) (lf 12953559227) (lf 53332690051105) (lf 3244331)) (node (lf 53330676293657) (lf 14295867589) (lf 13429788191944845393964) (lf 3277149)) (node (lf 1925295) (lf 6375989319) (lf 16980582645) (lf 123154966773776))) (node (node (node (lf 92919001391241) (lf 16644571200) (lf 92919001391241) (lf 92919001391241)) (lf 134702859460773) (lf 9224371956933029675162) (lf 17249018081)) (node (lf 5838659603) (lf 1564735) (lf 55531981545509) (lf 3408183)) (node (lf 811043) (lf 15503909063) (lf 13503516619794991923246) (lf 3539301)) (node (lf 15906218149) (lf 15101206735) (lf 16712130745) (lf 126454038577176)))) (node (node (node (node (lf 1089541) (lf 1335403) (lf 1089541) (lf 1089541)) (lf 12819226767) (lf 14698586323) (lf 68727731888189)) (node (node (lf 44532435656713) (lf 126458065109076) (lf 44532435656713) (lf 44532435656713)) (lf 136901614280873) (lf 14832804045) (lf 3326217)) (node (lf 1269907) (lf 1441187619047702576) (lf 56631493189671) (lf 3293509)) (node (lf 8412490009117514285188) (lf 1925325) (lf 140753462198448) (lf 3391859))) (node (node (node (lf 1105927) (lf 15436415078) (lf 1105927) (lf 1105927)) (lf 11879686313) (lf 52232641372183) (lf 69827243532351)) (node (node (lf 29138736029715) (lf 15033262176) (lf 29138736029715) (lf 29138736029715)) (lf 1548349) (lf 140202833862863) (lf 3195163)) (node (lf 12819112091) (lf 581699) (lf 893035) (lf 3375445)) (node (lf 101716705222821) (lf 14832771277) (lf 2007219) (lf 3539325))) (node (node (node (lf 1122313) (lf 16644472884) (lf 1122313) (lf 1122313)) (lf 12550824083) (lf 2040033) (lf 141304359002305)) (node (node (lf 14295441557) (lf 2031851) (lf 14295441557) (lf 14295441557)) (lf 16980091067) (lf 1585320401323032608) (lf 3359023)) (node (lf 1581217) (lf 15369543813) (lf 16980484301) (lf 3408225)) (node (lf 3288703013) (lf 16040730831) (lf 16980549861) (lf 139647641436176))) (node (node (node (lf 9731940485) (lf 14228676692) (lf 9731940485) (lf 9731940485)) (lf 9002857885867424759956) (lf 68725718605909) (lf 3162371)) (node (lf 10268893319) (lf 8523358271) (lf 13134568226422340206660) (lf 3522871)) (node (lf 1859747) (lf 127008023044231) (lf 16040911023) (lf 3457383)) (node (lf 1433647) (lf 14027448465) (lf 8523849851) (lf 138548666662936)))) (node (node (node (node (lf 2483200005) (lf 16912449571) (lf 2483200005) (lf 2483200005)) (lf 1450033) (lf 14698569875) (lf 1711436586065559612)) (node (node (lf 6493974569610265067656) (lf 138552693194836) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 136902151184537) (lf 1826911) (lf 3522833)) (node (lf 14698111123) (lf 1441187618913386528) (lf 13208337187768711561254) (lf 3293511)) (node (lf 6912598055) (lf 1794243) (lf 140753327751344) (lf 3252619))) (node (node (node (lf 2617434119) (lf 16912810108) (lf 2617434119) (lf 2617434119)) (lf 106114751733905) (lf 1540282755446259734) (lf 1720444884831944766)) (node (node (lf 46730922074117) (lf 139653010145376) (lf 46730922074117) (lf 46730922074117)) (lf 35738221977645) (lf 17114587355) (lf 3178789)) (node (lf 855771900466610318) (lf 1630403) (lf 1941739) (lf 3490133)) (node (lf 828755251310133384) (lf 13758931085) (lf 2023603) (lf 3441023))) (node (node (node (lf 9731907719) (lf 13087801408) (lf 9731907719) (lf 9731907719)) (lf 33538661720085) (lf 1117015867253227672) (lf 17249067233)) (node (node (lf 14295670933) (lf 17047576702) (lf 14295670933) (lf 14295670933)) (lf 12953559213) (lf 6913040483) (lf 3309873)) (node (lf 12953329809) (lf 56630687948871) (lf 139104127590573) (lf 3539297)) (node (lf 3020201997) (lf 16040845519) (lf 16443547829) (lf 98966247473176))) (node (node (node (lf 13758472325) (lf 15033983072) (lf 13758472325) (lf 13758472325)) (lf 4228276263) (lf 68725718556749) (lf 3252619)) (node (lf 1253401) (lf 11732696719620923932718) (lf 13134568226422339960868) (lf 3277119)) (node (lf 10773132750418740527108) (lf 1630345) (lf 140203773452495) (lf 3228009)) (node (lf 4228243495) (lf 15101206733) (lf 8523833403) (lf 12080021539))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10e2301c53d0c05 0x1d62473c35f094a 0x134c3acc6af0f42 0x23a6060847b020a) (w 0x9ce13985b704f9 0x63e06d818f05ca 0x9f606d818904e5 0x10ea475c5f70c7d)) (q (w 0x168c21248ed881a 0xc1c0e948ef8c36 0x168c31f43038606 0x23c63d88766860f) (w 0x1aac3488743087d 0x20a47ac10911e7 0x16c431748f7877e 0x304131462f8c66))) (q (q (w 0x1eec3a146338492 0x23ee3dd86ec91f3 0x41414388fd8d56 0x240606088ff8492) (w 0x1d5c481c7b10f5d 0x134c483c61b120b 0x242e2a4847d1213 0x141e28385b30a15)) (q (w 0x19dc33c86bf0301 0x86c04a450b8006 0x243e0768104921b 0xa1a488c8f90d55) (w 0x1bd4489c63f0b4a 0x1d2c345868d0f7e 0x16ac21d49158e8e 0x24661248286922f)))) (q (q (q (w 0x246e2ec86050c51 0x1ee248ec40d0851 0x24863d6891f8f76 0x248e43782a11051) (w 0x24962ea85db11c1 0x249e333866510c9 0xc06180830503a5 0x2122494c4df0a35)) (q (w 0x2182495c85708a2 0x2272496c86f08a2 0x1f9a497c45d08a6 0x24bc3fa893188a2) (w 0x117422c88ba9267 0x1fd422b87ea926b 0x18b249cc935126f 0x1cda49dc6050cae))) (q (q (w 0x24fe3a1893d8f76 0x250645d816110dd 0x250e34887950b59 0x248a4a2c7b10e09) (w 0x19444384947853e 0x199c43949498cba 0x1c924a4c94911ca 0xa6c41e494b8f4a)) (q (w 0x18b2491c923128e 0x1eec3aa49478c0a 0x13544a7c7b9129b 0xa5414c883c92a3) (w 0x254e18681d28533 0x109a4aac7a10dcd 0xdc402a4427881a 0x238c32b886e92af))))) (q (q (q (q (w 0x1d224acc94911c2 0x1b8a4adc7770f26 0x1ec439c495d91f6 0x9924b0c75712bf) (w 0x1d0a4b1c6890dca 0x1bb4142494d929a 0x259e4a6843892cb 0x1d5434887b90c81)) (q (w 0x25ae3ae875a92d3 0x2514372496d8e16 0x1f8414e87f492df 0x18ea4b8c9230fba) (w 0x1ed430f49738bee 0x25de3d0873a92eb 0x1cfc34686e904c9 0x25ee2d1863a92f3))) (q (q (w 0x25924bec7a30df5 0x1ec43ab49658d22 0x8cc0c181c292ff 0x260e2fb863c9303) (w 0xa6441382a110ad 0x1a34385831c930b 0x2626302862a930f 0x1d6e26b89870eb5)) (q (w 0x60c0c588c303a5 0xbdc31f498782e2 0x251a4c6c5f71317 0x1e9435b498f8caa) (w 0x2646381831c8d6f 0x18f44c9c7b90d22 0x265e47d8702932b 0x9da4ccc153027d)))) (q (q (q (w 0x54c087499b8b7e 0x267e11981d2933b 0xa124d0c45d10ad 0xcca100c2050402) (w 0x92413249a38482 0x178c2f388b0934b 0x17542e78858934f 0x26ae2a8862e9353)) (q (w 0x22724d6c9970639 0x165a4d7c5cf0bb2 0x62c13a49b18482 0x1b4c3a9872a9367) (w 0x74a4dac1c9071e 0x9da4dbc5410af6 0x90419549b984aa 0x26f61b880149377))) (q (q (w 0x18b24dfc18304e5 0x270e2ed89c185ba 0x27160ae83090661 0x1b524e3c2b70c59) (w 0x10e236ac1c90d0e 0x176c31649c9860e 0x18240e949cb85d2 0x273e3d886e4939b)) (q (w 0x221e40e88870029 0x274624d85570c5d 0x274e39f875d0dd1 0x9244eac9790855) (w 0x276622e88ac93af 0x1e4c39e49db889a 0x13ec21589dd8ed6 0x264e4c9864093bf)))))) (q (q (q (q (q (w 0x17ca4f0c75d0e7d 0x17ca4f1c5e30ca2 0xcfc4de49e5852e 0x279e12081c2937b) (w 0x27a60b88173037d 0x18fa3b8c7bb0ee1 0x122c1d149eb8bfa 0x27be2d5842a93db)) (q (w 0x702369c6d30391 0xf6c2c249f18352 0x27ce1de859487b7 0x167a4fac5650c81) (w 0x10ea4fbc559046e 0x9040e049f9860e 0x27f64cb831893f7 0x27fe34886ed0511))) (q (q (w 0x1eca500c2630dc6 0x1e843d9495592aa 0x28164aa861e9407 0x187c14288fb0f59) (w 0xa12503c5f705ee 0x82c1944a0985ee 0x27f41424a0b8422 0x25143d74a0d85ee)) (q (w 0x1322507c319128b 0x51c09f83d908da 0x28461a9850888db 0x98a307c60f0b99) (w 0x1d2c4e44a138b56 0x1bd4345868d0f7e 0xbdc25382850de2 0x28563d087469393)))) (q (q (q (w 0x262c50bc4390f7e 0x129c4e485a50b56 0x286630286449393 0x1bc63df87a10de1) (w 0x19f250dc63f050a 0xc3678a1d8f3e 0xb5417381d2943f 0xc50e87269443)) (q (w 0x151c30e4a1d871e 0x241e48384d09447 0x289634487af0c3d 0x982513c9050c3d) (w 0x1e7c3934a298492 0x28b625384389457 0x28be08d848b08dd 0xc72518c55d0a05))) (q (q (w 0x9241424a3385ee 0xb5c17581d2946b 0x27b624d89ec946f 0xc3a51cc94f0c7d) (w 0xace0a381410566 0x70a342c6870d09 0xa5c0c585050b22 0x10942d384f68d0f)) (q (w 0x1d9e34487390ece 0x1eb251dc96b09a1 0x1d743a54a3d91f2 0x26e2520c6f5147f) (w 0x9f400a89b9819a 0x29162fa863e9487 0x134c30f831511d5 0x1a2c3aa87ad0f7e))))) (q (q (q (q (w 0x10e43a187470d22 0x129c2fb847b148f 0x198c3f087f90fee 0x1fa420686710cb2) (w 0x11443f3835d06de 0x17dc2068a469493 0xdbc3f44a4788f6 0x293617b8a349497)) (q (w 0x18241d1856103a5 0x28dc317862d0c0e 0x55c197456193da 0x69c15182e313db) (w 0x5cc2b082110416 0x16522b0c2590fe6 0x11ec2fb861b0a8e 0xdac1be85610fee))) (q (q (w 0x148c2f2833f0be6 0x1d0c34887ad1492 0x10341ae84a70872 0x16b22b0c4510fce) (w 0x10a4212825b09d6 0x11ec2fb861f0c36 0x173c2e887f70fda 0x1a443d687370ac2)) (q (w 0x1d1434487970e86 0x10341ae84a70872 0x1f822b0c4510fce 0x17542f982931392) (w 0x17941ae85610fbe 0x187a2b0ca490336 0x25fc3724a4f8bee 0x241648284d692ff)))) (q (q (q (w 0x15863fc85611495 0x292e2d884c50c89 0x1a4416087ad0c3d 0xa5c37689710fbe) (w 0xbbc10881ab050a 0x292c2f984410c9a 0x168c2d5840d0fd2 0x11ec029819b02e6)) (q (w 0x294e1be859c94a3 0x17cc2918a558366 0x295e3ee8a490bca 0x1d2c34686f51469) (w 0x1fa252cc2ef0872 0x66c1ae8a591496 0x1f7c22887e714a2 0x1914323849f0baa))) (q (q (w 0x15842f28a570b62 0xc62525c5231492 0x1f7a528c4d312da 0x6ac2068a59052e) (w 0x110424f82110fd2 0x18142f986450c8e 0x66c0b9835d0b9e 0x292c3fb4a5780a6)) (q (w 0x1f9c524856114ae 0x158629185e508a2 0x10344b3c96709a5 0xa74421884b029e) (w 0xd742f98441052e 0xa2a524c49f08f6 0x10e43a5868d0dea 0xd74425840d01da))))))) (q (q (q (q (q (q (w 0x175426282ef093e 0x6ac0cd85e51492 0x292e02981730422 0x1a4437682ef1469) (w 0xdfc0e14a578e6e 0x218c181829d0466 0x18cc13282c102f2 0xa1437686910dc6)) (q (w 0x10a42d5840d1156 0x304177847b14ae 0x8440d58a4b098a 0x292e029819b02e6) (w 0x6ac151820b13d9 0x218a4f6c25902e6 0xb044f6829d0872 0x1ba41248263056e))) (q (q (w 0x1cfc348868d0e86 0x27b606084290e6e 0xb04269897f04c5 0x25fe060847b029e) (w 0x25fc431829d1061 0x11ec4f685ab081a 0x27b6206843892ff 0x29240d5820b0b39)) (q (w 0x17cc220837d12fe 0x127c52586470b62 0x14c0b985e506ba 0x187a4bfc5610a46) (w 0x25bc18c4a0f941e 0x1bb451a496f84c6 0x212a524c7ad0d22 0xe8a525ca4906de)))) (q (q (q (w 0x16742cb83d50ab6 0x295e0d983d5867e 0x8442f981ab03a6 0x15142d8860b0c1a) (w 0x17944bf86450c9a 0x25fe291805302e6 0x134a52cc55b0b29 0x7a42ca4a27944e)) (q (w 0x11043224a5b8b3a 0x158a220c5f30b62 0x17ca52ec59514b6 0x16c430581d314ae) (w 0x14c0b981ab0a8a 0x74c52c83a294af 0x17cc2e9837d1136 0xf6425f8a530366))) (q (q (w 0x6ac1858a570c8a 0x14c0b9833f0422 0x82c0d981aa94af 0x16c42f98a5314b3) (w 0x14c0b98a570c8e 0x25fe4bf85230bca 0x224252bc60d03a5 0xb045064a5f88a2)) (q (w 0x218c530c249029e 0x6ac14b829d1096 0x20c2531c19b02e6 0x22c45318a65834e) (w 0x29041444a6780a6 0x3b4124843f14d3 0xd74536c4a714d7 0x20ba537c8271082))))) (q (q (q (q (w 0x29ac4214a7188a2 0x2282539c4a71392 0xa745398a7588a2 0xd745338a71052e) (w 0x29844304a678336 0x66c14b829d1092 0x1ace34786b294e7 0x111c4508a73105d)) (q (w 0x299e4bf856114ce 0xc02539c19b14c1 0x55c199833105be 0xc04167832c94ef) (w 0x29dc53cc23303a6 0x5cc0d38a7b82ae 0x29cc430882f1136 0x17cc2e985d51092))) (q (q (w 0x17cc2e988a10bca 0x25fc2b085e514ce 0x29ce0ab8a7894cf 0x29cc421814f1465) (w 0x21543d786890e0a 0xdf42ca4a73843e 0x11ec539861b0a8e 0x151c2cb4a738bee)) (q (w 0x272417b8a4a94f3 0x29e430d8a771086 0x66c0b9835d14e6 0x21540d3847b0a46) (w 0x298a525c5f70baa 0x210c4e48a7386de 0x66c1ae8a4b053a 0x216c2ea81a700a6)))) (q (q (q (w 0xf9c26b4a4b8baa 0x1ebc344859d0eae 0x29e42fb814f0c36 0xa740d9885b1086) (w 0x179452585f3052e 0x2792525c47b0a46 0x25dc3d949e58baa 0xd1430d842f14fb)) (q (w 0x29fe28285090a8e 0x1bb414480ed14e5 0x14c0cd87ad0d22 0x29cc53c861a94e7) (w 0x17cc23d85230bee 0x10a2539c2490bca 0x1ecc39f861f0b46 0x1b9c374868b0d1a))) (q (q (w 0x21cc160863314f3 0x69c23d8a731503 0x6cc14e8a4b0182 0x22a2539c5e50be6) (w 0x19fc36781c906de 0xbf407480030cfa 0x5a40118a490512 0x98c13282c5057a)) (q (w 0xcd42d5840d0822 0x1b9c39d842f0852 0x1ecc348868b0dda 0xcb2541c0c10f5a) (w 0xdbc531886302ae 0x1a44376828505de 0x14c27a82650dc6 0x10bc0cd8249034e)))))) (q (q (q (q (q (w 0x11ec0608429081a 0x230c14e8a7a94c7 0x19f40014a7b90ce 0x1b3c19c867d8cfe) (w 0x13b40be81c90b5a 0xbf407280e902d2 0x1ba4142828904ca 0x1a4434686ed0f2a)) (q (w 0x29ec53187370e7e 0x3040d381730492 0xaf416282b714c2 0x2a0c30d85370c3e) (w 0x19fe2fb847b0336 0x18ca39fc5471361 0x1b9c1958795856e 0x1ecc524868b05de))) (q (q (w 0x1cdc17789648dcf 0x168c15b84290656 0x11ec373861b0c46 0x90439f82490182) (w 0x292c291819b053a 0x29cc2e8867f1502 0x19fe23d8a4b0182 0x16ac345873b0851)) (q (w 0x29e430f82630f66 0x1cee2e885028dcf 0x165c2ce83b90ac5 0x1cfe08c81428773) (w 0x294a4b2c2b70c3d 0x299c33f81ab0416 0x148c029817312fe 0xb04373467f8ac2)))) (q (q (q (w 0x151c2cc497f8182 0x135c30d83e71363 0x292623d87550f5a 0xc72525c3af0c35) (w 0x29263818a49043e 0x1bda529c0b5085d 0x95400a46f78d1e 0x74a530c27704fa)) (q (w 0xb941698a63834e 0x29ce338884294cf 0x269253dc119025d 0x1a3c37549a58182) (w 0x1bae50f81c88d1f 0x98a50fc5470c35 0x304540c5a514f2 0x7224bfc97f0582))) (q (q (w 0x29f421446cf8d9e 0x186a542c61b1507 0x1cdc3d684290b46 0x16942d58a84950f) (w 0x2a2e2d084f69513 0x290a393c727071d 0xb4c0e94a8d85b6 0xa5c5308a8f85ca)) (q (w 0x2a464a2862294c3 0x1094549c5a30c3d 0x2a5634487390f5e 0x2a5e32c866311c9) (w 0x12fc54cc11b08dd 0xa5c41f4a9b8c16 0x299e533883e953b 0x2a7e37287b10d59))))) (q (q (q (q (w 0x17ca550c0c104c9 0x2a8e2e78667053a 0x26b617b89ad1411 0x2824552c5a51315) (w 0x1bb634886ed0f72 0x1412553c1190569 0x257c3564aa98abe 0x2ab623c84249557)) (q (w 0x19de33c86770005 0x20fa33cc2971485 0x1ce42144a43853a 0x282c0d54aaf8d12) (w 0x53c43882db151a 0x9da505c1730292 0x282c08280b514ce 0x91c54e88db02e6))) (q (q (w 0x1a3435586f50512 0x10f43a1874b0d22 0x66c1ae833f01da 0x22bc2b0840d00a6) (w 0x23e43714a0b86de 0x243c488843c94cf 0x53c488c40d01da 0x2164060835d153b)) (q (w 0x15841b788af1416 0x2ac452188709563 0x66c53689489487 0x290c54e85e50be6) (w 0xd7450588590182 0x282e1b788af0ac2 0x924521ca690879 0x282c4d48ab181da)))) (q (q (q (w 0x66c1ae88af081a 0x291a505c36f0ac2 0x19c44314a47894e 0x11ec4258ab392fe) (w 0x10345584ab58baa 0x272432c885a9563 0x175455a8ab114e6 0x26d2539c19b06ba)) (q (w 0x186c30f853703c6 0x5b42d2824f05ea 0xcd425284a1074e 0x134c26b82890516) (w 0x1d543d686f5084a 0x1d2c348868d0e6e 0x11ec076843d0e86 0x295a55ac14f081a))) (q (q (w 0xd7455a4a578a8a 0x2aac0824ab58336 0x2aac2144ab78852 0x16944b282769573) (w 0x10a414480b5048e 0x1a3439b87ad0dea 0x10f43a1874b0d22 0x21cc42d829301da)) (q (w 0x29cc0cd8ab50cb2 0x1a361ae847b081a 0x15bc163897d0f11 0xaa429b8207079a) (w 0x186c475863b03c6 0x1eb43df84d10c3e 0x1d1c348868b0eaa 0x129c5238a2d0e86)))))))) (q (q (q (q (q (q (q (w 0x14341ae868d0bee 0x193a345c40d08f6 0x2ac4345468d897e 0x2aca345c19b06ba) (w 0xdbc33f868b08f6 0x5cc54646918ac2 0x23ec5244743852e 0x218c45882f71412)) (q (w 0x1d1e431814f0cb2 0x1e262fb86591161 0x87c45887051465 0x1ce42cc86590d12) (w 0x16ac54484290a8e 0x218c0a787890e8e 0x66c19f837d0e86 0x29cc23d852300a6))) (q (q (w 0x19fc34586911096 0x20c42b0836f1416 0xdbc505867f0d16 0x29840d547398ac2) (w 0xd14212474382e6 0x2d453287428e8f 0x22ac348884b0e72 0x14c19f8a730d16)) (q (w 0x282c33f836f0ac2 0x1a460608a9c8d17 0x1c1c357c7a10d5d 0x1d0e18e81050e73) (w 0x191a3c4c6630d15 0x5cc52c497d8c0a 0x29262068a2c9417 0x167252cc2ef0515)))) (q (q (q (w 0x148c1be80531416 0x173c2f287890be6 0x2794414468b8d16 0x29863458a708f13) (w 0x272424f8a191141 0x1144496892b14d6 0x66c1ae8a61052e 0x17cc34585610a46)) (q (w 0x297a530c5cf0bca 0x29863458a6106de 0x25f42238a6f1061 0xa4c0d58211105e) (w 0x17942f98a611546 0x148c029819b02e6 0x6ae2e7868b0ac2 0x2724530c36f1121))) (q (q (w 0x1944450819b06ba 0x1a2c0d5866710c2 0xd6428441ab88a2 0x27262d5843c86b3) (w 0xc7c532c7390211 0x17dc17b8a0e94df 0x69c5478678941f 0x20bc33cc5d502e6)) (q (w 0x114444d8053067e 0x19644504a738d16 0x15840cd835d14da 0x227c33f8a731092) (w 0x1a2c53081ab0d16 0x158608b812c8357 0x19fe13185a50c3d 0x1a2634486e50f5e))))) (q (q (q (q (w 0x6aa345c7a30d69 0x253426a41ab88a2 0x129c42046b5887e 0xc2c32746e59062) (w 0x1ed4374867e8f5f 0x25364b684d68cff 0x4b20d5c45d0355 0x2d4214496d8236)) (q (w 0x13e44ee842894c3 0xe3c4a5875094db 0x18343d744b18962 0x25610980948f5f) (w 0xa344a5ca410879 0x29ce22b8832851b 0x151430583d514ad 0x98a546c1731513))) (q (q (w 0x265c1454a9d92ba 0x12ec3224aa3863a 0x29cc0d38a8d1563 0x148c2f281ab1416) (w 0x29ac4264ab380a6 0x2acc3f58ab59146 0x66c5468645093e 0x27940298a0b06ba)) (q (w 0x148c0d58a73034e 0x2a243224a8d8bca 0x69c5468173098a 0x14c2f28a0b14e6) (w 0x24e2505c1ab0a46 0x191424f8457156a 0x17cc22085b10baa 0xd742f2819b1416)))) (q (q (q (w 0x22fa220c1ab0a46 0x1174220852388ae 0x6ac29144418356 0x2a2622888929417) (w 0x92450081ab0182 0x194445e819b0582 0x196c0d5865d10ca 0x2132500c4411416)) (q (w 0xcfc0768a010cf2 0x6ac41988b900a6 0x24e42208a0b0cb6 0x282c32d88a30356) (w 0x11061b781ab0882 0x19e628d85a10c85 0x1efa500c08b0149 0x19bc2f94a0b8f42))) (q (q (w 0x138c2954a8d8bca 0x280c3b44ab38bca 0x23b449f84288ed3 0xb3c16f81d29407) (w 0x2aee25d8648956b 0x187a55ccab90205 0x256c21e4a839506 0x26d255fc521157b)) (q (w 0x147a560c5670ad2 0x1de428f4ac38b4e 0xa343a585a90eba 0x29f4310474b887a) (w 0x10b61a38549085a 0x1dd2310c9dd09ed 0x24f43dc49dd9416 0xccc11d83008f73)))))) (q (q (q (q (q (w 0x1e4c3bb493d865a 0x1dae3c9876a8eef 0xc02505c0d504e5 0x2b1619683330472) (w 0x2b1e0cd835d0a55 0x10f2564c40b0879 0xd7428f4ac39586 0x2b36249862c9597)) (q (w 0x96012802704e5 0x186a013c5510c55 0x191a567c42514fa 0x172413a4ad18b82) (w 0x172413c4ad38b66 0x100c2ce4ad58b66 0x1a16342800295af 0x29256cc5e90a4d))) (q (q (w 0x100c2cf4adb8112 0x2b7e26f851c95bb 0x4ca386c70f0e19 0xc04198402b8056) (w 0x1e843ba4ae182c2 0x154c1a885028eeb 0xb8416881d295c7 0x2b9e271852495cb)) (q (w 0x295a501c40d1405 0x2ba632686490af6 0x17d414382ef0c91 0x28ac3894aeb8b4a) (w 0x2ba2515c34d071e 0x17a42b987af12a6 0xb6411d833292a7 0x74c185864895db)))) (q (q (q (w 0x16e43264aef94ae 0xf8c486464b8c96 0xb601688f68c9b 0x161204ac04b0129) (w 0xcfc1bc45858a82 0xd6e19e835a86f3 0x158a0d6c1730359 0x5c40cb45638a7e)) (q (w 0x6560b88194832f 0xf6a0ccc1710331 0x14dc2a743db8a82 0x153629b854c8a9f) (w 0xd320d1c16b0345 0xcdc1b2434d866a 0xd9e19b836686cb 0x15c20bfc16902fd))) (q (q (w 0xcd41a545718a72 0x15b629c856c8697 0x13822b7c5390add 0x5a40c044e18a76) (w 0x23de03289f08303 0x2842486c28f1301 0x175c55449818bba 0xd662ee835893e3)) (q (w 0x2b121eac1cd07a9 0x11fc2164a1182be 0x2aa629c8ac0885b 0x142a343c5d50d0d) (w 0x1a0c001450b82d2 0x19ee33d80028d07 0x2b2001c6810005 0x1a8c05646818d42))))) (q (q (q (q (w 0x2b635280ac8d43 0x722351c6cb0391 0x1b440e446a58d9a 0x1b2e36b82088393) (w 0xaba104c6d90411 0x1c8c1c742af8df2 0x1b46392838e8d9b 0xe3a36bc729071d)) (q (w 0x1cb41c746d98e56 0x1be63b084e0871f 0x16b2270c76309c1 0x1e642d647238f2e) (w 0x1ca63ce85ac8e4b 0x180a2d6c79b0b59 0x1eac301472b8f4e 0x180e3d486028e5b))) (q (q (w 0x1b2a340c7bb0d01 0x1ec435046cb8f76 0xabe3d882ae8d43 0x1a72391c7b10e45) (w 0x1e4c104469d8f26 0x1c963d087248413 0x1a7a358c75d0d61 0x1c3c056469f8e1e)) (q (w 0x1a8e3d186a2815b 0x19ea366c7a30d99 0x1e94352467b8f4a 0x1b463d286d08d4b) (w 0x1a5237cc7a50df1 0x1e7c36046958f3e 0x1c3e3cf87128d83 0x1dfa389c79f0e39)))) (q (q (q (w 0x1e3438a471d8f3e 0xe3c680028e2b 0x1b5a0e4c78d0391 0x1d4c34c46d78f1a) (w 0x1c5e3a987168d33 0x1a0a38fc7530e3d 0x1d4c36c46838ea6 0x1a6e380869a8db3)) (q (w 0x1af2362c7010d89 0x1c0434b46bd8e02 0x1b8638086e08d2f 0x521ccc3990029) (w 0xcf400a43418682 0xcfe19f8014867b 0x521a1c3430029 0xe7c00a43938726))) (q (q (w 0x1c064168014873f 0x523a9c8770029 0x222c00a475d90be 0x1d8e44780148ec3) (w 0x523bfc87b0029 0x1f9400a478d9102 0x1e5e43f80148f27 0x523ccc8470029)) (q (w 0x4c1d140158f96 0x1e6e40383a28027 0xe8a004c0090745 0x20643cd400f801e) (w 0xd0e0bb83428747 0x1be2270c16f09c1 0x1ff438046f982de 0x1d4e40587528e03))))))) (q (q (q (q (q (q (w 0x1d823aec8050eb9 0x20943b147619042 0x1dfe407877e8ec7 0x1e4a3c6c8150f19) (w 0x204c3cb47938fb6 0x1e6640087988f2f 0x221a00ac7c70029 0x235c004800f0026)) (q (w 0x1e7637b82868f37 0x95413c479f8f86 0x245447647a18316 0x1e9612382868f47) (w 0x186a017c02f04e9 0x23c448184f90b42 0x10442078a1c8f4f 0x1eae555842e8f53))) (q (q (w 0x169c139817909f5 0x23c42178425016a 0x27bc13147b192be 0x27323ddc9cf12be) (w 0x7a6317862d03d2 0x1922373ca810dcd 0x8b40e947c78c0a 0x39433e42398472)) (q (w 0x1f9617783288f97 0x2a9a403c4a313d5 0x93c375481984a6 0x12f420d8a2e905b) (w 0x3e405948478c0e 0x33408b8255083a 0x217e4a784d2883b 0x21de23984a3100e)))) (q (q (q (w 0x39443dc251050d 0x2206239842490ff 0x222e23984a309a5 0x1c8a447c5eb0f8d) (w 0xc1c21449cd89de 0x1d5c3aa895f123e 0x234051430789a6 0xb2c0e486fc93d7)) (q (w 0x1314184888e8597 0xf04316488f8cae 0x130c25e879a93df 0x28be2d282848987) (w 0x2a0603b8069014d 0xcba02fc05f15b5 0xfcc0534ac18612 0x1dc034800907e7))) (q (q (w 0x1f2e07487ca80d3 0x1d5437b891f1225 0x11ec26b49138ebe 0x14f430e88d8958b) (w 0x1bec1634adb8a6e 0xbfc0e486fe858f 0xbbc19742ff8552 0x1bfe29e861a8df7)) (q (w 0x193a578c5fb0c3d 0x17c4434af38bd6 0x3ec4434af59502 0x7f431e4af781f2) (w 0xcd42124af983f6 0x28bc57c4afb8672 0x2b02517c1fb03f2 0x1b343974ac18cc2))))) (q (q (q (q (w 0x194c50c46cd87da 0x1b86370838e8e5f 0x2bf60fd81f90515 0x188a37fc5370dfd) (w 0xd1c3b34aff83b2 0xaec57847678a92 0x2c060ab8ac095e3 0x2b7a581c0410a3d)) (q (w 0x42a582c1fd03f2 0xd1c3d44b07817e 0x2c2657d8429085e 0xf4e1e783d30a35) (w 0xa1a581c03f1605 0x15cc2ce4b0b8b52 0xe341c583ec961b 0x2c462ac8300961f))) (q (q (w 0x2c4e29e85390c75 0x149258ac3b309ed 0x2c662b98b1786de 0x18a258dc407070d) (w 0xf3431d4b1d8a8e 0xc6258fc4a909aa 0x13b44a14b2185e6 0x2a2c30e46138c26)) (q (w 0x2c8e019833c9517 0x9ea0cbc559032d 0x76c57f4b25816a 0x2c9e358810495ff) (w 0x2ca61c383bf06b5 0x2c8a595c0df0865 0x17fc31e4b2382e2 0xb9c2ac8988965b)))) (q (q (q (w 0x2a041ad42e78bb6 0x251e3298946965f 0x4c19f4b318bb6 0x2ba411d832e9667) (w 0x2cd6330830902ae 0x1baa59bc7910add 0x2c442cf46eb8586 0x15cc2934b11865e)) (q (w 0x2c8615d8b209673 0x1dfa59dc65305cd 0x22ac0098009001e 0x2bd60aa8af4967b) (w 0x251657889451641 0x109259fc5c10c9d 0x1c1c18c4b41881e 0x1ce40854b438d5e))) (q (q (w 0x126c245879a8e73 0x2d1e3048630968b 0x23ec48f8aa5050d 0x19841818ae8954b) (w 0x186c3b484f69693 0x2c423b4c549074e 0x19ac122840702be 0x2c462b2863a82bf)) (q (w 0x286053813b0141 0x14ac292821503a5 0x18b42ac85c10c12 0xfec3cd413b8c5e) (w 0x27443cd4b4b87e2 0x2d3e304862a969b 0x2d4621284f10c35 0x134a42fc85f11d5)))))) (q (q (q (q (q (w 0x15dc2964b538796 0x28842ac862a96ab 0x17dc5134b5783a6 0x2c8e0078b2296b3) (w 0x19145adc5c10a4d 0x14925aec6590ae6 0x15cc0d586450b82 0x1dea5aec65916ba)) (q (w 0xc34574477b8dee 0x12a425186d896bf 0x42447e828a96c3 0x12a4251872691fb) (w 0x15d41b5852c8947 0x103e207888096c7 0x2742440c7c30c81 0x26225b2c66305d2))) (q (q (w 0x11ec2694b678ca2 0x2dae1f584d696d3 0x8bc0e94b6d88f2 0x5c413a4b6f8476) (w 0xb9c1814b7182ea 0x110c2e3852a85cf 0x1ec415b8a9496e7 0x2dd616d8b708f63)) (q (w 0xdc61b483711665 0x2cce38188fb050d 0x2a925bbc0d1067d 0xbdc4c88aa585ee) (w 0x2de647d828a9323 0x10a25bdc2b70c45 0x9da4b0c4d312c2 0x27bc5b3402f805e)))) (q (q (q (w 0x2df62b28ade93df 0x2ab25bfc4711395 0x253c31d4aad92be 0x15e452e494f89a6) (w 0x155c24a891a9703 0x15ec18686469237 0x37c54782769707 0xbc0cb8274970b)) (q (w 0x65e2dc85bf0c56 0xc6408282b71649 0xbd4582831c964b 0x8dc11581d2960b) (w 0x13525c3c5990f5e 0x15cc5c343d387a6 0xd3438b8784970f 0x2784212454d8a9a))) (q (q (w 0x13dc2d187178eda 0x1db61d385490ed2 0x257c2a4834711dd 0x2d4c26b48ef9206) (w 0x2c1e02d8b0696a7 0x2e2617a819f0509 0x1a0c3e581a10511 0xd925c5c6d30d9e)) (q (w 0x146a5c6c51b0342 0xf4c5c7c3cd0792 0x2e462b9859887a7 0x2b3a5c9c223063d) (w 0x68428f4acf8a92 0x15cc292436186c2 0x2c662f58b18972b 0x2e5e1a480bf085d))))) (q (q (q (q (w 0x18d429284410a4d 0xb0430e44418bc6 0x2e6e06a82769733 0xde25cec7230f79) (w 0x154431443d987b2 0x2e862a9859e973f 0x2e8e3aa88f90875 0x134a5d2c5a30875)) (q (w 0x195c4be4ba39746 0x2ea6045813e974f 0x21025d5c8f911d9 0x168c5d14bad8bc6) (w 0x19844e24baf944e 0x2ece56a85089763 0xd325dac3e7070d 0x188a388c6770e22))) (q (q (w 0x1e40534905920a 0x15540c88504976f 0x2eee2f285f29773 0x6ae29281ab0a4d) (w 0x17ca5dec4e30a09 0x138c39d4bbf8cb2 0x2f0e33185f29783 0x2f162a383e70b35)) (q (w 0xb3e167823914ed 0x6aa51cca3909a5 0x147a5e3c5e509c6 0xb3c508495b92b6) (w 0x28462f187c6859f 0x1aaa5e4c65d0c91 0x277431e4bab9756 0x2f2e310842a93bb)))) (q (q (q (w 0x2e8a5e6c49f11d9 0x2f3e23a84a10826 0x2bfe1618aff063d 0xa1c43f819f1059) (w 0x119c214482d8516 0x3b421e446788c6 0x268e14789a297a3 0x1ba25e9c24904c5)) (q (w 0x17dc3914b27964e 0x1eae3d5810497ab 0x41257dc47b15f5 0xbdc48a4bd7829e) (w 0xcdc5e84bd9894e 0x199c4e04bdb8672 0x2f7e4e9826297bb 0x51a5f0c57b0c95))) (q (q (w 0x28b210dc64b0436 0x259413d4be391f2 0x102620484da92cb 0x15fc5f2c36b0a49) (w 0x15cc3224be78bd2 0x17b458b4be98bd2 0x2f561248bd4962f 0x1e825c3c5e9170d)) (q (w 0x7bc0ca47a18bbe 0x15e4263864a97d7 0x1814170862a97db 0x6025f7c55f0bae) (w 0x1e743a64bf18d82 0x2fd6271898097e7 0x1dba5fbc6051705 0x5741964bf98d1e))))))))) (q (q (q (q (q (q (q (q (w 0x19963328acc97f7 0x2ff64a186e304c5 0x1bba5ffc29304ed 0x19445084c018e46) (w 0x18cc17488449423 0xadc5ed874d0d1e 0x301659983189807 0x17445df4c078582)) (q (w 0x302e16086329813 0x110a606c2430379 0x15442824c0f81f6 0x2d762f28b5c9823) (w 0x22244f6893f15f5 0xcdc2e985cf10ea 0xce4060842a8ba7 0x17042204c13866a))) (q (q (w 0x305e2fa8722982b 0x263260cc5d517fd 0xc041944c1b894e 0x2e7e2eb8b9e983b) (w 0x1c8a60fc091028d 0x3dc0874c218492 0x2d3e2a88b4e9847 0x1422612c20d0b35)) (q (w 0x19b44e04c2789c6 0x9e2eb80269383 0x14b25efcbdf0855 0xa1a614c5ed06de) (w 0x30b61248c2b85ee 0x115c4424c2f81da 0x217434888749863 0xa7442284510fc6)))) (q (q (q (w 0xcdc2f989e50542 0x2f6a348cc3110fa 0x21d43f18afb127e 0x220637b8880927f) (w 0x24fa4a8c9510c81 0x30c443e845d08a2 0x9da49fc44b10f2 0x20aa57dc5bf0bde)) (q (w 0x3044228afb0d22 0x53c4888c03016a 0x117422887e310ea 0x24fc44485cf0cc6) (w 0x21e4618887d066e 0x304c42246918896 0x17cc228829310ea 0x1a4442e86710b9e))) (q (q (w 0x21e45ed874512be 0x24fc4444c038896 0x109a619c5e31806 0xb6c5ff8471016a) (w 0x21d4609884517ba 0x300c22885b90b7e 0x129c2e9893f1112 0x1d144af8c33111a)) (q (w 0x30c443e833517b6 0x1a4442e844b10f2 0xcd422e87e2866b 0x100403d80a6866b) (w 0x174e5558106884f 0x1a462ea82930be5 0x9a3f1c2e91355 0x167243ac60505d2))))) (q (q (q (q (w 0x24fe2be888d87e2 0x2f6e2cf83d70b2d 0x22125fbc65317ed 0x5e42834335866a) (w 0x300e2be859697ff 0x171c2848beb0a05 0x19a44d54beb8b6a 0x154432986289827)) (q (w 0x2c72618c5d70c0a 0x2f0a58ec4f708e2 0x32c13c4bc38b9e 0xc62619c5df0316) (w 0x3b44b84c358582 0x30e6060890e986f 0x197c1c883f51701 0x30ee48b82889703))) (q (q (w 0x3c00480130ea5 0xc2c40c4c3d9136 0x74c52b8a8f1033 0x286a61fc23d0462) (w 0x17dc5068a07099e 0x94c13a4a0d85ee 0x89c4cf4c418316 0x69c11581c0933f)) (q (w 0xc4218835a9887 0x31162f485248863 0x311e1d98463071d 0x31262b985e90a59) (w 0x6fa019c0330329 0x253a625c1c30416 0x18ba626c47b0bee 0x2d1a627c2e30cd6)))) (q (q (q (w 0x1a125a3c1d3146e 0x2a52628c0bb0186 0x4c3c94c5388f6 0x31563f98009001e) (w 0x23ec0768917050d 0xac40e94c5791f2 0x3166316862903e2 0x188a5f8cbf10d9d)) (q (w 0x273c162826103c2 0xf241b34c5b9206 0xbdc25389f898bb 0x318651f88ec98bf) (w 0x16b2631c6d90c05 0x5b420684a718c2 0x112c406416f82de 0x31961ae843e98c3))) (q (q (w 0x147a5a1cb430209 0x25ec21d4abd957a 0x319e0b089a292f7 0xa22634c4571035) (w 0x29a421d4c6b81da 0x208c20684a714d3 0x20342f1880901da 0x5ac22589e508a2)) (q (w 0x31a6634881102da 0x1fec634845d0fb1 0x15cc2f4897c8ff7 0x198c3fd881a98d3) (w 0x1bc431e47fb9036 0x3182637c2f718db 0x170c2214c71886a 0x29fe05a8a7e98e7)))))) (q (q (q (q (q (w 0x31aa63ac74517a1 0x18ea635c16d02d6 0x1a4263bc5f7094e 0x15c5da4c798cba) (w 0x109408484d7068a 0x257c358896b06ba 0x53c37786f51486 0x5b40b580ed18d6)) (q (w 0x1144404847b081a 0x1fec40f845d0fb2 0x115c4088c71101a 0x17dc076816e82d7) (w 0x117440488230fb2 0x19c42f984510bc6 0x207c0b588030526 0x31c440685d50ff6))) (q (q (w 0x24720b5c4571022 0x1d44ce416d88f6 0x1fee0d38b5482df 0x3072401c0e30885) (w 0xb34620480d82ba 0x206a408c28f0bbe 0xd4c219416b82d6 0x114440d481f8bba)) (q (w 0x15e444648099012 0x22362b984409047 0x31aa48ec45d1035 0x1ffc0b489a512ba) (w 0x24743ec880902d6 0x5ae238874682d3 0x2fea3a3c075021d 0x8a450047d98536)))) (q (q (q (w 0xf242d18a2c8fff 0x16cc2204809963e 0x247632c85730be6 0x5a640d816918c1) (w 0x165c2cf83d70b09 0x155c1ff859e87af 0x2c7e17180269037 0x13825aac2e313a1)) (q (w 0xcec37c44e18676 0x10c61dd84308677 0x2fba37cc5cf16cd 0x194c6344b678cae) (w 0x2fbe2f18c78976b 0x2d5248ec5e91239 0x17940d54b558cd6 0x2f262f18bc88357))) (q (q (w 0x2f725a7c5d7169d 0x176c4e04bdd8baa 0x21d632988749383 0x31025fdc537188d) (w 0xa546194c1d8bbe 0x2bee2d78afa9867 0x27ba477c47f11dd 0xe745c049ef8c0a)) (q (w 0x1da61d48768873b 0x65a5c0c5e11709 0x198417341978b5e 0x2d5e2ed8b5685cf) (w 0x14b23b6c47f0ed9 0x3022294c5290b76 0x954619452d8bc6 0x27be32889ee970b))))) (q (q (q (q (w 0x1f4a3b3c47f0ecd 0x221a604c83d00e6 0x4ba619c83d00ca 0xe3a1dfc3bb077e) (w 0x1f8a620c47308f2 0x4c59147e38926 0x311e0be82649647 0x9a2388c1690e21)) (q (w 0x2fdc57749d393a6 0x129c43985e31676 0x31864368805093e 0x1f84634c0ed1405) (w 0x181c24589ca98d7 0x31e614b882898e3 0x198c4e585b91786 0x3546308c6a9397))) (q (q (w 0x179c57d8863016a 0xba433185cf0be6 0x1264432886118f2 0x179e4e584710926) (w 0x272e47d88f91875 0x2bee1328bf909f5 0x4125fcc40309b5 0xa545cd4bab9756)) (q (w 0x39c1af8a1c9737 0x28760b488ed0872 0x12be3688751095d 0x10ca3a8c0e116ed) (w 0x10923a8c75106f6 0x1a14388838f08ee 0x292c2124b7782d2 0x292e481895f08fe)))) (q (q (q (w 0x109430f80210dd5 0x5a4481895f0852 0x19dc35380c48dd7 0x160432740c582d2) (w 0x9241608a0c9877 0x31863288a18941b 0x3b407780f10189 0xffc24884da98d7)) (q (w 0x2aee1848aba87ff 0x2e4a63cc2c30c3d 0x2ccc18b4b938296 0x3ca599c2f70492) (w 0x3ce1438285007e 0x26d263dc72106cd 0x31f60b484ab095a 0x31fe2d985c70865))) (q (q (w 0xea626a83a909a5 0x19da554c1691551 0x5a4001467782d2 0x19ee0b4867a8007) (w 0x1a123d4c1690f51 0x5a433e468582d2 0x1a0e0b486828cfb 0x1b52369c1690da5)) (q (w 0x5a436746d582d2 0x1a8e0b486a28d9f 0x722352c1690d49 0x5a458441c982d2) (w 0x26d60b489b49613 0xbfa165c1690595 0x5a43e542ff82d2 0x2e2e0b48b8a8f97))))))) (q (q (q (q (q (q (w 0x3142416c1691059 0x5a45f84c5182d2 0x2fc6064888682d3 0x320634186c90345) (w 0x1a0c3694c838a26 0x1b3411189b4990b 0x3226060896e990f 0x1662645c5850b31)) (q (w 0x1a4a0f7c1ef03ca 0x3182349c05d0cee 0x11946314c8d8bc6 0x318e4af87231612) (w 0x2586250847312c1 0x323e2f185e511a5 0x1e5a648c0ed1755 0x22e40098009001e))) (q (q (w 0x155c1fd85949927 0x1c8c12d80c4992b 0x8427580ab0082 0x187c30d843911da) (w 0x240c50a8429084a 0x31dc3de87bf12be 0x129c20683350bee 0x3266342838e992f)) (q (w 0xd1c05580410792 0x10e447684d10042 0x28544b58429084a 0x1ef43df87c112be) (w 0x3152020c4a7081a 0x28d264dc49b0916 0x67c2b482fd18da 0x4c409c813298db)))) (q (q (q (w 0x7cc0f881328273 0x298e0b98a62993b 0x7c2854c9f8a52 0x13fa285c26104c6) (w 0x1284393425f84be 0x7f42b74ca1894a 0x178407084329947 0x17042e482b4994b)) (q (w 0x9240768286994f 0x32ae22b88b89953 0xd9a656c2411075 0x303a657c7270e26) (w 0x80c0d1437786ee 0x32c6554863c981f 0x272a659c6b3020d 0x3b421f4cb581da))) (q (q (w 0x31ee3428c7a996f 0x32e614485ab17a1 0xce28280330a05 0x43a65dc4150e45) (w 0x17a45d340d381a6 0x32f615b827a974f 0x31ae212802118d5 0x32fe028804d0565)) (q (w 0x129c0a780ed1321 0x129c5ec843e9323 0x230c4c385049983 0x150c29f81d1039e) (w 0x1d406a810e839f 0x230c2ef81ce930f 0x230e14a8986839f 0x13e24c3c01f02fd))))) (q (q (q (q (w 0x9d2661c1dd03c6 0x53c4804cc584aa 0x22e4455889b01da 0x136426284990fe6) (w 0x17cc17788550542 0x19444be862913ca 0x15042a285cf18c2 0x178c656886d0a7e)) (q (w 0x52409e812c89b3 0x11ec37384d3016a 0xe841cb889b093a 0x127c46d82c10996) (w 0x22ac65487f2827b 0x25ac09e844708aa 0xc5c381870b11f6 0x215417682ef0582))) (q (q (w 0x7344f286470c8a 0x87c0e885410a8a 0x236c656886d0bc6 0x4f646b865909b2) (w 0x4f445c865b1561 0x235c2f185410a8a 0x73622b88d6827b 0x1fcc4c8844b1155)) (q (w 0x21b445c821f08ba 0xafc36a41d1995a 0x7340e843978572 0x4f646b813d11be) (w 0x25fa0e6cc471715 0x3c456141d188f6 0x4f441d43a186c6 0x111e0a7831c827b)))) (q (q (q (w 0x11562d785bf04e9 0x22e20e7c1cf1075 0x136644d845703a2 0x165a2a2c9fd1951) (w 0x165e29f8541027a 0x198c2cb465b8ce2 0x245c3cf86409077 0x129c07682f717b2)) (q (w 0x22e60cd8a4c9157 0x32c22cbc6590b2d 0x247c57f82f710ee 0x1d54386890311de) (w 0xf9c26b875f0eae 0x11ec46689450b32 0x14fc2a081ab029e 0x21b409e88830a86))) (q (q (w 0x17dc22e87f30cb6 0x226c41d88db11be 0x73c655859708a2 0x1fcc22884d8827b) (w 0x21b441d88db08ba 0x4f609e88550cb6 0x330448b85191435 0xbdc45584a717b2)) (q (w 0x245c3cf41cf81da 0x3b44c684d9922a 0x1dec290453f85ee 0x150e2538cb68a83) (w 0x2d022cbc6c302fd 0x12b41c7465b88ee 0x1e7e23f861a8ef7 0x1fce2fc84630c35)))))) (q (q (q (q (q (w 0x20ee07380eb0d09 0x30d242ac4791369 0x304634486d829e 0x1b5c3a784809107) (w 0x23361e783ad1137 0x3b401e803b1971 0x13fe0bf84fe91b7 0x237e0d186a50d8d)) (q (w 0xbce17c82f30da5 0x68a4a2c40d1495 0x1ac06949fd8d8e 0x292e23e8b6a81a7) (w 0xe82558c0f10cf9 0xc35443a18342 0x101c052400381e6 0x30c33e40f38112))) (q (q (w 0x4f609e88d68d53 0x10f246bc03d0d25 0x2b0e41d868506c6 0x2b3633482e91599) (w 0x2c561a38b150849 0xde202ec14b00b9 0xe1c05283dd0112 0xe1c201845e8113)) (q (w 0x2d0662e843887bb 0x18725b5c65f0c95 0xd1c2124c618a96 0x32b62fa863a9957) (w 0x18f23f1c6690fc5 0xeb43884cb785ee 0xf3c00e8a2a9973 0x23b4233843d020e)))) (q (q (q (w 0x1034214842b075a 0x197c25d8bf89983 0x7260e486fc998f 0x146432046fd8592) (w 0x2cd416f8ae89993 0x17dc4a2838e966b 0x9a2665c4ab095a 0x172666c2bf02f6)) (q (w 0xb0c630405d807a 0x333e32f8bf898c3 0x250a663c159198d 0xe3a668c53d0a76) (w 0x190431f83d10bfa 0x17fc154863e99a7 0x15cc2718c448c7f 0x1d3c38a834c99ab))) (q (q (w 0x1c9a240c3ad0902 0x141a38ac47f08ee 0x18044a1474f8aa2 0x32e421546018d9e) (w 0xab43964cb98852 0x81404342ad88ca 0x8162d2861a810f 0x2ce2232c29104e5)) (q (w 0x140a396c5e909c6 0x3bc43d4b398b82 0x335e271850290f7 0x74a181c13d0605) (w 0x4f418041d3827a 0x29de09e8a768603 0x28da1dcc13d0771 0x4f45474a37827a))))) (q (q (q (q (w 0x2ad609e8ab4951f 0x24f252ec13d14b9 0x4f44a9493d827a 0x2b8609e8ae092a7) (w 0x2882572c13d15c9 0x4f45774a21827a 0x2609e800895df 0x8e20f4c13d03d1)) (q (w 0x4f40074239827a 0x4e09e8012801f 0x4ea0afc13d02bd 0x4f45ab413b827a) (w 0x1a609e806896af 0x2e025a4c13d1691 0x4f45c34b81827a 0x2dbe09e8b6e970f))) (q (q (w 0xdc2173c13d05cd 0x4f41674371827a 0x316609e8c58859f 0x30fa4cfc13d133d) (w 0x4f45a34c3f827a 0x203609e880c968f 0x327a591c13d1645 0x4f45314c9f827a)) (q (w 0x298e1278942827b 0x298a062c3350189 0xcd45154a638bf6 0x1e66004879899b3) (w 0xb1a66dc2f50da5 0x4c3b042c78d46 0xb6c339893c99bb 0xd8c0d08abe99bf)))) (q (q (q (w 0x319e16d8c66957f 0x33860e1822b151d 0x19cc1208aed15c1 0x2c042bd8ab499c7) (w 0xc2433082410c96 0x4c00787989603 0xccc11983028f33 0xebc5154ce5865a)) (q (w 0x33a662d850a99cf 0x33ae0c385550a0d 0x17242a38b7b04f5 0x10941a285090a0e) (w 0xc044cf832896f7 0x60c129815719db 0x209405a827304ee 0xb9c4dd4cef851e))) (q (q (w 0x24009870085cf 0xc0c4cf83309377 0x195c67282e105a2 0x2dc432b82e699e3) (w 0x70a173c5db05ba 0x195e14d880d030e 0x2bba679c2dd1345 0xc345f04cf59706)) (q (w 0x74a67bca2117c3 0x2fdc5774cf9861a 0x9dc13985bf0306 0x16bc4cd4cfb8bb6) (w 0x94c4db864e9337 0x2bfc36949b78b8a 0xb043114cfd95e2 0x34062d2826099ff)))))))) (q (q (q (q (q (q (q (w 0x1fdc3ef82c10c3d 0x240078cdc9a07 0x142c0eb831699bb 0x145c0d14d0584c2) (w 0x10dc143828905ea 0xae415f86d29a0f 0x1fac060884c9a13 0x3406680861e9a17)) (q (w 0x34360ba817104f1 0x192a10dc30d0435 0x62c5d94d0f861a 0x34460ac84da9767) (w 0x344e42780c10fd9 0x30ee2f4830d1875 0x324a68aca370c5d 0x33dc5984d178916))) (q (q (w 0x5646674cf78ca6 0x346e12181c09a33 0x12ba68ec18b184d 0x347e231847b08fe) (w 0x42204fc08b013d 0x8dc0e94d2180b2 0x34960de8d238456 0x33c2693c11903a5)) (q (w 0x15ec68a4cf182ba 0x348c4114d158b12 0x230e0a988c29a53 0x18ac2cf820f1441) (w 0x176c2ab83fb192a 0x348c2bd859a9a57 0x18ac1db82d51442 0x176c30285570c52)))) (q (q (q (w 0x34b618582b48b37 0x29c0998229146d 0x22203dc3fd00f6 0x1e4a697ca8106b6) (w 0xe1a698c0cd01b6 0xd2433e4d3380ca 0xafc0bd82609a6b 0x142c15c86d29a6f)) (q (w 0x26ee00789ba8a17 0xe3a69cc1ff0345 0x222c1d4883b0792 0x129c08080bf09aa) (w 0x1240a14101866e 0x4646764049828a 0xf2418080488793 0x222e1e4812c8093))) (q (q (w 0x288e28282b71445 0xca41e1823f0105 0xf24180888b0252 0x33b63368cf29117) (w 0x29b6238854714d9 0x70a633c67318cd 0x20460c58811133e 0xc02611c0611845)) (q (w 0x1f641998cf38466 0xb444cf8ae08fb3 0x2fc34242d185c2 0x2b545114ae18172) (w 0x2c52511c5df04e6 0x34ee478895f09be 0x2a0405381ed0331 0x34fe05a899c9a7b))))) (q (q (q (q (w 0xc5a6a0c1e104c1 0x136a651c63d1946 0xc5a6a1c66907ea 0x90453b4d4595f2) (w 0x15442eb8b389a8f 0x303c3204d49973e 0xbf46694c0f946a 0x774342867d0d9e)) (q (w 0x98c1d6863f0046 0xcd4124842b04ca 0x35365b7832e9a97 0x10e26a7c2271569) (w 0x28fc4b588ed0202 0x78c1634101881a 0x186c154820703c7 0x11ec47589730c3e))) (q (q (w 0x7544da42c78bee 0x354600b868292e7 0x3f20c3c18713e1 0x9cc0df80af008a) (w 0x2a3c11581ba808b 0x702137c81d04de 0x2c46a9cd231866 0x346a6aac81d0232)) (q (w 0xf0c0418d5780e6 0x35666aa8129025a 0x9f4022818304e2 0x9be22c815904de) (w 0x356e10982110289 0xd742b28525035a 0x28fc3e1843d0c7a 0x3f437a86f70162)))) (q (q (q (w 0x9bc0cd804f0516 0x5643fa853f093e 0x17dc21a840d08b2 0xbdc2d985af01c6) (w 0x3d407b888684df 0x60c138888a9abb 0xad26afc2db04fa 0x8cc4cf83010792)) (q (w 0x3f4619804f0372 0x357c13e8273015e 0x16c440e82db08b2 0x9bc43789410b6e) (w 0xb1a137c4350996 0x28fc48187c1131a 0xb1e25388ed0e8a 0x9dc0bc80b513bd))) (q (q (w 0x299418c499f84ea 0x70402b8c090296 0x207415b8a8f0456 0xefe1df835a94cb) (w 0x3f46198051070e 0x35540c18d59015e 0x100c532827d008a 0x11643fa815901c6)) (q (w 0xbdc27284350842 0x9dc6ad8a8e808b 0x3f412a80af0162 0x14fc24f8045009e) (w 0x207422c81590fea 0x222a022c43504de 0x13e16d827d137e 0x21bc4a0881d19c5)))))) (q (q (q (q (q (w 0x38c16388bb008a 0x2be2bb8526808b 0x51a058c4850f35 0x2a3c53282130422) (w 0x45c6a940fd903a 0x30ca137c81d0232 0x9cc0df888b819a 0x2443cd49bf84fa)) (q (w 0x4b444383c3090a 0x16d413880b30252 0xefc1ee427182b2 0x3346198887197e) (w 0xc3c129827104ee 0x9bc0a08143042e 0x26fc13e845902b2 0x18d427284350842))) (q (q (w 0x14fc24f80fd0622 0x56422c87f501da 0x34d4215414185ee 0xd8c3918ae104a2) (w 0x85e4af840d09be 0x45c13b827104e5 0xacc4438255019a 0x85c46781a70352)) (q (w 0x332c51f8727087a 0xa2c37786f50ece 0x3f413e81410336 0x14fc24f84ab095a) (w 0x56422c87f501da 0x17dc31a8335081a 0x5ba07ec2f70622 0xb1c07687f501aa)))) (q (q (q (w 0x11602280fd1176 0x3b41638c671175 0x55c02780d50fea 0x116022886f103a) (w 0x333c1ff839d0161 0x295c40c404f8cbe 0x16045ad40fd83a6 0x5060d385e91876)) (q (w 0x5be0ac84bb009d 0x114471861109ca 0x10ac555890e808b 0x8d457a426f881a) (w 0x8fc3e94235880a 0x624670827c84e3 0x117c40e80751aba 0x702187c4350842))) (q (q (w 0x117a1cec22b034a 0xc3c21a84211186 0x132c49c4045808a 0xbd4110831a861f) (w 0x1d543868a63136a 0x101c26b87d30ebe 0x12e45a6431b87ce 0x11643fa43c38c0e)) (q (w 0x19a41e18bf89033 0x23841748925159a 0xd1c44d43c382b2 0x299625c8d42937f) (w 0x22ec1e1c4930785 0x9f46ae4aab91c2 0x1e6a5a6c2e91186 0x2f644764b5b897e))))) (q (q (q (q (w 0x127c5f04c3b894e 0x2dfc5d182e901fa 0x207420686531676 0x319e30287f5029e) (w 0x1fd40768c3b11c6 0x32fe4708aab169a 0x21bc45d894119d9 0x2dfc3e08a4499c3)) (q (w 0x5244768ba3147e 0xcac4d184a705de 0xb9c120866b11c6 0x338443782dd081a) (w 0x2d343fa49a391c2 0x238465f89a301da 0x52c6044045808a 0x2daa522c05711fa))) (q (q (w 0x291417b88e30976 0x6ec0cd82150422 0x2074547822b0386 0x6ec0238886948b) (w 0x9f469180cd0386 0x1fd45228c1d04e6 0x29160c5881d08b2 0x1ac10a820f0371)) (q (w 0x308c18688870c9e 0x1ac451f8cc08373 0x83e37786f512be 0x291645d8a451189) (w 0x20624fec33b13f9 0x22ec522881981da 0x1e6c1a88bb2948b 0x54c0dc84c7097e)))) (q (q (q (w 0x20741398a8f170a 0x35413c85c50b7e 0x26da0dcc18b0bbe 0x2a3c17285bf061a) (w 0x2d424f827304f2 0x1fd40a78ab71746 0x103416388e30372 0x11ec0c585df103a)) (q (w 0x3b446187f48373 0x231452281b901c6 0x30cc40841b9808a 0x9cc066827d103a) (w 0x2314172c18b05b6 0x6e60dc886f008a 0x21bc17b820f050d 0x171447187f51382))) (q (q (w 0x263c05a80d5048e 0x124c174827304ea 0x2e7a461c8c50bbe 0x91c13a498f8cd2) (w 0x62c19a88c2936f 0x282a461c8e1118a 0x238a4e0c18b05d2 0x23844628c3b10ea)) (q (w 0x282c172886e9417 0xb9646288c31176 0x1fd2461c9f103a5 0x238417280ed1382) (w 0x11602288c50372 0x288460e8ad31185 0x6e60df81c30416 0x2632172c18b00ea))))))) (q (q (q (q (q (q (w 0x160422048c39242 0x248654780fc8883 0x239c1c783a10d09 0x74c1298b9a9383) (w 0x2a3c13949f1951e 0x19f46504a0b81aa 0x2d3622e8044948b 0x6e238bc71709f5)) (q (w 0x1eca0dcc18b13d2 0x66c0df4b6b8e4a 0x1d042d4879c970b 0x1e760218c7a8b53) (w 0x1bdc47c828b17a2 0x1dbe076876f0eca 0x2f425cdc6ef050d 0x28fc082810700ba))) (q (q (w 0x1c5a02ec0ed0d62 0xe3c38a8c1d868e 0x2e405f8ae10cfa 0x32ce659874c9847) (w 0x1d2e1b181a10e95 0x17fc1278b9d1659 0x2e7622b8044965b 0x1ef463d83490f61)) (q (w 0x11ec523898d07a2 0x19c43f043d1894e 0x17543f78bbb07a2 0x11ec64b80f101de) (w 0x240c57886ea87a3 0x1bae2fb898d0f7a 0xee42ce83851219 0x1bac3f086710482)))) (q (q (q (w 0x3c42b283d10ad2 0xb1c2538c9701de 0x1fb40228335081a 0x2d343f587f708f6) (w 0x178c5df43d1973a 0x17541e887f90dd7 0x2f0a1e8cb4d008a 0x266c5e147b18bca)) (q (w 0x34ca64bc0b505d2 0x34c465fc36d07e2 0x31c44cd835b18aa 0x9f43318bc316ca) (w 0x338e2108ce185d2 0x33b62f1865113c9 0x1145a68ce307a1 0x310c1bf87fa87a3))) (q (q (w 0x94c0c181d29887 0x2a3c671c27704e6 0x34d62f28c429a67 0x332c13c86ef0f49) (w 0x1d2c6118ae102f2 0x12ac256840d09be 0x1e9605a80ed0f46 0x34cc3d28d351169)) (q (w 0x204c45e85d5016a 0xdcc2c685288f4b 0x1e5c2c6c1a911ee 0x2a3c699827d019a) (w 0x204c2ea8bbb1a6a 0x1cc2038a0091ef 0x8ac0a4814b0f9e 0xb0c23f8c7c9a87))))) (q (q (q (q (w 0x350c5a18ab70576 0x21fa6a1c40d03ee 0x354e342805d0dea 0x267c39b82470c25) (w 0xd2421589df1796 0x1c541c786951aa6 0x3ca4cfc40d08fe 0x5240a587cf0486)) (q (w 0x1e5c032899f156e 0x2a3c699827d019a 0x22d426f874b1a86 0x12b440985d511ee) (w 0x103417b87a30956 0x22cc3d280ed1876 0x3b417b8c3b117a 0x204c3388d4681e7))) (q (q (w 0x23423d2c0f310ca 0x2eec1dc819b16fa 0x231c338824113f6 0x267e0bc81be91ef) (w 0x1d84032890d11ed 0x21c416d827d1372 0x23b43a48777058e 0x3b407987a5094e)) (q (w 0x2e7402285d5066a 0x1bac45f40f387a2 0x323c5df47a58baa 0x1d2a47bc5d511a6) (w 0x32844da867d05e2 0x2df6252854b0a92 0x350e47c87711381 0x188c48287ad0eda)))) (q (q (q (w 0x1db626f847b081a 0x9cc4da81791839 0x1db415b82bb0586 0x2e8c2528bcf16fa) (w 0x1db626f840d08f6 0x1d2c34185971845 0x137c3b681c505ea 0x2f3c05f80b9016a)) (q (w 0x103423d8ba3094a 0x4222cbc0ed029e 0x34d4699476d91b6 0x343419a859711ee) (w 0x3cc3d285d5016a 0x165e0228b9d07a2 0x3cc2cb86eb1191 0x256a2cbc0450baa))) (q (q (w 0x23de56183630342 0x23924adc35f0d69 0x3cc2ea85970dd6 0x11ec55b4597808a) (w 0x36c066876096fb 0x32bc0a080371a66 0x180a60ec82111a2 0xd8c10b8d5305e2)) (q (w 0x1c9c36c8697183a 0x9bc23c8c410692 0x2df446388e5156e 0x127c25284a10d5a) (w 0x165c6488bd71222 0x175419a840d029e 0x1145ce80f30f4a 0x33ba10bc3d101da)))))) (q (q (q (q (q (w 0x1754375887305b6 0x19448680488b2f 0x55c13e89b90ec6 0x1754439882505b6) (w 0x11ec0768a03093e 0x2e743d282170b2e 0x1bac1e8804501e6 0x23922cbc0450baa)) (q (w 0x85c2cb887117de 0x30ea079c04501e6 0x1ec445a421781da 0xd1c1d98bca8b2f) (w 0x10342cb84df1136 0x346a1d9c8b30c22 0x1f3c14580730336 0x2adc3a0814b0dee))) (q (q (w 0x12b425583b30852 0x103407682f70f46 0x53c64843b3866a 0x325c1d984a70b2f) (w 0x266c54b89e48767 0x1e9630880b505d2 0x94434082f10229 0x1d8c01b867d1aa6)) (q (w 0x1a5c174827d1372 0xd246208ca10d7a 0x258425286ab08f2 0x32445eb8ab704de) (w 0x22fc076814f0f4a 0xcd420683b31192 0x29b21d9cced0baa 0x18ac5ee8179016a)))) (q (q (q (w 0x16e422a899b09be 0x2eec2f982dd116a 0x1754459892710ca 0x2f742dc85f28d03) (w 0x179c35ec5d50cce 0x325c0768a0308e2 0xc0419547a5894e 0x17cc22a82410306)) (q (w 0x2094439895905ba 0x33b41d986810f4a 0x2e741e880f30c22 0x3ce02285d5081a) (w 0x240c21480b51445 0x129c47587bd12be 0x11ec20682f70bee 0xf461c186868767))) (q (q (w 0x17540c58bb315aa 0xf4468e468193ca 0x1fe21e8c5d509c6 0x1fdc3f583b30a5a) (w 0x1a021d9c4570316 0x62c2ea82790b7e 0xa2454789b68d03 0x1940df819b034a)) (q (w 0x83c06680db0f2e 0x2d419a881301da 0x1e9603987d48d0f 0x30ec5be852d11c9) (w 0xecc343814f01da 0x62c27285d5081a 0xece34080b508ae 0x19403680cd0f25))))) (q (q (q (q (w 0x1a043ed87e11022 0x1b406687968d0f 0x204c432881100ca 0x26e403287609137) (w 0x21c416d881104fa 0x1e92486c47b1042 0x21c45d18811029a 0x103416384a71042)) (q (w 0x5343eb47a581da 0x204402b80731572 0x1e94296882510e6 0x1a1c44d890d01da) (w 0x115c34080b50766 0x1145a685d5081a 0x34c43d043b381e6 0x3343d046818f26))) (q (q (w 0x1e8419e46878f2e 0x1d8a19ecd0d1766 0x1e860768c3b019a 0x1af417489b90eb9) (w 0x331235ec5d508e2 0x26e400a47a585ba 0x1d8a00ac14d05d2 0x2e8c25388730f4a)) (q (w 0x1e8435e80ed002a 0x115c3408687067a 0x33b4032806d00e6 0x3cc0c583b30372) (w 0x2d3402285d5081a 0x1160bc8b84802b 0x2682079c6210849 0x115c42b433d802a)))) (q (q (q (w 0x20b2310c0150767 0x192457f83a105de 0x1dc43da88510b62 0x196438686f711f2) (w 0x1cdc4f0891d177e 0x178c19a84250e82 0x127c42b82c710b6 0x2df405f847b1746)) (q (w 0x213442c80ed029e 0xcf43ef840d0c42 0x137c47b4687802a 0x1af448e88508d7b) (w 0xd1c650838f0cfa 0x129405c80bf0d0e 0x53c5e78ba316fa 0x11ec42b8335081a))) (q (q (w 0x188442682c710b6 0x216419e87df01da 0xc245e44687802a 0x353c19647a1893e) (w 0x19741848a7702ae 0x14b442747a59002 0x216c3d288430d0e 0x3b4310884d058e)) (q (w 0x215c42c833d0fbe 0x173c4f142c7802a 0x215c22e87de867b 0x10923d2c0150d0f) (w 0xb8c421489b963a 0x11c4211862d17ae 0x210c16787c891ef 0x23dc5d1814f029a)))))))))) (q (q (q (q (w 0x16e442884df1136 0x10343318bc31776 0x1acc42b85cf1002 0x1d14478895f0e9a) (w 0xb3e07684a711da 0x1f260768c3b1085 0x213c19e82cf10b5 0x18844268857058e)) (q (w 0x2c7a167c0150f4a 0x199c2f985b90cce 0xb3c19e885b0f92 0x173c310884d0f4a) (w 0x5600a8857058e 0x277c215801b0ba5 0x1a545708d530692 0x137c23f8715071e))) (q (q (w 0xb1e20680ed0e96 0x152448f8a631961 0x109407987370a96 0x354a167c5f709be) (w 0xd241c7869715c2 0x12b416382cf068e 0x3b43a587a30956 0xb1e20687f505ee)) (q (w 0x74c3cd857d15ad 0x182430385571a46 0x27dc40e862d0c5e 0x124c167c6690806) (w 0xb1c49288e105d2 0x2614147886f066a 0x13fa163c015052e 0x2de227fc2c30c32)))) (q (q (q (w 0x328c2b78703033a 0x2f422e9c2f70c7a 0x1bdc50a828b0086 0x174c30cc7c30f7e) (w 0x2fc570876f09fe 0x1e8c256840d0172 0x13fe2fb80ed05ee 0x41c5e888db06cd)) (q (w 0x1cdc37b86b311f2 0x103427f842b0e82 0x3b417b87a3095a 0x18f4101856e89ff) (w 0x17437a87c10516 0x1e3c27f83490846 0x1b6434a86c10e26 0x17dc23f8715071e))) (q (w 0x1e8c25584ad081a 0xb3a02ec0ed05ee 0x17449288e105d2 0x21bc16387f508e2) (w 0x544c28297051e 0x5d866a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6287759922768338561930628631150596),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,55616823179208596810014772),(18,846777897163235461),(19,1153060609606852796),(21,8117414159882596286597),(22,108313439240333),(23,9002857885867424759941),(25,73753182891143742128226472),(32,63639366426696328461942222926344003650),(34,828755249295843365),(36,4503172833692137689321152686850183),(39,77078319276463826516295840),(46,306284207440290942666143981029940288725044),(47,936845490254913671),(52,8043699247229109936261),(61,5131994385304842168997379719700616),(67,1216014784571498502),(68,569517103277352646072343863432),(74,113260906021007),(79,6494042131851214160008),(80,7674638251220450508936),(86,130869245464505973024653331),(87,1108012517094187174),(88,1117016417478754508),(98,1918569481602930360324),(105,6789163015433339715717),(121,267426484283635825972804730948),(126,9408686253839297642658),(128,8701468188776658409987367395074069),(156,1004423675800354956),(157,5192923330552646988809733282431138),(158,1040433780048076967),(160,1148544913472086185),(175,1139516821214609553),(180,32040223829836485148057604),(181,1531345382561980498),(182,12544348973408069525524),(183,1148556460089442529),(191,1315079681447600132),(192,1315106069726666756),(195,1139536614974136489),(199,101167217877125),(202,810742502202318980),(203,633901773785923822537653264552),(204,1026919682631049348),(209,1324114368627269638),(213,1121527164602957921),(214,126455515504774),(220,9335083926778918805640),(228,1427699359885410348),(230,231997674965759239698600960165566782870690562478080018),(231,38387896242242555199627289),(232,4612122914324849532953),(233,102266259734690),(241,32947139582506186584784942),(244,633901773675207329297907171490),(247,130855843766437),(256,170427658133519),(258,1711436585126035507),(260,128452426897000134244352014),(263,6308091860250353609142682482032660),(267,4685909891720541642777),(269,9445881505701805949078),(282,9150598465595194359953),(284,869296994543485073),(303,881445952805698018997334089749),(311,3210116312179331506196),(312,1116998822339616784),(313,846777897163456660),(318,846777897163497605),(326,26297162157932335048474646),(332,12416622745),(342,15053110685878018875453),(343,126035017979635242799349786),(345,76774980764684476340158606),(355,306284207440290942666143990041537589977140),(357,37480611392548597437677612),(360,633901772974109457857230741666),(370,76473007528172902856016025),(371,9408978994412817653929),(377,14905541226988472623148),(383,38085074315869460290191404),(384,106115691282594),(385,1148524020670759074),(387,314466089898014508338383159316),(391,1843224),(397,12455051102825126848929457364941066029561911027320248743591968),(410,67),(413,216060880781411),(414,140204713124024),(415,896305396087570564),(416,950348591616016516),(417,124804368744580),(421,1459212463857246212),(422,1459221259950268420),(428,1031448573777313925),(429,1026937276964839556),(432,13208337187768711634951),(434,1468220762757849094),(435,1468229558850871302),(440,8043748802220791185540),(443,9076838537839242788999),(444,1035945575865442438),(455,15053020595190753755202),(457,923326993851793540),(459,15089914069593136472110),(460,932334193106534532),(462,828758550046113927),(463,986377388634980484),(464,13209409045030117236743),(465,119860593524899),(468,1585320401457225760),(473,15100969012),(476,9445868003702573760684),(479,68916594024833607231815812),(481,1139547060267556988),(484,477901681466855204862901354651),(488,9482747977202887205033),(489,886471457437845056170932953120),(490,9445804942310728138925),(491,9445877009802451091630),(492,1035950524204638342),(493,1144045712428294318),(494,74961296977442542328152200),(505,7637744768020833730696),(511,1153045214564819104),(516,9445746397716004733073),(519,1531277205727518788),(526,14429888659),(531,923334691372802184),(534,309521885785468468857410125844),(536,125359158239381),(544,1148554809681133743),(547,11806353092076257017881),(554,1112492474403037348),(562,7121289988698641997972),(563,1531276106215890964),(566,628941247698974383220416757902),(576,37480390189264943884836868),(593,119688342092277903713206338),(599,311992929976338370547801489474),(600,311992929939422362203222278210),(609,136354408882380),(620,14130777969297078075414),(624,222108194734179),(643,129757741613220),(645,4505169775593531819315434637428174333562470406),(657,139654687866976),(660,130857387475110),(662,140204444524728),(671,4686035996358532931609),(672,11474370266987869290534),(673,12618144956902162350105),(674,26296534932603932594405401),(678,4021840609817492029444),(679,1639378441399271468),(688,990895282853150867),(689,1135037413527748780),(694,1648386740300070990),(695,1648378493358686254),(696,1648386740299874350),(706,1144045712428351662),(710,1157552110176641159),(715,29319919505400516070023188),(717,77380661434337276867190946),(724,187473376821270),(726,1927607717301207090),(745,63478060475118315422003895382401269767),(755,1139547607808778304),(768,8377615646859404097766704512614444),(769,14905536733288342437946),(775,74357940935341590908985522),(777,1022576255403432186992226877477),(780,115757857330898824922841095),(791,1153060608667254972),(793,1387155418501259289),(799,1720444882952626235),(805,1153061708313116862),(806,131401304367238),(811,567034875600269069930292519048),(813,1531292598890307652),(818,9335178538109449806012),(827,1751936540138848260),(828,7748766872050519959116362566647870),(829,1769950938648330244),(830,1787965337157812228),(831,15790975927630359339028),(832,567032155258888985437596057624),(833,1823994134176776196),(834,1842008532686258180),(835,12080021528),(836,15385147558008749203476),(837,3186971),(838,9408965512754617868478),(839,3547445),(840,1153058410314866869),(841,2435051291319650533380),(844,3318031),(845,3350799),(846,3481873),(847,3547409),(848,126033542186047456325828627),(849,1751958533056086060),(850,1769972931565568044),(852,119989023840511190087385094),(855,3449113),(856,3514649),(857,3547417),(858,29319919505397767626555414),(859,3219739),(862,556719234335938809493648447629846370115588),(864,3252517),(866,3350821),(869,124825649438156246720233486),(870,32039854998555396720312336),(871,1783483730447679532),(872,14499618272979467206722),(873,1819512527466643500),(874,1842030525603495980),(875,14794766178158820032578),(876,14942340130748496445506),(880,11252991316006586122306),(882,1144031964371361887),(883,4612100396326377136148),(885,140204444647608),(886,1860056471401144358),(888,3137847),(891,3547447),(892,1148557009912430780),(893,9445602263833278414911),(894,37480611406061045989883948),(895,208915598762076),(896,92368775725188),(902,3547457),(903,3252549),(904,30225949706249592599789572),(906,119688268305299409180672066),(907,257522057164280582913217036324),(910,3252585),(911,3318087),(913,1878068121400131634),(914,1896082519909613618),(915,14610298737421724516418),(916,1945622115810689074),(917,14757962780698666025018),(918,140203236565158),(919,1148557009711120606),(924,1445673074249859080),(925,1121526064957112516),(927,999903583431557270),(929,19647332181193240051105812),(931,6789163015433339715732),(933,31435871731117794428895239),(935,139103590449316),(936,604181237950603219490953248902),(937,954843394345042004),(940,2892057),(941,29319845686888028522807328),(942,864771401797632064),(944,1134987379439861884),(945,1143994578694602878),(947,15385147564608570695757),(948,37783433336941040001228877),(949,3481957),(950,846844688952788753830834782215),(951,59318868333107795991663247575805476868),(952,3383655),(954,3449191),(955,3481959),(957,1010197459362780703868869771330),(959,963850593599782998),(964,9445854497299322282048),(966,1035908187637710950),(969,684627416702812184),(970,1387212594783625241),(971,1008886589873487968),(972,981897982156111924),(973,136354073264332),(974,30830486412040402689474564),(975,14020088513050138288205),(976,1148555360644636767),(977,4685896380921659506710),(979,126035128867289459990429732),(980,262468981064678267941168398340),(981,27808430103891370167156756),(983,1148553160883421371),(984,139104932913336),(988,3137877),(989,15384967400829514850324),(995,9445881522749001416894),(996,475423381433378575594667016217),(997,1787965337627713540),(1004,633883637721715633571864248473),(1009,139103590686901),(1010,7121289990348714803263),(1017,1711436585126060123),(1021,1108012515215138985),(1023,7674633757517434462344),(1025,9076798001593970114583),(1027,1720444883154198590),(1028,7748752081750438496603893685411872),(1030,58337607600936672474448025),(1032,69218124444911820720062600),(1036,136354542051351),(1037,1153060607928934576),(1039,1031445275242807444),(1041,140754602811568),(1046,51509735027119074808493877274062405636),(1053,15089828501747556081668),(1059,16980336855),(1066,17614238568165740802326436309092384812),(1071,38388006895683750760792096),(1078,96718677692073663508422681),(1082,140204712960181),(1083,4685909893919564873760),(1085,170430141284371),(1087,170428463259667),(1088,1400689310483333182),(1089,3468402264857574285337),(1091,136349240836228),(1093,1116992223390539908),(1094,140204444541154),(1095,140204712845505),(1101,3969995471897891329294467802600914741323513924),(1109,4685968444013389815833),(1116,1396207702229131317),(1121,1715941285405900865),(1126,2515281263158860604197090915557442),(1131,2619734905938841247748),(1133,12618969110132251762695),(1135,32040297616812779986280454),(1139,12618036870511105556559),(1140,309514329740841444447195701270),(1141,1720444885033271358),(1142,1540282755446382614),(1143,1878069770868924493),(1144,3416421),(1145,1265563178176659478),(1146,28412966809682178847457288),(1148,3383639),(1149,3383607),(1150,2287567419519688425480),(1151,2287634973514098982932),(1152,3136225744846726570006),(1153,3416445),(1154,37782916796576829731733536),(1155,37783433354953239219109968),(1156,37783433354953239219109920),(1157,37783433323428041827393568),(1159,1261055726567235604),(1160,3210116313278843133972),(1161,1589840493758890006),(1162,1544804497485185046),(1163,1540282755446104086),(1164,170428463489046),(1165,1153061709319676109),(1166,140204444541112),(1167,3383679),(1168,1148517422460141730),(1169,12416393280),(1170,16443154556),(1171,1157564209166024768),(1172,13208364209916567396422),(1173,12080283700),(1174,12885590080),(1175,1253460),(1176,136899398893592),(1177,688152),(1178,1253472),(1179,10201333784),(1180,786456),(1181,9408979022452780179644),(1182,9445602263833815302304),(1183,140751381332143),(1184,136350247157824),(1185,1860053722890649650),(1186,15385147574503235821645),(1187,1148557009576755388),(1188,1157562001888608320),(1189,1400667318371532822),(1190,1445708812874547232),(1191,38387896273767753061204000),(1192,38387453493361538668937248),(1193,9445881510652762488994),(1194,3121461),(1195,7932847631706153353351),(1196,141295700901952),(1197,255044968012293734397450125334),(1198,2548021),(1199,3416405),(1200,29319808824936074953621524),(1201,1878030185027371028),(1202,7707919818837267143798028155961436),(1203,29319919527919614859722784),(1204,1589840494832894014),(1205,3514721),(1206,990912327162527892),(1207,19647332235247982129446932),(1208,12415664152),(1209,428359293447726618612752400430),(1210,1927609368179343420),(1211,3449173),(1212,1535756613347213332),(1213,115465033918161135642271766),(1214,9445881522749001547966),(1215,4612100396326712680473),(1216,125909249728676),(1217,1720444885033402430),(1218,12416393268),(1219,1315079681447600149),(1220,9445881522748867313852),(1221,1720444884831944769),(1222,1720444885033271361),(1223,1139548160047980764),(1224,4685909891719199326233),(1225,38387453479834795660148768),(1226,38387896273750158727315488),(1227,2629943),(1228,855768601864618126),(1229,1112492474403037332),(1230,828746454143238280),(1231,828755251309903909),(1233,5030493198350200180633153435074582),(1234,1387155418031357977),(1235,136905774579798),(1236,136905640345652),(1237,1153060608197492924),(1238,4685765756189017423904),(1239,16980549716),(1240,130855843790957),(1241,73752924452056035795288233),(1242,262470492037476332793191841836),(1244,1098981675520925843),(1245,119860593524904),(1246,968383332164452484),(1247,20605184120177088693891282883716882498),(1248,32704912707004907159116139902454500052306900434948),(1249,9445872513898734166197),(1250,9445881489759491457177),(1251,9445872513900344999997),(1252,1540278906014556182),(1253,1860038328989302806),(1254,126035018155287723565793317),(1255,3416373),(1256,140754468577468),(1257,1535760461839237140),(1258,25692699239112873404039188),(1259,3136315825087020564500),(1260,14362550358),(1261,1253462),(1262,1616862093402554430),(1263,257522057164249056065618214932),(1264,3514709),(1266,1153058410314768553),(1267,869295894495002760),(1268,101166412488840),(1269,7674777876553801015436),(1270,1540282755446382662),(1271,9408979025203169960124),(1272,73751153501567967019942041),(1273,1153052360450875589),(1274,1720506457818644542),(1275,1153060606787821737),(1276,115465033918152339079282710),(1277,869295894495019144),(1278,3763586205428398481414),(1279,227052506890262),(1280,7674638264415596716168),(1281,3468402264857574031380),(1282,1391681012522254396),(1283,38388006873149807557754918),(1284,1396185707835703334),(1285,6789217066326187851929),(1286,4686035998006323879974),(1287,4686035995257544867872),(1288,1148557009912316094),(1289,1387154318989631508),(1290,3449175),(1291,1724930340168548422),(1292,9445881522749001547998),(1293,4686022485557972975654),(1294,31240779577655527425639675988981227375052806209540),(1295,1711498158918287452),(1296,1139514621721690274),(1298,1878069772278267964),(1299,37783433305411993916112928),(1300,169328817643556),(1301,262473514794756239832709087236),(1302,12618144956902162448454),(1303,1720545490481061935),(1304,9335151505515361181892),(1305,1441221704109391904),(1306,170428463489062),(1307,139100905914530),(1308,38387896215219308503482400),(1309,1932097572764876880),(1310,3121495),(1311,3514711),(1312,2810167),(1313,3210102802481169088534),(1314,2150175607069896720337864199553028),(1315,38388006895679902000398401),(1316,12618144956902162473030),(1317,12987070831176427241489),(1318,1396185707835727910),(1319,1711437685778513980),(1320,29319919527907518889558048),(1321,1531305793096949828),(1322,9445804931864428093607),(1323,1148555905367113890),(1324,170437120409622),(1325,140753461969069),(1326,9445868003702574022860),(1327,136903559659604),(1328,1531305793096949842),(1330,1139534415548506272),(1331,2810165),(1332,3468379744108309430294),(1333,3468379737511440990233),(1335,19647258394216945212899336),(1336,16711483476),(1337,16711483488),(1338,139654687866964),(1339,1153027619828400290),(1340,11400650838089163833364),(1341,990895284665188492),(1342,3121493),(1343,4949474988139360298996830359486549),(1344,936845490254913669),(1345,37783433282889047305846804),(1346,37783433354950489835978772),(1347,15200680126069894455316),(1348,136904230830164),(1349,940942028867007175288410374204),(1350,1121530463137833144),(1351,103915996954786),(1352,1445724207111176252),(1353,1711436584052219964),(1354,15385147558010427047996),(1355,141303955308668),(1356,1126021967399051474),(1357,140202498285778),(1358,1400652473018236948),(1359,2531609),(1360,11363577184513824161817),(1361,2398355979149968146454),(1362,1860056471401144342),(1363,1126004373065261234),(1364,314470321470415540720478142508),(1365,136351589564512),(1366,15385021453372368724036),(1367,1878051627853299732),(1368,14647106643978392584196),(1369,1121523316177813670),(1370,106115557081250),(1371,27808430166941764950343700),(1373,9445881521099733999809),(1374,257522661627167870579594543126),(1375,33249297426088229769232391),(1376,1148524020469465248),(1377,8296352310013454361379438493581316),(1378,12987070831176964505632),(1379,1108012517093335079),(1380,1540347076876484630),(1381,13208765030283403345958),(1382,1139548161054613685),(1383,309521885785499995704404844612),(1384,9445881518900173889726),(1385,1022420481855627428),(1386,1022418282630906004),(1388,1148548762367180966),(1389,208924121587772),(1390,140753327890608),(1391,13208364209916567396390),(1392,15089819494548301324294),(1393,134155788370125),(1394,1139516821281816738),(1395,1108016365720871110),(1396,77380661402821425928437922),(1397,93701196901652660139024406),(1398,9445602261634590810272),(1399,77380661402821424854696098),(1400,1711436584052072507),(1401,9408965508355497582782),(1402,1117007068609527953),(1403,136353871487108),(1404,1720444884831576111),(1405,257522057164172478927826354196),(1406,170427591024662),(1407,114859759342597481028755488),(1408,1148539963723554978),(1409,13208337187768711176199),(1410,886461786031288140784654999584),(1411,10330559504839539302405),(1412,6896281739058667973788143892611076),(1413,170430946590742),(1414,1153061707843240112),(1415,184724061036560),(1416,1720506457818873950),(1417,210015244607582),(1418,881516070503235683983752314957),(1419,130857387704535),(1420,140203236540631),(1421,108864805675144),(1424,11806488233050628382752),(1425,981897982156251301),(1426,435607957588009836677149819537653714067478),(1427,1391629878721429524),(1428,68916594074378699415814276),(1429,9003002017000365523125),(1430,4685968444562810060859),(1431,564564738657337358001124933777),(1432,1148557007965880501),(1433,4685765761686911189014),(1434,77380661402821426129911970),(1435,1837529677708247086),(1436,1130537662728151236),(1437,140204712566957),(1438,981902380337037398),(1439,9408947493957323702462),(1440,846849518089057877544720277510),(1441,19647332235236435579551764),(1442,139104865722574),(1443,76473561164703735578198178),(1444,9408947485158948569250),(1445,16644784337),(1447,1153060608197230779),(1448,7708157486397782161131526119137362),(1449,1585320401323024416),(1450,16980222145),(1451,77380587633839737786450082),(1452,38388006895683750760775712),(1453,1148554259388285132),(1454,1148554809681100897),(1455,77380661402821424921804962),(1456,122408425186410819356295234),(1457,135255434059942),(1458,139104932700341),(1459,1148557008569901229),(1460,12987070831177568526368),(1461,1715938534814793778),(1462,12986944723789791100945),(1463,106115355779234),(1464,1098981675520925859),(1465,74357461301979076122427542),(1466,1098984424299995299),(1467,3791296842547965798877896812522907600360095748),(1469,517285694859122297927872638925000099405906),(1470,309514329408786528776199782420),(1471,1153060609606459485),(1472,7859141737249454276770),(1473,1153061709118619823),(1475,77077728904088974469177506),(1476,1396172513696170031),(1477,421967749342159459622477478531062644752388),(1478,7261909808262209505806627541467175),(1479,13208337187768711651407),(1480,1148547662855405744),(1481,11806208974138261053457),(1482,1148553160413692102),(1483,12544240884268098854917),(1484,14020088513050138124341),(1485,228702579736598),(1487,1153060609606852828),(1488,1153047412648550576),(1489,29319919527919614859411478),(1490,1540298698834763798),(1491,9408979019154983493822),(1492,7010550965915685666961),(1493,28412966877236173258014740),(1494,136905774923902),(1495,309514329740872988338164072470),(1496,1148524020201029785),(1498,140204712976574),(1499,7674638263316085088392),(1500,1099004218327867565),(1501,1153058410180960440),(1502,1099008066954502308),(1504,1121526065091354820),(1505,139104933036216),(1506,1153052358302605393),(1507,1121527164602982497),(1509,267426484283635822124312592404),(1510,1540353673946374166),(1511,4612122917624860639254),(1512,1540278906820018201),(1513,169328817643540),(1514,15385156583352496177205),(1515,10330613566177009647636),(1516,12655038445049581412374),(1517,140753327743152),(1519,25692699239116721896177684),(1520,140754602934447),(1521,15237582615368918777926),(1522,1108016365720846543),(1523,140203236540623),(1524,1153061709118496990),(1525,8449559153044570308740),(1526,140754602811582),(1527,140204444229813),(1528,1116976830227726468),(1529,188570405322774),(1530,127008962683044),(1531,140204713099439),(1532,1153045214564941984),(1533,15053034108739421585474),(1534,36875853429412795251048468),(1535,129757741613093),(1536,1400686560898859058),(1537,1153051260871901359),(1538,2398355985747843219478),(1539,37781330218939061262090262),(1540,16644120592),(1541,11363757346092111798297),(1542,761199607497760904),(1543,7748648080280028711807097214771206),(1544,1139544861513105572),(1545,1139536614907412668),(1546,1148555910400819431),(1547,1878139039900123186),(1548,9187347846801680384148),(1549,14093884498192760496193),(1551,8191286718314249896071),(1552,1878068121400131637),(1554,9445804952206936891567),(1555,1099005318040944804),(1556,130857387614374),(1557,1396185707835703318),(1558,1396185707835727894),(1559,11437553330685716373529),(1560,140204712960220),(1561,136349240860804),(1562,11806479192865823432736),(1563,101710664564759),(1564,10330568541177731350553),(1565,4685909891720541642774),(1566,981901280825409620),(1567,1148517422661386385),(1568,123314344747336099095494722),(1569,1108012514275614889),(1570,1148548762367180998),(1571,11363649242107861958661),(1572,140203236311206),(1573,828758550046343304),(1574,38388006954232195318456352),(1575,139104060408001),(1576,15089819494550180372486),(1577,15385147560759206117436),(1578,981897982155882520),(1579,1860038328989499417),(1580,633901773896676362166604251298),(1581,15385147558008279416877),(1582,1468229559052197894),(1583,115465033918153988346748950),(1584,14020088513049668362285),(1585,20941183859800062961673525163811383460534279850194700551110660),(1586,1540340480276619286),(1587,42374274429346886308559382427151638550),(1588,3468402264857574055956),(1589,6896247072506069346554818867683349),(1590,572024229797994543),(1591,1400689311288770625),(1592,140754468692149),(1593,9261373532570748764310),(1594,1873545279245434905),(1595,14093884498193632993367),(1596,14020088513049064382509),(1597,30830486412040401280090116),(1598,2576128491667288936085707345477676),(1599,1022438075987951764),(1600,30830043577577798159613956),(1601,274854425459296709797646221316),(1602,262463237744553761983627837444),(1603,17614096561584327188230061121174118446),(1604,210469454010749894714980565017),(1605,76775497444674020832575662),(1606,1148557009912447198),(1607,136905774579814),(1608,3468379745756368805908),(1609,1008926177124515936),(1610,140754468847821),(1611,1139547607271907349),(1612,262470492037476332790507159556),(1613,1139532215585275928),(1614,1067474069577007252),(1615,8781690619463803961513),(1616,119687567288493311217205314),(1618,8117526774614708363397),(1619,1022421581635739802),(1620,1396163717401845785),(1621,12544240884268099321933),(1622,1720513054888542302),(1623,262474119257666047147430658054),(1625,1544748417559986184),(1626,1860038328989302809),(1627,1720444884832075841),(1628,6896266878942124250284575321800708),(1629,15385134050510213890067),(1630,9002826357370357186621),(1631,113812608196743),(1632,465562775817001839479646700767038520082452),(1633,13134550210374361653293),(1635,17114603740),(1636,115457101710114251841454119),(1637,8458775002182810373307018299220034),(1638,11363649248705133256724),(1639,1148541614937571488),(1640,227056332455986),(1641,8276168942867201469388755357417534),(1642,140203236565190),(1643,1099008066954502340),(1644,32040223973969267557703684),(1645,14905446628856175214636),(1646,1135026966690889852),(1647,8301904129064598519968),(1648,5132066192780030702918518728491032),(1649,604171565474004528048507207828),(1650,633902376256405123706484179104),(1651,269902968788186869195096997892),(1652,567642165837511892590060612415715140583430),(1653,125907236135081),(1654,1148557009911980201),(1656,77078355922229801415622809),(1657,869299743322611874),(1658,77380661420849020724936866),(1659,9408979010358152175778),(1660,1148522920823586978),(1661,42540468506031001307075497059574628500),(1662,8195034411023809472904516616962080),(1663,14020088505352482988085),(1664,114859316620739711664037924),(1665,940910598825037211316523638808),(1666,435612606965043340591911241923478046261254),(1667,6288274915799536943713570078998534),(1668,14905446628856040955950),(1669,8264952076524132671509),(1670,1098979476296196244),(1671,1153061708313116847),(1672,1153045214564942032),(1673,8412526029114077519893),(1674,77380661434355971182436514),(1675,9335061429123425075296),(1676,140202833854684),(1678,9003051565391419973801),(1679,311998672742916423160309596226),(1680,10330320810210796642311),(1681,102266461036706),(1682,6862949995027451101320),(1683,95669055668379),(1684,9445881497456207012002),(1685,9445872513897727434914),(1686,9408965480865357775002),(1687,38219929798108381484187811714356617352),(1689,73751264213558706180472980),(1691,11363649248705133297709),(1692,1324114369768120326),(1693,126034354081518715711144013),(1694,564563528698373956861389054088),(1695,828746454143139861),(1696,11363685274753373192237),(1697,4605248180502201430216288426346504338872090628),(1698,945882908765622169971961856047),(1700,1153060608197492932),(1701,285877396580008239671250844096035306747626001069654022),(1702,77378373754336014845100192),(1704,1824030971037630470),(1707,101166412513425),(1710,136349710737540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721028,get4 s2721028 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721028 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31e4101854918f9 0xa2c31e861b15e2 0x278437b891f0f6a 0x17dc17b87410e6e) (w 0xd740d98528859f 0x28fc2a38bd10b32 0xa2c37786f50f4e 0x15bc161819d02fe)) (q (w 0x3b431e85d30aca 0x1e3c30c85f705ee 0xe3c36c86c515c2 0x10942148b97068e) (w 0x12b419a840d059e 0x21bc17b87a30956 0x26143fa80ed051e 0x6ce00a8297119e))) (q (q (w 0x1740d983c311c1 0x5414b82c70806 0x6ce46d810680bb 0xa5c45d805d1189) (w 0x18440b7405d802a 0x5be14b88e31176 0x249447086051599 0xa5c47188bb02de)) (q (w 0x13ea02ec01500ba 0x1b2a0b7c4250b52 0x26d40428221033a 0x135c15d87d30eaa) (w 0x2e1c1f3831b080e 0x21640e854709d6 0x1e9c27c86ef1615 0x7540bf816f010a)))) (q (q (q (w 0x1dbc0a08a8f01fa 0x1e3c35e856d119e 0xe3c36c86c10cfa 0x231440e83351942) (w 0x2e45e78c3b11c6 0x129424f8b7d017e 0x3b4206847b1746 0x1fd4147886f029e)) (q (w 0x17400a8297130a 0x1bbc58580f2810b 0x2143b38549068e 0x26143fa80ed081a) (w 0x11ec00a8297118a 0x1c345c9408580ba 0x241431186cd0f6e 0x2f3c4da82c30a96))) (q (q (w 0x103423d8ba3094a 0x186a0b7c14f01da 0x27842d0817f8f6a 0x15241a3842501e6) (w 0xbc417a816e833b 0xa3c4378335010a 0x231402e847b033a 0x544c282970fea)) (q (w 0x319c4704085881a 0x17461d88e3010a 0x1fd4076828f10de 0x17600a8297130a) (w 0x9ea042cd1911c5 0x221c64f825505a6 0xd5c1bd85870aaa 0x233c2718d1d0a0a))))) (q (q (q (q (w 0x19f45fc80370e96 0x1034256871502b2 0x11c40c585df01da 0x2fc05c80b5093e) (w 0x127c23880850fea 0x2a6c3cd416f852e 0xa5c0b788ba858f 0x1f4c6048c0c82df)) (q (w 0x9ec036888a859f 0xd141ae82b707ba 0x52c13789111686 0x3b421a8421059e) (w 0xc6e3fa818b0bbe 0xc6a275c529119d 0xa2c143819b048e 0x3b419a816f041e))) (q (q (w 0x1fd4147886f09ca 0xbdc042416f852e 0xa3c437849f02de 0x21623882971176) (w 0x91c167814b1649 0x1c3414582870336 0x6f20b7c6b30dee 0xc5c0a5821f1812)) (q (w 0x74215431b8632 0x331c47144f9820e 0x21bc23880850a7e 0xa5c45d87f5051e) (w 0x91c2d28964810b 0x1094673861a89ff 0xc6a2b6c7410f6e 0xa1c0cd8247197a)))) (q (q (q (w 0xc6e38686f70516 0xc6c3a087b716f5 0x1d0218dc18b0bbe 0xc6c05a842902de) (w 0x62c2ef80ed081a 0xa5c3fa828f10de 0x15be2bc879a82df 0x333c1ff864b090a)) (q (w 0x95411a43ff8cbe 0x1ffc54780fd04f6 0x20743e98c09080a 0x127c1ff40fd82b2) (w 0x22ec0ac88e305de 0x42401d8682846b 0x13fc0a5828919fa 0x1bdc359890301fa))) (q (q (w 0x2d405c80bf0e1a 0x23b4501874d0e8a 0xbdc17a88e3046a 0xcd445d808502de) (w 0x21bc0c585df01da 0x21614b87f5051e 0x53c5be80b50635 0x3f623d80ed081a)) (q (w 0x2bfc46d8b8b18f5 0x1ed40848bd109fe 0x1c3437b86b311f2 0x3b43a0873713c2) (w 0x172465e890482df 0x28ac28483a7075e 0xbd40b78425068a 0x2fc25280fd05e2)))))) (q (q (q (q (q (w 0x2df45d180b50172 0x2140a7847b179e 0xa3c4378335081a 0x139414b87f501da) (w 0x2382042c18b0bbe 0x117a07ec8bb0fc6 0x17404280fd0996 0x261421a8421052e)) (q (w 0xecc426405d802a 0x115c426408580ba 0x27040218c8081fb 0x23e43b8828b17a2) (w 0x2e405f870311f6 0x28dc5a1831903ee 0x17c4302862d056e 0x11e423989a910b2))) (q (q (w 0xcd4206847108f6 0x30ec42d814f1002 0x215c14e8843010a 0x544c287df01da) (w 0x2d74428416f80ba 0x32841c7867d0d7a 0x30ec42d8857033a 0x2e8c25084a5093e)) (q (w 0x3b45be80bf0172 0x20b211ac40d029e 0x1bdc3da8aeb18f2 0x2bba18dc74113c2) (w 0xd1467583b396be 0x21443a5831b084a 0x8d4427865916ba 0x200419a8b7d017e)))) (q (q (q (w 0x127c61d885b0bc6 0x3b4206816f1746 0x215c14e8843029e 0x17400a89850fbe) (w 0x156437c4235810a 0x2bbc1868801146e 0x21643288a11061a 0x5bc5d1849f046a)) (q (w 0x178c0a78801081a 0x210c0428c3b10b6 0x26143ef80ed053a 0x5be02e8857002a) (w 0x18b411acbf7146d 0x26a442c86510c0a 0x178c400847108f6 0x1b4c55f86828637))) (q (q (w 0x192c42881d50aca 0x2fc32c8b5d15d2 0x284442c8b7d0172 0xbd418d8ba3093e) (w 0x178c0b782ef05e2 0x21461d814f10b6 0x1f7c14e80ed1086 0x261402e88571002)) (q (w 0x562068335002a 0x28fc3bb87c10cf1 0x12b42b384390e92 0x1244058405d86be) (w 0x2141858d28810b 0x12ec0ac8ccf07fe 0xd4428340b1903a 0x12dc3cd416f8aa6))))) (q (q (q (q (w 0x131c5ad431b8966 0x15ec115859c87ff 0x207463889f11696 0x84432544059676) (w 0x2884691857b0382 0xb5614a8cfb05aa 0xc0221cc30b1a45 0xcac3158b710ab2)) (q (w 0x179c12085b905ba 0x124614b85d51786 0x2ad416f857b0771 0x8d62f182348967) (w 0x18ac196855f0601 0xb460b082d1096f 0x1c8c215825d09f5 0x275a12ec95f11e2))) (q (q (w 0x2b0c5fd44fb82fa 0x184c476824d095a 0x2f2c3a2873702fa 0x103412e842b13be) (w 0x13fe06084df0bee 0x2a41ee806d1865 0x10d421e8ac306ba 0x2e62054c7f5110a)) (q (w 0x240c1eec26909ea 0xb043a687450d1e 0x23b4054877a8b53 0x13fc1a283490b52) (w 0x3044bf842d08ee 0x221420684210fea 0x24d42fb80150582 0x1dec50e40a98996)))) (q (q (q (w 0x11dc0be883b09ff 0x3044bf842d13be 0x1dcc58184590fea 0x2214206825d0e8a) (w 0x238c2fb80150582 0x11dc27f425d89be 0x25fc075883b0b52 0xd1c22c87f50182)) (q (w 0x1034054825d0692 0x238c2fb8885002a 0x97626589348153 0x10f4256803d195d) (w 0x1ab43a2810711da 0xf743dd44ff881a 0x11dc27f89cf1206 0x1fd4060897f085a))) (q (q (w 0xb04442840d04ba 0x5405488190bee 0x2a632f88e3118a 0x33fa1eec2f91a89) (w 0x2382216c9e10f6a 0x257465440a98152 0x14a227fc2f70c66 0x19bc05445a98aca)) (q (w 0x3b41078ca88153 0x70c2c885068ba7 0x17c6036818d06ae 0x184e0c683570a0d) (w 0x2440078351070d 0x1364438c33009a 0x33a230cc91704c5 0xbd40b44621939e))))))) (q (q (q (q (q (q (w 0x316c143826115e2 0x1d1437b868f1206 0x5a612482c10e9a 0x19e6386868f1a09) (w 0x1d343a2868f19d1 0x13841d08c508d2b 0x1ddc51f86d904c6 0x273c6658723128a)) (q (w 0x1bcc37a84ad0956 0xbdc14387a30dde 0x924160840d0bee 0x1a5e32f88e289c3) (w 0x2214272881909c1 0x2a605488e1002a 0x23e435889e11981 0x18cc35ec6e30dd2))) (q (q (w 0x2a605486968d8b 0x1a5e06080ed0d89 0x1422054c66f0151 0xd5c362c5af0b76) (w 0x13d467f46cb831a 0x273c4818c5304c2 0x13d6124847b0582 0x10f447680431489)) (q (w 0x13d437787450512 0x92437380bb0186 0xb04442840d01c6 0x5441f646f388f6) (w 0x134c26887350e27 0xe8447384a118a2 0x30c05d840d1382 0xa241e7879c8edf)))) (q (q (q (w 0x1dee206843d11da 0x32844f68c5d09a1 0x314433e87210f1f 0x30c3b7877b01e2) (w 0x1d143ab87730176 0x92427a86e70dde 0x221420688c5033a 0x54470847b0582)) (q (w 0x17c23cec0a91176 0x7443fa8d5d021a 0x2d2c0c6804c8be3 0x46408d81171a4a) (w 0xbbc0cd8143028e 0x188437782870512 0x23b421e849f06c6 0x2074442840d02d2))) (q (q (w 0x1b9c06180bb09ca 0x10923d2c2490582 0x10b61d383ab085a 0x168414186790ad9) (w 0x134421b851b0a42 0x1dbc2b8838b085a 0x1bbc3ab87731712 0x1a54310879111ce)) (q (w 0x22143d280f118a2 0x1b9c06180bb09ca 0x11ec0a980750582 0x9240e887f5081a) (w 0x1ebc0e9438b802a 0xdec0b78ceb07fe 0x1cb466a81af034e 0xe2c46785e90ae6))))) (q (q (q (q (w 0x1b9c05a81530e8e 0x18d43fa879d0be2 0x19d40e882c108f6 0x5440e88e11176) (w 0x23b228dc0a90622 0x14862538a4f147a 0x18722b6c2490ef5 0x240c391826109da)) (q (w 0x230c52744ed939e 0x117428d45f1894e 0x1e764ee8ade8ef7 0xbdc3d2c3cf1a3d) (w 0x23e465488ed17a2 0x3b431986e311f6 0x103443e87eb12fe 0x1dec00a82c10152))) (q (q (w 0x1ffe32c87f88fc7 0x74427a87bd1836 0x1f8c0e887ed002a 0x206628d80150ef6) (w 0xbd44e78ccd1369 0xeb41e7882d85e2 0x32444808ab70d5a 0x3b461c826f1222)) (q (w 0x3044b088c71112 0x1fdc0a78015081a 0x2a440c88bd0ef6 0x206610581ac875b) (w 0x1f0a445c1c3037e 0x306c01f86798cf2 0x9245068c3b05ee 0x11ec16086e70176)))) (q (q (q (w 0x236e0cd82889187 0x74422e88c30ffd 0x146c00a83350fc6 0x28aa28dc3ad09ca) (w 0x12944d284790046 0x9bc4b086bd156e 0x3040a780ed1756 0x22f4444877b0fee)) (q (w 0x10341d684e50a36 0x122054c0a9002a 0x2692024c233064e 0x83c35e8289008a) (w 0x11612480c1110a 0x8cc19383c9025d 0x2a4339886e864f 0x11fc23b89b4875b))) (q (q (w 0xeb633783ac8a37 0xeb445d867110c9 0x13bc21543ad8152 0xadc3f2477b934a) (w 0x25c43f1c61f11d6 0x28fc06089030f82 0x280c12081490e8a 0x17dc2538ba311da)) (q (w 0x238423d886f081a 0x1f9433088e28fcb 0xeb4054886f01c6 0x7fc17f47ff802a) (w 0x247c3da87e285ff 0x2d4214873713c2 0x58c2fb840d0e8e 0x11ec47184a70482)))))) (q (q (q (q (q (w 0x25c43fa866111c2 0x2a443783ad0ffe 0x238c07687e48fc7 0x541d687e30cc2) (w 0x1f823f1c0a910de 0x129c44187e588ba 0x11ec3f1801510e6 0x19641d680a910e2)) (q (w 0x2a63f186710fc6 0x138414384ed0ddd 0x9242fb82c1081a 0xc2c39f43ad85ee) (w 0x10340ce86f289c3 0x222a276c47b002a 0x155424f8953021a 0x5a4309818d11da))) (q (q (w 0x1d440e84ed118a 0x238c6ae801701ee 0x11ec0718885075a 0x13b647080a9002a) (w 0x11ec16085f111c5 0x19f438d878e8de7 0x1dbc2b680f10cf6 0x1bbc3a287570ee6)) (q (w 0x2ec20684f5033a 0xb0423d86e70186 0x15cc52a872c833b 0x23141c588cf19aa) (w 0x2d40a98747033a 0xb0444280a90dce 0x13b4470847b002a 0x2d04268438b8c6a)))) (q (q (q (w 0x24e41c586f289db 0x54470886f0fea 0x2fe424f853e8717 0x238c4bf847102b2) (w 0x2c445d46f3802a 0x238405488bb0de6 0xe2c0e8886f0716 0xe2e470801510de)) (q (w 0xc444b8881d14ed 0x1bce1c580a90482 0x186c26885651789 0x1cb62fb84a718ee) (w 0x1cfe12087951581 0x257c391877b1189 0x1d343a285530d1e 0x12d425c88ed0f36))) (q (q (w 0x924060840d093e 0x11c454244b981da 0x59c06084b917f2 0x10342a388e30bee) (w 0x2c61208add0162 0x1cfa25cc3fb0b3d 0x238c3a0868f02ae 0x1d5c4f087b50e5a)) (q (w 0x10a439b891f12be 0x22ec23d840d0182 0x2a412088e10162 0x2c600a86f30716) (w 0xeb21c5c7390631 0x115c05843ad81da 0x23b43d284288de7 0x1ba447c89e117a2))))) (q (q (q (q (w 0x11c4557472d8dc6 0x103439647398dde 0x6743f5472d81da 0x5419a80b108ba) (w 0x1cfe22e87ea833b 0x340a3bdc5d10be5 0x1bbc6838aeb16d6 0x127c33d86210d8e)) (q (w 0x5a421e88ed06c6 0x2ec1248259081a 0x5a616086e70186 0x101c12185550b3d) (w 0x127c10d87c515de 0x135c268814902a2 0x1d5c3b9876f085a 0x38c07886950c42))) (q (q (w 0x1fbc3fc85e302d2 0x2ec22e87db0fda 0x11ec12488c30dce 0x2c4054840d0e7e) (w 0x67400a82c1066a 0x1fe4271888c82d3 0x1cfc461845d0fda 0xcd4058819d02d2)) (q (w 0x1cb43194169802a 0xb040b480c1075a 0x5a619a86f3002a 0x6760b487e50161) (w 0x32a414482c505fd 0x278425386f70cfe 0x3b42148a030e82 0x92423d819d0182)))) (q (q (q (w 0x54206816910ca 0x11743fb41698de6 0xeb60b480b1033b 0xd1c1e784a11059) (w 0x244464889010d5a 0x22240768c3904de 0xeb40a780150182 0x1bcc0b488bd10e2)) (q (w 0xae417a8854885b 0x2adc1e784a1057e 0x244464886971202 0x3040a7842d01da) (w 0x22f44448871075a 0x5420686f302d2 0x2ad40ab8ce482d3 0x1f6c53b43ad8882))) (q (q (w 0x110622e842d8482 0x18860b881730375 0x19fe14e824114ee 0xadc61c81490665) (w 0x10344a18bfd0d56 0x19fa34ac2490182 0x2a605881690152 0x1fe2058c45d0fd9)) (q (w 0xd7c64c416988ba 0xd742d4467f86c6 0xe1c08c83be8de7 0x28dc2c98d2300a6) (w 0x14e62581c3037e 0x1b8c0e088fb1171 0x5e40cc8265046e 0x2d4064888700a6)))))))) (q (q (q (q (q (q (q (w 0x38c0a9874701a6 0x96421082491876 0x1d440e80a9002a 0x14e12e88bb09ca) (w 0x14c064c66b10dd 0x30ec43740538152 0x97433580e31176 0x32e4011842a8333)) (q (w 0xefe4e7895f04ca 0xd742b2851909d5 0x13ae52486410336 0x1bbc3a287bd050a) (w 0x54c3a380b5077e 0xbdc61d80f101de 0x2214206886f0492 0x164e12e88bb094e))) (q (q (w 0x58c3a380d317e1 0x122c04183268e5b 0x26641f084c9072a 0x8fc19080490792) (w 0x34c17186570466 0x207421a872d02c6 0x9740cc85930c6a 0x2a400a8053118a)) (q (w 0x3144131404980ea 0x1cac17882b90e96 0x34ec391838f0dae 0x2a4308840d139e) (w 0x14e26f80150492 0x34e28484e31115 0x5412480531735 0x66632988e280a7)))) (q (q (q (w 0xa32024c0a90092 0xd7c07782f5033e 0xab463186850daa 0x98c62384290572) (w 0x257c3918d3b1a6e 0x2a4308840d139e 0x8ce26f80150492 0x11cc08a868b0d7d)) (q (w 0x1a8415f82b90302 0x994214800101de 0x273c4af83bf04c6 0x1fd2000c40d0492) (w 0x23405240498092 0xa362d488ce84bb 0x257c21589bf0851 0x10a401184808643))) (q (q (w 0x273c4af82650856 0x92420682870dde 0x2a433488ba864f 0x12061a484fa8793) (w 0x66227dcc510d0a 0x164e1e480a9094e 0x303c39b851917c5 0x103402084250c82)) (q (w 0x153c12f83168b53 0x7140fc870d11e2 0x303c64087c30f7a 0x16a423c8c4100ba) (w 0x2a4308840d149a 0x1b1c628878705ee 0x30c61d80f10cf6 0x334a0e2c0150176))))) (q (q (q (q (w 0x1f0c2128a4908f2 0x1bd437b895f147e 0x103a12fc40d0dde 0x97c0e288070f72) (w 0x30ec0788c5105ee 0x290451641c5802a 0x10402e8cd3181e 0x103e00a840d071e)) (q (w 0x1f4c16782431a79 0x2d2c50d81510336 0x103c23085fd10ee 0x1b1c0e283470846) (w 0xbdc0788c510cf6 0x96432988e31876 0x54c03a88850152 0x25c43fa83c90492))) (q (q (w 0x30c05d85930092 0x23b22d4c4e5002a 0x67c30045fd97e6 0xa1469b84ed09be) (w 0x1bdc34788f90eae 0x9243a0873712be 0x190428c8c0e89db 0x180647c891f1492)) (q (w 0x13241598b4b0099 0xf1c0fb8607022e 0x31042858631025a 0x109415b82bf08e2) (w 0x1c0c37187371a0a 0x221412f8a4d0c02 0x38c2eb840d0996 0x10d412485fd01e2)))) (q (q (q (w 0x13647188c50aa2 0x1d5437b86011499 0x1c441d384d10ebe 0x238c309804d0846) (w 0x231405a86530aa2 0x19ec363868318a2 0x30c12485fd01e2 0x1360a980bb110a)) (q (w 0x16a402682f70331 0x25c414d80a9002a 0x164c1e487f50092 0x29343638600809b) (w 0x1cdc0be86f70cf6 0x103421589d70e82 0x30ec07780f105ee 0x5e40a882ce8333))) (q (q (w 0x15ac0fc82651326 0x66c3008c810dc6 0x1b1c17b8249149a 0x292212fc8850cf6) (w 0x257c51f87c31a96 0x1bbc37a86f7139e 0xe3c207805d04be 0x1a141a382f7081a)) (q (w 0x6641a4867b0d8e 0x3bc44280f1002a 0x13b4214425f9876 0x1c8412f84730567) (w 0x6641a486850cfa 0xbdc4428015081a 0x97e61d80ef01e2 0x1d143de84eb1499)))))) (q (q (q (q (q (w 0x3c412f80010dde 0x194c4718c3b05ee 0x541e488850152 0x1342c9804912e2) (w 0xafc0be8c848093 0x1361248bdf13ae 0x256433684a71175 0x165a167c61110de)) (q (w 0xf242c980150182 0x12605480c90092 0xf26060814f1755 0x77416482fd0391) (w 0x1a5c48a89a50c7e 0x1d3451f868f0f82 0x18441e4895911da 0xc845cd41c9910a))) (q (q (w 0x103425684ab05ee 0xd8c52142c98492 0x2fa446743218342 0x3144264c3210793) (w 0x1814442840d1882 0xbd464244eb8492 0x34dc2b683a105e2 0x1a3c47c8771050e)) (q (w 0x10943a087370dee 0x2a4124888509d6 0x30c05d840d0092 0x132433e43a1802a) (w 0x30c1d083471942 0x181425288850176 0x2a425388e30492 0x103400a849f0092)))) (q (q (q (w 0x349408882b48743 0x1f1c02685bf015a 0xbbc17a819b0086 0x23e41438289087a) (w 0x5e415b82b90dee 0x275c5ef87410e6e 0x2074442840d0856 0x2a4302849f0492)) (q (w 0x5402484a711c6 0x4540568728809b 0xc84178867d0c06 0x184420684df00a6) (w 0xf2400a82490152 0x328436c86d70d76 0x1d402683470692 0x128425288850742))) (q (q (w 0x2a425388e30c0a 0x33c2026c49f0092 0x1fd440e886f12e2 0x24a45c4857080a7) (w 0x1dc44718be9119e 0x10943a087370dee 0x1e44620838f068e 0x3bc27d8249110a)) (q (w 0x14c026843701e2 0x129425088e30c0a 0x103424f8939094e 0x12444280a9002a) (w 0x1bdc616404d8fea 0x5447188ed0e9a 0xc845da88ce80a7 0x103405d80c30d06))))) (q (q (q (q (w 0x2732056c249110a 0x98c132842b055a 0x1b4c36a80ad1406 0xbd4347895f1a6e) (w 0x1d343a282ef05e2 0x18d412488ed0bfa 0x184400a840d00a6 0xb8c3ec40538152)) (q (w 0x25c440e80ad82c6 0x124054805310de 0x28ea029c04d0fea 0x201c0a887c1161e) (w 0xd1c211840f10ee 0x314439a82f7038a 0x2ec06186830d92 0x126c03d4111802a))) (q (q (w 0x2214078811080f7 0x97c471411591c6 0x153c27b4115822a 0x350c37187651a6e) (w 0xffa0e2c24909be 0x2fa42b9825f992a 0x108c0e242ad8c0a 0x1844206847908e6)) (q (w 0x5406180bb0152 0x153c1d584d0838b 0x1c5c4af817b0eae 0x2e3a079c42501e6) (w 0x1d543a484d10eee 0xad61c78d4311ce 0x5443aa8b0f09a1 0xd744f6896711f2)))) (q (q (q (w 0xad42308b4b070e 0x7140798345068e 0x103415688cf09be 0x12444280a90c22) (w 0x1cd400a80c30176 0xbc466d41c58f0e 0x1604186897c856b 0x1d40e243a18bd2)) (q (w 0x22140788c51022a 0xd1c1f641c5802a 0x134c07984d102a2 0x1d143ab88e71882) (w 0xab446784df0466 0x12444280a90c22 0x1ccc20680150c6a 0x1a0c33e86850f0a))) (q (q (w 0x103407880ef0902 0x71408a8885002a 0x21bc4b880ac81e7 0x24e402980f3022b) (w 0x12440e80a9009a 0xbdc193404d8fea 0x170460840538956 0xb1a079c5d7131e)) (q (w 0x192432585bd0b06 0x18b42ae8a37061a 0x18142eb881d0c52 0x1ac1ab80d2838b) (w 0x357407b810d031a 0x13446287f50bae 0x157c4c440d38152 0x138451b81d3021b))))))) (q (q (q (q (q (q (w 0x34c10dc5d70436 0x127c25388e302a6 0x1fd4024881d0152 0x34e49c804d118a) (w 0x17d415b86791315 0xbdc1248b9f1356 0x12444280a90467 0x3c4069804d118a)) (q (w 0x24e400a8c3b01de 0x28dc6918c02858f 0x348c5ed42d785ae 0xc9e2a882d7169e) (w 0xf2624d848b0f36 0x12440e80a9058e 0xffa163c04d118a 0x175c0e286290aba))) (q (q (w 0x1b2c32441c58c0a 0x38c6ae85fd05de 0x71424d83ff0436 0x54c16388e30c0a) (w 0x2a400a80d30492 0x23143fa8049103a 0x2a43fa8115009a 0x18a2026c049103a)) (q (w 0x175c2ae83511672 0x2adc23088cc81a7 0x52c3cd826f1222 0x136c3e983f907de) (w 0x1844206849f0812 0x22ec0ac80ed110a 0x1d343478632822b 0x324447685fd062a)))) (q (q (q (w 0x71607682490182 0x30445d84930229 0xafc3194115838a 0xbc417a89cf0daa) (w 0x240455b86ad1882 0x53c5eb821b894a 0x3b40e28115058f 0x12444280a9081a)) (q (w 0xc5600a804d0182 0x46c31685b508dd 0xfbc3cd860705c6 0x58424f84db07f2) (w 0xfbe45d84931176 0x7fc15481dd0df9 0x1a3c1448633134a 0x23b42fe874d0dee))) (q (q (w 0x184412480ed07de 0x5402680490152 0x238a1fcc31510de 0x207424f84a71602) (w 0xbbc138832e8813 0x32442fe8149029a 0x92407682e30812 0x30418a886f07f2)) (q (w 0x2a400a8049009a 0x13616480528093 0x198c024405381da 0x2abc37742718152) (w 0xae45c486d28593 0x1ef44fa43f9857e 0xcd43f683bf178e 0x1fec51b813a881f))))) (q (q (q (q (w 0x30425389388277 0x16fc059446f802a 0x1e5c08b8bc30b7a 0x34fc035806108b6) (w 0x342a264c0b50542 0x17f407184c908ae 0x2a412c824905ee 0x132623780150092)) (q (w 0x8ca270c45d0091 0x2c4119c3271936 0x1f6c61d80f10222 0x9c402480a909c2) (w 0x5406083350176 0x712058c4c908de 0x184400a893900a6 0x14e05483350162))) (q (q (w 0x102088c45d0fdd 0x334c09d838d08e2 0x1a14253835d18f6 0x1bdc3e08c0e8083) (w 0x104516874d147e 0x66434183470d92 0xa843ed840f0902 0x103408885e51776)) (q (w 0x129c0e282490b9e 0x30ec07780f105ee 0x3104159838e8083 0x1a1433e83470e36) (w 0x103424081990cf6 0x3bc07882f7094e 0x33244f641119876 0x1bbc3a287bd149a)))) (q (q (q (w 0x103402e81110002 0xbdc25383350162 0x540298c3b01e2 0x5419a80530082) (w 0x2c413880a90092 0x14e51b862c8083 0x176024804102d1 0x1564159c4c715dd)) (q (w 0x28dc316862b1936 0xe363ed86051706 0xaca237c5cf0bc6 0x18b43158c9b0abe) (w 0xace3ed8605146e 0x131c62a8c9b01a5 0xacc1868a11097e 0x11ba069c5e30b9e))) (q (q (w 0x124054805d08ba 0x1034163405d84e2 0x3b40e280c1066a 0x2f42163c5230567) (w 0x10ac2148467119a 0x1bbc37a895f147e 0x178c3e382ef1952 0x71424f82b3058e)) (q (w 0x10419a805d0182 0x2a43088015081a 0x3042020c2710092 0x10b43f0405d82e2) (w 0x2a6138897108ba 0x26940cd8057133d 0x1acc3478289020e 0x103421d874d0dee)))))) (q (q (q (q (q (w 0x10b607682490182 0x55c53b8cf30659 0xb8c19e882508df 0x132419e88728993) (w 0x32b2216c42d094e 0xadc0ee862d1552 0x1a3c3e08633134a 0x11cc23c874d147e)) (q (w 0x280c21d82fb08e2 0x30420684a70bfa 0x1a3c3ca44c98492 0x10ec238874d0c5a) (w 0x1386060840d1406 0x240465484cf0591 0x138424f864905de 0x173c20686050bc6))) (q (q (w 0x2c440d542c98182 0x28fc2e085f50f82 0x10ec2708869099f 0xb2443984a70992) (w 0xcd4216829d186e 0x11ba275c5cf081a 0x11be22b881305c6 0x115c43244ed84e2)) (q (w 0x2a427584ed09ef 0x13da276c01504e2 0xa7413880a909d6 0x3162054c01509da) (w 0xbbc10c8ca90e72 0x13b624f86450c92 0xc8227dc45d0fb9 0x2a427d432181e2)))) (q (q (q (w 0x153e17186648a17 0x50a2aec9790851 0xf7c3e3455f8602 0x23b21efc6050c8e) (w 0x173c07684e1099e 0x1a4441384cf894e 0x15b6333850b0152 0x269421584ef1069)) (q (w 0x28fc2d6868f12be 0x23b42fa874d0e8a 0x1034076824909c2 0x8e419744ef8182) (w 0xbbc3e8881505c6 0x5240a684c90c12 0x324419a84e10f46 0x160e06084a701da))) (q (q (w 0x173c28586670ada 0x164e34888268adb 0x15b6054856d0cce 0x16b22d4ccb311d9) (w 0x28fc01d82fd13fa 0x29a42fe84e50bea 0x13bc27088ed0b52 0x92407680c1081a)) (q (w 0x2a42b68a7289df 0x142c2e785828adb 0x16b62b685e50cce 0x2eac25bc149096d) (w 0x30640768197016a 0x209c3fe829305ba 0x2a42e784a70b5a 0x16fc2dc86670a16))))) (q (q (q (q (w 0x2a4539456d8ada 0xb740cb456d8ada 0xb220cbc6670526 0x16f642085ad81da) (w 0x15b4333850b0152 0x2eb433380a90b26 0x153a285c56d0152 0x178c55d454f8b9e)) (q (w 0x210433388330c0a 0x142e054856d0a16 0x2bba2b6c5650355 0x1f1c1868a21021a) (w 0x2a42858828821b 0x1fc427588388153 0x142e348885289d7 0x21ac333845d09d5))) (q (q (w 0x21ac333850b0152 0xa7441c44eb8152 0x13ac22b88b68a17 0xa0c32144eb8152) (w 0x1dcc3de843b0a3a 0x29844cd42838e8a 0xb744e184710526 0xa0c4af8c2110a6)) (q (w 0x14e429e840d094e 0x23742dc86670a76 0xa0e2f288cb0bc6 0x16e4141854f116d) (w 0x2a6054886b09d6 0x1f72141c5750a51 0x199c2f9829f053a 0xa7427744eb8b9e)))) (q (q (q (w 0x199c2f984eb094e 0x14342c144ef8b9e 0x173c33384eb09de 0x17cc14e8691104e) (w 0x1f72275c5cf0cce 0xa7414f84eb0b7a 0x209c33385cf0be6 0x199c34885f3053a)) (q (w 0x13ae3f2829f8b9e 0x13aa277caa703a5 0x133e14f8869099e 0x26942a7c4f30855) (w 0x1d343a2868f12be 0x30420680ed11da 0x133e33184ce8b27 0x173c2f98c370991))) (q (q (w 0x133c275829f10ba 0x179c42144c98cc6 0x210a264c29f0992 0x252443985ad0f12) (w 0x184414f84eb0992 0x17cc14e8a72853f 0x13dc2e7829f124e 0x110427d429f853e)) (q (w 0x20da220c66712e2 0x160c53944c9853a 0xa4c14e8841104e 0x199c2f285e30b9e) (w 0x65c2c18826899f 0x17942f185cf1082 0x200453b41978cce 0x13de33384eb8482))))))))) (q (q (q (q (q (q (q (q (w 0x13dc2d6c6670921 0x13943338197085a 0x65e14f8441099e 0x65c333846f14e5) (w 0x65e220829f099e 0xb7413a818b106d 0x173c2c188510526 0x179464786670b7e)) (q (w 0x1324168883688df 0x2054460846f116a 0x199c2f285b90b9e 0x143c6108c7485a3) (w 0x32a414486370a2a 0x30412484e1041e 0xa74420882701da 0x16e42e7840d0526))) (q (q (w 0xb4433383350bc6 0xcb40a4891088df 0xa2415b82ef0a2a 0x83c35e82631952) (w 0xcd406080ed0492 0x65c333846f05a2 0xb46054829f0882 0x20cc37284b71921)) (q (w 0xb7413b80b508ae 0x10d441a87fd104e 0x178c2df85b90b9e 0x16b442744b78cce) (w 0x13dc16e89b28993 0x16fc2e784b70992 0x11040cb846f05a2 0x1f94054c29f0152)))) (q (q (q (w 0xa7e2f7829e832f 0x198c432842d1085 0xa7c0cb84570bce 0x214a054c0a91052) (w 0x20e424882410d2a 0x11743f8853b0a7a 0x21ac285886b0cce 0x15d42ce40a98152)) (q (w 0xa7e04781d2832f 0x24ec1e084690f35 0xf7c2c08ae51312 0x2d9c18187c7174e) (w 0xb462f485d7103a 0x20f2031c063021d 0x2a440e87f5015a 0x7a2056c66b12e2))) (q (q (w 0x6dc1138c2702d6 0x30420b5c5d7065e 0x16045d341e98bae 0xf7e03a89e88783) (w 0x214a216c5810a4d 0x1ff2220c7230492 0x129c1f743df87be 0xbbc4af816a88df)) (q (w 0x17f446281490e8a 0x11bc2c98c9111da 0x207420680ed0492 0x5ae46a80490182) (w 0x164c2d480570089 0x12406080ed08de 0x2b4054816b11aa 0x5ae20483ee808b))))) (q (q (q (q (w 0x238c16888c50b26 0x2b441e8049008a 0x11605488cf11aa 0x1844168c0ed1345) (w 0x20f414780a9015a 0x116054804510ae 0x2b9417083030781 0x11bc2c9869685c3)) (q (w 0x20f446a8049110a 0xb7442b82e111c6 0x20740568045056e 0x722022c0a9119e) (w 0x215c07681c98b26 0x12433688bb051e 0x72445d42dd91aa 0x3b446a80490cda))) (q (q (w 0x268c42b41c9907a 0x20f416e80ed0392 0x184405482cf015a 0x175c4624045808a) (w 0x175c60b862c8393 0x231423887450a1e 0x164c50188ed14d2 0x30420680ed0492)) (q (w 0x2b405488d50092 0xb42167c0a908de 0x18441678857051e 0xb3e054883d015a) (w 0x3b427085930391 0x5ae46a804902d6 0x5ac42b828f05cd 0x20f416788e30c0a)))) (q (q (q (w 0x11433580a9015a 0xc046a6404585c6 0x5ae0a486fa815b 0xb3e29e853b0881) (w 0xa0a168ca9f04d1 0x13cc134428386d6 0x1d343a2868f0f76 0x114054886e85bb)) (q (w 0x74c09e842c808b 0xd4451840a98bd2 0x65e1f88196827b 0x18b2170ccd31459) (w 0x15640e942e78916 0xf0618581d286d7 0x1e6a118c2311401 0x4b4099811b0102))) (q (q (w 0x247c17043ef968a 0x99434286e311f2 0x3bc124840d0902 0xb8625382f70f46) (w 0x1652204c57517c9 0x7942cf442d8afa 0x1cec01985050702 0x26245c18a368067)) (q (w 0xe062a885d70c0a 0x13ea220c19b0de5 0x20e441380450566 0x11be41e84571066) (w 0x26ea248c30b19f1 0x92c4da44b7897e 0x11408a89388993 0x45645d865511aa)))))) (q (q (q (q (q (w 0x206a267c5cf13dd 0x5dc02e44e18cd2 0xce619c87a880bb 0x204227bc5ed16e5) (w 0x194c2cd450b851e 0xb9614a82e48b03 0x338a2c1cd0d1a65 0x17843a8459396e2)) (q (w 0x16a619b8cae8b37 0x19fa2d6c6531a29 0x194c1c045bd866e 0x179e1848b348703) (w 0x1ea2f7c2fb1659 0x194c1c6407b80e6 0xcde19b8cd2871b 0xca259c6610965))) (q (q (w 0xce45bb40338ba2 0x176c17489b88ba3 0x1762eb805c8be7 0xcda2f3c6610bcd) (w 0x194406943379626 0x12ce17184b281a7 0x28622fec471156d 0x17f462c4601898e)) (q (w 0x3b424f87c70742 0x20cc3ee814f0b2e 0x115c22e86050ca2 0x173c20688410ffa) (w 0x29622fec5e5008a 0x127c35587c711f6 0x3b4022859717ae 0x21ec1a489c08c07)))) (q (q (q (w 0xbbc41a889b162a 0x23c447d88f90ee2 0x1aac3e3810d12be 0x244428b85150d5a) (w 0x180c5eb849f0942 0x1142068597029e 0x3b43fe88390c0a 0x173c41b87dd14e6)) (q (w 0x210432885e3066a 0x2d5a086c46f0bfa 0x3fc27d45178616 0x29ca086c10d0bfb) (w 0x13ec02280ed1876 0xcdc4f6410d821a 0x3bc47c891f0d0a 0xc5c3d1870301e2))) (q (q (w 0x214c368433785ee 0x14cc279877d134a 0x4ea309c347066a 0x11c43098041102e) (w 0x1434206826f156e 0xd742cb84a1094a 0x1ab44e7814f1222 0x4ee076804517ae)) (q (w 0x3b446482c9109d 0x92466882b284df 0x173c09d826e8593 0x345a09dc5e5021a) (w 0x15fc51b8c59099e 0x127c64687c70282 0x22fc40981c50c0a 0x179402285cf109a))))) (q (q (q (q (w 0x2374163885a8283 0x14ac0cd860304df 0x4ec48884e306ba 0x17940228141029e) (w 0xacc45f413b821a 0x19440a0c8dd10b6 0x4ee022813b058f 0x18b464d857f0c01)) (q (w 0x181432883a1146e 0x179409d87f90fb6 0x4ee08682a10b9e 0x52164c40d0591) (w 0x21442f186030a2a 0x1aac164885b10a6 0x1140a78bd71222 0x181427642c981da))) (q (q (w 0x22fc40981c50bc6 0x173c20682c9109a 0xb1e02282c7008a 0xb1c3fc85e30719) (w 0x4342e782a10276 0x11419e81408277 0x9be13780448283 0x5a209dc4570275)) (q (w 0x4ec19e84570282 0x18bc304836a8277 0xb1e51b81418c5a 0x1bdc29e853b0e51) (w 0x9240e28ca9009a 0x30ec19a82f7081a 0x30ec07e804d81da 0x716022861101da)))) (q (q (q (w 0x664279838905c1 0x3c425383350222 0x198c11941119876 0x6663f687db066a) (w 0x28d451685150fdd 0x43778745081e 0x10343f880410222 0x129c124833505ee)) (q (w 0x117461d80ef01e2 0x153c1324233808a 0x1d14347895f077e 0x8cc49c42c98e9a) (w 0x1a1c086813b038a 0x2ada09dc13b038a 0x2a5c4f285b916fe 0x1034076814f0c22))) (q (q (w 0x4ec6768457117e 0x33b40b4810d008a 0xe1a0b4c10d0276 0x32fc64941c586da) (w 0x9f4638835b0f2e 0x34ac21082e90be6 0x115c4098bc30b72 0x3b40228c3b052e)) (q (w 0x62c0f442338cc6 0xa5c5e185bb0466 0x108422e8ce08467 0x1b434042e1852e) (w 0x6e402e82e500ca 0x5a4119829705c2 0xaca086c10d0276 0x22ec086804511aa))))))) (q (q (q (q (q (q (w 0x238a09dc10d0fea 0x1fd40228611009a 0x132c08a810d10ae 0x13608688570276) (w 0x238c08ac6530559 0x11bc18a88570222 0x11408688bb11aa 0x1bdc1fc8bde8277)) (q (w 0x10a42ae874109e6 0x1a0c16488e71882 0x92419084810d0a 0x271c16e4169881a) (w 0x1034501843b08e2 0x208c21c864a8373 0x2f8416342338af2 0x127c1198b45055b))) (q (q (w 0x11418a881d0372 0x194c302810d11aa 0x2d142d689f68373 0xffc1198cf51432) (w 0x16bc5fb8a3713a2 0x194c0b480ef0372 0x233c08888e30c0a 0xc5440e88850276)) (q (w 0x11445d88d508de 0xa32088c10d10ae 0x19041ae819b0a2a 0x1bbc3de8a2d149a) (w 0x221420680010592 0x3c425382f70492 0x18c2000cc3b01de 0x418a413b8b82)))) (q (q (q (w 0x6086804511aa 0x207461886530791 0x2314237800111c6 0x43442b88bb0222) (w 0x422c804c8003 0x13630883c28003 0x2aaa088c10d1079 0x3b461d80010c22)) (q (w 0x43447180450fea 0x164c1ce888682d3 0x6e6174827d1372 0x44414a807501aa) (w 0x5a408680010bb6 0x5a65bf8a028223 0xa365108d2d16ad 0x18141d085171769))) (q (q (w 0xe7414642958ca6 0x1e6c2df888708d6 0x33dc67a80cb01b2 0xa6403a82d50466) (w 0x181407687f507fe 0x20f42c08b3b0ca6 0x18140b440d9903a 0x408880d90ca6)) (q (w 0x2d1467b40d9821a 0x20f4329881d0466 0x127c08680010222 0x27fc355400181b2) (w 0x3b461d884081b3 0x117441987dd008a 0xe8c577410d907a 0x178c50c85790af6))))) (q (q (q (q (w 0x131c1d141118ca2 0x178c5fb81111242 0x2d943288c711676 0x343a086c10d08de) (w 0x44640e892107fe 0xa2a086c10d1079 0x115c08641698de2 0x9bc3fc410d907a)) (q (w 0x33d42638798851b 0x1be4267848b0ab2 0x3044008235058e 0x42e78b83071a) (w 0x1db211ac5e30c0a 0x1c1c47d88f90d5e 0x8d414642b38e06 0x1fe4060885a846b))) (q (q (w 0x8d600082350ca2 0xcdc38283471559 0xbdc253840d062e 0x15a44408b88851b) (w 0x17fc15742c985ee 0xc6436781130e0a 0x1ae40a8822310ee 0x1cc03d8d2e85ab)) (q (w 0x1f1403dc40702aa 0x3424146821f05aa 0x10d4299850d0592 0x129c68980b50842) (w 0x1fc405887db05ee 0x31443c18249021a 0x1f7c06186830cfa 0x30ec05580f101da)))) (q (q (q (w 0x2c619a8001008a 0x8d216ec0c10f91 0x2c60008d0b0162 0xb7413785e30701) (w 0x30440080450622 0x3c40cc42358002 0x405d810d1876 0x34c3fc84a70fbe)) (q (w 0x2c42728045046a 0x117422b80011a16 0x414b8c968163 0x30ea058c10d0162) (w 0x1df4471867b01e2 0x22144678533022a 0x30c05d88d50092 0x2c4000810d008a))) (q (q (w 0x2d141ff823281a7 0x207451b82c713a2 0x97c32541158ca6 0x666329857b061a) (w 0xffc11983ef19e9 0x28dc08a89d10b5e 0x207430286530332 0xb5403d87d2822b)) (q (w 0x1084462828d043e 0x30c05d881d110a 0x45447182f7086a 0x2d446a824902a6) (w 0x3043fa810d008a 0x14d203dc0b10002 0xb24684807b09ca 0x1e0c08a88e3094e)))))) (q (q (q (q (q (w 0xc84628867d0d06 0x2d420680d30a1a 0x2ec46a8049110a 0x11412481530186) (w 0x406087f5021a 0x2c442b88bb0162 0x2d142bc81108093 0x2cc459d86530b02)) (q (w 0x1fd410b82e911c6 0x434022881d0532 0x1ee02480b11176 0x194c202842108bd) (w 0x12405885db086a 0x85c3fa40d3821a 0x176c0dc41118162 0x34c471811100ea))) (q (q (w 0x11400080b500f6 0x12405888bb021a 0x3043fa8459008b 0x2c442b80b10002) (w 0x402680448003 0xf5405440018162 0x15cc56c40459a46 0x1260b98177104a)) (q (w 0x136359814f121d 0x1ee2e085b30c59 0x9340738b2704c9 0x2c647981048153) (w 0x224a069c2f30631 0x154401940e788ae 0x412019c4e30cc6 0x199c5dd410d8eb2)))) (q (q (q (w 0x45640484d48223 0x30f20b9c08d028d 0x74a0ccc483091e 0xa7408841b9841a) (w 0x8360f581d28223 0x3202119c221088d 0x11044bd4235882a 0x158212fc5431396)) (q (w 0xbf411a426f819e 0x23e462b89cb0876 0xc7a11ac0ed066a 0xa3615f826903ae) (w 0x3b447c891f04bd 0xa745dd425f894e 0x976039825c8533 0x14a16ac043087d))) (q (q (w 0x22ea029c5d90932 0x444e82dd889e 0x1bdc51f87c318be 0x3b44378c2d0dea) (w 0xb960768c5e85c3 0x1e6a170c2e110ad 0x18b42dc86070812 0xb8c24c8b5500f6)) (q (w 0x433589af113a 0xb5411a407b85c2 0x8d647c80ed1396 0x30b45ec86f113f1) (w 0x1ea16ac4a705ee 0x39c03d42e188a2 0x20ba18ac2e10002 0xc5416a88610222))))) (q (q (q (q (w 0xb84076807b0b9e 0xb9c61e407b8002 0x1ec000892a85c3 0x18141d0805280f7) (w 0xb9e1ae8ac880a7 0x2074471865300a5 0x14e000889d00f6 0x131c646431588a2)) (q (w 0xb821b5c57f066f 0xe841b58a37099e 0x1944302880b0b9e 0x1ec00083151142) (w 0x104c21d405380a6 0x1a9c063407b8956 0x1fd2063c3350cee 0x43f3845100a6))) (q (q (w 0x1b5459b42e180a6 0x18242ac80ac862b 0x2ef2056c62d0c5e 0x2a7c5e9436b8bae) (w 0x23e430c4381820a 0x41435686ab139e 0x12640ab80ac8713 0x9d2056c2e30bb2)) (q (w 0x17321c6c28f0306 0x5d40bb83a3082e 0xe8614e877a82eb 0x9a19bc579066d) (w 0xb4408543bf8b82 0xf0e46d852a85a3 0xf260bb888d1029 0x5021eac4c717c1)))) (q (q (q (w 0x3b41c0414195ca 0x348c60181d287df 0x15442e08609030e 0xfe654e8ca8830f) (w 0xf02202c3a30681 0x12da1e0cbed07aa 0xd5465243d5898e 0x103e36c82b48813)) (q (w 0x45648f88f90229 0x19f2077c0ef1561 0x10dc1e144138076 0x2dc34243c386ba) (w 0x194c1564415817a 0x2b633580ac855b 0xe1a21cc71f0d91 0x24c10e446b86a6))) (q (q (w 0x145421f446f8afa 0x2602240c8f91396 0x2a6a0bbc17102ee 0xfec00444b7882e) (w 0xd8c21f44cf87e2 0x2ac06344ed81d6 0x32633180c8818f 0x13ce11286a30db5)) (q (w 0x3b40e78bd91749 0xae413041cf894e 0x3204363817d0d4a 0xa1c0788d370346) (w 0x1bdc3478a3510f6 0x15d457341a38492 0x14d650984288a2f 0x1e7229dc0c10209)))))))) (q (q (q (q (q (q (w 0x2dba29ec2fd033e 0x442542cd859a 0x44d7454f9092 0x4418455d915a) (w 0x4b401480828ac3 0x15844174029825e 0x2cf40008c3c8ac3 0x42c00e842e8b03)) (q (w 0x257c3af86b3017e 0x122425b45938eae 0x42400c8104896f 0xb0c15d8c7c8033) (w 0x42404c84d48b2f 0x3b462b86ab0eaa 0x6420981088b5b 0x1bdc359887f0516))) (q (q (w 0x12941c78a4b0ebe 0x88436786d50b5a 0xc6418e82c30576 0x3262209c0ed179e) (w 0x640848a4b0076 0x25ac43f828b094a 0x1c2c47d8c570d5e 0x2f3c20987030e0e)) (q (w 0x8f4053401981da 0x42c01c8b08847b 0xd62209cb97020a 0xe3a0c9c19315aa) (w 0x7419c435988ea 0x42c21784290072 0x8843664039820a 0xa8615087008b5b)))) (q (q (q (w 0xed61c883b51915 0x18821fcc24907f1 0xa841ef45cd8482 0x44003800d103a) (w 0x15441b542a18fb6 0x5d6305817486d7 0x92405d80c30005 0xf7e05d86a88007)) (q (w 0x5d22ecc4110851 0x14720bac39b072a 0xb6c60c451d971a 0x180e5338bd08c03) (w 0x301a309c5b91531 0x2fc34146198492 0x1e409446218172 0x17842388b2a8c53))) (q (q (w 0x18340228c448c6f 0x2fa42b985c10c16 0x168c21e40458cbe 0x18fe05b867a8c1b) (w 0x180e20686030c65 0x99c2d285ab1505 0x240c680426794f2 0x11ec4724643939e)) (q (w 0xdd428b464b8002 0xfce0b283f286eb 0x42228bc6430ead 0x19560768a29153e) (w 0x2232bc68f1451 0x16a2332c4970912 0x348411245a9879e 0x1a9434186dd01d6))))) (q (q (q (q (w 0xc7c18c81fb0da6 0x7262e781c881d7 0x12e2333c65f1619 0x129c5ac44b98ab6) (w 0xdc41b480088ab7 0x32d4563843e86e3 0x74a336c0ed11f2 0x112c2a742198432)) (q (w 0x153e49588590842 0x167c2ce81f10431 0x129c50141f18562 0x178c56881aa8433) (w 0x19de55a832e8357 0x13aa2f3c4c50bcd 0x13ae42b8671053a 0x2ad416f85770771))) (q (q (w 0x136626c88ea8cf3 0x2ad233dc11b0289 0x29dc0ab893d045e 0x13ae27588268cff) (w 0x1a0625380ed09b1 0xdd2343c3fb1741 0x154c66b43758bda 0x43608684d68aa7)) (q (w 0x62309c6130885 0x129c29f4019829e 0x1a5647389b48d17 0x1a5e31885870c59) (w 0x170e2e38b170b86 0x1cba350c3bb070d 0xc0427746a78bd6 0x5042ac85b10b6e)))) (q (q (q (w 0x50651b866b189e 0x13062bc84c10d4d 0x16642cf86610b09 0x1941b6846a89df) (w 0x1064067843288d7 0xca2353c5dd06a6 0x2ad453d46a9956a 0x246a116c22d0472)) (q (w 0x240c54542398ca6 0x2f431f46b991e2 0x45625381148c7f 0x6e615881e70371) (w 0x103447682810e49 0x285425385f71266 0x3120f3c4df0f7e 0x187c055825b0692))) (q (q (w 0xd8c2148725084a 0x147c20688ed08f6 0x1ef4481895f1266 0x137c3df8775142a) (w 0x103423d8b508157 0x17dc0f380ab1266 0x1ef4481895f094e 0x31600e834a8157)) (q (w 0x183a0f3c5a715f5 0x177c5dc425b883e 0xd606d80348503 0xd2e3f380010fd1) (w 0x107e44e80011159 0x188c0fd83ab1369 0x2bfc578831f0632 0x78e15481e28757)))))) (q (q (q (w 0x10e61b384391a71 0x147e1438d390511 0xb0c18b81db0c39 0x183e4e9842a8b4f) (w 0x1034076894b0515 0x15762e7855c8d77 0x662088c5cf0221 0x175c09e4199891a)) (q (w 0xb6616c838c827b 0x279a070c0e10325 0x1741934193853a 0x17602e8186864f) (w 0x78a0c3c1b903e1 0x10c21c41b98a6e 0x7c629c831483c7 0x8b218ac3bd0769))) (w 0x2dc054416582ca 0x321c0e385ac8153 0x38f 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,6287759928510883833111845737242630),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,6235476935654773530676),(12,2535563673064448460008581669003281),(18,846777897163235461),(19,1153060609606852796),(20,66498447197157976790220944),(21,8117414159882596286597),(22,108313439240333),(23,9002857885867424759941),(25,9335174024613210783912),(26,7231938918596048126085),(28,56497869158019043824780075127055523860),(32,6235476935654773530689),(34,9408879932815751585954),(36,15503483006),(38,15975317264829444726804),(39,77078319276463826516295840),(41,1139537711398051865),(46,9445872514449094074537),(47,936845490254913671),(49,6789122479188201341063),(52,8043699247229109936261),(61,1540300897656692758),(66,136354543149262),(67,1216014784571498502),(68,569517103277352646072343863432),(74,113260906021007),(79,6494042131851214160008),(80,7674638251220450508936),(84,3209972179399069605907),(85,948300458099523999769880616984),(86,139102516682914),(87,1108012517094187174),(88,28412966809682178847457300),(98,1459212463857246217),(99,3099161103420054618116),(100,17249050688),(105,1000352270494106844473351045152),(108,154484739457046),(112,1031441425005715589),(115,136903425523796),(117,29233154995240032919045565305617155740800626343940),(119,1787976885251268612),(121,1139536614907412644),(126,136901278040116),(128,8701468188776658409987367395074069),(134,29319845686869884097708052),(136,1139547610426122409),(138,124834577955048838641868832),(156,1004423675800354956),(157,9335151509363719110844),(158,139103590695117),(160,1139531664957227170),(175,1139516821214609553),(178,8117436684477937098892),(180,210560637779990),(181,9445602263833277620257),(182,12544348973408069525524),(183,15369609380),(185,8191286718314249896081),(186,9408947497255321641123),(187,15369674915),(191,1927609368179474524),(192,1315106069726666756),(195,1153035866635477154),(199,101167217877125),(201,1121502421430075528),(202,810742502202318980),(203,140752992198832),(204,1139534415615606868),(206,138555176222744),(209,71946615459846855299177083151550160942),(213,77380661416341023655182433),(214,126455515504774),(217,846844688952788749982342742023),(220,4021678473083544305710),(226,936862535100989575),(227,2150158271677774314969489882955825),(228,16980549732),(230,231997674965759239698600960165566782870690562478080018),(231,4685936918815998222361),(232,4612122914324849532953),(233,102266259734690),(241,459410047710519335),(243,257522056610770156716539805716),(244,139103590695076),(247,130855843766437),(248,4095636594410358423596),(256,170427658133519),(258,1711436585126035507),(260,128452426897000134244352014),(262,851282595832701090),(263,6308091860250353609142682482032660),(267,4685909891720541642777),(268,38386973855493776128262164),(269,210278847096134445764877484664558861509594870439919636),(280,936844940499099784),(281,96717644530288697423372305),(282,124826276807624029391495172),(284,140204712829133),(286,7674624745369370722440),(301,74357940935341589365407891),(302,7674777876554405118097),(303,15238051006223510855705),(307,37782326446705681499455508),(311,990909028627644563),(312,9482387620504831451221),(313,846777897163456660),(318,846777897163497605),(320,125909249466541),(321,15503843494),(326,96725429056282854917668884),(330,1148557008704020642),(332,9445854496202427998377),(335,837764099563708551),(336,1335320),(342,9408979022452914618530),(343,126035017979635242799349786),(345,11843201526082977316871),(346,1819512527936544812),(355,9445872510600199127202),(356,4685936917165254262831),(357,37480611392548597437677612),(358,869298644079485090),(359,229260254863442),(360,18135842811238431282331656),(362,4685909891719199367190),(363,77380587570800888412184738),(364,9002880402216092803241),(366,16644743264),(368,1139537711398584407),(370,115465033918153988346748953),(371,1540347084392816662),(377,14905541226988472623148),(383,38085074315869460290175015),(384,106115691282594),(385,1148524020670759074),(387,314466089898014508338383159316),(391,1843224),(394,9371981930071911170222),(397,1148554259522642124),(400,463918595878305799),(403,1153060608197386409),(410,67),(411,140204713124047),(412,32039670540121858879045636),(413,216060880781411),(414,140204713124024),(415,896305396087570564),(416,950348591616016516),(417,124804368744580),(421,1139528367697231896),(422,1459221259950268420),(428,1010196854899879905402200621122),(429,1026937276964839556),(432,13208337187768711634951),(434,1468220762757849094),(435,1468229558850871302),(437,139103724937380),(440,981902929958592674),(442,127008962699471),(443,9076838537839242788999),(444,1035945575865442438),(448,2213847997219260776468),(452,232759023736076107084845989908),(453,19647332235236435579535368),(455,15053020595190753755202),(457,923326993851793540),(459,15089914069593136472110),(460,932334193106534532),(462,828758550046113927),(463,986377388634980484),(464,9445854497301805408425),(465,119860593524899),(468,1585320401457225760),(469,4237577169921814795490488230662781812961935392),(470,5192928283219018857163045828108450),(473,9445881518899099697314),(476,9445868003702573760684),(479,1153060608197550268),(480,1153061706232332450),(481,767597181818255697933941399602),(484,140204443983974),(488,9482747977202887205033),(489,886471457437845056170932953120),(490,140202699489448),(491,9445877009802451091630),(492,1035950524204638342),(493,1144045712428294318),(494,115464222261428487545389103),(495,14647097636781151133702),(503,3210003713942310035476),(505,7637821338010592051336),(508,3210012724991264759828),(511,140204377366732),(514,65894242622850078675615876),(516,990909030104211589),(519,262470492037476332793661743148),(521,56497869158021764166160151371535556628),(522,15089733919008555704326),(526,14429888659),(527,139104865665236),(531,923334691372802184),(534,1153051260939264175),(536,125359158239381),(544,127001042673703),(547,11806353092076257017881),(554,1112492474403037348),(562,7121289988698641997972),(563,1531276106215890964),(565,8449568166842706763911),(566,628941247698974383220416757902),(567,932349588282925222),(576,15237483539476121313302),(584,140200551743650),(593,119688342092277903713206338),(599,311992929976338370547801489474),(600,311992929939422362203222278210),(601,9408866404422468894882),(603,17114554581),(604,140751247114413),(608,140204712845519),(609,136354408882380),(612,2150158270771006118239079124811820),(615,14631444613),(620,4686035996358532907030),(624,139103322087600),(629,12953485364),(630,12618036868861837647879),(631,71335109796399012845584558),(633,3910970979345934680080),(634,126035128835760413234176053),(635,8523395679381877997718),(636,841883854657747412419073966085),(637,16711483416),(639,38386604889075008240263193),(643,129757741613220),(645,8449478080004202184840),(651,13023964316573926596644),(653,2535563671855448907461402672087084),(654,886463599641382996314285588558),(655,11438305440068817567750),(656,314474552489432276285918773270),(657,139654687866976),(660,130857387475110),(662,140204444524728),(666,102770058275970783923052564),(669,10330559516384881221654),(670,38387896273771601955954735),(671,4686035996358532931609),(672,11474370266987869290534),(673,12618144956902162350105),(674,26296534932603932594405401),(678,4021840609817492029444),(679,136901278269492),(681,1099005318041018564),(685,38388006895682650913603616),(686,16980549846),(687,67102504206532578171371670),(688,139102583947432),(689,1135037413527748780),(694,1121523315975774305),(695,1148554260462125260),(696,1648386740299874350),(704,9335034403677772824780),(705,9002839869819178000532),(706,1144045712428351662),(710,1157552110176641159),(713,13023815693936053395461),(715,21104029996757999467943174895263260718),(717,66498779337645340180627590),(723,114859759342613973703311405),(724,32040297783470157602545670),(734,262474421489161483201370275844),(737,76473561142185740193128636),(742,106115221495971),(744,462804790350093481308189430282135533568004),(745,2150183032292206961375767458684948),(748,1531274456545263635),(755,1148553159339679906),(759,572017632392921147),(760,38388006895682650913644604),(761,139100570427539),(766,16711483545),(768,1121502422235496596),(769,3210116313280722411545),(774,1540298698364862486),(775,25692699239116721896062996),(777,67103500542410881387511958),(780,4611978786491584479254),(784,14942245541958624911366),(788,6936754982421592703121),(791,1153060608667254972),(793,1387155418501259289),(795,959382182505652317),(799,14499438108649850052614),(801,15385147558008749203492),(805,9371513496330056687701),(806,131401304367238),(810,26296350424617603303677960),(811,238048294379556),(813,1531292598890307652),(818,121510330744965),(819,1148544913673683120),(822,124830667713750492433276953),(827,77378373754329416970027168),(828,633901470964173111270768509090),(829,999919526551486606),(830,1787965337157812228),(831,140750441873570),(832,4686035998007800348697),(833,1823994134176776196),(834,1842008532686258180),(835,140752857964720),(836,15385147558008749203476),(837,4686035998007800373273),(838,9408965512754617868478),(839,3547445),(840,1153058410314866869),(841,2435051291319650533380),(842,3813571725788089097428966604677465285943738412),(843,9335178535360335151292),(844,3318031),(845,3350799),(846,3481873),(847,3547409),(848,995409880617107592),(849,1751958533056086060),(850,1769972931565568044),(851,125908847075475),(852,58337681387912967446872224),(855,3449113),(856,3514649),(857,3547417),(858,29319919505397767626555414),(859,3219739),(860,126035128867289459990233148),(861,3210116313280856506393),(864,3252517),(866,135805055565988),(871,1783483730447679532),(872,14499618272979467206722),(873,1819512527466643500),(874,1842030525603495980),(876,14942340130748496445506),(880,11252991316006586122306),(882,1144031964371361887),(883,4612100396326377136148),(885,140204444647608),(886,1860056471401144358),(888,3137847),(891,3547447),(895,208915598762076),(902,3547457),(903,3252549),(905,101553347880813606199631905),(906,119688268305299409180672066),(910,3252585),(913,1878068121400131634),(915,14610298737421724516418),(916,1945622115810689074),(925,1121526064957112516),(927,136904230830104),(929,19647332181193240051105812),(935,139103590449316),(937,954843394345042004),(941,29319845686888028522807328),(942,864771401797632064),(944,1134987379439861884),(945,1143994578694602878),(947,15385147564608570695757),(948,37783433336941040001228877),(949,3481957),(959,963850593599782998),(966,1035908187637710950),(969,684627416702812184),(971,1008886589873487968),(972,981897982156111924),(973,136354073264332),(975,14020088513050138288205),(976,1148555360644636767),(979,126035128867289459990429732),(981,27808430103891370167156756),(983,1148553160883421371),(984,139104932913336),(989,15384967400829514850324),(997,1787965337627713540),(1010,136902083084312),(1017,1711436585126060123),(1021,1108012515215138985),(1025,9076798001593970114583),(1030,58337607600936672474448025),(1036,126455716831366),(1039,1031445275242807444),(1041,140754602811568),(1053,15089828501747556081668),(1059,16980336855),(1071,38388006895683750760792096),(1078,96718677692073663508422681),(1082,140204712960181),(1083,4685909893919564873760),(1087,170428463259667),(1091,136349240836228),(1095,140204712845505),(1109,4685968444013389815833),(1131,2619734905938841247748),(1135,32040297616812779986280454),(1139,12618036870511105556559),(1140,309514329740841444447195701270),(1142,1540282755446382614),(1143,1878069770868924493),(1144,3416421),(1146,28412966809682178847457288),(1148,3383639),(1149,3383607),(1150,2287567419519688425480),(1151,2287634973514098982932),(1152,3136225744846726570006),(1153,3416445),(1154,37782916796576829731733536),(1155,37783433354953239219109968),(1156,37783433354953239219109920),(1157,37783433323428041827393568),(1159,1261055726567235604),(1161,1589840493758890006),(1162,1544804497485185046),(1163,1540282755446104086),(1164,170428463489046),(1166,140204444541112),(1167,3383679),(1168,1148517422460141730),(1169,12416393280),(1170,16443154556),(1173,12080283700),(1174,12885590080),(1175,1253460),(1176,136899398893592),(1177,688152),(1179,10201333784),(1180,786456),(1183,140751381332143),(1184,136350247157824),(1185,1860053722890649650),(1186,15385147574503235821645),(1187,1148557009576755388),(1190,1445708812874547232),(1191,38387896273767753061204000),(1192,38387453493361538668937248),(1194,3121461),(1195,7932847631706153353351),(1197,255044968012293734397450125334),(1199,3416405),(1201,1878030185027371028),(1203,29319919527919614859722784),(1204,1589840494832894014),(1205,3514721),(1206,990912327162527892),(1207,19647332235247982129446932),(1209,428359293447726618612752400430),(1210,1927609368179343420),(1211,3449173),(1213,115465033918161135642271766),(1215,4612100396326712680473),(1216,125909249728676),(1217,1720444885033402430),(1218,12416393268),(1219,1315079681447600149),(1220,9445881522748867313852),(1222,1720444885033271361),(1224,4685909891719199326233),(1225,38387453479834795660148768),(1226,38387896273750158727315488),(1227,2629943),(1229,1112492474403037332),(1230,828746454143238280),(1234,1387155418031357977),(1235,136905774579798),(1236,136905640345652),(1238,4685765756189017423904),(1239,16980549716),(1240,130855843790957),(1242,262470492037476332793191841836),(1244,1098981675520925843),(1245,119860593524904),(1246,968383332164452484),(1250,9445881489759491457177),(1252,1540278906014556182),(1253,1860038328989302806),(1255,3416373),(1256,140754468577468),(1258,25692699239112873404039188),(1260,14362550358),(1261,1253462),(1264,3514709),(1266,1153058410314768553),(1269,7674777876553801015436),(1273,1153052360450875589),(1277,869295894495019144),(1281,3468402264857574031380),(1282,1391681012522254396),(1283,38388006873149807557754918),(1284,1396185707835703334),(1285,6789217066326187851929),(1287,4686035995257544867872),(1290,3449175),(1291,1724930340168548422),(1293,4686022485557972975654),(1295,1711498158918287452),(1296,1139514621721690274),(1298,1878069772278267964),(1299,37783433305411993916112928),(1300,169328817643556),(1303,1720545490481061935),(1305,1441221704109391904),(1306,170428463489062),(1307,139100905914530),(1308,38387896215219308503482400),(1311,3514711),(1313,3210102802481169088534),(1315,38388006895679902000398401),(1317,12987070831176427241489),(1319,1711437685778513980),(1320,29319919527907518889558048),(1321,1531305793096949828),(1323,1148555905367113890),(1325,140753461969069),(1326,9445868003702574022860),(1327,136903559659604),(1330,1139534415548506272),(1332,3468379744108309430294),(1333,3468379737511440990233),(1335,19647258394216945212899336),(1336,16711483476),(1337,16711483488),(1338,139654687866964),(1342,3121493),(1343,4949474988139360298996830359486549),(1344,936845490254913669),(1347,15200680126069894455316),(1348,136904230830164),(1350,1121530463137833144),(1351,103915996954786),(1352,1445724207111176252),(1353,1711436584052219964),(1354,15385147558010427047996),(1360,11363577184513824161817),(1361,2398355979149968146454),(1362,1860056471401144342),(1364,314470321470415540720478142508),(1367,1878051627853299732),(1369,1121523316177813670),(1370,106115557081250),(1371,27808430166941764950343700),(1374,257522661627167870579594543126),(1376,1148524020469465248),(1378,12987070831176964505632),(1381,13208765030283403345958),(1383,309521885785499995704404844612),(1385,1022420481855627428),(1386,1022418282630906004),(1389,208924121587772),(1392,15089819494548301324294),(1393,134155788370125),(1396,77380661402821425928437922),(1397,93701196901652660139024406),(1398,9445602261634590810272),(1400,1711436584052072507),(1401,9408965508355497582782),(1402,1117007068609527953),(1403,136353871487108),(1404,1720444884831576111),(1405,257522057164172478927826354196),(1406,170427591024662),(1407,114859759342597481028755488),(1410,886461786031288140784654999584),(1411,10330559504839539302405),(1412,6896281739058667973788143892611076),(1418,881516070503235683983752314957),(1419,130857387704535),(1420,140203236540631),(1421,108864805675144),(1424,11806488233050628382752),(1425,981897982156251301),(1428,68916594074378699415814276),(1431,564564738657337358001124933777),(1433,4685765761686911189014),(1437,140204712566957),(1438,981902380337037398),(1439,9408947493957323702462),(1441,19647332235236435579551764),(1443,76473561164703735578198178),(1444,9408947485158948569250),(1445,16644784337),(1449,1585320401323024416),(1450,16980222145),(1454,1148554809681100897),(1456,122408425186410819356295234),(1457,135255434059942),(1460,12987070831177568526368),(1462,12986944723789791100945),(1466,1098984424299995299),(1470,309514329408786528776199782420),(1472,7859141737249454276770),(1476,1396172513696170031),(1477,421967749342159459622477478531062644752388),(1480,1148547662855405744),(1481,11806208974138261053457),(1482,1148553160413692102),(1483,12544240884268098854917),(1484,14020088513050138124341),(1487,1153060609606852828),(1488,1153047412648550576),(1489,29319919527919614859411478),(1492,7010550965915685666961),(1495,309514329740872988338164072470),(1496,1148524020201029785),(1499,7674638263316085088392),(1501,1153058410180960440),(1502,1099008066954502308),(1504,1121526065091354820),(1505,139104933036216),(1507,1121527164602982497),(1510,1540353673946374166),(1511,4612122917624860639254),(1512,1540278906820018201),(1513,169328817643540),(1514,15385156583352496177205),(1515,10330613566177009647636),(1516,12655038445049581412374),(1520,140754602934447),(1523,140203236540623),(1525,8449559153044570308740),(1526,140754602811582),(1527,140204444229813),(1530,127008962683044),(1531,140204713099439),(1532,1153045214564941984),(1533,15053034108739421585474),(1535,129757741613093),(1536,1400686560898859058),(1538,2398355985747843219478),(1540,16644120592),(1541,11363757346092111798297),(1545,1139536614907412668),(1546,1148555910400819431),(1549,14093884498192760496193),(1551,8191286718314249896071),(1552,1878068121400131637),(1554,9445804952206936891567),(1556,130857387614374),(1557,1396185707835703318),(1558,1396185707835727894),(1559,11437553330685716373529),(1560,140204712960220),(1561,136349240860804),(1562,11806479192865823432736),(1565,4685909891720541642774),(1566,981901280825409620),(1567,1148517422661386385),(1568,123314344747336099095494722),(1569,1108012514275614889),(1571,11363649242107861958661),(1572,140203236311206),(1574,38388006954232195318456352),(1577,15385147560759206117436),(1578,981897982155882520),(1580,633901773896676362166604251298),(1581,15385147558008279416877),(1584,14020088513049668362285),(1586,1540340480276619286),(1588,3468402264857574055956),(1589,6896247072506069346554818867683349),(1590,572024229797994543),(1591,1400689311288770625),(1593,9261373532570748764310),(1595,14093884498193632993367),(1596,14020088513049064382509),(1598,2576128491667288936085707345477676),(1599,1022438075987951764),(1600,30830043577577798159613956),(1601,274854425459296709797646221316),(1604,210469454010749894714980565017),(1608,3468379745756368805908),(1610,140754468847821),(1612,262470492037476332790507159556),(1614,1067474069577007252),(1616,119687567288493311217205314),(1619,1022421581635739802),(1620,1396163717401845785),(1621,12544240884268099321933),(1626,1860038328989302809),(1627,1720444884832075841),(1629,15385134050510213890067),(1631,113812608196743),(1633,13134550210374361653293),(1638,11363649248705133256724),(1640,227056332455986),(1644,32040223973969267557703684),(1646,1135026966690889852),(1647,8301904129064598519968),(1653,125907236135081),(1658,77380661420849020724936866),(1659,9408979010358152175778),(1663,14020088505352482988085),(1664,114859316620739711664037924),(1668,14905446628856040955950),(1672,1153045214564942032),(1680,10330320810210796642311),(1681,102266461036706),(1683,95669055668379),(1696,11363685274753373192237),(1700,1153060608197492932),(1704,1824030971037630470),(1707,101166412513425),(1710,136349710737540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721028 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeaa001c3350005 0x151c5ff422d8dfe 0xd142118cff0c86 0x154a1c6c2c11206) (w 0x12d468843ab86a2 0x90c12e43b5890a 0xef61618b9284bb 0x2972022c4bb0089)) (q (w 0x82c293442393e6 0x82e2f485c114ae 0x187a21cc6710d21 0x2b82231c5f908c6) (w 0x1236085810901d2 0x12d60a780ed1745 0xa1a29bc3570a11 0x10ea154c2ab0552))) (q (q (w 0xaae0768bd10b52 0x45229cc51912f5 0x45635586b30ebe 0x11b22a9c45711c1) (w 0x3c455e405180a2 0x15cc0d5446d86c6 0x12fc32441ab8cb2 0x117447045a98c16)) (q (w 0x1e8447045ad8fee 0x243c10d8c908d23 0x53c060840d01da 0x154c45e888911b2) (w 0x16c4348421b8b5a 0x22f425388e50dd6 0x86c438829d0aa6 0x1f522d8c8e1107e)))) (q (q (q (w 0x29a40a6819b1aae 0x92407685b11922 0x30410d8871053a 0x154c45e840d0b5a) (w 0xcca10dc83f11c2 0xe1a2d6c14905b6 0x16141ed834507e2 0x142c1dc82150856)) (q (w 0x2084081805713f6 0x2d430041038482 0x1acc4af85ad0206 0x3b4476874d0e8a) (w 0x2fbc47284a7081a 0x17941208553117a 0x16fc16c82970ce2 0x153c41f89a90872))) (q (q (w 0x23840ce88e10436 0x239410b819c8207 0xa5c08188710dd6 0x20fc10d854f1352) (w 0x40e2a988bd11c2 0x158a0cec2f10631 0x2b120f9c1f3078a 0x235c35d4215829e)) (q (w 0x1e6210dc0ed11fa 0x2ba42d482370972 0x178c400865917da 0xaec1278c0485b3) (w 0xace07682b2878b 0x23ec47c89c9050d 0x19f431084f887b7 0x9fc2d386cf0da6))))) (q (q (q (q (w 0x143c3918251049e 0x240c4af81a1033e 0x3f626580fc8857 0x127227cc6210da5) (w 0x216a1c8c3910736 0x13ac42185e3042e 0x212c49580fd109a 0x143e22e87df0896)) (q (w 0x129c52385111899 0x103423d84b48aa7 0x13ac421845d0fbe 0x24ac07e884d0a9e) (w 0x86a2b1c44b1096 0x2adc00c80bf0172 0x127c21b82d905de 0x11ec42285150ac6))) (q (q (w 0x542a9885b081a 0x1f7c0a78853104e 0x24ac225884b08ba 0x13ac42180fd109a) (w 0x2bac21544378a9e 0x1aec38686f70d66 0x3b421e874d0e8a 0x211432c82d905de)) (q (w 0x542a9885b0a1e 0x259c24f8853104e 0x1f7c0a7840d086e 0x212c275884308ba) (w 0x153c495847b0896 0x2d7216cc0fd109a 0x12d442d842b893e 0x1f7c27588430d16)))) (q (q (q (w 0x21342a7847b08ba 0x212c495840d01fa 0x3f616c88510896 0x18c216cc1b90c3d) (w 0x101c02f44378b6e 0xbd4351405f848a 0x3f607e885689d7 0x19c419682cd0661)) (q (w 0x120c2478b3c859b 0xa062718280865b 0x27e55a8165013d 0x2f6425389171809) (w 0x12244b64165829e 0x123e07682d48907 0x5540908ba91569 0x143e1828ab48243))) (q (q (w 0x14564578103113d 0x19c457683010599 0x17541498b750526 0xb3628c85428527) (w 0x2c22149c29301f9 0x11ec214454f972e 0x64c108820c8aa7 0xac40c3838513f6)) (q (w 0x9042e683310666 0xbfa0c9c671053a 0xb1410c828919a2 0x9245e980ed1952) (w 0x1a3c37b840d08f6 0x3040b687370e82 0x64c4188311041b 0x8442b085148423)))))) (q (q (q (q (q (w 0x11440c9882f0326 0x19e2108c44b0526 0x64c3ee42938646 0x29ca108c45d0422) (w 0x20ba0c9c2110326 0x8464198831041a 0x258a0c9c1570325 0x14ec5be86ad0b56)) (q (w 0x2aa40f842ff8182 0x269c00088a08647 0x822198cbc3067a 0x8042b4819f145e) (w 0xebc2a6420185fa 0x3be077843c8413 0x4fa199cb530825 0x32ea09fc14307c2))) (q (q (w 0x8ec25c424d849a 0xcf61b884428477 0x134a12dc25b0025 0x16945cc43858a2e) (w 0xf8622b88bc875f 0x2e6228bc0011145 0x197414c454d92aa 0x158e16186d48533)) (q (w 0x16ac2d1854d04c5 0xebc13145ad8582 0x16c65128744875f 0x1806245849b1879) (w 0x160a338c6711775 0x53c55b80b51886 0x10342f2867110e6 0x3b422b88bf0c96)))) (q (q (q (w 0x8322c1c45d0ff2 0x4081864b83a2 0x3f233cc7f90ce3 0x115c45f86790b06) (w 0x3f42ea829708ba 0x115c22e88bf0cf2 0x6cc15545839162 0x11dc47d88f90d62)) (q (w 0x25fc37186e908fe 0x103407680c10c66 0x6ce00081030582 0x40a21cc5e50871) (w 0x210233cc00102da 0x160e53a844b0b06 0x1a4612a80d104f5 0x193a01ec03d0555))) (q (q (w 0xa5c48e42ab982a 0x40c10686a381fa 0x8362c1892d0002 0x2b6c18f81d701d5) (w 0x240c358870304c2 0x1bbc37a88fb139e 0xb0405e80b7029e 0x2e645fd861e81d7)) (q (w 0x23e456d860d0daa 0x1aac0eb84a51206 0x195453788f50d5a 0x320401d80430212) (w 0xbd417880eb0512 0x3b419a82c10a8a 0x2f405b8249029e 0x151417781aa81d7))))) (q (q (q (q (w 0x75e2c1820d029e 0x17942bf84c70555 0x4cc09b81308557 0x2d72040c4970102) (w 0x12440408cdd098e 0x14341e484b70356 0x145405a81d7056e 0x160c10680eb086a)) (q (w 0x20612c80530a1a 0x1b641d284b719b9 0x10c05884a50942 0x1a9415586c70a3e) (w 0x143446c8515056a 0x14c0a78435066a 0xbbc124828904b2 0x23ec65482f105ea))) (q (q (w 0x2c60768bd70d56 0x2c4075c2c117a5 0x1ac44e7870b051a 0x3b40408bd70d5a) (w 0x206106814f0b06 0x1a8a058c2f10789 0xeb2040c5830102 0xa6432e829d0b66)) (q (w 0x14342c183c90102 0x315469184b88103 0x12fc263830b0922 0x14341e48b5d0356) (w 0x32da09bc65908ba 0x66c48f85270aca 0x17dc5278a070f5a 0x83622e893083af)))) (q (q (q (w 0x2a32155cc651565 0x1fa2185c5d5052e 0xf740d143ad88b6 0x308439487050f7a) (w 0xb042068249066a 0x28a20d1c2f70bee 0x68c27484e70a9a 0x26320d1c2c10bee)) (q (w 0x1c5461084ad0f7a 0x1df438e81d70676 0x68c3f6852f09c6 0xb0402285830bee) (w 0x116c3f887e10082 0xa8419a85e50a1a 0x103418580fd0492 0x1cfc0c983ad041a))) (q (q (w 0xd2c22d88a28083 0x108402083e10002 0xfc0014041841a 0x30ec635816c8007) (w 0x17c43de82c112be 0x11ec20683351836 0xfc09b8582807f 0x1fdc3f481930fc2)) (q (w 0x834210845d0696 0xa12020c44b0082 0xe12482870006 0x13ea022c5171125) (w 0x13742b640418082 0x5b652d8490826f 0xbf423d82d90c35 0x97c26c88610f5a))))))) (q (q (q (q (q (q (w 0x3b42fb868b094e 0x22c18681448347 0x24845478628828b 0x75e0668117028a) (w 0x51409480791241 0x83600484048253 0x3f42f283d113c9 0x2b3a142c4571066)) (q (w 0x1c743688715068e 0x12b425585330efa 0x40c19a85f70a7e 0x24742c1430b881a) (w 0x20cc00a82970616 0x219445180451166 0x3f4020850d116e 0x39c22b844b050a))) (q (q (w 0x5607e843908a2 0x2242022c00f0419 0x227c22580e78d16 0x24745e1858308a2) (w 0x3f402085e5052e 0x64c496882f002a 0x112c418420d88a2 0x43d88297050b)) (q (w 0x1452185c20d01fa 0x16343bf430d8896 0x283c15b827d1372 0xa5c4f2891d0b06) (w 0x3f42ea85e51062 0x1084185830d08f6 0x10400a814f041a 0x10ac2c1433b8896)))) (q (q (q (w 0x11ec2068217096a 0x1084185830d0082 0xcee19d8015041a 0xc2c18681a30101) (w 0x218c00a820d0842 0x1040c9833b0896 0x560c9833b1052 0x17420d1c44b1151)) (q (w 0x2242106c0b9017e 0x134a185c4510896 0x1144186433b92d2 0x61c1be87fa861b) (w 0x61e302894718b2 0x61c23483370b01 0x2d74151844b192a 0x64c3d885730356))) (q (q (w 0x96422885cf0bca 0xf2400a804101fe 0x61e2c186510a1a 0x96402984571145) (w 0x112c0d5c041002a 0x4441424187830e 0x6bc1bd8ab28547 0xcc2a8836b1782)) (q (w 0xce00a82590f62 0x1f2c34982210d9d 0xae408580e501d2 0x218c0a78bd71466) (w 0x311c0ee88310222 0x1ac438186331542 0x1bbc37a88fb139e 0x22940608249066a))))) (q (q (q (q (w 0x10400a825900a6 0x25ac620833283bb 0x1c2c254895f0d5e 0x28cc4c987050e0e) (w 0x320434281f90406 0x30b4504887f01d2 0x444431814f05ee 0xcd42868c471062)) (q (w 0x14c45280c10492 0x446020801504b2 0x28cc15f8a2f11bd 0xbdc50483190572) (w 0x218a1a5c249029e 0x1434074834b0546 0x273c38286e3123e 0x6ac01981dd0222))) (q (q (w 0x68c18581870896 0x10400a825900a6 0x1f34171815e8547 0x14ec616814d10c6) (w 0x44437486b10546 0x203c0d5803303ba 0x68c18581870896 0x10400a825900a6)) (q (w 0x5f40f389d48067 0x57e15c896e8223 0x22420c3c25704b5 0xec46f41a383a2) (w 0x1acc48c810703fe 0xb1415e874d0dee 0x1034301843d1486 0x22dc44980ed0182)))) (q (q (q (w 0x218a01dc2491146 0x22440e881ab8326 0x17dc6378c2c83bb 0x23ec1e1866c83cf) (w 0x92430186330dc6 0x24b414c821084af 0x185c1608583150e 0x1c8c1fc85f70c2a)) (q (w 0x1c6c37788fb0c7e 0xd9c2d984dd050e 0xd741e7852b03c6 0x1794286843d0876) (w 0x114422b8249066a 0x54019830d0896 0x78e02080ed0336 0x2f4c0bd82bd11bd))) (q (q (w 0x7fc363863f04ca 0x1bdc3478ca90a3e 0xcd428681e30e9a 0x54019830d0492) (w 0x1c8a0bdc04101da 0x2042fb8c77026e 0x1d1451f882f0f82 0x143401d8bd10c96)) (q (w 0x114422b80410492 0x54019830d0896 0x5ec16787448077 0x96401d804303c6) (w 0x7744514137802a 0x112c22884570082 0x5ee00a8033061a 0xb3c083847f0079)))))) (q (q (q (q (q (w 0x964060842908ce 0x20201ec95f01da 0xf4449882f094e 0x1bbc37a86b1147e) (w 0xec09b828914d2 0x924286817b01da 0x114422b8041002a 0x24b201dc033061a)) (q (w 0x204345803d8326 0x5ec2068893105e 0x114422b80410076 0xaaa01dc033061a) (w 0x1bdc50a82890336 0x129c63b87c30f7e 0x20bc5e380810aca 0x541248893112a))) (q (q (w 0xcc186845108ae 0x20602080ed0076 0xe8438e853104e1 0xb1415e88650d9e) (w 0xa240ff82570582 0x22cc10785d309c6 0x30432588b71066 0x179428680ed0102)) (q (w 0x115c0208249066a 0xec00a8033061a 0x350430e401582f6 0xa5c07e4033858a) (w 0x106238897e8077 0x25ba040c2f70c31 0x109209bc24905ee 0x13aa0bdc40d08f6)))) (q (q (q (w 0xb6c07e41dd85e2 0x7fe37b8a3483c7 0x5f61a4817d15f5 0x4fa108c63701f9) (w 0xbc07e413f822e 0x95e0cf828a805f 0x96e0cf81a109f1 0x8b2138c5651361)) (q (w 0x37c07e428988c6 0x15ec612864681bf 0xa6626283b2852f 0x1a52142c4350509) (w 0xc7c2d5824b03f6 0x98c146847510da 0x273c34488f90e16 0xb0435686ab0d62))) (q (q (w 0x1641f642a3829e 0x1acc3aa8109042a 0x1b443a688f90e62 0x1294650867d087a) (w 0x2e8c05f80b90b7a 0x53c0768ab7179e 0x20e441585fd0fba 0x20dc1d281931052)) (q (w 0x20fc23d840d002a 0xa144188451105e 0x19e40268740850b 0x13641881931052) (w 0x1b9a06ac0d501f9 0x11f434442ab8582 0x3f2167c6ad0546 0xa8c085425584aa))))) (q (q (q (q (w 0x132413142a3829e 0xc6418f81fb051a 0x17e423a8a2683f7 0xf5401f884084c7) (w 0x114441781931052 0x112c4188285107e 0x20fc23d8a70851b 0x20a40a784fa85b7)) (q (w 0xfac482430d8326 0x96c10d434b8a92 0x33d417781d50032 0x178c30586590c92) (w 0x3b461d80b11082 0x20bc02680bf0172 0x26ec2fe87dd08a2 0x20a43fe88391056))) (q (q (w 0x20c400a88370326 0xfc40b68bec809b 0x1ff40b6c5790cb2 0x26340b6884083ab) (w 0x1ff42698755123e 0x2fb20b6c1931052 0x754372421b8cb2 0xa34142804d02da)) (q (w 0xc3441f82db0896 0x5b614880fc809b 0x3f20c1c18301f9 0x9e407e41d584ea) (w 0x63e0c780fc84eb 0x3f213bc27701f9 0x9cc07e427984f6 0x9ee13e80fc84e7)))) (q (q (q (w 0x3f206dc0db01f9 0x32c07e40cd819a 0x34606880fc8197 0x3f2135c26b01f9) (w 0x176c07e427d8baa 0xa362f080fc850b 0x3f2148c5df01f9 0xa3c07e426d84da)) (q (w 0x6260c480fc851f 0x3f2129c25301f9 0x62c07e42d385a6 0x6460c880fc8317) (w 0x652152c2590549 0x964176419584b2 0xba617480fc85b7 0x3f2176c92501f9))) (q (q (w 0x2a3c07e430d93ca 0x9601280fc86cf 0x3f21b5ca2101f9 0x2b5407e43a195a6) (w 0xece20e80fc875b 0x3f21e1cb3b01f9 0x21d407e43c59702 0xf3e12c8bea8793)) (q (w 0x3f21e8cc3f01f9 0x115407e43d58b36 0xfb667b80fc87bb 0x3f2202c50b01f9) (w 0x266c07e441d9242 0x10ae50580fc884b 0x3f221cc9b901f9 0xa5407e443b8be6)))))))) (q (q (q (q (q (q (q (w 0x14e12c8052852b 0x3f2070c0e101f9 0x964170445599be 0xb8623280fc84b3) (w 0x3f201ac03501f9 0x102407e445b8d22 0xa0614080fc8813 0x3f20ebc1d701f9)) (q (w 0x100405340fd8252 0x227400a8896814f 0x100627185368253 0x9e2231c8ef1369) (w 0x1422232c25305a6 0xaec2b143ad875a 0x3f40a2836688cf 0x11a41db879a81fb))) (q (q (w 0x273c48183ae828b 0x40e0008102875f 0x12e64e7895f0a69 0xaa42d585530595) (w 0x257c47d828715fa 0x1d0c0ec86ad0d56 0x37c4488b4317ae 0xa1e0a788a9016a)) (q (w 0x314a154c18b0a0d 0x11ec15582c1071a 0x5860b084548597 0xf3c1a083f108d5) (w 0xd4c0bb8419008a 0x106420b80448683 0xe6403281c4808b 0x16a42c3868c838b)))) (q (q (q (w 0x1ebc04981d2871b 0xf3e2bc84c707ca 0x6462aa81910a0d 0x32d42a185390469) (w 0x247c47c84a701da 0x33d42c3864e846b 0x11ae2dd8b3e88ab 0x24221a0c4170681)) (q (w 0x9c62fb894f04e2 0x15e4269849f08d5 0x11ae2bc846a882f 0x238a1bcc37907b2) (w 0x21ba1ecc68b0922 0x22ec0bb83d90602 0x22b41a98191089e 0x1084499844508a2))) (q (q (w 0x20f40328404898f 0x13262288177080b 0xeb62ee80df0759 0xa9c0e2838d001d) (w 0x24b434588e3075a 0x2c00284c70992 0x1084499845302ee 0x1144456844f1176)) (q (w 0x141c0b786c5088a 0x2e4c085c106a6 0xde41c683cf0f35 0x22b434583d911c6) (w 0x24cc0bb892d0b82 0x1b140c884450842 0x2c283816f17ea 0xd4c22784511176))))) (q (q (q (q (w 0x78c22d41c59302 0x384147883c854f 0x2c0e282a7110e 0x1022005c4510bba) (w 0x156c47140e18cca 0xadc63f81450c8a 0x844443845b01a2 0x21ba0a2c5c70b82)) (q (w 0x191c471868b080a 0x17740bb8145098e 0x170422288ad0d8a 0x534283858f0b12) (w 0x22ec21089330fa6 0xfc4070844f08a2 0x26042e3800b080e 0x62c41e400b86a6))) (q (q (w 0xdaa005c4510016 0x20f2070c625085a 0x2c47085510552 0x1662005c45106a6) (w 0x51655a822f0afa 0x156c24f846b11c5 0xb6c0a782b1070a 0x2d2c3cd8145125a)) (q (w 0x5dc2808489092e 0x113c45d84211266 0x23842388445115a 0xadc00584510932) (w 0x1eda0a2c1eb02f2 0x24b467f81c58cae 0x7ae0bc82b711c2 0x156c0a689eb0fa5)))) (q (q (q (w 0x8bc49f866111c6 0x49c5a5879b156a 0xadc23884890246 0x2b8c2a381eb024f) (w 0x17740bb81450a06 0x22ec210893306a6 0x11c422288ad089e 0x2c228849911c2)) (q (w 0x238409388ba828b 0x238c4b58416824f 0xac42ad87b50f36 0xb6c0a78cff0912) (w 0x151c2aa8127125a 0x5140b789810a0e 0x24cc1a98177056e 0x22b422788bb0842))) (q (q (w 0x12644708471088a 0x1152093c00b08a2 0x21b426982ef093e 0x1ed4471870d12d6) (w 0x53c67f855b0f6e 0x15ba0a2c5470582 0x19845a4864708d2 0xa9419441eb8606)) (q (w 0x1e6c12e82450602 0x5240a684890fa6 0x129c483890907ce 0x21bc0f588e30bee) (w 0x17042a38555028a 0x1b140b789810a0e 0x24cc229835302ee 0x22b422788bb0842)))))) (q (q (q (q (q (w 0x12644708471088a 0x49e093800b08a2 0x97412280690329 0x2d2c0a4814d0fa6) (w 0x2a46a840698f36 0x1b4c0ca88f909da 0x9043aa820703e2 0x28e44a782bd058a)) (q (w 0x1a42ad827109a6 0x17dc0bc88d5110a 0x1e6c1e38b4b094e 0x53405187d280d3) (w 0x7b413883e30292 0x1e6c03481e503de 0x129c24484971696 0x20f2034c47111c6))) (q (q (w 0x125c3cd88230482 0x24cc03486610912 0x22b422788bb0842 0x1264470800b088a) (w 0x8b2034c12708a2 0x129425084d7038a 0x190c1c287050eae 0x1a449682c1029e)) (q (w 0x1264470812702f2 0x2214210893308e2 0x1144456844f1176 0x112034c00b088a) (w 0x177440f8c7f15c6 0x2bd2022c06906a6 0x106457a40a3819e 0x3282051c0a3103e)))) (q (q (q (w 0x25ac33e84d51496 0xb44374805900b6 0x1f4c02280b504d2 0x22141f3840707e2) (w 0x53c05482c111aa 0x22ec2108933125a 0x111422888ad089e 0x23e417340458016)) (q (w 0x15c371881f070e 0xe0432a8a29016a 0x1114456835301da 0x22ec499814f00d2) (w 0x2c160844f08a2 0x1160228421125a 0x30c446781cf11c5 0x24b402288e100a6))) (q (q (w 0x113c45d84211266 0x2c2228451115a 0x3522029c17900d2 0x49404f40a98cd6) (w 0xbbc02b832f0fa6 0xfe40838149029a 0x9a437486b107de 0x41204fc0ed016a)) (q (w 0x23ec3588ca902d6 0x99415b86e30dd2 0x2d40768249013e 0x5dc3438341103e) (w 0x113c45d84211266 0x1a40bc8445115a 0x9040c6800b08a2 0xe74354409f80a6))))) (q (q (q (q (w 0x2b8c04141258482 0x20e08c812f194e 0x8742c58051070d 0xc9404181d3011e) (w 0x55c02f8125035e 0x221c619868105de 0x27c33088e30d4e 0x5dc675818d0482)) (q (w 0x113c45d84211266 0x2a44708445115a 0x17741a9806900a6 0x146228883d08a2) (w 0x1f4c20382450145 0x22ec2108933029a 0x14e034844f08a2 0x20ea02fc4511079))) (q (q (w 0xa8c082838f0036 0x11f4167874511ce 0xb041d785ad08ea 0x5dc4968045028a) (w 0x235444284211266 0x1114456844f1176 0x2fd446786c50016 0x1704228874f11c2)) (q (w 0x2d428385550a8e 0xd4c028898118fe 0x66c06c404580d2 0x37461981bd020a) (w 0x90407682490d4e 0x2c2108933008a 0x2d42288445115a 0xd4c028898118fe)))) (q (q (q (w 0x21ba005c05f00d2 0x22ec005814f00a6 0x1084228844f1266 0x23e4253897a8017) (w 0x3ec60f4045923e 0x14e225883c80a3 0x29ca001c0c10005 0x17c2b0883d009a)) (q (w 0x84c1f2404d80a6 0x156048805480a7 0xe621783a70071 0xa2201fc03f0205) (w 0x9e202fc3cb0582 0xa5c51b406994a6 0x20e1fd855713a2 0x1c6c3c585710a39))) (q (q (w 0x25c04c831e811f 0x11240c9841e8123 0x89c0264097889e 0x28e14d804c813f) (w 0x22c2054c5eb0531 0x13206ec8a10002 0x24c1f2406f80de 0x2cf449f81d28127)) (q (w 0x18242ab85591a46 0x203c316862f0c0e 0x3ee02686630b9e 0x1a3c48f82010399) (w 0x1d0439b873d0dee 0x3a4072854f0492 0xcdc45882f71202 0x126c2458b3d078e))))))) (q (q (q (q (q (q (w 0x22a406082b9057e 0x54453814f10f2 0x27643f484511122 0x3ec23884571146) (w 0xd1c27e4125856e 0x1f2c39e84a30ed6 0x49e07484a91612 0xd2439e876b09f9)) (q (w 0x49c143412f972e 0x18ac0bc8547025e 0xf7405a82f7060e 0xc3421283310b72) (w 0x22a426f81250076 0x53c33185cf10f2 0x224400a88a7009a 0x228c4ec87e908a2))) (q (q (w 0xadc07d847108ae 0x49e5718b3c824b 0x9c2e0860700ba 0x173c15b8125114a) (w 0x2c8a092c04d0cc6 0x1740f4873b06a2 0x154433185c10c0e 0x16ec0db8bc2825f)) (q (w 0xedc3a7873b1742 0x5162a886630776 0x514193848b1679 0x134331812f173e) (w 0xbdc1248c88825f 0x26242dc88b1061a 0x173c40782d70c56 0x27643f4814f0cc6)))) (q (q (q (w 0x224402684571146 0x104a0a2c12508a2 0x12e437486ad13c2 0x1dfa0b5c0c10c66) (w 0x9ec21d8431197e 0x5ac01d830d084a 0x2cf41e381450c4e 0x198c454849b0916)) (q (w 0x1144448804d029e 0x115c45189d90fd2 0x11c409788a5024a 0x22c44d38bf6825f) (w 0x198c40785cf058e 0xba40608137025e 0x2244092812f01f6 0x27643f4814f08a2))) (q (q (w 0x3ee0d584571146 0x17043038a65024d 0x19a42eb8493173e 0x138459e41238246) (w 0x1824418805d1a46 0x203c0918b9f0c0e 0x17402641238cd2 0x48c6098027065a)) (q (w 0x56c0b940278cd2 0x48e0c4804c80bb 0x9ca092c1c30099 0x60c026412783c6) (w 0x186030804c825f 0x1320a2c1a90099 0x95413a416b8316 0x69c02640cb8196))))) (q (q (q (q (w 0x5de0bd810282e7 0x8c41e88bb70839 0x18e07b806282f7 0x5b40c182411019) (w 0x78c02682e102e2 0x6fc026416d81aa 0x60e2bb8c2882e3 0x229a00fc01f018d)) (q (w 0x53c3e740c7802a 0x5443f541898f8a 0x334096418b8296 0x1264300412d822e) (w 0x69e0de804c832b 0x17320d4c44b0efd 0xec02641b7853a 0x6f622588868077))) (q (q (w 0x8e40ba83370745 0x115c3cb41758bc6 0x5d43b181cf037f 0x157440580150f1a) (w 0x6f43bf8001103a 0x5d63b082a1100a 0x1340ba81b7110d 0xe7c228879a82eb)) (q (w 0x6de0ba83930732 0xe4c1cf81bd0b01 0x6dc3b081750732 0x5d60088174836f) (w 0x40a0c4c18b0311 0x2514081418b96d2 0x70e2b4853c837b 0x5920e2c1a108d9)))) (q (q (q (w 0x143c090416585ee 0x73600881d68243 0x4020bec0c302f9 0x55407e4101894e) (w 0x38631380e081fb 0xa4a0ebc0c10ba5 0x8dc02641e5864a 0x6160c2804c83d7)) (q (w 0x1320f6c23f0099 0xa3c02641ef8482 0x806121804c83e3 0x132103c22b0099) (w 0x1cc02642118452 0x1d603a804c80e7 0x132035c06b0099 0x194026406780ce))) (q (q (w 0x6960d2804c80cb 0x1320c6c18d0099 0x6d4026406d80da 0x6be0d7804c836b) (w 0x1320d8c1b10099 0x70402641bb8376 0x70616082ce809b 0x876148816b0a11)) (q (w 0x2e52113c0731635 0x117444342298bd2 0x12419f85248457 0x1263b183430ae6) (w 0x34e0a583bd01a5 0x221a024c5e90091 0x7440df422d88a2 0x8ac3c9822d0ea6)))))) (q (q (q (q (q (w 0x221c0c9875d036e 0x1d8c01d86ea836f 0x1e5c0c9875d039e 0x9f4115879308ae) (w 0x221c00a878d036e 0x13ca0d4c8870352 0x1243b141bf95f2 0x41c00d82648093)) (q (w 0xa3413c4107817a 0x29e10080a68457 0x8b631085d90d05 0x130c117c37b0885) (w 0x141c28283510b76 0x130c2d7822e846f 0xd441ab8af7046e 0x112c43142378a0e))) (q (q (w 0x7c4195423f8326 0x7ac10381d28483 0x91623d8cfe8487 0x278434787b51a01) (w 0x37c093425d8e82 0x3d40d4412783e2 0x1940d4426581ee 0x514294427180da)) (q (w 0x20640b8427b86e6 0x7ac0924171824a 0x46414f81a8850f 0xa260a18147022e) (w 0x22ea147c4f10c45 0x15a44c1429388ba 0x17ac2f3429785f2 0x7bc18482408533)))) (q (q (q (w 0x1c00681748483 0x6160c281a682eb 0x49213dc57304f5 0x69402381d3025e) (w 0x2be0b980ae8537 0x7a214ec2070b09 0x5d40b580e1077e 0x7ac2cf40e18c22)) (q (w 0x5ac28341758aaa 0x199c52d820a83d7 0x59c33b420b8ae6 0xa6e14d81ba82cf) (w 0x4c00780090351 0x18403581b68013 0x4e097842a801f 0x1864e882eb0151))) (q (q (w 0x2a4248858715e5 0x8740f581910b82 0x1ac0d440a9898a 0x1194103829b024a) (w 0xa4406580d50856 0x22065c16b130a 0x93c1574191811a 0x1adc35281130bf6)) (q (w 0x1072089c2250dba 0x2712009c9850026 0x20c00441b78146 0x181432984c1108e) (w 0x4bc14340838bd6 0xd142e4806883d7 0x1a614885070a0a 0x257c4818a930aa5))))) (q (q (q (q (w 0x7cc2cf428788f6 0x78c3308240853f 0xa4e14987ea8483 0x191a150c18d0801) (w 0x100c1058a5b0922 0x82e32f85730bd2 0x1220eac25303a9 0x8f2151c06500da)) (q (w 0x13203cc15500f2 0x12211ec20702e6 0x2bc5f381d3030e 0x5ac14883ab0802) (w 0x17a431a84e30502 0x138c09e404984f6 0x36c0158278815f 0x94420889428057))) (q (q (w 0x12fc08d80fc827b 0x316c104824481fb 0x188c0108208830f 0x11ec481828718a6) (w 0x18840728bd68043 0x22104c3350d06 0x5ac0d34251890e 0x1c00681a8850f)) (q (w 0x63409240078022 0x644052400d80da 0x804008c155084e 0x6361fb8008814b) (w 0x64610084270022 0xca209dc13b03d1 0x57a051c1630146 0x8c66c415f8496)))) (q (q (q (w 0x264c1f484f282c7 0xbdc25489510592 0x273c38581fa8497 0xa0fdc6ad0d62) (w 0xe17b8319132e 0x231446f84df02f9 0x17042fa8ae31436 0x155c12488d50c62)) (q (w 0x4461a4811082fb 0x1e6c0be81c98392 0x26d45b08683078e 0x92444288d51a12) (w 0x5f615f82b705ee 0x2aa45c4819f0a81 0x231405784c2854b 0x170c08885ed0886))) (q (q (w 0xd9415288cf06de 0x310436886850e36 0x11e42398471086a 0x2be124888511aa) (w 0x264c3e181f903fd 0xbdc254856b0c82 0x2bc0e486848223 0x211c0be81111882)) (q (w 0x39407482b7057e 0x2404644815f01c6 0x221446a80c1029e 0x11c423984790896) (w 0x642057c2f70492 0x5443e9806f108e 0x2aa412540e58292 0x6464ed87f482fb))))))))) (q (q (q (q (q (q (q (q (w 0x2be2258435015e 0x130442380610f35 0x112c05788e30ca6 0x171421b4061800e) (w 0x53c07287f4815f 0x9a4666816281cb 0x1f4a0b1c9cf0f76 0x87c1108c090022)) (q (w 0x72642380119696 0x14ca001c003026d 0xe5c4da878302fa 0x221446a847908e6) (w 0xc15c82bf0492 0x72418e4003886a 0x14cc5c488fb0e06 0xc08886d90f02))) (q (q (w 0x20c12488e305ee 0x221446a847908e6 0xe003806101ca 0x2d2c60480a50fa5) (w 0xe225800280c3 0xc052c4451139 0xc21a830a81cb 0x11ec052400381ca)) (q (w 0x112c00180e591c2 0x20e00380828007 0xc088c4491175 0x11ec43840038896) (w 0x10d411f417d90ca 0x5f443041c98006 0x7e616289b482fb 0x7fe0ab8305065d)))) (q (q (q (w 0x14ea056c0070159 0x84c0a380e301b2 0x200a06cc2490336 0x18e458b89010b8e) (w 0xdbc2f6849f0aca 0xb8c0ff81408427 0x11c406481ef000e 0xe00181c910de)) (q (w 0x45c13781210255 0x33e0038157019e 0xdda072c0e51175 0xc07241218bda) (w 0xfca001c4490392 0x51c57b807700ce 0x19e0f68157011a 0xf5a03bc0f90885))) (q (q (w 0x1e6c1808559032e 0x55c42381ff065e 0x32417181ef111e 0x2360038b550622) (w 0x22064ca0517a5 0x11ba072c4970912 0x349c01440d981b2 0x1b40c24029800e)) (q (w 0x2bdc09f81a880db 0xa402881ad00da 0x130c44e839101b2 0x6041a38b6080a3) (w 0xbfc3d588e9002e 0x235400180e315ee 0x19c0284017910a 0x130c0a1811b0f36))))) (q (q (q (q (w 0x146222815703de 0x23a426985930f95 0x1f4c604807880cf 0x164c5628a4b07ce) (w 0xbbc18088ff0f96 0x19c5b083a500a2 0x1b4c15b8885002e 0x31b416286cf0d82)) (q (w 0x17dc06482bd119e 0xc45d829911c6 0x111444e88d511c2 0x3e42af4051800e) (w 0x2bd425e811b00f2 0x1f4c0308c09080e 0x22ec3fa8051029a 0x1c0ab808d03de))) (q (q (w 0x3274018835a80a3 0xa40da8599070e 0x2d8c06c83750aea 0xdbc2f6839107e2) (w 0x2543268c288053 0x2420d867b06ee 0x55c0f783290052 0x102c55740298bda)) (q (w 0x38c31e84430f7a 0x17dc42f88ff0426 0xa22018c36f0bda 0x1b045408079002e) (w 0x1b3c369840700e6 0xc417782fd0052 0x55c0f788d50986 0x32416282bd056e)))) (q (q (q (w 0x22ec14c88e30bee 0x1c44e88e10006 0x1b4c5b08066802f 0x127c01840298d9e) (w 0xe9401482fd10be 0xaf444288d5002e 0x238c2fb80c9058a 0x238400188bb0532)) (q (w 0x1da00bc007113a 0x101c57a841b097a 0x5c0a687d300c2 0x1442f6844506de) (w 0x2340f788bb0fea 0x5c06080a4802f 0x17c26b40178fea 0x240c385875f09a6))) (q (q (w 0xa635686b10d66 0x135c01183a70671 0x1d7c4d28429085e 0x1ab435989cf12be) (w 0x253422340238182 0x1b3c393801107d6 0x8c085805b0f96 0x211c07484a900c2)) (q (w 0x24040af8307057e 0xc17b813710ee 0x3040a7888511aa 0x20c47181d111c2) (w 0x111444e81d111c2 0x5c45d87f510de 0x4600381d28007 0xd9a00bc0070601)))))) (q (q (q (q (q (w 0x1c55a4023800e 0x1460038ae88063 0xdc202dc0070789 0x1c5a34067800e) (w 0x1de00383d480db 0x1072046c00707d9 0x1c2594095800e 0x36600382c68193)) (q (w 0x19fa07cc0070921 0x1c19e411b800e 0x4fe00381e4826f 0x5820a0c0070529) (w 0x1c4de415f800e 0x61600382ac82c3 0xf020bdc00702f5 0x1c06541b5800e))) (q (q (w 0x4e00380128197 0x90a0b3c00702cd 0x1c14d41c9800e 0x2a600380a883a7) (w 0x82a024c0070091 0x1c07e41e5800e 0x11342248002800f 0x3f633081b68007)) (q (w 0x8b433e813d0e6d 0x744468413d866a 0x112c00141b7912e 0x7b625382dc8007) (w 0x23b20e0c1c10209 0x1b8c1af88f9095e 0x40c1608c0b0c06 0x41c0198b8a83ff)))) (q (q (q (w 0x1aac37186f7049a 0x1143e187bd0f5a 0x17dc34082fb18ee 0x7dc1dc88e30aca) (w 0xcbc01882df0192 0x3b412488d5110a 0x137c00188ad0fea 0x7e2064c8e1118a)) (q (w 0x5341f78bcf1216 0x22141cd83c700c2 0x22b43fa80ed11aa 0x4544da41f78006) (w 0x4145e7890b058a 0x129c2fb80ed07de 0x45634082fb05fa 0x1f4c20380cf15e9))) (q (q (w 0x7dc0728115029a 0x23140f788d5110a 0xbf425385f70016 0x1984471868105f6) (w 0xc45680ad11c2 0x28fc27640cf8fea 0x1b4c5c586830dea 0x8d43d686e30066)) (q (w 0x17dc12480bd016e 0x1a0417d82fd094e 0x8c40f984ee83f3 0x1f4c60484070142) (w 0x7dc08a80cf029a 0x129c17e82fb03f2 0x198447185f70d02 0xc45688d5110a))))) (q (q (q (q (w 0x23140f788cf0fea 0x2b447081570016 0xc2434088e28143 0x238405080c905de) (w 0x22b400580ad02ae 0x7bc46787f50006 0x1fd4338889d10de 0x2f32050c003115a)) (q (w 0x2143718bf911f2 0x59c15b893f0c66 0x7bc33980ed065e 0xc456844f113a) (w 0x2f5437740ad8fea 0x75c65488e309be 0x103405682ef0612 0x2354442844f113a))) (q (q (w 0x238400187f5115a 0x28445d8941012e 0x1a0204bc86f119e 0x2b0419788e305de) (w 0x55c470811b027e 0x9bc2038af48143 0xadc0a680e50fa6 0x22145e9811503ee)) (q (w 0x227400588c511aa 0xbf425385f70ce2 0xc456868105f6 0x53469040ad8fea) (w 0x120c11880308193 0x1f4c0308c09080e 0x2d405b86830192 0x41c01986d3015a)))) (q (q (q (w 0x97c3d686ab0dc6 0x17dc34082fd05f6 0x7bc050866111c6 0x3b412488d5110a) (w 0x55c338889d0016 0x22b43fa825911c2 0x8ec00b40318006 0x65c2bb879b02ce)) (q (w 0x19cc1da81ef0b3a 0x25c01888bb0806 0xffc0c2403190de 0x53c0e040978472) (w 0x2fec0ed86d48143 0x187414b8b21063e 0x240c48f870b149e 0x17dc35686ab0d62))) (q (q (w 0x2dc0198112815b 0xfe40fe89cf1206 0xbdc59981e70dde 0xb0412480ed185e) (w 0x113c20f40338bee 0x7b40c288e2819f 0x40c20f89af0932 0x41e24f88ad11c2)) (q (w 0xe2c356816305e5 0x7ea085c0c10216 0x7430741138582 0x44c082883b0036) (w 0x103406082c10216 0x25fc23f838f0db2 0x760a580328037 0x227425684ab0036))))))) (q (q (q (q (q (q (w 0x22b425388bb089e 0x1fd40188003020e 0xfba00dc88511aa 0xc4019c14f0582) (w 0xc45687f5020e 0x21b45c9840e8217 0x1ac4014870b08fa 0xd2a014c14f0582)) (q (w 0x4561c7811388fa 0x18401481091076 0x53c16088d5110a 0x238c25b84a50942) (w 0x2c46288ad0036 0x41c01881d1113a 0x1fd408580bd0006 0x16420a81148053))) (q (q (w 0x42c0148061022b 0x227400584b7118a 0x53c25084a503a2 0x1fd445688d5110a) (w 0xc400181070582 0x22b2014c01b11c6 0x41c16087f507de 0x1fd406080310006)) (q (w 0xa445d844f113a 0x52402084da8217 0x100c0188003020e 0x22ec227889d0cbe) (w 0x127c00d88e30052 0x2bd200dc10b0fea 0x233a014c4070402 0x2384020c259039e)))) (q (q (q (w 0x1fd40188003115a 0xadc0768388820f 0x53c08388e3128e 0x26bc00d87f50062) (w 0x107c24c88ad0206 0x107c16e800311c2 0xcc083c00311c2 0x1fd400188ad0062)) (q (w 0xc29f88ac8067 0x1fd408388e30036 0x11c463441078062 0x113c25d889d09b6) (w 0x197c20188ad02b2 0x22ec00d87f50006 0x242019c1070066 0xdb402a40918e1a))) (q (q (w 0xc02088ac80ab 0x1063fa803111c6 0x238c020868b11c1 0x1fd400188ad0062) (w 0xcc060889d05ba 0x126404b40418fea 0xcc060889d135e 0x233a04bc0410fea)) (q (w 0xd741af8c7f0452 0xfa43cd86b5069e 0x10c65a4107878e 0x42447a84150d56) (w 0x11f40838115071e 0x23544428baf08e2 0x53c00d8263016a 0x2c4628003115a))))) (q (q (q (q (w 0xc404b88e10582 0x30444e84b700c2 0x3b402087f50066 0xb743fa8003115a) (w 0x1fd401980c1113a 0x107c018c4530037 0xb2019c00311c2 0x9bc219812b05be)) (q (w 0x3f2016c1170832 0x16c4476404183de 0x129c2fb892f08f6 0x248c0f78bb111c6) (w 0x21bc00d8003115a 0x148447140438066 0x16dc016409788f6 0x1bc20c81170166))) (q (q (w 0x227406b810f001e 0x6c0ae847108f6 0x43c05a8266801f 0x6c0ae892f001e) (w 0xcc0f7812502f2 0x21bc00d892300ea 0x18ea007c04301c6 0x66c50d402d942e)) (q (w 0x1d4051804d05de 0x3c15b892303de 0x22b4253801b10de 0x92401985f70006) (w 0x6c437804111c6 0x984078801e801f 0xfc34782d501d6 0xcc1608c1b0f86)))) (q (q (q (w 0x3c00d80ff0492 0x7e00188ad11c6 0x443cd807d014d 0x50c045811d023e) (w 0x1bc0ad805d028e 0xe9c4bb81768067 0xbc402f81c70f66 0x1d5c61a831f09ae)) (q (w 0x40c160847b0e0a 0x61a020c4a50942 0xb044818a9509ea 0x10e23d82ab0186) (w 0x10c3ab80410315 0x3c12488d5110a 0x22b4018889d0206 0x3e401940318006))) (q (q (w 0x1c4014807901ea 0x1f4c03084bf080e 0x7c00d803102a2 0x116400d400f801e) (w 0x1fa2007c00f1176 0x64c007401b93b2 0xc607d88ae803f 0x14fc04084ab0039)) (q (w 0x68c451401d81da 0x1060db88b48067 0xcd43718cd103fd 0x10341248c0b01da) (w 0x10e4bf847708fe 0x17600780030355 0x17e007800314bd 0xc402e84570065)))))) (q (q (q (q (q (w 0x17c2108003001e 0x11416689ca8067 0x3a022c4a711f2 0x19c4432403d807a) (w 0x7e01e801f0066 0x7c01ec457001d 0x1f0c1728a88803f 0x30bc37a86f7147e)) (q (w 0x176019801f001e 0x36202fc451001d 0x173c19b8bf7032a 0x17c44f88a10bc6) (w 0x142037c00f00ba 0x14624f84a512e6 0x6843a680910d25 0x29ac21f88f50d6a))) (q (q (w 0x241d285bd00a2 0xbbc17a821b0b52 0x2c45e780bd016e 0x53c05085e30c32) (w 0x225c44c88931142 0x7c03782c100be 0xcc02e80ed066a 0xf601e800f002a)) (q (w 0x10445b801d0085 0x40c0e880010842 0x3c00a8033003e 0x40c16084fe8083) (w 0x14601e801f0066 0x1b8c66880430365 0x74420682491816 0xcc00f803d0206)))) (q (q (q (w 0x123c1f0403d80a2 0x10c07680808087 0x3c019803d0cc6 0x22dc00e4051803e) (w 0x7c0218051029e 0xcc01e866f0cc6 0x19640208a75001e 0x76007803d0cde)) (q (w 0x12b42b3835f0059 0xb600e8932803f 0x89c1d3818909ad 0x912019c345069a) (w 0x9743da818103c2 0xf623d82c113c2 0x5240c482010111 0xe9c1be837f09ae))) (q (q (w 0x5dc2e883450066 0x1a143618719007a 0x30c47383210d06 0x1d143ab82490176) (w 0x24e423d82cb0556 0x1034081833508ae 0x1fbc001801b005a 0x64c3f087f1002a)) (q (w 0xce007801d0fda 0x3284269871309a1 0x29f4122403d8e66 0x40c1a3854902ee) (w 0xf7c1b180ee8083 0x1d5c06188e7007a 0xcd427a82ab0e8a 0x543f787f1081a))))) (q (q (q (q (w 0xcc020810308f6 0xb400781930fc2 0xa4c001801d0036 0xe0078457003a) (w 0xe001845d001d 0x632007c49504a1 0x108c1c3401d87fa 0xce23e8358805b)) (q (w 0x3ca01ec519196d 0x57a020c00302d6 0x34413a40438006 0xc093405184aa) (w 0x146001805080bb 0x17e00189850fe9 0x1ae0d4806b02e1 0x1fd4037c0030195))) (q (q (w 0xa840a281a880e3 0x6a203ec0030522 0xc0f18439004a 0x7bc0dd8125008e) (w 0xc148816b03e2 0x1544174813a804b 0xa44238847b11c2 0xc0b5800b113a)) (q (w 0x240c50f8068808f 0xc8a034c00312be 0x32dc51781bf07d6 0x1d5c3de8a33042a) (w 0x12a403487050dde 0xaec161885f10ee 0x53c50782f7056e 0x20600185f702d6)))) (q (q (q (w 0x22e13983a114fd 0x20443781e303e2 0x2c44e82910bee 0xc023816b11aa) (w 0x12c2bc83e48123 0x6a40b0800900aa 0xd5c138846115ee 0x10d405483b30962)) (q (w 0x5bc24f88e311aa 0xef2025c00302d6 0xe3c57082b50566 0x128400c8ab70db2) (w 0x12c45680ed081a 0xf2c1f388d51496 0x53c269889d042a 0x12e04880470016))) (q (q (w 0x3024001815502f5 0x244471804b0fa6 0x2c44e821507ce 0x2e2c05c85528097) (w 0x1a42d285a31712 0x8402482b7119e 0x257c0b588d509ca 0x2c44e890315e2)) (q (w 0x1bdc4818aff0006 0x1d7c3ab85930e1a 0x2274023814f0096 0x8604888e30016) (w 0x15440f485c7046d 0x8408188e1115a 0x22740b5802510de 0x22a010c0030016)))))))) (q (q (q (q (q (q (w 0x5fa012c0030522 0x86417e81b90202 0x23540768681012e 0x11e00185f70c6a) (w 0x8603883350041 0x11743f0803f0ff1 0xec225852d0036 0x24cc0c980030042)) (q (w 0x73c06e401b8042 0x227c22583c90062 0x64c005812910c2 0x112c01840498006) (w 0x84024804b8206 0xb4c0ea40498036 0x39c45040558006 0xa4401d86eb0896))) (q (q (w 0x2c43080030016 0x85c454808080d3 0x9540d4407188f6 0x72413a800d03a6) (w 0x103455b8055016a 0x112c03888b101da 0xa440b5803b0dd6 0x53c0c9806908f6)) (q (w 0x4044ba400d8006 0x3b40128a03056e 0x21cc43185f7094e 0x5ac01d86eb0896) (w 0xc435847b0522 0x1eb416c8204804b 0x1a040228a6905fa 0xc07685f7094e)))) (q (q (q (w 0x1a40068024808b 0x8400d83350326 0x40c018400d8092 0x86001818e8037) (w 0x9e2012c00304ed 0xc13940498006 0x1c600180de80d3 0x952040c00304d5)) (q (w 0xc13e408b8006 0x25e00182848123 0xa42050c0030519 0xc13640a38006) (w 0x2a60018252814f 0xbb2059c00305d1 0xc01140b78006 0x2ee00183b28047))) (q (q (w 0x78a05ec0030785 0xc02d40c18006 0xbe001802e80b7 0x23203bc00300ed) (w 0xc04a408d8006 0x30e0018438812b 0xa0201ac0030069 0xc06640cb8006)) (q (w 0x34600180d4819b 0x50206ac0030399 0xc06d40d78006 0x36e001846481b3) (w 0xea06ec0030439 0xc0b5403b8006 0x39e001816c81bf 0x48a075c00303e1))))) (q (q (q (q (w 0xc09640ef8006 0x3e6001812e81e7 0x4a07dc0030481 0xc0f540138006) (w 0x40600181d281fb 0x8aa083c003130d 0xc070410b8006 0xae001802a81c3)) (q (w 0xa1a003c003000d 0x1bc49b40038006 0x112c45d406f801a 0x1cc0c44115801a) (w 0x6ec02b819b11fa 0x22fc0e482f7024a 0x37c01d86eb00aa 0x3407680ff0146))) (q (q (w 0x1540c9886480ab 0x3445d81151146 0xfd4070400d80de 0x227c33480410332) (w 0x112400640418016 0x38606c81a880ab 0x145401380010081 0x6f42cb40018016)) (q (w 0x12b42fb86ad015a 0x36c0e48002804f 0x41408480b500ae 0x28c0cd819f004e) (w 0x9e29f80ed01be 0x83c4af81bd0419 0x1aec14583630dde 0x804001404181da)))) (q (q (q (w 0x9c0a587d31812 0xbdc27280410336 0x14fc25688d50bee 0x2fe2005c00b113a) (w 0xa0c00180850b22 0x37c0518bbd08ae 0x4406680da8007 0x37c051817300fa)) (q (w 0x9c1c18002804f 0x233c27180cb01ba 0x14fc24f81590016 0x419a8457115a) (w 0x6037800d00aa 0x197c0ba8be10129 0x115c0b788e30636 0x3400080df0806))) (q (q (w 0xe07580428003 0x4001845710dd 0x2a40084001801a 0x361f088e08017) (w 0x135a013c0c71159 0x1aac39b87550072 0x10605288ac8073 0x27404d8059010d)) (q (w 0x15622687f48087 0x15e00081611651 0x172c02cc4c3026d 0x15c015807f0b7e) (w 0xc52015c0bb0266 0x4d40e48957034a 0xe1c098835b0232 0x9c40b081a900ae)))))) (q (q (q (q (q (w 0x162037c0010176 0x16fc2e580af0aae 0x1bc09c84f680b3 0x6bc077816100ae) (w 0x2ec138802b0092 0x694036402b9696 0x18240e481a703ea 0xe1c1ad85570c62)) (q (w 0x3640b081a900ae 0x413880b30102 0x2cc02c802a80af 0x2ec4238b4b00ae) (w 0xc7404c810880af 0x244c38186ab09aa 0x1be0a782f7154a 0x1b410381a50099))) (q (q (w 0xe1c1ad8557009b 0xbc07e81610352 0x1bc071805900ae 0x211c13880611696) (w 0x11c421086350176 0x11ec47080b3016e 0x16e4639406d8002 0xe1c1ad85570c62)) (q (w 0x16402b802f02c2 0x2d2c05d82710166 0x4203ec001108e 0x156403380090126) (w 0x171405786970aae 0x3bc06c80db0092 0x211c5a5807d15ee 0x2dc059806d093e)))) (q (q (q (w 0x18d4238847b11c2 0x96c640406d8842 0x1bb418e8a2f1986 0x1c3437b88f1123e) (w 0x1d542c980b901d2 0x16842ff875f0eae 0x28e4269830700de 0x2060a782f714a2)) (q (w 0x8ba042c41b0c25 0xac1c385bf0b96 0x2ec13880851696 0x1b4c2c9813c8057) (w 0x137c0e182150d9e 0x4841c388cf07ce 0x10841ca841b06b6 0xaec16185f711aa))) (q (q (w 0xdc462814f141e 0x1a8424e40378002 0x6a401580371696 0x9c4210863502c2) (w 0x238450782b70176 0xd2015c8bb029e 0x110c117837d053e 0x1240e485bf0b96)) (q (w 0x9c401580ef01b6 0x238450782b70176 0xae00088bb029e 0x7cc2ca829d0b3d) (w 0xdf41b48161006a 0x29c221822f06de 0x413885af0b6a 0x2d2c2b2802c810b))))) (w 0x6a448f8037196e 0x2d406c803902c2 0x17dc05d814f11aa 0x16c00111c2)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229),(1,1843393),(3,140202430595217),(4,14631420108),(5,12013912236),(6,16912449632),(7,139103053717710),(8,12483674284),(9,17114185881),(10,2040039),(11,12953575596),(12,2535563673064448460008581669003281),(13,136903559970901),(14,14631444625),(15,4686022490507453284431),(16,12349448325),(17,1548462),(18,1098981675520901268),(19,14362132566),(20,16644194449),(21,12857049295175037319988615867876948975108681046683248579059737),(22,1569464025289676227390692981510345300447620473977880191001),(23,1098981675520901253),(24,136903559970902),(25,123315045764145496264917058),(26,882795696314450053),(27,12455130862942360271606455543646957530703442358764089452797977),(29,2039993),(30,115457101795687592563843111),(31,572010484829167681),(32,16643702868),(33,45199228305374108293393178723526778892),(34,21104029989330963879657689689478184985),(35,5030352056258103697415204237738009),(36,1098981675118133396),(37,16711123029),(38,626471413061253007354157400199),(39,77078319276463826516295840),(40,1098995419416133779),(41,71939277558301698171461799),(42,16644759576),(43,5152358511949806508226809626566806),(44,626472621396767821468876038294),(45,117110337847470),(46,14295769252),(47,16644513816),(48,16644784144),(49,828750302635262087),(50,1122439),(51,119861197504711),(52,103366442385556),(53,8486331026408052244614),(54,614083243934262797687182598169),(55,38386973864488876728565777),(56,1745045),(57,1187977),(58,1253513),(59,990909030104359046),(60,114360820310152),(61,1540300897656692758),(62,5152358511949806517236757861925014),(64,1416241617112281756158682520317501416541462545),(65,17114833111),(66,5192925808246151141945227963711634),(68,569517103277352646072343863432),(69,1466515),(70,140204712902876),(71,7951590967784583843016944327966766),(72,2040053),(74,17114185900),(75,2072821),(79,12953460911),(80,2007253),(84,1532083),(85,948300458099523999769880616984),(87,1139540462862303411),(88,562985691508899862),(89,2072765),(91,2007164),(93,1761427),(94,17114833069),(96,1581245),(97,134153036562579),(98,1459212463857246217),(100,10330613544186575724551),(102,1220755),(103,139104865755350),(104,1253525),(105,8194885799888424430850827299790865),(106,1148539961508782225),(107,17114833127),(108,1220741),(109,134152969289876),(112,10000416902),(114,14832804046),(115,1581209),(117,1581241),(119,1351813),(121,120958896832659),(124,1417381),(125,2089153),(126,12349448328),(128,837770697573171335),(129,8322211925),(131,160531650748437),(133,959370086669648020),(134,29319845686869884097708052),(136,16644759648),(137,37782658542151550118395921),(148,14227914836),(176,118210855846020),(178,38386973832963681685807126),(180,210560637779990),(184,1035929080371937414),(185,15503581351),(190,9298167936027263213632),(193,127008022847654),(200,16643702808),(201,2040001),(206,1441187618913476640),(211,96768164659336),(212,9798992004),(214,126455515504774),(215,12416508069),(216,11208532105),(218,140754602811564),(225,4686022491058282995759),(226,3837386691975114801159),(227,2150158271677774314969489882955825),(228,1523889),(231,4685936918815998222361),(238,1751958533525987372),(242,17114652897),(247,1581233),(249,138554371768461),(256,1450129),(260,1002816060207582238714305232900),(264,11879702673),(266,106390084249001693230407705),(278,1002834193910409017964586123268),(280,936844940499099784),(281,96717644530288697423372305),(284,140204712829133),(286,127005942472840),(299,1396172513494818838),(301,2150190459327278751536607739977749),(306,10268893316),(312,1196169),(317,17114652807),(321,15503843494),(327,114852565022341691370676284),(329,15033171992),(331,14093884498193162969135),(337,127003392024702),(346,1819512527936544812),(387,314466089898014508338383159316),(391,1843224),(409,479174070493839378320782106385083955093524),(410,67),(413,38387453493361539474243616),(421,309515538777373061912037949457),(429,1026937276964839556),(432,13208337187768711634951),(455,15053020595190753755202),(468,1585320401457225760),(478,11806479192864682352657),(489,886471457437845056170932953120),(493,1860034479557951510),(527,139104865665236),(529,9445868003702574022853),(531,923334691372802184),(544,127001042673703),(561,567611759361745005446402918074190282473516),(563,15089999660526313381934),(576,15237483539476121313302),(582,123622995615119364820508680),(593,119688342092277903713206338),(600,311992929939422362203222278210),(602,29319919527919614859681817),(603,17114554581),(609,136354408882380),(615,14631444613),(620,4686035996358532907030),(653,2535563671855448907461402672087084),(657,139654687866976),(671,4686035996358532931609),(713,13023815693936053395461),(715,21104029996757999467943174895263260718),(723,114859759342613973703311405),(759,572017632392921147),(813,1531292598890307652),(837,4686035998007800373273),(843,9335178535360335151292),(844,3318031),(845,3350799),(846,3481873),(847,3547409),(850,1769972931565568044),(855,3449113),(856,3514649),(857,3547417),(860,126035128867289459990233148),(861,3210116313280856506393),(871,1783483730447679532),(873,1819512527466643500),(876,14942340130748496445506),(880,11252991316006586122306),(885,140204444647608),(886,1860056471401144358),(888,3137847),(891,3547447),(902,3547457),(903,3252549),(910,3252585),(913,1878068121400131634),(915,14610298737421724516418),(941,29319845686888028522807328),(947,15385147564608570695757),(948,37783433336941040001228877),(975,14020088513050138288205),(979,126035128867289459990429732),(997,1787965337627713540),(1010,136902083084312),(1017,1711436585126060123),(1059,16980336855),(1071,38388006895683750760792096),(1083,4685909893919564873760),(1109,4685968444013389815833),(1142,1540282755446382614),(1143,1878069770868924493),(1144,3416421),(1149,3383607),(1153,3416445),(1161,1589840493758890006),(1162,1544804497485185046),(1167,3383679),(1177,688152),(1197,255044968012293734397450125334),(1199,3416405),(1205,3514721),(1217,1720444885033402430),(1224,4685909891719199326233),(1226,38387896273750158727315488),(1230,828746454143238280),(1238,4685765756189017423904),(1242,262470492037476332793191841836),(1260,14362550358),(1284,1396185707835703334),(1287,4686035995257544867872),(1303,1720545490481061935),(1305,1441221704109391904),(1317,12987070831176427241489),(1335,19647258394216945212899336),(1352,1445724207111176252),(1361,2398355979149968146454),(1364,314470321470415540720478142508),(1381,13208765030283403345958),(1400,1711436584052072507),(1402,1117007068609527953),(1403,136353871487108),(1404,1720444884831576111),(1406,170427591024662),(1410,886461786031288140784654999584),(1411,10330559504839539302405),(1418,881516070503235683983752314957),(1420,140203236540631),(1431,564564738657337358001124933777),(1445,16644784337),(1462,12986944723789791100945),(1470,309514329408786528776199782420),(1480,1148547662855405744),(1483,12544240884268098854917),(1511,4612122917624860639254),(1536,1400686560898859058),(1540,16644120592),(1549,14093884498192760496193),(1556,130857387614374),(1557,1396185707835703318),(1572,140203236311206),(1577,15385147560759206117436),(1584,14020088513049668362285),(1596,14020088513049064382509),(1598,2576128491667288936085707345477676),(1601,274854425459296709797646221316),(1612,262470492037476332790507159556),(1621,12544240884268099321933),(1627,1720444884832075841),(1710,136349710737540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2721028 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x15944da82211329 0xe1c1ad8423074a 0x5840d480371696 0x21dc46a83350842) (w 0xaec16185f705ee 0x4470814f141e 0x18d4042802a806f 0x884231402b8176)) (q (w 0x53c10a875b0eae 0x26541018aa28073 0xe41f581c7136a 0x3bc034802b01c6) (w 0xb0c15d802d006e 0x23842fb8a0f056e 0xbdc0a788770cea 0x204254849f04e2))) (q (q (w 0x1b405d80290fa6 0xcd446a88c50c6a 0xd6a015c0011176 0x58403e83870936) (w 0x25c05d827115ee 0xb600088471696 0x135c1c780990919 0x1bd4358896b16da)) (q (w 0x69c0cd8a09135a 0x36c02481c9048e 0x2cc01680ef01b2 0x12a40158097006f) (w 0xa43e98081093e 0x108403680bb04e2 0x21dc46288d5066a 0xbdc31a88bb029e)))) (q (q (q (w 0x1340d4402b8002 0x130c07e802f0aae 0x38c03e805700b2 0x211c138806100de) (w 0xbe05986350176 0x6b403380530011 0x2bc0d386970aae 0x36c02481c90b8a)) (q (w 0x1407780d90a1a 0xb429982711696 0x128c38e80bb108e 0x2dc059802f093e) (w 0x11c423d847911c2 0x235419a84210c6a 0xc745178c82800b 0x1c3437b891f0dda))) (q (q (w 0x1d542c980b901d2 0xcec183806f0ebe 0xb60a782f709a6 0x1c744ca8aa90a65) (w 0xe41f584a3038e 0x17dc50782c30576 0x12a417b814f10ee 0x2dc01b402f805a)) (q (w 0x127c254802f11c2 0x9c401487d3005a 0x108401580050176 0x21dc46288d5066a) (w 0xbdc31a88bb029e 0x21bc02080550002 0xae23d885e800b 0xca2002c0051159))))) (q (q (q (q (w 0x5e0608157002e 0x940548011013e 0x1c402e80c101f2 0x6a2008c0a101d6) (w 0x72c07c80210202 0x7bc07580bb002e 0xb60b981828043 0x22b201bc0cd01c1)) (q (w 0xaa002c0050042 0x2254463814f05ee 0x852010c00110ce 0x26d43b387690eae) (w 0xae26f85f70386 0x2cba01cc44b0009 0x8042038089084e 0xbc3e6804182aa))) (q (q (w 0xb0c061802b04e2 0x283c25482b70576 0x224423d887710be 0x24400a82f708a2) (w 0x53c45488790076 0x229401889d90fd2 0x218c0008005004e 0x112c45140278072)) (q (w 0x140c98027000a 0x9e00088c4800b 0x40c44e84530fe9 0x2ac60d402b800a) (w 0x9c015886f000a 0xac0e7886e8057 0x2c02d402b800a 0x4a2005c23d01fa)))) (q (q (q (w 0x14229886f007e 0x1b82015c02b0fea 0x8941d4807b079a 0x7f4489891509aa) (w 0x53c0b2806f03b2 0x21bc4c888ab05ee 0x3b419a84a711aa 0x1144015c0050056)) (q (w 0x21840e78932805f 0xac00d802f0252 0x1f9a00dc005086a 0x143f2845d007e) (w 0x136413f80448063 0x103447687450e46 0x21a4430817d09be 0x129c076868b0042))) (q (q (w 0xc42fb8611000a 0x6c0158015005e 0x2272008c0110037 0x8600880050206) (w 0xdc00b80f900d1 0x1fd2015c0eb0182 0x11ec023402f81ce 0x44010802f113a)) (q (w 0x64c00d8311000a 0xf414540118036 0x3b447d891f07b6 0xbdc00280110526) (w 0x4422888ba8037 0x146c6558c7c8043 0x103408188b710fa 0x22cc0108893000a)))))) (q (q (q (q (q (w 0x30aa017c0010022 0x40c2fb840d1802 0xa4c07680211126 0x5a2018c0050022) (w 0x93c0178297033e 0x1eb439b85a70062 0x14fc17b801f0e06 0x137c0c988650036)) (q (w 0x3b445d8015116a 0x17dc459840d0526 0x4401088930206 0x115c002c001000a) (w 0x6e00088c50023 0x1e7a00fc4490009 0x4445640218a92 0xc3c0024011803e))) (q (q (w 0xbe2278004803f 0xf6c14584411305 0x260a018c8fb123e 0x247c1ed828b0a32) (w 0x34c112403991f6 0x165c36c83170dbe 0x1cdc3b28c61162a 0x70c01c87030f5a)) (q (w 0xbdc076801b09be 0x12ac256840d0bee 0x1aea01ec0110a7e 0x95a01fc5130a22) (w 0x17bc3e18c7d0dee 0x3184010803f196e 0x3b426f80390f5a 0x103400d85f705ee)))) (q (q (q (w 0x3201cc0110a7e 0x10d400284cb019e 0xe601c803c801b 0xf657c86f115f9) (w 0x18457a848501e5 0x1f4c10081590806 0x165c01e8a330296 0x1c0c29f8005056e)) (q (w 0x233c01887ad0042 0xbdc46a88850072 0x17dc017889d01da 0x6c008801f001a) (w 0x34c01e8224807f 0x4407685f7062e 0x1b6401f86df05ee 0x1c0c3d6802118c2))) (q (q (w 0x12ac01c88cf0062 0x3b417b853f095a 0x17dc44288d50036 0x44017889d001a) (w 0xc437400d803e 0x1422b8005001a 0x1601d805e8007 0x3c00484bf0119)) (q (w 0x8e432980bd036a 0x36001808e8013 0x3e03c82110129 0x22b4470808311c5) (w 0x2447140118006 0x440018435083e 0x1114456400991c2 0x8b41b0800c8023))))) (q (q (q (q (w 0x240c57886d30d4a 0x137c4af8b9712be 0x7e15d819c8037 0x1a943ab83d30019) (w 0x11ec26f8b050036 0xd2006c14f003e 0x58403380ef00fe 0x118432d8345070e)) (q (w 0x8541f383e90962 0x257c477896b09a6 0x11ec0a787730ef2 0x3200dc00304e2) (w 0x2b2c1c3400d877a 0x196c63c834504b6 0xf4c1f384b10bf2 0xccc57884d3042a))) (q (q (w 0x240c47786af12d6 0x1c14383870b12be 0x11ec0a784df001a 0x13c43f9400d8006) (w 0x240c4af84b10cb6 0x8ca010c00311de 0xfa4010402f85ea 0x1d7c010c4d3042a)) (q (w 0x8b43e580c90d66 0x1b4c23d895f172e 0x53c00f802f0d9e 0x1f2c0644031877a) (w 0xc43568b070412 0x7c01786d30d9e 0x8200fc14f077a 0x7c382870b12d6)))) (q (q (q (w 0x9c43e9801b001a 0x235419a80bb0052 0x227423d814f115a 0x9c00481910022) (w 0x3e0078af4801b 0x36456800d0221 0x357407a80ef00d5 0x3440a98063021e)) (q (w 0x463fa8075000a 0x4200dc0ef02e1 0xa3c62940118a1a 0x71421e87451206) (w 0x103426f80f106c6 0x41c3d3401f88f6 0x292c1f58757021a 0x26d401986bf0a92))) (q (q (w 0x53c161846703ba 0xfa44ad402185ea 0x31435c4029894a 0x88c387870514de) (w 0x26d4393854b077a 0xbd40a780210226 0x10c1d884fc8043 0x43434f88f1020e)) (q (w 0x292c1f5875f0eae 0xcc34c86bf0a92 0x119c15a81dd136a 0xbd40a782c30626) (w 0x10c0ef84fc805f 0x23c434e80c5099a 0x1c143848a6f0902 0xef4111870f0e06))))))) (q (q (q (q (q (w 0x26d4393869b0a96 0xbd426f847d0066 0x3b40a780290032 0x152c54883bc8063) (w 0xbc018834b136a 0x6417a80290042 0x860a780ed09be 0x7403c82310129)) (q (w 0x843e98c0902aa 0x53c5e780b1096e 0x9c19a844f1176 0x3b447188d50012) (w 0xc210800d0022 0x7c1a58c988043 0x2f3c26f8019005e 0x2df405c80bf0162))) (q (q (w 0x12d4252814f01da 0x3a00cc40d08f6 0x55400380d5003a 0x127c00c87d31812) (w 0x11ec5be84b5016a 0x238c46a8335029e 0x8444e840d01da 0x440138009001a)) (q (w 0x13c47140078006 0x12ec0ac80030002 0x2430880071176 0x1da003c00311c6) (w 0x26624828301ca 0x6bc0b980230215 0x1c404584190012 0x7cc5c8400d84f6)))) (q (q (q (w 0x133c06d80350392 0x9c40d480ef06aa 0x1c4050827b001a 0x6c4004400d8002) (w 0x9ec151841900a2 0x3400180a10016 0x122004c4b701ae 0x8c01b8025035e)) (q (w 0x9ec61485b30b92 0x233c2b98b19005a 0xc47188ad000e 0x1d411e80128017) (w 0x1c46787f5000a 0x233a002c00311c6 0xc47180070012 0x132c07f845e8013))) (q (q (w 0x2c0028009086a 0x1c0f288ce800b 0xc00288bb11c6 0xec068899c800b) (w 0x6a003c00500ea 0x1d4003826501ee 0x1fe400280150076 0x24401d86eb0006)) (q (w 0x11440024007800a 0xec37580031142 0x12c004c0050122 0x1cc020400b800a) (w 0x112c45880190fae 0x2c0048421066a 0x234c00388c911ba 0xc0008005002a))))) (q (q (w 0x14048803b0dd6 0x1bac00185228003 0x14000803b0122 0x5c03280fc8003) (w 0x21cc0f780eb0056 0x21ba002c0030002 0x16002800101f6 0x21cc048803b0dd5)) (q (w 0x64c0018001000a 0xa 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h20 h27 h28 h44 h58 h59 h60 h64 h78 h79 h91 h100 h108 h116 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2721028 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3984,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1141 21),(R u120 Z2053 120),(R u57 Z3124 57)⟩,⟨⟨(R u78 Z293 78),Z4090,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u27 Z1355 27),(R Z2353 u14 14),Z3323⟩,⟨Z566,(R u79 Z1582 79),Z2574,Z3613⟩,⟨(R Z906 u20 20),(R u108 (R u100 Z1855 100) 108),Z2850,Z3799⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4014,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1190,Z2117,(R Z3183 u58 58)⟩,⟨⟨Z402,Z4123,Z402,Z402⟩,Z1440,Z2383,Z3401⟩,⟨(R u78 Z705 78),Z1641,(R Z2619 u59 59),Z3651⟩,⟨(R u27 Z956 27),(R u101 Z1901 101),(R u57 Z2923 57),Z3861⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4033 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u120 Z1226 120),(R u108 Z2201 108),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z475,Z4141,Z475,Z475⟩,Z1513,Z2425,Z3491⟩,⟨(R u79 Z772 79),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2742 85) 101),Z3715⟩,⟨(R Z1040 u116 116),(R u101 Z1939 101),(R u121 Z2939 121),Z3885⟩⟩,⟨⟨⟨Z175,Z4068,Z175,Z175⟩,(R (R Z1310 u28 28) u58 58),Z2276,(R u120 Z3299 120)⟩,⟨⟨Z505,(R Z4165 u60 60),Z505,Z505⟩,Z1541,Z2511,Z3551⟩,⟨(R u79 Z813 79),Z1784,Z2799,Z3767⟩,⟨(R u21 Z1083 21),(R u101 Z1999 101),(R u121 Z2982 121),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3995,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1154,(R u120 Z2057 120),(R u121 Z3138 121)⟩,⟨⟨(R u79 Z331 79),Z4099,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u78 Z2362 78),Z3331⟩,⟨(R (R Z590 u28 28) u44 44),(R u79 Z1589 79),(R Z2591 u116 116),Z3617⟩,⟨Z923,(R u37 Z1873 37),(R u120 Z2888 120),Z3818⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4019 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1214,(R (R Z2140 u44 44) u58 58),Z3205⟩,⟨⟨Z406,Z4127,Z406,Z406⟩,(R u21 Z1449 21),Z2390,Z3427⟩,⟨(R u78 Z718 78),Z1653,(R Z2643 u116 116),Z3666⟩,⟨Z972,(R u37 Z1907 37),(R u57 Z2927 57),Z3871⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4039,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u57 (R u27 Z1239 27) 57),(R u108 (R u100 Z2254 100) 108),Z3260⟩,⟨⟨(R u78 Z486 78),Z4147,(R u78 Z486 78),(R u78 Z486 78)⟩,(R Z1524 u14 14),Z2429,Z3505⟩,⟨Z777,Z1732,Z2770,Z3721⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1959 37),(R u121 Z2943 121),Z3901⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4072,(R u100 Z180 100),(R u100 Z180 100)⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2304 101),(R u120 Z3304 120)⟩,⟨(R u27 Z520 27),(R u78 Z1545 78),Z2545,Z3569⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1796 100),Z2824,Z3778⟩,⟨(R u85 Z1106 85),Z2020,(R u121 Z3036 121),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3999,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1166 85),(R u57 Z2074 57),Z3158⟩,⟨⟨(R u79 Z344 79),Z4114,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1432,(R u78 Z2370 78),Z3341⟩,⟨Z618,Z1606,Z2600,Z3632⟩,⟨Z927,(R u101 Z1889 101),(R u120 Z2900 120),Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4024 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u120 Z1218 120),Z2161,Z3209⟩,⟨⟨(R u65 Z443 65),Z4132,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1475 85),(R Z2408 u15 15),Z3437⟩,⟨(R u78 Z722 78),Z1657,(R (R (R Z2671 u20 20) u36 36) u60 60),Z3690⟩,⟨Z1018,(R u37 Z1912 37),(R u121 Z2931 121),Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4043,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 (R u27 Z1251 27) 57),(R u108 (R u100 Z2263 100) 108),Z3291⟩,⟨⟨Z495,Z4152,Z495,Z495⟩,Z1530,(R (R Z2456 u44 44) u64 64),Z3522⟩,⟨Z797,(R u100 Z1750 100),(R u120 Z2790 120),Z3752⟩,⟨(R u85 Z1073 85),(R u37 Z1970 37),(R u121 Z2974 121),Z3911⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4077,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1334,Z2329,(R u120 Z3308 120)⟩,⟨(R u27 Z532 27),(R u27 Z1554 27),Z2553,Z3575⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1800 100),(R Z2830 u56 56),Z3784⟩,⟨(R u85 Z1111 85),(R u120 (R u100 Z2043 100) 120),(R u108 Z3097 108),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4008,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1170 85),(R u121 Z2100 121),Z3178⟩,⟨⟨Z372,Z4118,Z372,Z372⟩,Z1436,(R u78 Z2374 78),Z3388⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R Z1629 u28 28) u64 64),Z2613,Z3641⟩,⟨Z934,(R u101 Z1894 101),(R u120 (R Z2908 u116 116) 120),Z3837⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4028 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1222,(R (R Z2191 u44 44) u59 59),Z3231⟩,⟨⟨Z463,Z4136,Z463,Z463⟩,Z1501,(R u79 Z2417 79),Z3445⟩,⟨(R u79 Z754 79),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2716 21) 37),Z3708⟩,⟨Z1036,(R u101 Z1934 101),(R u121 Z2935 121),Z3880⟩⟩,⟨⟨⟨Z146,Z4048,Z146,Z146⟩,Z1288,(R u108 (R u100 Z2267 100) 108),(R u120 Z3295 120)⟩,⟨⟨Z499,Z4158,Z499,Z499⟩,Z1537,(R u108 Z2462 108),Z3540⟩,⟨(R u79 (R u78 Z807 78) 79),Z1758,(R u120 Z2794 120),Z3760⟩,⟨(R u21 Z1078 21),(R u101 Z1995 101),(R u121 Z2978 121),Z3920⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4083,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1338,Z2340,Z3318⟩,⟨(R u79 Z551 79),Z1562,(R Z2563 u58 58),Z3591⟩,⟨Z883,Z1817,(R u120 Z2840 120),Z3791⟩,⟨(R u21 Z1130 21),(R u100 Z2048 100),(R u57 Z3111 57),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3987,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1142 21),(R u120 (R u100 Z2054 100) 120),Z3129⟩,⟨⟨(R Z296 u69 69),Z4092,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u27 Z1358 27),Z2358,Z3325⟩,⟨(R Z587 u44 44),Z1583,(R Z2588 u116 116),Z3614⟩,⟨Z920,(R u108 (R u100 Z1859 100) 108),Z2852,Z3800⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4015,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1196,Z2135,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z403,Z4124,Z403,Z403⟩,(R Z1441 u91 91),Z2385,Z3403⟩,⟨(R u78 Z713 78),Z1643,Z2639,Z3661⟩,⟨(R Z959 u20 20),(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57),Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4035,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u120 Z1227 120),Z2222,(R Z3237 u59 59)⟩,⟨⟨Z479,Z4143,Z479,Z479⟩,Z1515,(R u79 Z2426 79),Z3495⟩,⟨(R u79 Z773 79),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2745 85) 101),Z3716⟩,⟨(R Z1041 u116 116),(R u101 Z1940 101),(R u121 Z2940 121),Z3886⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4069,(R u100 Z176 100),(R u100 Z176 100)⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2278 37),(R u120 Z3301 120)⟩,⟨⟨Z512,(R Z4166 u60 60),Z512,Z512⟩,(R u78 Z1542 78),(R u121 Z2516 121),Z3563⟩,⟨(R u78 Z815 78),Z1785,Z2804,Z3773⟩,⟨(R u21 Z1085 21),(R u101 Z2000 101),(R u121 Z3026 121),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3996,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1156 85),Z2064,(R u121 Z3143 121)⟩,⟨⟨(R u79 Z334 79),Z4100,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u78 Z2365 78),Z3333⟩,⟨(R (R Z591 u28 28) u44 44),(R u79 Z1595 79),(R Z2593 u116 116),Z3618⟩,⟨Z924,(R u37 Z1875 37),(R u120 Z2893 120),Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4020 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u120 Z1215 120),(R (R Z2141 u44 44) u58 58),Z3206⟩,⟨⟨(R u1 Z408 1),Z4128,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1452 21),Z2394,Z3432⟩,⟨(R u78 Z719 78),Z1654,(R Z2644 u116 116),Z3668⟩,⟨(R Z983 u91 91),(R u37 Z1908 37),(R u57 Z2928 57),Z3872⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4040,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 Z1242 57),(R u108 (R u100 Z2257 100) 108),Z3261⟩,⟨⟨Z488,Z4148,Z488,Z488⟩,(R Z1525 u14 14),Z2435,Z3517⟩,⟨Z794,(R Z1734 u36 36),Z2771,Z3722⟩,⟨(R u85 Z1062 85),(R u37 Z1960 37),(R u121 Z2944 121),Z3905⟩⟩,⟨⟨⟨Z181,Z4073,Z181,Z181⟩,Z1328,(R u101 Z2311 101),(R u120 Z3305 120)⟩,⟨Z521,(R u78 Z1546 78),Z2547,Z3570⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1797 100),Z2826,Z3780⟩,⟨(R u85 Z1107 85),Z2026,(R u121 Z3037 121),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4000,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1167 85),(R u57 Z2076 57),Z3166⟩,⟨⟨(R u79 Z346 79),Z4115,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1433,(R u78 Z2371 78),Z3351⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1608,Z2601,Z3635⟩,⟨Z929,(R u101 Z1890 101),(R u120 Z2905 120),Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4025 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1219,Z2168,Z3210⟩,⟨⟨Z455,Z4133,Z455,Z455⟩,(R u85 Z1487 85),Z2411,Z3439⟩,⟨(R u78 Z723 78),Z1658,(R (R (R (R Z2672 u20 20) u36 36) u56 56) u60 60),Z3691⟩,⟨Z1020,(R u37 Z1913 37),(R u121 Z2932 121),Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4044,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1268 121),(R u108 (R u100 Z2264 100) 108),(R u120 Z3292 120)⟩,⟨⟨(R u78 Z496 78),Z4153,(R u78 Z496 78),(R u78 Z496 78)⟩,(R u78 Z1532 78),(R (R Z2458 u44 44) u64 64),Z3524⟩,⟨(R u79 (R u78 Z804 78) 79),(R u100 Z1752 100),(R u120 Z2791 120),Z3756⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1972 37),(R u121 Z2975 121),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4078,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1335,Z2330,(R u120 Z3310 120)⟩,⟨(R Z534 u15 15),Z1557,Z2557,Z3577⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1801 100),(R u120 Z2837 120),Z3786⟩,⟨(R u85 Z1112 85),(R u100 Z2044 100),(R Z3100 u116 116),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4011 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1171 85),(R u121 Z2102 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z377,Z4119,Z377,Z377⟩,Z1437,(R u78 Z2375 78),Z3390⟩,⟨(R u79 (R u78 Z648 78) 79),(R Z1630 u64 64),(R Z2615 u59 59),Z3644⟩,⟨Z936,(R u101 Z1895 101),(R u120 Z2909 120),Z3840⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4029 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u120 Z1223 120),(R (R Z2193 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z469,(R Z4138 u60 60),Z469,Z469⟩,Z1504,(R u79 Z2418 79),Z3446⟩,⟨(R u79 Z755 79),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2719 21) 37),Z3710⟩,⟨(R Z1037 u116 116),(R u101 Z1936 101),(R u121 Z2936 121),Z3881⟩⟩,⟨⟨⟨Z152,Z4049,Z152,Z152⟩,Z1294,(R u108 Z2268 108),Z3296⟩,⟨⟨(R u78 Z502 78),Z4159,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u78 Z1538 78),Z2485,Z3545⟩,⟨(R u79 Z808 79),Z1763,(R u120 Z2795 120),Z3762⟩,⟨(R u21 Z1080 21),(R u101 Z1996 101),(R u121 Z2979 121),Z3921⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4084,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1339,Z2341,Z3319⟩,⟨(R u79 Z556 79),(R u27 Z1566 27),(R Z2565 u58 58),Z3598⟩,⟨Z901,(R u108 (R u100 Z1846 100) 108),(R u120 Z2841 120),Z3792⟩,⟨(R u21 Z1131 21),(R u120 (R u100 Z2049 100) 120),(R u57 Z3112 57),(R Z3981 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3988,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1143 21),(R u100 Z2055 100),(R u121 Z3132 121)⟩,⟨⟨Z306,(R Z4097 u60 60),Z306,Z306⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u78 Z2359 78),Z3327⟩,⟨(R (R Z588 u28 28) u44 44),(R u79 Z1587 79),(R Z2589 u116 116),Z3615⟩,⟨Z921,(R u108 (R u100 Z1862 100) 108),Z2858,Z3816⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4016,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1205 u20 20) u56 56),(R (R Z2138 u44 44) u58 58),Z3200⟩,⟨⟨Z404,Z4125,Z404,Z404⟩,(R Z1444 u91 91),Z2387,Z3410⟩,⟨(R u78 Z714 78),Z1645,(R Z2641 u116 116),Z3663⟩,⟨Z968,Z1905,(R u57 Z2925 57),Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4036,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u120 Z1228 120),(R u108 (R u100 Z2251 100) 108),Z3258⟩,⟨⟨(R Z480 u14 14),(R Z4145 u60 60),(R Z480 u14 14),(R Z480 u14 14)⟩,Z1518,(R u79 Z2427 79),Z3496⟩,⟨(R u79 Z774 79),Z1712,(R u101 (R u85 Z2746 85) 101),Z3718⟩,⟨(R u21 Z1044 21),(R u101 Z1941 101),(R u121 Z2941 121),Z3895⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4070,(R u100 Z177 100),(R u100 Z177 100)⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2284 37),Z3302⟩,⟨⟨(R u27 Z515 27),Z4167,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u78 Z1543 78),Z2541,Z3564⟩,⟨(R u78 Z817 78),(R Z1787 u36 36),Z2806,Z3775⟩,⟨(R u85 Z1103 85),Z2009,(R u121 Z3027 121),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3997,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1157 85),(R u57 Z2067 57),(R u121 Z3144 121)⟩,⟨⟨(R u79 Z335 79),Z4101,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R u27 Z1367 27) u59 59),Z2367,Z3337⟩,⟨(R u108 Z601 108),(R u79 Z1599 79),Z2594,Z3619⟩,⟨Z925,(R u37 Z1879 37),(R u120 Z2894 120),Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4021 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1216,(R Z2142 u58 58),Z3207⟩,⟨⟨Z429,(R Z4130 u60 60),Z429,Z429⟩,(R u21 Z1456 21),Z2399,Z3433⟩,⟨(R u78 Z720 78),Z1655,(R Z2645 u116 116),Z3670⟩,⟨(R Z988 u91 91),(R u37 Z1910 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4041,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 Z1245 57),(R u108 (R u100 Z2258 100) 108),Z3262⟩,⟨⟨(R u78 Z491 78),Z4149,(R u78 Z491 78),(R u78 Z491 78)⟩,Z1527,Z2437,Z3519⟩,⟨Z795,(R Z1735 u36 36),(R Z2776 u56 56),Z3724⟩,⟨(R u85 Z1064 85),(R u37 Z1961 37),(R u121 Z2945 121),Z3908⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4074,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1329,(R u101 Z2317 101),Z3306⟩,⟨(R u27 Z522 27),Z1548,Z2548,Z3572⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1798 100),(R Z2827 u56 56),Z3782⟩,⟨(R u85 Z1108 85),(R (R Z2034 u36 36) u56 56),(R u121 Z3039 121),Z3932⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4004,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1168 85),(R u57 Z2080 57),Z3167⟩,⟨⟨(R Z349 u69 69),Z4116,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1434,Z2372,Z3353⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1609,Z2604,Z3637⟩,⟨Z930,(R u101 Z1891 101),(R u120 (R Z2906 u116 116) 120),Z3833⟩⟩,⟨⟨⟨Z87,(R Z4026 u20 20),Z87,Z87⟩,Z1220,Z2170,Z3211⟩,⟨⟨Z459,Z4134,Z459,Z459⟩,Z1496,(R u79 Z2412 79),Z3441⟩,⟨(R u79 Z752 79),(R u37 (R u1 Z1666 1) 37),(R (R (R (R Z2673 u20 20) u36 36) u56 56) u60 60),Z3696⟩,⟨Z1023,(R u101 Z1932 101),(R u121 Z2933 121),Z3878⟩⟩,⟨⟨⟨Z139,Z4045,Z139,Z139⟩,(R u121 Z1271 121),(R u108 Z2265 108),Z3293⟩,⟨⟨(R u78 Z497 78),(R Z4156 u60 60),(R u78 Z497 78),(R u78 Z497 78)⟩,Z1533,(R (R Z2460 u44 44) u64 64),Z3525⟩,⟨(R u79 (R u78 Z805 78) 79),(R u100 Z1753 100),(R u120 Z2792 120),Z3758⟩,⟨Z1076,(R u101 Z1985 101),(R u121 Z2976 121),Z3916⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4081,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1336,Z2332,Z3313⟩,⟨(R u79 Z539 79),(R u27 Z1558 27),Z2560,Z3578⟩,⟨(R u85 (R u65 Z873 65) 85),Z1808,(R u120 Z2838 120),Z3787⟩,⟨Z1128,(R u120 Z2045 120),Z3105,(R Z3937 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4012 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1180,(R u121 Z2106 121),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z379,(R Z4121 u60 60),Z379,Z379⟩,Z1438,Z2376,Z3395⟩,⟨(R u79 Z656 79),(R (R Z1631 u28 28) u64 64),(R Z2616 u59 59),Z3645⟩,⟨(R u27 Z953 27),(R u101 Z1896 101),(R u120 (R Z2910 u116 116) 120),Z3841⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4031 u20 20) u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u120 Z1224 120),(R (R Z2194 u44 44) u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z473,Z4139,Z473,Z473⟩,Z1507,(R u79 Z2421 79),Z3449⟩,⟨(R u79 Z766 79),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2720 21) 37),Z3712⟩,⟨(R Z1038 u116 116),(R u101 Z1937 101),(R u121 Z2937 121),Z3882⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4065,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1296,(R u108 (R u100 Z2269 100) 108),Z3297⟩,⟨⟨(R u78 Z503 78),Z4160,(R u78 Z503 78),(R u78 Z503 78)⟩,Z1539,Z2488,Z3546⟩,⟨(R u79 Z809 79),Z1765,Z2796,Z3763⟩,⟨(R u21 Z1081 21),(R u101 Z1997 101),(R u121 Z2980 121),(R Z3922 u20 20)⟩⟩,⟨⟨⟨Z289,Z4085,Z289,Z289⟩,Z1340,Z2343,Z3321⟩,⟨(R Z562 u91 91),(R u27 Z1571 27),(R Z2566 u58 58),Z3602⟩,⟨Z903,(R u108 (R u100 Z1849 100) 108),(R u120 Z2842 120),Z3794⟩,⟨(R u21 Z1133 21),(R u100 Z2050 100),(R u57 Z3117 57),(R Z3982 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3992,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1144 21),(R u120 (R u100 Z2056 100) 120),(R u121 Z3137 121)⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z4098 u60 60),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2361,Z3328⟩,⟨(R (R Z589 u28 28) u44 44),Z1588,(R Z2590 u116 116),Z3616⟩,⟨Z922,(R (R u100 Z1867 100) u116 116),(R u120 Z2887 120),Z3817⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4017 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1213,(R Z2139 u44 44),Z3204⟩,⟨⟨Z405,Z4126,Z405,Z405⟩,(R Z1445 u91 91),Z2388,Z3412⟩,⟨(R u78 Z717 78),Z1647,(R Z2642 u116 116),Z3665⟩,⟨Z969,(R u37 Z1906 37),(R u57 Z2926 57),Z3870⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4037,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1235,(R u108 Z2252 108),Z3259⟩,⟨⟨(R Z481 u14 14),Z4146,(R Z481 u14 14),(R Z481 u14 14)⟩,(R Z1521 u14 14),(R u79 Z2428 79),Z3500⟩,⟨(R u79 Z775 79),Z1729,Z2753,Z3719⟩,⟨(R u21 Z1052 21),Z1958,(R u121 Z2942 121),Z3899⟩⟩,⟨⟨⟨Z179,Z4071,Z179,Z179⟩,(R Z1313 u58 58),(R u37 Z2287 37),Z3303⟩,⟨Z516,Z1544,Z2542,Z3566⟩,⟨(R u78 Z819 78),(R Z1788 u36 36),Z2823,Z3776⟩,⟨(R u85 Z1104 85),Z2011,(R u121 Z3028 121),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3998,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1159 85),(R u57 Z2070 57),(R u121 Z3150 121)⟩,⟨⟨(R u79 Z343 79),Z4102,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1431,Z2369,Z3339⟩,⟨Z612,(R Z1601 u91 91),Z2598,Z3620⟩,⟨Z926,(R u37 (R Z1888 u5 5) 37),(R u120 Z2899 120),Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4023 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u120 Z1217 120),(R (R Z2143 u44 44) u58 58),Z3208⟩,⟨⟨(R u65 Z434 65),Z4131,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1470,(R Z2406 u15 15),Z3434⟩,⟨(R u78 Z721 78),Z1656,(R (R (R Z2669 u20 20) u56 56) u60 60),Z3689⟩,⟨Z1017,(R u37 Z1911 37),(R u121 Z2930 121),Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4042,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 (R u27 Z1248 27) 57),(R u108 (R u100 Z2260 100) 108),Z3263⟩,⟨⟨(R u78 Z492 78),(R Z4151 u60 60),(R u78 Z492 78),(R u78 Z492 78)⟩,(R u78 Z1529 78),Z2439,Z3521⟩,⟨Z796,(R u100 Z1749 100),(R Z2777 u56 56),Z3746⟩,⟨(R u85 Z1068 85),(R u37 Z1969 37),(R u121 Z2973 121),Z3909⟩⟩,⟨⟨⟨Z184,(R Z4076 u60 60),Z184,Z184⟩,Z1332,Z2325,(R u120 Z3307 120)⟩,⟨(R u27 Z528 27),Z1553,Z2551,Z3574⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1799 100),(R Z2829 u56 56),Z3783⟩,⟨(R u85 Z1109 85),(R u100 Z2042 100),(R u108 Z3088 108),Z3933⟩⟩⟩,⟨⟨⟨⟨Z35,Z4007,Z35,Z35⟩,(R u85 Z1169 85),(R u121 Z2096 121),Z3168⟩,⟨⟨Z371,Z4117,Z371,Z371⟩,Z1435,(R u78 Z2373 78),Z3359⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R Z1628 u28 28) u64 64),Z2610,Z3639⟩,⟨Z932,(R u101 Z1892 101),(R u120 (R Z2907 u116 116) 120),Z3835⟩⟩,⟨⟨⟨Z88,(R Z4027 u20 20),Z88,Z88⟩,(R u120 Z1221 120),Z2188,Z3227⟩,⟨⟨Z462,Z4135,Z462,Z462⟩,Z1500,Z2416,Z3443⟩,⟨(R u79 Z753 79),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2710 21) 37),Z3707⟩,⟨Z1026,(R u101 Z1933 101),(R u121 Z2934 121),Z3879⟩⟩,⟨⟨⟨Z141,(R Z4047 u60 60),Z141,Z141⟩,(R u121 Z1280 121),(R u108 (R u100 Z2266 100) 108),Z3294⟩,⟨⟨(R u78 Z498 78),(R Z4157 u60 60),(R u78 Z498 78),(R u78 Z498 78)⟩,(R u78 Z1536 78),(R (R Z2461 u44 44) u64 64),Z3536⟩,⟨(R u79 (R u78 Z806 78) 79),(R u100 Z1754 100),(R u120 Z2793 120),Z3759⟩,⟨(R u21 Z1077 21),(R u101 Z1987 101),(R u121 Z2977 121),Z3917⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4082,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1337,Z2335,Z3317⟩,⟨(R u79 Z543 79),(R u27 Z1560 27),(R Z2562 u58 58),Z3579⟩,⟨(R u85 (R u65 Z875 65) 85),Z1811,(R u120 Z2839 120),Z3789⟩,⟨Z1129,(R u120 Z2047 120),(R u57 Z3106 57),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4013,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1182,(R u121 Z2109 121),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z400,Z4122,Z400,Z400⟩,Z1439,Z2382,Z3399⟩,⟨(R u79 Z657 79),(R (R Z1632 u28 28) u64 64),(R Z2618 u59 59),Z3649⟩,⟨(R u27 Z954 27),(R u101 Z1898 101),(R u120 (R Z2911 u116 116) 120),Z3854⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4032 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1225,(R (R Z2195 u44 44) u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z474,Z4140,Z474,Z474⟩,Z1511,(R u79 Z2424 79),Z3488⟩,⟨(R u79 Z771 79),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2736 85) 101),Z3713⟩,⟨(R Z1039 u116 116),(R u101 Z1938 101),(R u121 Z2938 121),Z3883⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4066,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1305,(R u108 Z2272 108),(R u120 Z3298 120)⟩,⟨⟨(R u78 Z504 78),Z4161,(R u78 Z504 78),(R u78 Z504 78)⟩,(R u78 Z1540 78),(R u57 Z2490 57),Z3550⟩,⟨(R u79 Z811 79),Z1782,Z2797,Z3764⟩,⟨(R u21 Z1082 21),(R u101 Z1998 101),(R u121 Z2981 121),Z3923⟩⟩,⟨⟨⟨(R u78 Z291 78),Z4086,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u27 Z1352 27),Z2346,Z3322⟩,⟨Z565,(R Z1577 u15 15),(R Z2567 u58 58),Z3610⟩,⟨(R Z904 u20 20),(R u108 (R u100 Z1853 100) 108),Z2849,Z3795⟩,⟨(R u21 Z1140 21),(R u120 Z2051 120),(R u57 Z3118 57),Z3983⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
