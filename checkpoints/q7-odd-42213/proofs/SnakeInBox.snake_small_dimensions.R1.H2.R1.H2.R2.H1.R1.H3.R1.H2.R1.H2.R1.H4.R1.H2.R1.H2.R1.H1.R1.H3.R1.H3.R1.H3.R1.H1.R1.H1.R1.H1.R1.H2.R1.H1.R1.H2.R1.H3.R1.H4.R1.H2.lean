import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2507515 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15301640259) (lf 155655) (lf 155655)) (lf 8707709976289488437388) (lf 1843415) (lf 3252619)) (node (node (lf 112710479093893) (lf 139654620758136) (lf 112710479093893) (lf 112710479093893)) (lf 16845856923) (lf 6510338081) (lf 3539287)) (node (lf 14429642899) (lf 55530236715013) (lf 1117020816129196200) (lf 98965710602256)) (node (lf 1859747) (lf 6375989319) (lf 1728691) (lf 15033720928))) (node (node (node (lf 2483200005) (lf 125357748158536) (lf 2483200005) (lf 2483200005)) (lf 16040583343) (lf 8255168603) (lf 3522847)) (node (lf 97316511015049) (lf 12685058221) (lf 13134568226422339960868) (lf 3424613)) (node (lf 120407194837147) (lf 47833655336967) (lf 68726792429645) (lf 98966515908636)) (node (lf 56628540203047) (lf 8781650092566125265038) (lf 8523833435) (lf 1376323))) (node (node (node (lf 4764803079) (lf 123159664394326) (lf 4764803079) (lf 4764803079)) (lf 12550840499) (lf 8389402653) (lf 3522869)) (node (lf 46732801122323) (lf 12819325087) (lf 13208364209916567142438) (lf 3408241)) (node (lf 86321998758028) (lf 57729259987013) (lf 140203773452495) (lf 10940039198)) (node (lf 128104447385737) (lf 6107603027) (lf 139105000063164) (lf 109963242962996))) (node (node (node (lf 40133315338245) (lf 15772450916) (lf 40133315338245) (lf 40133315338245)) (lf 4228309015) (lf 69825364418639) (lf 3244363)) (node (lf 12147925125) (lf 17181425840) (lf 7047274569) (lf 3375485)) (node (lf 999903581552459926) (lf 1925327) (lf 1007715) (lf 1376291)) (node (lf 1925307) (lf 52232641470535) (lf 9445881521099733975230) (lf 15033172022)))) (node (node (node (node (lf 1335429) (lf 1925187) (lf 1335429) (lf 1335429)) (lf 7449485359) (lf 1843413) (lf 3350935)) (node (lf 25840603766799) (lf 68723570860085) (lf 140752589668560) (lf 3318163)) (node (lf 118208171532423) (lf 97926681115943859833552900) (lf 876643) (lf 116557896908816)) (node (lf 10773348923200854310916) (lf 7449731087) (lf 16712130775) (lf 15436374118))) (node (node (node (lf 10000343173) (lf 136352864600136) (lf 10000343173) (lf 10000343173)) (lf 1369121227842879504) (lf 1126021967331868826) (lf 3326247)) (node (lf 936845489248239752) (lf 16980091053) (lf 1062977070778040516) (lf 3359079)) (node (lf 981886983952629915) (lf 98531217785703672605851654) (lf 139104127590573) (lf 109961632350236)) (node (lf 96218610196615) (lf 53331750395977) (lf 16980598971) (lf 14362673238))) (node (node (node (lf 9597689991) (lf 136353804124246) (lf 9597689991) (lf 9597689991)) (lf 1482805) (lf 8389238813) (lf 3350935)) (node (lf 46732801122309) (lf 17114325151) (lf 135805189808295) (lf 3359091)) (node (lf 1302559) (lf 12101532530700077023240) (lf 1144045712696983726) (lf 10603749406)) (node (lf 1044928033423917192) (lf 14430150867) (lf 1720444884832075870) (lf 125356405981236))) (node (node (node (lf 13490004103) (lf 15435915366) (lf 13490004103) (lf 13490004103)) (lf 11437260579116744491030) (lf 140202833862871) (lf 3359055)) (node (lf 117108525670533) (lf 581699) (lf 66527500738633) (lf 3473789)) (node (lf 53328528793629) (lf 1679437) (lf 811059) (lf 442403)) (node (lf 4094042157) (lf 1540282755446259734) (lf 141304359002361) (lf 1925174)))) (node (node (node (node (lf 1597575) (lf 16644595832) (lf 1597575) (lf 1597575)) (lf 11879702695) (lf 16711950537) (lf 3383707)) (node (lf 96217938927759) (lf 68723570810909) (lf 15504023779) (lf 3473761)) (node (lf 1220745) (lf 125908377182341) (lf 1925347) (lf 15771762704)) (node (lf 99517145063557) (lf 16040730831) (lf 2039929) (lf 16643981347))) (node (node (node (lf 11074117765) (lf 123159530176596) (lf 11074117765) (lf 11074117765)) (lf 11879686289) (lf 8389353557) (lf 3260715)) (node (lf 12013707411) (lf 139100905971869) (lf 1062977070777794724) (lf 3506535)) (node (lf 2214830107) (lf 127008023109831) (lf 1957999) (lf 125354795368476)) (node (lf 783718705347707014) (lf 53331750363153) (lf 2072701) (lf 1376363))) (node (node (node (lf 10134610055) (lf 126458870415456) (lf 10134610055) (lf 10134610055)) (lf 11363464594523139899412) (lf 53332690034775) (lf 3227975)) (node (lf 12147925139) (lf 12819341489) (lf 9076843046387410583718) (lf 3408249)) (node (lf 86441664369572064459407374) (lf 8560226109437932765320) (lf 7315726385) (lf 117658348077086)) (node (lf 1433773) (lf 8043744303020015894674) (lf 14093884496544365527102) (lf 136351522422836))) (node (node (node (lf 11342585993) (lf 139653412798566) (lf 11342585993) (lf 11342585993)) (lf 4228341811) (lf 140202699612319) (lf 3424597)) (node (lf 1237015) (lf 1630403) (lf 136904835915977) (lf 3441023)) (node (lf 1335331) (lf 14027432133) (lf 2023651) (lf 1597603)) (node (lf 11879686309) (lf 14967038103) (lf 141304224751841) (lf 13422362691)))) (node (node (node (node (lf 1089541) (lf 17047249022) (lf 1089541) (lf 1089541)) (lf 12819226791) (lf 1117015867253227720) (lf 3227925)) (node (lf 113811198828687) (lf 16980091067) (lf 59930162274341) (lf 3228003)) (node (lf 10404369013426501156891) (lf 1630279) (lf 7315693645) (lf 86871887822876)) (node (lf 125906229436549) (lf 13893165199) (lf 140754200477928) (lf 17046683683))) (node (node (node (lf 13221798021) (lf 15772319828) (lf 13221798021) (lf 13221798021)) (lf 3557187603) (lf 8389402709) (lf 3211569)) (node (lf 14161240211) (lf 69823216705567) (lf 61029808365607) (lf 3211631)) (node (lf 86322065875085) (lf 7896134315035445444742) (lf 8523735119) (lf 136349911810076)) (node (lf 128104984289447) (lf 1008921229322158224) (lf 141304224653501) (lf 17047027838))) (node (node (node (lf 13355901063) (lf 138553498501216) (lf 13355901063) (lf 13355901063)) (lf 103366241173652) (lf 53332690001951) (lf 3457353)) (node (lf 117110136283283) (lf 12752224432) (lf 7047274597) (lf 3506553)) (node (lf 122606218076303) (lf 1794253) (lf 13577299093589848621104) (lf 15771877406)) (node (lf 1433763) (lf 5704818709) (lf 141304358887647) (lf 1597494))) (node (node (node (lf 86321394720901) (lf 16913358972) (lf 86321394720901) (lf 86321394720901)) (lf 16845873339) (lf 9371954918371161194702) (lf 3408215)) (node (lf 47832447049751) (lf 46734412161093) (lf 128108474212521) (lf 85771570872336)) (node (lf 811043) (lf 15906480269) (lf 2056403) (lf 14228414548)) (node (lf 15906218149) (lf 15101255893) (lf 1157564759124410592) (lf 14362001475))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15302418532) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433647) (lf 1761481) (lf 3260675)) (node (node (lf 112711552966797) (lf 139654889193596) (lf 112711552966797) (lf 112711552966797)) (lf 9224227824150620029082) (lf 6510223393) (lf 3277149)) (node (lf 10671546503) (lf 55531042086981) (lf 1925227) (lf 9664118800)) (node (lf 1351717) (lf 7449731143) (lf 1126035161941164210) (lf 15301640227))) (node (node (node (lf 4630814725) (lf 126457259802696) (lf 4630814725) (lf 4630814725)) (lf 16040452239) (lf 16846151899) (lf 3326241)) (node (lf 792713258540826760) (lf 12685058205) (lf 130307766132901) (lf 3457381)) (node (lf 120409073885339) (lf 56629748359175) (lf 68726792429613) (lf 10469425180)) (node (lf 56628540137479) (lf 1712209) (lf 8523833403) (lf 1597608))) (node (node (node (lf 2617368583) (lf 125358687682646) (lf 2617368583) (lf 2617368583)) (lf 12148170899) (lf 8389304397) (lf 3506487)) (node (lf 29139004465157) (lf 17114325179) (lf 131407277777123) (lf 3441009)) (node (lf 103364630364308) (lf 40136939708425) (lf 140203773452463) (lf 11275583518)) (node (lf 128104984289417) (lf 5704933395) (lf 140754468831420) (lf 116560312827956))) (node (node (node (lf 9731907719) (lf 136354743648356) (lf 9731907719) (lf 9731907719)) (lf 3691307031) (lf 52232641437727) (lf 3260747)) (node (lf 14295408773) (lf 17181409456) (lf 66527500755017) (lf 3391869)) (node (lf 999903581552459918) (lf 1794243) (lf 1007699) (lf 1376419)) (node (lf 1053944579064430754) (lf 1540282755446358086) (lf 9445881521099197104318) (lf 15301640246)))) (node (node (node (node (lf 1597573) (lf 1597547) (lf 1597573) (lf 1597573)) (lf 4228243495) (lf 16711852233) (lf 3391749)) (node (lf 87420906365063) (lf 68723570860061) (lf 1859683) (lf 3375457)) (node (lf 963857191810515078) (lf 125907571875973) (lf 1007723) (lf 117657408552976)) (node (lf 99517413531813) (lf 100949364644900102929432590) (lf 17114783975) (lf 1925155))) (node (node (node (lf 11074084997) (lf 138551887888456) (lf 11074084997) (lf 11074084997)) (lf 11879702697) (lf 6510305365) (lf 3162411)) (node (lf 1204243) (lf 16980091037) (lf 1062977070778040484) (lf 3408231)) (node (lf 981886983818403986) (lf 98531217821735768159698950) (lf 139104127393965) (lf 116558702215196)) (node (lf 127005338443943) (lf 5436448841) (lf 17114816731) (lf 15033761888))) (node (node (node (lf 10134560903) (lf 138552827412566) (lf 10134560903) (lf 10134560903)) (lf 29140480991253) (lf 12839366270349736509468) (lf 3547567)) (node (lf 10182836931262867980292) (lf 140200551866527) (lf 9076870068535266394310) (lf 3391859)) (node (lf 34636831121431) (lf 12101532530700077006856) (lf 1076488969238724782) (lf 13087522846)) (node (lf 1044931881915957384) (lf 14698586323) (lf 1720444884832075838) (lf 126455917625396))) (node (node (node (lf 110512261111943) (lf 15772467302) (lf 110512261111943) (lf 110512261111943)) (lf 8120623157) (lf 140202833862815) (lf 3490127)) (node (lf 117110136348821) (lf 680003) (lf 8121032777) (lf 3359103)) (node (lf 53328528793617) (lf 630853) (lf 679987) (lf 1335350)) (node (lf 7315267629) (lf 14430134471) (lf 17249067261) (lf 16643981366)))) (node (node (node (node (lf 1335443) (lf 16912449603) (lf 1335443) (lf 1335443)) (lf 12819243183) (lf 1843401) (lf 3391763)) (node (lf 113810124972175) (lf 68723570745373) (lf 8634112179769926238370) (lf 3490145)) (node (lf 10067542152) (lf 7822338331541218279556) (lf 2056427) (lf 136349106503696)) (node (lf 125906229469349) (lf 14027448463) (lf 25233924200) (lf 16644333688))) (node (node (node (lf 13221601413) (lf 125358553464916) (lf 13221601413) (lf 13221601413)) (lf 11879653521) (lf 6107602973) (lf 3309867)) (node (lf 10403111059) (lf 139100905906333) (lf 1892455) (lf 3178861)) (node (lf 4093878299) (lf 118211393151111) (lf 8523735143) (lf 126454307012636)) (node (lf 1035923583015338118) (lf 5436416017) (lf 8389615725) (lf 1925288))) (node (node (node (lf 11208351879) (lf 15033262176) (lf 11208351879) (lf 11208351879)) (lf 103915996995749) (lf 69825498701915) (lf 3375433)) (node (lf 14295408787) (lf 17248542909) (lf 9076870068535266164902) (lf 3424633)) (node (lf 87421577519247) (lf 12175328519692063703106) (lf 7315529777) (lf 123155906297886)) (node (lf 1417379) (lf 1744981) (lf 141304358985967) (lf 138550545711156))) (node (node (node (lf 13490266249) (lf 16643981419) (lf 13490266249) (lf 13490266249)) (lf 8254906427) (lf 122609976598687) (lf 3473749)) (node (lf 47830836371475) (lf 1728707) (lf 136904835915945) (lf 3473791)) (node (lf 303139) (lf 14027432077) (lf 2023635) (lf 13422362659)) (node (lf 15906250925) (lf 14430036119) (lf 17249050873) (lf 13423370312)))) (node (node (node (node (lf 1409359877) (lf 116561655005256) (lf 1409359877) (lf 1409359877)) (lf 11745419407) (lf 1794139) (lf 3277079)) (node (lf 927837190414786694) (lf 103916399665309) (lf 13134568226422340206660) (lf 3309923)) (node (lf 10404369013426366930962) (lf 47834058006599) (lf 7315693613) (lf 10469269532)) (node (lf 8412490009117514285188) (lf 16040845519) (lf 2056315) (lf 17046986878))) (node (node (node (lf 7231862348606289805445) (lf 136353669906516) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3959873587) (lf 6510256157) (lf 3326257)) (node (lf 7748434236364146507923) (lf 69823216672815) (lf 13208364209916567371846) (lf 3285391)) (node (lf 103914386186389) (lf 8486430125394151096454) (lf 8523735087) (lf 138548935098396)) (node (lf 128104447402121) (lf 1008921229187940496) (lf 140754468946156) (lf 12080037940))) (node (node (node (lf 13356032135) (lf 139653010145376) (lf 13356032135) (lf 13356032135)) (lf 99517749035156) (lf 69825498701903) (lf 3490121)) (node (lf 10537312389) (lf 140750240579760) (lf 66527500755045) (lf 3539321)) (node (lf 122606218043535) (lf 1925325) (lf 1657385143260282928) (lf 136350046027806)) (node (lf 1532079) (lf 1531270608053633044) (lf 141304358756543) (lf 13422362678))) (node (node (node (lf 95118293082253) (lf 17046683755) (lf 95118293082253) (lf 95118293082253)) (lf 12819325083) (lf 8265145767599913156766) (lf 3424599)) (node (lf 47832446984199) (lf 55530505183301) (lf 136904835670185) (lf 9663963152)) (node (lf 1351843) (lf 1695823) (lf 2056371) (lf 14362001443)) (node (lf 12684992653) (lf 16711868629) (lf 3162371) (lf 14362894422))))) (node (node (node (node (node (lf 1106053) (lf 15435874371) (lf 1106053) (lf 1106053)) (lf 3288719399) (lf 2040023) (lf 3293443)) (node (lf 918828891648401540) (lf 1548349) (lf 1585320401457250336) (lf 3342685)) (node (lf 14429708439) (lf 55531042021381) (lf 893035) (lf 13087408144)) (node (lf 55528894341157) (lf 5302181903) (lf 17114800375) (lf 15302156388))) (node (node (node (lf 78582687194285503361908741) (lf 13422649416) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8781505959783715618958) (lf 14967070875) (lf 3326245)) (node (lf 936845489248256140) (lf 16980091061) (lf 128108474179749) (lf 3506533)) (node (lf 102815008776339) (lf 56630687948871) (lf 110016824868412175078228012) (lf 10469531676)) (node (lf 10846928735012479320070) (lf 53331750412361) (lf 17114833147) (lf 13423149128))) (node (node (node (lf 2617434119) (lf 126458199326806) (lf 2617434119) (lf 2617434119)) (lf 12550824083) (lf 5704884253) (lf 3522871)) (node (lf 46731190509573) (lf 12819226783) (lf 128108608413863) (lf 3457393)) (node (lf 103364630364300) (lf 12101532530700077023300) (lf 131407143362735) (lf 98966650126366)) (node (lf 792726454291169416) (lf 6107619411) (lf 2089087) (lf 117659824472116))) (node (node (node (lf 92918464454791) (lf 138553766936676) (lf 92918464454791) (lf 92918464454791)) (lf 34638307680279) (lf 69825364418591) (lf 3293515)) (node (lf 14295670933) (lf 1597507) (lf 8121032805) (lf 3416479)) (node (lf 999903581552427150) (lf 1925339) (lf 1007667) (lf 12080021539)) (node (lf 1417261) (lf 1540282755446358038) (lf 9445881518900173848766) (lf 15435874358)))) (node (node (node (node (lf 1204359) (lf 1925315) (lf 1204359) (lf 1204359)) (lf 7449468967) (lf 1745097) (lf 3482023)) (node (lf 96216999387271) (lf 33538661785629) (lf 6913040483) (lf 3408225)) (node (lf 1237141) (lf 125908377247941) (lf 1941739) (lf 123154966773776)) (node (lf 95119098552453) (lf 14027448519) (lf 17114783959) (lf 1335403))) (node (node (node (lf 13221568645) (lf 139651399532616) (lf 13221568645) (lf 13221568645)) (lf 11879702673) (lf 8389402715) (lf 3195179)) (node (lf 82814444134824463330082835) (lf 103915996946589) (lf 1044961022799544484) (lf 3424615)) (node (lf 981886983952621714) (lf 127008023060679) (lf 1067481769849749676) (lf 117658213859356)) (node (lf 127004935774343) (lf 6510223437) (lf 17114816699) (lf 15302197348))) (node (node (node (lf 11208302727) (lf 139652339056726) (lf 11208302727) (lf 11208302727)) (lf 4094074917) (lf 12839492371139302883356) (lf 3178821)) (node (lf 10182981046450943836164) (lf 140200551768223) (lf 9076870068535266394278) (lf 3252619)) (node (lf 86441664234464075638292494) (lf 15638012103) (lf 1144045712696787118) (lf 109961766567966)) (node (lf 1044931881915941000) (lf 14295916691) (lf 1720444884831944766) (lf 12080472116))) (node (node (node (lf 92918464454789) (lf 136354877866086) (lf 92918464454789) (lf 92918464454789)) (lf 1531963) (lf 140202699612375) (lf 3375445)) (node (lf 117110136283269) (lf 811075) (lf 136904835916005) (lf 3383707)) (node (lf 53328528777233) (lf 7315497029) (lf 1666398938913718322) (lf 1597475)) (node (lf 4094009381) (lf 14967038151) (lf 17249067257) (lf 16912449590)))) (node (node (node (node (lf 1597587) (lf 16913031292) (lf 1597587) (lf 1597587)) (lf 11879702671) (lf 2040033) (lf 3522835)) (node (lf 96217938911367) (lf 12685107381) (lf 1876069) (lf 3514795)) (node (lf 1269787) (lf 8412634141899923931268) (lf 1941613) (lf 138548129792016)) (node (lf 125905424130181) (lf 14966972615) (lf 17249018103) (lf 16912449571))) (node (node (node (lf 11074183301) (lf 126458065109076) (lf 11074183301) (lf 11074183301)) (lf 1466419) (lf 8389353501) (lf 3326251)) (node (lf 12013723795) (lf 1564735) (lf 57731273482279) (lf 3309933)) (node (lf 2214830101) (lf 127007486173319) (lf 7449927759) (lf 10469859356)) (node (lf 97318121824421) (lf 6510223377) (lf 8389500989) (lf 16644374648))) (node (node (node (lf 13355835527) (lf 15772418144) (lf 13355835527) (lf 13355835527)) (lf 103915996881045) (lf 53332690001999) (lf 3408201)) (node (lf 99516339626131) (lf 17248542897) (lf 9076870067985174806694) (lf 3449251)) (node (lf 105014032031895) (lf 1695949) (lf 1657385143260479568) (lf 125354929586206)) (node (lf 1532077) (lf 5704933445) (lf 141304358985951) (lf 139650057355316))) (node (node (node (lf 7379454313395251101828) (lf 16644923512) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819341499) (lf 140202699579551) (lf 3490133)) (node (lf 47832446984211) (lf 1859779) (lf 128108608430249) (lf 3506559)) (node (lf 319523) (lf 15906480325) (lf 2023603) (lf 13423108168)) (node (lf 12684992677) (lf 122609976533143) (lf 17249050849) (lf 14227767363)))) (node (node (node (node (lf 2483101701) (lf 117661166649416) (lf 2483101701) (lf 2483101701)) (lf 16040452263) (lf 778331) (lf 3277083)) (node (lf 1187857) (lf 139100906021045) (lf 13134568226422340206628) (lf 3375461)) (node (lf 87421711769747) (lf 56630151028807) (lf 8389501005) (lf 10940022812)) (node (lf 8412526040113556504708) (lf 14966972559) (lf 8523849851) (lf 12080971828))) (node (node (node (lf 1105927) (lf 138552693194836) (lf 1105927) (lf 1105927)) (lf 3691405331) (lf 8389402701) (lf 3309875)) (node (lf 1220629) (lf 69823216672799) (lf 13208364209916567371814) (lf 3309935)) (node (lf 103914386186381) (lf 1646665) (lf 69826438291535) (lf 139648446742556)) (node (lf 97318121808009) (lf 1728595) (lf 1153060609606910140) (lf 12080144436))) (node (node (node (lf 7305658333200028598407) (lf 126459138850916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 103366241058964) (lf 69825498701855) (lf 3162443)) (node (lf 12147990677) (lf 17181425852) (lf 57731273498697) (lf 3187075)) (node (lf 855771350710796430) (lf 1695939) (lf 1657385142991847472) (lf 138549069316126)) (node (lf 1925295) (lf 117112082825364) (lf 9445881521099734106334) (lf 14227767350))) (node (node (node (lf 112710479126669) (lf 17047576702) (lf 112710479126669) (lf 112710479126669)) (lf 16845889723) (lf 9371954918371161129118) (lf 3473751)) (node (lf 10256632915856606773254) (lf 55531042054213) (lf 1117020816129425608) (lf 10939924496)) (node (lf 1368227) (lf 5436465223) (lf 1859795) (lf 14362632278)) (node (lf 15906349229) (lf 1761493) (lf 3187075) (lf 15033172035))))) (node (node (node (node (node (lf 1204357) (lf 15436636262) (lf 1204357) (lf 1204357)) (lf 4228259887) (lf 16711950549) (lf 3326211)) (node (lf 1171471) (lf 33539064504349) (lf 17248821471) (lf 3211615)) (node (lf 14429642887) (lf 97926090784102505085681668) (lf 909419) (lf 109960827043856)) (node (lf 55528894275589) (lf 7449862223) (lf 16712130791) (lf 15435874339))) (node (node (node (lf 9463472261) (lf 15772221512) (lf 9463472261) (lf 9463472261)) (lf 1450033) (lf 14698569883) (lf 3227943)) (node (lf 936845489248256136) (lf 12684992669) (lf 130307497435301) (lf 3539301)) (node (lf 120407194820755) (lf 56630687883271) (lf 139104127590605) (lf 13087506460)) (node (lf 10847144907794593103878) (lf 5436465225) (lf 16980599003) (lf 14228455508))) (node (node (node (lf 4764917767) (lf 15772336214) (lf 4764917767) (lf 4764917767)) (lf 837768498751226002) (lf 8389304349) (lf 3309887)) (node (lf 46732801187861) (lf 17114325167) (lf 127008828350631) (lf 3482023)) (node (lf 103364630315148) (lf 12101532526851584983048) (lf 140203773255855) (lf 10603642910)) (node (lf 1044931881915957412) (lf 5839151123) (lf 69827243663455) (lf 123157382692916))) (node (node (node (lf 11342520455) (lf 139653278580836) (lf 11342520455) (lf 11342520455)) (lf 34638307581975) (lf 105785658228184424664121374) (lf 3342667)) (node (lf 99516339626117) (lf 565315) (lf 7047258185) (lf 3441021)) (node (lf 18144022470673) (lf 1053962173398220994) (lf 811091) (lf 12080930868)) (node (lf 3288703013) (lf 1540278906820018198) (lf 9408965512754617893054) (lf 876598)))) (node (node (node (node (lf 1335431) (lf 16643981379) (lf 1335431) (lf 1335431)) (lf 7449600047) (lf 2040021) (lf 3547567)) (node (lf 113809185431687) (lf 68723570810925) (lf 106993846205060452603936802) (lf 3440993)) (node (lf 1237129) (lf 117111747289221) (lf 1958123) (lf 126453501706256)) (node (lf 125905692598437) (lf 14966989007) (lf 16577781975) (lf 1925283))) (node (node (node (lf 10000375941) (lf 117661971955796) (lf 10000375941) (lf 10000375941)) (lf 11879686313) (lf 6510305309) (lf 3244331)) (node (lf 10403094675) (lf 139100905971885) (lf 1062975421309026468) (lf 3457383)) (node (lf 1286173) (lf 127007083520135) (lf 1135037413930401964) (lf 123155772080156)) (node (lf 127005338427527) (lf 6510223433) (lf 9372081034554964132026) (lf 15436415078))) (node (node (node (lf 13355786375) (lf 125359358771296) (lf 13355786375) (lf 13355786375)) (lf 33538661720085) (lf 1826911) (lf 3227973)) (node (lf 10537312403) (lf 1144019321196232862) (lf 8781695141208057757862) (lf 3375481)) (node (lf 86441664369572614550798358) (lf 15638077641) (lf 7449976913) (lf 116558836432926)) (node (lf 10994736881380318609442) (lf 14698602707) (lf 1720444884026638398) (lf 15772057652))) (node (node (node (lf 11342520453) (lf 138553901154406) (lf 11342520453) (lf 11342520453)) (lf 4228358203) (lf 122610245099679) (lf 3391829)) (node (lf 7822230220957683957892) (lf 1614019) (lf 128108608659625) (lf 3408255)) (node (lf 1297054836638056464) (lf 893005) (lf 2056439) (lf 1335363)) (node (lf 7315365933) (lf 16577716439) (lf 17249067233) (lf 17046683702)))) (node (node (node (node (lf 873787397950718084) (lf 17046683715) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040468655) (lf 2040009) (lf 3178773)) (node (lf 113810124955783) (lf 12685107357) (lf 59930162520133) (lf 3539297)) (node (lf 17044376608787) (lf 8412670172895966150788) (lf 8389501029) (lf 139647641436176)) (node (lf 125906229502117) (lf 16040714439) (lf 17249018089) (lf 16912769148))) (node (node (node (lf 13221666949) (lf 14227955796) (lf 13221666949) (lf 13221666949)) (lf 3691421747) (lf 6510256205) (lf 3178801)) (node (lf 12013756563) (lf 69823216705591) (lf 61029808365639) (lf 3342701)) (node (lf 4093911069) (lf 127008023044231) (lf 7449927727) (lf 15771861020)) (node (lf 92919941079177) (lf 1008921229322191048) (lf 1711436586065690684) (lf 16912810108))) (node (node (node (lf 11208417415) (lf 136354475212896) (lf 11208417415) (lf 11208417415)) (lf 103366241173668) (lf 69825498701911) (lf 3424585)) (node (lf 117108525670547) (lf 17248526513) (lf 1908841) (lf 3473785)) (node (lf 105014032031887) (lf 1679555) (lf 1657385143260479536) (lf 126454441230366)) (node (lf 1925293) (lf 5704933397) (lf 141304358953199) (lf 548918))) (node (node (node (lf 15944059559941) (lf 16912449643) (lf 15944059559941) (lf 15944059559941)) (lf 12685107355) (lf 140202699514015) (lf 3359063)) (node (lf 47830836371463) (lf 1613893) (lf 136904835899561) (lf 3539327)) (node (lf 417827) (lf 13758931085) (lf 2056419) (lf 14227767331)) (node (lf 11611185293) (lf 9076798001593970114710) (lf 17249018081) (lf 14228676692)))) (node (node (node (node (lf 4630585349) (lf 123158724870216) (lf 4630585349) (lf 4630585349)) (lf 12819226767) (lf 745499) (lf 3326235)) (node (lf 26940249612297) (lf 139100906021021) (lf 13134550210374361710628) (lf 3391845)) (node (lf 102815008792731) (lf 56630687899719) (lf 8389500973) (lf 11275567132)) (node (lf 1368103) (lf 16040714383) (lf 8389615675) (lf 1376310))) (node (node (node (lf 1543577607) (lf 139652204838996) (lf 1543577607) (lf 1543577607)) (lf 92484965266054652776169490) (lf 6510190621) (lf 3375413)) (node (lf 46731190509587) (lf 11732412989545260630046) (lf 13208337187768711561254) (lf 3375473)) (node (lf 846763051944411276) (lf 44535120453701) (lf 110621361574202983892762670) (lf 10603487262)) (node (lf 128104984289445) (lf 5839167571) (lf 140754468946108) (lf 13087703092))) (node (node (node (lf 1122313) (lf 15301697636) (lf 1122313) (lf 1122313)) (lf 4228309031) (lf 69825364451415) (lf 3195211)) (node (lf 14295474325) (lf 140750240579760) (lf 8121032807) (lf 3219847)) (node (lf 999886538786652302) (lf 1794255) (lf 1657384043480219696) (lf 139648580960286)) (node (lf 1532067) (lf 1761367) (lf 9445881521099734106302) (lf 14362001462))) (node (node (node (lf 95118293049477) (lf 138555109113976) (lf 95118293049477) (lf 95118293049477)) (lf 12550824091) (lf 1843297) (lf 3490135)) (node (lf 10671546515) (lf 46734143692805) (lf 1049465172316979368) (lf 11275468816)) (node (lf 1466531) (lf 6376005711) (lf 1859763) (lf 15033172003)) (node (lf 15906218125) (lf 16711950551) (lf 3227907) (lf 15033983072))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf8a1a7c34f076d 0x11541f14885863e 0x64412e4887864a 0x16742e640e781ce) (w 0xf92445c2bd1113 0x7dc09f488d877e 0xb1c0f1488f83ea 0x158c2e648918586)) (q (w 0x225627a83509127 0x1b0434fc6e50d3d 0x22661bb8084912f 0x19da44dc2a304b1) (w 0x227e329889d8dda 0x26a371c6e50dc5 0x15fc26648a18446 0x14cc2e548a38aea))) (q (q (w 0x15ae2b583e4914b 0x229e06880e1002d 0x1b84454c6ed0dd5 0x3fc08180169157) (w 0x22be07c83e6915b 0x17dc42c48b1877e 0xb140f148b38be6 0x123425d48b58582)) (q (w 0x1f0420587c2916f 0x105c40d48b98fa2 0x20ea45ec40f1177 0x22fe45e8829081a) (w 0x230620b8415103d 0x215c461c4131051 0x10343e148c59182 0x1b3a464c7c1118f)))) (q (q (q (w 0x16fa465c6eb0dda 0x19b2466c5a50bd6 0x15b2467c6770dda 0x220a364c6110d92) (w 0x572468c5ed0be6 0x10243d548d38592 0xa9446648d58f4e 0x2366376868a91af)) (q (w 0x237624288db8dd6 0xefc1f188cf07b5 0x207c2068830919f 0x104c204881a91bf) (w 0x137c2ae48df91be 0x21fc2f5888091c3 0x1b1c33e48e391a2 0x159c24f48e58d5e))) (q (q (w 0x23a6372866e91cf 0x1a4a46cc8d90ced 0x16742e446938d2a 0x19c636a867091d7) (w 0xf8c476c5630b91 0x20b4209885a91df 0x23ce2d285bc91e3 0x62c0c9886103c5)) (q (w 0x10343ee48f582f6 0x1bb437048f78fb6 0x23ee0c581e291f3 0x23f639080e50e55) (w 0x78a47fc57504b1 0xde42e04901845e 0x1ca4209872e9207 0x1e9c072879c920b))))) (q (q (q (q (w 0x206c07287c0920f 0x242e37686be9213 0x24363e880e51075 0xd4c31986890cc9) (w 0x90c12c490f839e 0xe141c488ee9223 0xe2615285be870b 0x18d2477c2c905c1)) (q (w 0xb6a31ac1cf0c12 0x244e152818b1122 0x1f0a48ac5a903c5 0x23f647e80dd01be) (w 0x78a48bc5330b9d 0x204400b491983e2 0x105c42448118f26 0x101440e491b8806))) (q (q (w 0x19ca48dc91b1052 0xf6c48ec6a30d8e 0x1a5433a491f893e 0x248e2f485989243) (w 0x24960bd817d0391 0x78a493c6d50da5 0x24a616282c103e6 0x1732495c6ed0d51)) (q (w 0x169c214492d8b42 0x18ce31981ce925f 0x2384485c90b0dd5 0x72a498c5330b9e) (w 0x24d627a8933835a 0x732306c60d0dad 0xf9249bc22f0316 0x19dc37589399126)))) (q (q (q (w 0x121434586118c22 0x24ee11581ca8dd7 0x1d2e3a0874b002d 0x24f608281070202) (w 0x1df43fd88ad0ea1 0x115c37548ad927a 0x24f615582e28dd7 0x16ba49fc6d50dcd)) (q (w 0x7740ed84230baa 0x175645585b68847 0x22ae10c821105b1 0x250606d80cf002d) (w 0x28a4a1c5ed107d 0xdd429749458272 0x25262128478928f 0x252e0b2815d072a))) (q (q (w 0x19ea4a6c2f70689 0x2546378894f8daa 0x1b5432b495387c6 0x25562d285dc8caf) (w 0x14ba4abc6cd0bfd 0x256625484ad03f2 0x14bc0f981f90399 0x25762d7858292b7)) (q (w 0xa7614e82af03c5 0xd4c00189570cc1 0x23ee47d825a92af 0x12724afc6cd0cc1) (w 0x115c1f149618ac2 0x19bc372865492c7 0x10a24b2c3450cdf 0x9040f144298242)))))) (q (q (q (q (q (w 0x25a629384aa92cf 0xa7e14f82b303c5 0x2ea159c6090c0d 0x7cc4a346078486) (w 0x64c25581cd095a 0x251e2b3849a8c13 0x190c4b5c6950cfd 0x35606a89108c87)) (q (w 0x25b615a859b0b99 0x16624b7c5a70b05 0x25ce26289718b0e 0x78a4bac3bf07c5) (w 0x1a5432d49778b5a 0xb8415388b48cb7 0xed4242497985c6 0x18042ff800292f7))) (q (q (w 0x1f0417e87c88bff 0x1f8c17e87da8c03 0x25fe307864492fb 0x78a4c0c243002d) (w 0x47c0a249838356 0x183e3078640930b 0x73a320c3af0689 0x158424d462f8c5e)) (q (w 0x19863308352930f 0x78a4c4c29503c5 0x260214dc2ad0536 0xab612e82590322) (w 0x144c2bd827911f5 0x23ee0be81b084f3 0x1a444c0c6c70d89 0xbf427383449317)))) (q (q (q (w 0x16ac2388428931b 0x264634f8654931f 0x16620fac1f504b1 0x1b1c32c49938be6) (w 0x2de05b82468cb3 0x264a4cac079028d 0x12aa4cbc4c50b0e 0x15942e649998a52)) (q (w 0x17f42fd80029337 0x17f621d873a8bf7 0x25da0d8c8ab0361 0x16942ef49778a26) (w 0x267e1df8962933b 0x12b24d0c43b0e45 0x110439549a38622 0x269e08e8142934b))) (q (q (w 0x51a4d4c07b0149 0x236424249ab80fe 0x3c40b248d987d2 0x1ea422b87b8935b) (w 0xb2e16585e6935f 0x28c053807d076d 0x26ce05c83d09363 0x12824dac3af11b1)) (q (w 0xeda4dbc6950d4a 0x26e605380a306e6 0x12ac0a381fd0a5d 0x250418980390066) (w 0x10ec432873b12b2 0x19dc3768653131a 0x20ac1aa899f075e 0x101420b83391096))))) (q (q (q (q (w 0xbc418c840f107a 0x234402d817d10f2 0x16644cb84c5098e 0x160a262c4c50b0e) (w 0x9ec05b85af1366 0xe64178894b02be 0xce2468c33906be 0x265e1ca8941882e)) (q (w 0x23424d9c4390989 0x20e43a78405082e 0x16c178817d081e 0x2502468c24908fe) (w 0xe5402d82f1080a 0x16c4263858711a2 0x2572468c9b3098a 0x58c395811f048e))) (q (q (w 0xd7c1cc844107a2 0x222415a84170672 0xfa433d86d50de2 0x41407f882f08ae) (w 0xbc418c817d0e9e 0x3c412485b100b6 0xa0413f8582848f 0x103c21c82468503)) (q (w 0x234426284c70b0e 0xbc41fa8996848f 0x4144a043f580b6 0xfd412383610eb2) (w 0x91e02d82f111a2 0x20ba1fac4390fb9 0x191413480f90872 0x222c15e86f70c96)))) (q (q (q (w 0x67c20783f5046e 0x91e123845d098a 0x131e28f828f0b6d 0x20fa123c405048d) (w 0x17c08946458872 0x91c20786448cf7 0x16b41654247898a 0x234610d809a8597)) (q (w 0x190e134864307cd 0x1f0a123c5ed048d 0x91c26289418872 0xa844c44247881e) (w 0x229c15681b092bb 0x6c6178805b02fa 0x26cc0d882a31349 0x25cc123840f098a))) (q (q (w 0x12b41ba84aa8363 0x6c42fb885a848f 0xab64b985ed12e6 0x190a262c6ed0d39) (w 0x1742453c2bd01f2 0x12ea4b9c4bb0ac2 0x265e1f389898ace 0xb7417182311121)) (q (w 0x15ec0f882569367 0xd224ddc1f30b7a 0x2640b149bd8766 0x270629985c8937f) (w 0x17244e1c90b0ab9 0x271e36a86f0938b 0x161c276849109a1 0x272e03d81469393))))))) (q (q (q (q (q (q (w 0x1a824e6c54303c5 0x24fe25085b7127e 0x239e17e88e707b5 0x273e17181f104b9) (w 0x25724e8c4651101 0x78a4e9c2a510f2 0x1aa24eac297054e 0x145c25e85b711f2)) (q (w 0x23941f346a9891a 0x60c12e48f98982 0x27661cb854c93af 0x12fa4edc991068d) (w 0x227c1a349dd8ace 0x277e36a86c2913f 0x278625e86ad0aae 0x1aa62ce85330d51))) (q (q (w 0x1234299851713c1 0x278e232888a93c3 0x15a434a86b1097d 0x15a61f386430cfe) (w 0x126a321c6d50d41 0x14542de467f923a 0x1ac64e386ac8d43 0x1aba4e2c59d1389)) (q (w 0x145c2db46af8d8e 0xbf428b893e938f 0x220c232875c927f 0x26dc33a49e59096) (w 0x1b1c35146758a2e 0x1b1e06e825c8d47 0xb824dbc05909a9 0x8c445a49e78422)))) (q (q (q (w 0x8924f4c2dd05c6 0x9624f5c22d0122 0xf6c05e85bf0af6 0x15ec35084a093db) (w 0x1a8612e82590306 0x1b3a4eec9dd07cd 0x164c1f489ef913a 0x232c2c949f1863e)) (q (w 0x164c4f783e493e7 0x22324fbc3bf13eb 0x27cc44449f992a2 0xa4015825c93e7) (w 0x275e05e89d68053 0x19da4fdc5331069 0xbf41f3849f098a 0x2462262c48d063e))) (q (q (w 0x27e44f146778426 0x1ce248cc0f908ca 0xa844e749f9888e 0x9741208676939f) (w 0x164a4fec2e304b2 0x11944fb49ff93de 0x280e2bf82569403 0x12aa502c58b09a1)) (q (w 0xbdc1a54a079406 0x282e1d9834a9413 0x1352506c57f04b5 0x85c2ef4a0f8b1e) (w 0xace15980029423 0x12f2509c2b505b9 0x18342c94a15891a 0x7d412d460d8d8a))))) (q (q (q (q (w 0x1b164ef86d283eb 0x42a369c6d10b25 0x155a003c007000a 0x123425f49df8a66) (w 0x170250cc31f142f 0xf9250dc5150b36 0xc7c47c495192a2 0x22d417048f98a66)) (q (w 0x287e35885ce943b 0x1ab233ac67507b5 0xa640f146ad8daa 0x192c31046d58552) (w 0x17562ea88888c43 0x257e1a9895f0c9d 0x28863ae80f90fd9 0x27f42bd850d0b79))) (q (q (w 0x27f615282dd04b2 0x178e2f1856f0bc9 0x17963ab80f90fc9 0x288e4dd89150b7d) (w 0x289641582fd10c9 0x66a513c4651111 0x2282514c03103ee 0xcc44c48a1873e)) (q (w 0x234602988d09133 0x16ba514c17b1451 0x143c2a545af8a26 0x152628785488a97) (w 0x124a19dc2f10675 0xbc419c449385ea 0xf4617983d08673 0xc4a18bc2ef062d)))) (q (q (q (w 0xbbc18a431385de 0x6ce0be81b2862b 0x14b22a6c50f0a99 0x1434297452d8a1a) (w 0x66e0bd819a8a5f 0x2da0cec17b0339 0x5ec33b40b784fe 0x19de28789d884ff)) (q (w 0x149244dc0dd1135 0x5d40d245258a0a 0x69e0ba81a6834b 0xc2211fc177047d) (w 0xba4195430985ce 0xca617483288657 0x14fa183c2e7060d 0x1424247453f8a0e))) (q (q (w 0x6260b98188891f 0x286249ac06b1269 0xabc4dd49d989ba 0x256e286895a855f) (w 0x1aa24ddc4d913c1 0x11841c246a989b2 0x24fe273893e870b 0x244a47cc4e111f1)) (q (w 0x1814001491382f6 0xe30180028c0b 0x2b2012c60b0049 0x185405646038c26) (w 0x182e31581ce815b 0x73a309c62d039d 0x18f411f41cf8c62 0x185632e8352847f)))))) (q (q (q (q (q (w 0xd4a315c65f06a5 0x19941a9462d8cc6 0xd4e33383528c63 0xe2a31ec6690715) (w 0x1a64247438b8cd6 0x123e34d848e8cbb 0x18f22b6c6cb0ad9 0x1b94012463d8dda)) (q (w 0x180e3728602804b 0xe2a2b6c6e50ad9 0x192c056438b8d2a 0x182e36e860a815b) (w 0x184a30ac6dd0c29 0x1b7c31546138dbe 0x186636686188c57 0x193a313c6cd0c4d))) (q (q (w 0x1b34328464b8d9a 0x1946366865c8c9f 0x73a001c6bb0005 0x1aec31641cf8d76) (w 0x181634486048c5b 0x1892318c6890c61 0x192430f46258c92 0x18a632486288c3f)) (q (w 0x18ea311c6490c45 0x203400b463b8c92 0xd761ae80168c93 0x5a179c2f3002d) (w 0x1db400b42ef85de 0x197e40580168cbb 0x5a172c2e5002d 0xbd400b42f185e2)))) (q (q (q (w 0xd5e1ab801685eb 0x5a1b1c363002d 0x200c00b46638f46 0x199e3f980168ccb) (w 0x5a334c7f7002d 0x206400b466b902a 0x1a563fd80168d13 0x5a34cc7d9002d)) (q (w 0x1ffc00b469b900e 0x1b2e3df80168d77 0x5a366c705002d 0x541b340178e4e) (w 0x1b763b88366802b 0xd9a005c00b06cd 0x1e3c36e40118022 0x19263c7864886cf))) (q (q (w 0x2da249c1810925 0x5c432e40b782fe 0x197e3c6865e8cbb 0xbd2172c76f05c9) (w 0x5e424742f58302 0x19460bc8650891f 0x1992331c7630cc5 0x1dd433346658f0a)) (q (w 0x19a63bc86688ccf 0x1a22335c7970cd5 0x1df434a46898f36 0x1a663b586988d2b) (w 0x1aea34dc7890d35 0x1d9c36546bb8f02 0x1b3637e86cc8d97 0x27c200bc71d002d))))) (q (q (q (q (w 0x13dc30446dd89c6 0x131626e84c48c13 0x96c0fa802b0335 0x4400a881083eb) (w 0x271a36fc8750016 0x1884371814f0266 0xaf44f186f70dde 0x672372c59d08ca)) (q (w 0x24d4376c1c903e2 0x96a37ec1ad09ea 0x1f2a382c1930486 0x17fa393c7c1063e) (w 0xf941f483c70642 0x1dc629987ca8edb 0x1e8e43382fd1059 0x1f223dfc19104b5))) (q (q (w 0x13943f147d989ca 0x139427588208fe7 0x20cc274881a8fef 0x1ffe27288648ff7) (w 0x1b162c986c50abd 0xb82401c4eb0766 0xbdc1ee4807858e 0x203601a82569017)) (q (w 0x205612e8a29028d 0xf061e183c112ad 0x127a1e1c3af0695 0x15bc2df48198306) (w 0x16fc0f9891492af 0x16942f049158b86 0x8c411681e293c3 0x2866229892c93e3)))) (q (q (q (w 0x1552514c57b0b81 0x113c2ee4a2b8a32 0x141c2ab4a2d8a62 0xf3c2144a2f8a0a) (w 0x1c4a214c5a708de 0x28c63c9887513e2 0x1ad631886b50a49 0x1d1a519c58d13c1)) (q (w 0x1b2251ac7ef0592 0xb245194497892e 0x173a519c5eb08ea 0x16fa51bc2bd08ba) (w 0x11bc36f4a398b4a 0x14cc25d4a3b88e6 0x172251fc48d147b 0x29062aa8a1b9436))) (q (q (w 0x28a521c5150aa9 0xae42e64a4580f6 0x5e424e87828573 0x145c24d4a4782e6) (w 0xb9c17688011026 0x142c2db88769493 0x16744e34a4b8a0a 0xddc0198314949b)) (q (w 0x81c10485ca949f 0x81c10485ce94a3 0x294e284849c840f 0x285252ac047097d) (w 0x12ea52bc209040a 0xa8c39d4a59870e 0x11452a4a5b854a 0x2956246849a808b)))))))) (q (q (q (q (q (q (q (w 0x297628585070b91 0x297e43b88d710f5 0x16ea530c36f0935 0x14145294a638a2a) (w 0x148c0f485b694a7 0x261e4c385b694cb 0xbba533c3a50691 0x25845324a698072)) (q (w 0x4433245238a46 0x27ca535c00b002a 0x196c36c4a6d88ba 0x1e5c4e94a6f8696) (w 0x3ac1ee49d3854a 0x5ec5344a718792 0x29ce2d185ca94d3 0x1a5253ac6af0dad))) (q (q (w 0x211c00a800b0022 0x29e62d485c094ef 0x29ee22d84530c61 0x29f622d84530cc1) (w 0xeda53fc3970bcd 0x177443e438d871a 0x5ec12b4a818a26 0x143c5404a8382fe)) (q (w 0x22442a185e29503 0x1c72542c2a112ba 0xa8c12e4a878546 0x2a2e1518a829513) (w 0x25bc1b34a8d8e3a 0x2a3e17a82f102fe 0x962249c5110925 0x8842a5480d901a)))) (q (q (q (w 0x2a4e04580a29523 0x29621c8c3910a99 0x148424d4a59863a 0xdd418a452185f6) (w 0x2a5e18c8344952b 0x1fc254cc3230349 0x2a6e17482e7068a 0x1a3c54ec9270b25)) (q (w 0x132c15684cc953f 0x4b2156c5850b8a 0x85c16f4aa18166 0x2a8e152825885bf) (w 0x110421d87b7120e 0x15d444d871f0492 0x2a9e06e8258954b 0x5840af821f0135))) (q (q (w 0x1b9607c86e49553 0x2aae3ce826b0f3d 0x273e2f789cf1121 0x164a556c5f513f9) (w 0x10543da4aaf89c6 0xb8c1098a229563 0x9ac3ce82a505ba 0x1d8c3d984150f6a)) (q (w 0x173a559c5f50f3e 0x12bc3d64ab58dea 0x1ed255bc5150a2e 0x1a7c36884150b26) (w 0x2ae617e8517130e 0x111c12e80dd0e3d 0x12840c1824d0f3a 0x1a7c369424d850a))))) (q (q (q (q (w 0x1b9c55c824d1577 0xbf420a87b5153a 0x1eb428b84130f4a 0x11fc46a8ab30f6e) (w 0x2a7623f88d4849b 0x111c38f80dd1555 0xb7255ccab30f6e 0x2a162f789cf150a)) (q (w 0x97415184470e3d 0x3fc08186630332 0x2a143dc89190e86 0x1ebc3cf826b0f3a) (w 0x1b3c44e83e7063e 0x27dc1df844f0b26 0x44c20080f10f52 0x2a7420a87b51572))) (q (q (w 0x1e943b187b3049a 0x93655987b70826 0x934542c4eb1561 0x1e7a126c4130f4a) (w 0x2aaa54ec7431232 0x2ae6223871f0546 0x1e7c12e826b0f39 0xb7417182c104fe)) (q (w 0x1d255ec7b31572 0xb540b280490142 0x145c17e84a080eb 0x22d40cb87ad157f) (w 0x9740c1807505b2 0x1e943b187b30052 0x2af42438ab91556 0x1ed42c986d10d3e)))) (q (q (q (w 0x93420a8111021e 0x2a742098ab30f6e 0x1ea203acab30f6e 0x1e9454280750802) (w 0x2a143d240758826 0x25745554a858826 0x1ecc17082e3058e 0x28242584a9d8ec6)) (q (w 0x1bfc0f881f30766 0x2ae416e89b31122 0x2a742c986d90cb6 0x1d8c3d984150f6a) (w 0x2acc3db824d00be 0x1d43dc8a850bde 0x2ada258c4130f4a 0xecc401834b05ee))) (q (q (w 0x224437f865b03e2 0xb744d984910db2 0x2ae428082270b26 0x1d8c3d98591153a) (w 0x10543da87a50bde 0x2acc3db84130962 0x1ee4542824d00be 0x200c37f41f180ea)) (q (w 0x89c55c85171366 0x1edc3b187b3153a 0x1d43dc85ef1566 0x7c43d684130f4a) (w 0x7c634f84a080eb 0x135203ac0751561 0x13ac3d2404d809a 0x11fc03a88d4849b)))))) (q (q (q (q (q (w 0x159c13184be80eb 0x227449583e307d2 0x1bfe1ba852c8963 0x12123d6c5150935) (w 0x17ac4ce48d5953e 0x282627585929367 0x13ac46ac3af11a9 0xb7449485bc950b)) (q (w 0x157a494c9790556 0xc7c46c4a9d876a 0x12ea558c3af08b2 0x2232559c535063a) (w 0x2ade3a187a908b2 0x2ada55cc0f91119 0x2ade0788103020e 0x2a12488c0d11221))) (q (q (w 0x15d45514abd88ba 0xe4252819a9547 0x116436e87ae894b 0x15c3d4874309a2) (w 0x3c4083810300b2 0x221451684ba8e87 0x66440a4a2d863e 0x1edc38f82b104ba)) (q (w 0x1d43d584390876 0x1eba560c40d0f4e 0x128c4fb84d109be 0x26bc078805700b2) (w 0x235c0348113102a 0x15fc12185c10cc6 0x96412e85750af6 0x10ec3db871f0562)))) (q (q (q (w 0x1ea420687a70872 0x1eac20b87b50806 0x1c7a034cac100ea 0x1a406e84a38876) (w 0x10343d380750f56 0x14ec2d1890e80d3 0xf8c2e785cd0706 0x2aaa4d7c89d1152)) (q (w 0x1a620b87b500d2 0x2af2555c16d1509 0x110438f4abd82d2 0x2b0615282a30f6e) (w 0x1eaa561c3ed02c9 0x128a560c0751582 0x1e9c21c87b70556 0x1e7413587b5081e))) (q (q (w 0x1e7c03a87ab1582 0x103c21c87a68947 0x2b1616482dc9583 0x226403187430225) (w 0x90c1ee8663094a 0xc412c857f0b02 0x241c0a3825d03ee 0x10e438f87b50f4e)) (q (w 0x2a9412484411582 0xe42538a94894b 0x15ec2c085c107ba 0x1e9c483825d04b2) (w 0x18c04247438492 0x198c55b811306f2 0x20540a38199032e 0x90c2e080dd04ba))))) (q (q (q (q (w 0x1b3c44d889d0af6 0x1d0c21d85930e3e 0x1edc2f987b509d6 0x1c7a252c7a5094a) (w 0x1d0c2bd843b1136 0x90413f47438b7e 0x97412c82dd05c6 0x1d0c3db8439120e)) (q (w 0x1eac3d98249094a 0x1a6251806900ea 0x1ed403a8ac10f55 0x1e7c034879d04d6) (w 0xb8c109891480eb 0x1d43db85f305ba 0x1a43ce826b0f6a 0x1d8c3d9879f0946))) (q (q (w 0x1d605e867a80d3 0x128e26581b10999 0x2214299896b1569 0x19ee18c899e894b) (w 0x12a23a1c6cf0b25 0xfa2483c4ed0922 0x17b42cc4a95863e 0x139454f4aa58b0a)) (q (w 0xa5c4f88978953f 0x2ade15588cc956b 0x161c27684910945 0x161c27685989583) (w 0x2b2629c85c8958f 0x14e418d83850c79 0x12ea1c2c8a9113a 0x2b2e1f4863d91ca)))) (q (q (q (w 0x27a2485c90b0aa9 0x85c4ea49e9956a 0x25e416482dd0bc6 0x2b3617e891e956b) (w 0x1782567c8d70f6d 0x24ac4cb4ad18bda 0x1bd44444997913a 0x194c1a44ad392d6)) (q (w 0x4ce099814e95ab 0xbf40a7c67f07b5 0x2b5e4a383da8cff 0x2b6624684d90939) (w 0x292256dc4e51001 0x2b7640084e51576 0xb8c16e827b04fd 0x9641218a6895bf))) (q (q (w 0x1fd2534c3dd04ba 0x14c45604ae18872 0x2b962f9881295c7 0x1ef2573c16b12f5) (w 0x13ac3204ae984d6 0x22ba575c2e705d2 0x972457c2eb05d2 0x6d42664aed8326)) (q (w 0x2bc602f834695df 0x9de13b82a30255 0x2ad2579c2ab0b85 0x1c943a4844f0bd6) (w 0x22bc1f18813102e 0x1fe421c89630876 0xba420984030ffa 0x227417588090ede))))))) (q (q (q (q (q (q (w 0x13ac1a347258d9e 0xf9c078811300be 0xb9c17582e90ff2 0x1b6432d86cf113a) (w 0x2bac3fe47498fe2 0x1c943f887490802 0xbac3fa83db017a 0x196c36888e905ce)) (q (w 0x2bac3f847258db2 0x1c94204840d0ffa 0x972392c6d90cb6 0xaa42de474995be) (w 0x1a9a457c5290b4a 0x1c40894adf8c1e 0x2bde27d87a095eb 0x2be627089711009))) (q (q (w 0x190257dcaf70fe1 0x1ff257ec2e705d2 0x2b861ff83fb15c2 0x132c0d7839b0a99) (w 0x4241fb4aff89a2 0x25a418984ac9603 0x2c0e2738a4892d3 0x225e24d88970aa9)) (q (w 0x17862ee8a910bc1 0x16745724a918b0a 0x164a582c4571382 0x13ac583c65b0db2) (w 0x19c0e54aeb95d6 0x233e46787f49613 0x1fc2585c33307ed 0xb62575caeb0806)))) (q (q (q (w 0x3940894b0d916a 0x12440d68a04961f 0x8dc2b64a05865e 0x2f407288ce9623) (w 0x2c4e1518aec919f 0x1fc258ac2a30285 0x1f5c39284131412 0x2c660c181c8962f)) (q (w 0xb8258dc4db0b25 0x7fc2974b1d8432 0x2c8624884ac963f 0x2c5e58b8415101d) (w 0x205c40284e11479 0xbb417485850b0e 0x2c5c57e87fc947b 0x2bee57d865909ae))) (q (q (w 0x24ac52485a51459 0x195432985850d3e 0x1fe44b18a9b102e 0x13cc27b8805080a) (w 0x2bdc3f883af0f42 0xba426b8afb0cfa 0x2c5c3fe82ed05d6 0x24ac51e8598945b)) (q (w 0x2be454d4a3d945a 0x1fc41d78a3d0ca6 0x105c5168b170ffa 0x1fc45818800945b) (w 0x2014298840b1582 0x10e458285c90fea 0x19e44b5869f0dea 0x115c17582e907c6))))) (q (q (q (q (w 0x205c2ce8b170ffa 0x28b42f988130bda 0x1fc457087f88fe3 0x1fd646e85ce8fe3) (w 0x1fc651687f115c9 0x2376033806f05c9 0x722516c0dd0285 0x64c4028a3d835a)) (q (w 0x23741728add09be 0x1fc440780d101c2 0x2bb456d480589ae 0x29263f8880f100a) (w 0x64c0e6870511b9 0x2574115880515b6 0x203c404876f1492 0x20163d084d70fe2))) (q (q (w 0x203c3eb87250b25 0x203c57488050fe2 0x233a392c7d70fe2 0x205c22b82e705d2) (w 0x9ac3de872511ae 0x1ff43f8880f0fae 0x13942c94805962e 0x20145768801119f)) (q (w 0x205c4b1889d0d9e 0x1e843de88d7054a 0x1f5c17582e904d6 0x203c58b87fd0e4a) (w 0x2bac3fc47258fe2 0x1ff43f8880f0e4a 0x3443824725962e 0x1f5e05e81128f43)))) (q (q (q (w 0x15b23f8ca630935 0x29d42c947f98496 0x39412d47fd942e 0x201623485dc9003) (w 0x19a2092c1250505 0x20e4008800b002a 0x3440708668902f 0x33c06d866891bb)) (q (w 0x292610b854c942f 0x298e0c9824104ad 0x132a480c22b1201 0x163c19c4a9b8b16) (w 0xd4a56dc4cd099e 0x243a56ec36f083a 0x692570c2b70576 0x2b9625d84bf041a))) (q (q (w 0x2ba628b8abb0935 0x29e2559c4e11565 0xaca53cc1e3053e 0x181a575c0c10192) (w 0x4aa06cc3cd01b2 0x9d40f1460784f6 0xc401381c484eb 0x181e303815e804f)) (q (w 0x2bde1d8816b0909 0x2be63c184f70ec1 0x19c03787050cb9 0x13161df84c48e0b) (w 0xc7c4ec88e507d1 0x2bee27d876093b3 0x12fa57ec31907d1 0x12fe0bc8175063e)))))) (q (q (q (q (q (w 0x1efa581c5330979 0x2aec52340ed81da 0xbf424f47bf8a2e 0x5ce0bc8173160b) (w 0x197253aca750979 0x164a32ec0d101c2 0x27d253ac53314ea 0xf9258bc5e7089e)) (q (w 0x5d458148ed91da 0x8ac5114b0382f2 0x5c43b082a505c6 0x2c8e2fa8a238f16) (w 0x78c48081ab038d 0x1d843c3819314c6 0x1e2c0b8852909be 0x281a592c4d7054a))) (q (q (w 0x259a503c19309f2 0x5c412e82590316 0x17ac51149678f16 0x17cc53a8790964f) (w 0x288a53ac17902ea 0x19744b34b298be6 0x1dea4b3c1ab035a 0x19743bb8337133e)) (q (w 0x134c12c831901ca 0x2cae591877f1146 0x1ddc0728a2904b1 0x1e0c52381730a2a) (w 0x2cb627a84ef0ee6 0x133c3bd867b0eed 0x9642b8858f01ca 0x259c59688a31656)))) (q (q (q (w 0x19ee591877f0ec2 0x19ea451c16d12f5 0x2274368869f0a62 0x1e442c982a50d9e) (w 0x1e6453a87871652 0x1bea33dca23164e 0x89c119855d076a 0x62c0e346fb8ec2)) (q (w 0x22d43b08967165a 0x1b4434f878b02e2 0x22a451b873f054a 0x260433d86fb0d9e) (w 0x2ca43c885930dae 0x2c9c3cc8a750f0e 0x1da4591877f1446 0xa9433d86fb05b2))) (q (q (w 0x1e442c986d71302 0x19ee591877f1652 0x281a37dc0e104b9 0x1d843b98783164a) (w 0x17cc3c884eb09ca 0x19ee33d8a23054a 0xc4a4b3ca1f0979 0x10e43ca4a0786ea)) (q (w 0x287e20a877f0cf6 0x287c511c40f0eed 0x167422b85c8943f 0x2c8e32e870494eb) (w 0x1e42592c4470e35 0x1dda593ca1f09d6 0x2c9607280dd164a 0x256a594c67b0f2a))))) (q (q (q (q (w 0x12b43828b2b86ea 0x2cac25647058956 0x64c3824b2b8956 0x1d8433d849109de) (w 0x291e28b8a468e0b 0x1a7c59487050f06 0x19ec3ca85930da2 0x1c165938a1f0f22)) (q (w 0x1e543c184e50f7d 0x1efe50f87910cf6 0x1efc24881931655 0x1c143b984f500e6) (w 0x298a382c67b0ec2 0x1cc0e647bf852a 0x1efc480819309f2 0x1dfa593c78b02e2))) (q (q (w 0x12fc3bd84010882 0x19ec3ca86cf1256 0x1e1c50f879109be 0xa8c38d85930e0a) (w 0x137c0d4865d15da 0x1c143c38a1f0f22 0x2c8a25fcb270ee6 0x12fc0e2465d80ce)) (q (w 0x1efc48081930cba 0x2bb225fc78b02e2 0x5c425f895d164a 0x1d8433d87950f16) (w 0x12fc58d8782897f 0x287c3c887050f0e 0x1b4434f8a468cbb 0x136c32e867b0f2a)))) (q (q (q (w 0x1c143c384bf0f06 0x1da225fca1f0f22 0x19ee3c8865d84d6 0x1c1626683970671) (w 0x1d923b0c0670225 0x1e4232ec4bf0cba 0x1dde3bb865d081e 0xce232ec65d0f21)) (q (w 0x2bec3b94a1f835a 0x1dfc21c8776948f 0x9ac3c84777882a 0x1da425f87650eee) (w 0xde40ff852c8eef 0x44c03984188f23 0x1dcc0b9878295f7 0x2c0c3c384f109da))) (q (q (w 0x1b243cc86ab0d3a 0x5dc2cd85a50ada 0x1c6a0bcc4d702f2 0xf6c06385bf0556) (w 0x5cc17e86a51242 0x135c57c84bf0eca 0x1e541df865d02f2 0x5ce32e8a470eee)) (q (w 0x10ec39f89290e35 0x1dfc3b9831f114e 0x1e643c38415082e 0x16642b785850b0e) (w 0x5c40bb817502e6 0x1e5432e83bf0f16 0x19742f987690eee 0x5c651187770f2a))))))))) (q (q (q (q (q (q (q (q (w 0x19ea0b9c57907b9 0x5c625f876502e2 0x5c60b884050ef5 0x160a01cc0390625) (w 0xa0405b81210b5e 0x5de35889c082eb 0x123a0b8c1710cb9 0xbb4328417985da)) (q (w 0xbb61bc8b1e8503 0x2372247c5eb115d 0x136c50a44bf81ca 0x128e2c384a28b5f) (w 0x28b2328c58515a1 0x141456e465d8546 0x1ac626c8a3e8cf7 0x1bf238dc5eb1225))) (q (q (w 0x141435a46fd800a 0x1cfe2728ae88d6b 0xe12291c1e70a45 0xd541dc438588c2) (w 0x15c426943b98776 0x17a451c43bb899e 0x134e03586fc899f 0xe12252c4570949)) (q (w 0x10dc1a94385874e 0x1fe41ed45718856 0x1d963c881468dfb 0x2bac2b847698b86) (w 0xbca3b9c17107b6 0x160401581f500ce 0xc7c25d41f582f6 0x202a3bdc48d0eef)))) (q (q (q (w 0x22741f18345077a 0x1dfe36c865b0d9e 0x2bca3c1c86114d5 0x1a1c23347878bd6) (w 0xc7c1f344678c56 0x159c17d8a608d0f 0x17ec30b80ca8f17 0x3c44ec40cb82e2)) (q (w 0x17ee22788410226 0x17ec2f386a910b5 0x87410c885107fa 0x24040e2819f0356) (w 0x213c42c881f12ba 0x15d4037800910aa 0xa9414282410af6 0x1034072819104ba))) (q (q (w 0x2a7c4bd45fb81da 0x211c388845702da 0x21f4430873710ea 0xb842ef82331202) (w 0x2aac38846178546 0x1b7c05288270e6e 0x11c40ad834f0016 0x17e42f3844f08ee)) (q (w 0x2430b82d7039a 0x1c15182a50322 0x21e42208736869f 0x8740e24471916a) (w 0x185e287895d1202 0x15d401d830f069d 0x11c412086170af6 0xa9415180ed000e))))) (q (q (q (q (w 0x240c8825d0542 0xc3c01983dc861f 0xea076c0ed0b02 0xc3e18884af05da) (w 0xc3c2fd80ed0225 0xa9420683fd081e 0x1bc0c8825d141a 0xbbc1ee40ed81ca)) (q (w 0x135427e81c8861f 0x185c187805700b2 0x15d40bf85810486 0xd3e14a825b141a) (w 0x2a12238c31507b9 0x1cf43af85fb82d2 0x1164426479593e6 0x115c3af479988ba))) (q (q (w 0x20b23ccc7990ea2 0x20aa3cac9f30f2a 0x1e5439d875d0bf6 0x21240b486e48bf7) (w 0x1ce443188810fd6 0x1e642fd875b10fe 0x162c2fc82e1056a 0x150c2fc82e08dcb)) (q (w 0x160c26a82790442 0x135c0df84fd0dca 0x94c0bd82a3054a 0x9e622c8a8484a7) (w 0x21d4423875902ce 0x240438888270e6e 0x5ec15182950466 0x1b96220873882cf)))) (q (q (q (w 0x1e642fd879590fe 0x130c11282b51122 0x94c288849312ba 0x1640b38b0909ae) (w 0xff4081805700a2 0x5ec15182a50542 0x1034207810f069e 0xf920b3c0e501da)) (q (w 0x1a7c44e849d0ace 0x145c2c986d10d9e 0x1104398872d08b2 0x94c220871884a7) (w 0x212c0b4827884a7 0x124e39d875d1056 0x1e5424987f704a5 0x59c18780ff04a7))) (q (q (w 0x3c415182a507fa 0x43c1a7818302f6 0x394076840d081e 0xbcc081825282cf) (w 0x5ec0c18167079a 0x103407680e5069e 0xa8c152840f07fa 0x1b720b3c10f01e2)) (q (w 0x21d4423886b0f32 0xb4448085df104e 0x1640e284d505ae 0x185c187810300ae) (w 0x15d42bd817f0b02 0x1e840c9825b141a 0x394078810f02ce 0x103c1fe840d01da)))))) (q (q (q (q (q (w 0x1d841874167852a 0x96c0bf858104a7 0x3b407287a10326 0x6b427e434f82ce) (w 0x160412182528927 0x3b4072825b02fe 0xf340fa811284a7 0x3941ad831507ba)) (q (w 0xd642384315881a 0x3661e680d90252 0xc3a094c167161d 0x7d60bd80e503ea) (w 0x160a187c5430775 0x2b62261c5d70ba6 0x1ccc27485171576 0xa8c3988a5b0e52))) (q (q (w 0x164a2e9c2a30e72 0x1ffc41583af14de 0xc3c2e9844110fe 0xce41ee82f70bf2) (w 0x22d4170847106aa 0x19c0fa83cd01b2 0x4a402f81c1036e 0x60c18a895d1202)) (q (w 0x59c1a7825302f6 0xa8415282950546 0xff420680ed01ca 0x2c245344129881e) (w 0x8ac07282590b02 0x7d62a185e682cf 0xb640858221136d 0x94e27e8b0d0226)))) (q (q (q (w 0x8ac45581670382 0x103c1fe840d03ba 0x15fc2ba8a8315da 0x9740c582590486) (w 0x11c20b3c0e50252 0x3b40b381e306b6 0x16045418aed081a 0x9740c582590482)) (q (w 0x200a094c0e50252 0xaf449c41678a2e 0x2c2218ac0f908ca 0x78c03381a904a6) (w 0x9040c586bb1202 0x9742ba857f0486 0x3b40728aed04b2 0xff43c0840d10aa))) (q (q (w 0x27ca129c40f0252 0x271a1a7c465057a 0x1a7c371851712c2 0x213c2c986d10ba7) (w 0x72c0c1819309ae 0x1e8406c45d7838a 0x39408780670d76 0x1ff442740d9881a)) (q (w 0x21443d084e3063e 0x67c0d481ab0d76 0x207c07680d90bae 0xa141fe8841081a) (w 0xa54480895d0546 0xa9442c878110aa 0x103c094885704a6 0x20040db811281b3))))) (q (q (q (q (w 0x6a435d824301fe 0xc7c4de410f81ca 0xc3c2fc45d79082 0xce432d85d710a2) (w 0x11c42c983550db2 0x200442781c109d2 0x1aec12183cd0f42 0x17c03880670e1a)) (q (w 0xff4206881f01ca 0xb842078857054a 0xa5448082a1116a 0x94c4ae80d9021e) (w 0x3b409488550f02 0x40c07f86ba821f 0x36408781130383 0x36607680e50252))) (q (q (w 0x162c26a850f1399 0x209c4f8870681db 0x1b32087c3af076a 0x1c44008800b002a) (w 0x94e2f489548253 0x11c607a80fb0195 0x836102820d0ab9 0x1ad22ebc5631591)) (q (w 0x17ee2aa855d03d6 0x9d230bc2cd137d 0x5040a1821f03f6 0x173a0fdc16102be) (w 0x146c48742759386 0x5c424f849d06da 0x117c230890e86db 0x15f41ee470782e2)))) (q (q (q (w 0xe0b880028f2b 0xaca1e0c1710781 0x5c42ff42b382e2 0x18160b886048bff) (w 0x18d2319c1710c65 0x5c4317463582e2 0x182e0b8860a8c5f 0x73a309c1710c25)) (q (w 0x5c43b641cf82e2 0x1fe60b8890e8edb 0x2b823fec171135d 0x5c4575480b82e2) (w 0x103c1fe884882e3 0x23760678810915f 0x2042487c405105d 0x1a0a489c0cf01b6))) (q (q (w 0x22bc487462d8c5a 0xec438a46838b22 0x13644b3490f9056 0x1fba490c48d0a66) (w 0x9d2494c5990b0a 0xebc2ae4955875e 0x259e2468acc92c3 0x21c62c2858710e1)) (q (w 0x5400580110d75 0xacc1a9497b90aa 0xe9418d8344935f 0x26f64ea82e2936f) (w 0x133216fc2df0a95 0x26fe2bf857509ea 0x7f60ff81fd028d 0x126a0ffc17d1305))))))) (q (q (q (q (q (q (w 0xdfc2aa498393b6 0x1b3c45485390b92 0x13424e1c6d71302 0x27362c781ad066e) (w 0x114622a84510cc1 0xa0a4ecc2f9135d 0x1eca4edc5770afe 0xb542cc8a2389e6)) (q (w 0x9ac3f44a2d8b0e 0x28b4523c875147f 0x29ae47d84d494d3 0xd6c25480390955) (w 0x21e201cc5110a1a 0x29be28684390b86 0x2a5a54fc04f0671 0x3643d94a9785ee))) (q (q (w 0x29a43e78aab8812 0x143c0df8aee9577 0x16c2654acd8a22 0x14442878ad1899a) (w 0x6e60dc87b295bb 0x2b86330864f0651 0x374574c4470e6d 0x16f412c887915d7)) (q (w 0xb4416a850d0a26 0x2aec41c8a690f9e 0x75c566819a95df 0x66c575825c8337) (w 0x110c3308281092a 0x140c1df845f0ada 0x1b4400284b31012 0x1b3c45485cb070e)))) (q (q (q (w 0x135c4f9859d0b26 0xcdc580419b95ba 0x113c0cd8a7703af 0x7742e289f3059e) (w 0xd941b0835b03c2 0x66e56e84d7056a 0xcdc26a81ad0f65 0x27da57cc5110a1e)) (q (w 0x1d6457c884701f2 0x21f454082c9089e 0x20e451688750336 0x1fa42c082351576) (w 0x16f443c8a690f9e 0x143416a851305a2 0x2bbc2ba8add09ae 0x2b341f98a6a8337))) (q (q (w 0x143c070825d0226 0x15d4014851103ba 0x90c0cd864905a2 0xa653487cf15de) (w 0x13541a6c34d0671 0x97456688fb099a 0x66c324802901c2 0x1f3c57785750486)) (q (w 0xd840ee850f14d2 0x29ba014c2d10a22 0x16f20cdc2d505a2 0x25ea1f9c50d0a26) (w 0xff420088390336 0x66e1b2836106b6 0x136c516c8f50f65 0x20e2534c1e103ba))))) (q (q (q (q (w 0x1cdc0728a6b888e 0x29be2ba889b04b2 0x136c53484ab10c1 0x143426b859910ea) (w 0x2ba441c44db8a22 0x1d62534c0e501ba 0x2aee164844f1572 0x1674364848d1459)) (q (w 0x2a02516c1e103ba 0x2274516887d1576 0x9741df85930d9e 0x29a43f48259046a) (w 0xa44358a6f09b6 0xfcc43c819b108e 0x20e226dc2d105aa 0x136e43a84db1556))) (q (q (w 0x21f454082c908f5 0x267a516c36506c2 0xc7c516845715a6 0x105441c882712f6) (w 0x29bc26d840f082e 0xad41b2836106b6 0xb5416883f310f2 0xa4435819b108e)) (q (w 0xb4651f87ce8337 0x28b226dc26b10e9 0xefc252887d0b0a 0x20e4413897b108e) (w 0x103c20b8415080a 0xad41b2836106b6 0x21ac16a8a47145b 0xa60cd87cf0052)))) (q (q (q (w 0x1cda0cdc59d1149 0xd844bd88a58876 0x28fe41c836506b6 0x1fe201cc3fb0071) (w 0x16142ef4a6f8a3e 0x274c1f94a818bda 0x1b12555c1dd10f2 0x2a0452346c5876a)) (q (w 0x2aee289850f0052 0x89c2f786c512f5 0xd941b082330252 0x2a0443a84df06b6) (w 0x145c289850f0052 0x36451f46c58f66 0x27dc36e88de947f 0x11fc235875901f2))) (q (q (w 0x226c42387e9147e 0x178c2ba858d089e 0x137c3d986c50bbe 0x143c0148a8110ea) (w 0x1b1655d87cf0a26 0x21e44e985eb07e5 0x1f3c36283f383ba 0x39418946c59576)) (q (w 0x12ac25784f9006e 0x14341ad819304b6 0x9ac3e746dd8a22 0x15d43f486dd11bf) (w 0x2a0443a88610bbe 0x237a36ec5130a1e 0x25ec21c883901b2 0x21d41b2835b06c2)))))) (q (q (q (q (q (w 0x17bc289850f1502 0xa43d987e90dba 0xfcc16846c58d8a 0x144c54088750d8a) (w 0x2382362c0290a1e 0x17d44bd83b50c1a 0x16f44e982d08c1b 0x21e428681dd0a26)) (q (w 0x4a411384df0c1a 0xd6c1b283610466 0x1ecc362887d0a66 0x14342dd460d90f2) (w 0x21d42f985bb8a26 0x209a306c8790c1a 0x10743fc46dd882e 0x82c24e81ed04de))) (q (q (w 0x145c29089c71566 0x2024281848d1376 0xd120f6c4e10b3a 0xbdc4238521863e) (w 0x143427b84a90072 0x1e0a01cc33d0a22 0x195c2e5803903da 0x1a7c371892b1152)) (q (w 0x157436086bf0d86 0xd6c27083b3138a 0x1674299836506c2 0x7b621c88388073) (w 0x209c208840b12f6 0xd941b0835b0072 0xed424488548073 0x2704470844f0746)))) (q (q (q (w 0x1b3c36b88a91302 0x21d42ce85330b26 0xe443a84df0072 0x8cc09486c510fa) (w 0x1ecc1ad836506c2 0x4a2205c60d044e 0xd6c1b283610072 0xecc20988268073)) (q (w 0x164c36b898111c2 0x4a401c88750bf2 0x14cc1ad836506c2 0x21d201cc87d0b62) (w 0xe426f84e10dba 0x1b143d98233044e 0x21aa01cc40b0c1a 0x2152094c0391446))) (q (q (w 0x2b74251833907fe 0xd8428781290996 0xe443585870a22 0x128c20888548253) (w 0x1444287812909e2 0x96a094c03910d6 0x1e3c087440b8aea 0x128c4bd410f83c2)) (q (w 0x23d41684489882a 0x143425581e103ba 0x135c3d988610a22 0x20e2278c8cf0b26) (w 0x288c244460d881e 0xd6c28784f110ea 0x21ac288836506c2 0x122452344f18072))))) (q (q (q (q (w 0xd6c1b083650a22 0x1b0e01c886b0a1e 0xf92362c0db0225 0x162c4d946dd81ea) (w 0x1ecc27984da91bf 0x1fa401c886b0d86 0x179c2f7847a8d87 0xc5443e858b0bbe)) (q (w 0xd8428785130292 0x20e24d9c3df06ca 0xce44ba89bb881a 0x2a6c56e844f0632) (w 0x143c289858b0bce 0x27161ef851106c2 0xefc22789ad07cd 0x1034468883912ea))) (q (q (w 0xc6419c88fb0466 0x77426684cb15ba 0x14444d9875907be 0x22a43f4850f06c2) (w 0x21ac27886cf113a 0x19224d6c0290072 0x59251fc0d101c2 0xce2523c05900aa)) (q (w 0x2a061b08a470826 0x2aee02b805302c9 0x95c0b180d104ed 0x8cc0da88d10816) (w 0xd840ee8abb11f6 0x1b0c3e7802906ca 0x267c4dd41b58aea 0x291c540833912f6)))) (q (q (q (w 0xf7c0da83bb0632 0xd841b289b30eb2 0x22a43f4850f06b6 0x1b3c44e89c510fa) (w 0xa401c886b09e2 0x211c2098479135a 0x133456d858b0b1e 0x14441b283610a1e)) (q (w 0x211a0dac03910d6 0x6d4264832d135a 0x2b0a13bc03910d6 0x41447d82330136) (w 0x7740da82770672 0x4aa0dac02906c2 0x28408980dd01a2 0x7740b081650136))) (q (q (w 0xa41b2836103c2 0x6d41a6810507da 0x1b0c3e7409b86c2 0x22a44d9409b8136) (w 0x13c436787e9113a 0xe44358029108e 0x100404dc09b0eb2 0x40406881128143)) (q (w 0x2184257819905e2 0xd1402f82f705fa 0x28442a810f0692 0xc64288850d0f1e) (w 0x1b6432d86c30f9e 0x4a443a84eb09e2 0x21ac04d832d104e 0xff441c40a18072)))))))) (q (q (q (q (q (q (q (w 0x1d6204dc09b0142 0x25d4458844f148e 0x13c436787e9113a 0xcdc42383190052) (w 0xa601c886b0136 0x13c3618b0f0f9d 0xa441c809b00b2 0x13540dc84ca8053)) (q (w 0x21ac288850f0137 0x2152050c0290072 0x274c39b84410812 0x2842ba82591136) (w 0x77436187cf01ca 0x43e22389d28143 0x111c094c5c110f1 0x15d444d8737021e))) (q (q (w 0x4ae28681dd0a26 0x4a628685130251 0x26a0dac2fd10c1 0x143c36187cf0256) (w 0xa401c886b0a22 0x1982014c0a11072 0x17fc0658433088a 0x218447a84aa8073)) (q (w 0x144428681e103ba 0x28608281128137 0x143c289858d1009 0x6e62c289228197) (w 0x9de0a2802f0285 0x2772196c5bb10f1 0xcb21a6c32701f6 0x3fc57a43ed8872)))) (q (q (q (w 0x15d412b440b819e 0xcee02d833a8993 0x1fe2278c09b0f65 0x16742db450d8a6e) (w 0x21ac51682e08b77 0xd941b0835b0912 0xd6e28780290a22 0x21521b2c69d0935)) (q (w 0x17cc43c85f70872 0x288c1adc60d06b6 0x103c1f688388913 0x1aa414282e287db) (w 0x159c3bb460d8052 0x1bc44a786ad110a 0xd92354c45714ea 0x1fa418f82fd0962))) (q (q (w 0x101c22788471072 0xd842898a910196 0x123427d882709ae 0xfb442a848910d6) (w 0x13dc430832d0a2e 0x97c0cd40cb86b6 0x1fa4357860d0de6 0x135c1fd88470ef6)) (q (w 0x13ec41384f710c2 0x1224435853306b6 0x97e19680cb10fa 0x29941d5826f0ff1) (w 0x15544e3841d0416 0x2acc4e0819b0aae 0x22a436086e9142a 0x1a7434f86a31256))))) (q (q (q (q (w 0x97c41c82fd0936 0x32c43e85330b3a 0x209c246832d0a2e 0x140c27b84fb10c2) (w 0x21ac1ad84d71012 0xd6a065c7b30912 0xd12065c0cb0b2e 0xcb624d825f9322)) (q (w 0xd6e28d85190ff1 0x157a1b2c9531381 0x1ab43bb43ed8756 0x27041b286f10ace) (w 0xf6a1b2c31f0a66 0x182c359448985fa 0x167c14485b68963 0x1ab62ce89c08c1b))) (q (q (w 0x1ace2ae81eb0aa9 0x1b0e151810f0e6d 0xdfe1bf83810689 0x1e3e43c85f51555) (w 0x147c40587071591 0x16dc39b84350a3a 0xaec16c82850546 0x202428182b5056e)) (q (w 0x1352402c59d0052 0x102419c88390256 0x77428788fb0826 0x132430c51106c2) (w 0x2bac0958113009e 0x144428784091072 0x13540dd84ca809b 0x13409588610672)))) (q (q (q (w 0xf7c28883610a1e 0x102441c84130226 0xbfc159404d94d2 0x1a1c1a380fb01ea) (w 0xd4c026886b063e 0x209c41c83bf0886 0x44c209840900be 0x29a43f488090a06)) (q (w 0x13e2fa8af2809b 0x20e2095c6290349 0x644204825d0d86 0x13407f81030c92) (w 0x22242e5838708be 0x1fa44f188050eb2 0x1b8c44e88a90cb6 0x164c36886cf0db2))) (q (q (w 0x32c43a81dd14d2 0x211a026c78f0b3a 0xb44034804d0802 0x13642a80cb10ea) (w 0x1cdc1f9840914d5 0xa42f782e30546 0xb44026887d10aa 0x136a026c0cb10ea)) (q (w 0x13c20ddc7e90196 0x135c065887509ca 0x6ec3e7404d809a 0x2bea026c04d06c3) (w 0x158425e44db81ba 0x140e29989c109e3 0x1ecc4fb80d91071 0x21d423f87e904c2)))))) (q (q (q (q (q (w 0x13443e84570196 0x3740788afa8a23 0x274c09446c393ee 0x6ec3e7851113e6) (w 0x115c065887503ba 0x1b12094c04d10fa 0x3640f641bb80de 0x11fc3e783f30f66)) (q (w 0x17fa094c129009a 0x68c1a641ed81f6 0x1fa41358128869b 0x274a094c0cb10ea) (w 0x36441c82d90872 0x11fc01481dd0f66 0x3744524029809a 0x6d41a543f3809a))) (q (q (w 0x1c4432483b10f42 0x17c037807100ce 0xfcc08941b5809a 0x211c2018827036a) (w 0x11fc06c88390252 0xb4c2ee404d809a 0x16340c8825d07e2 0x4041678a3f0c92)) (q (w 0x196c0268105020e 0xa43d985930db2 0x7840ee850f0a26 0x4a442380cb10ea) (w 0xa6065887505a2 0x26a026c1ef0abd 0x135c065887509ca 0xa61b087b30052)))) (q (q (q (w 0xaca04dcae107cd 0xc0c53040cb81f6 0xacc21883528253 0x776138823e836b) (w 0x7862e0859b0b91 0x157a0f7c59f0b6d 0x47c0ae423f83d2 0x1184221835285a3)) (q (w 0xa8c40a430388be 0xc6c4d7436181ba 0x17d417143b185fe 0x25b416e43f3854a) (w 0x11144d7450f8b7e 0x1552288c0c50866 0xae21bec37d0706 0xe0c31842b98b46))) (q (q (w 0x15944cd85c903ba 0x9bc2e641dd94ba 0x18c40bc426f8b46 0x1b22289c31b063e) (w 0xaac39145dd82f2 0x110c21886608c93 0x1f1c46b88588d8b 0x297c3e6471190b6)) (q (w 0xbe419083b08e6f 0x17ac2fa885a85f3 0x1e3e2948a288eb3 0xf9a3d9c0f507cd) (w 0x186c1c0846301fa 0xefc0b8800306a6 0xe06080c90e4a 0x3f62e385330bb9))))) (q (q (q (q (w 0xb7205fc0bf0a21 0x2242288c029139e 0xa40f145dd8052 0x186e01488b483c7) (w 0x25e238dc0290e35 0xa430447cf8052 0xa7e014829e8c13 0x256214dc0290535)) (q (w 0xa44ae47e98052 0x202601489d4900b 0x287213fc02904fd 0xa436a48158052) (w 0xa76014829c8dab 0x2452005c0290015 0xa44f848278052 0x4601480109073))) (q (q (w 0x273a00ac0290029 0xa43a448478052 0x215601489e88e93 0x2402430c0291569) (w 0xa453c486b8052 0x7ee01481fa90eb 0x26f243cc0291619 0xa40ff487d8052)) (q (w 0x7fe11d86c88053 0x19aa11dc2090a7d 0x85c402489181fe 0x22962f7851105c2) (w 0x178a0ffc59f03fd 0x89c16c459f914a 0x22d600586ca914b 0x23d63e383610e5d)))) (q (q (q (w 0xf6a24bc5b3092d 0x7f429648fb817e 0x24060a385c106f2 0x2b248ac2b10b4a) (w 0x17bc2cf40ad822e 0x9ac3f64117908e 0x104c415459f8fa6 0x9ac3ea484790b2)) (q (w 0xb8c15085dc9247 0x177416e495385c2 0x254c115822f100a 0x256613586ca92a7) (w 0x25764278b130e5d 0x22d600a80111169 0xb74171822f0bb9 0x5fc0bd825a92db))) (q (q (w 0x15d44508b1684b7 0x58c14180f10206 0x21ac4bb811f02c2 0xb641158233045e) (w 0x9ac34c49778592 0x4c004800f12f3 0x26b613587ee9323 0x3c34c49b38faa)) (q (w 0x119a4ddc0130012 0x10862b0842114b2 0x186c4dec86b05b1 0x1c6c120886a938b) (w 0xa94541825d04b2 0x25b414c886a8e37 0x17ac3b3874511de 0x177443582e0939f))))))) (q (q (q (q (q (q (w 0x25b4154829913ab 0x278e3b389dd8bd6 0x5c3a582ab1589 0x27740098009001e) (w 0x64434449e98bd6 0x2bec12e82430206 0x63c0e649f184b2 0x8ac4134a1d90f2)) (q (w 0x28a615283f31447 0x40c04b860702c9 0x1160228ae48c0f 0xf9a516c4ef1641) (w 0xac45764a3f8642 0x2966246849e948f 0x170403d807d0a59 0xb340fa4a5f828e))) (q (q (w 0x2434c41f58b16 0x1fc34c4a618026 0x50c08f811d03c6 0x28fa03fca61028e) (w 0xa8c0734a3f81f6 0x2bec07f81030cd6 0xf7c3ae87b70e76 0xf4c46b80bd0b22)) (q (w 0x10ec21c845908fe 0x854468802694c3 0x1e4166861702c6 0x39c01d829b027a) (w 0x19ac004806f0322 0x37457d80ff0206 0x235c3ae87b70e76 0xf4c53083db05ee)))) (q (q (q (w 0x113c2c883bf07be 0x10ec21c845908fe 0x9e2c986d111d2 0x245209ec5ef12a5) (w 0xa8c4bb4215948e 0x24563d587810ea6 0x197415185ef0e91 0xefc48a897781ba)) (q (w 0x17bc38e8952922b 0x245438f872f148f 0x245657d87aa8e3f 0x1c7e013844f0e3d) (w 0x235c3358013022d 0x3c4089806f00ce 0x2b3c1df89ff07ce 0x17bc0078952822f))) (q (q (w 0x34407088d70cd6 0xe043888acf022e 0x1c7c223844508ce 0x1c94013841d089e) (w 0xcf456c809a822f 0x1b3c20c869f113a 0x60c2c9803d0da2 0x2cc12e85170d76)) (q (w 0xf7c32e82a312ba 0x37410a88590b22 0x216400384430e5e 0x1cbc06e8215122a) (w 0x16441df83df07a6 0x118c0a48725083a 0x26e3f080f90f56 0x9c04d84470e21))))) (q (q (q (q (w 0x145c2504027822e 0x45e0c98a2c8137 0x1a45238977004d 0x4f210ac027088e) (w 0x2b3c1c0c8d70f2e 0x50a013c027042a 0xa9c4ea42158166 0x17bc231c96d052e)) (q (w 0x1c843b3879d08cf 0x9c21c87c7088e 0x1c7e04880a28e23 0x1e7438889e30fa5) (w 0xc8405f4027804e 0x23a432d83db068a 0x1c461df86d10db2 0x1eae06780db0d75))) (q (q (w 0x9c4aec26b0fc1 0xa7c03f49d58872 0x27a43cf407f8ed6 0x47c0f149ff8fda) (w 0x9ac4ea89fe948f 0x1f8401384590876 0x1c8a4eac02704d6 0x27fe3b5879f08ce)) (q (w 0x27743f649d593aa 0x1e7e3cf8a618ed6 0x9c13589d5088e 0x7c24eac7ef004f) (w 0x60c2c986d10a2e 0x2bb412e88670f46 0x248c06e82a30826 0x1cf421c885b0f72)))) (q (q (q (w 0x7c601389d5088e 0x297a4b2c96507b5 0x96412e857b0326 0x3744f84a5f8562) (w 0x1cf413587d50562 0xf4c23f87990876 0x220c3dc859107be 0x27c64ea802703e2)) (q (w 0x216c3cd87591451 0x7c444187b90eb3 0x275449189f1004e 0x2f457d4027804e) (w 0x248e21c879e83e3 0x1cec26d826b0fa5 0x27dc07880f913d2 0x11fc2c883df07a6))) (q (q (w 0x248c034843b0872 0x221c3304923804e 0xc1426985ff0f96 0x172443c3bf092a) (w 0x5a4eac1a9012a 0x27a600580150022 0x27da4f8c02713ed 0x111c38e4a6581e2)) (q (w 0xe064bb813d0702 0x216422386c30e5d 0xf7c1e988d70702 0x4740fd43818b22) (w 0x248c1c080688d87 0x111c3904381804e 0x1f1c4f184670fa6 0x248c03483810ece)))))) (q (q (q (q (q (w 0x19c08e86ca8703 0x1d9c08981fb00de 0x21bc27784ac92ef 0x20ac0c9831f141a) (w 0x17fa4f1c2f7144a 0xbe447d4a69860a 0x23ee21983bf0636 0x2572056c2390159)) (q (w 0x27fa491c3811246 0xe041358923088e 0x248c135879e9247 0x15dc07643818702) (w 0x1e7e0f1802903ea 0x136c491c43b0e79 0xf4c42d89f101e2 0x1f543dc859107be))) (q (q (w 0x1e843d149f18702 0x19c1d9834b0d12 0x44c38b805f00de 0x1cf238bc33d15ea) (w 0x196c38b80dd088e 0x3c44788a090db2 0x11fc3ac888313ee 0x1ee401387d513e2)) (q (w 0xe044d640278702 0x15ec4814027804e 0x96452f818b010a 0xe06073825d028e) (w 0x1c5e0b1805102c1 0x62c3acc11f1389 0x1e8e1518b1504ba 0x1c5e3ac861b0e2d)))) (q (q (q (w 0x8bc478c7590285 0x17d4514490385b2 0x5ec55687ec938b 0xa943f649f184ba) (w 0x1fb24f8c7e113e2 0x27fe3f0876b138a 0x5e2514c5ff0d89 0x9c424b86c9096e)) (q (w 0x22a42e4826f03de 0x12dc57041ef8b3a 0x774137c2f90d92 0x83c02382bf01e6) (w 0xe0c17386310c8e 0x22741f188a90b92 0x99413741dd877e 0x18c40f781dd01ea))) (q (q (w 0x172417380470706 0x227445483db07c6 0x110c21888e90dc6 0x164c4fb86d10d9e) (w 0x9c1df859d13e6 0x111c3d1872283bb 0x1d4a0f7c76b0e8e 0x1b320e0c9150382)) (q (w 0x40c332866702ce 0x8cc0de811301fe 0x62c5768879044e 0x59e209825d0322) (w 0x59c3aa8abf0e99 0x60c0c881c10826 0xf7c1e9825d15da 0x164c368869f0b22))))) (q (w 0x66c0bc81fe82cf 0x145c28f880b0e0e 0xa1440285b70406 0x22a437183bf02ce) (w 0x1b4422186310d9e 0x118422f859d0b26 0x115c23281ef0e4a 0x167804e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,465523892145839736004465362548655567052806),(3,117658348609669),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(18,126033025614159698469126149),(19,4649124500410815144021),(20,1040433780048076967),(28,2150145891370244266486866758385668),(34,886453928013460644046087569431),(38,13577272056596035665965),(39,139104060448925),(52,168),(58,10066501641),(63,76470978273721608572026934),(77,13134644787616005259300),(80,118208171507848),(86,1072080858955935917306779172883),(91,12081062043),(95,32039670517597260518432774),(101,123615875086332472095555588),(106,103366241001619),(108,123159597981865),(115,846776247090651269),(118,631419243840446821342454792354),(126,1022660578643478133876143570994),(135,851279847052976157),(139,1040457421158785193),(146,75564874335441879278280851),(148,13134550210374361849933),(149,1842001937495810054),(153,708130114515669463339425308694),(158,1148541612185690274),(167,267426484283635822124312592404),(179,246392516878287227721893842407314359509077),(184,15089819494550180372486),(185,138003005079700),(186,5152356035464600899817050412916891),(187,1616862093402497118),(188,222108194734179),(196,1315106069726666756),(205,1720444885033345086),(206,1026919682631049348),(210,1324087980348203014),(211,1324114368627269638),(216,1121523314164293729),(217,126455515504774),(218,2535563669437339004807910449528836),(220,140204713124072),(221,92919269867653),(224,614085967227608343625159409694),(231,1806001728584532012),(235,74357461301979076927676551),(238,2535600813986337430961136148578324),(240,115461750888651257893732446),(241,102266259734690),(246,119989097627488584571437060),(248,74961665921338910543364117),(250,9408965504507206557855),(253,67101360449850463841599636),(254,130303739011220),(259,1720444882952527919),(262,1657381842846081063),(266,846763051743084691),(285,13503584176538181550129),(287,13577290084189959856173),(291,1044961022799618212),(294,109962438058089),(297,9408979025203304448222),(301,12148039828),(303,13171443686975231017028),(314,38387453524886736060530736),(315,103364630364293),(316,4464548962835221446687),(319,105015844151461),(320,218259904036963),(333,851279847053607069),(334,1139514621721690274),(335,1139514621251829917),(342,9408961004756541432034),(343,1153060604975915181),(345,1842008532686258180),(348,1720444882952609823),(357,9408947493956987871391),(360,7010605008561659625614),(367,9445809452507895152828),(370,80273342496835),(374,16913375373),(375,887298196832829572),(376,896305396087570564),(377,950348591616016516),(378,124804368744580),(380,2150158273491421285300415744196626),(385,1010197460063806521014512951362),(387,11953868503918762827780),(388,11953940565911115702276),(391,9408884439712303276198),(393,954875284611965060),(394,14094852773211485429791),(395,1026937276964839556),(404,12027736546106405347334),(405,12027736550504854511622),(406,267426484283635819374929559620),(412,963883583378350214),(413,1035941177416278183),(422,108211478896886720403791879),(423,38388007003775639040221215),(425,15053020595190753755202),(427,923326993851793540),(429,269902968825080357342314709038),(430,932334193106534532),(432,125356473647261),(433,986377388634980484),(434,38387896246749453831823433),(435,119860593524899),(438,484579704875981214396874133141171615416356),(446,1657384043480211527),(447,12101532538946816909380),(448,9334899277544123768980),(450,1860056470931497033),(452,140754468946101),(453,129661352860747545828704270),(454,1008921229187940551),(456,139654017458350),(472,144294679154210597108698960016868626284550),(476,123159329702032),(477,1071984270166769830),(480,262468981064678267941168398340),(481,12101532540045925842952),(488,981902380739747986),(502,13577290084189758627888),(505,139103321890992),(506,116556621946934),(517,761195758737318033),(528,3992004913288940323454209287984094064637657118),(529,1157563659545469103),(532,1139531116677685405),(552,119687567288493311217205314),(561,1153061703682113693),(563,1148541611380326557),(568,215421516141055859897210675204),(580,12544240880419607224340),(583,140204712960173),(585,74961998025776035028852871),(593,9187550532977523703905),(594,38387195238940658578825278),(600,1643872141999194156),(607,99515802632276),(609,9482775003198496850098),(610,31133566489239492302766102),(611,1711436586065240109),(612,135802303979684),(615,140204713124028),(617,8523422693281852891271),(621,614085967227608361769584795798),(632,13208422760010325221414),(641,115465624213968196417077286),(646,2251609940426824538008949281472556),(647,14094465532919542702174),(648,77380661308227141451923604),(649,2150183035919168982243682177048642),(656,99135754595085519656919108),(657,114861087508177387602190381),(658,13429788191944442740780),(662,130307430383788),(663,138554371571884),(671,13503584176538181550126),(676,139654017630382),(677,131407076245678),(678,139654017433774),(692,2109625640725028670359478737354774),(693,1540282755446104086),(694,1878068121400131634),(696,15053020599039514230850),(719,138550545711225),(727,13208413752811003355174),(733,1711437685778645052),(745,15385147564608570490916),(746,38388007008281438160666684),(747,1720444882952806479),(750,140200551743650),(752,77380661420849021262217422),(753,1153061708313116862),(754,1035914782559625239),(765,61147003097275227364555517762478899266),(766,1134992876326625365),(767,1787965337157812228),(768,8412616116498780954676),(769,126033542186047456325828627),(770,1823994134176776196),(771,67103426701360601070977159),(772,76171514145718916993065096),(773,1751958533056086060),(774,1711436585125765173),(775,3547445),(776,15237582613719651172374),(777,1769972931565568044),(778,14352044320389790793794),(779,9408839390520346402970),(780,3252501),(781,105014904504479),(783,3350811),(784,3547423),(785,3350817),(786,3350821),(787,3252519),(788,3350823),(789,14499618272979467206722),(790,12876304794493026664514),(791,1783483730447679532),(792,14942340130748496445506),(793,1819512527466643500),(794,1842030525603495980),(797,3350833),(798,12654961887705280823366),(800,12101532540045925859396),(801,3449189),(802,1144030862041391201),(804,139100904931356),(805,3252549),(807,3252551),(808,1148555360644874430),(811,3449161),(812,3481929),(813,3514697),(814,12147990682),(815,80273342496875),(816,14610298737421724516418),(817,92368775725188),(818,1026900988382969956),(819,900800198816596040),(820,954843394345042004),(821,1134987379439861884),(823,2793801),(824,3449173),(826,309516445619280203025519771668),(827,139654017376430),(829,1837528577726857282),(831,267426484283635822124312633364),(833,16710811732),(835,12618036865013211799574),(836,1143994578694602878),(841,3514721),(842,963850593599782998),(844,80273342496822),(845,1035908187637710950),(847,3416421),(848,7221171720671603667255883295662148),(849,3481957),(852,314474552969101674194794111049),(854,1720444885033345118),(855,3481959),(856,1612358492500041798),(857,1657385142991847469),(858,307042076661112988414421516332),(861,1008886589873487968),(865,67101360449850463573147795),(866,14610384314611207356482),(867,103366241058973),(868,1860053722890649650),(869,810728206269186100),(873,27918278760),(874,139100905914530),(878,12617996332616565317651),(879,1117012568181407864),(881,3416445),(882,1116978477884440673),(885,38386973832971928157290518),(886,574473093641759578005508784260),(893,103366241058949),(894,8458606640825314068308624958464037),(895,130307430326444),(898,4990047236500344315685013342699654),(899,2576128491667288936085707345477676),(904,513163423697305379077319760892572922822685),(907,549702203302671888390647160967),(909,1148557005348479124),(911,6494042131301458346120),(914,67),(915,8486403092793753395252),(923,69277554925620),(927,563016480653590596),(929,27649843304),(932,1153024870847832212),(933,711649014467035166),(940,56825859963046335436005531),(944,92918800089223),(946,1067478468630126740),(948,9445872501801958482068),(950,983027757818548728225922727940),(952,1035926878865449012),(953,56494339996462971996124668918069895174),(955,108202919607636519910301769),(957,108202919607636520111628361),(959,7646995827767507993720030910554182),(961,1026940575633997924),(963,140204713017501),(965,13134550210373355151433),(967,1139536612424048813),(968,15906668685),(970,124808865546388),(972,1144031963700273247),(975,5172586444332014540822760685584543),(976,125906229469331),(977,6678482552090996744340),(981,1008892638194090080),(982,13135149190774271000644),(985,12617964804669589348371),(991,125906632220841),(999,1153018272503029917),(1003,10067443733),(1004,1026919679208005684),(1012,9298203974172413624516),(1016,881490688558824550380616826948),(1017,125352446599222),(1018,38387453493361538668937248),(1019,125357748330601),(1020,262470492037476332793191841836),(1021,8412670170691841892436),(1022,562167573797991605099480959979389916266540),(1023,1135032458745421929),(1024,117110136520868),(1025,544994933439070225),(1026,103915996954786),(1027,140754602557615),(1028,103915527094429),(1029,2576128490155799620174094440783916),(1030,103366241173637),(1032,1116972980930379896),(1034,1153018273174143135),(1035,981901280825409620),(1036,13134824931601100324932),(1043,9445872479810987868322),(1052,102266460979345),(1059,138546787385416),(1066,1153010575720292497),(1072,9445881505700933525661),(1077,102266461036706),(1080,136905774579814),(1082,9335115446478148223133),(1084,846773498512949407),(1086,1153018273308360861),(1090,12618036868861838114889),(1091,140700734334076880956635201408972620603463997080108155354619199494),(1092,1720444885033271358),(1093,14093884498192558907423),(1094,1540282755446382614),(1095,779213455781740692),(1096,9297875168512487489660),(1097,1720444882952806462),(1098,69823140833611887920095368),(1099,33249445004552116728627268),(1100,108313439240333),(1101,12148162717),(1102,3383639),(1103,12654934849062871531528),(1104,131401304367238),(1105,1585320401456832529),(1106,12752224305),(1107,314463067140644518311135330335),(1108,3383679),(1109,12617900199),(1110,83021986971678),(1111,14295171158),(1112,12617964806318856790047),(1113,141303955292256),(1114,981897982156111924),(1115,13208364209916567396422),(1116,810713909262090292),(1117,136903425425480),(1118,16710795336),(1119,8053751880),(1120,16710893640),(1121,136354542321736),(1122,8053850184),(1123,110512998875188),(1124,98961684234292),(1125,3137913),(1126,17114833084),(1127,25233924197),(1128,113260906021007),(1129,1148505326489878670),(1130,4464580493531580801056),(1131,17114833077),(1132,29319919505397767626555414),(1133,3137889),(1134,9150292207624044707960),(1135,1148557009174192318),(1136,13577348634285194215472),(1137,141295700902008),(1138,2941271),(1139,881516070503235676836121051156),(1140,3416405),(1141,1720444885033402462),(1142,115465033918161135642271766),(1143,140754602557599),(1144,56825859963046335436005524),(1145,1153061709319864508),(1146,8412724196293506138140),(1147,5637734454),(1148,38387195193901912921784342),(1149,56494339971704170878344143793928945670),(1150,81919253839900),(1151,135802303979668),(1152,9335178526560819060884),(1153,57430913168664008729010324),(1154,85768350007324),(1155,1121526065091354820),(1156,900801844728102964),(1157,1724939137671037008),(1158,1116974629257904180),(1159,9298059812248247607377),(1160,12617949331),(1161,1116979029250982008),(1162,74961665921338909268279392),(1163,1720444883556876350),(1164,4686035992510107934751),(1165,8053768264),(1166,2924885),(1167,257522057164249056065618214932),(1168,4685936921015491215398),(1169,1144000075715584085),(1170,127554691555464),(1171,3449209),(1172,1153058409374793782),(1173,3383655),(1174,1720444882952871998),(1175,1139532766213980314),(1176,38387859348752758043295792),(1177,8560329678483520290951),(1178,1040442026653720711),(1179,1044934630963486856),(1180,115465033918152339079282710),(1181,1044931332160143496),(1182,140754468339869),(1183,37783433323421443348201508),(1184,954862085438447668),(1185,1157562007659987028),(1186,53198529038822694076924040),(1187,13134568226422340083780),(1188,9371954918370892693659),(1189,628941247698974383220349649038),(1190,12101951378660031799366),(1191,3449175),(1192,1724930340168548374),(1193,1153061704487477410),(1194,314470019275885660304069607472),(1195,140754468921532),(1196,6641485465757173096503),(1197,9298226493818341236872),(1198,123153423269941),(1199,11990861078954968186946),(1200,13577299091390355546160),(1201,12618144956902162448454),(1202,257517220870652264244409040916),(1203,257522661737839327822798422036),(1204,626467786025566783427505848452),(1205,3514711),(1206,1153061704957239458),(1207,9335160511064878760114),(1208,140754200363239),(1209,7748766872050519959116362566647870),(1210,1540282755446382662),(1211,549699785340307155944383610932),(1212,657599221734514741),(1213,1008926177124515936),(1214,1026930671908069430),(1215,3547447),(1216,3481969),(1217,267426484283635815526437519368),(1218,846779544954445964),(1219,940942028867007175288410374204),(1220,13208364209916567248966),(1221,3023201),(1222,12101519022650443767878),(1223,1148538315596882077),(1224,10939736117),(1225,139104933036264),(1226,846763051541733509),(1227,124825649627337670324174870),(1228,9335097462319832473764),(1229,1720444882952634419),(1230,9445881522749001547966),(1231,12618144956902162473030),(1232,85768417222710),(1233,8560320698775009263749),(1234,954848891298914388),(1235,846764151657365651),(1236,7674638263315883761806),(1237,846771848238760069),(1238,139646433435701),(1239,262470492037476332790507159556),(1240,554659404659050865896937603208),(1241,139650057355385),(1242,29319919505393919335858198),(1243,99135754568063921825587268),(1244,67707446857794294348103816),(1245,1335350),(1246,855787295777038498),(1247,8781690621112601616550),(1248,1720444884832018526),(1249,13909417055807135875151),(1250,1139534412930949282),(1251,1711436586065633340),(1252,1121523316177813670),(1253,846771848238760081),(1254,8560329705974398263431),(1255,9408978987264984383518),(1256,9372062948129113825311),(1257,103915996954748),(1258,59848285192545700758487175),(1259,103366240018453),(1260,17614096571487847391846150224063021060),(1261,1022421581635739802),(1262,140204712468642),(1263,13577375654783514107952),(1264,9445881522749001416894),(1265,41874738797330957128535829451484225605),(1266,9372081014208897974367),(1267,140750240473255),(1268,981897982155915292),(1269,8781505959233355767953),(1270,841876607301413200737071677508),(1271,3088727),(1272,815232904736800822),(1273,4686036011203080994878),(1274,4464580491881843671062),(1275,4464580491881843695638),(1276,1116978477884440661),(1277,1035944471051493460),(1278,1153060604975792276),(1279,815244449608892470),(1280,38387859353252509715259414),(1281,124807187701924),(1282,77077581330140232613699719),(1283,1067469673342738564),(1284,25233924169),(1285,12101532526851450347528),(1286,124806717800596),(1287,8781690634858913120422),(1288,77380661420849018577494191),(1289,17181409343),(1290,13208364209916567396390),(1291,954849442665644116),(1292,1720444883154198590),(1293,115461750672444939534442590),(1294,574473396168357883242259669128),(1295,69823362217059870284521639),(1296,1134993975838171159),(1297,9445872479810987827362),(1298,9298185943824139460677),(1299,14093884498192089202719),(1300,309517049491862665984561168388),(1301,13577299091390624038989),(1302,1040457421158686884),(1303,202317321011248),(1304,1116994974048518160),(1305,140204712845471),(1306,105011816611870),(1307,14093884489946423025695),(1308,140754603188412),(1309,9150589481488032718968),(1310,8560329674634894049415),(1311,12617964804669790674951),(1312,7748791668935346780244818633932880),(1313,1657454962383061072),(1314,6494033123002691993736),(1315,6420241645857945133211),(1316,139654017433777),(1317,208924121587772),(1318,1711437685778587708),(1319,125357748953229),(1320,1720444884831576111),(1321,1603340298196131876),(1322,13134568226422474448964),(1323,13208337187768912715823),(1324,13134550211474074664996),(1325,103915996545052),(1326,210015244607582),(1328,140199074955318),(1329,1031427681311695017),(1330,5571461702996110008405),(1331,99135754568059523376398344),(1332,119989614221898740825997318),(1334,38388007003775639711367199),(1335,2535571103424878000936832075251758),(1336,968391031027835037),(1337,1720444884026376251),(1338,14093884498193632993367),(1339,981902380337037398),(1341,122408425186410819356295234),(1342,119688342092277903713206338),(1343,77078245480477032680317118),(1345,12617949347),(1346,544988887534608416),(1347,103915996864540),(1348,99516809453716),(1349,12148039837),(1350,12148039708),(1351,5132058759699407531524040141357188),(1353,6493970066010503446663),(1354,12618036868861838041110),(1355,12101960436988187902025),(1356,88859848099756237593624615),(1357,9408911461862038323398),(1358,13577290084191100600337),(1359,963883583378350217),(1360,981886983952621719),(1361,139104798285972),(1362,17114800360),(1363,103366241173661),(1364,67102983763327300746215558),(1366,1139534412930891924),(1367,206716307038281),(1368,31133418915280302805082134),(1369,1612345298024783945),(1371,17114833053),(1372,12617996332616766644255),(1374,4686017983608351088669),(1376,1121527164602982497),(1379,140754200355045),(1381,272378244514564324466885181462),(1384,9076870068535266394247),(1386,15200585535083281694728),(1387,881516070650823149021578166292),(1388,1603340847884836900),(1391,2924853),(1392,2150187984958800258232302042628102),(1393,1121523316177100897),(1395,1585320401456848913),(1398,1031427680908943508),(1400,12101681162681919782980),(1402,92918800089233),(1403,12986944728737324982289),(1405,74961665921338910543364244),(1406,1540340480276619286),(1407,628947897455209185317934907527),(1410,107598235323386772274618404),(1411,22079807592),(1412,1044931881915957383),(1413,74357129229057803783684231),(1416,15385134050509878386741),(1420,1044928033423687717),(1422,140749300949159),(1429,76170886956420410062962824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507515,get4 s2507515 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507515 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76412e810f150d 0x1c42087c16702f6 0x1cec2c987150766 0x289443c88f10466) (w 0x104c4e2882b13ca 0x5ec0c581910382 0xf7c1e9825d15da 0x118439285c50b22)) (q (w 0x43c013845708ca 0x227451f80be82cf 0x296c42385930d9e 0x43c4f88167054a) (w 0x118439283bf017a 0x1b2205fc02708ae 0x8f41f381c18a26 0xbfc17e82b301ea))) (q (q (w 0xf41ed8723120a 0x5c4748303113a 0x38436886cf0886 0x43c2c980dd01a2) (w 0x1c941df859d088e 0x2fc013845f08ae 0x278c3d982b2821f 0xd4c1ed8a3f05fe)) (q (w 0x1b3c22288e9113a 0x211c20985930da2 0x27c41528a5b10b2 0x117c39283bf02ce) (w 0x2fc013845708c2 0x6841b64167821e 0x213c136848d0b5e 0x60c0c5819303c6)))) (q (q (q (w 0x1b3c49586d10d3e 0xad40cf826883df 0x90443582d9038a 0x14cc0f78257046a) (w 0xf9c18c8ae113aa 0x11943a9846108be 0x1b6c4bf803d08ae 0x7320f7c6cf113a)) (q (w 0x64c3df84f910d6 0xf6c07a8a6883ff 0x1114474866103de 0x7fc42785930da2) (w 0x19c0818419067a 0x1d4c39786bb007a 0x16441df83df07a6 0x1194230845f0e4a))) (q (q (w 0x37405f802708ae 0x7be0b380e101a2 0xf9c07e833f0bf5 0xbf415980f5047a) (w 0x18c41a983db05fe 0x20ac474889d1302 0x1b4436786d7088a 0x19ac01e85930826)) (q (w 0x1c941df89c50e76 0x2fc013846108be 0x38406880dd021e 0xa940f740bf82ce) (w 0x9c22b80bf10b2 0x274c54140bf821e 0x43c4ff80bf03b2 0x2fe013845700d2))))) (q (q (q (q (w 0x43e03381030225 0x23c20b3c0ff0d85 0x1b2c22387211356 0x7be087876701fe) (w 0xf6c06289770e41 0x1b2c05585ff05fe 0x28fc0f7811300de 0x43c39283bf0f76)) (q (w 0x144c2b640ab91d2 0xacc11e8517018b 0xf9c3dd80190642 0x25dc0b380f10d96) (w 0xa1422385b70e42 0x110c44e86610156 0x1b4436786e30606 0x1c941df859d0b26))) (q (q (w 0x1d9c230845f089e 0x1f042328745021e 0x115c03487c70826 0x186a055c0bf004e) (w 0x7be16e82e3045e 0xa64132c86b1029 0x17d4137c1ef0552 0x8f406283e684e3)) (q (w 0xbfc17e82b301ea 0xf43dd84130f82 0xf6c06d80cf0d96 0xc0c221889d0e42) (w 0x1b44367844711d2 0x16740558593017a 0x1f1c3a282710fa6 0x119422f80bf0ece)))) (q (q (q (w 0x1a401383bf08ae 0x286c1be40ab8e4a 0xc142ff86610706 0x3d40ff8731017f) (w 0x5c03387230832 0x344070804707b6 0x258c39d871d017a 0x22a44c084db15f6)) (q (w 0x3c452d88e9113a 0x10ec36886cf0dae 0x164c4fb84370856 0xf7c1e9847f0872) (w 0x1c940138591077e 0x9740de82d8818b 0xafe1ec8a0a847b 0xa8c22389050df2))) (q (q (w 0x44c02f8071047a 0xad436c80f10cb6 0x27cc0ee859313ee 0x1a405580c5004e) (w 0xf4c5328914860b 0x8f219fc59107be 0x3c451081130c36 0x27dc12e818b02f6)) (q (w 0x9740bd833f138a 0x1c544f18a0a847b 0x44c57a83e300be 0x1b64078889d0cb6) (w 0xefc2c989f70d9e 0xa9442c88470826 0x2ac0628305047a 0x2fc427423d80d2)))))) (q (q (q (q (q (w 0xf6c1f1841903fe 0x23a444e88a91302 0x1b5c07a84450866 0x164c4fb86d10d9e) (w 0x16441df83df07a6 0xf43978725004e 0x1e0435d87e100ce 0x2fe0628859018a)) (q (w 0x20ac17c80f50fd9 0x1c9439d84330826 0xc1654189c4818b 0x22741ed80c507c5) (w 0x27dc36886cf11d2 0x2fc18283bf0b26 0x6a403381c4817f 0x1e5c335886b018b))) (q (q (w 0xa9414a89d304aa 0x34407081dd017e 0x1a411e80bd01ba 0x299457d40bf8156) (w 0x6a62c883df07a6 0x1d1411ec0f90f75 0x77219fc7d304e2 0x164c36c865b057e)) (q (w 0x1c4380833f0156 0x27dc078811300be 0x6a420987c10ece 0x6a605f80690156) (w 0x157c15fc51510e9 0x28741d18227045e 0x27543e484f906a2 0x3e407a8745110e)))) (q (q (q (w 0xbdc18c84190f76 0xf6c4b1803d00ce 0x23a444e89810d96 0x3c406d82ab019e) (w 0x1c8436886cf0dae 0x164c4fb84370856 0xf7c1e987c70876 0x1d9c3928591077e)) (q (w 0x7743e9802700d2 0x2fc05581a9017a 0x1d1411e8a00867f 0x7743e9833f04e2) (w 0x2fc3b381a9017a 0x2ae01380690156 0x69a05fc2ff13b1 0x104c3ed41a78c52))) (q (q (w 0x59a0eec7e10353 0xfc1a3423d8026 0x1b3c44e832107ce 0x70201fc6d90cb6) (w 0xba41df859d0862 0xcfe03786988383 0x1fb20d2c1a51429 0xf6c001844304e2)) (q (w 0x1b3c01f88e9113a 0x2ac1df85930da2 0x115c3f0876b08be 0x77401384650e8e) (w 0xe034802708ae 0xb9c17c82390381 0x59c19f403f85fa 0x7063b5810f0226))))) (q (q (q (q (w 0x155c26082050e0d 0x3f40bc82890b6a 0x2fc11c86c904a2 0x36c0678699007a) (w 0x3c426381890382 0xbfc17e803f07ce 0x183c2328747089e 0x24ac44e86e30db6)) (q (w 0x18c436b89810d9e 0x117c230859d0886 0x1c8c17383030c4a 0x9c2c986d1088e) (w 0xc1ec83bf0156 0xe013845703ba 0x1fb40bcc76b04e1 0x115c3a387e10006))) (q (q (w 0x155a001c02708ca 0xc03441898a76 0x3040648a288007 0x1ab419441c187b6) (w 0x10c4362803f0c9e 0x23ac1c181c10886 0x22741f180471152 0x1b3c1df872511d2)) (q (w 0x9c2c989f70da2 0xf8a01fc0030156 0x2120eec31f113e 0x13c0a3837903fa) (w 0x44c03780710c92 0xf6c05e80c70e46 0x27dc36880f111d2 0xc05583bf0b26)))) (q (q (q (w 0xf6a027c03f0fda 0x1b4407888e903e2 0xf4c027859313ee 0xc2c883bf07be) (w 0x3dc47d8648809f 0x1d1c1f1850f01e6 0x23a444e88a90bea 0x27dc36886cf02f2)) (q (w 0xc01383bf0b26 0xfc3f6804f05ce 0xf7c1e9833d0832 0x5e60d4803f8b22) (w 0x6b41bd8a490775 0x1f9457084f5126a 0x4aa0d4c3190fb6 0x245c28185710416))) (q (q (w 0x33c34c81a9064a 0xf8c0238afb01b6 0x3c444e892b1152 0x164c4fb87230d9e) (w 0x5e43f0842b0876 0xefc1ef83d3007e 0xc01385c50b22 0xe027836b05ce)) (q (w 0x9e2ae82b51149 0x2aa001c00300d1 0x28ba001c00304d6 0x27145258285114a) (w 0x172c22b82b510a6 0x1b8c45489810b92 0x164c36886cf0dae 0x1ec4283850b0f1a))))))) (q (q (q (q (q (q (w 0xfe00187cd0006 0x214a023c2fd0935 0x1cdc3c68439027a 0xfc43d87cd0f62) (w 0x8dc3f3403f8006 0x142c2c986d10ada 0xc01f8509077e 0xfe11588088007)) (q (w 0x13e279870509a1 0x2ae26886770999 0x1a1a095c0b30505 0x1f2c39388b711ca) (w 0x262c2ae4179867a 0x2194512849e8353 0x7f60b4875a83e3 0x16fa173c0bf07b5))) (q (q (w 0x23a417342f98be2 0xc0e279897085cf 0x27042e48ae30f95 0xcfe0c789988653) (w 0xde607f81031021 0x1e4c1d1c0dd0f45 0x1fac48c875b0006 0x111600189f90006)) (q (w 0x4f224bc65915e1 0xc22288810f26 0x12de21c8856888b 0x25d2222c003088a) (w 0x271442b44218842 0x3741c044db8f26 0x69c2b8450f854a 0x245c29c853b04d2)))) (q (q (q (w 0x1ce20d3c5cf1336 0x21fc26d843b0a1e 0x143e21d873889b7 0x1116001844509b5) (w 0x43c089806f1021 0xe1418d8ad48a27 0x189615886c68a3f 0x21e2323c99903c5)) (q (w 0x13d451e46c38f1e 0x298c50186468d8b 0x7240e68211053a 0x64c03984f9053b) (w 0x1b1e07f86988c8f 0x1112366c0dd1511 0x10e43f046f9882a 0x1c1e37c87ed0e0b))) (q (q (w 0x1aec06a8285127d 0x37421c8753021e 0x6440c189190b3a 0x1c441d1874c8e23) (w 0x1c1c37c89190d9a 0xab21d1c0dd04b6 0x1082156c4f30a86 0x227449586c91162)) (q (w 0x123418f849b0d3a 0x145c22182ad10a2 0x108617e83bf10b6 0x78c24682ad10a1) (w 0x8d42bf82410d92 0x96c49f828504b2 0x90421081e2846b 0x159415182590afe))))) (q (q (q (q (w 0x216c04d869d046a 0xbf406e825b077e 0x10e440f42358872 0x1b340c1818b046a) (w 0x1be422287250746 0x111c39742358e0e 0x207a210c4390747 0x2a92388c7290876)) (q (w 0x17b44a9478f89e6 0x1be411a84208f67 0x1bc033866a846b 0x77400d8470908f) (w 0x221e1df84c512ce 0xa443588470395 0x13cc44d82410486 0x60c0c5888710de))) (q (q (w 0x1e5c39284570d9a 0x216424a8a251056 0x842384887825e 0x22741ed849f0d0e) (w 0x195432988e90d3e 0xefc246831f068a 0x2834156829a8043 0x904553447184ba)) (q (w 0x97a45bc29b03c6 0x122c18781f10632 0x62c45b82ad0356 0x21bc27984710306) (w 0x221c44183af0042 0x1e5c392812f01ba 0x216424a8a251056 0x1c1c11a88590bfa)))) (q (q (q (w 0x1c120f8c4450df2 0x1bc3044235882a 0x1e840878a0d0d76 0x37442787530326) (w 0x1d5212fc9190872 0x1ecc43342ad821e 0x37412d86cd0326 0x111411a841504be)) (q (w 0x281c255423583e2 0x8d420a842084bf 0xa6c12e4235888a 0x10ec42c430f81ba) (w 0xc3c39d84150843 0x211c0e681c90422 0x219427b81930f42 0x11140f882350f2e))) (q (q (w 0x126a0f8c445082e 0xb8a11ac3450a9e 0x2a0c12b824110d6 0x2c22187c2a50be6) (w 0x15fc266804f042e 0xac445b8aa70356 0x153e279899288e3 0x1826350891d13d9)) (q (w 0xd1c1bf801b0071 0x1a9444e865b12ea 0x127c07a80fb0d3a 0x123418f8967098a) (w 0x27f201cc2fd077e 0x7c4187817b0be6 0x5ec2384347888a 0x2142238c4f30316)))))) (q (q (q (q (q (w 0x259c2a787330876 0x153e20a8711077e 0x22a42e685f31425 0x21442b0866d08ae) (w 0x259c48f83db10e2 0x1c442c383bf05fa 0x37412a84150a9e 0xc3c0c18347017a)) (q (w 0xab21a3c44503e2 0x219c33284a5057a 0x11c4267824310ba 0x6441ef82b1154e) (w 0x37420a884f1042 0x1054427843b0e62 0x17c44ab42ad877e 0x129621d884e88e3))) (q (q (w 0x37412a873108e2 0xd1c3f182ad1546 0xab60f88445061e 0xa760c989250539) (w 0x1bc03382f512d1 0x13dc0c987a1053a 0x7c422283d3055a 0x1aa20f8c445082e)) (q (w 0x1f6c3f087e50a66 0x145c196429d8fda 0x6265288188855b 0x281a182c2a50609) (w 0xde25684ab006e 0x68e19381a30ad1 0xe441aa83171129 0xcbc1dd82171492)))) (q (q (q (w 0x1ae03581ad126a 0x78a187c9570b31 0x96412e82410316 0x12f214dc29b062f) (w 0x29ba0d0c5370342 0xa9412b43478a3a 0x11c607f86ca888b 0x1f4c20a84390f8d)) (q (w 0x133e00181f10fa2 0xce40d5854d0995 0x5e229bc587009e 0x1f24300848d046a) (w 0x1c9c3e587c1077e 0x7c420a87d082f3 0x17cc18142358006 0x1a7c32c81790a9f))) (q (q (w 0x133c44686790cfa 0x1f1c22b80030fa2 0x15c20bcc1f1046a 0x19f41598659136e) (w 0xe444281dd003a 0x15841b64039877e 0xe1432989b683bb 0xe42a787ca8ad3)) (q (w 0x115c0bc80f501f6 0x1f4426787bb0e4a 0x1f2411a87c70006 0xe60f886010f82) (w 0x1f2c1d7843b0041 0xe43ea85e90606 0x1eec39287c10c02 0x1f1c00187d1099e))))) (q (q (q (q (w 0x105c0f887c9046a 0x860f880030fa2 0x10ac56085310bf5 0x26041a28727086e) (w 0xc3e8867d0cb2 0x1f042b483af092a 0x267c2a787268073 0x5e63ea80030fa2)) (q (w 0x17c63e587710eed 0x2b0448385311485 0xbdc19485610be2 0xe435789810dea) (w 0x115c0bc867d12d6 0xebc2d887250faa 0x105c3e080030fa2 0x1f4401084f70372))) (q (q (w 0x8d43e384cf0006 0xaac390402183e2 0x28fc190889e8073 0x6e618987e882f3) (w 0x25ac35786f512e5 0x118429e83e30cfa 0x287c26641f1864a 0x2bb45018036846b)) (q (w 0x133e0c984c88653 0x1bf229ec2a512d9 0x1a1c262867911d2 0x131624682fd077e) (w 0x15b41ed824b093d 0x6d2125c8e90d3e 0xf6c1be83210182 0x2274338898107ce)))) (q (q (q (w 0x61c37086e70dd2 0x110c17e893f138e 0x6d224fc3bf0a2e 0x1b041f3837d0642) (w 0x32434e869f113a 0x15840a7849b0182 0xefc17e8443093e 0x2f40a740c98a2e)) (q (w 0x127e0818890836b 0x17c623083251595 0x59a2a0c5410671 0x59e3c98513090e) (w 0x59a289c321135d 0x40c3634653817a 0xebc18f89648d43 0x6ca352c3bf05fa))) (q (q (w 0x202c2e541b38422 0x1b8422186f5098e 0x265c4b5846108be 0x14cc3438365063e) (w 0x50a108c59d077e 0x7120aac90302aa 0x3240d58863032a 0x55414282d71012)) (q (w 0x1ce406d821110da 0x1e4c3928021088e 0x1d6c1bc806f01e2 0xc2f788811232) (w 0x1b1e0018857118a 0x22a426082670b95 0x2fc1ed866d1256 0x844230845f01ea)))))))) (q (q (q (q (q (q (q (w 0xefc2998365063e 0xb5c38b44c18b3a 0xbf433a466d845e 0x2c240c184ef10c6) (w 0x21b40d6866d038a 0xf403384870982 0x194c0b380cf1022 0x20a422387390376)) (q (w 0x24643ad86c70826 0x215c3f585ef1102 0xc01083bf0f26 0xa140aa41678e4a) (w 0x32607880210192 0x213c0ca84911655 0x21443d585970192 0x1c9422382110e5e))) (q (q (w 0x1aec037878101e2 0x24643a9810301fe 0x17dc3f085ed10b6 0xc462802102ce) (w 0x1f5c24b86728193 0x3ec05f84c10382 0x844230845f01ea 0x1c941df8365063e)) (q (w 0x19bc0e040bf8b3a 0x5e61df81791416 0x12443f483550a6d 0x5e417b82fd109e) (w 0x17c38683b30a3e 0xf7c0898af5021e 0xcf448c87530e4a 0x8442d80bf10a2)))) (q (q (q (w 0x57402a8afe82f3 0xb54336875913b6 0x72c117886b05ae 0x5e43d58111035a) (w 0x1d4c3c085950b2e 0x2144223872f1232 0x1f842f6885b017e 0x840b380c90bee)) (q (w 0x512064c003118a 0x59e11782d70eb2 0x5e622184310ff1 0xc06488b310fd) (w 0x32421c887e8193 0x3e43f544318006 0x10e406444438eb6 0xd14020877288c3))) (q (q (w 0xefc51285690786 0x19f432c867911d2 0x245a24bc3af067a 0x105c41544c1857a) (w 0x22142b0863c8a3f 0x115c29bc365063e 0x168c25845698a66 0x17240f582070a4a)) (q (w 0x14c421b89610aaa 0x260437a84951582 0x115c33e896b092e 0xefc2b4886f075e) (w 0x1214030816e892f 0x23a432c868d0786 0x5c415983db0ce6 0x10ac2b883b10c46))))) (q (q (q (q (w 0x1c941df843b086e 0x3d407c831b075e 0x125c44683e3147e 0x5c622b8725077e) (w 0x118447187ed0a3e 0x10c406480210006 0x13142d9849a8193 0x19e434f848d05fa)) (q (w 0x1d6a1d8c3bf0d0e 0x1f3c218c7eb1232 0x11863c984470e72 0x21ac39c829703dd) (w 0x246423084470eb6 0x119c4fc44618f26 0x1e4c3f584611102 0x106400180c910fe))) (q (q (w 0x11861ef83d3067a 0x1184233c4391189 0x260a230c00310fe 0x166203ac14f00ea) (w 0xfc3e7414f89ee 0x1054428403f83de 0x1d2258c303092f 0xec4078851705fa)) (q (w 0x12c424683bf063e 0xec60c287f880eb 0x8400180751189 0x1d621c84610192) (w 0x13a2cac62708a1 0x60c128404f8b0e 0x216a31ec4ab0b67 0x3c405f4653882a)))) (q (q (q (w 0x105442740bf8422 0xa7405f88508423 0x1c94181833d082a 0x2fe01080c908c2) (w 0x194a14ec4f70421 0xa7614e85990b0a 0x32400188c5017e 0x1d621c807508c2)) (q (w 0x1fb205fc30310dd 0x20ac20a885902e2 0x1d42308021082e 0x20ac35280be82e3) (w 0x118c39d80c7082e 0x219420a88590f2e 0x5c44418585029e 0x8403a80c908c2))) (q (q (w 0xc9c19289ae80eb 0x3262fa8074817f 0x10620b8c00310ae 0xf4c0b8832788fe) (w 0x36c0aa417187be 0x2c620aac79306f2 0x15840cf836d09ea 0x9a429c853b10da)) (q (w 0xae448b85cd1432 0x5543ad82bd146e 0x1bd421d87390556 0x19e44b5897f0d3e) (w 0x1d4078888d0d02 0x115c0398003101e 0xdb2230c021046e 0x168c0d08633030a)))))) (q (q (q (q (q (w 0x1a7c2b686af0c62 0x19e433e84370856 0x115c1df888d0be2 0x17c6299848d046e) (w 0x17c422b82631241 0x1afc1da855c84c7 0x89c119892b0e26 0xad413382d9142a)) (q (w 0x21b429985f104c6 0x6ec067881109a6 0x1d401082490556 0x118424a8003101e) (w 0x1fac2308afb0a1e 0xf7c1e980c910ae 0x4ac43540c98006 0x72c02c82f105aa))) (q (q (w 0x21b42cd89bf0776 0x245c2e68531033e 0x8dc15e8a3704d2 0x5543ad87eb000e) (w 0x1bd421d87390556 0x2234340896b12fe 0x1cc3c983df01e2 0x17d442b845709f2)) (q (w 0x6ec46e412b8006 0x2140b3426395f6 0x5741ce847906b2 0x8cc16a866d0eb2) (w 0x6ec1558a1d045e 0x25fc37a81a682cf 0xaf4446868112d6 0xf40b3875b01f2)))) (q (q (q (w 0x203c1ef83d304c6 0x215c22b85c50f26 0x1fac23cc50f08c3 0x13e42fa88570256) (w 0x1d401080c910c6 0x238a064c0730006 0xc03a80c90b62 0x4ae27c8a048193)) (q (w 0x157a064c0c902e1 0x115c42b41719302 0x17c62d888e30bea 0x9c44ee89d10eb5) (w 0x1d442b866d8f26 0x1e4c4ee466f8006 0x1d433784571102 0xce426a466f8006))) (q (q (w 0x1ce415587688ce7 0x231233ac0bd018e 0x23a433a83db05fa 0x841df888d0cf2) (w 0x19bc24a80c900ea 0x9c422146758006 0x1e4c03a88570cea 0x2b9c3ad46758006)) (q (w 0xaac11981ef0e26 0x1a2c21d8739127a 0x1a963c9888d113a 0x19bc00180c900ea) (w 0xc3f5466f8cea 0x6ec26988dc8ceb 0x9bc3ad41bb95f6 0x1d4337867501f2))))) (q (q (q (q (w 0x19be00180c90f26 0x288a33ac285028d 0x4ca363c93d0556 0x2fc4b94133826e) (w 0x8c516886d0a66 0xbdc09982510306 0x2b41ed836b0866 0xefc3638739018e)) (q (w 0x8dc3378863101e 0x188444082bd0042 0x19e447486810c1e 0x25ac37a867d0d5e) (w 0x3243f580f9111a 0x1e4c4ee82710eb6 0xc03a88570cda 0x1d6c07c86a4817f))) (q (q (w 0x22040f7845704e3 0x143c3c984630556 0xc03a80bf0fd6 0x1d42f980bf8192) (w 0x187c08d815080eb 0x69c2b880010086 0xaf415c853904d2 0x14da000c42b146e)) (q (w 0x105c3ed40438a66 0x46e20b88228193 0x19e42cd869f0fe1 0xbf41df8687098a) (w 0x166c3f84151891a 0x94a0d3c69f0496 0x25d43bd844f0a62 0xbf40d386790d56)))) (q (q (q (w 0xc7c2c283bf091a 0x94e20a87e08497 0x69e24682fd034d 0x1f94262c3bf0ad1) (w 0xea42ca450f8606 0x1aac1a28885008a 0xbf40d386550cf2 0x841df848d02a2)) (q (w 0x1f943f1831f00ea 0x1c94287892909ee 0x32403a82530606 0x10ec363873c808b) (w 0x69e0a785850f36 0x94e433878508c5 0x3e43cd826f0ebd 0x1cc20a8c1510496))) (q (q (w 0x544129824b8876 0x8403a84c5034e 0x2b9c38741a7808a 0x10ec399893d0466) (w 0x11641f2889d0d16 0x1e2413785e50eae 0x1d418183bf034e 0x118c260882c834f)) (q (w 0x25ac37a843b0e52 0x1d3407c845907ca 0xefc20b877504de 0x3e44a88a3684a7) (w 0x94c08d43a988ae 0x11403a8303034e 0x10cc05682e68237 0x68c0f886810cf2))))))) (q (q (q (q (q (q (w 0x2b607c82bd1162 0xbe417185a910d5 0x2b43a941a38556 0x1e04397826f018e) (w 0x8403a83bf082a 0x46c460831f0e4a 0x26042ac40ad808a 0x14cc2de867d0a2a)) (q (w 0x1c342d488b10766 0x9bc0d1886b0ea6 0x8cc11382ab063e 0x10543c041a3927a) (w 0x230405681a3034f 0x12c403a80450236 0xa72056c11b00ea 0x2b425888c102a2))) (q (q (w 0x1d401080450236 0x2b63b5826e808b 0x209a022c04500d1 0x15419c411b8426) (w 0x54620b87a480ab 0x16942ef839b13c1 0x7c617e86088347 0xfcc16e82af0c35)) (q (w 0x25ac37a8a5c853b 0x1772157c457111a 0x24f447982dd03e6 0x235c3e642e78556) (w 0xb9c21d873485f3 0x17cc3c682af10f6 0x70c3d842af808a 0x31c39a893d0226)))) (q (q (q (w 0x15a443441c3817a 0x19fc42f43f389da 0x105c41281c307e6 0x142428283bf0b32) (w 0xabc07880450be6 0x7c417e81b48387 0x14141df83f310be 0x105c41241b58a12)) (q (w 0x1f341528599036a 0x6d602285f30386 0x19fc42f814f00d1 0xb9c4128735018e) (w 0x1e3428283bf082e 0xbe402285f30a12 0x6d602281b510f6 0x6d40e1c41510a5))) (q (q (w 0x99c2e841b5808a 0x1aac37783e5097a 0xe243e641f18cf2 0xefc22b81f11622) (w 0x17cc28485070a16 0x21a42c2887b0ade 0x6d40e187e70b0e 0x135c4c94045808a)) (q (w 0x1b1c39941b5808a 0x161c3c487af0876 0x13840a841c38be6 0x138412980c882a3) (w 0x6d402281c302a2 0x138446240c98be6 0x1142c880c9092e 0x1c82022c1b50b0e))))) (q (q (q (q (w 0x2540f140c98876 0x150c36a88cc82a3 0x1e4c24785dd11be 0x12b40188146836b) (w 0x7c606e89fc8387 0x772129c53b0ff1 0x173c2e6853b0a72 0x36c0e141dd8572)) (q (w 0x2fc3da41c38616 0xabe022800304cf 0x1e4c3da826f04e1 0x9c63f58457008a) (w 0x5540dd42f9808a 0x55623f83df07a6 0x55408580cf0429 0x10ec39c82ab04c6))) (q (q (w 0x134c23f83df07a6 0x92424a88290f6a 0x1143da415590da 0x188437a80008377) (w 0x1d6c340896b12fe 0x70c0788379111a 0x11fc26b812f08c2 0x8dc0dd807308ae)) (q (w 0x218c24888290fd6 0x1ce4155886d02aa 0x1c9415782f90876 0x1ed2000c8c5008a) (w 0x1e4c000888113ba 0x60c5164001808a 0xf6c09982f704a2 0x23a43638739018e)))) (q (q (q (w 0x1a0433c86210c1e 0x3e415e8237111a 0x9bc336875b0fd6 0x215c27387b510c6) (w 0x1143c983bf04e2 0x31c2fa8418818f 0xcf402283df07a6 0x4ce2738862818f)) (q (w 0x40638881036a 0x6022886d055e 0x1f442d884db0f69 0xb8a000c0450002) (w 0x31e26b89251446 0x9ac06380730fb5 0x6d613587da82ab 0xabc000815500d1))) (q (q (w 0x249443581ca82ab 0x6ec03981b48377 0x55415482990052 0x415784d700d2) (w 0x70e13587e482ab 0x237a0aac00102aa 0x139442742638a86 0xbe6039892484e3)) (q (w 0x24f406443898eea 0x104c3e343db9446 0x71a1edc7c107b6 0x64c19f886b0052) (w 0x92a1f9c4910f7e 0x7c4138824b89ca 0x135c1ed83f3138a 0x1a41c481550002)))))) (q (q (q (q (q (w 0x6ea1edc2af09ae 0xa9401487c100e6 0x1a41ed82a90532 0xf6e0aa82af09ae) (w 0x2714323824b10a1 0x208c3e581f10f5e 0x415783db0f12 0x70c3e5415582aa)) (q (w 0xabc27581548387 0x65451641558002 0x9ac3f941f18616 0x59e08181668497) (w 0x15bc1a884a70b81 0xeec268822b0722 0x1b1419781ad126a 0xc2e03984910bd6))) (q (q (w 0xf4c067821515f5 0xc2c34c421587be 0xc2e2fa821503e2 0x9ac3f0843b0e46) (w 0x92c0da84d70bea 0x14c41d4424b808a 0x6b40b383bb0e8a 0xc2c10a86cb065e)) (q (w 0x1cc2f583bf07be 0x3240f885f50f8e 0x92c3e087d90f8e 0x26cc2fa84d7008a) (w 0x139433240c98bd6 0x203412c806b01a2 0x6ea035c7f709ae 0x1ac12081678052)))) (q (q (q (w 0xfcc3fb8073126e 0x17ac00083d30192 0x135c034838902aa 0x7fc0e1406b855e) (w 0x208c272807310ba 0x1ca2064c4d70712 0x1cc38841c38876 0xa6415580290396)) (q (w 0x32403582a905ae 0x415784d700d2 0x427581550bea 0x1cc0634001855e) (w 0x11443980030f62 0x1cd2035c001104a 0x1f3421d82370616 0x217c37783f30ada))) (q (q (w 0x139422b8a5d0f62 0x17d42f5885310f6 0x142c3c683bf00d6 0xc26b88690a12) (w 0x4412804510e6 0x31e039816680d7 0x1ac15482990f62 0xc26b8869104a)) (q (w 0x13ac022800110e6 0x11400088730006 0x1ae43982668003 0x3e423286a51189) (w 0x3263c9826f0eb6 0x1e4c064896d1101 0x32602287b50fd6 0x55649588a90a05))))) (q (q (q (q (w 0x10ec2ad82bf0e71 0x59e3c9867d1302 0x59c1f280f108f1 0x8ac1178713076a) (w 0x1d6c50e82270466 0x1e4c43983bf0752 0x1cc3f585f510ae 0x135c26c87b510c6)) (q (w 0x238c2f8853300d6 0x1142d888290192 0x137c00140c98002 0x32600080c902cf) (w 0x6ea035c04500d5 0x1ed44358073163a 0x1ac26b88290f26 0x3243c986d50532))) (q (q (w 0x10ec42b406b808a 0x11439c806b0bea 0x40b380c90556 0x1ed427080be80d7) (w 0x114439806b0002 0x1142718002808b 0x98a000c00100d6 0x11636a82a90bba)) (q (w 0x199a035c52d0b81 0x32600a800b0022 0x17020f8c1930651 0x152c4ce42158b4e) (w 0x14d428641a38346 0x98e06d89948497 0x99e0a181031225 0xf42157c4250259)))) (q (q (q (w 0x19ca05cc0b9084e 0x26604c80950446 0x185a15fc0df142d 0x139c3c5430b88ee) (w 0xd4617583c08653 0xa6a1c8c4df13bd 0x13d4063425b84b6 0xa6e22e8ae6818f)) (q (w 0x144218bca83062d 0x3430343c18bde 0xb9e2f582e687a3 0xd6a1a3c505068d) (w 0x141c125435b8a0a 0x26610d80988497 0xe0210dc4e106c9 0x138402143658562))) (q (q (w 0xe0600787168087 0x1bfa1b6ca5306d9 0x16041ee84a703f2 0x97412c857b0b82) (w 0xf42075c2b101d6 0x33c11e43d186be 0xf6e2f5853c847b 0x5721f9c12102c1)) (q (w 0x13943c2413b8276 0x118626f87ca884f 0x208a238c10308e1 0x6a4242447789be) (w 0x11602288cc8353 0x3a603c80e9028d 0x24c0b2838f014d 0xb7408d82e28127))))))))) (q (q (q (q (q (q (q (q (w 0x11e610981e28237 0x123e143828d0c65 0x1db41e283290cc1 0x35c4d3449787ca) (w 0x129e275855481af 0xd9c008801505dd 0x144a186c311061a 0x12c61a5834905f6)) (q (w 0xba617482eb07c5 0x46a175c64d0611 0xaac08d44bd8bea 0xd541ac847a8983) (w 0x117c1e283e488f7 0x17fc07b876c88bf 0x13161e386dc81ef 0x172269c54f00d1))) (q (q (w 0xcd619a84d5073e 0x136e204895d10ad 0x103c26d84090f8d 0x142613587dc89b7) (w 0x136c3e1883b0002 0x136c41884150002 0xe243b144db8002 0x5744a481648713)) (q (w 0x95a049c0910126 0x754167450b8316 0x25743e342cf83a2 0x5ec0bf84448a1b) (w 0x133e15284ce888b 0xbca23bc4eb08ed 0xa9401c450f86ce 0x86c2b180428073)))) (q (q (q (w 0x86e07283dc8087 0x15e41ee840d149d 0x37c3b281470b82 0x3cc07b45118556) (w 0x18b422640f38eda 0x1136288873081ef 0x32e17484c50195 0xf9a289ca5d10f5)) (q (w 0x27743f74537878e 0x24c36a82d88a7b 0x125a2a5c23300e2 0x6ac36a44978636) (w 0x42a2acca1d0396 0xeec08981ad0166 0x1c0c3f2807109de 0x3da085c14902d6))) (q (q (w 0xca41e2831b0e6e 0xc5422683e507d2 0x42d8816901f2 0x1a7c13588d50e4a) (w 0x1b3c454889d0da2 0x6436540f78b26 0x2bd419080ff0566 0xca6392877f021e)) (q (w 0x28c02e83730719 0x22c08181ad014e 0xca407180d30d96 0x10c1c287cb06a6) (w 0x273c03882330faa 0x1c943a287cd0e02 0x10bc06c86cf067a 0xca623f816d087e))))) (q (q (q (q (w 0xe3606c85110e41 0x3dc1c683af0651 0x164c367889d098a 0x2354034847f04d6) (w 0xca6288872281ef 0xe3607b88d502d2 0x3c435080190ed9 0x7943fe43c58e4a)) (q (w 0x152c15a861b1126 0x14f41c28661078a 0x1dac53087030e8e 0x1c941ef85b10fce) (w 0x3dc1e2c8a9113a 0x11fc03485930d9e 0x235421f816d071a 0x3de07b8329085e))) (q (q (w 0x4b4028835f1361 0xb64059827b0d96 0x3a403882330226 0x2bb439087010286) (w 0x5a40b588fd0072 0x1562194c47f0292 0xe3627780710466 0x23f401c88f10e41)) (q (w 0xcfc1c6870102da 0x10c3e5849109de 0x1d143b389cf0faa 0x364000833d0652) (w 0xca6034847f04d6 0x29040a185310215 0xc7c55b82ab0fde 0x1c8c06f877f0632)))) (q (q (q (w 0x1b5c4548981075e 0xf7c0b485930d9e 0x3dc46a832900d2 0x10fc21783c48217) (w 0x1fa1c6c47f02da 0x1d1c3ac810f03a2 0x37c15581430ed6 0x164c367838d0e46)) (q (w 0x3dc46a832900d2 0x364464407f8216 0x1fc034847f0002 0x3643e040f784d6) (w 0x1fc00088f68217 0x1034085407f81ee 0x1f6a07bc47f04d6 0x3d40f6410b881a))) (q (q (w 0x3644e787d483db 0x115c034847f04d6 0x1552194c07f08b2 0xc221c6c5050a0e) (w 0xc261a48345003e 0x1fbc3a385eb0159 0x1fc22c845700d2 0x7b429b407f8652)) (q (w 0xc0417d84510bfe 0x227418f834d068a 0x1b6432d86cf1256 0x7b62a38224815b) (w 0xca62b383e10975 0x1fc27580f700d1 0x1fe03f84eb0216 0x1ca207bc4eb0fb5)))))) (q (q (q (q (q (w 0x138c3e0434d89d6 0xf2c4c743c58f96 0x1fc06c850c87c3 0x1d9a03fc40900d2) (w 0x8cc16c444d888a 0x125e24b83e88977 0x920eec92d03b9 0xc04061807700c2)) (q (w 0xadc2e64025830e 0xebc1c640778b46 0xe361de83f68187 0x21fa283c4651571) (w 0x2182218c0010862 0x8644f3446b88d6 0x180456b87c88433 0x5fc0c085828a1b))) (q (q (w 0x1f0c00087c48a23 0x14f603f87a68a6f 0x152e03f80010cd1 0x4b22acc2fd14a9) (w 0x212057c145015e 0xbe0a28143005e 0x15a653b8001102d 0x1a22b6c22b0389)) (q (w 0x14e42e74595838a 0x138429045a788b6 0x1f1401088fc8a43 0xa6409245bd8f9a) (w 0x29c400b42998b52 0x16a621c84410cd2 0x17463ef80010fb9 0x179629d853906b5)))) (q (q (q (w 0x149631a86b70a49 0x10a1d6c3ad1455 0xd401b45f188ae 0x17fe18f89b4806f) (w 0x256a303c80905b9 0x1fc418402d805a 0x1efc27e46098002 0x185e0e281c910d6)) (q (w 0x187e3e2807f0a6d 0x283a316c0010ef9 0x198a323c18102fa 0x17a40d144f789ee) (w 0x13cc17c41a38b0a 0x6040be800f009e 0x240098662809f 0xf2428842f9801e))) (q (q (w 0x19b627786628bd3 0x154e28b85530611 0x20022f4c5a50bd1 0x17a2337c17b02fe) (w 0x19bc3b345e98b1a 0xd9e1e783668ce7 0x9ac33fc4050f25 0x2400780130d2a)) (q (w 0x1a961fe86688d43 0x1aae135840f0f25 0x1e5c20a84390f01 0x1aac3bc86a10002) (w 0x135c27183888d6f 0x1adc3c943898006 0x1a8435587790712 0x3c00480130d32))))) (q (q (q (q (w 0x1de422387968713 0x5fc2268801151a 0x5fe0bd83890ece 0x14bc0c0817b048d) (w 0x145c0b842478956 0xcc41b38a8e82e3 0x3c004801309aa 0x1a6a1b3c18102fa)) (q (w 0x74c123438982fe 0x19b4123c18102f6 0x152c26987928a5f 0x134e00780090026) (w 0x1e241ef804f05f1 0x3644ac404f82fe 0x13ac001866905f2 0x204400780130012))) (q (q (w 0x3c0048013009e 0x1a52027c9bb08fe 0x4c004804f0d4a 0x253425742f9801e) (w 0x191c2a5c5270632 0x14c43c4858f06ce 0x23343cd8a410a66 0x10ec3cb871d0556)) (q (w 0x22a432d89810872 0x164c36786d90dae 0xebc0c0817b05f2 0x4c004804f0d2a) (w 0x1e22350c4eb001e 0x290429985310c8e 0x8a2323c8cd0f36 0x191a309c6130c72)))) (q (q (q (w 0x1e5c18c871d0556 0x1a5421c898d0876 0x196c36788a9009e 0x164c36c86d71302) (w 0x2400986a10cca 0xbe41d784eb001e 0x18e60a7876285f3 0x13c34a82f90cfd)) (q (w 0x13e00780090026 0x1b8c4e3828505b9 0x14c42cd85550d82 0x17b416485e30ca2) (w 0x115c22c879b0e82 0x113c1d783fb0efa 0x199428b84e7009e 0x1e5c00780090026))) (q (q (w 0x1ae421e862a85f3 0x1e343b780ad0a7e 0x13c1c3841d1376 0x26042af85550412) (w 0x145c1d784e70dae 0xff434a40ad8b8a 0x2400980ad070f 0xe1a056ca09001e)) (q (w 0x4c056879b08ae 0x2044027800f0012 0x24009866505f2 0x1e22056c797001e) (w 0x24009817f0cda 0x2b60568247001e 0x1d043c982c90345 0x1df422c807f09a6))))))) (q (q (q (q (q (q (w 0x29ca0d1c1d90bd2 0x9ac22641d9856e 0x1e4a17cc0ad1376 0x115c34a82f907f6) (w 0x4c05681a30f36 0x2b6027800f0012 0x68e05684390ef1 0x68c3cb84050c59)) (q (w 0xcaa0d1c0ad0ef2 0x10dc330864f02fe 0x26341bf834b0082 0x164c36c865b0856) (w 0xbf40d188110006 0x24009866509ce 0xebc3c6876f001e 0x68e0568779009e))) (q (q (w 0xbe62f985890c71 0x163c26a854b06cd 0x17ec29885330f12 0x1b6436b865b1302) (w 0xbe440884eb0b26 0x1a54466879b08b6 0x1c743cb82ab0002 0x107421b843b0872)) (q (w 0x5ec00780090026 0xebc3b7818102fa 0x12540568779009e 0x31c331404f8346) (w 0x77c0e9817f0f12 0x1dd4009800f0012 0x2a2027c1a7009e 0x2b6189837706e2)))) (q (q (q (w 0x31e26b8247084d 0x3c00b84470ef1 0x11143cb80090026 0x271c297878482fb) (w 0x1e5c2c986d10dc6 0x204422280c7050a 0x3c0098009009e 0xf242c785110b36)) (q (w 0x4c004838902fa 0x19bc334417d801e 0x204422280c70006 0x3c0098009009e) (w 0x1a540be8a82818f 0x3c0098009018e 0x264436540c79516 0x240278811018e))) (q (q (w 0x1b2a004c00f0026 0x19d42db401392f2 0x1fa2027c51505da 0x11744bd40c789ee) (w 0xd8c1fb88ad0802 0xbcc1ab835d05e2 0x2acc3fc417d87be 0x82c2b0827303d6)) (q (w 0x55447089c10aaa 0x22a449584eb0a66 0x47c4de866282ab 0x5bc04e88d102ba) (w 0x14e426a83530c46 0x1a6c452855d0a62 0x19ac4f482ab02aa 0x10e421b842b0876))))) (q (q (q (q (w 0x2a1436786d71302 0x52427583af0b26 0x11f440886690cce 0xff420183f112f6) (w 0x197c17a8401080a 0xd8c1ae82f105ca 0xad42e2800906ae 0xaf434c409d889e)) (q (w 0x2720aac3df115a 0x2acc2b8409d87de 0x15c20b7c9c10ac2 0x18d40b7818188b6) (w 0x26044b0855503d6 0x1b3c36b892b1152 0xebc15b82bb0a66 0x11dc34c869b0b26))) (q (q (w 0x25ec40886690cce 0x10141fe84030b1e 0x55404e83f70802 0xbcc17882e50cbe) (w 0x241ab836306ba 0x132c10e854c813b 0x137c2c9415589a2 0x68e2d4866a82df)) (q (w 0xb8a0d3c4390cd5 0x5f20e9c2dd04fe 0xfe433441df889e 0x5c2d4844712f6) (w 0xbbc15282a30cd6 0x241ab836306ba 0x13943f48782802f 0x163c0be420b89ae)))) (q (q (q (w 0x1b3c454819b0d36 0x82c4f98593089e 0xd7417782f50cd6 0x274004835706c6) (w 0x11a10ec4051022 0x19a4332866706b6 0x198c1fe811709ea 0x135c2c986d10d3e)) (q (w 0x14c429d858f0996 0x173c2b085a30d36 0xb9417a85cd122e 0x28642d382ef05e2) (w 0x25ec2028811013a 0xd8c1ab835d0802 0x142c03540478012 0x5f4267856f0aea))) (q (q (w 0x5c023844f0cc6 0x5e0048357043a 0x20442c7816f0d35 0x5c3788927080a) (w 0x137c0aa869a808f 0xd7417882f509ae 0x171402385930012 0x1bc449384051022)) (q (w 0x10144088013002e 0x198c1ed81a2802f 0x11a44bd89790d96 0xd741ab80170d12) (w 0x11e004836305de 0xd7402384050dbd 0x11e004835706c6 0x1b2c331871b034d)))))) (q (q (q (q (q (w 0x25ec334869904d6 0x10041fe810d1022 0xbc402383f7080a 0xd5c1b1835d05e6) (w 0x5c344858d0012 0xd8c20680c8802f 0x11e004835706ba 0xbd4408820b017d)) (q (w 0x19a453b82ef0cbe 0xd5c1b180170ad2 0x32420b800906ba 0xd5c1b180470cc6) (w 0x552023c00906ba 0x198a035c9710bda 0x139c34d8783022e 0xd74177836309c2))) (q (q (w 0x276023800906ae 0xbd42c384f300d5 0x1ae004835d05e2 0x25ea05fc0090f65) (w 0x2fc34485f1080e 0x19a4023806b0d36 0x274124865f0042 0xd5c1ae801714ee)) (q (w 0x1e0a035c00906c6 0x27628a8517120e 0x25ea035c06b0cc5 0xd8c1ab835d082a) (w 0xbd406340bf8012 0x5c53b800105de 0x241b1835706ba 0xbf424682ac818f)))) (q (q (q (w 0x2fc1d780c70cca 0x19ac023831f09c2 0xd7400b8a770002 0x2fe004836306ae) (w 0x1224250824f130d 0xbf4474869f0dc6 0x155c11388ee8193 0x55407c85310e96)) (q (w 0x1d427986990996 0x139c06486c10cc6 0x1b2c178865f05ea 0x161c02383bf00d6) (w 0x19ac05f869b013a 0xd5c00b8a770002 0x241b182ef06ba 0x1e0c27687e8813b))) (q (q (w 0xbd405f869b013a 0x5c53b800105de 0x241b1835706ba 0x2fe03a8302813b) (w 0x19e4343869b0cc6 0x199427385170192 0xefc335809d018e 0x5c53b865f0002)) (q (w 0x241b1835706ba 0x1ae03586cb008e 0x1ae035840f0cd1 0xa2c14981890ff1) (w 0x4a04ec449086a 0x13ac00186690436 0x29dc023806b1022 0xd741ab82f3002e))))) (q (q (q (q (w 0x4e004836305de 0x271a00bc56307cd 0x145c2ce89c3013a 0x1b3c45486d10dc6) (w 0x220a023c6d71302 0x20fa035c0010872 0x194499409d881e 0x5be04e8880818f)) (q (w 0x5f622a83a511b1 0x186c04888090975 0xac018818d0146 0x15944e3402b8466) (w 0x102406c89b28123 0x5be3dc816f107e 0x183c374809104a1 0x145c56c86a70d46))) (q (q (w 0xd405882f08123 0x6c454f893a806b 0x161c2ec81550a9a 0x1bc03440b18736) (w 0x63601087c280df 0x14da0d1c40d0f81 0x69e3e983df081e 0x69e0d384050f89)) (q (w 0x146c1c881e715b1 0x101c0c687c48363 0x1f2a0c6c7cd07fe 0x17dc0c684e10606) (w 0xdd4016418d80d2 0xb60ca84ab095a 0x1f0a105c439034d 0x6343e3820b081e)))) (q (q (q (w 0x10e445c818d8fa2 0x1f0420887c7034e 0x177a0c6c7d1031a 0x201c43e420b85be) (w 0x2e605c81748437 0x1f0a0bac4eb0f81 0x100420487c50006 0x91e2778068843b)) (q (w 0xc1c1fc83af0f8d 0x69c3e8861f0f86 0x100c300424f8fa6 0x19340f3855f049e) (w 0x8c1b586150ff2 0x14ec29c835b0936 0x1dc3e687bd03ba 0x17342d085610b9e))) (q (q (w 0x1a7c3e9861f057a 0x164c36b89810da2 0x125444581a70fa2 0x11bc23988b48047) (w 0x9ce2bf80ba849f 0x1eea145c8cb0b9d 0x164c36788a90046 0x1f44201861e8047)) (q (w 0x8a149c5b1034e 0xe0c1a2402388ba 0xab622d83a50b92 0xd141a580410655) (w 0x104c1e2821c85bf 0xb960d6818d0f8e 0x1c0422e83b51261 0x89c1198745056a)))))))) (q (q (q (q (q (q (w 0x21f40f782dd0faa 0x6343b3880908c6 0x187c22087d283df 0x4bc07783fd05df) (w 0xb940c68005001a 0xbc602b80670226 0x63420184610b79 0x116c2d785fa85eb)) (q (w 0x1f541d785030ee2 0x10dc21587d313ba 0x24ac45489810872 0xf142c986cf0dae) (w 0x44c47e82f50f82 0x67c03387670f7a 0x6340d687cb00ae 0x1f4a02bc2f105ca))) (q (q (w 0x135c15a874514da 0x6ec17087cf127a 0x7bc3ea81db0456 0x19c0c6876708c6) (w 0x7b44d841ef80ae 0xff43e1408d811a 0x2bdc22c84390f8a 0xb1c349808d0e02)) (q (w 0x16c450485f90db2 0x1f040c6847f0b22 0x1dc422e828a811b 0x1f5415a81ed8b26) (w 0x1f4c01c85eb05b2 0xe60c68721011a 0xb1404a813b10f1 0xe43a28471021e)))) (q (q (q (w 0x6ec0ce84d709f2 0x7440ed822b018a 0x15c03380050ece 0xe639087cb03de) (w 0x93c2fc852710e9 0x43c1c085bd08ea 0xb64117818d0b22 0x2363b387211012)) (q (w 0x10e43ea85eb0fa5 0x4ee0c68a8508ba 0xff40788ab10f89 0x4ec3e188fd0226) (w 0x1c04046874502d6 0x11fc03382d90466 0xe440487cb03de 0xf143e087210ece))) (q (q (w 0x7b43a24039831a 0x63c2ee861b0faa 0xe415a82d5038a 0x1f2c0f7805700ce) (w 0x6341e287210ece 0x23637681ca8073 0x142c8803909fa 0xe60c6805700ce)) (q (w 0x231c01084030f89 0x6343e6803908c2 0x4ee21c87d28073 0x13bc4e641bb8526) (w 0xab41a841d18922 0x2c143ea801d803a 0x1f4c2b1856713ba 0x10e424483c306de))))) (q (q (q (q (w 0x1a7c454865b0a1a 0x1b4436786d911d2 0x13ac3b387cd0b26 0x18043e4818d0f82) (w 0x44c05e81d103b7 0x13ac01087c5020e 0x19c01e818d0f9a 0x6ee01c81bb0f82)) (q (w 0x1c043e2816b04f1 0x72c046823303a2 0x19c02b8005031a 0x1cfc180849683db) (w 0x1b3c2b3869f113a 0x1f4c2c989f50da2 0x1f1430f87c908b2 0x13ac0f683fd09de))) (q (q (w 0x44c3e0874501e2 0x1f0c47e88c7021e 0x1f343de80390376 0x1f0201cc067031a) (w 0x6ee10e84eb0826 0xe60c680390f8e 0x1eec3e383a90e89 0xefc209810f0a62)) (q (w 0x1f0c07783bb0faa 0x1f14206832f0256 0x118427581d10f82 0x340c684d7011a) (w 0x4bc02b8067000a 0xbbc01c40578072 0xff4077408d831a 0x1400681070226)))) (q (q (q (w 0x23410e87c6800b 0x19c0c68057000a 0x1fd2002c039025e 0x7643fc400d857a) (w 0x12340d881a1075a 0x1c403440398a66 0x2362c8818c80af 0x66c2d380390bf5)) (q (w 0x1f343de8771075e 0x261201cca190f96 0x3be11688391012 0x130a095c5ab0bc1) (w 0x9ec23c40b5816a 0x1a7c3718986831b 0x1244277833e8343 0x145c4a384888363))) (q (q (w 0x7b634f88e905fa 0x7be41c82c105a1 0x87619c839514fd 0x12a2116c3cf12dd) (w 0x9343da424f861a 0x20ec0008848849b 0x5c60b886d684f3 0x38e06980e31021)) (q (w 0xa2e15285f50539 0x39c08780d50cd1 0x242ee429d81ba 0x222410788ea855b) (w 0xb4608f8162841f 0x142a01ac17b0069 0xb0414c42e58542 0xb0628285248533)))))) (q (q (w 0x1db20bec31b02f9 0xba407942ef85d2 0x11e272804681e7 0x125a178c5510aa5) (w 0x294c0ee42e985d2 0xbd620987f683bb 0xbe63ed84e30fc9 0xc060ba826b01ed)) (q (w 0x20140e381ab08ed 0x64c3df81f110d6 0x1a426b80090602 0xc1e9841305ea) (w 0x5eb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,66527433515093),(2,98967389003828),(3,117658348609669),(4,163),(5,119860593524869),(6,314470019017617724775464173599),(8,119860593524871),(9,9798992004),(10,119860593524883),(11,1540298698364862486),(14,2341898636784074714152183498782440376498870051342406197254),(16,6235476935654773530676),(17,445696802002090159170786852895),(18,126034243265919892595023877),(19,13577650375460295147583),(20,1040433780048076967),(21,51083204033932968129077381),(22,9298203974172413337733),(23,7527118353371980054672),(26,896314743211597958),(27,70126147164364328548868229),(28,2341928589440646495989769542027934575994729852307891478580),(31,1153014424212332701),(33,572013783833829449),(34,140204712976546),(35,933445177628180504013431128093),(38,13577272056596035665965),(39,114857251089842354493825146),(42,963883583378350223),(43,1187977),(52,168),(53,1143983581094928469),(55,1122437),(58,9482387620504831451221),(59,1720444882952609847),(63,139102516093015),(70,16711581748),(72,37782732347132897147518996),(73,42207532655818064223487422192606650504),(76,609136323133382041685091147919),(77,13134644787616005259300),(78,139654687866964),(80,118208171507848),(85,76775866388575340004229286),(86,64080448024510723427205252),(87,65893393982525407459713164),(88,349851650264163915221675890692084825661537),(90,77682892826202086195781779),(91,12081062043),(92,42208100642526010719019356305373765787),(95,75264155427939338060226645),(97,1657383493724545097),(98,792729753027379335),(99,8560329678483520364679),(100,8458074322377402419127344983253045),(101,123625283051928447866822660),(106,103366241001619),(107,959370085394522259),(108,123159597981865),(113,1117009815576559736),(115,846776247090651269),(116,959370085260206213),(117,139102516584605),(118,631419243840446821342454792354),(119,6530877072654526980236),(121,119998505593084561550729220),(123,109959283810358),(126,1022660578643478133876143570994),(133,14294777910),(135,92919404068999),(139,1040457421158785193),(141,140754468438178),(146,75564874335441879278280851),(148,13134550210374361849933),(149,77380661402825826122817742),(153,1117018059967373385),(157,1135006068654121012),(158,1148541612185690274),(167,1153058410315161769),(168,6862963503626974257287),(170,76775866388575340004491462),(179,66527366406229),(183,17046683732),(184,13909408038711806525488),(185,138003005079700),(186,900818889641631796),(187,1616862093402497118),(188,309517049491862665987245850668),(190,3579060206902842753046),(191,1335399),(192,123315119551121791237398594),(196,115465993148859566548385839),(198,860284847150874779),(205,1720444885033345086),(206,1026919682631049348),(208,126035128867289459990233148),(209,117110068543540),(210,7261830580099695241470681117212678),(211,136901278269492),(212,33249297399070480161701920),(216,1139537714687090857),(217,126455716831366),(218,109959283540021),(220,623991905946996022877976330372),(221,123707138711604),(224,56494725384528362084999568864028565510),(225,900805693891321928),(231,1806001728584532012),(232,1040457422433755271),(233,140750106345637),(235,74357461301979076927676551),(236,1720444884026351671),(237,4624884620056192327821056222068742),(238,63477857651016838702289960075111202847),(239,609131485068614060672138862687),(240,115461750888651257893732446),(241,102266259734690),(246,126035128849273411139608596),(247,53500944979185885357678734),(248,70126147101307335890870441),(250,9408965504507206557855),(253,67101360449850463841599636),(254,9150296695278269636637),(255,8449514108801221148808),(259,1720444882952527919),(261,633902378359595182179011248316),(262,1657381842846081063),(263,1720444885033271343),(264,136904499298400),(266,139104060399804),(268,17181302951),(269,1153061704151875741),(270,631424986976031819071848169606),(278,9335160511064878801074),(282,40878588658345834222744363837555269801),(285,13503584176538181550129),(286,122056462278803),(287,13577290084189959856173),(291,15638257893),(293,33551491928950896100589612),(294,136352864993385),(295,71335183677961896652873934),(297,2576140874392338483305826174320684),(301,815247201408360596),(303,574473397570472579475550011524),(305,103364630290565),(306,9445570729839324053663),(307,74960337508037386373881976),(311,1153060604170485919),(312,1026943868463816800),(313,8375767650058347118739),(314,38387453524886736060530736),(315,103364630364293),(316,1139547059529613432),(319,105015844151461),(320,218259904036963),(325,1139534412930891935),(329,139101711269940),(332,1139513522008613011),(333,1585336894332592145),(334,64080005230591513009037396),(335,1139514621251829917),(342,17114325164),(343,1004404982089474194),(345,1842008532686258180),(348,1720444882952609823),(351,86321663098964),(352,37480722248663321169739820),(357,9408947493956987871391),(359,139650795937950),(360,8191210155471250104462),(367,6653437518339196800118881595760708),(370,99517749108905),(371,140204712411293),(372,7221384601927126756510013545693188),(373,14315123807345938309124),(374,16913375373),(375,119998505593084561550655492),(376,6653432572926158456982218486628401),(377,950348591616016516),(378,123703179010133),(380,1035937873579024438),(386,139103321890985),(388,6653432566578965862614287772098630),(389,1148531716178305178),(391,1153060609539768508),(394,14094852773211485429791),(395,846776247426293908),(403,1117010369560772705),(404,108202919607636519708975187),(406,267426484283635819374929559620),(410,609136323133350497794323972231),(412,963883583378350214),(413,1035941177416278183),(419,37782953658532082238308398),(422,900805695502098460),(423,38388007003775639040221215),(424,32039670540121858879045636),(425,15053020595190753755202),(427,923326993851793540),(429,32946955232168386186657838),(432,125356473647261),(434,1139510222869733524),(438,59152755433121046056936128967443071012),(444,1116980128896811128),(446,1657384043480211527),(450,1860056470931497033),(453,129661352860747545828704270),(454,9076798001593164415059),(465,1008892086827352149),(468,38387453493357690512400415),(472,17614319690372888063741565640496234533),(476,123159329702032),(477,1071984270166769830),(480,9408852890874270728340),(481,12101532540045925842952),(488,999912927401312391),(496,1148538315798208669),(502,13577290084189758627888),(505,8191340761509711290518),(506,116556621946934),(517,761195758737318033),(528,1135030259721871389),(529,1157563659545469103),(532,1139531116677685405),(536,9150296699128104280149),(545,1116979577060253719),(552,119687567288493311217205314),(559,1540300897656692758),(561,1153061703682113693),(563,68727530496072),(565,9445881507350200967325),(571,126457259958377),(573,1008928926440464542),(580,12544240880419607224340),(583,14905446626656480772125),(585,74961998025776035028852871),(591,1134994527406293116),(593,9187550532977523703905),(594,1026943867054366749),(595,13577348634285529759817),(600,29961965646353279914391515904291907012083186728964),(603,1117015861279785045),(605,104466222489745),(606,139103321948322),(607,99515802632276),(608,140754468225181),(609,9482775003198496850098),(610,1540282755446136851),(611,1711436586065240109),(612,135802303979684),(621,139100301295703),(632,13208422760010325221414),(641,115465624213968196417077286),(643,12618144951404469870623),(644,116556353404981),(647,65894242622850078675615876),(649,210023767433310),(655,138555176222792),(656,12101528030949210136644),(657,114861087508177387602190381),(662,130307430383788),(670,1139503072822354004),(672,77077839584549018143350918),(676,139654017630382),(678,139654017433774),(679,139104932913321),(684,107598382910852910686052425),(693,1540282755446104086),(694,788222854663798920),(696,15053020599039514230850),(714,96768164659336),(719,138550545711225),(723,1720444883154100286),(729,11363937476332505939988),(733,1711437685778645052),(744,139102583947318),(745,15385147564608570490916),(746,38388007008281438160666684),(747,1720444882952806479),(750,140200551743650),(754,38387490440896730578305082),(760,572013784035156041),(765,61147003097275227364555517762478899266),(766,1134992876326625365),(767,31133418946813199529541654),(768,8412616116498780954676),(769,126033542186047456325828627),(770,1823994134176776196),(771,1153025969889755293),(772,1139533859148005463),(773,1751958533056086060),(774,1711436585125765173),(775,3547445),(776,15237582613719651172374),(777,3910970979345934680080),(778,14352044320389790793794),(779,5030607094576655003351121006968968),(780,3252501),(781,105014904504479),(783,1139528365549494324),(784,3547423),(786,139100368961693),(787,3252519),(788,3350823),(791,1783483730447679532),(792,14942340130748496445506),(793,1819512527466643500),(794,1842030525603495980),(797,3350833),(798,6247566535749404354346261582069780),(800,12101532540045925859396),(801,3449189),(802,1144030862041391201),(804,139100904931356),(805,3252549),(807,3252551),(809,139654687866976),(811,3449161),(812,3481929),(813,3514697),(814,12147990682),(816,14610298737421724516418),(820,954843394345042004),(821,1134987379439861884),(824,3449173),(825,14295523380),(827,139654017376430),(829,1837528577726857282),(833,16710811732),(835,12618036865013211799574),(841,3514721),(847,3416421),(852,314474552969101674194794111049),(854,1720444885033345118),(855,3481959),(856,1612358492500041798),(857,1657385142991847469),(858,307042076661112988414421516332),(861,1008886589873487968),(865,76473007546186202323632287),(868,1860053722890649650),(869,810728206269186100),(873,27918278760),(874,139100905914530),(879,1117012568181407864),(881,3416445),(882,1116978477884440673),(885,38386973832971928157290518),(893,103366241058949),(898,123153691615286),(911,6494042131301458346120),(914,67),(915,8486403092793753395252),(929,27649843304),(932,1153024870847832212),(944,92918800089223),(946,1067478468630126740),(948,9445872501801958482068),(952,1035926878865449012),(953,56494339996462971996124668918069895174),(963,140204713017501),(967,140204444541097),(968,15906668685),(970,124808865546388),(972,1144031963700273247),(975,5172586444332014540822760685584543),(976,125906229469331),(977,6678482552090996744340),(982,13135149190774271000644),(991,125906632220841),(999,1153018272503029917),(1003,10067443733),(1018,38387453493361538668937248),(1019,125357748330601),(1020,262470492037476332793191841836),(1021,8412670170691841892436),(1023,1135032458745421929),(1025,544994933439070225),(1026,103915996954786),(1028,103915527094429),(1029,2576128490155799620174094440783916),(1032,1116972980930379896),(1034,1153018273174143135),(1036,13134824931601100324932),(1052,102266460979345),(1059,1135000024628928636),(1066,1153010575720292497),(1077,102266461036706),(1082,9335115446478148223133),(1084,846773498512949407),(1086,1153018273308360861),(1090,12618036868861838114889),(1092,1720444885033271358),(1093,14093884498192558907423),(1094,1540282755446382614),(1095,779213455781740692),(1097,1720444882952806462),(1099,33249445004552116728627268),(1100,108313439240333),(1101,12148162717),(1102,3383639),(1104,131401304367238),(1105,1585320401456832529),(1107,314463067140644518311135330335),(1108,3383679),(1109,12617900199),(1111,14295171158),(1114,981897982156111924),(1117,136903425425480),(1118,16710795336),(1119,8053751880),(1120,16710893640),(1121,136354542321736),(1122,8053850184),(1123,110512998875188),(1124,98961684234292),(1127,25233924197),(1128,113260906021007),(1129,1148505326489878670),(1131,17114833077),(1132,29319919505397767626555414),(1133,3137889),(1136,13577348634285194215472),(1137,141295700902008),(1139,881516070503235676836121051156),(1140,3416405),(1141,1720444885033402462),(1142,115465033918161135642271766),(1143,140754602557599),(1146,8412724196293506138140),(1148,38387195193901912921784342),(1150,81919253839900),(1151,135802303979668),(1152,9335178526560819060884),(1153,57430913168664008729010324),(1156,900801844728102964),(1157,1724939137671037008),(1158,1116974629257904180),(1159,9298059812248247607377),(1160,12617949331),(1161,1116979029250982008),(1163,1720444883556876350),(1164,4686035992510107934751),(1165,8053768264),(1168,4685936921015491215398),(1169,1144000075715584085),(1173,3383655),(1175,1139532766213980314),(1178,1040442026653720711),(1179,1044934630963486856),(1180,115465033918152339079282710),(1184,954862085438447668),(1185,1157562007659987028),(1186,53198529038822694076924040),(1189,628941247698974383220349649038),(1191,3449175),(1193,1153061704487477410),(1194,314470019275885660304069607472),(1198,123153423269941),(1199,11990861078954968186946),(1200,13577299091390355546160),(1205,3514711),(1206,1153061704957239458),(1209,7748766872050519959116362566647870),(1210,1540282755446382662),(1211,549699785340307155944383610932),(1214,1026930671908069430),(1215,3547447),(1216,3481969),(1220,13208364209916567248966),(1222,12101519022650443767878),(1228,9335097462319832473764),(1229,1720444882952634419),(1232,85768417222710),(1233,8560320698775009263749),(1234,954848891298914388),(1236,7674638263315883761806),(1238,139646433435701),(1244,67707446857794294348103816),(1248,1720444884832018526),(1251,1711436586065633340),(1252,1121523316177813670),(1253,846771848238760081),(1254,8560329705974398263431),(1259,103366240018453),(1262,140204712468642),(1269,8781505959233355767953),(1271,3088727),(1273,4686036011203080994878),(1277,1035944471051493460),(1281,124807187701924),(1284,25233924169),(1285,12101532526851450347528),(1288,77380661420849018577494191),(1290,13208364209916567396390),(1292,1720444883154198590),(1298,9298185943824139460677),(1299,14093884498192089202719),(1302,1040457421158686884),(1304,1116994974048518160),(1305,140204712845471),(1306,105011816611870),(1307,14093884489946423025695),(1308,140754603188412),(1309,9150589481488032718968),(1311,12617964804669790674951),(1314,6494033123002691993736),(1315,6420241645857945133211),(1316,139654017433777),(1318,1711437685778587708),(1319,125357748953229),(1320,1720444884831576111),(1323,13208337187768912715823),(1324,13134550211474074664996),(1325,103915996545052),(1329,1031427681311695017),(1331,99135754568059523376398344),(1338,14093884498193632993367),(1341,122408425186410819356295234),(1342,119688342092277903713206338),(1346,544988887534608416),(1353,6493970066010503446663),(1354,12618036868861838041110),(1355,12101960436988187902025),(1356,88859848099756237593624615),(1357,9408911461862038323398),(1358,13577290084191100600337),(1360,981886983952621719),(1362,17114800360),(1364,67102983763327300746215558),(1366,1139534412930891924),(1367,206716307038281),(1368,31133418915280302805082134),(1371,17114833053),(1374,4686017983608351088669),(1376,1121527164602982497),(1379,140754200355045),(1384,9076870068535266394247),(1391,2924853),(1393,1121523316177100897),(1395,1585320401456848913),(1398,1031427680908943508),(1403,12986944728737324982289),(1405,74961665921338910543364244),(1406,1540340480276619286),(1411,22079807592),(1412,1044931881915957383),(1413,74357129229057803783684231),(1416,15385134050509878386741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2507515 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a180c4eb1055 0x64c12f43038016 0x3208bc491022e 0x79c24e400d88ba) (w 0x260437386430abe 0x5120f3c5670dd2 0xb1430d880900f6 0x403f883484bf)) (q (w 0xe841108548860f 0xc36084833302ca 0x212a189c53d0f6d 0x1024200883d05ea) (w 0xcbe512834a8657 0xcce474869f11cd 0x64c3df886b038d 0x3b610e80ec838f))) (q (q (w 0x87620a82f510fd 0x1ffc3cb81ff0b3d 0xc3db830100e6 0x1644a5433f90fe) (w 0xe5c04c82210672 0x21dc05f40598cee 0x17f205fc7b7067e 0x1e5c2f8888308c6)) (q (w 0x21dc03a84171056 0x87442c87b7067e 0x88405f886e8443 0x21bc5638864817f) (w 0x105c41584e109ce 0xe141a087728673 0x223407d84171056 0x1a2c474889d12ea)))) (q (q (q (w 0x238c22b84850d1a 0xefc40988770fda 0xcfc2c8821d10b2 0x2fe05f833f0672) (w 0x216405f83af0a3d 0x108205fc33f043a 0x31c4374339843a 0xac03a866b09c2)) (q (w 0x1e5c43b88550816 0xea2015c7b70466 0x1fb4437886515c6 0x1d447184e109ce) (w 0x87442c83bf10ee 0x31e3db833f0b22 0x1d74063821910f9 0x8cc0e581cd0056))) (q (q (w 0x57a015c7b70f2e 0x55405c849f073e 0x124401680b100b2 0x21bc43285871582) (w 0x1d42f684e109ce 0xf7c3cb8877007e 0xcfc10e885907a6 0xaa058c82b0f6e)) (q (w 0x1d740b5871500e2 0x1edc20b882b0162 0x92410e8859067e 0xae19c873b017e) (w 0x135c279822110dd 0xae3db833f0056 0x2194248802d022d 0x20ac27084e710de))))) (q (q (q (q (w 0x69c1e9841709ae 0x1edc0158021067e 0x404335402b90ee 0x102442c40b1820e) (w 0x11fc06c87b68173 0xbbc31740b98172 0xac201884a817f 0x296a063c0b9107a)) (q (w 0x69e05c883d0876 0x211c48787a1065d 0x20ac180805f00e2 0x1c605c883d018e) (w 0x97420081a710b1 0x2e441e802b1096 0x44c5838070834f 0x212c05880c70602))) (q (q (w 0x64405c883d0056 0xcac42c4071834e 0x101443f407180e2 0x20f4015884b00e2) (w 0x100421040718172 0x212c03880dd0e76 0x1edc05c883d0056 0x12241b7835080e3)) (q (w 0x157c1d781a28163 0x299a05cc6d71302 0x150c11240c78636 0x2abc4f786868347) (w 0x12bc0ca8500834f 0xf4c46342198952 0xa4c3e9821d9282 0x2a5c25442218f8e)))) (q (q (q (w 0x1dc42c784910996 0x10dc2fd42938a62 0x1f0c3de84950526 0xbbe1d78a1907fa) (w 0xc0604681750fa1 0x8e04680230fa1 0x1e743e387d703b5 0x1040118745020a)) (q (w 0x18044c683c300be 0x1b6432d80238f92 0xff43e183010b26 0x1f1c1d7808d0fa2) (w 0xb020edc2210f82 0x76425382bb03d6 0xe63b8803911c2 0x76c24a84ef0f96))) (q (q (w 0x24ac368869f086e 0x1b5c4c086cf1152 0x1f0c21c83010b26 0x1f441fe87bb0f3a) (w 0x1f043e383af011a 0x12cc01c41db8442 0xebc04687d10f76 0xa4c0f589608073)) (q (w 0x1b6432d85150582 0x1f442c986d71302 0xadc24a83af011a 0x22d20f5c7bb0576) (w 0xa4c26585270662 0x10a40f584a70a62 0x1b6432d82bd0e8a 0x12442c787d3075e)))))) (q (q (q (q (q (w 0x260424a80390f96 0x1b3c49588a90dae 0x1eec2c986d10d3e 0x50a0f5c08d0fa2) (w 0x8b40918a2d006a 0xd1445a829f05ee 0xc6419881ab0052 0x149c29884cb099a)) (q (w 0x7ac2d382ef0bf6 0x163c0e884910362 0x1d9c24a80390f96 0x1f4c21584370f7a) (w 0x22a449586d10d3e 0x260436c865b0d9e 0x1c8418085930dae 0x1e743e184390876))) (q (q (w 0xebc04687d107fa 0x76c11087c10f8e 0x1b6432d83af0046 0xff43e183010b26) (w 0x1f043e3808d0fa2 0x8fc2dd40238442 0x260421e83471016 0xadc15d86e3070a)) (q (w 0x1b4436786d7085a 0x5d41d78a0913e6 0x115c3e087bd0f9a 0x1f4c04687d10f76) (w 0x88401187c50c3e 0x8e04687d10f8e 0x1b3c2c9821d02e9 0x1f4c04687d10f8e)))) (q (q (q (w 0x2343e883df0c3e 0x44c02f80c6806b 0xfa436c80f10cb6 0x1f040ba831b1412) (w 0x11043e188fd081a 0xf7c30f87d30872 0x1f1c22a808d0fa2 0xc2201ac035113a)) (q (w 0x1c9a00bc017138e 0x3c400b83190f3e 0x25dc14282a7052e 0x196c3a282c91206) (w 0x113c22c86e3113a 0x2a1436886cf0db2 0x1f040ba8a09075e 0x1f543ce8767118e))) (q (q (w 0x110447e87210046 0x10f430a864d0872 0x1f1c21687cd0f7a 0x1f441ef861f0fa6) (w 0xa200bc035011a 0x130c365818f048a 0x118c25584cb09a2 0x1f242778491000a)) (q (w 0x158c1de804f138e 0x1c843ce876707ca 0x1b8c21c844111fa 0x8c3ea858b0da2) (w 0x227426282b30032 0x5c24087bb0d9e 0x1f1c216843d06a6 0x1f441ef861f0fa6))))) (q (q (q (q (w 0x1ef401a87cd011a 0x6ac13980ec8073 0xa5c21183cd023a 0x25dc36582a71012) (w 0x1423182c91206 0x1c843e1879d0ece 0x1f1c21c844111fa 0x1f441ef861f0fa6)) (q (w 0x8c3ea858b011a 0x1eec07c874501e2 0x2e411d8554800b 0x6400280390b6a) (w 0x1c9c190831f0566 0x10e43e180230632 0x10f431886bd06a6 0x1f3401a87bd085a))) (q (q (w 0x2604275833d0906 0x1b3c44e84c50dae 0xf7c30f87d31412 0x12043dd808d0fa2) (w 0x32a002c7c7002e 0xfa41a28349003e 0x1b6444e865b000a 0x1eec50484eb0d9e)) (q (w 0x1f4c216843d06a6 0x2343e883df0c3e 0x120401a87bd0f9a 0x163e380170906) (w 0x1f4c3e384391191 0x2343e883df0c3e 0x277409d4005800a 0x8c3ea879d0ece)))) (q (q (q (w 0x1f141fe87c70f86 0xc641c64005800a 0x1b44474898d0912 0x1f4200bc6d90cb6) (w 0x16002808d0376 0x1cb2011c35f0255 0xe642080358876 0xdcc1db838f07a1)) (q (w 0x22c03180a70146 0x394223882e80c7 0x12f2045c0dd0e5a 0x1df40458071054a) (w 0x23640280048117 0x12051c7bf0009 0x260454e40b9854a 0x32e21d883c818f))) (q (q (w 0x3b640480ef0e3d 0x202a077c2c51011 0xb42091c8930bae 0x4ae41c82310c36) (w 0x20f209dc0ff0025 0x8a0bac84b0056 0x16742ea402388da 0x2bec087813a8363)) (q (w 0x7fa09dc25d0322 0xe740ae407380e6 0xbd441f41bb82c2 0xbd439541d1909a) (w 0x18343fc41db8e5a 0x7fe21c89a483d7 0x210210ec3071089 0xfd43f642218c12))))))) (q (q (q (q (q (q (w 0x6560ca8068845b 0xfd211dc0011081 0x153c3f087ed081e 0x242c53a423f882a) (w 0x8fe11f806884e7 0x552035c06b10b5 0xa4e0dc835500b2 0xa5e426841500d5)) (q (w 0xa7e00084390055 0x238a14bc3ff052d 0xa5c42d85910872 0x1ee427985870b32) (w 0x89c2ad409d813a 0xac414e429785b2 0xb420b8292853b 0x13cc2c384911582))) (q (q (w 0x7ae26381ea8527 0x22a436481e70245 0x128c24581eb0dc2 0x9cc298853b0a72) (w 0xebc273842d087a 0x167411f82370e4a 0x48e45d851708ae 0x1441b82931066)) (q (w 0x20c4417878f013a 0x153c41e84f3082a 0x20f441b812283cf 0x13cc20a88310a9e) (w 0x2722091c09d000a 0x48c41941eb95fa 0x253c134819f03d6 0xaf437b86f112fe)))) (q (q (q (w 0x79c3a7888b01f2 0x20bc3c7809d08ae 0x1054418854f107a 0x48e11f8005046e) (w 0x6ac1158b090cd1 0xa8c12d80d501ce 0x13cc202812301ba 0x20c42a7883d134a)) (q (w 0x5d206ac40f082a 0x3541e9854f0872 0x48e20a884081cf 0x1d4223803f0e5d) (w 0x214c48c84e70ea6 0x79c20b881e83cf 0x8fc06a80090422 0x8d20f3c09d082a))) (q (q (w 0xd543a9815500b2 0xb420b81b91232 0x27420a81e70922 0x153c0ba823f0b0e) (w 0x39c09180d507a6 0x322016c78f09e6 0x139c28b81ed07ae 0xb6202802c80b3)) (q (w 0x1a204ec1070025 0x8ec418402d805a 0x103c20a84050193 0x145c17e81a081ab) (w 0x48e12c800481cf 0xc0a005c00b0a1d 0xd1200ac0150022 0x1b0432a83a706fa))))) (q (q (q (q (w 0x68629c87f482ab 0x27340e4848b1031 0xa144eb41e7835a 0x1a7c07381ed0136) (w 0x2a04dc4e705fa 0x14e4405400b8022 0x7ae30a82ea8023 0xc220f6c2a30009)) (q (w 0x32108c5170a3a 0xc18942358a66 0x37606e80048477 0x157211fc2430009) (w 0x1d3a121c53b14a2 0x1de418a84db0516 0x9644ee883e84b3 0x1fc3bc83df0442))) (q (q (w 0xcf42c8823b064e 0xc03f85b107be 0x164c36788a9113a 0x245c49a821c8477) (w 0x8761ef82b505aa 0x87425d88a30e11 0xa7409d872b097e 0x1a4c18a874f04de)) (q (w 0x1b3c36c889d1152 0x3244198457119e 0xc4c1828073054a 0xf7c2d8826b000a) (w 0x32600085910ef2 0x8c44d4815704bd 0x13bc0f841578c36 0xdac1d5834a843b)))) (q (q (q (w 0x62e0c580048463 0x1212cc89b0009 0xa54002425784ae 0x97e150800484b7) (w 0x12072c0e50009 0x344002425d84ba 0x386070800481a3 0x120c8c1910009)) (q (w 0x64c00242418482 0x65e0cb80048327 0x6720ccc1990009 0x954002419d8492) (w 0x9be49b800484ab 0x1205bc249016d 0x235c00242499406 0xa2e576800484e7))) (q (q (w 0x12149c7490009 0x19740024295897e 0xa865318004853b 0x12151c8ff0009) (w 0x132400240d981b2 0xac61e08004854b 0x12160c3610009 0x254c002413d827a)) (q (w 0xb461828004858b 0x12175caad0009 0x1e8c00242ef86ca 0xc0e31280048603) (w 0x12075c0eb0009 0x7c40024305862e 0xb96172800483e3 0x12183c6170009)))))) (q (q (q (q (q (w 0x71c0024117822e 0x1c60388004838f 0x12184c6fb0009 0x22c002413b8276) (w 0xc4e48880048117 0x12039c0730009 0x874002409b8136 0x20ec0168834800b)) (q (w 0x21242188880843b 0x1a413582d0862f 0x77409483b08657 0x1584368869f09ca) (w 0x173c29d85390b9a 0x1742094c6cf1152 0x111c0ed432b8656 0x26c421828b03da))) (q (q (w 0x104c40e8a090da2 0x1a43ef826b0116 0x22e1958175105e 0x1d3a04dc26b0fbd) (w 0x2112195c07f0002 0x1f72197c21d0002 0x3264ee883f0192 0x2e42f984fb061d)) (q (w 0xc3c064883a861f 0x1e9c064c82f0ef2 0x100c417430f87be 0x1fc2e8430f861e) (w 0xae000802a8673 0xcfe22e82bd1241 0x29120edc1db0e71 0x7560ea87131462)))) (q (q (q (w 0xd5a1a0c2a7028d 0x2121a8c0db019e 0x22c42040318062 0x362042c3d30872) (w 0x21221abc7a90812 0x10e4341435d882a 0xd86424835d1082 0x1df421d84c10e59)) (q (w 0xd8442585f30d06 0xd76424835d1082 0xab412e818b0f51 0xd721b0c35d04d6) (w 0xd84072836384d6 0xd8c06e803486cb 0xd94417808b1082 0x23201ac35d06c2))) (q (q (w 0xb1c01a836184d6 0xd8201ac35d0efa 0x164a1b0c35d0efa 0xd8c150884302e2) (w 0x21ac420870b076a 0xb642f782270466 0x212c01a836105ba 0xd74426877d13ba)) (q (w 0x7b406c81fe82e3 0x17bc1ae826b1082 0x5c411582e105b2 0xd43be89dd1096) (w 0x9ac0394035909a 0x13ac272881d1086 0x1ea41ae877d006a 0x106403987a8806b))))) (q (q (q (q (w 0xd5c04585910efa 0x64c034417186ba 0xf341e5800a8543 0x227445488ec8017) (w 0xd86119806886af 0x2274495898907c5 0xc9622a8535064a 0x22a444e845711d9)) (q (w 0x10602082b286c7 0xd9630280770c65 0x129a1b3c45d0571 0x834278436b875e) (w 0x22a449585330486 0x83636b89810d9e 0x816528820509e1 0x1702121c18314b1))) (q (q (w 0xdbe2cd85610f5a 0x2122115c22b00d1 0x9e21b8c829152a 0x11fc135840101aa) (w 0xb4403440d58812 0x7c43fd40d581aa 0x48a0f8c06909ae 0xdce11f82d18172)) (q (w 0x1ac20c8c19104b9 0x63c034417782ee 0x15621bac201031f 0x6c020437789ba) (w 0x71a00dc34b068a 0xa627780a30052 0x1cea020c4ef04de 0x18ca065c1ff0196)))) (q (q (q (w 0x26843ee41c78c1a 0x13342a084d0868b 0x1f7417a87de8697 0x10c462437d8fc2) (w 0x6ec468815c8087 0xdfe48585ca8377 0x20ba1c0c0d900d1 0xd43ef43838876)) (q (w 0x210c272835c806b 0x2141ae438782e2 0xe261c0882e810b 0x20ba042c47f010a) (w 0x2af421d881d081a 0xe3601a835d0ea2 0x1f7c0c182bd03b9 0x1d441c6872d0606))) (q (q (w 0x22a4368869f0e4a 0xe1c01a85930d9e 0x212c1ae81711086 0xc041604085810a) (w 0x2140b8877d01ba 0x21401c8388810b 0x11fc1c0403988fe 0xc0403440858706)) (q (w 0x1e64042872d01ba 0xd42e2877d0072 0x2104204808a806b 0xff401ac35d006a) (w 0x2160e680688073 0x38405c819100d1 0x66422388f482e3 0x736070825d0322)))))))) (q (q (q (q (q (q (q (w 0x7340eec1ed0745 0xe4418817100e2 0x9720b8c0350802 0xc4c35d41cd83da) (w 0x77401a81710802 0x34411f82d100e2 0x5c420088310d76 0x1a20b8c039006a)) (q (w 0x19c03442d18316 0xc0e0d680688603 0x21440348005109d 0x213a1c1c4e309d2) (w 0x15fc09142a18542 0xe261808112870f 0xbf412b81bf03cd 0x14435884f0482))) (q (q (w 0x1b4434f830100d2 0x3c1c182d90b26 0x10142018857103e 0x19c2b641bf9062) (w 0x23412a81af00d2 0x41c0078389037e 0x7b41d18070835f 0x10cc12541bf8172)) (q (w 0x1cbc2ae851b0a32 0x37442783b31006 0x44c13680a30e1a 0x1a4033886b0466) (w 0x89c2c986d71302 0x214427181bf05b2 0x41c0078725035e 0x101442b8403103e)))) (q (q (q (w 0x16fc03841af9062 0xb54435827d088e 0x95c17e824283cf 0x8ce0518241109e) (w 0x113c2ed850310b5 0x16040cf805b07ee 0x62c17282a5060e 0x24ac454823303c6)) (q (w 0x164c36886cf0d3e 0x37439781e705c6 0x41c00780670226 0x101442b8403103e) (w 0x29220f3c0690966 0x135419a82d512da 0x6b40078249038a 0x60c19986d2801f))) (q (q (w 0x44c42780bd001e 0xcdc0348067000a 0x41c0f388510b1e 0x100c40f8383035e) (w 0x3e418840510ae 0x44c05e83330541 0x1a20d6c1830602 0x164c36881ad018a)) (q (w 0x6bc083800f0426 0x215c201881f0706 0xe40b88831080a 0xe441881bf006a) (w 0x1e22007c0350802 0x3740e6403982fe 0x5c60688372818b 0x27720ccc1990611))))) (q (q (q (q (w 0x2cc04e41ad8012 0x9042d682830226 0x177416c886b037a 0x7b406281910316) (w 0x1c40ff800901ba 0xd423f80d9035a 0xa7204ec00f00d2 0x32c06e81ed0526)) (q (w 0xbba0d6c47f0bf2 0x41c3b041af81ba 0x5c405c81910026 0x1cac55e874e837b) (w 0x1439841bf907e 0x245c44987330912 0x117415e88e91152 0x1cf438c86d10d9e))) (q (q (w 0x2e40df843b0b26 0x70e0e1881a800b 0x6fc002843b0699 0xdbc00e40058386) (w 0xbf419984890786 0x95a00ec69f11d2 0x28c0c9886b0d86 0x10dc00e40a38172)) (q (w 0x7639e872b0e62 0x62c13784930389 0x64e033800910f2 0x25842af826d0bc9) (w 0xebc0c9822710d6 0x10ec217883f1066 0x196c4c080c3003a 0x1b3c36c86d71152)))) (q (q (q (w 0x28c3fb85930da2 0xf41a281c3000a 0x6f405e80e10026 0x243928403035e) (w 0x3640d681710172 0x2582002c59108fe 0x1200ec83f13f6 0x3c01a8069013a)) (q (w 0x10ec0d78738800b 0x11fc06c84051076 0x27420281ac813b 0x11fc06c8005006a) (w 0x90413f409d801e 0x31412c82e305ba 0x40408388108147 0x27604e8068818b))) (q (q (w 0x1a2080c1ab00d1 0x9cc03841078516 0x3c1fe883b0872 0xd4002809d080a) (w 0x3e25d8068800b 0x4ea01ac3811075 0x1a400283df01b2 0x4ee2bd8122813b)) (q (w 0x9c20b8c0cb1061 0x5c60b880030196 0xac40e985ed096d 0x14015825d02f6) (w 0xb6a0c9c1230482 0x6ae2ee81e31422 0x6ac0cb818b09fd 0xb455285ed082e)))))) (q (q (q (q (q (w 0xa8c01a824102f6 0x9740bd82b10276 0x5c201ac1230326 0xac42d880d90516) (w 0x9740bd8035000a 0x20e4018419380d2 0xabc16c813f111e 0x74c0bd85db08f6)) (q (w 0xab40fb83408063 0x141ef80310bce 0x5ec158813b0546 0x48c11f824104ba) (w 0x4fe16882ac8063 0x9cc03880310325 0x1644158809c8063 0xc401a825d02f6))) (q (q (w 0x78c10b82d88063 0x48c120825d02f6 0x4fc12e82d10062 0xebc375403184ba) (w 0xc3c07c81691036 0x1fc3ee872b057a 0x141ef82210656 0x20c42f888be806b)) (q (w 0xd41c08005043a 0x14015803102de 0x103c39c403580e2 0x214204ec44103fe) (w 0x1d4c01684650086 0x10e002809d10ae 0x14021806b02dd 0x5c2021c0350062)))) (q (q (q (w 0xd42d880430702 0x2c2201ac107000a 0x21ac00988ab0b2e 0x9740bd8191060a) (w 0x48c12083130146 0xd64096829c8087 0x105c20785970372 0x90402182c10332)) (q (w 0xe1c2fc81230626 0x10e01a80a30062 0x4075830f0831 0xd405180430be6) (w 0x1d3a000c00507be 0x7440f8837d069e 0xd623f83df05ea 0xd4021c3171075))) (q (q (w 0x104c20a800507be 0xbac03880310812 0x6000825d02f6 0x4c435823f0249) (w 0x644087861b10f2 0x9740bd813b0316 0x20c2000c0690002 0xc5a018c06901b2)) (q (w 0xd3a01ac3df05ea 0x1d3c3ee883f09d6 0x1ae01a881b1076 0xa41a389fb03b1) (w 0xe1441984350b76 0x1b3c02386e31152 0x1f7441f8a090da2 0x2440d883b106e))))) (q (q (q (q (w 0x1384014886c813b 0x21cc46180210266 0x10240ed809d05ea 0x17dc004808d0406) (w 0x141ef87250bde 0x1c412f81ed050a 0x1a420980010172 0xd43c98264811b)) (q (w 0x1417a825b04be 0x21ac40a806a806b 0x1401a84090ef2 0x2e4038825b04be) (w 0x23420a84130002 0x2409e403580d2 0x1de201ac069006a 0xe040ff408d8ce6))) (q (q (w 0xc405c807103da 0x1c401a81dd0063 0xc421c80010172 0x401a80b900e2) (w 0x874354881a8003 0x21cc010403193f6 0x8403440358006 0x104c0d389088043)) (q (w 0x27040cd832904c2 0x167417a892b1152 0x137c3a1853309be 0xbd43ee80d500e2) (w 0x27600080e5000a 0x17bc051c2c500d1 0xf7c04e81d10173 0x140bf800101ca)))) (q (q (q (w 0x37422381da813b 0x27413c8071121a 0x141ef800101ca 0x105c01a409d882a) (w 0x105c43140d9800a 0x140b380d909b2 0x3660bf806900e6 0x36441880c90195)) (q (w 0x39406e83df00d2 0x32604e80050002 0x27406cc3df0831 0x406480e5000a) (w 0x41e2f8883e81d7 0x20c406485f11211 0x40728005013a 0x20fc4a180a2821f))) (q (q (w 0x407280eb021e 0x214c01040a382fe 0x1405184e1053e 0x70c40f4021813a) (w 0x407280dd0042 0x1cc2010c09d0192 0x406e8029094a 0x1a4033826f05ea)) (q (w 0x1cc42e4029800a 0x1394034802908ee 0x34407080090026 0xa626b80210002) (w 0xcf400284670055 0x45c12640738052 0x1cc41484d70266 0x394070802910da))))))) (q (q (q (q (q (q (w 0x1a2014c0210002 0xa60028029006a 0xa441880dd03fd 0x1c201ac00101ca) (w 0xa42098035061e 0x10201ac00101ca 0x11c419806900ce 0x282406c80b903a2)) (q (w 0x2424275823b00e2 0x23f41ef8725006a 0x1410e8837011a 0xa5401088350fba) (w 0xa600080e50052 0x20d4399844700e1 0xa40168591065e 0x406e80e50042))) (q (q (w 0x1a2000c00507be 0xe420a872f08c6 0x10e422385ed005a 0x25ac37a86ac800b) (w 0x1f941df8465110a 0xfc0344021805a 0x1f6c3f780210e8e 0x1c8c002802d0072)) (q (w 0x17dc3824021882e 0x194a010c4470042 0x25ca002c439000a 0x1abc37a84b9096a) (w 0x19e433e896b1622 0x141c23282bd114e 0xa618f8237077e 0x214401f84e100e9)))) (q (q (q (w 0x1d4c1d18853005a 0xe420a88510052 0x10e40008021005a 0x10e446080050b3a) (w 0x10141ae400580d2 0x162c880050043 0x1644002802b0041 0x10142078174800b)) (q (w 0xd62f888bc8053 0x164410e840506ba 0xa43ee80d51062 0x277201fc005081e) (w 0xfc41f802d0072 0x1a4002840f0052 0x206c2c281068053 0xd7410e8417029e))) (q (q (w 0x10544188591080a 0xd44a1403f800a 0xd7420a8831007e 0x1644002821d080a) (w 0x1054418403580d2 0x118c065403f800a 0xe401f85f1107e 0x105c40d85b1005a)) (q (w 0x164410e802900d2 0xe62c88021000a 0x136401680310041 0x164410e80351066) (w 0xe44a185f71062 0x103c20b8029000a 0x861358000800b 0x21b2014c1c900d1))))) (q (q (q (q (w 0x1f7a016c4e109d6 0x2c41bb40318672 0xe61228298806b 0x11aa011c58d0045) (w 0x139c073403f8bde 0x11e10482048083 0xbc2033c58b0695 0x25c18640718a3a)) (q (w 0x13e2d8804e80e7 0x1a203ac22f00d1 0x194034406d80da 0x2360db806880cb) (w 0xd2034c1cb00d1 0x604242409d863a 0x2a402480a48147 0x8a428e83ec8093))) (q (q (w 0x182c34286370896 0x102403540a58c6a 0x17bc2fa884910fe 0x2a6010806b8bee) (w 0x1ac054840906f9 0x10243f0406b88fe 0xc3ee814b150a 0xc43f68a2708ca)) (q (w 0x1b3c454826b07be 0x292054c4eb0b26 0x10f4118829100c2 0x13ac1a387f90b76) (w 0x117a052c59d098e 0x18bc07980a50152 0x1fb42ce820f098e 0x260415c85130062)))) (q (q (q (w 0x227445483850cb6 0x1b3c36c86d70dc6 0x13ac2c980030da2 0x9ac39283df0b8a) (w 0x1d1c13587db08ca 0x9ac3a3400384d6 0x12440ca89a2814b 0x1d40ce40a9848e)) (q (w 0x2140d980288163 0x47c0a880128173 0x3260b08165023a 0x1442b80210fc1) (w 0x1960328a928043 0x12aa068c18f0b29 0x4a06cc529031e 0x212037c30100de))) (q (q (w 0x209206ec1f303f2 0xf6400d40e18186 0x7a4026401b8182 0x1f40478014809b) (w 0x1f82024c049014e 0x1fb400482e7068a 0x1860308a0a80fb 0xa6014805b0171)) (q (w 0x181a02dc2f50115 0x1f82045c2e10456 0x1f603e85b1045a 0x1f2022c0090089) (w 0x100402d407d84d6 0x16e284800100fa 0x27aa03ec45915cd 0x23e2a18101059a)))))) (q (q (q (q (q (w 0x2c2a02dc05b0001 0xff402d40a78212 0x14402589b880b7 0x1fbc22e87468097) (w 0x16c54287ed0852 0x1f3c3a7405184d6 0x20fc00e845d044e 0x1b5c4c08a850872)) (q (w 0x16442d885f90b26 0x16c028800908fe 0x30602d89ac80a3 0xa042e38b110e8d) (w 0xb7c1ea82fd0bf6 0x1d3c21b8a7d0c9e 0x116c1d784b307be 0x55c55440e588ba))) (q (q (w 0x41409081d707e6 0x196c4c080c301ca 0x1b4436c86d7089e 0xd7c0608593150a) (w 0x242c783cf0836 0x16c32240e780a2 0x75c15f81fa81d7 0x10e43a781050242)) (q (w 0x3ac542844f08ba 0x39c004858f079e 0x248c41f405180a2 0x184191809c81cf) (w 0x17ec11482fd0d62 0x14cc10689610d66 0x15c4399863b0036 0x1a7c47484370876)))) (q (q (q (w 0x196c367892b0da2 0xebc36b89810db2 0x28540ec8a9880c3 0x1ad43fc86290d62) (w 0xdac359843f0cf6 0x20d44fd872b008e 0x39c22d8061003a 0x22a449583af150a)) (q (w 0x1b5c4c080c30d9e 0x106c02d81ff0b26 0x11e02d80e6803b 0x2841238491006d) (w 0xebc21d898d0e62 0x1bc0ef83190a12 0x4140eb812707ee 0x260449780c301ca))) (q (q (w 0x113c06581ff0cb6 0x2a1436886d90dae 0xf3c20d80470b26 0x144004801d0b1e) (w 0x1c9423f835f076e 0x2a1422e80a4803b 0x7bc4a2815e806f 0x4c03980970772)) (q (w 0x8f403780a101b6 0x113c23f8037020a 0x2402d8a850182 0x132c12387e2808f) (w 0x15f429885c71622 0xfdc2fd8281077a 0x6c53e8105002e 0x10e4051843701ca))))) (q (q (q (q (w 0x1b442c784b3075e 0x1a4c32d841d089e 0x142436b89810db2 0x1b5c4c080c30182) (w 0x11c1988593150a 0xd12023c37b0e4a 0x54023805184d6 0x17ea00ec1b5003a)) (q (w 0x24ac299820d034a 0x11e36b89810d9e 0x9ac01e83af0fca 0x164c1b480a106a2) (w 0x186004823d00de 0x44c159803d06a1 0xf542fd80fd0472 0x163c16f801705fe))) (q (q (w 0x8f403780610966 0x1b3c1ef8037020a 0x29ec36b8981089e 0x10e453e864f0c4e) (w 0x114c1a983af0036 0x196c542845b06d2 0x2439285930db2 0x164c36b898101c2)) (q (w 0x6d4284801d0182 0x36c009401780a2 0x20c2958200803b 0xde00482ab10f2) (w 0x6c256804d0b65 0x15c424887f9048e 0x169c3f1853b0fca 0x266c09485cf122e)))) (q (q (q (w 0x98c00780ad056a 0xd9c381805706c2 0x1d1c3f686490536 0x22a436d860f025e) (w 0x1b64349865b0d9e 0x10e42c986d71302 0x144c24184370856 0x22a402d80170902)) (q (w 0x2b4200dc5930d9e 0x17ec24882470a62 0xb7c2c782fd12fa 0xf7c01e80470fca) (w 0x1b5c4c086d90cb6 0x76067801c808f 0x2840a1811d00dd 0x18a43278046809b))) (q (q (w 0x10ac21c85710cc2 0x14e40134047886e 0x13400e80470b4e 0x22a409787ed0c92) (w 0x164c36b89810d9e 0x120c392801b0872 0x22a402d84810a26 0x5c06085930d9e)) (q (w 0x5e28481b504d6 0xd1200dc05b0fdd 0x5e07b826b002e 0x2ac0f1811f0375) (w 0x21e430d83610456 0x2424882ab01b2 0x5e1358016803b 0x1fd4129845b0341))))))))) (q (q (q (q (q (q (q (w 0xb42068828804f 0x1e440578768808f 0x14cc1bf40518b86 0x23ac008888880b7) (w 0x1a2c37188a9098e 0x3b2008c59d0d1a 0x24074807900da 0x1b62c781d680c3)) (q (w 0x20ea03cc0d50fd5 0x2761ef8083915e 0x91c2c781050039 0x44c1818912803b) (w 0x15c1b080c500d2 0x2dc0a140a184c6 0x166c1f589130b06 0x14c42e684cb15a2))) (q (q (w 0x5ac345800d1152 0xaf405087130536 0x1fac00e875b08ba 0xaac2c782470922) (w 0x22041ef891b075e 0x27421d8739156e 0x1d416a80c8801b 0x4140398015006e)) (q (w 0x21d200ac0090852 0x149c01b80750456 0x4e4032401d8012 0xe4c1dc815f0256) (w 0x7451d86df002a 0x414155811b156e 0x2448980db0852 0x21d42938a3a802b)))) (q (q (q (w 0x21e430d822b0192 0x13406d8015031e 0x10ec39c82ab020a 0x560048857013a) (w 0xc741c580871371 0x260402b85fb06f6 0x1bcc37a82270e26 0x8d451b895502d6)) (q (w 0x14cc1d78725057a 0x1d6c3f5885708ba 0x34436802d002a 0x10ac24a8ab71102) (w 0x27421d8739086e 0x246c201885710fe 0x2c4034400d87be 0xfdc053833b0052))) (q (q (w 0xd200ac5790ade 0x23a434f8333030e 0x5dc0f0831d0dde 0x17042cd8015089e) (w 0x225c28a803d0a66 0x36c48981110a66 0x4140268881017a 0x1ce415588731466)) (q (w 0x4cc42b83af0876 0x2741ef891b05fa 0x21b4246840309fa 0x15c034401590c6) (w 0x5ac0cf82270e26 0xaf411a833f12aa 0x761d7853308ba 0x14b41aa82c30415))))) (q (q (q (q (w 0x1e1c011805100ea 0x238c2c6821b0b4a 0x1d6c3f5801d1102 0xaac43684fd002a) (w 0x21fc04e843b0e72 0x4cc431840310ae 0x241ef891b001a 0x1e440ac8144802b)) (q (w 0x15dc2be85c100da 0x25c04a854d09aa 0x444181833700ba 0x28cc082804d1226) (w 0xf0a00ec58f0556 0x173402f86f10cae 0x854550859b0226 0x50c3b2827b0b82))) (q (q (w 0x67418185948047 0x8c06d89130222 0x4cc15582d9059e 0x8e3ad845d0b8a) (w 0xa6c28a80c70d21 0x1d4115871310ea 0x4cc011822706c2 0xbf415e80090eb6)) (q (w 0x743ad87eb10c6 0x246c04e843b0e72 0xb0c16e401d87be 0x86c2d280750356) (w 0x163c00e888111c6 0x1ce4155800d002a 0x215c43f809d0876 0x10e4041400d8012)))) (q (q (q (w 0x10041ef8857001a 0xe4009400d800a 0x24523802e802b 0x8e00481e2803b) (w 0x1f3a014c0090c35 0x24404402d8012 0xd600486d4805f 0x46a01bc00905e5)) (q (w 0x2401f40398012 0xfe004818c807b 0x322026c00901dd 0x2404540518012) (w 0x26004821a80bb 0xb72032c22b05c1 0x8ac03a802f0052 0x1d416c402d805a))) (q (q (w 0xa4032405180a2 0xe601c82a9006a 0x1b9c44e864305d1 0xd8403440658dc2) (w 0x1ce01782d880db 0xb72041c57f0131 0x23bc164822b006a 0x5401140878bd6)) (q (w 0xeec4cc81010606 0x5612380a90922 0x54431818705d1 0x9e442488730306) (w 0x234089408b801a 0x2a400a83bb06f2 0x4cc1b64015848e 0x94405e801510c6)))))) (q (q (q (q (q (w 0xadc18a875b0116 0x14c429d87eb0ace 0x15ac22f83e51272 0x1a7c44e88a906ae) (w 0x1a5c346868b0c1e 0x21b446c84850632 0x203c44085f108ae 0x21240be83af04f2)) (q (w 0x21b2045c829001a 0x21c3ad8ab1008a 0x34424887f0116 0x21c3ad40459052) (w 0x22e22b84591102 0x2adc04381fd0e71 0x34c1818012812f 0x2a412380150776))) (q (q (w 0x14542dc8296802b 0x18fc35f80390c7a 0xa400a853106c6 0x9e4123849101b2) (w 0x17c4436887f075e 0x2fa01cc00d1092 0xdb204ec185030e 0x159c04e825115be)) (q (w 0x117c1f280770a76 0x8dc44e88a906ae 0x4c420f8118813b 0x187430283c70c06) (w 0x9d2050c1cf0c66 0x28429d82bb040e 0x19e44b586f500ee 0x9440c2818705d2)))) (q (q (q (w 0x4cc04e863f0d3a 0x21cc407803910c6 0x25c440808b075e 0xc6411b814910fe) (w 0x3442483210636 0x5b408e8738813b 0x15c450871302ba 0x44c014806f0602)) (q (w 0x124400a837901b2 0x3413c82470152 0x170452781728143 0x1ce41558765028e) (w 0x27405e80a1026a 0x22042f8886d0632 0x212443f8279012e 0x15204ec829001a))) (q (q (w 0x28202ac94b0732 0xa402a8039017a 0x2a4248837901b2 0x17c4436847f048e) (w 0x21fc13c80971102 0xe6414800d1092 0x157c29d809f0c25 0x2860c284990aaa)) (q (w 0x5cc39c82ab1201 0x28412880bd026a 0x4cc1a4864105ee 0x1bd403b803910c6) (w 0x25ac30786591302 0x2741f486810cfa 0x20a41d78873046e 0x25c44088490116))))) (q (q (q (q (w 0x21fc0068279008a 0xd7c02540398fd6 0x9ec0598aa11022 0x98c1b0800f0226) (w 0x37c155814300ae 0x5a40b587390e26 0x9e423f80390eb6 0x1034022800d10fe)) (q (w 0xe6006887f04f2 0x11643f840d04f1 0x2a443180651499 0x1b2032c8730032) (w 0x218c389819f048e 0x25fc28b829b04d2 0x10f437b81b10022 0xde43ad888b057a))) (q (q (w 0x10b4439880f0226 0x37c2f8886d00ca 0x10e441d84410e72 0x212411b84571052) (w 0x236c57b4011801a 0x4402b87131116 0x3442484571052 0x1ce4016875b0fd6)) (q (w 0x16c42e285f90882 0x1e5410c401188fe 0x654188803b05da 0x1a1c1e380cc8077) (w 0x24422886790c32 0xcb40c182fb0ba6 0x13f428b848d0172 0x40c00c803b10c6)))) (q (q (q (w 0x4bc06f811306f2 0x16c4439880f0dca 0xf4c22c875b075e 0x2124436831f008e) (w 0x1b9200cc829001a 0x1bc07f8161023a 0x1d6c22780190077 0x66006884908b2)) (q (w 0x19611581010345 0x19403980750045 0x1961648153023e 0x162c0fa85770131) (w 0x2284165802280db 0xbc039800f00ea 0x40c032816300da 0x110439c80df0226))) (q (q (w 0x11643ad82c9089e 0x22042c5800d1092 0xb2422780190076 0x3442484590eb6) (w 0x6601c80111102 0x6600c800d064d 0x1574108853512bd 0x1841bc403b8abe)) (q (w 0x179c2a3804a80c3 0xf742b983cd006e 0xe3c024404b82e6 0xf2c1e680370016) (w 0xbc025847b07ba 0x44c030800d05b2 0x272c156400b81be 0x2a024c2d3006f))))))) (q (q (q (q (q (q (w 0x1c4c0308049000e 0xec113809f0012 0x110439c80df0226 0xd2417b805f087a) (w 0x19f432c89810a42 0x11c2ff831f06e2 0x2204439880f10da 0xebc23f842d0022)) (q (w 0xf4c00688491052 0x20418586de8017 0xde413b8141005e 0x20c05d404780ca) (w 0x35c08e802f11a6 0x11c089806f079a 0x37c2c5800d07c2 0xc0c05a8012808f))) (q (q (w 0x91c24884d11536 0x158c1de89c710c6 0x1b8c44e831907ca 0x5ac346868b11b2) (w 0x4e2c583af15ee 0x165403482470339 0x3c01782a70202 0x4c02e404986c2)) (q (w 0x37c08980490e26 0x3442484410e72 0x1ec00987128097 0xbc03a81470012) (w 0x1c02582c7055a 0x110439c80df0226 0x4e3ad800d1092 0x1244033808d0955)))) (q (q (q (w 0x271c0278863048e 0x1b8c44e83e50ac6 0x1c4c57b868d0d16 0x1d6c009830100ae) (w 0x110439c80df008e 0x3442488290016 0x20ea005c0111102 0x6400580118872)) (q (w 0x1034008400b8072 0x2e01c800b0023 0xf740a082a71131 0x4e08e83cd01ae) (w 0x6643f80870885 0xb74170822b0069 0x574212824e8073 0x16e4111854502ca))) (q (q (w 0x592023c491006a 0xb64524839f0736 0x15400a8039008e 0x124412380d90052) (w 0x15c049401584f2 0x12c41a1849a8073 0x1dc1f1856106b6 0x195c44985cd1432)) (q (w 0x9444e88a9070a 0x1a2c34782610d3e 0xe438988a30d1a 0x203c16c80350406) (w 0x22c23f80f110e6 0xebc00c888110fe 0x3e43ad80f51052 0x18ca01ac00d1092))))) (q (q (q (q (w 0x14ec302855f0a36 0x1a440d480251302 0x228c0b6826d0d1a 0x8ac03a87130046) (w 0x21cc407822706c2 0x44a01cc829075e 0x11e02b806301c6 0x94454853b06c9)) (q (w 0x5b4346868b0fea 0x79402387131146 0xe401a82b50052 0x9e4439880f0e72) (w 0x3ec07a83af0116 0x1d6c00a813310c6 0x22042f8886d01f2 0x3c443f88490032))) (q (q (w 0x56414800d08fe 0x35c00cc06f0225 0x1d6c00a82ab01be 0x9e4078884901f2) (w 0x2c3f5800d10fe 0x11040168738802b 0x962d8847f0bf2 0x44c03780570025)) (q (w 0x110441d873901be 0x3c400a80358872 0x3442484430016 0xac45f400b8016) (w 0x4419e800d1092 0xe14345400b8016 0x10fc21784850c62 0xebc22b8137091e)))) (q (q (q (w 0x10bc15d8026802b 0xa3400a8137087e 0x561d78457050e 0x2a401981731201) (w 0xde400c4027828e 0x26e2015c0df01ae 0x8c550821f06be 0x3c03d811304f6)) (q (w 0xa6a019c05706c2 0x3e430887130d16 0xac3ad82bd0066 0x37c0a38143004e) (w 0x21cc40780150e72 0x115c23f800b050a 0x17c4436829f1076 0x20a4440800d1092))) (q (q (w 0xfc06f8142802b 0xb741718739059e 0x21fc2fc8291004a 0x11fc0058285002a) (w 0x34424829f1076 0x238c51c40158fd6 0x21fc00582850b8a 0x99c01a4025802a)) (q (w 0x2c1488739050a 0x8ac03a8023023e 0x5414282c905b2 0x2c01282910e72) (w 0x1884044814c802b 0x1f40be86970ff2 0x454019871302d6 0x20ec06f8143028e)))))) (q (q (q (q (q (w 0x203c21c842d087a 0x116423f882910e6 0xa143f580f90eb6 0xa4439c828f0512) (w 0x543ad800b004a 0x114005c00d1092 0x440054015801a 0x102442b400b802a)) (q (w 0x20ea00ac00b0023 0x21fc39c8015088e 0x56005885700f2 0xa416a813906e9) (w 0x960b2815f009a 0x14401482d501a1 0x9e0298095005e 0x135c123805b10d9))) (q (q (w 0x14540ea80dd0766 0x59401282b50052 0x36c489810d004e 0x67c47c886c804b) (w 0x9e0428595048e 0x51c04080750039 0x9c1b0822b05ae 0x44c0788379032a)) (q (w 0x28fc0e0401d804a 0x55437386790ce2 0xbf428b8a4d0082 0x21cc40788630266) (w 0x960068849077e 0x121c11e806f0039 0x1674016800d1092 0x1e443f803d1102)))) (q (q (q (w 0x5e200ec00b10ae 0x55436086ef0312 0x145c02c8289051e 0x218c099802505fa) (w 0x1fac439880f003a 0x2124008883b077e 0xf4440859d001a 0x2c42b807910fe)) (q (w 0x7600588c5002a 0x2402e80750559 0x74209804300d6 0x215c00680150022) (w 0x9ac002c0050016 0x1c429181c68013 0xec0f5864b14ae 0xd2400f86610c62))) (q (q (w 0x1f7a005c521087a 0xc43f6400d8036 0x5604d80048023 0x6e002895d0802) (w 0xdf200ec4090041 0xf7c00e801f84d6 0x50a00dc0050036 0x1d40118747023e)) (q (w 0x8651a82d90456 0x2bdc3818037001d 0x1a4c00d84590fb6 0x1f6c50486d90042) (w 0x1400480df0fde 0x56c0098018801f 0x89406f808f00da 0x150c1158101058e))))) (q (q (q (q (w 0x12400381128027 0x116457b870300ae 0x1b6434980130e8e 0xf7c16387db1412) (w 0x1fbc06f80050036 0x1e004800f005e 0x1c39184410035 0xcf408540078012)) (q (w 0x1fc3f68009000e 0x240068009000a 0xb40014007800a 0x16442fc80050e46) (w 0x1403f85c508fe 0x1104004801b000e 0x243f6840d0036 0xff400a800500fe))) (q (q (w 0x6c2e8822c8007 0x5a003c0090006 0x6c00180070806 0xc940054003800a) (w 0x1f9c392842d075e 0x1a7c00187e5063e 0x1b3c49586d10dc6 0x1b5c4c086d90cb6)) (q (w 0x1f6c00e80050b26 0x241e9800305f2 0x140048011000a 0xe00487df081a) (w 0x8b2003c26b0021 0x7c2d880030012 0x140038003000a 0x5a003c4030007)))) (q (w 0x14001800707fa 0x1420087e0800b 0x80030012 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h20 h28 h44 h46 h56 h58 h59 h64 h76 h80 h91 h96 h108 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2507515 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4087,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1128,(R u108 (R u76 Z2256 76) 108),Z3322⟩,⟨⟨Z291,Z4166,Z291,Z291⟩,(R u85 Z1493 85),(R u46 Z2439 46),Z3724⟩,⟨(R u76 Z542 76),Z1728,(R Z2698 u120 120),Z3901⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1969 37),(R u121 Z2944 121),Z4000⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4106,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1170 85),(R u37 Z2290 37),Z3467⟩,⟨Z385,(R u96 Z1537 96),(R Z2567 u58 58),Z3778⟩,⟨Z648,Z1774,Z2770,Z3944⟩,⟨Z954,Z2009,(R u57 Z3117 57),(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4124,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 Z1268 121),(R u46 Z2345 46),Z3570⟩,⟨Z469,(R u96 Z1582 96),(R Z2619 u59 59),Z3827⟩,⟨(R (R Z719 u80 80) u110 110),Z1821,Z2849,Z3962⟩,⟨Z1031,(R u57 Z2070 57),(R (R Z3209 u110 110) u122 122),Z4038⟩⟩,⟨⟨⟨Z154,Z4143,Z154,Z154⟩,(R u28 Z1347 28),Z2399,Z3665⟩,⟨(R u76 Z499 76),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u56 Z2653 56),Z3873⟩,⟨(R Z773 u80 80),(R u101 Z1896 101),(R u57 Z2923 57),(R Z3981 u20 20)⟩,⟨(R u85 Z1073 85),Z2181,Z3260,(R Z4056 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4092,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1133 21),(R u108 (R u76 Z2262 76) 108),Z3328⟩,⟨Z308,Z1507,(R (R Z2485 u80 80) u110 110),Z3756⟩,⟨Z556,Z1737,(R u37 (R u21 Z2719 21) 37),Z3907⟩,⟨(R Z906 u20 20),(R u37 Z1974 37),(R u121 Z3028 121),Z4004⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4111,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1203 u20 20) u32 32),(R Z2325 u110 110),Z3506⟩,⟨(R Z405 u80 80),(R u96 Z1541 96),(R Z2588 u122 122),Z3784⟩,⟨(R Z668 u69 69),Z1788,Z2797,Z3949⟩,⟨Z968,Z2022,(R u121 Z3138 121),(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4130,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1288,(R u46 Z2349 46),Z3613⟩,⟨Z479,(R u96 Z1589 96),Z2640,Z3833⟩,⟨Z724,(R Z1843 u44 44),(R Z2854 u120 120),Z3967⟩,⟨(R Z1039 u92 92),(R u121 Z2093 121),(R (R Z3232 u59 59) u64 64),Z4042⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4148,(R u76 Z176 76),(R u76 Z176 76)⟩,(R Z1367 u59 59),Z2414,Z3680⟩,⟨Z503,(R u37 (R u1 Z1672 1) 37),Z2661,Z3877⟩,⟨Z781,Z1905,(R u57 Z2927 57),(R Z3985 u91 91)⟩,⟨(R u21 Z1078 21),(R (R Z2195 u44 44) u59 59),Z3291,(R Z4060 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4098,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1156 85),(R u108 Z2266 108),Z3341⟩,⟨Z334,Z1519,(R u121 Z2516 121),Z3761⟩,⟨(R u108 (R u76 Z606 76) 108),Z1758,(R u101 (R u85 Z2745 85) 101),Z3913⟩,⟨Z923,(R u101 Z1987 101),Z3052,Z4011⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4115,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u96 Z1222 96),(R u46 Z2335 46),Z3522⟩,⟨(R u65 Z440 65),Z1545,(R Z2593 u122 122),Z3791⟩,⟨(R u46 Z675 46),Z1808,Z2806,Z3953⟩,⟨(R Z983 u91 91),Z2029,Z3158,(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4134,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1313 u58 58),Z2383,Z3645⟩,⟨(R u76 Z488 76),(R u96 Z1634 96),Z2644,Z3859⟩,⟨Z750,Z1867,(R u56 Z2872 56),Z3971⟩,⟨(R u85 Z1060 85),Z2112,(R Z3237 u59 59),Z4047⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4153,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1458 21),Z2424,Z3710⟩,⟨Z512,(R u101 (R u65 Z1698 65) 101),Z2681,Z3883⟩,⟨Z830,(R u101 Z1932 101),(R u121 Z2936 121),Z3992⟩,⟨(R u85 Z1103 85),(R u108 Z2203 108),Z3302,Z4079⟩⟩⟩,⟨⟨⟨⟨Z35,Z4102,Z35,Z35⟩,(R u85 Z1166 85),(R u108 Z2270 108),Z3415⟩,⟨Z346,(R u96 Z1530 96),Z2560,Z3769⟩,⟨(R Z642 u5 5),Z1765,(R u56 Z2765 56),Z3940⟩,⟨Z929,(R u101 Z1997 101),(R (R Z3100 u92 92) u122 122),Z4015⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4119,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 Z1245 57),(R u46 Z2341 46),Z3546⟩,⟨(R u65 Z450 65),Z1569,Z2607,Z3820⟩,⟨Z702,Z1813,(R u56 Z2814 56),Z3958⟩,⟨Z1022,(R Z2062 u120 120),Z3199,(R Z4033 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4139,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1337 u92 92) u122 122),Z2389,Z3656⟩,⟨Z495,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u56 Z2648 56),Z3863⟩,⟨Z765,(R u101 Z1891 101),(R u56 Z2882 56),Z3976⟩,⟨(R u85 Z1065 85),(R u46 Z2135 46),Z3245,(R Z4052 u91 91)⟩⟩,⟨⟨⟨Z284,Z4159,Z284,Z284⟩,(R u85 Z1482 85),Z2429,Z3718⟩,⟨Z531,Z1723,Z2689,Z3896⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1941 101),(R u121 Z2940 121),Z3996⟩,⟨(R u85 Z1109 85),(R u108 Z2250 108),(R Z3311 u120 120),Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4088,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1129,(R u108 (R u76 Z2258 76) 108),Z3323⟩,⟨⟨Z293,Z4167,Z293,Z293⟩,Z1496,(R u46 Z2450 46),Z3746⟩,⟨(R u76 Z543 76),Z1729,Z2700,(R Z3902 u91 91)⟩,⟨Z883,(R u37 Z1970 37),(R (R u121 Z2945 121) u122 122),Z4001⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4107,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1171 85),(R u101 Z2316 101),Z3475⟩,⟨(R Z400 u80 80),(R u96 Z1538 96),Z2580,Z3780⟩,⟨Z654,Z1775,Z2771,(R Z3945 u91 91)⟩,⟨Z956,Z2011,(R u57 Z3118 57),(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4125,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u121 Z1271 121),(R u46 Z2346 46),Z3578⟩,⟨Z476,(R u96 Z1583 96),Z2621,Z3828⟩,⟨(R (R Z720 u80 80) u110 110),Z1822,Z2850,(R Z3963 u20 20)⟩,⟨Z1034,(R u57 Z2074 57),(R (R Z3210 u110 110) u122 122),Z4039⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4145,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u28 Z1349 28),Z2400,Z3666⟩,⟨(R u76 Z500 76),(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2655,Z3874⟩,⟨(R Z774 u80 80),(R u101 Z1898 101),(R u57 Z2924 57),(R Z3982 u20 20)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2191 u44 44) u59 59),Z3261,(R Z4057 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4093,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1140 21),(R u108 Z2263 108),Z3330⟩,⟨Z331,Z1510,Z2488,Z3758⟩,⟨(R Z564 u91 91),Z1754,(R u37 (R u21 Z2720 21) 37),Z3908⟩,⟨Z920,Z1983,(R u121 Z3036 121),Z4006⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4112,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u96 Z1213 96),(R u46 Z2330 46),Z3517⟩,⟨Z406,(R u96 Z1542 96),(R Z2589 u122 122),Z3786⟩,⟨(R Z669 u69 69),Z1791,Z2799,Z3950⟩,⟨Z969,(R u56 Z2023 56),(R u121 Z3143 121),(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4131,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1296,(R u46 Z2351 46),Z3620⟩,⟨(R Z480 u12 12),Z1595,Z2641,Z3835⟩,⟨Z730,(R Z1844 u44 44),(R Z2855 u120 120),Z3968⟩,⟨(R Z1040 u92 92),(R u121 Z2096 121),(R (R Z3233 u59 59) u64 64),Z4043⟩⟩,⟨⟨⟨Z177,Z4149,Z177,Z177⟩,(R u28 Z1398 28),Z2418,Z3686⟩,⟨Z504,(R u37 (R u1 Z1677 1) 37),(R u56 Z2664 56),Z3880⟩,⟨Z786,(R u46 (R u37 Z1910 37) 46),(R u57 Z2928 57),(R Z3986 u91 91)⟩,⟨(R u21 Z1080 21),(R u108 Z2198 108),(R u96 Z3294 96),(R Z4062 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4099,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1157 85),(R u108 (R u76 Z2267 76) 108),Z3403⟩,⟨Z335,Z1520,Z2537,Z3762⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z1760,(R u101 (R u85 Z2746 85) 101),Z3915⟩,⟨Z924,(R u101 Z1988 101),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4012⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4116,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u96 Z1225 96),(R u46 Z2336 46),Z3524⟩,⟨(R u65 Z443 65),Z1546,Z2594,Z3810⟩,⟨(R u46 Z681 46),Z1809,(R u56 Z2811 56),Z3954⟩,⟨(R Z988 u91 91),(R u56 Z2030 56),(R u46 Z3166 46),(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4135,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1319,Z2385,Z3652⟩,⟨(R u76 Z489 76),(R u96 Z1636 96),Z2645,Z3860⟩,⟨Z761,(R u37 (R Z1888 u5 5) 37),(R u56 Z2875 56),Z3972⟩,⟨(R u85 Z1061 85),Z2117,Z3239,Z4048⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4156,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u21 Z1462 21),Z2426,Z3712⟩,⟨Z525,(R u101 (R u65 Z1703 65) 101),Z2682,Z3884⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1935 101),(R u121 Z2937 121),Z3993⟩,⟨(R u85 Z1106 85),(R u108 Z2205 108),(R u96 Z3303 96),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4103,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1167 85),Z2276,Z3427⟩,⟨(R Z349 u69 69),Z1532,(R Z2562 u58 58),Z3773⟩,⟨(R Z643 u5 5),Z1770,(R u56 Z2766 56),Z3941⟩,⟨Z932,(R u101 Z1998 101),Z3105,Z4016⟩⟩,⟨⟨⟨Z87,Z4121,Z87,Z87⟩,(R u57 Z1248 57),(R u46 Z2342 46),Z3551⟩,⟨Z455,Z1571,(R Z2615 u59 59),Z3823⟩,⟨Z703,Z1814,(R u56 Z2815 56),Z3959⟩,⟨Z1025,(R Z2063 u120 120),(R (R Z3205 u110 110) u122 122),(R Z4034 u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4140,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1338 u92 92) u122 122),Z2390,Z3658⟩,⟨(R u76 Z496 76),(R u96 (R Z1654 u92 92) 96),Z2649,Z3864⟩,⟨Z768,(R u101 Z1892 101),(R (R u56 Z2883 56) u64 64),Z3978⟩,⟨(R u85 Z1066 85),(R (R Z2141 u44 44) u58 58),Z3247,(R Z4053 u91 91)⟩⟩,⟨⟨⟨Z287,Z4160,Z287,Z287⟩,(R u85 Z1487 85),Z2430,Z3719⟩,⟨Z532,Z1724,Z2693,Z3898⟩,⟨(R u85 (R u65 Z862 65) 85),Z1958,(R u121 Z2941 121),Z3997⟩,⟨(R u85 Z1110 85),(R u108 Z2252 108),Z3317,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4089,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1130 21),(R u108 (R u76 Z2259 76) 108),Z3325⟩,⟨(R Z296 u69 69),Z1500,(R (R Z2460 u44 44) u64 64),Z3749⟩,⟨(R u76 Z545 76),Z1732,(R u37 (R u21 Z2710 21) 37),Z3905⟩,⟨Z901,(R u37 Z1971 37),(R u121 Z3026 121),Z4002⟩⟩,⟨⟨⟨Z61,Z4108,Z61,Z61⟩,Z1180,(R u101 Z2317 101),Z3496⟩,⟨(R Z403 u80 80),(R u96 Z1539 96),Z2583,Z3782⟩,⟨Z656,Z1782,Z2778,Z3947⟩,⟨(R Z957 u20 20),Z2016,(R u121 Z3132 121),(R Z4022 u20 20)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4126,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u121 Z1280 121),(R u46 Z2347 46),Z3579⟩,⟨Z477,(R u96 Z1587 96),Z2630,Z3829⟩,⟨(R (R Z721 u80 80) u110 110),(R Z1839 u44 44),Z2851,Z3964⟩,⟨(R Z1036 u92 92),(R u57 Z2076 57),Z3211,Z4040⟩⟩,⟨⟨⟨Z173,Z4146,Z173,Z173⟩,Z1353,Z2401,Z3668⟩,⟨(R u76 Z501 76),Z1659,(R u56 Z2658 56),Z3875⟩,⟨(R Z775 u80 80),(R u101 Z1901 101),(R u57 Z2925 57),Z3983⟩,⟨Z1076,(R (R Z2193 u44 44) u59 59),Z3262,(R Z4058 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4094,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1142 21),(R u108 (R u76 Z2264 76) 108),Z3335⟩,⟨Z332,Z1517,(R u57 Z2490 57),Z3759⟩,⟨(R u108 (R u76 Z595 76) 108),Z1755,(R u101 (R u85 Z2736 85) 101),Z3909⟩,⟨Z921,(R u101 Z1985 101),(R u121 Z3037 121),Z4007⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4113,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u96 Z1216 96),(R u46 Z2332 46),Z3519⟩,⟨Z429,Z1543,(R Z2591 u122 122),Z3787⟩,⟨(R Z670 u69 69),Z1799,(R Z2802 u120 120),Z3951⟩,⟨Z972,(R u56 Z2025 56),(R u121 Z3144 121),(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4132,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u28 Z1299 28),(R u46 Z2354 46),Z3632⟩,⟨(R Z481 u12 12),Z1599,Z2642,Z3854⟩,⟨Z746,(R u108 Z1852 108),(R Z2856 u120 120),Z3969⟩,⟨(R Z1041 u92 92),(R u121 Z2100 121),(R (R Z3234 u59 59) u64 64),Z4044⟩⟩,⟨⟨⟨Z179,Z4151,Z179,Z179⟩,Z1447,Z2420,Z3707⟩,⟨Z505,(R u37 (R u1 Z1678 1) 37),Z2675,Z3881⟩,⟨Z792,(R u37 Z1911 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3990⟩,⟨(R u21 Z1081 21),(R u108 Z2201 108),(R u96 Z3297 96),(R Z4063 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1158 85),(R u108 (R u76 Z2268 76) 108),Z3410⟩,⟨Z343,(R u96 Z1527 96),Z2541,Z3763⟩,⟨Z618,Z1761,Z2753,Z3916⟩,⟨Z925,(R u101 Z1995 101),(R u108 Z3084 108),Z4013⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4117,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1235,(R u46 Z2339 46),Z3525⟩,⟨(R u65 Z446 65),Z1553,Z2598,Z3816⟩,⟨(R u46 Z684 46),Z1810,(R u56 Z2812 56),Z3955⟩,⟨Z1016,(R u56 Z2031 56),(R u46 Z3178 46),(R Z4031 u20 20)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4136,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1331,Z2387,Z3653⟩,⟨Z491,(R u96 Z1641 96),Z2646,Z3861⟩,⟨Z762,(R u101 Z1889 101),(R (R u56 Z2880 56) u64 64),Z3973⟩,⟨(R u85 Z1062 85),(R u46 Z2122 46),Z3240,Z4049⟩⟩,⟨⟨⟨Z190,Z4157,Z190,Z190⟩,(R u85 Z1475 85),Z2427,Z3713⟩,⟨Z528,(R u101 (R u65 Z1704 65) 101),Z2683,Z3885⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1937 101),(R u121 Z2938 121),Z3994⟩,⟨(R u85 Z1107 85),Z2214,(R u96 Z3306 96),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4104,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1168 85),(R u46 (R u37 Z2278 37) 46),Z3446⟩,⟨Z353,Z1533,(R Z2563 u58 58),Z3775⟩,⟨Z645,Z1771,(R u56 Z2767 56),Z3942⟩,⟨Z934,(R u101 Z1999 101),(R u57 Z3106 57),(R Z4017 u20 20)⟩⟩,⟨⟨⟨Z88,Z4122,Z88,Z88⟩,(R u57 Z1251 57),(R u46 Z2343 46),Z3560⟩,⟨Z459,Z1572,(R Z2616 u59 59),Z3824⟩,⟨Z705,Z1818,Z2823,Z3960⟩,⟨Z1027,Z2064,(R Z3206 u122 122),Z4036⟩⟩,⟨⟨⟨Z139,Z4141,Z139,Z139⟩,(R (R Z1340 u92 92) u122 122),Z2392,Z3661⟩,⟨(R u76 Z497 76),(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2650,Z3866⟩,⟨(R Z771 u80 80),(R u101 Z1894 101),(R (R u56 Z2884 56) u64 64),Z3979⟩,⟨(R u85 Z1068 85),(R (R Z2168 u110 110) u122 122),Z3258,(R Z4054 u91 91)⟩⟩,⟨⟨⟨Z288,Z4161,Z288,Z288⟩,(R u85 Z1488 85),Z2432,Z3721⟩,⟨(R Z533 u12 12),Z1726,(R Z2694 u120 120),Z3899⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1959 37),(R u121 Z2942 121),Z3998⟩,⟨(R u85 Z1111 85),(R u108 (R u76 Z2253 76) 108),Z3318,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4090,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1131 21),(R u108 Z2261 108),Z3327⟩,⟨Z300,Z1506,(R u108 Z2467 108),Z3752⟩,⟨(R u76 Z547 76),Z1734,(R u37 (R u21 Z2716 21) 37),Z3906⟩,⟨Z903,(R u37 Z1972 37),(R u121 Z3027 121),Z4003⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4109,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1182,(R u101 Z2320 101),Z3501⟩,⟨(R Z404 u80 80),(R u96 Z1540 96),Z2586,Z3783⟩,⟨Z657,Z1785,Z2796,Z3948⟩,⟨(R Z959 u20 20),(R u56 Z2017 56),(R u121 Z3137 121),(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4128,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1282 u91 91),(R u46 Z2348 46),Z3611⟩,⟨Z478,(R u96 Z1588 96),Z2636,Z3830⟩,⟨(R (R Z723 u80 80) u110 110),(R Z1842 u44 44),Z2852,(R Z3965 u91 91)⟩,⟨(R Z1037 u92 92),(R u57 Z2080 57),Z3225,Z4041⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4147,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1358,Z2406,Z3670⟩,⟨Z502,(R u37 (R u1 Z1666 1) 37),(R u56 Z2659 56),Z3876⟩,⟨Z779,(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57),Z3984⟩,⟨(R u21 Z1077 21),(R (R Z2194 u44 44) u59 59),Z3263,(R Z4059 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4097,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1144 21),(R u108 (R u76 Z2265 76) 108),Z3339⟩,⟨Z333,Z1518,Z2511,Z3760⟩,⟨(R u108 (R u76 Z600 76) 108),Z1756,(R u101 (R u85 Z2742 85) 101),Z3911⟩,⟨Z922,(R u101 Z1986 101),(R u121 Z3039 121),Z4008⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4114,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u96 Z1219 96),(R u46 Z2333 46),Z3521⟩,⟨(R u65 Z437 65),Z1544,(R Z2592 u122 122),Z3789⟩,⟨Z671,Z1801,(R Z2803 u120 120),Z3952⟩,⟨Z981,(R u56 Z2028 56),Z3155,(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4133,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1305,Z2382,Z3635⟩,⟨(R u76 Z486 76),(R Z1605 u91 91),Z2643,Z3858⟩,⟨Z747,(R u108 Z1861 108),(R u56 Z2862 56),Z3970⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2102 121),(R (R Z3236 u59 59) u64 64),Z4045⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4152,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1449 21),Z2421,Z3708⟩,⟨Z510,(R u101 (R u65 Z1692 65) 101),Z2677,Z3882⟩,⟨(R (R Z798 u12 12) u32 32),(R u46 (R u37 Z1913 37) 46),(R u121 Z2935 121),Z3991⟩,⟨(R u21 Z1085 21),(R u108 Z2202 108),(R u96 Z3300 96),(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4101,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1159 85),(R u108 (R u76 Z2269 76) 108),Z3412⟩,⟨Z344,(R u96 Z1529 96),Z2547,Z3764⟩,⟨Z619,Z1763,(R u56 Z2764 56),Z3917⟩,⟨Z927,(R u101 Z1996 101),(R u108 Z3095 108),Z4014⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4118,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 Z1239 57),(R u46 Z2340 46),Z3545⟩,⟨(R u65 Z449 65),Z1566,Z2606,Z3817⟩,⟨(R u46 Z687 46),Z1811,(R u56 Z2813 56),Z3956⟩,⟨Z1018,(R Z2058 u120 120),(R (R Z3180 u58 58) u64 64),(R Z4032 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4138,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1336 u92 92) u122 122),Z2388,Z3654⟩,⟨Z492,(R u96 Z1647 96),Z2647,Z3862⟩,⟨Z764,(R u101 Z1890 101),(R (R u56 Z2881 56) u64 64),Z3974⟩,⟨(R u85 Z1064 85),(R u46 Z2124 46),Z3242,(R Z4051 u91 91)⟩⟩,⟨⟨⟨Z258,Z4158,Z258,Z258⟩,(R u85 Z1481 85),Z2428,Z3716⟩,⟨Z530,Z1712,Z2688,Z3886⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1938 101),(R u121 Z2939 121),Z3995⟩,⟨(R u85 Z1108 85),Z2222,(R u96 Z3309 96),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4105,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1169 85),(R u46 (R u37 Z2285 37) 46),Z3449⟩,⟨Z370,Z1536,(R Z2565 u58 58),Z3776⟩,⟨Z647,Z1773,(R u56 Z2768 56),(R Z3943 u20 20)⟩,⟨Z936,(R u101 Z2000 101),(R u57 Z3112 57),(R (R Z4018 u20 20) u91 91)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4123,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1256,(R u46 Z2344 46),Z3563⟩,⟨Z466,(R Z1574 u32 32),(R Z2618 u59 59),Z3826⟩,⟨(R Z718 u80 80),Z1819,Z2832,Z3961⟩,⟨Z1028,(R u57 Z2067 57),(R (R Z3207 u110 110) u122 122),Z4037⟩⟩,⟨⟨⟨Z141,Z4142,Z141,Z141⟩,(R u28 Z1346 28),Z2394,Z3663⟩,⟨(R u76 Z498 76),(R u96 (R Z1656 u80 80) 96),(R u56 Z2652 56),Z3868⟩,⟨(R Z772 u80 80),(R u101 Z1895 101),(R (R u56 Z2885 56) u64 64),Z3980⟩,⟨(R u85 Z1069 85),Z2170,Z3259,(R Z4055 u91 91)⟩⟩,⟨⟨⟨Z290,Z4165,Z290,Z290⟩,(R u85 Z1490 85),Z2435,Z3722⟩,⟨(R u76 Z539 76),Z1727,(R Z2696 u120 120),(R Z3900 u20 20)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1960 37),(R u121 Z2943 121),Z3999⟩,⟨(R u85 Z1112 85),(R u108 Z2255 108),Z3321,Z4086⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
