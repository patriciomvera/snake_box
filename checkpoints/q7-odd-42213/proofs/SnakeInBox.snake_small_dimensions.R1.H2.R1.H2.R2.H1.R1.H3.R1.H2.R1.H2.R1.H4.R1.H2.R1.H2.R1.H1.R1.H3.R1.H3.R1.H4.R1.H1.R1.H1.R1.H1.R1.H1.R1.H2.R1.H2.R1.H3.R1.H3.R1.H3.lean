import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 57349) (lf 57349)) (lf 8412526040113556504708) (lf 11953940561512599404548) (lf 136904835916005)) (node (node (lf 40133315338245) (lf 125353990062096) (lf 40133315338245) (lf 40133315338245)) (lf 1532079) (lf 6376005711) (lf 132507192058031)) (node (node (lf 10403094675) (lf 131952670539816) (lf 10403094675) (lf 10403094675)) (lf 132503030833297) (lf 14497136790) (lf 16846119099)) (node (node (lf 1269907) (lf 139653010145376) (lf 1269907) (lf 1269907)) (lf 9224227824150620029082) (lf 1827023) (lf 3293455))) (node (node (node (lf 873787397950718084) (lf 3342673) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338443943) (lf 1035941177349128326) (lf 893035)) (node (node (lf 756688309476966532) (lf 123155503644696) (lf 756688309476966532) (lf 756688309476966532)) (lf 12684992677) (lf 8781650092566125265038) (lf 62129789829200)) (node (node (lf 12147925139) (lf 12214362166) (lf 12147925139) (lf 12147925139)) (lf 12550856883) (lf 6376087635) (lf 1153060608667254972)) (node (node (lf 990895282450497676) (lf 16643981419) (lf 990895282450497676) (lf 990895282450497676)) (lf 2072765) (lf 1013431976714764496) (lf 3178785))) (node (node (node (lf 13221601413) (lf 3342687) (lf 13221601413) (lf 13221601413)) (lf 22542538801160) (lf 12175328519692063703106) (lf 68726792429613)) (node (node (lf 9731956871) (lf 1597475) (lf 9731956871) (lf 9731956871)) (lf 4058562945784431820814) (lf 101553310987325458780586000) (lf 9445818464106941382832)) (node (node (lf 100615582834835) (lf 15301640259) (lf 100615582834835) (lf 100615582834835)) (lf 99517749035156) (lf 1567320846489067596) (lf 17249067261)) (node (lf 303139) (lf 1564847) (lf 59380406698020) (lf 3162411))) (node (node (node (lf 10134560903) (lf 3309935) (lf 10134560903) (lf 10134560903)) (lf 1044931881915941000) (lf 7315497029) (lf 1957999)) (node (node (lf 97316511015049) (lf 16107462768) (lf 97316511015049) (lf 97316511015049)) (lf 62125695672361) (lf 14832836805) (lf 17181909208)) (node (node (lf 18143619768341) (lf 15033172040) (lf 18143619768341) (lf 18143619768341)) (lf 100617260679318) (lf 69825498701915) (lf 3227907)) (node (lf 88253503491431971867082756) (lf 17181425852) (lf 61029808365607) (lf 3195197)))) (node (node (node (node (lf 286727) (lf 3293511) (lf 286727) (lf 286727)) (lf 30239321546759) (lf 1026932878448541828) (lf 136904835915945)) (node (node (lf 40133852274697) (lf 131951059927056) (lf 40133852274697) (lf 40133852274697)) (lf 1053944579064430754) (lf 7449862223) (lf 140203773452495)) (node (node (lf 12013756563) (lf 12080144436) (lf 12013756563) (lf 12013756563)) (lf 16174686353) (lf 1777817) (lf 68727732019261)) (node (node (lf 14698373275) (lf 131956697071716) (lf 14698373275) (lf 14698373275)) (lf 1423171021246464044) (lf 53332690051153) (lf 3277077))) (node (node (node (lf 4630585349) (lf 3293523) (lf 4630585349) (lf 4630585349)) (lf 100617059360903) (lf 44535120437257) (lf 1941739)) (node (node (lf 1207006484530069517) (lf 15771828248) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 15906218125) (lf 53331750412305) (lf 62129655382064)) (node (node (lf 10268876933) (lf 125356540198966) (lf 10268876933) (lf 10268876933)) (lf 1482805) (lf 14967087323) (lf 69827243532351)) (node (node (lf 12819062927) (lf 17046683755) (lf 12819062927) (lf 12819062927)) (lf 16980091053) (lf 1153045214430691536) (lf 3326241))) (node (node (node (lf 7231862348606289805445) (lf 3309923) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 92919941079177) (lf 1925325) (lf 139104396091621)) (node (node (lf 13892722831) (lf 1335368) (lf 13892722831) (lf 13892722831)) (lf 16040468655) (lf 132505178595473) (lf 1007667)) (node (node (lf 1253527) (lf 876611) (lf 1253527) (lf 1253527)) (lf 34638307680279) (lf 16980353243) (lf 17249067233)) (node (lf 1351843) (lf 140200551866551) (lf 128108474425509) (lf 3309867))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (lf 876589) (lf 14027432133) (lf 69826572574799)) (node (node (lf 936845489248256140) (lf 17046683683) (lf 936845489248256140) (lf 936845489248256140)) (lf 11216124826914660876304) (lf 14765719748) (lf 8523849851)) (node (node (lf 17593863946260) (lf 1925192) (lf 17593863946260) (lf 17593863946260)) (lf 4228358203) (lf 15101321435) (lf 3318163)) (node (lf 95119098552453) (lf 1597507) (lf 60480052543526) (lf 3326269)))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 1106053) (lf 1106053)) (lf 56628540203047) (lf 12027736546106405347394) (lf 136905372803241)) (node (node (lf 84122371432583) (lf 10200834072) (lf 84122371432583) (lf 84122371432583)) (lf 7315267629) (lf 16040730831) (lf 8855513644349823500462)) (node (node (lf 29138736029701) (lf 125356405981236) (lf 29138736029701) (lf 29138736029701)) (lf 3959857203) (lf 16711950553) (lf 68727664902204)) (node (node (lf 12684845197) (lf 15435915366) (lf 12684845197) (lf 12684845197)) (lf 16980091067) (lf 53332622934096) (lf 3227927))) (node (node (node (lf 4630814725) (lf 3277149) (lf 4630814725) (lf 4630814725)) (lf 6715398561535624495238) (lf 43985364615176) (lf 1941613)) (node (node (lf 13758505101) (lf 139648178307096) (lf 13758505101) (lf 13758505101)) (lf 4228259887) (lf 44535388905489) (lf 141303419347177)) (node (node (lf 1482901) (lf 131953610063926) (lf 1482901) (lf 1482901)) (lf 32988906012708) (lf 14967070875) (lf 69827176415294)) (node (node (lf 122056126677134) (lf 139654083887216) (lf 122056126677134) (lf 122056126677134)) (lf 1432179320012849198) (lf 15504023779) (lf 3309861))) (node (node (node (lf 2617319431) (lf 3244397) (lf 2617319431) (lf 2617319431)) (lf 128104984289445) (lf 1794243) (lf 139104396091565)) (node (node (lf 1187857) (lf 15302156388) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 132506252353681) (lf 2056419)) (node (node (lf 12282159251) (lf 16107044931) (lf 12282159251) (lf 12282159251)) (lf 34088551858198) (lf 16980386013) (lf 141303956250849)) (node (lf 1351717) (lf 17114325175) (lf 130307497435301) (lf 3244337))) (node (node (node (lf 13356032135) (lf 10939924496) (lf 13356032135) (lf 13356032135)) (lf 483363) (lf 14832738501) (lf 69826438094895)) (node (node (lf 1543675923) (lf 11274838056) (lf 1543675923) (lf 1543675923)) (lf 11879702673) (lf 120960776175764) (lf 8523833403)) (node (node (lf 84122707067016) (lf 17046683720) (lf 84122707067016) (lf 84122707067016)) (lf 4228341811) (lf 17114603743) (lf 3293449)) (node (lf 125905424130181) (lf 811075) (lf 128108608413863) (lf 3309887)))) (node (node (node (node (lf 1335431) (lf 3178833) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 15503843527) (lf 1117020816129425576)) (node (node (lf 92918464454789) (lf 100065759117336) (lf 92918464454789) (lf 92918464454789)) (lf 7315365933) (lf 13893165199) (lf 62129856946257)) (node (node (lf 99516071190675) (lf 131953475846196) (lf 99516071190675) (lf 99516071190675)) (lf 92484965266054652776169490) (lf 6376104027) (lf 1153060609606910172)) (node (node (lf 103364428988556) (lf 138553901154406) (lf 103364428988556) (lf 103364428988556)) (lf 1548469) (lf 53332488618016) (lf 3195163))) (node (node (node (lf 11074084997) (lf 3244383) (lf 11074084997) (lf 11074084997)) (lf 22542605918217) (lf 647235) (lf 68727060930637)) (node (node (lf 1215997189231337478) (lf 12080930868) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 3154436111) (lf 62128917192777) (lf 9445818464107210014928)) (node (node (lf 30238247673863) (lf 589891) (lf 30238247673863) (lf 30238247673863)) (lf 103915996995749) (lf 68725987057741) (lf 1153061709118423230)) (node (lf 53328528744465) (lf 17114325179) (lf 59930162520101) (lf 3227943))) (node (node (node (lf 2617434119) (lf 3211631) (lf 2617434119) (lf 2617434119)) (lf 1044931881915957412) (lf 5436448837) (lf 130307497500845)) (node (node (lf 2951623176328392572936) (lf 1925155) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 26941189333009) (lf 1080987069898670224) (lf 2039929)) (node (node (lf 1237127) (lf 16912449603) (lf 1237127) (lf 1237127)) (lf 100617327796375) (lf 1810637) (lf 9482770506747171700960)) (node (lf 55528894308389) (lf 17248542897) (lf 1062975421309026468) (lf 3162419))) (node (node (node (lf 40133315338247) (lf 9664225296) (lf 40133315338247) (lf 40133315338247)) (lf 1417379) (lf 14832738445) (lf 110621361578709332567638062)) (node (node (lf 3422740499) (lf 125355600674856) (lf 3422740499) (lf 3422740499)) (lf 97318390276241) (lf 14966907031) (lf 16980599003)) (node (node (lf 118757524668552) (lf 15772418144) (lf 118757524668552) (lf 118757524668552)) (lf 12819341499) (lf 17114587355) (lf 3293453)) (node (lf 6641602578041397330052) (lf 1613893) (lf 1044962122311188646) (lf 3195205))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 155653) (lf 155653)) (lf 1368103) (lf 15369609413) (lf 128108608659625)) (node (node (lf 22541666164741) (lf 126453501706256) (lf 22541666164741) (lf 22541666164741)) (lf 1925295) (lf 7449747535) (lf 140203907735759)) (node (node (lf 12013707411) (lf 138549740404776) (lf 12013707411) (lf 12013707411)) (lf 11879653521) (lf 14899789974) (lf 9372081034554964132026)) (node (node (lf 1532059) (lf 126459138850916) (lf 1532059) (lf 1532059)) (lf 1548349) (lf 2089183) (lf 3178773))) (node (node (node (lf 1089541) (lf 3162451) (lf 1089541) (lf 1089541)) (lf 100616656707719) (lf 44535120453701) (lf 909419)) (node (node (lf 756688309946753158) (lf 125354526933016) (lf 756688309946753158) (lf 756688309946753158)) (lf 11611185293) (lf 1712209) (lf 62129789829168)) (node (node (lf 10268876933) (lf 13087719478) (lf 10268876933) (lf 10268876933)) (lf 12282388627) (lf 8255168603) (lf 2089087)) (node (node (lf 120958896734348) (lf 16644923512) (lf 120958896734348) (lf 120958896734348)) (lf 12685058221) (lf 1153045214564942040) (lf 3211553))) (node (node (node (lf 11074183301) (lf 3162467) (lf 11074183301) (lf 11074183301)) (lf 26391030841352) (lf 1695949) (lf 110016382146554406048989228)) (node (node (lf 96216999387271) (lf 1335363) (lf 96216999387271) (lf 96216999387271)) (lf 11879702695) (lf 101553901283135817486237712) (lf 9445818463007429755056)) (node (node (lf 10268893331) (lf 15302418532) (lf 10268893331) (lf 10268893331)) (lf 846776247694688404) (lf 15101305051) (lf 141304358969569)) (node (lf 319523) (lf 17114325167) (lf 55531914428452) (lf 3195179))) (node (node (node (lf 11208302727) (lf 3342703) (lf 11208302727) (lf 11208302727)) (lf 385069) (lf 7315628109) (lf 69826572574823)) (node (node (lf 792713258540826760) (lf 16644333688) (lf 792713258540826760) (lf 792713258540826760)) (lf 62125695639569) (lf 14832836757) (lf 16712007896)) (node (node (lf 13745439023113) (lf 15301640264) (lf 13745439023113) (lf 13745439023113)) (lf 104465886920854) (lf 69825498701903) (lf 3252619)) (node (lf 88255274378863047984037892) (lf 140750240579760) (lf 56631493189671) (lf 3244349)))) (node (node (node (node (lf 548871) (lf 3342663) (lf 548871) (lf 548871)) (lf 56628540153895) (lf 1630279) (lf 136905372803301)) (node (node (lf 40134926016521) (lf 136349106503696) (lf 40134926016521) (lf 40134926016521)) (lf 1417261) (lf 4058707078566841466894) (lf 140203773452463)) (node (node (lf 801725406134829203) (lf 13087703092) (lf 801725406134829203) (lf 801725406134829203)) (lf 8855234388183685070992) (lf 16711950553) (lf 68727731888189)) (node (node (lf 12550627475) (lf 136354743648356) (lf 12550627475) (lf 12550627475)) (lf 1423205656064114732) (lf 53332690051105) (lf 3293461))) (node (node (node (lf 2483134469) (lf 3342675) (lf 2483134469) (lf 2483134469)) (lf 127005875364007) (lf 43985364631620) (lf 1958123)) (node (node (lf 1207006484530044932) (lf 131951596797976) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 8707709976289488437388) (lf 62127843434513) (lf 141303419363565)) (node (node (lf 12147957909) (lf 126456051843126) (lf 12147957909) (lf 12147957909)) (lf 33538661834789) (lf 16846135515) (lf 69826438225983)) (node (node (lf 14966546575) (lf 17047576702) (lf 14966546575) (lf 14966546575)) (lf 1564735) (lf 1859683) (lf 3178789))) (node (node (node (lf 1105927) (lf 3342691) (lf 1105927) (lf 1105927)) (lf 128104447402149) (lf 1695939) (lf 132507057823949)) (node (node (lf 11745222791) (lf 15033172003) (lf 11745222791) (lf 11745222791)) (lf 12819226791) (lf 132506252353741) (lf 811091)) (node (node (lf 100615582834823) (lf 1925187) (lf 100615582834823) (lf 100615582834823)) (lf 30239992635415) (lf 1810651) (lf 17249050873)) (node (lf 1368227) (lf 17114325179) (lf 125909316706469) (lf 3326251))) (node (node (node (lf 13355835527) (lf 3342715) (lf 13355835527) (lf 13355835527)) (lf 385059) (lf 14832771277) (lf 69826572574767)) (node (node (lf 936845489248256136) (lf 17046986878) (lf 936845489248256136) (lf 936845489248256136)) (lf 11879702697) (lf 14765719700) (lf 8389615707)) (node (node (lf 13745371906056) (lf 16107044936) (lf 13745371906056) (lf 13745371906056)) (lf 4094124083) (lf 140202833862875) (lf 3326211)) (node (lf 125905692598437) (lf 565315) (lf 495452590436827174) (lf 3211583)))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 1204357) (lf 1204357)) (lf 56628540137479) (lf 12027628456416746422278) (lf 1117024664621465828)) (node (node (lf 92918464454791) (lf 10939990040) (lf 92918464454791) (lf 92918464454791)) (lf 4094009381) (lf 14027448463) (lf 9372026984762365821102)) (node (node (lf 1243006692703223812) (lf 126455917625396) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 3557187603) (lf 15101272217) (lf 68727664771132)) (node (node (lf 14832328845) (lf 15772467302) (lf 14832328845) (lf 14832328845)) (lf 139100906021045) (lf 436900847076114464) (lf 3277079))) (node (node (node (lf 2508919334607006007301) (lf 3342685) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 8486285992611741450374) (lf 647245) (lf 68727060930661)) (node (node (lf 11610988677) (lf 11274616867) (lf 11610988677) (lf 11610988677)) (lf 3288719375) (lf 62128917192781) (lf 141303419347153)) (node (node (lf 12147925125) (lf 136351656640566) (lf 12147925125) (lf 12147925125)) (lf 32988906012692) (lf 1126021967399051418) (lf 69826371108926)) (node (node (lf 122058542629014) (lf 138555109113976) (lf 122058542629014) (lf 122058542629014)) (lf 1432213954964701230) (lf 8634112179769926238370) (lf 3326245))) (node (node (node (lf 4764803079) (lf 3309933) (lf 4764803079) (lf 4764803079)) (lf 128104447385737) (lf 1925339) (lf 132507057627309)) (node (node (lf 26940249612301) (lf 15435874339) (lf 26940249612301) (lf 26940249612301)) (lf 16040452239) (lf 1080987069898670284) (lf 2056371)) (node (node (lf 1237139) (lf 16107724912) (lf 1237139) (lf 1237139)) (lf 30239925518358) (lf 1843421) (lf 17249018097)) (node (lf 29140078370853) (lf 17114325167) (lf 1062977070778040516) (lf 3260721))) (node (node (node (lf 7305658333200028598407) (lf 92368640737296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 876603) (lf 15906480325) (lf 110621361578709332567834702)) (node (node (lf 1812111379) (lf 13087604776) (lf 1812111379) (lf 1812111379)) (lf 16174686383) (lf 14967054535) (lf 8255135803)) (node (node (lf 972861642219094152) (lf 125359358771296) (lf 972861642219094152) (lf 972861642219094152)) (lf 4228341787) (lf 1843423) (lf 3178765)) (node (lf 99517413499013) (lf 1614019) (lf 131407143297191) (lf 3326271)))) (node (node (node (node (lf 1597575) (lf 3211601) (lf 1597575) (lf 1597575)) (lf 88859811120685952352403462) (lf 13893165191) (lf 1117024664621465768)) (node (node (lf 92919001325701) (lf 10201096216) (lf 92919001325701) (lf 92919001325701)) (lf 11879686309) (lf 16040845519) (lf 62129856946225)) (node (node (lf 10268876947) (lf 136351522422836) (lf 10268876947) (lf 10268876947)) (lf 12282405043) (lf 6241869907) (lf 1153060609606910140)) (node (node (lf 120956615032972) (lf 139653412798566) (lf 120956615032972) (lf 120956615032972)) (lf 16980091061) (lf 123709890961617) (lf 3244315))) (node (node (node (lf 13221568645) (lf 3277151) (lf 13221568645) (lf 13221568645)) (lf 26940786663433) (lf 745551) (lf 68727060930605)) (node (node (lf 1216014781417381894) (lf 12214255651) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 7449468967) (lf 53331750363153) (lf 9445818464107210014896)) (node (node (lf 1252013892092182534) (lf 1597512) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 103915996881045) (lf 1567305453124927564) (lf 1153061708313116862)) (node (lf 158331889188880) (lf 12819292335) (lf 55531981545509) (lf 3260711))) (node (node (node (lf 4764917767) (lf 3244399) (lf 4764917767) (lf 4764917767)) (lf 8560081976655523119240) (lf 6241787981) (lf 8855504637150434525356)) (node (node (lf 2951695233922430500872) (lf 1335403) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 62125695688745) (lf 1080987069898653840) (lf 141303956185305)) (node (node (lf 1499287) (lf 16913031292) (lf 1499287) (lf 1499287)) (lf 105015642742935) (lf 2072797) (lf 3162371)) (node (lf 55528088969221) (lf 17248526513) (lf 1062977070777794724) (lf 3195187))) (node (node (node (lf 22541666164743) (lf 13087408144) (lf 22541666164743) (lf 22541666164743)) (lf 1532077) (lf 15906480269) (lf 110621361574202983892762670)) (node (node (lf 5570224147) (lf 126455112319016) (lf 5570224147) (lf 5570224147)) (lf 132503030833321) (lf 14899937478) (lf 16980598971)) (node (node (lf 1269787) (lf 131956428636256) (lf 1269787) (lf 1269787)) (lf 16845873339) (lf 1827035) (lf 3162383)) (node (lf 8412526040113757855906) (lf 55530505183301) (lf 1071984270166769830) (lf 3227973))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 286725) (lf 286725)) (lf 30239724216359) (lf 13758931077) (lf 136905372803303)) (node (node (lf 40133852209157) (lf 9664552976) (lf 40133852209157) (lf 40133852209157)) (lf 1532067) (lf 6375989319) (lf 140203907735727)) (node (node (lf 10403111059) (lf 139649252048936) (lf 10403111059) (lf 10403111059)) (lf 16174686377) (lf 1843417) (lf 2072701)) (node (node (lf 1794203) (lf 15301697636) (lf 1794203) (lf 1794203)) (lf 68723570860085) (lf 17114587343) (lf 3195157))) (node (node (node (lf 1409359877) (lf 3227987) (lf 1409359877) (lf 1409359877)) (lf 127005875314855) (lf 40136939708425) (lf 876643)) (node (node (lf 756688309946753156) (lf 126454038577176) (lf 756688309946753156) (lf 756688309946753156)) (lf 15906218149) (lf 53331750412361) (lf 508967238280806448)) (node (node (lf 1253525) (lf 12214403126) (lf 1253525) (lf 1253525)) (lf 12550824083) (lf 6376087579) (lf 69827243663455)) (node (node (lf 10403111055) (lf 16912449643) (lf 10403111055) (lf 10403111055)) (lf 139100905971885) (lf 1153045214564942032) (lf 3277089))) (node (node (node (lf 13221666949) (lf 3195235) (lf 13221666949) (lf 13221666949)) (lf 26391030824968) (lf 1679555) (lf 110016824881924623630434348)) (node (node (lf 113809185431687) (lf 1597603) (lf 113809185431687) (lf 113809185431687)) (lf 12819243183) (lf 132506252353743) (lf 1007715)) (node (node (lf 10268893319) (lf 15435874371) (lf 10268893319) (lf 10268893319)) (lf 103366241058964) (lf 139103322218715) (lf 17249067257)) (node (lf 417827) (lf 2089151) (lf 486444291670442020) (lf 3244331))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (lf 368675) (lf 6241755149) (lf 62129856897103)) (node (node (lf 936828446616682632) (lf 16912449571) (lf 936828446616682632) (lf 936828446616682632)) (lf 11215841098488869093392) (lf 14564237461) (lf 140754200363224)) (node (node (lf 18143619768329) (lf 15435874376) (lf 18143619768329) (lf 18143619768329)) (lf 855784546461073558) (lf 1576312652513886286) (lf 3260675)) (node (lf 88255274414894044026257412) (lf 17181425840) (lf 61029808136231) (lf 3277117)))) (node (node (node (node (lf 286739) (lf 3162443) (lf 286739) (lf 286739)) (lf 56627600613383) (lf 56630151028807) (lf 132506789388457)) (node (node (lf 40134926082057) (lf 138548129792016) (lf 40134926082057) (lf 40134926082057)) (lf 3288703013) (lf 14027448519) (lf 131407143362735)) (node (node (lf 1220629) (lf 12080185396) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 15101272217) (lf 68726792364093)) (node (node (lf 14698111123) (lf 138553766936676) (lf 14698111123) (lf 14698111123)) (lf 12685107381) (lf 53332689952801) (lf 3162391))) (node (node (node (lf 2483200005) (lf 3178845) (lf 2483200005) (lf 2483200005)) (lf 127005338427527) (lf 40136872591368) (lf 1925347)) (node (node (lf 9731940485) (lf 136349643374616) (lf 9731940485) (lf 9731940485)) (lf 1433647) (lf 53331750395977) (lf 132507192074417)) (node (node (lf 12147925125) (lf 12214689846) (lf 12147925125) (lf 12147925125)) (lf 29140480991253) (lf 14832853147) (lf 69827176546398)) (node (node (lf 14966841499) (lf 136355548954736) (lf 14966841499) (lf 14966841499)) (lf 69823216705591) (lf 6913040483) (lf 3195173))) (node (node (node (lf 1006706695) (lf 3178861) (lf 1006706695) (lf 1006706695)) (lf 97318121824393) (lf 1794255) (lf 132507057823917)) (node (node (lf 13892968591) (lf 15033720928) (lf 13892968591) (lf 13892968591)) (lf 11745419407) (lf 123709085556881) (lf 811059)) (node (node (lf 10268893319) (lf 1597547) (lf 10268893319) (lf 10268893319)) (lf 34638307581975) (lf 16980353243) (lf 17249050865)) (node (lf 1466531) (lf 12819292335) (lf 130307766132933) (lf 3178801))) (node (node (node (lf 11208417415) (lf 83572547584016) (lf 11208417415) (lf 11208417415)) (lf 483375) (lf 15906513101) (lf 69826438291535)) (node (node (lf 936845489248239752) (lf 98967321215016) (lf 936845489248239752) (lf 936845489248239752)) (lf 97318524493969) (lf 14497120404) (lf 8389615675)) (node (node (lf 17593863946248) (lf 16643981384) (lf 17593863946248) (lf 17593863946248)) (lf 4094124059) (lf 15101321435) (lf 3350935)) (node (lf 99517145063557) (lf 581699) (lf 56631426072614) (lf 3244351)))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 1335429) (lf 1335429)) (lf 88858040197222780681601030) (lf 12027736542807803314182) (lf 9150666052579048063144)) (node (node (lf 92919001325703) (lf 92369177608216) (lf 92919001325703) (lf 92919001325703)) (lf 3020201997) (lf 14966972615) (lf 9372022478413690945710)) (node (node (lf 1243022085866012676) (lf 12080472116) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 3959873587) (lf 16711884953) (lf 68726725247036)) (node (node (lf 14832607387) (lf 131956831289446) (lf 14832607387) (lf 14832607387)) (lf 16980091067) (lf 53332622934048) (lf 3293463))) (node (node (node (lf 9463472261) (lf 3162463) (lf 9463472261) (lf 9463472261)) (lf 1384489) (lf 630851) (lf 62129722662989)) (node (node (lf 13758472325) (lf 11275624488) (lf 13758472325) (lf 13758472325)) (lf 7449485359) (lf 53331750395921) (lf 141303419314385)) (node (node (lf 1237015) (lf 138550679928886) (lf 1237015) (lf 1237015)) (lf 29140413874196) (lf 1810525) (lf 1153061709118554334)) (node (node (lf 122058542629006) (lf 139654620758136) (lf 122058542629006) (lf 122058542629006)) (lf 12819325111) (lf 1876069) (lf 3162407))) (node (node (node (lf 1543626759) (lf 3342701) (lf 1543626759) (lf 1543626759)) (lf 128104984289417) (lf 1053962173398220994) (lf 139104127590605)) (node (node (lf 26940249612297) (lf 15436374118) (lf 26940249612297) (lf 26940249612297)) (lf 8781505959783715618958) (lf 1008921229322190992) (lf 1859763)) (node (node (lf 12282159251) (lf 16643981379) (lf 12282159251) (lf 12282159251)) (lf 34088551759894) (lf 15101305037) (lf 17249018081)) (node (lf 55528357437477) (lf 12819341489) (lf 1062977070778040484) (lf 3309873))) (node (node (node (lf 1122313) (lf 98965710602256) (lf 1122313) (lf 1122313)) (lf 10994736881380318609442) (lf 13758931085) (lf 110621361578709332567834670)) (node (node (lf 3422724115) (lf 11274879016) (lf 3422724115) (lf 3422724115)) (lf 132503030849681) (lf 14967054487) (lf 114248139091603012690067514)) (node (node (lf 118757524684948) (lf 126458870415456) (lf 118757524684948) (lf 118757524684948)) (lf 8254906427) (lf 15101321423) (lf 3195149)) (node (lf 125906229502117) (lf 1630403) (lf 1071984270166999238) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3244369) (lf 1335443) (lf 1335443)) (lf 100617059377319) (lf 127007486173319) (lf 1117024664621449384)) (node (node (lf 92919001391241) (lf 13087473688) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 14966972559) (lf 62129856716849)) (node (node (lf 12147925139) (lf 138550545711156) (lf 12147925139) (lf 12147925139)) (lf 12550840499) (lf 8255152219) (lf 1153060609606779068)) (node (node (lf 120958896783508) (lf 16107044971) (lf 120958896783508) (lf 120958896783508)) (lf 1548461) (lf 141302345474257) (lf 3277083))) (node (node (node (lf 10000375941) (lf 3293535) (lf 10000375941) (lf 10000375941)) (lf 26940786647049) (lf 745539) (lf 62129722466349)) (node (node (lf 1216014783430656015) (lf 12215148598) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 4228243471) (lf 62127843385361) (lf 8892402629997261095088)) (node (node (lf 1252030384766599174) (lf 15033172035) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 103366241173668) (lf 1567320846489067610) (lf 1148555359906676926)) (node (lf 158336117121040) (lf 1564855) (lf 59930162274341) (lf 3309863))) (node (node (node (lf 4765048839) (lf 3260783) (lf 4765048839) (lf 4765048839)) (lf 1044928033423917192) (lf 7315529805) (lf 9298240007368015970476)) (node (node (lf 2951695242168969035784) (lf 1925283) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 62125695688721) (lf 6107586579) (lf 140754200363224)) (node (node (lf 12282159239) (lf 17046683715) (lf 12282159239) (lf 12282159239)) (lf 104465887019174) (lf 16980353229) (lf 3187075)) (node (lf 55528894341157) (lf 12752224432) (lf 1892455) (lf 3227955))) (node (node (node (lf 40133852209159) (lf 9664266256) (lf 40133852209159) (lf 40133852209159)) (lf 1925293) (lf 1695823) (lf 140203907735783)) (node (node (lf 3025491222364862709779) (lf 11275165736) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11879686289) (lf 122060287819926) (lf 17114816731)) (node (node (lf 155035032051730) (lf 136354475212896) (lf 155035032051730) (lf 155035032051730)) (lf 12550824091) (lf 17114587355) (lf 3211535)) (node (lf 8412490009117514285188) (lf 55530236715013) (lf 1071983720075411622) (lf 3260741))))) (node (node (node (node (node (lf 155655) (lf 3227975) (lf 155655) (lf 155655)) (lf 56628003282983) (lf 15369543813) (lf 132506789404841)) (node (node (lf 22541666230281) (lf 15771762704) (lf 22541666230281) (lf 22541666230281)) (lf 1925307) (lf 7449731143) (lf 132507191861423)) (node (node (lf 12013723795) (lf 100067638165556) (lf 12013723795) (lf 12013723795)) (lf 132503030800529) (lf 2040025) (lf 68727732019293)) (node (node (lf 14698111123) (lf 15772450916) (lf 14698111123) (lf 14698111123)) (lf 68723570810925) (lf 1843297) (lf 3227925))) (node (node (node (lf 2483101701) (lf 3277139) (lf 2483101701) (lf 2483101701)) (lf 127004935774343) (lf 44535120453641) (lf 1007723)) (node (node (lf 1206988890464952324) (lf 10201423896) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 15906349229) (lf 62128917192783) (lf 62129789599792)) (node (node (lf 99516071190661) (lf 123157516910646) (lf 99516071190661) (lf 99516071190661)) (lf 6863008549520194945170) (lf 4501428942933745877018) (lf 69827243663423)) (node (node (lf 12819062935) (lf 16913358972) (lf 12819062935) (lf 12819062935)) (lf 16980091061) (lf 1153045214564909264) (lf 3293473))) (node (node (node (lf 13221798021) (lf 3228003) (lf 13221798021) (lf 13221798021)) (lf 97318121824421) (lf 1794253) (lf 110016824868412175078228012)) (node (node (lf 11745239183) (lf 589859) (lf 11745239183) (lf 11745239183)) (lf 11879702671) (lf 123709085573265) (lf 1007699)) (node (node (lf 12282175639) (lf 15436636262) (lf 12282175639) (lf 12282175639)) (lf 1499191) (lf 15101305051) (lf 17249067249)) (node (lf 811043) (lf 12819325111) (lf 59380406452260) (lf 3260715))) (node (node (node (lf 10134610055) (lf 3187075) (lf 10134610055) (lf 10134610055)) (lf 483373) (lf 3984911095072614285324) (lf 62129856897071)) (node (node (lf 7674638247921714299016) (lf 16912769148) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11216124826914795126800) (lf 14832672917) (lf 2056315)) (node (node (lf 18143619751945) (lf 876616) (lf 18143619751945) (lf 18143619751945)) (lf 1531963) (lf 1576329145188302926) (lf 3293443)) (node (lf 99517413531813) (lf 17181409456) (lf 60480052543558) (lf 3309885)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 30239724199943) (lf 56629748359175) (lf 136904835899561)) (node (node (lf 79791760605864921497911300) (lf 139647641436176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094042157) (lf 14966989007) (lf 9372026984762366017710)) (node (node (lf 29138736029715) (lf 123157382692916) (lf 29138736029715) (lf 29138736029715)) (lf 3691421747) (lf 16711884953) (lf 68727664902236)) (node (node (lf 10403094669) (lf 139653278580836) (lf 10403094669) (lf 10403094669)) (lf 1548475) (lf 53332555735073) (lf 3211543))) (node (node (node (lf 4630683653) (lf 3195229) (lf 4630683653) (lf 4630683653)) (lf 127005875298439) (lf 43985364631560) (lf 2056427)) (node (node (lf 11611021453) (lf 138548666662936) (lf 11611021453) (lf 11611021453)) (lf 3288719399) (lf 62127843418185) (lf 141303419363537)) (node (node (lf 1220741) (lf 15772074038) (lf 1220741) (lf 1220741)) (lf 33538661720085) (lf 16846151899) (lf 69827176546366)) (node (node (lf 104463940632718) (lf 138554572243056) (lf 104463940632718) (lf 104463940632718)) (lf 69823216672815) (lf 106993846205060452603936802) (lf 3227941))) (node (node (node (lf 1543577607) (lf 3195245) (lf 1543577607) (lf 1543577607)) (lf 128104984289447) (lf 1925327) (lf 139104396091597)) (node (node (lf 927837190414786694) (lf 15301640227) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452263) (lf 132505178579089) (lf 67076786634802)) (node (node (lf 12282175639) (lf 1925315) (lf 12282175639) (lf 12282175639)) (lf 34088551858214) (lf 15101305037) (lf 17249050849)) (node (lf 1859747) (lf 140200551833775) (lf 128108474179749) (lf 3211569))) (node (node (node (lf 13355901063) (lf 9663963152) (lf 13355901063) (lf 13355901063)) (lf 876591) (lf 14027432077) (lf 69826438291503)) (node (node (lf 1204243) (lf 100066832859176) (lf 1204243) (lf 1204243)) (lf 132503030849705) (lf 14765555860) (lf 8523833435)) (node (node (lf 17593863929864) (lf 16912449608) (lf 17593863929864) (lf 17593863929864)) (lf 8254890043) (lf 15101321423) (lf 3227913)) (node (lf 125906229469349) (lf 680003) (lf 60480052314150) (lf 3277119)))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (lf 88859811120685952419553314) (lf 12027736546106338197510) (lf 1080992019110461608)) (node (node (lf 84122371432581) (lf 98966247473176) (lf 84122371432581) (lf 84122371432581)) (lf 7315234853) (lf 16040714439) (lf 1974385)) (node (node (lf 10268876947) (lf 15772057652) (lf 10268876947) (lf 10268876947)) (lf 3691405331) (lf 1794139) (lf 141304224768237)) (node (node (lf 14832279693) (lf 136354877866086) (lf 14832279693) (lf 14832279693)) (lf 12685058221) (lf 53332622835744) (lf 3326231))) (node (node (node (lf 10000343173) (lf 3211615) (lf 10000343173) (lf 10000343173)) (lf 26940786663461) (lf 745549) (lf 62129722662957)) (node (node (lf 918828891648401540) (lf 12080021539) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243495) (lf 62127843418129) (lf 141303419314353)) (node (node (lf 30238247673875) (lf 139650191573046) (lf 30238247673875) (lf 30238247673875)) (lf 32988905898004) (lf 68725987057755) (lf 1153061709118554302)) (node (node (lf 122058542596238) (lf 139654889193596) (lf 122058542596238) (lf 122058542596238)) (lf 1564859) (lf 59930162520133) (lf 3211559))) (node (node (node (lf 2617368583) (lf 3162479) (lf 2617368583) (lf 2617368583)) (lf 792726454291169416) (lf 1679437) (lf 139104127590573)) (node (node (lf 44533509529617) (lf 876579) (lf 44533509529617) (lf 44533509529617)) (lf 1450033) (lf 1080978823360118928) (lf 16779067570)) (node (node (lf 12282159239) (lf 16644595832) (lf 12282159239) (lf 12282159239)) (lf 105015642841239) (lf 16980353229) (lf 17248952545)) (node (lf 29139809902597) (lf 17248542909) (lf 1044961022799544484) (lf 3326257))) (node (node (node (lf 13745036271623) (lf 100065222246416) (lf 13745036271623) (lf 13745036271623)) (lf 1433773) (lf 15906611405) (lf 110620845065368920025317422)) (node (node (lf 5570207763) (lf 123156577386536) (lf 5570207763) (lf 5570207763)) (lf 11879686313) (lf 14564253847) (lf 17114833147)) (node (node (lf 118757524684936) (lf 15033262176) (lf 118757524684936) (lf 118757524684936)) (lf 4501284810151336230938) (lf 17114603743) (lf 3260685)) (node (lf 125906229436549) (lf 1859779) (lf 1071984270166999206) (lf 3178821)))) (node (node (node (node (lf 1597587) (lf 3293521) (lf 1597587) (lf 1597587)) (lf 96218610196615) (lf 15503777927) (lf 1925227)) (node (node (lf 684626317392527492) (lf 10201137176) (lf 684626317392527492) (lf 684626317392527492)) (lf 15906250925) (lf 16040714383) (lf 62129722499121)) (node (node (lf 1220755) (lf 139650057355316) (lf 1220755) (lf 1220755)) (lf 12148170899) (lf 6241869851) (lf 1139548160517701820)) (node (node (lf 120958896783500) (lf 16108052592) (lf 120958896783500) (lf 120958896783500)) (lf 16980091053) (lf 9445746397716005191888) (lf 3293467))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (lf 26391030841380) (lf 876635) (lf 68726792429645)) (node (node (lf 1216014783430647814) (lf 548899) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 7449600047) (lf 62128917192721) (lf 9445818464107209818288)) (node (node (lf 10268893331) (lf 15033983072) (lf 10268893331) (lf 10268893331)) (lf 103366241173652) (lf 1567320846287716428) (lf 141304359002353)) (node (lf 1335331) (lf 17114325175) (lf 59380406698052) (lf 3326247))) (node (node (node (lf 2582715319200744800263) (lf 3285391) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 1044931881915957384) (lf 6241755205) (lf 9298226494919463764140)) (node (node (lf 97316511015053) (lf 16107044899) (lf 97316511015053) (lf 97316511015053)) (lf 26941055115281) (lf 1522266157645053970) (lf 17181909224)) (node (node (lf 1253401) (lf 17047249022) (lf 1253401) (lf 1253401)) (lf 104465887019158) (lf 1826911) (lf 3195139)) (node (lf 55528894275589) (lf 140750240579760) (lf 61029808365639) (lf 3178813))) (node (node (node (lf 40134925950983) (lf 123154966773776) (lf 40134925950983) (lf 40134925950983)) (lf 1433763) (lf 5436465223) (lf 132507192058063)) (node (node (lf 10134659219) (lf 15771959336) (lf 10134659219) (lf 10134659219)) (lf 16174686381) (lf 14899937430) (lf 17114816699)) (node (node (lf 155037179535378) (lf 138553498501216) (lf 155037179535378) (lf 155037179535378)) (lf 16845856923) (lf 17114587343) (lf 3244303)) (node (lf 8412526037914533249156) (lf 11953832472922519257092) (lf 132506789404901) (lf 3293509))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c7a37ac6270de9 0xc6c1af49b98ab6 0x4b40f683449377 0x26fe3748730937b) (w 0x270615082a30331 0xf0e1dc83c30511 0x2da4e1c6c70e61 0x15fc27d49c588ea)) (q (w 0x17b43668352938f 0xebc102834e9393 0x1eac3e281e304ea 0x1d6c3b0875d0ec6) (w 0x9341ee49cb801e 0x273636a85f6849b 0x5b24e7c6630e5d 0x1b241a849d18112))) (q (q (w 0x15d42b6845493a7 0x275e187835093ab 0x13fa4ecc6f70e31 0x217c3dd49db8292) (w 0x247432489108f77 0x1d544bf49dd9232 0xf0414449df8e96 0x16b42f349e1876e)) (q (w 0x1bdc3a0871c93c7 0x1d143a589b693cb 0x27a6434880e93cf 0x168a4f5c39b13c9) (w 0xf1439c49ed8e92 0x26cc3a089b493df 0xf441b149e793ce 0x27ce1e8835e93e3)))) (q (q (q (w 0x1c6a4fac57309fd 0x261c14449f78dee 0x27e60e481e703de 0x1e624fdc22700e5) (w 0x79c144479990d2 0x27fe3c7813a93fb 0xd3a500c2f70511 0xf9a15cc2bd0572)) (q (w 0xc3c19a4a03860a 0x281e3248720940b 0x1c6a3b4c7690f29 0x4ac48f47958da6) (w 0x1f2441f88149413 0xd82505c2750882 0x4840104a0d8446 0x284618283de941f))) (q (q (w 0x1f2a509c1e70689 0x5ca3e5c2750eda 0x88c1b14a15824a 0xf140db4a17877a) (w 0x286e191835e9433 0xa2250ec6cd0b85 0x160c4ed4a1f8df6 0x1e46432879093b7)) (q (w 0x156c2754a218fda 0x1e5e3b687969447 0x255e47189570041 0x28962ae864f0e41) (w 0xcfa513c1810041 0x28ae0988a29874e 0xa22514c31b1451 0x18cc45143c98792))))) (q (q (q (q (w 0x28be3188720945b 0x1cc2518c57309f9 0x1f2413a4a338dde 0x28d633187328f93) (w 0x1a5251bc1850361 0x61c2994a39892e 0x28f618283e49477 0x72c0e683611179)) (q (w 0x29061d083e6947f 0x1c52507c133141d 0xc3c1994a438c66 0x291e3748712948b) (w 0xcc2524c6e70e25 0x48c0bc4a4b83b2 0x293638086d68247 0xd3a527c6c90e25))) (q (q (w 0x12e42cb4a518756 0x11044f4885894a7 0xfe42154a558cee 0x296629a84e894af) (w 0x1cd252dc30f069d 0x4d40db4a5d8dee 0x2986045886c94bf 0x1f14531c8650ec1)) (q (w 0xa9432e4a65801e 0x982533c5d30bae 0x29a632e829f054a 0x8fa535c3a50511) (w 0x14d42774a6d83b2 0xe4e1c98a6a94df 0x2042535c40b0855 0x298e220800f14c6)))) (q (q (q (w 0x1cf2538c0310481 0x27f41a04a738da6 0x29d6101835293fb 0xcc253bc6330d51) (w 0x1b142e04a79861e 0x29f618d834094f7 0x29fe0c2854d0a65 0xa22540c0b101c9)) (q (w 0x170a1cac3950752 0x1db43b54a8383b2 0x1dcc433880c8ed7 0xa223b6c0ab0882) (w 0x4b45144a858642 0x2a2637c86d6950f 0x1662545c3b507c1 0x194c22a4a8d8972))) (q (q (w 0xfd436086bb091a 0x2a4628386dc951f 0x10ba549c6ff0511 0x2a5e0468a958972) (w 0x2a5a54cc08d085d 0xc3c1a94a9b8816 0x2a7e31d8710953b 0xf9c1f2839d13c1)) (q (w 0x2a8e09a816c9543 0x3a552c4bf0b2d 0x6ca3b0c7630ec2 0xe0c38947638306) (w 0x258c319896a954f 0x2aae043816c9553 0x218a556c08d0859 0x4d40b44aaf8f96)))))) (q (q (q (q (q (w 0x2ace230870e9563 0xd7a55ac4a30d79 0x2ade0e5822b150a 0x245a55cc31b0679) (w 0x8841444abb8636 0x2afe0c1819e957b 0x9d2560c30307b9 0x12ec2cc4a6594ca)) (q (w 0x7441fc85d69587 0x1bfc19286d6958b 0x2b2625c842a958f 0xd3a3e2c7c504e9) (w 0x1b142df4acb8d9a 0x20464088440959b 0x2b3e1d1838d0511 0x18bc369837b13f9))) (q (q (w 0x27f60c2853286f7 0xcfa568c6fd0afa 0xa8419f4ad38086 0x426084832695ab) (w 0x21f256bc0af0555 0xd0a56cc4b9097e 0x2244394adb861a 0x1b243984add811a)) (q (w 0x1d743ad800e95bf 0x1d760c081b28eb7 0xf72570c3bd07b9 0x18bc5494ae38706) (w 0x2b9609c816c9527 0x1cda573c18508a9 0x4440b74ae98dee 0x2bb629a84ea95d7)))) (q (q (q (w 0x101c2eb4aef821a 0x2bce1cc83dc95e3 0x90257ac08d02d9 0x141c3714af783b2) (w 0x67257dc5f115f3 0xfe45644afd8302 0x2c0605780e895ff 0x289a527ca4f0665)) (q (w 0x13840d1819d015a 0xc040744a2789ca 0x2c1625d85969607 0x13c2583ca9712dd) (w 0x2340b74b09880e 0x2c3608684ee9617 0x23457b4b0f8666 0x47c0c0810a9623))) (q (q (w 0x2c561e5873c9627 0x134a58bc5150dc5 0x2c6607180eb0162 0x10ba58dc1850339) (w 0x18cc3874b1d80ea 0xdfc1be86d6963f 0x18ec1c3871086ff 0x4d403a81709643)) (q (w 0x11044f488369647 0x1bfc58a49e98ace 0xb3616680ce962b 0x6dc0d9849915cd) (w 0x90a4eac3f513aa 0x18c42ea4ae7811a 0x2c9e36685c0964b 0x14443704b29866a))))) (q (q (q (q (w 0xf841788ace8a23 0x12f42174b2b87ca 0x2cbe331872c965b 0xa22598c7550a21) (w 0x15bc27d4b338d16 0xc6c5698ab8966b 0x2cde2b484fa95a7 0x21f259cc1550a01)) (q (w 0x2b3a59dc08d010e 0xa2259ec39b134e 0x176259fc38f073a 0x16b42f44b4187f2) (w 0x1fe643487f89687 0x7f419e4b459036 0x1a4a5a3c27b063a 0x19bc5054b49892e))) (q (q (w 0xfd45074b4b8cda 0x2d3610585ee941f 0x2d0a5a7c2030bd1 0x198c2f44b518cc6) (w 0xf9c1dd8b3e96a7 0x2cfc5454b5587ca 0x2d5417f82f30512 0x2d5e36285e69517)) (q (w 0x1cb25acc12b0681 0xbfc4f04b5b8dd2 0x169a5aec3e107ce 0x15bc2d34b5f8ae6) (w 0x151c2d14b61898a 0xb0c0a5823296c7 0x2d961ae835f0396 0x17f25b3c6330e21)))) (q (q (q (w 0x4d41b04b698816 0xdc0ba4b6b8406 0xec2764b6d82ee 0x2dc630086e296df) (w 0x10c25b9c6050dc9 0xb0c1f24b75897a 0x2dde1cb8acf13c2 0xf841f382fd13c1)) (q (w 0x2dee06382d496f3 0x2b3c5bb89e105e2 0xa225bbcb79072e 0xf9c1da83bb05fe) (w 0xed41444b7d87c2 0x2e060c1838096ff 0x170a5c1c50509fd 0xe41a24b8587f2))) (q (q (w 0x60c0ce4b87806e 0x2e2e38d89a69713 0x13b25c6c0650bf1 0x198c5ad4b8f8256) (w 0x2e4e1fc84309723 0x1c3a3b5c76b001d 0x17fc2fc4b958dd2 0x22c2184b978b62)) (q (w 0x2e6e11783609733 0x3aa5cec0c7036d 0xf3c1e44b9f8182 0x2e860fb83408793) (w 0xc6c4dd82cb06c1 0x2b5656a83408597 0x2e8e10183ab06c5 0xd8a5d2c6630d45))))))) (q (q (q (q (q (q (w 0x12f43544ba78586 0x2eae2d685ec9753 0x2eb631886e70e3d 0x2ebe43682e31155) (w 0x1cda5d8c3bf1375 0xb8c4d74bb39526 0x1a40714bb5911a 0xb8c43e4bb780c6)) (q (w 0x1b41ae4bb992d6 0x2ef62a884ea9777 0xf925dfc5b10be9 0xd8a5d3c3bb174e) (w 0x173438c4bc1877a 0x2f16374872e9787 0x1cec39c86851525 0xc6c0a389f2978f))) (q (q (w 0xa241e587389793 0xa8c0fe4bcb9526 0x1044e24bcd807e 0x1a603482cc938b) (w 0xc9a166c1c91799 0x18bc3814327839a 0x1a5631586948e07 0x1a3a348c62b0d21)) (q (w 0xfd4210468f8c56 0x16ce1fb85b28843 0x8c2204c3f30811 0x72c11942318396) (w 0x1a4e31586928467 0x197232dc6290cb5 0x18a432f465d8c52 0x7f60e481fc8cbf)))) (q (q (q (w 0x7fa0fcc1c903f1 0x72410041ff8392 0x7ee0e481fa8403 0x42251cc62b1471) (w 0x14245c7410986fa 0x2d263158b4886fb 0x1912323c6210c8d 0x188432146458c42)) (q (w 0x8560e182148c87 0x85a10dc1c30435 0x70c10c42178386 0xc660e283188433) (w 0x100226fc3ef09bd 0xfb4209440187d6 0x10561f684148827 0x104220bc3ed082d))) (q (q (w 0x7040f0441187da 0x19e6311867883c3 0x19ea1ffc3eb07fd 0x188c339467b8c46) (w 0x19d631186748ce7 0x16ba33bc6230ced 0x7040f145af8c4a 0x7960e081e483c7)) (q (w 0x2a3a50bc157142d 0x18a45344a8f84fa 0x2d1e1428b4694d3 0x289a5a5c6231695) (w 0x7044e54a2787e6 0x1d9e3b3800e9397 0x3a3afc75f001d 0x1f0413a400f8eca))))) (q (q (q (q (w 0x1f063e182748ecb 0xc6213ac7c704e9 0x1f6c18c47c38fba 0xc663ec83188f8f) (w 0x11023ecc80d0881 0x204c22047db901e 0x203640a84408fbb 0x137a220c8170881)) (q (w 0x209426f480f9052 0x205641384de9027 0x137a40bc82b09bd 0x211c2d744df9046) (w 0x209642585ae9047 0x16ba413c8450b5d 0x210c2d748299092 0x1bd643586f48b5f))) (q (q (w 0x1e323bdc8670ef5 0x219c3da478d90ce 0x200e43388028f6b 0x215a415c8671069) (w 0x219c3b2483590ce 0xc6643383188ecb 0x137a3ecc8670fb1 0x219c2d744df90ce)) (q (w 0x1dd643487748b5f 0x1eb23c2c8690f09 0x21a43f047ad90d2 0x20be434882e8fc3) (w 0x1d7a421c869109d 0x21a43e0475f90d2 0x1f1e43487c68f83 0x209a3edc8690fb5)))) (q (q (q (w 0x21943b7482790d2 0x1e1e43287868edf 0x1ee23d7c8650f5d 0x21943fd47b990ca) (w 0x201e43288068ff7 0x204a3e1c8650f85 0x2194411481390ca 0x211642f885c9047)) (q (w 0x1dda3fec85f0ff9 0x217c3e9477790be 0x3e42f800e8fa7 0x1f7213ac85f04e9) (w 0x20fc3b847dd90be 0x1de641f87788ee3 0x1e2a3c0c83f0f01 0x20fc3cf478b907e))) (q (q (w 0x1e9e41f87a68f3f 0x20223ffc83f0ffd 0x20fc40f4809907e 0x20f641f883c903f) (w 0x20323b3c83f0ecd 0x20fc407480d907e 0x1fce3fa87f2901f 0x1efa3d9c7f50f65)) (q (w 0x1fd43f447bf8fea 0x1ea63fa87a88fd3 0x823ebc7f50fad 0x112c01047f5929e) (w 0xfce1f980208897 0x8241fc8c10041 0xfa40104847929a 0xfd61fa802087d3)))))) (q (q (q (q (q (w 0x821fbc3f70041 0x11440104445888a 0x2126479802088a3 0x82425c9430041) (w 0x256c010484f9276 0x21764af802090af 0x8242fc9530041 0x251c01048659246)) (q (w 0x21a644e802090cf 0x82435c93f0041 0x21ec010489d9216 0x7e00f84548043) (w 0x115243dc8c508a9 0x6c22a4017802e 0x115646e887a8037 0x16ca3fac8dd0fe9))) (q (q (w 0x73408445b3839e 0x20fe0df883e8213 0xfa2423c8db108d 0x73c1fb43e99186) (w 0x20960e3882487ef 0x16ba414c1c71051 0x71c41345af838e 0x208e0e38822904f)) (q (w 0x212a424c8b51091 0x2324427484b91a2 0x215e4738856909f 0x217a42ec8eb10b9) (w 0x22f4432485f91c2 0x219e46a886690cb 0x21aa434c89310d1 0x22e444e486b919a)))) (q (q (q (w 0x86438802090f7 0x2ca2438cab706c5 0x18c42ec489d83b2 0x23160ec85c69183) (w 0x23560ec8a1d0661 0x23ce189831114c9 0x242e19b833303ae 0x5c00d801f12ad)) (q (w 0x8942fc49239346 0x24fe1fc84ec9277 0x250e08d81291091 0x282a4a3c6331751) (w 0x170c310829108c2 0x198c489494d8b82 0x7b41a0494f9232 0x256e11285f692a7))) (q (q (w 0x257e17180870489 0x13ba55bc3bb07c9 0x1b245254b2987f2 0x19843974bcd96ce) (w 0xc74021833c979f 0x1fdc1ff4b47968e 0x17042df87d903b6 0xd1416681a297a3)) (q (w 0x1704362870e97a7 0x2c9e593835097ab 0x16625ebc4b90861 0x7442e14bd98966) (w 0x1c7414f8a1e97b7 0x141c3704a1f8e42 0x81c1068a6497bb 0x2f8637b873897bf))))) (q (q (q (q (w 0xcfc02182a503f9 0x1c8438e86d3067a 0xc745a3833e97c7 0xbf41788288968f) (w 0x2f9e09b876097cb 0x3a25f4c3ab07b9 0xc544a64beb8946 0x7543e44bed8d9a)) (q (w 0xebc1a683ad047e 0x28ce2b08a3297df 0x2fc625384b30881 0x2fc45f9c6ef0e59) (w 0x2fde2c6869d17eb 0x196c5fcc6d30e3d 0xb3405780b10686 0x18d43504bfb8346))) (q (q (w 0x1584395880d17fb 0x1f245fb85910ac6 0xd525fbc3ad0f96 0x2fca5ffc16b0476) (w 0x1bc43e54bf38ac2 0x82c5a14c018e5e 0x2e0618e8b809807 0xd341214c058df6)) (q (w 0x4dc5314c0782da 0x14d4373871c9813 0x2992605c5910e62 0x188c3514c0d862a) (w 0x70411f4c0f8c42 0x15ec53f4c118386 0x54c0854a7f8df2 0x4740c0831f1827)))) (q (q (q (w 0x268c5f2888a982b 0x22f45f24c1791c6 0x212a60cc877125e 0x2fba60dc0ad182a) (w 0x20c03d81370ece 0x1e4a5f7cc0702d2 0x191a60ec13d001e 0x1daa60fc80d10a6)) (q (w 0xd42610c08300f6 0x1f2c3b58315026e 0x76c0ea8209040a 0xd42611c2450486) (w 0x308a612c137062e 0xd7a610cc251842 0xc6c611c15b077a 0x8fc5b58168984f))) (q (q (w 0x30a62dd86ce96d7 0x30ae1de83c5126d 0x2712616c0c1036d 0x68c2778bfb0552) (w 0x2fee2ad81310e3e 0x30be34b82350da6 0x4c40d182cd0685 0x8d46178c318ab6)) (q (w 0x2fec3698c30985f 0x160c1e28be097f7 0x3c3c44c318e82 0x309401681150272) (w 0x301c0b7816d048a 0x17040ed83fe9867 0x4345b54c358b7e 0x2dae55c833f03a2)))))))) (q (q (q (q (q (q (q (w 0x30de3ec882d0a7d 0xc6c5b54c398a32 0x30ee023840896d7 0x13bc36984730686) (w 0x4c461ec71d0e42 0x160c27d4c3f8ab6 0x310e10585ec9883 0x3116090813307d1)) (q (w 0x248a623c13109d5 0x179a624c5810af6 0x1aa2625c5ad0cc6 0x10c41228c4d8b7a) (w 0x30ba627c08d0972 0x2eb43964c2f874e 0xd3a628c6a1175b 0x8dc5f64c538d92))) (q (q (w 0x140c09a835506a2 0x9025f6c55f0ac6 0x7140e0835302ca 0x8246064c558386) (w 0x5c00d885c981b 0x1d045f04c579356 0x316e31886a098b3 0x38a62ec3c507c5)) (q (w 0x31860608c5f815e 0x233a631cc271251 0x31960e081c70b82 0xd4c5f3c13917cd) (w 0xc5c08a816a98cf 0x9040ed8c670692 0x74455c4c678f0e 0xfc44a089210b86)))) (q (q (q (w 0x4345374c6987d6 0x5bc2cc83f918d7 0x23425c8c6d8862 0x31c618f86d698df) (w 0x16fa639c6630d41 0x25044ac8c758c66 0x269263bc3eb07e2 0x31e631086270e22)) (q (w 0xe2263dc6e916cd 0xdbc3b28c7d8fbe 0xdbc3e58bf098ff 0x1c5438785990dd6) (w 0xf741df87589903 0x6940cc4c8387ce 0x11dc1554c8581c6 0x5c09681a303e6))) (q (q (w 0x60c4258c1b0512 0x30406480c7030a 0x261c46881b70366 0x319c1a741f3982a) (w 0x170411e82370f8a 0x321e36486c50dda 0x38a644c7d918f9 0x6641a181a50072)) (q (w 0x5644258c1b025a 0x1cf45f286d303e6 0x30544c388d1162a 0x7ce1e285830732) (w 0xda41d982750fdd 0x1a9c244859691a3 0x306e6078bf10882 0x2f4636286eb17a1))))) (q (q (q (q (w 0x15845fb8c010881 0x2fde31a869b0ac6 0x215c00b86890bf5 0x5642ac82030a96) (w 0x16f428184ef0482 0x2a5c218840b07f2 0x26dc30e896f011a 0x1a6c601899917ee)) (q (w 0xb8416d8c77046a 0x269c47289a5131a 0x24d460a81310d2e 0x2fde2c8855f184e) (w 0x17d42e085ad1331 0x2a5c1a1840b03a2 0x18744b786d10da6 0x1a5c11a83c50e7a))) (q (q (w 0x30060988399131a 0x1cac5f6840b160d 0x198460089b70ac2 0x16442af8bf70d42) (w 0x23944c682db18ee 0x25ba583cc27126a 0x2c42044bed8972 0x14d40d184ef015a)) (q (w 0xe640988bed160e 0x13aa583c697176a 0x31bc4b74bb5821a 0x189c63f4b07960e) (w 0xd0a5f6c7150e1e 0x10c41c189250636 0x1b140e8823d16ce 0x13bc1fc85bf0b8e)))) (q (q (q (w 0xf8a5fbc6330262 0x1042044c018756 0x31fe0d184ef08ea 0x32361c18c8b8262) (w 0x188c6438c8f96ce 0x14d42c78bf70d42 0xb843198c6517da 0x2c1c1948c7705b6)) (q (w 0x3246313870e97ef 0x2f446474c819902 0x324e2538633191f 0x32366498c8d18f1) (w 0x1a843118489191d 0x320429a85390b2e 0xb6c170863318ca 0x320429a8539191a))) (q (q (w 0x18cc6328bf718de 0x2c1c17082db18ee 0x1c4c37589e897ef 0xda43974c81948e) (w 0x323640689e90f92 0xd441aa802f1819 0x3094281813517fe 0x1c24646856111a2)) (q (w 0x10c420584851902 0x157c554808d152e 0x18e434f869b0b22 0xb6c34b832917da) (w 0x318c467898505c2 0x2aa429a8c8a9553 0x31bc4b14aa98732 0x2c1c5fb8aa897ff)))))) (q (q (q (q (q (w 0x25ba554cc2f18ee 0xffa583c98d189e 0x2fde12285c70106 0x19ec3e58369137d) (w 0x30341368388981b 0x30d42d68bf703aa 0x1f6c3f487f710b2 0x163c2c48c1b0fb2)) (q (w 0x2f445b3870f0a6e 0x1aa435184a70966 0x303c6088633189e 0x2fde18a86ce97a3) (w 0x309441487c9102a 0x158439587dd101a 0x1c244c786630cd6 0x19842448c8103e6))) (q (q (w 0x1a9c2c886390c76 0x6e44408c0f0d52 0x160427e41f398c6 0x12e429a81f28e13) (w 0x7ce1cc89631916 0x2ffa606c6ed0e25 0x30445838bd103e6 0x30bc63b83291552)) (q (w 0x2aa61e2873c83e7 0x2c1e0a9815912ad 0xfe44b6808d17ad 0xac415a872e97a3) (w 0x315461388ba97ff 0xac415a87329837 0x313e3a089f6985f 0xb9a5e7c6e7179d)))) (q (q (q (w 0x2f82134c26904de 0x1d3462786510786 0x323e086816e98ef 0x5b4649c0590481) (w 0x210c3e74c9580f6 0x117464bc2e70c8a 0x21343224c998522 0xa4422e8c9b8fb2)) (q (w 0x20c1204c9d8c42 0x326e3108c9a993f 0xf8a650c74d187d 0x32963288ca393c2) (w 0x329e1cd8ca117f5 0x322a654c40b085d 0x326a655c55b074e 0x314c5ff4cad8522))) (q (q (w 0x105a629c2b1055e 0x253412085ad00ba 0x314c1738267051a 0x15843ed87cf100a) (w 0x1d1c62e4caf890a 0x10bc1fd8cae98bb 0x1cb2658c58d0862 0x1b142d68cb38cee)) (q (w 0x99c146894d196b 0x1f6c3e7885905ce 0xb9c3b287cc996f 0x32ee01785c69973) (w 0x149c42c80f30ebe 0xd34365867702d6 0x9042e0820b0412 0x1cb41d68cb9051a))))) (q (q (q (q (w 0x326465b86ef1466 0x32c42c884ad094a 0x24d462e89b718a6 0x25bc0468399184e) (w 0x26bc4d288e512b2 0xb5c0f981b91956 0x1c6c5e786be9957 0xf8c1d589e10ca2)) (q (w 0x24bc45e89310e9a 0x130c3ec8818979f 0xd3a658c99d12a2 0x8dc65c8cb7875a) (w 0x16fc2e386cd051a 0x26746588cbd88b2 0x1f6c1f88c349963 0x32fe261881b0ff2))) (q (q (w 0x171c3668237069d 0x1f5c1344cc18b7e 0x11642618cbf1042 0x1d341f183ab1982) (w 0x314c64c8c651962 0x32c625182d7179e 0x32c265eccbd197d 0x1912658c39b184e)) (q (w 0xc5465b4cc38522 0x170c3b28237196f 0x22fc1f583f1109a 0x33163108c9b0c8a) (w 0xbc1ff876b1001 0x76c5314cc787d6 0x16fc2e3862507e2 0x4e46628c65198e)))) (q (q (q (w 0xc6c19f4a6381e2 0x298e2b08a62998b 0x33263ad87830229 0x330c65f86251869) (w 0x130c40d87f91086 0x5b411d8352997f 0x3336017816e9997 0x1d7c0ed80830b8e)) (q (w 0x1b3466581370272 0x210c6618c65186a 0x32fc40d843d0ff2 0x20dc2b34ccf8986) (w 0xe6c5e74cd18ebe 0x1d6c3e682e6979f 0x17041f583fd051a 0xff45564cd38b7e))) (q (q (w 0xfc42208caf0ed6 0x3c409c8cd30c4a 0x32fc046816f02da 0x314c64c85610902) (w 0x32bc2568cb0995f 0x2f3c6298c9918ca 0x158424084a305ae 0x298c4924cb1984e)) (q (w 0xb6425a816f02da 0x32c404384bb05be 0x24c2658c481184e 0x24dc49788bd18ee) (w 0xe6c2af8c27197f 0x9040ed876a99a7 0x9ac157885512ba 0xa4464c8645189e))))))) (q (q (q (q (q (q (w 0xfac5564cd58c62 0x1f4c1344cd787da 0x33662b389e91076 0x2b6e36781d115b5) (w 0xff46644cdb8b82 0x105c3b5880a99bb 0x33742e38aad03b6 0x14842918cdb0b5a)) (q (w 0x33546328cd719b2 0x5b408680f10272 0xca4667808d02de 0x2f82667c39b0902) (w 0x25ac4b883ab0e9a 0x116422e84ad1982 0x33062af8cd3199e 0x23244b48c7712e1))) (q (q (w 0x330406884bb1772 0x157c2cc839b1962 0x1e5c2204bb98b2a 0x32542e0813d0c4a) (w 0x32c631285c098ef 0x1f0e1b887c30f89 0x2ee2660c3fd0ebd 0x5b25dcccab03e6)) (q (w 0xb7c25a816f14c6 0x15842408cbd010e 0x12ec2568cae896b 0x309c49a8c53096a) (w 0x158464e88e5134a 0x1cba25ac9590902 0xe5c5e34a638cee 0xb5c3a383c507be)))) (q (q (q (w 0x55442b4c9d91ce 0x32744db4caf82ba 0x2ee425a855f135e 0x7cc65585990b2a) (w 0x2ee63eb8440896b 0xa3c310863f05ce 0x15842b1870f17fe 0x2bca64ec6e9148e)) (q (w 0xabc1aa4cab9856 0xdac3674cbd8562 0x22fc4a483f11972 0x32745ff828f07de) (w 0x1d824a4c6e9148e 0x5940b081390066 0xd4405485b70b72 0x1f441b587750d9e))) (q (q (w 0xb9c65c8c250f9e 0x90264ec29111a2 0x59409c800f03b6 0xe2461283550fca) (w 0x327413682b1055e 0x27a464086eb0a42 0x333e62a82910c7e 0x8dc669c2b1069d)) (q (w 0x2f5414786c9190e 0x137a643c7150e1e 0x1c4c64e88d1184a 0xb9c65c87cd0dda) (w 0x1f8a66ac63f0522 0x1c4c0ed83890ec2 0x59409c86c90482 0x309466cc355069e))))) (q (q (q (q (w 0x335413682b1055e 0x321c1488ccf0876 0x18846484c8798aa 0x25741cc8c5c9923) (w 0x25246558c8712a2 0x324416b83290372 0x4f40008114990f 0x1f643ee87830f26)) (q (w 0x5bc0b68c6901e2 0x32441948949010e 0xe0c2b085990902 0x1ba4387863f148e) (w 0x19dc2d686ce98d3 0x282c6468315199f 0x902646c80d10c2 0x323266dc1c30382))) (q (q (w 0x170a646c7dd102a 0x32341f783f115b6 0x3c409c8cdb198e 0x12ec0b7816d021a) (w 0x18fc6348949010e 0x1c3c5ff8383051e 0x7cc3748a470ac2 0x25262cc84811922)) (q (w 0x2b6e320828f0e29 0x4f45568c03082d 0x3c408a800107fa 0x130c046816f02da) (w 0x207c38786790c7e 0x1e143c68803106a 0x1f3c3e687d50dda 0x2b6c64882e71972)))) (q (q (q (w 0x1b3a33cc5990902 0x2ab4261881b0f8e 0x16f42dc8c1d00b6 0x5b412080f103b6) (w 0xe223e3c32902de 0x130c40d8c698fc2 0x105c5564c8d811a 0x1dac40e880b0986)) (q (w 0x16f409c8c030ec2 0x9043e3813703b6 0x14843878c8d02da 0xca44f48c810dd6) (w 0x31723e3c4811922 0x252c4a8895d159e 0x1afa3e3c7c71186 0x1d1c4a286310cfa))) (q (q (w 0x25444ae85eb0b7e 0x17ae1f683eb07e2 0x1c3a3e3c7c70b31 0x207631f8459159a) (w 0x9b415a82af0f8d 0xb5c1948679055a 0x321c2cc881d15b6 0x1f1e3ff87d48cf3)) (q (w 0x170c173808d07fe 0x7040e3826b19b6 0x207456d8679000a 0x130a33ccc870b32) (w 0x16e43674b45968a 0x25c462e896a991b 0x1bb4389838319bb 0x10f41c48c8099bf)))))) (q (q (q (q (q (w 0x1d9441e87df0ace 0x32441948cdf0f92 0x21c25d82d919b6 0x12044a4881d0cf2) (w 0xb5c0f98c870b32 0x32e216cc4b515b6 0x26fc61783691836 0x10ec66a443d948e)) (q (w 0x1f5440f84c30872 0x2b6c64882e717da 0x30942f58cd88873 0x9b415882b5055e) (w 0x170a2f5cadb05ae 0xd3c11b82091982 0x1f6c46886cb09ba 0x129466b8713193a))) (q (q (w 0x10e43e786ed062a 0x17ac1738bed1972 0x128c0dc8adb1922 0x10f46558c55103a) (w 0xb642ca85910372 0xca425a8c9115b6 0x17b216cc2d703e6 0xabc5a1443980b6)) (q (w 0x16b42e044b5856a 0x28fc59e83448bd7 0x121424485e68cf3 0x5bc04683fe903f) (w 0x25263b58cc91002 0x1daa56dc0831999 0x76c0b7816d01e2 0x16421c4b3d847a)))) (q (q (q (w 0xf1461f89b68873 0x2c9a60dc39907c6 0x99c148828d0766 0x32f43f687d105ce) (w 0x1b3464c85c08fdb 0x5b46658cbd047a 0x320622c83fe964f 0x171c643c45d1985)) (q (w 0x1dac42888011902 0x160c4db4c9d8ec2 0x23ac4d58ca29983 0x9ac64c8c649947) (w 0x33362d685be9987 0x335610d808d0481 0x327a65dc1db1975 0x213442a875b167a))) (q (q (w 0x33661cd8ab8993f 0x43433c4cdf934a 0x19e60b6816f026a 0x5c00d801f10c9) (w 0x32fc29484770afe 0x24bc1cd89e513ee 0x24c2670c935126e 0x452671c9350e9a)) (q (w 0x3c417387cf0f0a 0x19e40b6816f055a 0x744146823d03b6 0x118c64d4ce58652) (w 0x25364a685c104ce 0x326e22f84630b8d 0x99c673c3b10e5d 0x21845ff82e70cee))))) (q (q (q (q (w 0x203436287ef0fae 0x170431287dd0882 0x339464d8cad0bd6 0x1fbe2b185190b16) (w 0x33964ac874d12a1 0x15406c84650ed9 0x7440ed8cdf183a 0x32b463b476d81e2)) (q (w 0x336c078876d1936 0x21c16f816d02de 0x162428c85630fde 0x3dc26f42df8b16) (w 0x10ec29f476d8a36 0x1b3c2d686770866 0x1fbe41a816b0eda 0xdc43f781351375))) (q (q (w 0x20bc398872d0756 0x32e43e787cd0de2 0xa3411e8cdf05ce 0x1fbe61781d10382) (w 0xd92417c291192d 0x325e18d8c7782b6 0x1f3c1b980fd0ebd 0xffa674c2e71972)) (q (w 0xec43f58ceb8ff2 0x5946328ce904ce 0x234041807b02ce 0xeac64b82030482) (w 0x1b1436586250e62 0x20bc2e085c70d9a 0x7cc0dc87ef1936 0x120c66747ef985e)))) (q (q (q (w 0x1db4398872d0f86 0x1f3437880f1106a 0xb9c65c816d02de 0x744146823d19be) (w 0x32023e1cc2f0652 0x218c3fc87bf19aa 0x1cb4241867710b2 0x17042e386c515b6)) (q (w 0x330c3e18c950bd6 0x1f0e2cb8c2f1932 0x5b409a82cb0cf1 0x1b144a64679810e) (w 0xd941d58a330e62 0x19e40e882410406 0x12a40b68cdb026a 0x1fbc2cb87c3010e))) (q (q (w 0x338c18d82df185e 0x25360f98ce505b2 0x333e09c81370ebd 0x76c173816d0f9e) (w 0x33560e0828d047a 0x189456d8c091995 0x31942e085c70d9a 0x302664a8c9b195a)) (q (w 0x2fc06c84650155 0x1d7c3ad877d0ee6 0x33540b68139026e 0x704146823d03b6) (w 0x162428c85631812 0x319c1aa47738b16 0xb9c3e88237047a 0xb9c3e78ccf051a))))))))) (q (q (q (q (q (q (q (q (w 0x10ba633c28d03b6 0x1fe440483ff082e 0x32b633b885910c2 0x10bc41887fd07fd) (w 0x32b421d84870a7e 0x8ec104816b1976 0xd34120483186a6 0x1cc4396883102ca)) (q (w 0x17042e386cd0d8a 0x319c64d882f0bd6 0x314c0dc858f18aa 0x216c24186769063) (w 0x1b1456d87610e5a 0x17042e38c95026e 0x330c66a8b270bd6 0x30d2593cc531932))) (q (q (w 0x20044318c87196a 0x116c11b8b3d193e 0x30241a68a32967b 0x4dc59ecb3d0482) (w 0x12a40b68cdb0272 0x165c59380870976 0x253462987731062 0xb640f9832919ca)) (q (w 0x30261d583e0929b 0x1fbc49a839b1816 0x25340f983291062 0x1fbe16c858b0b1e) (w 0xfc421a882f0b7d 0x162c61787ef07d6 0x1fbe16c81f30372 0x24c41cd8ca50e41)))) (q (q (q (w 0xb7c49a892f117a 0x1dca16fc53505ae 0x1cc216fc2df18a6 0xe6c38e86e71802) (w 0xb5c59387c3126a 0x1c723b9c5970a6a 0xe6c3e1c3430da6 0x5bc0868679126a)) (q (w 0x32ec64e4679810e 0x21343c6813c905f 0x74464a882f190e 0x336c25d85350cf2) (w 0x21c0b6816f01e2 0x19e409c8b3c8cf3 0x5b40b78cdb01e2 0x1dcc04384bb0952))) (q (q (w 0x7cc16f8c2f0b2e 0xb7e3f7894d05b2 0x25642df839b145d 0x253416f83eb07e2) (w 0x1cb216fc2d90a6a 0x26c233cc6270c46 0xd4a3b9c7410e9a 0xb9c18a87cf199e)) (q (w 0x1d1c4db478d9972 0x5aa3b9c773135e 0x306a3f7c3530476 0x7cc16f877305ae) (w 0x20be23185be85bf 0x2664660867d0e75 0x170a418c9af136e 0x1b3418b808d198e))))) (q (q (q (q (w 0x3254665816d02d2 0x16b421c494d9936 0x2c9e2c1873c945f 0x137c3b680fb02d5) (w 0xda438885b90d9e 0x19e43e68cb906e2 0x6e42c582e7137e 0xa343748bff0a6e)) (q (w 0x16242548cb2967b 0x1f4c05582e701b2 0x1e0c3c488350eee 0x332408a8055145e) (w 0x2cf40b6816f01e2 0x14e4146823d03b6 0x2bca59ec6e917fe 0xb5c2c589bf0756))) (q (q (w 0x1ef43b4813c9817 0x2b6c2e185ad0436 0x5b40b780f11992 0x32543748bff0482) (w 0xffc32085c69837 0x30d63e687f705ce 0x158c2cb84830e59 0x319e3108cb098ab)) (q (w 0x3266320828f0e21 0x306c105834d14c5 0xb9c043824102da 0x1f643ed87cd10b2) (w 0x2cf46338c0b18aa 0x2ffc29b85390652 0x24e2531c6e91932 0x4c45944b3d99ae)))) (q (q (q (w 0x302e0e081c70b86 0x1f3c1398c6918f1 0x10c2139c2e70f1a 0x122c38884150b7a) (w 0x1f9440584410712 0x4e4007876b0d92 0x32f425a8c25069e 0x9bc15882b50566)) (q (w 0x162c655827304da 0xb5c19481b90b1e 0x298c29b85390e0a 0xa3429a8b3d1816) (w 0x9be0ed8237047a 0x1f644d48bb11259 0x3232139c0d90952 0x2b3438844a98e0e))) (q (q (w 0x10ba25ac3ff0952 0xc641c484b5094a 0xb9c134826d0fb2 0x1f4c3f180ab04e6) (w 0x15426f87fd0eee 0x1e243c3813900b6 0x3c408a8cc90f06 0x9bc0b6816f026a)) (q (w 0x298c29b85390652 0xa3429a8b3d1816 0x332211ec1db047a 0x11c1f9426981e2) (w 0x9ce16b8caa84df 0x8ec3668cd31869 0x1d6c0b785c3011a 0x8ee09b82691292)))))) (q (q (q (q (q (w 0xddc3e7879902fd 0xa443868cb905ce 0xabc1a5834d0d8a 0x2b6c12085c30b8e) (w 0x4dc633823b0106 0xc661cc8cdc8477 0xc6425ac4bb0861 0x21c0b7826915b6)) (q (w 0xca464a894d0476 0x2cf429b853905ae 0x326211dc5351816 0xc62383c64114f6) (w 0x1d7c054803307fa 0xabc17387cf0eea 0x58409b81390482 0x1052019c2d702ca))) (q (q (w 0x1c4424585b70862 0x234405c86750d9e 0x1db40b382090416 0xd443ed877b106a) (w 0x1f3c3e687ef06a6 0xb9c40386ed062a 0xcc65e87ed1972 0x6e42c7858b0e0e)) (q (w 0x8f463382730476 0x14dc59e8c0b14c6 0xb6429a82df0a72 0x82c09e403383e6) (w 0x201c01684170482 0x16c07882690f26 0x5b40b787dd1022 0x10c4216858f094a)))) (q (q (q (w 0x13bc1fc8963011a 0xca429c85370262 0xcc4a088cf130a 0x2344b140a98a6a) (w 0x8ee1cd8ca08173 0x263211ec07b15c9 0xcc4c480a90476 0x2b6c20040a983e6)) (q (w 0x102c04684ad085a 0x90211dc50312c6 0x107c2814273805a 0x3054105884b1306) (w 0x20c0b7802d0482 0x2504467876b0046 0xb6609b8135047a 0x4d416c88010475))) (q (q (w 0x20c664423b8abe 0x332c0b68169062e 0x8f42ca85990476 0x318c4a088cf0652) (w 0x7c00d884a8477 0x118422042d9802e 0x158c2b087d70862 0xa3c21e82e70b1a)) (q (w 0x26343748a470e1e 0x258c6538c53011a 0xe646318c5d131e 0xb5c11a823b0372) (w 0x2a44c48941130a 0x1c3a019c03303e6 0x20c12240a98c86 0x16413441db83b6))))) (q (q (q (q (w 0x3044121816d02de 0xb7e1cc8c8a8477 0xb7a18cc55f137d 0x4c427744158a6a) (w 0x9be0e4826e887b 0x249233ac55f09f9 0x19d23b6c75f026e 0x234438946758816)) (q (w 0x1f6c3e08c210de6 0x129420b88051016 0x16f431f842d0862 0x82c102820917da) (w 0x9140ea82431822 0x21da379cc91011a 0x30ac64b89310612 0x6e419486f31956))) (q (q (w 0x1bce04682430406 0x179433b8369155d 0x12943968731057e 0x16f421684310b1a) (w 0x1bcc52386e90e1e 0x7541218c111922 0x1cc2379c08d048a 0xc244d847778ac6)) (q (w 0x11645a2478d911e 0x335c11d47939902 0x1bac2b34799811a 0x86a3f1ca470e26) (w 0x1d7c1368369184a 0x19041f885ad0712 0x304411f8bd50b86 0x32aa3f6c7e103b6)))) (q (q (q (w 0x1db42b083551832 0xfbc36747ef8fb6 0xda45f685b90fde 0xd9c136836b0dda) (w 0x1fb40ea82390712 0x32440ed8c110652 0x2dac3f0808700f6 0x1ed441587e30706)) (q (w 0x1e4c261881b1032 0x165424081db010e 0x8ea3f0c599103a 0x1f8411dc3291272) (w 0x2f8441847e183b6 0x1b3c1d585ad12e2 0x1dcc07a8ce106a2 0x1584290852302d2))) (q (q (w 0x157c3af87db0eda 0x3d624084c31036 0x1db649a8ce3187d 0x58c09b8bef19a1) (w 0x1b3411c8353069e 0x10dc22e85bf0b8e 0x1e4c03d8c1101ea 0x3d60ed8481010e)) (q (w 0x1f8e31086250b7d 0x21dc65f8309179d 0x128c07a89351262 0x21c3c987e30abe) (w 0x3d65b581db0902 0x75440d88430c89 0x10d42df85c30986 0xe6c4b741d587e2))))))) (q (q (q (q (q (q (w 0x21c3c981d501ea 0x1cba07ac48103b6 0x76c11d41d58de2 0x16642ca87e101ea) (w 0x7cc19481db0f32 0x27da07ac4150066 0x3a20edc3a50ca2 0x13240d8823b8326)) (q (w 0x564060801b0b02 0x32426480e8874b 0x213c0568017086b 0x152c1848969074a) (w 0x21f44b58c150ab2 0x106425044c38372 0x160406484c90cfe 0xe9442b80170f27))) (q (q (w 0x156c60a89a71332 0x1e66184854b0ab2 0x26ba3f0c55b1119 0x1e643f047e397f6) (w 0x1db410587e30372 0x90c37981d11572 0x130c0468cd7048a 0x105416f80f50732)) (q (w 0x3d601981f3046a 0xf145e382ff07c5 0x2e461944158e8e 0xca41cc8b6b1252) (w 0x190a05cc941119e 0x19da261c80d10a6 0x5c42546f390c6 0x261c2a58559074a)))) (q (q (q (w 0x82c4c182df0f26 0xc244b1808d0486 0x6e44408c1518c6 0xcc07a89890172) (w 0x158c61b403383e6 0x8ac2fb40b98a32 0x1cfc0ed40f58d02 0xe960988bd283e7)) (q (w 0x10c239fc3bb07bd 0x1e661fc876d811a 0x1c7a3f0c40b0a05 0x312427e47e38df6) (w 0xf0c5e347ed960e 0xf0c5d947ef8e8e 0x1ff63a382ff05e6 0x170a40cc4190bf9))) (q (q (w 0x82c120481b8b5a 0x20c622b89229057 0xf8a421c45d0e1d 0x11c420449498612) (w 0x25c24a6c4eb09da 0x1bec38d4a63948e 0x2ae456981fc94f7 0x2b3600d826e955f)) (q (w 0x2f1a56dc0170811 0x15844064b4587a6 0x15844084b6b8ac6 0x28cc4084bb38ac6) (w 0x2f4e2528596979f 0x2fbe4d5801f18ad 0x25725fdc50709d5 0x56c4f94c0b8b06))))) (q (q (q (q (w 0x306e24684d29833 0x2ddc59582d1159d 0xbcc1444b2b96f2 0x72419e4b7785fe) (w 0x76c1e14c21839a 0x30ce402841683b7 0x140261ac1350fc1 0x315e0ac8c3f883e)) (q (w 0x11c631c3990689 0x13b45fd84710812 0xce01985070262 0xf9a634c5830fdd) (w 0x11642df4c818612 0x32660988342992b 0x13ea64ec6eb0e1d 0x2a2422a4c9f8b02))) (q (q (w 0x2a261fb83f5039a 0x17e42fa82cf0461 0x16ce31685b29943 0x2974652c2d10d21) (w 0x14ac3814ca797c2 0x32b60ac885c9957 0x27a2658c0b10345 0x31c0744cb3895a)) (q (w 0x2b3c19f4cb585ea 0x3040714cbb8262 0x139e2738342997f 0x12d2660c4910d25) (w 0x12142cb4cc38112 0x333e252842b1997 0x33461fd863f0b7d 0x10aa669c4730811)))) (q (q (q (w 0x10aa66ac3ed07d6 0x10342154cdd890a 0x165a670c4a519bf 0x174209481f903e) (w 0x33a6109835299c7 0x1f243e2876717ce 0x120c23f85e699db 0x24e240fc81f19df)) (q (w 0x33c61f683eb0856 0xd6075803501d1 0x782679c57909f5 0x19842f441e1852e) (w 0x1c4c37386c50e7a 0x33de24b842099eb 0x2c1267cc50f0dc1 0x17442774cfb8372))) (q (q (w 0x33fe3a186e099fb 0x392680c11b02e9 0x18cc3514197832e 0x341632487189a07) (w 0xe441ca8b77156d 0x18c1194ab796fa 0x341e01d8b8e96fb 0x1082684c67d0ff9)) (q (w 0x18c5c64d0b80ca 0x34361fc8b8e971b 0x16fa687c7450dc1 0x53c27f4d118c62) (w 0x2ba63a08ae89a27 0x6ba55bc74d156d 0x1d2c3704d15818e 0x34660a785009a2f)))))) (q (q (q (q (q (w 0x166268dc55f0b21 0x12542104d1d897e 0x348628084ff1a3f 0x1994691c40d0bcd) (w 0x11c2e781fc9a4b 0x34a632b871e9a4f 0x2e52695c39d07b9 0x2bec2fb4d2d8c66)) (q (w 0x16c42ea4afb8bea 0xc6c5dd89ba9a5f 0x34c603682329777 0xe3e1c78be51541) (w 0x2f72699c2d70d45 0xa7c1ef4d358e96 0x34e62d68c749a6f 0x2de269dcbb905c9))) (q (q (w 0x2f941ee438f871e 0xe401f80e29a7b 0x2dd60448b749a7f 0x14026a0c12d1741) (w 0x55c1b04d4382ba 0x70c0e2834e9a8b 0x257437489589a8f 0x35262d187490e9e)) (q (w 0x13aa6a5c50709fd 0x21e2022c4e9008a 0x1d4044825f0606 0xcfc18f826e9a9b) (w 0xe646a7c4ef068a 0x4041f44d518262 0xfbc18786ce9aa7 0x4a46a94d5587e2)))) (q (q (q (w 0xfbc6a486ce9aa7 0xfb45644d4987e2 0xe8438e4d5787d6 0x356e4ac8ce51ab3) (w 0x357637489ef12b9 0xfa26afcd571271 0x1b3a080c101025e 0x357c4a84d618dd2)) (q (w 0x35962e189409ac7 0x2fda6b3c1ef0689 0x14244ed4d6986de 0x35ae25185a093b7) (w 0xfac1f680750859 0x1d421689389adb 0x35c612385f69adf 0xfac1f68d6f02e1))) (q (q (w 0x5245b64105820a 0x354c08283e90a12 0x354e6b68938820b 0x35be1f583ed0859) (w 0x35ce1f883eb1505 0x23c26bac3a10e41 0xfac2e14d77967a 0x7bc6bb4d7987e2)) (q (w 0x7446b281051136 0x311463183f107d6 0x1bdc1cf871a820b 0x1b9c6ad4d658cae) (w 0x141449e86cf1abe 0x1c142ad810109d6 0x40618783f107de 0x1d1c6bdcc0b1ab9))))) (q (q (q (q (w 0x358c374895d0dce 0x1d242b88d5c9afb 0x1ba44ae8d7d127a 0xfc41f786cf0dce) (w 0x2424187810112b2 0x27d2080c921020a 0x12542804105826a 0x156c5fd49f589fe)) (q (w 0x13ac23884ec9afb 0x360633085e69aff 0x1126c1c5530b45 0x1bc27f4d858aa6) (w 0x106c27e4d8789f6 0x141c6c34d8982b2 0x1d4183825a9b17 0x363e0ac85029b1b))) (q (q (w 0x14026c8c6490ba9 0x329439c4d9380da 0x6e45524ca58e6a 0x25162f68944954b) (w 0x12ec43c8093173d 0x25441828cd50946 0x24e466b8d5711e2 0x365620d8502973f)) (q (w 0x365e0808b9f1135 0x366628481251445 0x357e3828d5f19c9 0x366e284812b02e9) (w 0x24226cec9e107b9 0x25643748d551b36 0x276c4ae814d1abe 0x357e49081011b2e)))) (q (q (q (w 0x35543748d9912b1 0x25740a68d9b1212 0x365e490810113b6 0x2cac43c84bb19a9) (w 0x1cea595c94b1186 0x2cac49c46838d06 0x2cf659e889a9657 0x35ea66ac4a30b21)) (q (w 0x3b26bdcd5b0dd2 0x14d42c884a30326 0x21e418280931af6 0x24e46ab8cfb12a2) (w 0x35543738b3d11e2 0x21e644d8b2b1212 0x24e46ab855b1ab5 0x35543738d5d12b2))) (q (q (w 0x2cac4844b3d8abe 0x1b5a43cc879167a 0x21e40804b2b861a 0x21e64908d5f1b2e) (w 0x6c678854f1ad5 0x252c28284fd0836 0x285259ec1590ae6 0x356e0a68cf19ada)) (q (w 0x2cf26aec55309d5 0x21e449e8101030a 0x21e62a985a48203 0x50c08c831f0215) (w 0x29ee3248a7a967b 0x175a6afc2a90cb9 0x14146ae4d6d8b62 0x356e6ad83e89af7)))))))) (q (q (q (q (q (q (q (w 0x35226cbc1311af5 0x14142a9830f0ae6 0x35266cb89091242 0x35826cdcd8707e9) (w 0x13a26b0c3f107de 0x2c40cf4d9f88d2 0xfc41f685e69b43 0x3696153865c9b47)) (q (w 0x368a6d3c6090dc5 0x11ac6cf4da38cc6 0x36a60928bfa9b3f 0x133c6d5c0b101d9) (w 0x1c8468889409b5b 0xfc41f5855b140e 0x1a5c4ac8ce50742 0x9dc60587ee99cb))) (q (q (w 0x2cfc4ae894b1186 0x10526d7c94b1186 0x36bc4ae88c31816 0xe645018d769817) (w 0x302c3748d551212 0x24f2605c92119ca 0x23c25cfcd49173e 0xfa449c8cd712a6)) (q (w 0xc345cf8c451826 0x1ba46aa86cf1212 0x3394605874712ba 0x248408083f107de) (w 0x302e0868a44973f 0x352449e8b9f1ac5 0x101c6ad8938973f 0xdf40808b3d0a12)))) (q (q (q (w 0x5ca080cb9f1136 0x2cf65cf889b0292 0x2cf4672c03b0811 0x14241be8d7f0202) (w 0x4065cf889b0256 0x17da59ec42109f5 0x276c44d4d498462 0xc3c6b0895d173e)) (q (w 0x256449081011212 0x2e7c6cc889a8203 0x49427641018202 0x256609281749243) (w 0x13b25cfccf11271 0x15442744cf18a12 0x34660328d189ab7 0x4040a78509173d))) (q (q (w 0x35862b88734973f 0x25120c3c1870215 0xfc41f68203044a 0x62c1c049458202) (w 0x358e0f78a7c8703 0x335e5cf8cd71135 0x25443068d4d1add 0x2514282893d1aae)) (q (w 0x2e7c44d8cd711e2 0x5741b14d4d9272 0x31141dd82291adf 0x74455c8341159e) (w 0x252c461831b1af2 0x95a622c9410202 0x24f26a9c3051aa6 0x35de49c8d570a0a))))) (q (q (q (q (w 0x25146bc81d11aa5 0x35cc4788d7712a2 0x35344a08c451212 0xf2e1e58b809283) (w 0x251620f80c113f5 0xcf24fdc2c90d25 0x28025c0c1ef063a 0xbbc12f4a0185d6)) (q (w 0x14642204c458442 0xebc5054d4d88c6 0x11c0fc4d53875a 0x17b415d82149ae7) (w 0x16c449d4d778bce 0x9d43f2838a9277 0xd023f2c2bf06d2 0x1d343904d798262))) (q (q (w 0xe543f14daf8742 0x7c43447e38512 0x36c645480170036 0xcca6d9c14706c5) (w 0x46c27648f391e6 0x36de1c387129b6b 0x33c20c849d0a05 0x196632c85d89b73)) (q (w 0x1bd249dc6031275 0xa5c38a46f58a46 0xb4c24f86909b77 0xe1c6dd8330893f) (w 0x36f618f883e9b77 0x70c0a383531175 0x5d46dfc135038a 0x2d4446f4dc18a2a)))) (q (q (q (w 0x144467f875111d2 0x22cc01988cb0a16 0x20fc5d081ed119e 0x29f40e1815d02aa) (w 0x1cfc1444a7d8636 0x2f8c12886fb054a 0x345c271871d0e42 0x1d2c1cd86df19b2)) (q (w 0x1b7e46c81bf1452 0x234c39fc22506b9 0xcfc07f883e97c7 0x18c46324ad395a6) (w 0x370e0ab883e99b3 0xcf436f81f516fd 0x23640df83cd0726 0x4cc41f46df8636))) (q (q (w 0x2a1c41f4b7f81fe 0x26ec5dd8a2901fe 0x23466d46df8dbe 0x234a543c8c71453) (w 0x2364567822b14fa 0x2b4c0368b7f037e 0xd7253ec31b00da 0xc6c53e8ad3877a)) (q (w 0x29f41de89ba94fb 0x2dfe37586ce94fb 0x2eee53e8bc91121 0x2f260e381c316a5) (w 0x14545c74dc591a6 0x71c0e085c307f2 0x2f2446f860b119e 0x23a44698a7d1122)))))) (q (q (q (q (q (w 0x29f44488b171776 0x29f458b8890971f 0x233c3198c6494fb 0x18045ddc8df162f) (w 0x23945c78a7d0c0a 0x34342e146df8dbe 0x237c5a988d294fb 0x71c0e08a7c96a7)) (q (w 0x2e3e29a8a4694fb 0x173c686c38309de 0xc6c0958b59067e 0x4ac686833e96b3) (w 0x2d6446785c307f2 0x2d6618d81c70382 0x22cc301860d16a5 0x71c0e188c71452))) (q (q (w 0x254e099895296a7 0x484165837b067d 0x2832165c31b02aa 0x283641f837b82ba) (w 0x16cc36b89530596 0x18cc45988df0c0e 0x2d4c4678a2918ca 0x6fc5ac8891118e)) (q (w 0xf241ae42cb8636 0x6fc1a08ad50496 0x28325a9c31b11b2 0x23a418d8b530242) (w 0x1b44f94a0d8596 0x1b5a5acc31b1a8a 0x13bc2e485351492 0x2b541c18d2703fa)))) (q (q (q (w 0x20fc090833f0682 0xb2c474831b16b2 0x2a1c44841fd941a 0xd741158cba941b) (w 0x2b545d083c90c32 0x1b7c18d88d9037e 0x23a40fe813316a6 0xc6c51541fd8596)) (q (w 0x23a20fec1fd11ca 0x20fa165c5e90cc6 0x88c09086df92a6 0x9724a9c31b06c2) (w 0xd6c6e181ed006e 0x2f520fec0ff03fa 0x1b436f425d8c66 0x254c07f81fd06ba))) (q (q (w 0x6e42cb41fd8636 0x8741e6836286b7 0x14d45c284ee92a7 0x6fc1c988e5148e) (w 0xe0c0e381c111b2 0xd8c0a88dc28727 0x7b41c9821d079a 0x233c18d833f0682)) (q (w 0x1b7a0fec1fd1ac6 0x23a44f9815102ae 0x5c20fec31b03fa 0x90403a83938256) (w 0x7f445981c10386 0x7f44598a0d028e 0x1b7e043816e83fb 0xd4a38cc5510e31))))) (q (q (q (q (w 0x20fa4f9c1c50386 0x28ae00b801b003e 0xf8a524c3ab1a8d 0x24c4a24ad585ae) (w 0x2d4e230842a928b 0x28025acc7dd1029 0x23640df83dd180a 0xb5c1ee4b858736)) (q (w 0x22cc602cc111743 0xe6c6a383ab170a 0x23925c2c1fd1176 0x2f7265dcb85162e) (w 0x16045154d0d8e8a 0x2cba6a2c8d90af6 0x2c8c66d4d638abe 0x22ec0e281c306a6))) (q (q (w 0x359a6e1c12b03fa 0x142453e88cf0732 0x29f66e188b30256 0xa226e3c50909f5) (w 0x9641108acf1702 0x23640df83050c9a 0x180c2d881ef0baa 0xec69e809e9b93)) (q (w 0x29a413d8397171a 0x175c2398dc90cba 0x16c430181ef0baa 0x351c1d588d9037e) (w 0x22ec5c28a291166 0x29a653e889103fa 0x2b3c19e8b871b79 0x96413082270442)))) (q (q (q (w 0x27a5c3c8d9037e 0x17ec16a8065018e 0x2b3c1108681188a 0x181c5c381ed07ba) (w 0x319431988df060a 0xeac4598a69119e 0x23640df8d471452 0x29f44488b8511ca)) (q (w 0x140a04fc1fd1176 0x27c4634a69826a 0xe361c68b80813f 0x2bca53ec4230b21) (w 0x28040fe88bb1492 0x2e0646c81bf071a 0x38c075846f1a89 0x21c43780c7036e))) (q (q (w 0x304466d82d700ea 0x27cc6028135159e 0x7f445d88d9037e 0x22ca5c3cb811166) (w 0x2e1a5c0cb811b86 0x22ec5c088911492 0x6fc6344a4983fa 0x146c5ac4b8191b2)) (q (w 0x1ba452386cf170f 0xe0c1cb8b8111d2 0x22cc243830507ba 0x28a42f485ed0756) (w 0x70c2f5863f1a8e 0x71c0e0800d038a 0x2e1447288d7117e 0x237c04f88d3119e))))))) (q (q (q (q (q (q (w 0x29240fe88bb1976 0x104c675880483fb 0x17a42f6863f090e 0x140e18c650b86) (w 0x23940e381c10012 0x234c52488cf170a 0x2242002c1fd013e 0x170c1fc800506fa)) (q (w 0x292446781c70382 0x27e1df8a3c800b 0x7f60a5809502e1 0xd8404d8323107d) (w 0x7f611281fd02e2 0xe5e182860704bd 0x7f403a82411165 0x7f60e081c302e2))) (q (q (w 0x28aa51ec6610d41 0x292646c85590a96 0x2e0630386031775 0x704467893f0b85) (w 0x1bfc5004b85838e 0x11ec154865a971b 0x7040e283348cb7 0xcc2602c005116e)) (q (w 0x144c5de4c458706 0x31a624785a88a27 0x20fa289c1250a25 0x4345114cbb8236) (w 0x1d4c3088a9099d7 0x22cc67c8a0c9b7b 0x20fa506c7531b7a 0xb2a67cc535008a)))) (q (q (q (w 0x2be430488d31a1a 0x71c0e18a871166 0x3702165ca0d11be 0xb2e1658891024a) (w 0x28aa506c7fb1765 0x117c5c34a2b91b2 0x164421586cf0cd2 0x23a42af840b0e5a)) (q (w 0x1b9c37b84ff0a02 0x22fc0e3800d038a 0x2c725c3c4b911ae 0x157c27e81730816) (w 0x2e1c38e85350b22 0xe0c28988cb0972 0x36fc19a8331021a 0x1445b81c1038a))) (q (q (w 0xeac1c18ad48a27 0x1a1c2348a2a95ab 0x7e417786bb0d86 0xe542ea85d3008e) (w 0x281c36886f90752 0x23640df86491a0a 0x71462242ef800a 0x2c7600288b70382)) (q (w 0x28ac20c868d0be9 0x1c8432b86550512 0x23a45e488d3163a 0x1b4437b86fb0df2) (w 0xbbc46f88d9037e 0x2c7438e42ef8ab6 0x1712177c55b05de 0x301408684ef07f2))))) (q (q (q (q (w 0x1c8431881c70382 0x156c17788cf163a 0x142428988c685df 0x180c467451391be) (w 0x231c51488b30b86 0x22442ad84ef07f2 0x704602810d0a26 0x28aa177c2ef038e)) (q (w 0x1cd423b85790afe 0xe0c330871d13ee 0x7140e183310bd2 0x1445b81c70382) (w 0x234c5e488e90dee 0x2ef2177c8df05de 0x281c66c45138a0a 0xcc41c1855b0e42))) (q (q (w 0x22dc17781c1038a 0x2892177c8e5000a 0x11d420445c58742 0x23640df8a8a8e6b) (w 0x351c56a8c1093ef 0x280c45989f71176 0x7040e283310706 0x13ba4fbc005116e)) (q (w 0x106452488c715fe 0x1cda501c93b0816 0x23a41df83df171a 0x234c2f48bc90cc2) (w 0x23640df81c31406 0x43454388b3038e 0xcc41c18b17180a 0x70417789f711be)))) (q (q (q (w 0xbbe0e28005116e 0x351a501c4770cb9 0xe0c17788bb1812 0x22dc0e081c50662) (w 0x1d421842ef800a 0x12e427683f902e6 0x237c6df88c7024a 0xbbc448850913ee)) (q (w 0x30140868d5c85df 0x232c28282ef1196 0x27de3a682ef85de 0x9641918039107d) (w 0x107c27b836104be 0x1b5a41fc93b044a 0x424512c1850e06 0x11e46a24a2b86fe))) (q (q (w 0x28ac0d98199033a 0x27cc6a383ab026a 0x1441f85b11176 0x15844098bb2907f) (w 0x2a1e46b88bf001a 0x1cb42c886611569 0x3344318870d150e 0x2e0441f88cf18ca)) (q (w 0xcd408683310706 0x141418288cb0382 0x71447286e90d9e 0x22dc51488b3038e) (w 0x29f241fc8e9000a 0x17ac2e18a870e1a 0x29f60e381c119a2 0x2a1c0b384610861)))))) (q (q (q (q (w 0x1af425185910b32 0x2ad6374870f0c62 0x2ad429c853716b1 0x198453e88cf0c1a) (w 0x234c2f685e9090e 0x1ba418286cf107e 0x71c00681c311ca 0xcd419888d7117e)) (q (w 0x141446581c1038a 0x1445b8a291166 0xbbc3a389f711d2 0xe0c1e283dc907f) (w 0x22dc0e081c50662 0x6e454648bf800a 0x1aa4437870d11af 0x22fc25c82d70606))) (q (q (w 0x28a4459833111ca 0x1445b81c1038a 0xbbc3a088df1196 0x59c667841690df) (w 0x1f7c21584311006 0x156c277838b07f2 0x23a43ac8bc90e0a 0x20fc46f84b910de)) (q (w 0xcd408685051196 0x70400481c50662 0x22dc165827104ca 0x2df2132c2ef000a) (w 0x5c41b182c3049a 0xe0c1df8c8303fa 0x71419a810d0662 0x1d1c0e08005116e)))) (q (q (q (w 0xeca0fec2ef0596 0x27cc6a3813b1442 0x3400481fd1176 0x22446df827104d6) (w 0x1424448400991d2 0x32ea006c8c704ca 0x5d45b681771a32 0x2e120fec14f001a)) (q (w 0x2922126c00d0b6a 0x233c49d84eb0832 0x2ad2126c00d049a 0x198459c8d4319f2) (w 0x234c2f685e90816 0x43436788c7049a 0x70c3ab88cb180a 0x3417781c7038a))) (q (q (w 0x7f637481fd1122 0x23940fe8d5d0eb1 0x30140868723001a 0x43451182cb05de) (w 0x288a0fec00d180a 0x434602424d801a 0x29f42f6424d849a 0x234c46786cf0662)) (q (w 0x1d64303860d118e 0x7040e281c30b0e 0xbbc00288b7038e 0x239437482cb0e46) (w 0x1d5c5dd4265849a 0x26b85de 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1482787),(4,1135030259855679512),(6,1777699),(7,14794586003383372529668),(11,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(25,1026920227352682521),(26,936845489248256133),(34,14765719685),(52,113260906021007),(79,1153061708514123945),(84,901258132033129809413424119852),(92,314474250590041288352117391426),(122,8892375605650314944687),(128,1491011),(130,15101263895),(132,100067639189659),(145,118757524570245),(195,986386184996552851),(203,8154397711225463095432),(234,69826370846779),(237,633902378470253130821148254370),(240,10773389459995748507652),(241,10773348923201055662084),(242,10773348927599370608644),(249,1148557009375109293),(252,810742502202318980),(253,1026919682631073957),(254,8560113505701406433315),(255,1026919682362613892),(256,1026919682631049348),(266,10846928735012546469894),(267,10847144912193109426215),(268,10847144907794660253702),(269,10847144912193109417990),(280,819750800968704134),(281,1035923583082487942),(285,8154397726069541183630),(286,247720521641435143),(294,2072611),(302,563012082607030308),(306,1049431630433493027),(308,19949194638160080299671556),(309,125359426084899),(311,108312969494662),(313,184668476852469765),(314,14794766160564486242338),(348,30239925592079),(357,2039843),(358,125355601207437),(364,8634103167071704154212),(367,15302623413),(375,2097187),(396,122604070346814),(403,837769598330101906),(429,436900846270357521),(445,100617260703879),(446,13154820249),(447,15168135323),(448,9224227824150620029075),(454,125906632220841),(455,140753193156753),(457,99516071198856),(458,1139539361270186146),(459,1085494515132055688),(466,1026941673937477800),(481,1148546560659128482),(484,9408893424920318804130),(485,1148555356550946997),(500,80273342496835),(505,887298196832829572),(506,896305396087570564),(507,124804368744580),(511,1459208065542299652),(512,1459221259950268420),(516,125358017388676),(520,1468229558850879559),(521,1468216364308684806),(522,1148550411030331554),(523,1468229558850871302),(528,126457663250566),(538,1085481321462112396),(540,56631425687559),(542,14765555893),(544,15053020595190753755202),(546,923326993851793540),(549,932334193106534532),(552,986377388634980484),(554,119860593524899),(591,131957436235919),(596,37782953708079925550268453),(602,436889300592893960),(609,2271899778577775274351287710793772),(623,213861052080146),(627,8154348193072454975652),(648,17181909217),(649,16980385940),(727,1751956336851836994),(729,15436906723),(738,140754468872397),(757,59380540940324),(801,13429734148748914294828),(802,13429788193594314162220),(803,13429788191944442740780),(812,8449626711987856973988),(813,131957302001805),(814,1135039063399170220),(815,1135037413527748780),(825,13503584177088541540430),(826,118757322907719),(827,13503521126143398363182),(828,8523702366),(829,13503584176538181550126),(833,9445881516150320914622),(839,1144046262788341934),(840,1080995317645164718),(841,1144046262788145326),(842,1144045712428351662),(879,184665178586120209),(889,15053047628335000698926),(890,15053110685878018891834),(897,1144052860663316666),(899,563005482047217700),(900,118761148956822),(908,1153060609606910177),(922,125357547167876),(927,1040435979809603753),(941,14351864145614343290884),(942,122058542596243),(943,14499438098204019703812),(944,14647012050793696116740),(945,122058542899350),(946,14352044302795457003554),(947,14942159955973048942596),(948,3318039),(949,15089733908562725355524),(950,360328106927792153),(951,3252489),(952,3318025),(953,141295700902000),(954,3219725),(955,572024229395554366),(956,3318029),(957,3186959),(960,3318031),(962,3219733),(963,3252501),(965,3318037),(966,1144011620587798544),(968,3252503),(969,132506654990481),(970,1153060608666992819),(971,3350807),(972,887253111956381721),(975,3318043),(979,3318049),(980,3350817),(982,3219749),(983,3252517),(985,3350821),(986,3186983),(988,3252519),(989,3285287),(991,3350823),(992,14499618255385133416482),(993,77380587498732848476881044),(994,14610298719827390726178),(995,2662705),(996,14905446625006743552034),(997,15089914065743839068194),(1001,3285297),(1003,3350833),(1004,14352044320389790793794),(1005,14499618272979467206722),(1006,14794766178158820032578),(1008,14899396679),(1009,76473266007791356970631330),(1010,37480796062654067147898914),(1012,3350845),(1014,9150557950242924298360),(1015,9408924973759827640482),(1017,3350847),(1018,129202415255684),(1020,3219781),(1021,3252549),(1022,9408924975959656243362),(1023,3318085),(1025,3187015),(1027,3252551),(1028,3318087),(1030,14942340130748496445506),(1031,222657145102354),(1032,14610298737421724516418),(1033,218259098591250),(1034,219908366032914),(1035,224306412544018),(1036,1071983720075485350),(1037,56631627382820),(1038,563005484933193805),(1039,463924644199129120),(1041,1787985133870800962),(1042,1837524729771876418),(1043,1769970735361318978),(1044,1819510331262394434),(1045,463901000940683272),(1047,454917444675936324),(1048,1117012568180719693),(1050,3187055),(1054,3318111),(1057,563017029805285453),(1058,3285359),(1059,80273342496875),(1060,756685010740740136),(1061,1026900988382969956),(1063,80273342496840),(1067,1134987379439861884),(1070,1143994578694602878),(1071,1080944183911415920),(1074,819735405523927094),(1075,1035908187637710950),(1076,684627416702812184),(1077,1008886589873487968),(1079,9408920464652641787929),(1080,8634116662475879710870),(1084,140752589668560),(1085,810728206269186100),(1102,486444288650321940),(1120,1031448572636463213),(1122,486444289657053225),(1128,38085074311364760144543778),(1130,454900949786730537),(1131,4169401060404647632913),(1145,17613609731752801004877582749682155524),(1157,17613609731752801004877586598912491526),(1168,14497120409),(1169,1117012568181407864),(1181,1040457421293019305),(1183,14496727109),(1184,1777731),(1185,756688860038086696),(1186,1040424432722649223),(1187,4612194980715517313041),(1188,1153054008510218385),(1190,125358822293636),(1191,8855473082259450224692),(1193,100617059377302),(1195,1116972980930379896),(1196,14496768150),(1197,8781695141208057634985),(1199,508929300297359377),(1244,139105000063164),(1245,104465887043734),(1246,103366241099909),(1247,69827377741886),(1248,95118830026900),(1249,69825297276990),(1250,108313439240333),(1251,140202229752006),(1252,463909248217432086),(1253,1416241616446957777358985134688689933623803908),(1254,1071984270166614182),(1255,572024230469492798),(1256,328780366661992465),(1257,67624126308374),(1258,8634089648575770771606),(1259,34088551882774),(1260,1153061709319864540),(1261,2089113),(1262,8744567407048492089396),(1263,141303955292256),(1264,128655679652002),(1265,60480052568134),(1266,140204712886460),(1267,141295700902008),(1268,38085074455495893286748226),(1269,140204712886453),(1270,1148541614937571544),(1271,140754603163870),(1272,140200014823574),(1274,14497210518),(1276,6863004042621361627236),(1277,1144046262788145329),(1278,137453853442267),(1279,1765424249612419078),(1280,1053944579265732770),(1281,1135039063399309484),(1282,30240126828564),(1283,9445872508951536042172),(1284,1143998427991883828),(1285,2150158270771006118241827568320546),(1286,98229908794118235862171714),(1287,896315842521899142),(1288,1153054008510218409),(1289,846776247359185044),(1290,118757524684936),(1291,12282306695),(1292,140202631938190),(1293,104465886789779),(1294,55529901023268),(1295,633901773306272447823716139170),(1297,16980312212),(1298,9372081020807847231643),(1299,8006774240481503223942),(1300,40134926163993),(1301,9372081020807578812571),(1302,8412399913481976782872),(1303,56631627014151),(1304,123709555261590),(1305,69825498669118),(1306,572019281996005438),(1307,122060488753294),(1308,1144045712428294318),(1309,1126021967399051411),(1310,131399223705680),(1311,10939973686),(1312,17181941936),(1313,563012082607030332),(1314,32989040254996),(1315,69827377725500),(1317,454896551270432809),(1318,124259512311986),(1319,563000534983155732),(1320,105007051849766),(1321,508960090515644448),(1322,2271904730338006202848682145497134),(1323,108307264643142),(1324,14497120349),(1325,34088551882790),(1326,1153061709319880926),(1327,122058542530583),(1328,5608458756888971116553),(1329,1143983031003447356),(1330,2150098843603384418178676142686212),(1331,623994323983129723818510745796),(1332,14899789847),(1333,109406776270916),(1334,454892702644117542),(1335,13154549853),(1336,310770916827136005),(1337,1148548761762906291),(1338,91812912316438),(1339,563012082606932016),(1340,32989040255012),(1341,9445872508951535780027),(1343,2072795),(1344,936861432166858888),(1345,454917442998018089),(1346,8633900483645847994530),(1347,4685909896118454026275),(1348,76472159068027398824968324),(1349,1153054011462967458),(1350,508960090381426720),(1351,633898146676441616215547707565),(1352,17181909224),(1353,1148555905367113890),(1354,508960089106333704),(1355,4169401049959085973529),(1356,360328107062009881),(1357,7342313101425507639321),(1358,30240126844950),(1359,563017031214399533),(1360,140753193271458),(1361,83015275585544),(1362,508960090515251217),(1363,103912238432348),(1364,140204511707358),(1365,184665178586136593),(1366,328801260268757017),(1367,8412562074958963245224),(1368,83015275585556),(1369,563017029805252677),(1371,1139543212580855970),(1372,103366375415972),(1373,129204898652212),(1374,70730683680981960566825122),(1375,120958897053836),(1376,104466222489745),(1377,436899746289025041),(1378,1044961022798503973),(1379,140202900676755),(1380,508960089106333764),(1381,54429986775078),(1382,70730204155725630730969234),(1383,1053946228801650850),(1384,17114562779),(1385,12282380454),(1387,8707709976289488437393),(1388,79172421296209),(1389,8634103167071704154309),(1390,756683907134595081),(1391,69825297104947),(1392,12617965744),(1393,12752126013),(1394,247715573369208839),(1395,328789163828887577),(1396,140204713033918),(1397,238708374114467845),(1398,14496727133),(1399,14496276501),(1400,1044961022799282309),(1401,12752167088),(1402,328785314934104086),(1403,454892702174330888),(1404,2040040),(1405,1121527164670107874),(1406,120958896734355),(1408,936845491127328910),(1409,8892267487367984693388),(1410,436900845800652817),(1411,136349576364152),(1412,1031445275443626117),(1413,328785314934104084),(1414,14765555733),(1415,990899674187997234),(1416,3726571094801937383449),(1417,11946606739),(1418,140203706269883),(1420,72543814246061062355009672),(1421,120960977436820),(1423,563017031214735452),(1424,563017031214342189),(1425,84122571825161),(1426,1044961022799282285),(1427,140204511707326),(1428,14765162565),(1429,16779067443),(1430,508946894765039624),(1431,572024230469492830),(1432,2040033),(1433,77077839598069161934553250),(1434,123709555335366),(1435,123709756735686),(1436,118760544854163),(1437,79167588868105),(1438,1035949974583099526),(1439,128655545450658),(1440,1062975421308764229),(1441,60480052568102),(1442,77380661380303426784952482),(1443,1026924081684324520),(1444,1144046262788087982),(1445,2576140873485644109582156943425570),(1446,495452588557656105),(1447,91816603738210),(1448,572019281996062758),(1449,490936345016475718),(1450,1153050159749660834),(1451,67627347927110),(1452,32039855007562595975053330),(1453,69827377872990),(1454,1153054011463008418),(1455,140752589619408),(1456,1153054010859258063),(1457,1153045214564933848),(1458,69520245214845787398537369),(1459,563017031214735420),(1460,1071983720075149383),(1461,122408425186410819356295234),(1462,118757524684933),(1463,118757189034117),(1464,136904701681880),(1465,1153058409979633880),(1466,508946894630887441),(1467,1085496165540438178),(1468,1153050160085090449),(1469,8781505959783715618961),(1471,563003835598651442),(1473,15101313174),(1476,120958897053844),(1477,9445858995404277252220),(1479,121504558719036),(1480,572025879736934494),(1481,108307264643080),(1482,69827377856604),(1483,1085494519158849702),(1484,360328106927792145),(1485,1040432131183132807),(1486,999903582626168977),(1487,1253443),(1488,12752224305),(1489,100615380787239),(1490,572019282331623472),(1491,140749770711190),(1492,508966136420106257),(1493,56631627399206),(1494,76472675504764283819761758),(1495,8855121781692070961176),(1496,140200014946454),(1497,119688342092277903713206338),(1498,14765719573),(1499,792725353370058887),(1500,11252991316006586122306),(1503,1071984270167023814),(1504,12282282134),(1505,77380587633865579531305157),(1506,69827377872958),(1507,77380661380303427791585442),(1508,69826572509219),(1509,77380661348778229326250146),(1510,4612194980714644938793),(1511,980486898419940577872737484862),(1512,74960669373766134596444185),(1513,436900846203641888),(1514,563009333827960868),(1515,508960089106317320),(1516,508960090381459488),(1517,90716488089668),(1518,2097401),(1519,17614360195764927671581866039235985412),(1520,1153061709319749822),(1521,7010587004609315520547),(1522,1053944579265675409),(1523,119988322814686348131360772),(1524,12617908287),(1525,792713258540826705),(1526,37782916774036839080493090),(1527,1144034165945630846),(1528,123314603042287727034376258),(1529,69826371133531),(1530,8275537589216073184804686313168962),(1531,549493036112371767),(1532,1139540462862303411),(1533,16711909524),(1534,508967237811044429),(1535,69827176046639),(1536,140750106263615),(1537,495452590638030889),(1538,286740),(1539,19042611016973841802141704),(1541,81917643251765),(1542,68725651243067),(1543,7584178224),(1545,97866870849683),(1546,1482899),(1547,1116994974048518160),(1548,17114259634),(1549,1080987069898653895),(1550,19949268425136374936551428),(1551,2515288693821595319438654726225964),(1552,12617949347),(1553,1499314),(1554,34088551653395),(1555,1499317),(1556,4501460462632102674469),(1557,12818825270),(1558,999903580948406407),(1559,69825296998447),(1560,2089213),(1561,1765467134257324038),(1562,14898749463),(1563,37480611536681379444654146),(1564,37480611545690227966836802),(1565,125358017388709),(1566,77380587534779238151790740),(1567,127008089751687),(1568,17114529990),(1569,463924642386993193),(1571,14765719733),(1572,136354408792184),(1573,572019281996062790),(1574,4169419068205819101221),(1575,140204713017532),(1576,626464157735029014700822872144),(1577,69822679752751),(1578,572024229395554336),(1579,15503917191),(1580,140204712902846),(1581,130299712094288),(1582,140203907317936),(1583,792728651904958600),(1584,792728651904909447),(1585,12148048020),(1587,7181475876),(1588,9445746398265761005775),(1589,13154099221),(1590,3579028678404164755464),(1591,4169401049957139742745),(1592,137454121558163),(1593,572019282331623504),(1594,563012082607079492),(1595,104465887019174),(1596,16912310332),(1597,572025879736918076),(1598,1747430194417139756),(1599,125359091056788),(1600,140753663131793),(1602,56826007455926434298691720),(1603,13429788193594314203185),(1604,2150158270771006118243477641134124),(1605,125359091056821),(1606,4501496501875354517541),(1607,81915763957768),(1608,8389484636),(1609,184667377475059719),(1610,486444291670548557),(1611,104465887043750),(1612,103366241173668),(1613,55531578957860),(1614,68726725247067),(1615,14497210566),(1616,70126220951332925597876358),(1617,9445876983410548113534),(1618,77380661420845722727334094),(1619,77380661434356521609445582),(1620,109406776270856),(1621,1144052860663341242),(1622,1143997328278978686),(1623,1135007721545826428),(1624,990904630581035153),(1625,2555846082668395386432896497164354),(1626,1085481871150817420),(1627,69822948237350),(1628,277330607474187983474303189008),(1630,30239858483222),(1631,792713258406576263),(1632,1144046262788169902),(1633,436889300592959505),(1634,103366375415956),(1635,22972247214591635890520070),(1636,19949194638158980586717188),(1637,436893149622231072),(1638,59380540940356),(1639,436892599463739424),(1640,563005485335814217),(1641,130307430326404),(1642,114905475432540),(1643,4899495977),(1645,2751750152),(1646,427885950367506500),(1647,463914747386470468),(1648,463924093235306564),(1649,1468216364308684839),(1650,125358017388681),(1651,96114288681857373186736174),(1652,463901001544548359),(1653,16980312085),(1654,1182079702824601934319425318565267198053597188),(1655,56631426162767),(1656,13154590868),(1657,140202431152326),(1658,631416522428858306711823810598),(1659,131407076188294),(1661,436900845800595473),(1662,1067479020533489812),(1663,140204444491992),(1664,118757524684947),(1665,563012083211083824),(1666,9445872513900143747292),(1667,972877035583119493),(1668,9408924973760431661218),(1669,126457663250569),(1670,2089209),(1671,17114800344),(1672,130298906689604),(1673,122060287697049),(1674,855780146803818641),(1675,16980582616),(1676,972878135094747271),(1677,122602056810576),(1678,508960090381090833),(1679,126458804101254),(1680,126458333937798),(1681,495452590436900937),(1682,508963389319012425),(1683,1049447026616762533),(1684,9335178527112722612397),(1685,12752126125),(1686,572025879736918108),(1687,1062977070912282788),(1688,1035923583082487959),(1689,97314363261036),(1690,2072825),(1691,1153051809486962861),(1692,563012082741321796),(1693,17614096554156082120596519043035627536),(1694,8633932013791847137425),(1695,792724253858447493),(1696,125906229543045),(1697,118760544854151),(1700,589329584920792334980951113862),(1701,16711925910),(1702,123314455468334038047637570),(1703,990895284262436998),(1704,14765432966),(1705,21103644591356310488466181658901839906),(1706,67074706038837),(1707,62128917127235),(1708,140754468946140),(1709,139103322177732),(1710,15101264020),(1711,1135039063399170189),(1712,1153061709118554337),(1713,1004372544080191591),(1714,1153061709319807149),(1715,1031427680908943508),(1716,441397847553171511),(1717,1013431976714764369),(1718,1044962122512498852),(1719,104465886920839),(1720,71939646596776407743144101),(1721,887308094182588581),(1722,140754468831452),(1723,88859848212345678522023942),(1724,12148162724),(1725,1843348),(1726,16980582548),(1727,14497194132),(1728,131398552535110),(1729,140752589668568),(1730,15101264005),(1731,14899937415),(1732,122060287893639),(1733,16711925895),(1734,72846340682231216505757705),(1735,14899789959),(1736,9335137996365948010660),(1737,118760544723079),(1738,122059683446919),(1739,1843381),(1740,2072729),(1741,8191327255658832740484),(1742,1053945678710276258),(1743,14497226957),(1744,990904630581084305),(1745,69826572509251),(1746,1135039063399170237),(1747,136904701575337),(1748,16711909529),(1749,936861434247258248),(1750,1085480221950484616),(1751,139104396083420),(1752,981897982155882520),(1753,104465886920857),(1754,118760410390675),(1755,563017029805056045),(1756,8523179470862012244102),(1757,563000534513369133),(1759,10268893219),(1762,126452360945699),(1763,14899789977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x239413586031b89 0x232c3ab88df049a 0x2f8a132c2ef04ca 0x280446f83211792) (w 0x9940fe830507b2 0x6fe17788d9037e 0x7140e1810506a5 0x33ac6024105801a)) (q (w 0x3417781050eb2 0x1d5c082c2cb0e46 0x7f60df88bb05de 0x6fc45d81c11409) (w 0x2a1a132c005116e 0x14d42ca8599095a 0x1ba436788c709d6 0x4140b0874d11ca))) (q (q (w 0xd4c09a81751122 0xbbc0e381c50386 0x232c0df88bb001a 0x416132810d03fa) (w 0x220dfc74905dd 0x9343a388c710de 0x6fc08288e905de 0x5ca004c10511d2)) (q (w 0x3451488911b7e 0xcd40868cdb00ea 0x22dc0e280091166 0x1646381c1000a) (w 0x20a2004cb9f1135 0xfc4411400d87e2 0x6fe1f88824820b 0x209a0e0c3f10b5d)))) (q (q (q (w 0x11ec6af41c387e2 0x71e34f8c86838b 0x17120fec7411ac9 0xc2462e424d8e9a) (w 0x9ae0ac894484cb 0x307a138c6211a99 0x1d1c0ed42c38c42 0xb2e146870683b7)) (q (w 0x28e05180110149 0x29626d844309b1 0x2812177c45b1039 0x16b4541447b83b2) (w 0xe141c38cb889b3 0x33f43e144db800a 0x4c41d3855b0e42 0x171600f8acc8b5f))) (q (q (w 0x156c09883a71879 0x2cec530889e8e0f 0x1c8432d81a28f87 0x3c421c8a64903b) (w 0xcd419882b106d2 0xc3c52d8353047e 0xcc2411c0050416 0xc3c411823f051e)) (q (w 0x9419a48238416 0xd1c080830f1046 0x16b410582411047 0x1fec1ff482583b2) (w 0x188c41148279022 0x16b410582411806 0x20a60ef83349047 0x20fe106807b0481))))) (q (q (q (q (w 0x33b2437c4730e41 0xd4c1a8821106d2 0x19ac3e44891800a 0xc4c188872d0ece) (w 0x18dc2de83350d92 0xdac1a7489b800a 0x2b2c2f448b386d2 0x22ee15a82b1116f)) (q (w 0x22fe02385cf0811 0x217216cc98705b1 0x16fa463c14d0286 0x232e36583fb0c6a) (w 0x5d20f2c28d03c9 0x318a08cc1430232 0x1cf2467c12b03da 0xbac6ce48d38d16))) (q (q (w 0xd140f38c210506 0x5c246cc12b0732 0x1fd446fc095028a 0x308446788d90512) (w 0x79c19f831d063e 0x233e0958399068a 0x2cca46cc63318e5 0x174a472c5fd0c56)) (q (w 0x21f2474c4e11406 0x12e425f896917ca 0x12fc25d896a928b 0x5c00f802093e7) (w 0x168a4fbc8870036 0x14842c84a2198d2 0xaec3534a298a36 0x14146ad4a49855e)))) (q (q (q (w 0x1a9c14882c294c3 0x148440a4a658d42 0x1b403884fc94fb 0x18403284fc950f) (w 0x2b2e0a984fe956b 0xb2c5054acd8ae6 0x12e429b85390d52 0x1cba56ac0050c66)) (q (w 0x116c2ca49d393a6 0x145a54aff8b2e 0x242e002890a962f 0x1d6a58ec00517bd) (w 0x14007475b800a 0x1d7e002875e801f 0x1d823b5c0050ed5 0x143b34761800a))) (q (q (w 0x1f2600287c88ecf 0x1f123e5c0050f95 0x143b247c5800a 0x1f0600287c08ecb) (w 0x2fb213ac00504e9 0x1460e4b33800a 0x282e0028a0a9697 0x331a5bec0051971)) (q (w 0x146644b81800a 0x9a60028268970b 0x2f9a468c00511a1 0x146764b87800a) (w 0x1f9600287e4971b 0x23ca5cfc0051aa5 0x47c4244005800a 0x141c28488ac91e7)))))) (q (q (q (q (q (w 0x1d9c3de82189777 0x2f263b387c8977b 0x16c411286030bed 0x25bc25d888c97bf) (w 0x78c3b387b097c7 0x1f143dc821497cf 0x2fb625c86a6842b 0x7c00b801b10d5)) (q (w 0x1dac2204c0392f2 0x14a424d8db0980b 0x27ac23b87ef15d2 0x224c0ed839b189e) (w 0x17a20edc1f31152 0x34ca0f9c3530d9a 0x19841f188ab0c62 0x76c1cd8c4f0e82))) (q (q (w 0x14a42c28db083b7 0x11dc3a081db0e76 0xf141cd8c4f13d6 0x8441d78a5a83b7) (w 0x27ae0aa84fe88ef 0xcd2437c47110dd 0x72c55e4c0983b2 0x1f64416853a957b)) (q (w 0x2f9a28fc51f0a77 0x20b61988333005a 0x1a825f3c2a71a6d 0x3046334872d0902) (w 0x17e260ec1dd0661 0x2a1260fc227083e 0x2a161b1835f043a 0x273a1e4c3c90e79)))) (q (q (q (w 0x80c5b44c218dd2 0x31160ec8244987b 0x1c6a627c2250bf9 0x17f2632c6290c5e) (w 0x30f45734c698406 0x30f6316862b1532 0x320e4438309133d 0x1644643c4bb0972)) (q (w 0x4d427f89690abe 0x1fd265cc30f06a2 0x107c275812f023e 0x14d452d82030bfa) (w 0x18ac1de892f1972 0x113c60183ab0c5a 0xc9a65cc4530892 0x13fa65dc287159a))) (q (q (w 0xefc1ab89ab0632 0x18b431786d71976 0x269c65c83290756 0xd5e1ec83d518ca) (w 0x174c2fd83f914d5 0x18cc4c3834f0406 0x18a4315830f1752 0x24ba535c4bd0c5a)) (q (w 0x18b43158a6b12b6 0x180c4a382d894d7 0x27dc1d582d714d6 0x1124229844f0606) (w 0x2e2c182899f12d2 0xf641ea86290c5e 0xf541ec8c64928f 0x169418c89aa94d7))))) (q (q (q (q (w 0x12e4205897911ca 0x1384218842d0946 0x7644c385d907f2 0x234101824503a2) (w 0x9f42848db115ce 0x113c224828711ba 0xeac316862908a6 0x32ee2ff85f69973)) (q (w 0x1ae42ff8c4505b1 0x27dc045850509aa 0x269c65c899f0612 0x25a44a388ff14d6) (w 0x112431582d706ae 0xf643148453089e 0x17f420f87f486af 0xcf41a2831f0266))) (q (q (w 0x91412181d10406 0x25a2099c62d0c56 0x27dc47f81330116 0x112416b8309060a) (w 0xd5c48b8453089e 0xc6c36b413387aa 0x17524a3c62d0c5e 0x18cc4c389f90c06)) (q (w 0x251461e86a911fe 0x237416b8db112d2 0x18b431482870506 0x112422785051806) (w 0x267c1ab891708a6 0xf5463289a70266 0x2c8c1a8413387b2 0x23fc0e8830d048a)))) (q (q (q (w 0x4ac4678345067e 0x24bc1d582d70266 0xf541ab8917128e 0x18ac1288d708267) (w 0x1c42fa4a6b8c5a 0x9bc5358d270bee 0xd1419f831f09da 0x4c4316862b04fa)) (q (w 0xd5c48b83d50266 0xd5e12782308267 0x363a535c08d12d1 0x82c1a74b23883e) (w 0x24bc46788ff187b 0x4ac19f8cc5061a 0x4cc4c983d50756 0x30f61878c3c919f))) (q (q (w 0x24ba65cc1d905b1 0x33161d58c3d077a 0x52c663c9d7125d 0x23fc04a8177026a) (w 0x4cc4c983ab198a 0x3402662c8cf122e 0x33261878351026a 0x332449781411a01)) (q (w 0x1fd446789170756 0x3fc0bc4cc5998a 0x52c3fa4cc982ee 0xef466341418282) (w 0xeac6628b6d026a 0x32e20a5c8cf122e 0x112418683350baa 0x18b43148453089e))))))) (q (q (q (q (q (q (w 0x33162ea8986919f 0x320a0a5c5090295 0x2f141218663010e 0xf1449789ab0416) (w 0x36c41d582d7077a 0x112422784530296 0xc1447f81331326 0x264c1d58c21133e)) (q (w 0x2e2c1e289ab0266 0xf541ec86290c5e 0x52e10582428267 0x2d021eacae712d1) (w 0x91421883d983a2 0x12ec5a0c62d0c52 0x9125c5c9690116 0x17640e889690116))) (q (q (w 0x27dc316862905ae 0x1124229844f0612 0x350c59c87f49907 0x82c205892f0a0a) (w 0x25a40458243085a 0xfe45c5840712f2 0x27dc47f82d71906 0x1124229844f0612)) (q (w 0x82c1ae892e9673 0x5343fa4b8b8406 0x186a641ccc902ee 0x1b5a663c5dd0db2) (w 0x4ac0948141064e 0x22a40bc8cc902ee 0x331c4d183d50db6 0x90c0e880750baa)))) (q (q (q (w 0x18a4143862f047e 0xd8a663c8ff0c5a 0x82c4978cc982b6 0xb5c6638cd98406) (w 0x23fc4c38b390266 0x336e6c58b3c998f 0x33ae523838307c1 0x18b4314861b0ba9)) (q (w 0x18ac317873699db 0x31961d08c6499f3 0x1cb4353858919d5 0x23a2675c6e90cc6) (w 0x128c2d385a50c36 0x9f439686a70abe 0x269c374899f0c5a 0x16946758c028b4b))) (q (q (w 0x26ac3318c65134e 0x113c22482d719f2 0x267c2ee813308a6 0x169666389871672) (w 0x2f72474c63b1415 0x2a722d2c5a5198e 0x2fb44b44b398416 0x18ac0998736998f)) (q (w 0x8cc1ae4ceb8c5e 0x25143544cf982ae 0x18cc14388dd128b 0x1d1c4cf8741134e) (w 0x112422787491806 0xb5c2d28ceb08a6 0x5e40948c8299d7 0xd8c68c823299fb))))) (q (q (q (q (w 0xa0c03a814b125e 0xb5c0bb88ff0bba 0x340628481490266 0x1854467810f1701) (w 0x23444383091716 0x91411f8461010e 0x13640ec883f0b82 0x36c4019891703f6)) (q (w 0x4cc13e82d71a02 0x23fc2d685b50bba 0x1b64224844f08a6 0xc6c5c546158b4a) (w 0x233c0a5892e919f 0x91412181d9122e 0x29ae53588fe9717 0x49c497847b122d))) (q (q (w 0x5e4641814f021a 0x29ac454850d02ee 0x2e2c2d288ff00ea 0x4cc16b861512f2) (w 0x29b2093c5a511fe 0x34c41af46158416 0x336411f4a6b86ba 0x169409982d703b2)) (q (w 0x233c4974b8b91fe 0x2d444cf48cf8416 0x233e4678bdd0ea6 0x4cc4678b8b122d) (w 0x33ac4d585a511fe 0x26ea093c1271346 0x25a22d2c31b19f2 0x2912467c6a7097a)))) (q (q (q (w 0x18bc59349a3870a 0x4940b84b518c56 0x320e0998b509717 0x1a9a66cc1b90b31) (w 0x18bc36b4ceb897e 0xb5c4674cf98c5a 0x114c227830313ee 0xc144cf86630892)) (q (w 0x49e64189ab024e 0x1b843aa89451805 0xb5c68b89a70c66 0x18144cf828711ba) (w 0x1124229860105b2 0x233e0938993089e 0x80c0ec8abb06b9 0xf824a2c243048a))) (q (q (w 0x9140ec89170732 0x23fc04688cf0db6 0xb5c300860905b2 0x264c229844f0892) (w 0x2bec4b48133024e 0x49c4c9862d0c56 0x18b431585f4919f 0x22418188869577)) (q (w 0x2bee54c842f11fe 0x17da641cae711fd 0xc0c47f8ae70406 0x1ae44cf84bd110e) (w 0xb5c4b48afb0946 0x49c4c9862d0c52 0x18b42fa840b0c56 0x36c431581271326)))))) (q (q (q (q (q (w 0x1ae6224844f08a6 0x25a4101824f1905 0x18b416b85fd1907 0x1ae431581271326) (w 0x112422784531b62 0x320e16b8c829a03 0x10b2643cc8712d1 0x1874046824507b2)) (q (w 0x221c18188ff07b3 0x25e2693c99f097a 0x25a457d8c870a0a 0x114c6d88d010816) (w 0x349a680c449089e 0x2bec316862905ae 0x36c446786b912d2 0x349e224844f08a6))) (q (q (w 0x14d42a88b95134d 0x9141fc85bd09d2 0x23fc16c8089155a 0xc2418285ff13ee) (w 0x26ac16b89691a4e 0x4cc09389930e6e 0x36c435c862f0c56 0x3404224844f08a6)) (q (w 0x2345a04d278816 0x17f454383569683 0x18b41418d270ae6 0x1ae431581271326) (w 0x321c57d43579a02 0x18ac2fe840b12d2 0x320c09389930c5a 0x114c6d883571806)))) (q (q (q (w 0xd5e35c8449089e 0x25a2543c38318f5 0x18a416b83d987b2 0x18b464185fd0816) (w 0x233c31581271326 0x1f0c4a24d0191fe 0x340418485ff05b2 0x264c09982d711fe)) (q (w 0x113c2298db1024e 0xd5e1ab86b90892 0x25164b484bd15f5 0xc0c18289f7133e) (w 0x320c2fe840b06ae 0x113c2298db10d72 0x264c316862b0892 0x25144fb4357824e))) (q (q (w 0x114c22784490606 0x18b431483d88d73 0x80c1eccb6911fe 0xb5c47f896915ce) (w 0x264c35b862d0c56 0x36c44678357024e 0x233e224844f08a6 0x233c1278b690d71)) (q (w 0x18b431586b7133e 0x113c2298db106ae 0x1ade09389930892 0x12f457d840b0be9) (w 0xc0c18289f7133e 0x264c35b862d0c56 0x113c2298db1024e 0x32e448b46b98892))))) (q (q (q (q (w 0x7444e6833d0baa 0x23412182450406 0x18ac16b86b911fe 0xd5c1ed862d0c52) (w 0x112422784531b62 0xd5e35b81271326 0x25a21edc1d9122d 0x18a42e9435786ae)) (q (w 0x22c62246b78c5a 0x11242ff896905b2 0x331235cc453089e 0x914467c1d103b2) (w 0x27dc31482d70116 0x18b418288ff0612 0x2516224844f08a6 0x27362ea8d730ba5))) (q (q (w 0x2bee316862904fa 0x8fa4a2c94512d1 0x1752467c203119e 0x10ac20585fb048e) (w 0x1adc1fc8969097a 0x264c31686290c56 0x113c18189f7024e 0x33c2123c44908a6)) (q (w 0x2041fc889b021a 0x10bc215872b00f2 0x17d4574840b1356 0x894497830f069e) (w 0x4cc4a5861f0406 0x18ac31681271326 0x18cc4d386a706ae 0x27dc4b484bd0d52)))) (q (q (q (w 0x91c16c82d70606 0x11242298945133e 0x18b431585f7089e 0x233a040c1271326) (w 0x91e31688ff0c52 0x91c315862d0bed 0x49c4c982d70102 0x3ec08286ce8103)) (q (w 0xebc1d689cb0f8a 0xd3c0e981d700fe 0xc3c11f824306a6 0x226e07b86ce848f) (w 0xb5c18486b913ed 0x264c229844f0892 0x2fb460146b9824e 0x25a412387270a1a))) (q (q (w 0xd3c03a813502ee 0x11241218a6d06a6 0x252c30f8453089e 0x5240b84247861e) (w 0x91c11c8a05021a 0x1d416b8127133e 0xd5c04088ff0d72 0x300c2058a94919f)) (q (w 0x1124315850d0bfa 0x25a43168453089e 0x20435c899f1326 0x5240bb812706ae) (w 0x29f4367494586ae 0xeb437887311907 0x1d9c00789cb001a 0x24404b87f49973)))))))) (q (q (q (q (q (q (q (w 0x75c65c80ef128a 0x233c12281d903a6 0x187c16b82470412 0x267c18781271296) (w 0x20447f86b90616 0x2461ab828304fa 0x1d43868c0b02e1 0x321c54a86a90b22)) (q (w 0x269c601896909f2 0x2ba43a4855f0816 0x26ac39b873d11ca 0xb5c35c899f0122) (w 0x2374315862f04fa 0x114c2278449050e 0x49c4c981330c5a 0x24647f808106ae))) (q (q (w 0x24404bcdb3125d 0x286a048c3570266 0x17620a0c7f50282 0x7644c38247880e) (w 0x18b4314823f03a2 0x50416b820311fe 0x49c4c98091045e 0x2e2a0a0c13306ae)) (q (w 0x504118806d00c6 0x2461ab82830122 0x5c409a87e506a1 0xc3c5028331021a) (w 0x16f45b4842a8283 0x18b430f862b0282 0x18cc31b84bd1326 0x1a9c12a824f06ae)))) (q (q (q (w 0x27dc4b484bd0d52 0xc144cf82d70606 0x204048860305b2 0x264c227844908a6) (w 0x2441278097024e 0x2061ab81330102 0xd5c09981471375 0x6da048c081122e)) (q (w 0x3841c9409780d6 0x113c14181b7019e 0xfd2067c3570266 0x33c2798b6d0232) (w 0x33e1ab88dd0292 0x33e0678081122d 0xd5c0408393122d 0x33e067806f00ca))) (q (q (w 0x8c4036806302e1 0x18ac2fe85f5049e 0x49c4c9862d0506 0x245c0958091019e) (w 0x3522040c3570102 0x2bec4c34091883e 0x261c4fc85d4819f 0x18b431482870506)) (q (w 0x18b4315895a81c3 0x49e56f834e8233 0x1cf2099c5510089 0x506315862f0ae2) (w 0x95614982990b81 0xb66315862f1ac1 0x672185ca6f1519 0x2c7201ec19f007a))))) (q (q (q (q (w 0x27fa1abc3110626 0x1ebc3e243938ebe 0x13e6046824488a7 0x218a35cc0711b25) (w 0x1c421047e58f96 0x23760e88330919f 0x17aa4a2c6671415 0x27de319895b83b2)) (q (w 0x9824ffc6e90e21 0x2fc43544ae983a2 0x2bb65768a4695f7 0x31925b4c537162d) (w 0x33942764b6d8e96 0x16d4224812519fa 0x11420484e89717 0x245c0ec825d0a6a))) (q (q (w 0x1b6c5c588a90066 0x181447f899f17ba 0x269c57c84490c12 0x336a12ec5b516da) (w 0x18162278b2f0abe 0x36a2304c6e91326 0xeac6104b8b8a6a 0x26ac304899e9817)) (q (w 0x2f7436d87450ea6 0x2db44d38af904ba 0x182604083e484bb 0x97612e8b3112f1) (w 0x1812643c39907cd 0x182c4cf86e90db6 0x264c5ee87451356 0x269c12e89870c02)))) (q (q (q (w 0x282a12ecaf916da 0x198c5f6460186d2 0x18dc31a8a0a8c0b 0x2db603584208c6f) (w 0x1cda65cc081190d 0x1d1c315862f078a 0x2bdc65c8916998b 0x261c31685fd0406)) (q (w 0x2a64205808d0bfe 0x181c47f86bf0946 0x18ac04086bb12d2 0x13f2672c99f0c52) (w 0x4d42b98cfd8a0a 0x154c28284f09a03 0x3406680816b021a 0x2e1a672cce51151))) (q (q (w 0x17945d9842f010a 0x296c5e289c306a2 0x349e187894b0c3e 0x34c6088810f1719) (w 0xf8c1c18333183a 0x1b3c69383ab075a 0x269c3748cd108ee 0x32e448b830f18ca)) (q (w 0x187c30689870b5a 0x26ac4b484a31296 0x1aec4c98979198a 0x204314862b0d7e) (w 0xeb4612875e98cb 0xb9c0188b7d0f9e 0x10c4207828d1176 0x23454c82430482)))))) (q (q (q (q (q (w 0x34463288ff0416 0x113c224896909aa 0x1afc251894b0c3e 0x18a431580811326) (w 0x31964cf8cc51356 0x24bc65cc3bd07c9 0x1762632cc650102 0x2e1c3e24d3383a2)) (q (w 0x13ec1d583189a6f 0x298428289a70c12 0x10c0fc431987f2 0x10c420583188c13) (w 0x25a44438089085e 0x128c6728c6509a2 0x204314862b0d7e 0x22a44cf8cc51356))) (q (q (w 0x7b463887f48633 0x1d412f826100e2 0x18b43178969085e 0x319620584a30102) (w 0x281419982930f89 0x187c0428163170e 0x10bc638c30f1296 0x296c1a983af075a)) (q (w 0x245c18785f70406 0x128c316862b18ca 0x2aec04889690816 0x20435e862d0506) (w 0x26ac1a386290c56 0x14dc2c84091998a 0x252c30f8bb31022 0x5ac18b889a9577)))) (q (q (q (w 0x10c41fe8b870ec2 0x10945ed82609137 0x103455d889b00ea 0x1ba4040894b081e) (w 0x97a5edc5ad19a2 0x10bc1018c6580ea 0x3844b48bdb1756 0x18ac04086bd0946)) (q (w 0x264c66289ab0c52 0xe1c60e40e18122 0x282c58b8d2297b7 0x28a469383ad17b6) (w 0x187c2d686cf19a2 0x1ba423b830f1296 0x58c4d18c70983b 0x43c1c388909347))) (q (q (w 0x96c0e88a050662 0x2144d183530406 0x1adc1fc843100ea 0x11dc4b48c1d130e) (w 0x187c0708917061e 0x20435e84a31296 0x33144d586290c56 0xf6a070c0911326)) (q (w 0x7442ed89870066 0x234218824107f2 0x38447f820b12d2 0x1af425180911326) (w 0x246314862b0102 0x17d4070c08d1951 0x18b4315811911fe 0x1d8408783368233))))) (q (q (q (q (w 0x2ba21edc3fd0b7a 0x1ade21885c300ea 0xd7458b82031685 0x16f4198830d0622) (w 0x252c2d686410d6e 0xc3446e46b78102 0x1adc4c38cf90baa 0x291c38885370a72)) (q (w 0x251c48b83dd0706 0x1ba4040862d0c52 0x1ade08c8993077a 0x81c55d84db07b5) (w 0x2bdc1fd85eb048a 0x10c44a5861f03b2 0x2a64206840f011a 0x33c4cf8cc51356))) (q (q (w 0x1adc47f80d1122e 0x264c224844f09aa 0x20435e84a30232 0x26ac4b486290c56) (w 0x269c048892f198a 0x267c3ab89790e9a 0x4641de86b70b4a 0x128c048892f12d2)) (q (w 0x18a4141862b0d7a 0x25e466289ab0102 0x267c3a689a70eae 0x5ac07d86ce8123) (w 0xff43b0810f0626 0x2b8c19940cf8862 0x1d8408783130233 0x103455d80cf010a)))) (q (q (q (w 0x1ba4040894b081e 0x26ac4c985ad19a2 0x35dc3dc8aba819f 0x10bc2f3807d0cda) (w 0x264c2d68cd1019e 0x33e4d5892f077a 0xccc367810f1025 0x1cb44088b1706e2)) (q (w 0x162429b8641137e 0xf741c18a470e22 0x24bc1de80cf094a 0x1ba4040894b0c3e) (w 0x264c2d68cd1046a 0x1dac40b40cf9356 0x291c087853706e3 0x30921edc94b148a))) (q (q (w 0xe141ee8b8d0756 0x170c0ef83db0706 0x252c30f840f0846 0x2f6c23b8c1d0102) (w 0x16b4374830f0d9e 0x291408883da8d6f 0x282c1d58a3287b7 0xf6c1c1838507ba)) (q (w 0x187c35b8bab0426 0x11dc66880811296 0x1b3c5ed8c1d094a 0x33c2d686e9061e) (w 0x16fa067c9931356 0x21421285c303c2 0x103455d87af1136 0x3344374894b081e))))))) (q (q (q (q (q (q (w 0x3043fa41e18b5a 0x1d8407583db81de 0x95c4438abb03da 0x1d404280890cda) (w 0x10bc2f382030426 0x2044a581e11756 0x24bc2d68cd1046a 0x282a0f0c917128e)) (q (w 0x1b3c389831504aa 0x19bc40888130b12 0x30945e28a33137e 0x12941cc83dd0756) (w 0x245c4a3892f03c2 0x261c2d68cd1019e 0x187c303860d1326 0x1ad437480811296))) (q (q (w 0x33144d5874d134e 0x2c72067c75712f2 0x8c0878385070e 0x7e412083350662) (w 0x252c30f827d03a2 0x30120f0c91711fe 0x14dc0eb81ed821e 0xe0c52383310666)) (q (w 0x12b4252840f07ba 0x17641fc8431085a 0xa0c535830d03c2 0x252c31686290c3e) (w 0x245c47f808d0102 0x1d344d383bd0bba 0x1d5c4bc8cc51356 0x4dc4e541e1933e)))) (q (q (q (w 0xd4c0e981d70272 0x30f410583ad0482 0x16d40f0892f061e 0x252c30f85dd0c32) (w 0x23412e8cc51356 0x245c4cf80cf11fe 0x9f6188833083c3 0x105a26dc4db16fa)) (q (w 0x2ecc02d86b5900e 0x2a6462a816d07f6 0x12ec0dc8cc319f6 0x9145ff82cb09b6) (w 0x264c2ff898703b2 0x252c30f891703c2 0x26ac3a689a70dd2 0x2343ab8979198a))) (q (q (w 0x267c04880cf11fe 0xa0c1de85a483c3 0x32dc5be44db8bba 0x17641fc8cc30b4b) (w 0x22ec12081d1051a 0x136c497820b0296 0x18a430f85dd0c32 0x267c66289ab0c5a)) (q (w 0x136e47f808d04ba 0x136c4c985ff0065 0x24406788ff03c2 0x2464cf875712f2) (w 0x33e2b1866d0e59 0x22a418c809112d1 0x78601782688123 0xc663b588010801))))) (q (q (q (q (w 0x136e2b985050b41 0x136a30cc2cb1791 0x1d9442646b78aa6 0x3ac1ed876a9123) (w 0x252c03a808300f6 0x54458943db8102 0x117c2cc489b8646 0x166246ec4ad0862)) (q (w 0x20be25683fb105e 0x1c6243cc4a310f1 0x1c66314862f0e9e 0xe0c0408be9137d) (w 0x269c3748b67133f 0x29ae04889790e32 0x29ac55dc5190a75 0x252c30f86a905de))) (q (q (w 0x1ba4319870f1822 0x2444bc8719134e 0x1f243d381bc94d7 0x2d9c30f89bf06d2) (w 0x25e438c89a70dd2 0x29ac17082db05c6 0x14ea574c09111fe 0x24ba29dc94b0c3e)) (q (w 0x1b3448b834f184e 0x326c63a88c5046e 0x1a84395853b08be 0x18cc38785191822) (w 0x25e438c89a70dd2 0xda45e24b138122 0x2c4c177869d1416 0xb6c1708ae90a32)))) (q (q (q (w 0x2d9c4a5861f14d6 0x1ba4319870f1822 0x2444bc8719134e 0x2d044b442ef91fe) (w 0x7441ec85d494d7 0x2b9c0468203048a 0x18a4315899312d2 0x24412e86970c5a)) (q (w 0xbbc4c388a911fe 0x208401f83da87b3 0x21c44384c101da 0x7441228075011a) (w 0x18e4251848119da 0x198c5d28b2f0d4e 0x1a5c04083d90bba 0x25e438c89a70dd2))) (q (q (w 0x22a447f809104ba 0x25a21ecc2ef130e 0x9021edc4851532 0xfe42ec81d118d2) (w 0x23454c84310816 0x18ac443c99312d2 0x261c454862d0c52 0x187c55d8a4695d3)) (q (w 0x2342094b139296 0xec410585ef0482 0x1f2c3e0880b0fd6 0x20fc30f8b1306d2) (w 0x33b41ed88ff03a2 0x2cbc61086a10c72 0x1a5c57485dd0cc6 0x25e438c89a70dd2)))))) (q (q (q (q (q (w 0xbbc4c388a904ba 0x23fc1ec82e105b6 0x116c55d42ef8122 0x1cb4608870f15d3) (w 0xf64177869d0d3e 0x269c374894b0c3e 0xbbe04889790e32 0x1a9a1ecc0870981)) (q (w 0x261a260c4810cd2 0x22a4319869914d6 0xcbc134469d8122 0x5bc1228059005a) (w 0x25a4573808d02da 0x252c396869d0e22 0x23fc38c89a70dd2 0x2341ec4a6b9152))) (q (q (w 0x252c30f8aba87b3 0xec41ec8c069683 0x1f2c3e088210fd6 0xadc1ea43d98c3e) (w 0x2d04523836907b2 0x18e434e8bc50d4e 0x130438c89a70c76 0x22a44bc82ef14d6)) (q (w 0x1aa21eac09111fe 0x13041ea870f15d2 0x1ba44a5861f14d6 0x2444bc8719134e) (w 0x20dc2b242ef85de 0x18e458943d58fb6 0x1ba4177869b0e5a 0x2444bc8719134e)))) (q (q (q (w 0x2f141d5808115c6 0x1c644d382ef0d36 0x1cb41ed809112f2 0x269c374869b0d3e) (w 0x22a404889790e32 0x1c42177c8ff05de 0x1c644d386e9133e 0x116c3b6896887b3)) (q (w 0xf6428c853b08be 0x1ba41778c110e1e 0x22a447f8719134e 0x90a177c9790122) (w 0x8243b043d9856e 0xe844dc43db8f8a 0x13064d386290c5e 0x18ac3508663110d))) (q (q (w 0x244454862d0c52 0x1cb434d869c8a77 0x331a38cc6e90122 0x25a234ec0910d3a) (w 0x24bc0ad850301c2 0x1a7c5058bc5075a 0x158c34e82db0d36 0x18e438c855f0ac2)) (q (w 0x22a44a5861f0c76 0x30044df469d8122 0x1c8c38287590102 0x1c441c186970b0e) (w 0x97437480910d3a 0x245c29d8c8a8e33 0xb6c1708a0b070a 0xe0c38c85890d52))))) (q (q (q (q (w 0x1c4429a85370a72 0x1ba434e870f1822 0x252c30f82ef0982 0xb62177c8ff0122) (w 0x1c3a16cc9ab0e92 0x2c9a29dc6eb0a32 0xf145a8469d877e 0xbbe17787199356)) (q (w 0x208637683850e21 0x15cc5c148379416 0x282a47fc15b110f 0x36143fa499f851e) (w 0x15cc2828acd1b0e 0x2cac1a847f592f2 0x18b43178b83026a 0x1a9c14886a0934f))) (q (q (w 0x1c3c1b48ad494d7 0x261c4b4863316ce 0x264c335866917be 0x18ac3748b910e5a) (w 0x1304177894b0c3e 0x26aa566c0910fea 0xeac5668ad5964e 0x26aa566c62b0c5e)) (q (w 0x18bc56689bf0d3a 0x2a7a34ec4c10c56 0x14e41f18b9f0706 0x25a425c85910a6e) (w 0x1ba43ac872d0cd2 0x2044a5861f0e46 0x130438285870d2e 0xeac12e80910fea)))) (q (q (q (w 0xeac56a869d125e 0x1c6234ec62b0c5e 0x1a76260869d137e 0x1eda38cc3fb0855) (w 0x116c35047f58f82 0x337254fc6390e1e 0x282c4b483f90902 0x27e431d85190bb2)) (q (w 0x2d9c3888713130e 0x1cac54f83dd0706 0xa0c1d583af075a 0x18b4314861f050e) (w 0x24434e80811296 0x269c17784c10dd2 0x1a742af8947125e 0x269c497428392f2))) (q (q (w 0x26ac0a083ab128e 0x25e434e855f0506 0xa0e3fa82188283 0x13043898aef0665) (w 0x18a60ad8b82850f 0x1fd64bc869d0abe 0x1f3417280d109ad 0xebc39587650d4e)) (q (w 0x1a5c30f844f0892 0x24434e82ef046a 0x154c2d089a70946 0x24bc1878287070a) (w 0x1ba42828b210fea 0x244260869d0abe 0xb640a0891712f2 0x1d64643414192f2))))))))) (q (q (q (q (q (q (q (q (w 0x1c1434b80810e46 0x24426081410b0e 0x2a9c1ee428784ba 0xbbe55489aa85b3) (w 0x157c315862f050e 0x1d641f242878d3a 0x1c1434b80810e46 0x161c12e80910982)) (q (w 0x1cf44d544498756 0x18ac31783ab0892 0x11260a0869d0abe 0x80c4d18ca90bf9) (w 0x24bc1878a5b06a2 0x264c4b484b91972 0x1cbc61087590cd6 0x18b431587230dd2))) (q (q (w 0x161c38286970102 0x130414389170892 0x22a40a0825d0122 0x157c315862f05de) (w 0x24609280818d3a 0x2020a0c12f1611 0x1040d1425d8292 0xbbe36285e8850f)) (q (w 0xe2a224c663165e 0x1a9a227c7650fbe 0x1e0c08944c1857e 0xafc2f444d78eb6) (w 0xa64354461f856e 0x18b625c85908c57 0x204284809102e9 0x1204353408184ba)))) (q (q (q (w 0x147436740918912 0x14762438b5a84bb 0x86a317c6410e21 0x86e1208245055e) (w 0xeca34ec07b02d5 0x1b9c39647838fd6 0x1bb438847f58e3e 0x245e2f086ce9153)) (q (w 0x1aa2497c6a11339 0x7941214947851e 0x60c0d741e58482 0xe2413183b29297) (w 0x1d7c3b387eb0fce 0x25a6147844e8767 0x105620a839d178d 0x1b3a4bcc3150f91))) (q (q (w 0x76c458498786de 0x28d20edc897115e 0x17e24c9c4491746 0x72c14449a3845e) (w 0xd7c1b083b50776 0x9413949a78102 0x189c31286ce84e7 0x27e63db821a9357)) (q (w 0x2a9e23f84870d41 0x2b363108b951349 0x272a56ac2910489 0x2ba60ec830f03a6) (w 0x1cc2577c0c100e5 0x1a92584c6f106d2 0x1a9616d82430576 0x2c4e2ff867d177d))))) (q (q (q (q (w 0x1b3a593c80d0019 0xb6c3e2400d801a 0xe1413e4b2b85c2 0x2fe15e80be84fb) (w 0xd241a582c10f89 0x1b243874b41862a 0x110423086a896a3 0x11841614ba397e2)) (q (w 0x2f6e1df8c58978f 0x2f7e2d8867d1975 0x3639286630019 0x174a392c7ff0f61) (w 0x2f7c48c47b18bfe 0x301e488891f1226 0x1ec260ec6311a65 0x277448c87b18b62))) (q (q (w 0xf0a4eec9111226 0x20414443c38102 0x278604089e08513 0x2a82438c08110e1) (w 0x2041ca4aa18102 0x2b3e0408ace872b 0x2cfa533c08114cd 0x2044ea4b3f8102)) (q (w 0x2d560408b5493ab 0x2de25aec08116b9 0x2045e54b798102 0x5e04080169797) (w 0x2f9250fc081143d 0x20400d4be58102 0x7e040801e8037 0x1fba3fec0810ff9)))) (q (q (q (w 0x20456d47ef8102 0x2dde0408b7695b7 0x2ada638c0811a11 0x2045454ab78102) (w 0x31d60408d3c9517 0x28021c7c081071d 0x2043f14a018102 0x321e0408d9c8fc7)) (q (w 0x2a122e2c0810b89 0x2041e44a858102 0x2060408abc8793 0x1a8433d82db0d51) (w 0x326e09f8856957b 0x21ea5fbc6ed17ed 0xadc5e24ca9802e 0x1d9463e4cb78576))) (q (q (w 0x20761d0881c98fb 0x32e600b801f10c9 0x32a265dc01f10ad 0x331600f8ca98036) (w 0x331e0f5864d0ba9 0xf9266ec079085d 0x359c5678a010782 0x28041ee438d871a)) (q (w 0x7c4244ce593c2 0xed45004ced802e 0xcc21dac3e707c2 0x180c6b64a018d92) (w 0x5c00d8cba99f3 0x34262de882c9977 0x234a691ca010e25 0x5443248d387a6)))))) (q (q (q (q (q (w 0x2cc4324d27803a 0x6740c181810512 0x32e2693cd270346 0x38a65cc865016a) (w 0x1dc0b64d33818e 0x35160c182889a7b 0xe540d1819d015e 0xf341e382889a8f)) (q (w 0x24ee49d899a878f 0x1ca695c2f71a55 0x21a210fc21f0196 0x1aea08ec11d025a) (w 0x4b6303867d05f6 0xbee26384cd1975 0x1a9a266c01b19d9 0x2e241444cbb8cce))) (q (q (w 0xadc10c4ced872a 0x33960c18ce49a93 0xf7417b8d4d833a 0x11e418180b69aa7) (w 0x27846a6819907ba 0x1d412b447999ca 0x3536335872e99cb 0x2a2a6afc2970661)) (q (w 0x1d8c1444d618eae 0xc441d84763878e 0x116c21547f38fe6 0x8942f4899088b7) (w 0x359631286230406 0xed45aa82eb167d 0x2d5618789aa876b 0xafc6b3c29918f9)))) (q (q (q (w 0x26f450984789adb 0x1a042fb49bd8732 0xa2454983ca9427 0x31860498c608797) (w 0xa226b8c66316ad 0x25442e4d738cae 0x363e56783449b0b 0x17a2630c2f918c1)) (q (w 0x23a2333c6670422 0x4fc43d48e98c72 0x151c2aa801e827f 0x364e5248bbc8aab) (w 0x32a25a2cb451795 0x170a2a3c5470aaa 0x1f40b54555865a 0x326e0a28c9a9797))) (q (q (w 0x1cf2654c6610bf5 0x2a1224fc1b7093e 0xb5c3534a85878e 0x183e30786e29b3b) (w 0x34ae1de8d2b1509 0x23426d4c38317d1 0x36f61a98db3856e 0x34726dfc8910c85)) (q (w 0xf341b24d1d8372 0x370626585a8879b 0x23426e1c1850335 0x84c5e44dc58526) (w 0x32a62058ca89b93 0xa226e5c0c901d5 0x78a6e6c2f905da 0xa4c227445388a6))))) (q (q (q (q (w 0x10ba6e8c3691b9f 0x7442eb4dd38976 0x2ba60eb8ae89bab 0xf0a6ebc2c5143d) (w 0x376639c81fd83fa 0x1ff24f2c3a113c9 0x126c5f046ad8d5a 0x2aaa3fec6f70e6e)) (q (w 0x6e436f4aab8372 0x9143dc8b2a8dbf 0xb3c1b1421b8436 0x376e2948cc497c3) (w 0x27826eec1811381 0x32c1444ddf8ca2 0x378e03685f89bc3 0x213a6f2c68b0bed))) (q (q (w 0x379e00f80170036 0x37926f4ca7b16ed 0x1b0a6f2c2890102 0x1944144464f8c9e) (w 0x37b60c485329bd7 0x266a654c2031951 0x208e0ec89371046 0x34ba6f7c3c7036d)) (q (w 0xaa40cc4d2f8bfe 0x37c61e388708553 0x379a6b9c6fb1ae5 0x1c826f9c57d0b0a) (w 0x35ce1ca871d1ae6 0x2a526fac22b0799 0x19944a24df780fe 0x25160e983308ccb)))) (q (q (q (w 0x344a6fcc07f0485 0x14140994d138a12 0x336e2838cda8267 0xf2a4eec70513b9) (w 0x1d1c04f43cb959e 0x23a631088e8813f 0x199231bc6210c6d 0x84445d46658c46)) (q (w 0x10561e284149177 0xeca5d1c3eb1745 0x4466943b386d2 0x1c7c27785d11a9e) (w 0xd142ad833f0da6 0x1c1a1d3c3a70262 0x1d1c20a45af8b5e 0x1c1e6078ba2882b))) (q (q (w 0x1c7439086fb1bd5 0x2240b74ba3872a 0x37ae1d58c3c9a9f 0x1a8a6fdc6d306c9) (w 0x2e743b14dfd8532 0x1f9433d4b9d878e 0x1f960c281b28cf7 0x21726ffc1d70669)) (q (w 0x19f42fb4e0182ae 0x380e0e581cf11d6 0x4fa38ec6d10e39 0xc4c19a413f828a) (w 0x15242ab84cc828b 0x381e08f8a229c0b 0x13c26bac55b1ae9 0xbc450f4e098086))))))) (q (q (q (q (q (q (w 0xbcc1f14a1f87c6 0x1cf2705c3a11746 0x72c1b04e0d8d12 0xc4419a4e0f839a) (w 0x383c6f8421b8436 0x2b409781a29c1f 0x384e06481b69c23 0x123c07545758aea)) (q (w 0x176270ac0c9036e 0x1aa270bc6550806 0xf9a70cc297051a 0xf9e1d083e11bae) (w 0x17f2162c2c50511 0x2baa6ebccc1091a 0x7c45784e1b810a 0x33940b54e1d8b62))) (q (q (w 0x20a41fe8a1c99cb 0x11a42044a1d83be 0x38861c18ae09c3f 0x382a711c0290b85) (w 0x156c6efcd751bbe 0xcca713c74d1c4b 0x47c43d4e298622 0x2bf608f8afc9c57)) (q (w 0x115400d801f07e5 0x38be20384031c5b 0x2e8a56dcadb09dd 0x1282718c1cb0456) (w 0x1d7c4fc4e338816 0x38d60b3843093f3 0x2e1271bc7f70801 0x11541fa4e398412)))) (q (q (q (w 0x29d61878a749c77 0x135a66ec4bd19b9 0x38f607884d78012 0x38fe1d7820514b5) (w 0x13ba720c0c101c9 0x1f2c3794e438b9a 0x39163248d2e8de7 0x10246ad4e4792e6)) (q (w 0x392e1878a4a9c93 0xb52726c54909d1 0x12b438c4e4f8d0e 0x139e27385d88e33) (w 0x3946445808912d9 0xc9a729caab10f9 0x395636b84ef0206 0x356272bc2af16f9))) (q (q (w 0x2246e94d598ab6 0x23161fc88c49cb3 0x18262ec860909dd 0x300a712c8cd1c49) (w 0xcf272dc5490aae 0x39760e481cd0736 0x154437c856d13f9 0x15440228e489cbf)) (q (w 0x398618a8bc89c93 0x17f2731c6f91ab1 0x8b6346822d083a 0x15447248d9f0b51) (w 0x1a3634a86be883b 0x2f0e37c8bc31c99 0x1f226adce2f1ab5 0x18c46ba4d9f875a))))) (q (q (q (q (w 0x6da724c1d90bd6 0xa22298c1af0a62 0x12e45c942f585ea 0x27ce4f988889c9b) (w 0x30021aec22f06b9 0x82c2244c0185ae 0x7ce10581f29ccb 0x7ca733cc010e5d)) (q (w 0x20c57541f38cc6 0x39ae33c89a89cd3 0x39b6318810d1139 0x39be39682bf0ced) (w 0x186a363c6c71386 0x7442ec85db0b62 0x1aa412283f90c62 0x270e171808b1732))) (q (q (w 0xfca5ccc74d1201 0xc145204e718096 0x24ec49b4a418e9a 0x1884311892e9277) (w 0x10ac0148400925f 0x1b442fe4029885e 0x444087876a9ce7 0x247c09889bc9ceb)) (q (w 0x77c7114e7791d6 0x102c2f74e2395d6 0x5460a88e009cf3 0x38064478c2b1581) (w 0x39ee23684690ba5 0x22c273ec12509d5 0x12dc3504a099412 0x38963a68e249cff)))) (q (q (q (w 0x361272ece5d1171 0xa345d24d858236 0x3a06017842c974b 0x325a741cda312a1) (w 0x7dc1234c97844a 0x20762ad881c848f 0x30ea742c7650f99 0xeb43984c3b9afe)) (q (w 0x125c3484e878de2 0x17d454782889d13 0x1b4437e86ff01ea 0x1d1c33e8c710e6e) (w 0xe0c63c40f5877e 0x15c43a48bdb07c6 0x259c1df84b912ee 0x2674607892f05ae))) (q (q (w 0xf7a39bc92d1352 0x2ec44d44a8f967e 0x26140ec8c669763 0x236c39b80f50bfe) (w 0x2f6e49689a91322 0x303e4ce84b9125d 0x236c39b860701e9 0x3d64c8892d1352)) (q (w 0x267449784b912cd 0x2f6c07a88fc8e6f 0x24540ad8bb081eb 0xd8a07ac92d01ea) (w 0x56c49648cf919e 0xefc5a78362925f 0x24bc4d486250c46 0x13ea07ac0f5125a)))))) (q (q (q (q (q (w 0x157c689492f8a0a 0x2d3e49687231cd6 0x2ec631286230bd1 0x24b25dfc67f177d) (w 0x56c27f46298c52 0x18a62b9862897b7 0x31c60ad8d651781 0x4346b2c55b09dd)) (q (w 0x16241fc8b0b159a 0x39ac54c842d0b1a 0x23f43f0808d0e46 0x157c0ad896718e2) (w 0x25dc45387231cd6 0x24b407a8b4f0c52 0x18a6088876081eb 0x2a3e10e8305151d))) (q (q (w 0x16821edc20507b5 0x1752566c56d0a86 0xc041444b4f8b56 0x347e68f850098e3) (w 0x4441ed8b8706a5 0xf92735c30f021e 0x2d0a36dc25f0db6 0x15142d14e8b8422)) (q (w 0x3a3661a842e8a8b 0x4d40b54e8f82da 0x7340e786d69d23 0x19441cf87209d27) (w 0x21bc51084548ca3 0x141453085510742 0x141420e4e958e9e 0xabc1224e978e9e)))) (q (q (q (w 0x3a660ec808d15ee 0x15bc49789eb1b35 0x3a5c28281331ab6 0x33924f5ce5f1d2a) (w 0x1afa672c1cb0392 0x1f0c47a4d9b892e 0x6c2104e5f95ba 0x15a42a24e95891a)) (q (w 0x158c33487328a8b 0x124435784d29d2f 0x2b42357c73d0e72 0x5541f947398a96) (w 0x18cc4164ad182ba 0x940b44e9b8c76 0xe441c04e9d82da 0x153c27443818df6))) (q (q (w 0xe1c4a24e9f9c5e 0x3a8629b8440928b 0x5b402880530bd9 0xfd427d4ea3945e) (w 0x3a9e29a843c9d4b 0x10a40b6826902dd 0x16b475185c307fa 0x3aae25e89c29d53)) (q (w 0x191e3e588550c8d 0x23a25fec4b317f9 0x1a82756c6ed0dd6 0x2cfc1f046658cca) (w 0x1b863a986e087c3 0x17e2757c55f16b5 0x3312758c1cb039e 0x2122759c57f0af2))))) (q (q (q (q (w 0x14342d34eb595ea 0x3ae637b8e929d6f 0x116a75dc55309d1 0x15c4497445b88be) (w 0x73c0e485d49d7b 0x53c68f8d129d7f 0x33bc66f4d1f8a12 0x72432485d899bf)) (q (w 0x12145054cef839e 0x6dc24c85029d83 0x84c20785ee9d87 0x3b1e3f4838a9d8b) (w 0x224c764c50912b1 0x1a82449c8930292 0x12342104ecb91d2 0x1d242b88eb69d9b))) (q (q (w 0x326664c88b89d6f 0x23060e781c91181 0x742fe84191511 0x73c0e58019002a) (w 0x72c0e68c769513 0x316e62d85d898ef 0x7443283bd18ed 0x39f263bc019002a)) (q (w 0x12e428485910a6a 0x23441d687649d9f 0xd4c1a887ab056e 0x2f5c042816503c6) (w 0x3b4614984b90eda 0x1ecc459823703c5 0x1fdc40082b50eca 0x230420086a90d42)))) (q (q (q (w 0x3b441fc845f0062 0x236c5228a050526 0x31dc18785b50972 0x59c5c984ee846f) (w 0x35e445c48c1821a 0x164429a88c1046e 0x734767886914a6 0x7400a84b90392)) (q (w 0x295c2ec42378032 0x3a141724a578816 0x1aa435082b51727 0x113a6bcc633070a) (w 0x23ac7438c510cd6 0x7746bc88e71d72 0x11ec5228a050706 0xb7c45c4c5191b6))) (q (q (w 0x21a40dc88c118a2 0x294c2c885351d9e 0x31dc25c82371096 0x8de00c801d002a) (w 0xb7e3a583a110dd 0x23404487d705c9 0x162c29c8e8f0882 0x31462af88db1186)) (q (w 0x2c7c3628cd113d1 0x1c8c284886918a2 0x230c00c8015003a 0x1224165853b11b6) (w 0x1aa435082b5046e 0x21a26bcc6330972 0x23ac5ca850918a2 0x6400a801d1af2)))))))) (q (q (q (q (q (q (q (w 0x8dc24482cb0a76 0x12e435486a1056a 0x322c45c4c518c66 0x14e41c18a0b1042) (w 0x1ba45ca8b670a6a 0x18cc29d88db1186 0x6400a801d1096 0x10ac1fd89e89af3)) (q (w 0x31446bc84fb0816 0x1a841658489056a 0x212c319853b0d52 0x230c00c8015003a) (w 0x8dc2af84b911b6 0x208464c4c5191ce 0x1c3c1c185391416 0x230c0e481cd0e22))) (q (q (w 0x18e44f44c9991b6 0x32626bcc8db1186 0x12e46bc8711128e 0x239c74986e7046e) (w 0x12247178c5a928f 0x316e0e781c908fa 0x5946128e6106a1 0x21a4218808500fa)) (q (w 0x23442ec89db07f2 0x166438986310c76 0x7244a385370a76 0x1c8c46d88c3039e) (w 0x1bf463b8c5b0dce 0x6400e80151d26 0x12e411b88e718a2 0xc3c18b83b2928f)))) (q (q (q (w 0x1f40b2835306aa 0xfe44348431010a 0x1c4c31885d913b6 0x7429b853b0b32) (w 0x73c0e48019002a 0x3a4c37387231186 0x1aa415a86a08767 0x251c52483b31af2)) (q (w 0x8dc63b84b918b6 0x3a4c37e872311ce 0xebc76543b398a2 0x219c3318bc5075a) (w 0x230c00c8015003a 0x17f24a3c8eb11ce 0x111c349865d14ae 0x251c7498703089a))) (q (q (w 0xecc47585610ac6 0x72413c869718a2 0xa1413f81cf0396 0x9e611b8c770972) (w 0x3ad42ad88c102d5 0x4d44348849011a 0x3ac428185090c06 0x1a5c5448b4909f6)) (q (w 0x385c2af84b904fe 0x8dc13c81cf0392 0xa1600c801d002a 0x274c3e783690f81) (w 0x5941728e5d148a 0x3474218876d02ce 0x118c31e8461151a 0x1a9c53286a11176))))) (q (q (q (q (w 0x31dc25c88db1186 0x15842da82790e0a 0x198c44982370ac6 0x5400e828510ce) (w 0x752142c8eb0032 0x1a8431b83b3875a 0x219c2d686630cce 0x158463b84b91186)) (q (w 0xa1442588eb0ac6 0x7411b82791d72 0x18da31ec019002a 0x1cbc35083ad075e) (w 0x296c02882188ccf 0x10bc11a8e5d0f7a 0x115c205861d16d6 0x1cac54485fd0bee))) (q (q (w 0x1b6433386610cd6 0x236c46181cf0396 0x158c2b08c770972 0x1b9c2ee82851096) (w 0x3ae4475863d1d26 0x7400a82370d2e 0x238a0e7c2790032 0x73e13c81cf1a6a)) (q (w 0x179a11bca4510f5 0xcca13cc5e919c6 0x2322142c6c90e16 0x43c5e441cf839e) (w 0x13ec7668b5e8c7b 0x1c2e23585a28ccf 0x199a461c8410ac9 0x24ba333c7490ae2)))) (q (q (q (w 0x213c1fc842b0816 0x154c282857309d2 0x5446dc6b70946 0x73c4668019003a) (w 0x5a409a8a3e839f 0x251e0ad8b9c91c7 0x219a52bc50b09f5 0x198433182030bfa)) (q (w 0x56c43289d306aa 0xfd41fb8503026a 0x52451849d3839e 0x14246d84a318a1a) (w 0x73c1fa8ebc94cb 0x157c529884e9513 0x31460e783f50a06 0x31061fa85071881))) (q (q (w 0x316e2af85071d49 0x1ccc4338661189d 0x73c1fa83f7146a 0x31de2828c02989f) (w 0x16440e783f314b1 0x28c46018de70972 0x1114228844b07ea 0x28c62af8509039e)) (q (w 0x524518850909f9 0x9c2518c1cf07ea 0x296667d8d1d0ac6 0x2343b68a71170d) (w 0x296417281f30416 0x1f143e087cb0f9e 0x12e45f686a10522 0x15cc4974a718cc6)))))) (q (q (q (q (q (w 0x211c5388c999806 0x114422583f507d2 0x28c443481cf088a 0x3262671c3af075a) (w 0x1114228844b07ea 0x23a43874c99839e 0x1ca46bcc5610ac6 0x14d42ad859110ae)) (q (w 0xfa40b5816d1182 0x213c51888690972 0x272a72ec3af075a 0x2b9c12082e10062) (w 0xd241a68139026e 0xfa442383ad1cba 0x213c0468bd70b6a 0x105a4e5ca3110d2))) (q (q (w 0x18c43fb8aa71006 0x74401885d90802 0x16440b0845f0436 0x26ec2af887b18a2) (w 0xfdc09a805b0a06 0x73c1fa83f3108e 0x12e4434808d0b6a 0x140a10dc865109e)) (q (w 0x23040ad85351a36 0x219410d816b02da 0x12e454b8bd71396 0x2341d581cf07ea) (w 0x86e5188869109e 0x23410d8d011805 0xfcc301884f1092 0x1114228844b07ea)))) (q (q (q (w 0x17745188869039e 0x17d416786928437 0x295c30e49cb8bf2 0x39ac5954a578ae6) (w 0x76423d823f05c2 0x295c601803310f6 0x8844328849075a 0x11441f488470456)) (q (w 0x212c5188869088a 0x112c39189cb0436 0x1a5c1fb81cf07ea 0x5846284a578406) (w 0x2cae1878353026a 0x4345958d8f10f5 0x2b3c11b4b2b839e 0x326459583dd0706))) (q (q (w 0x2194118824b049e 0x272c51888690756 0x73c1fa844b0e46 0x295c101869707ee) (w 0x272c10d861c846f 0x73c1fa844b0e46 0x8dc112869707ee 0x93e28384ec8497)) (q (w 0xa6c381874b07bd 0x2abc36b8b47067a 0x21ea19ec31b159e 0x213c046833d15ee) (w 0x8dc11288490496 0xeac228820314ae 0x86c4258a3110d2 0xfd422587231396))))) (q (q (q (q (w 0x8de34b83f7039e 0x92e11b83ab1991 0x1f2c3e78a5905c9 0xcf635082910f82) (w 0x213c64c84b917da 0x19841f48847046a 0x8dc2fe8693055a 0x1c8c5188869075a)) (q (w 0xfdc0e783f50896 0x1c0e12588650d2e 0x1c0c4248ae31495 0x8dc2fe89fb0756) (w 0x1c8c4e5821b1096 0xfdc0e783f50896 0x92c432830f0d2e 0x2fb41d6833c8497))) (q (q (w 0x325c42788650972 0xfa442380331092 0x17f434982ad0cc2 0x86c11b824b10f6) (w 0xfdc1fa87231396 0xeac51888690d2e 0x86e64c81cf0896 0x8de4278ce310c9)) (q (w 0x92e4328ce31bcd 0x56c10d823710cd 0x8de0e783f50a06 0x92c19ec15b1781) (w 0x8dc2af84490406 0x73c222844b08a2 0x2cfa10dc21b10ce 0x345c42b4237818e)))) (q (q (q (w 0xc3c43d424b937e 0x86c125444986a2 0x92e0e78c5b0a0e 0x274a381c50509d1) (w 0x86c3988a318abe 0x28c610d8a3094af 0x80c18d812710c9 0x219c33085fd0dae)) (q (w 0x1b9c5188a350e66 0x86c1fa83f714ae 0x195c4dc4127839e 0x8ac43883950c3a) (w 0x2194627815b077a 0x17d42fe820314b6 0x21ec37388670cc2 0x49c3988a350e66))) (q (q (w 0x1a5c2af89bf10ae 0x86c12583f507ee 0x49e10d89d3039e 0x73c0938c4110b9) (w 0x49c2c1885c8437 0xfcc185884e8497 0x4d40b4810d039e 0x73c1fa824b0a06)) (q (w 0x1c4c31d83888617 0x14ec0e087e917ee 0x1fdc40085210dd6 0x20ea4e9c40113d2) (w 0x18e42b38abd108a 0x5ac01789d3086e 0x2a6404685dd090a 0x1644424861b0eda))))))) (q (q (q (w 0xca40988ea7137a 0xfcc1f488470d2e 0x30c442b81350436 0x12e4281815b10ca) (w 0x73c1fa824b109e 0x1c5210dc12710ba 0x36ec4688a79183a 0x3714522483b861e)) (q (w 0x20ec29a88c1140a 0xc3c4eb8353056e 0x299c25c821b10f6 0x56c42b8865109e) (w 0xfdc34b830b1862 0x4d422283f3108e 0x73c1fa824b0a06 0x29942da812710ba))) (w 0x13ec22284510896 0x31dc0e783f50496 0x1144225844509f6 0x86e0e783f50496)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(4,548888),(6,1000293939306824141793743487026),(7,1805979735667294212),(11,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(20,11953940563712092479558),(25,1026920227352682521),(26,936845489248256133),(30,120958896783493),(34,14765719685),(52,113260906021007),(64,1040433780048076967),(72,62128782958640),(75,999908531435126919),(79,140203907276969),(81,92369178460297),(82,131956429430928),(84,901258132033129809413424119852),(92,314474250590041288352117391426),(95,1216014784571498502),(103,572024229798355023),(112,896260311211122713),(122,876598),(128,1491011),(130,218259904036963),(132,100067639189659),(140,855780689780817940),(142,815235105438089240),(145,118757524570245),(147,657599221734563953),(150,77380661380311127124451497),(153,16980385925),(159,810732055700734004),(160,125908847100037),(162,29139474219027),(165,463901001410486280),(168,1144014920800567422),(195,986386184996552851),(203,8154397711225463095432),(223,224307217989731),(224,213861857525859),(225,216060880781411),(226,138554573168781),(227,1639378441399312433),(231,1335409),(234,69826370846779),(237,684616420914790424),(240,2545947948336170573830),(241,10773348923201055662084),(242,88255274414892394825711620),(246,17614096554156082120614521895129235460),(249,4685981958108659130390),(252,810742502202318980),(253,1026919682631073957),(254,1148557008569884834),(255,1026919682362613892),(256,1026919682631049348),(266,262460819745340580137078677510),(267,10847144912193109426215),(268,10847144907794660253702),(269,1031404588010340465),(271,7305698876042572267655),(278,1040455772629491847),(280,819750800968704134),(281,1035923583082487942),(283,103914721648783),(285,8154397726069541183630),(286,247720521641435143),(291,1062975421308903557),(293,1004382990246117489),(294,16980517069),(295,16711712916),(298,55531914371117),(302,441403896880578610),(306,140203907317905),(308,2435204417556077133828),(309,127004935594119),(311,108312969494662),(312,15053034108739421585474),(313,22542538678277),(314,1806001728584532012),(316,12027772588649064546376),(318,68723436593188),(321,262474118076930293647676858374),(322,563017579627978772),(323,990900232534524037),(324,102266259734690),(340,1067456477390913684),(348,30239925592079),(353,307042076661112988414421516332),(354,860289795288826018),(357,68726255132717),(358,125355601207437),(364,855780694613246044),(367,139104932700357),(375,67627347927078),(378,8892168410377017901201),(381,9298172442926566744188),(396,30225949706249592599789572),(403,837769598330101906),(414,1499302),(427,2150190453584401461496005454520324),(429,436900846270357521),(430,1040435979809603719),(440,3320787768321882767364),(445,100617260703879),(446,13154820249),(447,15168135323),(448,1139515171880190099),(454,9445764389571103309972),(455,17181196433),(457,2435078316766309433348),(458,139100905914530),(459,1085494515132055688),(466,1026941673937477800),(467,2072757),(473,69826370822199),(474,140749770662050),(481,140200551743650),(483,105015642783906),(484,77078245444448234050519202),(485,1148517422460141730),(486,824256600089084054),(490,32040076422541273222185026),(492,283753167957860360),(493,2150098843603716459575852614696964),(496,140750240465058),(499,140754468700322),(500,80273342496835),(505,887298196832829572),(506,896305396087570564),(507,124804368744580),(511,1459208065542299652),(512,1459221259950268420),(516,125358017388676),(520,1468229558850879559),(521,1468216364308684806),(522,140203907596450),(523,1468229558850871302),(526,1153060608130425048),(528,126457663250566),(538,1085481321462112396),(540,56631425687559),(542,14765555893),(544,15053020595190753755202),(546,923326993851793540),(548,54407048935482758047129622),(549,932334193106534532),(551,4575269945379467411500),(552,986377388634980484),(553,262473513614020486333089488900),(554,119860593524899),(557,51132458672198),(571,572013781216305199),(572,6936750483770304528516),(573,454893802491289620),(591,77078245453459833969164438),(596,37782953708079925550268453),(602,436889300592893960),(608,508950742586228783),(609,2271899778577775274351287710793772),(614,981897982156013608),(619,108097937136992260),(620,463926291520200745),(621,15101296848),(623,213861052080146),(627,584376917884796147473245946020),(636,328789163828871193),(648,17181909217),(649,16980385940),(654,572025878461669447),(655,32040076413527476763377691),(664,120409275154574),(669,68726725271643),(674,1153060607929049304),(675,8302030241950336450612),(682,3726683693039764267029),(698,1013423728363749521),(722,2576143350271125651360332959236112),(727,17181941941),(729,15436906723),(738,981897982156251301),(757,59380540940324),(768,2150158270771006118244577354039340),(770,4685981958111477964848),(772,584376917884791648271597928616),(775,136904567357609),(778,3800484172986658979881),(780,20771337619641134942900394858547036164),(783,56631426015279),(788,119988322805674200805818374),(789,508950742452011053),(790,508960090515800137),(791,563017030409093165),(795,279807395833728110513388732462),(798,17613609726801040847736056702350442500),(801,13429734148748914294828),(802,13429788193594314162220),(803,307042076882518952194490089516),(807,77380587593332631719747760),(808,1153060609002799277),(812,8449626711987856973988),(813,131957302001805),(814,1135039063399170220),(815,1135037413527748780),(818,2292179711394285029385142635282476),(819,1148544363917934726),(825,13503584177088541540430),(826,118757322907719),(827,13503521126143398363182),(828,8523702366),(829,311994441502579288907440308268),(833,9445881516150320914622),(838,5192925804921273132636621099106478),(839,1144046262788341934),(840,1080995317645164718),(841,1144046262788145326),(842,1144045712428351662),(846,184661330094096391),(850,4169450593401734242312),(854,1148550411768438946),(855,77078245381397841012424894),(858,1787985132394176518),(859,1843408),(860,14496882823),(867,110621398472192531379150926),(877,75263639013719353637257352),(879,436871705521192977),(880,16712081624),(889,277332120402588641210264829996),(890,15053110685878018891834),(897,15101296836),(899,123314603001751481291939888),(900,118761148956822),(901,9445746397715736699085),(908,454916893846347846),(910,1153060608063275196),(914,2662693),(922,125357547167876),(923,16107004001),(924,2089179),(927,1040435979809603753),(941,1751936540138848260),(942,122058542596243),(943,1769950938648330244),(944,1787965337157812228),(945,8191178623127905386646),(946,1751958533056086060),(947,1823994134176776196),(948,3318039),(949,1842008532686258180),(950,360328106927792153),(951,3252489),(952,3318025),(953,141295700902000),(954,3219725),(955,572024229395554366),(956,3318029),(957,3186959),(960,3318031),(961,1765480327390117934),(962,3219733),(963,3252501),(965,3318037),(966,1144011620587798544),(968,3252503),(969,132506654990481),(970,1153060608666992819),(971,3350807),(972,887253111956381721),(975,3318043),(979,3318049),(980,3350817),(982,3219749),(983,3252517),(984,1085497268072390852),(985,3350821),(986,3186983),(988,3252519),(989,3285287),(991,3350823),(992,1769972931565568044),(993,83572547723273),(994,1783483730447679532),(995,2662705),(996,1819512527466643500),(997,1842030525603495980),(1001,3285297),(1003,3350833),(1004,14352044320389790793794),(1005,14499618272979467206722),(1006,14794766178158820032578),(1008,14899396679),(1009,9335115471767049961634),(1010,122060489080982),(1012,3350845),(1014,9150557950242924298360),(1015,1148550411030200482),(1017,15089720408761308700718),(1018,76473265944723366846775390),(1020,3219781),(1021,3252549),(1022,1153061709319626942),(1023,3318085),(1025,3187015),(1027,3252551),(1028,3318087),(1030,14942340130748496445506),(1031,222657145102354),(1032,14610298737421724516418),(1033,218259098591250),(1034,219908366032914),(1035,224306412544018),(1036,1071983720075485350),(1037,56631627382820),(1038,1153060608935755924),(1039,463924644199129120),(1040,68726724976693),(1041,76775275867527267179995177),(1042,3911173669917072728105),(1043,262470492037476336092465086468),(1044,454892702778163205),(1045,463901000940683272),(1046,2028404386586195586886435954900998),(1047,3726683708984293662752),(1048,1117012568180719693),(1050,3187055),(1051,20771378196846996932004104412875571244),(1054,3318111),(1055,463893304023654407),(1057,563017029805285453),(1058,3285359),(1059,80273342496875),(1060,756685010740740136),(1061,1026900988382969956),(1063,80273342496840),(1067,1134987379439861884),(1070,1143994578694602878),(1071,1080944183911415920),(1074,819735405523927094),(1075,1035908187637710950),(1076,684627416702812184),(1077,1008886589873487968),(1079,1153060606586691772),(1080,1040435979809554582),(1084,140752589668433),(1085,810728206269186100),(1091,1843350),(1096,1643872141999194156),(1097,1335320),(1101,1499283),(1102,486444288650321940),(1108,68726724984891),(1113,33539064520742),(1115,495452588020785190),(1117,56628540219439),(1119,128106796458149),(1120,8116927720536781561877),(1121,1837521430901375054),(1122,887268506998317097),(1123,1143998428126150782),(1125,508962288800735305),(1127,8486430124843791212694),(1128,4649056922774018572332),(1129,1148555359436914863),(1130,454900949786730537),(1131,4169401060404647632913),(1132,4686036006804967432272),(1133,123704857116804),(1134,436891499951816712),(1135,92919001415815),(1137,734116428223029268),(1138,631419243840446821342454792354),(1140,309519165997544756919495245870),(1145,756686660008181800),(1151,1843383),(1157,2150098844208105591415721020260358),(1163,4501505510174120886311),(1168,14497120409),(1169,1117012568181407864),(1175,15101313222),(1181,76775239046120354976940086),(1183,14496727109),(1184,1777731),(1185,756688860038086696),(1186,562979093835259945),(1187,999899734134243473),(1188,1153054008510218385),(1189,104466155225230),(1190,125358822293636),(1191,8855473082259450224692),(1193,100617059377302),(1195,1116972980930379896),(1196,14496768150),(1197,486445391383273513),(1199,508929300297359377),(1204,4575269945379467436078),(1212,14905446623357811671084),(1219,441397847553171506),(1225,6752183940748373975134),(1231,2150158270771006118243477641109550),(1233,8560329705973257527431),(1235,100617260728470),(1237,7181320242),(1244,139105000063164),(1245,104465887043734),(1246,99517145038996),(1247,69827377741886),(1248,95118830026900),(1249,5030631862141673035567899817091089),(1250,108313439240333),(1251,140202229752006),(1252,463909248217432086),(1253,76775645027646455489872070),(1254,71335183677961894102401192),(1255,572024230469492798),(1256,328780366661992465),(1258,1013422079700615318),(1259,34088551882774),(1260,1153061709319864540),(1261,2089113),(1262,76471790025011701868167220),(1263,141303955292256),(1264,12819202210),(1265,60480052568134),(1266,17114833116),(1267,141295700902008),(1268,38085074455495893286748226),(1269,16980385975),(1270,1148541614937571544),(1271,140754603163870),(1272,140200014823574),(1273,1080943082923106385),(1274,14497210518),(1275,4612194981816908029993),(1276,2068969203979667413389927084244996),(1277,1144046262788145329),(1278,137453853442267),(1279,69827377856572),(1280,67623992074276),(1281,1135039063399309484),(1282,30240126828564),(1283,9445872508951536042172),(1284,1143996227424518168),(1285,262470492037476332793191841836),(1286,98229908794118235862171714),(1287,896315842521899142),(1288,1153054008510218409),(1289,8892375605650314879142),(1290,118757524684936),(1291,12282306695),(1292,140202631938190),(1293,104465886789779),(1294,454903698095767557),(1295,77380587498733948458254481),(1296,1153045214430691535),(1297,16980312212),(1298,9372081020807847231643),(1299,8006774240481503223942),(1300,53332421533776),(1301,9372081020807578812571),(1302,8412399913481976782872),(1303,56631627014151),(1305,69825498669118),(1307,122060488753294),(1308,1144045712428294318),(1309,1126021967399051411),(1310,131399223705680),(1311,10939973686),(1312,16980517033),(1313,563012082607030332),(1314,32989040254996),(1315,69827377725500),(1316,62127776063527),(1317,454896551270432809),(1318,124259512311986),(1319,563000534983155732),(1320,105007051849766),(1321,508960090515644448),(1322,2271904730338006202848682145497134),(1325,34088551882790),(1326,1153061709319880926),(1327,122058542530583),(1328,16980385988),(1329,1143983031003447356),(1331,76171182117838041390874820),(1332,14899789847),(1333,62129789599789),(1334,454892702644117542),(1335,13154549853),(1336,172882219891467664330413567684086583377945),(1337,1148548761762906291),(1338,91812912341014),(1339,563012082606932016),(1340,32989040255012),(1341,9445872508951535780027),(1342,219908701577234),(1343,2072795),(1344,936861432166858888),(1345,454917442998018089),(1346,824253301151514774),(1347,851250156950921317),(1348,9408852867781372182641),(1349,140753663090850),(1350,508960090381426720),(1351,77380144641764341042176162),(1352,17181909224),(1353,1148555905367113890),(1354,508960089106333704),(1355,4169401049959085973529),(1356,360328107062009881),(1357,7342313101425507639321),(1358,30240126844950),(1359,563017031214809165),(1360,17181311138),(1361,83015275585544),(1362,508960090515251217),(1363,62129655373895),(1364,140204511707358),(1365,436871705521209361),(1366,328801260268757017),(1368,83015275585556),(1369,563017029805252677),(1370,122060287320199),(1371,139104395649186),(1372,103366375415972),(1373,32040076422542922489626690),(1374,906210194089666827543739220009),(1375,120958897053836),(1376,104466222489745),(1377,436899746289025041),(1378,1044961022798503973),(1379,140202900676755),(1380,508960089106333764),(1381,14899937427),(1382,123709756735696),(1383,103915996954786),(1384,887309742778802308),(1385,12282380454),(1386,490917101146767368),(1387,8707709976289488437393),(1388,79172421296209),(1389,8412706209390170570900),(1390,756683907134595081),(1391,69825297104947),(1392,12617965744),(1393,12752126013),(1394,247715573369208839),(1395,328789163828887577),(1396,21103644531929143198848045331077283846),(1397,238708374114467845),(1398,972858891896332348),(1399,7305658333200229924999),(1400,1044961022799282309),(1401,12752167088),(1402,328785314934104086),(1403,454892702174330888),(1404,2040040),(1405,1010193228196248572405989523504),(1406,14765490323),(1407,53332622811168),(1408,936845491127328910),(1409,8892267487367984693388),(1410,436900845800652817),(1411,136349576364152),(1412,69825297096763),(1413,328785314934104084),(1414,14765555733),(1415,990899674187997234),(1416,3726571094801937383449),(1417,1148550411634647238),(1418,140203706269883),(1419,314470321470415540720478142508),(1420,72543814246061062355009672),(1421,120960977436820),(1422,2150190453584585897409895756611588),(1423,563017031214735452),(1424,563017031214342189),(1425,15503966343),(1426,1044961022799282285),(1427,262474119626695511910847709250),(1428,14765162565),(1430,508946894765039624),(1431,572024230469492830),(1432,2040033),(1433,4612172457768168833068),(1434,123709555335366),(1435,123709756735686),(1436,463901001746030614),(1437,79167588868105),(1438,1035949974583099526),(1439,12685000866),(1440,8032106581893267862889342724923406),(1441,60480052568102),(1442,9445881516150320627874),(1444,1144046262788087982),(1445,2435213424755130548228),(1446,495452588557656105),(1447,1062977070777532515),(1448,68726725247027),(1449,490936345016475718),(1450,58829375463477),(1451,67627347927110),(1452,32039855007562595975053330),(1453,69827377872990),(1454,140753663131810),(1455,140752589619408),(1456,1153054010859258063),(1457,1153045214564933848),(1458,69520245214845787398537369),(1459,563017031214735420),(1460,21104030009139818081447655068085469228),(1461,122408425186410819356295234),(1462,126457663250575),(1463,118757189034117),(1464,136904701681880),(1465,1153058409979633880),(1466,508946894630887441),(1467,132503634845858),(1468,140750106149009),(1469,8781505959783715618961),(1470,33853833920188962826453008),(1471,563003835598651442),(1472,2804229396311583113222),(1473,15101313174),(1474,2435204416456364179460),(1475,14647012062339038109700),(1476,120958897053844),(1477,16711360605),(1478,144296838723706290810476723457673614475268),(1479,121504558719036),(1480,572025879736934494),(1481,32038674262801896899411984),(1482,69827377856604),(1483,1085494519158849702),(1484,1157564203730337832),(1485,1040432131183132807),(1486,8191178622027722571921),(1487,2576128490155799620174094440783916),(1488,12752224305),(1489,9445872508950931685538),(1490,4685981960860659458085),(1491,140749770711190),(1492,508966136420106257),(1493,56631627399206),(1494,76472675504764283819761758),(1495,8855121781692070961176),(1496,7181492262),(1497,119688342092277903713206338),(1498,14765719573),(1499,792725353370058887),(1500,11252991316006586122306),(1501,14563606552),(1502,252559716987521837668862312452),(1503,8892375605650516467910),(1505,77380587557302186238763224),(1506,69827377872958),(1507,307042076661112988413951754284),(1508,262463237744553761983627837444),(1509,328776518169952263),(1510,4612194980714644938793),(1511,980486898419940577872737484862),(1512,74960669373766134596444185),(1513,436900846203641888),(1514,563009333827960868),(1515,508960089106317320),(1516,508960090381459488),(1517,14899937463),(1518,2097401),(1519,1148550411634647206),(1520,1076464776828543126),(1521,1134986279256858705),(1522,102266460979345),(1523,140753394712749),(1524,12617908287),(1525,792713258540826705),(1526,508967237542551600),(1527,1144034165945630846),(1528,123314603042287727034376258),(1529,69826371133531),(1530,8275537589216073184804686313168962),(1531,563003834994483255),(1532,1139540462862303411),(1533,16711909524),(1534,508967237811183693),(1535,69827176046639),(1536,140750105337905),(1537,1008926177124515936),(1538,262470492037476332790507159556),(1539,54407786769205916978675764),(1540,454892702778335252),(1541,860257356205662311),(1542,68725651243067),(1543,131948576776265),(1544,572024230469533775),(1545,97866870849683),(1546,1482899),(1547,1116994974048518160),(1548,17114259634),(1549,1080987069898653895),(1551,1044962122310951047),(1552,572025879736934462),(1553,1499314),(1554,34088551653395),(1555,1499317),(1556,4501460462632102674469),(1557,12818825270),(1558,999903580948406407),(1559,69825296998447),(1560,2089213),(1561,1765467134257324038),(1562,14898749463),(1563,37480611536681379444654146),(1564,37480611545690227966836802),(1565,1026939475518070932),(1566,463904850171043881),(1567,127008089751687),(1569,463924642386993193),(1570,454892702644117512),(1571,14765719733),(1572,136354408792184),(1573,572019281996062790),(1574,4169419068205819101221),(1577,69822679752751),(1578,572024229395554336),(1579,15503917191),(1580,140204712902846),(1582,140203907317936),(1583,792728651904958600),(1584,95119098388615),(1585,12148048020),(1586,1044931881915957257),(1587,7181475876),(1588,1071983720075411495),(1589,13154099221),(1590,3579028678404164755464),(1591,4169401049957139742745),(1592,8892168410377152118929),(1593,572019282331623504),(1594,855787295776981137),(1596,16912310332),(1597,572025879736918076),(1598,3910984495093021786156),(1599,125359091056788),(1600,140753663131793),(1601,14757944752004626006034),(1602,56826007455926434298691720),(1603,103365905580194),(1604,2150158270771006118243477641134124),(1605,125359091056821),(1606,4501496501875354517541),(1607,81915763957768),(1608,8389484636),(1609,184667377475059719),(1610,486444291670548557),(1613,1134991228871409788),(1614,68726725247067),(1615,14497210566),(1616,70126220951332925597876358),(1617,9445876983410548113534),(1618,77380661420845722727334094),(1619,77380661434356521609445582),(1620,1044962114592628775),(1621,1144052860663341242),(1622,1143997328278978686),(1623,1135007721545826428),(1624,990904630581035153),(1625,2555846082668395386432896497164354),(1626,1085481871150817420),(1627,69827377356839),(1628,65894058047291064350457910),(1629,508963388110798895),(1630,30239858483222),(1631,792713258406576263),(1632,1144046262788169902),(1633,436889300592959505),(1634,981897982156111924),(1635,8892375604550803234985),(1637,436893149622231072),(1638,59380540940356),(1639,436892599463739424),(1640,563005485335814217),(1641,130307430326404),(1642,114905475432540),(1643,4899495977),(1644,436899746758729745),(1645,136904634515662),(1646,508946894765039623),(1647,463924642991120452),(1648,463924093235306564),(1650,6494015111894663348244),(1651,96114288681857373186736174),(1652,463901001544548359),(1653,508967237542346769),(1654,9335043388884110295188),(1655,1139543212245418147),(1656,13154590868),(1657,140202431152326),(1658,631416522428858306711823810598),(1659,131407076188294),(1660,1040457421158686884),(1661,436900845800595473),(1662,123709957914774),(1663,140204444491992),(1665,563012083211083824),(1666,9445872513900143747292),(1667,972877035583119493),(1668,148374577907780417635271600271236178001926),(1669,126457663250569),(1670,2089209),(1671,17114800344),(1672,130298906689604),(1673,14899667097),(1674,855780146803818641),(1675,16980582616),(1676,972878135094747271),(1678,508960090381033489),(1679,126456119369862),(1680,126458333937798),(1681,563000534983155748),(1682,508963389319012425),(1683,66497856874327119026503734),(1684,9335178527112722612397),(1685,100616656666774),(1686,572025879736918108),(1687,1085497268072390820),(1688,144296838723706290810587421937615168020501),(1689,792729751416569992),(1690,2072825),(1691,2150098843603716468584700197396484),(1692,563012082741321796),(1693,17614096554156082120596519043035627536),(1694,144128933447737351),(1695,792724253858447493),(1696,125906229543045),(1697,118760544854151),(1698,95669055668379),(1699,9335043388883439091857),(1700,10847144917140509089798),(1701,16711925910),(1702,572024230469156911),(1703,328780366661976081),(1704,14765432966),(1705,8117423179726838841492),(1706,67074706038837),(1707,62128917127235),(1708,17181942010),(1709,9335083949321390588110),(1710,15101264020),(1711,490925348289396781),(1712,132506252140706),(1713,1004372544080191591),(1714,16980148372),(1715,4021867623168180912174),(1716,441397847553171511),(1717,1013431976714764369),(1718,33551713361930227492012084),(1719,104465886920839),(1720,572024780225306694),(1721,9445872502353861918882),(1722,17181941996),(1723,88859848212345678522023942),(1724,21104030036377521260284073684150730798),(1725,1843348),(1726,16980582548),(1727,14497194132),(1728,131398552535110),(1729,140752589668568),(1730,76773025234158532221239422),(1731,14899937415),(1732,122060287893639),(1733,16711925895),(1734,72846340682231216505757705),(1736,9335137996365948010660),(1737,2292164849161604518157858751168516),(1738,122059683446919),(1739,1843381),(1740,2072729),(1741,77380144848943670346965168),(1742,97314363261008),(1743,122106193731488467680346156),(1744,990904630581084305),(1745,69826572509251),(1746,1135039063399170237),(1747,136904701575337),(1748,11811676221),(1749,936861434247258248),(1750,1085480221950484616),(1751,139104396083420),(1752,981897982155882520),(1753,4649056922774018555943),(1754,118760410390675),(1755,563017029805056045),(1756,8523179470862012244102),(1757,563000534513369133),(1758,311992928758700120052307689494),(1759,277331515939669825596911108140),(1760,9445818456959310561485),(1761,120960977109132),(1763,14899789977),(1764,17614360195764928077432756408097587204),(1765,936862533758886024),(1766,837766848812695697),(1767,4575269945379467411493),(1768,4575269946479180365861),(1769,436889300727111688),(1770,1044961022799544357),(1771,628946084029563747881694118054),(1772,77380661434362019100475554),(1773,8228243265655498244148),(1774,95118829977747),(1775,1153060609002799266),(1776,837764099563708551),(1777,8560329705973257265287),(1778,631419546256495266526410383522),(1779,119860593524808),(1780,77380587593330981109899426),(1781,860244157368016937),(1782,1126021967399051451),(1783,8191178622027722571918),(1784,1040432130780577942),(1785,140202699489352),(1786,1040432131183337622),(1787,4169401049959085973511),(1788,328789163828887559),(1789,1130507972356915350),(1790,508967235126427693),(1791,238718270792957957),(1792,9371792759091586580496),(1793,1085495069048594558),(1794,1139532215585407016),(1795,16980312211),(1796,990910678431998085),(1797,9445872508950931816610),(1798,9408965504507206820030),(1799,127005875339414),(1800,120958896709765),(1801,999912929481638033),(1802,7637807827212045525128),(1803,1139536614974398628),(1804,62127776047141),(1805,328791912003870725),(1806,1044962122512277637),(1807,125358352932996),(1808,12282363965),(1809,3726683684792017559557),(1810,139104395984992),(1811,16980517026),(1812,32989308690452),(1813,810729855536627764),(1814,981897982156251268),(1815,125908712800453),(1816,77380587593332082769060007),(1817,8781650092566124806215),(1818,2951807851951936446485),(1819,1747451636101980164),(1820,163424709834335950130238341124),(1821,65894058146399393546289284),(1822,108099036849946628),(1823,571987392802971689),(1824,936828446482432135),(1825,1067481220161175700),(1826,1139543212379906212),(1827,76473450461723493535613024),(1828,9445872433076642422825),(1829,454896551404675113),(1830,887271255509114888),(1831,72845418439608621499465870),(1832,1116971880478351369),(1833,5313099181977376071702),(1834,75566202645135322781237428),(1835,33853833920188962692194320),(1836,436889300727177233),(1837,1139533865859792992),(1839,756688309945835529),(1841,17181941979),(1842,4685981958111276490793),(1843,9445579712296412626993),(1844,238713322386694149),(1845,65965089389670053909351535265074847765),(1846,1067435032081506345),(1847,906210496653181138927253831743),(1848,887298196832813063),(1849,1130534363857469606),(1850,15089733919008555704326),(1851,139649319157812),(1852,109408789782566),(1853,1044961022799651021),(1854,14765719705),(1855,508967238280781841),(1856,328801257114370053),(1857,131949919002691),(1859,69825297080375),(1860,1080995317645107374),(1861,495452590638030895),(1862,999843102640496648),(1863,8190714696831552659464),(1864,83014805782536),(1866,1035947775090065607),(1867,572019281593229374),(1868,3726571094802340061209),(1869,20771479616315401206964439781539463174),(1870,17593863946245),(1871,8449622215536397631693),(1872,1010196854899879905402200621122),(1873,3800484196624749502471),(1874,8191327235316793786500),(1875,13154820189),(1876,2089338277547499069579264012845081),(1877,614090803484090946724127121425),(1878,37783470270965980770877486),(1879,122604070346862),(1881,1148540514217656372),(1883,140202833739929),(1884,17114833059),(1885,15101264068),(1887,129757943210147),(1888,2150170653798176453410861072367660),(1889,122059683774614),(1890,495452588758982663),(1891,1842040421409570860),(1892,1253526),(1894,126457864577158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2e0938a8910b9 0x2d9c75388d10891 0x1cf443286e7163e 0xad416583c502b6) (w 0x12e435086a90cc2 0x300c09a83f3108e 0x30c442b86330616 0x217412583f50a06)) (q (w 0x1114228844b024e 0x379c10d884b039e 0x73c22284510896 0x86e319889c824f) (w 0x2c841c381dd1401 0x1afc721865e8497 0x7840b7430b8d82 0x13442d441e182da))) (q (q (w 0x43c3af44498eae 0x197e2d68ea30b53 0x1b066bf88bf09d9 0x22fe371883b868a) (w 0x274e47581511509 0x280625685390b31 0x266a518c419177d 0x4c445f481b9036)) (q (w 0x26d448f83990a0e 0x11c2e781fe917f 0x295e2ad89b6946b 0x172413d8cab0dad) (w 0xcd40ff81f9061a 0x1b8c360810d0086 0x26d419481d11a2e 0x2be451a84e894b3)))) (q (q (q (w 0x28d652c89b50652 0x38a52cc0471c11 0x28d2249c0ed0926 0x5e251ac9b50a0e) (w 0x13fa532c1290072 0x36140ba4a898af6 0x145453288c702ee 0x278228aca35136a)) (q (w 0x2de418183e50542 0x2abe1288af894cb 0x68c29a8a8d12e1 0xa8c1878335021a) (w 0x23ac1ee89e11856 0x26c43aa898103a2 0x13b2595cbdd0ea6 0xe402380430db6))) (q (q (w 0x29e449b89d3043a 0xe0c15083d7167e 0x7444758aaf1656 0x31c69f46db97ba) (w 0x38046958b3f02a2 0x223c18188eb126e 0x31c59f8ac082a3 0xfc0f480e313c2)) (q (w 0x37724e9c3030072 0x2abe630885d023e 0x2784560838314f1 0x223c0a889d3155e) (w 0x1d544c086db0372 0x2f7445881d111d6 0x5464da8a350a2a 0x38ba28ac1531959))))) (q (q (q (q (w 0x54445f46db8b02 0x22fe13b869282a3 0x247a4e9c11f10b9 0x106c6a14a358262) (w 0x15642a5885d17de 0x2fba595c4e3023e 0x100c20d86d70a5e 0x13a46c38d430b96)) (q (w 0x2efe6158364968f 0x2f0649b815d00e2 0xa6c1518bb7177d 0x24dc0ae804303f2) (w 0x247c08681d1140a 0x157c67d888f06f6 0x24dc0ae8bc10a06 0x247c08681d1140a))) (q (q (w 0x21745a385051302 0x10c50289371656 0x43448f8335061a 0x4c408f88b103a2) (w 0x3572595c12512e2 0x2efe5958b478a12 0x13b402388c702e5 0x17125e0cb2b0a12)) (q (w 0x1af427e849b0a52 0xb5c4d884a30816 0x9145eb8431085a 0x35fc27581d1120a) (w 0x231c2e883f90d82 0x25c428484ed008e 0x1d45df89811656 0x12d44474c1d9782)))) (q (q (q (w 0x13b41fc8c1d013a 0x260459589710a12 0x2765e08075177e 0x140429484951c5d) (w 0x126c27d449589fe 0x294c4d844b58bea 0x13b40238514977f 0x1e3435e4bc19656)) (q (w 0x126c27e4c1d8d2e 0x132460e4c41892e 0x19d42c84c4f911e 0x152c2e246758856) (w 0x12e44d88c1d1882 0x25c466186750946 0xfe46bf809d1162 0x2f0436085350ba2))) (q (q (w 0x19d659584ed09d6 0x13ac33a85531301 0x23441546759656 0x145c0778c048d83) (w 0x1f404284a5095a 0x10b421585c510ba 0x140c2058419083e 0x11c1fc895d1352)) (q (w 0x28e416980ea9057 0x24144d88307183a 0x1d404684a30972 0x223c205842d0856) (w 0xfe428189811986 0x2604201882b0ba2 0x27445886750a0a 0x1f8421642d392e2)))))) (q (q (q (q (q (w 0xce4198891e9057 0x1b6a19cc6d7061a 0x17441d0871f0df2 0x241236dc67509c2) (w 0x28e616b830709f2 0x17125e0c49b189d 0x28aa602cbc10af6 0x24140ce838d076a)) (q (w 0x26c43ac84b90eda 0x172c36c88eb180a 0x26041fc8cc30ba2 0xe6419b891e871b) (w 0x26c45df8bd702ce 0x14bc19c4c058706 0xe0c6028bc10b8a 0xb4c2af86db071a))) (q (q (w 0x2cac4b881d11986 0x26040a8809d1162 0x100c2e583f90a0a 0xb4e33a84e10ba2) (w 0x164219cc6d30215 0x282c42084ad0ace 0x13e4157828f0f96 0x38ca1c6c08d0482)) (q (w 0x10bc06486b30d56 0x6e42c68ca3111e 0x16622e2c55f02ce 0x25744d485c51966) (w 0x27840db45c588fa 0x33ec44785810192 0x247c19a83050b8a 0x11f41c6890503de)))) (q (q (q (w 0x1bb41c1854b17de 0x1c3c5a887150dd6 0x18c41528649136e 0x7444ae89a911d6) (w 0x2cac277853512e2 0x19d4282898105a6 0x11e21c6c09d1162 0x3340d7447991d6)) (q (w 0x2cfc0ca89e117de 0x11e647584790a96 0x171603e805902d9 0x11e22e5c10f0c51) (w 0x24da23cc1f103d6 0x904101820b06c2 0x266c23c8905011a 0xe342e987b10daa))) (q (q (w 0x2cac277897103a2 0x156404e88b105a6 0xe361698b2b09de 0x156c23cc759071d) (w 0x26c468e85d1911e 0xb4c2778535071a 0x22c459586d911d6 0x14144c08151013a)) (q (w 0x7d451542d38cea 0x6dc0d889e1077a 0x152c5f785810192 0x6e4447855b0ab2) (w 0x260404e88b111d6 0x13bc2e486750a0a 0xe3659582d30b9e 0x5b401780f10631))))) (q (q (q (q (w 0x234585883f085a 0x183428189050816 0x165425689b10abe 0x7444ae8599151a) (w 0x27445889710b6a 0x14d433a85051302 0x2cac16985cf09de 0x2347474319871a)) (q (w 0x241425c855f0b93 0x17fc30189b1177e 0x18a418c899a8c53 0x22c44b882d3071a) (w 0x19d42828981013a 0x247c59c890485a7 0x56c0fb81f1126e 0xc6616981350a2a))) (q (q (w 0x24ec48f8a750bf1 0x13dc09a81ef0c06 0x266c2d8867505a6 0x378c650438d8632) (w 0x13bc0dc85d08d57 0x1aac2e785ff0c52 0x260445886d911d6 0x266c1c6815b0b62)) (q (w 0x141416984f70632 0x25c4595809d0cea 0x124c00b409d82a2 0x6e444785590a96) (w 0x13bc4b8808d02da 0xe402380430536 0x241401981ff03f6 0x10c2764151859a)))) (q (q (q (w 0x142446382d3808e 0x54609a81511162 0xc662ac854b002d 0x2340dc84bb1d1d) (w 0xe34642888e871b 0x106459a438d92e2 0x153c2a180168b9f 0x14142e7851514b2)) (q (w 0x14520a8c1511302 0x223a169c50505a6 0x22c45f78aab0926 0x208c0a785590a96) (w 0x247c0fd829b026a 0x5441668905131e 0x53e01c82d31302 0xdf40a8c0331161))) (q (q (w 0x13d41c688b08ba3 0xa6c1508a590a12 0x10c2e881fb029e 0x24141668039008e) (w 0x7fa0a7c2d31302 0x26040a788c702a2 0x25320a7c90505a6 0xcc50488b10a12)) (q (w 0x27448281ff0652 0x10c0238cf082a3 0x2df40dc8ac28537 0x13e474c8633070a) (w 0x14d44d48bd51a46 0x22c44b884ef14ae 0x247c0fd828b0536 0x54402380430ba2))))))) (q (q (q (q (q (q (w 0x274482898f03a2 0x544443898082a3 0x3b20a7c09d029e 0x1d425c89b11472) (w 0x223c205842d0856 0x272a0a8c8b11986 0x17e2128c251060e 0x94407682530492)) (q (w 0x16b4447899b02a2 0x7442e18cc30b56 0x11a44c088b107f2 0x25c4204844308ea) (w 0x263c61d85090a0a 0x206c4c74151808e 0x140420f89d28493 0x11c1fc81d10492))) (q (q (w 0x2740a7815109ca 0x21720a8c0470a2a 0x24dc186811f06f6 0x28d40868a05066a) (w 0x13b40a781d10086 0x153c6e0425182a2 0xa6e112833c84a7 0x14d46bb84230b31)) (q (w 0x43432f84ef0f6e 0xc3418d891f066a 0x3a8c1fe834712ba 0x14dc32242a18b5a) (w 0x157c2c982cd94a6 0x1d84281881110a6 0x102c211840d0ece 0x217414585ed01de)))) (q (q (q (w 0xd841bd89a70406 0x25744d48ea30542 0xfec2f585ad046a 0x2abc10042a187fa) (w 0x39dc0dc8329111e 0xa864c781d10542 0x23ac15081e91509 0xa6c4cd824902b6)) (q (w 0x25c428488b103a2 0x31b214dc5051302 0x942150c4250846 0x2740a781510536) (w 0x29f428d85948537 0xb36166859485a7 0x108c0b6834b0bd9 0x148c2cc86cf0852))) (q (q (w 0x204416982cd04e2 0x207c3b0800f0ed6 0x5a40878e7684e3 0x20bc1fe8271026e) (w 0x16b42f58ea30492 0x7444ae89a90bba 0x26044b885091162 0x53c4c782510a0a)) (q (w 0x214c14d8937013a 0x9c61698b7e8493 0x1662166c07d15c9 0x170c21482d394de) (w 0x58c19a8e76867b 0xc141ee437b83a2 0xafc1588bed1362 0x39dc53c838311a2))))) (q (q (q (q (w 0x7444b883ab1352 0xa6c49b85051302 0x9c21c6c14f04a2 0xba433986451682) (w 0x12ec25c88110176 0x21443e8877f094a 0x283c48f40bb90b6 0x223c502850304d6)) (q (w 0x2240b1833d0abe 0xa8405d842f0b2e 0x26a447585c10b86 0x14144c0823503a2) (w 0x266c0078b87026a 0xe3461287670492 0x25c414d8937059a 0x54412885091162))) (q (q (w 0x257404e898f029e 0x16dc1bd842c8177 0x181c2fc840b0d9a 0x14dc5ea426b8b56) (w 0x20444478a650ee6 0x319421784a50976 0xc142fc840b04d6 0xaec5f689b10c0e)) (q (w 0xd3c1018bbd055e 0x23ac05d86cd0b56 0x260411a81d11352 0x9244cd8b870a0a) (w 0xb341c68c250ece 0x22c44b8829b126e 0x263c0a782510a12 0x2bfa05dc95d013a)))) (q (q (q (w 0x2ec21984370ace 0x26044ae8b871072 0x94428488b10a0a 0x39da05dc29b126e) (w 0x22c405d808515d6 0x53c12889710a12 0x1b34086833c8177 0x2ec1a8816902da)) (q (w 0x142445881d1071a 0x944282898112e2 0x24dc04e8151131e 0x2bcc48f40bb8536) (w 0xd4c1d58bbd021e 0x1b342d6830306a2 0x434044833d111e 0x257474e816902da))) (q (q (w 0x18ba124c2cd046a 0xe6c19e89b70d8a 0x247c56083830676 0x2240b1888f140a) (w 0x744131824913c2 0x68a124c8eb0516 0xe1c01f89b70ab6 0x26f453c82010706)) (q (w 0xa2c0e888eb1cee 0x9240b7810d007f 0x25c428488b10176 0x263c12885051302) (w 0x24dc04e814f02a2 0xfc6d940bb8536 0x4340b0835106a6 0x39dc502830f14f2)))))) (q (q (q (q (q (w 0x22c40e889a90176 0x2740a782510a12 0x275a01fc29b126e 0x16c42fc409d8756) (w 0x53e1c283da8177 0x29e44a2810f0222 0x5461878353140a 0x1002100cdbd06a1)) (q (w 0x356c20e424988b2 0x15443a785451442 0x13143a8859e84a3 0x9c62bd8e2e84d7) (w 0x2a4214dc54b09d5 0x48427542e98ea6 0xa3c14683368677 0x123c2358cc4867b))) (q (q (w 0x1bbc597437b8a52 0x201440387db1766 0xff62678cb4871b 0x327a20ec4cf0c9d) (w 0x54c75244238832 0x35d2212c4ff02b2 0x156c274804519a6 0x35d2291c74b0a0e)) (q (w 0x156c2748a910b9a 0x148c48e874b0a0e 0x132c6624523923a 0x103c2164567898a) (w 0x1c5475687128b27 0x170e1c18b3f055a 0x10521edc31507b5 0x343448d45cd8b06)))) (q (q (q (w 0xeb41d78c7c8ba3 0x1d4c30586dc8c53 0x19163a98b728c5f 0x38bc2058bab1221) (w 0x16040ac857b0a02 0x315c489464f8416 0x47c43d8d8b0c9e 0x14d45fd84e9008a)) (q (w 0xeb44848d788c9f 0x148c374872f075e 0x193c2918b5b1232 0x197e2e8891f1236) (w 0x197c339c75317b9 0x19cc4a7465f9236 0x247c48d85dd0cbe 0xb84354465f8ba2))) (q (q (w 0x1aae25c86a08ceb 0x191448c864f163d 0x197c4898b711222 0x148c2e8891f0dd2) (w 0x157c5ed464f9236 0x17c45c889128cbf 0xef41b186e30a02 0x247c291865f02b6)) (q (w 0x246c32789070ba2 0x17c437089188be3 0xe3413c45f19236 0xe360a9844a84f3) (w 0x369c4a786ab1219 0x174448f89110c66 0x17c4476891b0a46 0x23b448d860f0d2e))))) (q (q (q (q (w 0x184437245238be2 0x23b429189190ea6 0x6d2291c91b0be2 0x61466245d1830a) (w 0x2d741798b3e8be3 0x141c291464f9542 0x2cc448d45239236 0x2892291c523121e)) (q (w 0xe546f4437f86fe 0x192c6ed465f85e6 0x21ec2ed8d8713ea 0x4a408d813f03f2) (w 0x1ace28484ed09d2 0x1b5a36dce9f1989 0x3fc08184ff0a5e 0x125408386d68207))) (q (q (w 0x40c27584ed0a56 0x192c3d841038b62 0xce429944959c5e 0x1384717857b031a) (w 0x47c277418d89ca 0x18c4374870f0a6a 0xce64ee85d3123a 0xc9a295cac71bc9)) (q (w 0x350c36b86930502 0x107c2978eb30bfa 0x14be22386b91b0e 0x14bc43d854b0089) (w 0x13a2297c5b10206 0x14bc6628e2f0ab2 0x2c5463a44238846 0x170c344852f878a)))) (q (q (q (w 0x331448e8759090a 0x152c2ac855b0b22 0x5ac460838f0a6a 0x22e4484813509ea) (w 0x2345eb82a10972 0x243436c88ed152e 0x225c282890f1232 0x22fc30442a18a12)) (q (w 0x3a45db846d0bfa 0x31a457344f58b62 0x30427a82d713f6 0x13bc08f812f10f6) (w 0x164466285350162 0x157c2bd85810b06 0x102c1fc82a10a06 0x270c54b8bd710ea))) (q (q (w 0x16c436c88ed011a 0x243425c8509112e 0x24642118505121e 0x126c2c1869289eb) (w 0x13cc2fc85f50442 0x331224dc6030b62 0xa41928457149a 0x1d6c2fb87f70102)) (q (w 0x1a84042807d0cc2 0x12e42da8909085e 0x7ac20580ef1232 0x6342e9863119f2) (w 0x126c0a985030832 0x142444b8505121e 0x307c70e887b121a 0x13d430185b10846)))))))) (q (q (q (q (q (q (q (w 0x6360a9818c8103 0x1a5c2ee85b50672 0x21ec295891f1462 0x17fc6638c1f1c3a) (w 0x108e45c85b10102 0x108c0818e2f0671 0x28c434b85dd0b6a 0x387443d852b123e)) (q (w 0x2042ff8cc7183e 0x13b219cc8b90b62 0x142408d81031c5e 0x40e0c681028847) (w 0x7e432585d7198a 0x17fc51885b1139a 0x4e00983390102 0x19342e981031c5d))) (q (q (w 0x17fc51885b10026 0x2b1421640138102 0x2434205808d0482 0x247c6038b130406) (w 0x1a5c2d885dd0b6a 0x10c27741038bfe 0x19345ca81f90a6a 0x1ec42eb891d0c62)) (q (w 0x16c42ee85b513ba 0x1f120c6c5ff0d2e 0xecc403828d18a6 0x105c1218241120e) (w 0x11fc101822f0cc2 0x10b43b68b970bea 0x2434025841f011a 0x6341fc840710f6)))) (q (q (q (w 0x17fc2d885dd122a 0xce447681030026 0x30fc22840138102 0x101c717813f0846) (w 0x193435941039172 0x40a09fc5ff0f62 0x4c44b813f0a12 0x2042ff8a310672)) (q (w 0x33cc6c384208103 0x4fe0a9887a8207 0xd4c13983171709 0x2b440b589070416) (w 0x13f445c8909026a 0xfe4216840b081e 0x56c281418d811a 0x21403e87608673))) (q (q (w 0x6ca24dce8f0847 0x8dc0da44f382b6 0x264249423787ba 0xa842258303015a) (w 0x13ec281815902a6 0x22e42698c1b014a 0x151a150c46b06f6 0x11ac150859b0b9e)) (q (w 0x13d62a185668543 0x336444b452b8542 0x12342648dc710ea 0x243c1bd85350946) (w 0x3312150c2a10a56 0x11ac150852b8a96 0x1bc06081b08543 0x132429545479d9a))))) (q (q (q (q (w 0x166423581b910ea 0x13f2295c5350946 0xdec28481490a8e 0x1324662852d0542) (w 0x14b6295889708d6 0x14b426a848d1b8d 0xdec2c3852b112e 0x13d448744d588d6)) (q (w 0x300435344d589aa 0x291c4a78c210706 0x331474a89c7123e 0x14d4251859d0a86) (w 0x244c26a891908d6 0x13d62ad891d0542 0x13ea295c2990c51 0x11ac1bd84f51836))) (q (q (w 0x14ac61044f589aa 0x247a295ca4718e6 0xce4483852b0a5e 0x306c23e84910b86) (w 0x13d42cd80a509a6 0x245448484d51232 0xdec29a84a31172 0x244c2ad891d08d6)) (q (w 0x271a150c5230542 0x141c27d437b891a 0x336a27ac48d09ab 0x33a2295c44d0ad2) (w 0x1604662452d8872 0x1d3432f452f8af6 0x7f60fe87fc8a8f 0x7f22b3c7411bb1)))) (q (q (q (w 0xd6428141fd8e82 0x52429784fc86b3 0x16762ff8a308b37 0x10aa2e1ce6f0e61) (w 0x158c252872d090e 0x10c40298416890f 0x12942c845fd8856 0x35b45ad46098ac6)) (q (w 0x26fc52383690e1e 0x49446f465f8dd2 0x169c15085a28d27 0x148407b8b588b47) (w 0x278415182568b4f 0x56406081b701c6 0xc14049855f1172 0x244475485968547))) (q (q (w 0x1834486891303a2 0xa8c12f839704ae 0x1a4c44b89090126 0x78466142a3860a) (w 0x2434044804b1212 0x225c1518875072f 0xb5454942a38d26 0x134c1e184910d5e)) (q (w 0x3ac071846f015e 0x1ac033850288df 0x21d4181809308de 0x2434529855f072e) (w 0x1a4c44b85871172 0x30b2033c2a31232 0x21d42c18159078a 0x52c47642a38372)))))) (q (q (q (q (q (w 0x3a403a809305ae 0x11d423480c11c82 0x14bc67d84e910ea 0x241c0ac84fd0abe) (w 0x14bc51b446f9a86 0x21d407584cf198a 0x2bc4f0469399f6 0x1abe45c80e3036e)) (q (w 0x157c3578e5910e9 0x1bc032806b0816 0x1ac20d83050d26 0x29c2349c06f00ca) (w 0x241c2f783b31492 0x24644a784b9142e 0x102c48a89090d26 0x3aa349c41f1226))) (q (q (w 0x12ec48c88750612 0x2342178a970946 0x1ac205869311da 0x5541b0469380ca) (w 0x1d345d143618646 0x1ace0948b6e8d5f 0x1acc1fc8db510f5 0x166c55a840b085a)) (q (w 0x156403a85090a5e 0x166e284890d1cfa 0x168e2b887490b45 0x14240a4859b1429) (w 0x1ace36c85228b37 0x38aa371c55f1721 0x3fc1fa4751825e 0x3fe26a8d8b1a96)))) (q (q (q (w 0x4fa3bfc5590a5d 0x62c609413f82b2 0x1ff614985c68317 0x24723bfc77f09d5) (w 0x1a4c210481b8ab6 0x1af409f8c4109fa 0x243448783070c1a 0x158415886008d27)) (q (w 0x2e445f68c210c72 0xa643498919129e 0x206c5238b950c62 0x330c30488ed10ea) (w 0x101c489890d031a 0x225c48a89090102 0xfe4359891b0b36 0x63648782a10a6a))) (q (q (w 0xec020830901d9 0xfe4661840910ea 0x24443748b1f1232 0xa840c6890d1036) (w 0x166c44b890f0a6a 0x63627684eb0efe 0x632300c61f0e5d 0x6366bf84eb0aa6)) (q (w 0x2d6c15f8b090761 0x20343f886e90e62 0x11bc0328e408d27 0x225c3a88c3f1226) (w 0x330c43a818d0b36 0x13a41fc846908ea 0x166c44b890f121a 0x11a435b446f8ab2))))) (q (q (q (q (w 0x94a359c46f14c2 0x349455d42538eae 0x94c48c8b91163e 0x161c22b89151212) (w 0x244461f89130b5a 0x1b6c359891d0dd2 0x2434223844308de 0x1d42223c18d0ea2)) (q (w 0x111e0c6844702b2 0x361a22bc54b13f9 0x111c0c687510a5e 0x87c6a281b0831b) (w 0x87e0ac80c118c2 0x2cfc06383c1036d 0x63445c84ef144e 0x69407144478ea2))) (q (q (w 0x4fc056819b0606 0x22e410f8751088e 0x33141818dca843f 0x21d410f82a10a96) (w 0x102c21880751986 0x243c3b688ed0856 0x24342cd88970a0a 0x7a40244447831a)) (q (w 0x11be2a58dc283d3 0x394150848d043d 0x1d42378cc50192 0x225c486808910ea) (w 0x106c10f46b38b36 0x6c40c0819310f6 0x2b409f80750192 0x225c486808910ea)))) (q (q (q (w 0x152c27746bd8b36 0xfe435986bd198a 0x17c40d84447888e 0x87c0ac80c10836) (w 0x21d422384e30ea2 0x225c48680750112 0x5aa10fc18d0b36 0x225c486821f1d1a)) (q (w 0x30d40b5421f8b36 0x87c476808d1532 0x87e486859b112e 0x5ac056807501c9) (w 0x31c2072c135027e 0x111e0568035196a 0x6040c1841b10f6 0x32407281b10a06))) (q (q (w 0x138e2cd88971172 0x11ba072c0e50361 0x31c3a88289015e 0x115c38080e50182) (w 0x22e42718cc5030a 0x2464251859b112e 0x87c25d88750972 0x6344868505121e)) (q (w 0x11bc2498cc481cb 0x2640868303015a 0x274210fc0e5027e 0x309471c44578372) (w 0xe843ac44e386aa 0x60c5f28c75086a 0x32427183ab036a 0x2b4237838f198a))))))) (q (q (q (q (q (q (w 0x115c43a821f11da 0xce409f89070046 0x22e4484813509ee 0x2434391859b112e) (w 0x141448780e5021a 0x17c210fc18d0a0e 0x138e0db81b30192 0x68c0d482a101d1)) (q (w 0x2f94057839d0332 0x22e427183b713c2 0x243422b88750be3 0x1414487810d043e) (w 0x3942cd8897031a 0x10bc02d81e08d67 0x2f3a35ec4bb1986 0x1e1c27184a50756))) (q (q (w 0x402d8115085e 0x3c40b189151212 0x1b6c0f0882a8db7 0x58446e86bd10ea) (w 0x39410f86b302c6 0x24342cd88971212 0x3960c68505121e 0x21ec0f0c40509dd)) (q (w 0xa2210fc19b0302 0x304063887b03d2 0x373407680e308d2 0x2c445c819b0306) (w 0x5bc44b41e981de 0x156410f44698b36 0x107c10fc7510162 0x60c5f246b381ca)))) (q (q (q (w 0x1ac03280e30362 0x22e427b86b30842 0x3940588443031a 0x140c0ac821e8363) (w 0x330a072c0e50362 0x4342cc85351652 0x6e404484bb08d2 0x166c44b80e510ea)) (q (w 0x634282890f121a 0x10a464784ee81cb 0x32d459f41b187f2 0x22e43a880b10346) (w 0x11a606080e8843f 0xc24058821f843e 0x225c67d88750a6a 0x394297859b0abe))) (q (q (w 0x243c25c89190946 0x1ace0c6890d0a0a 0x1acc32f824d1239 0x243448a84b91232) (w 0x157c0c68505121e 0x87a359c0e50a5e 0x87e05884cf0612 0xbc45f28b3f157d)) (q (w 0x67c0d683dc8d7b 0x1dfe45c86db8d7a 0x2e4448880811225 0xe8448e86e916ce) (w 0x87c48c877f0706 0x1acc2c885350162 0x157c67d88750a5e 0x246c486890f01ca))))) (q (q (q (q (w 0x225c0c685070a0a 0xec27740818b36 0x31c43d80e301cb 0x68c0cd8b3f0302) (w 0x168a0c6c7511172 0x87e040891f0a0a 0xa8c45c86bd0319 0x87c4878081123e)) (q (w 0x17c20c6c59b112e 0x63405880ad027e 0x243c15187510b06 0x247c2cd8897043e) (w 0x243c0dc88750102 0x6362cd8897043e 0x1cf2151c6fd1949 0x12e431983c5147a))) (q (q (w 0x2042297c7471232 0x28ec662847d0936 0x225c48a890901de 0x331224dc90d0b36) (w 0x1ce452989e908fa 0x168e48f89151212 0x24422f8c40709dd 0x126c43d85f10a5e)) (q (w 0x27bc3a389190972 0x247c618891d031a 0x243410f890f0102 0x2042d1449b8ea2) (w 0x24643a386828a5f 0x243c0c683c50a5e 0x1bf4662890d043e 0x126e24d8081123e)))) (q (q (q (w 0x1b40338af511d9 0x225c040891f026a 0x2f94075406d8b36 0x62474788750946) (w 0x1bf4299808d072e 0x1940338cc511da 0x140c038806b0836 0x63445c849b00da)) (q (w 0x20448f859b112e 0x626486821f121e 0x3a3c43a84a31501 0x19c476808d072e) (w 0x140c038806b00ca 0x247c2cd889700da 0x6c455640678102 0x166c44b818d1532))) (q (q (w 0x1fbc329812c80db 0x122469d40718e8e 0x1a8404482b50596 0x18cc529842f0d52) (w 0x23b403889190972 0x22e448a890900da 0x243c0c68081123e 0x225c0098911043e)) (q (w 0x102c21085230b36 0x21d2009c443121a 0x1d44768b8503d2 0x5b457a8e9d08ae) (w 0x242448382cd02d2 0x140c19c8897026a 0x62403387510026 0x24740c6859b121a)))))) (q (q (q (q (q (w 0x243c040891f1862 0x14e429b8583043e 0x87c4878c31123a 0x4e29a8081123e) (w 0x141c02280ff17f5 0x1b60ac8d9480cf 0x16a2038cbbb09d5 0x5240bb412d8222)) (q (w 0xde414e82c48313 0x27d468585008363 0x4440138a0483d3 0xedc4a5429d95d6) (w 0x397c0b542c597ca 0x150421b853c86f3 0x4860908342872f 0x268a24dc12710bd))) (q (q (w 0x73c4704523883e 0x14be2ab871e839f 0x2ae2299c1f50cb1 0x14f61e38acf03ea) (w 0x174a2a0c15d1735 0x4a422545a39c5e 0x153c26641298236 0xda46b345a98a86)) (q (w 0xd446a483528ca7 0x1b146c0873c8cb3 0x11745a946838dce 0x2d6a359c45b172a) (w 0x60c0da4751857e 0x1e1e70181ce8eff 0x396a0e7ccef039d 0xc940c547f18aa2)))) (q (q (q (w 0x476095811c8317 0x14f21c0c3b70701 0x15245e143b78776 0x14f62c28ec28777) (w 0x12d22c2c6210c8d 0xef427944b58832 0x13d624784f489e7 0x1bca323c6210ca5)) (q (w 0x43c0a246538c46 0x1bce3a68e0a828b 0x1a4a1bcc15f06f1 0x8d475546938cf2) (w 0x208e31889fe9037 0x1b3a415c0170935 0x29e241cc9ab164e 0x217e1c389ff052e))) (q (q (w 0x21ee37585190e25 0x221e1b5836906a1 0x2cfc45fc0af033d 0x361a463c3c113c2) (w 0x47c27548df8ae2 0x15cc3858b5e91c3 0x1284168868e8e17 0xb460ac841b036e)) (q (w 0x23b6263856f0b41 0x241e2218d871679 0x1472128c50504a1 0x12045ad451d890a) (w 0x5741b244818906 0x271417883dc9213 0xa6431c8c8885e3 0x2446389870f110e))))) (q (q (q (q (w 0x244e15b82bf0bdd 0x245621782490859 0x2d8a2bec57d0fc9 0x82c573456d8ada) (w 0x23fe47f89348fcb 0x14462c389df0a21 0x1bd248dc1b91119 0x2bc14446f586ea)) (q (w 0x24ee0eb876a923b 0x5d40bc8d071935 0x121461c494b8256 0x14244a5494f91ba) (w 0x268e2ad843c9297 0x26ae2d68b170c01 0x4fc3bf8be50069 0xf1466284e30192))) (q (q (w 0x15642a588750b06 0x22e40c681b90542 0x20448f859b112e 0x247c45c8414827f) (w 0x160c54689190102 0x4c09f8081123e 0x87c4874013921a 0x101427840138026)) (q (w 0x4fe18082f48103 0x5b20c6c6cd1885 0x2a4c39e421f8846 0x191c38942a18d22) (w 0x2c0a17ac6e9172a 0x13442d044e3815e 0x291c584865289a3 0x17cc39e459b8c12)))) (q (q (q (w 0x210c2c845a18a06 0x2dac5ad45f38a72 0x1a4610588b28c8f 0xb9233ac63b0ce9) (w 0x158447440d581aa 0x21d609c8bca9087 0x2e4a151c44d0545 0x225e35086a70522)) (q (w 0x31d245cc49916d9 0x4a486c1990306 0xe6c009490f959e 0x246622f8ab28737) (w 0x1bc418a83ad06ed 0x26f62488a72923f 0x170a4e3c02f104d 0x1a045bd49cd8dde))) (q (q (w 0x1ca43e586f493a3 0x1af469946f586ea 0x152c58d49d3967e 0x64468a8b3e93bb) (w 0x27be48c8a0a8323 0x3a24fdc3c1167d 0x27843bf49fd99aa 0x39a504cbe505fa)) (q (w 0x35c459740e7815a 0x28560a68c3e941f 0xf921edc31707b5 0x21c5be4a1797ca) (w 0x289608f849a810f 0x22cc0434a27825e 0x90431082911c7e 0x7644ad86151c96))))))))) (q (q (q (q (q (q (q (q (w 0x2e1c5d940878416 0x28140b182408c2b 0xeb409b813915d2 0x256e1058a5b1672) (w 0x19bc10888bb0581 0x2e1a515c3af0572 0x314c1604a31853a 0x28de1c28c0c946b)) (q (w 0x373a0a8c1d902a1 0xd4c1a88887056e 0x1c3446284f09473 0x39cc39e44f18a6a) (w 0xd4c15b8dc8918b 0xf8251dc30f13ae 0x160419c43e1974e 0x6cc24e81ae947b))) (q (q (w 0x5740aa849a893b 0x295e3ab8b5e949b 0x29664b588c91ac1 0x51c70782ff07b9) (w 0x37c2532c39d077a 0x25ac4648a65028e 0x29c6613801294cb 0x90414681d90985)) (q (w 0xd8c03a82030486 0x14e429b814702e2 0x23d44b38939148e 0x29c437480cf13fe) (w 0x2adc4b7897112ca 0x2584464896b14ca 0xf5c092817194b2 0x25ac1c18a8b0e8e)))) (q (q (q (w 0x2d941ee43d79192 0xf5e1de8a6507ae 0x4941de8ae302e1 0x23241eb832116ee) (w 0x1d1c1f2417192d6 0xc845bb8171077e 0x5c64b588c907ae 0x23240a38953167d)) (q (w 0x5c41de830507ba 0x2324713414792d6 0x6740c18b7682e3 0x14d4464810d07c6) (w 0x1b7c43e43d7877a 0x284447a83d71292 0xf5e4b0889f077a 0x254a4a4c7c302dd))) (q (q (w 0x2cfc4a488f51562 0x258443e81b91192 0x11c12b4949913e 0x254c2778ad10076) (w 0x258a023c2f3151e 0x39c24a9c8f511aa 0x23241a38b4b1136 0x254c203816d1272)) (q (w 0x14d427781b907f2 0x43c088810d10fa 0x11c47a87c3113e 0x14d41de8949021a) (w 0x23241eb8b3f0706 0x314727404792c2 0x1a1c18540c58452 0x30c16a430b8992))))) (q (q (q (q (w 0xc8c0c340c38452 0x27fc06784c2830f 0x25944b889450dd2 0xd943408685061a) (w 0x61c1f982290186 0x100c568830b1c5e 0xfe44a985b5080e 0x14d41de89671272)) (q (w 0xe741c185370a72 0x23d41eb8b3f05e6 0x25bc4648047076a 0x25844b5814702e2) (w 0x11e29a84ef14b2 0x75c0e9804b1791 0xcdc42783130622 0x43408f812f0666))) (q (q (w 0xab41da88f5008e 0x23241eb8383167e 0x25ac0a389671272 0xc44448404794b2) (w 0x61e4ff83330c86 0x1ddc185c7eb0761 0x61c1c28a0b0f82 0x19c45ad41878dd2)) (q (w 0xa5c19b43658ac6 0xf5e1c389ff076b 0x143b083651021 0xccc19b831303be) (w 0x21f436f88f48ce3 0x38843bbc309060a 0x29644b08147113e 0xd94261489192d6)))) (q (q (q (w 0x1cb20c3c3d7030e 0x25947518b170b16 0x19c40ec88f50e7e 0xc343668311030e) (w 0x22444ff8333066e 0x259c49c834707ae 0x1ba429b8539077a 0x25bc023874712e2)) (q (w 0x29644b0896b02e2 0xb520c3c147113e 0x2cfc0638661043a 0x162c1ee887d16b6) (w 0x1b3a1b2c8c90372 0x43c2dc832d1026 0x1cfc7518964865b 0xcb4198830d0d9a))) (q (q (w 0x13bc568835e865b 0xa5c19885f1061a 0x27fc19684c312c6 0x204408685351192) (w 0xd9462a84410ed6 0x25c437483bd060a 0x14dc4b380470e8e 0x5c44b789610a72)) (q (w 0x44449c896b14b2 0x51c44f8187021e 0xcb41c18d52865b 0x43429a83bd1192) (w 0x2bdc4b1432d830e 0x16444d884f0be2 0x1dac025807b02da 0x259c49c8c550882)))))) (q (q (q (q (q (w 0x133c6f3436591ea 0x2cfc65a846f086a 0xc244648e11015a 0x60c48e81a28ce3) (w 0x30406181af167e 0x1984338884f02ae 0x21f45ad889b0612 0xcb41b281b90b16)) (q (w 0x61c0868111021e 0x11c3a389710dd2 0x232429a85390a6e 0x25ac0b8896f077a) (w 0x51c44f8a5912c2 0x2d2c0578e52808f 0xe1c3e482ad0512 0x25c43748713070a))) (q (q (w 0x68c0ce8c5d0306 0x24e43b389671192 0xb543428a62830f 0xe0c59f82290196) (w 0xef44648347030e 0x2e22065c04b11ea 0x61e1798b77167e 0x1604066815b036d)) (q (w 0x2d40c18289002e 0x68c0ce89dd0166 0x25c42af87ee8167 0xe0c1ce8a470b2a) (w 0x19c443e81b90166 0x43c44d80cb109e 0x25bc4b0889f077a 0x32e464818702e2)))) (q (q (q (w 0x1a1433880c3109d 0x226c36f897110fa 0xef41c18b3f148e 0x30e464818711ea) (w 0x2c414480c51bcd 0x2cc43e884f015e 0x60c0c281810dbe 0x32c06181a3033a)) (q (w 0x25bc1de88c9030e 0x29644b0896b02e2 0x23d40238147113e 0x2e742c08de68167) (w 0x1b7c43e80af0162 0x6140c0884f02ae 0x44406181a3033a 0x25bc46480b30046))) (q (q (w 0x29644b0896b02e2 0x23d40238147113e 0x63c2af89fc8167 0x3040ab81af036e) (w 0x226c097887d109e 0xef408687770dbe 0x227c52c896112d6 0x30e47a8047028e)) (q (w 0x64c05081570939 0x32421a80eb006a 0x15646f380c58992 0x1ddc36f887d13ba) (w 0x32e47a889f12d6 0x1f0c5558c931695 0x33644f893910fa 0x379c06683090189))))) (q (q (q (q (w 0x43c19789dd0ab2 0x1c4c1c180cb0222 0x25bc1de83470dd2 0x29644b0896b02e2) (w 0x23d40238147113e 0x37ca062c0c30166 0x3144b884150ab2 0x30c059896b1192)) (q (w 0x25c437482d88167 0x11c0598305013e 0x25ac0b8896f077a 0x252c457404794e2) (w 0x26fc6d48a46813f 0x30e57f8c368167 0xc2a062c53916d1 0x3364df80cb8f82))) (q (q (w 0xaa20a3c4030cb9 0x55e4e085d5054e 0x7b20b8c06f036d 0x141c5b841938222) (w 0xccc087882c83db 0xaa6288897e854f 0xb667088afd024d 0x2f5444e810d09e1)) (q (w 0xbce3198bcd03b2 0x1064185c5810a05 0xce0198012865b 0x1121b2c3bd1add) (w 0x10642fd449d8632 0x226c42444f18cfe 0x48618f81208a23 0x135218fc3a70025)))) (q (q (q (w 0x13a21d3c4190b02 0x4c463144d58a0e 0x12744a645fb8026 0x5c18c80808ce3) (w 0x381c09781268103 0x160c212467f9afa 0x1dde59088368e7f 0x126a3f7c75f1865)) (q (w 0x4c4009414d829a 0xd441ed83548263 0xdda1edc3470202 0x12243298a550a4a) (w 0x5360a684fe8a4b 0xd1c0808387029d 0x50c27f414f8662 0x524384414d829a))) (q (q (w 0x4ae09580128e13 0x6d241bcc390b2d 0xf2a448c0c707a6 0x22764488199015e) (w 0x25ca415c01b1055 0x7c41548c99a5a 0xf6c31d8b509057 0x19a4474491d86a2)) (q (w 0x15342ae882a9293 0x15765d98e868a9b 0x53e187814f06a5 0xe9e28383a70939) (w 0x275a24ec7530c9d 0x2892327cb9f170e 0xe9c283894d18ae 0x7b60f685070c8a))))))) (q (q (q (q (q (q (w 0x38da1d3c3af1a99 0x357c38846458fb2 0x39ac3e2494b870e 0xd1c0808945148a) (w 0x14e413c4953861e 0x1ba42d680cf1a5a 0x2b746e942798cc6 0x15ec6f649c190e6)) (q (w 0xe661cc801293fb 0x133224ec8b50939 0x94e2b6825316c2 0xa8a508ce2f09d1) (w 0xa2151c1ed0ad6 0x13522b5c6330c72 0x2a3447a4a258ab2 0x6d4504823a94b3))) (q (q (w 0x25660a489588477 0x2cc447b81b9112a 0x302c47d4a638a0e 0x241424e890103da) (w 0x160411d4a659a1a 0x133443980c909ea 0x22d42ac854b14c6 0x358c033423b94ca)) (q (w 0x298e0f688fb116a 0x241411d86e91202 0x296211dc49d1a1a 0x2cc411d88f70a6a) (w 0x298a11dc49d1202 0x343411d89050dd2 0x185a11dc49d1202 0x141c36e849d03da)))) (q (q (q (w 0x296611d89030e96 0x298e2a68e2f09a9 0x298c4fa81590cfd 0x296448086dd0776) (w 0x141c11d89030e96 0x30c4481423b893a 0x5d60a481748777 0x105648088b50829)) (q (w 0x105224ec3091b55 0x54c3ae44158b06 0x78233fc3c50b06 0x1d7629a81e1825e) (w 0x17c41c18a4311f1 0x1d742ac812f1c22 0x30c4481867f1092 0x21ca521c905082a))) (q (q (w 0x21243ae8a431a3a 0x105648284150cfe 0x140a3aecea70025 0x564521c1b700d6) (w 0x241420a83c50b06 0x13bc0ca8c74882b 0x282424980370076 0x32405681b50efe)) (q (w 0x15fc45a845710e6 0x56433f8849026a 0x133447a83c50a7a 0x105648284150e72) (w 0x105444a89db1209 0x130665e84c0882b 0x15640588bb705b1 0x214088816a8aff))))) (q (q (q (q (w 0x19846ce83e48eff 0x15dc3a483c50e76 0x21e4482841511ee 0x105447b87490aee) (w 0x141447b43e5920a 0x23dc3a48253082a 0xf944808905082a 0xf960a9884884a7)) (q (w 0x1f9a20ac8b318f9 0x18a41c489bf16d6 0x26fc5cf86928aef 0x94c61088fa90f3) (w 0x30bc3534a599202 0xcd40094a638cd6 0xa41fc85bb087a 0x1b3c19c840b0856))) (q (q (w 0x166429a8c370dd2 0x15842b1855f0972 0x108c07c80fb0ff6 0x5bc0428b8711de) (w 0x5a447888fd1766 0x2124097846e81f3 0x38c26780c1099a 0x2404180843501da)) (q (w 0x23bc4a380af01f2 0x108c56e8b8701de 0x5bc0b48075010a 0x23c45d9855f116a) (w 0x9ec22340f991fa 0x22d444d89471092 0x106c24684991382 0x106e2c083390816)))) (q (q (q (w 0x28607580350141 0x2c0407180651d99 0x282071c8b9015e 0x14c2050c8b91d9a) (w 0x3ac2678e9513c2 0x38c050806500de 0x23d445c89c10612 0x111e205815f116a)) (q (w 0xb5c0db806f0141 0x57c4e08bed1172 0x1cbc1d58a0f0abe 0x198c20585e70d8a) (w 0x94c47d84471202 0xafc2cd40a191ea 0x111e2b08a3316b6 0x133442485591c21))) (q (q (w 0x56c0d981851136 0x23c41d58b9f11de 0x3842298c25311fa 0x23bc44d88490632) (w 0xaec1c1838914b6 0x14c45e28a5504da 0x1fa41c189c1083e 0x111c43c855f0882)) (q (w 0xa6447888fd0bba 0x18243598b95148e 0x28447a840b04a6 0x1642223c0a10832) (w 0x111c25c856b141a 0x23f447886b3172a 0x111e47a82530816 0x377a298c3a105b1)))))) (q (q (q (q (q (w 0x14c42cdc9011732 0x240c20c841f1c0a 0x23d44e088b5088e 0x166a223c40b0142) (w 0x14c44818535116a 0x23d44e08903083e 0x111c29a840b0142 0x22d434b84788a63)) (q (w 0x102c4e087230b0e 0x1c1411d88f504a6 0x21642e1423b8a62 0x11e625285890fb6) (w 0x166e7088afd1091 0x27ec05683e50321 0x1d445a859b13a6 0x8ec20f8479085e))) (q (q (w 0x116c29886e90a6e 0x23d44e084470a6a 0x23c412980a10bba 0x2b6a050c40b11fa) (w 0x13bc2f8840508de 0x23ca11dc319015a 0x250c5a34319825e 0x111e6cb801287cb)) (q (w 0x1332237c5831689 0x15e408144798af6 0x16042664103889a 0x1ce0d58072889b) (w 0x68a298c5370b29 0x23ce05888b5167e 0x60c0cf81b1035d 0x39040748061027e)))) (q (q (q (w 0x4bc08f88490182 0x2c445a8cb511e6 0x19ac5ff86a6827f 0xc4463d82a68363) (w 0x23ce3748b21070a 0x231a328c74d0ca1 0x278417e8b010352 0x246425784308353)) (q (w 0xdee1bd8eb685fb 0x4a1d1c3a30025 0xca419341e783ce 0xd061a08012864f) (w 0x4a19fc33f0025 0xd1400943438686 0xc6e18d8012868b 0x4a18ec31d0025))) (q (q (w 0x7d400941ef83de 0x7de0fb801283eb 0x7fa0fcc32903f1 0xca40fd41ff8652) (w 0x426194810883f7 0x4a1bec37d0025 0x26ec00944af982a 0x10f621e80129287)) (q (w 0x4a4ddcc8b0025 0x354400949c19a82 0x16be2d78012941b 0x39521e5c3cb0025) (w 0x139c00943298652 0xe961d2801289cf 0x4a123c2470025 0x20ec009433b8676))))) (q (q (q (q (w 0xede1db80129077 0x4a299c5330025 0x268c009411d823a 0x27e04f80129347) (w 0x4a090c1210025 0x311c009489d913a 0x40e28681028027 0xf5234ec1390d39)) (q (w 0x1ba439789bf0912 0x120428e842e941f 0x29ce5c3816a94cb 0x29d634b86d91035) (w 0x20aa540c1d3066d 0x34da542c54b0ab2 0x2a2e18783531c7e 0x2e32547c3ad15d1))) (q (q (w 0x2a3c1d683350222 0x82c1878a5b1c7e 0x37fa555c139026e 0xeb45454aaf8222) (w 0x2a2e0eb81d314b6 0x267a558c3b31719 0x1a8c29d836917fe 0x2d6c5e289ff1822)) (q (w 0x1b5a4cfc6e9153e 0x284237fc6ff063a 0x22444874ab38a0a 0x11ac491489d913a) (w 0x34b44ca45298a52 0x243e4cc899b1306 0x2f120c6c18d069d 0x14dc2614ab7973e)))) (q (q (q (w 0x1c4c38880cf0a72 0xa444ff4ab98dd2 0x8fe0e98387047e 0x38b2148c8ff12fd) (w 0x1d3c2a28a2110de 0x29842a88133072a 0x4ce4f588bd0a0a 0x157c27484730fe9)) (q (w 0x2a2427f87f11806 0x23340ad839513ea 0x12f4560887e88e7 0x151657386a711ee) (w 0x22842a28e2712f5 0xe544b084730a12 0xa4409988cd124e 0xebc15882b7057e))) (q (q (w 0x632099c3ab055a 0x305c62f418d8416 0x2b5213dc27b1116 0x11ac4f6447383a6) (w 0x34ba235c5711d6e 0x118c32145458c62 0x16440d888428e9f 0x291c1c28b950c12)) (q (w 0x2ce23f8c6e90972 0xafc52d48bd826a 0x18cc22948ff8576 0x1c4c6dd87150dda) (w 0xb6c47f86a693db 0x239618e88e49443 0x9f441081d90e9d 0x1b24388474f84ce)))))))) (q (q (q (q (q (q (w 0x2afe16d8cba9577 0x22ba560ca051269 0xa74327491b9236 0x4042b18bb30b16) (w 0x2cbc4cb464f868e 0x2ad40bb4ac38dd2 0x14142b9814907ca 0x2ed4268837882ef)) (q (w 0x1ada1f2c1350a0a 0x16a41f244c5898a 0x5dc44a8573098a 0xfe46b5842a87cb) (w 0x102c2a988f509d2 0x15cc1f2850509fa 0x14146c3831887cb 0x14142d484eb0ae6))) (q (q (w 0x324168838c8633 0x296439183ab0aea 0x131c2b788b504a6 0x4d44ea84fc85a3) (w 0xdc0cb437986f2 0x23b426382d10192 0x110c52c83ab06f2 0x5dc44a810d0ade)) (q (w 0xc6428285cf07ca 0x23b443941979af6 0x29842a883f916ea 0x240418c81971206) (w 0x23d40bb889507ca 0x14c3b541778a0a 0xb460fa8342832f 0x4fe2ac84cf027d)))) (q (q (q (w 0x1ac45c80af1b71 0x1d8c08681b70346 0x56c2af80f90a06 0x2e7c15f88ef16b6) (w 0x23d447888fd0756 0x2cfc29b85390a6a 0xce218cc8b5055a 0x157c32788ef0142)) (q (w 0x1f2c18cc319137e 0x1ba462a85390882 0xde647e853711e2 0x1dac2f8804b0a21) (w 0x434088810f11f2 0x217c1eb864111de 0x14e429b844106f2 0x23c44ff87130a6a))) (q (q (w 0x23dc3748c5511fa 0xc621bcc25302ee 0xe1c3748c5511fa 0x4fc3c984cc8633) (w 0x21cc08689dd11f6 0x190c25d80f91356 0x2e542cc85951202 0x282c4268319151a)) (q (w 0x23d447888fd0fb2 0x5dc47b86e918aa 0x14c207cc3870706 0x280407c43198ac2) (w 0x94c47a83790632 0x275a07cc17711ee 0xce40b288ef17d2 0x240418480a10862))))) (q (q (q (q (w 0x12b448c855f0fe2 0x23d437485f30a72 0x6e443988f104a6 0x28ca18cc17711ee) (w 0x130c3b28b6b0ea2 0x190c304884d10a6 0x11e40db43798e1a 0x56406083ab08fa)) (q (w 0x162c2cd89bf10f2 0x23c447e85350a6e 0xe361c1817711ee 0x6e443983090165) (w 0x1cba059c17711ee 0x23bc5cf83e591fe 0x157c2b083391416 0x4fc1c686090166))) (q (q (w 0x23d437488f111fa 0x2841c381b910e6 0x282a059c17711ee 0x6c429b870d1822) (w 0x2cc48087f10972 0x5dc47b88f111fa 0xc641c388f50dd2 0x2ce07c82530706)) (q (w 0x128218cc57b0899 0x133406484c90142 0xe3618c817711ee 0xc641c68185046d) (w 0x2524480813f0612 0x26fc33083ab057e 0x1c4c29b858b16b6 0x6e443980b313fe)))) (q (q (q (w 0x94c37488b501f2 0x2ce478817711ee 0x23ba07cc8c7046d 0x61448f84cd0836) (w 0x4fc18c80f902f6 0x2ddc47a817711ee 0x230207cc8b506ce 0x3e44808a530972)) (q (w 0xccc47a8cfb10e6 0x23dc12983850622 0x12a40f140f982ee 0x158c5d985a70f5e) (w 0x14d429c811101f2 0xc4413e87130666 0x2cc13383851152 0x5dc47b88f111fa))) (q (q (w 0x1552059c2530dd2 0x24fc21640f98d9a 0x1c240b9840b00ea 0x15642a584cd0292) (w 0x142409288f509d6 0x5d2059c0b3112a 0x2cc092c5090256 0x2fdc2f086768257)) (q (w 0x204c430826d1166 0x11745d98b6b0aee 0x18244788a8d0b32 0x26fc5198bc5184a) (w 0x1c4c47e82990c52 0x1564658413f8dd2 0x24440508a6882e7 0x21cc0b9838d1202)))))) (q (q (q (q (w 0x19842af813f0372 0x18a45e28a33137e 0x2e5438986090532 0x277437488f111fa) (w 0xe641298a7111de 0x4ac44a88f50262 0x4ae059817711ee 0x38bc424831900d9)) (q (w 0x10f41d2804108ea 0x277409585350346 0x2cc0988399095e 0x3842095c3bb0167) (w 0x21cc09fc55b0742 0x4bc27783f91986 0x156c0bb88f711ea 0x2cc4818d99112a))) (q (q (w 0x33ec2af8e8e82eb 0xc6405886da82f7 0xe842ad88b50a06 0x22540bb88f70142) (w 0x56405989031b32 0x2e646e80b88143 0x2b740dc8cfb1a3a 0x28447888fd10e6)) (q (w 0x5dc47b8afd1092 0x5d46cc88950ab6 0x241405989030742 0x2402050c8f50256) (w 0x240c45a80a11c4e 0x20142fe40a18166 0x6c452482ee8167 0x241c74a412b8cc6)))) (q (q (q (w 0xbba0bac4fb0b3e 0x14aa0bbcbff055e 0x83c63e423783da 0x83e09c888706aa) (w 0x94e52d805913ad 0x2042059c7db0165 0x344438f42af890e 0x1ff218cc6e70d8a)) (q (w 0x17466e43678532 0xe9632a882a871b 0x67a1ddc2531779 0x156c4dc81830cb6) (w 0xebc1f2441b8df6 0x8ee097823a87cb 0x113611a86d91385 0x5760ae82290799))) (w 0x10c42158025032d 0x32f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(4,548888),(6,1000293939306824141793743487026),(7,1805979735667294212),(9,14765719604),(11,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(20,11953940563712092479558),(25,1026874044844417049),(26,936845489248256133),(30,120958896783493),(31,17047003262),(34,14765719685),(35,12281839688),(51,136904097628322),(52,113260906021007),(54,14899863687),(56,120956212150296),(57,67404920101851525834408071),(64,981903479848206469),(67,314470623701919972427928248345),(72,62128782958640),(75,999908531435126919),(78,105007051874326),(79,138546787024920),(80,1376296),(81,92369178460297),(82,131956429430928),(84,901258132033129809413424119852),(89,2150187984958874054217995293065282),(92,21104009714349000574407028483975020552),(93,1044962122512515238),(95,1216014784571498502),(97,2515281263461055165612601259868192),(98,2576175538225075449395465035399212),(101,3910993502292410744876),(102,314474552821482660866946351148),(103,572024229798355023),(106,91880170278820815613206537),(112,896260311211122713),(113,1035937327514755217),(114,120956212289669),(115,7674638247921714266245),(122,876598),(124,454900949316952085),(127,1121518363878793348),(128,1491011),(129,1148544363917959321),(130,218259904036963),(132,100067571884085),(140,855780689780817940),(142,81922609283096),(144,103365100068916),(145,118757524570245),(146,1253428),(147,80273342496881),(148,932334193576419462),(149,572019281995890735),(150,14499438108649850052614),(152,1220660),(153,572025328839942191),(159,16979730565),(160,125908847100037),(162,29139474259987),(163,9298240007367680368812),(165,463901001410486280),(166,1080985970856370308),(167,2535563660369472862852026797801476),(168,2535563674272599466825920662413334),(171,8560320698772324827284),(174,100617260753031),(184,999908531435061383),(185,112712559526033),(186,77379738971042150289719512),(187,572017632728195119),(189,29319402933486917676834824),(195,1085488468354941076),(196,14496768136),(197,12550570131),(198,463909248687333417),(200,7010614017409712005261),(201,2150158270771006118239077379776518),(203,123615616863447787264712722),(212,990906280049918097),(216,572024230469304367),(223,224307217989731),(224,213861857525859),(225,216060880781411),(226,138554573168781),(227,1639378441399312433),(231,139103590449315),(234,69826370846779),(237,684616420914790424),(240,14765629573),(241,10773348923201055662084),(242,88255274414892394825711620),(243,95119098552372),(244,126458333937801),(246,2040039),(247,125905424130100),(249,4685981958108659130390),(250,125905692565556),(251,125905155432500),(252,774711505958502453),(253,1026915284316102709),(254,1148557008570015906),(255,1026913085091250229),(256,38085074302354262623354902),(263,262462028929455148593148272647),(266,262460819745340580137078677510),(267,10847144912193109426215),(268,10847144907794660253702),(269,4612194980714175078420),(271,119988581118641876454522898),(278,1040455772629491847),(280,819750800968704134),(281,1035923583082487942),(283,16711950555),(285,13825613957),(286,247720521641435143),(287,4686035973815725793318),(291,1062975421308510260),(292,1459221260285812740),(293,563012082606710829),(294,16980517069),(295,16711712916),(296,2072801),(297,34088551882759),(298,55531914371117),(302,441403896880578610),(306,140203907317905),(308,2435204417556077133828),(309,75264524615086170844102863),(311,108312969494662),(312,125909048344773),(313,22542538678277),(314,1806001728584532012),(316,2576175538829649066693219771285570),(317,9150364261369926058000),(318,68723436593188),(321,262474118076930293647676858374),(322,563017579627978772),(323,990900232534524037),(324,102266259734690),(328,138546787385398),(333,14698610836),(334,247727118711201797),(336,5172608729671458850694393765396642),(337,9445881520549575532763),(339,2028404386586195586886435954958342),(340,138555176222816),(343,65799361959462409169808581585764122690),(348,30239925592079),(353,307042076661112988414421516332),(354,797226204553945230),(357,68726255132717),(358,328793011515498503),(360,8449455560357066211380),(361,882786897335287840),(364,990895281846403185),(367,139104932700357),(372,16712081640),(375,67627347927078),(376,7268872952336602202253),(377,7969556451925133008937),(378,4686035995257410584622),(381,9298172442926566744188),(382,4612235519709502054408),(389,13893157014),(396,9335043396577402855492),(397,12282388532),(398,12550823988),(399,2072628),(403,837769598262722613),(404,75566202645135322781237301),(406,15503843478),(412,14899790007),(413,120960775774260),(414,29140346839060),(415,103366039601204),(416,97867541938228),(417,846774597487591476),(418,103365100077108),(427,2150190453584401461496005454520324),(428,999907981209788583),(429,436900846270357521),(430,1040435979809603719),(432,12282282131),(434,12282282119),(435,55529901105197),(440,3320787768321882767364),(444,11602063195353563339394130766627176038152142274604),(445,1148541614534811801),(446,13154590772),(447,1144052858985267355),(448,139100771729555),(454,508946892684664839),(455,17181196433),(457,2435078316766309433348),(458,139100905914530),(459,191323345518685),(460,1548340),(461,16980090932),(465,12684992564),(466,9335133495515099644110),(467,572024230469099567),(473,69826370822199),(474,490925348289355796),(475,1031429330310545460),(477,16948995738812707946740435164724346884),(481,140200551743650),(483,105015642783906),(484,77078245444448234050519202),(485,1148513574035144756),(490,32040076422541273222185026),(491,572025875709927444),(492,283753167957860360),(493,32038821863774984626946052),(496,1153025970493735062),(498,572024226576769071),(499,140754468700322),(500,80273342496835),(505,887298196832829572),(506,896305396087570564),(507,124804368744580),(510,1085480221883375756),(511,1459208065542299652),(512,1459221259950268420),(516,125358017388676),(520,1468229558850879559),(521,1468216364308684806),(522,32038784970291235590078502),(523,1468229558850871302),(525,1139542662422429883),(526,77380587593332631518183569),(528,126457663250566),(529,14647043593583743614985),(530,122060287524996),(538,1085481321462112396),(540,56631425687559),(542,14765555764),(544,15053020595190753755202),(546,923326993851793540),(547,1843252),(548,1085491220020134033),(549,932334193106534532),(550,594280434324776486052800307217),(551,4575269945379467411500),(552,986377388634980484),(553,262473513614020486333089488900),(554,119860593524899),(555,436889297707253777),(557,51132458672198),(564,936845489248239751),(565,1148541614534795417),(567,1153061708514033826),(569,490921499461754888),(571,572013781216305199),(573,454893802491289620),(576,69827377635407),(579,4686022487208381456452),(585,932341889620869256),(586,8892371100950639263949),(589,131951194325124),(590,1085481873164083336),(591,77078245453459833969164438),(596,37782953708079925550268453),(599,1204276),(602,1044962122311336143),(608,4169324483266855952406),(609,2271899778577775274351287710793772),(618,16711909572),(619,108097937136992260),(620,463926291520200745),(621,15101296848),(623,213861052080146),(625,1085481871016599694),(627,584376917884796147473044504628),(632,1085495069048955046),(633,14899667098),(634,16711819471),(636,328789163828871193),(649,16980385940),(650,139648111247486),(654,69827377619015),(655,32040076413527476763377691),(657,1044962122311065735),(658,11145198977482237719080861914699655123074667626540),(660,9150589484786903531640),(662,463924641380319239),(663,1139548160517578940),(664,563003286044237856),(665,8449626711987856973876),(669,68726725271643),(670,140201625632918),(672,127005875388551),(674,1085494519158571117),(675,1139543212245262498),(678,139104328851662),(686,980486898419940576772554711095),(691,9408979025751919280290),(693,97927603583770077184991302),(694,140752589643992),(702,140202430939286),(703,7564011843719093428337),(706,37480722248663321169739820),(713,463910898357043207),(718,132506655170767),(720,77078245412923037128646806),(721,8707908163813708087502),(722,2576143350271125651360332959236112),(723,32040039475003333070569493),(727,17181941812),(729,15436906723),(737,110621398517234025747955790),(738,328784215422476295),(740,8190714696832156696601),(741,14647012061239526465542),(742,17114734754),(743,127008694272207),(744,122060489080974),(757,59380540940324),(760,125908846542981),(765,1343540),(766,12027736547206319644740),(768,4686022494356817854511),(770,4685981958111477964848),(772,572010485164662857),(775,136904567357609),(778,21103644608692608973194863281422131204),(780,20771337619641134942900394858547036164),(783,56631426015279),(788,38387305766268418042265644),(789,508950742452011053),(790,508960090515800137),(791,136905372770520),(795,279807395833728110513388732462),(798,17613609726801040847736056702350442500),(801,13429734148748914294828),(802,262473514794756239832709087236),(803,1002769819828112259811612655682),(808,139104395952301),(809,33854018585804027250196524),(812,88859811125191751070040070),(813,131957302001805),(814,1135039063399170220),(815,4686036002956072681524),(818,2292179711394285029385142635282476),(819,1148544363917934726),(824,125358822768788),(825,2040049),(826,563012081197359145),(827,13503521126143398363182),(828,8523702366),(829,311994441502579288907440308268),(831,2089107),(833,9408839381171007447110),(838,5192925804921273132636621099106478),(839,1144046262788341934),(840,463904300683681833),(841,2576175533086661015109635825705014),(842,1144045712428351662),(846,247720521171632135),(850,4169450593401734242312),(853,508967238280945737),(854,1148550411768438946),(855,1139543211641258146),(857,572025877320769606),(858,1787985132394176518),(859,1843408),(860,14496882823),(862,990889235673391244),(864,3800358072196287201305),(867,110621398472192531379150926),(879,436871705521192977),(880,16712081624),(881,1004372544281518183),(889,1139543211641389218),(890,37481238784529428497416236),(895,140202900676660),(897,15101296836),(899,123314603001751481291939888),(901,140752589619405),(908,454916893846347846),(910,1153060608063275196),(914,2662693),(922,125357547167876),(923,16107004001),(924,2089179),(927,140202229383300),(935,110016861775403971802210345),(941,1751936540138848260),(942,13154099252),(943,1769950938648330244),(944,1787965337157812228),(946,1751958533056086060),(947,1823994134176776196),(948,3318039),(949,1842008532686258180),(950,360328106927792153),(951,3252489),(952,3318025),(953,141295700902000),(954,3219725),(955,170161456479584663999728471862468642512942),(956,3318029),(957,3186959),(959,328791911534084101),(960,3318031),(961,1765480327390117934),(962,3219733),(963,127558852305022),(965,3318037),(966,1144011620587798544),(968,3252503),(969,132506654990481),(970,1153060608666992819),(971,3350807),(972,887253111956381721),(975,3318043),(979,3318049),(980,3350817),(982,3219749),(983,3252517),(984,1085497268072390852),(985,3350821),(986,3186983),(988,3252519),(989,3285287),(991,3350823),(992,1769972931565568044),(993,83572547723273),(994,1783483730447679532),(995,2662705),(996,1819512527466643500),(997,1842030525603495980),(1001,3285297),(1003,3350833),(1004,14352044320389790793794),(1005,14499618272979467206722),(1006,14794766178158820032578),(1008,14899396679),(1009,9335115471767049961634),(1010,3800358072196757004313),(1012,3350845),(1014,9150557950242924298360),(1015,30830486412040401280090116),(1017,15089720408761308700718),(1018,76473265944723366846775390),(1020,3219781),(1021,3252549),(1023,3318085),(1025,3187015),(1027,3252551),(1028,3318087),(1030,14942340130748496445506),(1031,222657145102354),(1032,14610298737421724516418),(1033,218259098591250),(1034,219908366032914),(1035,224306412544018),(1036,1071983720075485350),(1037,74962256284648831390654481),(1038,1153060608935755924),(1039,463924644199129120),(1040,68726724976693),(1041,130300651741244),(1042,3911173669917072728105),(1043,262470492037476336092465086468),(1044,454892702778163205),(1045,131956026753228),(1046,2028404386586195586886435954900998),(1047,3726683708984293662752),(1048,1117012568180719693),(1050,3187055),(1051,2515281263461018213571061480964128),(1052,2474706541639984282934696663859250),(1053,1049457473050804276),(1054,3318111),(1055,463893304023654407),(1057,21104030014093391627327606410210394158),(1058,3285359),(1059,80273342496875),(1061,1026900988382969956),(1063,80273342496840),(1067,1134987379439861884),(1070,1143994578694602878),(1071,572025875844210733),(1074,819735405523927094),(1075,1035908187637710950),(1076,684627416702812184),(1077,1008886589873487968),(1079,1153060606586691772),(1080,1040435979809554582),(1082,328793011045695495),(1085,68725852823612),(1091,33539064520726),(1096,1148539962515472529),(1097,1335320),(1099,279807698249605407915045617680),(1101,1499283),(1102,77077212084469148891095092),(1113,33539064520742),(1115,495452588020785190),(1116,15436669071),(1117,56628540219439),(1118,680100172273197097),(1119,990895283725615249),(1120,8116927720536781561877),(1121,1837521430901375054),(1122,77077802691065268636467366),(1124,68917036431404764574253148),(1125,508962288800735305),(1127,8486430124843791212694),(1128,4649056922774018572332),(1129,1148555359436914863),(1130,454900949786730537),(1131,4169401060404647632913),(1132,4686036006804967432272),(1133,123704857116804),(1134,436891499951816712),(1135,140202833805447),(1136,14765719699),(1137,734116428223029268),(1138,5172586445540940328912192267370548),(1140,309519165997544756919495245870),(1145,2576175538828173128982547298197510),(1151,61026586763311),(1156,855784546461073543),(1157,2150098844208105591415721020260358),(1158,7010609513809950417036),(1159,76776087785532471915626588),(1161,56629546967087),(1162,11953940559863398596612),(1163,4501505510174120886311),(1164,68727664648261),(1165,9297843639466133823521),(1166,2535581006945265998886185518415876),(1167,571990141984759834),(1168,14497120409),(1169,1117012568181407864),(1175,15101313222),(1181,123615100264526885496700934),(1184,1777731),(1185,104465886789684),(1186,562979093835259945),(1187,999899734134243473),(1188,2576175538829833561149505236582446),(1189,563017027187785773),(1190,125358822293636),(1191,20605184110273266148076768136177909768),(1193,2535563661880814667870792604524569),(1195,1116972980930379896),(1196,1769625),(1197,314468810313032924497208221721),(1199,508929300297359377),(1204,4575269945379467436078),(1212,14905446623357811671084),(1219,441397847553171506),(1225,6752183940748373975134),(1231,38388006967750141965844546),(1233,16980148276),(1235,100617260728470),(1245,125359091056692),(1246,9408839391622005768371),(1247,69827377741886),(1248,125906027847732),(1250,108313439240333),(1251,262470492037476336092465086485),(1252,463909248217432086),(1253,76775645027646455489872070),(1254,110621398472192531379216462),(1255,572024230469492798),(1256,72846303883324159557943441),(1257,8117418661831949516936),(1259,34088551882774),(1260,1153061709319864540),(1261,2089113),(1262,14698381460),(1263,141303955292256),(1264,12819202210),(1265,60480052568134),(1266,17114833116),(1267,141295700902008),(1268,38085074455495893286748226),(1269,16980385975),(1270,170159960956072910758540519196124294455300),(1271,20771662150581448055358514477337526316),(1272,140200014823574),(1273,1080943082923106385),(1274,14497210518),(1275,4612194981816908029993),(1276,2068969203979667413389927084244996),(1277,12819341474),(1278,137453719216315),(1279,69827377856572),(1280,563003284903239712),(1281,1135039063399309484),(1282,30240126828564),(1283,9445872508951536042172),(1284,999896434928132238),(1285,262470492037476332793191841836),(1286,14765047860),(1287,314474552821491685659863695422),(1288,1031445275578400974),(1289,8892375605650314879142),(1290,127008089776263),(1291,1153025970695061649),(1292,140202631938190),(1293,104465886789779),(1294,454903698095767557),(1295,77380587498733948458254481),(1296,4169324478868675223593),(1297,16980312212),(1298,16711786692),(1299,16107348102),(1300,53332421533776),(1301,572013781216280623),(1302,8412399913481976782872),(1303,56631627014151),(1304,119988322814696793961603095),(1305,69825498669118),(1306,38387453335714109019439118),(1307,68725651234869),(1308,37480611392546948035944470),(1309,17614360195764928077464281604348329988),(1310,13893157047),(1311,10939973686),(1312,16980517033),(1313,122058542596231),(1314,32989040254996),(1315,69827377725500),(1316,62127776063527),(1317,454896551270432809),(1318,131953677492356),(1319,563000534983155732),(1320,105007051849766),(1321,508960090515644448),(1322,2271904730338006202848682145497134),(1323,132506252411088),(1325,34088551882790),(1326,1153061709319880926),(1327,122058542530583),(1329,572019281391910959),(1330,572025877454987272),(1331,76171182117838041390874820),(1333,62129789599789),(1334,454892702644117542),(1335,13154549853),(1336,1499188),(1337,119988322814681399993368580),(1338,8449153783441192722449),(1339,563012082606932016),(1340,32989040255012),(1341,9445872508951535780027),(1342,219908701577234),(1343,2072795),(1344,270245117720600596),(1345,454917442998018089),(1346,16107937998),(1347,851250156950921317),(1348,14698610838),(1349,2576128482901396048662391750434841),(1350,508960090381426720),(1351,21103644531930654356122563617545666566),(1352,17181909224),(1353,1148555905367113890),(1354,508960089106333704),(1355,4169401049959085973529),(1356,360328107062009881),(1357,7342313101425507639321),(1358,30240126844950),(1359,563017031214809165),(1360,17181311138),(1361,83015275585544),(1362,508960090515251217),(1363,62129655373895),(1364,140204511707358),(1365,21103644623539123957605416581497823255),(1366,328801260268757017),(1367,238718270792998917),(1368,1416247061962499978175463193741045631824314372),(1369,1031448024491704526),(1371,21104030006664844438919634463823945772),(1372,21104030011616605075775592216543068204),(1373,68726724984883),(1374,906210194089666827543739220009),(1375,508963388110790697),(1376,9297978736455073431572),(1377,74961886890406795432304734),(1380,508960089106333764),(1381,14899937427),(1382,123709756735696),(1385,12282380454),(1387,8707709976289488437393),(1388,79172421296209),(1391,69825297104947),(1392,12617965744),(1393,12752126013),(1395,328789163828887577),(1398,972858891896332348),(1399,7305658333200229924999),(1400,1044961022799282309),(1402,328785314934104086),(1404,2040040),(1405,1010193228196248572405989523504),(1406,14765490323),(1410,436900845800652817),(1411,136349576364152),(1412,69825297096763),(1413,328785314934104084),(1414,14765555733),(1415,990899674187997234),(1416,3726571094801937383449),(1417,1148550411634647238),(1419,314470321470415540720478142508),(1420,72543814246061062355009672),(1422,2150190453584585897409895756611588),(1423,563017031214735452),(1424,563017031214342189),(1425,15503966343),(1426,1044961022799282285),(1430,508946894765039624),(1431,572024230469492830),(1432,2040033),(1433,4612172457768168833068),(1435,123709756735686),(1436,463901001746030614),(1437,79167588868105),(1438,1035949974583099526),(1439,12685000866),(1441,60480052568102),(1444,1144046262788087982),(1445,2435213424755130548228),(1446,495452588557656105),(1447,1062977070777532515),(1450,58829375463477),(1451,67627347927110),(1452,32039855007562595975053330),(1453,69827377872990),(1456,1153054010859258063),(1461,122408425186410819356295234),(1466,508946894630887441),(1468,140750106149009),(1470,33853833920188962826453008),(1472,2804229396311583113222),(1473,15101313174),(1475,14647012062339038109700),(1477,16711360605),(1478,144296838723706290810476723457673614475268),(1479,121504558719036),(1480,572025879736934494),(1482,69827377856604),(1483,1085494519158849702),(1486,8191178622027722571921),(1487,2576128490155799620174094440783916),(1488,12752224305),(1490,4685981960860659458085),(1492,508966136420106257),(1494,76472675504764283819761758),(1495,8855121781692070961176),(1496,7181492262),(1497,119688342092277903713206338),(1500,11252991316006586122306),(1501,14563606552),(1506,69827377872958),(1507,307042076661112988413951754284),(1510,4612194980714644938793),(1512,74960669373766134596444185),(1513,436900846203641888),(1515,508960089106317320),(1516,508960090381459488),(1518,2097401),(1519,1148550411634647206),(1520,1076464776828543126),(1521,1134986279256858705),(1522,102266460979345),(1523,140753394712749),(1525,792713258540826705),(1526,508967237542551600),(1528,123314603042287727034376258),(1529,69826371133531),(1530,8275537589216073184804686313168962),(1531,563003834994483255),(1532,1139540462862303411),(1533,16711909524),(1534,508967237811183693),(1535,69827176046639),(1537,1008926177124515936),(1540,454892702778335252),(1542,68725651243067),(1543,131948576776265),(1544,572024230469533775),(1547,1116994974048518160),(1548,17114259634),(1552,572025879736934462),(1553,1499314),(1554,34088551653395),(1556,4501460462632102674469),(1557,12818825270),(1560,2089213),(1562,14898749463),(1563,37480611536681379444654146),(1566,463904850171043881),(1569,463924642386993193),(1570,454892702644117512),(1572,136354408792184),(1573,572019281996062790),(1574,4169419068205819101221),(1577,69822679752751),(1578,572024229395554336),(1580,140204712902846),(1582,140203907317936),(1587,7181475876),(1589,13154099221),(1591,4169401049957139742745),(1593,572019282331623504),(1594,855787295776981137),(1596,16912310332),(1597,572025879736918076),(1599,125359091056788),(1600,140753663131793),(1601,14757944752004626006034),(1603,103365905580194),(1606,4501496501875354517541),(1608,8389484636),(1610,486444291670548557),(1613,1134991228871409788),(1614,68726725247067),(1619,77380661434356521609445582),(1620,1044962114592628775),(1623,1135007721545826428),(1627,69827377356839),(1628,65894058047291064350457910),(1631,792713258406576263),(1632,1144046262788169902),(1633,436889300592959505),(1637,436893149622231072),(1638,59380540940356),(1639,436892599463739424),(1640,563005485335814217),(1641,130307430326404),(1643,4899495977),(1645,136904634515662),(1647,463924642991120452),(1648,463924093235306564),(1650,6494015111894663348244),(1651,96114288681857373186736174),(1653,508967237542346769),(1654,9335043388884110295188),(1658,631416522428858306711823810598),(1659,131407076188294),(1661,436900845800595473),(1662,123709957914774),(1663,140204444491992),(1665,563012083211083824),(1666,9445872513900143747292),(1668,148374577907780417635271600271236178001926),(1670,2089209),(1671,17114800344),(1673,14899667097),(1675,16980582616),(1676,972878135094747271),(1678,508960090381033489),(1679,126456119369862),(1680,126458333937798),(1681,563000534983155748),(1683,66497856874327119026503734),(1684,9335178527112722612397),(1686,572025879736918108),(1687,1085497268072390820),(1688,144296838723706290810587421937615168020501),(1690,2072825),(1692,563012082741321796),(1694,144128933447737351),(1699,9335043388883439091857),(1702,572024230469156911),(1703,328780366661976081),(1706,67074706038837),(1707,62128917127235),(1708,17181942010),(1714,16980148372),(1716,441397847553171511),(1719,104465886920839),(1721,9445872502353861918882),(1722,17181941996),(1725,1843348),(1729,140752589668568),(1731,14899937415),(1732,122060287893639),(1733,16711925895),(1734,72846340682231216505757705),(1736,9335137996365948010660),(1737,2292164849161604518157858751168516),(1741,77380144848943670346965168),(1743,122106193731488467680346156),(1744,990904630581084305),(1745,69826572509251),(1746,1135039063399170237),(1750,1085480221950484616),(1751,139104396083420),(1752,981897982155882520),(1753,4649056922774018555943),(1755,563017029805056045),(1757,563000534513369133),(1759,277331515939669825596911108140),(1763,14899789977),(1767,4575269945379467411493),(1768,4575269946479180365861),(1769,436889300727111688),(1770,1044961022799544357),(1771,628946084029563747881694118054),(1776,837764099563708551),(1781,860244157368016937),(1783,8191178622027722571918),(1786,1040432131183337622),(1787,4169401049959085973511),(1788,328789163828887559),(1789,1130507972356915350),(1790,508967235126427693),(1798,9408965504507206820030),(1799,127005875339414),(1800,120958896709765),(1801,999912929481638033),(1802,7637807827212045525128),(1803,1139536614974398628),(1804,62127776047141),(1805,328791912003870725),(1807,125358352932996),(1809,3726683684792017559557),(1810,139104395984992),(1811,16980517026),(1812,32989308690452),(1815,125908712800453),(1816,77380587593332082769060007),(1818,2951807851951936446485),(1821,65894058146399393546289284),(1822,108099036849946628),(1823,571987392802971689),(1824,936828446482432135),(1826,1139543212379906212),(1827,76473450461723493535613024),(1828,9445872433076642422825),(1829,454896551404675113),(1830,887271255509114888),(1832,1116971880478351369),(1835,33853833920188962692194320),(1836,436889300727177233),(1841,17181941979),(1842,4685981958111276490793),(1843,9445579712296412626993),(1844,238713322386694149),(1845,65965089389670053909351535265074847765),(1846,1067435032081506345),(1849,1130534363857469606),(1850,15089733919008555704326),(1852,109408789782566),(1853,1044961022799651021),(1855,508967238280781841),(1856,328801257114370053),(1857,131949919002691),(1859,69825297080375),(1860,1080995317645107374),(1861,495452590638030895),(1863,8190714696831552659464),(1864,83014805782536),(1867,572019281593229374),(1868,3726571094802340061209),(1869,20771479616315401206964439781539463174),(1870,17593863946245),(1872,1010196854899879905402200621122),(1873,3800484196624749502471),(1879,122604070346862),(1884,17114833059),(1885,15101264068),(1887,129757943210147),(1888,2150170653798176453410861072367660),(1890,495452588758982663),(1891,1842040421409570860),(1892,1253526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ac4368baf19d5 0x4dc09c875a8453 0xebc42f8d9e879b 0x11e602d8b4a8857) (w 0xcfa130c2610141 0x7bc05044c58daa 0x131e56c89f283df 0x13ba266c6d3067d)) (q (w 0x183c05044d19c5e 0x2ea431989728a23 0x282295c2e314ea 0x7a40c44095812a) (w 0x7a628781ed0292 0x9520eac36903a9 0x373c22783350d9a 0x13bc0b984088a1f))) (q (q (w 0xe0c2da855b027e 0x15460ec895f10fe 0x15562c0857b1805 0xf8a17fc2ff0555) (w 0xdea1e1c7470786 0x1224329437b8a1a 0x15de0998d4c8aeb 0x31ca2cdc4b911b1)) (q (w 0xb471e45a98c72 0x246466645f384a6 0xfd419c460f8c7e 0x263c69c899a8c9f) (w 0x24e2329c9b71362 0x102c0c646db99ae 0x15a42b784548e13 0x1c7e26c803288ab)))) (q (q (q (w 0x10c23a8c50514ad 0x167c01084a30112 0x1c3c29a87570892 0x11542828ebf0c62) (w 0x1ba442783f307f2 0x112642e84030936 0x215a22ac5050ccd 0xfdc24d8d910892)) (q (w 0x2f7c22a444984de 0x11241f981cb0936 0x1d42224c3f31126 0x2841fc876d0946) (w 0xfcc22488930c1a 0x1ada224c84f0936 0x126a224c4491c3e 0x110c3464455860a))) (q (q (w 0x126c22a84091c3e 0x219c666863104fe 0x1d3442583f907e6 0x2841f988e70936) (w 0x212c1fc88670e3e 0x239c224886b1d72 0x2354050427f87e6 0x10741c1839b0c0e)) (q (w 0xfe43a6830910de 0x213c2048cc30042 0x212c1fc849b04fe 0xfcc473844910d6) (w 0x2846c6842c84ff 0x330c2058021155a 0xfe41fb849b0bf2 0x21ac1f981cb04de))))) (q (q (q (q (w 0xa645be441d8892 0x13e42e3827d1d32 0xcc66181d911aa 0x213c20e86070142) (w 0xfe442381270936 0x1124435827f1096 0x339409a8d2084ff 0x140a22ac10d09ca)) (q (w 0x11540cd81ab034a 0x11d423883f301d2 0x126c18384430842 0x6ae43d853081d3) (w 0x842048e1f01d1 0x21ac1fc884f1986 0x219c38f80a10892 0x112443583f904fe))) (q (q (w 0x3a61f988931096 0x213c24d85ff0839 0x164c3b5427f81d2 0xd0c08781110846) (w 0x14dc1c184411022 0x33c5ca89ff0a72 0x99220ec10d0dd2 0x5b2132c49b0706)) (q (w 0x1dac211858f0872 0x14dc2208811032e 0x1b1438a8cdf0a72 0x43c08882650e22) (w 0x10744758cc30042 0x224c13f88670c62 0x734224886b109e 0x211c1f483f904de)))) (q (q (q (w 0x4340e6834107e6 0xd020cbc26f07e6 0x7361f981cd04de 0x14dc3758db70151) (w 0x4443b588550882 0x103c25681cd021e 0x284556876d081a 0x219c0cb8ebf0c1a)) (q (w 0x126c086889304fe 0xfe41f48847024e 0x16d4224886b109e 0x282054c3f301d2) (w 0x3afc22e860d0eda 0x21745ca863106f2 0x293c1c38265070a 0xfa442381270936))) (q (q (w 0x213c66180210b6a 0x21ac1fc80e907e6 0x163c58541978892 0x163c21842658eda) (w 0xc1c12d807502de 0x65c13280a10c1a 0x840e5826f0936 0x3a41f9884f1986)) (q (w 0x65e224886b07f2 0x224c0cb81310399 0x36ba054c3f30152 0x239c0cbc6490ab6) (w 0x3a41f9849b0152 0x215c520849a8153 0x35d473684ee81d3 0x73c425855b0b5e)))))) (q (q (q (q (q (w 0x28424d874d0152 0x389c074c85701d2 0x3a20e5c8570936 0x4940ed40e9803a) (w 0x73e1928380839b 0xa8a0edc70113f9 0x16046c4425b8e86 0x9be247852884cb)) (q (w 0x336a13fc5730aa9 0x189c37a42a383da 0x2060978080864b 0x12721a0c4430929) (w 0x14342354379899e 0xfce37b85668703 0x36fa20ec6230cf5 0x2a43ae44438c42))) (q (q (w 0x11563378e8a8893 0x29521f7c3ef0b4d 0x1884261446b8c46 0x123e1f5882688e3) (w 0x6421f5c3eb138d 0xad40bb419193f6 0x1256335894882ef 0x3a8a1c9c0090725)) (q (w 0x1844050449d8b5a 0xbde17b80a08987 0x28217cc2f90141 0xbac05041e783ce) (w 0xc0e18180a085d7 0x282182c3050141 0x180c05044e58c1a 0x14a630380a08a1b)))) (q (q (q (w 0x282183c3070141 0x26c05042ed85da 0x26604c80a08137 0x282049c0930141) (w 0x884050421d843a 0x89e11380a08443 0x282112c2250141 0x7c405041eb83d6)) (q (w 0x88e11180a083e3 0x28212cc2590141 0x97c050425784ae 0x8c611a82308143) (w 0x7e2119c2350465 0x8d40ff41f9846a 0x7ee11a81fa83ff 0x1872051c2350145))) (q (q (w 0x8d430d425f846a 0x8d611a86168a63 0x206a292c6230a49 0x1a5c22645558d2e) (w 0xede1db8942889b 0x32a2b3c5051d75 0x27fa2c9cab906d2 0x164c2d3c38708e6)) (q (w 0x21744df8b5b057e 0x211c19c85830abe 0xd1c1fa812707d2 0x29c42b38c030396) (w 0x2a468f8869011a 0x16d42258451088a 0x17fc433884f09ca 0x160c28142bf8936))))) (q (q (q (q (w 0x21a428489208acf 0x4d42b3885d1556 0xfa44238a9d128a 0x82c0e583f50152) (w 0xafc4328593861e 0x126c27285ff10ce 0x21742248b948b5f 0x18c4358864d08de)) (q (w 0x21a436081d10bb2 0xafc43285af06fa 0x13942ff884f10ce 0x72c24d80a907ee) (w 0xfdc6ea86c0857f 0x7e43ae446f8152 0x175c31882a50e1e 0x160c42e85a30dd2))) (q (q (w 0x21a423788650672 0x11441fa80a907ee 0x11be0e582bf0896 0x347c432859306f9) (w 0x11be05485dd08de 0xb3c1188eaf0671 0x17e42fa885d0cc2 0x72c24d83f71626)) (q (w 0x213a167c2bf07ea 0xb3e167886708de 0x2172237c1ef0bad 0x348c5ca83830786) (w 0x174c0e881eb0c62 0x2a423781cb0bae 0x164e24d830507ee 0x2194186815b06bd)))) (q (q (q (w 0x13bc0868a05066a 0xa944f085930a6a 0x2a423785d703a2 0x114422583f70b46) (w 0x7e215fc2cf057e 0x7e62e985d7054a 0x1802050c3050141 0x2e341d842cf8cde)) (q (w 0x1f0436787eb09ba 0x16541c2832b0376 0x20344df8537148e 0x1ba416787a716d6) (w 0x11be27285d68657 0x291c1828383190d 0x1d1c0e5849b10ba 0xdf46d8803303ce))) (q (q (w 0x2a424d875d057e 0x7242258451088a 0x3dc26b437d90d6 0x348c6358336888b) (w 0x5260a48ec888a3 0x2c3a2c9cb6b0b85 0x1c5438885350d92 0x11440e885d90c62)) (q (w 0x1e1c1fa85f488a3 0x21741fb849b0cfa 0xba626182e887eb 0x18622d7c6730935) (w 0x3a64622827d00b2 0x174e04681d91622 0x17fc1208b1d10cd 0x7e41c38385065e))))))) (q (q (q (q (q (q (w 0x43c2e9884b08a2 0xfa40468b0b15ea 0xfdc054849b108e 0x52443481cb1cd2) (w 0x8941b14601909e 0x28bc4328867077a 0x1104408876b170e 0x524434884707d2)) (q (w 0x332c2174603826a 0xcbc0d58603094a 0x5bc0b688dd021e 0x21a40e5884f0c02) (w 0xb4a303c1df0292 0x108c0d58811094a 0xfa4086810f065e 0x52443480a9108e))) (q (q (w 0x3172169c84f0396 0x158c388885d0706 0x16642cb85bd050a 0x180418284a5199e) (w 0xa160e5884f0936 0x4dc43288e30c9d 0x2172306c14910d2 0x108c5d9861198ba)) (q (w 0x211c1f4855f0c1a 0x126c182814910d2 0x1a4c29483f48c1b 0x180c666813710ce) (w 0x165c29b870d0852 0xfa41c1860d0b2a 0x21a40e581690936 0xc4c30144298292)))) (q (q (q (w 0xa1421483330356 0x213c30082d302d2 0x77c0a488690396 0x1c342e042858c0e) (w 0xb4e19a83370d9a 0x2a42cc8535161a 0x72c4278a01050a 0x108c301816c8c0f)) (q (w 0x2044301c111021e 0x211c1f4853705a6 0x21a450082850c02 0x181c25281cb0292) (w 0x158430842d3909e 0x180c434460d8936 0x211c1f488110292 0x5bc50e84288c07))) (q (q (w 0x348c1c1860d0c06 0x181c25282d30b2a 0x21a40e58a01050a 0x126c30083050292) (w 0x72415f4285909e 0x1804142884b08de 0xa161fb80a90936 0x1ac4640838308a1)) (q (w 0xafc0e485d70bb2 0xfdc054849b1096 0xa140dc80210396 0x5420e4c14910d2) (w 0x395a0a8c47b02c2 0x91612282410596 0x9f4122808d109d 0x72c093884703b2))))) (q (q (q (q (w 0x52443482850372 0xc3461142bf8392 0xb2e502833510ca 0xb4e1ee821d167d) (w 0x56c1de8257147e 0x33c1954429868e 0x1ba4141860f0b5a 0x36cc02883850f92)) (q (w 0x275c54e8a45056e 0x1d40b2842910ca 0x84184884707d2 0x77c0e8849b0372) (w 0xafc0e582cb03ba 0x7240a48869050a 0x21742158bc48657 0xe143e28c5d11fe))) (q (q (w 0x29145c387670706 0x211c1f48139026e 0x126c0dc80210612 0xa1416581dd03be) (w 0x72c0e4832b02d6 0xd8a165c14910d2 0xb4e1de8a3f05a6 0x5ac09a82cb10ca)) (q (w 0x6e401083090656 0x21a415f849b050a 0x56c16942cb8292 0x162c5ad42d3868e) (w 0x17dc523832b8cc2 0x126c0e5852907ea 0x146c40a43f587ee 0x1bb45fb800f0e26)))) (q (q (q (w 0x219c2d68a3b0426 0xfa453c81dd07ea 0x80c0878111108e 0xc241698865153a) (w 0x58424d81b90042 0x72415f82850596 0x7260a488690396 0x14a42788e3b0bf1)) (q (w 0x27740b98a3b10ce 0x7241c18387070a 0xb4c4328a9d0406 0x434088810f02c2) (w 0x8418482bf0596 0x211c1f482850372 0x21a40e583f70936 0x236c43541c98292))) (q (q (w 0xf5c06541c98392 0xafe26186e4850b 0x255c0548131049d 0xe6464040a98392) (w 0xd12127c1c90936 0x841cc824f06fa 0x236c43581b90262 0xb2e0a488690392)) (q (w 0x291c1c181310689 0x126c1be874710ba 0x72c46d81c90892 0x93c25d8020868b) (w 0xb2c2cc8345109e 0x72446d886b0892 0x111c25c897e8043 0x2a12165c8c1049f)))))) (q (q (q (q (q (w 0xfe4205843d0616 0x93c09a876d1532 0x93e04689af02d6 0xcd2185c45f186d) (w 0xd16088816b004e 0xe601c83610041 0x95a1b0c64d1a5d 0xc0c570437d844a)) (q (w 0x154c01e43e98706 0xc840c189a7195e 0xf7417b82eb0512 0xfa448d897f077a) (w 0xf61c188e702be 0x158c2c481b11415 0x281a1f4c6e90a72 0xb8c62243f58e9a))) (q (q (w 0x100c2ed43f78116 0x394459644298c96 0x8ca224c96d1116 0x1af423442338182) (w 0x130e44d802108d3 0x23ca278c44d131d 0xe1400081111216 0x180e01681e28c03)) (q (w 0xe14188827d0666 0x82303c7ad0f82 0x153c6d84117822e 0x2540c445438a86) (w 0x88e1118d6e8c1b 0x183e28089f5119d 0xc4c1ab805913f1 0x7646048a1d02d6)))) (q (q (q (w 0x2a62308cb11011a 0x17044fc869f00ba 0x2c4404686cd06ae 0xb843088111021e) (w 0x26fa1abc1d909f2 0x30443bb83ab0a76 0x1ba431982fd07c6 0xe0c2a8897f0eb2)) (q (w 0x184408683571496 0x3a6427c82d705c2 0x1b644bb893d011a 0x25840ec897b0e46) (w 0x14c02d816a86af 0x3fe09780fe8aa3 0x1cf230bcd0d12f9 0x310c33086cd14a2))) (q (q (w 0x2bc230cc20b169a 0x186e28685b103e2 0x13b230ec6e31b15 0x8d457c4621880e) (w 0x2892313c1ed0dc2 0x622325c27f0806 0x22e40db41899a32 0x1402327c4fd0c9b)) (q (w 0x2a2030c06100ca 0x6dc0c081831bc2 0xaec53646678366 0x281215dc2db1a06) (w 0x1e0a33dc031005e 0x92c410867d8f82 0xe14714468d8c66 0x9f449d84408d27))))) (q (q (q (q (w 0x100234fc8e90c72 0x143405d46b18ff6 0x24c65f40bb844a 0x2d6c30f8ec08d6f) (w 0x16b458b872f13c6 0x7742e046e18dd2 0x12346cd45c18c82 0x1b8e46685cc891b)) (q (w 0x3a600a801901d1 0x1732372c3bf0445 0x22f469040e981d2 0x142464d84fe8deb) (w 0x19241438cd28e03 0xe846ba855b1aca 0x8845094711821a 0xe6c38d47158a52))) (q (q (w 0x1c7e0e882588e37 0x15342bc83a513b1 0x22da1d2c1fd07e6 0x237c59e45798416) (w 0x24bc39d84970ae2 0x7223a3c5710a0a 0x40c00b801f0036 0x82081c38106f6)) (q (w 0x5e00f801b002e 0x1414385856d16c2 0x7e06382328037 0x1752119c1eb06c1) (w 0x7220f5c65703d6 0x98204ac0950136 0x127a14fc29f054a 0x18aa152c58307a2)))) (q (q (q (w 0x33dc27d4361851e 0x5a1bdc73b1b0e 0x9721c0c53d0afa 0x32400b425d8a36) (w 0x15b61018258893f 0xf2a2bec2131391 0xf141ee82f705d6 0x2a4c330873c8797)) (q (w 0xb5c17b82eb17da 0x94502462b87ba 0x1c2e33d8bd7004e 0x14dc29c870d0cc9) (w 0x40451881688ccb 0x16ac592470d868e 0xf2e1cc83ca8e77 0x2814349838708a5))) (q (q (w 0x11b42694751948a 0x2bc07684930556 0xaae265801681db 0x40438584b91b25) (w 0x56457744cb868e 0x134e20f82270126 0x92c35082b505c9 0x17f4200863314ee)) (q (w 0x20343fd88070faa 0xb52125c4b91022 0x8841e980c705da 0x2f841e442b58d16) (w 0xd62176c277079e 0xd8c1af873d1d12 0x8361068df88793 0x37da176c2ed0791)))))))) (q (q (q (q (q (q (q (w 0x1b4c17643c9881e 0x37ec00f806885db 0x56c152853d036e 0xf243858392803f) (w 0xf4400f40699672 0xa961b088d0803f 0x56c36985a113e1 0x1bfc14443939832)) (q (w 0xb461d182d0879f 0xe8e4cc87e512dd 0xb8c5d48a751459 0x1a9c12f8ca887a3) (w 0x12f453a8ae71532 0x2b5a1e9c6d905c6 0x12f61cd81f50cae 0x33d445d828d0829))) (q (q (w 0x234105814b0d82 0x168629c8bd8882b 0xf340b187ab03c9 0x2a9c3bb427384e6) (w 0x19f2345c2bb0c66 0x1bfe1aa8353062a 0xd4a3b1c1251131 0xbfa18bc31701e2)) (q (w 0xc3c4a24783815e 0x1c4c14c870e8f0f 0x1fc609288a28fcb 0x2723feca730f89) (w 0x2761bd84ff026a 0x102c2138aa30a05 0x24c04c849a884f 0x209e2a480169037)))) (q (q (q (w 0x2640cd81810391 0x36b42ac80b10126 0x2c435b4849860e 0x212e11d80170042) (w 0x3a3c13484271d01 0x82134c16d02de 0x5600e80150032 0x108200cc741194d)) (q (w 0x762848dc70c1a 0x1c0404dc09b0245 0x109e61888af0a12 0x2c3452286930cc9) (w 0x2b2434183f91642 0x199629a84b90012 0x5c645c81710841 0x101c0868a6f13d9))) (q (q (w 0xa94451875114f2 0x724380c2110d1a 0x5640a98a9d13ae 0xf140b88567026a) (w 0x229c187870b0972 0x227c45588a1114a 0x109c391801d1132 0x50c04a8178803b)) (q (w 0x142430684ff0252 0x126a094c0151132 0x13fc0a180950246 0x18aa04ac5090c1a) (w 0x1a0c33287130706 0x48e00a83c50816 0x2a744eb87010935 0x48c2b3813502a6))))) (q (q (q (q (w 0x229c38584b900da 0x227c45588a1114a 0x74094830f012a 0x226200ec723084e) (w 0x14143a48103013a 0x108419c401d803a 0x13b204ac01d0dca 0xd7c27b8a4d025e)) (q (w 0x2b2439e83f90da6 0x124a081c40b092e 0x40c19c4123815a 0x227c1df88a1012a) (w 0x25600e8d131156 0xefc04a87490e8d 0xf14150401d803a 0x25600a82f705d6))) (q (q (w 0x7600e80150795 0x2862081ca7d122d 0x1be210806f1172 0xb6440d8cb913a5) (w 0x21dc0a981590e72 0x2a1409a892708ae 0x1c7c53c4129802a 0x17c40d186130706)) (q (w 0x126c415812f016a 0x80c0a981590e72 0x1b645428129153a 0x2540378503026a) (w 0x1a344b1406f803a 0x126c15b812f0be2 0x4d40ac89d7153a 0xf1433f81710a06)))) (q (q (q (w 0x259c492896f150a 0x1be00c872300de 0x2d404c89d31c21 0x56422b849b1112) (w 0x5c44158503026a 0x2a141e287390cfe 0x74037897b12d6 0x41c193406f802a)) (q (w 0xee424b86d70a06 0x1d0462c8a5d0b66 0x25600a86f703fa 0x41e181881b0245) (w 0x72c09a8457111a 0x1b41e2867f0a7a 0x1bc04a801d12fe 0x115c08388768247))) (q (q (w 0x19fc29e849b026a 0x1c8c4938c2b00da 0x92c109876a8287 0x27b429c85370882) (w 0xa943a88a79021e 0x275c54e84c10d1a 0x12e4187872308ae 0x4d429e41798e16)) (q (w 0x40400e873702f2 0x1f120bcc3c508fa 0x14d43b08a371b76 0x72e3a885f1021e) (w 0xadc109868d12e6 0x8c09789d7153a 0x19fc29e849b026a 0x1b40bc897712ea)))))) (q (q (q (q (q (w 0x48c0a1830f078a 0x1bc080801d0e46 0x115c08388888247 0x1b429e849b026a) (w 0x48c4bd867f078a 0x258a083c06f003a 0xadc109868d0396 0x8c09789d7153a)) (q (w 0x1b429e849b026a 0x25bc187867f078a 0x25ac4b28967124a 0x1c8c0378095020e) (w 0x30aa00ec101003a 0x14143a4837b013a 0xd7a00ec723003a 0xefc0ad801505da))) (q (q (w 0x7600a83cb003a 0x132a037c1b91a9d 0x2766128a5b04a6 0x26e284809b0299) (w 0x21dc15a8b3f05b1 0x102c20f842f0112 0x50c0948a850a06 0x24c449288990972)) (q (w 0x26e00a809b003a 0x1f3c52980d5085d 0x10743e08489154e 0x29dc41086a111fe) (w 0x231206ac4b90c66 0x275c54e83ab0406 0x1a2420c8503026a 0x19fc0f08020820f)))) (q (q (q (w 0x20aa094cb230247 0x2c8c54287390246 0x7404d8123820e 0x4bc05a81a28137) (w 0x234c4158021167e 0x2a1459187390cfe 0x50e00a801d020e 0x50c37e81291055)) (q (w 0x26c4938107150a 0x1d246c1409b803a 0x1cfc39c8080820f 0x7428285cf002a) (w 0x108c21640818136 0x4a603a82568137 0xe4a0a1c8370b31 0x206040801d077e))) (q (q (w 0x1314113841f11c9 0x2a1450681e7067e 0x542fd83990262 0x13343448aa8829b) (w 0x741cc8131029a 0x7600a85cd0102 0x17c2040cb871539 0x11c4410414d825e)) (q (w 0x30d430c417984ce 0x249c4ba86f71672 0x25400c41cb92fe 0x2ce461a8a968033) (w 0x24d44cc89af12de 0x276c0e58019115e 0x28dc3e44019803a 0x230408785350ece))))) (q (q (q (q (w 0x140c09a877f02d6 0x102c33a85c9157e 0x2a5c1e484b9011a 0x24c449288991256) (w 0x242a04ac7370202 0x12e418b8a21054a 0x1a41058c3d0792 0x1cdc45588a5113e)) (q (w 0x193428141cb8f0e 0x2ce461e81350756 0x14d451b41fd803a 0x275c0b5867d1182) (w 0x17245108503026a 0x2a5c25c808d0816 0x1e1c39181fd12ca 0x1d3c51b41fd803a))) (q (q (w 0x2e1c45d8b8d10a2 0x2ce40468243026e 0x7f44ca896b0416 0xc3c3c381cb155e) (w 0x4043918737012a 0x14f40b84095803a 0x30f409a83ab0a06 0x25449389751672)) (q (w 0x664ed801d0032 0x2cfc448819509dd 0x21dc09780ad121a 0x19fc1fc81b90936) (w 0x30ac3b685c91646 0x24c449288990972 0x6400e89db0e46 0x25600c8123002a)))) (q (q (q (w 0x6404a8123124d 0x18c45a786ce8033 0x20840e881d7088a 0x9f434986ed0622) (w 0xefc1c9801e812b 0x173200cc01d0032 0x38c19c401f802a 0x6600f801881c7)) (q (w 0xd2091c23d04d1 0x2f940e5c343137a 0x2a140c181a503ee 0x54c165889d024e) (w 0xe64127813102b2 0x1724205888d0a06 0x26bc25c8a950aaa 0xfcc1e2808d0db2))) (q (q (w 0x7439181cd0066 0xfcc4b780e9002a 0x7439181cd0066 0xe02074c0150032) (w 0x5cc37f83c5026a 0x229c39183990262 0x19d409283d110da 0x7425c8abf0416)) (q (w 0xfe466780b2839b 0x166428c8535087a 0x12e445385a114a6 0x18cc31c840083fb) (w 0x11f40118abd0bfa 0x49c3fc8803106a 0x2c8c3d187a1002e 0x5cc0dd84af0e72))))))) (q (q (q (q (q (q (w 0x12e439183990262 0x7f445283d110da 0x49400e8763039a 0x49407488ab0202) (w 0x28240e541cd8032 0x2a1409380c903ee 0xe64098815902a6 0xfe4281843d1856)) (q (w 0x15545eb840b10ee 0x1c8c36c8931152e 0x5400e808d0066 0x2344606867c83fb) (w 0xbc29a83db0982 0x4d4098816b09de 0x19d420583f90a06 0x1c8c25c8a9717ae))) (q (q (w 0x48a017c01d011a 0x72a091c01d011a 0x69401081cb83ee 0xe044158be502b2) (w 0x12bc39c81730306 0xe64098889d078a 0xbc09181b91112 0x734019873703fa)) (q (w 0x6400e810101d2 0x11f4717402f802a 0x14d429b843d13d2 0x48e39185990b2e) (w 0x5640d28035024d 0x5cc0c1838117ca 0x48c25184c7113a 0xe6409884af0e72)))) (q (q (q (w 0x48e00a83c50b42 0x5c2d88533079d 0x14f445c80c71c5e 0x73600a8503036e) (w 0xcc4b589670245 0x48e00e8125113e 0x5645f281cb024d 0x7340c181a51056)) (q (w 0x1ce444e83c502e6 0x21f41cc8131095e 0x227c01981230372 0x74092802f12d6) (w 0x5408080e90032 0x6453880150b9a 0x24f41668268805f 0x276c450808d124e))) (q (q (w 0xbc00c8961003a 0x1c20b8a9881d3 0xd420a81150946 0xb6409385350046) (w 0x2f943c2880302d6 0x1e8409a815908fa 0x20ac0c181a50f46 0x1ce444e81bd0702)) (q (w 0x3a40b983c5095e 0x2344bb83990262 0x14ac43f89db1142 0x7449386e312f6) (w 0x64618896112fe 0x645388015005e 0x6428281068033 0x286c0e440198b06))))) (q (q (q (q (w 0xef4111401d949a 0x28146e78a44805f 0x36b424f80ea81d3 0x3ac264801681d7) (w 0x1a9a08ac3071b5a 0x23fc39941239742 0x1cac0914127875e 0xc0c16941238756)) (q (w 0x6fc2dd85fc8307 0x1efc36783351012 0x86407d80f10f7a 0x1bc41d986630996) (w 0x2720d2ca49061e 0xecc1d681c98cc6 0x72639581c88397 0x7243538c53112d))) (q (q (w 0x5471341c98396 0x7f610e8394839b 0x29fc4158581128d 0x84e00a86550cae) (w 0x1aaa113c1d5089d 0x16046f7423d975a 0x56c26480c909c6 0x10345ab424b802a)) (q (w 0x2fb2127c0cf0cda 0xcd212bc66b05b6 0x121a134c3331ba2 0x75c23887ff0802) (w 0x1d3c13e8a4b10a6 0x99c1888821070a 0xa8629b85390dd2 0xad6186820315a5)))) (q (q (q (w 0x4f2165c945047e 0x39ec00b42ed8872 0x1b0c35d86d10d0e 0x25b4582888a860f) (w 0x105c0968804864f 0x46c50a80a886f7 0x7860f089228703 0x2e1a1c9c50d0ba9)) (q (w 0xc841af43b99c36 0xd7e00a83c70512 0xefe2ce83411245 0x9c21e3cb911155) (w 0x11ec49b42718b02 0x9c426a43cb931e 0x8dc15543cf80ce 0x96c2b881748557))) (q (q (w 0x10c07641758e86 0x1adc0c0881b0042 0xea413b8d47033e 0x10e00a80af05f2) (w 0x542bd80e3128d 0x142c0f6817481c7 0x167c13582aa81db 0x142c3a1857101da)) (q (w 0x5d63a982be81db 0x67e6828649060d 0x5432889e10de5 0xc3c545833484b7) (w 0x160400b426b8416 0x13543a582df1cc6 0x9de00a853500ce 0x16040db84f70941)))))) (q (q (q (q (q (w 0x5c16382c9014a 0xf0432a83e3143e 0xe847318d730e42 0x2e4449a40a5802a) (w 0xafe35c83648557 0x141c29a8bfb144e 0x26240438930858f 0x18744c642c9932a)) (q (w 0xaae155830f1812 0xaac4c1847b1255 0x7b416382710592 0x43426a80670abe) (w 0x5429a8bfb144e 0x22941e388ae8557 0x19cc13b81ed0556 0x5429a80670abe))) (q (q (w 0xb1e1ad88888557 0xb265648b9112dd 0x259444181b914a5 0x131c0f682c70592) (w 0xb262cd88a2858f 0x229445788ab113e 0x25ca163c1ed058e 0xb1c4ba897b1896)) (q (w 0x56472085010816 0x144470f840908ea 0xfe451380610556 0x141c5fd80450abe) (w 0x7b429a806709aa 0x18600a867304ee 0x541de815b07c1 0x60e0c1891a84ef)))) (q (q (q (w 0x291434983871415 0x162c1668e750557 0x158429c844108ee 0xe1c54042c78ac6) (w 0xb7616e86a685bf 0xbe638289e717b9 0x1a1459f82ff0785 0x11d41e586ad0d7e)) (q (w 0x2a4466984091c3e 0x1354317875303fe 0x238402285af057e 0x141c29a8bfb021a) (w 0x541e741ff802a 0x1d1411a8a9085ff 0x7fc17f83cb060f 0x238408685af057e))) (q (q (w 0x14d42838bfb008a 0x103c0c941ff83da 0x14443294193881a 0x141c68683f902ea) (w 0x7fc0bac1ed09aa 0x18603082f90a6a 0x7fe00a853507cd 0x574031827b0fc5)) (q (w 0xb645fc89090182 0x2c2c0dc888b0426 0xe844d68535077a 0x2a20aec01512da) (w 0xafe13884d100da 0x13bc2f88a7f1136 0x57629a815d021a 0x11a46fd846d0a5d))))) (q (q (q (q (w 0x6dc62480b10afe 0x222c60b82d90182 0x56c20d8b0b0372 0xe844d68535077a) (w 0x57600a815d12da 0x5740868e4d09dd 0x26b429a896d011a 0x1940318e7282bb)) (q (w 0x330413d8d29132e 0xf040d489e1187a 0x30416283dd0756 0x222c09f82d9160e) (w 0x1c8c29a8b0b0372 0x57449983a1135a 0xafa0d4c01512da 0x13bc2f88a7f15fa))) (q (q (w 0xe8429a81a9021a 0xafe0d68da08353 0x30240868bd109dd 0x24cc18781a91316) (w 0x22b44be853502ba 0x1840ff874d135a 0x6a61e083e282bb 0x541d08d7305d6)) (q (w 0x15842b1830a83ff 0xbe659785ad0b7e 0x134c591855f064d 0x25544d082f9132e) (w 0x222c60b86b685f3 0x68c51382f90372 0x262c37386310a6a 0xe84382865b135a)))) (q (q (q (w 0x7346ac86fb1aea 0x820ffc53503fe 0x30da17cca270be2 0x15842b1806d1062) (w 0xbfe4aa89a10abe 0x10c4f08e151095 0x2bf453f83031036 0xc9a021c0150742)) (q (w 0x222c17f830b8372 0x25f429a81590086 0x13ba17fca7f0e0a 0x289c0108287850e) (w 0xe8457e82ff064f 0x25f40ff874d0a6a 0x67e37c819e83ff 0x34a217fc0310801))) (q (q (w 0xc8410e8289072a 0x56c61183630da6 0x392190c015077a 0xd7c5fc829f006e) (w 0x89410e8613072a 0x308c0178363003a 0x7fa00ec3bd02b6 0xde03088ad02ba)) (q (w 0x26d200ec0150039 0x18429a803713ca 0x31247098922806f 0x39653f83bd02b6) (w 0x60457e89fb0365 0x186c17c8b0702bb 0x1dda0d9c0151646 0x6cc4c58633074e))))))))) (q (q (q (q (q (q (q (q (w 0x14dc29a82c7132e 0x14e42b189ad0dd2 0x157c4b689a112aa 0x7fc13b893283ff) (w 0x15ec51384d083ff 0x2b0c0d984d30b02 0x26b4552888b0a6a 0x26b425c896c8367)) (q (w 0x134c54382d8843b 0x222c0d9898b1586 0x7fc4d68535154a 0x54c0ae41b39366) (w 0xfdc4c5415d802a 0xe3c591888b05f2 0x25544d082c7132e 0x1c8c3ac81b3135a))) (q (q (w 0x157c0ae896d115a 0x1844be80371366 0x262a0ffc0150a6a 0x95c17c87770c66) (w 0x56c19c81b700d6 0x5740ff8933077a 0x14d42af856312da 0x14dc29c89551342)) (q (w 0x6cc4d689b30dd2 0x22b401b87230eb2 0x222a035c06112fa 0x22b455281b3871e) (w 0x1d644d6806b002a 0x1844be80370e46 0x2c8c30d802080d7 0x5a4087821e83ff)))) (q (q (q (w 0x25b410fce1b170e 0x162c5d982d31266 0x9de29c89551342 0x2f4c10fc21f1021) (w 0x2b404c89d2853f 0x66a163c0151c22 0x47c0c08afd0322 0x31242e84365802a)) (q (w 0x9ec1bc811513c2 0xd9401080c10126 0x6e444582c7160e 0x25544d0896d053e) (w 0xe7445f4093802a 0x24c169893286f3 0xc1413b830512fa 0x26cc29b85390a6a))) (q (q (w 0x38419c409392fa 0x25544d0821f1266 0x16242c5856312da 0x38629b85390abe) (w 0x9ac55783ad0c79 0x1ba423b87310f0e 0x15ec591421f861e 0x25c19c426b877e)) (q (w 0x133c0588468812f 0xc2c4454277802a 0x25c624830b84ee 0x265c10f8933077a) (w 0x25544d0804b04d6 0x13ba10fc14d160e 0x2a408f815d04e2 0x274210fc14d043e))))) (q (q (q (q (w 0x80c7088b3f13f6 0xa7c0dc8b111116 0x25544d08087132e 0x61c10f898b0d2e) (w 0x7820c3c015025e 0x13cc0db81850932 0x24cc1de815b0672 0x25a0c2c96d030e)) (q (w 0x265c0438933077a 0x61458380211646 0x38410f898b0d2e 0x21e29a85390a6e) (w 0x7ec02483fd0145 0x10140d18b3f073a 0x12600a812f016a 0x3124024830b0041))) (q (q (w 0x24c070821f010e 0x22b401b89b300d6 0x126030853512fa 0x1b5462484750651) (w 0x42c0ae819b0da6 0x54c44d81810316 0x18429a8049023e 0x1ae13e82448093)) (q (w 0xb1c4f484850891 0x21e4d689551342 0xb1c043835b1115 0x22b44b689ad0972) (w 0x26cc02485370a72 0x14d4030897d006e 0x2c1c5218020810f 0x24e2c183c50cfe)))) (q (q (q (w 0x100417f81110669 0x26d40438092816b 0x26d42e680610092 0x21e00a80610092) (w 0x257c1c182d91115 0x5344c581d9179a 0x26b4008c0930022 0x21c2e685351366)) (q (w 0xdc02489b5115a 0x2aca01bc01500c2 0x289a024c5690ade 0x18628284eb1b0e) (w 0x1094043c5050089 0x15cc00a85350a0a 0x56c17b887081c3 0xda085c2d3077a))) (q (q (w 0x1d5c00d403781c2 0x19e00a80668037 0x1c4022860d022d 0xdc29a815f1776) (w 0x1fb46f5817081c3 0x24cc4cb826504e2 0x100c0af8bbb0312 0x24cc1878c091316)) (q (w 0x46c1c080a90312 0x1c402284e9021a 0xdc0af85351776 0xde01b8b8b01c2) (w 0xebc15c8a491469 0x1c6546896c808b 0x1c200ec3210039 0x347444540e1806e)))))) (q (q (q (q (q (w 0x2bf419381590086 0x156c1d089ad006e 0x264249411792fa 0x3240db8b07015a) (w 0x54c28140ad8606 0xbdc175835e8237 0x22b208fc2d302b6 0x3844d64117822e)) (q (w 0x158c5cf8c2082e3 0x31cc5c8863b0ac2 0x25544d0821d0b52 0x820c0c997135a) (w 0xb1c0c2cb0706ca 0x2c1c04c827a830f 0x324056850313c2 0x15645428c490832))) (q (q (w 0x5444584d3030e 0x26b401b896d11ae 0x45c4d98181115a 0x2b4542409992fa) (w 0x160c1e28093058e 0x25f40b881b91116 0x26604c89b5115a 0x26408bc11f1265)) (q (w 0xd8c0fe83de8133 0x5c600a815b077a 0x60600a8e270131 0x5a0c4c3b902d1) (w 0x5ba0c5c5590a96 0x3040c3419b9ca2 0x2b400b85d10a96 0x9dc0c340ad9892)))) (q (q (q (w 0x25540c441e18ab2 0x152c0c341fb92da 0x10d435b8187802e 0x78405689e1015e) (w 0xc140fd81b91116 0x11dc1c387c5002a 0x26d45228385132e 0x22b44be80990b9a)) (q (w 0x544d081811366 0x2b60f080ac8303 0x1e4c26981e1030d 0x264456819b030f) (w 0x61c445419b8302 0x22b44be819b0372 0x1f120c0c0990302 0x2eca0c3c385070e))) (q (q (w 0x1d842ca8599095a 0x2e1c0c3419b859a 0x268401b819a83f7 0x17344da81fd92aa) (w 0x248a10ec01512da 0x27844ee80af086a 0x222c0f080ad13f6 0x444087821d0372)) (q (w 0x25f44568181021a 0x45c00a8099060a 0x2c8c61e89968133 0xeac4f08379035a) (w 0x2fe2056c01507ba 0x2b4c26180af88da 0x24cc072857f0162 0x2c1c06082c5015a))))) (q (q (q (q (w 0x6e4445813f05b2 0xdc1d0855b00e2 0x5404c897d115a 0x32454286bc815b) (w 0x37e00a82c501be 0x1d6403881b90365 0x25f44d68037015a 0xf72038c015115a)) (q (w 0x3240da8a09032a 0xf142c18011150a 0x26cc07081b91116 0x25f445680711862) (w 0x4600a89ad0132 0x25c624855904ed 0x56c1de823b0152 0x24cc038c89b0496))) (q (q (w 0x1e0a054ca45012f 0xf7419a89e103a2 0x541848933061e 0xdc387863100e2) (w 0xe0c2e689b50dd2 0x6e444580150152 0x25b40e689b31616 0x22b44be80990022)) (q (w 0x8ec2a581848153 0x2b63c983bf04d6 0x25b4087811103f9 0x38600a85cd136a) (w 0x222a072c0370b31 0x24cc07284bb00e2 0x90a038c96d01c2 0x7640a740e196fa)))) (q (q (q (w 0x2ce44cb80ad1316 0x222c71389b31342 0x5844458097002a 0x43c08880710372) (w 0x26445680a912fa 0x17421740118022 0x186024806080e3 0xdc0308d2d1315)) (q (w 0x154c4d682511366 0x15c408340618022 0x442828061136a 0x25e45c833880c3) (w 0x278204cc0150511 0x5455040a9802a 0x39600a8b3e815b 0x112a083c01516f1))) (q (q (w 0x5463a4117802a 0x61600a838e8303 0x2e720cac01519d9 0x5435741b3802a) (w 0x78600a8d46836b 0x10920fec015128d 0x542a3421d802a 0x9ae00a8a08843f)) (q (w 0xeda0c8c0150321 0x5450b427b802a 0xa7e00a86668513 0x3fa15cc0150749) (w 0x5426140ff802a 0x5600a8468858b 0x46008801b00c1 0x27d4544854d1421))))))) (q (q (q (q (q (q (w 0x25e04b81b680c3 0x57e008815f1775 0x2562171c2e30c09 0x23a2008c01102be) (w 0x56c04b415f870a 0x81c0bb824285ff 0xc8628380108617 0x39a194c1ed121d)) (q (w 0x13d445c894d1036 0x13ec07f82a31596 0x39e181851103da 0x3fe440859b111d) (w 0x16045c88a8502e9 0x345c07f80e70abe 0x238442540ff8a22 0x39c2c0857b150a))) (q (q (w 0x345c48d81758606 0x183a07fc1b901fe 0x2a32151c3bd02b6 0x6240c340ff81fe) (w 0x26744a88a4508aa 0xbc0ad8d208313 0x7b40c4802f9262 0x26bc4d885111312)) (q (w 0x22220c4cd1701fe 0x3fc0c481b902ea 0x144407f832882eb 0x66c01740ff9a2e) (w 0x26744a88111021e 0x22242c080e6805f 0x26c4338802f0372 0xca40ba810d01fe)))) (q (q (q (w 0xdc2888d1703da 0x22ba017c0110642 0x229445588b10592 0x7b468b8511005e) (w 0x42017c3210022 0x1882017c02f1a1a 0x99408b40e7825e 0x15341388acb01ff)) (q (w 0x43431084ed17f6 0x234030813502d6 0x8d43a586dc825f 0x4be0f6812f02eb) (w 0x82c1a9813500c1 0x2a6c2804189861e 0x13b20cdc08d1d22 0x12e40cd810d0f32))) (q (q (w 0x2ce455781fa8337 0x7ee1878a4508ee 0x26540fd82a31261 0x7ee4ce895103da) (w 0x2a146c58acb022d 0x18842768bfb04e2 0x26c208bc1fb021a 0x189c4d781171a1e)) (q (w 0x18208bc12f0336 0x187437a406182b6 0xa8a097c1ed114a 0x22c4097889903da) (w 0x45c68b88af1156 0xc84008802f1a1e 0x45e69a8010805f 0x25bc13c851112c5))))) (q (q (q (q (w 0x24e41908971022e 0x440f6896512ce 0x44686802f12d6 0x4bc1908188825f) (w 0xbc00881ed12ca 0x62403089248313 0xc840ba802f0642 0x186008812f03da)) (q (w 0x289c0a98621109d 0x7b44b2861d1a42 0x258c4b8896f12d6 0x259c49c897104f2) (w 0x25bc4b581ed12ca 0x4401780611a1e 0x154c033402f8642 0x2cc4464898080c3))) (q (q (w 0x25ea033c2a90a22 0x3b2033c0671662 0x45c03386170aa6 0x4401b8321005e) (w 0x21ac513862080cf 0x3b63258d8b1596 0x12408bc54f002d 0x3b411b80610ade)) (q (w 0x186008802f0642 0x26044b98d2d13bd 0x8d436e875512f6 0xbc190803700c2) (w 0xde00881ed00ce 0xdc67f802f0c2e 0x440f480110642 0xde2308a0a805f)))) (q (q (q (w 0x15845b58bf10b51 0x44174802e80c3 0x19c283862680cf 0x2a4401780110c16) (w 0x46008802f0ea6 0x6ca017c66f0195 0x19e2bd80e30602 0x273a076c10906fd)) (q (w 0xe4a097c6e90196 0x17da0bac6310b62 0x6262d882250a1a 0x113a0cdc1b91a79) (w 0x2a414f41b386c2 0x30e061859483d3 0x158c3bb815f1489 0x11dc25c85a90ac2))) (q (q (w 0x15aa0afcb910dd2 0x2ecc0c98c730ff6 0x2e4425c85a90ac2 0x64c485415f82be) (w 0x2afc37485611642 0x36420fdc40f0972 0x223211acd050da2 0x45603a8089022a)) (q (w 0x820cfc19f1a09 0x156c05242378096 0x17540ab8146814b 0x14342d880ed0bae) (w 0x2961a380a51332 0x434052881d1319 0xa34077882c814b 0x2b2435481ff00a6)))))) (q (q (q (q (q (w 0xfe4318827117ae 0x14342d885d70baa 0x229445088a30972 0x29419941479156) (w 0x29653c81d1061e 0x26bc5eb81671519 0x13ac1fc85351446 0x25fa132c10d09da)) (q (w 0x43413284eb0ab6 0x12d42a684ea84cb 0x228c457850d0b62 0x4340528265114a) (w 0x294a052c30f0666 0x330c25c81c91182 0xfe44c889951336 0x672132c10d09de))) (q (q (w 0x175438b86d70212 0x156c132850d0b62 0x1d6408683470742 0x7fa084c0110db2) (w 0x175c13cc27115fa 0x14342d883a10ab6 0x1b643ac810912ea 0x2dd40e441098022)) (q (w 0x23042778a5307f2 0x25cc4c284b90ab6 0x4340848989131e 0x51c00886d90eb2) (w 0xc3c19983470202 0x27fa084ca7903a2 0x2e3c132414782ea 0x5d618783331336)))) (q (q (q (w 0x100c0e28da50341 0x3b42eb85d509c2 0x25d20d0c50d0b62 0x7441a381a102ea) (w 0xc3c199810d14f2 0xebc22941a18e0a 0x72c04e885f0393 0x9964c4898f12e6)) (q (w 0xccc53c802d0342 0x6863828c79061e 0x229445881471145 0x14342d884b4828f) (w 0x25d20bac175053f 0xa6c7178175053e 0xc3c199810d09da 0x29e40e881470342))) (q (q (w 0x51c1328109014a 0x424052870518f2 0x29e419981d1005a 0x4262da80a5861e) (w 0x108c3b0807106a5 0x2741d787c5170e 0x40418781cb0972 0x26bc4db8071868e)) (q (w 0xe8463f41478e6e 0x68608681758ab6 0xaba132c30f0666 0x14dc25485bd1026) (w 0x291c4ff86e90a72 0x29e41a38101061e 0xa6c06a89b08537 0x35639b8a7903ba))))) (q (q (q (q (w 0xb406a8265028d 0x7741878333021e 0x356052810914f2 0x25fa0a3c55b18fd) (w 0x25ec4c08c7b02ea 0x43408480a501aa 0xa0a06ac30f0666 0x135c18b80f3123e)) (q (w 0x2b2418c805307ca 0x156c27783f917ae 0x77463d88af0742 0x229c45088b1014a) (w 0xb408680d51156 0x14e1878a790666 0x27438581cb0391 0x6dc0638098814b))) (q (q (w 0x7fc4448153039e 0xfe413880a91986 0x14342d885d703d6 0x74439b80a5132a) (w 0x35618783350526 0x44425c836100e1 0x9e42774071821e 0x3ce08689950ab6)) (q (w 0x354079873700e1 0x29419a40d58706 0x3ce25c807106c2 0xc3c06a89a5135e) (w 0x18c415886a881ab 0x14342d885d5054a 0x26a401f84b9013a 0x1b1a084c9b11336)))) (q (q (q (w 0x19ec367848714fa 0x29408288630006 0x1f1413a87cb0ea2 0x1ba41f2885f0e6e) (w 0x2452052c30f066a 0x2e1c211835300ba 0x1cdc3e287fb0ec2 0x43c0bac3470202)) (q (w 0xe141f280a50222 0x42406a885f0dd2 0x261407940a5861e 0xc3c0528989131e) (w 0x54c2708364814b 0x2dd40ff821d10fe 0x7442eb83f904e2 0x14344bd830f066a))) (q (q (w 0x3564ba85b10c36 0x2bf4268822d05f1 0x14340f5855b032a 0xf8a079c9dd0b62) (w 0x156405b81098606 0x55c0ce81990152 0x1b64079875901da 0x16c430d850d0022)) (q (w 0x354076c10d016f 0xd1c052897512e6 0x86445940a58706 0x1d7c1c587b704da) (w 0x28e41e681370fbe 0x35614983470202 0x61c040c2830101 0x354374838507ca)))))))) (q (q (q (q (q (q (w 0x21d419a88290526 0x55e1a38101061e 0x66c1d581091111 0x61c3b08b8704a6) (w 0x1d644d786e907ca 0x44408780710342 0x16d41c186d902ae 0xd1c08080a50e6e)) (q (w 0xac45f640718022 0x12e404e82a511fe 0x1c639b80711362 0xd1c08080810f89) (w 0x27614387348103 0xb341a9838d0379 0x9d40408b870f4a 0x1ba41c283e5030e))) (q (q (w 0x4440a3897f10be 0x26044bb8157021a 0x2942da807112f6 0xe0c1a38101061e) (w 0x1aac33485fc80e3 0x1eac31883f91006 0x7440f185d50bae 0x16c428684b906c2)) (q (w 0x2812052c8a51146 0xd1c45180a501da 0x1c2c45888a50706 0x112052c8a11156) (w 0x2032022c30f11fe 0x1f2429c85371822 0x1ba41c28d2d0c66 0x3a5c12981a481db)))) (q (q (q (w 0x113c1b488871166 0xd84052804501da 0x229c45088b10972 0x40402980711156) (w 0xb340404053868e 0x198c5358b8c80e3 0xd1c08084b90396 0x43c53c802d1456)) (q (w 0x1e6a052c30f0666 0x15844eb817f170e 0x1bc474383ad06ee 0x29e401683470202) (w 0x4261878333021e 0x271417c81590085 0xe840d184ef15fa 0x26bc4c4855b028f))) (q (q (w 0x2e34145885f03ba 0x43408780a50212 0x40453c8333005a 0xc3c5158737068e) (w 0x12e40e581b2814b 0x28ac1a3810102be 0x1acc5b5415f861e 0x26fc5e285e50343)) (q (w 0xc0c1f183ab14b6 0x1c140dc87591112 0x1f143e48dcf0e1a 0x28ac1a381010db2) (w 0xcd439b80a50706 0x22220d2c011061e 0x4d42ad804300de 0x6941c28887135e))))) (q (q (q (q (w 0x69639b80a502be 0x6ce5c388dd1765 0x221c584816302c2 0x694088810f171a) (w 0x28ac39b83470202 0x26220b1c0a5061e 0x17ac2ad810d028e 0xa4c14c89af01d2)) (q (w 0x58c145826710be 0x2941878a2b02be 0x16d441640a58e6e 0x11d402082cd0812) (w 0x156c0d184ef1182 0x4341a381010742 0x51e1878333021e 0x14dc0c981390af9))) (q (q (w 0x208451b86391d36 0x4045c68147136e 0x43c38584b9068e 0x2fb20a3c30f0666) (w 0x51a0afc8ff1176 0x57c25c8a791c32 0x14640c98d4e828f 0x6e468e88dd085e)) (q (w 0x10c4478089154a 0x2e1c0c389b70ab6 0x51c1b08201026a 0x26c425c870b02be) (w 0xd1c080830f014a 0xa5c5d240438e6e 0xccc016810f171a 0xd1c080830f14f2)))) (q (q (q (w 0xc3c51580e8814b 0x2dd20a3c6630766 0x6f454f8633016a 0x1c340a386e9133e) (w 0x1f143fd83470202 0x198c1d987c90f4e 0x1f142e5830f1456 0xc3c51583470202)) (q (w 0x51e33183b31d8a 0x51c0b1c28f1bf9 0x198c51583b3014a 0x10c4bd898112ee) (w 0x1fd2021c053061e 0x22bc5b5855b0742 0x29e40f18c7b0c6a 0x18c445383470202))) (q (q (w 0x1860308b90828f 0x1a84385844f028d 0x29ac3e287af0f92 0x18445383b30972) (w 0x29ac1d987c90f96 0x22c425c866302be 0x10c45588a71142 0x10e1a3810100a6)) (q (w 0x5ac21785510279 0x355c19983130846 0x1c1a029c7910972 0x2f5c0dc814785ca) (w 0x14c087842311ba 0x1f345198e97101a 0x1f243e587650196 0x1aa2029cd570f8a)))))) (q (q (q (w 0x2d2c2de845705ca 0x20143e784b90bfa 0x355c153815f8ebe 0xccc0878331005a) (w 0x1b3c51484de834b 0x6de0f187ab0382 0x1b3c1728a291771 0xfec2de85bb0d52)) (q (w 0x2f5c217805b08ae 0x6dc6ab81a500fa 0xcc4199802d021e 0x12e402986f10622) (w 0x19a42b1872c834b 0x14c37881a50383 0xa9c5fe8440834b 0x43c198802d0ed6))) (q (q (w 0x16f45e3402d8666 0xcc4016807d17ae 0x15842b186c90dd2 0x19ac53181b10d56) (w 0x69625c8d57034a 0x11040b3845b1519 0xec420b8a33085e 0x1d7c3b587eb100a)) (w 0x1c98972 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(4,548888),(6,1000293939306824141793743487026),(7,1805979735667294212),(8,983093),(9,14765719604),(10,990906276962730119),(11,14631420108),(12,2089081),(13,1974497),(14,76473708756670724367097896),(15,2089201),(16,9798992004),(20,11953940563712092479558),(22,84566687735244909229040534595684481634409478206201862),(23,314470321581154544810528784428),(25,1026874044844417049),(26,936845489248256133),(27,2211045117290069521017846190424108),(28,824250002347991174),(30,76169078702532507285594137),(31,17047003262),(33,628946083770975989700342751272),(34,4685981945464275509295),(35,12281839688),(36,125909182701788),(41,11601929382713600838140517143900751381912548081689),(48,8276225888109709658741089422286914),(51,8892366591851104485521),(52,2292167330179876144259307011244050),(53,2535578531065519428978868928774152),(54,14899863687),(55,436889297707237393),(56,1182078342858208746878279548222382919611785220),(57,67404920101851525834408071),(64,144296672407940112621933042039261132537860),(67,15101296773),(72,62128782958640),(73,140204376621176),(74,574473393843541145018658127878),(75,1035949972838080662),(76,12483674284),(77,119988581136676068924792850),(78,8412706197844090060941),(79,138546787024920),(80,1085495064686297128),(81,83572548509737),(82,21103786607845172503332065964869402649),(84,1564844),(86,2097328),(87,9335043408127778586803),(89,2150187984958874054217995293065282),(90,97926681079911213450018841),(91,42207857216473472783604367845172355112),(92,21104009714349000574407028483975020552),(93,1040457421293019176),(95,1216014784571498502),(97,307041169856085833995996643360),(98,2576175538225075449395465035399212),(101,3910993502292410744876),(102,314474552821482660866946351148),(103,572024229798355023),(106,168797668332686452894987854638712916852740),(111,131953274830993),(112,2271892336428437271148201213296648),(113,1035948323100819601),(114,1548462),(115,15369699461),(116,37480611379036149355233300),(117,8892312542607792283784),(118,172884213875445637779831591975773524049964),(121,76473413568238096506585128),(122,876598),(124,454900949316952085),(127,118761148530820),(128,1491011),(129,990388907761443573464425619474),(130,218259904036963),(131,17181409425),(132,38386973711363192876605465),(133,15503646760),(138,623994625623802342582952075273),(139,123709890969806),(140,855780689780817940),(141,14899789971),(142,81922609283096),(143,1499176),(144,103365100068916),(145,6936547790996250427455),(146,1253428),(147,572008833413980207),(148,792724804888494089),(149,572019281995890735),(150,14499438108649850052614),(151,2576175538829649066669577385394220),(152,1220660),(153,572025328839942191),(159,16979730565),(160,125908847100037),(161,307041169856022777004009472032),(162,29139474259987),(163,555391335770963871959366769854627329671184),(164,153),(165,463901001410486280),(166,15369732229),(167,2535563660369472862852026797801476),(168,2535563674272599466825920662478873),(171,172881056735836755100263264548130472009748),(174,14899970195),(175,5675125302556266586322170310318913474186949600488199517421572),(177,62129789444141),(184,1153060605110124584),(185,112712559526033),(186,2676225552888813360780512205465795027443793924),(187,69825900978223),(188,2535578529251724983796537707946037),(189,29319402933486917676834824),(192,104466222629009),(193,76169078828667935293505569),(194,2097297),(195,14610384314609596538926),(196,1071983720276615208),(197,1810638),(198,463909248687333417),(200,103913916342413),(201,17614360255191490793514664174337335317),(202,1139531663682142356),(203,16980517093),(205,436862909226819591),(207,633901773564580930594052374703),(208,8214690364031748017890644839678018),(210,1416251145350882823785144073418668961111015449),(212,140750106263727),(213,563003285842657312),(216,572024230469304367),(217,1416241615949085505959673489770796178343002116),(218,139104395952302),(219,166074744742845372760656003015107789602820),(223,224307217989731),(224,572024230469443663),(225,216060880781411),(226,138554573168781),(227,1639378441399312433),(228,6378228130465274053674210067447992104145679626825652160741380),(230,2072817),(234,69826370838587),(237,14765744315),(240,1139531663681945745),(241,10773348923201055662084),(242,88255274414892394825711620),(243,95118829191208),(244,999893685343649912),(246,2040039),(247,125905154768936),(248,125905155432488),(249,4685981958108659130390),(250,125905692565556),(251,125905155432500),(252,70126147164355527891656745),(253,778601281187698111190283296354316781784084538513309376537),(254,122058073014417),(256,38085074302354262623354902),(262,463910897015136263),(263,262462028929455148593148272647),(265,9335133495515099357329),(266,262460819745340580137078677510),(267,10847144912193109426215),(268,10847144907794660253702),(269,4612194980714175078420),(270,14899937412),(271,139104396026033),(272,127005338427432),(273,104465886666792),(274,127005875298344),(275,38387970060748993486766124),(276,72541157635654984176836632),(280,819750800901324841),(281,1085494519158644776),(282,77380587593332633129156772),(283,9798975495),(285,13825613957),(286,5131994380165357688429141170045001),(287,4686035973815725793318),(290,2535578531065519451496867065626632),(291,1062975421308510260),(292,1459221260285812740),(293,132505044181137),(294,16980517069),(295,572013784035090505),(296,2072801),(297,34088551882759),(298,55531914371117),(299,4685981954811332255785),(300,1044931881714614312),(301,16980517084),(302,53882311630898),(303,1117024664621449257),(304,1044931881580167208),(308,37480611401553047779131412),(309,122057670140046),(311,1117015317967151224),(312,15369756869),(313,2028404385075001378344305879605269),(314,1806001728584532012),(315,1085488470233849991),(317,125906363531316),(318,68723436593188),(319,14966947936),(321,262474118076930293647676858374),(322,2576175536712442259689454986182676),(324,140750240563345),(328,138546787385398),(333,21104029996759813225593964215128203282),(334,247727118711201797),(336,21104030011613884623624963593869893673),(339,2028404386586195586886435954958342),(341,20771337592410081520240225495651041300),(346,12281339943),(348,1153061709319897317),(349,4612194980714175127593),(351,8228238761505242710161),(353,307042076661112988414421516332),(354,8117504241769741648004),(355,120956010930216),(357,6752080356853405818921),(358,328793011515498503),(359,572024229798363183),(360,1031422182813761588),(361,12282363944),(364,990895281846403185),(366,508967236401487889),(367,562979093499682836),(369,38387564200849227487977489),(373,11879702568),(374,10256853629623823687698),(375,67627347927078),(376,7268872952336602202253),(377,7969556451925133008937),(378,4686035995257410584622),(379,11879686184),(380,1080989819415445638),(381,9298172442926566744188),(382,4612235519709502054408),(383,126458736918711),(385,11879456808),(386,16174686248),(387,9408961005855918817321),(389,572013780679335944),(395,30239120072723),(397,12282388532),(398,12550823988),(399,2072628),(402,4575346525265165926444),(403,1080984869465636998),(405,8818115693111828783137),(406,15503843478),(412,14899790007),(413,120960775774260),(414,29140346839060),(415,103366039601204),(416,1085494519159013581),(417,846774597487591476),(418,238718269719232517),(427,39881383447772037872493786493538869273),(428,999907981209788583),(430,1040435979809603719),(432,62127776178221),(434,120956346589329),(435,55529901105197),(440,3320787768321882767364),(444,120957890150545),(445,252563344687434986529226924038),(446,8523220017553651859496),(459,191323345518685),(460,1548340),(461,16980090932),(465,76170812696472137985499161),(473,69826370822199),(474,490925348289355796),(477,16948995738812707946740435164724346884),(484,4169428084751191056391),(486,14351864157159685283844),(489,594281038787686289516949348369),(490,32040076422541273222185026),(491,572025875709927444),(492,283753167957860360),(493,32038821863774984626946052),(498,572024226576769071),(500,172884213875445636570832106997983241257004),(501,32039854985043498058162197),(503,3911137631225992806421),(506,1139543212245614780),(511,1459208065542299652),(512,1459221259950268420),(516,125358017388676),(520,1468229558850879559),(521,1468216364308684806),(523,1468229558850871302),(529,14647043593583743614985),(532,1085495068914720932),(533,122106193817080500637327413),(540,56631425687559),(542,14765555764),(544,15053020595190753755202),(545,33853944789819433645621292),(547,1843252),(550,69215467793954101220679697),(551,4575269945379467411500),(552,8449626707035288993845),(555,436889297707253777),(557,51132458672198),(565,277332120254960645426268094510),(567,8892362092100640342056),(568,277331515718263861816842534956),(569,490921499461754888),(571,572013781216305199),(572,2619734925730520383492),(573,454893802491289620),(576,69827377635407),(579,4686022487208381456452),(582,9445818463005751959728),(583,32039854985043498058162180),(586,314474553079813667132507963450),(590,463926289104052231),(596,37782953708079925550268453),(599,1204276),(606,9335083922380335226932),(616,1031445275578318996),(617,127003324899368),(619,108097937136992260),(620,463926291520200745),(621,15101296848),(625,1085481871016599694),(626,132506789388328),(627,584376917884796147473044504628),(632,5152044036791599661419015400923153),(636,328789163828871193),(647,307041170003511150204105900052),(649,16980385940),(650,139648111247486),(654,69827377619015),(655,32040076413527476763377691),(657,1044962122311065735),(658,1360497922055856074592170103423649145459949612),(660,132506789404712),(661,554634920996334345693578993681),(662,463924641380319239),(664,1117024664621465641),(669,68726725271643),(672,127005875388551),(673,1013431426018902040),(674,1085494519158571117),(678,139104328851662),(680,39034340671495),(682,9150616447001911697425),(686,980486898419940576772554711095),(694,1044931881579380775),(698,33854018585813373099032620),(699,4686031508153813434415),(700,495452588020785193),(703,7564011843719093428337),(706,37480722248663321169739820),(713,551318249168895581599034108214585485525058),(717,38388006967746293205311561),(718,132506655170767),(721,8707908163813708087502),(722,2576143350271125651360332959236112),(723,4686035973815725793288),(724,4686036006804967260237),(736,563005485335617581),(737,110621398517234025747955790),(738,328784215422476295),(740,8190714696832156696601),(743,127008694272207),(744,122060489080974),(745,170158797780117511030789220672765228630020),(757,59380540940324),(760,125908846542981),(761,18740379584585983085174805),(765,1343540),(766,12027736547206319644740),(768,172884213875445627200328659243124222271493),(769,10773348923201055662101),(770,4685981958111477964848),(771,973058653721331985961728704552),(772,572010485164662857),(776,17614319648279299138864498670638931988),(778,21103644608692608973194863281422131204),(781,127008962027560),(783,56631426015279),(788,38387305766268418042265644),(790,508960090515800137),(795,279807395833728110513388732462),(801,13429734148748914294828),(802,262473514794756239832709087236),(803,1002769819828112259811612655682),(807,1035949974582968470),(812,88859811125191751070040070),(814,1135039063399170220),(815,4686036002956072681524),(826,563012081197359145),(827,13503521126143398363182),(828,8523702366),(829,37936842579973),(830,4649056922773817245740),(837,170161456479579710728414046813134543822889),(839,1144046262788341934),(840,463904300683681833),(841,68723436593172),(842,1144045712428351662),(846,247720521171632135),(847,1393950400650893811371717242802259910490996742),(850,4169450593401734242312),(853,508967238280945737),(856,1787984032748314628),(857,572025877320769606),(858,1787985132394176518),(864,3800358072196287201305),(867,110621398472192531379150926),(877,548905),(879,436871705521192977),(880,21104029996760417836154294109888528428),(895,38085074275327716654104598),(897,15101296836),(900,896272954856759337),(901,4169401049958079438853),(902,14646962521644095184916),(904,140754468872213),(906,1085494518957334568),(908,454916893846347846),(909,1153060609606910004),(910,1153060608063275196),(914,2662693),(923,16107004001),(925,1044961018638082147),(935,110016861775403971802210345),(936,2535563673969962174541594146013188),(941,1751936540138848260),(942,13154099252),(944,1787965337157812228),(945,100059182432280),(947,1823994134176776196),(948,3318039),(950,360328106927792153),(951,3252489),(952,3318025),(953,141295700902000),(954,3219725),(956,3318029),(957,3186959),(959,328791911534084101),(960,3318031),(963,562980193548214313),(965,3318037),(966,1144011620587798544),(969,132506654990481),(970,1153060608666992819),(971,3350807),(975,3318043),(979,3318049),(980,3350817),(982,3219749),(983,3252517),(984,1085497268072390852),(985,3350821),(986,3186983),(988,3252519),(989,3285287),(992,1769972931565568044),(993,83572547723273),(994,1783483730447679532),(995,2662705),(996,1819512527466643500),(997,1842030525603495980),(1001,3285297),(1003,3350833),(1004,14352044320389790793794),(1005,14499618272979467206722),(1006,14794766178158820032578),(1008,14899396679),(1010,68727664771117),(1012,3350845),(1015,30830486412040401280090116),(1016,125351036878872),(1017,15089720408761308700718),(1022,17613609726801645310645864016870703108),(1023,3318085),(1025,3187015),(1027,3252551),(1028,3318087),(1030,14942340130748496445506),(1031,222657145102354),(1032,14610298737421724516418),(1033,218259098591250),(1034,219908366032914),(1035,224306412544018),(1036,1071983720075485350),(1039,463924644199129120),(1040,68726724976693),(1041,130300651741244),(1042,3911173669917072728105),(1043,139103053660364),(1044,454892702778163205),(1047,3726683708984293662752),(1052,2474706541639984282934696663859250),(1053,1049457473050804276),(1054,3318111),(1055,463893304023654407),(1057,21104030014093391627327606410210394158),(1058,3285359),(1059,80273342496875),(1060,8892253962825206505512),(1063,80273342496840),(1071,572025875844210733),(1082,328793011045695495),(1091,33539064520726),(1099,279807698249605407915045617680),(1101,1499283),(1113,33539064520742),(1117,56628540219439),(1120,8116927720536781561877),(1121,1837521430901375054),(1125,508962288800735305),(1134,436891499951816712),(1151,61026586763311),(1156,855784546461073543),(1157,2150098844208105591415721020260358),(1161,56629546967087),(1162,11953940559863398596612),(1164,68727664648261),(1165,9297843639466133823521),(1166,2535581006945265998886185518415876),(1167,571990141984759834),(1184,1777731),(1186,562979093835259945),(1189,563017027187785773),(1191,20605184110273266148076768136177909768),(1193,2535563661880814667870792604524569),(1197,314468810313032924497208221721),(1204,4575269945379467436078),(1212,14905446623357811671084),(1219,441397847553171506),(1225,6752183940748373975134),(1231,38388006967750141965844546),(1233,16980148276),(1235,100617260728470),(1245,125359091056692),(1247,69827377741886),(1248,125906027847732),(1253,76775645027646455489872070),(1254,110621398472192531379216462),(1259,34088551882774),(1262,14698381460),(1267,141295700902008),(1269,16980385975),(1271,20771662150581448055358514477337526316),(1275,4612194981816908029993),(1276,2068969203979667413389927084244996),(1279,69827377856572),(1280,563003284903239712),(1281,1135039063399309484),(1282,30240126828564),(1285,262470492037476332793191841836),(1287,314474552821491685659863695422),(1294,454903698095767557),(1299,16107348102),(1300,53332421533776),(1301,572013781216280623),(1305,69825498669118),(1307,68725651234869),(1309,17614360195764928077464281604348329988),(1310,13893157047),(1314,32989040254996),(1315,69827377725500),(1316,62127776063527),(1317,454896551270432809),(1321,508960090515644448),(1325,34088551882790),(1327,122058542530583),(1329,572019281391910959),(1330,572025877454987272),(1331,76171182117838041390874820),(1333,62129789599789),(1334,454892702644117542),(1336,1499188),(1338,8449153783441192722449),(1339,563012082606932016),(1340,32989040255012),(1341,9445872508951535780027),(1342,219908701577234),(1343,2072795),(1345,454917442998018089),(1346,16107937998),(1349,2576128482901396048662391750434841),(1350,508960090381426720),(1351,21103644531930654356122563617545666566),(1355,4169401049959085973529),(1356,360328107062009881),(1358,30240126844950),(1359,563017031214809165),(1362,508960090515251217),(1366,328801260268757017),(1367,238718270792998917),(1368,1416247061962499978175463193741045631824314372),(1371,21104030006664844438919634463823945772),(1373,68726724984883),(1375,508963388110790697),(1376,9297978736455073431572),(1380,508960089106333764),(1382,123709756735696),(1385,12282380454),(1387,8707709976289488437393),(1391,69825297104947),(1393,12752126013),(1398,972858891896332348),(1400,1044961022799282309),(1402,328785314934104086),(1404,2040040),(1405,1010193228196248572405989523504),(1406,14765490323),(1411,136349576364152),(1412,69825297096763),(1413,328785314934104084),(1416,3726571094801937383449),(1420,72543814246061062355009672),(1422,2150190453584585897409895756611588),(1423,563017031214735452),(1424,563017031214342189),(1425,15503966343),(1431,572024230469492830),(1433,4612172457768168833068),(1435,123709756735686),(1436,463901001746030614),(1437,79167588868105),(1441,60480052568102),(1444,1144046262788087982),(1445,2435213424755130548228),(1446,495452588557656105),(1450,58829375463477),(1452,32039855007562595975053330),(1453,69827377872990),(1461,122408425186410819356295234),(1470,33853833920188962826453008),(1472,2804229396311583113222),(1473,15101313174),(1475,14647012062339038109700),(1478,144296838723706290810476723457673614475268),(1480,572025879736934494),(1482,69827377856604),(1483,1085494519158849702),(1487,2576128490155799620174094440783916),(1495,8855121781692070961176),(1496,7181492262),(1497,119688342092277903713206338),(1506,69827377872958),(1510,4612194980714644938793),(1515,508960089106317320),(1521,1134986279256858705),(1523,140753394712749),(1525,792713258540826705),(1526,508967237542551600),(1528,123314603042287727034376258),(1529,69826371133531),(1530,8275537589216073184804686313168962),(1532,1139540462862303411),(1534,508967237811183693),(1535,69827176046639),(1540,454892702778335252),(1543,131948576776265),(1552,572025879736934462),(1553,1499314),(1554,34088551653395),(1556,4501460462632102674469),(1557,12818825270),(1562,14898749463),(1563,37480611536681379444654146),(1566,463904850171043881),(1570,454892702644117512),(1572,136354408792184),(1574,4169419068205819101221),(1577,69822679752751),(1578,572024229395554336),(1582,140203907317936),(1587,7181475876),(1591,4169401049957139742745),(1596,16912310332),(1597,572025879736918076),(1601,14757944752004626006034),(1606,4501496501875354517541),(1608,8389484636),(1610,486444291670548557),(1614,68726725247067),(1623,1135007721545826428),(1627,69827377356839),(1633,436889300592959505),(1639,436892599463739424),(1640,563005485335814217),(1648,463924093235306564),(1651,96114288681857373186736174),(1661,436900845800595473),(1662,123709957914774),(1668,148374577907780417635271600271236178001926),(1678,508960090381033489),(1683,66497856874327119026503734),(1688,144296838723706290810587421937615168020501),(1690,2072825),(1702,572024230469156911),(1703,328780366661976081),(1706,67074706038837),(1707,62128917127235),(1714,16980148372),(1716,441397847553171511),(1725,1843348),(1745,69826572509251),(1755,563017029805056045),(1757,563000534513369133),(1769,436889300727111688),(1771,628946084029563747881694118054),(1786,1040432131183337622),(1798,9408965504507206820030),(1799,127005875339414),(1800,120958896709765),(1801,999912929481638033),(1803,1139536614974398628),(1804,62127776047141),(1809,3726683684792017559557),(1810,139104395984992),(1815,125908712800453),(1816,77380587593332082769060007),(1818,2951807851951936446485),(1823,571987392802971689),(1826,1139543212379906212),(1827,76473450461723493535613024),(1828,9445872433076642422825),(1829,454896551404675113),(1836,436889300727177233),(1841,17181941979),(1842,4685981958111276490793),(1843,9445579712296412626993),(1844,238713322386694149),(1845,65965089389670053909351535265074847765),(1850,15089733919008555704326),(1852,109408789782566),(1855,508967238280781841),(1857,131949919002691),(1859,69825297080375),(1867,572019281593229374),(1868,3726571094802340061209),(1870,17593863946245),(1872,1010196854899879905402200621122),(1890,495452588758982663),(1891,1842040421409570860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743052 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24d20e5c55b1181 0x5b40c1c1cb0306 0x72403e842f00b6 0xcdc36481111642) (w 0x19a470c81450662 0x694133826314d6 0x1eaa0d2c4b91aae 0x116c0f184171006)) (q (w 0x5bc5468143010a 0x2f5a0e4c4b91aae 0x17f20e7c0850062 0x200c3e881b9028e) (w 0x1eac3d987af0392 0x12e40db81e3000e 0xcd40e786690cd6 0xb943eb880a828f))) (q (q (w 0x18d438c86a9082e 0x12e46ab8d4f0286 0x30a20e4c6690cd6 0x7ae0b58bd701f6) (w 0x201c1728c4d0bf9 0x232c40688110faa 0x6e40f5816501fa 0x12e46ab815f0392)) (q (w 0xcd40e786690cd6 0x1f42a8842e81fb 0x28cc07e814682bf 0x1bc41b4836b06da) (w 0x57c0d28361089e 0x17f207ec66b0972 0x32c4038a3313de 0x3f43748385030e)))) (q (q (q (w 0xd846ab866b0cd2 0x17f207ec4b9034a 0x78c23087ab1006 0x16f405941478586) (w 0xcd40e7814717fa 0x6c42b085630d92 0xd846ab844f14c6 0x2ce0ea86ab0972)) (q (w 0x1ba45e281b10195 0x3f40ea80b3028f 0x2ce25c81a506c2 0x108c35487d105c9) (w 0x50c46e84630112 0x60c25c8d57151a 0x2cc08784b906c2 0x3f6334866b034a))) (q (q (w 0x108c51982fd1415 0x1ba41c281870196 0x355c335866901fa 0x43c25c81a506c2) (w 0x11842fe40b38166 0x1f9c2b18b6b1006 0x113c1c58a630fbe 0x51c25c83611aae)) (q (w 0xd8405986ab03aa 0x5ba059c4b9034a 0x3f619a81d10252 0x2cc4ca810b1261) (w 0x266a059c7370086 0x2cc02189370216 0x103c03e842e8167 0x33c2b0802c80fb))))) (q (q (q (q (w 0x14c3788311165e 0x1f43318a6b0256 0x4bc227402d8972 0x4ac535802d03aa) (w 0x24c2016c4b90cc6 0x3a0c39b802d023e 0xb408f8936805b 0x25d2016c0430166)) (q (w 0xb402189270216 0x80c73c835880a7 0x56c4c983630abe 0x2ce33183bd1846) (w 0x249c4c0805312f6 0x2262016c043005a 0x2294021802d0216 0x2cc44c4053805a))) (q (q (w 0xb445588b100a6 0x6cc529402d8086 0x10e04686db15ea 0x14e74381cb01d1) (w 0xe441cf80a90511 0x30943f74107820e 0x14c2b1812304a6 0x95c25c8a970742)) (q (w 0x1cdc38580430db6 0x1d640c2891a80a7 0x1c2c02186d900a6 0x14e008802d0e6e) (w 0x61a091c10912a5 0xbf40a881230d62 0x1c2c02180530dd2 0x2345eb87370db6)))) (q (q (q (w 0xf72021c02d04ae 0x160406f8017057e 0x29fc16c8b2302b2 0xf4c43b83a10ab6) (w 0xf4c43b40538022 0x24ac0298759030a 0x4401686d90086 0x294c05c8a8c8087)) (q (w 0x9a2029c08d0db6 0x105c519880b0fe6 0x8f40af8669186e 0x18b42a6845f1182) (w 0x1b6c19c855f0b02 0x2a5c205808d17ae 0x14c1a382570972 0xcca05cc3a10e6e))) (q (q (w 0x3946fa830d1182 0x14d406f83e30706 0x56c19c855f0c5a 0xef454b840b0972) (w 0x1d644cc891b0253 0x1cdc36c80530172 0x14e0218011005a 0x1a2c05cc6010c89)) (q (w 0x18b44df85370196 0x19d412b8bd70db6 0x1ba404682fd0972 0x282a095ca970a3a) (w 0x4ac2b0868b0172 0x1ba433a82fd0a3a 0x1b6c021834700a6 0x2f5c25c8a970e6e)))))) (q (q (q (q (q (w 0x10e0168257011a 0x1b6c529894f1519 0x140a029ca97011a 0x2e62af813f0a2a) (w 0x5ac20083cd0fed 0x23436d81cb08f6 0x117c05c862c8257 0xf4c44780530256)) (q (w 0x2f5c25c8737136e 0x266c54b840b011a 0x2e600889370e16 0xb5c4478c4509e1) (w 0x1c143ac80ad030a 0xb404686d90172 0x2b602184b90022 0x2c45fc846d0029))) (q (q (w 0x156c16c801706ba 0xce41d08a7f0b02 0x14c0dc8c2b111e 0x266c54b840b136e) (w 0x4a444740b9868e 0xce42af859719f6 0xb454b840b0972 0x2b405c87050eb2)) (q (w 0x1cdc36c80431336 0x2732021c011005a 0x16542cb853f094a 0x2e1c41988631766) (w 0x2bd416688dd1cea 0x2abc36d808d1616 0x6b41bc40ad861e 0x2c8c06f83dd0152)))) (q (q (q (w 0x156c57e832702b2 0xe8405681b91112 0x26bc4ca87371262 0x4a602d837a8173) (w 0x13bc1fc8aad199e 0x2c2c57a810d0ab6 0x84c12f412b8db6 0x8bc36a8bf90bf2)) (q (w 0x2bf4193841f06ba 0x22241d0855b077a 0x26bc05c812b0372 0x2e64ca80110db2) (w 0x61c4448e6b0dbd 0x217c0918185070a 0x1142095c9311c7e 0x841208407065e))) (q (q (w 0x1b6c5a5804b0b8a 0x2c2c0878e69011a 0x43c2e989890b62 0x1b6c7348b0b15ea) (w 0xcac16a412f8e6e 0x39452380c70456 0x51e1de83e30706 0x22240a3815b01bd)) (q (w 0xd1c44d812f0372 0x2e438287590256 0x1b6402189951362 0x4401687370db6) (w 0x18b43778c368087 0x1b6c54b840d165e 0x2f5c33186ab08c2 0x75452540b9811a))))) (q (q (q (q (w 0x158450582c30622 0x1aac53584610172 0x2afc5eb86db0cc6 0x2a5c206808d0972) (w 0xc3c1348c3c8173 0x2be0578ad28257 0x5c0c7857f058a 0x24dc6158a3d035e)) (q (w 0x13bc06f80c10256 0x2bf40e585150042 0xe8453f813f0ab6 0x6e405c89b7111e) (w 0x12e455f873700a6 0x2f5c1fc8a970816 0xda40fd4053811a 0x30845c885a90196))) (q (q (w 0x19d455f8a9712b6 0x223a05cc6db0972 0x2e44c7844d030a 0x14c38289f70eb2) (w 0xb402187370972 0x2d2a029c0110db2 0x13bc1fc8aad081e 0x2c2c57a810d021e)) (q (w 0x2e636d895b1cd2 0x2c403180af0029 0x160406080171632 0xef406f8097064e) (w 0x56c53f855b0742 0x6e444480159136 0x24c42ee855b0172 0x18e36d873712b6)))) (q (q (q (w 0x25c05c85811509 0x2bd409a85dd0e6e 0x1cdc4ad8931077a 0xa8406540af8db6) (w 0x26fc1c1866f148e 0x37c2af83e316b6 0x17740ad82cb012e 0x24c41de86db0e6e)) (q (w 0x26bc05781b91112 0x26c44ad80630eb2 0x1b6439b804300a6 0x10e008802d0db6) (w 0x2ab43b6847f0251 0x4342ad84ef07f2 0x23436d8b0b02da 0xf34096816a80a7))) (q (q (w 0xb643d187a10096 0x21fc1878aaf037a 0xef45fc835c80c7 0x156c1d082d90426) (w 0x249c1ab8973012f 0x23436d855b00c6 0x25ec4ba83d310fe 0x25fc1d0801100a6)) (q (w 0x14e0218981005a 0x21fc00ac5dd0029 0xd5c4b9892714ea 0x4436d897712b6) (w 0x25ec4c0897f00a6 0x21fa029c02d0086 0x174c4b98555030a 0x39a4585816d021e))))))) (q (q (q (q (q (q (w 0x25dc04686db0db2 0x29d443f40638022 0x1b6c0a8818512e6 0x2be031801112ee) (w 0x1e8c07282ad0f81 0xef406f81bd07c6 0x114413881fc8163 0x2c41f18385073a)) (q (w 0x2c840ad83bd01be 0x16c403189770dd2 0x14ac43f835712e6 0x444ba80af124e) (w 0xf646a6406392f6 0x157c17f40af85b6 0x30845c889270756 0x1d6403185dd12b6))) (q (q (w 0x26044bb80530e0a 0x1b6c36c804312f6 0x1b2021c011005a 0x156c00b82d90b02) (w 0x113470b886d14fe 0x228c1c181d10b62 0x12e423d8a45140a 0x22644578011114a)) (q (w 0xeac1c1818080a7 0xa0411c835114f2 0x135c0f0831701e2 0xfe45eb807f0f86) (w 0x14c086855b09de 0x2264385830f115e 0x113404b886c80a7 0x10c45088ab0972)))) (q (q (q (w 0x143a031c011005a 0x76460483370622 0x95c45380631146 0x228445788ab1162) (w 0x272a03fc02d0086 0x2a0c20585ab147a 0x97c45183f91592 0x4342ad806309de)) (q (w 0x22bc45586d900fe 0x4401680431142 0x22ac01688a100a6 0x228a029c043114a) (w 0x2ebc4368a77089a 0x61445584b90022 0x1b6402987050eb2 0x10c008802d1142))) (q (q (w 0xc5c5718a4480a7 0x30f410580690756 0x198c5f682d71132 0x14c3318229002a) (w 0x22ac01688a11162 0x5602188af0086 0x228c5b580950f91 0x542cd85a91722)) (q (w 0xf24331853114d6 0x12e412b80530bba 0x22ac45388a11162 0x1b6401686db0086) (w 0x4f43bf40158022 0x6400a402d8006 0x2b3408b40158022 0x102c59b404389b6))))) (q (q (q (q (w 0x14e25182fb1532 0x154c2b980870439 0xe1c04040638a0a 0x24aa034ca4510ea) (w 0x18c00a407f823e 0x21e34987fc802b 0xd440a78209151d 0x21c0878161153a)) (q (w 0x87204ac30f155e 0x154c058c1410092 0x32c39740b98a0a 0x89c19986c90622) (w 0xb601681e28183 0x12208bc2271215 0x32a024cb830aa6 0x1a4c61083d71226))) (q (q (w 0x4ae55d83328253 0x252097cb230041 0x15d45e240959c7e 0x266209fc0cb137e) (w 0x391c4bf4141839a 0x5bc06a81b91052 0x21d4522830f0112 0x22320a3ca0503a2)) (q (w 0x2bf4010414f839a 0x134c06a818b0046 0xe0c0a3814f0f26 0xc3c5228a0510ea) (w 0x6e425d817a828f 0x2f8c48d817a82a3 0x34604480d112fe 0x41a0afc015039a)))) (q (q (q (w 0x15ec0ae41078e9a 0x212416380170042 0x53c3c984d30316 0x5040a3810d02be) (w 0x212400b4141802a 0x41c43b414794fe 0x1e4c0a3410780de 0x13bc1fc8cc310ee)) (q (w 0x24ac083810d0ab6 0x540a08927126a 0x5061288998820f 0x41e00a801b020d) (w 0x24da0a3c0191335 0x1d340b8414f8032 0x15020afc999060a 0x96401c85230daa))) (q (q (w 0x89429483050142 0x5b423c842c8073 0x5401c815e8143 0x7344d24107820e) (w 0x41e00a810702bf 0x76c0bdc341002d 0x60638a818b0132 0x520c1c019136d)) (q (w 0x5044ba4185839a 0x80c2058b968283 0x7441fc8241155a 0x2343248e450f62) (w 0x5844438968831f 0x5c3408818834b 0xe840da871d1c62 0x156c3a68e63049a)))))) (q (q (q (q (q (w 0xce411841ad802a 0x1a0420b82710096 0x20445cb85f5100e 0x145c205847f095a) (w 0xfe47178aad0eda 0x17fc0c5814d03f2 0x1b6c00a859d0b62 0x6144bf8999134a)) (q (w 0x69472541af820e 0x1a5c49a8ac1015a 0x3a640ec89a5002a 0x2b6083808d188a) (w 0x2abc11d823713f1 0x1e4c44d8ad3061a 0x80c0a280ad068e 0x6bc4c68b1103b2))) (q (q (w 0x544bf80d1111a 0x2664083808d0db6 0x2b600a801b030a 0x11ec068c7730e21) (w 0x6b449b41858d2e 0x640c7898f030a 0x2b40c18147002a 0x2ada056c011020e)) (q (w 0x31542e186770ac2 0x6da083c6e91402 0x291c088810f0b1e 0xc3c3748a4514f2) (w 0x10ec363418590be 0x1a20c7c81314fa 0x1b3c0c78003021e 0xe140c38275020a)))) (q (q (q (w 0x181c42c8107030a 0x1ba41f2885f061e 0x216c096870c820b 0x217c08382cd10b2) (w 0xa6a0d2c6e907ca 0x55e09b816102ae 0x10bc5b584810b85 0x218c0b3805d0d66)) (q (w 0x10ac3e580690102 0x1dfc4eb8a9d075a 0x4140abc1a502ae 0x25d4495885f07ca) (w 0x6b608086e91322 0x6be591815d0041 0x19e429a861b0abe 0x4160828c91130a))) (q (q (w 0x1bc42382c71109 0x157c1978b2302ba 0x31e433c8c670a6a 0x4140ab87051922) (w 0x40437483e510be 0x8cc0c04105835a 0x283a0abc59d0b62 0xeb4743863f0a32)) (q (w 0x1c20c0c821146e 0x28740344071853a 0x110428c85c280d3 0x10b42db8481172a) (w 0x17436786b3085e 0x584040818f153a 0x2240348111021e 0x218c3d18071037a))))) (q (q (q (q (w 0x1f2c3e082750f8a 0x6b40ab89730302 0xf94080885f061e 0x1a5c08289770dd2) (w 0x12a2034c015015a 0x6ac087807196b2 0x1a4c13e8821146e 0x1ba462a83850622)) (q (w 0xe1c32089fe820b 0x6ae16380208303 0x1e4c5a5818b01de 0x287443b804f09a6) (w 0x404037816902de 0x170a077c1571252 0x21da0d9c85b1766 0x349c72c818b0f26))) (q (q (w 0x1d840b6804b00b6 0x44408781b30846 0xab407280ef021a 0x280462a8105027e) (w 0x24a40c080f50dd2 0x16e34b810102ae 0xb1c010815306c9 0x21dc26987930316)) (q (w 0x1a4493805b0372 0x2b400a8697035a 0xd1c01c807e80b7 0x69202dc01500b6) (w 0x26444958069812a 0x3be04685a70db6 0x2342d386db00d1 0x162c2c485c880d3)))) (q (q (q (w 0x1a464886790abe 0x7e413881ae80d3 0x16c42ff818b029a 0x9f409f41058b3a) (w 0x2342d381d91d32 0x6940828928834b 0x1a5c077806901ea 0x1a602d80ad002a)) (q (w 0x43c2e9810512e5 0x2545858e6902da 0x1a44bb8975124e 0x2342d386db002a) (w 0x90a034c05b015a 0x2563748bff196e 0x4fc077c2a1146d 0x23404a85a70db6))) (q (q (w 0x20840e88544835b 0x69409f897304fa 0x25d404680950b4e 0x2b41a38697035a) (w 0x1a41a380f5002a 0x6c00a405b80b6 0x2bb202dc05b00d3 0x6961de83dd0706)) (q (w 0x1e4c0c58afd0355 0xc1462e888f09a6 0x54604481508357 0x6ac072822104b1) (w 0x14a400c803f02a2 0x26020d5c011060a 0x640d581ad8036 0x76403541ab8022)))))))) (q (q (q (q (q (q (q (w 0x26a40828151131e 0x6ac04686970032 0x1a44c0406b8022 0x2b400a801900d6) (w 0x16e008805b028e 0x82035c0191301 0x76412240ad84ee 0x156c0cf86948357)) (q (w 0x192435d86c30922 0x1c342ae419f89ca 0x6be1a3810101d2 0x11045d9825d0b29) (w 0x6bc0878e750ec2 0x28ac14e881f105e 0x16b429683470202 0xdc46b441af861e))) (q (q (w 0xccc50e8c251466 0x40418780e904d2 0x15b41a740e9868e 0xd1c560826903a2) (w 0xc1402d830f1456 0x6ce00a84e5039a 0x22604484bb01b9 0x2ecc0c88beb0b2d)) (q (w 0x31c0b688dd026a 0x15ec2e840dd81ca 0x223406380dd022a 0x40416687610112) (w 0x31e0728305068e 0x5b4064858114bd 0x27744468115002e 0x10a405480c70112)))) (q (q (q (w 0x744145828d052a 0xd1c0808a79054e 0xb3427285b5039a 0x177c3964089861e) (w 0x64c2ca86ef04ba 0x45446e89151766 0x2004044838313ba 0xc3c1668e750ec2)) (q (w 0x16d40e683470202 0x2260878111021a 0x9640e88ae314f1 0x275c54e83ab0406) (w 0x13940d9808902c2 0x22600a830500b6 0x2e340ee825514f1 0x43c0b089d7075a))) (q (q (w 0x6bc29680e90222 0x4041878a2b0b5a 0x2244c640c7868e 0x16c0638015039a) (w 0x224712897e8113 0x47c49a4089802a 0x57c0448015039a 0x60a044c069002a)) (q (w 0x4400a8089039a 0x31e1c281088113 0x1b8206ec30f1a61 0x334436780e989ba) (w 0x1dfc51d87510b5a 0x217c3748d5501ba 0x2e5208ac30f1456 0x10c4256858f0886))))) (q (q (q (q (w 0x2e1c0b2867b1052 0x1f1406e870d022a 0x355442f830f1456 0x205a0afc0c70dd2) (w 0xd340b4810f1cea 0x2f1476285e90b16 0x1894648867916aa 0x35540af843f0c46)) (q (w 0x177c12e415f8dd2 0x110c29d8b9516b6 0x10c420684b1101a 0x6f433d8829085a) (w 0x1e9c3868b8702ca 0x1a4c3e487c5022a 0x355442f830f1456 0x19b428f41158dd2))) (q (q (w 0x28dc1d9891f08c6 0x45406e83851042 0x217c6aa815f12ee 0x456374830f1456) (w 0x12b431f807d0059 0x26fc0628b6b172a 0x32c3b487af178a 0x1a4c07a87c90f8a)) (q (w 0xbb40b5402d87ae 0x1f243e287690846 0x51419a86cd059e 0xeac08c40c581ea) (w 0x19bc1678bc50d9a 0xc1437480c5005a 0x1a4c00a8697022a 0xb6044805b07ae)))) (q (q (q (w 0xfc42f682cf0429 0xf5c01683ed0016 0x45407a86e90d26 0x5434b805b0112) (w 0x26fc20781a08017 0xb63e480cb0ece 0x12b450089191c69 0x244c2b08192818b)) (q (w 0x3143378bc516b6 0x1c40bc41198dd2 0x9f44108a370a6e 0x191404d40718622) (w 0x36dc29b81931022 0x43c08880cf0302 0x1c401686e9018a 0x44406780f50232))) (q (q (w 0xb637480c5021e 0xb408089410349 0x454182800b021a 0x5434b805b0112) (w 0x2c08f89268017 0x22402d8697022a 0x2e00a801b002a 0x163c15586431939)) (q (w 0x21546708431095a 0xa7433d80851052 0xc3c3498b8d0f96 0x2165228a050526) (w 0x16ac23782710a05 0x2d0c2f4840b131e 0x21410888ff0bde 0x25741008135026e)))))) (q (q (q (q (q (w 0x1a5c00c830f1352 0x2914502829303a2 0x4400c81ad0022 0x26e08f814e810b) (w 0x1c3a042c011010a 0x21440c986430a6e 0xbbc2f78b431402 0x84447f8161170e)) (q (w 0x43c0888b8d1476 0x1f468440c5861e 0x118c03884a519c2 0xe1413e8821146e) (w 0x1f6187810f018a 0x200422084830051 0x14b40c98e750bce 0x1b14375853903ba))) (q (q (w 0xe1c4a58dbb14f2 0x260404d830f00fa 0x25744d480850036 0x1a5c044800b0032) (w 0x2e008805b002a 0x108c207849d1229 0xa63e287ff0ece 0x1d9c03ec40f1229)) (q (w 0xa43e440858ffe 0x22600c89a88053 0x26e1c383b50255 0x3161058bb112b5) (w 0xc440bb833d089d 0x75c55784f9066e 0x113c2ef8986822b 0x3ec19981d3044e)))) (q (q (q (w 0x4545a58313028a 0x1b6c06280f502d6 0x456207808d0616 0x32c12185e51789) (w 0x45434982df16fa 0xc2c36d80c501ea 0xcca08cc06f011a 0x10e45be86cd1612)) (q (w 0x2c24227412b841a 0x13e2095c12b1216 0x3320a2c1d3067a 0x2a642c6812b0d26) (w 0x5ac585806f0232 0x1b6c06280f5028a 0x10e2066c08d0616 0x46648583330d9a))) (q (q (w 0x17840de80d70485 0x148440086cf0f52 0x2c2455783d50492 0x113c336831106de) (w 0x3343088b0b044e 0x31407a830b0232 0x1b6c046816b028a 0x4545568a9908b2)) (q (w 0x10dc221853a822b 0x1cbc41e866d0aca 0x1ba43e480cb0e62 0x33408c8115070a) (w 0x31407a830b0c22 0x514046816b0db6 0x52c45d867c819b 0x8ec0564115987a))))) (q (q (q (q (w 0x38c44d818b002e 0x1e3408a814f0496 0x2342ee806f111e 0x1a4c00c8089028a) (w 0x1a5c06681cd0306 0x33400c81ad0022 0x16c00a80110d2e 0x1f1c173406f8016)) (q (w 0x12ec106849d016a 0xc440a18b4b0142 0xc2c57a802911ba 0x1b6c06280f5011a) (w 0x2c740704029849e 0x178c641872c8143 0x1f3c17382430bca 0xc44207812d001e))) (q (q (w 0x31407a80a10de2 0x234088810f0616 0xb9c10640ad8db6 0x1fdc400875b0fae) (w 0x16345848a4b122a 0x28418880ad1532 0x44401680290372 0x3d4046830b021e)) (q (w 0x212014c6db018a 0x1b6c58e87c91622 0xb60878111011a 0x43414885131c49) (w 0x1b6c06286970052 0x1d6c3ff807c8053 0x292c3a7884d10a6 0xc440148385146e)))) (q (q (q (w 0x43c0888697005a 0x31407a808d0616 0x179467340298db6 0x20043f586c9122a) (w 0xa3c73a812d0662 0x13e441f82410bd6 0xa413381d308e6 0xc2c36d80c50222)) (q (w 0x10046614029811a 0x1f343fb88dd05ce 0x52c1e681611176 0x23436d8b39104a) (w 0x3440c1402d8222 0x2a6203ec0110d2e 0x14dc0388193094a 0x43c36d8a370a72))) (q (q (w 0x62c268898e80e3 0x92c03380710356 0x544447807d02b6 0x6c4c0802d029e) (w 0x2342ee86970032 0x440148089021a 0x1f455d8330805b 0x74c23984f9051e)) (q (w 0x540378029005a 0x2e005808d00b6 0x5400581cd115d 0x14741fd85928053) (w 0x12ec3748dd30862 0x16ec24385fc805b 0x19643b080fb0d9e 0x6ec25d802d00f2))))))) (q (q (q (q (q (q (w 0x218c4518107143a 0x55c3dc88070f4e 0xf940c387c90f96 0x1a5c01486930dd2) (w 0x291418788a70012 0x4400c88b1140a 0x5445280391132 0x6c450405b8016)) (q (w 0x54005805b00cf 0x29141498a0480b7 0xe444c805b00df 0x16e00588a5002a) (w 0x1c542d185490369 0x14a42ce85b10c92 0x44c141831680e3 0x6ec016802500f2))) (q (q (w 0x1e2c3d38863020e 0x1e600487c90f96 0x28dc1c285390a49 0x1e41d683b31d0e) (w 0x2434b81571146 0xf94187805b114e 0x6445880290dd2 0x229401c88990022)) (q (w 0x54033800b002a 0xfe46b240798016 0x228c0ee8a7906ce 0x22c442f88af00e2) (w 0xe400588990032 0x229403c8011002a 0x16e02d810d0016 0x191a038c1711131)))) (q (q (q (w 0x10c454e85e5095a 0x9c03cc13b085a 0x2400180010cf6 0x1b3c074876680fb) (w 0x1d442d6852d19a2 0x1f043e4878f00fa 0xc3c0048a050d26 0x1e203ec6e908ee)) (q (w 0x24001867b004a 0x178c0d08b5a804b 0xc5c07b86cf0bc2 0x9203cc30f0dd2) (w 0x1e2403c81130002 0x11dc00482750f92 0x9f42f98350804b 0x9203cc30f075a))) (q (q (w 0x1f403c87c10f1e 0x644588477114e 0x1e6008805b0016 0x1e4034c0691141) (w 0xb4a03cc0290016 0x2c44c8015060a 0x156c11a407980f2 0x7440ee88a309ca)) (q (w 0x1f600a874d0016 0xa640cf85eb1145 0x16c2ee801514f2 0x1e4008800b0032) (w 0x22bc3a6807d00e2 0x54005830500f2 0x55419189a680e3 0x2162d685c080fb))))) (q (q (q (q (w 0x98401d88230bb5 0x21445184e503e2 0xef4111807d0042 0x1c41c3885f1132) (w 0x22c402d8015060a 0xa2c00580110032 0x41400a403b80f2 0x16e005803b114a)) (q (w 0x41c0dd808b0059 0x1f043e487a310b2 0x76413e80091c7e 0x2ffc65b8a6c805b) (w 0xb409f80718dd2 0x16c45181d904fa 0x22c445380150d2e 0x2c014803b0032))) (q (q (w 0xb600580690022 0x5202dc557104d 0x39244514069832e 0xec00a874d00d2) (w 0x1a600588af005a 0xb5c18487c30295 0x94522838307ba 0xeac1d6842b0ed2)) (q (w 0xb44538015187a 0x64458803b00d2 0x26fa012c00b0022 0xbfc2af8b5b005e) (w 0x177400c88b1114e 0x940778899077a 0xec00480150d2e 0x644588069005a)))) (q (q (q (w 0x54033800b0022 0xad444c40158016 0xa43c38945047e 0x2c00c88b1002a) (w 0x2912005c0110076 0x113c00aca790c06 0xa60858924804b 0x113c00a802d80fe)) (q (w 0x35a200ac7c50f5e 0x1edc3de81c3101e 0x309452d82530432 0x3a1c1d681090ac2) (w 0x59c0b0805e805f 0x54017802c8077 0x1f143d78024802b 0x25cc4f5898c804b))) (q (q (w 0x282c3778ce6805f 0x1a8435182e50956 0x1f043f587cf0b0a 0xec42b2873280cf) (w 0x26644f5897480d3 0x1e6492802f0312 0x19c219843700d1 0x1fac01280790cc2)) (q (w 0x543e587c11082 0x19e0e18c82804b 0x94c10c87b70f76 0x3a1c1d68c2514b6) (w 0x2582034c6f10622 0xa44086807d8a26 0x1e433081d50666 0x54012831100d2)))))) (q (q (q (q (q (w 0x1a8c25982c2802b 0x314c02286ef0ac6 0xb433583e5024e 0x11741ea4025802a) (w 0x314c02286a30122 0x4f41a2402d8cd6 0x249405d802e808b 0xb403c868f1692)) (q (w 0x15dc09986ef0e66 0x54156866b004a 0x35200ac7230d2e 0x2914414826904a6) (w 0x296a012c30f140a 0x18dc57d402f8776 0x28a464686a880d3 0x16fc365852680f3))) (q (q (w 0xffc03c86990b1e 0x2a941728069086e 0x2004334872b0e4e 0x1e63e087cf0f96) (w 0x2ff444b8b6b17e9 0x1440b680790336 0x2e1c53c817d153a 0x1f14040844f0f3e)) (q (w 0xbc1d687cb0f92 0xc3c0128111021e 0xb9422f8d1c80f3 0x282c31b80690b7e) (w 0x2163e087cf0f96 0x214045c3b11465 0x113c3f583330d9a 0x12fc0a140858f82)))) (q (q (q (w 0x5a40b7804f011e 0x23c0b540919052 0x1b3c40a800701f6 0xb9435485b9000f) (w 0x1f3404881b90b1a 0x20443ec87dd0ede 0x2492048c3351052 0x1d60b7807506fa)) (q (w 0x29c23385bb000d 0x1f543e987750ee2 0x6e42c582e50f9e 0x18d435482d700ea) (w 0x74451980910966 0xcd4134807f1612 0xc4437888290666 0x19a400a8079010a))) (q (q (w 0x119402a80d8800f 0x6e468e80770336 0x282c5f8806905ca 0x22c3e087cf0f96) (w 0x1f243e087670fd6 0x171c197837680d3 0x50c3ce869902fe 0x1d618887dd091e)) (q (w 0x14d4492801d12dd 0x1d4259859900ff 0x4434b800b0db2 0x104405e805e80eb) (w 0x1d843be808b842e 0x20443ed87b9100e 0x1ed4401808a8123 0x1f34096808b8ef6))))) (q (q (q (q (w 0x18d435482e50f9e 0x6e42c680910143 0x1cc403a816702c2 0x44408780690de2) (w 0x5403c8669000e 0x12cc05040758016 0x30c0b381610122 0x43c03a872b154a)) (q (w 0x1e433480070222 0x1fa03ac00b002a 0x1fda03fc0110db2 0x16fc1ff8b810116) (w 0x59c0b086990d96 0x1fc2ca85910a4e 0x15845198aa506e6 0x1a43788075086e))) (q (q (w 0x19a40038111021e 0x2c00a80790d2e 0xc440e08084800f 0x1a8a03ac3330d92) (w 0x1b3c68e82e50b72 0x2dac1f78c370faa 0x1bc4198872d0ac2 0x4445fe80690622)) (q (w 0x1a61138075021e 0x7045528375112d 0x1a42b184a71d2e 0x2c00a8079000e) (w 0x34c2dd8466800f 0x203c25b86a90d9e 0x1a63e48a0b0c6e 0x1d634c869b01b5)))) (q (q (q (w 0x2ac1ff86cb0b7e 0x1c9c03484370a4e 0x1f2c40086690e56 0x39fa034c7c90ef2) (w 0x1a8a03cca0b0c6e 0x1b3a03fc6a101ae 0x1e4377872d07de 0x122c19286ce80f3)) (q (w 0x1e421d84ab101e 0x17403f86350b72 0x1440b681bd00d2 0xe5c0be8a9d00ae) (w 0x1e7c3d38b8714f2 0x1f14040844f1066 0xbc1d687cb0f92 0xc3c0128111021e))) (q (q (w 0xbe027816e804b 0x77c188844f066d 0x1f2c461404f9052 0xbe017816880af) (w 0x1dc0b5805501b5 0x1a6434d802f037a 0x10dc05583ff0b7e 0x143668adf00ae)) (q (w 0x20043bc87a70666 0x19a43e587c9089e 0xbdc07e4005809e 0x4d449282251c1e) (w 0x27ac4b0404f82d2 0xccc0278925007a 0x32a002c0050622 0x1600282690622))))))))) (q (q (q (q (q (q (q (q (w 0xa440858513124d 0x13e6468330807b 0xf202bc07d12dd 0x940a08005021a) (w 0x16003800b002a 0x14060810d00ad 0x2c00a8007004a 0x1e25f82dc800b)) (q (w 0x1b243f3838b0665 0x3a5c6a68a33101a 0x1634711402584da 0x20a436486cd0e5a) (w 0x5bc017808e807b 0xbe5d9858d0ede 0x1bbc1998ec717e1 0xf4017872d0d92))) (q (q (w 0x9b401282b10d4e 0x1e335800717fa 0x9602c80550581 0x5b4028804d0581) (w 0x960a181c7004a 0x292435382b300bd 0x940b381610b1a 0x214c73a88070822)) (q (w 0x203422088110b7e 0x28cc39983eb0d8a 0x19ac5fe8e971a9a 0x1ca401d80c2804b) (w 0x3e41c58411009e 0x1f9c73a88071026 0x2034220881107d6 0x1a9c2538bf3021e)))) (q (q (q (w 0xadc15e82b10d46 0x9b45fe8007004a 0x7449240078cd6 0x1b6423e82910a9a) (w 0x1a8200ec6970022 0xf52012c635192a 0x1ccc0168025003a 0x15dc09986c50dde)) (q (w 0x54002866b000e 0x644b840058016 0x2c0028011000f 0x560018044800b) (w 0x1400ec1cd12d5 0xe449240058016 0x2c002896e804b 0xb600c89b0800b))) (q (q (w 0x24e400589670009 0x3cc04e40058016 0x13bc12d83a10346 0xa4037810d0ab6) (w 0x16005800512ca 0x16002800b12dd 0x28cc74388150019 0x113c08b8767001e)) (q (w 0x25ac0b58137069a 0x7445458e450472 0x281434e833312c6 0x259c1a3810108f6) (w 0x2abc71f825112c2 0x9c4591400d861e 0x10423a83270812 0x156c0d184ef15fa))))) (q (q (q (q (w 0x3408683a1039a 0x2594008801912e2 0x652006c00b000a 0x2a427781a305e2) (w 0x43453c83830ab6 0x140e9828b00de 0x2c4b2400d801a 0xa62c08e12801f)) (q (w 0x8bc48486d50a45 0xef404b82d904be 0xbe2ad83a10d2e 0x11c36c86df10fa) (w 0x24944f589610022 0x8bc0398b228073 0xc9c0ce80a3083e 0x1a5c0ad889b005e))) (q (q (w 0xe4086855b0742 0x11c00780050db2 0x2c008800d124a 0x89a002c00b12de) (w 0x198c1d980a502c6 0x259c00e830f1456 0x24940598046801b 0x4400c8971001a)) (q (w 0x82002c00b000a 0x38bc2f8827100da 0x81c177872c801b 0x144b7400f8cde) (w 0x2dc4b140058016 0x161c34b80ed144e 0xe0c08589670e46 0x384457e884e803b)))) (q (q (q (w 0x744b587930316 0x1c340dc887d09a6 0x29140c3838307ae 0x1ba4085892507ca) (w 0x7649c896512ce 0x21c5c380511539 0x29140c386930102 0x2c00e8004805f)) (q (w 0x12541f48b94803b 0xe65e289bf1466 0xf8c1c18c7b0309 0x1c1436c86970eb2) (w 0xee00887230b0e 0xb1c2bd815d109d 0x21243c9818b002e 0xc0c0b6803b12d6))) (q (q (w 0xeac54e887d00a2 0x12c12981390336 0x217c4b289670102 0x44437483e5018e) (w 0x2c002801d021a 0xee08f8924803b 0x7401d403d8016 0x1a4c142401d8016)) (q (w 0x7400580068083 0xc141ee401d8022 0x30940818a5a808b 0x1141d58bc5137e) (w 0x29141c1806112d6 0x37413a87cb0f92 0x1ba41a3810112ce 0x31c42f830f1456)))))) (q (q (q (q (q (w 0x7401d8011000e 0x3a8200ec00b000a 0xf9401740458a72 0xec017c09b0dd2) (w 0xa7401d40479272 0x2c0038005008e 0x1d45ca40478022 0x10ec28d8b5b017e)) (q (w 0x6f452d881314fa 0x1e9c3dc82190d9e 0x9c01581bf0f02 0x1f1413a80030002) (w 0xbc41487cb0f92 0x1ba41878a0507ca 0x24e401e86930136 0x740238011000e))) (q (q (w 0x2592013c00b000a 0x63c3674025804a 0x9d40018863037e 0xbc41487cb0f8a) (w 0x1ba449c830f07ca 0x4400386930136 0x14013896b004a 0x35ec4b040038016)) (q (w 0xc086801d0016 0x17bc28e84128007 0x41a28809069a 0xc3c51587510856) (w 0x1e5c00a81e28003 0x201440583350f5a 0x154430f84130d9a 0x409480410a3a)))) (q (q (q (w 0x267c3198c210136 0x440038da30cc6 0x25ac00d89608003 0x2ac2000c001002b) (w 0x2c8401d830f08ee 0x44437486631b46 0x1400e8001021e 0x1c00a80030016)) (q (w 0x259c00e800b0022 0x2c44b140018016 0x6c2a9896b05e6 0x14000800b0a0a) (w 0x5673581868007 0x7604382391515 0xc4c07d81291071 0x201c3b081690826))) (q (q (w 0x2a7c2b08bb30b1a 0x6c4041807b16b6 0xe406580950cd6 0x86c349809b01ea) (w 0x3b2012c6e90382 0x1ba45908bcd0576 0xae0658038804f 0x5609180c70029)) (q (w 0x1ba46aa801d1409 0xc3c557885f1c7e 0x17ac5198036803b 0x4fc06580cf09b2) (w 0x764038818104fa 0x434020402f8dd2 0x26fc007818b09a2 0xbfc2af85810af6))))) (q (q (q (q (w 0xbc4b1810512ca 0xef449c896712d6 0x12c17c400f924a 0x208429a85370d3e) (w 0x2c8434b802b146e 0xf8a015c6e90382 0x2bc0728b3b01be 0x258c087802b055a)) (q (w 0x1a5c01380250eb2 0x56c1de889b001e 0x1c8c38286d9124a 0x259c49c89610dd2) (w 0x5400e400f8022 0x25840078e3f10be 0x2c00189671272 0x2c0038001000a))) (q (q (w 0x2c44f40018022 0x5a000c1490002 0x17ea001c9dd02e6 0x2df2002c00103de) (w 0xc340a8834f075a 0x26941cc81310686 0xa340e8830b0416 0x4046814b0d82)) (q (w 0x3e00d897e8017 0xa005c6970016 0x5441cc888d0262 0x167400780118002) (w 0x22bc4b7800b1332 0x2e00281490306 0x1b0417081cf02e9 0x14144b783a312fe)))) (q (q (q (w 0x157c20583af09fa 0x15e409a81370692 0x7cc73283b3169a 0x3e4d785dd0cc6) (w 0x6a401a82311bad 0x12bc591826b0042 0x561cc85810192 0x1b642c380110eb2)) (q (w 0x4600083470032 0x14142e780530085 0x1554446801112fe 0x3c4cc85b112de) (w 0x1b642da800b135e 0x140a48183115e 0x9ec4e08cae8017 0x400589350636))) (q (q (w 0xc7a005c001063e 0x344d1400f8002 0x48453f855b0262 0x185473240118002) (w 0x5e1a3810103e6 0x762038271025d 0xbe400181590051 0x42ad8131095e)) (q (w 0x74138811a804b 0x9e1fc8ac90816 0x7455681530fc1 0x20ea015c3f904e2) (w 0x141c57c83990262 0xbe000800b1366 0xbc00081ef0021 0x46000802f0736))))))) (q (q (q (q (q (q (w 0x1afc1378b070a05 0x139c0fa80990d0e 0x16c368848d048e 0xfd453d871b0f2a) (w 0xe6c324874d043e 0x2a401240378002 0xb8c16b888b097a 0x25b41cd89970c0a)) (q (w 0xdc4d6825112fa 0x4005802f0022 0x96257801c8023 0xbc00880011346) (w 0x279c15c89b48023 0xbc00580370022 0x1c22005c02f1a6a 0x111c4ba40118756))) (q (q (w 0xd542af8c34805f 0x82c00589bf031a 0x14d4006843c806f 0x12bc00583af05ea) (w 0x36000813113ba 0xdc452859d02f5 0x4c41cc89dd001a 0x228201dc001024a)) (q (w 0xd4c2b0813519fa 0x102c28e86cd173e 0x2a7c2f4855f0c76 0x198c732899f169a) (w 0xd1c080820b1842 0x62a01ec8a70dd2 0x47409a84ef065a 0x157c18a8b2306a2)))) (q (q (q (w 0xd1c08089bf0072 0x18b2020c001114e 0x1f2c0228b951086 0x70433a8041075a) (w 0x40425c8257004e 0x229445386e9068e 0x9e44f800b007a 0x150c381833b0039)) (q (w 0x9c45085050b9e 0xec455803d114a 0x9e00081250016 0xe00083990005) (w 0x25e2013c0270009 0xee1aa8351040a 0x52445680191161 0x42fd4027804e))) (q (q (w 0xb4450184ee807b 0x1b5400587050262 0x3401b40418002 0x259401bc0010732) (w 0x62c012843c8087 0x11e2ce80258002 0x1364b580070086 0x19dc42c884500cd)) (q (w 0x1ba45328bc5137e 0x82c1028147009f 0x3c4139834d0696 0xd1c0808b0b02da) (w 0x1692028c001011a 0x52c1858bb1051a 0x14e046820b0d82 0x198401080650941))))) (q (q (q (q (w 0x12bc0068581178a 0xd407580010016 0xc4ee80c90992 0x220c09883990612) (w 0x13402881b900a6 0x15600085b50016 0x100201bc03712e9 0xc448c81e50e4a)) (q (w 0x52c02980d70eda 0x1ba4046820b0d82 0x111c01b40318002 0xa201bc00100aa) (w 0xd3c09a80030756 0x6e418686ff111e 0x1ac1a1828d1176 0x82c360814b007e))) (q (q (w 0x6400d81310732 0x23401b8089028e 0x16d4005804d00a2 0x14200dc0470002) (w 0xc601689950062 0x8141a6834b009d 0x2c2c0b680f104e6 0x404683470202)) (q (w 0x2e543188246806f 0x160403685350042 0x12bc0158003087a 0x2c0dc88890262) (w 0x25ea027c0010b62 0x177401b804f0172 0x13400d802d0062 0x1a00dc00b0b6a)))) (q (q (q (w 0x3a7448e402d8086 0x7419681350eba 0xe642578025001a 0x2c016801b12ce) (w 0x5401240318002 0x161c0dc875910fa 0x1c8c2d88027068e 0x56000800b0e0a)) (q (w 0xc400a80b912c1 0x14016801b0d2e 0x5a003c007004e 0x35a200ac6c1039e) (w 0x291c5d985ab1026 0x26fc519803914ce 0x340b98535184a 0x220c0988399087a))) (q (q (w 0x2f5c33a83f9002a 0x4043828c0f0972 0x1ba417e8697068e 0x4005801b011a) (w 0x267c39d85e8802b 0x1b043318bb103a2 0x5e1a381010416 0x6c00b8015005d)) (q (w 0x1a5c29880010016 0x1400d80070aaa 0x1ad45d94015804e 0x291c32f82f5041e) (w 0x5e00083470202 0x162c0228e870f95 0x12e454b8675002e 0xd1c0808c0f18de)))))) (q (q (q (q (q (w 0xbf40578a650d2e 0x14ea00bc08d0dd2 0x157c1ea85c90d32 0xd345e289bf0c46) (w 0x404585816d04e6 0x1ba417e8a65068e 0xea012c001011a 0xcb429a81350fca)) (q (w 0xac001800d09de 0xe64223897710fe 0x400586e90262 0x5c01281bd0f4e) (w 0x1774005801b0b6a 0x6c0038555002a 0x176a006c027000a 0x2f5c1fc85d70082))) (q (q (w 0x13f200ac03f0d2e 0x14542b9864f0022 0x54035850501ce 0x23434b8531028e) (w 0x1400d80070032 0x2cca008c00d004e 0x176429a86310d4a 0x2f5c33a83f9087a)) (q (w 0xfc046800b0972 0x39c28a40158002 0x5403585050092 0x6c00c80110b62) (w 0x340138005000e 0x117448c876c800f 0x1ba45ca87e508e2 0xd1c0808272801b)))) (q (q (q (w 0x2a2008c0010416 0x324264802909c6 0x2c2c0dc888b0006 0x25f409881350022) (w 0x7a2008c001088e 0x13242718035160e 0x5cc0018c490192 0x4422b888b0612)) (q (w 0xe64223897d0262 0x11c4cb40118002 0x25b400285b50022 0x399a008c007004e) (w 0x1ba430286630eb2 0x41cc87050e46 0x2bc436a8342802b 0x544da809303ee))) (q (q (w 0x1400585dd0a62 0x111c4be813112da 0x1c1cc8011135a 0x69c5f340158002) (w 0x91c0e2865d0332 0x62c2ac832d160e 0x1d64257801d087a 0x2c09887050e46)) (q (w 0x16c41cc84470022 0x40038015132e 0x62c3698e0c8023 0x160c0fb85f10686) (w 0x444da83c50126 0x4c41cc8015132e 0x1d8c003c001000e 0x453840118002))))) (q (q (q (q (w 0x4f2008c011002b 0x5343cb80210096 0x4040058535008a 0x5e00084af125a) (w 0x299432f85610019 0x5a006c001011a 0x29945858af501e2 0x53c492800d011a)) (q (w 0x2c2da8101125a 0x5c2c7876c802f 0x3429a84ef07f2 0x53c49681010b6a) (w 0x409889250016 0x18c40fa8ad6801b 0x14d41f18b950152 0x32421e858104d6))) (q (q (w 0x1d6443b83f90006 0x3434b855517ae 0x1c8c38281310732 0x140a78925011a) (w 0x1c0058011124e 0x29c400084470002 0x29c449940038002 0xe00080070006)) (q (w 0x4c25780ff0315 0xc28380e70002 0x16000833e8007 0xe22003c0010261) (w 0x418e400b8002 0x4600084ae801b 0xe62009c0011375 0x401940178002)))) (q (q (q (w 0x7600086288037 0x83a012c001013d 0x40f340278002 0xae00087f08053) (w 0x25f2000c0010ec5 0x2a41ee402d80d6 0x3404c82eb002e 0xf400b8029000a)) (q (w 0x82c2354005800e 0x1fa4005826d1166 0x18fc519872f0882 0x1f9458f8609003a) (w 0x227c29a8a47172a 0x3c01286e90026 0x5244538009002e 0xc00d80030056))) (q (q (w 0x1c00a8000800f 0x600180050036 0xcb4005869112e9 0xf6c3ad81350fbe) (w 0x309403680210046 0x1f9413f801d004e 0x15640c586e9148e 0x44009897f0a6a)) (q (w 0x25dc49e8017001e 0x400181491142 0x544934007800a 0x22b2000c001000e) (w 0x18c00040078292 0x2601f803c8003 0x26040a4801b1161 0x7c00280010006)))))))) (q (q (w 0x52400d88aa8017 0xc002800b12f6 0x40a488b08017 0x2e031800a801b) (w 0xc000801b0059 0x64003400f800a 0x1e031800f001a 0xc1a000c0010011)) (q (w 0x1c0f6800b0d2e 0x80050006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h44 h52 h58 h59 h64 h78 h79 h92 h96 h100 h106 h107 h122 h123 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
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
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R u1 Z3 1),(R u1 Z3 1)⟩,Z934,(R Z1737 u42 42),Z2675⟩,⟨⟨Z154,Z3910,Z154,Z154⟩,(R u85 Z1066 85),(R u37 Z1960 37),Z2839⟩,⟨⟨(R u65 Z437 65),Z4030,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1224,(R (R u107 (R Z2220 u105 105) 107) u123 123),(R u121 Z3150 121)⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4140,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,Z1496,(R u107 (R u79 Z2426 79) 107),Z3388⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3696,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z969,(R Z1814 u100 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z191 u100 100),Z3931,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1107 85),Z2009,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u106 Z495 106),Z4051,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u121 Z1274 121),(R u37 Z2287 37),(R Z3210 u122 122)⟩,⟨⟨(R u78 Z722 78),Z4156,(R u78 Z722 78),(R u78 Z722 78)⟩,(R u96 (R u78 Z1542 78) 96),(R Z2483 u80 80),Z3469⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3757,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 (R Z1888 u5 5) 37),Z2771⟩,⟨⟨(R u79 Z331 79),Z3990,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1154 u151 151),Z2033,Z2910⟩,⟨⟨Z541,Z4087,Z541,Z541⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2355 u14 14) u42 42),(R u96 Z3294 96)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u96 (R u79 Z1587 79) 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3517⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3824,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1041 u92 92),(R u37 Z1911 37),Z2806⟩,⟨⟨Z385,Z4010,Z385,Z385⟩,Z1195,(R u106 Z2154 106),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z566,(R Z4105 u100 100),Z566,Z566⟩,(R (R Z1391 u92 92) u123 123),Z2385,Z3321⟩,⟨Z904,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2607,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3649,(R u1 Z10 1),(R u1 Z10 1)⟩,Z944,(R Z1761 u100 100),Z2682⟩,⟨⟨Z159,Z3914,Z159,Z159⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1972 37),Z2849⟩,⟨⟨(R u65 Z449 65),Z4036,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 Z1228 96),(R u107 (R u106 Z2253 106) 107),Z3167⟩,⟨⟨(R u78 Z654 78),Z4144,(R u78 Z654 78),(R u78 Z654 78)⟩,(R (R Z1521 u14 14) u32 32),Z2437,Z3417⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3704,(R u1 Z39 1),(R u1 Z39 1)⟩,Z979,Z1831,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z3935,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,(R u85 Z1112 85),Z2020,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u106 Z500 106),Z4057,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1288,(R u101 Z2304 101),Z3227⟩,⟨⟨(R u79 Z764 79),Z4160,(R u79 Z764 79),(R u79 Z764 79)⟩,(R u78 Z1546 78),(R Z2487 u80 80),Z3475⟩⟩,⟨⟨⟨Z87,Z3773,Z87,Z87⟩,Z1018,(R u101 Z1892 101),Z2790⟩,⟨⟨(R u79 Z335 79),(R Z3994 u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1159 85),Z2047,(R u57 Z2925 57)⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z4091,(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,Z1353,(R u106 Z2361 106),(R u96 Z3300 96)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1592,Z2571,Z3524⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1048 21),(R u101 Z1932 101),Z2814⟩,⟨⟨(R Z403 u80 80),Z4015,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1208 u32 32),(R (R u106 (R Z2164 u105 105) 106) u122 122),(R u57 Z3106 57)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z4109 u100 100),(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,(R u21 Z1449 21),(R u107 Z2409 107),Z3326⟩,⟨Z921,Z1659,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R u65 Z19 65),(R u65 Z19 65)⟩,Z954,(R Z1786 u43 43),Z2691⟩,⟨⟨Z172,Z3920,Z172,Z172⟩,(R u21 Z1080 21),(R u101 Z1987 101),Z2855⟩,⟨⟨Z473,Z4042,Z473,Z473⟩,(R u57 Z1242 57),(R u106 Z2261 106),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨(R u78 Z705 78),Z4148,(R u78 Z705 78),(R u78 Z705 78)⟩,(R u96 Z1530 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3425⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3746,(R u1 Z45 1),(R u1 Z45 1)⟩,Z983,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2753⟩,⟨⟨(R u78 Z288 78),Z3939,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u21 Z1131 21),Z2024,Z2896⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4061,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2317 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨⟨(R (R u79 Z772 79) u80 80),Z4164,(R (R u79 Z772 79) u80 80),(R (R u79 Z772 79) u80 80)⟩,(R (R Z1574 u15 15) u32 32),(R u121 Z2516 121),Z3495⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1028,(R u101 Z1898 101),Z2794⟩,⟨⟨Z353,Z4002,Z353,Z353⟩,(R u85 Z1170 85),Z2057,(R u121 Z2939 121)⟩,⟨⟨(R u79 Z550 79),Z4095,(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u106 Z2367 106),Z3307⟩,⟨Z883,(R u79 Z1598 79),Z2586,Z3547⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3899,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1053 21),(R u101 Z1936 101),Z2826⟩,⟨⟨(R u1 Z408 1),Z4020,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u96 Z1216 96),(R (R u106 Z2169 106) u122 122),(R u57 Z3118 57)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4113 u100 100),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,(R u21 Z1458 21),(R u107 Z2414 107),Z3357⟩,⟨Z925,(R u37 (R u1 Z1678 1) 37),Z2630,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3689,(R u65 Z26 65),(R u65 Z26 65)⟩,Z959,(R u107 Z1808 107),(R Z2697 u100 100)⟩,⟨⟨Z179,Z3924,Z179,Z179⟩,(R u21 Z1085 21),(R u101 Z1997 101),Z2862⟩,⟨⟨Z488,Z4046,Z488,Z488⟩,Z1256,(R u37 Z2278 37),(R Z3205 u122 122)⟩,⟨⟨(R (R u78 Z718 78) u80 80),Z4152,(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,(R u96 (R u78 Z1538 78) 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3443⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3753,(R u65 Z64 65),(R u65 Z64 65)⟩,Z992,(R u37 Z1878 37),Z2767⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z3984,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u21 Z1141 21),Z2028,Z2906⟩,⟨⟨Z520,(R Z4079 u100 100),Z520,Z520⟩,Z1319,Z2343,(R Z3260 u123 123)⟩,⟨Z795,(R u96 Z1583 96),Z2548,Z3501⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3820,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1037 u92 92),(R u37 Z1906 37),Z2798⟩,⟨⟨(R Z375 u136 136),Z4006,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1188,(R Z2062 u100 100),Z3052⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z4099,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,Z1381,(R u106 (R u78 Z2373 78) 106),Z3311⟩,⟨Z898,(R u96 Z1641 96),(R Z2592 u122 122),Z3553⟩⟩,⟨⟨⟨Z148,Z3904,Z148,Z148⟩,(R u85 Z1061 85),(R u101 Z1940 101),Z2830⟩,⟨⟨(R u1 Z420 1),Z4026,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1220,(R u107 Z2214 107),(R u121 Z3137 121)⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4136,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,(R u85 Z1475 85),(R u107 Z2420 107),Z3378⟩,⟨Z930,Z1712,(R Z2644 u123 123),Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R u1 Z5 1),(R u1 Z5 1)⟩,Z936,(R u106 Z1755 106),Z2677⟩,⟨⟨Z155,Z3911,Z155,Z155⟩,(R u85 Z1068 85),(R u37 Z1961 37),Z2840⟩,⟨⟨(R u65 Z440 65),Z4032,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 Z1225 96),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3155⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4141,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,Z1500,(R u107 (R u79 Z2427 79) 107),Z3412⟩⟩,⟨⟨⟨Z35,Z3697,Z35,Z35⟩,Z970,Z1819,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z192 u100 100),Z3932,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1108 85),Z2011,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u78 Z496 78),Z4052,(R u78 Z496 78),(R u78 Z496 78)⟩,(R u121 Z1277 121),(R u37 Z2290 37),Z3211⟩,⟨⟨(R (R u78 Z723 78) u80 80),Z4157,(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,(R u78 Z1543 78),(R Z2484 u80 80),Z3470⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1889 101),Z2776⟩,⟨⟨Z332,Z3991,Z332,Z332⟩,(R u85 Z1156 85),Z2034,Z2911⟩,⟨⟨(R u107 Z542 107),Z4088,(R u107 Z542 107),(R u107 Z542 107)⟩,(R Z1339 u122 122),(R u106 Z2356 106),Z3296⟩,⟨(R u21 (R u1 Z842 1) 21),(R u96 Z1588 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3519⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3825,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1044 21),(R u37 Z1913 37),Z2811⟩,⟨⟨(R Z400 u80 80),Z4012,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1201,(R u106 Z2156 106),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z567,(R Z4106 u100 100),Z567,Z567⟩,(R (R Z1392 u92 92) u123 123),Z2390,Z3322⟩,⟨Z906,(R u96 (R Z1656 u80 80) 96),Z2610,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3651,(R u1 Z11 1),(R u1 Z11 1)⟩,Z945,Z1765,Z2684⟩,⟨⟨Z160,Z3915,Z160,Z160⟩,Z1076,(R Z1983 u167 167),Z2850⟩,⟨⟨(R Z455 u105 105),Z4037,(R Z455 u105 105),(R Z455 u105 105)⟩,Z1231,(R u107 Z2255 107),Z3168⟩,⟨⟨(R u79 Z656 79),Z4145,(R u79 Z656 79),(R u79 Z656 79)⟩,(R (R Z1524 u14 14) u32 32),Z2439,Z3418⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3706,(R u1 Z41 1),(R u1 Z41 1)⟩,Z980,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z3936,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1128,Z2021,Z2887⟩,⟨⟨(R u106 Z501 106),Z4058,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1293,(R u101 Z2310 101),Z3231⟩,⟨⟨(R u79 Z765 79),Z4161,(R u79 Z765 79),(R u79 Z765 79)⟩,Z1553,Z2488,Z3488⟩⟩,⟨⟨⟨Z88,Z3774,Z88,Z88⟩,Z1019,(R u101 Z1894 101),Z2791⟩,⟨⟨(R u79 Z343 79),Z3999,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1166 85),Z2051,(R u57 Z2926 57)⟩,⟨⟨Z546,Z4092,Z546,Z546⟩,Z1355,(R u106 (R u78 Z2362 78) 106),(R u96 Z3303 96)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u79 Z1595 79),Z2577,Z3525⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3872,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1049 21),(R u101 Z1933 101),Z2815⟩,⟨⟨(R Z404 u80 80),Z4016,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u96 Z1213 96),(R (R u106 (R Z2166 u105 105) 106) u122 122),(R u57 Z3111 57)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z4110 u100 100),(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R u21 Z1452 21),Z2411,Z3327⟩,⟨Z922,(R u37 (R u1 Z1666 1) 37),(R (R Z2617 u52 52) u179 179),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R u65 Z21 65),(R u65 Z21 65)⟩,Z956,(R Z1787 u43 43),(R Z2694 u100 100)⟩,⟨⟨Z173,Z3921,Z173,Z173⟩,(R u21 Z1081 21),(R u101 Z1988 101),Z2856⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4043,(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,(R u57 Z1245 57),(R u106 Z2262 106),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨(R u78 Z706 78),Z4149,(R u78 Z706 78),(R u78 Z706 78)⟩,Z1533,(R (R Z2457 u44 44) u176 176),Z3427⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3749,(R Z61 u130 130),(R Z61 u130 130)⟩,Z985,(R u37 Z1873 37),Z2764⟩,⟨⟨(R u78 Z290 78),Z3981,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u21 Z1132 21),Z2025,Z2899⟩,⟨⟨(R u106 Z505 106),Z4062,(R u106 Z505 106),(R u106 Z505 106)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2325 u105 105),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨(R (R u79 Z773 79) u80 80),Z4165,(R (R u79 Z773 79) u80 80),(R (R u79 Z773 79) u80 80)⟩,(R (R Z1577 u15 15) u32 32),Z2537,Z3496⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1031,(R u101 Z1901 101),Z2795⟩,⟨⟨Z367,Z4003,Z367,Z367⟩,(R u85 Z1171 85),(R Z2058 u100 100),(R u121 Z2941 121)⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z4096,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u106 (R u78 Z2368 78) 106),(R u96 Z3308 96)⟩,⟨Z894,(R u79 Z1599 79),(R Z2588 u122 122),Z3548⟩⟩,⟨⟨⟨Z139,Z3900,Z139,Z139⟩,(R u21 Z1057 21),(R u101 Z1937 101),Z2827⟩,⟨⟨(R u1 Z411 1),Z4021,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u96 Z1217 96),(R u107 Z2201 107),(R u57 Z3124 57)⟩,⟨⟨(R Z613 u80 80),Z4133,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u21 Z1461 21),(R u107 (R u79 Z2415 79) 107),Z3372⟩,⟨Z926,(R u101 (R u65 Z1692 65) 101),Z2639,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3690,(R u65 Z27 65),(R u65 Z27 65)⟩,Z962,(R u107 Z1809 107),(R Z2698 u100 100)⟩,⟨⟨Z181,Z3926,Z181,Z181⟩,(R u85 Z1103 85),(R u101 Z1998 101),Z2863⟩,⟨⟨(R u106 Z489 106),Z4047,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u121 Z1265 121),(R u37 Z2281 37),(R Z3206 u122 122)⟩,⟨⟨(R (R u78 Z719 78) u80 80),Z4153,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,(R u96 Z1539 96),Z2472,Z3445⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3754,(R u65 Z65 65),(R u65 Z65 65)⟩,Z995,(R u37 Z1879 37),Z2768⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z3985,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u21 Z1142 21),Z2029,Z2907⟩,⟨⟨(R (R Z534 u15 15) u43 43),(R Z4080 u100 100),(R (R Z534 u15 15) u43 43),(R (R Z534 u15 15) u43 43)⟩,Z1331,(R (R Z2351 u14 14) u42 42),(R Z3262 u123 123)⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u96 Z1584 96),Z2551,Z3503⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3821,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1038,(R u37 Z1907 37),Z2802⟩,⟨⟨(R Z376 u136 136),Z4007,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1189,(R Z2063 u100 100),Z3095⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z4100,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,Z1384,(R u106 (R u78 Z2374 78) 106),Z3317⟩,⟨Z899,(R u96 Z1647 96),(R Z2593 u122 122),Z3555⟩⟩,⟨⟨⟨Z149,Z3905,Z149,Z149⟩,(R u85 Z1062 85),(R u101 Z1941 101),Z2832⟩,⟨⟨(R u1 Z421 1),Z4027,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1221,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R u121 Z3138 121)⟩,⟨⟨Z618,Z4137,Z618,Z618⟩,(R u85 Z1482 85),(R u107 (R u79 Z2421 79) 107),Z3382⟩,⟨Z931,Z1724,(R Z2645 u123 123),Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R u1 Z6 1),(R u1 Z6 1)⟩,Z941,(R u106 Z1756 106),Z2678⟩,⟨⟨Z156,Z3912,Z156,Z156⟩,(R u85 Z1069 85),(R u37 Z1969 37),Z2841⟩,⟨⟨(R u65 Z443 65),Z4033,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1226 96),(R u107 (R u106 Z2250 106) 107),Z3158⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4142,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,Z1507,(R u79 Z2428 79),Z3413⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3701,(R u1 Z37 1),(R u1 Z37 1)⟩,Z971,Z1822,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z193 u100 100),Z3933,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1109 85),Z2016,(R (R Z2882 u52 52) u184 184)⟩,⟨⟨(R u106 (R u78 Z498 78) 106),(R Z4053 u100 100),(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,(R u121 Z1280 121),(R u37 Z2291 37),Z3225⟩,⟨⟨(R u79 Z761 79),Z4158,(R u79 Z761 79),(R u79 Z761 79)⟩,Z1544,(R Z2485 u80 80),Z3472⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1890 101),Z2777⟩,⟨⟨Z333,Z3992,Z333,Z333⟩,(R u85 Z1157 85),Z2045,(R u57 Z2923 57)⟩,⟨⟨(R u79 Z543 79),Z4089,(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R Z1340 u92 92) u122 122),Z2358,(R u96 Z3297 96)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u96 (R u79 Z1589 79) 96),(R (R Z2566 u58 58) u178 178),Z3521⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1045 21),(R u37 Z1914 37),Z2812⟩,⟨⟨(R Z401 u80 80),Z4013,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1203 u32 32),(R u106 Z2158 106),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z570,(R Z4107 u100 100),Z570,Z570⟩,(R Z1393 u123 123),(R (R Z2404 u15 15) u43 43),Z3323⟩,⟨Z908,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2613,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R u1 Z15 1),(R u1 Z15 1)⟩,Z946,Z1771,Z2686⟩,⟨⟨Z161,Z3916,Z161,Z161⟩,(R u21 Z1077 21),(R u101 Z1985 101),Z2851⟩,⟨⟨Z459,(R Z4038 u100 100),Z459,Z459⟩,Z1235,(R u107 Z2256 107),Z3178⟩,⟨⟨(R u79 Z657 79),Z4146,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u96 Z1527 96),Z2444,Z3422⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3742,(R u1 Z43 1),(R u1 Z43 1)⟩,Z981,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u78 Z284 78),Z3937,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1129,Z2022,Z2892⟩,⟨⟨(R u78 Z502 78),Z4059,(R u78 Z502 78),(R u78 Z502 78)⟩,Z1296,(R u101 Z2311 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨(R u79 Z766 79),Z4162,(R u79 Z766 79),(R u79 Z766 79)⟩,Z1566,(R u57 Z2490 57),Z3489⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3810,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1021,(R u101 Z1895 101),Z2792⟩,⟨⟨(R u79 Z346 79),Z4000,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1167 85),Z2052,(R u57 Z2927 57)⟩,⟨⟨(R u107 Z547 107),Z4093,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1358,(R u78 Z2365 78),(R u96 Z3305 96)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u79 Z1596 79),Z2579,Z3545⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3895,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1050 21),(R u101 Z1934 101),Z2823⟩,⟨⟨(R Z405 u80 80),Z4017,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1214,(R (R u106 (R Z2167 u105 105) 106) u122 122),(R u57 Z3112 57)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z4111 u100 100),(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,(R u21 Z1455 21),(R u79 Z2412 79),Z3328⟩,⟨Z923,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R u65 Z22 65),(R u65 Z22 65)⟩,Z957,(R Z1789 u43 43),Z2695⟩,⟨⟨Z175,Z3922,Z175,Z175⟩,(R u21 Z1082 21),(R u101 Z1995 101),Z2858⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z4044,(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,(R u57 Z1248 57),(R u106 Z2265 106),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R u78 Z707 78),Z4150,(R u78 Z707 78),(R u78 Z707 78)⟩,(R u78 Z1536 78),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3428⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3750,(R u65 Z62 65),(R u65 Z62 65)⟩,Z989,(R u37 Z1874 37),Z2765⟩,⟨⟨(R u78 Z291 78),Z3982,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u21 Z1133 21),Z2026,Z2902⟩,⟨⟨Z512,Z4063,Z512,Z512⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2329,(R Z3258 u123 123)⟩,⟨⟨(R (R u79 Z774 79) u80 80),Z4166,(R (R u79 Z774 79) u80 80),(R (R u79 Z774 79) u80 80)⟩,(R u96 Z1580 96),Z2541,Z3498⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3817,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1034,(R u101 (R Z1904 u69 69) 101),Z2796⟩,⟨⟨Z370,Z4004,Z370,Z370⟩,Z1180,(R Z2059 u100 100),(R u121 Z2943 121)⟩,⟨⟨(R u107 Z554 107),Z4097,(R u107 Z554 107),(R u107 Z554 107)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u78 Z2370 78),(R u96 Z3309 96)⟩,⟨Z896,(R u96 Z1634 96),(R Z2589 u122 122),Z3550⟩⟩,⟨⟨⟨Z141,Z3901,Z141,Z141⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1938 101),Z2828⟩,⟨⟨(R u1 Z414 1),(R Z4022 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1218,(R u107 Z2203 107),Z3129⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4134,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,(R u21 Z1462 21),(R u79 Z2417 79),Z3373⟩,⟨Z927,(R u101 (R u65 Z1698 65) 101),(R Z2641 u123 123),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3691,(R u65 Z31 65),(R u65 Z31 65)⟩,Z967,Z1810,(R Z2699 u100 100)⟩,⟨⟨Z184,Z3927,Z184,Z184⟩,(R u85 Z1104 85),(R u101 Z1999 101),Z2869⟩,⟨⟨(R u78 Z491 78),Z4048,(R u78 Z491 78),(R u78 Z491 78)⟩,(R u121 Z1268 121),(R u37 Z2284 37),(R Z3207 u122 122)⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4154,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,(R u96 (R u78 Z1540 78) 96),Z2475,Z3446⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3755,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1001,(R u37 Z1882 37),Z2769⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z3986,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,(R u21 Z1143 21),Z2030,Z2908⟩,⟨⟨(R (R Z538 u15 15) u43 43),Z4085,(R (R Z538 u15 15) u43 43),(R (R Z538 u15 15) u43 43)⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2352 u14 14) u42 42),(R Z3263 u123 123)⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u96 (R u79 Z1585 79) 96),Z2560,Z3505⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3822,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1039 u92 92),(R u37 Z1908 37),Z2803⟩,⟨⟨(R Z379 u136 136),Z4008,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1192,(R u57 Z2083 57),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u107 Z558 107),Z4101,(R u107 Z558 107),(R u107 Z558 107)⟩,(R (R Z1389 u92 92) u123 123),(R u78 Z2375 78),Z3318⟩,⟨Z901,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2594,Z3557⟩⟩,⟨⟨⟨Z150,(R Z3906 u100 100),Z150,Z150⟩,(R u85 Z1064 85),Z1958,Z2837⟩,⟨⟨(R Z429 u137 137),Z4028,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u96 Z1222 96),(R u107 (R Z2218 u105 105) 107),(R u121 Z3143 121)⟩,⟨⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z4138,(R (R (R Z639 u5 5) u14 14) u15 15),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,(R u85 Z1490 85),(R u79 Z2424 79),Z3384⟩,⟨Z932,Z1728,(R Z2646 u123 123),Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3645,(R u1 Z9 1),(R u1 Z9 1)⟩,Z943,(R u106 Z1758 106),Z2680⟩,⟨⟨Z158,Z3913,Z158,Z158⟩,(R u85 Z1073 85),(R u37 Z1970 37),Z2842⟩,⟨⟨(R u65 Z446 65),Z4034,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1227,(R u107 (R u106 Z2252 106) 107),Z3166⟩,⟨⟨(R u78 Z651 78),Z4143,(R u78 Z651 78),(R u78 Z651 78)⟩,Z1518,Z2435,Z3415⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3703,(R u1 Z38 1),(R u1 Z38 1)⟩,Z972,Z1825,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R (R Z268 u5 5) u14 14),Z3934,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,(R u85 Z1111 85),Z2019,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z499,Z4056,Z499,Z499⟩,Z1282,(R Z2299 u173 173),Z3226⟩,⟨⟨(R u79 Z762 79),Z4159,(R u79 Z762 79),(R u79 Z762 79)⟩,(R u78 Z1545 78),(R Z2486 u80 80),Z3473⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3769,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1016,(R u101 Z1891 101),Z2778⟩,⟨⟨(R u79 Z334 79),(R Z3993 u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1158 85),Z2046,(R u57 Z2924 57)⟩,⟨⟨(R u79 Z544 79),Z4090,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1341,(R u78 Z2359 78),(R u96 Z3299 96)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u79 Z1591 79),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3522⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1046 21),(R Z1931 u166 166),Z2813⟩,⟨⟨Z402,Z4014,Z402,Z402⟩,(R Z1206 u32 32),(R u106 Z2161 106),Z3105⟩,⟨⟨Z576,(R Z4108 u100 100),Z576,Z576⟩,Z1447,(R (R Z2408 u15 15) u43 43),Z3325⟩,⟨Z920,(R u96 (R (R Z1658 u80 80) u92 92) 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3603⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3663,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z953,Z1775,Z2688⟩,⟨⟨Z164,Z3917,Z164,Z164⟩,(R u21 Z1078 21),(R u101 Z1986 101),Z2854⟩,⟨⟨Z462,Z4041,Z462,Z462⟩,(R u57 Z1239 57),(R u107 Z2259 107),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u78 Z702 78),Z4147,(R u78 Z702 78),(R u78 Z702 78)⟩,(R u96 (R u78 Z1529 78) 96),Z2450,Z3424⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3743,(R u1 Z44 1),(R u1 Z44 1)⟩,Z982,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u78 Z287 78),Z3938,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u21 Z1130 21),Z2023,Z2893⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4060,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,Z1305,(R u101 Z2316 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨(R (R u79 Z771 79) u80 80),Z4163,(R (R u79 Z771 79) u80 80),(R (R u79 Z771 79) u80 80)⟩,Z1571,Z2511,Z3491⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3811,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1022,(R u101 Z1896 101),Z2793⟩,⟨⟨(R Z349 u69 69),Z4001,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1168 85),Z2053,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u107 Z548 107),Z4094,(R u107 Z548 107),(R u107 Z548 107)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u106 Z2366 106),(R u96 Z3306 96)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1597,Z2583,Z3546⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3898,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1052 21),(R u101 Z1935 101),Z2824⟩,⟨⟨Z406,Z4018,Z406,Z406⟩,Z1215,(R (R u106 (R Z2168 u105 105) 106) u122 122),(R u57 Z3117 57)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z4112 u100 100),(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,(R u21 Z1456 21),(R u107 Z2413 107),Z3353⟩,⟨Z924,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,Z958,(R Z1791 u43 43),(R Z2696 u100 100)⟩,⟨⟨Z178,Z3923,Z178,Z178⟩,(R u21 Z1083 21),(R u101 Z1996 101),Z2859⟩,⟨⟨(R u78 Z486 78),Z4045,(R u78 Z486 78),(R u78 Z486 78)⟩,(R u57 Z1251 57),Z2276,Z3186⟩,⟨⟨(R u78 Z715 78),Z4151,(R u78 Z715 78),(R u78 Z715 78)⟩,(R u96 Z1537 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3430⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3752,(R u65 Z63 65),(R u65 Z63 65)⟩,Z990,(R u37 Z1875 37),Z2766⟩,⟨⟨(R Z296 u69 69),Z3983,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1140 21),Z2027,Z2903⟩,⟨⟨Z515,Z4064,Z515,Z515⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2332,(R Z3259 u123 123)⟩,⟨⟨(R (R u79 Z775 79) u80 80),Z4167,(R (R u79 Z775 79) u80 80),(R (R u79 Z775 79) u80 80)⟩,(R u96 (R u79 Z1582 79) 96),Z2547,Z3500⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3818,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1036 u92 92),Z1905,Z2797⟩,⟨⟨Z373,Z4005,Z373,Z373⟩,Z1182,(R Z2060 u100 100),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123)⟩,⟨⟨(R u79 Z555 79),Z4098,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1379,(R u106 Z2372 106),(R u96 Z3310 96)⟩,⟨Z897,(R u96 Z1636 96),(R Z2591 u122 122),Z3551⟩⟩,⟨⟨⟨Z146,Z3902,Z146,Z146⟩,(R u85 Z1060 85),(R u101 Z1939 101),Z2829⟩,⟨⟨(R u1 Z415 1),Z4025,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u96 Z1219 96),(R u107 Z2205 107),(R u121 Z3132 121)⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4135,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,(R Z1470 u157 157),(R u79 Z2418 79),Z3376⟩,⟨Z929,(R u101 (R u65 Z1704 65) 101),(R Z2642 u123 123),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3694,(R u65 Z32 65),(R u65 Z32 65)⟩,Z968,(R u107 Z1811 107),Z2700⟩,⟨⟨(R Z189 u100 100),(R Z3928 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1106 85),(R u101 Z2000 101),Z2875⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4049,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,(R u121 Z1271 121),(R u37 Z2285 37),(R Z3209 u122 122)⟩,⟨⟨(R (R u78 Z721 78) u80 80),Z4155,(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,(R u96 Z1541 96),Z2482,Z3447⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1885 37),Z2770⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3989,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1144 21),Z2031,Z2909⟩,⟨⟨(R u79 Z539 79),Z4086,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R Z1337 u92 92) u122 122),(R (R Z2354 u14 14) u42 42),Z3292⟩,⟨Z830,(R u96 Z1586 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3506⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3823,(R Z113 u131 131),(R Z113 u131 131)⟩,(R Z1040 u92 92),(R u37 Z1910 37),Z2804⟩,⟨⟨Z382,Z4009,Z382,Z382⟩,Z1194,(R (R Z2086 u42 42) u43 43),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z565,Z4102,Z565,Z565⟩,(R (R Z1390 u92 92) u123 123),Z2382,Z3319⟩,⟨Z903,(R u96 (R Z1654 u92 92) 96),Z2606,Z3598⟩⟩,⟨⟨⟨Z151,Z3909,Z151,Z151⟩,(R u85 Z1065 85),(R u37 Z1959 37),Z2838⟩,⟨⟨(R u65 Z434 65),Z4029,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 Z1223 96),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R u121 Z3144 121)⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z4139,(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,(R u85 Z1493 85),(R u107 Z2425 107),Z3385⟩,⟨Z933,(R Z1734 u42 42),Z2674,Z3639⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
