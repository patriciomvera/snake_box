import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s2666490 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1966115) (lf 548869) (lf 548869)) (lf 1450033) (lf 14430150867) (lf 136904768684216)) (node (node (lf 1187857) (lf 14363033684) (lf 1187857) (lf 1187857)) (lf 136351858458792) (lf 53332555767885) (lf 3490077)) (node (lf 123708011454623) (lf 106115691389105) (lf 1603340847750594596) (lf 3227987)) (node (lf 128105521225897) (lf 1925325) (lf 132507057627309) (lf 3408255))) (node (node (node (lf 4630585349) (lf 15771959336) (lf 4630585349) (lf 4630585349)) (lf 106114751766673) (lf 121510330671253) (lf 14020088513050138345532)) (node (node (lf 1220629) (lf 16913186940) (lf 1220629) (lf 1220629)) (lf 12550824091) (lf 139103053717709) (lf 3244331)) (node (lf 29139809902597) (lf 680003) (lf 1612349146651181126) (lf 3490145)) (node (lf 1532077) (lf 7315496973) (lf 1080995317913600174) (lf 125353990062096))) (node (node (node (lf 13355786375) (lf 138550545711156) (lf 13355786375) (lf 13355786375)) (lf 12550824083) (lf 136904298930391) (lf 210014908956734)) (node (node (lf 172041) (lf 16108011622) (lf 172041) (lf 172041)) (lf 68723570810925) (lf 1008928926708908190) (lf 3424567)) (node (lf 8412526040113757855906) (lf 125908377182341) (lf 136905372803303) (lf 3178861)) (node (lf 7315234829) (lf 7449731143) (lf 1007667) (lf 15033679968))) (node (node (node (lf 92368171745412) (lf 1753283) (lf 92368171745412) (lf 92368171745412)) (lf 101716973625493) (lf 14967087323) (lf 3383707)) (node (lf 1279072873453092876) (lf 532543) (lf 123709622460577) (lf 3227975)) (node (lf 26940786663461) (lf 5436383241) (lf 1958123) (lf 3408249)) (node (lf 4228243495) (lf 6510223437) (lf 16712130791) (lf 1335363)))) (node (node (node (node (lf 1335429) (lf 16912449571) (lf 1335429) (lf 1335429)) (lf 26941055115281) (lf 14430134419) (lf 8389615675)) (node (node (lf 10035389090457605734408) (lf 14227955796) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 4094124083) (lf 6510321741) (lf 3309861)) (node (lf 1335331) (lf 106115557171361) (lf 130307497681061) (lf 3424597)) (node (lf 8560081976655523119240) (lf 1794243) (lf 8855504637150434525356) (lf 3539327))) (node (node (node (lf 9463472261) (lf 105565196386356) (lf 9463472261) (lf 9463472261)) (lf 132504104607913) (lf 990909030104334484) (lf 139105067180221)) (node (node (lf 3556941829) (lf 15772418144) (lf 3556941829) (lf 3556941829)) (lf 4362575931) (lf 1135030266232471756) (lf 3178801)) (node (lf 55528894275589) (lf 1728707) (lf 128108608413863) (lf 3375461)) (node (lf 1925295) (lf 15906513101) (lf 132507191877809) (lf 16107307024))) (node (node (node (lf 891803995215036551) (lf 14362869824) (lf 891803995215036551) (lf 891803995215036551)) (lf 33538661720085) (lf 136354476007638) (lf 3187075)) (node (node (lf 155037179789339) (lf 1966315) (lf 155037179789339) (lf 155037179789339)) (lf 139101174472891) (lf 1585320401457348688) (lf 3391803)) (node (lf 3154452519) (lf 1026937276495052932) (lf 132506789388457) (lf 3342701)) (node (lf 15906250925) (lf 16040730831) (lf 1666398938913718322) (lf 1925278))) (node (node (node (lf 112159850864772) (lf 15302418532) (lf 112159850864772) (lf 112159850864772)) (lf 846776247694688404) (lf 14967070931) (lf 3522833)) (node (lf 88521357615247) (lf 106115691405471) (lf 1013431976714698912) (lf 3424585)) (node (lf 1333091880732508196) (lf 180325276237832) (lf 68726792429645) (lf 3506553)) (node (lf 7449600047) (lf 132506252353743) (lf 3080313) (lf 1753123)))) (node (node (node (node (lf 1597575) (lf 11274838056) (lf 1597575) (lf 1597575)) (lf 106114751783081) (lf 1531274456545771588) (lf 16980598971)) (node (node (lf 7674638256168252850316) (lf 138552693194836) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8254873627) (lf 8389369941) (lf 3375401)) (node (lf 811043) (lf 869299194305118384) (lf 1062977070778040516) (lf 3359067)) (node (lf 385069) (lf 5436448837) (lf 7449927759) (lf 92368640737296))) (node (node (node (lf 10000375941) (lf 14362771508) (lf 10000375941) (lf 10000375941)) (lf 8855301943827497320616) (lf 9076798002144061571270) (lf 139104999932092)) (node (node (lf 5704687637) (lf 126459138850916) (lf 5704687637) (lf 5704687637)) (lf 8389107771) (lf 1576312652513886286) (lf 3375413)) (node (lf 99517413531813) (lf 6778626117) (lf 9076870068535266394278) (lf 3506533)) (node (lf 1417261) (lf 15906611405) (lf 1085498367919587536) (lf 1335454))) (node (node (node (lf 73733) (lf 12885778496) (lf 73733) (lf 73733)) (lf 1387137825643986964) (lf 6241869907) (lf 3260675)) (node (node (lf 102265185853586) (lf 16913358972) (lf 102265185853586) (lf 102265185853586)) (lf 139101174472877) (lf 193520556802128) (lf 3440961)) (node (lf 10847144907794660253730) (lf 127008023109831) (lf 1080992019110461608) (lf 3285391)) (node (lf 12684992653) (lf 13893165199) (lf 2023603) (lf 11274616867))) (node (node (node (lf 96216999387271) (lf 1925187) (lf 96216999387271) (lf 96216999387271)) (lf 516135) (lf 9224371956933029675162) (lf 3473689)) (node (lf 855771900802187406) (lf 1581121) (lf 6913040483) (lf 3162443)) (node (lf 1333091880732491784) (lf 647235) (lf 13429720636300764741676) (lf 3375485)) (node (lf 11879702671) (lf 123709085556881) (lf 3080313) (lf 15301640227)))) (node (node (node (node (lf 1089541) (lf 123156577386536) (lf 1089541) (lf 1089541)) (lf 132503030849681) (lf 1531274456545656852) (lf 68726792364093)) (node (node (lf 12013707411) (lf 1753195) (lf 12013707411) (lf 12013707411)) (lf 12685107355) (lf 139103053766869) (lf 3506473)) (node (lf 1859747) (lf 869298094524989600) (lf 1062977070777794724) (lf 3375457)) (node (lf 483375) (lf 6241755205) (lf 132507192058063) (lf 13087408144))) (node (node (node (lf 13221666949) (lf 12080472116) (lf 13221666949) (lf 13221666949)) (lf 3959857203) (lf 1108007568621101254) (lf 8255168575)) (node (node (lf 98966046916740) (lf 136354743648356) (lf 98966046916740) (lf 98966046916740)) (lf 4362575917) (lf 123710025162911) (lf 3506485)) (node (lf 125905424130181) (lf 55531042086981) (lf 9076870067985174806694) (lf 3424615)) (node (lf 4094009381) (lf 5436465223) (lf 1085498367650955440) (lf 1294403))) (node (node (node (lf 335881) (lf 138551351017536) (lf 335881) (lf 335881)) (lf 101716973740181) (lf 8255168603) (lf 3416479)) (node (lf 4093812749) (lf 1564735) (lf 123710025113761) (lf 3547567)) (node (lf 127005338427527) (lf 963883583311200390) (lf 909419) (lf 3359091)) (node (lf 1433647) (lf 8781650092566125265038) (lf 1859795) (lf 12885426211))) (node (node (node (lf 96217938911367) (lf 16643981379) (lf 96217938911367) (lf 96217938911367)) (lf 136901614280873) (lf 6510321755) (lf 3277083)) (node (lf 999903581619609742) (lf 175926223028284) (lf 1876069) (lf 3293515)) (node (lf 101716168335497) (lf 12175328519692063703106) (lf 132507057823949) (lf 3506557)) (node (lf 16040452263) (lf 1080978823360118928) (lf 136905708339416) (lf 876579))))) (node (node (node (node (node (lf 141841429446660) (lf 1966243) (lf 141841429446660) (lf 141841429446660)) (lf 35737416622121) (lf 14698586323) (lf 2056315)) (node (node (lf 44531361882121) (lf 123159530176596) (lf 44531361882121) (lf 44531361882121)) (lf 136352328261800) (lf 68725987057749) (lf 3522845)) (node (lf 123708011454609) (lf 106115691389089) (lf 1603336999258325028) (lf 3277139)) (node (lf 128105521160329) (lf 1695939) (lf 139104127590605) (lf 3441023))) (node (node (node (lf 2483200005) (lf 16107503656) (lf 2483200005) (lf 2483200005)) (lf 132504104607917) (lf 990910679573217476) (lf 14020088513050138345532)) (node (node (lf 172037) (lf 125359358771296) (lf 172037) (lf 172037)) (lf 16845856923) (lf 1008927827197329612) (lf 3309867)) (node (lf 55528894308389) (lf 811075) (lf 1612349146651181094) (lf 3514795)) (node (lf 1925293) (lf 100344827939109294114897932) (lf 1076488969238724782) (lf 126453501706256))) (node (node (node (lf 11208351879) (lf 12885450816) (lf 11208351879) (lf 11208351879)) (lf 837768498751226002) (lf 136904298930389) (lf 210014103650366)) (node (node (lf 18790645768) (lf 136354877866086) (lf 18790645768) (lf 18790645768)) (lf 8389107765) (lf 1843297) (lf 3473719)) (node (lf 8412490009117514285188) (lf 1026937276964839618) (lf 132506789404841) (lf 3195245)) (node (lf 11879686309) (lf 7449862223) (lf 811091) (lf 15302115428))) (node (node (node (lf 1155085) (lf 15033172035) (lf 1155085) (lf 1155085)) (lf 846777897163571364) (lf 14832853203) (lf 3178765)) (node (lf 1279072875734843412) (lf 4362592303) (lf 1013431976714764496) (lf 3342663)) (node (lf 22542605918217) (lf 180325276237892) (lf 1925347) (lf 3424633)) (node (lf 3154436111) (lf 53331750395921) (lf 16712130775) (lf 1597603)))) (node (node (node (node (lf 1597573) (lf 16912769148) (lf 1597573) (lf 1597573)) (lf 35737416572945) (lf 8043744303020015894674) (lf 1007707)) (node (node (lf 88520417992845) (lf 15772319828) (lf 88520417992845) (lf 88520417992845)) (lf 8254890043) (lf 8389402717) (lf 3326245)) (node (lf 303139) (lf 106115557105825) (lf 130307766132933) (lf 3473749)) (node (lf 8560118005452542083208) (lf 1925339) (lf 9298240007368015970476) (lf 10604380176))) (node (node (node (lf 10000343173) (lf 12080144436) (lf 10000343173) (lf 10000343173)) (lf 132503030800529) (lf 990910679573102740) (lf 139104127525053)) (node (node (lf 5704425477) (lf 16107962464) (lf 5704425477) (lf 5704425477)) (lf 68723839311931) (lf 1826911) (lf 3211569)) (node (lf 88253503491431971867082756) (lf 1859779) (lf 127008828350631) (lf 3391845)) (node (lf 1532067) (lf 14832738501) (lf 132507057856721) (lf 136349106503696))) (node (node (node (lf 1122313) (lf 123158187999296) (lf 1122313) (lf 1122313)) (lf 11363464594523139899412) (lf 136354476007636) (lf 3195139)) (node (node (lf 102815008776339) (lf 16643981419) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021045) (lf 193520556818524) (lf 3350935)) (node (lf 56628003282983) (lf 1630279) (lf 136904835899561) (lf 3211631)) (node (lf 12684992677) (lf 14027448463) (lf 2056439) (lf 1966238))) (node (node (node (lf 112161729912964) (lf 15435874371) (lf 112161729912964) (lf 112161729912964)) (lf 846777897163456660) (lf 14967070875) (lf 3375385)) (node (lf 105014166282395) (lf 106115691307167) (lf 1013431976446263456) (lf 3457353)) (node (lf 10920688686960707141640) (lf 180325276221448) (lf 68726792429613) (lf 3539321)) (node (lf 91277957943850287122137102) (lf 123709085573265) (lf 3080313) (lf 1753251)))) (node (node (node (node (lf 1335443) (lf 13087604776) (lf 1335443) (lf 1335443)) (lf 132503030849705) (lf 1531274456545771540) (lf 16846119099)) (node (node (lf 7674638256168252850312) (lf 15034138720) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 94905178124558541550665754) (lf 8389369933) (lf 3408169)) (node (lf 1351843) (lf 869299194305118368) (lf 1062977070778040484) (lf 3211615)) (node (lf 483373) (lf 6241787981) (lf 7449927727) (lf 98965710602256))) (node (node (node (lf 11074117765) (lf 123157382692916) (lf 11074117765) (lf 11074117765)) (lf 8855234388183685070992) (lf 999917878962176198) (lf 1139548160517701820)) (node (node (lf 46732801122309) (lf 15301697636) (lf 46732801122309) (lf 46732801122309)) (lf 35738221977645) (lf 123710025195735) (lf 3391797)) (node (lf 125905692598437) (lf 6778691653) (lf 8781695141208057757862) (lf 3539301)) (node (lf 3288703013) (lf 14832738445) (lf 1085498367919587504) (lf 11275583528))) (node (node (node (lf 2751602697) (lf 15772155968) (lf 2751602697) (lf 2751602697)) (lf 1387141674136010772) (lf 8255152219) (lf 3293443)) (node (node (lf 119857371898002) (lf 16644964472) (lf 119857371898002) (lf 119857371898002)) (lf 139100905971885) (lf 123710025212121) (lf 3473729)) (node (lf 96218610196615) (lf 118211393151111) (lf 1117020816129425576) (lf 3309935)) (node (lf 15906349229) (lf 16040845519) (lf 2056419) (lf 11275624488))) (node (node (node (lf 113809185431687) (lf 1597547) (lf 113809185431687) (lf 113809185431687)) (lf 170428463464486) (lf 1810525) (lf 3490073)) (node (lf 999887088878043278) (lf 35738356260913) (lf 106993846205060452603936802) (lf 3195211)) (node (lf 101716168335525) (lf 745551) (lf 13429788191944845393964) (lf 3391869)) (node (lf 16040468655) (lf 132505178579089) (lf 3080313) (lf 15302156388)))) (node (node (node (node (lf 872488965) (lf 125355600674856) (lf 872488965) (lf 872488965)) (lf 106114751766697) (lf 121510599237829) (lf 1711436586065690716)) (node (node (lf 12013756563) (lf 1925334) (lf 12013756563) (lf 12013756563)) (lf 16845873339) (lf 123709890928845) (lf 3522857)) (node (lf 1351717) (lf 1597507) (lf 1892455) (lf 3408225)) (node (lf 10994736881380318609442) (lf 7315497029) (lf 132507192058031) (lf 116557896908816))) (node (node (node (lf 13221798021) (lf 15772057652) (lf 13221798021) (lf 13221798021)) (lf 483379) (lf 1108007568553951430) (lf 7449862207)) (node (node (lf 116558232961156) (lf 138553766936676) (lf 116558232961156) (lf 116558232961156)) (lf 68723839311917) (lf 123710025097375) (lf 3522869)) (node (lf 125906229502117) (lf 55531042021381) (lf 132506789404901) (lf 3457383)) (node (lf 3020201997) (lf 6376005711) (lf 1085497268139327664) (lf 1597598))) (node (node (node (lf 92918464454791) (lf 14227767363) (lf 92918464454791) (lf 92918464454791)) (lf 103915996995749) (lf 6376087579) (lf 3449251)) (node (lf 6241296397) (lf 4362592315) (lf 123709890961617) (lf 3178821)) (node (lf 783718705347707014) (lf 1035941177349128326) (lf 876643) (lf 3391859)) (node (lf 3288719399) (lf 1712209) (lf 1859763) (lf 12886237248))) (node (node (node (lf 113810124955783) (lf 16644595832) (lf 113810124955783) (lf 113810124955783)) (lf 136902151184553) (lf 68725718605909) (lf 3375389)) (node (lf 999903581552459918) (lf 175926223028272) (lf 55531981545509) (lf 3342667)) (node (lf 101716705222821) (lf 1695949) (lf 132507057823917) (lf 3539325)) (node (lf 16040583343) (lf 1728595) (lf 136905708339384) (lf 1925155))))) (node (node (node (node (node (lf 1106053) (lf 16643981347) (lf 1106053) (lf 1106053)) (lf 26941189333009) (lf 14295916691) (lf 1024123)) (node (node (lf 44533509398541) (lf 125358553464916) (lf 44533509398541) (lf 44533509398541)) (lf 1531963) (lf 6510321749) (lf 3178789)) (node (lf 105563922088080) (lf 106115691323553) (lf 13134568224772871192612) (lf 3375445)) (node (lf 6789194545579406164104) (lf 1794255) (lf 139104127590573) (lf 3473791))) (node (node (node (lf 4630683653) (lf 136350717116456) (lf 4630683653) (lf 4630683653)) (lf 132503030833297) (lf 990910679573217428) (lf 1711436585126035516)) (node (node (lf 434197) (lf 126458870415456) (lf 434197) (lf 434197)) (lf 1548349) (lf 1135030266232520916) (lf 3326251)) (node (lf 55528088969221) (lf 1614019) (lf 1612345298024710182) (lf 3539297)) (node (lf 1433763) (lf 14027432133) (lf 132507192107217) (lf 9664552976))) (node (node (node (lf 13355835527) (lf 13087801408) (lf 13355835527) (lf 13355835527)) (lf 1482805) (lf 123159866687700) (lf 1720442135247568958)) (node (node (lf 1269787) (lf 138553901154406) (lf 1269787) (lf 1269787)) (lf 8389107757) (lf 53332690051153) (lf 3506487)) (node (lf 8412526040113556504708) (lf 954875284410613892) (lf 136904835915945) (lf 3244397)) (node (lf 12685025453) (lf 14027448519) (lf 811059) (lf 15436333158))) (node (node (node (lf 9887797121270329483268) (lf 15033983072) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 846777897163571348) (lf 16846135515) (lf 3244301)) (node (lf 1279072875734843404) (lf 516155) (lf 8302034753247350751392) (lf 3375433)) (node (lf 26940786647049) (lf 1477224662940811272) (lf 2056427) (lf 3449251)) (node (lf 7449468967) (lf 6510223377) (lf 16577781975) (lf 14227767331)))) (node (node (node (node (lf 1204359) (lf 98967321215016) (lf 1204359) (lf 1204359)) (lf 11215841098488869093392) (lf 1744981) (lf 1007675)) (node (node (lf 7674566190327676371080) (lf 16107864148) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4228341787) (lf 68725718556749) (lf 3211559)) (node (lf 319523) (lf 106115288670369) (lf 130307766132901) (lf 3490133)) (node (lf 8560118009301034123400) (lf 1053962173398220994) (lf 9298226494919463764140) (lf 9663963152))) (node (node (node (lf 11074084997) (lf 13087703092) (lf 11074084997) (lf 11074084997)) (lf 132504104607889) (lf 119311441748167) (lf 139105000063196)) (node (node (lf 5704687637) (lf 136354475212896) (lf 5704687637) (lf 5704687637)) (lf 4094124085) (lf 6510338139) (lf 3309873)) (node (lf 88255274378863047984037892) (lf 1613893) (lf 131407143297191) (lf 3424613)) (node (lf 1925307) (lf 15906480325) (lf 132507057856689) (lf 138548129792016))) (node (node (node (lf 1140924421) (lf 125357211287616) (lf 1140924421) (lf 1140924421)) (lf 1387141674136125476) (lf 1794139) (lf 3227907)) (node (node (lf 120407194820755) (lf 16644923512) (lf 120407194820755) (lf 120407194820755)) (lf 106115557138605) (lf 1585320401457348688) (lf 3375425)) (node (lf 6912548903) (lf 6912860231) (lf 136905372803241) (lf 3244399)) (node (lf 11611185293) (lf 14966972615) (lf 2023651) (lf 16644292728))) (node (node (node (lf 148439304617999) (lf 15436636262) (lf 148439304617999) (lf 148439304617999)) (lf 516147) (lf 14698569883) (lf 3408153)) (node (lf 122606352326799) (lf 105565935583406) (lf 1013430876934635680) (lf 3490121)) (node (lf 1333088032240467976) (lf 630851) (lf 13429788191944845590604) (lf 3187075)) (node (lf 11879702695) (lf 132505178595473) (lf 3080313) (lf 15033172003)))) (node (node (node (node (lf 1597587) (lf 116559507521576) (lf 1597587) (lf 1597587)) (lf 106114751783057) (lf 1531270608053633044) (lf 1135045110511911098)) (node (node (lf 7674638256168252833928) (lf 15302574180) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819341499) (lf 123709890978005) (lf 3424553)) (node (lf 1368227) (lf 869299194305052832) (lf 1044961022799544484) (lf 3244383)) (node (lf 876589) (lf 7315529805) (lf 7449731119) (lf 105562780467216))) (node (node (node (lf 13221601413) (lf 125356405981236) (lf 13221601413) (lf 13221601413)) (lf 1466419) (lf 1108007568621101266) (lf 139104060407996)) (node (node (lf 117110136283283) (lf 15772450916) (lf 117110136283283) (lf 117110136283283)) (lf 4362575925) (lf 123710025195679) (lf 3424565)) (node (lf 99517145063557) (lf 5704818693) (lf 9076843046387410583718) (lf 3359079)) (node (lf 4094042157) (lf 15906480269) (lf 8892402629997261095088) (lf 12080889908))) (node (node (node (lf 139273) (lf 16107700288) (lf 139273) (lf 139273)) (lf 103916265447603) (lf 6241869851) (lf 3326211)) (node (node (lf 119859250970779) (lf 16913399932) (lf 119859250970779) (lf 119859250970779)) (lf 864795044787683500) (lf 123710025212065) (lf 3506497)) (node (lf 127005338443943) (lf 127007486173319) (lf 1925227) (lf 3342703)) (node (lf 15906218125) (lf 14966972559) (lf 2056403) (lf 12080021539))) (node (node (node (lf 96217938927759) (lf 1966147) (lf 96217938927759) (lf 96217938927759)) (lf 106115288703145) (lf 53332555817045) (lf 3522841)) (node (lf 999903581619609754) (lf 1441187619047702576) (lf 15504023779) (lf 3244363)) (node (lf 101716705222823) (lf 876623) (lf 110016824868412175078228012) (lf 3416479)) (node (lf 12819226791) (lf 132506252353681) (lf 136905775325369) (lf 15435874339)))) (node (node (node (node (lf 1409359877) (lf 126455112319016) (lf 1409359877) (lf 1409359877)) (lf 97318390276241) (lf 121510599237781) (lf 1711436586065690684)) (node (node (lf 14161240211) (lf 1966294) (lf 14161240211) (lf 14161240211)) (lf 12819325107) (lf 139103322218709) (lf 3162411)) (node (lf 29140078370853) (lf 565315) (lf 61029808365607) (lf 3440993)) (node (lf 1433773) (lf 5167947789) (lf 132507191861423) (lf 14362476560))) (node (node (node (lf 7231862348606289805445) (lf 16107601972) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12550840499) (lf 123709622509781) (lf 210014909087838)) (node (node (lf 116560313360530) (lf 15435915366) (lf 116560313360530) (lf 116560313360530)) (lf 8389140541) (lf 122610245099679) (lf 3359031)) (node (lf 125906229436549) (lf 97926681115943859833552900) (lf 136904835916005) (lf 3506535)) (node (lf 7315234853) (lf 7449747535) (lf 1007715) (lf 14228373588))) (node (node (node (lf 92918464454789) (lf 14228676692) (lf 92918464454789) (lf 92918464454789)) (lf 103916265447589) (lf 8255135771) (lf 3514795)) (node (lf 6241624085) (lf 4362592315) (lf 123709890961569) (lf 3293509)) (node (lf 1035923583015338118) (lf 5436399685) (lf 1007723) (lf 3252619)) (node (lf 4228259887) (lf 6510223439) (lf 1728691) (lf 548899))) (node (node (node (lf 113811198828687) (lf 16912449603) (lf 113811198828687) (lf 113811198828687)) (lf 105565532881064) (lf 6241869909) (lf 3391773)) (node (lf 106113677910161) (lf 175926223011888) (lf 59930162274341) (lf 3391821)) (node (lf 101716168319113) (lf 1679555) (lf 139104396091597) (lf 3359103)) (node (lf 16040452239) (lf 6107603027) (lf 136905708208312) (lf 1335403))))) (node (node (node (node (node (lf 1204357) (lf 16644333688) (lf 1204357) (lf 1204357)) (lf 35737416605737) (lf 14698602707) (lf 8389615707)) (node (node (lf 10035389073414974177288) (lf 126458065109076) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 4228358203) (lf 68725987057741) (lf 3227941)) (node (lf 123158188531856) (lf 106115557171377) (lf 1603340847750348836) (lf 3391829)) (node (lf 8560118009301034123428) (lf 1925327) (lf 139104127393965) (lf 3506559))) (node (node (node (lf 4630814725) (lf 138549740404776) (lf 4630814725) (lf 4630814725)) (lf 106114751733905) (lf 972894631594852500) (lf 139105067180253)) (node (node (lf 696341) (lf 15033262176) (lf 696341) (lf 696341)) (lf 35738222026805) (lf 1135030266232520908) (lf 3457327)) (node (lf 55528894341157) (lf 1630403) (lf 131407277777095) (lf 3195235)) (node (lf 1532079) (lf 14832771277) (lf 132507192107185) (lf 15771762704))) (node (node (node (lf 13356032135) (lf 116561118134336) (lf 13356032135) (lf 13356032135)) (lf 33538661834789) (lf 136354006221012) (lf 3162371)) (node (node (lf 6107389979) (lf 1966187) (lf 6107389979) (lf 6107389979)) (lf 106115557187765) (lf 1585320401457348688) (lf 3522871)) (node (lf 1368103) (lf 1026932878448541828) (lf 136905372803301) (lf 3309933)) (node (lf 11879686285) (lf 14966989007) (lf 679987) (lf 1294443))) (node (node (node (lf 95117487743109) (lf 15301640259) (lf 95117487743109) (lf 95117487743109)) (lf 828761849185206420) (lf 14832853147) (lf 3211535)) (node (lf 1279072875734794252) (lf 516143) (lf 1013431976714764448) (lf 3408201)) (node (lf 10920688686960707141640) (lf 180324605132808) (lf 1941613) (lf 3473785)) (node (lf 4228243471) (lf 12396644407632502292496) (lf 2039929) (lf 14228414548)))) (node (node (node (node (lf 1335431) (lf 105564391079976) (lf 1335431) (lf 1335431)) (lf 11215908654132681342992) (lf 51132995625029) (lf 16980599003)) (node (node (lf 7674638247921714299016) (lf 136353669906516) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3959840795) (lf 6241820749) (lf 3309863)) (node (lf 417827) (lf 7121298999747529801888) (lf 128108474179749) (lf 3539285)) (node (lf 8560118009301034107016) (lf 1679437) (lf 1957999) (lf 10939924496))) (node (node (node (lf 13221568645) (lf 116560312827956) (lf 13221568645) (lf 13221568645)) (lf 7084346957107568115856) (lf 122610110881991) (lf 139105000063164)) (node (node (lf 3556941829) (lf 138553498501216) (lf 3556941829) (lf 3556941829)) (lf 68723570860085) (lf 6510338127) (lf 3326257)) (node (lf 88255274414894044026257412) (lf 5704884293) (lf 9076870068535266394310) (lf 3457381)) (node (lf 1053944579064430754) (lf 13758931085) (lf 132507057660081) (lf 1294371))) (node (node (node (lf 2751537157) (lf 126456722931776) (lf 2751537157) (lf 2751537157)) (lf 1387141674136125460) (lf 6376104027) (lf 3252619)) (node (node (lf 120409073901723) (lf 16912449643) (lf 120409073901723) (lf 120409073901723)) (lf 139101174472885) (lf 193520556818512) (lf 3408193)) (node (lf 6912598055) (lf 1468229558850871362) (lf 1117024664621465828) (lf 3260783)) (node (lf 15906218149) (lf 16040714439) (lf 2023635) (lf 16912728188))) (node (node (node (lf 87420906365063) (lf 876611) (lf 87420906365063) (lf 87420906365063)) (lf 417831) (lf 16846119067) (lf 3424537)) (node (lf 122606218076303) (lf 105015844126878) (lf 1859683) (lf 3539273)) (node (lf 1333091880732508168) (lf 745549) (lf 13429788191944845590572) (lf 3219847)) (node (lf 12819243183) (lf 132506252353741) (lf 3080313) (lf 15033720928)))) (node (node (node (node (lf 873787397950718084) (lf 14362673192) (lf 873787397950718084) (lf 873787397950718084)) (lf 132504104607919) (lf 12544200348022960848916) (lf 2072701)) (node (node (lf 10403094675) (lf 15436791910) (lf 10403094675) (lf 10403094675)) (lf 12685107379) (lf 139103322218715) (lf 3457321)) (node (lf 1466531) (lf 869299194036617376) (lf 1062975421309026468) (lf 3318163)) (node (lf 385059) (lf 5436448781) (lf 13503516619794991923246) (lf 9664225296))) (node (node (node (lf 11074183301) (lf 126455917625396) (lf 11074183301) (lf 11074183301)) (lf 434227) (lf 1108004270019068102) (lf 8255299679)) (node (node (lf 117110136283269) (lf 16107995236) (lf 117110136283269) (lf 117110136283269)) (lf 68723839311925) (lf 123710025162959) (lf 3473717)) (node (lf 125906229469349) (lf 6778560517) (lf 9076870068535266164902) (lf 3408231)) (node (lf 7315267629) (lf 1695823) (lf 1085498367919390896) (lf 12886196288))) (node (node (node (lf 2751602697) (lf 136352327729216) (lf 2751602697) (lf 2751602697)) (lf 101716973740197) (lf 6376087635) (lf 3350935)) (node (node (lf 119859250946194) (lf 138555109113976) (lf 119859250946194) (lf 119859250946194)) (lf 1135012671898730668) (lf 123710025179297) (lf 3522881)) (node (lf 127004935774343) (lf 127008023044231) (lf 893035) (lf 3482023)) (node (lf 8707709976289488437388) (lf 16040714383) (lf 2056371) (lf 12080930868))) (node (node (node (lf 113810124972175) (lf 1966275) (lf 113810124972175) (lf 113810124972175)) (lf 136902151184565) (lf 68725987057755) (lf 3244315)) (node (lf 8191210140627843104910) (lf 1441187619047702576) (lf 8634112179769926238370) (lf 3260747)) (node (lf 128104984289447) (lf 745539) (lf 139104396091621) (lf 3441021)) (node (lf 11745419407) (lf 1008921229322190992) (lf 136904835801273) (lf 15436374118)))) (node (node (node (node (lf 2483101701) (lf 11275165736) (lf 2483101701) (lf 2483101701)) (lf 132503030833321) (lf 119311307415701) (lf 1711436586065559612)) (node (node (lf 945853788618653843) (lf 16644751480) (lf 945853788618653843) (lf 945853788618653843)) (lf 12819325083) (lf 139103322218701) (lf 3195179)) (node (lf 55528357437477) (lf 581699) (lf 61029808136231) (lf 3473761)) (node (lf 1417379) (lf 7315628109) (lf 131407143362735) (lf 123154966773776))) (node (node (node (lf 11208302727) (lf 136351522422836) (lf 11208302727) (lf 11208302727)) (lf 12148170899) (lf 136903762043093) (lf 210014909087806)) (node (node (lf 116560313360516) (lf 15772467302) (lf 116560313360516) (lf 116560313360516)) (lf 4094074925) (lf 122609976598687) (lf 3408183)) (node (lf 6641602578041397330052) (lf 125908377247941) (lf 128108608659625) (lf 3539303)) (node (lf 7315365933) (lf 6375989319) (lf 1007699) (lf 1753246))) (node (node (node (lf 79174032212100) (lf 1753155) (lf 79174032212100) (lf 79174032212100)) (lf 103916265447573) (lf 104576584825608357357961242) (lf 3547567)) (node (lf 1279055281267048460) (lf 4362592303) (lf 123709890896033) (lf 3211591)) (node (lf 1384489) (lf 4765294601) (lf 1941739) (lf 3375481)) (node (lf 7449485359) (lf 53331750412305) (lf 1126035161941164210) (lf 1597475))) (node (node (node (lf 927837190414786694) (lf 16913031292) (lf 927837190414786694) (lf 927837190414786694)) (lf 136352328261812) (lf 8389369947) (lf 3440925)) (node (lf 123705863954577) (lf 106115691421881) (lf 1603340847750594628) (lf 3178833)) (node (lf 128105521160357) (lf 1794253) (lf 139104396091565) (lf 3383707)) (node (lf 8781505959783715618958) (lf 1522266157712302146) (lf 1121531562716496056) (lf 1925283))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19bc46cc7650e39 0x190246ec4cb11b7 0x16fc20848df8c0a 0x1902471c61b11c3) (w 0x1dd439548e58b7e 0x23a6056824e91cf 0x1dfc35e48eb846e 0x1dca477c66b11db)) (q (w 0x23ce38d88f18eea 0x23de26588f58c36 0x66c173814904e5 0x193c34286a1025a) (w 0xc323864d0c92 0x1ac039808e91f3 0xe41a34073871a 0x18b421184250aee))) (q (q (w 0xe3247dc4030c1e 0x109247ec4bb096a 0x1df247fc62d0baa 0x1dc63b889018efe) (w 0x10ce21985cf0871 0xad421cc0a5049d 0x190a482c5c71207 0x20d2483c6610efa)) (q (w 0x242641e88410aee 0x223444885771109 0x24362e5862c9217 0x22bc42c81010f9d) (w 0xba417581ae921f 0x244e27885209223 0x1d7a33ec7750cf9 0x24562f6877d0efe)))) (q (q (q (w 0x245e32d87630bdd 0x40442b49198e3a 0x19fa48dc8ad0f9a 0x39c48ec6b50eca) (w 0x1dd4367424b8496 0x24863b786f2923f 0x248e3be877f0e31 0x1d642e44925899e)) (q (w 0x1df432047598cc2 0x1ad2493c6cd0cc2 0x170c28149298eca 0x24b63ba87069257) (w 0x15dc288492f8e36 0x241e48387189263 0x1b54390c7230e41 0x24d648f86b29267))) (q (q (w 0xa44064493785ea 0x1acc128429188ba 0x181431e445d8cb2 0x24ee00e82509273) (w 0x19fc49ec7650e11 0x94249fc0e7082e 0x2506386865d0d72 0x13424a1c4b90869)) (q (w 0x251638386590e36 0x19644a3c7610bdd 0x10544a5c7071293 0x253e302863e929b) (w 0x18144a8c2e10c81 0x25563bf86cc92a7 0xbec48bc9170da1 0x116c22a84cc92af))))) (q (q (q (q (w 0x133647686cc88ab 0x9924acc131035d 0x86c0d7495b8ba2 0x25264a486b292bb) (w 0x258611b895f84a2 0x9ca4b1c01f003a 0xbea0f1c1e703c6 0x259648b81e785c2)) (q (w 0x9ca4b3c2290631 0x8dc12849698d7a 0x25b62bb863492d7 0x1a024b7c5d70c5d) (w 0x1c5c37c46818cba 0x25c60cd83790d46 0x9924b9c5e30bf9 0x5a4bac0b5047e))) (q (q (w 0xb3c3184977816a 0x25ee152863092f3 0x25f607080df08e6 0x1a960cd86570d49) (w 0x25fe35987750ec1 0x6ba4c0c5c50a05 0x84410d89838c22 0x261e3ba86b2930b)) (q (w 0x21ee403887b002d 0x1ae24c4c57d0c69 0x10524c5c70d0e46 0x1d5c38549419282) (w 0x140c20a898d8e5e 0x25564aa877c931f 0x1c324a2c9450831 0x9e42fd49918e46)))) (q (q (q (w 0x26562b386349327 0x1b444cbc7650ec5 0x266e49687609333 0x1cd24cec1c9035d) (w 0x2686394899f8efe 0x16c24d1c60b0c81 0x170432049a58aee 0x26a63078470934f)) (q (w 0x10524d5c49f09c5 0x1a8c0cd49ad8b8e 0x26be2c786428d47 0x1ec63d887bb002d) (w 0x9dc0ad81a70485 0xbe23ddc11504f6 0x24a43bb44cd899a 0xb0c30f824f1363))) (q (q (w 0x18144d9c0a50916 0x1dda4dbc237136b 0x26c430f49b98eca 0x25de05b89769377) (w 0x1b3c4dec2e105f1 0x8dc12786b30cb2 0x2706245861e937f 0x18724e1c6050c3d)) (q (w 0x11cc30f49c58c0a 0x27261708272938f 0x1ac44e5c6610d7a 0xb842668272939b) (w 0x273e15a8237099b 0xbe44e8c91f0ee5 0x27563ba869293a7 0x275e34a87650da1)))))) (q (q (q (q (q (w 0x272e0f389cb0d99 0x66c331876d0d39 0x184c2ef49d980ca 0x27762e3824e93b7) (w 0x277e1bc89210e95 0x1d9437449e18b2e 0xda44f2c71d13c7 0x1d9436049e7899e)) (q (w 0x9cc4f4c7830d83 0x1d7432649eb8c82 0x27be00186a113db 0x1a524f8c2d3035d) (w 0xb2c4f849f38eca 0xc4f686f493e3 0xa8c30a49ed86f2 0x27d611f85df013e))) (q (q (w 0x187a4fbc8f5098d 0x27e626888f391e6 0x9324acc95904cd 0x16f428049fb846e) (w 0x1c1c3ba86e693fb 0x25a6330896893ff 0x6ba500c48509a1 0x17141394a03847a)) (q (w 0x281e11b8272940b 0xbb2504c1230a05 0xbb607c80f3053e 0x13fa32ac6570ca9) (w 0x1cac20886578b86 0x9f2395c6590e0e 0x181430d4a0b84ae 0x283e1708a06941b)))) (q (q (q (w 0x104a508c60f0bbd 0xbe2509c4850162 0x2132499c4cb1266 0x274c30f4a158666) (w 0x24d649a82f893a7 0x23cc2654a17849e 0x286e21f85f89433 0x28760f6817502b5)) (q (w 0x13324e8c9d10c39 0x212450fc237056e 0x56c13c827b1062 0x2272510c147022a) (w 0x28840f68a238b72 0x11c1938359078a 0x132a510c5290a5a 0x1c8c3764a258916))) (q (q (w 0x28a61b48699144f 0x9ec4178a1f108d 0x1332515c14704f2 0x11bc2ef82bd046a) (w 0xea41c687bd01f6 0x7d40f685b90b66 0x51c08a815b03ee 0x197c33a4a2d9116)) (q (w 0x1dec517c0c30ceb 0xc9c516888c9463 0x14b429480470bc2 0x26ca515ca2b0a56) (w 0x9dc41789b3846e 0x10bc3028a2b108e 0x28841a88a1b085a 0x288629485e10bf2))))) (q (q (q (q (w 0x5b2515c05906d1 0x17842fd4a299452 0x28865108529145b 0x20f2519c3330831) (w 0x104251ac5670b66 0x8040f34a378666 0x28ee0538a329473 0x1c6c51ec3db09a1)) (q (w 0x1dcc41e86590b72 0x5d451a86050c36 0x14a42f085fb04f2 0x1dda51ac4830a5a) (w 0x186c20c8a3f927a 0x144c28a8567065a 0x196c3848a329483 0x2152521c4830eee))) (q (q (w 0x290c30d85670b66 0x181450f8a41109a 0x120c295852d028e 0x104a50fc529015a) (w 0x1c34521c61f0b7e 0x1ae432d865d0eee 0x287c51a465d8d6a 0x17ec0ba817304f6)) (q (w 0xa35ac5290bc2 0x23aa326c64f0c9a 0x1c24209464f854a 0x93c3bb85c70cb6) (w 0xd92386c65d0c3e 0x30a50fc41913fe 0x27543834a358cda 0x2756199841902da)))) (q (q (q (w 0xfdc2d84a45909a 0x9442e38412948f 0x7d40f683149493 0x1814161870c9497) (w 0x293651080ad0906 0x16c246ec8dd0185 0x159c411836307b6 0x196c37387770c36)) (q (w 0x106438387090cb2 0x46c520881b0666 0x1854237809e8e13 0x98409e85df002e) (w 0x293e0d481a704ae 0x185423780fb0f69 0x4fc00387bb0bbe 0x7dc0fa8a4f04fa))) (q (q (w 0x56c0ce81a70352 0x10bc2fd8617022a 0x29042fc8445085a 0x11c26185e1064e) (w 0x120c206852b0a52 0x18145268a210d6a 0x293e02c89d4949b 0x16cc2dc83a90b19)) (q (w 0x22dc527882294a3 0x6740d481ed14a2 0x51c08a8a4d02b6 0x185c2968529008e) (w 0x293651086b50906 0x293e24186051481 0x28d2529c33306cd 0x7b45284a5580b2))))))) (q (q (q (q (q (q (w 0x22d40ad88b7033a 0x18143844a57822a 0x1064383865914aa 0x46c5278a570666) (w 0x14a4023834b149a 0x120c30b852b0a5a 0x28840538a210d6a 0x1c26152861e8d6b)) (q (w 0xd9a4edc40713b5 0xccc41a4a2180b2 0x2b415b870c949b 0x29563528754949f) (w 0x192a52bc5670b69 0x165c001874b0ede 0x18fc08784af0ab2 0x186a52cc27312a2))) (q (q (w 0x80417d4a5b8736 0x297e15e82f894bb 0x1c7432d86e906c5 0x28420c4a6189a2) (w 0x29961f2879294c7 0x1a5626888d90d29 0x1b1a34dc65f0d35 0x27941b248d98cbe)) (q (w 0x8fc00b436589a2 0x29a60aa81ae94cf 0x1ba432d871d09a1 0x1ba6056896a8cb7) (w 0x1ba435dc65f0d75 0x27bc0cd4a6b8e1e 0x29b605380c293df 0x159c30d4a6f80b2)))) (q (q (q (w 0xf9434a816694e3 0x59e02c87a90416 0x93a1b2c3e506c9 0xadc05685c10cba) (w 0x1a840cd465d949e 0x104c2df861a8d2b 0x1bd637a83788d43 0x299a527c2c7035d)) (q (w 0x299e1358265026a 0x15942eb829b12b1 0x25662df861e8537 0x196438387730822) (w 0x45450e85b894e7 0x29de02580c294eb 0x19b253cc4851289 0x4fa53dc6b30eea))) (q (q (w 0xeac31a825d0396 0x29f6288803b068a 0x59a505c1731415 0x16cc23983a7011e) (w 0x239c37341678c6a 0x2a06510850714ff 0x159c2be88b70666 0x50c016803302ce)) (q (w 0x160c53e40338236 0x7b4019882282cf 0x15f431481af03ee 0x15940a381150b0e) (w 0x29c4ea40338c22 0x16c445b882300b2 0x502314c473074e 0x18d44eac25d0396))))) (q (q (q (q (w 0xe340b380330c52 0x282c2ef860f0aca 0x4541a5832705e2 0x5cc08d840d028e) (w 0x16452240338bf6 0x56a0b3c80f014e 0x45413b8141033a 0x11cc0b3814182e6)) (q (w 0x45453e89d50c6a 0x5cc08d840d028e 0x2854540880e82cf 0x5cc08d8141109a) (w 0x4fc00387ba8283 0x183c2ef82571416 0x73c0a08583071a 0xcc0b3855f0ace))) (q (q (w 0x11c08a834b064e 0x17e421685fb02e6 0x14ac29685290bc2 0x1a6c0b6403386a2) (w 0x59e51383628283 0x1dd438380a70825 0x18a6473869284af 0x9423ddc9cd0dd1)) (q (w 0x22c01e49cd815a 0x5c05e80fb01ea 0x33c2ef8241053a 0xe340d787b70c1e) (w 0xfdc2bf85770686 0x5e453a85b30752 0x17ec217842d02ea 0xc9c42988550bf2)))) (q (q (q (w 0x103402381150986 0x134423986308117 0x273c04541798bae 0xd440aa8033028e) (w 0x1784294852d0a56 0x15dc52689448067 0x16cc1ed8485014e 0x20f42fd817514ea)) (q (w 0x14a402385e10066 0x9ec2fd40338a5a 0x22c4c980328117 0x1baa019c5e10a52) (w 0x26c12142418eae 0x27564ff84148dd7 0x1df44e485c112a1 0x29163308a0b8d7a))) (q (q (w 0x9a253ec4cf0e32 0x1c1c20c4a81846a 0x1543c84a838cb2 0x236c2684a8580b2) (w 0x144a543c0c311b7 0x12142654a898b0a 0x5e432f87249517 0x13344e482a50d8e)) (q (w 0xcd452c4179846a 0x27242e085c7082a 0x196435e877d0e0e 0x30c335866d0cc2) (w 0x21d442a82e1014e 0x23e232fc82300b2 0xab4091811d0242 0x1af435989cd049e)))))) (q (q (q (q (q (w 0x19ac33686610cb2 0x200446388750186 0x9dc41e8237015a 0x197e41180590cbe) (w 0x16450f83330f85 0x3ec23980a70f66 0xd2c13b86eb08e2 0x56c0fa81f7034e)) (q (w 0x1b1e3078047022a 0x5e450a80a7143d 0x1640bc880e943f 0x9543188473143e) (w 0x183c2ef86c704fa 0xf6c2be8577071a 0x10bc32f8a750b66 0x178428d834b064e))) (q (q (w 0x6a41a8852d028e 0x4540ad81ed03b2 0x14ac0198a2d008e 0x269c4e440338a52) (w 0x178401985f884ab 0x10b42fc40338a52 0xce29485e10066 0x1024066809713e9)) (q (w 0x296407d8019002e 0x4540ec81f703ea 0xb840a389c90b82 0x197e496866c8033) (w 0xa363c4810821 0x1062323c6490c8e 0xf6c5004649890a 0x1c6417d82010b72)))) (q (q (q (w 0x56a4fac2e10d9a 0x1f3c42089930032 0x1df45058a070956 0xb844fa86610d7a) (w 0x4542f0851b064e 0x14b42948047028e 0x235443e88d10a56 0x198607e80f88033)) (q (w 0x29442bc83f70f9e 0x7d40f685b30b72 0x9ec0ad819d03ee 0x17842fc85fb085e) (w 0x14a402381150986 0x216446883510a5a 0x30a00cc8d50032 0xcc00c49f5815a))) (q (q (w 0x121420940198d6a 0x1a5e3ab86968067 0x14c3ce4a018ce2 0x1dcc4e14a0b8186) (w 0x287e4de86cf0cb2 0x1b44337c7650cdd 0x10641b084d094b3 0x45450e4a8d8186)) (q (w 0x1c1e48f8706943b 0x17e2482c9051425 0x14a42f0891f888a 0x66261840d0032) (w 0x2a3e423843f1091 0x288a548c32706b1 0x2842511c3c506a2 0x15f41ed838d02f2))))) (q (q (q (q (w 0x10b444685b90b66 0xc9c5118a911436 0x14ac2968047028e 0x14a42f085f90032) (w 0x640d481ed151e 0x5e629485e10bf2 0x7a42cb82dd14a9 0x30a52ac63d0c82)) (q (w 0x29ec1284a8f814a 0x1440614a938186 0x2a5e08a815a952b 0xf141ac4a99808e) (w 0x20ba54dc3270b72 0x640a38847139e 0x14a42f085fb04f2 0x21244e78830953b))) (q (q (w 0x17e40a38a9d087e 0x14a42f085fb04f2 0x2a6e54d889c939f 0x4540bc89cf02b5) (w 0x10fc54d4179808e 0x48c51449cf8bf2 0x29d42d983db1216 0x20544178059111a)) (q (w 0x22c13b8a1d139e 0x17841a585fb02f2 0x14b42948047028e 0x132a0bcc6170032) (w 0xbc00b49cf81ba 0x63c2ee823f0852 0x299c09881c504ce 0x101400b4a2992ee)))) (q (q (q (w 0x25dc13385df026a 0xe1c2538a291406 0x10fc1ac837b070a 0x9e453385ff0536) (w 0x14ac29485e102aa 0xc9c08a804712ee 0x14ae1a085148537 0x25de29485e11435)) (q (w 0xd6429685291445 0x25dc0f68047064e 0x454261829b02b6 0x287a0adc179008e) (w 0x14b615e829b8916 0x56c0bc86b51121 0x2a4061415b8032 0x280e091816c92ef))) (q (q (w 0x6444889b7105d 0x187a00cc15b02f2 0x1acc3b9824f0b82 0x164061415b8cb2) (w 0x280a359c0a50cb3 0x1ad4450477380b2 0xd620bcc17906a2 0x1c921acc3271436)) (q (w 0x1ad626580a1145e 0xd62511c2bd143d 0x11c294801902f2 0x181431040198bc2) (w 0x99a1acc56702f3 0x1dfc3724529846a 0x28a63bf86908c43 0x24d412646bd8d7a)))))))) (q (q (q (q (q (q (q (w 0x299e2008434926b 0x29d615182a10bbd 0x1c4e1bc89210e25 0xbf203fc1f700fd) (w 0xb3452749218416 0x6740d382d6949f 0x2a6e2df841485af 0x145454ec3ad0a25)) (q (w 0x2a861e284e4953f 0x1ca2551c401084d 0x12443864aa58efe 0x1714280470d8586) (w 0xea42d94aa784a2 0x10fc2ff4aa98b72 0x2ab650080c29557 0x5ba557c3510889))) (q (q (w 0x8545274ab180b2 0x98a559c3170626 0x172c2e8862f0a1a 0x25ca286c6010bfa) (w 0x70c1314ab58882 0x2ade0e4862f0bae 0x104a55cc0750125 0x2a943be4abb8922)) (q (w 0x2a963b287828efb 0x17ea55ec4430bf9 0x14d255fc5e10a82 0x2b062f0853d09ea) (w 0x10c2561c9b90e59 0x1a6c0b54ac5896e 0x2a8e21e8aa282d7 0x2b1e199892b0829)))) (q (q (q (w 0x2b2621d84d7086d 0x2b2e27f85bd0c35 0x2b3616788d1149d 0x98a567ca150829) (w 0x2b460d0823d0286 0x25c2569c3cf0b41 0x188a56ac5910b26 0x2b6620b8ad7947e)) (q (w 0x1cc2396c7650e59 0x263427f4adb8e46 0x2a96552873895bb 0x20b441d88fd0f69) (w 0xc64111891091fb 0x1d5c39d4adf8626 0x2b8625c84ea8e77 0x2b8e1f484b709d5))) (q (q (w 0x105a514ca290e69 0x1d5c3974ae59316 0x2b9e2a086008e5f 0x2444574c1ed062d) (w 0x2442575c2cd149e 0x2bb618983190442 0x854577c07503fd 0xb345278aeb1222)) (q (w 0x175c1324aeb95da 0x187c4dc876295e3 0x26e630287638bd2 0x245446f4af38922) (w 0x2bde21e8a6695eb 0x2be6015802d04d5 0x266e2f4899b0825 0x98a57dc5770c5d))))) (q (q (q (q (w 0x10429a4afd92de 0x2c0603c80f895ff 0x1c8c581c7690bd1 0x2c161b486ed8dda) (w 0x1452583c7810c7d 0x28fc30d4b09805e 0x2c362ed82629617 0x13b2587c5db04cd)) (q (w 0xed40354b118752 0x195632a80029627 0x13d429d85e50a69 0x2c5e39b8522962b) (w 0x99a037c06f0125 0x172c3174b19827a 0x2c7627885229637 0xd9a58fc75f0bd1))) (q (q (w 0x82c3d449d593aa 0x1b5e36c86d69643 0x19ca591c4f10a49 0x244418b4adb95b6) (w 0x18841b34b258202 0x1d9439c46218e6a 0x1ce624e84248e6b 0x1d9616882c9035d)) (q (w 0x14ba593c0b11575 0x88c18c4b2989ea 0x174c28b4b2b859a 0x22ea597c62d165b) (w 0x10c03f4b318666 0x1fe08b82428087 0x168a121c5650c29 0xc9c1ad45a38ac2)))) (q (q (q (w 0x13de19584f686b7 0x102a1a1c3250685 0xc941a2440b8652 0xd1e1928346868b) (w 0x5721a4c3250691 0x15842d0415d822a 0x16262af85888b43 0x16322c5c55f0b15)) (q (w 0x44c0a1458d8abe 0x4fe089813e8287 0x286a0a2c1130289 0xa8437546158bc6) (w 0x286e2f18aaa8dd7 0x15b2555c56115a5 0x155c2ba456d8aae 0x15ce2ab85728aeb))) (q (q (w 0x15ba2b8c5570ae1 0x4340a8456f8aae 0xffe19083fe82a3 0xd3a19ec31d0679) (w 0x42c095434f863e 0x165e2ac85968257 0x4b2279c55b09e5 0x42c097412d8216)) (q (w 0x2ade1698ab6825f 0x2b42386c0b10e19 0x3f45764ad18356 0x23ee1c488fa95a7) (w 0x2baa56ac55915a9 0x440394aeb81fa 0x23e608588f880e7 0xa329c6530005)))))) (q (q (q (q (q (w 0x1944001464b8c96 0x194634e819a8007 0x7aa0cdc69f0335 0x1b2414941eb8d4e) (w 0x1a7637883788527 0xde234fc6f306f1 0x1be41bc46a78dee 0xde637d83788d93)) (q (w 0xffa1d1c6fd0745 0x1c0c1ff46f18e02 0x117e388845e87ff 0x1722279c72709e5) (w 0x1dfc22f45c98eb6 0xa4e3ba829288bf 0x17221d1c7750745 0x1d5c0f545c98eea))) (q (q (w 0x19ce391867283d7 0x19a2341c6d90d05 0x1db432846698db2 0x1a763b6869c8ca3) (w 0x192a36cc76f0e85 0x1dbc0cd464b8ede 0x1a7e3b7869e8337 0x1a1a279c76f09e5)) (q (w 0x1d7437046878eba 0x1bc63ae86f08dc3 0xa379c7510e9d 0x1d4435340038ea2) (w 0x1b7638b86dc8d4f 0x1b22329c7170ca5 0x1b2c34546c98e2e 0x1abe36586ae8d17)))) (q (q (q (w 0x5a1c1c383002d 0xc9400b43298652 0x1b2e3ef8016864b 0x5a37bc873002d) (w 0xc9c00b431b8636 0xcae1958016864f 0x5a1bec37d002d 0x204c00b43898712)) (q (w 0x1bee43480168df3 0x5a37ec85d002d 0x21fc00b4701908a 0x1c4643b80168e07) (w 0x5a38bc861002d 0x219400b472390da 0x1d0e41680168e4f 0xe3200bc799002d))) (q (q (w 0x1f8c1c64015802a 0x2e005838c8e9f 0x1d3a008c0110719 0x46427b438d8ffe) (w 0x1bae08b86ea89ef 0x1bda365c1090d95 0x1f8418d46f78ffa 0xcae08c832a8637)) (q (w 0x1be2279c11109e5 0x1fcc37d46f98fa6 0x1bf63f386fc8df7 0x1c0a380c7db0e01) (w 0x200c38847039016 0x1c5e3f587168e23 0x1c9a391c7f70e45 0x1f5c3a147278fde))))) (q (q (q (q (w 0x5e3c780168e87 0x1ca3a7c37f11f5 0x48c5534073800a 0x1d5e48b82fc8ea3) (w 0x1d6e09189810499 0x1d6a3aec23913dd 0x21ea3b6c98711ce 0x23340058011002a)) (q (w 0x184410f82d48edf 0x15dc31a862d0b76 0x74c31847758a92 0xeb42ea877f8b12) (w 0x127447f84250856 0x17ac4bf824e8f1f 0x99a3efc2370f33 0x1ff609b87e3847e))) (q (q (w 0x1ffe2f6899905f1 0x155c0db839b12e1 0x99a409c5010a06 0x1dfc316482d826a) (w 0x21161f484e28eff 0x18fa42ec4730995 0xa9417e48618b1e 0x21a601b826290cb)) (q (w 0x27b2436cad1047a 0x29c4a2487387fa 0x197c20c4877890a 0x21fe053865f8186) (w 0x196c1b548fb890a 0x9ac08d85028cb7 0x106420880a10b86 0x26660e7858892ff)))) (q (q (q (w 0x25fe49688e712fd 0x18c413183b11331 0x26662e585d10c5e 0x261c49689ad049d) (w 0x18c40e48982935b 0x10fc2fe49838c6a 0x52c4f74aa78bc6 0xdc0e7814295a3)) (q (w 0x18c42eb826304ca 0x21b413240378c6a 0x8540d7486d847a 0x12b44d142218442) (w 0x2bb62ea84369347 0x2c72599c0a30185 0xec42514b35829a 0x2ce6138816e966f))) (q (q (w 0x27ba59dc6030c61 0x5b413981250476 0x4340858168967b 0x2d06204809e967f) (w 0x105259cc69b1671 0x3f43d04b43814e 0x1d1c2ba4b458f86 0x13c32a45758d92)) (q (w 0x2d2649184ca968f 0x2d2e23a84ad1346 0x5c45a6c1250ca9 0x1a5c3b34b47968e) (w 0x11d420845f38be6 0x2d4625684ca969f 0x13ec2e44b5388ea 0x2d560b8816f04de))))))) (q (q (q (q (q (q (w 0x24b448088e50825 0x2d5e265871b0e32 0x2d425acc6110c61 0xebc0354b5188f2) (w 0x2d760a6852496b7 0x2d7e05a80b70635 0x5c25b0cb4706f1 0x1a6c5a34b6380b2)) (q (w 0x2d9e05b842496cb 0x2da625f84bd0edd 0x2c00880150e01 0x2db62e0827296d7) (w 0x2dbe02c833306d5 0x1fc2207c40f0b91 0x2dc608581110a02 0x2dce06180a30ca9))) (q (q (w 0x10a421d84a116d1 0xdac061832d0142 0x19aa5bac40100b2 0x120c2684b779202) (w 0x2dee2ae861a96f3 0xac45bec6090c3d 0x2e064788a0c96ff 0x2e0e0ee81df0c7d)) (q (w 0x2e16190831d0821 0x30a5c3c60310c1 0xa0c1354b898142 0x15cc36c86aa9717) (w 0x1b660db8395041e 0x2e3634e87410ae5 0x2e3e2ab81b7072a 0xda25c6c5571719)))) (q (q (q (w 0x6dc5c64b918696 0x76c5b68b829727 0x13c41a74b6d83ba 0x83c0c981b31026) (w 0x1a7c35586df16da 0x1aa2409c3bf095a 0x2e5e1078b958ca2 0x16da5ccc0250a0d)) (q (w 0x1bfa5c3c62f170e 0xb9413946ff8d3a 0x17140b082729737 0x1dac46c84ff0a0e) (w 0x15ca5cec76111ce 0x8ec5cd4b9f836e 0x140c32881611737 0x1f7418e83230e82))) (q (q (w 0x23642ab8b8d0ae6 0x2e863b088e70ed6 0x83a5d1c0250185 0x6cc5d2c6470d52) (w 0x13fc280831d066e 0x195419b8a20974f 0x156c19183791026 0x289c3b088e7174e)) (q (w 0x1b6425683bb0ed2 0x23643af890116da 0xf84409c5f10ed6 0x2db436c8b71174f) (w 0x24043b088e711b2 0x17c43b582f10ebe 0xc745104ba987ca 0x46c5404bab863e))))) (q (q (q (q (w 0x2a0647385010b92 0x1c842658ba909a1 0x14025d4c5f10ed2 0x195408d83790ab6) (w 0x2e7415283371716 0x2dc440982e105f2 0x2eac0618b8f0142 0x1b5c0af805907c2)) (q (w 0x1d84473876b0cea 0xeec2f88769144e 0xb6c3514813895a 0x2ea41f28812973b) (w 0x1da439084d10996 0xf945d348138be2 0x2ea62cb863e974f 0xde25d6c5c50a49))) (q (q (w 0x155c2b4820f0d5e 0x12bc30d8b83036a 0x2ebe30289b9095a 0xc8c5cb82890b91) (w 0x6d419087dd10de 0x18144dc8baf1706 0x4940b64baf91e2 0x2ece0ee82729763)) (q (w 0x25c25bdc55716f5 0x163c2db88751002 0x80417982ab0c7e 0xbce0da86051706) (w 0x2ed6086810b02d9 0x15a417983e5175d 0x26e4256861b0ace 0x2dec3af89010c0a)))) (q (q (q (w 0xeec1ed876111e2 0x17c43b4872109a2 0x18960da862485e7 0x2ebe2b483390e55) (w 0x2b2a5bec2ab16f9 0x204a565c5690722 0x46c5c5481385e6 0x1c8440984ca976f)) (q (w 0x2c72409c5f10ed2 0x30a5dcc1df03b6 0x1d9a5ddc04f0156 0x17bc2808bbd8e5e) (w 0xce44394bbf89e2 0x2f065c284130832 0x2f0e1df83c30a41 0x1daa5d1c04f1745))) (q (q (w 0x1b645b84bc58cea 0x13c427f4197832e 0x2e660928b98978f 0x2e325e4c3dd0de9) (w 0xe7c2834bcb873e 0x36c0434bcd8732 0x6cc0928ba4810f 0x2e8c4f640db8216)) (q (w 0x2dc428085070ab6 0x2e9633a8bcd1726 0x192c333806d010d 0x59409280db0186) (w 0x113c2578ba50216 0x1b63348675098a 0x18f43a683bd0b2d 0x141c2de8ba30c9a)))))) (q (q (q (q (q (w 0x65c06d8bbf0a02 0x1d8447386750db2 0x23643af890116da 0x133c1f285f10ed6) (w 0x23645b6806c810f 0x24043b088e70ed6 0x204c04385f10ebe 0x1b62f887690e42)) (q (w 0x21e27f82cf1329 0xc74191887d1086 0x239c409847300da 0x2e4a036c5f10ec2) (w 0x1d2c5d440db873e 0x156c4b8869f05ba 0x2f342808bbf0b7a 0x1d7c480876111ce))) (q (q (w 0xa0c29441978be2 0x58406189c90142 0x2dc40cb811b02ca 0x57c22784af01b6) (w 0x1dac33a88d91026 0xbc42f8876111ce 0x58603682070406 0x155c5cf86a50e91)) (q (w 0x15742ac863c832f 0x11e41ee89708a53 0x2e2c15282f905ba 0x42c0b280c30142) (w 0x19d436b815f0236 0x81c10182f10ed6 0x1da439084cf0726 0x17c43af89010a52)))) (q (q (q (w 0x36c16e89a282cb 0x16f452a40db832e 0x239c06d8501177e 0x1d7c48085290ec2) (w 0x65c28040db8be2 0x190c31e82dd0b7a 0x1d8447380db077a 0xe4c2f8875f1202)) (q (w 0x65e02c8bb481b7 0x584267816501b6 0x1c843b5869b1026 0x81c10185f10ed2) (w 0x183432040db80da 0x13fa0b2c2dd02c3 0xc8c1b683771742 0x81c06d8371063a))) (q (q (w 0x1d84473806d0406 0xe7c27f406d8be2 0x11e4244837881b7 0x100421443718caa) (w 0x199e15282f886ef 0x12bc26783bd0c79 0x15ac0da861c8db3 0x2dc616e82f88e9b)) (q (w 0xdaa5c5c03b0649 0x27f43a64b9f87ca 0x122c036474d8ad6 0x15fc0a1406d9026) (w 0x194c5ce82f89027 0x16406180a301ba 0x17c43b586d70cea 0x1fc44598203040e))))) (q (q (q (q (w 0x13c5b949fd90ce 0x1bd41bc864d173b 0x19d448087210db2 0x17c43b5875f0ed2) (w 0x18c430184790912 0x22cc4fe884d059e 0x22ec23988670fe2 0x5b24fec06d0916)) (q (w 0x2e7432a4ba18046 0xde25cec8670fe2 0x22cc5ce84ad07c2 0x13445cec3bb10ce) (w 0x19d43908ba38996 0x2e962f8876b0ed2 0x2c00a80110df5 0x1b44fe8ba49753))) (q (q (w 0x18960db862480db 0x5c24fec32d06ed 0xbea5d2c125009e 0x1b44b24bcd85c6) (w 0x2f4605b8702979f 0x5ba5e9c5f302dd 0x5c25eac6710d2e 0x1da2500c0c31402)) (q (w 0x202c5664bd7944e 0x2844fe4acd859e 0x1641ee80c306d6 0x2144423864d0dea) (w 0x2cec36c49fd9086 0x1be07e806e9677 0x21f25ecc5bd0db1 0x21e18e8323010e)))) (q (q (q (w 0x224437a82cf1675 0xf741a74b3b9112 0xddc196836b06ce 0x30c0b780a1029a) (w 0x192c36f8b3b00b2 0x12244fe80870c9a 0x2cfc5d2848b08f2 0x239c4808a270e42)) (q (w 0x1d7c3b486750d36 0x1b42f7876b0ec2 0x2eda043cbcf08e6 0x27f606181710142) (w 0x2e2a043c485010d 0x1a6c4fe4b3b8226 0x3924fec15f0cea 0xde4332845b00ca))) (q (q (w 0xf741f2864d0caa 0x1344265811f07c2 0x1a0c3908ba502e2 0x17c43b587690d36) (w 0x214c5b54b8b80b2 0x2ede15289b896d7 0x2f3e1c883950e55 0x13fa5edc4fd0c35)) (q (w 0x18fa5eec5570ab6 0x5243514bdf8c1a 0x5bc59f8b7b16fe 0x115c5404be18d36) (w 0xde434a82a50516 0x132c1dd87611716 0x28439084d107c2 0x193432a8171023e))))))))) (q (q (q (q (q (q (q (q (w 0x2eac02c86750186 0x2cfc5d28769144e 0x2a062f8876b0d36 0x13ec540855d0c7d) (w 0x5241a785971442 0x1d7c4808b39029a 0x15cc325874b0dbe 0x132c1dd865317c2)) (q (w 0x191c3a0876111e2 0x2cfc5138bab02de 0x1c8426883e1174a 0x1640b8811f0ed2) (w 0x2a062f8876b0d36 0x129a043c08700da 0x1d9a253c4270756 0x2f862f78b8b8e76))) (q (q (w 0xfb42cc835107b1 0x21325f1c4bf00ee 0x2f96043806d12ca 0x238e1c8839511c5) (w 0x1dac33a848b1745 0x2e8e2f887690e42 0x2f9e36487470ae1 0x1d542cb4be9837e)) (q (w 0x2dcc31f814d17d7 0x1fc402c8b3902de 0x76434d867510ce 0x180c30886d9035e) (w 0x1fcc31a86310afe 0x1fce16788b7116a 0x132c3b586751739 0x22ec3f9847309a2)))) (q (q (q (w 0x1d7c480876b1746 0x2f942f887690e42 0x1042036c06d010e 0xf741f0887306e2) (w 0x24b45dd8b6f0666 0x19d43b48a270ec2 0xde2043c5f10ed6 0x2e3a3f9c65516a2)) (q (w 0x295426282f3095a 0x140c10385bd09e2 0x1fcc0928ba51732 0xd9c1b583b907c2) (w 0x21c440842b065a 0x112402c80c30142 0x226442f87e90986 0x239c3b5869b0cea))) (q (q (w 0x289c3af89010ec2 0x21242f887690e42 0x2dc2043c06d112a 0x81c35144498556) (w 0x28c32647f38406 0x1641f080c30dea 0x1fa42f8876b0cea 0x13441dd889910be)) (q (w 0x1c8423984cb095a 0x1b404385f10ed2 0x2c0088716810f 0x2d8259cc89b002a) (w 0x134425682f31596 0x181436c848b0996 0x1a6c44c885f0fd2 0x1d8447888e70ed6))))) (q (q (q (q (w 0x1da4390875f1202 0xbce03688950be2 0x1640618b9906e1 0x18c42b386030db2) (w 0x217c3f484730c6a 0x239c3b586751132 0x1c843af89010ec2 0xb3c44a85f10ed2)) (q (w 0xbc43f48ba686e3 0x22841b884cb09a2 0x22542f887690e42 0xbcc45083711502) (w 0x1b60368895010e 0x133c043c9e506d5 0xbec4eb816e85e7 0x2a0615e8a1886e3))) (q (q (w 0x9c434a8bb10c99 0x52416f83709597 0x2e6636b82f896e3 0x219636b886513f9) (w 0xb7417182b90d45 0xbe24fec2fb05fa 0x18341548927924e 0xdda5cec97105ba)) (q (w 0x1c9419686751712 0x2d821bbc4cf05e6 0x27f43688b6193e6 0xff420849fd8d92) (w 0x19bc36882f89747 0x2e964b88b730552 0x80c103848906f2 0x215c43c88cb100a)))) (q (q (q (w 0xe644fe4ba780b2 0x2e9c43286ef06d6 0x21e44658805098a 0x215c17080591172) (w 0x27b25d3c4ad095e 0x16432d83370662 0x80c1038ba49763 0x232c1bc8059100a)) (q (w 0x27cc5a34ba590f2 0xde45d282fb0da2 0x12b45d38bb107c2 0x21e44658805095e) (w 0x2e9642b82e11172 0xbcc1bb8333111d 0x81c1018b9c86ef 0x232c4028479173b))) (q (q (w 0x268c5b04ba790f2 0x219417d87890da2 0xddc1c983dd174e 0x21e4465880508e6) (w 0x215c17080591172 0x28c3294377974a 0x254430687f316c3 0x19d443289010186)) (q (w 0xddc26587250e32 0x232c4028059174a 0x1b442b889f10f2 0x219633a8a6c86ef) (w 0x29640614ba58e4a 0x2e9e0538b5694b3 0x188a514ca2902dd 0x6cc0da85010b7a)))))) (q (q (q (q (q (w 0x2f9647888e7036e 0x2f944808b6d041d 0x1bbc37386e511b2 0x2fb619b836697cb) (w 0x2fbe21d864d0696 0x534281862902d9 0xd9c1a78bf189e2 0x1934092833717e7)) (q (w 0xde437086af17ca 0x2ec41f283e10dea 0x1a5c5a346af80b2 0xf841bc8b730ce2) (w 0x12b424586af1762 0x21e44658805095e 0x16445c837705e2 0xb9456546af80da))) (q (q (w 0x18f446f856b03d2 0x1a6c47889010c36 0x132c392871b0e32 0x201430286af0916) (w 0x16445c88791196 0x9045f746af80da 0x1bd41bc8b730ce2 0x18c42e585d50912)) (q (w 0x21e4465880508e6 0x12bc5d84acb80b2 0x232c4028b47895a 0x12bc2568acb10f2) (w 0x1abc46b82cf0956 0x1b445c889f06ee 0x10c4250844a96e7 0x154c2cc85270ede)))) (q (q (q (w 0x16dc2e585d50c1e 0x15fc31786350b76 0x1eac07e83151222 0x8045b983db07ca) (w 0x2334403815f0986 0x1abc46b82cf113e 0x1f3425588d306ee 0x20145d84b7380da)) (q (w 0x12bc45c88791196 0x1e245c34bb1895a 0xb644888b650afe 0xde411680fd062a) (w 0xf6c1f283e10f56 0x1f345658b731762 0x201c25584af095a 0x21e446688cb100a))) (q (q (w 0x235c16788b9113e 0x1b446983770d5e 0x2da423c8aca96e7 0x183c2be876f076e) (w 0x1f3423986310c6a 0x5340b64acb913e 0x9a4461811b170f 0x1f345ba85d10bca)) (q (w 0x2dbc050834b111e 0x1a6c4f180c306d2 0x1324392871d0cea 0xccc47d4b7580b2) (w 0x1dbc250888f1763 0x16dc30785530b32 0x15fc31786350b76 0x1f3407e83151222))))) (q (q (q (q (w 0xf6c1f287ab045a 0xb3c5b98acb16ea 0x57c02c86af11ae 0x227c45c88cd100e) (w 0x1b61bb806d11a6 0xc521bbc2e50d45 0x2b2e11686af81fa 0x13c459a83c10a49)) (q (w 0x122c46b4b73829a 0x2cf4329837696eb 0x5bc0b68205024a 0xd1a1bbc8d90d36) (w 0x2f9621284270756 0x237a5f7c6110c5d 0x2b6c0614b499692 0x27c42bf862e97eb))) (q (q (w 0x10fc21a4bf7835e 0x2fee2f1840117f3 0x23ea5fec32d06cd 0x2c1a34bff942a) (w 0x109421383ab1803 0x2fe62f18bf89807 0x301613988d90e7d 0x274e24582bd13a5)) (q (w 0x1b224e8c9d105f1 0x274a603c4af095a 0x2d340b649d38c0a 0x80c5b84b4d8d36) (w 0x12bc25686f496e3 0x1a6c3f98b549813 0x1e243c085c70476 0x1bd430589a313d6)))) (q (q (q (w 0x194c6048a7d07ba 0xb8419b83310c9a 0xf842448b4696ab 0x4943778bf29817) (w 0xde4370864d169a 0x12bc2568c0b1812 0x47c59e4b4d96aa 0x236434d88e70a06)) (q (w 0x27ac3c487810b8a 0x6d44b849eb8c82 0x183430584cd1396 0xf741f089eb0b82) (w 0xb845aa8b4d14fa 0x273c06149eb96e2 0x19d439089cf85f2 0x29f63c487870dae))) (q (q (w 0x1bd41e083dd13cd 0x302453e89a30c86 0xb8419b83310c9a 0x24045ef87f294fb) (w 0x288437786e516ca 0x1d4c3708597069e 0xb846038c0906f2 0x2dc460584ad095e)) (q (w 0x1b864f58a7d029a 0xa143908b5112e1 0x166c32181af0f0e 0x16ec2dc857f0b1e) (w 0xbe417d81b50402 0x268c5ce89fc967b 0xf8459e86cd1202 0x27f617983db07ba))))))) (q (q (q (q (q (q (w 0x221c2a08a7d0dc2 0x22445b889eb029a 0x222442d82e10a5a 0x1f9c44287e51116) (w 0x211a5a6c06d17f6 0x1640368b4d17f6 0x2d56239865e969b 0x2d3a5b2c485174d)) (q (w 0x25a43484b4f87fa 0x2ed4314850292d3 0x241a314c10b0222 0xf744f384cf0782) (w 0xcbc32689ed1812 0x22cc47d8b4b066a 0x2ec417088670fe2 0x241e02c8b4d17fe))) (q (q (w 0x108c21384730d69 0xd9a35ac401087e 0x19c421b82410696 0x240412a49e78186) (w 0x10fc212425591da 0x1c644e74b4d8802 0xb8412a86cd0cd6 0x1e2432142558956)) (q (w 0x2e9e1a58436973b 0x1b5c33a871f139d 0x2e9c51086ef0482 0x10fc35a832d139f) (w 0x12ac03685e30802 0x14dc48089ae974f 0x17e459e842f0d9a 0xbcc1ed83dd07c2)))) (q (q (q (w 0x14b453e85411122 0x222c444885b110e 0x5242f18ba70fce 0x534170810d028e) (w 0x26be255806d04aa 0x10fc59ec5410bf1 0x178c4d788851162 0x9560368255029a)) (q (w 0x12fc60180a113cd 0x1ad419687b7097a 0x10fc42984ab0bc6 0x1b412a88470802) (w 0x2d9212ac90700b2 0x2daa4d7c4ab05c2 0x2ffa4f3c4bd097e 0x1644838255135e))) (q (q (w 0x534514852484ab 0x2ec4446490789e2 0x16403688b717f6 0xb844e749af84aa) (w 0x12ac2f186b5065a 0x1b44468401087e 0x16445b88551762 0x293a12ac9af04aa)) (q (w 0x2b4c5758ab303f6 0x120c26546b581fa 0x273e1f184d0935f 0x6ba514c0591761) (w 0xbca559c223042e 0x44c13142f387ca 0x11e42644aeb822e 0xcc43268c090dea))))) (q (q (q (q (w 0x1cfc1b58b73066e 0xddc1f286ef0e4a 0x1ad4488879b0362 0x2acc0a683110f7a) (w 0x222c444885b110e 0xdde02c88850fca 0x193438e8c090991 0x30c19a832f0cde)) (q (w 0xf9424280a711f6 0x219c5598319168a 0x28a445a88b30fe2 0x57c4368aeb06ee) (w 0xf943cd437780b2 0x28643de8b470d6a 0x216c44886050916 0x22143f2888b1112))) (q (q (w 0x2d1603682770fce 0x28c60538a310c3d 0x28a445d84830c0a 0xddc15282cf168a) (w 0x17ec2a08aa700b2 0x1b42f1825504ee 0x2d16559831086ef 0x10ea5b2c6df069d)) (q (w 0x176429a4b738696 0x2d1c4fb4ba78876 0x28a445b4bb18c0a 0x2e942674a29911a) (w 0xddc5538a28974b 0x956036825504ee 0x29ca043c087098d 0x1ea21bbc97f054a)))) (q (q (q (w 0x1c42514c8c90d6a 0x2ed646480150022 0x2a5a5f9c0b5064d 0x2ffe29a852f03f2) (w 0xdc227bc56309ed 0x992605c2e1029a 0x1024194486990d2 0x303e34180e2981b)) (q (w 0x304612a852d1091 0x53444b8a7d13f9 0x1fac44d86e113d6 0x228444c885f0fd2) (w 0xb8444a805916e2 0x1b8612a88491822 0x150444b814d13d5 0x217c3f4806d0dc2))) (q (q (w 0x212444a80591132 0x1b8612a889d04aa 0x1c924f5c42104d1 0x132c5d884fd0282) (w 0x122c0a0cb470cb6 0x226442f87e907ca 0x1e740298255112a 0x225c0a687bf0d6a)) (q (w 0x1fac44d85fb0bc2 0x1b4370827704aa 0xf9435a879c93fb 0x1fac44d81410f7e) (w 0x53444c885f0fd2 0x150444b80590916 0x21b45a2414184ee 0x22540a089fc94fb)))))) (q (q (q (q (q (w 0x50603682550dc2 0x18bc434881304c5 0x5b24fec5cb0ba2 0x8d408d82730d7a) (w 0x10740a6826504d6 0x1504222889700b2 0xb644fe85fb0bfa 0x2284167803714fa)) (q (w 0x226c0af84c30282 0x1b8413b82550fd6 0x1b612a889d00da 0xd3a0a0c3c90b41) (w 0x1545cf46bd8dc6 0x2d160538aba94fb 0x13fa5a3cbb905f5 0x216a5b8c3310ad2))) (q (q (w 0xeb41a34b9f970a 0x2f0e5e184ce9763 0x83236ec6dd0e8d 0x53c1394b95972a) (w 0xee42904c1185be 0x2f0e5e18c13877a 0x305618f831d06c5 0x305e04980290121)) (q (w 0x2e1260cc1bd0255 0x2ac20c4c1b9296 0x24642654c1d8676 0x308615b861c983f) (w 0x308e29383cf06b5 0x1296254837f0949 0x133a254c7210ed1 0xa40354c2587ca)))) (q (q (q (w 0x1e02014c0910126 0xecc0354c278b92 0x23404981c70062 0x71e24e842a8063) (w 0x251a614c5770c59 0x2b621bbc33306ee 0x105a56cc5bd0b86 0x13fc2df87311322)) (q (w 0x35a56ccad90c46 0xa944e34c2b8532 0x2bfe01f8afe938f 0xd6a616c56709fd) (w 0x10dc617c435079a 0x2662618c5e30812 0x100c214499993fa 0x15ec09d851293fb))) (q (q (w 0x14bc00c85309867 0x30de27a8512986b 0x144261cc5470bf5 0x10da61dc53d09ea) (w 0x2d437c4c3d8802 0x13d461a4c3f816e 0x17ea620c5e10a7a 0x2e32621c5e10a7a)) (q (w 0x243461c4c45837a 0x1a1c37a4c478aee 0x312e24e86349893 0x28ea552caa50c7d) (w 0x13c42804c4d8922 0xaec31282fc989f 0x314648a863e8c4b 0x115c2094c538c0a))))) (q (q (q (q (w 0x43c1394c55889e 0x252c2084c57821a 0x316618e83210922 0xc7419080ad1299) (w 0x259e13a896698b7 0x17b43b0892d1685 0x317618e83211687 0x317e2f688ed0ebd)) (q (w 0x93a630c4f50bbd 0x11ac21a4c63846e 0x1722632c5e308da 0x18c443e4c678c0a) (w 0x1aec47582a5056e 0x216c05684150e1e 0x319418e8321087e 0x23ea634c46708de))) (q (q (w 0x218c42d8c6b80b2 0x10d4636c441087e 0x178c235846d063a 0x16405689d498df) (w 0xc8418f843f10b6 0xe421249d5863a 0x275421a4c718846 0x31a4421827b1022)) (q (w 0x31a62f1846b08da 0x9e44088c6d18c9 0x31a618e8c691056 0xaf4636c491143d) (w 0x634113879698e7 0x6447d804b00aa 0x216c21d835b0a8a 0xc74220843f10c6)))) (q (q (q (w 0x178c235846d070a 0x3194637881118d2 0x63436b8a5c98eb 0x23ec20c804b0e1e) (w 0x151400c80a7090a 0x10fc42d843b06b6 0x11b41c2831d18ca 0x204463485e308d6)) (q (w 0x31d442182e118de 0x218c2208c648033 0x120c5c240198032 0x31965af842494bb) (w 0x31a618e831f06cd 0x217a324c0a70c91 0x12445c240198032 0x31be4c5824e970b))) (q (q (w 0x1d824a5c94b14b9 0xc84633c5ed18ce 0x122c4dc4c758646 0x31e63ac8b1e98ef) (w 0x109463dc43d10bd 0x11b462e885b16be 0xe405c4c7d88ce 0x11b42128423012e)) (q (w 0x4043dc4c7f88ce 0x216c63d84e71903 0x11ac63e882b18b6 0x31f600c887908ce) (w 0x10e263acc7510f9 0x21f43188c83854a 0x1724643c605190b 0x17b43b587610d76)))))))) (q (q (q (q (q (q (q (w 0x11bc1918321046e 0x322600c887908ce 0x2cec245870904d1 0x1d6411a87b9019a) (w 0x10a430283230642 0x1d843af8b5f11e2 0x11b44a585ed10b6 0x24b4324470988ce)) (q (w 0x32362f687611917 0x20ac384897910f9 0x218c233846f1912 0x1c2600c887918fa) (w 0x31f636b82b51379 0x18cc644c2a51379 0x324627f8866991f 0xc8c18e85670aee))) (q (q (w 0x325648b8c8e9927 0x17b43b088e71925 0x15dc4738c90992f 0x17b464a87610ace) (w 0x11bc191831d10ea 0x26f2648c87d08ce 0x32562f6876b0dae 0x325264ccbbd09fd)) (q (w 0x32763188c9b854a 0x17aa64fc46708de 0xc8c18e8c999932 0x328e1ed8c149943) (w 0x21e2652c3f509d1 0x1c2442180191922 0x329e4968b849923 0x216c63d8c6518fd)))) (q (q (q (w 0x3244233846d18b2 0x276262cc01910f2 0xbe417e82df010a 0x13440728b7d0c4a) (w 0x23c4390848b057a 0x1d843b486d70d06 0x316443185ed0ed6 0x21e438488431922)) (q (w 0x443787dd0032 0x3e200cc0c506da 0x140c433408580fa 0x8f411f80d681cb) (w 0x1c2625588de8c4b 0x276660a83db09c9 0x219a550c4b71541 0x2f5c1b34c599942))) (q (q (w 0x2c18d4c658bda 0x32461f48c7f802a 0x93a650c871074e 0x11cc60d4ae595ca) (w 0x21f415e89b89837 0x11cc60d885b093a 0x13ac1e580f89837 0x32a630287588797)) (q (w 0x2ef62f78bbd0a05 0x179421b4cab90ce 0xc8c18e8a08995b 0x32c60e7813e995f) (w 0xc7419080b10829 0xc8c18f8b5c9967 0x32461f78c90996b 0x32de09b827504d5))))) (q (q (q (q (w 0x164634c6ed18d1 0x6431282689973 0xc745de4625859e 0x219c08d8bbd8646) (w 0x21625d80849977 0x32dc65eccb91021 0x189616786251976 0x17942ef8a750485)) (q (w 0x267c65a886b09ea 0x204400c85ef0ebe 0x27404d885f14eb 0x189409e81370636) (w 0x2ef65de8866996f 0xc7408d8cb71955 0x2c8c4354cab8646 0x63c0c28543028e))) (q (q (w 0x2044025822904ea 0x289c5d5836710ea 0x17bc3af8769133e 0x2c8e433831d063e) (w 0x17742048c2b04d1 0x9a411a8c669757 0x21f419183211856 0x319e00c86251956)) (q (w 0x26c133827514e9 0x32ac5918bab18ce 0x189642f80190c4a 0x2845af894d10b5) (w 0x189618e83210c4a 0x18bc2508c970b11 0x253662d885b0c62 0x75c239806301c1)))) (q (q (q (w 0x46c4a686330436 0xa94161887d12d6 0x1a0c35d80a50fbe 0x8dc2e486030ed6) (w 0x159c65788110642 0x17ac3b088e709fe 0x314433831d0646 0x21d2031c6251056)) (q (w 0x29d6316894d8aee 0xc8c190860318f1 0x58c343812c9647 0x18e40328a070cca) (w 0x132c26882bf0106 0x1c84061824f12fa 0x19d435d86830b92 0x1dac3b0876911b2))) (q (q (w 0x127443185ed12c2 0x41908a7508e6 0x13e4062836d0646 0x316c42d8b23014a) (w 0x8dc0318c75046e 0x1e62000c6251056 0xaf464a4063814a 0x21f4000884306db)) (q (w 0x46c09b8bbc8c4b 0x18e613282690506 0xc8421e8b4310b5 0xa9431c497d863a) (w 0xb8442185e705f2 0x210c2f6876b0dae 0x26c04b80010c73 0x17b463e876a94eb)))))) (q (q (q (q (q (w 0x29d45a1c82b1647 0x31c253ac0011086 0x100442f4bab98f6 0x2eae18d849d1756) (w 0x99413481350505 0x2eac62e885a977b 0x3232312ca750c4a 0x2d7c5de4bab863a)) (q (w 0xa8414c8b43177b 0x210c2f3801901ae 0x18944318bab10b6 0x60008a750636) (w 0x34c00584bf0869 0x10fc2008c710942 0xc6c438885f0bc6 0x29d661586308c4b))) (q (q (w 0xad420b870705f1 0x1c1e18e83210162 0x21a413c8c6b1021 0xa6417087071056) (w 0x210c18e80d7090a 0x58c29081508e0f 0x1a3405686e90cbe 0xacc5b686370336)) (q (w 0xbec503860d0996 0x24043ac871b05f2 0x1b5c46c86bb133e 0x10443878705125a) (w 0x21bc3ee8321063e 0x8dc1708323063a 0xc84301875882c7 0xa9431886378646)))) (q (q (q (w 0x1c3c38286bb11d6 0xc7419080ad082a 0x1c1c18d4b43846e 0x443c862510b6) (w 0x110442f47078032 0x13ac65088749757 0x197a62dcbab0976 0x3fc3cb80a700aa)) (q (w 0x11cc24f800b18b6 0x35c06982a30c62 0x216c38388631856 0x6418e88710c4a) (w 0x189618d800110f2 0xc7418f805506c9 0x189415080d686cb 0x9dc43446258032))) (q (q (w 0x18dc38284148e0f 0x8dc18e8321015a 0x13aa434c85b0c6f 0x11041198c5b87d6) (w 0x48c433885f0aee 0x1aec13d82511022 0x12ec3878313062a 0x2c425184170202)) (q (w 0x11cc18e8321081a 0x1622119c2370762 0xc4430082290a96 0x1aec3994c6784f6) (w 0x141463ec25118eb 0x3236191831d0246 0x219a4a6c94d0c5d 0x319c408894d191a))))) (q (q (q (q (w 0x18c431783b10ace 0x253421f885e929b 0x8cc42d8237014a 0x18bc41583b10016) (w 0xa8c14f87070c62 0x6840d382a10532 0xc6c31280d701a6 0x443c801910e2)) (q (w 0x10d41e684368467 0x32e06587b88543 0xc4c18c81ef1339 0x217a151c8710fc2) (w 0x35408084a3154e 0xa82151c3b10546 0x204442f85e313aa 0xa8c13b827b1056))) (q (q (w 0x18bc1d880150196 0x32e04e88710c62 0x218a151c4bf0f71 0x2fe4220885b02c6) (w 0x58e2f182a3086a 0x18965a68b4310b5 0x1b820b1c16308e6 0x110431788630a12)) (q (w 0x9e440882a3086a 0x177c0b1882b04d2 0x128a0b1c8430bc6 0xa8c21a8bf90882) (w 0x21c400a85e3013a 0x58c132882b0c4a 0x5404d809d012e 0x24bc324416390e2)))) (q (q (q (w 0x1284431885b0996 0xa8e18e8473093e 0x58c31883b10c5d 0x93c48e80e282c7) (w 0x32c0b1885e8a13 0x1d64358824e8197 0xc8411b82b50162 0x1df427f41638646)) (q (w 0x159c2c188670c82 0x12dc00a849f0c6a 0x217c22084350956 0x274191831d10e2) (w 0xfcc2dd462585c2 0x1e5c43a85830a8e 0x9e4408820b04aa 0xad4100882b04ca))) (q (q (w 0x1e2436b82f905f6 0x12ac25f8641002a 0x2042370c85f10e2 0x20ac02c826504f2) (w 0x2fe442d816311f6 0xb8418e885f0dc2 0x25c31288630f72 0x9920b1c09b013a)) (q (w 0x11044a1462584ee 0x1df62508b4c8dc3 0x12fc00a863710b6 0x18de2e58871086a) (w 0x217c31b843f10d1 0x1894415809d01aa 0x180c30881631086 0x32c04b809b0b96))))))) (q (q (q (q (q (q (w 0x32e2f085f88137 0xc7419080b115c9 0xbe464586ce82c7 0x1b84431863785c2) (w 0x216c2f1831d01aa 0x10dc1e680150efa 0x27404b8871086a 0x21a62f18299054a)) (q (w 0x19242428c0f0e1d 0x10fc431885b014e 0x31418e88690882 0x1ce2434c85f054a) (w 0x12140b1492f8886 0x1df425f80149287 0x218c4a1885b17f2 0x8dc42f85e30dc2))) (q (q (w 0x210c16780d51056 0x26c152829910d2 0x21c41198097013a 0x26e00088790032) (w 0x8dc16180a50a11 0x8ce1d5842681ab 0x10045a6843f094d 0x8ce1198424894f)) (q (w 0x20ac5af84a710bd 0x21f4431848b01aa 0x443c8019018a 0x8dc41544a78136) (w 0xaf442145098b92 0xa9443e87070efb 0x25c312877c8e0f 0xa9441587070636)))) (q (q (q (w 0x1d6430f8235046e 0x21f419183210c0a 0x120c4c887790e0a 0x216c43e886314ba) (w 0x1df610582fa8e0f 0x129c000870710f1 0x163c29044a78136 0x21c4648470790d6)) (q (w 0x1814613895290d3 0x8dc19183210956 0x1cf45138a209287 0x25364088cb50e7b) (w 0x267618e831f0a9a 0x254c42182770a11 0xc8439b873b0f0a 0x210a284c6050646))) (q (q (w 0x9e413d882b1286 0x12ac2848cb51022 0x14245d586008a13 0x2eac2fc4509933a) (w 0x142443585e10a82 0x15344a6886a8a13 0xc7c5d5860115ce 0x178459e4943863a)) (q (w 0x9dc5118842933b 0x138c23980d51056 0x14244a18bab018a 0x14f406540d590d2) (w 0x129c06a88748a13 0x21e404d887d0032 0x12e43dc40018002 0x48c63e401990be))))) (q (q (q (q (w 0x3fc275409b995e 0x82c3cb83f50f72 0xc7c28d89070aa2 0x21d206ac86702be) (w 0x129e65a886b0a82 0x1641b386e5133e 0x21d2372c31d063e 0x1b9637288110a9a)) (q (w 0x218a4a1c4b901a5 0x26a4eac44104aa 0x27544158237015a 0xd4c219409b90ce) (w 0x2b9624f801113ab 0x46c072c13701c9 0x2cf62f185f895cf 0x2d0e025822b0311))) (q (q (w 0x20440a3879710ea 0x149453e83670236 0x267c12086e9196a 0x1c3c382870b0d76) (w 0x218c42d80ad082a 0xc8418f8441087e 0x178c2fc8323063a 0x264c4a64bf99056)) (q (w 0x178c18e831f17f2 0x11042fc494d8dca 0x264c4154bf98bc6 0x16c1798796981f) (w 0x130407780490096 0x166421d84ab08d6 0x26c40881570a6e 0xc7459e843f10b6)))) (q (q (q (w 0x13d42ec83570bc6 0x3be5fc887510c6 0x21f4179c5770a25 0x24b40b68a5d0236) (w 0xd9c37786e70d36 0x10fc42d809b00b2 0x51c18e831f167a 0x218c43a85e30a6a)) (q (w 0x14d40ab881117f2 0x2534435835701de 0x217c2f180010dca 0x3be12e85128137) (w 0x1b96002800d0171 0x71c2e7850b0bf1 0x15f41a3494d91fe 0x14944354a5d8aee))) (q (q (w 0x244458081ae984f 0x35a580c8710fc2 0x31e2237c61108de 0x319e1918321046e) (w 0xf9461289e51829 0xa6414f831093cb 0x1e5c63cc6b501a2 0x21d413a822913ca)) (q (w 0x21c43f08cb91022 0x217464349e5801a 0x1dac3b486bb0e42 0x8dc63385ed0c06) (w 0x18ba4f2c9e51056 0x321464984671856 0x239c302887d10ea 0x180c3b587610d76)))))) (q (q (w 0x3411b8c670bda 0x31f61b287969857 0xa7c03d80f901fa 0x119c25080d70022) (w 0x21c4237897908e6 0x321625587b9001a 0x1e5c13a822918f1 0x32e41b2881110ea)) (w 0x21f424588710fc2 0x34615882b190a 0x9e593ca 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,10402971715),(1,220456510832644),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,657604719426961424),(12,15101321283),(20,62871669684270893737582734),(24,66800826099900788803485832),(25,1531277205324840980),(27,76472970796818191319736488),(33,113260906021007),(49,66524480446514),(54,125356473065513),(55,62871263855894124295159943),(57,4746623651983288989274405549965447),(63,102266662445202),(66,8301967182757513920671),(67,3579091739247529984008),(69,1121531562716307625),(77,16711376963),(101,136904768807128),(106,38718390323765428410047123669907742728),(109,13134536697925876686916),(114,881468018100270962431310192676),(119,71335183677961894706487477),(149,10773132750418941878276),(150,10773348923201055662084),(151,10773348927599370608644),(159,810742502202318980),(160,131957436063918),(161,1026915284316102788),(162,1026919682631049348),(168,1324114368627277863),(173,15385147558008749203476),(174,126455515504774),(176,210013029646395),(177,3394583752368550486066),(178,210013029670971),(179,235850613440580),(181,15975096563157124284424),(188,1711436585126035516),(203,19864559651),(205,14499618255385133416482),(227,9335065929974743072916),(241,170427658133519),(243,21475369008),(245,128452426897000134244352014),(272,8633945523490613641361),(281,972894631594926228),(288,3481929),(289,138555311210682),(293,27807507699143586621849612),(298,1026938924687958057),(299,229254349103186),(328,18925707291),(329,126035017979635242799349786),(333,68725986828348),(336,1108004270019068111),(337,1139532215517691971),(363,138551351550127),(374,8191219155523746390158),(377,9335137996365948010660),(397,80273342496835),(402,887298196832829572),(403,896305396087570564),(404,950348591616016516),(405,124804368744580),(414,11953940565911115702276),(417,125358554316997),(418,116561924366468),(419,125358017388676),(420,125358554259588),(423,179227241070663),(428,1711498158918041660),(429,126457663250566),(434,53332488511505),(438,8389599297),(440,2398355979150169522184),(443,55617265986644105547710549),(444,15053020595190753755202),(446,923326993851793540),(449,932334193106534532),(452,986377388634980484),(454,119860593524899),(465,126034501605920164077404172),(485,68010268680582949835636895),(511,219908366041171),(517,981902380739747986),(519,126035018141782973071532082),(537,122060287959238),(540,169328817643570),(548,175930249584699),(554,1585320401255923739),(558,1878030185027371028),(559,124826092304153396034289690),(567,139105066508434),(594,138553499295956),(595,1612425571433209897),(596,3088737),(614,35738154844198),(633,1769970735361318978),(635,15436906723),(644,136904701681880),(646,76473745600617077198487733),(660,25636462686),(661,8560320698775009263749),(662,8389402689),(694,1639378441399468108),(695,1639378441399468076),(696,1639370194458083372),(697,1639378441399271468),(698,2515288693821595319438654726225964),(708,1080994217999302828),(709,1135039063399170220),(710,1135037413527748780),(715,1648378493358686254),(720,131957436039342),(721,131407076245678),(740,1878068121400131634),(761,2433145),(778,136904768676053),(784,197367035363336),(786,9187347846801680384148),(788,454900948511514632),(795,436895897663053884),(796,7084364973703489855555),(803,213859441065988),(804,186923486978116),(805,216058464321540),(806,218257487577092),(807,169337474949173),(808,14352044302795457003554),(809,222655534088196),(810,224854557343748),(811,1603340847750471748),(812,18790817812),(813,436899746759081992),(814,563000536660975669),(815,414377899525832712),(816,8191223667919399559310),(819,175934544551998),(820,3547409),(823,3449113),(825,3514649),(826,3547417),(830,3416349),(832,3514653),(833,3547421),(835,3252517),(837,3350821),(842,14610298719827390726178),(843,3481897),(845,3547433),(846,14352044320389790793794),(847,14499618272979467206722),(848,114860497212369227316109332),(849,14905446625006743552034),(850,15089914065743839068194),(851,14794766178158820032578),(855,7121298999746992791697),(857,18790916137),(858,70729281719430106718658705),(861,3547445),(862,224307217809479),(864,3449143),(867,12544222866021097775172),(868,14942340130748496445506),(869,80273342496803),(875,3547457),(876,1720568579890094159),(878,2990405),(880,9187586557925178097823),(882,12080816263),(884,169330495365156),(885,12081062043),(886,2695289),(888,218259098599507),(889,3285359),(890,14610298737421724516418),(891,80273342496875),(892,756685010740740136),(893,1026900988382969956),(894,954843394345042004),(895,12433582936723997425730),(896,864771401797632064),(897,1134987379439861884),(899,13208945243537394942019),(900,210021687205950),(902,68727664713781),(904,131951194325124),(905,12950091770787864870978),(907,117657543164036),(912,3514721),(913,1035908187637710950),(915,1008886589873487968),(917,15385071001765033975876),(918,3449189),(919,3481957),(922,3449191),(924,9335065929974743187604),(925,3481959),(926,197367035363369),(929,810728206269186100),(934,114861087508175734845055012),(935,9335137989768207073493),(936,107605761626495690282967060),(939,66524816048176),(940,1860053722890649650),(941,107605761594952351419375657),(942,262463237560108840345925861380),(945,563017031751532604),(946,9335106449725394895010),(950,15385039458423552778281),(951,1117012568181407864),(952,3137917),(953,1333121018595975206),(954,626470506108633892545824719017),(958,1441187619047546897),(959,9335178533160573698252),(967,76473413554725100480798868),(972,544968543817842708),(984,86871217586308),(989,3136239255646816747556),(1007,66524480446484),(1009,828761848245551251),(1017,122105418783587037975224354),(1022,8449437547607555735699),(1023,66524816064572),(1033,76473450488747290592059524),(1046,6789217068525546537093),(1058,8892344075504718643407),(1070,193528878342238),(1072,210022760923198),(1074,29058834440),(1076,8892344073304956518467),(1078,8412562077158187901096),(1081,262468981064678267941168627716),(1083,53332018856004),(1085,1116972980930379896),(1087,50583239688200),(1132,3547447),(1133,154487894016080),(1134,436900847075622920),(1135,210015110283326),(1136,1531291499445788740),(1137,114860497212360430753292365),(1138,210013029818430),(1139,3416421),(1140,1387155418501259314),(1141,169330495422517),(1142,3383607),(1143,2547993),(1144,3416445),(1145,1589839396126556220),(1146,1589839396126687324),(1147,4612235516962065334364),(1148,6287809450645927053861654672744452),(1149,53332018757640),(1150,1013432525396541492),(1151,9335115471769868869780),(1152,3383679),(1153,169329153187890),(1154,12545173132139743944757),(1155,3800484181232660586504),(1156,1067452076055625780),(1157,1067469668241670228),(1158,139104798736604),(1159,1134995625105686592),(1160,8633945526239057166495),(1161,1612349146651205702),(1162,3137657),(1163,2629753),(1164,2891897),(1165,1116981226327769152),(1166,2531613),(1167,9187586561774072807636),(1168,1441187618913329169),(1169,3137889),(1170,210562987049040),(1171,549490835948290108),(1172,3449141),(1173,1603336998251692068),(1174,3416405),(1175,9335174021313602404500),(1176,9335137996365948010692),(1177,3579091739246523301948),(1178,2398355985748044693540),(1179,1391648023146627120),(1180,210015110414430),(1181,11363433067675541118981),(1182,3449173),(1183,27808430166961558508437516),(1184,25692699239112873404039188),(1185,8302039255747398951058),(1186,3579082728199984545812),(1187,3407993),(1188,2531449),(1189,563016480385048643),(1190,5132066193082741935316923462606996),(1191,210015110414398),(1192,210014908956737),(1193,210015110283329),(1194,3137857),(1195,66524816064560),(1196,1711436584052219964),(1197,1112492474403037332),(1198,70729281728435107755532450),(1199,544964695325704212),(1200,66524010545172),(1201,66524010323973),(1202,8120705072),(1203,8892199941622327484576),(1204,163281637883942),(1205,169328347742228),(1206,1139543212245614780),(1207,139104060145843),(1208,2150158270771006118241827568320546),(1209,136903694934200),(1210,959370087072440467),(1211,153935184723973),(1212,1139548159443738805),(1213,139104999931965),(1214,1013429227599372355),(1215,1032498819066746063026261762116),(1216,1603336997244919844),(1217,76473192157747075364536482),(1218,76473819410098725051506850),(1219,3416373),(1220,1139543211641512124),(1221,2793781),(1222,2924885),(1223,30528992889958886600376340),(1224,3514709),(1225,1121531562716209321),(1226,139102986403949),(1227,3449209),(1228,76473671809121789301661864),(1229,544986138151632916),(1230,136905372786904),(1231,3383655),(1232,2941285),(1233,210013231210558),(1234,9335137999664684245200),(1235,210013029646387),(1236,9335052421375286984858),(1237,9335065933273479381197),(1238,15384967400829514850324),(1239,1585335794821480533),(1240,3121461),(1241,68727664812085),(1242,68725986730034),(1243,8389402677),(1244,68727597662268),(1245,1391681012522254396),(1246,21475369020),(1247,35738154868756),(1248,1711436586065600572),(1249,208915598639164),(1250,208915598770236),(1251,1711489367120257146),(1252,170428664791078),(1253,35737483739174),(1254,1387155418031472676),(1255,1585320401323008017),(1256,4612235516959917588540),(1257,68725986828350),(1258,999917878962151559),(1259,2629929),(1260,99140219243152839676264515),(1261,9076816018191838306482),(1262,1387154318989631508),(1263,13540387581146570522690),(1264,274854729019115366590001463342),(1265,3449161),(1266,64382421035823622838296643),(1267,8228216242957416915008),(1268,3137847),(1269,66801010733996155004666020),(1270,32039854985043497655222276),(1271,32038969451239472898523140),(1272,9335106447525834768546),(1273,3449129),(1274,153937332576264),(1275,37783433354953239219109968),(1276,4612235510914415722556),(1277,169328817643556),(1278,990912328840544404),(1279,2793801),(1280,216195324518236168),(1281,10920927384338228887560),(1282,170430946590758),(1283,170428463489062),(1284,13134536697924198768681),(1285,1261125553071923220),(1286,208915598770268),(1287,170428664815654),(1288,9335160511064878760114),(1289,1531277205324841013),(1290,1026926273861558336),(1291,2398355985748044693524),(1292,4612235510914550038588),(1293,1121523864994226360),(1294,101716705206406),(1295,68725651284028),(1296,180324605132841),(1297,8389361729),(1298,193522435891294),(1299,3514697),(1300,72542670448852050480717840),(1301,180325276237865),(1302,136904768807096),(1303,29058301960),(1304,4612235508165166727176),(1305,1531279404817883156),(1306,27917451272),(1307,1531279404817883218),(1308,21476286529),(1309,186923755470933),(1310,193528073035868),(1311,3121493),(1312,4706086072895540145821421006397460),(1313,114860497212360430753120276),(1314,227055459901478),(1315,596759038729728524000859619472),(1316,102770058275970783453151252),(1317,869298093920936096),(1318,1026919676791791668),(1319,8633945525140149616802),(1320,623994626362167588914137006252),(1321,1477236208819552264),(1322,7748182558004821513694885544558626),(1323,8892402627796626964589),(1324,21542109192),(1325,14020088513049064480837),(1326,1139543212782297220),(1327,175930249584702),(1328,436899746759098436),(1329,1531305793096949828),(1330,810727104274112564),(1331,1108007568621101269),(1332,70730683680981960566825122),(1333,187472437223460),(1334,18791178248),(1335,18791178281),(1336,1711498158918287452),(1337,15385147558010427047996),(1338,9335178522164785799314),(1339,18791604244),(1340,436895898468384788),(1341,2531609),(1342,180326417072145),(1343,2924873),(1344,4612235510914550038593),(1345,1878051627853185044),(1346,11275468809),(1347,436899746758688776),(1348,9335097462319832473764),(1349,193520556818517),(1350,106398017173118718021640212),(1351,18790916104),(1352,117661570228358),(1353,238718270457413640),(1354,18790645765),(1355,95668787273862),(1356,109413085282471),(1357,1531291498975887380),(1358,8560320698774472663204),(1359,1044961022799618212),(1360,68010194893611054185111712),(1361,1013428127954141332),(1362,197370525368382),(1363,136903627808952),(1364,1085498367650930864),(1365,131957435981998),(1366,19931496456),(1367,8523404687681584226503),(1368,162730942472230),(1369,8892384591956164354210),(1370,136904298913976),(1371,1139511872942645421),(1372,62870636662092569238446216),(1373,1531292598487629844),(1374,1121531562246709432),(1375,136905372786872),(1376,1121523316177813670),(1377,3121509),(1378,74357239914028594649227462),(1379,13135613059885548470292),(1380,9076811512392852226209),(1381,8892199942722308792465),(1382,869298644079460476),(1383,102767107247278954608328724),(1384,2150190453584585897409895756742660),(1385,70729281737446154495582353),(1386,274853821881965740856030101538),(1387,12581242475300793319484),(1388,7707625167042179892444456842395668),(1389,2924825),(1390,1535786853340037188),(1391,596757828217290738655873466527),(1392,8302007728900270194847),(1393,8892344072205848141984),(1394,5132029053672526878334304397222023),(1395,107601076428255732718665795),(1396,7121298997547902492832),(1397,103366442524835),(1398,1130538760897487046),(1399,71938096822548198350643345),(1400,1130506872912519316),(1401,68727597604924),(1402,68727597678654),(1403,1108009218291196117),(1404,846777897163235461),(1405,1139548160853319868),(1406,9335115454175535079588),(1407,9076843046387410083975),(1408,549703714976468750440353292355),(1409,3506297),(1410,66525822763016),(1411,228706606759998),(1412,8560320698771720708229),(1413,1535796200598241372),(1414,1022420481855627428),(1415,1022418282630906004),(1416,8744770121815262077088),(1417,130303671771268),(1418,8892371100950437871782),(1419,1873557925038669862),(1420,8449437547608159715461),(1421,139104798736572),(1422,1612349146651205670),(1423,3375225),(1424,1080943079768596521),(1425,8120705077),(1426,579423947584183263095757750431),(1427,1531292598487629877),(1428,9076870068535266418886),(1429,8892199939423304261792),(1430,1130533264211607716),(1431,9335115476717939490980),(1432,1135032458745126981),(1433,18790547461),(1434,1612349146651205673),(1435,1067476271821963476),(1436,119861130412236),(1437,108312969494662),(1438,136904768684247),(1439,162730942472227),(1440,968371786755506323),(1441,72846340682231216505757705),(1442,186925366026322),(1443,108210667235642776568184879),(1444,563003286044246078),(1445,53332421550142),(1446,1121517267924459668),(1447,1531277205727518788),(1448,23623114843),(1449,193520556793941),(1450,995342251456626696),(1451,3579091739247865479188),(1452,139102986404027),(1453,108313439215748),(1454,1612345298024710185),(1455,959366236432547907),(1456,222655534088213),(1457,162730942472228),(1458,215511124787271),(1459,8117540287063797440645),(1460,9150589481488032718968),(1461,981897982156210240),(1462,210027525054511),(1463,1477236208819634217),(1464,1603350193599430733),(1465,1108007568553951303),(1466,1135043453593067613),(1467,3137817),(1468,1585335794821406800),(1469,208915598762076),(1470,1711436584052072507),(1471,208915598639163),(1472,229256563884124),(1473,210014908588079),(1474,186925366026307),(1475,1333122117302255624),(1476,18791702536),(1477,3088743),(1478,37480722203628425615786028),(1479,37480722203630075017445425),(1480,180333262274568),(1481,37480722203628425615786033),(1482,262460819560873139399983120400),(1483,262462633281657466569179283472),(1484,238048629997628),(1485,20804231206),(1486,237501894344766),(1487,186931204554819),(1488,10920657160112907026437),(1489,1531274456948449348),(1490,436900846606352392),(1491,74357498236003469619675302),(1492,8634103167071704154212),(1493,136904298930243),(1494,1612345296145506342),(1495,15385147562958699274317),(1496,130307430326404),(1497,1396143375564267558),(1498,1080983771162443908),(1499,103912238424156),(1500,1612345298225864751),(1501,153937332477957),(1502,5030565002197725969659338605764675),(1503,544994935452770340),(1504,6896281739058667973788144832249860),(1505,13209454080476299665487),(1506,3088665),(1507,1603340847884836932),(1508,119687567288490562035482690),(1509,37480722217145821701881900),(1510,175926222913583),(1511,15385039471619370262605),(1512,76170185763930494244798588),(1513,544961945942671368),(1514,1265537886321950728),(1515,3088713),(1516,1720568578346590287),(1517,114852565098902885035974693),(1518,195720251220036),(1519,210014103388219),(1520,2941049),(1521,8892371093253319286929),(1522,8412688192243149996164),(1523,269902968788186869195566759980),(1524,269902968788186869195566759997),(1525,1837529677708247086),(1526,1477236207812411397),(1527,139104060145851),(1528,3800484180132679155720),(1529,64382642513860942950875268),(1530,23958028296),(1531,626473226634512921529914081442),(1532,136904768757975),(1533,136904097587413),(1534,180333127974920),(1535,74357498236005667501834374),(1536,8634103167071704154309),(1537,579424855201029313284707827860),(1538,197366498344998),(1539,14942340134597927993410),(1540,14610298741271156064322),(1541,463906498968625160),(1542,968389929234120836),(1543,9187586561770380615732),(1544,1396172513696170031),(1545,1612345298024800335),(1546,22012362819),(1547,7674638256168252850309),(1548,10773389459995748507652),(1549,1013431420313952321),(1550,1531279404817883141),(1551,66526963810396),(1552,14020088513050138124341),(1553,131407277514886),(1554,193520556818449),(1555,13208904638571102101542),(1556,1139548160853319900),(1558,1603411766250586180),(1559,74357424381469331744678022),(1560,9187514495383337328774),(1561,8892375604550803300525),(1562,75264709141079201391853665),(1563,1062977070912282788),(1564,1121531563320582328),(1565,1121526065091354820),(1566,1108004270019092678),(1567,7859128219301800099880),(1568,1121527164602982497),(1569,136904701681848),(1570,37480722203628425615786021),(1571,9335174030110769250488),(1572,10810269458237556883522),(1573,1139540463198052540),(1574,186925366157397),(1575,1603340847884836900),(1576,67078330368062),(1577,68727597809726),(1578,1531276106215890964),(1579,20804255779),(1580,125352446623811),(1581,8302034751047723122833),(1582,8120868931),(1583,2547833),(1584,9224480049372071608498),(1585,169328817643540),(1586,66525151657992),(1587,67078330015797),(1588,8120721416),(1589,53332018757673),(1590,68725181521980),(1591,1535760461839351828),(1592,990910679573217413),(1593,8389304385),(1594,2924853),(1595,68727597703228),(1597,123709622493251),(1598,79171347513411),(1599,8634058124478225891395),(1600,123708011454531),(1601,169337474687026),(1604,21476384833),(1607,11807055755334630735937),(1609,1603420571739988035),(1610,8120705084),(1612,544994935318528068),(1613,12684566593),(1614,1139548159443148865),(1615,1139531112650842177),(1617,22013419587),(1618,8892344075504718184593),(1619,229256563695683),(1620,1860055372158091314),(1622,1040450275608510662),(1624,1067452079008948356),(1625,186922681524277),(1626,196819494133801),(1628,8120721449),(1630,11275280451)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2666490,get4 s2666490 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2666490 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c43178467166d 0x1c3c34180e3054a 0x11bc3248485014e 0x130c00680c5063a) (w 0x279442d894b10fa 0x252c29688429297 0x21f404d88790002 0x2cde006846e93cb)) (q (w 0x18c2615c91512a1 0x12fc14c80110546 0x12ac23580d301ae 0x1ca151c00d10e2) (w 0x21d402d822b07da 0x3e40838cb91022 0x440d0829f00f6 0x119c1d880d301ae))) (q (q (w 0x3443886310c5e 0x2cdc1518c9b0986 0x21e44a5884313ca 0x1ce42f80010136) (w 0x18c2083c46b1285 0x11bc53a42a38532 0x2c0416886308763 0x342235c101019e)) (q (w 0x11bc1d8846b0546 0x3e2151c00d020e 0x35c008829f00f6 0x2b9426e849f01a6) (w 0x41c151807b88ce 0x1ea069c00d10e2 0x316203dc00d020e 0xd4c2b380110b06)))) (q (q (q (w 0xa644be84330c66 0x34083846f01ae 0x210c64f887100f6 0x175421a407b81a6) (w 0x1ec42f40d38b96 0x26c43c807310c6 0x2c4431a407b8002 0xec636b8a5e8547)) (q (w 0x11ae43c836d10f9 0x11aa237c2bd18c5 0x42235c09b00f6 0xd4c42d84670936) (w 0x289c2198b8513b2 0x1d843b48107125a 0x3443885ed10be 0x1bb465141078202))) (q (q (w 0x210c08387b88ddb 0x218c03d887d08d6 0x26c43c800100e6 0x21e44be84468003) (w 0x218c000807b98f6 0x1ea000c09b00e6 0x8a42dd40738bce 0x19d45c4842480f7)) (q (w 0x17b442f876b0802 0x1ee407f879700aa 0x1814615409b90b6 0x11ae0088868820f) (w 0x26a376c6ed09d9 0x26e03986ed18ba 0x2044376cbe11969 0x306c04d486990d6))))) (q (q (q (q (w 0x250c64088429287 0x252e0088c7e9287 0x21a629d854910d1 0x11aa4bec57717dd) (w 0x252a235c3e910e2 0x125424d885f15c6 0x17ac3b0892d173e 0x11cc03988711286)) (q (w 0x21c44a540738136 0x250e25989a88137 0x26a039c07310e9 0xbda4a5c4b3096e) (w 0xb0c0b149d985c2 0x58e239849f10fa 0x108c4f2c5d50c59 0x216a52fc3a50752))) (q (q (w 0x138a0b1c49b02c6 0x58e11b81630032 0x21aa53acab510bd 0x2042572c541196a) (w 0x2ad42fc8279094e 0x1c144cf885f0bc6 0x126c42d80a7082e 0x20ac00c84e308e6)) (q (w 0x21e418e832102c6 0x252c42f401980e6 0x151c02c80d482c7 0x129e5fc885e81ab) (w 0x9dc408884301aa 0x129c43c40d584f2 0x268450444a780e6 0x15344338811196a)))) (q (q (q (w 0x35441584a70a8e 0x21ac191831d02c6 0x21e400c8875133a 0x1cc43c8a7500e6) (w 0x3560e9858a8033 0x217c253c4070869 0x11ae23588749297 0x1cda4a5c0191296)) (q (w 0x125442d8cb5194e 0x173c2f0847110d6 0x1cc43c80010b96 0x252e00c846b1296) (w 0x217a4d0c49708d5 0x11ac3078471080e 0x21f400c80011342 0x17e20b1c1631296))) (q (q (w 0x21d403988790a9a 0x17fa0b1c1631022 0x1814386446b8a8a 0x58c2f1885e8e1b) (w 0x21d20b1c07310f2 0x2eac00c816307de 0x2e7200cc07310f2 0x2494321407391b2)) (q (w 0x17442fa826482c7 0x268613b85fa9297 0x217c30a88fb10b5 0x16400c8863063a) (w 0x29d43108ae494eb 0x21d418e831f00b2 0x15346598c0e8c43 0x153430a885e94eb)))))) (q (q (q (q (q (w 0x2b9643a86211022 0x29d4387867513e9 0x217c2f18ae510b6 0x303c310881110ea) (w 0x178c31088110a9a 0x63a4fac87510be 0xc8c18e827915ce 0x29d4385872f0a9a)) (q (w 0x1543cb822b0096 0x51c4e4884295cf 0x46c0c7818904f6 0x2b9c41582370dd2) (w 0x12c02a87970456 0x1c3c46c86bb13ea 0x1534572885b14ea 0x217c2f186211022))) (q (q (w 0x317443c462190ea 0x8a42db49f58c42 0x14842b388110b1e 0xc7418f84ff0dda) (w 0x1bb631088790646 0x16ea53acbe318f9 0x21a42bb897d1566 0x29d443586ed10ce)) (q (w 0x26c26883db0f72 0x1f8423984a10932 0x1d84473885f10e2 0x1da4390875f133e) (w 0x218c4fa885b0bda 0x26e31088790032 0x25b431a8c2d10cd 0x17b43b088e70136)))) (q (q (q (w 0x188443c8323063a 0x1bb611b80628137 0x26c15282cf1056 0x210c310887910fa) (w 0x21a412a88108137 0x159c2db85b10452 0x134430d858f07b6 0x20ac136848b18a6)) (q (w 0xc843028c670eb2 0x1d7c42f88430646 0x1da4390876111e2 0x26c00c88630bda) (w 0x2ef204dc62110f2 0x216c17882351936 0x188443c809b13ea 0xc8c1908ca884ab))) (q (q (w 0x2d7c17886388f73 0x21e44fa885b0136 0xa943ff46398c42 0x18842f688788fc3) (w 0x21bc3ee8b9490d7 0xbec0da82a916da 0xd9404d82e105f2 0x32e46498c8f08e6)) (q (w 0x21e400c88630136 0x21f21b2c5d70c42 0x1b5c47383650f72 0x18e4435876b0ec2) (w 0x2c7c48088ed04aa 0x27a12ac62110f2 0x2d7c12a831b047e 0x27d442d84010002))))) (q (q (q (q (w 0xc8c18e80e48003 0x188443c8cbd0236 0x1c1a04fc76111ce 0x8ac2dd85b70a86) (w 0x29f42b383db0f2e 0xc7c43384ff182a 0x644318323063a 0x1da4513876111ce)) (q (w 0x51c0ab8c2681cb 0x12c3cb822b0312 0x3944348c6914fa 0x21e4191831d063e) (w 0x400c88630c42 0x27c3b48a27133e 0x17b43108879197a 0x21e458f862110f2))) (q (q (w 0x26a000c85f0c42 0x21e4000882b1646 0x1462000c8750c42 0x16742d940198236) (w 0x145465885108137 0x39624e8422813f 0x18ca12ac37f0981 0x107c28a436588e6)) (q (w 0x2c00a86fc883f 0x3032260c88b0022 0x1794219843506ae 0x4dc11e82628c43) (w 0x1c1e108895c8c73 0x1e5e0aa82130319 0x14c429985e51521 0xb9417389708f73)))) (q (q (q (w 0x21ae01d813e90d3 0x144c437c5110396 0x25b431685d312bb 0x120c53949f58aee) (w 0x125c203894294eb 0x35e14f80d69287 0xa7e464800b1769 0x27023aec75d049d)) (q (w 0x187a4e0c6050586 0x8fc3654ae58582 0x2a062458a8095cf 0xec43c44b018c0a) (w 0x2c462a688008763 0x20b258fc3330a05 0x17cc0cb482d816e 0x4440858b1e8be7))) (q (q (w 0x2cde5a88b8c9647 0x148a2f9c5f30fa1 0x28ea5afc5eb1716 0x12442f48761125a) (w 0x17b45e280c2970b 0x2e5602980c29717 0x4345cecc5f1391 0x16243174b9f821e)) (q (w 0x9d41894bab893e 0x65c08082d90fa2 0x236434d87af18ae 0x1f6416785ef0ed6) (w 0x178c3f44bb5973e 0x2f1655a87e8977b 0x1a44476810f1391 0x42c086805902da))))))) (q (q (q (q (q (q (w 0x1f6413b8bc497c3 0x2fbe5da880517c2 0x2fbc3e882791789 0x17ea5dacbb5100a) (w 0x9e43f485e31622 0x2ef65de85fa978b 0x2ef413b8be10fb1 0x20025decbc50fa2)) (q (w 0x1fb45f7c06d0a8e 0x2ef45e287d1176a 0x804357878c976b 0x1a6c0b68b3f00a6) (w 0x42c08685f10ed6 0x1f6416782750fa2 0x2ed440282d905c2 0x2ef662f8c568d5f))) (q (q (w 0x1ebc5da88050d5e 0x2f165cf87d88d5f 0x1c1c18882d91779 0x1abc3fd81090c72) (w 0x2ef61678bb5100a 0x159c18889850c5d 0x239c62b850105b2 0x17b43b5876111b2)) (q (w 0x1fec0848bbd0fe2 0x201435781110216 0xc424c2c2cf176a 0x315c59f82d90402) (w 0x17b43b588d90d36 0x1abc16789850fa2 0x20145e28bb5100a 0x65c3e846af976a)))) (q (q (q (w 0x2cfe1cd8362930b 0x1f425dac6a707fd 0x9dc3ec827917c2 0x27a64f4863e977b) (w 0x1fb25e2c3ad0689 0x2fbc3e84be1956a 0x2845204b119622 0x178c58885fa97df)) (q (w 0x1fa45de8be1177a 0x2ef624584d09623 0x20123c6c78d07ca 0x2b9a5cfcb11173e) (w 0x554527826315f2 0x4240c3818f02ae 0x2e7c3ec82750ff6 0x3f43c687ec95cf))) (q (q (w 0x1abc404830f0202 0x17a3c6cb9f0fb2 0x14dc0ff804100ea 0x293c0aa859b0f2e) (w 0x150c57381350f1a 0x1f4413a88010452 0x1ebc62b819705b2 0x1da446c869b0e42)) (q (w 0x1fec08485ef0ed6 0x20142f28b9f0fb2 0x24644d747979622 0x1e5e3cb87e88fdb) (w 0x1ee629983c50f71 0x18e613a82c70c71 0x1b2a48cc04b1711 0xfc3fe8b0f1612))))) (q (q (q (q (w 0x20042a48187031e 0x1fec08486390e0e 0x4dc5cf87d904ea 0x1dac33a89188d97) (w 0x1b2c58888050bde 0x1c1c4008549031e 0x42413a81370c72 0x17cc5cf87d90ff6)) (q (w 0x2ed2084cb11100a 0x18144dc85c908a2 0x9d4114878d054a 0x149416c87d10782) (w 0x315c0cb8b230a46 0x1a6c473899f0e42 0x1da42b487af11b2 0x2efc3b587610ebe))) (q (q (w 0x42c087810d0bde 0x20243fc87dd0222 0x1fc45cf87d90d5e 0x201440087970fea) (w 0x942084c1091622 0xa944ca4197814a 0xed40ea858888a3 0x42c087895e876b)) (q (w 0x1eea2e4c1090faa 0x17ce085810f021a 0x10a2357c2b50499 0x117434946cb8baa) (w 0x1e364a4824c88bb 0x17223cbc3c709d9 0x17cc3ea45c9814a 0xd7c29245f38212)))) (q (q (q (w 0x1a5c397816d0a06 0x43435886b7133e 0x1abc086c1110216 0x151c2a087f10fea) (w 0x1f54085810f0c2a 0x1fa42f987e50212 0x1abe2a686148223 0x17cc3f281110fa2)) (q (w 0x153404541118fd2 0x1f643f485e30117 0x1a5c4c281118222 0x1f5408586e90d6e) (w 0x28421345f38212 0x4343148251065a 0x15043f887f500b2 0x100421f86150a8e))) (q (q (w 0x4443e885f30fca 0x4243ea810b021e 0x168a085c8010fd2 0x4362d985bb0792) (w 0x2b82087cc5f140d 0xec1a2411187ea 0x15f41f785ba8be7 0xa8e24f82a28c53)) (q (w 0x1ebe200843d0e71 0x1f5408585c91009 0xc8c27941098212 0xc8e2f08c348217) (w 0x1b82279c3a714bd 0x178463045c98bc6 0x1d3e24c874e8dc3 0x30c23ddc48d175d)))))) (q (q (q (q (q (w 0x155c2ba47d1801a 0x1f564018a288aeb 0x2fa3a6c1b30e99 0x14da05ec0bd000e) (w 0x2f3a05fc5330b9a 0x151c4fa45338726 0x1f6624688e28a6f 0x11d623a848106f1)) (q (w 0x2e5a3eec4f11411 0x1f9608482af0582 0x1d823f4c10916c1 0x27ba3f8c5ef135a) (w 0x5a412681dd050e 0x236434d86bb140e 0x1fd6084814d046e 0x1fd40b481b50499))) (q (q (w 0x53411b869b0d76 0x7a44b481688feb 0x1fe659a814d1772 0x94428180250ca5) (w 0x8dc349898711ce 0x42409184f10002 0x1aec49d87f48ff7 0x140a3fac001046e)) (q (w 0xd7e3fa873306be 0x149435187fb02da 0x8dc3fc84f1029a 0x42459a85590246) (w 0x2cd42ac835e8feb 0x13c40a6852502da 0x1ff6094825086bf 0x20062bf82250b75)))) (q (q (q (w 0x1d02402c54d0bf5 0x49408f85730c8e 0x2dbc28184ff072a 0x28ec38582410e5e) (w 0x42427886171086 0xd342c885209013 0x140c27f811f171a 0x185c421872f0e76)) (q (w 0x17243db48e389e2 0x1c2c56783fb1092 0x123c42580a711c6 0x2854404847d090a) (w 0x213c2a6880f108e 0x20262a3884d0a82 0xd1c471c3ad0c69 0x39424e80b704be))) (q (q (w 0x10fc036884b125e 0x24664248401154e 0x202249dc3db06d1 0x153440785471232) (w 0x202430a88489013 0x264c2f188489233 0x97457d49499012 0xcb428885190ba6)) (q (w 0x1b42bb805911f6 0x178c5fc85fb1096 0x211c4a4880f1092 0x17ca404c8091232) (w 0x144428989198756 0x140a4a4c577188e 0x9ca4afc25118ea 0x148a144c2870512))))) (q (q (q (q (w 0x77c0ee8969940a 0xec2878346930b 0x27d645a8ba88a1f 0x28162bf82d30c69) (w 0x13424cdc5c31335 0x2fca254c5e90952 0x296c2084a09816e 0x28a6478892d091a)) (q (w 0x12a252fc1b3025d 0x15ca573c48b07ca 0x170c28184ff037a 0x2c00a80169613) (w 0x139a588c7a70022 0x10f407247978f2e 0x2d8622b83fe9647 0x10ca5c4c2bb0c3d))) (q (q (w 0x1042194b9f808e 0x3ce07f80f29753 0x59e2f681670ed1 0x18b25d7c23911d1) (w 0x132a5dac77f0b0a 0x1d825dcc4cf0726 0x42452a4bbf8e56 0x2b560848ad494ab)) (q (w 0x191a568c10915a1 0x42400146478212 0x192e084864a8007 0x1952439c10910e5) (w 0x42432646558212 0x194e08486528c9b 0x1a92351c1090d45 0x42434a46a58212)))) (q (q (q (w 0x194608486508d2b 0x2f020cdc1090335 0x4244b84bc18212 0x1fce08487f292e3) (w 0x27b25cbc109172d 0x4244f749ed8212 0x21a6084886893df 0x16ea084c1090eb9)) (q (w 0xf744b8475d87b6 0x2f862c888c0979f 0x2fce329868f02a1 0x205a606c0ad142d) (w 0x23a607c8950246 0x2e643c44c1587ae 0x2c00887269733 0x1fca60dc8a9002a))) (q (q (w 0xb6e17c82fd05b6 0x164c17389e9140d 0x15dc2dd49e9829e 0x238e1d588e2984f) (w 0x18bc31a860f0945 0x30c609182509857 0xb60c6802d030d 0x10ca534c11514d1)) (q (w 0xc5261ac62106b6 0xb520e4c1d30392 0x1e3216ac19d034e 0xd5c29a478d824e) (w 0x165a0abc5e502ae 0xad44744c5783be 0x316619789ec91d3 0x232262ec06d1835)))))))) (q (q (q (q (q (q (q (w 0x8b44644c678a82 0x24b45244c698f4e 0x29263b587610d76 0x31d62af85650c5d) (w 0x144463cc5f30a25 0x31ee2b1855f0702 0x14c263ec5e51135 0x8a44644c7f828e)) (q (w 0x31a61f28c689903 0x14ba642c43d1135 0x1584643c531008e 0x317c1394c8b8ac6) (w 0x3236200889a98bf 0x10ea647c177152d 0x53462f4c9186ae 0x31d44684c5f846e))) (q (q (w 0x325e0a68a069927 0x291a64dcad50c7d 0xe1c1c08561045a 0x1540614a478abe) (w 0x31ea650c0ad193f 0x9dc3008a470886 0x151c288851310d6 0x291e2b1855f0346)) (q (w 0x1a6c651c14d02dd 0x15c653c5ef0ed6 0x8b458888210402 0x23341c0838b070e) (w 0x2ac44104057948e 0x32a602c8820948f 0x15e45a80571191 0x20841008ca9194d)))) (q (q (q (w 0x6fc15786a2994f 0x93428087fb0ff2 0x1a444c388e7133e 0x234409181690d26) (w 0x31d441d814d046e 0x1554100830704ee 0x1fe6410805709e2 0x93417281bf0fe9)) (q (w 0x23b44c38237192e 0x239c2808691133e 0x1fd627881230d26 0x48c5b180571042) (w 0x1fee41080570402 0x2ce427c8ab518b9 0x31761c083870716 0x208462e87fb1075))) (q (q (w 0x329c46687f900ae 0x23445668c7480af 0x1fd40b447f98352 0x15a3fdc123029a) (w 0x287430040579902 0x317608184ec959b 0x320602b8c67117d 0x2a4445484411599)) (q (w 0x14c42978c8b0646 0x158c1c385611902 0x2b3602b88bf0bc2 0x208402a82270f4d) (w 0x2322640ca2b06d2 0x289c64083db0b62 0x15842af85ef0ed2 0x329e1a58acd119a))))) (q (q (q (q (w 0x158c6538c7d0a5d 0x31f62b08057117e 0x5de0a38177148d 0x80459c85e50a72) (w 0x17bc3b5869b0ac6 0x31f42b08057117e 0xe1c1c58acd119a 0x8040bb4a478702)) (q (w 0xccc642888a82ef 0x14ec41089f51442 0xe2c1c383810452 0x22a44648057117e) (w 0x291c1a58c8118d2 0x31f42f78769144e 0x2342523cacd119a 0x3216239849d141a))) (q (q (w 0x222c6428c8d0845 0x5c4196833309fa 0x20844fa80551442 0x8b4114853b1622) (w 0x1dac34d82011192 0x1da4513876111e2 0x31f402b88bf0bde 0xe1c1c58acd119a)) (q (w 0x2c461a58a470702 0x2faa642c4b90f91 0x2e7c6474beb8d4a 0x2ce42f28c850a72) (w 0x22fc2b181a91622 0xe2c63e856100ae 0x291e5238381070e 0x14e41a58c691901)))) (q (q (q (w 0x22fc2b185610bca 0x306c0bb889b00ae 0x1da434d8a27148e 0x2b3446685ef0ed6) (w 0x31f41c083870716 0x5de01c834480af 0xe2e2af85650c59 0x21ae289886b0a21)) (q (w 0x16c2523c0c501e9 0x158419188a907ea 0x1d5a566c5630abe 0x2592588c8530402) (w 0x2334634c8530402 0x15c1178231159a 0xc9a566c1a90346 0x324a63ec039012e))) (q (q (w 0x27b2640c2a5057a 0x2c444664c858776 0x68c1188acd0a82 0x214c64081a900ae) (w 0x150c46441a380ae 0x259446641a98346 0x158c2b081a90646 0x22a402b88530402)) (q (w 0x24044d382728353 0x8c63b5875f11b2 0x15c63443238bda 0x2b362208a9092cb) (w 0x322c29781750bfe 0x23342f085450a62 0x158c1c3856112ca 0x2c8a0bac1a90346)))))) (q (q (q (q (q (w 0x100463841a38802 0x92420c41a9893a 0x2c8e011812a9623 0x31a60dc81bf0a01) (w 0x259446684411135 0x1e9c11588c89903 0x1b444f1833314fa 0x214c170820105f6)) (q (w 0x31ec45a4c8b80ae 0x320444588a91916 0xa9c15986a498f7 0x31ec21f889a9903) (w 0x27ba63dc965119a 0x53c4c38c8b8ffa 0x272c36782a70566 0x21c42aa82fb181a))) (q (q (w 0x214c0ba88bf0402 0x22d4056823700ae 0x5ec13c85131076 0x5ee2b1855f0c02) (w 0x264454885d1699 0x177c2e484ab00fe 0x1f242f1840117f6 0xbdc36a87211136)) (q (w 0x6b42b2883b056a 0x214c17082010ac6 0x9e4300409980ae 0xb840bd888b0132) (w 0x25944668c7b10a6 0x8e4568409980ae 0x6b6241865c82f7 0xdc22b2c64d1811)))) (q (q (q (w 0x534170885d80b2 0x5d445f88530402 0x26402bc0571042 0x5345d689c88133) (w 0x1d7c4cf876b11b2 0xaac15d897082eb 0x2b4619987dc9397 0x1a1e09586870d29)) (q (w 0x2eb6303847b0c35 0x26402b854d1191 0x15c4b288cc80af 0x2662e8826280af) (w 0xd6a4b2c6a50ea9 0x2b44d64c0d808e 0x15c2d988c898f7 0x285a646c55f0ac2))) (q (q (w 0x8dc49a4c8f814a 0x19cc32c4ca785c2 0x94a654c2530d72 0x151c4644cab8236) (w 0x319e6338c8c995f 0x1b9c41d88e715a1 0x20841ed8b6f00da 0x222c464854d0b6e)) (q (w 0x15842fe889b087e 0x13e464680570abe 0x226a568cc67117e 0x2b4656888a9156a) (w 0x2b4656885e31135 0x32345688caf1169 0x13fc53f836295a3 0x319e08d817094ff))))) (q (q (q (q (w 0x280a51bca3f146d 0x9dc41d814d0fea 0x1b413e4caf95a2 0x22d402c8caf15a2) (w 0x20842a088bf0a8e 0x2b4664688c90a9a 0x32c617e89d702e1 0xfd43d3820b1815)) (q (w 0x32bc4298ad11152 0x208445f88b500b2 0x15342a085470b6e 0x15c2af85611192) (w 0x1141ad4ad1991a 0x29c199865e991b 0x23341528062995f 0xccc20a4cb595a2))) (q (q (w 0x31d665a8c74996f 0x22a465ac48b0951 0x32ee56888cd07b6 0x52415287e51925) (w 0x8dc501824d02e2 0x1554036883b0246 0x1dac35d869b00b2 0x208456888cd0bde)) (q (w 0x22a429d88b50a86 0x16dc1c383f70102 0x158402b85b30702 0x1fe23f2c8c90abe) (w 0x10f421947f99976 0x222c44d87c90972 0xd2c45a8b6f1927 0x17bc3b48a271456)))) (q (q (q (w 0x20841ed8ad1119a 0x15c2af85610b6e 0x16cc29d85430fca 0x15c2af88c90ac2) (w 0x32ee028864c8fcb 0x147c6048cbd86d2 0x15545038c5311ca 0x239656888cd10e2)) (q (w 0x1e643c680a913dd 0xb641728315054a 0x1d643e480fd11ca 0x23443028b7113d2) (w 0x1fe441d823718ea 0x15542a488b509e2 0x239c46c83db10e2 0x289c3af89010ec2))) (q (q (w 0x17a43b583f70ed2 0x22fc4548ad1119a 0x15842db83870b66 0x1e361c080570abe) (w 0x83c013864b0d55 0x5b41b581b3130a 0x20840a6805902de 0xe041fb80810f1a)) (q (w 0x16dc1ed8871070e 0x1dac34d88d9117e 0x1da4513875f133e 0x157c2b080570bd2) (w 0x2b4446688c910a6 0x22d41998c928103 0xda41a5836b0a92 0x23342f78769144e))))))) (q (q (q (q (q (q (w 0x1e9c02a83db15a2 0x15c2d985b707ea 0x145a1c0c55f0ac2 0x154c0a6816d0236) (w 0x22fc2b183811042 0xdac196876b0d36 0x23342f78769144e 0x1e9c02a83db15a2)) (q (w 0x15842db85b307ea 0x93a1c0c0570abe 0xe040404387854a 0x2332040c8c90fca) (w 0x2c121c0cad1196a 0x306427f45638696 0x8e4126478d8a06 0x1f9611d82728f93))) (q (q (w 0x18f23fccb9b172d 0x25da41dc4af0b22 0x11dc2654853809e 0x2b419989ac91cb) (w 0xccc1a58c9293d3 0x27ba582c36b06d2 0x314c4ab85930e9a 0x239c438855505c2)) (q (w 0x1b5c224876111e2 0x2b4446685ed0ed6 0x1da45138b0500a2 0x1d3656888cd0bda) (w 0x2c16199847b1745 0xaec171802313dd 0x255c0b884490186 0xfd43d3820b05fa)))) (q (q (q (w 0x19d436b88710aaa 0x23342f6876b0d36 0x1d025cdc05915a2 0x81c0b84c198ca2) (w 0x1bfc1f34c75823e 0x49419d850287cf 0x15845cd85b68dff 0x1bd25cdc0570abe)) (q (w 0x133c23b8487077e 0x19345cd88a909a2 0x1641b580c3004a 0x19d451387211456) (w 0x15542f8876b0ed2 0xf6c56888cd10e2 0x15c2af85610b6e 0x22fc1ed874c804b))) (q (q (w 0x20842a488b50a86 0x15c2d985b7004a 0x96464855f0ac2 0xf6c01283811151) (w 0x15c2af85610b6e 0x1daa012c0811192 0xe0602c85f110ca 0xf841b5839909a1)) (q (w 0x30c06c80888e9b 0x1b5c33a866905fa 0x2b4446685f10ed6 0xfd43d380590416) (w 0x16dc04083db1042 0x232402b855f0ac2 0x1344239838a8113 0x22a42f887690e42))))) (q (q (q (q (w 0x15842db83db0112 0x233446480570abe 0x22601288d115a2 0x193419b80230a05) (w 0x32ec27888710186 0x21c42aa8c090717 0xcc406d84d08cd3 0x114c4a8433187c2)) (q (w 0x1bd2229c4cb1202 0xcc433484530716 0x21c42aa84f11786 0x1d84473876b0cea) (w 0x1da4390875f133e 0xcc656888cd0be2 0xccc44581a31135 0x1e9c02a836b065a))) (q (q (w 0x22a21c5c3db07ea 0x1da4513838b0662 0x152445f88b50bde 0x2242d985b70a86) (w 0x2324040802511a2 0x233402b855f0ac2 0x2b43f8402595a2 0x206027865280af)) (q (w 0x2f7a044c05906d5 0x1204268433185ca 0x5440cd868c8717 0xb8c16e86a28337) (w 0x15565a98b8c88a7 0x273a2afc5bd0a45 0x7a42914561890e 0x2e3c27f41e183c2)))) (q (q (q (w 0x1e9e199892a8cd3 0x1fc635d892d1209 0x20861df83c11271 0x314a432c56b0c39) (w 0x182430e487185b2 0x226e170863e9117 0x22a60b68a5f02dd 0x196245ac61904a5)) (q (w 0x22fe2f7876b0cea 0x2326159812704a5 0x2192466c0ad196d 0xaac44548658576) (w 0x234616783189117 0x1a52482c01d1741 0x28344674205840a 0xb940b0492b8aae))) (q (q (w 0x8dc08e88f882c3 0x28ae2c28516939f 0x19024e7c123139d 0x81252fc60d050e) (w 0xabc3e442058412 0xa946558b2e8413 0x1d123e4c57712da 0xafc12947458c9a)) (q (w 0x174c2884ad1823a 0x2e6e29d8510971f 0xbe25d0c585027d 0x13d45cd40dd81ba) (w 0x20dc484883d1737 0x940d74bdf906a 0x24460128910835f 0x293a528c02514a1)))))) (q (q (q (q (q (w 0x9456f4a4f804a 0x2b4e0128ad295bf 0x1d92592c0251649 0x944f84765804a) (w 0x2e012800a93e3 0x8824c1c0251305 0x940084221804a 0x5601280148023)) (q (w 0x300a5fbc02517ed 0x946004c03804a 0x1ad601286b49803 0x1c1a559c0251565) (w 0x945344707804a 0x29a611d8758804b 0x15c2649c39109a1 0x18245344cab837e))) (q (q (w 0x1d0e00587428c13 0x2c00a80110e45 0x54008874294d3 0x2c00a86f88e87) (w 0x18e43088baa8df3 0x84455b87071306 0x259e16788d112ce 0x2eae15382b30d45)) (q (w 0x140a65ac0ad1065 0x2b441e4cbf89e2 0x330e15587fe9983 0x3316109821f035d) (w 0x1be2663c1cb0c69 0x2bc44bc46f98022 0x86c4884af1859e 0xb243838b249993)))) (q (q (q (w 0x2bac4b34ccb85a2 0x6342a4814492cf 0x15242d94aeb830a 0x333641e88351212) (w 0x195262cc33518b1 0x6cc3ab4ccf8156 0x315c17b4cd18372 0xfa42744cd38c7e)) (q (w 0x15242bb8b8e99ab 0x6e40964b8f9852 0xe4e1c9836299af 0x2b5a66ccab30629) (w 0x2b5e59384910586 0x2a22516c5451459 0x166c2984cdb8266 0x337e25d8cd499bb))) (q (q (w 0x16da670c3a909d1 0x18ac1098ce38b3a 0x15242894ce593e2 0x28dc30f4ce78aee) (w 0x33a62a68600946f 0x18fc675c58f0a61 0x194c3a3857299db 0x11ae2f0846a99df)) (q (w 0x145428980391789 0x17342e88267178b 0x152c09b899319e3 0x326e4348c9a99e7) (w 0x24a56ecadd0821 0x234a0c0c1830302 0xfa46724cf592da 0x33de23084a299cb))))) (q (q (q (q (w 0x2b72679c27919e5 0x1541b44add8666 0x33ee02a879299f3 0x18440d7802519b9) (w 0x127c3a14cfd8ba6 0x2a9458e4cff892e 0x123423d8970954b 0x17fe2a585fe9a03)) (q (w 0x15c227dc4fb0829 0xfbc2764c199832 0x296652c82f89a07 0x23aa517ca2f0e1d) (w 0x152c2fd4d0594f6 0x1d762b3875c9a0f 0x61a684c4450c01 0x1dba685c113022a))) (q (q (w 0x13b2686c497093e 0xda2687c3ef088e 0x339c4014d1187ca 0x33241894d138226) (w 0x33260808ccb0632 0x273a665c99f06bd 0x7bc4c149cf8242 0xf341e284e89307)) (q (w 0x1ca434d8cca9a2b 0x13c409185010e66 0xc4c55b89109997 0x244418a48d191a2) (w 0xc7618e8c58956f 0x266268bc2770bf9 0x94a4ccc277059e 0x11443a84d198d76)))) (q (q (q (w 0x15fc488445184a6 0x346e31783110ea3 0x4fa68ec1010f65 0x20244144d1f8396) (w 0x14445d085149013 0x34862c785b29743 0x335e3748cd711d5 0x1f22691ca7b04a5)) (q (w 0x12ec1e54d2588e6 0x16cc2cd87648797 0x34a64be8ab29a4f 0x16ea695c22b0b75) (w 0x15fc0d74d2d8afa 0x2ae610c8ab89a5f 0x16c2698c1ed0b65 0x7e46984d338b3a))) (q (q (w 0xbe44aa89a69a63 0x2bea4aac2e1099a 0x15dc2e585cd12ba 0x238c2f9495d8a8e) (w 0x2bec2e985110a26 0x1be22f9c5470aee 0x14ec61b49a78c1e 0x34d625d84e2986f)) (q (w 0x1dfa69bc23912e1 0x2e8269cc62d0752 0x34ee0028ba1868a 0x2a262c28cc71511) (w 0x932663c23711d1 0x11b4205424d823a 0x24dc127409d813a 0x24de01a8b5a88db))))))))) (q (q (q (q (q (q (q (q (w 0x344a0d4c43d0351 0xc844394b5b8232 0x21ce2f28ba68643 0x259a5d3c61717bd) (w 0x151c4a4496784ea 0x26160a789849293 0x29521afc12306bd 0x31c41a34a558a52)) (q (w 0x108c1d686010a16 0x127431684430b9e 0x259a285cabd0b96 0x17344a44967859e) (w 0xf845c649499872 0x18d43088d2e97bf 0xfd46954d138c62 0x267c34b835e9a57))) (q (q (w 0x34f63a485729a5f 0x6ba69fc12104a1 0xfac2744d418b3a 0x164c0398c109a87) (w 0xe941a2407385c2 0x13d44378c369823 0x3516067847090df 0x2d664f88b59035d)) (q (w 0x18c26a3c0150f61 0x48c5494d498ba6 0x11426a5c0591527 0x28d4091898711ce) (w 0x1dfe307877e88a3 0x1be25fec34b17f9 0x1d926a6c4990942 0xc526a7c0f900ea)))) (q (q (q (w 0x1dc07c4d51842e 0x127c2604d538976 0x260c18c4d55892e 0x12843b749838626) (w 0x7bc0d74d578932 0x5041e2853883df 0x28b613d8a2c8283 0x6226acc473183d)) (q (w 0xae43514d5b94ee 0xafc3514d5d8552 0xcdc4c04d5f855a 0xd1a4c0c1290ffa) (w 0x8e41274d61874a 0x94c0d982fc9ac7 0x8b42dc4d658566 0x174c3018cec9acf))) (q (q (w 0x3fc6524ced8b96 0x4400a83249ad3 0xd061a0833f071a 0x300400a83290851) (w 0x30061c680110016 0x35ae24c84a10e85 0x23601a802f0119 0x2d445e44d6d868e)) (q (w 0x281a5e4cbb9099e 0x1226b7c2e70292 0x1261aa853907ae 0x3926b8c6531abd) (w 0x7d43b24d73868e 0x1ff26bac3170632 0x100c21140af815e 0x1a5c39d835e9aef))))) (q (q (q (q (w 0x14ec437435f8d86 0x9d4188486f8aee 0x4c41314d798452 0x27ac28b4d7b84ea) (w 0x24442eb8d7a93d7 0x8a413a8d791a36 0x1543d54d1b859e 0x6740d082ee9af7)) (q (w 0x15fc0e285b68343 0xca405c842885df 0xe3400a800b0022 0x108a6bec5830682) (w 0x35fe3168c711762 0x17e26c0c5d315f5 0x348c0614d8392ba 0x361615a80a51a47))) (q (q (w 0x172c2e785f51afd 0x2e3c30783408b9f 0x183c61445f59852 0x30ec2cc841b0682) (w 0x35fe4ce85771882 0x9dc2fe850d1331 0x5405c450d859e 0x1dac33a86b29333)) (q (w 0x2c4cc46b38bde 0x1e5c3a783ef1802 0x266624e830909da 0x16da600c5d50845) (w 0x2acc6714d8787a6 0x140a671c2c90eca 0x344a6c4c125066e 0x26c0d74d138eca)))) (q (q (q (w 0x174c3088cdb198a 0x318a04dc5490aee 0x36361528d8b814a 0x45c167827504c5) (w 0x31c46b94d8f8226 0x26c2fa4d73893a 0x364633a8a8e8beb 0x167c0ac83550a71)) (q (w 0x164052845082b3 0x11460918d8486ab 0x25b429b85d301dd 0x151c2bb8c29188e) (w 0x364e2ea8d7281df 0x266462586310afa 0xc242764999893a 0x365e3188d391b2b))) (q (q (w 0x108c2798d9511c5 0x26646cb85d51ae6 0x17540724999893a 0x2dc62586311762) (w 0x168c2db4d9584be 0x34d61f48d349b2f 0x127469c84f31b25 0x12744a6892e9b33)) (q (w 0x2794072492f8886 0x39624e83411afa 0x25361ea808f0209 0x27961f484bb09d5) (w 0x2d626bec57f0b6d 0x85c3b24a05940a 0x67410c802896b3 0x36766ae82da9b37)))))) (q (q (q (q (q (w 0x367e1f0848909a1 0xb7e16f820305f5 0xb3c01b4d9d9b3a 0x2440e880289b43) (w 0xb44167886a8053 0x15dc614896d0ba6 0x369610c81ae9b47 0x16226d3c0a313d9)) (q (w 0x159c28841c98392 0x300660086308b13 0x366a599c04f1665 0x81c17e4d9b80ea) (w 0x357c1274da98572 0x1f603e81fe9b57 0x36b61d483a50a21 0x2c008832b0a21))) (q (q (w 0x13cc1e480150682 0x8a403d85b30e9e 0x337c1a04daf8aee 0x36ce68e880e9b63) (w 0x2fb26dac7e91ab9 0x17d46144bed80a2 0x2a522facb5b093a 0x1a34347864b0fd2)) (q (w 0x1fa454a86528d1b 0x6ac0d38a048d1f 0x363e6c787da952b 0x36de10686510d51) (w 0x25c26c2c0591b09 0x8e449a4db985ba 0x8e610387f308a6 0xccc4af85c7131d)))) (q (q (q (w 0x26345e349358246 0x156c2ac8b5e931f 0x36ee1998bdc96bf 0x24e2594c5991651) (w 0x27742094dbd922a 0x37060a489ee9b7f 0x370e25a849509c9 0x15c21d0c3a100c9)) (q (w 0x12fc1ad4dc58736 0x2a926e3c435086e 0x14ba552c2e7029e 0x188a54cc5311532) (w 0x2c4248824f1362 0xb1c55946238586 0x2c965958adf164a 0x2c9e0588c6f164d))) (q (q (w 0xfe2574c1f515d1 0x31be1bf83850e9e 0x159c53f4dc9911e 0x18b4461833309e2) (w 0x30a42f2834b1172 0x227c1fc84a70866 0x183c1bf83851b92 0x139c07f84e307b6)) (q (w 0x2b6c64f4a7f892e 0x22540538333178e 0x16ac59e879d112e 0xe141fc899d1852) (w 0x125c316856706fe 0x31bc4404adb8c1e 0xfe456d85ab167a 0x125c316837f070a))))) (q (q (q (q (w 0x3fc2718a7f0c1e 0x10ca53fc49709ce 0x1e6c44080550ac6 0x3fc53f83db18de) (w 0x158e24b84e309ce 0x29c56dc0551715 0x7fc00781ae98df 0x10cc2f28c0d06b6)) (q (w 0x1e72606c385094e 0x16946068c6f98de 0x3ac07483f90b5e 0x29fc1bf8385019e) (w 0x138c27380ff0ac6 0x125c316863103a6 0x250c63740cf8c1e 0x3fc2b18a7f019e))) (q (q (w 0xd6a067c49709ce 0xa640688433001a 0x179425340d18c62 0xe143df894301a2) (w 0x33e06784970c1e 0x1da45138b7306d1 0x3a615287de81a3 0x183c41880a50c62)) (q (w 0x125c64e40eb892e 0x3ac4bc88490c1e 0x37a075c60f092e 0x1a0c08482530376) (w 0x2e2c3b580510d76 0x1d940ec80a50bde 0x25e44178631054a 0x1f9c4448c9d108e)))) (q (q (q (w 0x250c21e80c510b6 0x33c24b860f01d6 0x37e0298b8a818b 0x177a075c8170f3a) (w 0x2e2a0ddc1170232 0xb4431a4299950a 0x1e6a2d2c57f0ac7 0x29c075494380aa)) (q (w 0x29fe184863081d7 0x10f40d480b90e71 0x1fac3f38b738802 0x76c0b84c0d8026) (w 0x5c609180591406 0x18d2501c3090c69 0xccc5e34c6f8b06 0x37261e785b6993b))) (q (q (w 0x13a26e5cb8302dd 0x159c32b4dcd8972 0x24b44738635082a 0x373e08182988caf) (w 0x33a62dc4b718b5 0x172c57640cf8966 0x10626e8c62d15db 0x19d405580c30042)) (q (w 0x374e38d892d0e4a 0x32c26c5c2c31b15 0x2f02658c2070576 0x40c0494dd5983a) (w 0x13d429e852e9baf 0xb444884dd98bc2 0xd0424d84229bb7 0x936160824c9bbb))))))) (q (q (q (q (q (q (w 0x14aa67ec54319f9 0xc82587c13d161e 0x30c20c84130042 0x245648a8b6c9bbf) (w 0x37862e885dd0861 0x312088c0ff0221 0x14f428a4de3896a 0x163c25589389bcb)) (q (w 0x18e42a74de789d2 0x6140c582290e0e 0x1b440b418b84ea 0x203231cc8310a9f) (w 0x37a64178a4d0112 0x24d649a85c3196d 0x342a04fc547013d 0x6dc0b44d0b8452))) (q (q (w 0x1dac34d811f189e 0x30da627c76111ce 0x10040dd4deb8aee 0xe4e1cc83929bdb) (w 0x144a389c7130961 0x27126f7c1190226 0x37c62f4876111e2 0x304e609834d06c5)) (q (w 0x46408985770a2d 0x37d62c887129be7 0x25c263dc2b518f5 0xccc37d4df7877e) (w 0x37ee4d889c09bf3 0x2a7a6fec3c506b5 0x114a08cc1190226 0x122c5064a9f980e)))) (q (q (q (w 0x24d605689349bff 0x2e062f88b810ec1 0x1d8449688f10d41 0x34bc35b46a18bda) (w 0x8dc0cb4d2f8d62 0x48c5358934832f 0x29ae16189fa926b 0x6ac5fd84b30485)) (q (w 0x6ae2f184010376 0x2b820ddca7f09cd 0xe9c2734a7f8202 0x380e05c878e9c03) (w 0x12cc702c49509cd 0x38262b38a0c9c0f 0x362a548cd151521 0x34562f5876b0d76))) (q (q (w 0x2656239899509fd 0x377a705c47b0c3d 0x2ac3294e0d814e 0x384605386fc9c1f) (w 0x1682709c4b90f61 0x385629a852f03f2 0x2ad270bc43f084d 0x24b46264e1984ee)) (q (w 0x386e2208436989b 0x2e270ec43d0845 0x12dc21a4e1f848a 0x31761fa8c5c9c43) (w 0x186c2df85bd15b9 0x13c40f08b4695bb 0x8cc2878426968f 0x2c9e1618b268a1f))))) (q (q (q (q (w 0x1e3e221892f0f1d 0x24b447387a70821 0xf8424384d08f4f 0x2ca61a88b28925f) (w 0x6740e181cf0219 0x388e25e84a68387 0x89c18b81cb1221 0x385a0e5c0fd15a6)) (q (w 0x6742d04e178802 0xf3c1e984329c4b 0x2e1e02c8b869c4f 0x2b12714c05901a1) (w 0x1092562c5e506a2 0x252715c401092a 0x257a076c08f01da 0x126c6814e2d89e2))) (q (q (w 0x6fc0db87569c5f 0x27f624a89fc9c63 0x180219ec3910679 0x48c7164e338a8e) (w 0x15143e88e029c5b 0x9fc13e86150a9a 0x3492701c9990352 0x349620a8413065a)) (q (w 0x3792253c4b3094d 0x12f41a04de589ea 0x360e2a38d829c6b 0x101620280b50849) (w 0x12cc04b85cb08e1 0x25e2008e2b094e 0x2b5e2e085c715ad 0x2b5c59385bf0c45)))) (q (q (q (w 0x38de16780d495af 0x1fc639287f10e35 0xb84647c237191d 0x30d271dc2bd1c73) (w 0x1a9469e4e3d8972 0x31c404b80b89a7b 0x101c24a843d084a 0x120c3ec84a8812f)) (q (w 0xb7c60386a28fb3 0x39065c5883e9c7f 0x11841e383a70e85 0x391624a87429c87) (w 0x1cb63bb872d1939 0x6ba723c34b0865 0x1c843984e4983f6 0x39362a68b3c9c97))) (q (q (w 0x20f2727c27b0bf9 0x20c421f8e4d9c9a 0xcb45c78a4c9ca3 0x159c4c78648971f) (w 0x1dd42dd8b8f106a 0x130c1bd83ed0946 0x34b23bac22b105e 0x1dd43a14d2d87e6)) (q (w 0x28ea3bac22b1a5a 0x15dc4848a4d131e 0x263e41e88410ace 0x30ac2d982d50b45) (w 0x8ac6968775070a 0x327a3bac51b0986 0x1dd43c983e511b6 0x15340538485131e)))))) (q (q (q (q (q (w 0x20bc42082f1107a 0x201441e47759ca2 0x178c3ba882904f6 0xcb45d347759062) (w 0x236e24286491476 0x132c5b68c071ab9 0x1c6c17d82f91b3e 0x24b436b88d91202)) (q (w 0x121446d870f0e0a 0x20a430a882f05c2 0x1dd441b8a2d0a8a 0x20c442088391056) (w 0x210451788da8eeb 0x236e3ba880d00b2 0x2034517c059145d 0x1a5c5c34ba78eea))) (q (q (w 0x30c08d86711ca3 0xcb452685470a32 0x236c4c78ba70c92 0x29c3ba880d00b2) (w 0x2e246dc83d090a 0x1f441ad8c03000a 0x10fc2f184370542 0x26746c1874f0802)) (q (w 0x236c417843f107a 0x1dd63ba88311082 0x1cd646c873512d1 0x32da46dcd670f25) (w 0x1cf429249699612 0xfbc3a1473d89e2 0x15f46e8498f87d2 0x20c40678cff0e86)))) (q (q (q (w 0x12dc2194ba79082 0x20c42208ba71acf 0x1cf41a587751066 0x178c2fc8551149a) (w 0x110427c815f0a36 0x5343ba88331062 0x142c4cc827c974f 0x57c5d3882f0886)) (q (w 0x13e442087751066 0x2ad42208e02974f 0x20cc2208e4c9b07 0x20c45d3880d0eea) (w 0x17e42a3883c974f 0x20c42f184411c07 0x1dd44198ba7106a 0x39364ce883c974f))) (q (q (w 0x2e9c41b88310882 0x28ea3bac7751066 0x12cc4c74a3f947e 0x2e25d3c4e709da) (w 0x2d34638899d0fa2 0x11cc248882f0802 0x20f415e8a1f0eea 0x1ed2729c7751052)) (q (w 0x129c4c78e5594fe 0x4043da4e578bc6 0x394e72b8e529cb3 0x20f272bc27b08d5) (w 0x394e41884411ca6 0x16ec2dc81d31c91 0xf4464641d3852a 0x2b8c7178e44991b))))) (q (q (q (q (w 0x37a5d3c43d174e 0x29cc5834e45814e 0xc6418b82a505b2 0x299443b4b078c0a) (w 0x3926028836a94cb 0x23ce24188f3098d 0x380a72dc5470bf1 0x371c3da4e5d8bc6)) (q (w 0x20f44ce8be5000a 0x29c41784011cba 0x20fc41885e30142 0x1d64136864097cb) (w 0x20bc20b87051202 0xd2c21b83fb0802 0x18140a684f10e7a 0x1dd45f288310bc6))) (q (q (w 0x9b641f827b101a 0x2e1a1fdc99d107d 0x1cdc34d88f117b6 0x9b41ae85250e7e) (w 0xfec41b814d09e2 0x9ec3ba880d0c0a 0x9c4320426d907e 0x13f434d890102da)) (q (w 0x21c4fb87250e32 0x181402c826d098e 0x20fc3ba827b101a 0x380c41a4087907a) (w 0x20c42f1808704db 0x122c3ba4087907e 0xfee726883e86bb 0x326a20bca4d18d5)))) (q (q (q (w 0x187c2b585690512 0x236447887850c36 0x181439f87370e76 0x1cec72385248e77) (w 0x1dd441c882b09e2 0x12bc1fd8837029a 0xd7404384ab095a 0x20fc13d880d1062)) (q (w 0x1e2439a8782810f 0x21c136435d8c7e 0x21e41f88310bc6 0x20c2136cd890641) (w 0x21e043883f12e6 0x9ec68385e31061 0x10fc41843fb907e 0x2b7239ac83f010e))) (q (q (w 0x16cc41b85670e5a 0x1534114827b157e 0x2992396c7750906 0x163c58387b501fa) (w 0x20bc24183330e5a 0x20d4114827b0e6a 0xfee41f877507f6 0x30941528acb0f25)) (q (w 0x1e1c47887210c3e 0x20bc24186050f02 0x1cb641f87750e6a 0x2b2c3c983e51749) (w 0x16439a882f054a 0x1cee3da83fb101a 0x23cc1ed83e511b5 0x1cb449c858f0e76)))))))) (q (q (q (q (q (q (q (w 0x20bc3ba86050f6a 0x20fc04385f70e6a 0x278c18e8a7c8e5b 0x1c761f284d10e3a) (w 0x1e4c56582a51461 0x12b425787b50e3a 0x120c30288390e5a 0x1643ba8735105e)) (q (w 0x1c761fd880d107e 0x186c31f85671a41 0x19b433588f11202 0xb641808a6f0c0a) (w 0x1dd424185f70e3a 0x203439a882f107e 0x105a043c08707f6 0x20fc41885e31872))) (q (q (w 0x1cd441783fb101a 0x2a42043c83d010e 0x13d46ec8531008e 0x28721fdc5e10a7a) (w 0x11e2978531008e 0x20fc0438e531065 0x85c3b28d28810f 0x17de2f28b28882f)) (q (w 0xd0438ec5791735 0x1cd615e88288e5b 0x1da45138e4706cd 0x1cee02c832d0be2) (w 0x180c713841b0c65 0xb843ff863f054a 0x8ac1f685b50b1e 0x24045138a7d0f26)))) (q (q (q (w 0x20cc2f8875f0ed2 0x1e162a4832d0bea 0x236e23983db0951 0xd2c3b48a2719f1) (w 0x20c42f284310bd2 0xfd44c7879308c6 0x20f472183db09b6 0x118c46d883288c7)) (q (w 0x23ce197841888c7 0x10641b4834d0639 0x113441780a700aa 0xfd44c78ba70f26) (w 0x289c46d883309be 0x17a43b08769125a 0x20dc23983db1072 0x118e418883d08c6))) (q (q (w 0x178c21f84010861 0x27de2398a2291b7 0x20fc04388290eea 0x20e4706446388c6) (w 0x1d84496876b0cea 0x28c62df889a943b 0x299625e84bf0e85 0x85407e80750051)) (q (w 0x9561bd82548053 0x1bd2537c0a71c81 0x8c20a4a9196a6 0x1b1a097c12f066a) (w 0x14ec2fb46c7865e 0x18f41e083628bef 0x131a1e0c4af07ba 0x141a31ec4af07ba))))) (q (q (q (q (w 0x239c4148e3119a2 0x1aa56ec5e90ec2 0x14fc0ab406b83a2 0xc84208415789ea) (w 0xd5c65641d18156 0x1e146d78828960f 0x1e1641e89090a92 0x185441e854d04f9)) (q (w 0x2ca62f38087154e 0x20fa5d2c90112a1 0x2e9e2558b291ab2 0x20cc25b849b0e85) (w 0x141a5d3c461174e 0x2e9c2124bdb8372 0x1e146b54ba78802 0x16ea3c2c4f91082))) (q (q (w 0x159c41e822b0a92 0x20343c98785141a 0x2ca441f873b14fa 0x20cc2318473065a) (w 0x1ed407e87348e77 0xa1471f84ca8e6b 0x8ac0d78829101a 0x2540f88225045a)) (q (w 0xbc01a87351ada 0x20ac53e83470f26 0x26e419687d71072 0x283441e81bf0ad2) (w 0x2e320f8c8351372 0x20dc07e8bc715ba 0x1ed403b8be3011a 0x12a45a883e1107a)))) (q (q (q (w 0x1e4c0f888411ad6 0x20d453e863d068e 0x20ac23984630e76 0x23c4473876b0dae) (w 0x1da43908a270ec2 0x20fc5d388330be2 0x1004212832d1652 0x20a2046c401084e)) (q (w 0x21044dc82bd1caa 0x1004594883f0e72 0x1094046847308c6 0x23620082330802) (w 0x10d42f28c9b106d 0x132c36c8b510956 0xac416289010e42 0x17a44dc875f0ed2))) (q (q (w 0x128441988410c0a 0x20e441584730936 0xe3c594883f0802 0x15c4278860883e3) (w 0x314c1ff883715aa 0x1a9c43487470bca 0x12ac2568c07086a 0x20ac50684cb037e)) (q (w 0x23c4200840d1072 0x1da4390875f0ec2 0x26e4594883f0bd2 0xffe594883f0916) (w 0x20f41158a7701d9 0x22fc61a880d04aa 0x29f43c980b9001a 0x1dac3b48675144e)))))) (q (q (q (q (q (w 0xcb41d283af0bd2 0x1f5c419842318e2 0x284594883f0802 0x3b60f8837b011a) (w 0x2e40068e3d0f69 0x108c1bd87d70072 0x100407681f1011a 0x3b602889ec8073)) (q (w 0x20ac3a183b71b3e 0xe541ff41f19072 0x12a442084af141a 0x23c42398d6b0996) (w 0x30c0f883850ec2 0x234050876b0cea 0x17c43b4872116a2 0xffe01c8b29107e))) (q (q (w 0xffc2118c7d08e1 0x10cc21a85cb03e2 0x2d4401c84010fae 0x19d406187690e42) (w 0x20fc05085f10ed6 0x7c604686e51652 0xe40f88a650f69 0x12cc25b874283e3)) (q (w 0x3fc0188aa087ff 0xf1402580550f26 0x19d421980c307a2 0x20fc3da85f10ed6) (w 0x23459487430142 0xe40f8883307fe 0xc60f88833012e 0x133c01cccbb1811)))) (q (q (q (w 0x20e44158d9f0186 0x1da4390876b0cea 0x20cc21f883f0be2 0x30a046c031087a) (w 0x20e44158b5101da 0x1da4390876b0cea 0xf8421f883f0be2 0x10f4419808d07ba)) (q (w 0x30245e4408d8062 0x3360668b40812f 0x1d3441c882b0ac9 0x1da451387210182) (w 0x10f4419808d0be2 0x3b6018843f107e 0x20e4415864d1791 0x3b4018843d1066))) (q (q (w 0x17c43b487210146 0xc421f883f011a 0x23632680968063 0x277450940ed8146) (w 0x1c9435d80b103e3 0x16821ffc71b125a 0x14fc66d447183f6 0xebc1a2460989ea)) (q (w 0x2a43254035806a 0xa540e281ee8d4f 0x7be4b18976838b 0xcf214ac0a51061) (w 0x6f427e8dc50dba 0x1d042b746dd804e 0x170c4af456f8ca2 0x1cee15e88468e6b))))) (q (q (q (q (w 0x1d0e0898deb1005 0x16463247859016 0x159c2488a0c92c7 0x28462038a1093bb) (w 0x21c2532c9d716c5 0x4ec51548718b1e 0x5bc59088549457 0xd042884aa180b2)) (q (w 0xccc5df85f095bb 0x125424d86f89643 0x2d060818c5a9653 0x234608082cf11a1) (w 0x37aa2b1c5870ac5 0x161e2bb8b9b1232 0x277a48cc5c11739 0x26e430e8cd3073e))) (q (q (w 0x181430f844f0c0a 0x1d84478876b0dae 0xf0c2f5875f1202 0x2f3a4efcc5315ea) (w 0x2ee426584cf08ee 0x2e9e3238684973b 0x74420c4bb980a2 0x315c48a896483a3)) (q (w 0xbdc0db861c92cb 0xe5459f4bbf8576 0x1d844788393141a 0xe4e2f48769144e) (w 0x200a59fc1e91271 0x12746aa4bcf9be6 0xe860e083a097c7 0x354a5f2cd0b1005)))) (q (q (q (w 0x2dc5874c5b81fe 0x319621e8e2a961f 0x35d204dcb5b0135 0x172c67e4b5b822a) (w 0x72e08981ca98fb 0x15ba0e2c1c503a5 0x15645f541d38aae 0x1e9e19987a68adf)) (q (w 0x16d429881ed1531 0x16d6539876083db 0x29ce5068ae50ae1 0x187a572c4830ec5) (w 0x27d25f5c607089e 0x30a64dc3ef07d2 0xde465d8cad999e 0xe2a668c4af1812))) (q (q (w 0x14432a438b87c2 0x2ecc0b44cad995a 0x10e6161843882d3 0x2ece2bb8b2d15f5) (w 0x27ee0918d2f13f5 0x2e661708b991135 0x4f409b8c1103d9 0x2e6c61b84f50bca)) (q (w 0x151c5fc41ed8a76 0x11ae13c846a9823 0x334e25c8e0115c1 0xeee1de83bb1271) (w 0xcf61b4833d06cd 0x323a25ac4b51c09 0x336e1708c8f856a 0x139e27383a709d5))))))) (q (q (q (q (q (q (w 0x1f3a275cc130641 0x15345fc45c98b92 0x228441388d519f3 0x341e4ce88d499fb) (w 0x172645084010b91 0xd2c3e784b90865 0x22ec598814d0e7a 0x33f44ce8c11118a)) (q (w 0x172444888a10882 0x239c56345c991aa 0xf742674ac7925a 0x342e1d9809099fb) (w 0x12a65908bdf0951 0x106420983fd0639 0x3486242889097bf 0x2ccc36b86531b39))) (q (q (w 0x34a62f8876b0cea 0x1aa45c5804d0419 0x357432886530fd2 0x1b5c46c81e7122a) (w 0x32543b582a90572 0x448acd290be2 0x32662788c989a5f 0x106465b839f0641)) (q (w 0xee41364d538666 0x32dc5b78a210b86 0x123c49688e70482 0x30c32f866d0ce2) (w 0x2e52136c0590666 0xee41bc83e7199e 0x1eec5138b0516de 0x258c3b08769125a)))) (q (q (q (w 0x9b2510c3330be2 0x355644c826d814e 0x237235ecccf0d79 0x31a44e248dd80b2) (w 0x31a647888e70ad6 0x28326acc0311061 0x8946d24d6b88e6 0x21c6398828844b)) (q (w 0x20c4018882f0bce 0x1bac2ef40878eea 0x1c6c1c5409d813a 0x35b665683788eeb) (w 0x29823bac7bb0ee9 0x2eb2530c3dd069a 0x35d63a483790ae2 0x29526d2ce311389))) (q (q (w 0x1df252ac60b089e 0x295436483e708a6 0x26e452f856e8efb 0xee41a74a558c7a) (w 0x333c1b3836b0dc6 0x170c3c646e38182 0x30c65b80511772 0x29c4798a1c8f1b)) (q (w 0x24b42398cff076e 0x293464c48f38ec2 0x25b431a88350ace 0x21c41f85ed11e6) (w 0x131c1ca861a943b 0x1a946ba4a5f890e 0x20bc02c8a6e9773 0x1f62537c80d010e))))) (q (q (q (q (w 0x27b26d7c8f1125a 0x20e460f84ad1056 0x2f9c60e8087107e 0x307c25784ad1056) (w 0x20fc41784831072 0x5346274c1f810e 0x29ba6e2c86913c2 0x1fb441f4a6f9ab2)) (q (w 0x1f6443447ed810e 0x6fc496882b1072 0x17b43b088f1141a 0x20fc3028ae50906) (w 0x1fb425784ad010e 0x6fc4968c1e8fb3 0x17b43b088f1141a 0x20fc30287630062))) (q (q (w 0x1d844178daf010e 0x20fc41980310bda 0x6f425447ed810e 0x20fc41588350f4e) (w 0xe2c2ba44a9810e 0x20a41148ccc8aeb 0x15d40db81bf13b2 0x20ac2df863f0b1e)) (q (w 0x12a427c86d714de 0x24044d187ed107a 0x1da4390863d0ebe 0x20fc2f687610ed6) (w 0x20cc018882f010e 0x1a743a0856c8aeb 0x12a427c85750d8e 0x24b4417882b1072)))) (q (q (q (w 0x1da4390863d0ec2 0x17b43af89011346 0x21c41f88330062 0xc7420844a98fda) (w 0xc822b6c82f1072 0xd8c1b383e1003a 0x147c58a8836803b 0x7441a81470696)) (q (w 0x18fc18e8bdf1642 0x15b42e385bf04e6 0x1dac46c882f1072 0x18f45138761125a) (w 0x24044d187690e42 0x20cc01885ed0ebe 0x20f42548087107e 0x152451e807a803b))) (q (q (w 0x20f441988351212 0x6f4343407b94de 0x1ec59087a7183a 0x20fc537815f1072) (w 0xb9c172892d010e 0x20cc3ec82e11052 0x1d843b48721003a 0x20fc018882f0bda)) (q (w 0xc44178485010e 0x2c4a00ec8311066 0x76454c407b83aa 0xaac29d84f50ade) (w 0x277c41a858f0786 0x28846298bbf11be 0x130c41588390c0a 0x1dac33a86d705c2)))))) (q (q (w 0x1d7c480876111e2 0x20dc2f288290bda 0x20346ac882f1062 0x75600e8087107e) (w 0x742254c86f12d9 0x18fa1dec3bd0efa 0xef41dc877d11c2 0x37a4529853318ea)) (q (w 0x23cc2548835149a 0x20e441b81d51082 0x7417084c31056 0x24b43b5869b0dae) (w 0x289c3af89010ec2 0x356441785ed0ed2 0x164043883f1052 0x1d5901a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,26911195140),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(12,1062977070777794597),(14,15033860148),(18,1040433780048076967),(20,62871669760841434258464913),(22,8560118009301034123397),(24,118211795648564),(25,1531277205324840980),(26,14228693133),(27,76472970796818191319736488),(28,3911146645022183014409),(33,113260906021007),(35,74357719601440902302081201),(36,74357461319989074437668999),(43,544982288719904821),(49,66524480446514),(53,112162870763652),(54,125356473065513),(55,62871263855894124295159943),(57,463922443028152367),(61,15905955972),(62,71938724074897649618436255),(63,102266662445202),(64,222655534145545),(66,8301967182757513920671),(67,16711581748),(68,180325276221481),(69,1121531563320287401),(70,12986985262783440371716),(75,14611406631727425749058),(76,1112492474403037348),(77,9335183037310023884969),(78,75566940541929766276989083),(79,616566985794377865346520776836),(87,1387164214124494853),(94,14228553877),(95,1071984270166769830),(98,9335065933273679994964),(101,136904768807128),(102,8080642276071874658451),(103,1139534415481471191),(104,113950335296680393685205000),(105,138003609223383),(106,1135039063399170237),(107,119859586490514),(109,13134536697925876686916),(110,1441203012411834389),(111,66523205107729),(114,626466879183592093268825456820),(116,103911969431572),(117,963862688898687061),(118,12986985262783440371733),(119,9335174030110769250472),(121,8302034719708084838542),(131,68727597678657),(132,6247244621162532862840330510303236),(133,216060880781411),(134,8892393620598848618670),(135,66524614664230),(136,8892344072205847748753),(140,127558718431395),(149,10773132750418941878276),(150,10773348923201055662084),(151,841887481988622120654861598757),(159,810742502202318980),(160,609139043400997663483308130470),(161,1026915284316102788),(162,1026919682631049348),(168,1324114368627277863),(171,1040457422433755271),(172,9076838540037728886919),(173,15385147558008749203476),(174,126455515504774),(176,25636356155),(177,495449291633590334),(178,210013029670971),(179,66525822763076),(180,93702671717831219737837604),(181,15975096563157124284424),(184,1333121018596024361),(186,1697913689065660457),(187,116561924366485),(188,1711436585126035516),(189,2150190453584401461496005454520324),(192,70427603671345663134802062),(197,5030607092461034819025519951233160),(203,20669964324),(205,32040297616812779986288679),(208,12819210398),(209,1139534415213011140),(212,1139534415213011077),(213,9298280533166317543587),(214,563003285440045109),(215,102266259734690),(221,626473226044163086669726621881),(225,1085495068981567653),(226,8892375593003582464162),(227,9335065929974743072916),(228,72544293960501566989910176),(229,7121271967703129907345),(232,102762605791365006472347716),(233,4575283477618826264620),(234,8892195433623780638772),(240,1612345298024652847),(241,170427658133519),(243,21475369008),(245,128452426897000134244352014),(246,596759038729724023150615363765),(247,153939748495365),(248,102770058298488782059905044),(258,14610298719827592028177),(260,1387177408666705956),(272,869296994543485073),(274,1085469776657268881),(280,207264250576934),(281,972894631594926228),(284,1000287590675154024491852832804),(288,3481929),(289,138555311210682),(293,27807507699143586621849612),(294,11363757328498919055401),(298,123160269267102),(299,229254349103186),(310,58280894963753),(324,170428396429350),(328,18925707291),(329,126035017979635242799349786),(330,14362771477),(332,92368641400852),(333,68725986828348),(335,131956026753228),(336,1108004270019068111),(337,9335065929974206136480),(362,105565801316527),(363,138551351550127),(365,14906410421716555104297),(367,175926222905385),(374,8191219155523746390158),(375,9335137999663073304749),(377,9335137996365948010660),(397,80273342496835),(398,477431044229414981),(400,3911092595229719101444),(401,66526762221606),(402,887298196832829572),(403,896305396087570564),(404,950348591616016516),(405,124804368744580),(408,25636487227),(414,99143871148965503038455812),(416,1031444175731146949),(417,125358554316997),(418,116561924366468),(419,125358017388676),(420,125358554259588),(423,179227241070663),(426,1139531658782220329),(428,1711498158918041660),(429,126457663250566),(430,549499634591449126),(431,1400676115739484201),(434,1139548160517439581),(438,8389599297),(440,2398355979150169522184),(443,55617265986644105547710549),(444,15053020595190753755202),(446,923326993851793540),(448,8120868905),(449,932334193106534532),(451,1387212592636117012),(452,986377388634980484),(453,193520556744781),(454,119860593524899),(457,68727597539398),(464,1207024624592855044),(465,126034501605920164077404172),(472,210564865859646),(474,131957302001805),(477,210015110176847),(480,14094789720068594458692),(485,8302007724501015724191),(499,262472305868950137102397882384),(509,616566079173813657413963399328),(511,1589824000480477237),(514,990910679572979859),(517,981902380739747986),(519,126035018141782973071532082),(523,9335137994714264248482),(527,70126147164367078200475797),(537,122060287959238),(540,169333179719730),(548,175930249584699),(552,454899300049428488),(553,1819512527936544812),(554,1585320401255923739),(558,1337598229742911508),(559,124826092304153396034289690),(561,121510062096436),(565,1121523315305259177),(566,19647332235247982129578004),(567,1387177409069359124),(568,131957436039359),(570,123314344747336099095494722),(594,138553499295956),(595,1108009218089877719),(596,76473450461726246073434280),(602,8302021240249243664543),(608,981901280825409620),(614,35738154844198),(627,1013431976446238880),(629,59489605704199404844644805676062244868),(633,1139529467276435661),(635,15436906723),(637,102762421355449467036540948),(644,136904701681880),(645,1139547610023633080),(646,9335174016364457664680),(647,8597155632980245651604),(660,25636462686),(661,8560320698775009263749),(662,8389402689),(665,1878056575655616589),(667,76473745654667421699965096),(679,1026938374932725857),(682,7139715222561938399235406480031788),(687,1612356293946564646),(688,1585335794821341201),(689,1139531665762689197),(690,3911146645022183014404),(695,4095636594410358423596),(696,1639370194458083372),(697,1639378441399271468),(707,9335137995816192155860),(708,1044961022799544429),(709,1135039063399170220),(710,1135037413527748780),(715,1648378493358686254),(720,131957436039342),(721,131407076245678),(722,1139543211641413805),(730,13909408032113662918716),(740,138555177050236),(743,76473745681688469708644537),(761,9335174030110769184956),(762,9335137994716412027049),(763,1085494519158989007),(767,9187586560124268249257),(772,1139537714687090857),(778,136904768676053),(784,8523395679932774629508),(785,4612235516961259692082),(786,9187347846801680384148),(788,9335137996365679403184),(795,436895897663053884),(796,1026938374059728948),(798,193520556802127),(803,26105888772),(804,186923486978116),(805,26374324228),(806,26642759684),(807,169337474949173),(808,1751958533056086060),(809,27179630596),(810,27448066052),(811,1032518465439511899254360145940),(812,18790817812),(813,436899746759081992),(814,563000536660975669),(815,414377899525832712),(816,8191223667919399559310),(819,175934544551998),(820,59153161081313119090358125309091921969),(823,3449113),(825,3514649),(826,3547417),(830,3416349),(832,3514653),(833,3547421),(837,3350821),(838,19799408706),(839,27181383746),(842,1783483730447679532),(843,3481897),(845,3547433),(846,14352044320389790793794),(847,14499618272979467206722),(848,4612231013362102345748),(849,1819512527466643500),(850,1842030525603495980),(851,216058464477205),(855,1121528812796551337),(857,8120606761),(858,7121271974299998347409),(861,3547445),(862,3763518639890793775125),(864,3449143),(868,14942340130748496445506),(869,1130524467044843668),(875,3547457),(876,1720568579890094159),(878,490938544308133925),(880,9224493560170953719986),(881,12101523526249265774613),(882,12080816263),(884,169330495365156),(885,12081062043),(886,8120664117),(888,218259098599507),(889,3285359),(890,14610298737421724516418),(891,80273342496875),(892,981897982156013608),(893,1026900988382969956),(894,954843394345042004),(895,13134536697925339521029),(896,864771401797632064),(897,1134987379439861884),(899,869296994543542434),(900,210021687205950),(902,8389304373),(904,131951194325124),(905,32040076422541273222185026),(907,117657543164036),(910,1085494519158907076),(912,3514721),(913,1035908187637710950),(915,1008886589873487968),(917,15385071001765033975876),(918,72846304058987637320040653),(919,3481957),(922,30528439411059537521967124),(924,9335065929974743187604),(925,954868682508107837),(926,3800484181234002763814),(929,139103724937379),(930,24495276036),(934,1585447395251560456),(935,1139543211574493397),(936,76473450488728050682052767),(939,66524816048176),(940,1860053722890649650),(941,107605761594952351419375657),(942,1085495065357164625),(945,563017031751532604),(946,1139516821281816738),(950,15385039458423552778281),(951,1117012568181407864),(952,3137917),(953,1333121018595975206),(954,563005485268770893),(959,9335133490566693347532),(962,127008962273404),(966,59157542524970948425174553170742149140),(967,9335174029560744943764),(971,1013430876934627488),(972,544968543817842708),(979,1878056576125411364),(983,1139534415213011092),(984,86871217586308),(988,71939646596776409890603142),(989,1878069770868924493),(996,762647537650246963435265237012),(1000,1121522765549723795),(1002,8855306451275885043728),(1006,13134545706772720951337),(1007,66524480446484),(1008,103911969529918),(1009,828761848245551251),(1010,170428463538214),(1012,27179630613),(1016,1589824000480518197),(1017,14905446628855839596585),(1018,1337625720956297257),(1020,767554863252559501218871033872),(1021,463926290513526825),(1022,11363649242107861958661),(1023,66524816064572),(1024,9335137996364538290321),(1026,1121531563320213673),(1028,9335174030108284944436),(1033,76473450488747290592059524),(1040,210015110160455),(1046,7859141737249454235781),(1053,1720442134777831503),(1058,8892344075504718643407),(1065,153935184994309),(1070,292768063861104678),(1072,210022760923198),(1074,14020088513049668362285),(1076,32039854985043497655459884),(1077,71335183677961894102401192),(1078,8412562077158187901096),(1080,131404458336377),(1081,8560329703775375245478),(1083,53332018856004),(1085,1116972980930379896),(1087,50583239688200),(1093,1711436585125814331),(1101,210014909087809),(1108,732948758531360015135107252228),(1114,93091900287288364071419924),(1119,8120508436),(1124,11363649248705133256724),(1126,1531279404348096565),(1128,76472859994754359898685599),(1132,3547447),(1133,1121518367436087494),(1134,436900847075794964),(1135,210015110283326),(1137,139101979844796),(1138,1585335794821480539),(1139,3416421),(1140,1387155418836803634),(1141,169330495422517),(1142,3383607),(1143,2547993),(1144,3416445),(1145,113950593564611521022697524),(1146,1589839396126687324),(1147,4612235516962065334364),(1148,6287809450645927053861654672744452),(1149,53332018757640),(1150,1013432525396541492),(1151,9335115471769868869780),(1152,3383679),(1153,169329153187890),(1154,1333088032240345093),(1155,3800484181232660586504),(1157,1067469668241670228),(1158,139104798736604),(1159,1134995625105686592),(1160,869299742987010207),(1161,1612349146651205702),(1162,66527567560769),(1163,2629753),(1164,67628085813286),(1165,1116981226327769152),(1166,2531613),(1167,9187586561774072807636),(1168,1441187618913329169),(1169,3137889),(1170,210562987049040),(1171,549490835948290108),(1172,3449141),(1173,208924121587804),(1174,3416405),(1175,193522435891277),(1176,9335137996365948010692),(1177,3579091739246523301948),(1178,55531041890345),(1179,13221855373),(1180,210015110414430),(1181,180333933281288),(1182,3449173),(1183,27808430166961558508437516),(1184,25692699239112873404039188),(1185,116557896908809),(1186,3579082728199984545812),(1187,3407993),(1188,9335174030110769184952),(1189,9187591057124946780308),(1190,4523492387239660730238015038914696),(1191,210015110414398),(1192,210014908956737),(1193,210015110283329),(1194,51681409073190),(1195,66524816064560),(1196,1711436584052219964),(1197,1112492474403037332),(1198,76473745681695617137934504),(1199,30528992813381748808515604),(1200,66524010545172),(1201,66525151658025),(1202,6287846592173127556909806347755564),(1203,9335065917328211648672),(1204,7383678611800449139756584172814356),(1205,169328347742228),(1206,1139543212245614780),(1207,139104060145843),(1208,262470492037476332793191841836),(1209,136903694934200),(1210,959370087072440467),(1211,153935184723973),(1212,1139548159443738805),(1213,139104999931965),(1214,1139543212245352635),(1215,1032498819066746063026261762116),(1216,13135468944695324999685),(1217,76472675527315822027751584),(1218,1612459097813557295),(1219,3416373),(1220,1139543211641512124),(1221,2793781),(1222,2924885),(1223,8892344073304956895284),(1224,3514709),(1225,1121531562716209321),(1226,107603732844935555442253892),(1227,3449209),(1228,626466576952128180761667248308),(1229,544989986912116756),(1230,136905372786904),(1231,3383655),(1232,1121531562716307637),(1233,210013231210558),(1234,9335137999664684245200),(1235,9335183018066892357672),(1236,9335052421375286984858),(1237,9335065933273479381197),(1238,15384967400829514850324),(1239,1585335794821480533),(1240,3121461),(1241,68727664812085),(1242,68725986730034),(1243,8389402677),(1244,68727597662268),(1245,1391681012522254396),(1246,21475369020),(1247,35738154868756),(1248,208915598680117),(1249,208915598639164),(1250,208915598770236),(1251,1711489367120257146),(1252,170428664791078),(1253,2535563670948496279326200072478766),(1254,1387155418031472676),(1255,93695662027146852265435173),(1256,4612235516959917588540),(1257,68725986828350),(1258,999917878962151559),(1259,2629929),(1261,9076816018191838306482),(1262,208923115102293),(1264,274854729019115366590001463342),(1265,3449161),(1266,8892344072205310886047),(1267,8228216242957416915008),(1268,1878056575655444533),(1269,4787215711312250152694669966196900),(1270,3911115110478942584836),(1271,3911007013090755969028),(1272,1139514621721690274),(1273,3449129),(1274,1026940575633997924),(1275,14832083009),(1276,4612235510914415722556),(1277,463926290983329833),(1278,1013430326977396884),(1279,2793801),(1280,216195324518236168),(1281,9335115471768325136545),(1282,9335137989765656592546),(1283,170428463489062),(1284,7859209291242790887558),(1285,1261125553071923220),(1286,208915598770268),(1287,170428664815654),(1288,9335160511064878801074),(1289,1531277205324841013),(1290,1026926273861558336),(1291,2398355985748044693524),(1292,4612235510914550038588),(1293,1121523864994226360),(1294,626470505960915809368936194100),(1295,68725651284028),(1297,8389361729),(1298,193522435891294),(1299,3514697),(1300,15385147574503101579341),(1301,9335083949869669720237),(1302,136904701386921),(1303,22884458516),(1304,210014103560257),(1305,1531279404817883156),(1306,27917451272),(1307,37783433323425292444385340),(1308,21476286529),(1309,186923755470933),(1311,209463743840341),(1312,4706086072895540145821421006397460),(1313,114860497212360430753120276),(1314,227055459901478),(1315,999903581619609627),(1316,13909259409475521249300),(1317,869298093920936096),(1318,1026919676791791668),(1319,869298644079460514),(1320,76171219038349435975631020),(1321,1477236208819552264),(1322,520009945222609323967865099684169583542316),(1323,8892402627796626964589),(1324,292768064666238984),(1325,14020088513049064480837),(1326,1139543212782297220),(1327,114860939934234693262360653),(1328,463924094107770948),(1329,1531305793096949828),(1330,176474837819428),(1331,1108007568621101269),(1332,1035947774888738918),(1333,169333179719716),(1334,18791178248),(1336,1711498158918287452),(1337,940944446718709452741915803701),(1338,15385147560759206117436),(1339,18791604244),(1340,436895898468384788),(1341,2531609),(1342,180326417072145),(1343,8302007728900270465183),(1344,563017030140936257),(1345,1878051627853185044),(1346,11275468809),(1347,436899746758688776),(1348,9335097462319832858797),(1349,193520556818517),(1350,106398017173118718021640212),(1351,18790916104),(1352,980554900497293904612239704130),(1353,3726481021160122384392),(1354,1139543211641364661),(1355,95668787273862),(1356,74357719601440902301991080),(1357,1531291498975887380),(1358,8560320698774472663204),(1359,262472608284849956900842233900),(1360,10921553461109403754534),(1361,1013428127954141332),(1362,549499634591768623),(1363,136903627808952),(1364,1085498367650930864),(1365,131957435981998),(1366,19931496456),(1367,8523404687681584226503),(1368,162730942472230),(1369,1085473625552068770),(1370,136904298913976),(1371,58337607564905675761123487),(1372,72845455265533977341075592),(1373,1531292598487629844),(1374,1121531562246709432),(1375,136905372786872),(1376,1121523316177813670),(1377,3121509),(1378,8523409190731657134287),(1379,1878056575655247892),(1380,9076811512392852226209),(1381,8892199942722308792465),(1382,9187491977934352736390),(1383,102767107247278954608328724),(1384,1387137825308483604),(1385,7121289990347775271057),(1386,33551491928950896100589612),(1387,68726725189685),(1388,7707625167042179892444456842395668),(1389,8120336401),(1390,71335183677961896652873934),(1391,72844901921771755551326367),(1392,8302007728900270194847),(1393,8892344072205848141984),(1394,4612235524108890841148),(1395,68727597703185),(1396,869295894897680544),(1397,4888516330822665503396764843049092),(1398,138003206561990),(1399,71938096822548198350643345),(1400,9335043399330276221076),(1401,68727597604924),(1402,68727597678654),(1403,1108009218291196117),(1404,846777897163235461),(1405,1139548160853319868),(1406,9335115454175535079588),(1407,9076843046387410083975),(1408,68725987065921),(1409,3506297),(1410,1531292599561445461),(1411,1040450275608510599),(1412,110025384225213620800815172),(1413,1535796200598241372),(1414,1022420481855627428),(1415,8560320691626237665413),(1416,102762089250996398223433765),(1418,8892371100950437871782),(1419,1873557925038669862),(1420,8449437547608159715461),(1421,139104798736572),(1422,1612349146651205670),(1423,1603336999258464292),(1424,544994935318478933),(1425,10773132750418941878293),(1426,596755108134178589692453453983),(1427,562996688168853554),(1428,8302030245798761267240),(1429,8892199939423304261792),(1430,1130533264211607716),(1431,9335115476717939490980),(1432,1135032458745126981),(1433,18790817797),(1434,1612349146651205673),(1435,871547268379142867151990833196),(1436,119861130412236),(1437,108312969494662),(1438,136904768684247),(1439,1720443783441014831),(1440,8302007728900203356305),(1441,72846340682231216505757705),(1442,186925366026322),(1443,13209309965288424874031),(1444,563003286044246078),(1445,53332421550142),(1446,1121517267924459668),(1447,1531277205727518788),(1448,23623114843),(1449,193520556793941),(1450,995342251456626696),(1451,3579091739247865479188),(1452,9335137974922786513058),(1453,9334921797191997907104),(1454,1612345298024710185),(1455,66527634972710),(1456,219908701585491),(1457,162730942472228),(1458,215511124787271),(1459,8117540287063797440645),(1460,9150589481488032718968),(1461,981897982156210240),(1462,210027525054511),(1463,1477236208819634217),(1464,1603350193599430733),(1465,9335065929424987127954),(1466,1135043453593067613),(1467,3137817),(1468,1585335794821406800),(1469,208915598762076),(1470,1711436584052072507),(1471,208915598639163),(1472,68727597793372),(1473,210014908588079),(1474,68727597736021),(1475,162734633459748),(1476,14020088513049064382509),(1477,8120336392),(1478,37480722203628425615786028),(1479,626470505776412333786299670580),(1480,180333262274568),(1481,37480722203628425615786033),(1482,153934379515921),(1483,32038895664264827462058000),(1484,67077591801916),(1485,1085497268072390852),(1486,7139717697535322645810782765695020),(1487,999917878961823879),(1488,5132024103121443089840328007811204),(1489,1531274456948449348),(1490,227057339187265),(1491,19663437828),(1492,999917878961578119),(1493,14905446628856040955950),(1494,1711436585126027349),(1495,1387155418501308469),(1496,130307430326404),(1497,9335137994714465665188),(1498,9335178533160036696237),(1499,103912238424156),(1500,517249969057443635462329367471221132083244),(1501,153937332477957),(1502,193522435891280),(1503,114859759342613973703311405),(1504,841831266974935055394060533764),(1505,13209454080476299665487),(1506,8560320698774942154901),(1507,1603340847884836932),(1508,14611406631727425896514),(1509,37480722217145821701881900),(1510,175926222913583),(1511,139103590449315),(1512,76170185763930494244798588),(1513,544961945942671368),(1514,1265537886321950728),(1515,3088713),(1516,1720568578346590287),(1517,13134568224770857869357),(1518,195720251220036),(1519,12544263402266236141588),(1520,131956831281231),(1521,1139534415615606868),(1522,1044941228771451043),(1523,269902968788186869195566759980),(1524,269902968788186869195566759997),(1525,1711436584253612092),(1526,180326685523973),(1527,4706086072895540253909463344054357),(1528,3800484180132679155720),(1529,3763433053903607095300),(1530,23958028296),(1531,76473782548131927001776290),(1532,136904768757975),(1533,136904097587413),(1534,180333263233032),(1535,74357498236005667501834374),(1536,9335043411976606220476),(1537,68916815471344631917691028),(1538,197366498344998),(1539,14942340134597927993410),(1540,14610298741271156064322),(1541,463906498968625160),(1542,1139534412863791188),(1543,1026938374059368485),(1544,1121528813736173783),(1545,13209345994085242626116),(1546,72240992499850645983035528),(1547,7674638256168252850309),(1548,32947139744644019507281964),(1549,1008926177124515936),(1550,1531279404817883141),(1552,14020088513050138124341),(1553,131407277514886),(1554,193520556818449),(1555,9335137996365947863216),(1556,1139548160853319900),(1557,9335115473968623616188),(1558,1603411766250586180),(1559,74357424381469331744678022),(1560,11363649242107862130708),(1561,8892375604550803300525),(1562,67103352950438942177542276),(1563,1085497268072390820),(1564,1121531563320582328),(1565,1121526065091354820),(1566,1108004270019092678),(1567,7859128219301800099880),(1568,1121527164602982497),(1569,136904701681848),(1570,37480722203628425615786021),(1571,9335174030110769250488),(1572,10810269458237556883522),(1573,1139540463198052540),(1574,229256563826773),(1575,13909308957866978517030),(1576,67078330368062),(1577,68727597809726),(1578,1531276106215890964),(1579,1648378493358686257),(1580,3911115114327367524418),(1581,1013423728363823249),(1582,8892344074404938391697),(1583,544992183921844265),(1584,9224480049372071608498),(1585,169328817643540),(1586,1013430327111753876),(1587,1333156202632519688),(1588,1878069770869030957),(1589,53332018757673),(1590,68725181521980),(1591,1139536614571745468),(1592,990910679573217413),(1593,8389304385),(1595,68727597703228),(1596,71335183677961896250147013),(1597,1878047778421612597),(1598,76473819441644812828483746),(1599,9076870068535266394151),(1600,15089914069593136472110),(1601,169337474687026),(1602,32040039506530179729604612),(1603,9076870068535266394247),(1604,21476384833),(1605,51177428023221085535592997961872015380),(1606,15436669071),(1607,4362584117),(1608,9076838537839242788999),(1609,1585320401323008069),(1610,8120705084),(1611,1396172513494868009),(1612,544994935452770372),(1613,8892357587952733921380),(1614,1603340847884836949),(1615,18790645777),(1616,153937332576273),(1617,1333122117772058632),(1618,8892344075504718184593),(1619,35738154868772),(1620,270245117452124180),(1621,1639370194458083389),(1622,224868919058498),(1623,55531511914504),(1624,4611978777144930369544),(1625,186922681524277),(1626,1008905279020638229),(1627,1531279404348096532),(1628,8120721449),(1629,26642759689),(1630,1788109377342324802),(1631,1603338098971279396),(1632,131953475624981),(1633,563016478237376571),(1634,1085469776657326242),(1635,169330495463477),(1636,76472859994754359093379231),(1637,486445391383273513),(1638,71937727887663422805671988),(1639,224855832674325),(1640,693278462113128983364620615746),(1641,8302007728900068868255),(1642,8892344075504718569632),(1643,93098061459272188368846852),(1644,72844901930781155439952032),(1645,532533),(1646,74357830281905344559308966),(1647,8892344074404334141599),(1648,8744770122915042140320),(1649,626470506366834265832541364386),(1650,5132046384833039917103665514881186),(1651,9335137994716478775460),(1652,1121528812863422633),(1653,9076843046387410321519),(1654,14094443003379419758654),(1655,4575283464425223585796),(1656,74659729681894428019957924),(1657,1121522215525195945),(1658,9335169519913467871352),(1659,1008928926910283980),(1660,1121528813467656361),(1661,98965710602249),(1662,193520556818511),(1663,9335065932723052249140),(1664,2535563671855448907461402672087084),(1665,8892344074404938490016),(1666,154487088447541),(1667,1135044010798940284),(1668,9187523506980572004536),(1669,66800826302577616448790670),(1670,9335169517714511872120),(1671,614091105568206140507034329248),(1672,1477234008789229576),(1673,9335137989766461898914),(1674,8389599285),(1675,1121531561642565813),(1676,1950091627557322772),(1677,76473450290563068531589279),(1678,1013416030306050088),(1679,851279296895164548),(1680,1135023662652203101),(1681,270245117116448776),(1682,6896781912779218191031276017197076),(1683,5132046388157991857502107972534434),(1684,544993833457819689),(1685,8892393620598513016977),(1686,9335137996364336988305),(1687,8121040961),(1688,1085497268139057319),(1689,8892393620597372477615),(1690,8892344074404938506399),(1691,2150158270771006118239079124811820),(1692,9335178533160573698257),(1693,5132024103121443089840328007811207),(1694,37480722275684918933962796),(1695,11363433067675876753413),(1696,8892407117650882560162),(1697,8302034753246746378385),(1698,75566055071195379099197599),(1699,8043708269821393158276),(1700,139103456428220),(1701,454892702778335252),(1702,9335047913926496157736),(1703,5131999333438996736523977849299089),(1704,8892199942722308923552),(1705,841832173853807739499683414020),(1706,117654522863657),(1707,9335169515514951745656),(1708,14295662644),(1709,84633367455000697752551444),(1710,1819512527936528430),(1711,1819512527668027438),(1712,125358352932996),(1713,1387141674538803220),(1714,11807303351597028188180),(1715,1013428677844263110),(1716,8892344075504718176401),(1717,208922041360492),(1718,84628718488138369597014082),(1719,170427859460137),(1720,3911007014740493189124),(1721,76472970819351584565772492),(1722,67798335410197147198151780023988142124),(1723,990912329042010308),(1724,8892199942722308972713),(1725,136349106503689),(1726,9335137999663073198253),(1727,76473745654668521815842913),(1728,1139543212245672124),(1729,76473745596118427185619124),(1730,35737685008420),(1731,8892393615649570152624),(1732,1603336999258103813),(1733,20670554165),(1734,20671078453),(1735,1139510222869782592),(1736,29058572296),(1737,76473819383094722090934476),(1738,5132014198391981644273961772949653),(1739,72846488530926476014780590),(1740,76473413554725100480798929),(1741,72845455396146612939251857),(1742,1819630178432196649),(1743,23623114829),(1744,76472970796820940098805928),(1745,76473450466229845700911272),(1746,14020088512497496588333),(1747,3911115110478942584853),(1748,175926222889001),(1749,122112871452837652644347924),(1750,1044961022799651021),(1752,4888627759028240178954344615641247),(1753,1013402285940146216),(1754,3911007016940053315605),(1755,32038674262801896899411984),(1756,2150158270771006118245676999884844),(1757,195720251220053),(1758,68727597809758),(1759,102770058275970783923052564),(1760,32038969451238373185609732),(1761,68010158000121807321170079),(1762,513164254505402227689227135798521025118249),(1763,74357424381469331744350342),(1764,8892393607403165769904),(1765,115463336795153718053224456),(1766,8302025743298779676831),(1767,8301904120267162984468),(1768,9335115471769868886214),(1769,194069977014277),(1770,102762605831901251879157780),(1771,68009752068149049088393352),(1773,9334921801041160978591),(1774,567044548113810799563835556045),(1775,841883855432555732500256227348),(1776,999917878962077875),(1777,9335065931620386021460),(1778,1121523316177797284),(1779,115461234330295195747483773),(1781,1139543212379906212),(1782,1126035161202991267),(1783,129757943210147),(1784,68727597793340),(1786,274854729056035885681973231682),(1787,2150170653798176453410861072367660),(1788,8412372896833289756741),(1789,169882935894069),(1790,126457864577158),(1791,208915598770273),(1795,8302021240249378316448),(1796,208923115102300),(1797,14020088513048997437500),(1799,222656809418773),(1800,954843394345041941),(1801,8302039254093500825732),(1802,74357793388417197140459718),(1803,1121514519011033236),(1804,1121520016703365301),(1805,9187586557925178097862),(1806,8302025743299115630788),(1807,81923415244853),(1808,9076811512942943682767),(1809,1108005919353659551),(1810,131957436039341),(1811,131406136795343),(1812,113950335296680393685205033),(1814,31133566403653505653219348),(1815,8892344072205713907872),(1817,1121528813736100024),(1818,69219231389185426411004063),(1819,8855504620655411175605),(1820,4362567733),(1821,8389140533),(1823,53171270007003704406999214110458347561),(1826,66526158069777),(1827,122060287959111),(1828,180325276221445),(1829,2924897),(1831,1121531561642565801),(1832,233653133451300),(1835,1121523315305357481),(1836,1013416031111356468),(1837,1121531563320582360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2666490 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a1432686ff025d 0x171c11d86510d2a 0x27240d982030b8a 0x7540a68b871946) (w 0x2364415883900b2 0x239c496876b0d36 0x356441785ed0ec2 0x21c41f8829101a)) (q (w 0x75601f815c825f 0xf6c1fa8cfb06d5 0x32742b385b7077b 0x15b600e8835149a) (w 0x1644506888b1a01 0x314c2b38bbf0b26 0x152466685b30c0a 0x20ac41c856d09f2))) (q (q (w 0x1b5c1708837025e 0x1d8447888e70ed6 0x20bc2f68769144e 0x15b6043883f1052) (w 0x15b42baca391051 0xc42f6876b0dae 0x28722b6c087107e 0x163c62988410fc2)) (q (w 0x20c4018856d105e 0x20a400e883705c2 0x2a6a2b6c087107e 0x1a1e170863f0dc6) (w 0x1a1c2c783bd0b71 0x24b44808a270aea 0x1d843af87690dae 0x17b44798b8f0ed6)))) (q (q (q (w 0x20ac4188031105e 0x15b42a1851b003a 0x21c41f8829025e 0xf0c4b281e6825f) (w 0x123423d89e0877b 0xf0c1de819916fa 0x23c44808bbf11be 0x1d843af86d711b2)) (q (w 0x20bc2f68c530ed6 0x210430288310062 0x20ac41c82e1025e 0x146c043883f1052) (w 0x396427440318ada 0x1ed2097c01d0062 0x20c400e812f0972 0xef647e801c825f))) (q (q (w 0x3143078c291499 0x31600e8087107e 0x15b6415883918b1 0x20842b68d59105d) (w 0xdac1b480c51082 0x1d7c3b48901144e 0x113402a83bd0bde 0xfd41f7898f0f26)) (q (w 0x20fc00e812f07b6 0x24b45ef40c5810e 0x29c2f78761025f 0x20e467f83b7077b) (w 0x20bc0628473003a 0xc522b6c087107e 0x159c11485b710e2 0x23c456f8a0d0502))))) (q (q (q (q (w 0x17b43b18761054a 0x4042b688410c0a 0x7401887d70f6a 0x20fc062846308e6) (w 0x105200ecd59010e 0x7441e40318642 0x105c4368ab2803b 0xda043c229059e)) (q (w 0x1a6c0b4403792da 0x18ba062c14911b2 0x8143ce416999c6 0x118e527801c840b) (w 0x1f7c2b6c2450529 0x317c44b4575854a 0x312c18a858705b2 0x1fac2bb841712da))) (q (q (w 0x15b461846878aea 0x22542f5876b0d76 0x15b611b88170d0e 0x15fc343c9110f7d) (w 0x8a418a87eb0c6a 0x2f02363c56d0aea 0x1d84524892d0252 0xedc05688990bde)) (q (w 0x225404d8afa8dc7 0x125c24f8b390dc6 0x15d444086c708e6 0xbac3df46c78ada) (w 0x1b1c24e8d130dc7 0x15d42b68229062a 0x14e42a945758fd6 0xfa466a85b9079a)))) (q (q (q (w 0x292c66c8b3903f6 0x15f42e5860f042e 0x25b46a48a05152a 0x1fac24e8c4b12f2) (w 0x11b21e6c967059e 0x2ce2236c237056a 0x72363c497093e 0xe6452d46ff859e)) (q (w 0x7414a8c628733 0x1df615287eb149e 0xb840a6891906b9 0x1ed66aa88808f27) (w 0x9aa3ebc0b517a1 0xbac4888a4f0276 0x129c71080108fb3 0x1c843a680968fdb))) (q (q (w 0x25e2f88769144e 0x203627a853b1865 0x2bba414c43d1c0d 0xb94149482b8b36) (w 0x1932149c60d0476 0x25c45f860d8146 0x396c46a482f80b2 0x9aa418c5e3087e)) (q (w 0x348220fcb0d083e 0xf0c5f348338916 0x1c4a41ac8df0c7e 0x254c22d8a230926) (w 0xaf417c86cd1202 0x14c5cb483785c2 0x20f624184129073 0x30c241fc227031d)))))) (q (q (q (q (q (w 0xa2441c4841814a 0x5b42ab81b71ade 0x1fec3fa835f13f6 0x1fd60a681231996) (w 0x4321afc35f192d 0xc0448882eb0af6 0x10e453d8a8e821b 0x5760fa815c8ff7)) (q (w 0x29aa41ccad50add 0x26140f5486d9bf6 0xb9c0f18593029e 0x53c5b681ea90df) (w 0x78e17381e30b26 0xff401083911909 0x192454584d10186 0x121405380338066))) (q (q (w 0x1d84496876b0cea 0x7ae2f687690e42 0x3c607a83d501e1 0x7207acd010825) (w 0x3ac44043d5814a 0x21c60568a4881d7 0x7200cc32d0031 0x105c2dd48e197ee)) (q (w 0x3142479c53b0aee 0x2b3247ec5b70b1e 0x168454c400d801a 0x284248cc19d1213) (w 0x161c614496580fe 0x3ba304c60918fa 0x11c2dc49858b0e 0x10624c7c4e1008f)))) (q (q (q (w 0xa9c5d749d993fe 0xb7c5d582da93bf 0x287622080ce93ff 0x195a510c5c9115d) (w 0x30c32f866d08e6 0x288e15d86a48caf 0x28e64268935108d 0x10ea43fc49110fd)) (q (w 0x22ea51ec351097e 0xf545494a4b926a 0x164228801c949b 0x1b400e445180da) (w 0x228a52dc935149f 0x29be40c8a6b926a 0x21fa54cc9351105 0x24d43d94a9b80b2))) (q (q (w 0x2c4e2418a3a95df 0x1d365ce874d180d 0x2e3e2cc8351017d 0x26823adc2b70eb5) (w 0x25925cec5e10a82 0xdec69d4965800e 0x13d455585a117fe 0x2ebe2208e569557)) (q (w 0x2f4629e85e11325 0x2fde11f80b504d1 0x2ffe200843f0845 0x226a5b2c64b16c9) (w 0x28c42084c1f9202 0x1afc46c892d0f12 0x136c1fd4411941e 0x14f427a85e1008e))))) (q (q (q (q (w 0x9f2023c5091886 0x1e3c28585091b2a 0x136e221899d093a 0x1e3e24e8d9909d9) (w 0x236e1a884bf11b5 0x2aaa507c2771b41 0x28c629e85e10b3e 0x29d254eca9d1bc9)) (q (w 0x25fe241897f054a 0x100c630825b0c65 0x389212dc60f0932 0x2052201c86b0a6e) (w 0xaf45cc4a758666 0x30ce4248aab8c0a 0x224a628c2bd104d 0x1b44114c598a9e))) (q (q (w 0x317a630c8ab18bf 0x22ac29e854108d6 0x2b2262fc0cb0a82 0x13b444e840106ae) (w 0x7462f899d0bc2 0xec617083b086af 0xfac0a38aa1102d 0x176400881590282)) (q (w 0x17841a384231aee 0x1c4a0a0c99d000a 0xe3c41b80e308fe 0x1b4433e89f30282) (w 0x415e82f90d9e 0x226c1e1855905c2 0x254c2558bfb0c0a 0x130c26d8a210762)))) (q (q (q (w 0x358421580a110aa 0x14244ce800506ae 0x7462f846b04ee 0x10044ce889c8283) (w 0x10140a0871116ce 0x21520a0c01d133a 0x31444074159857a 0xec615e884886af)) (q (w 0x5062f081410bf9 0x127426181591441 0x287c42a4159933a 0x12742618a2108e6) (w 0x178468b8159133a 0x136e5ce88aa82b3 0x1424235815918c1 0x50600e8141133a))) (q (q (w 0x566451806d1035 0x9b23dac7b51129 0x14f444688b7118e 0x7423588230282) (w 0xf740b141418196 0x46568cd106f2 0x81c71f446b9696 0x1b54198864305f6)) (q (w 0x433586731202 0x11ae170846b05c2 0x21fa0a0c99d0281 0x20de60d871d065a) (w 0x11a4f9c58f1865 0x14f427a85e1131e 0x9e44c28a2113e6 0x504222801d157e))))))) (q (q (q (q (q (q (w 0x14f427a8a9c808f 0x27ce3078b38931f 0x2742023c0471139 0x22ac0f68567057a) (w 0x110400e860505c2 0x276c41b4a9d8282 0x17dc2cd81af047a 0x288454e88ab101a)) (q (w 0x220c3f784f50bc2 0x745e8881900b2 0x22aa3f7c1410882 0x2f4442587ef130a) (w 0x50400e80470882 0x1fbe1368818808f 0x22aa3c6c0a70f19 0x1fba41bc1410882))) (q (q (w 0x7441b8abf04f2 0x11c4518883114e 0x27ba3f7c1410882 0x19d422482df1776) (w 0x227241bc0010dae 0x355440b8279157e 0x1fbc0238895003a 0x166c5f18a04808f)) (q (w 0x11c4404a9d8b32 0x110442440478fde 0x10fc44947ef9096 0x5040238aa18886) (w 0x136e00e84db008f 0x28b462187b5102d 0x9dc26d8e190886 0x11e0a0801d008e)))) (q (q (q (w 0x1b400e82771885 0x208a26dc01d008e 0x28b426d801d173a 0x35fc61988a089b7) (w 0x153c620858f113a 0x130c0a0801d088a 0x11aa2a7c4db008e 0x2244235c8fb065e)) (q (w 0x163c02c8aab119e 0x11aa555c0471882 0x2aac4c2888d118e 0x163c02c8141087e) (w 0x742a7806d1882 0x8f44ed446b808e 0x166c38e8b6b035e 0x379409d88550b32))) (q (q (w 0x1f6c42388fb065a 0x1b427a8c4108d6 0x136c00e85e100b2 0x5042a7843f008e) (w 0xd5c3028b9880db 0x31044c2858f104e 0x1c6c548446b901e 0xf841ee80510c9a)) (q (w 0x28ec43b88fb125a 0x4235815914ea 0x207c26d84c3003a 0x1b440a8047090a) (w 0x208c0a0854f087e 0x3024265404780da 0x1cbc38d8cbb1b76 0x2514385892d07c2))))) (q (q (q (q (w 0xccc0008a330cbe 0x5064c9801c80db 0x11e02385450bc2 0x1fa0acc48500d9) (w 0x25945d0446b800e 0x1efc16c80fa89b7 0xa54549454f940e 0x205c02c8895046e)) (q (w 0x16660238245145a 0x11c2cc8cdb1091 0x19b434681508e3b 0x42368c7b03b6) (w 0x3403f4151815a 0x18c43708e15052e 0x2ce430784691852 0x13d426b83fb07a6))) (q (q (w 0x91438e84450a7a 0x1efa006c5e1008e 0x321c022847101f6 0x30a404e8e15159a) (w 0x14f427a8b390c1e 0x11c122871d088a 0x153a022c00d0bc2 0x3ee1e883cf18fe)) (q (w 0x14bc0a383d70a9d 0x1ac447680fb1582 0x27431882a511d6 0x220429e84f50bc2) (w 0x1efa14bc047048a 0x55413e83cf8202 0x6bc2cf853107f6 0x3402282970c22)))) (q (q (q (w 0x13d45448c430fd6 0x91438e84450a7a 0x33b2006c5e1008e 0x21244d682e10f02) (w 0x28b40b9832d054a 0x21ac61d86350c5a 0x2a240068583131e 0x2204056853d09ea)) (q (w 0x1c746218047048a 0x13d463c8c3a801b 0x5cc51840458a7a 0x23b407d8ac10a5e) (w 0x178408d86e90d62 0x914440853d09ea 0x3c43df40fb808e 0x102c370807f053a))) (q (q (w 0x3ec6f28345000e 0x134c0228627013a 0x127c26e85870d8e 0x1114621800d092e) (w 0x13d402382450bc2 0x35fc44e400d8e3a 0x1c7400684431126 0x16140128ac0801b)) (q (w 0x26a40228ba1085e 0x13d4006843f06fe 0x1c37585dd0a7a 0x1e023824500fe) (w 0x1c14f85830c59 0x22240cd40078bae 0x27244e681b5054e 0x236435d81e705f2)))))) (q (q (q (q (q (w 0xb8444d87890dae 0x1b843018855046e 0x57c51681d9085a 0x100c08d85a11c2a) (w 0x284414f8583131e 0x9142f0851b000e 0x31042c7843f008e 0x1e006853d09ea)) (q (w 0x11c5168cdb10a9 0x2e8423586e0804b 0x10b443585830c4e 0x17842d08e15033a) (w 0x3421f8047048a 0x1c012853d09ea 0x18244c240079882 0x963a1800d087e))) (q (q (w 0x28b403fccdb1095 0x11040128007013b 0xa7a003c047001a 0x246443540f189b6) (w 0x178400380f10b06 0x3421f8047048a 0x1e012853d09ea 0x14f427a85e11211)) (q (w 0x310403f40f1834e 0x69c22080470b42 0x9400380f1145a 0x25ec2664007801a) (w 0x7e40d78611046e 0xdec02285850e86 0x2abc2978ac1028e 0x14f427a85e10882)))) (q (q (q (w 0x1c023800d087e 0x14bc5188a2d10aa 0x13d42f08441155e 0x914006843f0a7a) (w 0x1160128007008e 0x11cc42a84111119 0x4e46f2832d008a 0x2b040a384090e22)) (q (w 0x28c40ab8a2d0b1e 0x17842208aaf0a5e 0x10fc012853d09ea 0x340038047048a) (w 0x2abc29783d30876 0x178427a853d000e 0x1e006843f0882 0x9602c82451499))) (q (q (w 0x10fc022ccdb108d 0x293203fc00d008e 0x1fc516881500b2 0x11c11b8245110a) (w 0x1fe003800d087e 0xa9461587511595 0x1aec11688eb1a5a 0x1f4c47d870f150a)) (q (w 0x24d41998a3315de 0x273a078c485015a 0x23b412888eb055a 0x30c336866b130e) (w 0x3c4459881b00b2 0x110405682370002 0x1fc003800d087e 0x29bc5168541008e))))) (q (q (q (q (w 0x342208047145a 0x2722078c07f000e 0xb8463d86bf02a2 0x57c11b851b1096) (w 0x3ec056815881f7 0x2afc122827d0666 0x34220807f01e2 0x336c42640fb808e)) (q (w 0x11c00380f101f6 0x25dc53d87fc81e3 0x1cd44a040fb80a2 0xf742ca816282a3) (w 0x55e60486f50d2a 0x3ec240864d118e 0xa9c5a5800100da 0x2b41708a170566))) (q (q (w 0x2154036c8b7046e 0x5ce094815082b3 0x28b44118935116d 0x1c03f80f102b2) (w 0x24d441140f1808e 0x24d404e881882b3 0x11c03f80f11146 0x1e003800d0882)) (q (w 0x9f2006c0a901f5 0x178406585fd0a8a 0x1fe0038047048a 0x27624c84a1053d) (w 0x1adc1208a7d0f51 0xc24183824f012a 0xd1c31a83af054a 0xcb46b08bb100c2)))) (q (q (q (w 0x2d345ff8c710142 0x8dc58388db013a 0x395c02384f9133a 0x100400385e10bfa) (w 0x32e003899d0f96 0x32c14a8d4b102d 0x11c12282371cae 0x336c02340cb800e)) (q (w 0x1c4ce80cb10aa 0x395c6a588148197 0x9141ea8007046e 0x32c02280cb008e) (w 0x26744464045808e 0x266445540cb800e 0x11c12285e10bfa 0x1fc27c8007133a))) (q (q (w 0x22da022c0450196 0x114003899d0a12 0x32e0038508808b 0x1c4ce806d008d) (w 0x27ba036c0cb008a 0x395c0ac40f18002 0x26740238855116e 0x1b40658045000e)) (q (w 0xa7c1a88d6680db 0x40466940cb819e 0x56457787c282b3 0x14242cc8a6f0196) (w 0x1c4ce80471cae 0x1e03f806d008a 0x11630289b3008d 0x19cc4c887210065)))))))) (q (q (q (q (q (q (q (w 0xce00388cf0002 0x1eb42a2827b107d 0x12c02c8055104e 0x3794598406d800e) (w 0x46c03688fb065a 0x1ae447486e910b2 0x11444884850066 0x11c0528007046e)) (q (w 0xcc3fd8a208067 0x1b60238237000e 0xa340298bf3140d 0x19dc06483a10332) (w 0x193407180e70cca 0x23b416180a50002 0x10e435c86810d62 0xff40108623046e))) (q (q (w 0x124459384190b7e 0x1ae44c880a50a36 0x1fe02382370872 0x20545d78e3b108d) (w 0x1fc441888100b2 0x1c0198a2100da 0x178457b4033808e 0x11c25c87ca808f)) (q (w 0xcc4ce889d133a 0x11c4ce88aa808f 0x2282023c0331542 0x1b60238007008a) (w 0x1b421f80451a0d 0x1e0038033008e 0x72019c9b118c5 0x12e444a404584f2)))) (q (q (q (w 0x323c00e40478f86 0x1f8a036c2e104f2 0x103a03fc279016a 0x2a1468840cb848e) (w 0x12f46a241998f22 0x376c413419b880e 0x3f456989c1062e 0x26445428779045a)) (q (w 0x1f4c2428a3b11f6 0x18d4413419d8f66 0xa9423985670c32 0x239c4f48419193a) (w 0x194213cc0ad125a 0x117c3a081d9018e 0x15cc68984ad0c16 0x207c4088827171a))) (q (q (w 0x9dc00e42958fa6 0xa941238ad3052f 0x181451b87590f66 0x1cbc58f81bd052a) (w 0x13ac0e887050e16 0x2a1402887d3103e 0x13c453a8c13102a 0x1b9c003881d0e6e)) (q (w 0x1be41f68ce2848f 0x209c31686350c1e 0x159c3e9838f0ad2 0x1f4463880b8852b) (w 0x91c40b843f169a 0x206c003866d0186 0x74052862d0baa 0x2e62b380ef141e))))) (q (q (q (q (w 0x93c0e0828f1a79 0x19f44c380e701c6 0xa9400e80a50172 0x344c31a8a0f03b2) (w 0x1f4c40f882701de 0x2e600e89b70ace 0x29c40a8aa7102d 0x134439286750186)) (q (w 0x1ad43c88a8507ca 0x2e43d982770fa6 0x283c2b488268173 0x178c40b41c19036) (w 0x9dc0e082479872 0x21ac0e185128383 0x1c61c85470b9a 0x29f46c886ee851f))) (q (q (w 0xe6c14a8791150a 0x209a14ac1c1003a 0xa5440d80ef136a 0x2e40e0801d046e) (w 0x70658988148173 0x2a9c13b89b30039 0x327214ac605102e 0x704385872f0172)) (q (w 0x7413b82471036 0xa5440a84a50e1a 0x1c40e86170916 0xb3c57e40b99032) (w 0x357a0cec19d003a 0x8dc475868f10de 0x46c0ce8277003a 0x1cbc64e8b1f0ace)))) (q (q (q (w 0x236433a86bb133e 0x28ec38787050e16 0x204440a8a75090a 0x1c40e84f1103e) (w 0x9543728dc6833b 0x1c37c8bfb1806 0x205c21f84010bc6 0x10fc13b874f0542)) (q (w 0x205c2f18aa70802 0x20640ce84f9104e 0x3dc3d9419d904e 0x25240fd81fd0612) (w 0x168c23084670be6 0xe9c1e486f91a9a 0x15dc20b85bb0b66 0x67440d854701de))) (q (q (w 0x2e400387d3104e 0x127407789988173 0xdaa07bc2770886 0x29fc1ed83f5150a) (w 0xccc13c86e70f66 0x205c2208c111036 0x7405c8007103a 0x279437c419d84ee)) (q (w 0x1ecc6d984b51c5e 0x67440a844305e2 0x2ad440b419d8172 0x108a05cc19d0172) (w 0xdfc3bf419d8682 0x2e605c88228383 0x7ee09d82cd04c5 0x91e19d812912bd)))))) (q (q (q (q (q (w 0x19242428c931bbd 0x283212ac81f014e 0x2d6418942778b12 0x29c40a4279862e) (w 0x170c27d89cc852b 0x24b43b586bb0b8a 0x30a14ec0ad0ec2 0x2e2a159c0550c1a)) (q (w 0x182189cda71976 0x1eca1bfc093182e 0xd4c1e2837f01fa 0x20521bfc22d191a) (w 0xc4a1e4c4af04aa 0x2d442678bc907ba 0x17c43b487211b3e 0x24c65d893a8627))) (q (q (w 0xc4c60487b301fa 0x367c1bf835b0082 0x1c8440f8811102e 0x289c0cc822d191a) (w 0x20941a585f10ed2 0x2e02189c8230172 0x120c1c98ae517d2 0xdfe25784ad0c0a)) (q (w 0xdfc41385871b45 0x207c408881b0a76 0x208c20680b9104a 0xf8426281d086ff) (w 0x12bc1bf833306c6 0x289c3b0892d103e 0x2e441285f10ed2 0xf741f089ec83a3)))) (q (q (q (w 0xccc5f68b4f06c6 0x2e042c78a5686ff 0xf6c47988271272 0x206c29d8485098e) (w 0x208c11681d106fe 0x24b43e9881f1022 0x1c843af89010ec2 0x1da451383130332)) (q (w 0x2e4412834b0be2 0x13d42268adc83a3 0x204440d8be70a76 0xdfe4118567103e) (w 0x268c49c81e914a9 0x240428d89ed095a 0x2fb4408881f0ebe 0x2e044dc81bf06fe))) (q (q (w 0x2054390863d0726 0x17c43b48a2703a2 0xc4c05c88250696 0xdfe189881706a2) (w 0x336413c82cf0501 0x344c0d3839385d6 0x205c1a88d4d1046 0x1ecc07e837f104e)) (q (w 0x289c18981990fa6 0x20941a585f10ed2 0x7460e888150172 0x1ecc0d380fd0725) (w 0x6643e988231a26 0x17c43b48a2708e6 0xd2c41380b9104a 0x6660e8848b03a2))))) (q (q (q (q (w 0x1f7a0e8cda508a5 0x2b46ef4313856a 0x12140538a8c86ff 0x203c40f8d2e8727) (w 0xd5c63643d18332 0x340a1e9c617101e 0xf5657186f9093e 0x26aa1ebc4b71089)) (q (w 0xd045cd43fb87de 0x1f7c00e44038aee 0x29c31a82a5059e 0x35b2167c49f0afa) (w 0x29c5ef848f08fa 0x24b41db881f1022 0x17bc3b587610cea 0x19ac56a8c1e880f))) (q (q (w 0x287c65682bb0556 0x2c0425684af06f2 0x207c40888150906 0x203c3028007103a) (w 0x12ac540440b8172 0x18141c7840b17f6 0x205c41380b9101e 0x209c05c83d28817)) (q (w 0x1be425e87b2881f 0x10042f18bfb0542 0x102e205840f102a 0x10fc05c83d31029) (w 0xf4e41388170816 0x72205c4bf0df1 0x34dc127423f847e 0xbe417e81dd1aca)))) (q (q (q (w 0x181c23b8a18881f 0x10b615b8a1e8823 0x290a217c0a51ac9 0x39a22fc70f0ef6) (w 0x117e248845f0d06 0x72098c1310039 0x99c00e426384c6 0x996132801c84cf)) (q (w 0x72163c2c70039 0x9a400e42cd859a 0x9ae135801c84d3 0x7205ac0b50039) (w 0x2dc00e425f84be 0x986130801c816f 0x7213ac2750039 0x96400e4135826a))) (q (q (w 0x8f611e801c84b3 0x72165c2cb0039 0x4ec00e4137826e 0x4f609e801c8277) (w 0x9f2140c2450501 0x91413f427d848a 0x4fe122813e84ff 0x720a2c2450289)) (q (w 0xb4c00e425d84ba 0x119e595801c85a7 0x72234caf90039 0x2c6400e446b93e2) (w 0x11c6586801c88db 0x72262cc3f0039 0x1f5400e44c78d6a 0x136e312801c89af))))))) (q (q (q (q (q (q (w 0x7227dc9790039 0x20b400e45099342 0x14de12285368a7b 0x722a0c94b0039) (w 0x282400e437786ee 0x2f612280bc8a8b 0xb5204cc0990039 0x91465a42d5848a)) (q (w 0x16261228aea8a9f 0x722ccc2451981 0x2bc400e45a192ce 0x17864ad801c8bbb) (w 0x72304ccf10039 0x339400e460b99e6 0x188e122895c8c1b 0x72286c50d0039))) (q (q (w 0x35e400e462593d6 0x1a3612289988d03 0x39235acd1b0039 0x363c00e40e5848a) (w 0x1bae54a801c8dc3 0x72377ca050039 0x62c00e471d961e 0x1cd6592801c8317)) (q (w 0x303204fc245013d 0x9145b94743848a 0x1016202801c8ea3 0x347a3bfce370039) (w 0x386400e47d1848a 0x1f7e4ba801c8fab 0x723f1c2451b05 0x91437247fb91a2)))) (q (q (q (w 0x20b6515801c8dcb 0x72254c2450951 0x1f6400e41ed83da 0x107e20f801c8fb3) (w 0x7241fcbf70039 0x21c00e47d78fae 0xde01b801c810f 0x721e6c3cd0039)) (q (w 0x25fc00e480d901a 0x96e12d801c908b 0x72435cc590039 0x1fc00e48d1953a) (w 0x916122828e80ff 0x221a00ec1fb0039 0x18c20fdc88f000e 0xef2147c79713e6))) (q (q (w 0xedc23988811132 0x8fc13448db8d8e 0x244406b8091039a 0x316c03b80f30602) (w 0x111c151828e81af 0x236c14740f38dfe 0x13fc2e188cc839b 0x239c49688950666)) (q (w 0x3cc44085ed0ec2 0x236c31a85670bce 0x179c22381cc851f 0x7342c1828e839b) (w 0x3cc32788db0c6a 0x17b43b586bb11b6 0x3ce1e788810bce 0x2204079870d1141))))) (q (q (q (q (w 0x237c1e18712839b 0x2272147c6050c7e 0x73413a87bf0e6a 0x22820e6c3cf0fd6) (w 0x111e44080f30922 0x106438a80ab0c99 0x24b41b783990962 0xff45a240ab91e2)) (q (w 0x226426180ab051e 0x1d84223892d10be 0x240431f88df0786 0x181444085ed0ebe) (w 0x3aa055c0f31142 0x2ac16c8315045a 0xa940e683cf113a 0x228430284470c3e))) (q (q (w 0x17b43b088f101e6 0xeec41083688157 0x73662a871281e7 0x25c2223c11d04a5) (w 0x2a3a327cbe702e2 0x23ce3ce88db80aa 0x1dac35d86e30ef9 0xf3c18b83190bda)) (q (w 0x2282371c89d0452 0x22742ba877d8872 0x17b43b586bb046e 0xf3c40b86e304ea) (w 0xf3c2b6877c8aeb 0x8dc2f6876b0d76 0x15b62ba815f113a 0xdac59c832d13f9)))) (q (q (q (w 0x1b8e1ed83e907de 0x19340b780d70409 0x6c42338dc10f7e 0x1a1c42f87eb1132) (w 0x125424d8b7f1672 0x16437184e908e6 0x23c43b5869b0fd6 0x17b43b48a270ec2)) (q (w 0x227405583cd1142 0x28c2ba85e70ada 0x240416c87090142 0xf3445085ed0ebe) (w 0x179c2b6889d0156 0x9a40298c6681af 0x2acc116823d0f3a 0x1fac06b83150402))) (q (q (w 0x22742f6876b0d36 0x35e05085750ada 0x225428c85471139 0x46c31582371862) (w 0x2e5a0d8c2a504a6 0x281c0b78a7d051a 0x23b434b824101c6 0x19b433586710cfa)) (q (w 0x6c419680590186 0x764440849d1126 0x2264152876511d6 0x1c44b814d0fd6) (w 0xbc40528ad108e6 0x6c613d8817052e 0x151c311841b0bf1 0x9ec14b889d0be6)))))) (q (q (q (q (q (w 0xa366b789ee840b 0x225233ec5c30a45 0x8dc0528c31040a 0x6c413d8817052e) (w 0x46c5d9889c840b 0x8dc618889504a2 0x1a1e13d8817052e 0xa5c05281b1040a)) (q (w 0x816144828c8363 0xa5a144c67d0825 0x14dc44e467d814a 0x19f471688950362) (w 0x9ec40b8297046e 0x261c0038897065a 0x394435b41b18d7e 0x5b2384c2530a6f))) (q (q (w 0xafc102804f08ba 0x226417289cf0e12 0x6c4503867d10be 0x205c0a68297046e) (w 0x13e003889704f6 0x1a1a0d8c2e5139d 0x2941278205854a 0xa5c11b86bf130e)) (q (w 0x814129445d809e 0xb944e7804f014a 0x117442f8899140e 0x9ec40b814d052e) (w 0x273c29b8007112e 0x226422e8a0705ca 0x205c0a6829710be 0x13e003889704f6)))) (q (q (q (w 0x225c13d8537102d 0x23b450381b1000e 0xa5c42f88990d62 0x225c13d8817029a) (w 0x13c4508439000e 0x34fa027c297046e 0xb9414641b18152 0x486090811d140e)) (q (w 0x227461c86230ef9 0x57c11b804f181e 0x263451d4197832e 0x18c42b38473193a) (w 0x33243df42058c5e 0x1a5c0908b8684a7 0xa3635886b711da 0x22640cbc14d032e))) (q (q (w 0x1176003889710be 0x8a418b80fd11e5 0x13c50382d9113a 0x1ae4339845d102e) (w 0x14de35888ed0f7e 0x236c0c381cb0f39 0x1ae429b8673028e 0x205c2a6804f0452)) (q (w 0xa9457d41cb88ba 0x46c0e18d23028a 0x6340c3802d0096 0xb646418310805b) (w 0x236c33588ed140e 0x51c5ad80fd0f3a 0x72c21c88a1005a 0x8a42e58237000e))))) (q (q (q (q (w 0x117440b854d009e 0xb644e87bf014a 0x13c22e8253102d 0x30e444e41458fd6) (w 0x72e016804f112a 0x94e2fc85cf0c01 0x14de1518797053d 0x173e008800b1a8d)) (q (w 0x188e21e84010339 0x288a33ec02908c5 0xe9c3b746878556 0x2b0c56c446188c2) (w 0x1cec17c46b7978e 0x17b43b586d705e2 0x124c22787128e13 0x1df623f8df48e77))) (q (q (w 0x267c13985c516b9 0x121c23b8be691e7 0x181430f861d1076 0x175c0bb82688c3b) (w 0x25b457d8bb30756 0xb8438441778dfe 0x1bc438a84b08e13 0x24043ac864108ae)) (q (w 0x6a452e81a288af 0x179457b46f19896 0x246625c87b69213 0x174413349099212) (w 0x261c4968dbe9277 0x252e15a88489283 0x194c4ff823914c9 0x8e602c8d230152)))) (q (q (q (w 0x1b3c48088f10c39 0xe7c2b8461d8d9a 0x256e15b861f1842 0x1de44f187210e99) (w 0x1a943a4895b0eee 0x187416f89ff0892 0x181402c8239023a 0x376c56f411d856e)) (q (w 0xb841ae423984f2 0x1cbc65f4279829a 0xb7c6d48db88c3b 0x7a4087474d85f2) (w 0xc84466495b83ca 0x25764178892919b 0x226422e889f0ada 0x1ed222ec81710be))) (q (q (w 0x13c61c886b157a 0x1cd24b2c817113a 0x1fac3df87358202 0x46c0b5876a92cf) (w 0x2acc11e82630bda 0x5ae3f583110402 0xa9437f8c771141 0x13d429d8cea92eb)) (q (w 0x9c4450889718a6 0x5ac0438147029a 0x1a20b5c7eb0622 0x176c28b81d7067e) (w 0x742bd813b016e 0x5ac18289110fb2 0x3ac029897515be 0x21ac3df84c70f3a))))))))) (q (q (q (q (q (q (q (q (w 0x205c3f589671126 0x22644ae401d913e 0x5ae40b806990be 0x16444f80d71715) (w 0x205c18182ff02d6 0x8b4505416b913e 0x35e44e80d7062a 0x1643718de70b6d)) (q (w 0x1d8c4e284730ace 0x35c152830704be 0x19d44788901144e 0x1dac3b0875f0ed2) (w 0xf3445086050bda 0x2ac1e7889f113a 0x740b58069113e 0x227422e8965113e))) (q (q (w 0x122c0ad401d902e 0xd6428c40698586 0x34cc23540d791e2 0x85403a8d0a82d7) (w 0x85607e84630cfa 0x742181c9b511ad 0x1b5c17c876111e2 0x13920e8c5ed0ed6)) (q (w 0x2a141ed87b301fe 0x108c196836706c6 0x9a428785b0860b 0x362c2b382a5098a) (w 0xd4c4138b811372 0x2ca424e83e91c4e 0xd2c2e8830508e6 0x10f42008433086a)))) (q (q (q (w 0x1da4513876b0d76 0x12e43d943058be2 0xc16411830506b3 0x205a1b1c3571385) (w 0x12b44724305860a 0x301c59f89a2898b 0x1d043a38be70ca2 0x139630c85710c7a)) (q (w 0xf62205c4bd0815 0x1be403b83ed0332 0x205c20583051032 0x19340518b8a8333) (w 0x28946cf8c091976 0x1da43908811103e 0xf6618288190bda 0x143e2f88bd714f9))) (q (q (w 0x34661284ab01a1 0x1f4c41182810471 0x179c46d879101fa 0x21840cc45718f66) (w 0x238423284a10c06 0xba448882eb0b4a 0x1bfc3e98acb05b2 0x25a0ccc3d9104e)) (q (w 0x6643c88a850566 0x24043d988230ae2 0x17b43b5875f0cea 0xf644138811103e) (w 0x203a04bc3051032 0x25e40f80971a5e 0x23244c08cef09fd 0x180c5d286b10e52))))) (q (q (q (q (w 0x25cc31a862d04be 0xd041d6881b09e2 0x8cc21180a1065a 0x12fc2058d4d071e) (w 0x207440884ab097a 0x10fc20080b9101e 0x25c41280070c2e 0x178c21f8401086a)) (q (w 0x6663d98097104a 0xd6404b8bfb1049 0x20940cc83d31032 0x206204bc817012e) (w 0x205c0cccc1107a6 0x265c2f6882501de 0x34041b142b39046 0x20541788811103e))) (q (q (w 0x2e22182c827012e 0x209c30283050922 0x25c40a82dd05c6 0x209c46f89390b22) (w 0xc1615987770f06 0x15dc316860312a1 0x208c1598783060a 0xb3c20389a68567)) (q (w 0x205405c88251852 0x29c6e74305812e 0x205425b83e909d2 0x25c05c8825102e) (w 0x113418e836a86c7 0xfbc1fa86f9150a 0x25c40a881f07b6 0x102e68e84e887b3)))) (q (q (q (w 0x16441b183d906b2 0x205c18288271272 0x1da4513875f1202 0x2e441288230bd2) (w 0x1392182c2b3101e 0x2e0452f8287037e 0x181446f8ae50906 0xc145458818850f)) (q (w 0x20942f487690e42 0x2054159880f0172 0xd5c57942b3812e 0xc164138097102a) (w 0x269425481f30ddd 0x13d429d8dad0c52 0x7cc1c9881883e7 0xd1433a892d0e42))) (q (q (w 0xec3b587610ed2 0x15dc6f58b9b0bda 0x205400388250fa6 0xacc40e8823012e) (w 0x2404390828683e7 0x1d843af876911e2 0x13e4408881f0bda 0x25c40a8007104a)) (q (w 0x24e42c785b086b3 0xfbc2f6875f1202 0x205c25986f90af2 0x163c5c8852e8727) (w 0x24045138a851272 0x1d7c3b483db07ea 0x179427a85ed09d2 0x206440b85f70726)))))) (q (q (q (q (q (w 0x14ec0f9882706b2 0x207400388251046 0x41c41243938566 0x2a145364107800e) (w 0x203c33a83930206 0x20642f681070ed6 0x20940f9882706b2 0x2054159881d000e)) (q (w 0x22d44384107812e 0x7ce3b586bb015a 0xace2f18441094d 0x6621acc9010661) (w 0x199c319419981de 0xb8431f86030727 0x1d7c480876b0dae 0x10c21ecc8250bd2))) (q (q (w 0x209404b844b07a2 0x12ac2ea85cb0986 0x1b5c1ec863b0726 0xe4e41285e90ed6) (w 0xa9437f80b11281 0xe4c407896d090a 0x20542f48761020e 0x15dc0cc8825012e)) (q (w 0x171c69243939046 0xa621e8c0b111d2 0x206405387b31ad2 0x209408384ab0726) (w 0x25c40a88230332 0xdac1df831c8533 0x1be4542844d06d2 0x102c1ed83ef07ea)))) (q (q (q (w 0x12ac40f830506c6 0x17a43b48a27020e 0x20544118199104a 0x2f9a182c299012e) (w 0x2b945c081bf0716 0x1c8425684af0906 0xd8e30285e90ed2 0x209c1b183051031)) (q (w 0x208c0cc88250532 0x25c40a8811103e 0x157a083c10709f2 0xf220cccb8303b6) (w 0x41c40b41db812e 0x208c6088816820f 0xeec65e86948533 0x20d443482e71042))) (q (q (w 0x2aec20c83fd065e 0xac44968901144e 0x1d843af8769058a 0x1a8430285ed0ec6) (w 0x11cc27c8811103e 0x205414c8825020e 0x25c40a80a7012e 0x205440f83bc860b)) (q (w 0x125c37c83b7012e 0x20941828827093e 0xa6608384730532 0x4b41fe832f1891) (w 0x12940834027804e 0x4b614c8617012e 0x19b4207898b04a9 0x18f45a8838b0d9e))))) (q (q (q (q (w 0x203c15a87f11282 0x2c4408881f0172 0x9a12ac097102a 0x6e450984190c7a) (w 0x292449689410e42 0x20942f687610ed2 0x204440f80b104aa 0x2064083847309f2)) (q (w 0x9e04b88150532 0x2064408881f03d5 0x25c40a88250532 0x41e19686368163) (w 0x17cc152825d0a32 0x208c2bb85471292 0x9c05880b9101e 0xa6440c812d104e))) (q (q (w 0x2a2a013c097102a 0x377a058c72103b6 0x9a2096c4190722 0xd2c52941db94c6) (w 0x8c5d3812a84ab 0x4ae39587a7037e 0x2e343458b230a0d 0x18ca14cc48108ea)) (q (w 0xc1630185bd185a 0x25a21b1c1bf17b5 0xf0434e82990e82 0x185c2398481060a) (w 0xa661b182a5169e 0x24b414c812b0831 0x2c443d3412b91ce 0x16f41e04299925a)))) (q (q (q (w 0xc162838503171a 0x170c1e08b8d09fd 0xc1412484150b7e 0xd8c09582990902) (w 0x24b45a788e70c2e 0x92606783d48257 0xc161b583b914a5 0x59e41083bb02cd)) (q (w 0xa521b4c6190831 0x19941d04295812e 0x117c02a80510c9a 0x209c1ab86b710fe) (w 0x1c40e88151022 0x206c04b8a750172 0x2a1432f4357804e 0xd5c12487b301fe))) (q (q (w 0x206c04b8a75102a 0x208c40b8441004e 0x304c5c982fc86af 0x267c12086d5193a) (w 0x19ac338867311ce 0x195c06182a50cda 0x3fc3d9439389e2 0x203c4088393150a)) (q (w 0x9c40d8a750172 0x209c124848f08fa 0x25c40a83570922 0x207440b84411046) (w 0x25c40a80a7000e 0x2c7c0de8b368173 0xf84397871b193a 0x28cc4a2870b125a))))))) (q (q (q (q (q (q (w 0x121430b8a61052a 0x29d405c881907a6 0x13c404b88151022 0x9c40d8007103a) (w 0x13ec12387448173 0x123c2e385c31612 0x28ec65b84970c1e 0xb3c05384070df2)) (q (w 0x239c4968a751022 0x17c43b08c4d104e 0x9c40d80b9104a 0x1e32124c097102a) (w 0x239c124880f18f6 0x1dac3b08675125a 0x206c4088a750be2 0x209404b8815004e))) (q (q (w 0x19d405840278172 0x25c40a876b0ed2 0x20942f680271032 0x251c41240278172) (w 0x24b401340978172 0xa7a013c823012e 0x127c24b8bdf076e 0x2cb4317409788e6)) (q (w 0x2f3c48885850276 0x105c18a80b18dfe 0x92645f80268173 0x262205cc6ff0171) (w 0x10340554295893e 0x40425b87be859f 0xf3a1abc49d0f2e 0xd5c27183c50866)))) (q (q (q (w 0xf3a1abc49d0f2e 0x227a1c9c357087a 0xe861ab8443087a 0x1efc3ce84bb1a85) (w 0x17b43b5867511b6 0xd5c21e849d0742 0x72c44f43578726 0x29fc1e284328397)) (q (w 0xe862208393896e 0x48437443bb8f96 0xeee60883ba8243 0xd40be807b0a31) (w 0x2446eb8181182e 0x5f61f58077044e 0x236c336892d012d 0x5a204bc0ad1196))) (q (q (w 0xfa42bb81698136 0xeec403828111a6 0xa601487648303 0x1f3448d823911a5) (w 0x72c0c08ab5100e 0x1f0a0c0c2f10986 0x60444a88b90742 0x72e11488d28303)) (q (w 0x234a1d0cb8f11a5 0x24b420c847319aa 0xeee19980ad0d7e 0x21ec1da80bd0079) (w 0x1764204862f0092 0x150c0c1817f0baa 0x9cc0a383a10876 0x8dc3b2831505b2))))) (q (q (q (q (w 0xeec1bd84f90686 0x179417884c31236 0x1f3466483510396 0x12dc49a8027100e) (w 0x6041ab889f111e 0x554175807c807b 0x1f340e5803d0b3e 0xd5c4478935004e)) (q (w 0x2143b2403d8302 0x25c31a4049862a 0x89c18381c90f56 0x13e41bd80490452) (w 0x332417884c31236 0x24d401388070f9a 0x1f60c08357111e 0x2f7c2c783590e09))) (q (q (w 0x33542bf84730b6e 0x27bc46983b707d2 0x24441808273029e 0x91c093807d05b2) (w 0xf446184f112be 0x1f3448d8cc90776 0x8dc17884c30002 0x227c25b88cb100e)) (q (w 0x24d40138333015a 0xf60c08357111e 0x9c13d8ab50289 0xb641e5407d926a) (w 0x9c440835f0882 0x21413d8cc8810b 0x1f9c0fd87bd0202 0xd5c0c0803d00fa)))) (q (q (q (w 0x18c3fe8d70807b 0x1aec0008889014a 0x1dac46c835710de 0x17bc3af899f0ece) (w 0x2232031c237007a 0x116425840858452 0x1c544ad863f0c86 0xb64087864d17e6)) (q (w 0x45f680850092 0x24043f383b70986 0x17bc3b48a270ebe 0x18c0af8101007a) (w 0x192a024c3570f7a 0xd3c36f86a70ffa 0x18c02482370002 0x17bc3b586bb076e))) (q (q (w 0x21040134049807a 0x1dac35d82370092 0xa02024c03d0bde 0x18e0808ad302fa) (w 0xa940318943151d 0x2943f385e70f32 0x1ef42f7876b0cea 0xd5c11b8049110a)) (q (w 0x236c3d24049807a 0xf456d87a8810b 0xa0204bc049015a 0xfa411c857702d2) (w 0xfac0148062817b 0xd5c1bd80bd012e 0x2f3a014c03d0bce 0x10ea031c009068a)))))) (q (q (q (q (q (w 0x18c404bc5cb0baa 0x13a41e28799054a 0xef205ec4b7015a 0xa43e380bd08e6) (w 0xd5c03183b7046e 0xf402482cf06f6 0x18e56d878a8053 0xf401481030202)) (q (w 0x13fa014c049015a 0x4a449688e71aa6 0x17bc4b08761053a 0x2b43e387c30666) (w 0x2f7406d88cc817b 0xccc14e81290532 0x36e3b088e7125a 0x2f7c2398cd5116d))) (q (q (w 0x1d8449680db1166 0x8dc2f7879912c2 0x2f408084b7015a 0x12416783b70052) (w 0x1c5344029807a 0xb400e403d8ede 0xb44024049913e 0x12444f804f017b)) (q (w 0x5a6259876e8093 0x5f61528d0511b5 0x24446b483150f56 0x34342d288070972) (w 0x5fe024888f0052 0x5fc11c82290501 0xbc426187cd1236 0x308c6e8417f900e)))) (q (q (q (w 0x13cc2be86290b6e 0x1ce410b876f0dca 0x100421e8d13019e 0xa44038d0d02fe) (w 0x24d4260417f8092 0x27d20c0c3ef1936 0x1f601484c100fa 0x127c2be8a0309d9)) (q (w 0x3dc013818100fa 0x2ad467c8a1d1822 0xa4024817f0882 0x154c2938dd08093) (w 0x13b418586290b6e 0x127c2be863507de 0x15f46c6863480fb 0x17bc3b586bb093e))) (q (q (w 0x378c3de40f78092 0xa7427f417f8982 0x1d8447387c30666 0x60e6dd88b28303) (w 0x18d44b685670301 0x1dac35d88eb054a 0x173a0e4c0490bde 0x72601481c9092e)) (q (w 0xcb41998bb30df5 0x106400580150022 0x6220e5c473092e 0x24007811500be) (w 0xc6418a82811222 0x13a465285ab0b5e 0x12e40e585a50c6a 0xa9408d81c90202))))) (q (q (q (q (w 0xa447580ad0dd2 0x24b43b586bb0bce 0xb3c02485ef0ec2 0x12401480f702fe) (w 0x38bc00a8e1e81ef 0x100421e88290e72 0x7e42c441c98352 0x2ec40d7805f0b6e)) (q (w 0x1d0c6b9807d1ac2 0xb24184830b0dca 0x1ce406780e518ba 0x100421e86f10392) (w 0x16942b681a30352 0x179c07b840d093a 0x238a024c0290092 0x33c050829f01d2))) (q (q (w 0x68c200843d0e72 0x2ada03ec0490052 0xa0459c87070ac6 0x18c44c18de30c22) (w 0xf3c35d8c830f7e 0x179c03e85eb0ed6 0x1244018029046e 0x142a03ec49d081a)) (q (w 0x3a603e889f009e 0x1a34080850b0f99 0x10f406780e50f1e 0x124014807d01d2) (w 0xc24637855080fb 0x178c55a8e4f0bf2 0x1104072c49f000e 0x12417884c31236)))) (q (q (q (w 0xa7c159891a81d3 0xa417884c301d2 0xd6c6e840e98092 0xe9459787d1000a) (w 0x127c151858309da 0x393c2fc829f0aa2 0x1c2f18441143a 0x3a402480290f9a)) (q (w 0x28740ac829e81ef 0x1d407c41c98882 0x2ed43b289110397 0x13a41fc860f0c62) (w 0x12e407481c91a1a 0x200c07b8029053e 0x5f431a42178092 0x85c1f883a90f56))) (q (q (w 0x724686888f09d2 0xa407480f70972 0x23e2074c07d0092 0x160c45982ad03de) (w 0x19d446c82370002 0x159c27f86e90372 0xa9420c84730c6a 0x170c3b586bb11d6)) (q (w 0x239c49680ad082a 0x18c207bc5ef0ec2 0x3dc14f817d8c1e 0x124014841908e6) (w 0x23ac1528761125a 0x17bc3b580ad0d76 0x125c0be40f781d2 0xa940248029053e)))))))) (q (q (q (q (q (q (w 0x17bc3b586bb11d6 0x404274417d81d2 0x160c1d480470f86 0xa940be849f0c6a) (w 0x17bc3b586bb11d6 0x338431a417d81d2 0x125c0e041b9893e 0x40425c81b9053e)) (q (w 0x17bc27c81808383 0x60427e80f68303 0xa940be84f90382 0x12401486e911d6) (w 0x3a42f7876b0d76 0x6e415286ec81ef 0x5fc3de81010972 0x1f401480e901ee))) (q (q (w 0xb3c0a2889e8053 0x1f401488810052 0x2e409e83448053 0x35f4488407d82ee) (w 0x804443831511a2 0x9c3f38b63170e 0x17c43b5869b0b42 0x12e40dc84c107d2)) (q (w 0x1ef46f186ff0202 0xa444087d5111e 0x16dc46885528173 0x2444180857f0b76) (w 0x3a608085a10ff6 0x8041428dc102dd 0x47c074831519b2 0x1f444280b9024a)))) (q (q (q (w 0x1f9c444800107d2 0x9c02c8de30982 0x17c43b5869b0b42 0x40437f84b90372) (w 0x22043ea888f0f7a 0x227203ec88d0052 0x1bfc0808537087a 0xa424e84fb0c1e)) (q (w 0x1bc414b83cc8173 0x4042d080b9006e 0xde24e80290dfe 0x57c05cc575113d) (w 0x25b46b98443003a 0x1bfc62586f10afa 0x127427d85d50b96 0x1efa074c07d0052))) (q (q (w 0xc9201bc07d006e 0x10f447184050fda 0x200c01b81a30352 0x13ec2e585d501d2) (w 0xa437f807d093a 0x1f625b80d2806f 0x3a645c83330cad 0x3de46980a700c5)) (q (w 0xdc29b81030202 0x2bb2092c0290dfe 0x2c00a838d064e 0x1f4092857d0fda) (w 0x13ec31a85cb0baa 0x33c01487d50dfe 0x33c25b85ce80fb 0x30d2092c07d093e))))) (q (q (q (q (w 0x516008800b071a 0x2ec08b811304d1 0x204c317417d8706 0x3724218417f95f6) (w 0xc340bf85cb0c4e 0x1bfc132826904ea 0x230a0c0c23f0812 0x2bec03188b9040a)) (q (w 0x60405084350b96 0x1f5437f8409158a 0x2d041f480370052 0x127c092814515c6) (w 0x5fa0c0c0cf00fa 0x3784132826904ea 0x2ec0be80d306a6 0x103401486ff0302))) (q (q (w 0x127c0928145006e 0x21a05dc0cf00fa 0x5740c54087861a 0x9d4340813508d2) (w 0x16e42db85770aa6 0x10cc7138351010e 0x2b8c05d8009000a 0x1bfc092814507d2)) (q (w 0x127c06780290faa 0xe04686408780fa 0x4042d08ae3004e 0xdc01487d5010e) (w 0xe4c14f408780fa 0x1f424f80cf010e 0x21c14f8b4101ee 0x1f54067807d093e)))) (q (q (q (w 0x1f3203ec0370052 0x13742ee80a100c6 0x168413a81030202 0x18e03e80290faa) (w 0x16437f80a701d1 0x33d2043c0270faa 0x2ee01487d50dfe 0x25e04b8afb11a5)) (q (w 0x2e1c469811b1765 0xcb404b83511186 0x11cc2698d0d0832 0x19c449686970176) (w 0x1f437f80c30cda 0x1f54043802700b2 0x29c014803700c6 0x29c1244087806e))) (q (q (w 0x18e01b808700c6 0x227c14b87fb0f7d 0xdc03182cf0fd6 0x81444b40298052) (w 0x201444e4037800e 0x142c44080370b96 0x227a01bc895008a 0x444c8849122a)) (q (w 0x142a01bc0370052 0x123c2754063808a 0x30c51d8cb700a2 0x19d44cf8a271322) (w 0x13c439987290e62 0x61a043c0a70666 0x2274662854d1a62 0x327458f85670236)))))) (q (w 0x225c44084f1010e 0x2264003804500c6 0x325444f40638fd6 0x212444a846b00c6) (w 0xb2c15280290fd6 0xa44248cdb006e 0x6f 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,26911195140),(3,2040039),(5,119860593524869),(6,55528894382085),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(12,1062977070776754213),(14,135254293094568),(18,55528894382121),(19,1376296),(20,16980385985),(22,1121532111264161845),(24,841831266384576189692098281476),(25,209460992057364),(26,14228693133),(27,1139536065151549609),(28,3911146645022183014409),(30,981897982155620454),(33,113260906021007),(34,136901614182452),(35,125359426887780),(36,1139543211976958005),(39,136903560536249),(43,544982288719904821),(52,1878069770600226836),(53,112162870763652),(54,136901614182465),(55,62871263855894124295159943),(57,463922443028152367),(61,15905955972),(62,1139534415280136385),(63,9187437908347726225460),(64,222655534145545),(66,153941292441653),(67,1607843348000579669),(68,180325276221481),(69,1121531563320287401),(70,12986985262783440371716),(76,1112492474402897972),(77,9335183037310023884969),(78,1139542661952872654),(79,616566985794377865345715175477),(85,1013427578131193977),(87,1387164214124494853),(88,76473007582222696930598964),(90,117107988783156),(91,117107988668468),(92,1117016417008885800),(94,75264524565530629608120373),(95,1071984270166769830),(98,1950086129596571684),(101,8458066891714446257373109501206565),(102,8080642276071874658451),(103,1139534415481471191),(104,7647340004721207609602285500506120),(105,138003609223383),(106,1135039063399170237),(107,1032512118911036379212284657724),(109,113944985123830542419533861),(110,1441203012411834389),(111,66523205107729),(114,5132066196407287921242204890734753),(117,963886879765299321),(118,12986985262783440371733),(119,9335174030110769250472),(120,477413449425846276),(121,1720555385951739912),(122,462804790350056342200316459122524237955092),(125,454892702778163205),(131,887262458610720828),(132,6247244621162532862840330510303236),(133,216060880781411),(134,4888635188179965094545521133240479),(135,66524614664230),(136,8892344072205847748753),(140,127558718431395),(142,2535563674878316944388580285259817),(144,767615915556138682766101651494),(149,4650225379853769658267461242417768562973712424),(150,841883855432555732500457570324),(151,15385061989617507090452),(152,95119098552372),(154,92919806599220),(155,125905424130100),(157,125905692565556),(158,125905155432500),(159,774711505958502453),(160,1121531562716110900),(161,1026915284316102788),(168,30528513198035832360173588),(171,8032096675654161870399275054612524),(172,8302007728900069138591),(173,15385147558008749203476),(176,25636356155),(177,495449291633590334),(178,210013029670971),(179,1720443785253085252),(180,74961702855361106359713912),(181,5132046388157991753927013124292660),(184,1333121018596024361),(185,30528513198035832360042501),(186,1697913689065660457),(187,76473450452709699157786676),(188,1711436585126035516),(189,2150190453584401461496005454520324),(193,195728371441749),(203,616558824216389410202277290025),(204,14094924821460748214319),(205,9224362949183750496415),(206,69219120722233432773116110),(208,12819210398),(209,1139534415213011140),(212,1139534415213011077),(213,9298280533166317543587),(214,563003285440045109),(215,102266259734690),(216,1387137825644027909),(221,626473226044163086669726621881),(225,1085495068981567653),(226,8892375593003582464162),(227,9335065929974743072916),(229,8191210148874247463057),(230,6896281737547621379734303440125972),(232,14905532228038306570300),(233,4575283477618826264620),(234,126455515504777),(237,841856052795360005665344487476),(240,1612345298024652847),(241,15681453008141989330991),(243,21475369008),(245,544993835538358338),(246,596759038729724023150615363636),(248,102770058298488782059905044),(249,13909408041459511631908),(253,116556286443604),(258,9335178504564881793109),(260,1387177408666705956),(266,547232368628052524075070922804),(272,869296994543485073),(274,1085469776657268881),(280,207264250576934),(281,972894631594926228),(284,76473450290564717329252511),(286,12550823988),(287,12013690932),(288,3481929),(289,138555311210682),(290,75264524664629612619563061),(291,30528992889942942473682949),(293,27807507699143586621849612),(294,11363757328498919055401),(297,76473745614134475298111701),(298,1477290085963177992),(299,229254349103186),(300,101716839276596),(301,5132058767558347808823805551616052),(302,103916265316404),(303,103916265185332),(304,101715899752500),(305,846777896962129972),(306,846777896961998900),(307,828760198978109492),(308,846774597487591476),(309,846777896022474804),(310,58280894963753),(314,106115288604724),(315,114856513184088545465180252),(316,549499634591473705),(318,105565532782645),(319,136352328261685),(320,136351858360373),(323,520014602124711457745125868788716696936514),(324,886467830881747137868582928404),(326,93393430738880779230978086),(327,945823972857035625858417049662),(328,18925707291),(329,229252201406490),(330,1139543211977056444),(331,136902151184436),(333,68725986828348),(334,1697912591500353589),(336,1108004270019068111),(337,9335065929974206136480),(345,136904298946775),(355,106115557187636),(357,139100906020916),(358,106115557072948),(361,139100905906228),(362,105565801275445),(363,138551351550127),(365,14906410421716555104297),(367,175926222905385),(374,8191219155523746390158),(375,9335137999663073304749),(377,9335137996365948010660),(385,9298275971834409558066),(386,12101519022650376617992),(393,66524815990804),(397,80273342496835),(398,477431044229414981),(400,3911092595229719101444),(401,66526762221606),(402,887298196832829572),(403,896305396087570564),(404,950348591616016516),(405,124804368744580),(408,25636487227),(414,99143871148965503038455812),(416,1031444175731146949),(418,116561924366468),(419,125358017388676),(420,125358554259588),(426,1139531658782220329),(429,126457663250566),(430,549499634591449126),(431,463926291117547561),(433,1603336997245001773),(434,1139548160517439581),(436,102763306844201000429395988),(438,8389599297),(440,2398355979150169522184),(443,55615199933282455848132660),(444,15053020595190753755202),(446,923326993851793540),(447,841883855432555732500256227381),(448,8120868905),(449,932334193106534532),(451,1387212592636117012),(452,986377388634980484),(453,193520556744781),(454,119860593524899),(460,1711436586065436741),(465,126034501605920164077404172),(472,117660630097981),(480,14094789720068594458692),(488,841892323337306908084872421429),(491,8892344074404938571983),(499,262472305868950137102397882384),(509,9335137992517187469517),(511,1589824000480477237),(513,76473450461726245939486926),(520,563003286044237884),(523,9335137994714264248482),(527,574473397238435683150463270964),(534,68725651284021),(535,1441321209911746605),(537,122060287959238),(540,169333179719730),(547,11363464594522804396052),(548,175930249584699),(552,1026876246887768105),(553,1819512527936544812),(554,1585320401255923739),(555,1022575348303216583452528197682),(558,117660697559093),(560,9150589484786903531640),(561,869298643609600052),(563,8892199939422767284276),(565,1139514621251829812),(566,8449437545956878884916),(567,1387177409069359124),(568,1022420481855488052),(570,123314344747336099095494722),(595,1108009218089877719),(602,8302021240249243664543),(610,193522435891291),(611,7121271963854436442164),(614,35738154844198),(619,8855306451274407772176),(621,9187347846801478811700),(627,1013431976446238880),(635,15436906723),(637,1139548159443738676),(644,1121531562716307508),(645,1139547610023633080),(646,9335174016364457558068),(647,66526963597329),(660,25636462686),(661,8560320698775009263749),(662,8389402689),(665,1878056575655616589),(670,7859141735599582519348),(672,9187591057124946509876),(674,7859209280796557885492),(679,1008859098793811989),(682,7139715222561938399235406480031788),(687,1612356293946564646),(688,1585335794821341201),(690,3911146645022183014404),(694,1013427576855535669),(695,4095636594410358423596),(697,1639378441399271468),(707,9335137995816192155860),(709,1135039063399170220),(710,1135037413527748780),(715,1648378493358686254),(716,131947100020757),(721,131407076245678),(722,1139543211641413805),(730,13909408032113662918716),(740,138555177050236),(752,1112492474402766900),(761,9335174030110769184956),(762,9335137994716412027049),(763,1085494519158989007),(767,9187586560124268249257),(772,74659729681894428019818548),(773,1121522215525097524),(774,5132046384833039917103664709517364),(778,136904768676053),(782,1914086473259843620),(784,8523395679932774629508),(785,69219305198682468769243342),(786,4787215711312250152694669764755508),(788,9335137996365679403184),(795,436895897663053884),(796,1026938374059728948),(798,193520556802127),(803,26105888772),(804,186923486978116),(806,26642759684),(807,402912435315991980990409967812237920141353),(808,1751958533056086060),(809,27179630596),(810,27448066052),(811,76471494521307306263740424),(812,18790817812),(813,436899746759081992),(814,563000536660975669),(815,414377899525832712),(816,8191223667919399559310),(819,175934544551998),(820,59153161081313119090358125309091921969),(823,3449113),(825,3514649),(826,3547417),(832,8892199942722308874292),(833,3547421),(835,15089999660526313381934),(839,27181383746),(842,1783483730447679532),(843,3481897),(845,3547433),(846,14352044320389790793794),(847,14499618272979467206722),(848,4612231013362102345748),(849,1819512527466643500),(850,1842030525603495980),(855,1121528812796551337),(857,8120606761),(858,76473450290556470992035892),(861,3547445),(862,3763518639890793775125),(864,3449143),(867,1139534415615672526),(868,14942340130748496445506),(869,1130524467044843668),(875,3547457),(876,1720568579890094159),(878,490938544308133925),(880,1139503625396551732),(882,10000326709),(884,169330495365156),(885,1139543211641364532),(887,9335137989765186732084),(888,9335137992516717682876),(889,3285359),(890,14610298737421724516418),(891,80273342496875),(893,1026900988382969956),(894,954843394345042004),(895,139101174472756),(896,864771401797632064),(897,1134987379439861884),(900,954831848600141889),(902,8389304373),(904,131951194325124),(905,32040076422541273222185026),(907,117657543164036),(910,8560320691626237272116),(912,3514721),(913,1035908187637710950),(915,1008886589873487968),(918,72846304058987637320040653),(919,3481957),(922,72846082535910471099473972),(925,37782843005098585406160962),(926,3800484181234002763814),(934,6490633543660572011995914073243689),(935,1139543211574493397),(936,9335065929424986849333),(939,66524816048176),(940,1860053722890649650),(941,881506399871442001552139001897),(942,1085495065357164625),(945,563017031751532604),(946,1139516821281816738),(950,15385039458423552778281),(951,1117012568181407864),(952,3137917),(953,1333121018595975206),(954,563005485268770893),(958,2535576055185514838879088585310274),(959,8855504620655411175476),(962,127008962273404),(969,544996034964103209),(972,544968543817842708),(979,1878056576125411364),(983,1139534415213011092),(984,86871217586308),(986,125358688600105),(988,71939646596776409890603142),(989,1878069770868924493),(996,762647537650246963435265237012),(1002,1121520016703365172),(1003,9298118361792853803060),(1006,13134545706772720951337),(1007,959370087072161844),(1008,103911969529918),(1009,76473745596118427185618997),(1010,170428463538214),(1012,27179630613),(1015,1121515617112555584),(1017,14905446628855839596585),(1018,463926291251765289),(1020,767554863252559501218871033872),(1022,11363649242107861958661),(1023,66524816064572),(1024,9335137996364538290321),(1026,1121531563320213673),(1028,9335174030108284944436),(1030,1085494519158644788),(1040,210015110160455),(1044,1013430327111753888),(1045,596756921412191515098672783505),(1046,9335083949869669654580),(1047,544993835538202665),(1048,9298280535365340799100),(1049,138552692973661),(1051,130870832136730329657737257),(1052,274849892430330135542183084076),(1053,1720442134777831503),(1054,12544348973407935283220),(1055,959370085729984564),(1058,1032497607963850357529677168692),(1065,153935184994309),(1070,292768063861104678),(1074,14020088513049668362285),(1076,32039854985043497655459884),(1078,68725986730020),(1079,15681344921750932439087),(1080,1697907642758242340),(1081,8560329703775375245478),(1083,53332018856004),(1085,1116972980930379896),(1087,68725181546504),(1093,1711436585125814331),(1101,210014909087809),(1108,732948758531360015135107252228),(1119,8120508436),(1132,3547447),(1133,18790916113),(1134,436900847075794964),(1135,210015110283326),(1136,76473782548131926531915828),(1137,139101979844796),(1139,3416421),(1141,169330495422517),(1142,3383607),(1143,2547993),(1144,3416445),(1145,124833028320445410897633318),(1146,1589839396126687324),(1147,4612235516962065334364),(1148,6287809450645927053861654672744452),(1149,53332018757640),(1150,72846488431829686388990014),(1151,9335115471769868869780),(1152,3383679),(1153,169329153187890),(1154,1333088032240345093),(1155,3800484181232660586504),(1156,8523409190181766955072),(1157,1067469668241670228),(1158,139104798736604),(1159,1134995625105686592),(1160,869299742987010207),(1161,1612349146651205702),(1162,66527567560769),(1163,2629753),(1164,1013432526134837312),(1165,1116981226327769152),(1166,2531613),(1167,9187586561774072807636),(1168,1441187618913329169),(1169,3137889),(1170,210562987049040),(1171,549490835948290108),(1172,3449141),(1173,208924121587804),(1174,3416405),(1175,193522435891277),(1176,9335137996365948010692),(1177,3579091739246523301948),(1178,55531041890345),(1179,13221855373),(1180,210015110414430),(1181,1112490274037334068),(1182,3449173),(1183,27808430166961558508437516),(1184,15384998935372755279892),(1186,3579082728199984545812),(1188,9335174030110769184952),(1189,117660629573685),(1190,4523492387239660730238015038914696),(1191,210015110414398),(1193,210015110283329),(1194,51681409073190),(1195,66524816064560),(1196,1711436584052219964),(1199,30528992813381748808515604),(1200,66524010545172),(1201,66525151658025),(1205,169328347742228),(1206,1139543212245614780),(1207,139104060145843),(1208,262470492037476332793191841836),(1209,136903694934200),(1214,1139543212245352635),(1219,3416373),(1221,2793781),(1224,3514709),(1226,107603732844935555442253892),(1229,544989986912116756),(1231,3383655),(1233,210013231210558),(1234,9335137999664684245200),(1239,1585335794821480533),(1242,68725986730034),(1243,8389402677),(1244,68727597662268),(1245,1391681012522254396),(1246,21475369020),(1247,35738154868756),(1248,208915598680117),(1249,208915598639164),(1250,208915598770236),(1251,1711489367120257146),(1252,170428664791078),(1253,2535563670948496279326200072478766),(1256,4612235516959917588540),(1257,68725986828350),(1258,999917878962151559),(1259,2629929),(1260,1481734860644581396),(1261,9076816018191838306482),(1262,208923115102293),(1263,1387155418836852789),(1264,274854729019115366590001463342),(1267,8228216242957416915008),(1268,1878056575655444533),(1270,3911115110478942584836),(1271,3911007013090755969028),(1275,14832083009),(1276,4612235510914415722556),(1277,463926290983329833),(1279,14906410421716555046953),(1280,216195324518236168),(1283,170428463489062),(1286,208915598770268),(1289,1531277205324841013),(1290,1026926273861558336),(1292,4612235510914550038588),(1293,1121523864994226360),(1294,1139547610023682263),(1295,68725651284028),(1296,138555176222816),(1298,193522435891294),(1299,3514697),(1300,15385147574503101579341),(1303,22884458516),(1305,1531279404817883156),(1306,27917451272),(1308,8412670166289969750057),(1309,186923755470933),(1310,9076838533990616522911),(1311,209463743840341),(1312,4706086072895540145821421006397460),(1314,227055459901478),(1315,999903581619609627),(1317,9298185902040080097321),(1319,125350835552297),(1320,76171219038349435975631020),(1321,1477236208819552264),(1324,292768064666238984),(1325,1026876246887931945),(1328,463924094107770948),(1331,1108007568621101269),(1333,8412724156710349348905),(1336,1711498158918287452),(1337,940944446718709452741915803701),(1339,18791604244),(1340,436895898468384788),(1342,180326417072145),(1345,1878051627853185044),(1347,436899746758688776),(1348,9335097462319832858797),(1350,106398017173118718021640212),(1351,18790916104),(1355,95668787273862),(1356,8265096163674661756969),(1357,68725181546537),(1359,262472608284849956900842233900),(1361,1013428127954141332),(1362,549499634591768623),(1363,136903627808952),(1364,1085498367650930864),(1366,19931496456),(1368,162730942472230),(1370,136904298913976),(1372,72845455265533977341075592),(1378,8523409190731657134287),(1379,1878056575655247892),(1381,8892199942722308792465),(1383,102767107247278954608328724),(1385,7121289990347775271057),(1386,33551491928950896100589612),(1387,68726725189685),(1392,8302007728900270194847),(1393,8892344072205848141984),(1395,68727597703185),(1396,869295894897680544),(1401,68727597604924),(1402,68727597678654),(1403,1108009218291196117),(1405,1139548160853319868),(1407,9076843046387410083975),(1409,3506297),(1410,1531292599561445461),(1412,110025384225213620800815172),(1413,1535796200598241372),(1418,8892371100950437871782),(1419,1873557925038669862),(1421,139104798736572),(1422,1612349146651205670),(1424,544994935318478933),(1425,10773132750418941878293),(1433,18790817797),(1434,1612349146651205673),(1436,119861130412236),(1437,108312969494662),(1438,136904768684247),(1441,72846340682231216505757705),(1442,186925366026322),(1443,13209309965288424874031),(1444,563003286044246078),(1445,53332421550142),(1446,1121517267924459668),(1448,23623114843),(1449,193520556793941),(1450,995342251456626696),(1451,3579091739247865479188),(1454,1612345298024710185),(1455,66527634972710),(1456,219908701585491),(1457,162730942472228),(1458,459410047710543876),(1460,9150589481488032718968),(1462,210027525054511),(1463,1477236208819634217),(1464,1603350193599430733),(1466,1135043453593067613),(1467,3137817),(1468,1585335794821406800),(1469,208915598762076),(1470,1711436584052072507),(1471,208915598639163),(1472,68727597793372),(1473,210014908588079),(1474,68727597736021),(1475,162734633459748),(1477,8120336392),(1478,37480722203628425615786028),(1479,8892375605649576943782),(1482,153934379515921),(1483,32038895664264827462058000),(1484,67077591801916),(1485,1085497268072390852),(1487,999917878961823879),(1489,1531274456948449348),(1491,19663437828),(1492,999917878961578119),(1493,14905446628856040955950),(1494,1711436585126027349),(1496,130307430326404),(1499,103912238424156),(1500,517249969057443635462329367471221132083244),(1501,153937332477957),(1502,193522435891280),(1503,114859759342613973703311405),(1504,841831266974935055394060533764),(1505,13209454080476299665487),(1506,8560320698774942154901),(1507,1603340847884836932),(1509,37480722217145821701881900),(1510,175926222913583),(1511,139103590449315),(1513,544961945942671368),(1514,1265537886321950728),(1516,1720568578346590287),(1519,12544263402266236141588),(1520,131956831281231),(1522,1044941228771451043),(1523,269902968788186869195566759980),(1525,1711436584253612092),(1527,4706086072895540253909463344054357),(1528,3800484180132679155720),(1530,23958028296),(1532,136904768757975),(1533,136904097587413),(1534,180333263233032),(1535,1121517267924459716),(1536,9335043411976606220476),(1537,68916815471344631917691028),(1538,197366498344998),(1539,14942340134597927993410),(1540,14610298741271156064322),(1541,463906498968625160),(1543,1026938374059368485),(1544,1121528813736173783),(1545,13209345994085242626116),(1546,72240992499850645983035528),(1548,32947139744644019507281964),(1549,1008926177124515936),(1550,1531279404817883141),(1555,9335137996365947863216),(1556,1139548160853319900),(1557,9335115473968623616188),(1559,74357424381469331744678022),(1562,67103352950438942177542276),(1563,1085497268072390820),(1564,1121531563320582328),(1566,1108004270019092678),(1570,37480722203628425615786021),(1571,9335174030110769250488),(1573,1139540463198052540),(1575,13909308957866978517030),(1577,68727597809726),(1579,1648378493358686257),(1582,8892344074404938391697),(1585,169328817643540),(1586,1013430327111753876),(1588,1878069770869030957),(1589,53332018757673),(1590,68725181521980),(1592,990910679573217413),(1593,8389304385),(1600,15089914069593136472110),(1604,21476384833),(1605,51177428023221085535592997961872015380),(1606,15436669071),(1608,9076838537839242788999),(1610,8120705084),(1612,544994935452770372),(1613,8892357587952733921380),(1614,1603340847884836949),(1615,18790645777),(1616,153937332576273),(1617,1333122117772058632),(1619,35738154868772),(1620,270245117452124180),(1621,1639370194458083389),(1622,224868919058498),(1623,55531511914504),(1624,4611978777144930369544),(1625,186922681524277),(1627,1531279404348096532),(1628,8120721449),(1629,26642759689),(1631,1603338098971279396),(1633,563016478237376571),(1634,1085469776657326242),(1635,169330495463477),(1639,224855832674325),(1641,8302007728900068868255),(1643,93098061459272188368846852),(1645,532533),(1646,74357830281905344559308966),(1647,8892344074404334141599),(1651,9335137994716478775460),(1652,1121528812863422633),(1659,1008928926910283980),(1660,1121528813467656361),(1662,193520556818511),(1668,9187523506980572004536),(1671,614091105568206140507034329248),(1673,9335137989766461898914),(1674,8389599285),(1676,1950091627557322772),(1681,270245117116448776),(1683,5132046388157991857502107972534434),(1684,544993833457819689),(1685,8892393620598513016977),(1686,9335137996364336988305),(1687,8121040961),(1690,8892344074404938506399),(1692,9335178533160573698257),(1696,8892407117650882560162),(1701,454892702778335252),(1703,5131999333438996736523977849299089),(1704,8892199942722308923552),(1707,9335169515514951745656),(1709,84633367455000697752551444),(1710,1819512527936528430),(1711,1819512527668027438),(1712,125358352932996),(1713,1387141674538803220),(1716,8892344075504718176401),(1717,208922041360492),(1718,84628718488138369597014082),(1719,170427859460137),(1721,76472970819351584565772492),(1722,67798335410197147198151780023988142124),(1725,136349106503689),(1728,1139543212245672124),(1730,35737685008420),(1731,8892393615649570152624),(1732,1603336999258103813),(1737,76473819383094722090934476),(1739,72846488530926476014780590),(1741,72845455396146612939251857),(1742,1819630178432196649),(1743,23623114829),(1747,3911115110478942584853),(1748,175926222889001),(1749,122112871452837652644347924),(1752,4888627759028240178954344615641247),(1754,3911007016940053315605),(1755,32038674262801896899411984),(1757,195720251220053),(1758,68727597809758),(1760,32038969451238373185609732),(1761,68010158000121807321170079),(1762,513164254505402227689227135798521025118249),(1763,74357424381469331744350342),(1764,8892393607403165769904),(1765,115463336795153718053224456),(1766,8302025743298779676831),(1769,194069977014277),(1770,102762605831901251879157780),(1774,567044548113810799563835556045),(1776,999917878962077875),(1781,1139543212379906212),(1782,1126035161202991267),(1783,129757943210147),(1784,68727597793340),(1787,2150170653798176453410861072367660),(1788,8412372896833289756741),(1790,126457864577158),(1791,208915598770273),(1796,208923115102300),(1797,14020088513048997437500),(1799,222656809418773),(1800,954843394345041941),(1801,8302039254093500825732),(1803,1121514519011033236),(1805,9187586557925178097862),(1806,8302025743299115630788),(1807,81923415244853),(1809,1108005919353659551),(1812,113950335296680393685205033),(1814,31133566403653505653219348),(1815,8892344072205713907872),(1817,1121528813736100024),(1818,69219231389185426411004063),(1820,4362567733),(1821,8389140533),(1826,66526158069777),(1827,122060287959111),(1828,180325276221445),(1829,2924897),(1837,1121531563320582360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2666490 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27a43748c1301b5 0x289c35d87610666 0x267c278876b0ed2 0x1aec66340638ebe) (w 0x18c44718d92812f 0x253205dc49d1802 0xbc27684e31a6a 0x2ec42d685ab1672)) (q (w 0x71c47f8937075a 0x1544169825f0e9e 0x110c12980bb04fa 0x127444f80070a16) (w 0xdc01380290f6a 0x36e0008d28805f 0xa401388491132 0x1c2a074c037005e))) (q (q (w 0x3de51983330c3a 0x496429865313fd 0x9c02e805b10f5 0x5163038e0a80b7) (w 0x335a0aec2371205 0x17b43b586bb174e 0x171c12b86ce82fb 0xb8415284cd05f2)) (q (w 0x144c2e9862e82ff 0x5fa0c0c5770a8e 0x18e40c080ef08e6 0x252444a417f9102) (w 0x57c178835f04fa 0x1b1c1f4816a8317 0x15dc0c0854701de 0x225c0c5802f0fd6)))) (q (q (q (w 0x6e60af85e7000e 0x7062f38547005d 0x3502017c5e7005d 0x5ac0e189a512fa) (w 0x1b1c0c581b907d2 0xbc2bb80ef093a 0x21240e087eb05c2 0x1c44b815f0052)) (q (w 0x3284695879c805f 0xad447586b90ce6 0x15dc2fa88810c16 0x21240178027006e) (w 0x28d2017c0290382 0x114444a40379282 0x62e01788930a8e 0x11120dcc27d0c01))) (q (q (w 0x15dc07785190836 0x6e46c2811b181e 0x62c0af802f05e2 0x17e420d817e8373) (w 0x15dc28c85130b9a 0xbc4498a4f01de 0x62c0dc814d02be 0x2e1a077c007112e)) (q (w 0x25220bfc059155a 0x36720c5c5f304ba 0x5fc34b86d30fd2 0x2264077811b170e) (w 0x3be003889710be 0x30c6cf80510119 0x18c2046c6730e42 0x6e62e58541083a))))) (q (q (q (q (w 0x268c6cf8bc31b4d 0x267c4808721011a 0xa944de86cd0daa 0x225417084f10372) (w 0x1140a081370c02 0xbc449885f1132 0x9c00388970a9a 0xbc44a541c181de)) (q (w 0x46c0e08ca70382 0x9c0368ce88383 0x24ec0a0406d81de 0x1b420e8cdb008a) (w 0x70407780270a9a 0x61c0a9871680db 0x1bbc2e88cc50a7a 0x1140a0807f0dd6))) (q (q (w 0x38e403fc54d0fd6 0x1b407780270382 0x704036807f056a 0x247a036c0ef004e) (w 0x153401786310b96 0x1fe03680ef004e 0x1aec48081e31915 0x1c3c382870b11b2)) (q (w 0xce428241c1846e 0x19343858c090e5e 0x14120e1c4af1782 0x307419d870b0e5e) (w 0x18bc08d85670386 0x26405082e116ae 0x1140a085e10b96 0x217c44c84f1056a)))) (q (q (q (w 0x225c07780270a9a 0x224c0368881000e 0xa9403f8473005e 0x1fc2f9889480ff) (w 0x144203fc06d054a 0x224c48f85cd020e 0x153401785771102 0x1fc03680ef004e)) (q (w 0xdec1c284a281df 0xce419d8564820f 0x29c170863716ae 0x220442f8899090a) (w 0x1fc017889300da 0x72036c0ef112a 0x13c31885cb100a 0x32a203fc06d1092))) (q (q (w 0x2f4077c027181e 0x1fc15286ff014a 0x1b4424804f188e 0xb437f84da80ff) (w 0x33a42e88445083a 0x2124027802f100a 0x3ba016c07f00da 0x1bfc31580a5048a)) (q (w 0x1b4424804f054a 0x72027c02d00fe 0x117428684450372 0xbc0368849009e) (w 0xc5a00ec89d005a 0x17b2016c22101fa 0x245c490402f8b6a 0xa943df80ff0f3a)))))) (q (q (q (q (q (w 0x25b2027c49d12da 0x127417080e90fc2 0x2ce2036c0291092 0x183c3df8cdf1a1e) (w 0x11aa03fc01d1852 0x24b42db83d10b3a 0x1dac3b082010d76 0x1b1c1f485ed0eae)) (q (w 0x15dc01488490fd6 0x1fc00e889f054a 0x36c4365407f9102 0x183c45f80a10f7e) (w 0x12742fa8c29004e 0x1fe00e889f00fe 0x3ac3b089410c19 0x1fac07f80a70bda))) (q (q (w 0x22043638473054a 0x1efc00e889f093a 0x13c01340bd80fe 0x227c01488490bea) (w 0x18a459c404f803a 0x3ac04d8549198a 0x184402787bf01fe 0x1fc05e8c290c1e)) (q (w 0x13e00e889f0fd6 0x7444f80ff01d5 0x24401a882c80ff 0x366c03b8225035e) (w 0x1aec49683d101d6 0x1fc2f6876b0ec2 0x25f401488490fd6 0x26c1f485d3093e)))) (q (q (q (w 0x220457d896d0d8e 0x227c2bb804f1896 0x2f32027c7bf003a 0xde40e886871706) (w 0x18142b084c50d92 0x1d7c480876b0dae 0x1fe2f687690e42 0x2ee2048c18f004d)) (q (w 0x176c132409b9452 0x3ae08d8262817b 0x99a077c137004d 0x2b9c00b4137847e) (w 0xccc1f28944831f 0x70e2ff80268373 0x306a0e3cddd0079 0x1a920e4c4bf097a))) (q (q (w 0xbe417e82dd040e 0x75a0e8c2df1902 0xf0c2b741d78446 0x77408441ef9136) (w 0x1b5c35d82f9085e 0xad42f687570ed6 0x122c4fc4109814a 0x85e003889683bb)) (q (w 0xe32110c5491261 0x2fc2111c4b3096e 0x48c11b8e2d0182 0xd22113c6fb149e) (w 0x10ca0d5cc110356 0x91621e833f0446 0x5c1ed805506d5 0xaf43808c5d09c6))))) (q (q (q (q (w 0x159c30d89c508e6 0x88c1a2843d1bde 0x1c443028325065a 0x289c3b088f10232) (w 0x21ec19285ef0ed2 0xbcc38187111822 0x88e59d832b0e22 0xcb44b1834b0489)) (q (w 0xc941118549004e 0x9163888c1110f6 0x327c20a83fd07cd 0x2241b383b9014e) (w 0x1da433a892d144e 0x17bc1c7876b0ec2 0x16412286fd068a 0x21ec1118549004e))) (q (q (w 0xc6c37b87111822 0x1ec2111c4c3065a 0x1f6a0acc43d02b2 0x6ac43d815906da) (w 0xd241a383250c2e 0x21ea0acc7110446 0xb8412f89730ffe 0xa415287db0ea2)) (q (w 0x56440580bb0f5e 0xc941118349087a 0x4641a240bb8e2e 0x5663ee8a4e8233) (w 0x1c4411481090fb5 0x6ae192831b0dee 0xd1c6b0837b1b2d 0x159c0d287110356)))) (q (q (q (w 0x1c8c65f81291932 0xc942f6876111ce 0x1942094c6fb065a 0x2e343a084ad02ca) (w 0xe7c26841658ae6 0x2d1c5e18165072a 0x6f401381290dc2 0x13c464c8cbf02b2)) (q (w 0xcb418d86f70e46 0x1d84473876b0dae 0x1c843af8901133e 0x1c9c37d85ed0ed2) (w 0x4a6192880b0176 0x1bfc2a1876d004d 0x8b44718d2d054a 0x2e0c4f04165865a))) (q (q (w 0xb844ab863f1346 0xe3c00b81650fb6 0xd1c301850f0782 0x4a428d85e51bda) (w 0xcb418d86f70e22 0x289c3af89010ec2 0xd2437d85ed0ed2 0x202c05d87270e2e)) (q (w 0x2d0c1b34129864a 0x5c4b18a27004e 0x17c4287834b0ed2 0xcb419587110a6a) (w 0x1c9c19281151676 0x6fc5cb41658176 0x141c10481710eb6 0x1aec473876d16c6))))))) (q (q (q (q (q (q (w 0x1dac3b081230d36 0x9c2f78a4f0a1e 0x1c442f281650a86 0x1bec38b832d0dee) (w 0x5c605d87270252 0x1aac34f8beb0821 0x2d1c15e8757041a 0x1d84478876b0dae)) (q (w 0x6ae2f4875f133e 0x2e2c1bc80230ca9 0x17a43b48721098a 0x1ec407e80950096) (w 0xc6c37b81ab0e02 0x2f1c2b48cbf037a 0x304c6b0876111ce 0xebc278875f133e))) (q (q (w 0x29f400b822b068e 0x17a43b48a27065a 0x2ec39386fb0e46 0x239c0ac8711004e) (w 0x5c439185e90ec2 0x2ec393832d0252 0x1abc38840238df6 0x4a411380268253)) (q (w 0x1c8c05d8727065a 0x8c4038349000e 0x2f92011c3250e2e 0x464192412984f6) (w 0x185438b41198046 0x46401187110a8e 0x46601187110a8e 0x14ec0b285e50e2d)))) (q (q (q (w 0x46443d80230e22 0x9a4054865482b3 0x121c23b82a506f2 0x181441d8a0d138a) (w 0x23c408b85670142 0x17a43af89010ec2 0x46443d81590e46 0x2cec19280bb0e4e)) (q (w 0x1c9a0b2c6f70636 0xa944dc80bb0916 0xc9408b8b3b04d2 0x29ca0b8c11910f6) (w 0x1d241bc84770c0e 0xf840b880a90caa 0x9c4b18089069a 0x1c8c0b28def0a92))) (q (q (w 0x1bdc38880a102b2 0x1d84478832d0636 0x1c9c2f48769144e 0x13e408c887b0176) (w 0x356a0acc3250046 0x22fc01385490456 0x21ec08a8b3b0e22 0xc9453e80170232)) (q (w 0x2ec393832d0046 0x1da433a8a2702b2 0x46443d85e90ed6 0x24dc60a85a2822b) (w 0x99a0acc22d0b6e 0x5643ed81250506 0x5c1ed88bf0142 0x19d4513850f0112))))) (q (q (q (q (w 0x1843b587690dae 0x339c2bb80270bde 0x1c4408a880b0f0a 0xcb418d832b0dee) (w 0x69408b819f1676 0x2ec3938023064a 0x1c9a011c11910f6 0x1bec3ed81a308a2)) (q (w 0x1c5c0138023179e 0x1bec37b826c8177 0x2ec37e8023179e 0x34ba05dc703004e) (w 0x45e3ed81158dee 0x7040ab84811465 0x26fc5a582a70c9a 0x49c3ed80fb05c2))) (q (q (w 0x29c199823702a2 0x18540a087270dfa 0x178c2a68cf90e46 0x1c4408b8807000e) (w 0x2f3c37d831b0dee 0x1c5c05d87030046 0x3ee2a681288177 0xc6c37b80a50119)) (q (w 0x21ec08bc5ed0ed2 0x1c4437080fb0233 0x2ec014872705e2 0x2c0c43d41258e06) (w 0x387c0618e170ce6 0x9c02c8023014a 0x8c5e78717149e 0x1f9c0148727004e)))) (q (q (q (w 0x49605d8703024a 0x289c199812b13d1 0x1d843af87691202 0x1b8407d887b0bda) (w 0x1c440928a5b004e 0x2f3c37d831b0dee 0xa439382f10046 0x1da205dc7030176)) (q (w 0x3ee05285ed011a 0x1bdc340882f004d 0xa439387110636 0x9a092c7030dfe) (w 0x1ad40588129949e 0x1c4408b81250f62 0xa439380bb0046 0x385c38b40b18e06))) (q (q (w 0xe24058876f0046 0x45e05d837d0706 0x387c14b8aa70e2d 0xe0c058876f022e) (w 0x2c605d837d0712 0x27c08d896110f5 0x1c4411085770a2e 0x109a08bc0230656)) (q (w 0x151c2a681291c3e 0x21ea092c615087e 0x2ec1948125022a 0x1c040d187270e22) (w 0x1c5c38180230162 0x45c03186fa8163 0x17c421b85e50e46 0xe2459c8329064e)))))) (q (q (q (q (q (w 0x2ec1c1837d0e06 0x2c422586fd015a 0xc4a08bc5e70986 0x1c9c0148701015a) (w 0x1c0c05886fd022e 0x26fc0398baa822f 0x3421d86530956 0xc9c18d86f7046e)) (q (w 0x1dbc2f1803d0652 0xdf41c48b39022e 0x1bf405680bb0706 0x88404f400d8162) (w 0x22e045802680e7 0x1bec0068701126a 0x45c3b785e300e6 0x1bf4011832b0e22))) (q (q (w 0x1c0c1c480b11672 0x3605d838306fa 0x1c9a039c0451009 0x1cc0138a4f1c36) (w 0xca419387110bc6 0xe0c1be83891672 0x66a006c00d0176 0x12fc4ea40738c26)) (q (w 0x2ee1e38460813f 0x1cb208bc4b90391 0x155c60c412586f6 0x4ae2c98aa48253) (w 0x27820a0c31f0d79 0x155c5f341518ab2 0x2ce059824682af 0x5aa0acc1df0331)))) (q (q (q (w 0x6dc5f341658c56 0x5c62a6802682d7 0x9a0ccc21b004d 0x87c013419b843a) (w 0x4c60988026833f 0x9a0d2c211004d 0x152c01341ab8452 0x6f62a48026836f)) (q (w 0x9a0e0c53f004d 0x9ec01341c98a86 0x82613a802683bf 0x9a108c22b004d) (w 0x17401342138426 0x4d609a802680bb 0x9a0a9c153004d 0x4cc013415582aa))) (q (q (w 0x4e609c80268267 0x9a022c045004d 0x6140134187830e 0x6360c68026830b) (w 0x2a5a013c189004d 0x57c0a1418982be 0x4fe0af813e8287 0xa0a10dc15f045d)) (q (w 0x57c2a8421d82be 0x1860af8060843f 0x9f2110c15f0501 0x1bdc0f5415f82be) (w 0x21ec05886fd0636 0x245438040b1801a 0xc6c006887b0052 0x1c0c05887270dee))))) (q (q (q (q (w 0x145c08d8b86801b 0x6f42f7876b0d36 0x151c43d8b9b0e46 0x8c38885770a22) (w 0x3600687030656 0x10cc2558287022d 0x23c448087210f62 0x17bc3b0875f0ed2)) (q (w 0xdf4193831b0dee 0x2b45c540b1801a 0x35ac274422380b2 0xfd407f8567044f) (w 0x82c08d80170a2e 0x112c5588b870972 0x13e405880230656 0x23c43b5869b0f62))) (q (q (w 0x1bf400685ef0ec2 0x1c8c0a6854710f6 0x8a638881bd0a76 0x145c2b385ab044d) (w 0x2e1c25c81010236 0xcac11487010896 0x13e40de80b10046 0x23c43b5869b0f62)) (q (w 0x14ec39185ef0ec2 0x151c43d86fd001a 0x387c55140b18e22 0x108c21e8726844f) (w 0x159c50684730916 0x23c45c3811b0a2e 0x17bc3b587610d36 0x14ec43d87230162)))) (q (q (q (w 0x8c1958547037a 0x2c6194800d0e22 0xcac5c3811b0a29 0x17bc3b5869b0046) (w 0x7e40c442298162 0xcac2f285350a5e 0x1c8a0c4c0b1064e 0x14520c4c1890452)) (q (w 0x9dc006422981de 0x8ae478832b0046 0x1462117c11b10e1 0x1d84478822f1c12) (w 0x8c11484830be2 0x2582117c00d0656 0x8ac23984290142 0x1d8428a811b0652))) (q (q (w 0x1bf401182290be2 0x8ae058832b045e 0x8dc05682c30f31 0x8ac39382270dfa) (w 0x8c19581890452 0x1c020c4c0b1001a 0x18540ef86fd035a 0x178c00682290bf6)) (q (w 0xe243888c111836 0x62443d837d0706 0x89e05880230656 0x1bdc30d88370ef5) (w 0x286a115c00d0c0a 0x8ac37e8e1704c2 0x142438080591962 0x46c113813f0916)))))))) (q (q (q (q (q (q (q (w 0x145460d8567039e 0x21ec2f18c110a22 0x1c44011832b0312 0xe0c1c4837d001a) (w 0x73c09f40b18162 0x63a0c4c5110a2a 0x6f411441cf81fa 0x88e111887a844f)) (q (w 0x1bec11185470311 0xcac0118711126a 0x14642b38ad68313 0x6f401180b10226) (w 0x88e00687110312 0xccc64e836913d1 0x8ae473892d015a 0x7cc27e836900ad))) (q (q (w 0x7ce3b0892d015a 0x18145c080cb1be1 0x239c0f9850109fe 0x342f68761053a) (w 0xdaa065c2230df6 0x1cbc0258c9d0eba 0x1b9c08d870b0122 0xccc11580f71466)) (q (w 0x120c38081ab03be 0x5c4056800d035a 0x6b600387230e22 0x1bec0d68bf90e4d) (w 0x1c440c481710446 0x385a065c0cb10f6 0x32c37e80231c3e 0x56a08cc1190313)))) (q (q (q (w 0x10ac05282c308e6 0x1d8421e80231c3e 0x1bf408c87270bde 0x62443d800d0196) (w 0x11430040cb8e2e 0x56e5a98d6c8233 0x2984422866d0e36 0x1bf424587750666)) (q (w 0x2fe450d86fb0e4e 0xc6c0b88045044e 0x8c388800d0dee 0x1c39180cb0656) (w 0x14520c4c87b0e2e 0x1c4405885470226 0x1c5c43d832b0046 0x344fb8bfe835b))) (q (q (w 0x1c9c3ea87010046 0x1c5c0d68189149e 0x10ca0f9c0cb10f6 0x1cf41a584411c26) (w 0x1c9c0f986fd0666 0x1bec0658717149e 0x1c391814d035a 0x38420c4c18910f6)) (q (w 0x146c6468433087a 0x12e4380810101f2 0x2bdc70841ad85b2 0x2e2c0d687230bca) (w 0xb843d884b90312 0x2eb40df8144835b 0x383c51486a3051e 0x164c723843d0dfa))))) (q (q (q (q (w 0x130c37b831b0a4a 0x1d8447887b10972 0x8ec2e385c5133e 0x236413985c10c7e) (w 0x17bc3af89010ed6 0x35d20a2c189001a 0x1d5452985970322 0x1bf46678a290282)) (q (w 0x51439185e515ee 0x171c31f82310786 0x240451382730b82 0x1d7c3b488d911e2) (w 0x17bc5c5876b0ec2 0x1bdc18d87b10972 0x5060d68189001a 0x14ec37e8a530df5))) (q (q (w 0x14e42988af70696 0x51619587110bca 0x89c1b38df908ad 0x1c8c0a6851f0a3a) (w 0x190425c83c3028a 0x9bc4808a270f62 0x314c3af87690b1e 0x8c38886050bda)) (q (w 0x130c00680cb0656 0x5040a381ad0312 0x5162f881888283 0x21940c8cb831b6d) (w 0x1c0430281e70892 0x1bec02a800d0dee 0x32c0a08059044e 0x1b5c38880230656)))) (q (q (q (w 0x24043b088f10ed6 0x1aa0a2c1450ebe 0x13a418c80950766 0x32c0a282090206) (w 0x5c10883f50096 0x1c440a0805900aa 0x73c18c40179c26 0x62400b8727001a)) (q (w 0x1c440d580cb0412 0x5c393848b176e 0x145a035c189001a 0x8b407e809500f6) (w 0x2c40c780610226 0x1c44006806b149e 0x5c393832b0046 0x13441ed81890196))) (q (q (w 0x122c2f687690e42 0x62400b8727001a 0x1c0408a8188801b 0x3638b87b1001a) (w 0x19c0cd805d0129 0x1dac00f8d188047 0xad42f681091716 0xd8422a405d814a)) (q (w 0xe00186790192 0x64c26483df00c9 0xe7419080031812 0x1ae44c886491426) (w 0x191c32688eb0cc6 0xffc4a0866d0186 0x24744754003815a 0xe056800301ce)))))) (q (q (q (q (q (w 0x6c12585c7127d 0x7c200dc01f0042 0x38c33f893d1252 0x19b4061801b0006) (w 0x1912001c0ad1282 0x335c0f28dd5095e 0x24f44948d6f140e 0x19ec33f88ed1202)) (q (w 0x23e200dc2e7015a 0xab449e86c11476 0x1654322401f857e 0x19241ce837f1812) (w 0x9c0e488c28043 0x281c0d58147029e 0x8438788d91ade 0x12c08d801f0f06))) (q (q (w 0xb9c32680ad0186 0xad442b86531abe 0x24044c88020803f 0x234a030c6b10d72) (w 0xb9c0308251003e 0x2b432686531abe 0x24b43c48020803f 0x1e8a010c6bf11b2)) (q (w 0x1f140ef8ad300aa 0x7c003884f0fee 0x84503814f1ade 0x7ac11b82b5054a) (w 0xab415f869505ce 0x191200fc0ad0186 0x23644808a0703ca 0x116c1bf870f0e0a)))) (q (q (q (w 0x384064837306de 0x19dc056801b003e 0xab415f869505ce 0x19404184c88037) (w 0x134200fc6651812 0x1c6c070801f072e 0x104c387892d0d06 0x30c00d85bf0522)) (q (w 0x6e33b82bf015a 0x16fc0f28c090c89 0x284c50388f90672 0x23b448082510c92) (w 0x19b43358987125a 0x1a5434282e70036 0x2b411b864d0c8e 0x307200dc2bf055a))) (q (q (w 0x7e11b80af1316 0x7c00dc01b0005 0x861048310803f 0x1860cf8213035d) (w 0x622032c4b702d1 0xacc00a80110016 0x11042f384e715c6 0x1ae22083d680cf)) (q (w 0x1ee2bc833f0a31 0x16ea041c4011c39 0xfbc2bc81ab037a 0xcfc041889e812b) (w 0x3732057c4430936 0x2c626187cf121e 0xd7a064c909109d 0x30f2065c7f505c2))))) (q (q (q (q (w 0x4e429540e1985e 0x992073c1c109ea 0x1f02084c425138e 0x57c0b84113822e) (w 0x38208acb3d12e6 0x10461e40e18802 0xa9408d81808273 0x11bc1278251115e)) (q (w 0xabc6b14141846e 0x1fcc22987e4828b 0x5c42fd414f840e 0xb8c2c9894e82d3) (w 0x24e40f08df68303 0x13c456a863f1226 0xf146e441898c0a 0x64e6c3843a831f))) (q (q (w 0x327465f8c131889 0x4c4048419b89e2 0x67e0a9803f035e 0x15dc693858712d9) (w 0x6120d6c4170a76 0x23840a9841d0272 0x175c11e800d0c62 0x2641358263016e)) (q (w 0x6ac37f8209107e 0x64e0c78192839f 0x7860e4815519b9 0x5a0f2c6ff0c5d) (w 0x125c0058011002a 0x86c2db4017893e 0x211a0f8c5a305de 0xcb402b41f38052)))) (q (q (q (w 0x2b44b687c9054a 0x304c1b18bca8437 0x27a464e841907fa 0x213450a8acf09e2) (w 0x239c4cf8a270436 0x1d7c3b486bb125a 0x2b42f7876b0ec2 0xbca10dc8430c2e)) (q (w 0xec09f42239b02 0x6f40778518827f 0x8be1d584e88457 0x17a118ca4b1121) (w 0x67c0c3424582a6 0x44005800c848f 0x16042db400b802a 0x38bc005401187de))) (q (q (w 0x12d4571800a802b 0x92621e810119a6 0x52125c34d16b9 0x5621e8ae31052) (w 0x166c0f084f514a1 0x724233831908c6 0x632129c2090356 0x5543dc80bf0082)) (q (w 0x118c0e285cd0b36 0x72418b831904a6 0x3a2020c2090356 0x176c0ed40bf809e) (w 0x3a628c8513065a 0x256441e41c58ace 0x76e241892d11e2 0xbc3b0832d01ad))))))) (q (q (q (q (q (q (w 0xa940e2402f8bda 0x84c0aa818c81af 0x1dfc135418d8392 0x144c28a8bc5075a) (w 0x82427a81c101de 0x94400c8418838b 0x1d84496876b0d76 0x84e2388bc48033)) (q (w 0x22a2128c23d13b5 0x241432380c10d0a 0x94e1cd81288183 0x186a126c2370499) (w 0x1d5a0dfc763037e 0x2a12bc2070576 0x3c006425d8932 0x2162004c0130012))) (q (q (w 0x1b740b6400f82ba 0xf741b080308027 0x36ec0be4031899e 0x24b465988e70072) (w 0x1da4390838b0ec2 0x2b45c580510be2 0xe429480308073 0x24b448087210716)) (q (w 0x1d843af876900a2 0xc605285f11716 0xc4444885b01f5 0xe61f6800a8063) (w 0x3ee2ae85591135 0x4cc0eb80350a31 0x7441bc40358af6 0x5ca099c4ad07c2)))) (q (q (q (w 0x16440b1415d8676 0x18ca0b1c4af07ba 0x2f645e141738bae 0x5f6392873f0f12) (w 0x7464de808d0da9 0x3820ebc1711679 0x38621f8b4d0dca 0x17ea130c1c10a25)) (q (w 0xe3c005426d836e 0x17dc092876e84eb 0x9de25f8e34824b 0x3862f1800701c1) (w 0x4fc288427b88e6 0x4fe61485d305e6 0x4fa13ec5471679 0x29ac09fc5470aee))) (q (q (w 0x151c2e98a888503 0x24d42bf88a30c5a 0x89400842838502 0x7c430881af0b46) (w 0xfbc14a862d05aa 0x1c035800b0afa 0x2882008c009143a 0xf5c005406b8922)) (q (w 0x352a0f8c3fb019e 0x89644280a5046e 0x169411284850501 0x2cf42a380e11472) (w 0x89666d847303ae 0x11cc07088331105 0x120c42c4281844a 0x77c30042859096))))) (q (q (q (q (w 0x120c535428782e2 0xa1472d82870462 0x336c1128281081a 0x121442342258bc6) (w 0xd7c44242319096 0xd54442428183f6 0x169421f813f090a 0xa0c441429188e6)) (q (w 0x11cc118808b0522 0x89421f85e319b6 0xa0e14288468463 0x8c4419806b1105) (w 0xa32035c225087e 0x12144464225829a 0x22ac035827b0463 0x120c446406b80d6))) (q (q (w 0xb04223427b91aa 0x1f7402c8bf4850b 0xa4603588d2851b 0x19b436489871b55) (w 0x35ec3b78a8f076e 0x18d4565860f0afa 0x29443c88cb0c62 0x16944888d1303b2)) (q (w 0xfcc5b442998012 0x3f403a8ab901f2 0x236c06187ab0096 0xa9412786b90ce6) (w 0x169405289110532 0x8dc3e680091a26 0x11e4244885708e6 0x1ac14888ad19b6)))) (q (q (q (w 0x1ae03588ad16ea 0xa461ee89251075 0x188a14cc5e51921 0x1f3214fc4b3096e) (w 0xcd472442a78972 0x10943728c34855f 0xf5c004840118e2 0x11cc248888f087a)) (q (w 0x215c035802911ae 0x1ac15388d319b6 0xb060ef8ab4854f 0x34e2167c06b054e) (w 0x6dc48c84e301a6 0x211c2488a210bf2 0x11042f184c301c2 0xa9c66d82cf08e6))) (q (q (w 0x34c0dd42cf80d6 0x145c08d8d2281a7 0x18b41d282a50ba6 0x1642c184ed0546) (w 0x178c2fc821f01ca 0x2ad406984b70016 0x29450e80070882 0x384248888c81a7)) (q (w 0x11cc16780d30b92 0x211a069c06b054e 0x39623980e10922 0x34e66d80d310a9) (w 0x221416181231a45 0x29414380591822 0x110407080290b92 0x11cc153806b01a6)))))) (q (q (q (q (q (w 0xa9c01485c90922 0x440eb41bb80d6 0x3942e440118882 0xa9c06981bb0022) (w 0x4666d847300d6 0x38a035cdd30035 0x1eac6af80fd148e 0x1a0c0f188db0d1e)) (q (w 0x232c392871f0cea 0x34e11b80a510f2 0x1eac56580fd1a9d 0x1f3406984d107ca) (w 0x232c04687870d8a 0x34e00480a510f2 0x355c2be83870c69 0x2c6a071c4bf16d2))) (q (q (w 0x355c0c7843b0eca 0xbac4888d130afe 0x23435c80e301a6 0x6ac43c88cb0022) (w 0x100405287cd046e 0x172c21d40d38012 0x355c3178b69031e 0x1d94689857f0942)) (q (w 0x2420082eb1222 0xf6c0de8c2681c7 0x1ac00f84d11172 0x1ae00888cb10f2) (w 0x39619a805111f5 0x34c035c06b111d 0x230c11b83030356 0xfda069c8d3115a)))) (q (q (q (w 0x2aa42dc81ff00ea 0x7240aa859b171e 0x2da41a8843a80eb 0x1d468984a11aae) (w 0x6ac2f2840101c6 0x6ac456806b0012 0x1ae3e688d301a6 0x235c16180331381)) (q (w 0xce45680a500d6 0x2a1a035c9bb18c5 0x1d63d58d7b07ca 0xad443c88cb03a1) (w 0x2a7a069c0a510ae 0x10bc17c84cb1b3e 0x19d44c386d50e4a 0x38e15a866d0ce6))) (q (q (w 0xce456803301a5 0x302439083e109a1 0xbe4499864d0daa 0x88411c40d385c2) (w 0x38c3e6885701fa 0x30c336806911ae 0x232c008807500b2 0x22b4469803310f2)) (q (w 0x193a019c009014a 0xa140a2861b125e 0x261c47886970e4a 0x12bc33686710cea) (w 0x16446e80c3095a 0xf7409940698c0a 0x19d436a872509a2 0x1d646e80c30ce6))))) (q (q (q (q (w 0x186c1fe832f02ad 0x24b447884130832 0xe44257815681c7 0x186c4d784d116a6) (w 0x24b447887250832 0x4ce302866d0cea 0x294008860500d5 0xcc01488d70586)) (q (w 0xcd44ec82ae8067 0xce019885680d7 0x6ba0ddc2a51281 0x2448841af8012) (w 0x886004846283c7 0x1d9211cc00915a5 0x2423542858012 0xa9e00488e08547))) (q (q (w 0x1512157c0090c41 0x2468942c38012 0xb4e0048416859f 0x131a086c0090219) (w 0x2439a42d58012 0x856004821485bb 0xb20b2c00902c9 0x24020402d8012)) (q (w 0x18600480608083 0x6b2123c009048d 0x240e741ad8012 0x26004819e839f) (w 0x7c2019ccdb0065 0x67e21e849d053e 0x67204bc0970e1d 0x10041508e23013a)))) (q (q (q (w 0xf842aa8bc6813b 0x2514530872f0e36 0xccc093870b125a 0x18f20cec0f71466) (w 0x7a171c83b1246 0x445b888d118e 0x1e7c1528238803f 0x19d435d88db049e)) (q (w 0x220c4518a3b0e1e 0x77c11b80a5003e 0x178c136843f0882 0x7c3e0424f83be) (w 0x178c0ef826d049e 0x7e42a843f0882 0x231c127c2b50005 0xbbe455888d10ea))) (q (q (w 0xbf635d89df13dd 0x10fc00882ef003d 0x5ba00fc0330882 0x1a5c0a5c14b02b2) (w 0x19c44b8899f1202 0xafc25784ad0cd6 0x2374061832f055a 0x231c02c8c6b0006)) (q (w 0x56600388c110ea 0x19d439285650991 0x16432f80c3065e 0xf7409742ef80d6) (w 0x16406182ef0cda 0x22342cc8158825f 0x482177c43f02b3 0x48635d88d9029a))))))))) (q (q (q (q (q (q (q (q (w 0x7c22082ef1155 0x17f200fc0330022 0x7c2f182ef83be 0xad40e843018066) (w 0x215405288c710ea 0x10b442a43018602 0x178c04e87ca8607 0x87c2fc409d82b2)) (q (w 0x1c2f1809d02b3 0x231c43a8068813b 0x4ba10fc8d5014a 0x27410f4307815a) (w 0x7c01980110602 0x17e40db87e2813b 0x28ca10fc8ab0bc6 0x1062180c8830a9e))) (q (q (w 0x6dc45b8333012e 0x215444685f9015a 0x4410f85e305de 0x25e04e801f0066) (w 0x288445582c10605 0x25c04e80330022 0x127414f8bfa812f 0x89421c421f9156)) (q (w 0x22944538863046e 0xb0610f8a21000e 0x12dc14f849b0015 0xacc019829f97f6) (w 0x25c019809d0582 0x25c00f85e302b2 0xa22160c033000e 0x4840a6870f0e7e)))) (q (q (q (w 0x1f603e815e8513 0xde05682b5006d 0x1f62f1807d0bf9 0x7c04e80971156) (w 0x6c4078401f8066 0x8942c9824d028a 0x3c605682370512 0x230443a88c7111a)) (q (w 0x274008801f1442 0xb040198007012e 0x22cc1448884803f 0x77c61c40978002) (w 0x17cc1528002813b 0x75c21f88470007 0x178c04e88511086 0x5144da8858828b))) (q (q (w 0x212c2f1809d046e 0x2762f18c11013a 0x178c003808b109d 0x8446968c2a828b) (w 0x327415287950ace 0x90439788eb14fa 0x28cc387870b0d76 0x10fc42380ad142a)) (q (w 0x178c04581d7109a 0x6a0d8c4c302e2 0x13c450d88910166 0x216445d88cf03be) (w 0x6c4000823702e2 0x444db809d028a 0x75a00dc033003e 0x6c2f1808b0fde))))) (q (q (q (q (w 0x24200dc033003e 0x22c204ec18703aa 0x8dc2a38007004a 0x1284150800a804b) (w 0x178c45d80e10e9e 0xcc21f8401003e 0x1a2059c01b0fea 0x26dc05941458002)) (q (w 0x7c0198547004a 0x24d444340258036 0x2f7a059c0071162 0x25c0d8c70f0b22) (w 0x22cc44280ad0242 0x25e05980cb0002 0x151c00d8011004a 0x1dca012c01f0066))) (q (q (w 0x6d4338817b0d2e 0x28040618d4b066e 0x164091828d1a46 0x22f4001417b814a) (w 0x2312001c007110e 0x221c056800300d2 0xe0008007117a 0x7f41d38cf701f1)) (q (w 0xb441428309027e 0xb4c2f985bb0b66 0x1ef44858891021a 0x30e427c8615000e) (w 0x1c3c5ef40698bc6 0xa2409081b0827f 0x6ec39b41218002 0x156c46785230be6)))) (q (q (q (w 0x130c03481210ab2 0x1a630a8003029a 0x2c5a0a2c8890289 0x6542ac855b01c6) (w 0x4090860506ea 0x13e40348145029a 0x25c05286150006 0x6c00880250c2a)) (q (w 0x228a001c033003e 0x13545fd40258fea 0x2292034c01501c2 0x25e0038069004a) (w 0x172445980f11109 0x9406580010052 0x2a6445140258166 0x151c04b80248167))) (q (q (w 0x220c2a78120812f 0x1c60888a5114e 0xc04b8615004a 0x6c00f80330022) (w 0x2144421817a8007 0x6c003884f109a 0x10fc13e80330006 0x211a012c01f0066)) (q (w 0x210c0088025060e 0x96001801b10a2 0x212c60880691471 0x7c0198003004a) (w 0xcd432f40038036 0x9621f81d68037 0xb84069805114b1 0x2a32028c0011112)))))) (q (q (q (q (q (w 0x1ae4336871b1322 0x14602888eb1282 0x2b4054888901a5 0x93a028c00100a2) (w 0x1a60008891119e 0x14415285f3056e 0x226a054c025012f 0x104c5ef85bf0b22)) (q (w 0x1ac435c89011322 0x304445288a70282 0x2a4441854f000e 0x286a054cc11004a) (w 0x2a42a382f102be 0x1d602c80748197 0xda04bc0cb012d 0x25c608888300b2))) (q (q (w 0x14201bc0a90196 0x2b40ce4051856a 0x25e45e88891166 0x1a2028c02500a1) (w 0x49c17e4069885a 0x257c46c899f10de 0x1c3c382870b02ba 0x13c4199854f046e)) (q (w 0x218c45388830602 0x75c22088a3114a 0x1440128037000e 0x7c1788114804b) (w 0x1460018033087e 0xb8403a80ad0501 0x1c0088001012e 0x9401b86170066)))) (q (q (q (w 0xcc00180510022 0x440018069003e 0x110403e406980a2 0x1d601280370166) (w 0x19743cd81110f79 0x1b5c49080b30882 0x288415b89c30ef6 0xdc034805100ea)) (q (w 0x44019801f004a 0x48c43640038006 0x71c057876e8023 0x9627a8260803f) (w 0x24e2019c003113d 0x78c6a8403782a2 0x162a028c5a5059e 0x1a604885130332))) (q (q (w 0x215203ac0031139 0x74450407d8052 0x225c0cb8848812f 0xcc00380031132) (w 0x26dc44940a98002 0x25c42482870886 0x2be01980750006 0xc0198e3b012d)) (q (w 0x32e25782908167 0xc44080b3015d 0x472054c0a9015f 0x1c44b889910be) (w 0xc0198097015e 0x25c05780110152 0x2252008c0030066 0x1d40af8e3313f6))))) (q (q (q (q (w 0xc0198007112e 0xbc404b82b70886 0x4444980af0152 0x4600180331102) (w 0xcc001870d012d 0x174c17940038022 0xfcc00540119852 0x1d6000808c8067)) (q (w 0x2a600185ed0ed2 0x22ac46380af814a 0xb440f1802c8167 0x20ba016c2390592) (w 0xa069c8c71972 0x17400140e18d66 0x226c014885080bb 0x3c62ae8559119e))) (q (q (w 0xa088c0291091 0x7cc44841159a2a 0x44608888a0823b 0x2354014805d10a9) (w 0x45443a88c70166 0x48645f80028167 0x236a091c0af1149 0x2bc3cf41278cea)) (q (w 0x126401c88008283 0x3f4565805103c6 0xe405487c08073 0xa940d581c91a5a) (w 0x51405788ae828b 0x1aec63181270282 0x3461f280d08283 0xa1417f81551055)))) (q (q (q (w 0x6ac6968039005a 0x2940a040398392 0x48c00185f10ed6 0x34bc3ca41418166) (w 0x84453b8090828b 0x25ac08d8127028a 0x17c43b586bb0cea 0x2940a2c1c90006)) (q (w 0x179c091814104fe 0x2292091c0030166 0x220a0a0c0030062 0x1e7a0aac0030062) (w 0x16920aec0030062 0x228c0f1830108e6 0x22bc3e08deb1596 0x2b40a080b30152))) (q (q (w 0x512054c2a502aa 0x46c0ae80a904fe 0x2b447586e9024e 0x179c091814102aa) (w 0x24b43b586bb0166 0x2a600185f10ec2 0x12405c82490f9d 0x3a091c0030bce)) (q (w 0x1dac35d80b30de2 0x2282007c0030be2 0x322400740bf817e 0x1dac36b81230192) (w 0x2a405f80030be2 0x331c427400f8166 0x49e46288870092 0x9c439804b04a9))))))) (q (q (q (q (q (q (w 0x43c01a81471176 0x46c18a82d903c6 0x23ac37484b9054a 0x12408e87cf121e) (w 0x1dac35d82f10356 0xc2f88769144e 0x2652013c1c90986 0x28544268419053a)) (q (w 0x1d84473892d023a 0x1e2a01ac0030be2 0x2c030821100e6 0x51c5c78187002e) (w 0x37ac01a89c9193e 0x72411b8675052a 0x318c15288d9004e 0x1dac35d896b0236))) (q (q (w 0x61a030c0030be2 0x27243d681470422 0x18444888591942 0x1aec33a896b0236) (w 0x236401381c9046e 0x29400185f10ed6 0x3c093802704fe 0x1aec05985e7017e)) (q (w 0x2a400185f10ed6 0x15c1528034801f 0xc08e8a15015a 0xc401c8084804f) (w 0x3ec45388510f8e 0x3c45e88cf01e2 0x1dac3af86751202 0x38400180b30be2)))) (q (q (q (w 0x51c1a58b14801f 0x46c196816d12c6 0x1642bb8deb1736 0xc62f7876b0d36) (w 0x2122007c115001d 0x34201ac0030ada 0xe63b4872100aa 0x1ff445181bd0219)) (q (w 0xb456586950c9a 0x1e7c15282bf055a 0xc05288db0f32 0x22bc4258001046e) (w 0x19d428d80b3015e 0x267c11b886f0d76 0x1d9c3b588d90ebe 0xb6001800f0bd2))) (q (q (w 0xb601680af0f81 0x148a02bc1bd0445 0x15642ad863f04e2 0x24044cf802d0aba) (w 0xc00785e90ebe 0xc540868318805b 0x23ac45d82a5037a 0x1f3c487889100c6)) (q (w 0x1aec28d80490246 0x130c00185e90ed6 0xb400780b30356 0x18624e81f08093) (w 0x11cc00c4063887a 0x2b410d81bd0aee 0x12e4031811d004e 0x216400182370f6e))))) (q (q (q (q (w 0x2cc01680350092 0x454001800f0bd2 0x240407d805c801f 0x3c00185e90ebe) (w 0xe05281210002 0x2d446038cfd0d91 0x17dc201400f9b3e 0x9e250825c8033)) (q (w 0x220a016c1111125 0xa840134035823a 0x17607888a68093 0x1d62039c04f1139) (w 0x2e4424408596c2 0x15a45e340a59126 0x6ac2dc40a98732 0x2ae0558848815b))) (q (q (w 0x2be246847b051d 0x732059c077002d 0x3ca05fc413091e 0x1da4513875f1202) (w 0x3c6ae874c81a3 0x3c6001825081c3 0x7841138341035e 0x179427a880d0bee)) (q (w 0x21f448a40f38006 0x4dc006410d919e 0x61c048803f0fae 0x3bc0de81ab0e3a) (w 0x216446a80030412 0x2bfc006410f821a 0xeb406a80690fbe 0x70401280e70452)))) (q (q (q (w 0x82407785e509ea 0x21f441740698006 0x243c00a40d5919e 0x228408680d5115e) (w 0x9a206ac8d5021e 0x39e00186330842 0xd2c36d8cbb0679 0x28c21d869d0dea)) (q (w 0x9dc6098b511b3e 0x267c513872100ea 0x17c43af87690f6e 0x3254428884f1096) (w 0x4200840d09f2 0x13bc2e680f3033e 0x39c37f82a5065a 0x6f417985d30bb6))) (q (q (w 0xc07785770456 0x240407d8914821f 0x44600085f10ebe 0x82413580a100e9) (w 0x231c42a81158dfe 0xc2f8876901de 0x1f603e88aa823b 0x44406a810f023a)) (q (w 0x47642f8914821f 0x47442481150059 0x3bc06a85e90ed2 0x43e001810f1132) (w 0x179400c825b1bd5 0x1e7a00cc0030aee 0x107404f40df81be 0x2d405b800d004e)))))) (q (q (q (q (q (w 0x3ec417409f8006 0x17c43af89011972 0x476428882e822b 0x46c5c388bd105d) (w 0x2bec4b785d30c4a 0x45408e86ff12da 0x17c43b5869b1972 0x43c01880030aee)) (q (w 0x34e08780d301aa 0x25bc31a85d30c49 0x36c42586ff15f6 0x1dac34d8b870236) (w 0x229400185770be2 0x34c02e819f0062 0x43c2f8875f1202 0x17406d403181aa))) (q (q (w 0x1f42f8875f1202 0xc4069810f01aa 0x217c44c882e8063 0x224a02ec031021e) (w 0x354018805d00e6 0x17600181ce8063 0x1ce00180450385 0x1f6018883111ad)) (q (w 0x27b2069c5e300e5 0x240439089a31b3e 0x74436686d50146 0x58c07382a505f2) (w 0xbcc46185d30bb6 0x15dc0de80f30456 0x232c42b88d305c2 0x356001800101de)))) (q (q (q (w 0x354069c43f01a5 0x9a404f863081ab 0x36e00185d10b96 0x35601880d500f9) (w 0x3bc069805d11a5 0x1f401880d50006 0x22b40cf88d281ab 0xc406980d501cf)) (q (w 0x36d426640d580fa 0x99408d823502fe 0x534605820304d6 0x3aa087c00300b2) (w 0x28404f817f02e6 0x30204fc003021e 0xa940e889bd13ae 0x53410e87cd013e))) (q (q (w 0x215c43c88cb09f2 0x1f400c88c30aee 0x6600180d50062 0x52c5a88d9f01c1) (w 0x1a5c36a872502fa 0x19cc33a899f1202 0x234a04fc66b0ce2 0xc407380310032)) (q (w 0x1245a6401980fa 0x215404f80c30142 0x16443a88c71182 0x10fc13e84010bc6) (w 0x10fc13e821f000e 0x6606a807d0032 0x16742db80bb0875 0x63c312813b035e))))) (q (q (q (q (w 0x25bc01385cb0ba6 0xb4c4b6897d03ca 0xc37f84010aee 0xc403e801911a6) (w 0x1f62f28a3c8093 0x640248297154d 0x6f400840198006 0x227a024c00301de)) (q (w 0x6404b80190062 0xc165897c8033 0xc022826c8063 0xb844e98018813f) (w 0x24408182448177 0x5438e8187013a 0x3bc07981bd0356 0x144a06ac0030412))) (q (q (w 0x386152856708e2 0x882066c23f0199 0x2e7c04c8185034a 0x26600184351752) (w 0x14aa073c8ed11e5 0x642075c003027a 0x255c5df807f1986 0x1dac36b800105c2)) (q (w 0x1d7c480876111e2 0x366a03fc6050bda 0x2ef402f83db01fa 0x61c04e809102a6) (w 0x43e10481ab0e3a 0x2d444978da70119 0x17b43b487210002 0x3ec42841158032)))) (q (q (q (w 0x17b43af8901022a 0x8fc05a8266822b 0x2740a9800d023b 0x8240d5871d030e) (w 0xc07781bd022a 0x82457384d6822b 0x231c3e5807f10aa 0x1d7c480883b022a)) (q (w 0x146c00c86050bda 0x245442541218006 0x1f02091c8a70002 0x7dc0fa805f0cc2) (w 0x61c04e809102a6 0x48c10481ab0e3a 0x22ac0de807b0226 0xc28d80ef0242))) (q (q (w 0x1fc08788488227 0x20ec0de807b0f7e 0x44c44c8893113a 0x1d7c48080ef0a36) (w 0x18142f687690e42 0x45203fc0030032 0x1d7c48080f30db2 0x18142f687690e42)) (q (w 0x1a442a410f8032 0x43c46388c11a5e 0x1a603f80190c2e 0x1a445280f31155) (w 0x159c6ff406980fe 0x1a44498897004a 0x1d8447880ef00fe 0x9600180190bda)))))))) (q (q (q (q (q (w 0x2a8a034c36d0031 0x2e2c050843317fa 0xbb203fc43d00aa 0x366c6e1800b00ee) (w 0x279c21e83f501fe 0x1dc03f879480ef 0x6f403d87b713ce 0x3bc03480a510aa)) (q (w 0x17b43b48a270986 0x24ea034c003004a 0x10f457b84330586 0x1f2c25c80990006) (w 0x2e420080d5087a 0x9407780690412 0x32442440258006 0xbe449789ca80d3))) (q (q (w 0x1b5439281811346 0x19ac33986751202 0x22b203bc6050196 0x17a03fc0250176) (w 0x240fb8b690cc2 0x2443e681a705d6 0x6ac04e81870e3a 0x9403f88570412)) (q (w 0x3cc07781bd00f6 0x2601288d30006 0x144c2b3873b02f1 0x400c8af70b9a) (w 0x164436788f10986 0xb845cc82f9124e 0x1ec03288cb0c0a 0x215c15e80ef037a)))) (q (q (q (w 0x230c004801901aa 0x9444f88d301e6 0xc08e40098006 0x11240f78952804b) (w 0x55a03dc60505be 0x42c042407f872a 0x237c2cb874b0de6 0x21630280d118a6)) (q (w 0x9c4137814d0292 0x16400088bf0182 0x1d7c480876b0d36 0x1fe204cc0030bde) (w 0x328c0a58b5f0366 0x236402c814d170e 0x24044cf876b0d36 0x26205cc5ef0ebe))) (q (q (w 0x64206809989f2 0x1d7c48080848177 0x3040a4827104de 0x1a6c02c8001117e) (w 0x21600185ef0ed6 0x22205dc0bb0011 0x6fc0ab83950732 0x301a044c605141a)) (q (w 0x2914390814f125e 0x304348869911da 0x53460580770186 0xc17080590002) (w 0x24bc6048a2480ef 0x30432686990e42 0x16400080c31666 0x83a064c003029a))))) (q (q (q (q (w 0x3c0d983e50d5a 0x52c5c3816f09a2 0x267c48086970e4a 0x433586710cea) (w 0x122c064814d00b2 0x6427c852d0193 0x32e00480bb1196 0x3206ac6891151)) (q (w 0x324421d82c3019a 0x14ec09280eb097a 0xc2f284f50802 0x32c46187cd11a6) (w 0x2742065c0bb113e 0xf0c249844f02d6 0x9e450f895506e2 0x53400082bd05c2))) (q (q (w 0x9243e640cd8c0a 0x232c066885711a6 0x2400c84f900b2 0x2ec44f80cb115a) (w 0x2b14253801e8013 0x10f400488c30bca 0x227c20080cb115a 0xfc00640098176)) (q (w 0x6ac04881870e3a 0xc0778025037a 0x1dc2ac8278803f 0x229c06640778c0a) (w 0x13e402c852d114a 0x6400480d3000e 0x2ec159829e8177 0x6dc30040bb8012)))) (q (q (q (w 0x32e0018009008a 0x13e4066c0590199 0x1c44b88990032 0x32e05d80cb0012) (w 0x2964050893b013d 0x1c844978c091976 0xb8449382f90daa 0x11400c88990c0a)) (q (w 0xa9400180ef0012 0x3bc02281b7083e 0x32c22188930002 0x1dc00180bb0012) (w 0x225c06584431126 0x1c00c84f90176 0x7c42440778012 0xc00480d3008a))) (q (w 0x2421f827c803f 0x110c06488928177 0x225c42482970c02 0x151c00f80bb1132) (w 0x24003801909f2 0xfc00300ee 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,67),(1,53),(3,2040039),(4,16644874453),(5,14631420108),(6,9798992004),(7,1824151370245873730),(8,9335137996365947961508),(9,732893449584947455274216898568),(10,1085491219684565152),(11,1139534415615680718),(12,15369674876),(13,414377896304508933),(14,16980582614),(15,16175112405),(16,7121298999746991915048),(17,7674624745369370665000),(18,117110337732755),(19,139103053717710),(20,16980385985),(22,117656066457664),(23,574473395282684457730228002876),(24,139104396026043),(25,1085487370991157393),(26,954831297166606400),(27,7748189984435836240442328640667694),(28,13909953035296928702481),(30,981897982155620454),(32,76171219006802793542877224),(33,113260906021007),(34,136901613223976),(35,125359426887780),(36,1139543212245614632),(39,1139543212245655766),(40,76473450412166856815411359),(43,9335137994713928597544),(45,9150242665829321605160),(46,76473450389659854130413608),(48,76473450434700799750365397),(49,9335137992517187461333),(50,9150598493086072537208),(51,9187564039927511048352),(52,1013427027032457280),(53,414377900331139077),(54,9335137992516650573945),(55,62871263855894124295159943),(57,1121531562515169320),(58,235852358492180),(59,15369674817),(61,115464222252410293174239273),(62,1040449725517127839),(63,32946918338681888840368172),(64,222655534145545),(65,1013430876867567812),(66,4612231010064104325161),(67,1607843348000579669),(68,63144982739655085227981496709940789289),(69,1121531563320287272),(70,1932102520768315412),(72,8560118009300698333224),(74,8892362091551488745512),(75,16711860348),(76,1031393042265440297),(77,38094623734685834461668411125522441311427760603180),(78,70126183868681498664402984),(79,136905708314664),(82,1117010361775030312),(84,114861087508187283341484109),(85,1013427578130604096),(86,8892402627796627103784),(87,945823972857035627508288471102),(88,76170628661464936785870912),(89,76472860120872190418755727),(90,117107988783156),(91,117107988668468),(92,544992184055963664),(94,1022420481855356980),(95,6896281737547621379736502597599252),(96,89464200297563466299129877),(98,1950086129596571684),(100,37782843036626531845144617),(102,4612163456619449425961),(103,1139534415481471191),(104,207266331090952),(105,1121522215726784552),(106,1000345015942821769142492790788),(107,6896593738636850556526258238758964),(109,76473671750588738309488799),(110,1441203012411834389),(111,8264789929895116742676),(112,70126146975186749812613172),(113,69288544883576792459620847644544696340),(114,6510256133),(115,15237474514132776853542),(116,6896603643066257636832965005320244),(118,12986985262783440371733),(119,125905154768936),(120,1108009767845683387),(122,462804790350056342200316459122524237955092),(123,3800484193329771479060),(125,25636462657),(131,123160135106767),(132,63142711327683824854047714339330146356),(134,138546787590209),(136,991297),(139,1004420928095117408),(140,1121523865060016168),(148,4021840609816753848364),(149,67077122334767),(150,841883855432555732500457570324),(151,32040113302515872174514196),(152,95118829191208),(153,5699666613862665307291830804906004),(154,90718635196456),(156,9076770979996406718599),(157,125905692565556),(159,15938464311828793638932),(161,1026915284114505769),(167,122112945239820544485171238),(168,33551455035463848864268334),(169,96218475716648),(172,75264709150085300933558313),(173,871594416375427377095972061250),(176,25636356155),(177,56631359037502),(178,626470506219318860588716105780),(179,1720443785253085252),(180,1121531563320213544),(184,136905372803112),(185,1139540462862303411),(186,1697913689065660457),(187,76473450452709699157786676),(191,56627600588820),(192,1720443784045010991),(193,195728371441749),(195,8560118009300832780328),(196,520010942143569022035702651878717310582828),(197,76473745654667421162971188),(198,8892371076208741384232),(200,945823066162499755558559875088),(201,609139345816870468831619440816),(205,487343506729533698696953833369639345225794),(208,12819210398),(209,1139534415213011140),(210,106114751782952),(212,1139534415213011077),(213,132504104607784),(214,9335137995816192082113),(215,12483674284),(219,136904835899432),(220,3726679202636423659537),(222,132506789388328),(223,14020088513051010760749),(226,72544072604080680148041768),(229,8191210148874247463057),(230,6896281737547621379734303440125972),(232,3911146629078526165012),(233,4575283477618826264620),(237,15385147560759206051860),(238,563017030140821564),(240,9076883578784056729640),(241,106115691282591),(242,1139548160517480500),(243,21475369008),(245,544993835538358338),(246,596759038729724023150615363636),(248,76473450434700800018809047),(253,116556286443604),(258,9335178504564881793109),(260,106115287646248),(264,132503030603816),(265,574473397053855650222317936692),(266,66800826248541567678816308),(267,16711860326),(272,106115557081140),(279,8302034746649542697120),(280,131955623207005),(281,972894631594926228),(286,12550823988),(288,3481929),(289,138555311210682),(291,574460400068223070638363279400),(292,8892344071655957995679),(293,1612345298024783913),(297,4021840605968463151148),(299,563016478237237289),(300,101716839276596),(303,103916265185332),(305,846777896962129972),(306,846777896961998900),(308,846774597487591476),(309,846777896022474804),(314,14631419981),(316,549499634591473705),(317,1135039061720571997),(321,9298167936027263213632),(327,945823972857035625858417049662),(329,229252201406490),(331,136902151184436),(332,1040453574143393927),(333,68725986828348),(336,1108004270019068111),(337,139100905914420),(339,9335178533707510562868),(343,1040453574210543748),(345,136904298946775),(355,106115557187636),(357,139100906020916),(358,106115557072948),(361,1139543212245393585),(362,869295893823758388),(363,138551351550127),(365,14906410421716555104297),(366,8892344059559383654452),(367,175926222905385),(369,549495785898344527),(377,9335137996365948010660),(386,12101519022650376617992),(398,477431044229414981),(401,66526762221606),(408,25636487227),(418,116561924366468),(429,126457663250566),(430,549499634591449126),(434,1139548160517439581),(438,8389599297),(440,2398355979150169522184),(443,55615199933282455848132660),(444,15053020595190753755202),(448,8120868905),(453,193520556744781),(465,126034501605920164077404172),(472,117660630097981),(499,262472305868950137102397882384),(527,574473397238435683150463270964),(537,122060287959238),(548,175930249584699),(566,8449437545956878884916),(568,1022420481855488052),(570,123314344747336099095494722),(619,8855306451274407772176),(635,15436906723),(637,1139548159443738676),(644,1121531562716307508),(662,8389402689),(665,1878056575655616589),(687,1612356293946564646),(690,3911146645022183014404),(695,4095636594410358423596),(697,1639378441399271468),(710,1135037413527748780),(715,1648378493358686254),(721,131407076245678),(722,1139543211641413805),(752,1112492474402766900),(761,9335174030110769184956),(763,1085494519158989007),(772,74659729681894428019818548),(798,193520556802127),(804,186923486978116),(806,26642759684),(808,1751958533056086060),(809,27179630596),(811,76471494521307306263740424),(812,18790817812),(813,436899746759081992),(815,414377899525832712),(819,175934544551998),(820,59153161081313119090358125309091921969),(823,3449113),(825,3514649),(826,3547417),(835,15089999660526313381934),(839,27181383746),(842,1783483730447679532),(843,3481897),(845,3547433),(848,4612231013362102345748),(849,1819512527466643500),(850,1842030525603495980),(868,14942340130748496445506),(875,3547457),(876,1720568579890094159),(888,9335137992516717682876),(890,14610298737421724516418),(895,139101174472756),(900,954831848600141889),(905,32040076422541273222185026),(910,8560320691626237272116),(912,3514721),(919,3481957),(926,3800484181234002763814),(935,1139543211574493397),(952,3137917),(954,563005485268770893),(958,2535576055185514838879088585310274),(969,544996034964103209),(979,1878056576125411364),(983,1139534415213011092),(989,1878069770868924493),(1002,1121520016703365172),(1007,959370087072161844),(1017,14905446628855839596585),(1028,9335174030108284944436),(1030,1085494519158644788),(1040,210015110160455),(1047,544993835538202665),(1051,130870832136730329657737257),(1052,274849892430330135542183084076),(1058,1032497607963850357529677168692),(1070,292768063861104678),(1076,32039854985043497655459884),(1079,15681344921750932439087),(1083,53332018856004),(1087,68725181546504),(1093,1711436585125814331),(1101,210014909087809),(1108,732948758531360015135107252228),(1119,8120508436),(1132,3547447),(1135,210015110283326),(1139,3416421),(1142,3383607),(1143,2547993),(1144,3416445),(1146,1589839396126687324),(1147,4612235516962065334364),(1150,72846488431829686388990014),(1152,3383679),(1155,3800484181232660586504),(1157,1067469668241670228),(1158,139104798736604),(1159,1134995625105686592),(1162,66527567560769),(1165,1116981226327769152),(1171,549490835948290108),(1173,208924121587804),(1174,3416405),(1175,193522435891277),(1180,210015110414430),(1188,9335174030110769184952),(1191,210015110414398),(1193,210015110283329),(1194,51681409073190),(1201,66525151658025),(1207,139104060145843),(1208,262470492037476332793191841836),(1224,3514709),(1229,544989986912116756),(1231,3383655),(1244,68727597662268),(1246,21475369020),(1249,208915598639164),(1250,208915598770236),(1252,170428664791078),(1256,4612235516959917588540),(1262,208923115102293),(1271,3911007013090755969028),(1276,4612235510914415722556),(1286,208915598770268),(1292,4612235510914550038588),(1293,1121523864994226360),(1294,1139547610023682263),(1295,68725651284028),(1296,138555176222816),(1298,193522435891294),(1299,3514697),(1300,15385147574503101579341),(1303,22884458516),(1309,186923755470933),(1311,209463743840341),(1312,4706086072895540145821421006397460),(1319,125350835552297),(1324,292768064666238984),(1331,1108007568621101269),(1336,1711498158918287452),(1340,436895898468384788),(1345,1878051627853185044),(1357,68725181546537),(1363,136903627808952),(1370,136904298913976),(1378,8523409190731657134287),(1379,1878056575655247892),(1381,8892199942722308792465),(1383,102767107247278954608328724),(1386,33551491928950896100589612),(1392,8302007728900270194847),(1396,869295894897680544),(1401,68727597604924),(1402,68727597678654),(1410,1531292599561445461),(1412,110025384225213620800815172),(1413,1535796200598241372),(1422,1612349146651205670),(1424,544994935318478933),(1425,10773132750418941878293),(1433,18790817797),(1434,1612349146651205673),(1442,186925366026322),(1444,563003286044246078),(1445,53332421550142),(1448,23623114843),(1449,193520556793941),(1450,995342251456626696),(1454,1612345298024710185),(1455,66527634972710),(1458,459410047710543876),(1462,210027525054511),(1463,1477236208819634217),(1464,1603350193599430733),(1467,3137817),(1468,1585335794821406800),(1469,208915598762076),(1470,1711436584052072507),(1471,208915598639163),(1472,68727597793372),(1473,210014908588079),(1474,68727597736021),(1475,162734633459748),(1477,8120336392),(1478,37480722203628425615786028),(1482,153934379515921),(1484,67077591801916),(1485,1085497268072390852),(1489,1531274456948449348),(1494,1711436585126027349),(1496,130307430326404),(1501,153937332477957),(1502,193522435891280),(1503,114859759342613973703311405),(1513,544961945942671368),(1514,1265537886321950728),(1519,12544263402266236141588),(1520,131956831281231),(1527,4706086072895540253909463344054357),(1528,3800484180132679155720),(1533,136904097587413),(1537,68916815471344631917691028),(1538,197366498344998),(1539,14942340134597927993410),(1541,463906498968625160),(1544,1121528813736173783),(1550,1531279404817883141),(1557,9335115473968623616188),(1563,1085497268072390820),(1566,1108004270019092678),(1570,37480722203628425615786021),(1575,13909308957866978517030),(1577,68727597809726),(1579,1648378493358686257),(1586,1013430327111753876),(1588,1878069770869030957),(1590,68725181521980),(1592,990910679573217413),(1593,8389304385),(1613,8892357587952733921380),(1614,1603340847884836949),(1621,1639370194458083389),(1622,224868919058498),(1623,55531511914504),(1627,1531279404348096532),(1639,224855832674325),(1646,74357830281905344559308966),(1659,1008928926910283980),(1668,9187523506980572004536),(1687,8121040961),(1710,1819512527936528430),(1716,8892344075504718176401),(1721,76472970819351584565772492),(1725,136349106503689),(1732,1603336999258103813),(1742,1819630178432196649),(1743,23623114829),(1748,175926222889001),(1754,3911007016940053315605),(1758,68727597809758),(1760,32038969451238373185609732),(1762,513164254505402227689227135798521025118249),(1763,74357424381469331744350342),(1765,115463336795153718053224456),(1776,999917878962077875),(1790,126457864577158),(1799,222656809418773),(1812,113950335296680393685205033),(1826,66526158069777),(1827,122060287959111),(1829,2924897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2666490 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x91a05dc0030231 0x107c1638221034a 0x212438e800d0176 0x34c02281b7004a) (w 0x96001800901de 0x6427c88c70191 0x2400388c11156 0x643ea88548033)) (q (w 0x9400f80030012 0x1a6c060400980ee 0x2444e40198e4a 0xd940744009803e) (w 0xbcc2e986670006 0xbc06b8a0c803f 0x3c6ce40258006 0x1c6c1978a82805f))) (q (q (w 0x12146ce802f0d92 0xe8a03bc2e11696 0x1c6c06c832f07c2 0x1dc15486c903a6) (w 0x36746d4802f05be 0xb845a58485137a 0x240407d81ea805f 0x34ba03bc5ed0ebe)) (q (w 0x315a05dc0091112 0xa2c198814d0db2 0x79c17c87f3029e 0x32e3a982e101f6) (w 0x1de00080770175 0x122c4dc80e11701 0x6f410481771122 0x2ee001800901de)))) (q (q (q (w 0x132c26884ad00fd 0x2224417407f8db2 0x2442380bb0012 0x403b84850177) (w 0x35e49581ea81a7 0x21440f540d98002 0x34c06c817701c3 0x17b43b088f101de)) (q (w 0x2400080770176 0x23c406b40d98006 0x1dc05d85ed0ec2 0x2ea06bc0d30002) (w 0x386000807701c2 0x333c2ce827506f1 0x1b641ed812d0b6e 0x2e2075cb5309a2))) (q (q (w 0x3ac44c88bd0072 0x172c2ea86030c1e 0x6b401881e5035e 0x3840bb82d30276) (w 0x36406980d70aee 0x1d84496876b0cea 0x1da4390875f1202 0x403b80bb0bda)) (q (w 0x223201cc0030012 0x7aa03bc0390012 0x401c8077118e 0x23c453880e88073) (w 0x20e203bc003125a 0x226c5b6819107c6 0x1c6c3c081e716f2 0x12bc03b86cf0d7e))))) (q (q (q (q (w 0xaac15d8b491696 0x3bc50f82e1054a 0x2fba05cc0030c0a 0x186a05dc26b08e2) (w 0x1c943bd878900fe 0x181450f82bb106e 0x2ee00180ba80ff 0x23b448086d50195)) (q (w 0x56c603866b0ce6 0x32e265863d0716 0x34e30d8cab0c3d 0x56c3a3866d11e2) (w 0x1814265892f180e 0x2db44f740d78c7a 0x1e1c15c82a903ce 0x2340e886d50d8a))) (q (q (w 0x2444788cb01ca 0x4cc16281da811b 0x230a06cc4850cda 0x6b408d80ef02fe) (w 0x386001800902ee 0x176427a803f1b8d 0x290404881870c12 0x3bc0de81ab0412)) (q (w 0x36432c80030012 0x38446b87cd0c0a 0x130c27c889f0896 0x23442b848511a6) (w 0x4004888f014e 0xd6c21d40398072 0x33dc4408345000a 0x17342ec81070756)))) (q (q (q (w 0x62c17980110a32 0x130c27c890b1122 0xc0048547000e 0xa94109826a800b) (w 0x233c05381d1011b 0x151c07780451292 0x36600180050012 0x1b2465688ef029d)) (q (w 0x197a070c48108ea 0xc7407080cb0032 0x233c0a6816310ba 0xb845a58059118a) (w 0x29c52c40cb8006 0xb8406585f3054a 0x164004800709f2 0x2162002c0d9000a))) (q (q (w 0x178c28480051012 0x40018547012e 0x1dc407d40058072 0x1fe241807f16f6) (w 0x3422065c2a50175 0xc14b85090bc6 0xf94108879481b3 0xa9416b89f9013a)) (q (w 0x3bc02286050176 0x211c30b8283000e 0x130c01c854701b2 0x4ba05dc0030012) (w 0xc0a680d70032 0x214427c80c88033 0x1c296884f0176 0xe42a380d9000a)))))) (q (q (q (q (q (w 0x8c2002c0090986 0xe2c0ad40bb8012 0x1b4436a866f0e42 0x32404682f88193) (w 0x1140db82e102c6 0x236001800901de 0xb840b180c9005d 0x230446384f9011a)) (q (w 0xbe004888d000e 0x19c4329869701a9 0x2ec0538b9500d6 0x13e43e584d707ca) (w 0x27c0a68059052e 0x25c2f1802f10aa 0x1c4608009111a 0x6dc05c402f8006))) (q (q (w 0x244468483118e 0x401c8005005e 0xe401784f900fe 0x24002888d0002) (w 0x6dc304850880d7 0x215414b800901de 0xc01c800500d6 0x230446384f90032)) (q (w 0x40178483000e 0xe40028009111a 0x660018262800b 0xa5a017c00304c9) (w 0xc16640398006 0x1fe001826880d7 0x2d2046c00304d5 0xc12f40b58006)))) (q (q (q (w 0x2de00180b68173 0x8f205dc00304b1 0xc16540d58006 0x36600186fe81af) (w 0xa8a070c0030441 0xc23640e58006 0x3ae00182a681d3 0x13ea079c003149d)) (q (w 0xc1bb41078006 0x43e00188088217 0x1782089c0031151 0xc30441158006) (w 0x47600187d48233 0x7b2090c0030fbd 0xc28441238006 0x49e001880c824b))) (q (q (w 0xb52096c0031089 0xc16e412f8006 0x4de00181768267 0x59209dc0030429) (w 0xc0c5413d8006 0x11600180448283 0x822077c00301dd 0xc05e41458006)) (q (w 0x4d60018134817b 0x82098c0030261 0xc02040218006 0x42600181088083) (w 0x7120a3c0031645 0xc060414b8006 0x1afc4788b7c8007 0x39a060c14f0fe6))))) (q (q (q (q (w 0x8ec04d40e7829a 0x6044108bbf0b8e 0x5340ba82e11392 0x1dac46c86d70c0a) (w 0x1d7c480876111e2 0xe4099409b8bd6 0x3c40ec81ae82ab 0x48c2cd81ae82af)) (q (w 0x25c20adc009024e 0x222c005848d02ae 0x15e41e18a0d175a 0x48c5df89530ace) (w 0x163c36b88f11202 0x314c3b587610ebe 0x400482e10bda 0x17dc302812709ea))) (q (q (w 0x6f400f41578bca 0x24b43b586d701de 0x15dc44185ed0ec2 0x2fa00fc00905c2) (w 0xc8c1df85c70006 0x7c0a681751392 0x229c00084f905c2 0x24b43b5869b11b2)) (q (w 0x1444185ed0ec2 0x2e1c077401f8012 0x7c42581370236 0x142f6876b0d36) (w 0x32c30f401f8012 0x3bc0de81450922 0x4a205fc0091106 0x10642e3839b10de)))) (q (q (q (w 0x2d145c081bf16fe 0x23643b380a70922 0x1d84478892d0ed6 0x18142f6875f133e) (w 0x8ec00180f48197 0x22ba07ac2730b8e 0x22ac27c801f0196 0x7e00480051106)) (q (w 0x3c431983ab0015 0x2e6c0ad80d70c22 0x224c2bb85f70bca 0x32e27a8005115e) (w 0x29c24881bf01c5 0x212c05f805901a2 0x229c00084f902ae 0x220c2f6876111e2))) (q (q (w 0x7c45280cb0c0a 0x224c00280091156 0xcb45aa401f800a 0x16428c8011014e) (w 0x220c2bb809f0282 0x462a385e30012 0x1b5c46c814f05ed 0xde4343828f0f12)) (q (w 0x5342c985910d92 0x2fe246847b05c2 0x22bc0048c731105 0x178c092884b0022) (w 0x22ac00f88ad0a8e 0x460028893000a 0x15c00b83e90279 0x5e0de80ef0092))))))) (q (q (q (q (q (q (w 0x304400b810d11ad 0x2bc012401f8022 0x24b447889010ab2 0x17b43b0875f18a6) (w 0x1400080090e12 0x23c45df402585c2 0x15e639888e8093 0x446088009004a)) (q (w 0x7e00f81bd01de 0x6bc2bc80f10079 0x17dc2f281e1186e 0x3bc46184f5024e) (w 0x1e4c2ac8914815f 0x123c56a40cb8002 0x2f7c103852308fa 0xd340b785c50476))) (q (q (w 0x267c07386971392 0x19ac338892d11da 0x29c32c80590cda 0x534065888f1196) (w 0xb8460880010012 0x15dc018815a8197 0x32c08888c311ae 0x26c03d40319822)) (q (w 0x23c44808559177e 0x1d843af8c530dae 0x13e438485ed0ed6 0x181417080010012) (w 0x1ee008801f0062 0x30441b8e0f027d 0x1641708371040e 0x1b5c02488368137)))) (q (q (q (w 0xb8414787890f02 0x12623d848d0c0a 0x3044004807b00ad 0x7e008801f0062) (w 0xc6e082ab05b5 0x95c5c58bbb1c1e 0x1dac34d86750dae 0x3d2018c0590bda)) (q (w 0x23642ac814d0302 0x23c45df892d0d36 0x18143b586d70ec2 0x1d7c48089530786) (w 0x1ee1708c530bda 0x92060ca290399 0x156401880ef037a 0x13c450888118a6))) (q (q (w 0x400484f905c2 0x2282012c01f0022 0x46404f4031809e 0x6f40778009008a) (w 0x94018800900ae 0x26a027c011003e 0x226413c8591017e 0x53430280050002)) (q (w 0x1c44b80091102 0xc4004804f00ae 0x7e008801f004a 0x2b404e81f9030d) (w 0x1ef2012c1450356 0x2442381450266 0x51409987ce8063 0xa9403b404f90b2))))) (q (q (q (q (w 0xa3a02bc6051372 0x4ca03bcc530ab2 0x124402b409f828a 0xc43b081bd01de) (w 0x7c00b85ed009e 0xac07440178022 0x37f402f84e11bc2 0x9401f8ae907ea)) (q (w 0x61c048809d00ca 0x5140d580950a36 0x6f400b8857015e 0x44608801f01de) (w 0x1f3c01487b6802f 0x10640df8252804b 0xae05384910d42 0x2400f83810069))) (q (q (w 0x4ec6b44031800a 0x5a01fc3f51596 0x171c06040318062 0x2bd413985910006) (w 0x1d84496869b18a6 0x23640a68b5f0c0a 0xaa001c5ed0ed6 0xc015c2e505ce)) (q (w 0x1400084f90132 0x17b43b088f1125a 0xe0188605002e 0xc400b84f90109) (w 0x2774091404f8006 0x32b43aa40578012 0x3d202fc1490b2e 0x2f4c0b68b6d0366)))) (q (q (q (w 0x19d446c8c5300be 0x1d84496876b0d36 0x164068875f1202 0x12445ef405f8bda) (w 0x22f402c80d1014e 0x1962f68761125a 0x23c4629858f00ad 0x24b401585ed0ec2)) (q (w 0x18142f6876111e2 0xc4001804f00ca 0x17a001c4f9002e 0x2e6a015cc530ab2) (w 0x28bc5a24031845e 0x13e0a682730b8e 0xcd432986890225 0x1b0c49686970832))) (q (q (w 0x44a02bc0590d7e 0x6cc32886850036 0x53402c8b8702de 0x170c1258bde8037) (w 0x1a44496899f168a 0xb94173801b0d26 0x29c2488057009e 0x232c00084f9029a)) (q (w 0x7c42b802911ae 0x24001888f002e 0xf200bc0111822 0x3c42d385a90062) (w 0x14c407081af062a 0x14ec09384f519ba 0x304446185e50bee 0xfc02180f88037)))))) (q (q (q (q (q (w 0x246c25c81e30036 0x230c09385f70f9a 0x7c42b8005002e 0xe0088c110006) (w 0x1efa002c0090155 0x212444f80390266 0x4400f8003000a 0x1610b889e8007)) (q (w 0x5e00188c71a5d 0x234c2f1844100e5 0x6e0018011002e 0x19ac219834b01cd) (w 0x234c22080a70186 0x1643e584b9002e 0xc44680110036 0x234a00bc2e10012))) (q (q (w 0x5c4608007122a 0x5e00188c70002 0x266c4108be10a41 0x2304053849117be) (w 0xa446a88c70296 0x24044cf8761125a 0x2444685ed0ebe 0xda00dc11d11a6)) (q (w 0x7e246847b0e26 0x47446983810035 0x2234008801710aa 0xc44e80090006) (w 0xdbc24680888007 0x1da4513876111e2 0x11ec06940098bda 0x2ad2008c74906f2)))) (q (q (q (w 0x288446b4017808a 0x1704602855e8037 0x474447403186ba 0x2f545ca4037908e) (w 0xfb4019403d80a6 0x1340614033811e 0x19343548db5041a 0x6d415486950ca2)) (q (w 0x79c17c8b6d01f6 0x1b5c46c86751202 0xfe170876b0ebe 0x19d45b6868f1ab9) (w 0xb8417c81e711b2 0x1d40a385008087 0x2e0c5b685bd0d8a 0x1a243a38d5d0ae6))) (q (q (w 0x1c94399800f1b3e 0xbe40f381b50086 0x1594265400f85c2 0x1d46cf80a301ba) (w 0x232c00787870e42 0xc170852d1172 0x1d46cf80ec801f 0x3c36a804d8e42)) (q (w 0x3cc00081111196 0x2144026400f8006 0x3c42b85ed0ed2 0x2404021400f8002) (w 0x1dac36b88a70ebe 0x3c456884b0bda 0x2dc006400f8002 0x1eec1474043816a))))) (q (q (q (q (w 0x2e0a027c92d160a 0xde44b88cad16ee 0x6d430287750892 0xb8406482f905f6) (w 0x3640d5802080a7 0x15c09881e280af 0x4d4046405d80ba 0x17b4026876880bf)) (q (w 0x1ce00087c700cb 0x17a03ac8cf00c9 0x132006c00d016e 0x1742f88769118e) (w 0x3c039800100ea 0x222442d806480bf 0x155c026405f80be 0x42f68b810ed2))) (q (q (w 0x22aa02fc05f0916 0x314a02ec7c100ba 0x22942c78b1d04e2 0x54c03c81e103fe) (w 0x35409881af03c6 0xbc04680bd022a 0x6ac3af899f028a 0xc45185ed1156)) (q (w 0x154097879e805f 0xbc0508b8b028a 0xcc40c488a4805f 0x124c2b5858f0b36) (w 0x54c03c81ff08fe 0x38430f89c505d6 0x1d84478802f054a 0x18143af8901133e)))) (q (q (q (w 0x17b443188ab0356 0xbe00188a3114e 0x632006c1210019 0x62406888a50096) (w 0x15ac14782e510d2 0x187c4e2847f0926 0xbc00682a501c2 0x22bc30287c11156)) (q (w 0x23c44cf890100ba 0x229c2f687610ebe 0x17c451888310c6 0xbe001800f028a) (w 0x1694214803b0285 0xb9c2b7403b8006 0xba02ec8df1272 0x1fa02fc00301e6))) (q (q (w 0x175c45f80a10076 0x10ea01dc0d9020e 0x2e1c1a5811b01b6 0x1a6c20084f116ba) (w 0x17ac3af899f0ed6 0x19403e88a480cb 0x100401d8027097e 0x22ac00180d91146)) (q (w 0xac406382928077 0x1a3c32686a30dea 0x13c42c98b711b12 0x19d40a68b35189e) (w 0x267c3b088e70ed6 0x1642f580d10ebe 0x54423f81be80cb 0x36f41c782e700ba)))))))) (q (q (q (q (q (q (q (w 0x12ac08b8af502c2 0x23c403288a50532 0x18143af89010ec2 0x17ac06888a710c6) (w 0x1ce00180591146 0x258c03acb3316c9 0x4a03cc863065a 0x2ccc71489631b82)) (q (w 0x1dac34d867500ea 0x6fc02e84ab00b2 0x10a4239861b16fe 0x19445285e500f2) (w 0x181406880730086 0x1f0402c803b115e 0x220c20088a710c6 0x23c43b58675001e))) (q (q (w 0x17ac3af89010ec2 0xc017805f1146 0x15fc4b780188027 0x51402b81e30262) (w 0x60c0f5402f81b2 0x42f6876111ce 0x27ba01dc0030026 0x30741fe807705ce)) (q (w 0x12445a28b7f058a 0x228c45787bb15e6 0x23c449688a710c6 0x17b43af89010ec2) (w 0x15e00180130076 0x6427f856702e5 0x32dc239811b0b86 0x29c1998a3b158e)))) (q (q (q (w 0x24b4473805701b2 0x51400985ed0ec2 0xc007803b1146 0x15e00180f28077) (w 0x194c27e80c50d45 0xb1460e861b0b8e 0x12445a28b7f0832 0x22bc30280a715e6)) (q (w 0x24b43b588a710c6 0x228c2f5876111e2 0x37a02ec00300ae 0xe9c47e405f81fa) (w 0x3ac2bf86031856 0xbac0f182e900a2 0x1f04565805f05b2 0x36420688ab045a))) (q (q (w 0x174722879f014e 0x4c01d800f00ae 0x226442f804c8027 0x4c2f687691126) (w 0x19d434786a28027 0x23dc39282e70ad6 0x21e451288df02c2 0x122c45c86051196)) (q (w 0x392c497403b8006 0xac4352405196e2 0x1343bc4057858a 0x1441bc80570c3e) (w 0xa6446184f10256 0xec25584ad095e 0x22e430288cb10f2 0x24ba01dc0030916))))) (q (q (q (q (w 0xea026c56911ea 0xee51287191202 0xf943d5805b00dd 0x624461405187b6) (w 0xec25584ad0532 0x122c02688cb10f2 0x240400188b90c0a 0x1c6416282b1133e)) (q (w 0x340288bbd03ba 0x10040a286050242 0x1eac07e81ca801b 0x286417583e50956) (w 0x3415280e103ba 0x122c3e681ab0c0a 0x1922006c8d7115a 0x122c19c85691616))) (q (q (w 0x8c15788c28077 0xc3c4a781e315aa 0x12ac2b582a510d2 0x2d445bf861b0c3e) (w 0x240438d8779144a 0x26441ed83dd01fa 0x21dc3d58705125a 0x112c19981b91476)) (q (w 0x3444780a70076 0x234c0d587cd0916 0x22e430288cb10f2 0xc0a288ad11ae) (w 0x4c44f88ad01e6 0x66a006c003001e 0x1f32011c99f0482 0x3c00688d3005e)))) (q (q (q (w 0x4c45680f30026 0x15c30f400d8006 0x17ea007c3790ef2 0x340b880450bc6) (w 0x1c6c5a8819a8027 0xf844cf82410e5e 0x29e4382870b125a 0x270a017c0a70c92)) (q (w 0xec414d404d947e 0x340098849012e 0x14600188b68027 0x2d2425788c700a5) (w 0x14444684831696 0x446a885505c2 0x4c44e8045154e 0x12440264013801a))) (q (q (w 0x5c450d8883057a 0x3444988a3008a 0x212c51088ab0006 0x2a9a009c00d0026) (w 0x4c006801d008a 0x178c0b488b6809b 0xba028c003008a 0x21d4460888d0666)) (q (w 0x178c0b48617000e 0x740268051008a 0x5a4455800d0026 0x114009801d0bc6) (w 0x9c42924013801a 0x1c644cf8c3d0696 0x2fec2558a251692 0x22ac46a843f0916)))))) (q (q (q (q (q (w 0x22c46088b709e2 0xbe00180070bc6 0xec5a88991001d 0x4b438d812b0c92) (w 0x223413d833305c6 0x22dc4608605005e 0x235443a88ab118e 0x178c0458045000e)) (q (w 0x3e00680130006 0x3dc2eb811b0031 0x22340538485040a 0x1c45588b71182) (w 0x2a9c00180d9008a 0x1142f1808b001e 0x27ba007c013001a 0x196c16282b1066e))) (q (q (w 0x1e741f2805503ba 0x4ac24587bf025e 0x1442f8013008a 0x224c30288990bce) (w 0x3c44a800d012e 0x4e079800f8006 0x15a43be40198006 0x274450f803112aa)) (q (w 0x5341708605057a 0x15f405c8634805f 0xa8408b80271806 0x100421f874f17f6) (w 0x2e32013c0030bc6 0x47c23e848f069a 0x2fc432f873d193a 0x228c0538333010e)))) (q (q (q (w 0x1640a688a710c6 0x9c55340318006 0x22bc3e080311106 0x229c43188a3005e) (w 0x3400388a51156 0xc00780191096 0x11f42478022804f 0x8e32f866b0ce2)) (q (w 0x16432f84910061 0xc05388a30666 0x9c01c8aa71106 0x340038019114a) (w 0x4c449400d801e 0x1802006c003001a 0x3712007c04502e2 0x3672009c1e90002))) (q (q (w 0x29c5c5803f0102 0x1b5c0238063110a 0x22cc43385f10ed6 0x22540068029109a) (w 0x1bc200cc003116e 0xf2013c7af0172 0x3fc05387a10416 0x9c44287c315c2)) (q (w 0x2ad4220814d1936 0x6445c8017143a 0xa44268895116e 0x22e2013c003001a) (w 0x9c45880070032 0x6600188bb0006 0x24543e182491099 0x22dc4598867001a))))) (q (q (q (q (w 0x1ec01f40278006 0x221400c85ed10ce 0xc60018895004e 0xe040a281330f85) (w 0x9c4428031109a 0xc0068895116e 0xc61b68018804f 0xc00682490f85)) (q (w 0x7c0df86a48073 0x2417382e50022 0x10402c80d10056 0xe444287c30202) (w 0x9c4588031109a 0x1d843af88f11202 0x219c00684c30bda 0x181430b88b71166))) (q (q (w 0x2600188950032 0x22c402280cd1099 0x22e40038ab5023a 0x64459800d0012) (w 0x241a004c003112a 0x68401040119c8e 0x12e4030401980d6 0x10f400a8025121e)) (q (w 0x8600684c3006a 0x123c5848cad0e91 0x40538a3b159e 0x3112013c0030666) (w 0x11cc59087a71746 0xc141ed85330162 0xa404f805916de 0x841998025004e)))) (q (q (q (w 0x19d40008111001a 0x1d84473892d0ed6 0x242f58769144e 0x163426f81928043) (w 0x8cc212800b0ba2 0x2e2c0508c650212 0x64081878b00aa 0x6ac200843d002a)) (q (w 0x343db87bd028a 0x185c2f5876111e2 0x62200cc0030c0a 0x34261807705ca) (w 0x1d7c480899f0002 0x239c47886050152 0x17ac3b084f118d2 0x9e000868e804b))) (q (q (w 0xae351847f16fd 0x31a44288027004a 0x211c03484f10256 0x19d40068019013e) (w 0x17ac3b088f10ed6 0x1c4c6de40198c0a 0x124c23f80770026 0x2404000800d0986)) (q (w 0xc600485eb0ebe 0x9c3518dc11b95 0x1a6c33a80011666 0x17ac3af89010ed6) (w 0xc40df8b7f00b2 0x18143b088f10063 0x44400c805901a2 0x6601080090bd6))))))) (q (q (q (q (q (w 0x222442882490f8d 0x66088800d0032 0x8400c8b850011 0x17b442f803e8033) (w 0x2eec32940218032 0x1b5c33a80211b3a 0x1b444085ed0ed6 0x226442f800d1142)) (q (w 0xec417c40218032 0xb842f5876b0dae 0x6442480211092 0x23c406880308043) (w 0x17ac052876100b2 0x84178802d0c0a 0x22642f3800d0986 0x31a401540198032))) (q (q (w 0x23c4278812b004a 0x8630285eb0ec2 0x10c63884951805 0x12e414c82af158a) (w 0xae001843d0802 0xac46080270041 0x17ac3b58675118e 0xa446a87cb0012)) (q (w 0x44442a889d001a 0x59c00f40218032 0xccc08582e7004a 0x84446804f160a) (w 0x231c43a84c3028a 0x1d7c4808761125a 0xa446a80090bd6 0x64006811110aa)))) (q (q (q (w 0xac03288c0803f 0x235446388750012 0x8600688550052 0x1eec00987131271) (w 0x84446804f160a 0x1f2c00f805901a2 0x231c43a889d0986 0x1d7c4808761125a)) (q (w 0xa446a80090bd6 0x64006811110aa 0x35a405980928027 0x35ec1fa821101fe) (w 0x6625c80170096 0xd9c2e183b90cd1 0x1b5417a8cb706d6 0x11f449688e70482))) (q (q (w 0x19b43388673054a 0x6406186570cbe 0x18c44780a70666 0x6c00b87cd0972) (w 0xca00cc0010986 0x243409c80710432 0x2ec41d78043020a 0x127400a8d7301ca)) (q (w 0x1bc40d481a30f5e 0x10f400180cf0802 0x30c0438022803f 0x16419987c5014e) (w 0x1f1c00f80070f7a 0x7e261801b0f9a 0x3fc3cd820b0021 0x7ec220806700b2))))) (q (q (q (q (w 0xf9a008c4b9111e 0x2dbc17a83b90416 0xa9423e848f06ce 0x195c32f82410daa) (w 0x16419986710ce6 0x8646580a70cb2 0x7c42398059195d 0x18c00880210882)) (q (w 0xb8400c801f0972 0x4c00d80290012 0x66000800d0986 0xa400c810f10ad) (w 0x3426180130036 0x6400e889e8033 0x4c00684c30036 0x6e00987cc8033))) (q (q (w 0x249c46184930ef9 0xaf40158a1f1732 0x130c00d8c73111e 0x232c0008605001a) (w 0x7617080190026 0x7e006809f0f99 0x92444783331535 0x7442b801f0036)) (q (w 0x640098009001a 0x9e42c8809a8037 0x1f1c3e28049029a 0x181426187bd0f6e) (w 0x3408e80070002 0x1edc60587c48003 0x168c2db820100b2 0x2ec2ef8243034e)))) (q (q (q (w 0x2c6018083075a 0x299c25b84d909aa 0x185c0008401002a 0x2ad408e85e30032) (w 0x341598441001e 0xc00d800709ee 0x2e199887e8003 0x4602c800d0022)) (q (w 0x2fec008800b006d 0x3c00084b900b2 0x24006801b0882 0x1efc000c0190026) (w 0xec463688808017 0x3c04f84431092 0x130c017400f801a 0x5544244011801a))) (q (q (w 0x64005800f0022 0x1444c885f0012 0x40068013113e 0x4c00b88d28003) (w 0x16000889d001a 0x227422085e302b1 0x340028003000e 0x801311a6)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h12 h14 h16 h27 h28 h36 h44 h52 h56 h58 h59 h63 h64 h122 h128
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u9 := (R u27 (R u12 (R u11 Z515 11) 12) 27)
  have u15 := (R u27 (R u12 (R u11 Z518 11) 12) 27)
  have u3 := (R u27 (R u12 (R u11 Z520 11) 12) 27)
  have u43 := (R u27 (R u12 (R u11 Z522 11) 12) 27)
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2666490 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4009 u56 56),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1182,(R u121 Z2093 121),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z353,(R Z4114 u43 43),Z353,Z353⟩,(R (R Z1444 u76 76) u91 91),Z2340,Z3456⟩,⟨Z813,Z1637,(R (R Z2563 u52 52) u58 58),Z3701⟩,⟨Z1033,(R u101 Z1892 101),Z2795,Z3882⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4029,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1222,Z2161,(R Z3182 u64 64)⟩,⟨⟨Z459,(R Z4131 u43 43),Z459,Z459⟩,(R u85 Z1490 85),Z2372,Z3521⟩,⟨Z897,(R u37 (R u1 Z1677 1) 37),(R (R Z2615 u52 52) u59 59),Z3762⟩,⟨(R u85 Z1062 85),(R u37 Z1915 37),(R Z2856 u127 127),Z3910⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4048,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1280 121),Z2255,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u12 (R u11 Z567 11) 12),(R Z4150 u56 56),(R u12 (R u11 Z567 11) 12),(R u12 (R u11 Z567 11) 12)⟩,Z1518,(R Z2432 u127 127),Z3575⟩,⟨Z931,Z1758,Z2678,Z3810⟩,⟨(R u21 Z1086 21),(R u37 Z1970 37),(R u57 Z2925 57),(R Z3972 u15 15)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4084 u43 43),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1328,(R u101 Z2304 101),Z3341⟩,⟨(R (R u14 Z693 14) u16 16),(R u63 (R u27 Z1560 27) 63),Z2479,Z3645⟩,⟨Z990,(R u36 Z1831 36),(R u101 (R u85 Z2742 85) 101),Z3859⟩,⟨(R u21 Z1140 21),(R u36 Z2022 36),(R u121 Z3027 121),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4013,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1194,(R u121 Z2106 121),(R u57 Z3112 57)⟩,⟨⟨(R Z379 u16 16),Z4118,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u21 Z1452 21),(R u14 Z2344 14),Z3495⟩,⟨Z830,Z1644,Z2574,Z3710⟩,⟨Z1038,(R u101 Z1898 101),Z2802,Z3886⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4035,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1226,(R Z2168 u122 122),Z3193⟩,⟨⟨(R u12 Z473 12),Z4136,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u14 Z1503 14),(R Z2381 u78 78),Z3545⟩,⟨Z903,(R u101 (R u65 Z1703 65) 101),Z2630,Z3775⟩,⟨(R u85 Z1068 85),(R u101 Z1934 101),Z2895,(R Z3914 u56 56)⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z4069 u43 43),(R Z139 u75 75),(R Z139 u75 75)⟩,Z1305,(R (R Z2274 u76 76) u100 100),Z3318⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u15 15),(R Z4155 u56 56),(R (R (R Z644 u5 5) u9 9) u15 15),(R (R (R Z644 u5 5) u9 9) u15 15)⟩,Z1530,(R (R Z2457 u16 16) u44 44),Z3591⟩,⟨(R u27 Z941 27),(R Z1762 u100 100),Z2686,Z3817⟩,⟨(R u85 Z1106 85),(R u101 Z1987 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3976 u15 15)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4088,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R Z1339 u122 122),(R u101 Z2313 101),Z3399⟩,⟨Z752,Z1582,(R Z2485 u128 128),Z3654⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2770,Z3863⟩,⟨(R u21 Z1144 21),Z2045,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3997 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4020,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1213,(R (R Z2138 u44 44) u58 58),(R u121 Z3138 121)⟩,⟨⟨Z403,Z4122,Z403,Z403⟩,(R u21 Z1467 21),(R u14 Z2348 14),Z3508⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1654 u128 128),(R Z2588 u122 122),Z3733⟩,⟨(R u21 Z1044 21),(R u37 Z1906 37),(R u63 Z2823 63),Z3900⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4040 u43 43),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1230,Z2217,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u14 Z478 14),Z4141,(R u14 Z478 14),(R u14 Z478 14)⟩,(R u14 Z1510 14),(R (R Z2404 u15 15) u43 43),Z3563⟩,⟨Z920,(R u36 Z1724 36),Z2642,Z3782⟩,⟨Z1076,(R u101 Z1939 101),(R Z2906 u128 128),(R Z3962 u15 15)⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4073,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2281 37),Z3323⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z4159,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,Z1541,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3616⟩,⟨(R Z959 u3 3),Z1808,(R Z2696 u100 100),Z3823⟩,⟨(R u85 Z1110 85),(R u101 Z1997 101),(R u121 Z2938 121),Z3981⟩⟩,⟨⟨⟨Z332,Z4092,Z332,Z332⟩,(R u27 (R u11 Z1358 11) 27),Z2325,Z3436⟩,⟨(R Z771 u75 75),Z1606,(R u57 Z2490 57),Z3661⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1878 37),(R Z2776 u56 56),Z3873⟩,⟨(R u85 Z1158 85),Z2052,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4001⟩⟩⟩,⟨⟨⟨⟨Z35,Z4025,Z35,Z35⟩,Z1218,(R (R Z2143 u44 44) u58 58),Z3178⟩,⟨⟨(R u65 Z440 65),(R Z4127 u43 43),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1481 85),Z2361,Z3514⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1658 u128 128),(R Z2593 u122 122),Z3758⟩,⟨(R u21 Z1050 21),(R u37 Z1910 37),Z2838,Z3905⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4044,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 Z1242 57),(R Z2221 u75 75),(R u63 Z3227 63)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4145,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,(R u14 Z1514 14),Z2415,Z3569⟩,⟨Z925,Z1729,Z2646,Z3787⟩,⟨(R u21 Z1081 21),(R u37 Z1959 37),(R Z2910 u128 128),(R Z3967 u15 15)⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4077,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,Z1317,(R u37 Z2290 37),Z3331⟩,⟨(R u14 Z688 14),Z1553,Z2470,Z3620⟩,⟨Z981,(R Z1813 u100 100),(R u37 (R u21 Z2716 21) 37),Z3833⟩,⟨Z1129,Z2009,(R u121 Z2942 121),Z3987⟩⟩,⟨⟨⟨Z343,Z4097,Z343,Z343⟩,Z1435,(R u14 Z2333 14),Z3446⟩,⟨(R Z775 u75 75),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2541,Z3668⟩,⟨Z1023,(R u37 (R Z1888 u5 5) 37),Z2791,Z3878⟩,⟨(R u85 Z1168 85),(R Z2060 u100 100),(R (R Z3099 u122 122) u128 128),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R Z4010 u56 56),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,Z1187,(R u121 Z2096 121),Z3105⟩,⟨⟨Z366,Z4115,Z366,Z366⟩,(R (R Z1445 u76 76) u91 91),Z2341,Z3458⟩,⟨Z823,Z1638,(R (R Z2565 u52 52) u58 58),Z3703⟩,⟨Z1035,(R u101 Z1894 101),Z2796,Z3883⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4030 u56 56),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1223,(R Z2164 u122 122),(R Z3183 u58 58)⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4133,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,(R u85 Z1493 85),(R Z2377 u78 78),Z3524⟩,⟨Z898,(R u37 (R u1 Z1678 1) 37),(R (R Z2616 u52 52) u59 59),Z3763⟩,⟨(R u85 Z1064 85),Z1931,(R Z2858 u127 127),Z3911⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4065,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1282 u91 91),Z2261,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4151,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,(R u14 Z1519 14),Z2435,Z3577⟩,⟨Z932,(R Z1759 u100 100),Z2680,Z3811⟩,⟨(R u85 Z1103 85),(R u37 Z1972 37),(R u57 Z2926 57),(R Z3973 u15 15)⟩⟩,⟨⟨⟨Z247,Z4085,Z247,Z247⟩,(R Z1336 u122 122),(R u101 Z2307 101),Z3372⟩,⟨(R (R u14 Z694 14) u16 16),(R u63 Z1562 63),(R Z2482 u128 128),Z3651⟩,⟨Z992,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u101 (R u85 Z2745 85) 101),Z3860⟩,⟨(R u21 Z1141 21),Z2026,(R u121 Z3028 121),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4014,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1199,Z2112,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z381,Z4119,Z381,Z381⟩,(R u21 Z1456 21),(R u14 Z2345 14),Z3496⟩,⟨(R u21 (R u1 Z836 1) 21),Z1646,Z2579,Z3712⟩,⟨Z1039,(R u101 Z1901 101),Z2803,(R Z3897 u15 15)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4036,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1227,(R Z2169 u122 122),Z3204⟩,⟨⟨(R u12 Z474 12),(R Z4137 u56 56),(R u12 Z474 12),(R u12 Z474 12)⟩,Z1504,Z2382,Z3546⟩,⟨Z904,(R u101 (R u65 Z1704 65) 101),Z2636,Z3776⟩,⟨(R u85 Z1069 85),(R u101 Z1936 101),Z2897,Z3915⟩⟩,⟨⟨⟨Z141,Z4070,Z141,Z141⟩,(R Z1309 u28 28),(R (R Z2275 u76 76) u100 100),Z3319⟩,⟨⟨Z656,Z4156,Z656,Z656⟩,Z1533,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3613⟩,⟨Z943,Z1765,Z2688,Z3820⟩,⟨(R u85 Z1107 85),(R u101 Z1988 101),(R u121 Z2935 121),(R (R Z3977 u15 15) u56 56)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4089,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R Z1340 u122 122),(R u101 Z2317 101),Z3432⟩,⟨Z753,Z1587,(R Z2486 u128 128),Z3656⟩,⟨(R Z1012 u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2771,Z3864⟩,⟨Z1154,Z2046,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z3998 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4021,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1215,(R (R Z2140 u44 44) u58 58),(R u121 Z3150 121)⟩,⟨⟨Z404,(R Z4124 u43 43),Z404,Z404⟩,Z1470,(R u14 Z2349 14),Z3509⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1655 u128 128),(R Z2589 u122 122),Z3752⟩,⟨(R u21 Z1046 21),(R u37 Z1907 37),(R u63 Z2824 63),Z3901⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4041,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1231,(R Z2218 u75 75),(R Z3209 u122 122)⟩,⟨⟨Z479,Z4142,Z479,Z479⟩,Z1511,Z2409,Z3564⟩,⟨Z922,(R u36 Z1726 36),Z2643,Z3783⟩,⟨(R u21 Z1077 21),(R u101 Z1940 101),(R Z2907 u128 128),(R Z3963 u15 15)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4074,(R u12 Z158 12),(R u12 Z158 12)⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2284 37),Z3325⟩,⟨⟨(R (R Z666 u69 69) u78 78),(R Z4162 u56 56),(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,Z1544,Z2462,Z3617⟩,⟨Z968,Z1809,(R Z2697 u100 100),Z3824⟩,⟨(R u85 Z1111 85),(R u101 Z1998 101),(R u121 Z2939 121),Z3982⟩⟩,⟨⟨⟨Z333,Z4093,Z333,Z333⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2329,Z3437⟩,⟨(R Z772 u75 75),Z1608,Z2511,Z3663⟩,⟨Z1017,(R u37 Z1879 37),(R Z2777 u56 56),Z3874⟩,⟨(R u85 Z1159 85),Z2053,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4026,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1219,Z2154,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z449 65),(R Z4128 u43 43),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1482 85),Z2366,Z3515⟩,⟨Z883,Z1659,Z2594,Z3759⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),Z2839,Z3907⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4045,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 (R u27 Z1248 27) 57),(R Z2222 u75 75),(R u63 Z3231 63)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4146,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z1515,Z2417,Z3570⟩,⟨Z927,Z1732,Z2674,Z3789⟩,⟨(R u21 Z1082 21),(R u37 Z1960 37),(R Z2911 u128 128),(R Z3968 u15 15)⟩⟩,⟨⟨⟨Z173,Z4081,Z173,Z173⟩,Z1319,(R u37 Z2291 37),Z3333⟩,⟨(R u14 Z689 14),(R u27 Z1554 27),Z2472,Z3632⟩,⟨(R Z983 u91 91),(R Z1814 u100 100),(R u37 (R u21 Z2719 21) 37),Z3835⟩,⟨(R u21 Z1130 21),Z2011,(R u121 Z2943 121),Z3988⟩⟩,⟨⟨⟨Z344,Z4098,Z344,Z344⟩,Z1438,Z2335,Z3451⟩,⟨(R Z776 u75 75),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2551,Z3670⟩,⟨Z1026,(R u101 Z1889 101),Z2792,Z3879⟩,⟨(R u85 Z1170 85),Z2064,(R (R Z3100 u122 122) u128 128),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4011,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1188,(R u121 Z2100 121),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z369,Z4116,Z369,Z369⟩,Z1447,(R u14 Z2342 14),Z3488⟩,⟨(R (R Z824 u76 76) u78 78),Z1640,(R Z2566 u58 58),Z3707⟩,⟨Z1036,(R u101 Z1895 101),Z2797,Z3884⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4031,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1224,(R Z2166 u122 122),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4134,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,Z1500,(R Z2378 u78 78),Z3525⟩,⟨Z899,(R u101 (R u65 Z1692 65) 101),(R (R Z2618 u52 52) u59 59),Z3764⟩,⟨(R u85 Z1065 85),(R u101 Z1932 101),Z2888,Z3912⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4066,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1288,(R (R Z2271 u76 76) u100 100),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z618,Z4152,Z618,Z618⟩,(R u14 Z1520 14),Z2437,Z3578⟩,⟨Z934,(R Z1760 u100 100),Z2682,Z3813⟩,⟨(R u85 Z1104 85),(R u101 Z1985 101),(R u57 Z2927 57),(R Z3974 u15 15)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4086,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1337 u122 122),(R u101 Z2310 101),Z3375⟩,⟨(R (R u14 Z695 14) u16 16),(R u63 (R u27 Z1566 27) 63),Z2483,Z3652⟩,⟨Z1001,(R (R u36 Z1840 36) u44 44),(R u101 (R u85 Z2746 85) 101),Z3861⟩,⟨(R u21 Z1142 21),(R u36 Z2029 36),(R u121 Z3039 121),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4017,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1205 u56 56),Z2117,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z401,(R Z4120 u56 56),Z401,Z401⟩,(R u21 Z1461 21),Z2346,Z3500⟩,⟨(R u21 (R u1 Z842 1) 21),Z1649,Z2580,Z3713⟩,⟨Z1040,(R u101 (R Z1904 u69 69) 101),Z2804,Z3898⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4037,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1228,Z2198,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u12 Z475 12),Z4138,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u14 Z1506 14),(R u63 Z2385 63),Z3550⟩,⟨Z906,Z1712,Z2639,Z3778⟩,⟨(R u85 Z1073 85),(R u101 Z1937 101),Z2898,Z3916⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4071,(R u12 Z152 12),(R u12 Z152 12)⟩,(R (R Z1310 u28 28) u58 58),Z2276,Z3321⟩,⟨⟨Z657,Z4157,Z657,Z657⟩,Z1537,(R (R Z2459 u16 16) u64 64),Z3614⟩,⟨(R u27 Z945 27),(R u36 Z1771 36),Z2691,Z3821⟩,⟨(R u85 Z1108 85),(R u101 Z1995 101),(R u121 Z2936 121),(R Z3978 u15 15)⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u15 15),Z4090,(R (R (R Z326 u3 3) u5 5) u15 15),(R (R (R Z326 u3 3) u5 5) u15 15)⟩,(R u27 (R u11 Z1353 11) 27),(R u101 Z2320 101),Z3433⟩,⟨Z759,(R (R Z1601 u91 91) u127 127),(R Z2487 u128 128),Z3658⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1874 37),(R Z2774 u56 56),Z3866⟩,⟨(R u85 Z1156 85),Z2047,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4023,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1216,(R (R Z2141 u44 44) u58 58),(R Z3155 u127 127)⟩,⟨⟨Z405,(R Z4125 u43 43),Z405,Z405⟩,(R u85 Z1475 85),Z2356,Z3510⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1656 u128 128),(R Z2591 u122 122),Z3753⟩,⟨(R u21 Z1048 21),(R u37 Z1908 37),(R u63 Z2826 63),Z3903⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4042,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1235,(R Z2219 u75 75),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z495,Z4143,Z495,Z495⟩,(R u14 Z1512 14),Z2412,Z3566⟩,⟨Z923,(R u36 Z1727 36),Z2644,Z3784⟩,⟨(R u21 Z1078 21),(R u101 Z1941 101),Z2908,(R Z3964 u15 15)⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R Z4075 u56 56),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,Z1315,(R u37 Z2285 37),Z3327⟩,⟨⟨(R (R Z668 u69 69) u78 78),(R Z4163 u56 56),(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,(R Z1547 u78 78),Z2465,Z3618⟩,⟨Z969,Z1810,Z2700,Z3825⟩,⟨(R u85 Z1112 85),(R u101 Z1999 101),(R u121 Z2940 121),Z3983⟩⟩,⟨⟨⟨Z334,(R Z4095 u56 56),Z334,Z334⟩,Z1431,Z2330,Z3439⟩,⟨(R Z773 u75 75),(R (R Z1627 u16 16) u28 28),(R u121 Z2516 121),Z3665⟩,⟨Z1020,(R u37 Z1880 37),Z2778,Z3875⟩,⟨(R u85 Z1166 85),Z2057,Z3088,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4027,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1220,Z2156,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z450 65),(R (R Z4129 u43 43) u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1484 85),Z2367,Z3517⟩,⟨Z894,(R u37 (R u1 Z1666 1) 37),Z2607,Z3760⟩,⟨(R u85 Z1060 85),(R u37 Z1912 37),Z2842,(R Z3908 u43 43)⟩⟩,⟨⟨⟨Z87,(R Z4046 u56 56),Z87,Z87⟩,(R u121 Z1268 121),Z2250,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4148,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,(R u14 Z1516 14),Z2421,Z3572⟩,⟨Z929,Z1737,Z2675,Z3791⟩,⟨(R u21 Z1083 21),(R u37 Z1961 37),(R u57 Z2923 57),(R Z3970 u15 15)⟩⟩,⟨⟨⟨Z179,Z4082,Z179,Z179⟩,Z1325,(R u37 Z2296 37),Z3337⟩,⟨(R u14 Z690 14),(R u63 Z1557 63),Z2474,Z3639⟩,⟨(R Z988 u91 91),(R u36 Z1819 36),(R u37 (R u21 Z2720 21) 37),Z3854⟩,⟨(R u21 Z1131 21),(R u36 Z2016 36),(R u121 Z2944 121),Z3989⟩⟩,⟨⟨⟨Z346,Z4099,Z346,Z346⟩,(R (R Z1441 u76 76) u91 91),(R u14 Z2336 14),Z3452⟩,⟨Z811,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2560,Z3672⟩,⟨Z1029,(R u101 Z1890 101),Z2793,Z3880⟩,⟨(R u85 Z1171 85),(R u57 Z2070 57),(R (R Z3101 u122 122) u128 128),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4012,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1193,(R u121 Z2102 121),(R u57 Z3111 57)⟩,⟨⟨(R Z375 u16 16),Z4117,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u21 Z1449 21),Z2343,Z3491⟩,⟨(R (R Z829 u76 76) u78 78),Z1643,(R (R Z2567 u52 52) u58 58),Z3708⟩,⟨Z1037,(R u101 Z1896 101),Z2799,Z3885⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4032,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1225,(R Z2167 u122 122),Z3192⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4135,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,Z1501,(R Z2379 u78 78),Z3540⟩,⟨Z901,(R u101 (R u65 Z1698 65) 101),Z2626,Z3767⟩,⟨(R u85 Z1066 85),(R u101 Z1933 101),Z2889,Z3913⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4068,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1293,(R (R Z2273 u76 76) u100 100),Z3317⟩,⟨⟨(R u14 Z628 14),(R Z4154 u56 56),(R u14 Z628 14),(R u14 Z628 14)⟩,Z1527,(R (R Z2456 u44 44) u64 64),Z3579⟩,⟨Z936,(R Z1761 u100 100),Z2684,Z3816⟩,⟨(R u85 Z1105 85),(R u101 Z1986 101),(R u57 Z2928 57),(R Z3975 u15 15)⟩⟩,⟨⟨⟨Z285,Z4087,Z285,Z285⟩,(R Z1338 u122 122),(R u101 Z2311 101),Z3384⟩,⟨(R (R u14 Z697 14) u16 16),(R u63 (R u27 Z1571 27) 63),(R Z2484 u128 128),Z3653⟩,⟨(R Z1010 u28 28),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2753,Z3862⟩,⟨(R u21 Z1143 21),(R Z2035 u56 56),Z3052,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4019,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1206 u56 56),Z2122,(R u121 Z3137 121)⟩,⟨⟨Z402,Z4121,Z402,Z402⟩,(R u21 Z1464 21),(R u14 Z2347 14),Z3505⟩,⟨(R u21 (R u1 Z847 1) 21),Z1653,Z2583,Z3715⟩,⟨Z1041,Z1905,Z2806,Z3899⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4039,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1229,Z2201,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u14 Z476 14),Z4139,(R u14 Z476 14),(R u14 Z476 14)⟩,Z1507,(R u63 Z2390 63),Z3551⟩,⟨Z908,(R u36 Z1723 36),Z2641,Z3780⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1938 101),Z2901,(R Z3961 u15 15)⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4072,(R u12 Z155 12),(R u12 Z155 12)⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2278 37),Z3322⟩,⟨⟨Z660,Z4158,Z660,Z660⟩,Z1539,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3615⟩,⟨(R u27 Z954 27),(R (R Z1791 u3 3) u43 43),(R Z2694 u100 100),Z3822⟩,⟨(R u85 Z1109 85),(R u101 Z1996 101),(R u121 Z2937 121),(R Z3979 u15 15)⟩⟩,⟨⟨⟨Z331,Z4091,Z331,Z331⟩,(R u27 (R u11 Z1355 11) 27),(R u101 Z2322 101),Z3434⟩,⟨Z765,(R (R Z1605 u91 91) u127 127),Z2488,Z3660⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1875 37),(R Z2775 u56 56),Z3868⟩,⟨(R u85 Z1157 85),Z2051,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4000⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4024 u43 43),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1217,(R Z2142 u58 58),Z3158⟩,⟨⟨(R u65 Z437 65),(R Z4126 u43 43),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1478 85),Z2358,Z3512⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1657 u128 128),(R Z2592 u122 122),Z3756⟩,⟨(R u21 Z1049 21),(R u37 Z1909 37),(R Z2829 u56 56),Z3904⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4043,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 (R u27 Z1239 27) 57),(R Z2220 u75 75),(R u63 Z3225 63)⟩,⟨⟨Z505,(R Z4144 u56 56),Z505,Z505⟩,Z1513,Z2413,Z3568⟩,⟨Z924,(R u36 Z1728 36),Z2645,Z3786⟩,⟨(R u21 Z1080 21),Z1958,(R Z2909 u128 128),(R Z3966 u15 15)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4076,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1316,(R u37 Z2287 37),Z3328⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4165,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,(R Z1550 u78 78),Z2468,Z3619⟩,⟨Z972,Z1811,(R u37 (R u21 Z2710 21) 37),Z3830⟩,⟨Z1128,(R u101 Z2000 101),(R u121 Z2941 121),Z3984⟩⟩,⟨⟨⟨Z335,(R Z4096 u56 56),Z335,Z335⟩,Z1433,Z2332,Z3445⟩,⟨Z774,(R (R Z1628 u28 28) u64 64),Z2537,Z3666⟩,⟨Z1022,(R u37 Z1882 37),Z2790,Z3876⟩,⟨(R u85 Z1167 85),(R Z2059 u100 100),Z3098,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4028,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1221,Z2158,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z455 u75 75),(R Z4130 u43 43),(R Z455 u75 75),(R Z455 u75 75)⟩,(R u85 Z1487 85),Z2369,Z3519⟩,⟨Z896,(R u37 (R u1 Z1672 1) 37),Z2613,Z3761⟩,⟨(R u85 Z1061 85),(R u37 Z1913 37),Z2851,Z3909⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4047,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1271 121),Z2252,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4149,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,(R u14 Z1517 14),Z2426,Z3574⟩,⟨Z930,Z1755,Z2677,Z3792⟩,⟨(R u21 Z1085 21),(R u37 Z1969 37),(R u57 Z2924 57),(R (R Z3971 u15 15) u43 43)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4083 u43 43),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1326,Z2299,Z3339⟩,⟨(R (R u14 Z692 14) u16 16),(R u27 Z1558 27),Z2476,Z3644⟩,⟨Z989,(R u36 Z1822 36),(R u101 (R u85 Z2736 85) 101),Z3858⟩,⟨(R u21 Z1133 21),Z2020,(R (R u121 Z2945 121) u122 122),Z3990⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4100,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1443 u76 76) u91 91),(R u14 Z2339 14),Z3454⟩,⟨Z812,Z1633,(R (R Z2562 u52 52) u58 58),Z3689⟩,⟨Z1030,(R u101 Z1891 101),Z2794,Z3881⟩,⟨Z1180,(R (R Z2086 u9 9) u43 43),(R Z3102 u122 122),Z4008⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
