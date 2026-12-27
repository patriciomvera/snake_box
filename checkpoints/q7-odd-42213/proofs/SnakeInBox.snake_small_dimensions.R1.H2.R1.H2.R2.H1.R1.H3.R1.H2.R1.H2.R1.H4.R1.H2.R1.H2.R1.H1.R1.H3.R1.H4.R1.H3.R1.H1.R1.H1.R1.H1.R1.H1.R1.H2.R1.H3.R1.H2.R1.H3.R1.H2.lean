import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2510930 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139654620758136) (lf 57349) (lf 57349)) (lf 7449600047) (lf 120960574849172) (lf 3162371)) (node (lf 13490004101) (lf 12819325083) (lf 1153045214564942032) (lf 3342701)) (node (lf 101165137297544) (lf 56629748359175) (lf 876643) (lf 15301640227)) (node (lf 15503515783) (lf 14832771277) (lf 1007667) (lf 17047249022))) (node (node (lf 1089541) (lf 7583703081) (lf 6241869851) (lf 3293461)) (node (lf 113261375774854) (lf 1564735) (lf 59380406452260) (lf 12080775220)) (node (lf 990895282651824268) (lf 7896134315035445444742) (lf 132507057823949) (lf 11274838056)) (node (lf 128104447402121) (lf 7449862223) (lf 2039929) (lf 14227955796))) (node (node (lf 13221798021) (lf 33538661834773) (lf 121510733455517) (lf 3326251)) (node (lf 1220629) (lf 581699) (lf 130857454854310) (lf 11275567144)) (node (lf 29140078370853) (lf 128106595147913) (lf 69826438291535) (lf 109963242962996)) (node (lf 10994736881380318609442) (lf 62127843418185) (lf 68726792364093) (lf 15436873830))) (node (node (lf 11208417415) (lf 12416622761) (lf 69825364418639) (lf 3293515)) (node (lf 117110136348821) (lf 125907840344261) (lf 132506789388457) (lf 11274616867)) (node (lf 125905692565637) (lf 1925325) (lf 62129722499121) (lf 14362001475)) (node (lf 7315365933) (lf 132505178546321) (lf 140203773386943) (lf 131956831289446)))) (node (node (node (lf 286727) (lf 11879702671) (lf 51682885648406) (lf 3252619)) (node (lf 13490266249) (lf 8389107771) (lf 140752589668560) (lf 3309935)) (node (lf 12349259912) (lf 98531217785703672605851654) (lf 1941613) (lf 876579)) (node (lf 22542605918217) (lf 13758931085) (lf 67076786634802) (lf 125357748158536))) (node (node (lf 2483200005) (lf 132503030833321) (lf 14967087323) (lf 3227941)) (node (lf 936845489248256140) (lf 8523341871) (lf 61029808365639) (lf 14228258900)) (node (lf 778263) (lf 1646665) (lf 132507057627309) (lf 117659019165736)) (node (lf 128104984289417) (lf 14966989007) (lf 140754200363192) (lf 138552693194836))) (node (node (lf 2617319431) (lf 32988906012692) (lf 123709890928797) (lf 3178821)) (node (lf 1243039678052057092) (lf 1630403) (lf 130857387475110) (lf 13423050824)) (node (lf 55528088969221) (lf 8560226109437932765320) (lf 110621361574202983892762670) (lf 125356405981236)) (node (lf 1433763) (lf 132505178595529) (lf 563017030879117372) (lf 16644833400))) (node (node (lf 1122313) (lf 2039993) (lf 123710025195735) (lf 3293521)) (node (lf 5838659591) (lf 125907571875973) (lf 136905372803273) (lf 548899)) (node (lf 8412526040113556504708) (lf 1794243) (lf 62129655382064) (lf 15301640259)) (node (lf 11879686285) (lf 6107603027) (lf 1153061708313116862) (lf 16107044971)))) (node (node (node (lf 1335429) (lf 16040452263) (lf 14899929286) (lf 3350935)) (node (lf 112710479126669) (lf 8389107757) (lf 1876069) (lf 3187075)) (node (lf 120409073885339) (lf 127008023060679) (lf 68727060930637) (lf 16107044899)) (node (lf 22542538801160) (lf 8707854109071898083468) (lf 2039989) (lf 131954818023496))) (node (node (lf 10000343173) (lf 1080961229026328744) (lf 1810525) (lf 3211559)) (node (lf 1543675923) (lf 17114325179) (lf 60480052543526) (lf 15436218470)) (node (lf 1335331) (lf 44535120437257) (lf 8855504637150434525356) (lf 11275165736)) (node (lf 8560118005452542083208) (lf 16040714439) (lf 8523833435) (lf 126458199326806))) (node (node (lf 4765048839) (lf 12819308711) (lf 121510330736797) (lf 3293509)) (node (lf 10537312389) (lf 55531042054213) (lf 136905372803303) (lf 15302099044)) (node (lf 88255274378863047984037892) (lf 647245) (lf 140203907735727) (lf 131953475846196)) (node (lf 1925307) (lf 123709085556937) (lf 1153060608667254972) (lf 15301697636))) (node (node (lf 1188989884648439812) (lf 1531963) (lf 140202833862863) (lf 3342685)) (node (lf 14429642887) (lf 8412670170696942895236) (lf 9150666052579048063176) (lf 13422362659)) (node (lf 56627600613383) (lf 6241787981) (lf 9445818464107210014928) (lf 1925187)) (node (lf 15906218149) (lf 1744981) (lf 141304358969585) (lf 16912449643)))) (node (node (node (lf 1597575) (lf 3288719401) (lf 122060220711062) (lf 3326217)) (node (lf 918828891648401540) (lf 103915996946589) (lf 59930162274341) (lf 1278096)) (node (lf 846763051944411276) (lf 118211393151111) (lf 110016382146554406048989228) (lf 16912769148)) (node (lf 92919941079177) (lf 7449747535) (lf 1876181) (lf 117661971955796))) (node (node (lf 11074117765) (lf 3959840787) (lf 1567320846287716428) (lf 3162411)) (node (lf 10134659219) (lf 516157) (lf 131407277777063) (lf 16912613500)) (node (lf 811043) (lf 43985364615176) (lf 62129856897103) (lf 138549740404776)) (node (lf 385059) (lf 16040714383) (lf 2072701) (lf 136353804124246))) (node (node (lf 11208302727) (lf 12752191654) (lf 1826911) (lf 3162443)) (node (lf 14295408773) (lf 97926090784102505085681668) (lf 136904835915945) (lf 16107405424)) (node (lf 125905692598437) (lf 12175328519692063703106) (lf 9372026984762365821102) (lf 13422362691)) (node (lf 4094042157) (lf 123709085556881) (lf 69827176415294) (lf 138553766936676))) (node (node (lf 13490004103) (lf 4228341811) (lf 1144037465621479630) (lf 3342691)) (node (lf 10134659209) (lf 56630151028807) (lf 9150666052578913616040) (lf 14362001443)) (node (lf 11342766215) (lf 5167947789) (lf 9445818464106941382832) (lf 16644595832)) (node (lf 4228259887) (lf 50583239802900) (lf 141304224686305) (lf 136355548954736))))) (node (node (node (node (node (lf 155653) (lf 139654889193596) (lf 155653) (lf 155653)) (lf 4058562945784431820814) (lf 1761367) (lf 3187075)) (node (lf 11342585993) (lf 104466222637210) (lf 123709958095056) (lf 3162479)) (node (lf 10067542152) (lf 56630687948871) (lf 1007723) (lf 15302156388)) (node (lf 8486285992611741450374) (lf 15906513101) (lf 811091) (lf 116561655005256))) (node (node (lf 1409359877) (lf 97318524493969) (lf 6376087635) (lf 3326229)) (node (lf 114910844559501) (lf 516155) (lf 15638241477) (lf 1179715)) (node (lf 221207) (lf 8486430125394151096454) (lf 132507057823917) (lf 13087604776)) (node (lf 101716705222821) (lf 7449731087) (lf 17249018041) (lf 15772319828))) (node (node (lf 7231862348606289805445) (lf 29140480991253) (lf 139103053766813) (lf 3277107)) (node (lf 46732801122323) (lf 680003) (lf 1071984270166769830) (lf 12080873524)) (node (lf 55528357437477) (lf 114912455598217) (lf 69826438291503) (lf 116560312827956)) (node (lf 1433773) (lf 1513254010252525640) (lf 68727664902236) (lf 1835115))) (node (node (lf 13355901063) (lf 1515701) (lf 6376054863) (lf 3342667)) (node (lf 7822230220957683957892) (lf 112713432342661) (lf 136904835899593) (lf 11275624488)) (node (lf 6641602578041397330052) (lf 1695939) (lf 62129789829200) (lf 14362894422)) (node (lf 3984766962290204639244) (lf 132506252353681) (lf 140754603065566) (lf 136354877866086)))) (node (node (node (lf 9518817198302440767492) (lf 16040468655) (lf 47834259308566) (lf 3260675)) (node (lf 7379454313395251101828) (lf 68723570860085) (lf 140752589652176) (lf 3342703)) (node (lf 12349243528) (lf 98531217821735768159698950) (lf 68727060930661) (lf 1925155)) (node (lf 26940786663433) (lf 15906611405) (lf 2072825) (lf 126457259802696))) (node (node (lf 4630683653) (lf 132503030833297) (lf 14832853147) (lf 3260709)) (node (lf 936845489248256136) (lf 1040447) (lf 56631493189671) (lf 14362476630)) (node (lf 778255) (lf 44535120453701) (lf 139104127590605) (lf 15033761832)) (node (lf 6789194545579406164104) (lf 16040730831) (lf 8523849851) (lf 139652204838996))) (node (node (lf 4764803079) (lf 29140413874196) (lf 139103322218701) (lf 3195205)) (node (lf 10537312403) (lf 1613893) (lf 132506789404901) (lf 14228357204)) (node (lf 55528894341157) (lf 1044945627757707400) (lf 140203907735783) (lf 126455917625396)) (node (lf 1532079) (lf 114912858284177) (lf 68726725247036) (lf 16913268860))) (node (node (lf 40134925950983) (lf 12416622761) (lf 140202833862875) (lf 3178845)) (node (lf 1237139) (lf 117111747289221) (lf 136905372803241) (lf 1597475)) (node (lf 1368103) (lf 1053962173398220994) (lf 132507192107217) (lf 15302418532)) (node (lf 15906250925) (lf 5704933395) (lf 140203706269886) (lf 16108052592)))) (node (node (node (lf 1597573) (lf 16040583343) (lf 122060220711062) (lf 3178761)) (node (lf 95118293049477) (lf 68723570810925) (lf 59930162520133) (lf 3219847)) (node (lf 102265051635858) (lf 118210990497927) (lf 68727060930605) (lf 16107462768)) (node (lf 26391030841352) (lf 1695823) (lf 2072805) (lf 136352864600136))) (node (node (lf 11074084997) (lf 1080961229026328720) (lf 68725718605909) (lf 3227943)) (node (lf 1812111379) (lf 17114325167) (lf 56631426072614) (lf 1925264)) (node (lf 303139) (lf 43985364631620) (lf 9298226494919463764140) (lf 15771959336)) (node (lf 8560118009301034123400) (lf 13893165199) (lf 8523833403) (lf 14362173526))) (node (node (lf 2582715319200744800263) (lf 12416508055) (lf 139103053652125) (lf 3211591)) (node (lf 12147990677) (lf 46734143692805) (lf 132506789404873) (lf 15436316774)) (node (lf 88255274414894044026257412) (lf 876621) (lf 140203773452495) (lf 136351522422836)) (node (lf 1053944579064430754) (lf 132505178579145) (lf 2089087) (lf 15772450916))) (node (node (lf 9731907719) (lf 4228358203) (lf 140202699612375) (lf 3318163)) (node (lf 1761431) (lf 8412670172895966150788) (lf 9150666052579048063144) (lf 13423108168)) (node (lf 10846892702916925472774) (lf 7315529805) (lf 9445818464107210014896) (lf 1925315)) (node (lf 15906349229) (lf 51132995624981) (lf 141304358969569) (lf 16913358972)))) (node (node (node (lf 1335443) (lf 7583703087) (lf 1794139) (lf 3178773)) (node (lf 918828892453707908) (lf 139100905971869) (lf 59380406698052) (lf 1179683)) (node (lf 990878240020267148) (lf 127007486173319) (lf 110016824881924623630434348) (lf 17046683683)) (node (lf 101716705222823) (lf 6375989319) (lf 1876149) (lf 15034122324))) (node (node (lf 13221601413) (lf 11289668610479358230546) (lf 123709890978005) (lf 3195179)) (node (lf 10403094675) (lf 499761) (lf 128108608413863) (lf 17046831230)) (node (lf 1351843) (lf 128106595147973) (lf 62129856897071) (lf 139649252048936)) (node (lf 483375) (lf 8781650092566125265038) (lf 68727732019293) (lf 138552827412566))) (node (node (lf 13355786375) (lf 12752191638) (lf 69825364451415) (lf 3195211)) (node (lf 14295670933) (lf 97926681079912863791333380) (lf 128108608430249) (lf 16644276344)) (node (lf 99517145063557) (lf 1695949) (lf 9372022478413690945710) (lf 13423370312)) (node (lf 7315267629) (lf 132505178579089) (lf 69826371108926) (lf 139653278580836))) (node (node (lf 9731907717) (lf 4501284810151336230938) (lf 1144036915530088654) (lf 3178861)) (node (lf 12416376981) (lf 43435608825863) (lf 1925227) (lf 14362632278)) (node (lf 15503532199) (lf 7315628109) (lf 9445818463007429755056) (lf 16912449603)) (node (lf 7449485359) (lf 46734747664404) (lf 141303956250849) (lf 138554572243056))))) (node (node (node (node (lf 286725) (lf 11879702695) (lf 52232641372183) (lf 3195139)) (node (lf 13490069641) (lf 1548349) (lf 140752589668572) (lf 3211631)) (node (lf 12349259924) (lf 56630151012359) (lf 1941739) (lf 15435874339)) (node (lf 1384489) (lf 14832738501) (lf 811059) (lf 117661166649416))) (node (node (lf 2483101701) (lf 132503030849705) (lf 8255168603) (lf 3178789)) (node (lf 792713258540826760) (lf 8523341883) (lf 1062977070777794724) (lf 1597584)) (node (lf 778267) (lf 8486466154191170060422) (lf 139104396091597) (lf 109962437656616)) (node (lf 128104984289445) (lf 4058707078566841466894) (lf 16712016057) (lf 131955623329876))) (node (node (lf 1105927) (lf 33538661720085) (lf 123709890928845) (lf 3309875)) (node (lf 46732801122309) (lf 811075) (lf 127558852591782) (lf 1278019)) (node (lf 29139809902597) (lf 1044949476249747652) (lf 110621361578709332567834702) (lf 117659824472116)) (node (lf 1532077) (lf 1513271052884099148) (lf 68727664902204) (lf 1925344))) (node (node (lf 13356032135) (lf 1515689) (lf 8523604055) (lf 3178833)) (node (lf 1237015) (lf 125908377215173) (lf 136904835899561) (lf 12080021539)) (node (lf 8412490009117514285188) (lf 1794255) (lf 62129789829168) (lf 1835075)) (node (lf 11879686309) (lf 8855378520966094717072) (lf 140754603065534) (lf 138553901154406)))) (node (node (node (lf 1106053) (lf 12819226791) (lf 51682885550102) (lf 3293443)) (node (lf 86321394720901) (lf 4094074925) (lf 6913040483) (lf 3252619)) (node (lf 102814874558611) (lf 118211393167559) (lf 62129722662989) (lf 1335403)) (node (lf 26940786647049) (lf 14832738445) (lf 2040037) (lf 13422649416))) (node (node (lf 4630814725) (lf 132503030800529) (lf 14967070875) (lf 3309861)) (node (lf 936845489248239752) (lf 8523341883) (lf 61029808136231) (lf 1835152)) (node (lf 778303) (lf 40136939708425) (lf 130307497500845) (lf 125355600674856)) (node (lf 8560118009301034123428) (lf 14027448463) (lf 8389615707) (lf 15034138710))) (node (node (lf 2617434119) (lf 32988905898004) (lf 123709890863261) (lf 3227973)) (node (lf 12147925139) (lf 46734412161093) (lf 128108608659657) (lf 14362574934)) (node (lf 55528894275589) (lf 1044949476249747592) (lf 132507192058063) (lf 12080472116)) (node (lf 1925295) (lf 132506252353743) (lf 17249050813) (lf 17047486590))) (node (node (lf 40134925950981) (lf 16711622837) (lf 123710025162959) (lf 3277149)) (node (lf 14429642899) (lf 7822338331541218279556) (lf 132506789159081) (lf 1335363)) (node (lf 25841275035655) (lf 1679437) (lf 141303419314353) (lf 15435874371)) (node (lf 12684992677) (lf 6107619411) (lf 141304359002353) (lf 16643981419)))) (node (node (node (lf 1204359) (lf 16040452239) (lf 14899929238) (lf 3211529)) (node (lf 112710479093893) (lf 103916399665309) (lf 59930162520101) (lf 3309947)) (node (lf 119859250946194) (lf 127007083520135) (lf 68726792429645) (lf 16644333688)) (node (lf 26391030824968) (lf 5436465223) (lf 2072789) (lf 138551887888456))) (node (node (lf 13221568645) (lf 3959857203) (lf 68725718556749) (lf 3309863)) (node (lf 3422724115) (lf 139650796044462) (lf 60480052314150) (lf 16107307120)) (node (lf 319523) (lf 40136872591368) (lf 1957999) (lf 131952670539816)) (node (lf 8560118009301034107016) (lf 16040845519) (lf 8255135803) (lf 15772336214))) (node (node (lf 9597689991) (lf 12819161239) (lf 9298167940976811344076) (lf 3227975)) (node (lf 14295474325) (lf 55531042086981) (lf 132506789404841) (lf 1278059)) (node (lf 99517413531813) (lf 745551) (lf 140203773452463) (lf 138550545711156)) (node (lf 1417261) (lf 114912724066449) (lf 69827176546398) (lf 131956697071716))) (node (node (lf 110510650499207) (lf 4094124083) (lf 140202699579599) (lf 3162467)) (node (lf 14429642899) (lf 1630279) (lf 8855486620552901755048) (lf 14227767331)) (node (lf 10847144907794593103878) (lf 6241755205) (lf 8892402629997261095088) (lf 16107724912)) (node (lf 15906218125) (lf 51132995510293) (lf 141304358904033) (lf 17046683755)))) (node (node (node (lf 1597587) (lf 3288703017) (lf 6376104027) (lf 3227925)) (node (lf 96216999387271) (lf 139100905906333) (lf 59380406698020) (lf 1335440)) (node (lf 990895282651873428) (lf 127008023044231) (lf 110016824868412175078228012) (lf 17046986878)) (node (lf 97318121824393) (lf 7449731143) (lf 1745077) (lf 125358553464916))) (node (node (lf 11074183301) (lf 1482805) (lf 139103322218715) (lf 3244331)) (node (lf 10403111059) (lf 4161241136) (lf 131407143297191) (lf 1277987)) (node (lf 1368227) (lf 110514274869385) (lf 69826572574799) (lf 12080144436)) (node (lf 483363) (lf 1712209) (lf 68727732019261) (lf 139652339056726))) (node (node (lf 11208351879) (lf 12349390998) (lf 6376087639) (lf 3244363)) (node (lf 99516339626117) (lf 97926681115943859833552900) (lf 136905372803301) (lf 16912711804)) (node (lf 125905424130181) (lf 1679555) (lf 1974385) (lf 14227767363)) (node (lf 4094009381) (lf 132506252353737) (lf 141304358887647) (lf 15435915366))) (node (node (lf 110510650499205) (lf 12819341499) (lf 141302345490653) (lf 3195245)) (node (lf 12416376969) (lf 56630687899719) (lf 893035) (lf 1835043)) (node (lf 127004935774343) (lf 6241755149) (lf 1007715) (lf 16913031292)) (node (lf 4228243495) (lf 50583239688212) (lf 1157564759124410608) (lf 139654083887216))))) (node (node (node (node (lf 155655) (lf 12819243183) (lf 51682885648454) (lf 3227907)) (node (lf 110512261177481) (lf 4094124085) (lf 1153045214564942032) (lf 3285391)) (node (lf 101165137297544) (lf 56630687883271) (lf 1958123) (lf 15436374118)) (node (lf 26940786663461) (lf 15906480325) (lf 679987) (lf 15034024008))) (node (node (lf 4630585349) (lf 97318390276241) (lf 4501428942933745877018) (lf 3195173)) (node (lf 936828446616682632) (lf 516143) (lf 1892455) (lf 13422952520)) (node (lf 516119) (lf 8486466157489704943750) (lf 139104396091565) (lf 116559507521576)) (node (lf 128105521225897) (lf 14027448519) (lf 141303956185273) (lf 136353669906516))) (node (node (lf 1543577607) (lf 32988906012708) (lf 139103322218709) (lf 3350935)) (node (lf 1243022085866012676) (lf 1614019) (lf 1071984270166769830) (lf 1597596)) (node (lf 55528894308389) (lf 936859236700815496) (lf 110621361578709332567638062) (lf 15033860148)) (node (lf 1925293) (lf 123709085573321) (lf 68727664771132) (lf 16107962480))) (node (node (lf 7305658333200028598407) (lf 16711622825) (lf 8523604047) (lf 3211601)) (node (lf 5838659603) (lf 117111478853765) (lf 128108474212521) (lf 12080930868)) (node (lf 8412526037914533249156) (lf 1925327) (lf 62129789599792) (lf 1835203)) (node (lf 12685025453) (lf 5839167571) (lf 140754602934462) (lf 139653412798566)))) (node (node (node (lf 1204357) (lf 11745419407) (lf 122609976533143) (lf 3326211)) (node (lf 95118293082253) (lf 8389107765) (lf 106993846205060452603936802) (lf 3162491)) (node (lf 120407060603027) (lf 127007486189767) (lf 62129722662957) (lf 1925283)) (node (lf 26391030841380) (lf 15906480269) (lf 2040021) (lf 15772221512))) (node (node (lf 9463472261) (lf 797232803100295312) (lf 122060556427418) (lf 3326245)) (node (lf 1204243) (lf 8523341871) (lf 60480052543558) (lf 15302000740)) (node (lf 4228079639) (lf 44535120453641) (lf 139104127393965) (lf 126455112319016)) (node (lf 8560081976655523119240) (lf 14966972615) (lf 8389615675) (lf 125358687682646))) (node (node (lf 4764917767) (lf 846777897163456660) (lf 139103322218653) (lf 3260741)) (node (lf 14295408787) (lf 55530505183301) (lf 128108608659625) (lf 1835164)) (node (lf 88253503491431971867082756) (lf 1044949476249731208) (lf 140203907735759) (lf 15772057652)) (node (lf 1532067) (lf 123709085573265) (lf 141304224653501) (lf 126459138850916))) (node (node (lf 1188972292462395396) (lf 16711622825) (lf 140202833862871) (lf 3293533)) (node (lf 1237127) (lf 8412634141899923931268) (lf 136904835670185) (lf 1597603)) (node (lf 56628003282983) (lf 5436448837) (lf 132506789224625) (lf 15436636262)) (node (lf 11611185293) (lf 5839151123) (lf 141304359002337) (lf 16644923512)))) (node (node (node (lf 1335431) (lf 1450033) (lf 14430027926) (lf 3227913)) (node (lf 112711552966797) (lf 139100906021021) (lf 55531981545509) (lf 3342715)) (node (lf 121506572181645) (lf 127008023109831) (lf 68726792429613) (lf 16912449571)) (node (lf 97318121824421) (lf 6376005711) (lf 2072757) (lf 139651399532616))) (node (node (lf 10000375941) (lf 3557187603) (lf 1567303803656110156) (lf 3326247)) (node (lf 3422740499) (lf 4228358193) (lf 131407277777095) (lf 16644178040)) (node (lf 417827) (lf 43985364631560) (lf 69826572574823) (lf 136350717116456)) (node (lf 385069) (lf 14966972559) (lf 114248139091603012690067514) (lf 131955757547606))) (node (node (lf 10134560903) (lf 104465954029718) (lf 9298154428528259072156) (lf 3342663)) (node (lf 12147925125) (lf 55531042021381) (lf 136904835915977) (lf 1925276)) (node (lf 95119098552453) (lf 876635) (lf 8855513644349823500462) (lf 139650057355316)) (node (lf 3288703013) (lf 132506252353741) (lf 69827176546366) (lf 136354743648356))) (node (node (lf 11342520455) (lf 8254890043) (lf 1008928926708973774) (lf 3309923)) (node (lf 14429642887) (lf 47834058006599) (lf 9150634525732254580904) (lf 14228414548)) (node (lf 11745435815) (lf 7315497029) (lf 9445818464107209818288) (lf 16643981379)) (node (lf 3288719399) (lf 50583239802948) (lf 141304224751841) (lf 17047576702)))) (node (node (node (lf 873787397950718084) (lf 7583703085) (lf 8255152219) (lf 3277077)) (node (lf 113809185431687) (lf 1135011022429913260) (lf 55531914428452) (lf 11275468840)) (node (lf 990895282651873420) (lf 8486466157489772093634) (lf 139104396091621) (lf 98967321215016)) (node (lf 128104984289447) (lf 5302181903) (lf 1135043460841767092) (lf 126458065109076))) (node (node (lf 13221666949) (lf 33538661834789) (lf 123709890977949) (lf 3309867)) (node (lf 84672462880915) (lf 565315) (lf 130857454854342) (lf 1335452)) (node (lf 1351717) (lf 114912455614601) (lf 69826572574767) (lf 13087703092)) (node (lf 876603) (lf 62127843434569) (lf 68727731888189) (lf 15302656100))) (node (node (lf 13355835527) (lf 12752044182) (lf 8523604059) (lf 3260747)) (node (lf 117108525670533) (lf 117111747322053) (lf 132506789388489) (lf 17046929534)) (node (lf 99517413499013) (lf 1794253) (lf 62129856946225) (lf 14228676692)) (node (lf 7315234853) (lf 123709085524113) (lf 141304358887615) (lf 15772467302))) (node (node (lf 11342520453) (lf 12685107355) (lf 141302345490641) (lf 3309933)) (node (lf 12416360585) (lf 47833655336967) (lf 909419) (lf 1835171)) (node (lf 15503581351) (lf 14027432133) (lf 1007699) (lf 17046683715)) (node (lf 7449468967) (lf 121510330671253) (lf 1157563659344281824) (lf 138555109113976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101a2dbc5030b6d 0xa64127480585fa 0x93a0afc0dd02be 0x176206ec0dd02b6) (w 0xf9c20448078b56 0x170c2bf83f69013 0x20362bf85d89017 0x262407c4db0691)) (q (w 0x11d420848118712 0x1794108825e9027 0xa5c14e81d30566 0x14dc2eb48158ba2) (w 0x48413f8114902f 0x161c20448198236 0x20761f383f89037 0x104a40fc5ab0b8d))) (q (q (w 0x12ba410c46d061a 0x162c3aa4823891a 0x209e1ee8480904b 0x20a6135826d0e6d) (w 0x127a415c4ef0b51 0x5ec262482d8b06 0x20c61888416905f 0x101c419c57f0ba9)) (q (w 0x1c7c1378752906b 0xc4c20948299052 0x16a241cc46f106f 0x36c365483b89d2) (w 0xb7c200483d8d86 0x21061ee848a907f 0x1742412c5911049 0x16543d3451f8a3e)))) (q (q (q (w 0x16543a148438b16 0x19cc33048458b2e 0x211e0e083590c7e 0x20d2424c17904b9) (w 0x7a1cfc39f0746 0x55412743a38626 0x7043088640906b 0x212e18984168c83)) (q (w 0x1d12426c585093d 0x1d0a427c72904d6 0x20f641e80d301aa 0x214613182650e3d) (w 0x214e1a5837f0699 0x7a42ac1e503a5 0x1cc23bcc7150ef2 0x14942e8485784ca))) (q (q (w 0x74a42cc4530a4b 0xb241d1485b8562 0x4ec09e81b08747 0x217e28485d090bb) (w 0x20da430c3e707f5 0x16c42ec483788d2 0x21962c383fa90c7 0x122a31fc63f0381)) (q (w 0x10ac2424867889e 0x21ae1d8855a90d3 0x10ba436c17b04b9 0x2034204486f821e) (w 0x21ce09e825c90e3 0x1e0407780eb003d 0x21de228883e90eb 0x91a43cc0850205))))) (q (q (q (q (w 0xa3c40f487b851e 0x21fe0a3824690fb 0x42a440c0c1020d 0x1a34303488381a2) (w 0x221e005863d110b 0xd6400588850cb9 0x2226346865c910b 0x74a445c57d0939)) (q (w 0x28214bc297053a 0x51c24f488d841e 0x183e308860e911f 0xfdc308c5830935) (w 0x224e03e834e9123 0x101a44ac147031d 0x7ac2b8489787ce 0x15c429981eb8af2))) (q (q (w 0x226e28985c49133 0xb441fb489d851e 0x1824303800a913f 0x1e2428587908c0f) (w 0x1d0416887488c13 0x228e1bb85c29143 0x922443c8870381 0x18f40e048a58b02)) (q (w 0x229e2be849a8c7b 0x74a32ec65d06b1 0x171a14ac299052a 0x22ae1fb88a98afe) (w 0x2252456c2d10665 0x219412548af8442 0x22ce04681209163 0x2a45ac5810bb1)))) (q (q (q (w 0x1712300c6030c02 0x168c12d4603851e 0x22e604780a8916f 0x92445dc5810b8d) (w 0x22fe0608104917b 0x223a460c07b014d 0xaac2ec48c385a2 0x231e28585c2918b)) (q (w 0x402464c2ab100d 0x83c05248cb80d2 0x230604688c0919b 0x42a13fc27f053d) (w 0x234613788cf8112 0x1052469c0e50815 0x1fc08548d581e6 0x236613785a891af))) (q (q (w 0x121a46dc2690b51 0xec05348dd8862 0x12ec46d48df806a 0x238e1f3840a91c3) (w 0x1f6c457817b0e75 0x17ec3fe816b0b1a 0x1002472c8e10f9a 0x16443ab48e78596)) (q (w 0x16343df48e591ca 0x16443a388af11d3 0x17cc2f887c702d6 0x1caa475c8e111ca) (w 0x23942f988eb02f6 0x119446248e191c2 0x92c2c2849c918b 0x15e41c1857291cb)))))) (q (q (q (q (q (w 0x102c2c184ae91d7 0x23be29b85d491db 0xad2478c3dd09e5 0x74a479c1c3038a) (w 0x11b420848f58aaa 0x23e6234841091ef 0x15ea47dc0f5082d 0x1d4225cc5770972)) (q (w 0x1a4c32548fd8a96 0x18c032825c8c97 0x240609f824e91ff 0x211a481c3b10ab1) (w 0x12ca2a1c5410a86 0x8340c149058b06 0x242602c8108920f 0x97412d88ff120d))) (q (q (w 0x12ba483c0f3082e 0xf44245490b8afa 0x13a43f5490d8896 0xcac1fb490f8f1e) (w 0xf9c45083fa9223 0x3cc43949138652 0x1222483c907122b 0x122a48bc3cd08da)) (q (w 0x10fc2424919889a 0x60a48ec4691237 0x96c09e820501de 0x204441420584b2) (w 0x248628585c4923f 0x200a491c50b0941 0x972492c7bb08ca 0x3cc25dc4170976)))) (q (q (q (w 0x24a6072825c924f 0xc4082492b82d6 0x10c420040318212 0x17ec26885a8925b) (w 0x24c6069824e925f 0x1032499c17f04b1 0xb2c1c8493585fa 0x24e60608900926f)) (q (w 0x24ee3d285370f3d 0x215249ec2fd0815 0x16c2624855840e 0x25062328808927f) (w 0x2a1c1c3830915 0x11bc209460f8c1e 0x3cc4a087b49287 0x60412e494181ca))) (q (q (w 0x216e159885a928b 0x9724a3c21104b1 0x12c24a4c25b041a 0x11bc20a494b891a) (w 0x5ac1508256929b 0x14dc2b2494f8bb6 0x2406142890092a3 0x96a4a9c5350bd5)) (q (w 0xf8c056495590b6 0x256624684b292af 0x16ac462495b85fa 0xf74269834c92bb) (w 0x25862d585d692bf 0x19324afc31512bd 0x222616d83591112 0x258e3ca82d10fb1))))) (q (q (q (q (w 0x259601c81ef02c9 0x2232408c03b1021 0x4ec4b2488d80ba 0x156e283855a92cb) (w 0x155a193c2c9064d 0xb2418f45578a0e 0xc8e1648322863f 0xbca190c2c90641)) (q (w 0xb1c17642f3858e 0xbbe16382ee85db 0x60a178c2c705e1 0xb241924183827a) (w 0x15662838558864b 0x14ca298c5050a61 0x4ec0b245338a0a 0x58e09d816282cb))) (q (q (w 0x5a20b3c13b02cd 0x141c43541698276 0x215609d885490d7 0x1472481c5071205) (w 0x13f428d451d89fa 0x146627e85188a37 0x5d20b9c13502e5 0x4dc11d4175826a)) (q (w 0xb7615f82dc8477 0xc2a16dc2bf05b5 0xb04184430b8582 0x53e099814e8613) (w 0xb622a3c4ff0a8d 0x13fc2a442d9857e 0x151627f85448a93 0x542247c501091d)))) (q (q (q (w 0x4cc0a941518266 0x21d638e887482a7 0x150a1cfc461073d 0x1834005454389fe) (w 0x1816302800a8c1b 0x702005c60b0015 0x18ec0e0460b8c72 0x18e6321823a8383)) (q (w 0xd6211dc6450475 0x196c1ac463b8cb2 0x191632f83588c87 0xd6232cc66106b1) (w 0x19e424743598cc6 0x197e33b848e8cb7 0x16da247c675091d 0x1a542db46618d2e))) (q (q (w 0x16de34785b68cc7 0x182a33ac6910d05 0x1a4431d460b8d22 0x123e348848e8c77) (w 0x189a2dbc6910b6d 0x1a4c33e46278d26 0x181634986048cef 0x190a0e0c6930381)) (q (w 0x1a3430b46438d26 0x1876346861c8c2f 0x18ca314c68d0c51 0x1a3432646338d1a) (w 0x195634686548c9b 0x193a315c6870c55 0x1a1c005464f8d0e 0x191634386448017))))))) (q (q (q (q (q (q (w 0x1942310c6730c41 0x19cc33446518ce6 0x19be339866e8cd3 0x1962306c6730c19) (w 0x191c31746598ce6 0x18de32386368c5f 0x188a30cc6470c31 0x1dcc00f46238c8e)) (q (w 0xd8e1b1801e8c8f 0x7a163c2c7003d 0xb2400f46738dd6 0xd761ae801e8593) (w 0x7a1b4c369003d 0x1dac00f46798e46 0x1a0e3ad801e8cfb 0x7a343c75f003d))) (q (q (w 0x1e0400f468d8efa 0x1a463ba801e8d1f 0x7a349c763003d 0x1d9c00f46958ede) (w 0x1bae39f801e8d2f 0x7a352c6a5003d 0x741b5401f8d8e 0x1b1e377836a803b)) (q (w 0xdaa009c01306d5 0x1c3c36340198032 0x191e387864686d7 0x196a339c1310ce5) (w 0x4e432f465b8272 0x123e09c848e8cbf 0x19f233cc6e30cf1 0x1bcc341467d8e06)))) (q (q (q (w 0x1a1e37b86868d07 0x1a3a346c7190d19 0x1c4c348468f8e3a 0x1a4e37d86928d23) (w 0x1a5a34ac7070d29 0x1b9c37546978dfe 0x1a7634e86a48d8f 0x239200fc6bf003d)) (q (w 0x51c25046a5828e 0x1bbe42682468dd7 0x1e44af4723828e 0x1d6e14786dc8e7f) (w 0x1d7e11b8235110d 0x1d8e1268249028a 0x1de20b2c03302c9 0x1fbc0098019003a))) (q (q (w 0xf74174834e8ecf 0x3ac163476b89be 0x3ac3bc476f81de 0xf5c2b8477381de) (w 0x11c400c47758a42 0x253c4a5477d88d6 0x36433c47818a6e 0x13b41a6484d819e)) (q (w 0xbf43a548e587ba 0xbfc303494f8e82 0x257e204840d07de 0x259e231845d0cb1) (w 0x25a63a885370e95 0x25ae3ed82d10f2d 0x3bc3b782c90695 0xa3c361496d81d6))))) (q (q (q (q (w 0x964158885492df 0x5ec26a81b30362 0x3bc075867890ab 0x3bc07586c692e3) (w 0x25d60bd84c092e7 0x160443f49778a96 0x192416c49799242 0x93c4b2812092f7)) (q (w 0x12742be85c292fb 0xfac1f4888492ff 0x26064328248910b 0x260e0b78171110d) (w 0x261629a84590bc5 0x261e27e84ff0ac9 0x262609a8133031d 0x147632c867f0a39))) (q (q (w 0x159a4c5c43110bd 0xc34409498d8a6a 0x123429b84ae931f 0x4c00c868e9323) (w 0x127438049938fee 0x47a4cac1330272 0x142c24d4997822a 0x140c2e287f09333)) (q (w 0x16ac490499b89fa 0xe2401d82ee933b 0x26862d785c6933f 0x268e0fc81fb0bad) (w 0x269616182bf07ed 0x7e60fc81fb0bb5 0x13f431d867b0a35 0x199631d8664934f)))) (q (q (q (w 0x146a4d4c3110821 0x17b42f149ab83b6 0x26be2a585e2935b 0x16224d8c5010939) (w 0xb5444849b3891a 0xa244d049b58a2a 0xdbc45385c29343 0x13c25949b78a2a)) (q (w 0x7ec0fb894a9373 0x26f6246849c9377 0xfe41fe82d51109 0x1344dc49bf934a) (w 0xb661b782d89373 0x12824e0c48d0935 0x1a024e1c37506f6 0x271627e89ab0c82))) (q (q (w 0x271e28184ff0ba9 0x272615285b30bb1 0x15d24e5c37b0935 0xc4425f49cd87c2) (w 0x26c24e7c54b09a6 0x7642e249b189fa 0x12542c449d18a2e 0x229c2e249d38b76)) (q (w 0x145c44589d093ab 0x275e1f9858893a3 0x4c00e80190cf9 0x17ac2a585fe93b3) (w 0x116420949db8bce 0xdbc1b9889093bb 0x277617a89dc93bf 0x278627e85010935)))))) (q (q (q (q (q (w 0x178a4f1c5b30bad 0x5ac12f49e58a9e 0x27a600e82c893cf 0x27ae1b783731015) (w 0x27b632c867f0a31 0x1792443c291110d 0x87431f49ef8542 0x5fc26049f18432)) (q (w 0x4c00c869293e7 0x105a4fac7b5003a 0x27e618989f781ee 0x211a4fdc85b0bcd) (w 0xfa41fb49fd9392 0x2806246849e93ff 0x64a501c2b504b1 0x744c94a0582da))) (q (q (w 0x178c3fb49938fee 0xc4c4f44a078a0e 0x6434849e9861a 0xd2a504c7eb003a) (w 0xd32429c85305e6 0xd3203ec3e100fa 0xd12505c07507c2 0xd12506c34d006a)) (q (w 0x84c2ab4a0f85e6 0xd1a508c5e70bc6 0x16ac2ea4a1385e6 0x285e2a78898942b) (w 0x53a50cc0910241 0x145424d4a1b8c5e 0xe1c17742cf859e 0xe641ca84ae870f)))) (q (q (q (w 0x287e3428546943b 0x53a510c4730821 0x134c25f4a2383be 0x13544bb4a258a96) (w 0x12fc47084c092ef 0xec419148e18ba6 0x103c19044b7896e 0x1222513c063075e)) (q (w 0x14dc50a4a29878e 0x28b62ab85e49457 0xdc1c681170135 0x26e05380ab03d2) (w 0x42a08bc50b0ac9 0x27520f4c08101ae 0xb4419a4a2f8a16 0x28ce02d83229463))) (q (q (w 0x28d620a841708da 0x28ba49fc059127d 0x142c2e54a37851e 0x1ec0854a39851e) (w 0x28f607984169477 0x105c20a83af0645 0x14e417c84ae947f 0x290e29b85da9483)) (q (w 0x291608280570215 0x291e300864905b5 0xfec19c80c11195 0x32c06886789197) (w 0x251e10989469493 0x1752525c0610305 0xe7c1d24a4d8a7a 0xe9629e82f7073f))))) (q (q (q (q (w 0x15ea527c2d1093d 0x18441fd4a5187ba 0x29561ee848894a7 0x108e20e842307f1) (w 0x220a52bc28f12f1 0xfec3ae4a5980fe 0x37c173840094b7 0x297e1f1848694bb)) (q (w 0xcd2530c0951031 0xf1c2414a6380d2 0x2143514a6588da 0xb0c160840a8d47) (w 0xafc160833494cf 0xb1415f888e94d3 0x29b6044810694d7 0x283a537c5530991))) (q (q (w 0xbc0814a0f941a 0x1222538c0d10242 0xebc20b4a73879e 0x20c0804a75882a) (w 0x29e629a84ae94ef 0x29ee20880630829 0x104a53ec42d0229 0x16f424d43198632)) (q (w 0x29fe03084168b7b 0x1c82540c31d098a 0x113c2424a8394d6 0xe0e1c185d0950b) (w 0x120a216c42d10d1 0xb841a3486987a2 0xb942004a8787a2 0x208441b80189513)))) (q (q (q (w 0x11b40788318906f 0x1dae040876a8633 0x3c41898a87106d 0x394081483780f2) (w 0x2a2e234842e950f 0xd1a546c0890699 0xa4444d4a8f8102 0x2a4611085669137)) (q (w 0x412549c28f0b95 0x2440564a9581a6 0x4fc25243db87b6 0x2a660c284f6952f) (w 0x40a54dc30f0699 0xc8c2084a9d80f2 0x2a860b58192953f 0x28d252dc0db14b5))) (q (q (w 0x2a8e079825d02f6 0x2a962058129080d 0x2a1a553c3dd069d 0x30452d4a878182) (w 0x6c252dc2bf0586 0x422554c15d02f6 0x22fc1fd4aab80f2 0x2abe0728104955b)) (q (w 0x102c3b04ab18182 0xb0c16080e501e6 0x2ad615082bc9567 0x1a453486a30eb1) (w 0x1d741fd80c10206 0x2acc15f82c30b32 0x29a60448a828d47 0x1da2541c089069d)))))))) (q (q (q (q (q (q (q (w 0x1c8a534c6a314d2 0x29a45514ab7851e 0x29ac39082650212 0x1d9407986a30ed2) (w 0x29a419a87589547 0x1d6615f82c100d2 0x1c84534c2650211 0x1a8c3b4875914d6)) (q (w 0x1d640728a668eb3 0x25223accaa30ec2 0x93c36282951566 0x1bb452d849f027e) (w 0x1da416282bf0ee2 0x1d6439e82630d46 0x1b1602d8a3c8d47 0xaf223cc35f08f1))) (q (q (w 0x4223acc2a1042e 0xfc08547698112 0x299e23785e294b7 0x2fa4f2c47113c9) (w 0x19a431a4a6b821e 0xf3450b4669878a 0x1a1a50bc5f506b6 0x1e8c00c8013003a)) (q (w 0x33406b86869547 0x32c06886869567 0x2aee10585589573 0xffe01f83ff05e5) (w 0x2af61bd841d06b1 0x5ca263c54b098d 0x2afe25784b303fe 0x183a560c2671055)))) (q (q (q (w 0x2a2a561c0c3018a 0xf4400c4a8b887a 0x216c2f24ac5878e 0x2b2613e81d2958f) (w 0x28263f580131411 0x171a3afc75f0491 0x3cc2094acb8526 0x2b3e267882e959b)) (q (w 0x155a568c1df0b95 0x91a1dcc2150772 0xa7a568c29315a2 0x21ea569c1c30396) (w 0x198a56ac133026e 0xf9c49e46638cb2 0x2b66110898895af 0x19ca56dc17b04b1))) (q (q (w 0x79c0d54add81d6 0x4d417e84b295bf 0x167437a4ae18272 0x1624572c3e715c7) (w 0x2b9e09b81390b56 0xbd45738a3d0df1 0x2b9e09c81350966 0x1c144938ae50df1)) (q (w 0x4e409b858915ce 0x241a572c2630b56 0x10c440f4927924e 0x151c33a861295cf) (w 0x12c4259839d00e2 0x157426987050322 0x4cc0048005026a 0x1619481b90272))))) (q (q (q (q (w 0x2b940028ad90e21 0x262378acc800b 0x1c04388850b1329 0x1437084e709da) (w 0x166c5278700800b 0x1437881390266 0x4cc527400595c6 0x165c38b41b98272)) (q (w 0x165437a4005800a 0x26560778adc8ceb 0x5dc56ec2950d79 0x56c03f824f0362) (w 0x1c2c098899501ae 0x2b224cac261000a 0x1fc12781b503ce 0x2b26385813102b6))) (q (q (w 0x1c2c0988add049d 0x2b7613089951292 0x5540e98281017d 0x4c4564867315ba) (w 0x96c4a480050e16 0x9844ca825d02f2 0x33406b86728263 0x265412e81790262)) (q (w 0xaac438413184c2 0x1164204467388ca 0x2734378470b8bd6 0x26561f180aa90e3) (w 0x1a408080d30d79 0x1b8409981350322 0x21c24e6c2630262 0x4d42588ae10a6a)))) (q (q (q (w 0x17d437e48718272 0x21c4382854b0ae6 0x19cc388869b0e36 0x127428482170442) (w 0x166c07987010df2 0x4e409989cd01ca 0x4c43708989000a 0x4c64198408800b)) (q (w 0xbd418889590e09 0x152c2f24133826a 0x1a6e28c85c4826b 0x1c6e26083b10641) (w 0x20ce07780770201 0x160028ad50dc9 0x2382372c2f511a5 0xbd456748718a96))) (q (q (w 0x1c040dc86f09313 0x27362fc85931082 0x217a35ec44f0d79 0xaac2ed4ac9850a) (w 0x14f456ec46115ab 0x10e433585b70c76 0xfe41fd841f06ea 0x1c4438486e9037a)) (q (w 0x4dc2c486bd139a 0x1438b83e70272 0xe3c0fa8530826f 0x2b3c267871a8273) (w 0x6e4382870102f6 0x20cc46786f115c2 0x30456c86e104ca 0x1af44e68711026e)))))) (q (q (q (q (q (w 0x1bf400287170806 0x6f606088e6826f 0x1438b81370ce9 0x14c60448102826f) (w 0x21c21d4c3a90915 0xb2c1a545b789a2 0x1af623784848ceb 0x1be40dc81330de1)) (q (w 0x1be40798417026e 0x1bd42c98701026e 0xa144c541338b2a 0x6e60768830826f) (w 0x179a1c1c44b0705 0xf8c24446e18542 0x1bc61eb848a8dd3 0x4cc38b46f58896))) (q (q (w 0x16644cf4005800a 0xb1432f41338802 0x196e162865a8cbf 0xffa162c2c5091d) (w 0x17b409a43ff870a 0x1be606d8ab2891f 0x20ca37ec4fd1579 0x10d44da470184ca)) (q (w 0x1c2600a8a3e8e0b 0x1472388c367142d 0x75c4e8451d89fa 0xe9623083a48e2f) (w 0x26da419c37113bd 0x10d44f5487186e2 0xe961df83a491cf 0x262e1a5803f10a5)))) (q (q (q (w 0x1baa447c48d111d 0x267e391889f026e 0x174409cc1390241 0x154c23885e2936b) (w 0x27360a6824a936f 0x291a4e8c3e7113d 0x17bc2f149df800a 0x285e2fa8a5e93d7)) (q (w 0x1234523c2fd095d 0x27663e989d894bf 0x26d2559c46f0dd1 0x1240b94abd889e) (w 0x1dc0bc81b095b3 0x5400680e295c3 0x10d445183f681c7 0x171c01588869147))) (q (q (w 0x221e00283f907ee 0x31a571c1ff0a91 0x2b9600286010c36 0x28ea0ebc1d702a5) (w 0x15542614a3b81ae 0x2bae24687c095d3 0x2482576c0eb0d2d 0x141c47a488b9116)) (q (w 0x2bbe132886c91eb 0x159a1d4c3a90909 0x2932578c1f703fe 0x11c42434a4d8afe) (w 0x76c28e4af3878e 0x211a57ac5630ace 0x127c24e83770a1e 0xc4447c4af7800a))))) (q (q (q (q (w 0x3403a8a1295f3 0x16c422d85d480eb 0x2bee32b83089427 0x2bf6241843107f1) (w 0x1422d8461108d 0x150e002854295ff 0x260a3b1c0050ec5 0x143004983800a)) (q (w 0x2e002800a8c03 0x2212302c0050c09 0x143074885800a 0x181e00286068c1f) (w 0x18fa306c0050c19 0x14320463f800a 0x18f6002863c8c83 0x702305c0050c15))) (q (q (w 0x144af41c1800a 0x26fe00289be92bf 0x211a4fec00513f9 0x144f84847800a) (w 0x271600289c493e3 0x2b0a3afc0050ebd 0x10a423b4005800a 0x14f42a087e08853)) (q (w 0x32c068877888ef 0x2c06306863e9587 0x26e4306863502e5 0xc042594b038162) (w 0x2c160798aee8603 0x2c1e3d781470e51 0x7c60f881e50ae9 0x2c2624685370961)))) (q (q (q (w 0x18b2309c6010c25 0x422585c1510c1a 0x18cc0b94b0d8106 0x107c33141738c7a) (w 0x1de2331c589137e 0x29643b989bf9092 0x4c00c8696961f 0xd62588c7c5003a)) (q (w 0xcc0d64b138c1e 0x7cc09040338366 0x98c4a441ad83ea 0x18ec335843683e7) (w 0x9240148b0a886f 0xe5c2b14949848e 0x101a585c53d0baa 0x196a58ac46105ee))) (q (q (w 0x2c5e17e82ff000a 0x17aa58cc0b115c9 0xb345894b1b90b6 0xb9c06c8400963b) (w 0x2c860bd84c8963f 0x21405e80990231 0x291408581050c8e 0x71c06086d7123e)) (q (w 0xf742b84b2386c2 0xc82592c5050a0e 0x12943e94b2780b6 0x2cae26584c09653) (w 0x1322596c1470329 0x2cbe283818111fe 0x2cc632e86550611 0x972599c0d30dad))))))) (q (q (q (q (q (q (w 0x16543f94b3581e6 0x42405c810a966f 0x3ac07786469673 0x2cf62d588169677) (w 0x175c403845f0a85 0xdcc33283c2967f 0x4c42b38a1308c2 0x1dc427d853712a2)) (q (w 0x2a7e53d8a9e8263 0x16a25a0c513108d 0x292c12d44e389c6 0x3640854a4b84b2) (w 0x2bee3078afa9687 0x1d3a5a2c1470e9d 0x2cec12d4b4792f2 0x242603089089693))) (q (q (w 0x71c26984db0461 0x33c0834b4b839a 0xf7c1194b4d81da 0xaac15e4b4f869a) (w 0x1d3c5a9c28f16a3 0x16743d14b55842e 0x2d525acc3e716af 0x1fdc2fc87f304c6)) (q (w 0x14141f185710bea 0x7340e3822f0462 0x3cc0844b558a0e 0x2d760c9806916b7) (w 0x2d545ae895d0f69 0x1ccc10b84c102d6 0x17d43fb85f90fe6 0x141c28283e30ae2)))) (q (q (q (w 0x7340e3822f0462 0xb2c1688b2896ab 0x2d543e24b298a0a 0x34406582c896ab) (w 0x2cb43a74b5d8206 0x2d74034892704c6 0x85c38780f30dae 0x8c426587d30e66)) (q (w 0xc745aa81cd038e 0x1b5c44688c096bf 0x8bc1b388fb0c8e 0x2d7c26481810ade) (w 0x7340e382310a0e 0x2d5c3a7456f96aa 0x65419a814705a2 0x2cda5afc7d30e66))) (q (q (w 0x11945034b37851e 0x91c2c3840708b2 0x281e2ce874f166e 0xdc420e83971625) (w 0x101c20583330162 0xf9c16883fb07ee 0x281a5b0c77109f6 0x2d843d1859d168a)) (q (w 0xc840228b5f00da 0x1ccc10b836705ea 0x281e3da87d30f1e 0x2b945afc0b513a5) (w 0x165c14287f313aa 0xfec1fb80c1049e 0x98c2ce87a305a2 0x51c035874f16b2))))) (q (q (q (q (w 0x63c0c9813f004a 0x1ed450384c902d6 0x85c3b885070ade 0x2d2c3c7856d0e66) (w 0x8c45aa84cb0fa6 0x17922b7c1cd038e 0x141c4ba4a07956a 0x1d3c599824e92eb)) (q (w 0x23545978320956b 0x25d42648b4b034e 0x15bc1b3850702f6 0x6a40d38108965f) (w 0x2cbc2b78a2712ea 0x2c862838b208353 0x2d2c4ba4b2f8ade 0x6a62b78b2f0352))) (q (q (w 0x4c22b7c8e5169d 0x15f452384af080a 0x1fac29b88170bb6 0x1f7c10b86b3045a) (w 0x164c3f941318352 0x9624bac28f080b 0x18c19341a38346 0xbb41a68103165f)) (q (w 0x204404680a30106 0x30421886d70242 0x1fcc14f88611156 0x16642c982cb0f46) (w 0xaf415081a3094a 0x7440e3840312ea 0x85c282836706c2 0x17f25a5c1a9047a)))) (q (q (q (w 0x122c1168b4f88de 0x48440880a30906 0x10c406086d70f8a 0x1fcc14f88ab1302) (w 0x16642c982cb0f46 0xaf415081a3094a 0x85c28281d1038e 0x2d2c3da8975047a)) (q (w 0xaa440b40a38b42 0x19ac3fb87eb0c16 0x1f1421c85ef0bf2 0xfa4218837b0ba2) (w 0x9141fd83fd0afe 0x141427d849f0936 0xa140d487df091a 0xa3c3f98287051a))) (q (q (w 0xd3a0d1cb370f46 0x17e411983df010e 0x7340e3844f0ba2 0xb443c787c50a0a) (w 0x1fcc3d181a30596 0xa141478b370dae 0x17aa043c0a30fa6 0x1fda0d1c50708de)) (q (w 0xa843e281a30556 0x21e10b8087057a 0x24842bf81270811 0x1fac22c87f3051e) (w 0x17942fa85eb0bde 0x141c15082ab0fee 0x17bc09887f692eb 0x1b5c3f9844f0ba2)))))) (q (q (q (q (q (w 0x25d415e8285051e 0x1f14098c2170a0a 0x28c3e980870f6a 0xd64073860e810f) (w 0x25d613082588147 0x1d66043874f0eb2 0x2cea5a5c59b0fa5 0x1b5c130825d01ba)) (q (w 0x21c3ac82850e9e 0x7740f0849c810f 0x1d662838a6683c3 0x1f14533c5f311b1) (w 0x1fca5aac0870fde 0x7345014b618b16 0x1fbc1378a0383a2 0xd32043cb55010e))) (q (q (w 0x16443a74b55810a 0x8d411b898296c7 0x1f4c2ce8b4496cb 0xb2c59484a50f46) (w 0x14140ca8335027e 0x12944ac87d29653 0x2d16282813f0312 0x98c3a7828f0499)) (q (w 0x1f4c2cc82ec96cf 0x6245a28959007e 0x42408180c116ce 0x85c1b08b2900d2) (w 0x2ca63c781a90fbe 0x104c5a2c4591191 0x2ca60798b2905ea 0x2ca45b3c8c50f69)))) (q (q (q (w 0x15c42fc87f30b56 0x1f14283850507c6 0x7340e3822f0462 0xb1a594c0870e66) (w 0xd1403e88fb1416 0x282e15a825e80fb 0x2da60e881cd01ea 0xd9c0e680a1014d)) (q (w 0x8bc1f1833d0076 0x191c0e681c70462 0x2da432388930626 0x174c387807d0626) (w 0x8c411783e31652 0x21c3e281cd038e 0x17e43f985ab16ce 0x141c3e283e30ae2))) (q (q (w 0x71c118822f0a0a 0x223a01dc087039a 0x17d42b8407d85a2 0x1f14282850707c6) (w 0x8bc118803b0fee 0xee0e681c7010e 0x170a043c61300e1 0xb64309c5ad0866)) (q (w 0xf0c333864b0c86 0x15a4016836f143a 0x1dc427d849d0936 0x6a43ef848d042e) (w 0xca427387d30a16 0xa8412c42d98fe6 0x166c3a7828f057a 0x1fcc0d382d909e2))))) (q (q (q (q (w 0x15b42f787eb0462 0x85c0e681c70be6 0xb663e2803b0352 0x85c283828f140d) (w 0x10162cd874f080a 0x141c4f744fb85b2 0x202454383f88c97 0x112436b470f87ce)) (q (w 0x10c422c870f0f46 0x1ed404288410dd2 0x8bc11884f70eb2 0x16840d481cd038e) (w 0xa141478ab48e1f 0x6943258217057a 0xb6401d870f034e 0x1d3a0d2c4fb0f8a))) (q (q (w 0xec38785970262 0x1f1416c87590f6a 0x6943f984fb0fa6 0x69617e88968263) (w 0x13bc2c7878f0f46 0x1e8a27dc1a90fbe 0x1ed417e858f112e 0x13ec118855d121e)) (q (w 0x4c43f785e308b2 0x1f1416c87590f6a 0x1f7c0e68507038e 0x97a01dc03b0352) (w 0xb6615a813181e6 0x13ee20b8a330205 0x63a387c03b1405 0x98c38747599306)))) (q (q (q (w 0x7440e682b48e1f 0x2cdc5a848938076 0x85c4a088978f46 0x97a01dc03b0fee) (w 0x1c3c3a7803b1126 0x1c3e23788d48077 0x67602c819d0305 0x28f2449c06514fd)) (q (w 0xec1b388930646 0x16643e949ef8352 0xec0b5895b1407 0x27bc3da81a90fbe) (w 0x16743a749ef8f1e 0xb2c17287d3111e 0x8bc1f0819d068e 0x60c03281c70462))) (q (q (w 0x1ccc01d81cd13de 0x15ba172c1a90fbe 0x5ac0e3895905ea 0x67c4f781cd033a) (w 0x1f4c0d487df0076 0xb963e282e50b32 0x239411780750305 0x71c248895905ea)) (q (w 0x6740b587df06c2 0xb940e681a90076 0xa7c591456f87ba 0x160c0cd8b4b07f6) (w 0xbd403284b30306 0x2a9c1a685f90596 0x15bc3e984df164a 0x5ac0e881c707ba))))))))) (q (q (q (q (q (q (q (q (w 0x1f7c0e6803b033a 0x27be17287a30352 0x1292503c0650645 0x122a0cbc19f032e) (w 0x40c04d84a50ada 0x8bc0c783e3027e 0x17417681970e66 0xd840e3800d00c2)) (q (w 0x6740b582170a0a 0xb940e681a90076 0x1b5c218812080bb 0x1fcc14785ab0b8e) (w 0x1d3c14f82ed007e 0x2d2c0cb88110b26 0x1f4c02e8183045a 0xd840e881cd038e))) (q (q (w 0xb940d4803b0a0a 0x28f43da405d93de 0x1e3c503805d12b6 0x6a43ef836713de) (w 0xfda02ec03b02d6 0xb2c22c85fd11ba 0xef40cb88ef0b26 0x159c3e9857d0b06)) (q (w 0x8c429b894b0962 0x7340e3805d0fd6 0xec0b582170a0a 0x1e8c0d487df0b42) (w 0x101202ec5d305ca 0x71c0c282310bea 0x18602e87f7039a 0xf9c1fd80c10215)))) (q (q (q (w 0x1e8c0d481cd033a 0x65c165819b05ca 0x141401d80610e66 0xaf415081a280c3) (w 0x1fcc030828f0f6a 0x85c5a5874f0b26 0x1863e9805d0fee 0x8c41ef819f0699)) (q (w 0x6740e3856f0466 0x1f7c4ac82f5039a 0x65e01d816b0352 0x1e3c17e80090f69) (w 0x1844ac82f5032e 0x6a43ef803b02d6 0x1763e2805d0fee 0x1b5a030c53b108d))) (q (q (w 0x2ce4323819781a2 0x7340d4819d0216 0xee01d819b02f2 0x1374487807d0fa5) (w 0x1743f781a90fbe 0x71c118855d0e66 0x1f120cec03b039a 0xec0e382310bf6)) (q (w 0x16a402e87ef039a 0x1743f7819d04d2 0xee02e87ef16c6 0x1fbc01d858f0f45) (w 0x113c36b403b80ba 0x6762d585c480bb 0xa3c4bc826f0e65 0x16442c6874f0fa6))))) (q (q (q (q (w 0xec2b987eb16c2 0x67e2d485050a0e 0xa3c2f9899d0fed 0x17ec3f585910e9e) (w 0x67c2c587f30f8a 0x67c2c687d2833f 0x68e3068634833f 0x13ac168888f0e65)) (q (w 0x1f7c0cf87eb121e 0x71e168849a8353 0x13bc3c7858f0f46 0x142c26c87df091a) (w 0x13943e9858b0fe6 0x1ccc0cf84eb0fd6 0x16440d4874e845f 0x1f4c2c787a309a2))) (q (q (w 0x67e0cf87eb09ba 0x211a0d4c28f16c5 0x2d1a119c50f0a1a 0x1f4c3f985910352) (w 0x8bc0cf858d0b16 0x6a6165892c833f 0x126a117c2d107f5 0x91a14fc49f1446)) (q (w 0x10cc4ff42e5846a 0xfb422d840686c3 0x182c33d436785fa 0x139630689f0880b) (w 0x127a2b6c6650789 0x25622b7c14905ae 0x278a2b9c171060e 0x20cc2b44665854a)))) (q (q (q (w 0xf7c24147ef8a1a 0x237611085689023 0x170a487c2210579 0x192a496c5ad083a) (w 0x98412d49e38bde 0x1234168899893df 0x29fe10f82bc9447 0x211a543c50713d5)) (q (w 0xdc42b44ab58436 0x2c9628585629647 0x2ca615482a50c7d 0x96a5a3c90b102d) (w 0x2d863da80f3056a 0x2d844ae85970fe5 0x174c0e881cd04c6 0x228e1f388a296c3))) (q (q (w 0x1f40b584c10fbd 0x141c3e984f9112a 0x1e3c2ae8733033e 0x22bc2c987d296c7) (w 0x1aca5b3c25f02d6 0x17e42bb8b6b87c6 0xec282850716db 0x175c1d086fc96df)) (q (w 0x160411b88b50c1e 0x2074430824b05ae 0x12408180c10d4a 0x22540a3819500d2) (w 0x2cdc3d185930fa6 0x1fac11082ab057a 0x1dc4132873316de 0x1fcc3e28b610e9e)))))) (q (q (q (q (q (w 0x191c06586d68ee3 0x1fca430c031020a 0x88444b4b3796de 0x9943b887331282) (w 0x2cdc3f58b610e9e 0x1cc35947718f8a 0x42a430c8610212 0x111c06c8401006a)) (q (w 0x21844a08b3b0f46 0x1dc63e287f30ee2 0x3cc5b4825116cd 0x2d8a128c2650e66) (w 0x1e8c08180810b26 0x8843238595032e 0x224c50541978e66 0x65c07981d1039a))) (q (q (w 0x1d3c2e9826504a2 0x2d220cbc0f316c2 0x7340cb8031056a 0x65e07985d303a2) (w 0x1faa0e8ca350211 0x1414283819716da 0x1fcc3b887b50076 0xd420041978f8a)) (q (w 0x120c5b585fc84a3 0x16e42e98b45090a 0x1d3c147881f0862 0x65c0cf87c516c2) (w 0x191e1ce8358832f 0x1acc2fa83e30971 0x64c0c182210fd6 0x14140e6806900b2)))) (q (q (q (w 0x736399816b0076 0x1e3c3ef8a231695 0x97225cc7eb0f46 0x19d20e6c107039a) (w 0x13cc24689990102 0x17d43ef87eb0972 0xbd412a85e30992 0x2024471870b08b2)) (q (w 0x3945ac850707e2 0x73459d859b0fa6 0x1fcc0cf8b3304c6 0x1e3a0cfcb570b2e) (w 0x2240b587df12b6 0x736083825d10da 0x1f4c0e688d71675 0x2ccc131819f0b36))) (q (q (w 0x67e3e281970fee 0x1414142805d0ba1 0x2dbc48787ea80bb 0xbf43b4878e839b) (w 0x1ccc1328b210fbe 0x101c17a805d039a 0x1e8c40483e701ca 0x278c543859508b2)) (q (w 0x49c385405d8bde 0xf9c28382bd0542 0x17d41f18576839b 0x141c11087eb0d66) (w 0x280a01dc03b0a0a 0x1e8c2fa87eb14ae 0xec15e81cd0c96 0x2c34359403b851e))))) (q (q (q (q (w 0x1b5c1328a591676 0x1743f9803b0e66 0x65c3fb87c50e9e 0x1c3c3da403b833e) (w 0x1f140cb87f70076 0x1762be84b08077 0xc020cbc0d9020d 0xb44416419f82e2)) (q (w 0x12e60628606839b 0x141632c81430c7d 0xc2402580510325 0xe841cb85668a0f) (w 0x19d60278b188c97 0x1a8c1f38809080e 0x1b5e2f785e68d67 0x8ec13c82750579))) (q (q (w 0xb544e583f684eb 0x6fc31c85888e17 0x165c3ec41bf8a06 0x25641ce85468c73) (w 0x26ac4de81871296 0x1cce4dd86810d16 0x10e23a7c39d1429 0x10e2322c6450cda)) (q (w 0x16b42e3477186aa 0x145c2e2478f8866 0x8ee13c823a8f47 0x6440ca81f702e9) (w 0x1ed6028819084f3 0x1a6a3e2c66b0871 0x211c33d869b8b5e 0x17123e9c4330c76)))) (q (q (q (w 0x6dc0ba47df8b5e 0x9e40eb81530326 0x18ec3e987c4836f 0x1a6e144869a8fd7) (w 0x1834318862d036d 0x75c0c947f38c0a 0xcb44ef41d78322 0x140c30147f7804e)) (q (w 0x12b42ed482d89fa 0xd5e1ab8438895b 0x28544e3839d108d 0x52c12648618582) (w 0x107c3234893851a 0x183459485d90bb6 0x201c10088608c8f 0x107c4624861942a))) (q (q (w 0x1e8e14887a2912f 0x2b7246bc6a30c89 0xc2246bc8d7073a 0x183c32a80b71366) (w 0x16ac1ce83590cba 0x225c46b804f142a 0x101c1fc83750d46 0xfec16882d71012)) (q (w 0x884399489787ce 0x2dc306860f04ea 0x9e213ac48d0b12 0x18dc30c849700e2) (w 0xc2405b86570b12 0x13c351827515f6 0x107c2198375080e 0xb5c40483e706aa))))))) (q (q (q (q (q (q (w 0x61c4a5427585a2 0x97409e895486ab 0xd12399c03b04c6 0x2a5246bc4d307ba) (w 0x18043e248e384c6 0x13c1ba86a301ce 0xb5c40483e7080e 0x225c1fc83fb04ea)) (q (w 0x2a443a847c587ce 0xc0c3a588d71283 0x28c17a8395073a 0xc0c05149999142) (w 0x235c3fe40a3809e 0x1244165896b0fce 0x26ce14c897c9357 0x1b24131873301a6))) (q (q (w 0x272e2fa88408e67 0x1ccc4e588e30db1 0xe541ce8a911356 0x39435180a31662) (w 0x13c17a83750862 0x101c16882d70922 0x1a8c4cc880907ce 0x101c02783750596)) (q (w 0xb5c248880907ce 0x152c25f473384ea 0x2c9451287c691c7 0x2cc43e08395073a) (w 0x1ccc3c387cd0146 0x1a8c44b82750f8a 0x13c17a83f906ea 0xb4416b8809080e)))) (q (q (q (w 0x6fa051c3e707f6 0x14042c480b70016 0x1a8c16b80a30a06 0xf9c203804f07f6) (w 0x18cc0db400b9012 0x28e31d865d0c4a 0x196c3128637036d 0x39c4ef41bf858a)) (q (w 0x9d61ba86a3009e 0x6fc2c4841f0145 0xcb417e87f3016e 0xf9c051c27505ee) (w 0x6fe02783750d46 0x1d2213ac26304b9 0x9d2312c7550b26 0x18940c8816b01ca))) (q (q (w 0x20240df8027005a 0x1faa0dfc3e7080e 0x196e21988470512 0x702399c2890fbd) (w 0x9e431886770d36 0x874110865b0606 0xb40ca819103ee 0xf9c0518375004e)) (q (w 0x2c4a051c04f06ea 0x6fa33bc2d305ee 0xfe41fd86a30146 0x2c40483e7080e) (w 0x6fe11089868147 0x1d3434dc59b0fa1 0x2e00580a30f8b 0x211a051c60f0c8d))))) (q (q (q (q (w 0x1312323c30302de 0xa40ca47eb8302 0xaac25648978046 0x87431e863304f2) (w 0xa444b81910432 0x272458c804f0046 0x13c00586a3138e 0x12b640483e7080e)) (q (w 0xce24ccc16b04e9 0x6424d5c2f70ada 0x1acc01180291332 0x16220c8c80901ca) (w 0x158a4ccc5030a02 0x9324e5c395073a 0x22d24f1c141051a 0x92c1268195056e))) (q (q (w 0x18f2501c027005a 0x914146818f03fe 0x27c415582bd0bb6 0x31406186070c1a) (w 0x280c0514a0b8d46 0x28e1fd89e306ea 0x7660a081d90499 0x7660ec81f90c79)) (q (w 0x17641ce85b106b1 0x7843fb41f98bb6 0x92c12681950b0a 0x7e4157863d0282) (w 0x7e20ecc9c903b2 0xabe10c82b70c82 0x176c2d8839d0c89 0x5d40c942b78bb2)))) (q (q (q (w 0x18cc16d832d05fa 0xaa4594863d0ca2 0x51c157c2af056e 0x28c11b824b0492) (w 0x13c35189c913c6 0x271c2dc8809080e 0xf9c1fc83fb06ea 0x1fdc00180a28fef)) (q (w 0x101c02786a307f2 0xe4e3880907ce 0x16223fbc9c91415 0xb3433b8b170b62) (w 0x280e06183e705a2 0x12b44e387f70005 0x20241f38407009e 0xac16887f28007))) (q (q (w 0xf7426f83448fe7 0xfec1ba81d8868b 0x13c307860707f2 0x1a8c40483e7080e) (w 0x1bac09b872283b3 0x14fc2ed413787ee 0xcb417e82789417 0x13c4e482ae950f)) (q (w 0xfec1ba8809080e 0x9244e383e707f2 0x10cc1458860855f 0x76411b8249055e) (w 0x1a8c0a281470282 0xfe41fd8375080e 0x28a0ecc9c707ce 0x271c0ec824b046e)))))) (q (q (q (q (q (w 0x2024203804f0d46 0x1fc2051c3e707f2 0x13c3fb84ff142a 0x20241f384070146) (w 0x1962001c4ad0006 0x22d42ea823b073a 0x1762051c9c70b02 0x238a0ecc5b304e6)) (q (w 0xa9c15e423b8996 0x8fc31e89f104e7 0x197c20f8589046a 0x18344ef82fd0cee) (w 0xf9c0a281470c0e 0xabe02783750d46 0x2a1c256c0870329 0x1814306863113e2))) (q (q (w 0x6522d9c04f0d46 0x8d42d980270576 0x278c157824b049a 0xf9c20383f907f6) (w 0xbdc16d42af9012 0x19ac336863b0c9e 0x197a15dc3750872 0x193e17b82fd0cb2)) (q (w 0x222432483030589 0x16fc2c4864f05b6 0xaba15dc3750576 0x1fc2157c80901ce) (w 0x164c162c99b051e 0xabc27e86a50fa2 0x21c0c9400b8016 0xabe351860d13e2)))) (q (q (q (w 0x12ac15782a304f5 0x10842c48b170cbe 0x30c30683e7083e 0x90c0a380c50d46) (w 0x260c1574649848a 0x107c33042af8d46 0x193e1238589050e 0x19721abc35306ad)) (q (w 0x1b42335c4350866 0x1b22336c7bf089e 0xaba3fbc787089e 0x8d412089f103c6) (w 0x1d620f1c6a30c1a 0xb92430c28d050e 0xa9c31e42e58516 0xcb43f948e38546))) (q (q (w 0x63419c47f385fa 0x238c21c82bd06e2 0x19c40a082450c92 0x271e1fa86a3000a) (w 0x63c15e82a702e9 0x2a5611a824113e2 0x141f389c70c9e 0xd5c58b82fd0d46)) (q (w 0x193e35180050ce2 0x271e2a3805d04f5 0x8644f8812315f6 0x10e415e8351030e) (w 0x90c122864911c6 0x31430686070282 0x19c41ab868b0162 0x192602786a3000a))))) (q (q (q (q (w 0x12b23b8c3510ee1 0x8d413d44ad8d46 0x8744f888e3050e 0x181c20f8421095a) (w 0x1d62210c6a30c1a 0x91c146828713e2 0x10e41be837b03c6 0x2bec1ab860d0842)) (q (w 0x243a1bec6a30ee2 0x504122864911c6 0x181c1ab864f06fa 0x18c400286710c1a) (w 0x2c402780c50c0a 0x1f7c4f843578d46 0x266c4718519057a 0x2a5412344218b72))) (q (q (w 0xc0c54884210282 0x266c1ac8395073a 0x16e4147878f086a 0x1a04306860706ae) (w 0x3143028631000a 0xd5e35180b1009e 0x18f41978af1115d 0xa34143837d0a36)) (q (w 0x1c8c4e18279051e 0x51c4f086eb111e 0x19c430383f506ae 0x181431880050d02) (w 0x1a8c058804f018a 0x16d44f882bc86af 0x26642c4867711c6 0x2a1c0a08243048a)))) (q (q (q (w 0x181c1f38b17059a 0x31430286310c1a 0x88409189c686fb 0xabc15e81bb030e) (w 0x504121824511c6 0x6ee35180b10c0e 0x91c157c2870b65 0xde457d81bb03c6)) (q (w 0x277c1a8835306ee 0x1a2c05880c506fa 0x6ee02786a3000a 0x91c11a89f10959) (w 0x51c44f89b1055e 0xf9c1ab83f70376 0x2c402780c50c1a 0x48c13d41bb8d46))) (q (q (w 0xc0dd4123824e 0x20241f384070016 0x8841b886688007 0xa444b833904f2) (w 0x1fcc1fb86b30046 0x1a8c1f382f705fa 0x1d0443c86a08377 0x39406081bb0322)) (q (w 0x101c027800b0162 0xe001880907ce 0xbf41ac863702e9 0xdd44ef400b85ee) (w 0x19820c8c3f907f6 0x19d20ddc41f04ee 0x20241fb84070056 0x19120f1c6a307ce)))))))) (q (q (q (q (q (q (q (w 0x1f1a13bc7d108c6 0x9da157c5ef0bda 0x285c35c42778b26 0x9dc3e587fb06a7) (w 0x108c21884590d46 0xf9c1fd83f906ea 0xd5e19b82da84ef 0xde640185930fb5)) (q (w 0xa5c2e8427784ee 0x27ac24385510ad6 0x1c0c3ea86d10cda 0xdf601d82af0f7e) (w 0x10863e1844f0da9 0x12b616682ff0ced 0xf9c22e81290816 0x164c1be45b38186))) (q (q (w 0xd4a2dac45906fb 0x1e542d983f70862 0x11641f385f514aa 0xd4e3fd87cb0fe2) (w 0xc13b86a30b6a 0x19bc3b8427786f2 0x270c28d89a70cfe 0xfe4352842313c6)) (q (w 0x21021bcc14707ce 0x12c3da451b889e 0x142dac0e90816 0xf9c231845d06b2) (w 0x4dc327c2d50c93 0x26c435183e7055e 0xc1bc8353028e 0x146c4b543538d46)))) (q (q (q (w 0x1f3424885f9026e 0xd4c40187fd0dbe 0x1aba09bc3e704ee 0x119400142778b26) (w 0x4b415e4137826e 0xde61ba864486a7 0x6fc1fc83fb0846 0x15a2330c2210c96)) (q (w 0x16cc444836f06ee 0x19a622e80c50c96 0x19b6322837b1645 0xf9c22e866907ee) (w 0x107433646698c96 0x1a8c334466d8c96 0xf9c0df86610442 0x4de09b80030d46))) (q (q (w 0x12c20dfc0e90815 0x4f412c46619306 0x19d611b860e8cdf 0x1a9412582d70dfa) (w 0x118c0a383f907f6 0x193a33bc6a307ce 0x16d435186771362 0x10e2327c3e7028e)) (q (w 0x193c1fb89c3083a 0x16d433b80050ce2 0x1a8c1f38137028e 0x192c28c41378006) (w 0x86433d843986b2 0x278c3b186010c1e 0x92411b824d028a 0x1ac4f88a048c03))))) (q (q (q (q (w 0x192e4448659108e 0x64c33d82190c15 0x2a44023804d0a32 0xe6c1cb83a10816) (w 0x1714300864b8c96 0x266c0a28581046a 0xa3c4f1824d0492 0x62410146018b72)) (q (w 0x10d43004203831a 0x1a8c1fc83fb0846 0xddc324460187ce 0x16041fa85c909fa) (w 0x172635182430482 0x193e21a86a30c91 0x9042e483f71336 0x18041f385b90486))) (q (q (w 0x172c1bb84388483 0x26844f8878f15a2 0x1a041f38999051e 0x17262a58b2a8873) (w 0x1a8c002860d0871 0xfd412080c3018a 0xddc32544398c02 0xf9c4d0878f0b96)) (q (w 0x3142d988888c97 0x504122864a8ce3 0x26641fa84390b6a 0x180406283e70482) (w 0x10e63518003026e 0x1a8c002846306b1 0x86411087d28c97 0x118c33dc353086a)))) (q (q (q (w 0x9141f389990d46 0x10e41fb864f0282 0xc30082411332 0x19da120c3e7026e) (w 0x1c144d885b50c92 0x1a8c1f38241028e 0x19aa09bc1370006 0xcb40db424188c6)) (q (w 0x2dc196c40b127a 0x1d4221cc2db0c1e 0x3bc34b4345868a 0x1d1c2fc87508c03) (w 0x6fe17f81be8c93 0x18b2327c0011112 0xcdc0eb82db0ca2 0xe5c2058047009a))) (q (q (w 0x102a16dc0010736 0xbfc03581d7009a 0xb6c32c88890c5a 0x3bc34642db8002) (w 0x19fe2cd87d88cef 0xb6c58946818eaa 0x18e2345c45d08c6 0xcb231cc6810b26)) (q (w 0x2224058862d0c6a 0xac345896705b6 0x1892196c45d08c6 0x1efa31cc1370c72) (w 0xec0e946b38b26 0x1bf601d881483a7 0xa5214bc03b052d 0xec44c42958076)))))) (q (q (q (q (q (w 0x1dc601d885a8eb3 0x21523dac03b12a9 0xec00947d38076 0x6601d80188027) (w 0x1df200ec03b0039 0xec4f4477d8076 0x205601d89fa8fe7 0x2b1a41bc03b106d)) (q (w 0xec56248558076 0xee01d8b1a90b7 0x54a2a4c1fb0a91 0x180244cc61f0c56) (w 0x11c0eb460181d6 0x1c1a026c40b009a 0x1c0c38e87130b92 0xe6c02641d7827a))) (q (q (w 0x186c30f863b0c56 0x1c00080c70f8a 0x2c4063404d8d46 0xd644448623127a) (w 0x295230fc02b0d46 0x4c363462b8bea 0x26662cd86d092ab 0x271e35180e91631)) (q (w 0x18dc30c8071036d 0xc2432986570c4e 0x16d444c80c6836f 0x291433e4309800e) (w 0x98c2cd8789123e 0x1d2230cc0c11332 0x18644a78747068a 0x6dc05784a711ba)))) (q (q (q (w 0x102c17a830915ca 0xddc2e58291138e 0xc196836f059a 0xac16586a3026e) (w 0x118c1f3818507ee 0xd4a0dbc1850006 0x197a184c67b043a 0x54c2c4818f0956)) (q (w 0xa2414885bf13e2 0x19ac32c86290612 0x2c6405a840b0736 0x1a8c09b83e715ca) (w 0x10d40c28003083a 0x884231865a82a7 0x225c196c219043a 0x107421a804d02a6))) (q (q (w 0x4dc00183e7036e 0x4dc3e281850d46 0xaec205404d830a 0x18d4073864d0872) (w 0x1a2c32e83590c5a 0x1a8c16d846312ce 0x54c231830882a7 0x108c1fd86a3026e)) (q (w 0x1341fc84350006 0x6520a9c18507ce 0xfec0168027065a 0xc02683f9086a) (w 0x54c1f381850d46 0x18e40c281370f8a 0x11c205404d830a 0x24042e541538326))))) (q (q (q (q (w 0x26ec0c741b792fe 0x2cc442382bb8c8e 0x16d458c840b0736 0x172c2d784990a2e) (w 0x4dc001878f0b8e 0x227c38281850d46 0x1341f383f705ae 0x162405a8ae485b7)) (q (w 0x24b424c84930b6a 0x15a2184c6a3084a 0x9e2196c193065e 0x8c014856f091a) (w 0x18fa1a2c0c70002 0x145c2c482390576 0x8e6246849d0b76 0x185c4f880710325))) (q (q (w 0x2cc4323865d0cb2 0x2c4205839b00e3 0x54a15dc6a3000e 0x182c4f8839b02da) (w 0x2b9430d86210c76 0xc2415d86a3018e 0x268416d82d70522 0xf9c40e889f07ee)) (q (w 0x13438281370006 0x251c01d4153830a 0x34c1278299052a 0x1d1c3e686cf04c6) (w 0x1a8c038416d8dfe 0x8e40a184990e66 0x1964073840b1662 0x118c003841d0d46)))) (q (q (q (w 0x614382800307ce 0x13416882d702a6 0x141c39989f080e3 0x15cc2da840b0932) (w 0x196432a860701d2 0xb4403884630cba 0x1c1435183e705ae 0xc0a9841d009a)) (q (w 0x274c24d4071830a 0x2a11cc48d0472 0x2e0c782bd03fa 0x2c4f8812d04f5) (w 0x196425085bb0b82 0x2e20e839b1662 0x624101832d0a89 0x26ac57185648313))) (q (q (w 0xa9c09581890326 0x2754144884713e2 0x2cc4005814313a6 0xe6c32c86890472) (w 0x2c405a80b30816 0xd12005c41d000e 0x904059c61d0c66 0xf9c03883fb0016)) (q (w 0x13438286a3026e 0x11940c2800302a6 0x1b52005c1850006 0x98c09f82851262) (w 0x2c3a689b11336 0x16e40268185026e 0x2bc48f868c8017 0x1d5413180b30dba))))))) (q (q (q (q (q (q (w 0x235c11087fa80e3 0x1f9420582f50a0e 0x1c2059c57301d2 0x118c22e865d148a) (w 0xc3aa82630f2a 0x227c00586a3026e 0xfdc16a83f90182 0x1c602683e7030a)) (q (w 0xf744a040b58b2e 0x27ac29a8489077a 0x1d1c3ab87410bde 0x116409b8071016a) (w 0xf9c0c2889f0006 0x6140018465009a 0x414075868c80e3 0x1e5452286dd123e))) (q (q (w 0x1fea05ac0c10016 0x63435c8a170fde 0x19144e188330672 0x116435183f5016a) (w 0x1f2c20e8431009a 0x61400184630016 0xd2c25388f0816b 0x20417a8b31068e)) (q (w 0x2bc073868d0816 0x23c20a9c65d0c0e 0x214c13a83470302 0x34077807911fe) (w 0x197432a80b302a6 0xb5c16882d512c6 0x118c05a83fb0596 0xfc43e5880304c6)))) (q (q (q (w 0x124435185a107ce 0x2c038841d009a 0x1212059c1850006 0x165c05940b58bde) (w 0x2a4447e874a8167 0x14d43858833091a 0x1d5c23189eb0c8a 0xf9c05987470eaa)) (q (w 0x13422c86a3026e 0xc038841d0016 0x6140018465030a 0x13600e868c8007) (w 0x4c00e80190d29 0x4dc2cb874c80e3 0x2c00187f1030a 0x2e28581b68007))) (q (q (w 0x2ce1cd83970665 0x4de04484ed154d 0x22447286e5020d 0x7400c895482a7) (w 0x6de2cd87028313 0x80e009801d0cf1 0x164c4f5856b1369 0x2afa11cc4870ba2)) (q (w 0x23402142419372 0xb6e24c81508577 0x1a9a184c581048d 0x18ac39a432d8106) (w 0xd1644f800b0e4a 0x13600980190099 0x1cac1a2859b0e59 0x116400183e70e76))))) (q (q (q (q (w 0xd16131881d0182 0x5541b480ef0f69 0x181c0b680af02b6 0xf243e08b11060e) (w 0x13b41a487d307a6 0x1bfc3c387c70112 0x8f41fb82cb134a 0xbd41f3889f04c6)) (q (w 0x440af88148693 0x1b2405787010d06 0x17d411e80c1018e 0x188c1a488cf0f22) (w 0x11641cd83590cba 0xd141fb802b134a 0x98c00583e7113e 0x1f821a4c81d0182))) (q (q (w 0x25643e0878b02a6 0x394436827502d6 0x227c1a283490816 0x304131800b07ce) (w 0x54c3fe4349903a 0x2c1a487cd0f2e 0x207406083e7113e 0x1dc2005c34504c6)) (q (w 0x5ec33e825902be 0x266430f87cf0e02 0x19743278607015e 0x2c0db87db08c6) (w 0x269406083450b36 0x20741f383f70056 0x1e22005c263047a 0xb342cd872d119e)))) (q (q (q (w 0x304001800b05aa 0x98c1f383f7103a 0xc242e3400b88ba 0x2a4c1478499015f) (w 0x22820afc71f02a7 0x9940a98491119e 0xcdc392415382be 0x1294023872f099a)) (q (w 0xe8409f840b095e 0x19c4123839b072e 0x1e3c32585810afa 0xa3c28483770b8e) (w 0x269438f872d1526 0xfdc00581530596 0xc40e80c107ce 0x102c4c4874a82bf))) (q (q (w 0x193c30380b10c3e 0x1d2401583e70cba 0xb344678740868b 0x2694231845d068a) (w 0xf9c1fb800b02a6 0x994001881d0182 0x19441ab415f82be 0x544205862d008e)) (q (w 0x2b44123839b072e 0x1e3c32585810ce2 0x2a4c14783770b8e 0xac005815302be) (w 0x207406083f7134a 0x2072005c00307ce 0x1ce44b188cf0182 0x2392023c2630006)))))) (q (q (q (q (w 0x11c1fb41538112 0x19fc00583e70922 0x16cc3ca40478016 0xfdc0608265119e) (w 0x1dec023875507f2 0xc1f3800b0e72 0x2a12023c5970017 0x42a0afc72b0bde)) (q (w 0xa5c11c43498106 0xf9c45083f686a7 0x13b452843578922 0x1dc4293822906ae) (w 0x1d1c37386250ea2 0xabc2dc80030e3e 0x17442218b108793 0x153c14b852710b2))) (q (q (w 0x1bfc3e386cf0ee2 0x233a211c2b3055e 0x109639a879104ca 0xb5441183070c95) (w 0x152c52a878b06fa 0x108c22e85b3084a 0xf241fc83f70182 0xabc2f185e70a6a)) (q (w 0x11c351800307ce 0xd121e4c4590016 0x22843a08491059a 0x2144231845d119e) (w 0x11c35180030e3e 0xf9c1fb881d0182 0xef410b898c868b 0x136c40780330986)))) (q (q (q (w 0x85c0da403382f6 0x1efc33484e702ba 0x1f04183864b05aa 0x102c34b82f50066) (w 0x1c0408080e501d6 0x11742d987870112 0xc1f3872b04ca 0xce16580c10d46)) (q (w 0x1a0a0afc15f0d81 0x8e414b801b0022 0x1c0446787f70d92 0xacc2d9815f04ca) (w 0xd1401985ef0bce 0xf2440e80c107ee 0x116400183e70d46 0x1e5a005c00b0b72))) (w 0xfdc06088cf0b66 0x1dfc3ab826507f2 0xf9c023800b0e76 0xb8006)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66526292647977),(2,15089819494550180372486),(4,140202833797318),(5,38085627907360450193055829),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,85771705958532),(24,12349259909),(29,1148548761762758818),(38,1135026966690889852),(46,67627347927078),(48,18777597050402363529304283675741339692),(56,1035947774888738918),(58,564564738657337360201624461447),(62,3800484189480675614761),(67,2656628394085790564356),(77,8154397711225463095432),(81,2576098779594782961553203148513298),(87,563000534983155748),(89,52232104517700),(90,1148557008301703388),(110,6936804533563372576901),(113,954862087519248519),(139,563012083211083824),(145,549472143847866391),(152,14429962406),(153,990909029432852621),(154,1153061708514517182),(155,1085491218744901801),(156,72544293960510362747117716),(167,10773132750418941878276),(168,10773348923201055662084),(169,1085491218744918185),(175,1148557008099934248),(177,810742502202318980),(178,1026915284316102793),(179,1026919682362613892),(180,1026919682631049348),(182,1008928373328560180),(185,32038674249289998237229062),(186,1324114368627269638),(193,1035923583082487942),(196,981897982156111924),(200,2028451434957481487536541967368196),(203,959367885767114885),(206,69827377856572),(207,463924642588205063),(209,1328598175166021636),(210,463922444504834121),(212,117107921231941),(214,1067474069576982676),(219,12148039780),(220,127008023060627),(221,15053110685878018875453),(222,120960573808661),(223,47834259333127),(224,1769972931565568044),(227,486444291670581321),(230,454910297179234340),(232,8486515702033475371158),(233,102266259734690),(235,734156016010969188),(236,69825297096763),(240,55531914371117),(241,3468402264857574277141),(244,110513268105349),(245,9445818464106941382829),(248,8892402627796626940069),(249,12148138134),(252,1010197459362776192571587182654),(257,8043708269822064246824),(258,1035932380249333928),(279,454910297112125460),(281,2292182188181463838263381710028846),(285,1148550411634647238),(288,10847149439983603220503),(296,990909025943101573),(313,4026925103),(314,12148064406),(315,16979722340),(316,10847144905045612494854),(319,1135011022027194523),(330,851279847053607069),(331,1139514621251829917),(335,88255311515560969450618884),(343,141304359002224),(347,2576173060833507544699557974130750),(349,59243416400319521383055493),(354,16912310325),(355,887298196832829572),(356,896305396087570564),(359,563005485335814217),(364,1144032515335766182),(365,88255606532848564664836100),(366,11953940565911115702276),(370,68723436593188),(374,954875284611965060),(375,1026932878649892996),(376,1026937276696404100),(377,1026937276964839556),(384,463924642588180487),(388,67623992074276),(389,12027736550504854511622),(396,123709488226439),(399,1035945575865450695),(400,963883583378350214),(401,1035941177416278150),(402,1035945575462789254),(403,1035945575865442438),(406,109962505297992),(420,101166412365969),(425,42540468506031909255980930781530005652),(426,4058747622506346389541),(427,60452932263512139912355892),(428,15053020595190753755202),(430,923326993851793540),(432,68725584339012),(433,932334193106534532),(435,572013783632502857),(436,986377388634980484),(437,119860593524899),(444,37480611536681379444596802),(446,1148557008099475556),(449,1153060607928934588),(451,1067478469435760772),(463,38387453479846891496267846),(465,7933005284632488460420),(466,572019280922140745),(468,140752589652175),(476,131957436235919),(493,8892253978219175354504),(511,125359158239381),(514,1643872141999194156),(528,16980353131),(529,9408979019704269529200),(532,1008928926910300366),(534,140752589643931),(539,32039965719555534293139522),(571,1080990362929848399),(572,1144037465621381325),(583,1148557009375518910),(598,2150158273491421285300415744196626),(603,1076488417469587590),(604,119989023840511190087385094),(605,1049465721200246934),(611,9408924972660920205478),(625,1153058409174081720),(626,262463237744567271133242507268),(637,8486470661089399062676),(642,17614319690372888063741565640026431525),(652,13429734148748914294828),(653,9445872508951267451037),(654,307042076661112988414421516332),(655,9445872508951536042172),(658,9445872508950931939516),(664,110512261218452),(665,1135037413527748780),(673,314470321470415540720478142508),(675,13503584177088541343790),(676,13503584176538181550129),(683,1080995317645164718),(684,1144046262788145326),(685,1144045712428351662),(694,33853834064321745236099138),(730,391858250309730311),(731,140204444623079),(734,4612240016713468903485),(740,1148550411634647206),(768,15033622660),(769,68727664902197),(770,1769950938648330244),(771,1787965337157812228),(772,8855464086055177527368),(773,1751958533056086060),(774,1823994134176776196),(775,1842008532686258180),(776,59380406575172),(777,68726725238869),(784,3318037),(787,3219749),(788,3252517),(791,3350821),(793,3252519),(797,14352044320389790793794),(798,1783483730447679532),(799,1819512527466643500),(800,1842030525603495980),(801,14499618272979467206722),(802,37480611536681379444654146),(804,1157564204535644212),(805,2150170653798582344836374688079878),(806,3252549),(807,17614299407966004716580256585609658375),(810,3252551),(812,14942340130748496445506),(814,14610298737421724516418),(816,18279035132505849540092631231546671108),(817,772470550095933517331647990608296416822087462681416089604),(818,8523726907),(821,119688268305299409180672066),(822,37480869849647956319813680),(823,12752191651),(825,8523538454),(826,15089733919010300411908),(827,1134990129024237692),(828,756685010740740136),(830,1026900988382969956),(832,138546787418164),(833,900800198816596040),(835,954843394345042004),(838,1134987379439861884),(839,1143994578694602878),(840,1080944183911415920),(841,963850593599782998),(842,1035908187637710950),(843,123155101302916),(845,12147581028),(846,80274013601924),(849,67),(850,486444288650321940),(857,16980377700),(862,1153061707440685271),(866,14429528199),(867,810728206269186100),(875,1148557008301703358),(880,140754602934335),(882,109411541114962),(884,1153054010859307153),(885,486444289657053225),(887,454900949786730532),(888,1153054010859290829),(890,1153060609002840269),(892,99515802632276),(894,633902378470230605124483653782),(896,11342610567),(898,68726255427661),(900,1035946125218201747),(901,454917444139106381),(903,17114603735),(904,77078319244940828349309135),(907,68726255132717),(909,70126220897290830721892486),(913,454900949786730537),(921,8389492795),(927,1085494518890438791),(935,572025878461669447),(940,633901471333153050184327495884),(941,138548934582325),(943,2150098844208105591415719610859524),(945,2150098844208105591415721020260358),(947,1117012568181407864),(948,110513268007062),(949,1085493419378811013),(951,108312768209028),(952,140200551743650),(953,136349576364152),(954,77380144857964065217847501),(956,1116972980930379896),(958,1148541615004549255),(960,55616122297514336898031710),(967,68725584339004),(977,68727664844845),(986,1148519071593283734),(1001,9408924972108010037384),(1007,68726724984891),(1013,127558852591751),(1017,65894390187793823386845316),(1026,463922444504809545),(1027,69827377741886),(1028,51682885672982),(1029,563009333223923780),(1030,69825297276990),(1032,1013431976714641553),(1033,140202162643142),(1034,1153061707238965410),(1035,572024230469492798),(1036,8117549263472565567628),(1037,51682885394454),(1038,50583374045204),(1039,69827377725500),(1040,1013428127551529110),(1041,60480052568134),(1042,16711122996),(1043,9445818456959444811977),(1044,101712879058984),(1045,1153058407294894249),(1046,8389484597),(1047,127558852591785),(1048,127008023060630),(1049,55531042119757),(1050,6936804533563641110676),(1051,1031448024156020871),(1052,9408852905719019782279),(1053,1153058409979388088),(1054,9999908916),(1055,990909029768831124),(1056,1153054010859290825),(1057,16979525716),(1058,16979230772),(1059,262470492037476332793191841836),(1060,101166412382343),(1061,118210990096519),(1062,959359089606967336),(1063,963872030854643752),(1064,12415565864),(1065,70126110207819738898301060),(1066,1153061708312707234),(1067,12416016424),(1068,9445872508949925167261),(1069,1013429776953188487),(1070,1044936279962443912),(1071,1153060607593250925),(1072,17614360195765834698019496634926383108),(1073,69825297342526),(1074,46733808001044),(1075,1153060607928959133),(1076,1013431976714674377),(1077,1144045712428294318),(1078,127005942423702),(1079,999920078253432979),(1080,68726255394893),(1081,12349366422),(1082,139648111247486),(1083,959379434061930644),(1084,110510986133649),(1085,68723033915428),(1086,69827377725493),(1087,454896551270432809),(1088,101165137199125),(1089,101165606961285),(1090,262468981064678267941168398340),(1091,170161456337568176345753891790966115942406),(1092,2150183033198643116711202311913476),(1093,4612194984565687156772),(1094,13825794191),(1095,463926291520200745),(1096,486444291267928132),(1097,55528894341140),(1098,454892702644117542),(1101,68727664943149),(1102,563017031214342189),(1103,454914145604223049),(1104,8412616116498780954676),(1105,563017029469773901),(1106,67623992074260),(1107,67627213692996),(1108,68725651431484),(1109,563000536661000252),(1110,454910296977907782),(1111,508962286787174438),(1112,382843355278901268),(1113,8117414155483744444549),(1114,69825297104947),(1115,141303955832982),(1116,7674638263315883761806),(1117,68725651243059),(1118,563000534983155732),(1119,12349259797),(1120,936835043887792261),(1121,3726683702386955296809),(1122,8523825239),(1123,563017031214735452),(1124,8523849822),(1125,55616122108346108574507076),(1126,6494042135699504857224),(1127,110513268007060),(1128,136902687924372),(1129,83018967040070),(1130,1818839),(1131,8892371098750475092164),(1132,140754200363177),(1133,17181909224),(1134,62129655382057),(1135,936857034120347781),(1136,1148554810150944999),(1137,217710416355372),(1139,68725181653069),(1140,16711942244),(1141,9445818464106941358256),(1142,495452589698629654),(1143,572024230469492830),(1145,17047216301),(1146,9408915964908889538722),(1147,123709488226502),(1148,123709756727494),(1149,14430027923),(1151,13356171399),(1153,1144046262788087982),(1154,56630419439654),(1155,126458267107496),(1156,12349399175),(1157,67627347927110),(1158,1153060607928934601),(1159,62126568210473),(1160,3394583760616297144391),(1161,68915412937760300121620500),(1162,14429913251),(1163,1153054010859249871),(1164,1153045213625295005),(1165,1153045214564933789),(1166,1153045214363574429),(1167,110513267908741),(1168,563017031214735420),(1169,563012082606833700),(1170,1144052858179518559),(1171,128107534549160),(1172,12349390871),(1173,12348350487),(1174,68726725271643),(1175,1121528813870391480),(1176,846777897163456669),(1177,127006345199791),(1178,463922444504735766),(1179,8707854109071897624645),(1180,846777897162416149),(1181,8855473099851636269140),(1182,463918595878494230),(1183,127558852092039),(1185,1148541614467629206),(1186,127005942268039),(1188,2028404386586195586886435954900998),(1189,60480052568102),(1190,140202833797270),(1191,8486403092793753395252),(1192,572019282331623472),(1193,140202632265839),(1194,65894058146388948185825332),(1195,8892344050210917417096),(1197,463926292795432998),(1198,8523849815),(1199,119989355976491107170304004),(1200,69827377872958),(1201,9298185943824139460677),(1202,125355601207437),(1203,14942340133497879494722),(1204,8855473082259450224692),(1205,9371972920119111884869),(1206,8560194562796909822084),(1207,98966516506685),(1208,92369111253032),(1209,98966181019700),(1210,104465752727718),(1211,140203907670185),(1212,4612194980714644938793),(1213,14315051745353585434628),(1214,564567155771016743521914953876),(1215,563009333827960868),(1216,382843355748802580),(1217,2150190453584585897409895756611588),(1218,140754602025055),(1219,7584178224),(1221,70126110207819738898407560),(1223,140202162643145),(1224,572019281996062790),(1225,1144034165945630846),(1226,8892344050210917433480),(1227,66498963705999737037668492),(1230,572025879736918076),(1231,5192923286723219292046818753814569),(1232,8389361723),(1233,69827176046639),(1235,307042983687519092713074475052),(1236,127008492937417),(1238,1148557009375576286),(1239,1153061708514517214),(1240,7181475876),(1241,564567155623429275735309918356),(1242,633901773527669423098173825172),(1243,1153061707843379407),(1244,56631425687559),(1246,59380540940324),(1247,74960189979116944143450232),(1248,59380540940356),(1249,55531578957860),(1250,307042983687456031321362907180),(1252,8523595835),(1253,62129655373895),(1254,454892702778163205),(1255,1148550411634532553),(1256,454914145738465353),(1257,37782953708079925550268453),(1258,563009333827764284),(1259,4501446957881608257557),(1260,1026940575633997924),(1261,77078319276465475716628670),(1262,118207567093831),(1264,7181475908),(1265,29140078370836),(1266,1153061708514468047),(1267,12751912999),(1269,1148557009174143198),(1270,2271899778577775274351287710793772),(1271,104465752727702),(1272,1819512527466668073),(1273,130857454854319),(1274,981902380337037398),(1275,14430027911),(1276,14430052487),(1278,2576128491365168170659189658861612),(1279,50583642480708),(1280,56631627382820),(1281,1416241614287347687134003805873288013120970758),(1283,1035941177416278183),(1284,1080983771162443888),(1285,572019281391763503),(1286,1044949476249747589),(1287,70126110207823587592184006),(1288,9445881515601102094542),(1289,69826371084375),(1290,69827377872990),(1291,9408924968812025708689),(1292,8117490733720443977873),(1293,15089670863666976956420),(1294,56631426162767),(1295,14462814868921438027822),(1296,140202431144134),(1297,4612194981816908292169),(1298,1148550411634417862),(1299,122608969900183),(1300,1153045214564835529),(1301,572025879736934494),(1302,77380661375804227284615342),(1303,563012082606833724),(1304,454910296508121096),(1305,1035941177416278153),(1306,8486515702033475092617),(1307,563012082606833717),(1308,563012082607030325),(1309,101167217647749),(1310,1761478),(1311,1035946125218201734),(1312,508963389319012425),(1313,572019281996005438),(1314,12349243527),(1315,495452590436966473),(1316,756691059061342248),(1317,1035932380249309352),(1318,572019281391935567),(1319,454917444139032612),(1320,77380144848956865694474416),(1321,486444290798026772),(1322,1153054010859307209),(1323,563012082606710825),(1324,101166412439685),(1325,108314244481157),(1326,990909029500035205),(1327,495452590638293065),(1328,66498963782544987180384389),(1329,75321446023236),(1330,1013430876867518665),(1331,1148554809748234409),(1332,11342626952),(1333,986374640124461203),(1334,905324691513852052),(1335,1148544912465641638),(1336,990895282651840645),(1337,1153045214564835473),(1338,14430101654),(1339,828755250236260497),(1340,131398552535110),(1341,14899929223),(1342,122608030015634),(1343,62126568210477),(1344,127558852731015),(1345,1044949476249731241),(1348,1031445275242733716),(1349,1139534415481462938),(1350,1044949476249747625),(1351,936859236700815493),(1352,62129789599785),(1353,68726725247029),(1355,1062977070777794597),(1356,9150634525732254580777),(1357,8560329696078257004680),(1358,110510986133639),(1359,1035949974515990728),(1360,91812442480648),(1361,981901280825409620),(1362,5839142982),(1364,70126220964836027025916037),(1365,110513267851399),(1366,828744800513179716),(1367,12349243415),(1368,12348219413),(1369,9445881516150522306705),(1370,2292174755704676234238832587186220),(1371,563005483322351657),(1372,954849442665644116),(1373,1144046262788145329),(1374,633901773527669425846952894612),(1375,10847149439983603220486),(1376,140754200109225),(1377,1116979029250982008),(1380,1153060607592603709),(1381,563017029805056045),(1382,14899929286),(1383,127008962560169),(1385,138551150149807),(1386,8523726942),(1387,463918596079820822),(1388,1324083581899038729),(1389,127006345199785),(1391,57128534157826009028919432),(1392,1044936279962452103),(1395,121504558719036),(1396,9408884439712303276198),(1397,126458870407267),(1398,123155436847236),(1399,15503532182),(1400,62127776063527),(1401,9445881507354093674697),(1402,2515298598550835422096582739853378),(1403,18777495625973433720823837405930176548),(1404,1040455223679312073),(1406,8302034746641488691220),(1407,2576128491667288936085707345477676),(1408,262463237744553761983627837444),(1409,2089330845372795292462036887445508),(1410,15503909033),(1411,8412679160296561352741),(1412,572019281996062758),(1413,572024230469533775),(1415,9150413815810643607672),(1416,123159933731020),(1418,572004986935435337),(1420,2435204417556077133828),(1422,17614096571487847391846150224063021060),(1423,120960574890117),(1427,963883583378350217),(1430,454892702644117512),(1431,1035945575865442455),(1432,2150187984958800258232302042628102),(1434,14429913254),(1436,12349235336),(1438,572025879736934462),(1439,2576175541549621358745259415650348),(1440,20771479616327491572077834781940203566),(1441,117110337503365),(1442,14966317181),(1443,4685981961960171290686),(1446,968391030222250120),(1447,77682782186277738173423831),(1448,8523317296),(1449,69827377406000),(1450,1044949476249747601),(1453,14429913224),(1454,7342533810797765787782),(1455,309517956776590750106926620691),(1458,2150190453584401461496005454520324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2510930,get4 s2510930 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2510930 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ce43ca826b119d 0x11e2cb87388067 0x18043da42398006 0x5b437f815502b6) (w 0x98c22c80030e56 0x7a44b8810482db 0xd162cd89b283d3 0xa54511817f0e5d)) (q (w 0x166c39a872d12fa 0x1dc440a82590bea 0x34c0f48725068a 0x98c00186e30d82) (w 0x1dc414a883483d3 0xbf434a43c98566 0x102c14a80dd0d06 0x394075817702f6))) (q (q (w 0x34c1e489ef04b2 0x1c1c4bb8690884b 0x3944ea893d0a16 0x93c13a82d1050a) (w 0x4ec09e81b70d06 0x1c04212801b0022 0x98c1f380d3119e 0x109656f824e836f)) (q (w 0x109221cc17904e9 0x7c212c15500fe 0x9d412c80eb0ee2 0x256c36944938d7e) (w 0x1b24249816b02f6 0x166c46787010da2 0x12ae07784388927 0x124c06680d7003e)))) (q (q (q (w 0x10c422c81e9036e 0x7a60b682630016 0x124e00180b50e71 0x3ac3b884250d19) (w 0x109638c827504b2 0x5ac0bd895b0fc9 0x1c04019842509cf 0xce13180030d02)) (q (w 0x33406b84ab0d19 0x7a424980b50066 0x2c218845902da 0x5b62f783528067) (w 0x27542508291029d 0x253c56787490a16 0x25cc205802105ea 0x1a820a7c71f01ca))) (q (q (w 0x9940a781010106 0x1a43e9414f8e3e 0xef41998339129e 0x53c3a885f5090e) (w 0x1c7c13288cf0e82 0xbd4567894e829f 0x183c073840b03d3 0xb4445082d30c9e)) (q (w 0xf9c4678741029e 0x1c7c132843108b2 0x10741ac87470006 0x2c3358629086a) (w 0x1b1a0a7c0330e7a 0x32c06889731092 0x118c0a7435384ca 0xc38f86c306a6))))) (q (q (q (q (w 0x2d43aa414f8066 0x11640198747029e 0x1a5a019c00b0862 0x1f1a0a7c0cb01a2) (w 0x2b3c3e987bf145e 0xc1c3c387c10112 0x3a420582f505fe 0x1d941f383f5000a)) (q (w 0xbfe001872b04ca 0x171430384990c9d 0x9342c08237005a 0xd6417f83fb0492) (w 0x10d420e83e70cd6 0xcc005828f0eca 0xa1c33142ff88c6 0x123430382370492))) (q (q (w 0x2baa212c3fb05ae 0xdf4157870b135e 0xa7409042af8f8e 0x14d4356803b011e) (w 0xfec06082af0ac6 0xdec37f843107ce 0x118c322837506e2 0x2c351841d08b2)) (q (w 0xabe17f87cb0d9e 0xfec12482d30ce9 0xd641f381bf0c96 0x1c9217fc6a308c6) (w 0x1e221bec69f1022 0x1e443c58a37159e 0x102c50b82f5060e 0x192c46780e90d4e)))) (q (q (q (w 0x9941f380c107ea 0x10d414782ff06fa 0xc22c8431083a 0x171424c8888860f) (w 0x9241268581005a 0x118c17f830707f6 0x10741f38435051e 0x2c01982af0d46)) (q (w 0x179c159816c890f 0x5b637187390bde 0x1ba249c0b50f29 0xce4283c6050c2a) (w 0x9944678493037e 0x30406280c302da 0x19141b8837507f6 0xc1f3848708c6))) (q (q (w 0x1a8c20e843108b2 0x5b60058033055e 0x1b2434c83df15f9 0x10d4147830705fe) (w 0xc1e20e845907ce 0x5b418380b50db9 0xcc005843108b2 0x81c14a4033855e)) (q (w 0x1fc0ad80dd0356 0x5ec436825910ea 0x123455f416d8e3a 0x6fc0b687e705fa) (w 0x233c2cd87970fb6 0x118c335863301a6 0x1cec1f3875704c6 0x2c36f877f0006)))))) (q (q (q (q (q (w 0x21d4084416d8066 0xabe3cb8a590112 0x5b4147826505fe 0x10d4001873b083a) (w 0x5b6019800b0dbe 0xcc0b685971005 0xce4061850685ff 0xdc41ba81bf07f6)) (q (w 0x107436f8645055e 0x21d401082650efe 0x1cec0b682ff0eae 0xf9c00580330006) (w 0xdc41ba88ca8043 0x1dfc36f8645055e 0x10741f3802104ca 0xcc001873b02da))) (q (q (w 0x21b43f3400b8016 0x2e231800a8043 0x2072019c3b10bc5 0x149c37e416d917e) (w 0xbfe0658104837f 0x5b640480e502d9 0x183c24b81bb0b11 0xfec1258249139a)) (q (w 0x6fe2f681be8377 0x4c00e8019003d 0x1cbc4f3894a860f 0x1dc442a848f0a6a) (w 0x17b42c981bf0e5a 0x7b42e841bf8dc6 0x13b41148527036a 0x78c1fc41ed8bda)))) (q (q (q (w 0xbf436941e387ce 0x6dc243c86d0d92 0x34c1a241b794da 0xd1643986c10f6a) (w 0x7a0dbc003036e 0x34c06680d70872 0xc4288345036e 0xf9c203843101ca)) (q (w 0x253a0dbc1e31012 0x21441a98a6d10da 0x6dc0f1c6c30e3e 0xf9c40480e5080e) (w 0x5e434641b78006 0x9d42738794868b 0x8e453685970d02 0x2c0db880901ca))) (q (q (w 0x9d21a9c00310a2 0x33406b8597068a 0x8e440480e506a6 0x1d020dbc00b036e) (w 0x78c20342398ed2 0x2024072800307ce 0x6420dbc00b036e 0x2b3c3df41e3805a)) (q (w 0x1e1c17e82d10f82 0x171424c8190868b 0x160411b802d095a 0xf9c124824d07f6) (w 0x99455841918f1e 0x1d94147819106a7 0x10e602780030e56 0xd4e00183530e55))))) (q (q (q (q (w 0xfe412581bb03c5 0x109435941bb87f6 0xc0c258853b0c7a 0x21b412e87c102d6) (w 0x1f1c0dd8585046a 0x1d94194808903da 0x39437f87b503aa 0x39c1ba843104ca)) (q (w 0x1f2c1a983f907f6 0xf9c203804f0872 0x6dc40480030e56 0xd4c1fd83450016) (w 0x101c17a80030e56 0x6ee005880907ce 0x113c2f781ad0df9 0x258c56787e483c7))) (q (q (w 0x12b433583f683db 0x1a7a17bc3e705ee 0x29da1a2c72510f2 0xd1429886a704ca) (w 0x181c17b80c101ca 0x1e3c0c880c3018a 0x13c3518003051e 0x9c447a872e8323)) (q (w 0x87c1a2863f05fa 0x215429a85650436 0x6fc28481ad0e6a 0x1b042f7844f0dfa) (w 0x121a0d6c6e30e72 0x40404186b903c6 0x14c413288730f6a 0x6440728003035a)))) (q (q (q (w 0x13c062860d0182 0xf9c20386a30186 0x6dc0dd800b1012 0x80e00c8202835b) (w 0x57c3928471121a 0x1a142a4415f8bde 0xcac30285630ad2 0x106c0af82fd05a6)) (q (w 0x1cd428489cb0c8a 0x1a8c36081bf0dfa 0xdd4218804f01ca 0x1b8c0d683fb07f2) (w 0x64400187390bde 0x2c40483e7080e 0x202407381bb036e 0x1da43ca415f8016))) (q (q (w 0x22453441bf84ca 0x11ac065899684e3 0x2d40f1829d03ea 0x17bc12d82b10dfa) (w 0x6fc13288730f6a 0x3941f383f90862 0x6fe07282710d92 0x99443685930f9d)) (q (w 0xca417e82d103da 0xfec17a80e5037e 0x101c0c8815f07ce 0x6b40dd800b1012) (w 0x1e5a0afc1b707ce 0x39440441ad8ed2 0x1cec13581ad036f 0x20140af800b0006))))))) (q (q (q (q (q (q (w 0x9ac0db886d0fce 0x57c39d800b07ce 0xbf401041b78006 0x3041328a6d0f2e) (w 0x202407280030e76 0x2c1f3815f080e 0x1cec13281ac8043 0x2c40480e50006)) (q (w 0x164c40141ad82be 0x6b4194896b0322 0x2024203802107f6 0x2c0af81b70eae) (w 0xb4c58e400b87ce 0xc4ae80468043 0x14fc2eb40478016 0x6b6232800a82bf))) (q (q (w 0x20220dbc3710671 0x11c13581ad155e 0x6ee15582b6808f 0xdd420382c112ba) (w 0x30440e83e707f6 0x11e0d680470016 0x2c605883f5110d 0x12a42c480b70145)) (q (w 0x2c440e84331662 0x285445182a9073a 0xb044e485ab100e 0x20241f38407009e) (w 0x16c432240a38016 0x1762058c30311de 0x95c24f82a10afa 0x2c640bd87490052)))) (q (q (q (w 0x1cf4194894f03d2 0x13c07280470e3e 0x20241f383fb080e 0xc428800b035a) (w 0x2dc5368740816f 0x394001871f10a2 0xf9c40483fb0182 0x228205bc047035a)) (q (w 0xfd40b641bf83d2 0x284c1de8af482db 0x1d444b483470f02 0x1d2c044873d02a6) (w 0x20741ba874710da 0x21b43a5830302da 0x202417a80e510a2 0x6fc19480a30596))) (q (q (w 0x1c7c00583e7080e 0x6b405b80470006 0x28e4d182bc808f 0x9340ef802d05b5) (w 0x159205bc28f0b8a 0x181c33541538a7e 0xfec1fb80c3018a 0x19ac31480b682db)) (q (w 0xe740b685ab07ea 0x1a8c203804f142a 0x31458040b787ce 0xfe456581d90186) (w 0x13c10080b7103e 0x1a8c4048407142a 0xc1f385ab100e 0x2de0d680470016))))) (q (q (q (q (w 0xf9c40480e51559 0x6da0b6c265035a 0x6ea037c1f900de 0xf9c2038375057e) (w 0x2dc0dbc1ad0016 0x4bc21340b782da 0x280c01081f90b02 0x30c1fb82cd162a)) (q (w 0xfe4203804f000a 0xcb4080412f87ce 0x20240728a6d025e 0x99435181ad0016) (w 0x2dc1f383f90182 0x185403740b7808e 0x31400286050556 0x6440db83fb0186))) (q (q (w 0x13c39080470016 0x2dc40483e7080e 0xd12027c1ad0006 0x1be07283fb0182) (w 0x64403783750375 0x101c39080470016 0x13c0d6880907ce 0xd12027c0b70006)) (q (w 0x13c1fc80c1025e 0x39439080470016 0xc05b880907ce 0x7740a8400b835a) (w 0xcca023c24b0492 0xa8456d404f86e2 0x140c52385d70fba 0x1f72037c50109fe)))) (q (q (q (w 0x13fc0b5817b0962 0x71c3e840b78a02 0x13f452387dd159e 0x2c398850109fe) (w 0x2dc12e412f8006 0x2c398880901ca 0x278434d416d8006 0x2c168869a8323)) (q (w 0x1e3406988ce835b 0x1cc436a8191035a 0x9ac005874d0006 0x2c00187310e9a) (w 0x1fd4037878c8323 0x1f0c21080b5119e 0x1cc441687f10182 0x116400581910006))) (q (q (w 0x4bc372825c80df 0xc39883e7016e 0x17bc24040b78016 0x158c23283bd0fea) (w 0x13fc27e81370fd2 0x1f0c165873108b2 0x1bc40e83fb0862 0x644001882d0fe2)) (q (w 0x2c05b878d07ce 0xc005885702da 0x1b9c2c887148007 0x1be38d84c48017) (w 0x240c26040b789b2 0x74c05e8282825f 0x93c06e81550ef2 0x9640bb8179052a)))))) (q (q (q (q (q (w 0x37640083c913de 0x25ca09bc0030b22 0x79c3b8416d94b2 0x256a0c8c2590356) (w 0x25743ff41ad82d6 0x6ee0018597036f 0x3bc075858b0d19 0x71e2c881ba837f)) (q (w 0x71c3a9895d1049 0x164436d41c78006 0x4de0608003026e 0x4dc060816d0209) (w 0x1b0c001800b038e 0xc00581c7026e 0x1c5406980dc8017 0x1b6a06ec0030376))) (q (q (w 0x19ba06ec0dd0006 0x164406e4137856a 0x6ee2f9882a81bb 0x8e20b6c0dd02d9) (w 0xc3a9858d1226 0x1b0c06e816d0016 0x9843a9400b81ba 0x2e001800b04ce)) (q (w 0x1d9a06ec43f0ecd 0x1f8a0b6c3cf07b2 0xb4445341c795ae 0x1ada0ecc50b1242) (w 0x11343b341dd8106 0x122a0f1c47108d6 0x7b62fc81e987c6 0x242a0fcc29b1261)))) (q (q (q (w 0xd7c23d42398a6e 0xa0e2fd85a884e3 0x229c46342b789d6 0x1fc03b868c85a7) (w 0x34c14a824e85b7 0xe9c179834e85ef 0x2d02179c85306b6 0x17dc415432b8a22)) (q (w 0x2dc0068168865b 0x145c57f434583ca 0x6c41a281b286a7 0x10fc226801c868b) (w 0xe762be8af686e3 0x108648f8b390d8d 0x10962b483990ac9 0x27aa021c0930085))) (q (q (w 0x113406e40938aa6 0x148417084a481bb 0x11ac2388766884f 0x10f422581888873) (w 0x123e4ae8800890f 0x28a249c0030bea 0x1dcc08440a38552 0x125e3c9808914b2)) (q (w 0x2c36d828f03b2 0x12a600187f90006 0x12b654983f50491 0x1f5c24982650951) (w 0x1ff2249c0030ffe 0x86c0a944a9918a 0xa3c49084a889cf 0xb4455644a98016))))) (q (q (q (q (w 0x1b7c52c82af10ea 0x17cc1f384a90b56 0x412157c26f0bf6 0x30436e8a59037e) (w 0x140646288028953 0x14042c084a90491 0x32c16d44a98016 0x29640df8109020a)) (q (w 0xb6e00584a90eb6 0xd2c1a783a7064d 0x17cc15782da8953 0xabe249826f0926) (w 0x17cc16dc95d0fb5 0xabe24982af0fb2 0xf9c249c0e51279 0x141e00187e30a03))) (q (q (w 0x26fa298c1a104b9 0x2c3a2a2c0d10196 0x141c2a4c6db05fe 0x15ae0018793099e) (w 0x1dcc283807f1551 0x141e2b580030f26 0x15222a2c5450201 0x1b6a283c5070006)) (q (w 0xc2838329092e 0x141e2a98320892f 0x1d9a24bc497055d 0x99424b454987a2) (w 0x15ae0bd80b6892f 0xaba2b7c02d1301 0x1f24157c4970b1a 0x25743e644978006)))) (q (q (q (w 0x1e1a2d7c5f10ae7 0x2c14781d911a2 0x1a5c3e386cf01a2 0x16bc07780eb0f7e) (w 0x15ca2d7c497055e 0x23fc4c545b3855e 0x13bc0448107029e 0x1b3c0ec826f0f0e)) (q (w 0xa3c1f887bf0f8e 0x16bc2d985f10016 0xb222d7c497055e 0xabc3e545b391fe) (w 0xabe24b858d0b5e 0x211a1d9c3b3068d 0x146224bc4350866 0x296436d4405880a))) (q (q (w 0x1466001877304ca 0x77413285450db5 0x1d9a0eec5190006 0x9bc15b451988d6) (w 0x1fc56b8694856f 0x41408580e501d6 0x3ac34145458182 0x1514364810514b2)) (q (w 0x3042d484d9148a 0xabc0ee82671056 0x16be1f3822e8a8b 0x42459c80ef0cf9) (w 0x19f4075825c8b7f 0x29642df80770342 0x16a42c685af0da2 0x3bc341460184ce)))))))) (q (q (q (q (q (q (q (w 0x14c4084461581d6 0x18043648a590c2a 0x1514133882b0b52 0xd12157c2af03ba) (w 0x99c0bd856b127e 0x22021a2c58d09b2 0xbf407283fb14c6 0x16343c4453195ae)) (q (w 0xfec1bc83f88a8b 0x10f4225876686f3 0x185619084c88c03 0x185e3e4890d0f25) (w 0x1f5a30cc2ab1485 0x162c157461d8b26 0x13743e7461f83ba 0x1614257462389a2))) (q (q (w 0x17941da85e6895f 0x8615f80208c4b 0xafe1268ac90d49 0x176429f853d0739) (w 0x21721cec9c90bb6 0x18de379862b8112 0x131231cc20b13e5 0x146c36d412f825e)) (q (w 0x17e43e446478f92 0x162c32387928c97 0x2152323c58b0c96 0x192e14b829d0aa2) (w 0x17642ea82a50a85 0xb4414287228a87 0x174428486ea8c9f 0x113c2fc82d10c9e)))) (q (q (q (w 0x1cdc30e86db0f92 0x191e323858b0ea6 0xa7442a8555052d 0xdce1b9851c8c9f) (w 0x147603581710325 0x2a42312c6251459 0x116c1bc437386e6 0x14e4030437988c2)) (q (w 0xf54048839080c3 0xf5629582e108a6 0x121430b8af30a31 0x1f242f78793089e) (w 0x116e2c586db1002 0x91a28cc5190909 0x91443046518282 0x1d404f82708cb7))) (q (q (w 0x2b0c18a818100ce 0x22ca03ac0850206 0x1d43b9827181a2 0xa1435b83df1022) (w 0x12442e9840307e2 0x93436d844f00eb 0x116c3e48793028e 0x18742c587530e6e)) (q (w 0xf9c1bc465f8b16 0x2c420343798b72 0xde41fd83f906ea 0x197c3f185b907ce) (w 0x1fe422d87770fda 0x1b6a058c6470b16 0x116c3c9861d00ea 0x162c36d87c9089e))))) (q (q (q (q (w 0x116c39b822116a2 0x1d62c586470ff2 0x1f8c5a882210cb5 0x2c406280c300ea) (w 0x1d4c3bb87ed08b6 0x1cdc32387f90442 0x8bc30e40758b16 0x2c62c583e700ea)) (q (w 0x2af21bcc06b0325 0x30424887c90bde 0xa1430e845b8db6 0x191c2c580b11002) (w 0x19142d888c48cb7 0xf9c3eb889f1386 0x9143bb87ed0b72 0x1de232fc7f9074a))) (q (q (w 0x164c32f466380e6 0x2c432380750cb6 0x97a32dc58b0ea6 0x5fc57485eb144e) (w 0xa7414b87710aaa 0x1c5427c87d708b6 0x200419485930db6 0x162c32380750162)) (q (w 0x10c42f789b488b7 0x164c3eb89d10f92 0x19a622c88048cbf 0x197c14e87710bce) (w 0x1c541f387c90bde 0x116c3f186db0182 0x2c403a86471002 0x8845a840758b16)))) (q (q (q (w 0x196c39b87f90163 0x1d62c580750c8e 0x106214ec0d51571 0x137c213445b88e6) (w 0x191e1328ae0884f 0x146a32dc5f51565 0x9bc3b4451b8bf2 0x19c616188848cbf)) (q (w 0x21a33ac1db1389 0x17b432540878d46 0x98613083c88c97 0x8ca195c4fd0655) (w 0x13fc030423389fa 0xf264c3866c80c3 0x1292336c2d1133d 0x3bc2b542ed85da))) (q (q (w 0x19ee2fb88d88ad7 0x4a33fc4650c31 0x412340c3d1078e 0xffc1a346899586) (w 0xea428c43ff8216 0x1a2e2388a288a33 0x1e4c30b85190c02 0x40a28cc7c90bde)) (q (w 0x165c03a461780f6 0x1a6e02e881680eb 0x11ac3be801d12a9 0x1d2372c4710dab) (w 0xc03ac58b03ba 0x1bce13287b483bb 0x4f438e854b0981 0x5ec3b882588dfb)))))) (q (q (q (q (q (w 0x1c2e04487908e03 0xafa38dc58f0d0d 0x5343af42bf828e 0x5d23bbc893049a) (w 0xf420041758092 0x1dee0c6824c807b 0x48213cc14504f1 0x74a3bec08d01be)) (q (w 0x19d424e4207840e 0x111c22786ca8ceb 0x12741bb8afe8eff 0x8fc45a815f093e) (w 0x20ba0afc5810b0a 0x8d40af423f8592 0xbba0afc24d0496 0x8d4124424b86fe))) (q (q (w 0xb04161840686ef 0xb0e32588588583 0x257a325c8df05dd 0x2122303c60701d2) (w 0x21b23c0c0ef04ca 0x1a5a3c6c26501d6 0x9323e2c0cf01b2 0x19ca0dec723037a)) (q (w 0x1eac577867381ca 0xae40af47d183ba 0x65403481030182 0x88414686a3028e) (w 0x1f4439385930f3a 0x1e943d586730f42 0x2c4393415f83ba 0x19cc3d2815f15de)))) (q (q (q (w 0x7742ca87ab0e86 0x12742be88c482bf 0x17443ce8509028e 0x774142877f0a3e) (w 0x1604462451f8bf2 0x164c3ce47d190fe 0x2bbc393851f0fa2 0x1d0c3cd867302be)) (q (w 0x57e0ee85950f56 0x1baa28fc28510fd 0x11ac4d747d18596 0x1034495895a8fa7) (w 0x11c404947e985fa 0x1fb623884888127 0xac4f885b50c19 0x9342c38235046e))) (q (q (w 0x51c4d8887f0e46 0xd561aa89bc8057 0x20122dac085068d 0x1fbe477860d8afe) (w 0x181e4af80e70c0d 0x1fc629c83031045 0x284a3fbc0d50801 0x297c3ee480f8a6e)) (q (w 0x7fc50f481d89fe 0x207452f895b0c86 0xccc01382dc903b 0xf2c54d42dd866e) (w 0x2314232860c905b 0x49c09689348c1b 0x116449a4835857a 0x21560d182409093))))) (q (q (q (q (w 0x25d242bc2a90579 0x218c1ce485982f6 0x88c46681aa873b 0x44046815b05ee) (w 0x20c2111c26b0106 0x2040cb426b81e6 0x1fd438787c290bb 0xaac2eb47f58f66)) (q (w 0x12fa27fc4ff0a06 0x13fc3fa45038a9a 0x175e26b84be89ff 0xd6c1e9855b03e1) (w 0x17ec3fd41f18386 0x160c203455b8f96 0x1e723faca1d072e 0x1e640b5858d12b6))) (q (q (w 0x3ac384879f04ba 0x1dc34387830f1a 0x1c26133807f0112 0xbf43f4898511d9) (w 0x295c39383450f3e 0x1e0c2f985910e86 0xc8a1a2c2690f32 0x10f424247fb94f6)) (q (w 0x2284529874890c3 0x1d0c0ee87449103 0x1ee403a8842910b 0x16540ee868680eb) (w 0x22261868410910f 0x2222449c2d11381 0x11b4514488988da 0xb1c3f988d6912f)))) (q (q (q (w 0x740098a0900e2 0x77437b48998032 0x77455148a38df6 0x245445148b393ea) (w 0x22d62368a729147 0x1b5a430c46910c1 0x2143a046d788de 0xa4c32848bf8d42)) (q (w 0x162c52b87a88ca3 0x16343ce85910e86 0x1c9c26887a5118b 0x2b6c39348cb89b2) (w 0x1ea44708a570bbe 0x232c2c5879d0b52 0x1e942c887430b1a 0x232e13487ab0b6e))) (q (q (w 0x25743938b050f31 0x1ea42c6879d14ae 0x232c2c887430b16 0x1e94497879a9197) (w 0x1aa2465c2691196 0x3ac343810b00f6 0x9a407786cb053a 0x235e4848182919f)) (q (w 0xadc12d825d041a 0x233c3cd88df84d2 0x1c2408448cb9196 0x2314393470984d2) (w 0x1c2646587a50e12 0x1c9a462c28f0579 0x257452b87ab0376 0x1eaa0ddc58d0f3a))))))) (q (q (q (q (q (q (w 0x16343ce895d068a 0x1e6c2c587a90376 0x1c2407280f30f32 0x16443a188cb0f4a) (w 0x261420641bb84d2 0x1fc11f434591da 0x9940bd81b10c8e 0x16543cd423f8f1a)) (q (w 0x160c117470983ba 0x4f4262478d9186 0x2212461c6fb0622 0x116446a48cb8b2a) (w 0x14d437e85db119f 0x4f409882a10982 0x23c621f836a91cb 0x1c0a47ac13d0991))) (q (q (w 0x240652b88fd8b1a 0x1c4a2f8c5f11075 0x9a443949019202 0x9a409b490981e6) (w 0x221a09bc1cf0392 0x242e00b80110036 0xb4430f87230cf1 0x17c42c786830dee)) (q (w 0x1b1c4858719051e 0x9a400d8011002e 0x164448486fb026e 0x23f638a88fd0e2a) (w 0x4de38a85d3026d 0x228e134858f1145 0x2b0433e8a570cf1 0x5c008801b0b1a)))) (q (q (q (w 0x242c56b86829217 0x4400d858f0dee 0x9a443980e5002e 0x21cc2f986fe90e7) (w 0x4dc34788a30e32 0x164436389090df6 0x6c00880170e2a 0x18aa09bc8fd0e26)) (q (w 0x5c05b826f09b2 0x221c38c40b7827a 0x1c1c05b86791202 0x164436388fd026e) (w 0x6c38a89090df6 0x240a05bc0170022 0x130426281c911ca 0x6c09e88870d26))) (q (q (w 0x4de38c80170022 0x1bfc35f85ef10cd 0x6bc10b8567077a 0x1a7409e813b0106) (w 0x18ae00b80110036 0x1bfc23785ef0911 0x18ac33c8a91077a 0x6c00888870d26)) (q (w 0x4dc2a58713002e 0x4f438c84c10a6a 0x18ae1508130826f 0x113447846bf827a) (w 0x21ce2ce86e68e2b 0x228e347870f0dfd 0x130429a86bf12c2 0x6c00b8011027a))))) (q (q (q (q (w 0x1ba09bc707026e 0x1c1c09b813d002e 0x221c4ae871880df 0x4de00b80110036) (w 0x44343828f10e5 0x2a92472c0170036 0xbd444387191152 0x4400b801b0992)) (q (w 0x101a478c13d0e0e 0x13a47ec3ed083a 0x1c5c55a404f86ea 0x133c26a867d0e26) (w 0x4400d89f10dc6 0x1c343768659002e 0x142c2b082dc8e2f 0x19e4015887285bb))) (q (q (w 0xb7434881d709aa 0x1a1c15e87170fbe 0x1974326800311ca 0xbd447e86ed009e) (w 0x1c6409e87070992 0x4400d8017110e 0x49c206402b8e1a 0xbd4478802b025a)) (q (w 0x2394383813d0992 0x6c00b88870e32 0x4dc1c980030022 0x4400d806f0d06) (w 0x4f437d8615002e 0x10da015c0170e0e 0x171422f813786f6 0x258440383a1103e)))) (q (q (q (w 0x1c3437688e50b56 0x75c2ca871883af 0x5c00d80110d0e 0x5c00d80111146) (w 0xaa0ebc13d0c56 0x174c16c42dd8d7e 0xac0e781c9027a 0x103623789ea85b3)) (q (w 0x166c37345618dfe 0x133c33c8221118a 0xef438988ad0e06 0x1c5424284830bea) (w 0x158438c86ff08de 0xbd400b80110036 0x6c00f88f5062e 0xb6434780170022))) (q (q (w 0x1c1c01581d705ba 0x6c00b80110d06 0xf64241402b80de 0x4f4315896083af) (w 0x142c267870285b3 0xb7654885630dc6 0xb6434780090dfd 0x14d400b80110036)) (q (w 0x2b3422c8ad485b3 0x14d403784b70e3a 0x1bfa2b0c0170056 0xe041b5461588de) (w 0x17bc4308489090a 0x15842a986150dfe 0x5c25b82d90e32 0xb66383806f0056)))))) (q (q (q (q (q (w 0x15943ef85ad0e2d 0x166433e850b1242 0x1c4c16e83c1077e 0x5c008801b0a96) (w 0x257438e42dd8a6a 0x1c6434388e505ba 0xb6437d88870006 0x6c341806f0056)) (q (w 0xae38380170022 0x19e4037c221022d 0x134c26d867d0e26 0x5c008801b099a) (w 0xef454186e285b3 0x15942b182cb0442 0xd4a16ec50b13aa 0xa9415485c506f6))) (q (q (w 0x25842d5881f142a 0x19f416e86910dfa 0xc34388e50b32 0x4400d82d91186) (w 0x1c1c38686ed002e 0x178420942a58056 0x1a4c09e813101e6 0x5c008801b110e)) (q (w 0x15641da8acc85b3 0x230c18884d305b2 0xa9438c88870d26 0x4400d81c90a6a) (w 0xa960158707002e 0x172a16cc31111e9 0x1be416ec4010862 0x239452b850b0dce)))) (q (q (q (w 0x19f438986790d0e 0x134c26d833b0006 0x1c6426084c9099a 0xa9416c86fb110e) (w 0x6c09e87070056 0x1a42015c0170022 0x51c49086e309da 0x9342c085990cfa)) (q (w 0x30406d86c70492 0xa9600b80110036 0x13b433c814710e5 0x1234490849f0d22) (w 0x2a24200867d0596 0x4400d85c70862 0x6a42e542d9802e 0x13b4389850b146e))) (q (q (w 0x166433e887f0dc6 0xb642c0859d0d8e 0xc34388e5054a 0x6c44387190056) (w 0x1b1a0d4c0170022 0x171c2c0859d10fe 0x100404484310cf2 0xfc447284030952)) (q (w 0xac25385990cfa 0x6c00b88870e32 0x99431b42a58022 0x21cc16cc1470dc6) (w 0x123415282cb093e 0x6c01585990cfa 0x6a419480170022 0xa9400186f6854b))))) (q (q (q (q (w 0x19f416c824c854b 0x239437c85990d8e 0xa9406080030d0e 0x6c44387190352) (w 0x6a619480170022 0x1a40c581af0dc5 0x85c2ba83bd066e 0x1a4441a813d0276)) (q (w 0x239417e85090a16 0x297c4ad85350006 0x6c00b88870e32 0x50c120413b8022) (w 0xe8432c88470c6a 0x15fc2d6893d080e 0x4ec2e287df093a 0x297c4ad82cf03fe))) (q (q (w 0xbf438686ed091a 0x221c38c800311ca 0x4ee008801b002e 0x4ec0a1c5990e05) (w 0x6c00b80030d0e 0x120c37f413b8022 0xc0a186868317 0x5c008801b016e)) (q (w 0x171c218818a8287 0x1c641de800311ca 0x4400d8017110e 0x16b440e418b88b2) (w 0x20720d7c4a70b56 0x62c47e851713fa 0x1fd40d785c70b8a 0xbf4253870d0dda)))) (q (q (q (w 0x1234167800311ca 0x1c6452f895b03fe 0x4400d8017110e 0x102c1f786048317) (w 0x1ddc56c8b030c62 0x9c024859d0d8e 0x15740c583370666 0x13dc27881ff030a)) (q (w 0x12442468a5f12b6 0x1a1c472813b0286 0x6a434182fd0006 0x1c3437688870e32) (w 0x168400b80110036 0xae05b802b094e 0xb7205bc0f3147d 0xcca09dc2cb0932))) (q (q (w 0x1bfa0a1ca1d05f2 0x73c0e482b5129a 0x1a4c09e813101e6 0x5e00b801b0022) (w 0x12e209ec44d10d1 0xac00b418b8186 0xb34288880a802f 0x6a622484008057)) (q (w 0x28f20d7c3d90915 0x73e00b81c98592 0x1562015c4350055 0xa9626284bf0422) (w 0xad652b858d13b1 0x2274149814b0611 0xb660018686859b 0xd8c0e7861f13e9))))))))) (q (q (q (q (q (q (q (q (w 0xb7600b836906ba 0x1b1c16e82b50cf1 0x27d40ee868d0b22 0xda41ae8363039e) (w 0x291a15ac71b002e 0x24b420342dd8a6e 0x35400f430987da 0x1de400186870802)) (q (w 0xd8c0e789f5056a 0x5c163836906ba 0xcec224801e8677 0x27d400186871622) (w 0xda41ae8363039e 0xcee15a8779002e 0x227a1a9c46914f5 0x1a4a1b4c5c30afe))) (q (q (w 0x1a4a1dac0eb01de 0xad224cc07b00e6 0x216c00e8a090026 0xea4245846b07a2) (w 0x283a15ac5f3090a 0x21fa24fc4d7061e 0xf644c944b99176 0x7341fb44f7879e)) (q (w 0x140e18b85028ac3 0x29201ec0410079 0x2312020c0ad075a 0x160449043ad8442) (w 0x114422080128bc3 0x185618b88f68c0b 0x1bc2315c4690829 0x2f408c4631888a)))) (q (q (q (w 0x10ac08a40bd8172 0x16742cc81668857 0x21d4132810082cf 0x18de22487cc8c6b) (w 0x1b7c3d58167007a 0x1b7c06a8634807b 0x46c13f812082cf 0xe40ad815704ff)) (q (w 0x1b7c06a859502ce 0x1aea01cc6df0c6e 0x1eac01e80390106 0xf342fd84808073) (w 0x59e2be85bc807b 0x120a0d4c0d50351 0x162c30e45bd8892 0x42c03d86b88c3b))) (q (q (w 0x18de3ad82bc8c6b 0x4a326c5990e91 0x127a186c7f3061a 0x175c152835b0756) (w 0xf641e78188854b 0x175e235891a893f 0x19661af844d14c1 0x168c1d4842d0311)) (q (w 0x47401780950216 0x170a017c0d10242 0xa144b7802f0862 0x1d2441285ab0a16) (w 0x1d2428585c50b1a 0xbe41285ab0b1a 0x16a429a806f1051 0xbc3ab85f311c2))))) (q (q (q (q (w 0x47637486a0805f 0x40a216c269125d 0xbc3a845a381a2 0x1d242d08825085a) (w 0x17cc46d402f8b1a 0x17ec03787508b87 0x1be2c687490b52 0x1fc0d8813f1379)) (q (w 0x252c0b5806f0e3e 0x17ec3a889690a16 0x170c3ab82690b52 0xbc3a5858d0e92) (w 0x25bc2e5402f904a 0x1ec350406f81a2 0x1bc134810b0b87 0x209421887490a16))) (q (q (w 0x10443a2406f8b1a 0x1d0c2f189d1096e 0x342c687490b1e 0x12de2fd8741005e) (w 0x176235fc5fb0239 0x16ac15586bf08b2 0x27443a246bf904a 0x12dc2c7846f0e86)) (q (w 0x1bc3a886bf0eae 0x1d04218858d0e92 0x3421086c280df 0x1be134806f0102) (w 0x121436185a7123d 0xad43ab8a2b08b2 0x13a426b87510e96 0x10860378825005e)))) (q (q (q (w 0x9c4090809507c9 0x267424583a9050a 0x1d242e1810b0b4e 0x1bc412802f0b1a) (w 0x256068855d0842 0x12141d486590da9 0x34404a87570be6 0x231a04ac06f001e)) (q (w 0x25436143e58b56 0x1d2c0d28740812b 0xbc04a875109a2 0x108422c858f0e86) (w 0x6963788188805f 0xbc3a2846d08d2 0x2543a885fb00de 0x2543a885fb023a))) (q (q (w 0x1a8424f848a805f 0xd5a037c7570be6 0x142c1b4409589d2 0x1bc22686c286af) (w 0x1d5c23584710312 0x254463875080df 0x1d0c44287550b56 0x112436140958806)) (q (w 0x16343a4809506d3 0x11f446d843100de 0x12ec32f81d0812b 0x9a42d480f3124e) (w 0x25623e80950e8a 0x32c36380730d41 0x25cc13481050212 0x25bc49041d1805e)))))) (q (q (q (q (q (w 0x16343a485ab03a2 0x7a4350406f80de 0x25403787510bf6 0x25649788de80df) (w 0x1214037c06f1049 0x16341ab874883a3 0x1a841ef87410e86 0x1d440e884310912)) (q (w 0x7462c5875500de 0x74403783690909 0x108607686c683a3 0x476037811d03a1) (w 0x10540e8c0f10841 0x10844ae87448843 0x17cc3ab85f70eaa 0x1d1c017806f023a))) (q (q (w 0xf2c1d988c0805f 0x121c0d2406f8102 0x127a08ec861122e 0x696242848b08d2) (w 0x10fc45a844d0311 0xc744fb41a5834a 0xf2e28589c08767 0xbd418889910e95)) (q (w 0x121e26b85a888fb 0xbba24fc7fb1441 0xdfc1a184b78b32 0xbc3a943438802) (w 0x62421f86c28977 0xf3c35045c38702 0x1d1a2e1c7470b86 0x204a2fbc74306d2)))) (q (q (q (w 0x142c46e43a7874e 0x1b561ef86a08d7f 0x286a376c73300c1 0x15a40168359043e) (w 0x27041678a410d7e 0x1afe246850b137a 0x472378c537168d 0x19263a3811d8c92)) (q (w 0x232a37cc079068d 0x232c23e8459159a 0x11f656a85930e92 0x232c23e826b12d1) (w 0x17bc0d2426b8aba 0x232c3a386c30d42 0x11e20d2c26b0eae 0x4743a8426b86b6))) (q (q (w 0x4764658747034a 0x26b20d2c8a70bb1 0x140a23cc54f08ea 0x1924465447d8996) (w 0x12c18545038aba 0x1212324c3330672 0x105a2e1c4890b86 0x3d412e46fd863a)) (q (w 0xd40d486c28e07 0x74620a803583a2 0x1d52128c0d904a1 0x74422c85951192) (w 0x1d5c01a894c83a3 0x40a01ac74703a2 0xd436181d181aa 0xa04103403581e6))))) (q (q (q (q (w 0x84e10985588e0f 0x1c3600780d10cb1 0xb442858611045d 0x1c4e13787388c23) (w 0x1c5607780eb0d0d 0x6ac13e81e7040d 0x105c1a08a32840f 0x1604328434194ea)) (q (w 0x129c40e46519136 0xa9c151860a8e2f 0xc5618a87ea8c17 0x1a4238cc2130981) (w 0xf6405546918676 0x1c6e4ae873a8157 0x1ca238ec0ef1289 0x23fa3bbc72703ba))) (q (q (w 0xeb43dd47eb84d2 0x1ea23f9c7b70e52 0x1fd639387a5075a 0x1fce3fa80030fe5) (w 0x133c37981590c8d 0x1bce00187448c8f 0x1ee23fac7430ea6 0x97a3fdc7a703ba)) (q (w 0x202e348818100c6 0x1cdc3fc83ad0ffd 0x164c2cc87f50fe6 0x5c323831d0b36) (w 0xa8434880630fd6 0xc6c53746479016 0xb44448431b8302 0x10ec22282028fd7)))) (q (q (q (w 0x1a44269834a8fe7 0xd3a405c2c9058e 0x11bc50b43d387a6 0x207653c85ea9027) (w 0x22843a482330349 0x14fc29e85b10b26 0x272415585db0bb2 0xd43a1873d08b2)) (q (w 0xaf40ed85c4834b 0x162c03a41db8522 0xed607983b49053 0x226232cc00f0cb1) (w 0xb442b0436b86d6 0xb0616086068ac3 0xe7227dca7509f5 0x824050439d9362))) (q (q (w 0x2a5a303c0ad014e 0xfd454980af0a12 0x1f4a057c28f0596 0x5c40a47d38bea) (w 0x216e00b8770906b 0x1f02434c0130d21 0x171a439c7bf111e 0x1e7243ac5ad083a)) (q (w 0x14a41c8488583ba 0xea443c0970a53 0x22460e281cb0aae 0x226607680f10d2d) (w 0x2d204ac2690129 0xf6403840b588de 0x22862ca879e913b 0x11a446a48a383ba))))))) (q (q (q (q (q (q (w 0x2272453c1dd0f62 0x14ac1c8489d879e 0x227c1fb87cf0596 0x20342d884770c8a) (w 0x1f743b685d90bb6 0x1e2c155836d0b72 0x87c1e185688a57 0x190c42382330cce)) (q (w 0x176c2d8853f08ee 0x1f743b689c90bb2 0xca43f382ab0fc2 0x24429583d50f9e) (w 0x1164236807106da 0x1f9c453889d0906 0x1ec422781ed016a 0x11b4241407183ba))) (q (q (w 0x1c445040b5879e 0xe6c3a740718d62 0xe641cb8a1483db 0x1ce42ca8726872f) (w 0x7f410084b48787 0x13448d86dc87ab 0x12241c083a708ef 0xe9e23785f3090a)) (q (w 0x1ea4295c61f0f75 0xd0408445db8b1e 0xd062d284d90bb6 0x3c40e78a590db9) (w 0x14ac1a085a501da 0x6fa1a0c58f0f52 0x14ae137810b00fe 0x1e543d48ad70f75)))) (q (q (q (w 0x14ae29587388b4b 0x1a3401f80f30951 0x3e405c898b00c6 0x2e407985a48173) (w 0x1ce41a0858f0b1a 0x1c6205cc52b094e 0x5ec56d85f30bf6 0x15ac1878ac104ce)) (q (w 0x1f940798341105e 0x1b7205cc7390172 0x1c4c01881cf05fe 0x156a07cc0b90dfa) (w 0x9742d4816b1612 0x18642ad430f84ce 0x116407c87e511b2 0xd041d384151006))) (q (q (w 0xc9a05cc0b90e72 0xabc3d440f985e6 0x2e43dd87390b1e 0x2bbc18787e48173) (w 0x39446c85f31006 0x2e42c687d90682 0x113436e40b98e72 0x11c4235804d0916)) (q (w 0xabc1ec86b8855f 0x136238846b009a 0x12141d5838108ed 0x13602685e30912) (w 0xffc20783af165d 0x214244848b0212 0x1ae424384e307be 0x163411787d8855f))))) (q (q (q (q (w 0x163c3d487bb07ce 0x30449382af0f2a 0x16a405c8185020a 0x1eec4928808855f) (w 0x3942c787a9009a 0x9a415780f3055e 0x18dc0688634809b 0x200c13481bf0556)) (q (w 0x1342ad82210be6 0x1ae20dfc8250172 0x2042d142af80e6 0x42402c825c861f) (w 0x18da1c0c2690683 0xc41c0868d0196 0xaac1348221020a 0x1342ad85f31006))) (q (q (w 0x1a32026c1bf0172 0x41401880cd055e 0x134017826d0212 0x112452e404d837e) (w 0x6fe09e830c8173 0x1ffa136c04d0f95 0xabe3e5804d0006 0xe0603d80730d19)) (q (w 0xfe41f483eb0041 0x3c4555402187fa 0xeae076894c874f 0xff4117837b0ce1) (w 0x10d42b643eb85a2 0xe3c29943f98866 0x7840ce41f583ea 0x1b942e141e18a2e)))) (q (q (q (w 0x226a1c7c5f50c62 0x3041f543fd8b56 0x1a4036806b0206 0x240d2875687d7) (w 0x1d54465811d159a 0x40c06088808013 0x28c41df806907d6 0x3cc00482f50666)) (q (w 0x1d04248874d05a2 0x1d1c3aa88cb023a 0x2401a87428013 0x25ea004c7551196) (w 0x5242d681670c76 0x142c4bf88c70b96 0x804282849c823b 0x248415e857d0b5a))) (q (q (w 0x88408b83990fbe 0x52628588dd10e2 0x21dc0c484710b79 0x1d044b783bd107a) (w 0x52421b841b0e8e 0x88408b8399023a 0x142c3a188dd10e2 0x47639e874d0012)) (q (w 0xbd41978aa10985 0x59c1988192834b 0x10dc42388c703fe 0xca427c81a50612) (w 0x5241448291023a 0x237429a839910e2 0x1d0c01a8745022e 0x614248873d0e9a)))))) (q (q (q (q (q (w 0x243a5850b0aba 0x108208ec5a10442 0x1a843a3827108de 0x7643f582850862) (w 0x16841f887f50a16 0x26a20b3c0090d86 0x16841f887f508de 0x4743a381670e82)) (q (w 0x24b4464411d8e96 0x23740a98871108e 0x16ac1fe87331616 0x1cf43a6811d0eae) (w 0x12ec11080090a16 0x142c1aa8116823b 0x1d0c0d48746822f 0x45c43880610c26))) (q (q (w 0x25bc144829111ba 0x1d344e081490596 0x2408e850b0e7a 0x2ce403186908013) (w 0x12c208bc109123e 0x100208ec53b02de 0x243a8414985d6 0xc4c0428b5c82a7)) (q (w 0xd6c1b2845482cf 0x1d24281815282df 0x2d1446a41538b26 0x54c3aa87570327) (w 0x1d544ae8756834b 0x54e0d2874502a6 0x1d14465895d0ea9 0x5ec4288b34834b)))) (q (q (q (w 0x201a100c1530e3e 0x214412b82a108ca 0x1d140a9871f02f6 0x1d5c10088cb0eaa) (w 0x25cc03f8b428523 0xbc10087f50522 0x54e0a988510e3e 0x5ec0d582270d41)) (q (w 0x80403f89728403 0x55c4b9420190da 0x1b9c380886d0402 0x614428415782a6) (w 0x1d1a0abc1570403 0x1fd40048751071e 0x54c01781570e3e 0x1d242cc87f482af))) (q (q (w 0x17aa0abc02f02ae 0x1d1a148c419097a 0x54c175c0f3129a 0x20f4090415382ae) (w 0xa144b78449011e 0x1d0c11082bd0d42 0x2d14281875482af 0x1d1c46a846f0eae)) (q (w 0xc2601787530de6 0xbc1f882eb0fe9 0xbd422c8acc85d7 0x54c3a586f11486) (w 0x1fd417587570556 0xbc1f883090ea2 0xbae0688616805f 0xbc3a180350349))))) (q (q (q (q (w 0xef435f864c834b 0x1d341c784830ea2 0x6a44b743098e7a 0xc2419988750596) (w 0x1d1424182fd077a 0x1d5c0178743006a 0x1d2c22c8747034a 0xbc3a1836902a6)) (q (w 0xbc42287550e8e 0xcbe01785f68613 0x1d0419786d50905 0xc263a384590612) (w 0x29b406787810d8d 0x1d24004871f10a2 0x1d0c58f859912e6 0xda43a88741005e))) (q (q (w 0x2601787430e8e 0xb7c1e888bf068d 0x1d2c17a894f05fa 0xd43a2874702a6) (w 0x1bb216fc02f0e86 0x1e8c1c787510a16 0x101c411857f07da 0x16641b6874905be)) (q (w 0x1cf423584710312 0x6943ab81530e96 0x1d543a287470612 0xbc3a180351196) (w 0x5cc14481228313 0x14ec150885b02ae 0x226c52384b3103a 0x161c2bf85831372)))) (q (q (q (w 0x2417e8805126a 0x6943ab874d0ea2 0x6243a283090e8e 0x232c3aa81530e96) (w 0xe3c0178743006a 0x1d0c3a381a50eae 0xb40ca4009805e 0xd94508402d804e)) (q (w 0x11ac23889f4805f 0x48e2c88008806b 0x1a420a9c5951109 0x8e447741578dfa) (w 0x69622281488313 0x8e63dd82af0f51 0xb7e239886f0745 0x10c42e087d10801))) (q (q (w 0xc4437c86908613 0x11cc20a432f8372 0xd1e222883e8663 0xc434881b9120d) (w 0xd5607983a70ed2 0x1a421b4c08d0c0d 0x14ca07bc0f701ea 0xc3d5438b8716)) (q (w 0x1b2a1ccc7bd071f 0x2a8a1f5c6cd0006 0x95a1fec9f50006 0xc3202bc05900ae) (w 0x16607a88fb0c56 0x230a12bc469104d 0xc3cf43ff89a6 0x135411f44078f62)))))))) (q (q (q (q (q (q (q (w 0x6740ef824c847f 0x228c3d8419d8526 0x103e38487ac8527 0x180a20dc1530f5d) (w 0x177c2d444218b02 0x20bc26083b10426 0x5ec13384d904b2 0x1a9406083088427)) (q (w 0x1742133c14712fe 0xf6448c4309889e 0x164452b8008886f 0x72417f86c088ab) (w 0x3cc4938a810062 0x11de1348213002e 0x17cc24385af0e49 0x11dc394899d0e76))) (q (q (w 0xa3c52b82690426 0x25c403d869e88ef 0x11dc06081050216 0x6ec1098a5704d2) (w 0xcea23bc1230b1e 0x9a44a2803105fe 0x1c342eb80128963 0x12c407780eb0676)) (q (w 0x25743ed85f3136e 0x1b1433e44b18da2 0x1b4417f870d0212 0x1854079862b13b2) (w 0x12c43d742ff84d2 0xbfe2c6847705fe 0x1b4223bc4210491 0x77436644b194ae)))) (q (q (q (w 0x162c02644bb8d96 0x1cd217fc2ff097b 0x243c882d1156e 0x13662c5804d0faa) (w 0x1b6435a8085022d 0x9a424385f3054a 0xa963d284d909ae 0x12e20dec1470379)) (q (w 0xa92243c1bd0862 0x163417f85910b1e 0xacc49942a58426 0xbfe15287c68567) (w 0x1eea07bc0f702ad 0x1ec19d415794ae 0x4140858a4501d6 0x135e285888a8677))) (q (q (w 0x115639584550f7d 0xbfc22a858b0f95 0x84e152858d0426 0x1c8a152c42b0231) (w 0x115614782ff85a2 0x162c418826d0f0e 0x163c3cd44d981e6 0x16343df84d909c7)) (q (w 0x1e1c1f086ac89b3 0x296c59c880a8a07 0x2141a780850dfe 0x134413483150d5a) (w 0xd3e10985030f0e 0x138c0ee8455055d 0x163426c87ad0f7e 0x25743d6434f869e))))) (q (q (q (q (w 0x1f342c5826d160a 0x84c1a7872b0b6e 0x10b4109434f8246 0xb942724213869e) (w 0x10b64738846869f 0xb4a22ac58d0fb5 0x18140a442d38a16 0x3c434841498026)) (q (w 0x740e788b289a3 0x112c22380130032 0x13462688414888f 0x105226cc59d0011) (w 0x135a268c4d101da 0x4ee28589d50276 0x1c9a272c4531031 0x2832281c72505a2))) (q (q (w 0x85405445058d02 0x21a210acabb0ab2 0xdc421f85178032 0x7428b452b889a) (w 0x248c14289388a2f 0x156616881d90c22 0x110e22184530a2d 0x15a2229c3d10a2d)) (q (w 0x145a1b7c6eb06de 0x6bc24283a908d6 0xad4345852a8ab7 0x163c3c142b58be6) (w 0x15ae53384ef0c3e 0xce2088033153d 0x84c2b5878508de 0x15ae53384ef0be6)))) (q (q (q (w 0x1b7a2b6ca2b0f2d 0x84c36c86d31456 0x164602684590ad6 0x2b0408b847f1519) (w 0x1e44277870b04de 0x15b43c5459d8b22 0x15b622c856b0426 0x11fc04481171519)) (q (w 0x15b4277826f1056 0x15b62ce8591009a 0x15b2256c4ad13a9 0x14cc528456d8b16) (w 0x1d64435820b0386 0x15b2299c3dd141e 0xbd44c8456d856e 0x84c3c587850822))) (q (q (w 0x15b415b87910c3e 0x15143c1856b0f2e 0xb2c24d44118b1e 0x264417a80890696) (w 0x16fa1a5c48d0a16 0x22413786d1123e 0x134277834b0b1a 0x16344c5434b8822)) (q (w 0x224277811711a2 0x19ec1a586d304de 0x104427782130b1e 0x9bc1aa41178aba) (w 0xcb44ae804c8697 0x10441a587b704de 0x12a2026c117056e 0xf7c35d403f807e)))))) (q (q (q (q (q (w 0x13bc3478063151a 0x9bc0448b390cbe 0x45c006803e822f 0xadc04488d10696) (w 0x13bc2b58213009a 0x1784256403f8822 0x163427a404d8a16 0x25208bc2130b52)) (q (w 0xca413481170a02 0x1fba08bc2130e5e 0x17ec39d873508ca 0x84c39781170be6) (w 0xcb617384a8822f 0x12141e884690405 0xba1a5c8970916 0x1fca1e8c21308d6))) (q (q (w 0x1046244848b08e2 0x1fcc101846b0909 0x10463188411079a 0x1c9c256c0030e51) (w 0xf0e00183c289eb 0x142c280c5990e59 0x15b62c787368ad7 0x1b0414780e10011)) (q (w 0x245c37a820281c3 0xf6236803c8b23 0x22f2069c0d30011 0x11cc24f459d851e) (w 0x3640d2449f86ca 0x1cec2fa8410834b 0x14fc4d185668823 0xa6614c80088a7f)))) (q (q (q (w 0x220aac1550011 0x93c00440db81b6 0x3360668008849f 0x2206bc0d70011) (w 0x8f42cf45978b2e 0x166e2cd80088b3f 0x220adc15b0011 0x8f40b1426384c6)) (q (w 0x5a611e816882c7 0x2214dc29b0011 0x25f40044295852a 0x169611e8ad28b47) (w 0x38a2d7ca3b0011 0x7cc00440e3847a 0x9d613a800883e7 0x22130c2610011))) (q (q (w 0x7e400442f785ee 0x57e11e815e83f3 0x222dbc8590011 0x8f413f42238446) (w 0x9fe2558008847b 0x2732004c5590011 0x93216bc2d710ca 0xaea255c0c50ade)) (q (w 0x114428b42bb81a2 0xdfc25245598882 0x114a1bfc5210af6 0xb541694453878e) (w 0x142c3098497108e 0x98613085b685a7 0x29542298af9005d 0x122a017c46f0912))))) (q (q (q (q (w 0x225c06e891d0a92 0xc44547832e892f 0x1640678346865f 0x5c1ae401b8036) (w 0x1664fc801b163e 0xf7444885fd0909 0x11a421781130906 0x163c05c85950026)) (q (w 0x16400d88890022 0x4600d89f9039e 0x2be41b5855d0a2d 0x222402c8011094e) (w 0x6e00b82c68023 0xc1a02cc5ab167d 0x10ec22284491112 0x80412740118022))) (q (q (w 0x11cc2f1411381ae 0xabe0ee82ae858f 0x482183c3eb0db5 0x115c1d442a5854a) (w 0x122a1a3c35b06ca 0x1aaa1aec9170c02 0x1aaa007c00f0932 0xc243dd43498692)) (q (w 0xc26142828f0d9a 0x1b321b5c2690215 0x3e007836b01a2 0xed40ab80950f6d) (w 0x1ebc00787290b16 0xd240608476801f 0x1edc137828f0a16 0x20a43dd4095856e)))) (q (q (q (w 0x1ee43d7800f012a 0x1ee42c687b90246 0x34c085400f8f5a 0xade0698104812b) (w 0x5142c2811d0ebd 0x47612682490282 0x1ce21a4c95d0785 0x64e20885950326)) (q (w 0x17f43f983430915 0xecc42685950206 0xbd40d281890e5e 0x11a420b873b0a2e) (w 0x3cc22c846f08da 0x64c39a85a111aa 0x16f4238871a8327 0x64c39483c30d82))) (q (q (w 0x1ca20d2c69f079e 0xd0e20881930692 0x38406d856b08ed 0x28dc28040e18182) (w 0x38420082cb09b2 0xd0c0d287350fe6 0x3860c987290786 0x1caa0c9c04b0c1d)) (q (w 0x114450c40e181c2 0x386070856c834b 0xcec08486c51491 0x1cda1a1c0f304d2) (w 0x77c2b243498b1a 0x87e146821f048e 0x1642028c05102e5 0x1cac1b5c5f910c2))))))) (q (q (q (w 0x232415787390e52 0x186439a80e10e4e 0x127c05a82028787 0x1a7c0eb846f1022) (w 0x1cec39584a708de 0x45c39b43c38786 0x45e07087270006 0xc1a444118e4a)) (q (w 0x1c9c1e18729085f 0xaa450543c381c2 0x17d43ba82028553 0x11f4265854b0fa6) (w 0x38439380030e52 0x1ce2222c2130e6e 0x11f646484578b26 0x11f439d84450e55))) (q (w 0x75a222c3c30e5e 0x18ac10181af169e 0x2d42dc821301e6 0x1cdc22284f50e56) (w 0x3841e1872f0426 0xd7c4570d3e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,15089819494550180372486),(4,55615199897253658359308340),(5,92914571714612),(7,14362280022),(8,123709488275657),(9,119860593524869),(11,163),(12,119860593524871),(13,108311694327940),(14,119860593524883),(15,85771705958532),(16,32039928803546089866297350),(21,563012081533165641),(22,37936372719621),(23,1153061707440644297),(24,12349259909),(25,9445881510103007027400),(26,9408852910117939150934),(28,139649050722388),(29,1148548761762758818),(30,9187564039927376830671),(31,136904298537032),(32,932341889620869256),(33,59243748473242993550229637),(35,88255274419400942389723140),(38,4612194980716322717749),(39,51132458672198),(40,32039153918680209994088487),(43,104465953792135),(44,314474552710721136029979852844),(46,67627347927078),(48,279808000370424893023302664236),(55,7637857377803532640389),(56,1139537164662710374),(58,139104865665144),(62,3800484189480675614761),(67,324269069379354628),(73,1148557008704381135),(74,101165606961204),(77,8154397711225463095432),(81,69827176136751),(85,8301958167859664371848),(87,70126146709430938404036629),(88,69826572156969),(89,52232104517700),(90,1013430876867518609),(91,126458267238534),(92,1013427027636887685),(94,846763051743076492),(102,10000425012),(105,10537312308),(107,10000310324),(109,14295408692),(110,9150598491985956544632),(112,14295564328),(113,954848892909838389),(123,1080990918591529092),(124,38552277396536743466215520819259424900),(137,846769649685143604),(139,1013402280974164008),(142,2292174759633242354063866371145734),(145,2039860),(151,9372026980913873535142),(152,14429962406),(153,990909029432852621),(154,1153061708514517182),(155,32947139713126520442175554),(156,72544293960510362747117716),(157,7858979576872180686908),(158,1013431975708008605),(161,463924642991120452),(164,8043739796118229385349),(167,123155839623302),(168,10773348923201055662084),(169,139103522553943),(170,95119098552372),(171,76170222351147474696445993),(173,92919806599220),(175,1144053409075879989),(177,774711505958502453),(178,1026915284316102793),(179,64987179291709346206105745),(180,1026915284114505781),(182,9150598490336890331256),(183,1135030266232471759),(185,32038674249289998237229062),(186,1324114368627269641),(193,1035923583082487942),(196,572019281996005446),(197,14647097636781151133702),(200,631406548569683750159671115912),(201,15089756444153048276996),(203,959367885767114885),(206,572025875709927444),(207,463924642588205063),(209,1328598175166021636),(210,7859236316688510255249),(212,123709353918621),(214,752157769398411337),(215,1031445272221958184),(219,1135043454063018071),(220,127008023060627),(221,16711843924),(222,8117526714682196795433),(223,557140121105158536195325837469),(224,1769972931565568044),(227,74961886858860704970645526),(228,968362990125498500),(230,454910297179234340),(231,118207298977924),(232,117108525678728),(233,102266259734690),(236,4612194980716322824252),(237,68727664525357),(238,16979255381),(240,572025878931587117),(241,77078171598925696362324088),(244,1153054010859290769),(245,9445818464106941382829),(246,69827377619015),(248,628946386297930151885490462885),(249,11745280052),(250,138554371768461),(252,1139511871801630772),(256,12416524340),(257,981897982156013608),(258,1035932380249333928),(259,472950223541155074972583215240),(265,2040039),(266,76775645059159007155069068),(271,508967234589573165),(273,761194658420269108),(279,454910297112125460),(281,279807395833728110513388732462),(284,138552828133500),(285,1148550411634647238),(286,76170443977819527712964661),(287,1085494515132039330),(288,10847149439983603220503),(293,1026935627428962436),(295,846777896022474804),(296,120960574365829),(299,77380144799410672321093833),(304,77077544157392071705133108),(305,1515572),(307,64379912066941720128299049),(309,139653010940109),(310,16913473660),(312,990895282651799685),(313,4026925103),(314,11141300276),(315,16979722340),(316,88859811116179601865359365),(319,11342503988),(321,1121528813937500344),(328,77077544396111991228653718),(329,139103657705574),(330,851275997957562420),(331,1139514621251829917),(332,103915459944500),(333,139100905775156),(334,86321663098964),(335,88255311515560969450618884),(338,6936813527567078408332),(340,69826572435503),(343,8322211925),(345,140203236196527),(346,9408961005855583051933),(347,101165607075892),(349,7231862353554427674757),(351,77380587498685011130130452),(352,1787980734951661572),(353,77380661434357069687046301),(354,16912310325),(355,1153061708313092311),(356,896305396087570564),(358,563012082606710829),(359,563005485335814217),(361,20771479608898339994623588610886451244),(363,454910295165534213),(364,7822077086474584399959),(365,1144039658067099735),(366,4685981958111545188425),(367,5172559208745083154613084496306308),(370,68723436593188),(373,86321730297989),(374,584377824689800799288105926788),(375,1026932878649892996),(376,1026937276696404100),(377,70126110207823037634510980),(379,6789185535631103860788),(383,3726625148993857298473),(384,463924642588180487),(387,136353804877980),(388,77379960331966627763953717),(389,12027736550504854511622),(390,8043748802220925706402),(391,110511455912069),(394,127558852616327),(396,123709488226439),(397,140203236384903),(399,1035945575865450695),(400,963883583378350214),(401,1035941177416278150),(402,1035945575462789254),(403,1035945575865442438),(405,309519165997544756919495245870),(406,574473699359210129509103747205),(407,8855477605105967636676),(408,140202431144086),(413,101165003055217),(416,12349259911),(417,75263565127653420025389096),(418,9445881440274957778966),(419,9445867996554674692252),(420,125905356652584),(421,77379554481079565491175464),(423,20771337532981402851932600449441513476),(425,123709756727431),(426,131955825385656),(427,4612194980716792684617),(428,15053020595190753755202),(430,633901773822875877823273894008),(432,68725584339012),(433,932334193106534532),(435,572013783632502857),(436,62871743385663950638071941),(437,9335137992516717314088),(439,34156139355739092567851049),(440,1013431426018943123),(441,20605326119331164229889256190315429929),(443,32989308690452),(444,328789163828887559),(446,8302034753244128411688),(447,77380144830940816575168676),(448,1134987380178100348),(449,1153060607928934588),(451,1067478469435760772),(453,1135037413527888044),(455,1144030862041358423),(459,69827377635407),(460,1144031967324389497),(462,38387564191840378496204836),(463,38387453479846891496267846),(465,7933005284632488460420),(466,572019280922140745),(467,118210990375047),(468,140752589652175),(469,140202833797267),(470,563012079989465129),(473,15503908999),(474,10134519894),(476,131957436235919),(484,4575301489270905651248),(485,563012082741321796),(488,9445881520549575532763),(489,8892375591354986168456),(490,56629546967087),(493,8892253978219175354504),(498,572025879736918108),(501,117661972529273),(508,309518863655422903468123865154),(510,8043744303019680432249),(511,1085494517279514710),(514,277331515939669825596911108140),(515,1035945576267456614),(518,1148557009174143191),(519,16980377814),(520,1013419878596141096),(525,139103523487844),(528,68726724927539),(529,9408979019704269529200),(530,62129655373872),(531,1085493418036633764),(532,1008928926910300366),(533,121508518387858),(534,20771337592412197324946041076980236332),(535,1031416679483744296),(539,1153045213423575185),(540,9408956494009484279928),(545,1139542661952815261),(547,1139534415615705294),(553,1080987620258488521),(554,139654687866980),(557,1148538315932745878),(571,563009331076177940),(572,1148557009375387855),(579,7858875980883054469161),(583,1144050653183541335),(585,680100174420918345),(587,77380403053824954267312248),(596,70126184003803232857030790),(597,46733271146501),(598,963862687354888232),(599,60480052314163),(600,8412417927880485806121),(603,959378884239335556),(604,4612140932571314167849),(605,139102583947420),(606,16711950460),(611,9408924972660920205478),(616,131956295262340),(619,563012082606768164),(620,1744948),(625,16711942228),(626,76472601794365677871710348),(627,69826572550191),(635,9371959419221404950654),(637,1035946125218201748),(639,876630),(641,7822320299544079278120),(642,8560302679977648242821),(643,77077839584549018143350918),(651,131956026753228),(652,1148557009844371528),(653,1139543211977023645),(654,463910897015136263),(655,851235858467405865),(658,9445872508950931939516),(660,72845898136035275568423052),(661,1080987620459790493),(664,55614388123412028533055556),(665,348491351827671135010800860878326105473225),(671,572024230469304367),(673,314473646016437503046470615084),(674,136902620250184),(675,13503584177088541343790),(683,1080995317645164718),(684,1080985420899664029),(685,9445881515600766533777),(688,454914145604149284),(697,139653010137175),(715,2072628),(717,1876020),(718,68725651185684),(719,1135043460841766965),(721,564567155771016736374351102004),(722,138551150108725),(727,101164801630260),(729,896317491789316228),(730,936859236700815505),(734,1013431976244936861),(740,1148550411634647206),(760,1148554810352017592),(769,68727664902197),(770,995412629462950021),(771,7674773355910401163398),(772,8855464086055177527368),(773,213862125658156),(774,69825901289545),(777,68726725238869),(778,127008694264015),(780,69826572509278),(782,16979525732),(784,3318037),(785,1121528814003601508),(786,9445881515601101832366),(787,3219749),(788,3252517),(789,123709756727446),(791,3350821),(792,1153054010859233485),(793,3252519),(796,127558852419759),(798,1783483730447679532),(799,1819512527466643500),(800,1842030525603495980),(801,14499618272979467206722),(803,77077876478045411832119428),(804,98531217821736868141146180),(805,68916446482412814499717262),(807,77380661434351571055165597),(808,563012079385419817),(810,3252551),(812,1013422626637512837),(813,1148550411231879313),(814,14610298737421724516418),(816,18279035132505849540092631231546671108),(817,9150242665829321703544),(818,8523726907),(820,1004359347591594057),(821,119688268305299409180672066),(822,633901768398830479986183807017),(823,12752191651),(825,10134478935),(826,2515296119950599907164331102814244),(827,1134990129024237692),(828,756685010740740136),(830,1026900988382969956),(831,69826572509271),(833,900800198816596040),(835,954843394345042004),(836,9150413809213103980664),(839,1143994578694602878),(840,131951194325124),(841,963850593599782998),(842,1035908187637710950),(843,123155101302916),(845,4685981961960171225126),(846,80274013601924),(849,67),(857,16980377700),(862,1153061707440685271),(866,14429528199),(875,1148557008301646014),(880,140754602934335),(884,1153054010859307153),(885,486444289657053225),(887,454900949786730532),(888,572019281995808830),(897,118209849376915),(898,68726255427661),(899,860284847150874779),(902,123708816728197),(903,17114603735),(904,77078319244940828349309135),(906,116558367064148),(907,20937612818534210775861838628795260994),(910,15503655047),(913,454900949786730537),(921,8389492795),(927,1085494518890438791),(941,138548934582325),(943,2150098844208105591415719610859524),(945,2150098844208105591415721020260358),(947,1117012568181407864),(949,1085493419378811013),(951,108312768209028),(952,140200551743650),(953,136349576364152),(955,1139528367697362984),(956,1116972980930379896),(957,2213848006566183337993),(958,8117526762517462917253),(959,139103322218580),(966,3726625148993387438100),(967,68725584339004),(986,1148519071593283734),(994,123159597719686),(1001,1148550411634614491),(1012,6788865745418380304457),(1014,1153061707440586959),(1015,4685981958111276752969),(1016,508963389520404559),(1019,120960574849181),(1021,1139547059529613432),(1026,463922444504809545),(1027,69827377741886),(1029,69822882403525879189782660),(1031,572019281995980887),(1032,1013431976714641553),(1033,9408924968811891450001),(1034,1153061707238965410),(1035,572024230469492798),(1037,51682885394454),(1039,69827377725500),(1040,1013428127551529110),(1046,8560329695528098078856),(1048,127008023060630),(1049,55531042119757),(1050,140754602934444),(1051,1031448024156020871),(1052,9408852905719019782279),(1053,1153058409979388088),(1056,1153054010859290825),(1057,16979525716),(1059,262470492037476332793191841836),(1060,1004359347591520278),(1061,118210990096519),(1063,963872030854643752),(1064,12415565864),(1065,70126110207819738898301060),(1066,2089330846582458981830818015526916),(1067,69823015288879),(1069,17114325164),(1070,959377233897767045),(1071,1153060607593250925),(1073,69825297342526),(1075,1153060607928959133),(1079,999920078253432979),(1081,8486529217771300364329),(1083,959379434061930644),(1084,110510986133649),(1085,68723033915428),(1086,69827377725493),(1087,454896551270432809),(1089,101165606961285),(1091,72845898136035275568423069),(1092,123709488226505),(1094,13825794191),(1095,463926291520200745),(1097,486445391383535689),(1098,454892702644117542),(1100,123159731953796),(1101,68727664943149),(1103,454914145604223049),(1106,67623992074260),(1108,68725651431484),(1109,563000536661000252),(1111,508962286787174438),(1112,382843355278901268),(1115,141303955832982),(1116,7674638263315883761806),(1118,563000534983155732),(1122,68723637919792),(1124,8523849822),(1126,6494042135699504857224),(1127,1761375),(1129,83018967040070),(1130,1818839),(1131,1035929081043288231),(1137,217710416355372),(1140,16711942244),(1141,9445818464106941358256),(1142,495452589698629654),(1145,17047216301),(1147,123709488226502),(1148,123709756727494),(1149,14430027923),(1151,13356171399),(1154,56630419439654),(1159,62126568210473),(1160,3394583760616297144391),(1167,110513267908741),(1168,563017031214735420),(1172,12349390871),(1178,463922444504735766),(1179,8707854109071897624645),(1181,8855473099851636269140),(1182,463918595878494230),(1185,1148541614467629206),(1188,2028404386586195586886435954900998),(1189,60480052568102),(1192,572019282331623472),(1193,140202632265839),(1195,8892344050210917417096),(1197,463926292795432998),(1198,8523849815),(1202,125355601207437),(1203,14942340133497879494722),(1206,8560194562796909822084),(1212,4612194980714644938793),(1216,382843355748802580),(1217,2150190453584585897409895756611588),(1223,140202162643145),(1224,572019281996062790),(1226,8892344050210917433480),(1232,8389361723),(1235,307042983687519092713074475052),(1236,127008492937417),(1239,1153061708514517214),(1242,633901773527669423098173825172),(1248,59380540940356),(1252,8523595835),(1255,1148550411634532553),(1257,37782953708079925550268453),(1258,563009333827764284),(1259,4501446957881608257557),(1261,77078319276465475716628670),(1262,118207567093831),(1265,29140078370836),(1266,1153061708514468047),(1269,1148557009174143198),(1270,2271899778577775274351287710793772),(1276,14430052487),(1279,50583642480708),(1280,56631627382820),(1283,1035941177416278183),(1290,69827377872990),(1292,8117490733720443977873),(1295,14462814868921438027822),(1296,140202431144134),(1297,4612194981816908292169),(1298,1148550411634417862),(1301,572025879736934494),(1304,454910296508121096),(1306,8486515702033475092617),(1307,563012082606833717),(1308,563012082607030325),(1310,1761478),(1312,508963389319012425),(1313,572019281996005438),(1314,12349243527),(1315,495452590436966473),(1316,756691059061342248),(1317,1035932380249309352),(1318,572019281391935567),(1319,454917444139032612),(1322,1153054010859307209),(1323,563012082606710825),(1326,990909029500035205),(1327,495452590638293065),(1330,1013430876867518665),(1333,986374640124461203),(1336,990895282651840645),(1338,14430101654),(1342,122608030015634),(1343,62126568210477),(1349,1139534415481462938),(1351,936859236700815493),(1352,62129789599785),(1353,68726725247029),(1356,9150634525732254580777),(1358,110510986133639),(1373,1144046262788145329),(1377,1116979029250982008),(1382,14899929286),(1387,463918596079820822),(1395,121504558719036),(1398,123155436847236),(1400,62127776063527),(1404,1040455223679312073),(1411,8412679160296561352741),(1413,572024230469533775),(1416,123159933731020),(1427,963883583378350217),(1430,454892702644117512),(1434,14429913254),(1436,12349235336),(1438,572025879736934462),(1441,117110337503365),(1446,968391030222250120),(1449,69827377406000),(1450,1044949476249747601),(1453,14429913224),(1455,309517956776590750106926620691),(1458,2150190453584401461496005454520324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2510930 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x75e47c83530645 0x14dc29f8af100b9 0x117c233835880bb 0x12b446781ae86a7) (w 0x6be1a480e10e4e 0x75e109836503ad 0x10fc101846d11a9 0x1ca436081af089a)) (q (w 0xeea08bc725022e 0x3d420c420f841e 0x45e08b872a8693 0x1c9a010c18b0041) (w 0x80a1b2c0e1085e 0x1cac0d7844d087e 0x19e41748a8e8777 0xc341e3882101da))) (q (q (w 0x1b04226843f0776 0x1cac1b28729106e 0x45e37181af022e 0x10fc101830d11ed) (w 0xdf20d7c6e3089a 0x19e432c820308d2 0x6bc532832901da 0x78402c430d9492)) (q (w 0x1cd42fc87390556 0x80c1b689911392 0xcfc241845908d2 0xd2c532872105ea) (w 0x1cbc08b872d091a 0x6e41d5873b082e 0xc3418781030cf2 0x1ce202cc1af1492)))) (q (q (q (w 0x13ca0f0c5f91192 0x169c22c81e11062 0x20e442984130e76 0xc4c0788079074e) (w 0x6bc1a58059001a 0x166395811701c2 0x10c422783e50e71 0xb4a0d7c1170e5a)) (q (w 0x226c39984e71616 0x165a0f0c50b0b56 0x12c31e822f0316 0xce419982a9149a) (w 0x14f41df80b30cca 0x1c940f087390a06 0x38439381170e5a 0x1752059c7310e42))) (q (q (w 0x8cc2d889ff083a 0x19942b185670436 0x14dc25f872e8467 0xccc17a82330a6a) (w 0x1cb407087270e42 0xaac4314233822e 0x11644e482a9108e 0xf0439581af0906)) (q (w 0x1cc40598233077a 0x168427c85030e42 0x16439280e10aba 0x7e2059c1170e5a) (w 0x128409f814b10a2 0x78439c80b30a1e 0x1c9c28187210e62 0x45c396805901c2))))) (q (q (q (q (w 0x52e06282d68167 0x2ce059870f0e75 0x1caa0d7c5970e71 0xd0c34f40b38166) (w 0x1ce2059c0b30e6e 0x1cb428a81e186d6 0x1cac0598735022e 0x195c002822e83f3)) (q (w 0x126c02586490b06 0x20cc19983391126 0x100c393872103f2 0x38402c85030e4a) (w 0x161a881170e5a 0x3843938705035d 0x1600281170e5a 0xfec14783e9134d))) (q (q (w 0x22a44d3404b9302 0x269a0d7c3e907e6 0xfdc4e98589083e 0x12c1228243035e) (w 0xf1419c404b83be 0x18bc333829f004a 0x1ce41b083590c86 0x28040a1804b0b2e)) (q (w 0x1c84398848d1382 0x38428187250e4e 0x16405981170e5a 0xc2c518404b800a) (w 0x194c14f8001004a 0xfa41ac86430c5e 0x28c2012c583149e 0x42a0a1c339072a)))) (q (q (q (w 0x50c03480d310a2 0x1c9c3908731004a 0x38428187250806 0x12c00281170e5a) (w 0x2d7c063402580b2 0x126c14f862d0c42 0x1ce4014850307ee 0x45c396822f0b2e)) (q (w 0x16439280e10e4e 0xa14428824e818f 0x140c063849513aa 0x30409f85970e72) (w 0x45c3968025045e 0x16439280e10e4e 0x17e414d85d0818f 0x199c1e286488287))) (q (q (w 0xd8433586430caa 0x132412a8942835f 0x11bc2fa854b0bd2 0x77e17a81ed0e76) (w 0xe5c34f88130e75 0x1ce40d781df0666 0x31c25085090286 0x1cc401283f70862)) (q (w 0x1c9420187270e42 0x45c39680e10a06 0x1439580b30e6a 0x1602c804b0e5e) (w 0x12542dd824313ad 0x275437789811156 0x3842818727051e 0x1402c81170e5a)))))) (q (q (q (q (q (w 0x1cac059873503c2 0x13a43888532800b 0x1202012c2130bf6 0x10fc299804b88d6) (w 0x80a02cc3dd06be 0x9608b80e1004a 0x164012844d1081 0x84c3bb811709d2)) (q (w 0x1c9c00187370bf6 0x96002872901c2 0x16600284110e51 0x1cec2328a2b055d) (w 0x1640128735056a 0xc39b82130e5e 0x38439380050e52 0x111a002c6c10e56))) (q (q (w 0x112c2924025887a 0x2ce234876680b3 0xe7a063c20704b1 0x3861cb854108c2) (w 0x104a08bc5370d35 0xa3c0264143837e 0x26841fa8376809b 0x12bc12341af8512)) (q (w 0x3140c58151060a 0x260c18041bf8c52 0x8d411b8145023a 0x476124824d0b0a) (w 0xce419980230325 0x1eac0ee87bc8047 0x130428384c48327 0x20043f787e283bf)))) (q (q (q (w 0x77435541e18f72 0x1fc1da41ed8d52 0x9940bb80c704ba 0x1bbc14b813f160e) (w 0x1ebc37d83090ba2 0x4fc11f40c7889e 0x1bac2508293000a 0x1b3406385091126)) (q (w 0xb442fc86fb0b2e 0x1ebc3c285950f32 0x146c36640c78b26 0x6d400240c7818e) (w 0x202c1ff8690836b 0x80e2d786b683f3 0x1de2103c0f303e5 0x105a076c0ed01e2))) (q (q (w 0x1dc002405b80b6 0xfc4bc800480ef 0x8ce2918576807f 0x7e20d8c1b10009) (w 0x1efa0fcc4030372 0x98c3da42378b32 0xc3c9423f81e6 0x5dc14a42438f0a)) (q (w 0x5de100866f04b2 0xa6404780bd0549 0x2d6c36640bd838a 0xbdc13186cb0016) (w 0x98c0e1815509b2 0x48c183400b8106 0x22344ca42018446 0x1a4434b8363045a))))) (q (q (q (q (w 0x136410042238106 0x1ed412c80eb0446 0x5c0058771047e 0xc1a005c27f04c6) (w 0x644079825502ee 0x1fc08981010246 0x98c06b815b09b2 0x3ac06681048227)) (q (w 0x9fc13181130d3a 0x9d2005c0170016 0x1de2089c1f311ae 0x6a438a415b8406) (w 0x3ac077801f0ede 0x16bc26c86a882ef 0x1a4a0c8c26302ee 0x64400186ab0b5e))) (q (q (w 0x3cc131812302b6 0x64600b80eb01de 0x81412c88cd1495 0x23405e807b0ee2) (w 0x1b3c356869701a6 0x5c07780eb0322 0x2c089800b04c6 0xf5c294400b84c6)) (q (w 0xac421540bd812e 0x2594214811913b6 0x136417b85a302de 0x34c1598261052a) (w 0x98c00b80eb0b2e 0x3cc005859b0426 0x64436741138322 0x98c15b41138226)))) (q (q (q (w 0x35c066801e82df 0x1c740b78105019b 0x646005811304c6 0x3ac00f807b0d31) (w 0x8060828a450216 0x80406680ef0681 0xc35440cd84c6 0x592100c6ab0d6e)) (q (w 0x166c17b88f30332 0x98c0f9825b04ba 0x5bc0664165802e 0xed4001817682df) (w 0x1ec26c820082ef 0x3ac091815b02ee 0x98c0b780f301de 0x334069810b002e))) (q (q (w 0x16bc35640cd84c6 0x98c07780eb0d2e 0x594080415b819a 0x3340ad86cf01a6) (w 0xfaa069c19104c6 0x17e402c415b8b2a 0x5961af84e480b3 0x120b7c3e10b69)) (q (w 0xf74229419189da 0xd6237803483e7 0x522101c5f307a1 0x11d44d440df81be) (w 0x81603d82ba8293 0x27b2111c4fd0809 0xa3c23b424589fa 0x28e2d580a2849f))))))) (q (q (q (q (q (q (w 0xdba070c30301c1 0x99c24342618a1a 0x99e137800484c7 0x12137c4eb0009) (w 0x8a40024227844e 0x5560aa80048453 0x1213ac4ef0009 0x133c002427f89c2)) (q (w 0xa5626a80048513 0x1214cc4db0009 0x894002422d845a 0x69e0d38004844b) (w 0x120cdc19b0009 0x22400240838106 0x1fe03f80048113 0x12132c2650009))) (q (q (w 0x5f400241a18342 0x5ee0bd800482fb 0x120acc1590009 0x664002415d82ba) (w 0x5e60bc80048333 0x120d5c1ab0009 0x6140c140058366 0x58e0c281628307)) (q (w 0x22a0d9c1850461 0x108443d408b830a 0x8c61478486830b 0x6c34b81a9003d) (w 0xb640e786928037 0x9bc141401b8036 0x9a43bc401f84ce 0x17ec34b426f8036)))) (q (q (q (w 0x1de4348826f0b52 0xf9c298426f8036 0x9a42c7868705a2 0x13a434182130d2a) (w 0x1a4413784dd0cfa 0x3a137c01b0ef2 0x6c00b826f0392 0x5c16484be8037)) (q (w 0xa5434786910a96 0x8b44ab41c98d22 0xa0e044800484df 0xa6e13280890361) (w 0x74a14fc2651669 0xcb2112c229044a 0x6441a642a5801a 0x68412e42a98112))) (q (q (w 0x11b405941a184ca 0xace2f682c28167 0x7400c80130035 0x764b3863e8027) (w 0x15605680550151 0x2ce408480ef0035 0xad402b801a856b 0xbf4482893c80af)) (q (w 0x40368278856f 0x1e0a000c6330582 0xa40a8406d8b2a 0xa2c11a82e50492) (w 0x6a0a8c6270382 0x142c13142798196 0xaee1468a7e84c7 0x9e2160c0830211))))) (q (q (q (q (w 0x3cc08481050d8a 0x2972161c03104f3 0x110416f42c98c0a 0xb464c782c91442) (w 0x1bfc168898f1621 0xb4e031810285a3 0x43e08780eb017d 0xb2419e82d30d2e)) (q (w 0x21dc58884410fee 0x9940da42d381aa 0x1f1c09f82250322 0x1f0443983cb1402) (w 0x131216bc7bf0dfe 0x1f1c131829902fa 0x26408d417d944a 0x4443e382a907c2))) (q (q (w 0x21cc16b83cb038a 0x1e43df817d0f82 0xb2c169810f0d2e 0x136458884410fee) (w 0x21dc168840f0f96 0x266164859901aa 0x43e07988790d59 0xcc205fc10d017d)) (q (w 0x11d446a410d81e6 0x4363d6810d1622 0x1654088c2310f95 0x46e2cc87bf09b2) (w 0x15d20bec17b053d 0x72414a80bf044a 0x13ec2e9854b0766 0x22641c3824b0236)))) (q (q (q (w 0x114406f85990802 0x1bfc086835b06be 0x2fe3cd87ad01aa 0x9a420b88ff0645) (w 0x37e53a821301e6 0x248406088a501b5 0x3ac2d940db8276 0x42e03f810a821b)) (q (w 0x58a08dc07f032d 0x1f14083416383e2 0x1ab20cbc96d02f2 0x137c1e941c9845a) (w 0x277437841f185c2 0x53c367422d9486 0xaa65a182b484c7 0xa7c51e83af140d))) (q (q (w 0x8340c1429f91aa 0x3d4381825b041b 0x3ac0d6825c81eb 0x99c03b807f0d2e) (w 0x8ba0d6c2130f82 0xf9c07281070182 0x99c10987c115ae 0x138c2c687bf035a)) (q (w 0x20c35641078f0e 0x8be0bc8262835b 0x1f342f883cb0f8d 0xba415787bf12ba) (w 0xa94254879b0596 0x84c3e08403001a 0x41c13a808904ce 0x163c07c8852801b)))))) (q (q (q (q (q (w 0x224109858d02f2 0x22413381b104ea 0x5a409140f984ea 0xc9c032800503ca) (w 0x99c109885305e6 0x163c07c82750112 0x100c083800d0b1a 0x1f1c2f88572801b)) (q (w 0x1efc3cd82af14ae 0x342c6858f0246 0x1f43cd406584d2 0x3403287870b1e) (w 0x23a409182130f82 0x141528196801b 0x103c4ae87ca80cb 0xc3cd40f98806))) (q (q (w 0x41e00687c909b2 0x12091c0830201 0x1ed20b4c17b052a 0x5640ae817915da) (w 0x1efc13f81b5000a 0x20c0b487c11296 0x7dc10d87c70d5a 0x99437f821703f6)) (q (w 0x9ca0cbc28f04e6 0x41c14781970432 0x1f34201840f0f96 0x252c11b41f781f2) (w 0x343e480030f36 0x96e145837683f7 0x9ce205839b0811 0x287a13ac8490bd5)))) (q (q (q (w 0x256c40281510742 0x7dc07c87c303f6 0x546201840f0f96 0x256c0a8859b0f7d) (w 0x157412e817b0f82 0x1f3413287b503aa 0x9720a8c6ff01f2 0x24140a841fb82f6)) (q (w 0x1f0417e892902d6 0x54613280e503f6 0x5ac0bd82b70f81 0x70402789a0854b) (w 0x216c34281d50c86 0xfb41d082750a8e 0x23b449e89350a6a 0x1fc086404f85fa))) (q (q (w 0xa540b481fb098e 0x544152804f0f82 0x1f2c3e186ff0eca 0x15740fb8403081e) (w 0x3e613280f90f9a 0x2240c8816900c9 0xc3cd80f90f0e 0x343e484030dfe)) (q (w 0x17243df406584ca 0x1960e4806481f3 0x43649e81291009 0x1e6c201840f0221) (w 0xc3cd8065046e 0x196083800d0f92 0x1f2400182370f35 0x49c40d400d801a))))) (q (q (q (q (w 0xb9443d88c5003a 0x760c285130a22 0x4460bd82890989 0x9cc3e0817b1251) (w 0x15fc2d688470fe2 0x180c166826506ea 0x41c52b8a371526 0x1ccc0fb87c30eca)) (q (w 0x1943e3800d0a16 0x36201840f0f96 0x179a032c17904b9 0x157423982c70846) (w 0xacc3674107881e 0x11e437f81071622 0x19b2083c7cb081e 0x15ea0a8c147039a))) (q (q (w 0x5e613f85230452 0x153c2bc82331531 0x10ec0254185879a 0x89c11781aa8097) (w 0x68408081590d5a 0x5c13280f30f6a 0x6a0acc5a109e2 0x2920c8c07700fe)) (q (w 0x140f78041111a 0x1ab40418227036a 0x99400b80f30f6a 0x11a020c40f02b2) (w 0x29040df86290b0a 0x11e03088470c7a 0x96c35680c10245 0x754015878f008e)))) (q (q (q (w 0x288c0cb87b50956 0x1f2c13280f3051e 0x1e6c3e087870f8e 0x1a8c00b840309fe) (w 0x343d6402b8082 0xae069802b0083 0x8e06183f50045 0x11e3e585ed020d)) (q (w 0x3040a780450ebd 0x1ed40ea81ad0202 0x1d94132819701e6 0xc3d686ff0f86) (w 0x11c367828f0956 0x55417b86ce814b 0x214437f823f040e 0x1e6c00187ad014a))) (q (q (w 0x9945ad402b8056 0x41e1d58191014b 0xad2038c0710da5 0x804041833b01a2) (w 0xc3db85a104ca 0x48e015810707d6 0x68a083c1070055 0x91c4a48241029a)) (q (w 0x1ed42c3858303aa 0x39407380e9021a 0x1d742f78265068a 0xcaa073c79905fa) (w 0x160c1f686031482 0xf5408682a30afe 0x157c523414d85fa 0x15fc2c188c50c06)))))))) (q (q (q (q (q (q (q (w 0x1ea40a6c10d029a 0x1e643ae801701ce 0x5563c187a50f3e 0x297c4ad853b02e5) (w 0x164c1a2815301d2 0xa3414387a90bde 0x1e943d08155051e 0x1e7c3c1879905fa)) (q (w 0x48c083802b01a6 0x11bc2fa80328247 0x566063823882ab 0x11e429380250ba1) (w 0xa0454541978bea 0x65c2a8801303a6 0x1b5c206847900b2 0x68e2268012832f))) (q (q (w 0x804041808f04dd 0x5c2fa85a1102a 0x5e41788886835b 0x113438681770f6a) (w 0x9940d6803507ae 0x41c1f580170bea 0x5e601580030246 0xa3414381ff02e5)) (q (w 0x39c0748a5f12b6 0x165c2c9834502a6 0x1e6417e87a10dee 0x118c38b40e78bea) (w 0x12343f482cf08ba 0x1d742e9859b0f3a 0x3a442a415384ca 0x12cc01481ff009e)))) (q (q (q (w 0xfbc43d8249148e 0xa3c08685870b06 0x174c07387a902a6 0xbf43ae87a10aba) (w 0x1e0c3cf81070f32 0xa6015812302f2 0x292015c52305d9 0x39e014804f8112)) (q (w 0x32c06883a3082d 0x98c1d3801701f6 0x96c111824e81d3 0x41e00187ac81f7) (w 0x224132891f0569 0xa4091c3eb021b 0x10b42b4402981ce 0xfaa073c613084a))) (q (q (w 0x2560448851012a 0xa20a9c26504b9 0x18c0a9417382fa 0x5ec14484c503be) (w 0x5e60b9810682a7 0x54c01441ad8e1e 0x4e406883b4836b 0x193c2e8826504ba)) (q (w 0x17bc0ad8093004a 0x6d43d7804d0472 0xc0bd81ad0f6e 0x136014801702f2) (w 0x79409cc85b04b1 0x224132829b000a 0x1340d6c17b0532 0x8940b4404d8052))))) (q (q (q (q (w 0x96407582b10322 0x5a60bd826504ba 0x4a0b9c1730081 0x11bc4d741b587ae) (w 0x5ec26041bf8bea 0x1340e0c2950a96 0x7262cb804d8052 0x1eda0e6c04d0b35)) (q (w 0x35c08541d38006 0x134237885109a2 0x213c00440d782f2 0x2404a87848013) (w 0x1edc0e687af009a 0xc06b81c90472 0x9f408f83ea8013 0xe2c09a81f50502))) (q (q (w 0x23ac0f58571044a 0x166c388801307ae 0x1f4c2fa81bf0b2e 0x5c004854b052a) (w 0x260bc804d0052 0x193c4da871d0539 0x9418385930bde 0x5c13285a10126)) (q (w 0x240b980290e1e 0x8140bb8100809b 0x1aa409f80c10106 0x142c26b82cb049e) (w 0xa3c1328017146e 0x77c031825c812b 0x35e0bd8289098a 0x35c3ce8095060d)))) (q (q (q (w 0x6b4387804d0f52 0x1e940b985a104ca 0xa40b480290012 0x44c12e4009802e) (w 0x24014885102f6 0x238c0c5811c8013 0x1e1c03e86b2809b 0x43a03ec0090f82)) (q (w 0x1f404ac6cf01d2 0x13203ec1dd0f5a 0xeb404a87870a3a 0x8840838651051e) (w 0x1f0c3e087c70f96 0x136004807d0eca 0x1424184407d8e1e 0x14d41508565121e))) (q (q (w 0x17bc11089eb0bce 0x3f4055820081d3 0x82c1dc825904be 0x168431285e50422) (w 0x2407480350bde 0x14bc18440ab8f6e 0x2ac1508771121e 0x5c2f780e9006a)) (q (w 0x1e12055c0090f6e 0x14ac5488811077e 0x39c19583930a72 0x168415382a30402) (w 0x1edc11087b30ec2 0x24203878f0006 0xe44170824281d3 0xf640488509077e)))))) (q (q (q (q (q (w 0x804073832b1522 0xdb415382a300c2 0x3a423880350a56 0xeb43d783eb0f1e) (w 0x8e40ab828f0ca2 0x1ecc3b085a10156 0xc3db8221080e 0x136004807d009a)) (q (w 0x14ac54983930655 0xa8c10088110862 0x1861d685a1054e 0xa8403ec29104bd) (w 0x116a055c009121e 0x53c0658115063a 0x1dc40478121023e 0x1f6079807d0562))) (q (q (w 0x10ac18d814f0231 0xec1a482b1011e 0x110c2a983170bd6 0xa1436786ad00fa) (w 0x3cc02680170156 0x159414b885e8077 0x1f629a85550bba 0x60414b814f0241)) (q (w 0x244221825f02fe 0x243c35682a10d9e 0xc740c084c88157 0x286435640e9829e) (w 0x1b3c221807d01d2 0x13400b80ab050a 0x11d4239801301e6 0x1f2c00482210076)))) (q (q (q (w 0xeb42ff86e08077 0x1d7a03ec5a10b72 0xbec19b40ab8316 0x1e1c074c3bf00d6) (w 0x2ac022814f10f2 0xa9c15188e3108e 0x12ac3c786ad0d9e 0x1a8c1478651075a)) (q (w 0x4c1b6840309fe 0xec03e847508e6 0x1c3c3e3800901e6 0x1f600187ad0077) (w 0x65402480c3010d 0x52c4578151057e 0xc2c987af028e 0x2401285ef0442))) (q (q (w 0x24430340258126 0xf7c0308085006a 0xe4c02280e90f0a 0x804073832b0156) (w 0x1e3c15382a311c6 0x12ac32883eb118a 0x8843d987610b42 0x1340128239051e)) (q (w 0xec004800300fa 0x96069803b03a6 0x50a01dc2090365 0x29a026c46f0662) (w 0xb8c28b403b8076 0x52419784d11442 0x943cd40618622 0x15a043c70f00fb))))) (q (q (q (q (w 0x147c2e840578062 0x9c284850f16ca 0x51c447848d093a 0x26d4327879e804f) (w 0xafc0ca80c1004e 0x164c3ce8147115e 0x1e8400b86cb0efe 0x1e9411085ef0eba)) (q (w 0x334012807d0012 0x9e01287a900fa 0x9241f781450191 0x206c204801d0c36) (w 0x49c09682a70c16 0x761d68651051e 0xc3c26683150035 0x1d743d0801c8127))) (q (q (w 0x943d280870f32 0x1e941108009004e 0x1f200ec009004a 0x34a00ec01d019a) (w 0xb44584025875a 0x72013c145018a 0x21e43c3402d808e 0x11e022851d029e)) (q (w 0x1f615380ab11c5 0x5040c7816b0261 0x2cb40b580f8810f 0x21e43c3806b06f2) (w 0x114023814f0f82 0x1b3c079808700fa 0x7425586a30d5a 0xb414780090542)))) (q (q (q (w 0x1e1a023c40309fe 0x11c0204087939e 0x7f40ba404781a6 0x3160a38895032a) (w 0x171c2e284350445 0x17d423785e68193 0x11c150801d019b 0xc00e815901cf)) (q (w 0x14d433040e9808e 0x4d42f28007080e 0x34c2be80270156 0x17d4150855d0192) (w 0x11c0018761003a 0x238c15382a30012 0x5c403e40078572 0x34c0a58895018a))) (q (q (w 0x13fc47186330572 0x39c00380090ec2 0x1e00184ff01d2 0x113404880c10479) (w 0x34c10083eb13c6 0xd400485a1018e 0x75406685f5102a 0xa840238003000e)) (q (w 0x34a003c017003a 0x1c15e802d051e 0x65c32d86b8804f 0x7400b82bd050a) (w 0xc0ac8027000e 0x34a013c027003a 0x1e0038027118a 0x6fc2fa802f02a9))))))) (q (q (q (q (q (q (w 0x59c5aa4027803a 0xbe419a402f81e6 0xb941bd8245031a 0x87439989a1035e) (w 0x11e147878f0d46 0x324055857d033d 0x87410c80470c7a 0x11e14784ab0d46)) (q (w 0xba03ec43501f5 0x11c3c384df07c2 0x15743e086ad0d9e 0x7400b802d0922) (w 0x24003800309fe 0xb5433a402f8016 0x21fc3918585046a 0xfd41264047828e))) (q (q (w 0x21cc0a384b90157 0xb400587bf051e 0xc3d6802f0012 0x634035834e8017) (w 0xbe06180af066a 0x12ac017807d1179 0x166c04382f5051e 0x1d9424884cb0476)) (q (w 0x157410e82190f86 0x12e40558722805f 0x1efc069828f028e 0x240168007005e) (w 0xc3d6800b003a 0x2621f81a2800f 0xd2005c70f000d 0xc3668489086e)))) (q (q (q (w 0x168410083e30bea 0x1e0058007003a 0x9e013800b8f36 0x7400585f50dd1) (w 0x1b2a016c0070d52 0x11c423583fd086e 0x2c2fa86a9005a 0x1e0138007003a)) (q (w 0x422005c28f01b5 0x7613280f30d8a 0x217420b8b4d0745 0x5c13280f30112) (w 0x6a013c007053e 0x1c0c07b402d81b2 0x994079817b0236 0x2da013c007004e))) (q (q (w 0xca400e801702d2 0x16543e5401d804e 0x6f411b4027851e 0x9c36780bf0ab2) (w 0x1c1f8840309b2 0x11bc00e832908ea 0x264367401d91aa 0x11d4003801d0f0e)) (q (w 0x1a3a00ec8d508de 0x1582013c0cb01a2 0x3cc06f402f828e 0x3cc13482c2806b) (w 0x17ec12b81d680d7 0xf42fd848b036a 0x1f62f986bc807b 0x56109801501e9))))) (q (q (q (q (w 0x4a01ec4310079 0x2cf2043c3cf07b2 0xf436740898556 0xa8400a8056807b) (w 0x1b6459e80f304d2 0x1b4c01e858b04da 0x1b3c03e86df0426 0x22436c40158862)) (q (w 0x162c13686d30dbe 0x1b3c03e8015003e 0x56218821300d6 0x1ada01ec0830d6d) (w 0x2ca02bc48307c6 0x17e41ae848507ae 0x2840e1823c80fb 0xf6c02a80a901fe))) (q (q (w 0x85c5a940898122 0x15404486888133 0x1adc3ff80910132 0x200438683d701da) (w 0x1f4236846f0166 0x10c43e4805780ae 0x2c44004089802a 0x2243fc87c908de)) (q (w 0x6cc02a4099802a 0x29f456181c50396 0xa1408f81210176 0x5b404484310132) (w 0x1f24059809108d2 0x18643f14099802a 0x69c0cd805f0986 0x42405680a70c0e)))) (q (q (q (w 0x24410a80990106 0x11a4236845902da 0x2243fc846f1002 0x1f24059870d01da) (w 0x99413c4089802a 0x5404486b68133 0x20c052408991aa 0x3cc01880988153)) (q (w 0x2a435b403184ca 0x5404486da8133 0x20843158012802b 0x2a600b87068113) (w 0x1ed2055c01702ed 0x5c02640af802e 0x109c0408162802f 0x642026c4df03e2))) (q (q (w 0x20608481050196 0x8b203ec44f00f9 0x1f8c40080f30556 0x1f2438780b18ff2) (w 0xa3c40f88008167 0x2cc03e87ff02aa 0x1f636d87c9002a 0x1f405880f3002d)) (q (w 0x37200bc6db0f92 0x1f400b80571112 0x1f5a00bc6db0f92 0x1ffc14785990276) (w 0x1b6c3d3859501aa 0xbc30e407d8ff2 0x2643c9807d002a 0x18543158766805f)))))) (q (q (q (q (q (w 0x11bc268870d01e6 0xbc3ff887d1002 0x1b6c3e48017002a 0x26606580f6805f) (w 0xbc02b861501b9 0xbe00b86db0f92 0x1c341c4809902c9 0x17f42278a650ece)) (q (w 0xcbc36d84970372 0x5c3e48af903e6 0x11bc0304057805e 0x1f2457c81f300ae) (w 0x1de202bc02f002e 0x1f2457c873f0a0a 0x6e4188805709a6 0x138a00bc017005e))) (q (q (w 0x1f1c3df826d06ae 0x5c2c680150b16 0x207c51c87da805f 0x21f43fe4057851e) (w 0x162c136858d00ae 0x11bc2f9803280af 0x84c00a802f00ae 0x1824549402f802e)) (q (w 0x1634017858b0f2a 0xd5200ac017002a 0x5600b801504d2 0xbe00f806b0d9d) (w 0x212c45b820d04b9 0x84c07982691076 0x5c00a8035005e 0x25c2968390802b)))) (q (q (q (w 0x5ec14484c0802f 0x207c09b85c4805f 0x9940fd40338b56 0xb6067802c806b) (w 0xaa202bc07b0cc5 0x3ac0c8406184ca 0x1e9c36d80810552 0x123c157406b84ca)) (q (w 0x2b0a04bc0150f72 0x994032c10100ca 0x254c25a403d807a 0x4e204cc16b04aa) (w 0x2640d586b7044e 0x35c0ae87e305fa 0x1f5a04cc7b90f26 0x1c3421c809903b2))) (q (q (w 0x25c01e877300fe 0x1ac157828f0db6 0x1f2400a87b90f26 0x1b6a01ec7f904ca) (w 0xf601e806b821a 0x64406780eb0209 0xaba030c26500c2 0x26603087a712ba)) (q (w 0x19613280650db5 0x257440081c1038d 0xabc01e806501ca 0x1ee43c980610f4e) (w 0x2643dc4065802a 0xdfc0154099802a 0x37405e87668057 0x29ac01582f10e22))))) (q (q (q (q (w 0x8a40cc86db1586 0x17d405781a104ba 0x1fc07580991002 0x1fec032819100ee) (w 0x9943e4801500c2 0x1f5a015c06b007a 0x15342bc84cb113e 0x61400a87b907ce)) (q (w 0x940af87fe807b 0xac155846503c2 0x543dc88010f26 0xa8448740258ff2) (w 0x1ae157828f00cb 0x23c45c80550141 0x48411e85a503ce 0xee4108806680ef))) (q (q (w 0x17ac02b87790aae 0xf3c043831f10de 0x1ee202bc2eb0906 0x155a033c0150cd2) (w 0x1dcc13885eb0b4a 0x19c2418057079e 0x1adc03581dd07ce 0x1f401286db0fc6)) (q (w 0x1e4c3fc80150f72 0x83a02bc02b0f92 0xc9412f81830422 0x304249810300e6) (w 0x14ac2ce8471079e 0x1ac35b80570862 0x1e4c36d83e70fc6 0xabc3fc87c9004a)))) (q (q (q (w 0xac00a87b900fa 0x604032825e80af 0x120c043886f0ef2 0xa3c02b86b705d6) (w 0x1ee403e86db055e 0xac3e487f9002a 0x60432384c880cf 0x24403b8ac30196)) (q (w 0x10e4238847f0bba 0x156c0ee82eb00ce 0x15c52b87d70d6e 0xac36d87f9055e) (w 0x9400a87b900fa 0x128c0ef40678f92 0x8f412981610086 0x34403d808d0676))) (q (q (w 0x774033877301de 0x15c52b87d70d6e 0x1f401286db055e 0xac3fc80150f72) (w 0x154c03285ea8087 0x15c021852b08e2 0xabc01286db051e 0x543dc87f900fa)) (q (w 0x1ba2012c7c90056 0x10e2fa86310872 0x192a02bc0970f4d 0x16f41ad83b70b32) (w 0x23425b40658352 0x19423d807706be 0x1d42de81a901aa 0x1f241f180150db6))))))))) (q (q (q (q (q (q (q (w 0x2b9c35b8057004a 0x5403a87ff051e 0x7a435b40579002 0x1f2401280570bea) (w 0x1adc115803c80cb 0x1e9c21c83cd106a 0x10c4224844d01ba 0x1b6c02b85f500ca)) (q (w 0xac3e48793004a 0x1ffc1578842804b 0x6da01ec0150f72 0x543dc880100ea) (w 0x2b0c04f809a80af 0x1dcc174806e80cb 0xf7c29580650206 0xec0564065810a))) (q (q (w 0x10e404882e1002e 0xf7c04280651022 0xf452b87d70d6e 0x9401587f90db6) (w 0x2a7200bc0570f92 0x181c0b780e300c6 0xd1c21c838d070a 0x10c42086e90a32)) (q (w 0xf7419486b7010a 0x15c00b85f5004a 0x78c52a402b8f92 0x5c2fa802b1082) (w 0x5e3e4802500ae 0x2542012c0150081 0x88429b880f06e6 0xee04182a88057)))) (q (q (q (w 0x9201ec03f0a89 0x5a021c017097a 0x5400740578b1e 0x394160869880c7) (w 0x1b2c10986d315ae 0xfc368406584d2 0x1b3402b80650b1a 0x10c1478017002a)) (q (w 0x12c201fc6d9004a 0xfc02186d90b1a 0x6ec00b403f802e 0x7643e7405780ae) (w 0xa3c109878b0b1a 0x99c469808080cb 0x15c03282fd07ce 0x5c01f804300c6))) (q (q (w 0xa3c0128017007a 0xf601f810d0086 0x54007895d0085 0x9c03982b480c7) (w 0x1aec134833b01a2 0x21c3f6852a804f 0x163435740658ab6 0x9c2f9820300ca)) (q (w 0xfc00b806314ae 0x9e021803d004a 0x9c00a895d0f6d 0x19435a403d8086) (w 0xf43fe85f30406 0x5c01f8025004e 0xf60518762804f 0x5c00a801f0081))))) (q (q (q (q (w 0xea40da401f804e 0x188a01fc5fb0916 0x17ec13485a905fe 0xabc147801f004e) (w 0x10400b800f00ae 0x19a42424043802a 0x3c02b804307ce 0x5c01385fb0862)) (q (w 0xaba021c0150082 0x54007805710fa 0x10e00b804308aa 0x17ec242846b007d) (w 0x1b44004c9e50012 0x9c2fd80430b1a 0xbfc00a8041002e 0x15c157801f051e))) (q (q (w 0x1e5a00fc015001e 0x15c157801f12ba 0x20ea007c015001e 0x17ec007801584d2) (w 0x3e00b8027004a 0x1b22004c5fb0011 0x940078009003e 0x17ec00a8017004e)) (q (w 0x260138017004a 0x1b72007c2930fc9 0x49413d40158b2a 0xa2c11a89c9055a) (w 0x447140178b56 0x743e64001825a 0x4c0488076803f 0x3841b38032804b)))) (q (q (q (w 0x9e14780090006 0x1e0a019c1110f39 0x64a01fc785055e 0x743cb4043800e) (w 0x7436640578f0a 0x1c3d540638dbe 0xf6147803c80cb 0x19e077876b0641)) (q (w 0x1ae02080c70f75 0x99407982c10d61 0xed403f888280eb 0x1f636682650102) (w 0x1d203fc5950f75 0xd203ac07d02fa 0x1ad203ec0750ce6 0x6c2040c2650076))) (q (q (w 0xd401c80eb0322 0xa54132817b0382 0x1f400480650102 0xe600480750006) (w 0xec35c800b0d5d 0xc032859504ca 0x1d403e80390012 0x1201cc5990017)) (q (w 0x4bc1d88b270c72 0x9940bd802f0222 0x1c52002c1530512 0xbc1d8803500ce) (w 0x1455d8282806b 0x5ec01783b1006a 0xa24248803304ca 0x2c01c8009000e)))))) (q (q (q (q (q (w 0x100c00680090006 0xec358400580ea 0x14201840704ca 0x129c002c00900ea) (w 0x184014838e8017 0x1e0a006c0090016 0x48c3d086a3004e 0x18400480050006)) (q (w 0x18343c14005801a 0xabc005800f001a 0x240918061000a 0x76c320400580c2) (w 0x1a8c1558353002e 0x10d43d9800d8b56 0x1e6414780a30b8e 0x18401487bd0b56))) (q (q (w 0x3e004800b000a 0x6741ac83f90045 0x285451585430a82 0x1b340868785001e) (w 0x1a8c2e384350866 0x1e6414787b10f66 0x18401487bd0b56 0x3e00280090016)) (q (w 0x86c02e83c91221 0xaec40b80510afe 0xaac30c81170de2 0x19943d987990d46) (w 0x3c03587b70a6e 0xa400287bd0f62 0x16004800b00c2 0x1840028123007d)))) (q (q (q (w 0x201a002c009001e 0x207c1bd82ab001a 0x362d5828f0c06 0x1e6c365851b0f49) (w 0x5e0278004801f 0x28d2011c0310009 0x29400280f30016 0x5c01186cf000a)) (q (w 0x29ac18b8012800b 0x10540e7826b11f6 0x7408184fb00e6 0x2e07982eb0012) (w 0xf43e5878d0d65 0x1435189e3008a 0x30406a814f0f36 0x13fc36786ad0016))) (q (q (w 0x2e04a87870806 0x5e002821910ad 0x2e005801f0011 0x278c35180170ec5) (w 0x1dc045401f800a 0x29d409982510496 0x11240d485950d8a 0x40c00280110b32)) (q (w 0x2d450c80128047 0x9c02d808a804f 0x14a014c44f14e2 0x4ac0948acd05ea) (w 0xaf42ec818708b2 0x1342cf402f8556 0x1400485a10bfa 0x1c40c486b48063))))) (q (q (q (q (w 0x6e417a80310a36 0x73c245845911f6 0xc3c0f9813d089a 0x74044887900f2) (w 0x8c00481030c56 0xdc2018c00b01e6 0x13ec1c080270c2a 0x3cc081862b0d72)) (q (w 0xa14014828f050a 0x3cc081862b000a 0x7c017824c8053 0x9242c0840309fe) (w 0xdc4012402f800a 0x21c27d83810c2a 0x100c27f800d0d72 0x5c07981030c56))) (q (q (w 0x9600580310052 0x14354804704ed 0x173443340338b72 0x243c0198087004e) (w 0x8c31582ab057a 0xc4014801701e6 0x2c012844f000a 0x7443c86ba8047)) (q (w 0x9601180f30012 0x1dc19a85cf126d 0x24421b82f5004e 0x73c00988fb06e2) (w 0xbac27d80730c2a 0x9402b86bb09ee 0x18ac004801d0806 0x2c079810300d2)))) (q (q (q (w 0x27e400d40238046 0x8ac054825e804b 0x15408f85fd111a 0x21c0488437014e) (w 0x2400e85a10d72 0x3c43158019089a 0x1e3413b40278632 0x30406a86a70d52)) (q (w 0x7140d94029800a 0x15408f809d022a 0xa40438091014e 0x113401383830bf2) (w 0x9e431580ff0032 0xf400f8285004a 0x1435189e309fe 0xc6402280c10806))) (q (q (w 0x34400d80f10016 0x105a00fc0230196 0x13dc04880a700be 0x18ac07f80190d76) (w 0x2400e801f04f2 0x6c078800b0632 0x6601180cb01a2 0x1d6c00b800d0db9)) (q (w 0x5e20184ff0032 0x28c400ec5930da1 0x1b2400d88fb05ea 0x1b2c034807b00e6) (w 0x3cc2ca810310f2 0x7e411686d28037 0x181c02c80370db2 0x44410808901c6))))))) (q (q (q (q (q (w 0x38a008c62b010e 0x1e3400e401f8b2a 0x7c00ec02d0d96 0x30407980110d92) (w 0x1415586990036 0x1cc00e86c88023 0x760608005010a 0xa1415e877b005d)) (q (w 0x6c060801d0022 0x5c00282ab0d32 0x100c031800b0032 0x1eda005c0190012) (w 0x102008c00b00d6 0x1fc3cc40178016 0x103c3dd40198016 0x24c149401b8016))) (q (q (w 0x40c22c80cb0c32 0x2c0218811010a 0x1eea00ec44f0012 0xfa00fc00b0b26) (w 0xf24408865d0042 0x7b422c846708be 0x10c35182ab073a 0x12413084bb089e)) (q (w 0x22bc1108147032a 0x14004800b07e2 0x1eec3d9801f0836 0x6c00880190016) (w 0xb9c03782c88023 0x6e11880048033 0x4400d85990f5d 0x28c006401b8016)))) (q (q (q (w 0xe643d98011051e 0x2c004801b000e 0x3ac00c8676801b 0x4606a80850206) (w 0xa140d2877d05dd 0x442cc87d9037a 0x5c0d484490d72 0x1654002801501aa)) (q (w 0x18c402580128023 0x1aba009c5f513ca 0x4400282310b32 0xf8c00982da802b) (w 0x8c42cc87d5002a 0x44002800d002e 0x21405581d08027 0x200ac0090172))) (q (q (w 0xeb432886a3029a 0x543c4800d000a 0x165416285990d5e 0x4400980170462) (w 0x16642584001800a 0x1400880130002 0x1ea4005840e8003 0x2400680030002)) (q (w 0x4007806c8023 0x3e004800d0006 0x3c0af860d080d 0x1ea400387ab0016) (w 0x2400680030002 0x13344168368801f 0x7414980ef0e2a 0x7b41ef80850cfe))))) (q (q (w 0x3c00387ab02b6 0x43d4800b00da 0x44004800d0006 0xac2c2821e8023) (w 0xe94203893b05ba 0x1a8c248801102be 0x1c3d580050016 0x3400180010f52)) (q (w 0x2e007855d0012 0x1a8c23282ab0739 0x51c00780070f56 0x34001800b0f3a) (w 0x257400280010012 0xc00080070f56 0x698009001a 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h15 h16 h28 h32 h44 h52 h58 h59 h64 h76 h79 h91 h108 h122 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u15 Z780 15) 16) 32)
  have u8 := (R u32 (R u16 (R u15 Z785 15) 16) 32)
  have u48 := (R u32 (R u16 (R u15 Z787 15) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u131 := (R Z3340 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2510930 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4166,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1144 21),(R (R Z2165 u105 105) u108 108),Z3317⟩,⟨(R u76 Z182 76),(R u85 Z1487 85),(R Z2482 u108 108),Z3817⟩,⟨(R (R u76 Z612 76) u80 80),Z1775,(R u37 (R u21 Z2719 21) 37),Z4001⟩,⟨(R u91 Z982 91),(R u101 Z1933 101),(R u57 Z2925 57),Z4102⟩⟩,⟨⟨Z35,(R u32 Z1200 32),(R u37 Z2285 37),Z3418⟩,⟨(R (R Z352 u69 69) u79 79),Z1553,(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3901 u8 8)⟩,⟨(R Z723 u80 80),Z1813,Z2791,Z4020⟩,⟨Z1025,(R u37 Z1972 37),Z3052,Z4118⟩⟩,⟨⟨(R u65 Z71 65),Z1294,Z2362,Z3525⟩,⟨Z459,(R u37 (R u1 Z1672 1) 37),(R (R Z2642 u113 113) u123 123),(R Z3943 u14 14)⟩,⟨Z894,Z1854,Z2823,Z4038⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2023,Z3178,(R Z4134 u48 48)⟩⟩,⟨⟨(R u65 Z128 65),(R u91 Z1422 91),Z2399,Z3668⟩,⟨Z504,Z1750,Z2686,Z3981⟩,⟨Z928,(R u101 Z1892 101),Z2875,Z4083⟩,⟨(R u21 Z1085 21),Z2056,Z3257,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u85 Z1158 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3322⟩,⟨(R u76 Z187 76),(R u32 Z1504 32),(R (R Z2486 u80 80) u108 108),Z3824⟩,⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z1788,Z2753,Z4005⟩,⟨Z992,(R u101 Z1938 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4106⟩⟩,⟨⟨(R u1 Z43 1),Z1221,(R u101 Z2304 101),Z3491⟩,⟨(R Z403 u80 80),(R u32 Z1562 32),Z2606,(R Z3907 u8 8)⟩,⟨(R u16 (R u15 Z731 15) 16),Z1818,Z2795,Z4024⟩,⟨Z1034,(R u101 Z1986 101),(R (R Z3103 u108 108) u123 123),Z4122⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2368,Z3632⟩,⟨(R (R Z481 u12 12) u14 14),(R u101 (R u65 Z1698 65) 101),(R (R Z2646 u113 113) u123 123),(R Z3949 u14 14)⟩,⟨Z899,Z1867,Z2832,Z4042⟩,⟨(R u85 Z1065 85),Z2043,(R (R Z3183 u58 58) u190 190),(R Z4138 u48 48)⟩⟩,⟨⟨Z141,(R u91 (R u76 Z1430 76) 91),Z2409,Z3694⟩,⟨(R u15 Z530 15),Z1754,Z2690,Z3989⟩,⟨Z934,(R u101 Z1898 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4087⟩,⟨(R u85 Z1105 85),(R u57 Z2070 57),(R Z3261 u125 125),Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1168 85),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3328⟩,⟨Z288,(R u32 Z1515 32),Z2541,Z3866⟩,⟨Z654,Z1799,Z2767,Z4009⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1957,(R u122 (R u121 Z2976 121) 122),Z4110⟩⟩,⟨⟨(R u65 Z63 65),(R Z1230 u96 96),Z2329,Z3500⟩,⟨(R u1 Z408 1),(R u91 Z1592 91),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3911 u8 8)⟩,⟨Z830,Z1831,Z2802,Z4028⟩,⟨Z1039,(R u101 Z1996 101),(R u57 Z3117 57),Z4126⟩⟩,⟨⟨(R u1 Z104 1),(R u91 Z1372 91),Z2373,Z3639⟩,⟨(R u76 Z496 76),Z1726,Z2678,(R Z3953 u14 14)⟩,⟨Z906,(R u37 Z1873 37),Z2841,Z4046⟩,⟨(R u85 Z1073 85),Z2048,(R Z3208 u125 125),Z4142⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z1447,Z2416,Z3749⟩,⟨(R u76 Z547 76),Z1762,Z2694,Z3993⟩,⟨Z946,(R u37 Z1907 37),Z2906,Z4092⟩,⟨(R u85 Z1109 85),Z2117,Z3295,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1187 32),(R (R Z2222 u105 105) u123 123),Z3359⟩,⟨(R Z296 u69 69),Z1543,Z2560,(R (R Z3896 u8 8) u14 14)⟩,⟨(R Z718 u80 80),Z1809,Z2776,Z4014⟩,⟨Z1018,(R u37 Z1961 37),(R u122 (R u121 Z2980 121) 122),Z4114⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1254 57),(R (R Z2353 u14 14) u48 48),Z3517⟩,⟨(R u65 Z434 65),(R u32 (R u16 Z1609 16) 32),Z2627,(R Z3916 u8 8)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2812,Z4032⟩,⟨(R u21 Z1049 21),(R u101 Z2000 101),Z3158,Z4130⟩⟩,⟨⟨(R u65 Z117 65),(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2382,Z3661⟩,⟨(R u76 Z500 76),Z1734,Z2682,(R Z3957 u14 14)⟩,⟨Z922,(R u37 (R Z1888 u5 5) 37),Z2856,Z4079⟩,⟨(R u21 Z1078 21),Z2052,(R (R (R Z3234 u59 59) u64 64) u191 191),Z4146⟩⟩,⟨⟨(R u76 Z176 76),(R u21 Z1458 21),(R Z2432 u79 79),Z3774⟩,⟨(R u76 Z593 76),Z1771,Z2699,Z3997⟩,⟨(R u91 Z970 91),(R u37 Z1912 37),Z2910,Z4098⟩,⟨(R u21 Z1131 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3304,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4167,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1154 u151 151),Z2170,Z3318⟩,⟨(R u76 Z184 76),(R (R Z1496 u89 89) u125 125),(R (R Z2483 u80 80) u108 108),Z3818⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z1782,(R u37 (R u21 Z2720 21) 37),Z4002⟩,⟨Z985,(R u101 Z1934 101),(R u57 Z2926 57),Z4103⟩⟩,⟨⟨(R u1 Z37 1),Z1214,(R u37 Z2287 37),Z3420⟩,⟨Z395,(R u32 (R u15 Z1556 15) 32),(R u122 Z2581 122),(R Z3904 u8 8)⟩,⟨(R u16 (R u15 Z725 15) 16),Z1814,Z2792,Z4021⟩,⟨Z1026,(R u37 Z1974 37),(R u122 Z3091 122),Z4119⟩⟩,⟨⟨Z87,Z1296,Z2365,Z3559⟩,⟨Z469,(R u37 (R u1 Z1677 1) 37),(R Z2643 u113 113),(R Z3944 u14 14)⟩,⟨Z896,Z1857,Z2824,Z4039⟩,⟨(R u85 Z1060 85),(R (R Z2033 u8 8) u48 48),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4135 u48 48)⟩⟩,⟨⟨(R u65 Z129 65),(R u91 (R u76 Z1423 76) 91),(R u15 Z2400 15),Z3670⟩,⟨Z510,Z1751,Z2687,Z3982⟩,⟨Z930,(R u101 Z1894 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4084⟩,⟨(R Z1102 u150 150),Z2057,(R (R Z3258 u123 123) u125 125),Z4151⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1159 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3323⟩,⟨Z190,Z1507,(R (R Z2487 u80 80) u108 108),Z3825⟩,⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z1791,Z2764,Z4006⟩,⟨Z995,(R u101 Z1939 101),(R u122 (R u121 Z2973 121) 122),Z4107⟩⟩,⟨⟨(R u1 Z44 1),Z1224,(R u101 Z2311 101),Z3493⟩,⟨(R Z404 u80 80),(R u32 (R u15 Z1563 15) 32),Z2610,(R Z3908 u8 8)⟩,⟨(R u16 (R u15 Z733 15) 16),Z1819,Z2796,(R Z4025 u48 48)⟩,⟨Z1036,(R u101 Z1987 101),(R u57 Z3106 57),Z4123⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2369,Z3633⟩,⟨(R u76 Z486 76),Z1712,Z2674,(R Z3950 u14 14)⟩,⟨Z901,(R Z1868 u108 108),Z2837,Z4043⟩,⟨(R u85 Z1066 85),Z2044,(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z4139 u48 48)⟩⟩,⟨⟨Z151,(R u76 Z1434 76),Z2411,Z3742⟩,⟨(R u91 (R u76 Z541 76) 91),Z1756,Z2691,Z3990⟩,⟨Z936,(R u101 (R Z1904 u69 69) 101),Z2888,Z4088⟩,⟨(R u85 Z1106 85),(R u57 Z2074 57),(R (R Z3263 u123 123) u125 125),Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1170 85),(R (R Z2218 u105 105) u108 108),Z3351⟩,⟨Z290,Z1518,Z2547,Z3868⟩,⟨(R (R Z665 u69 69) u79 79),Z1800,Z2768,Z4010⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1958,(R u122 (R u121 Z2977 121) 122),Z4111⟩⟩,⟨⟨(R u65 Z64 65),(R Z1232 u96 96),Z2335,Z3501⟩,⟨(R u1 Z411 1),(R u91 Z1597 91),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3913 u8 8)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2804,Z4029⟩,⟨Z1040,(R u101 Z1997 101),(R u57 Z3118 57),Z4127⟩⟩,⟨⟨(R Z113 u131 131),(R u91 Z1375 91),Z2375,Z3644⟩,⟨(R u76 Z497 76),Z1727,Z2679,(R Z3954 u14 14)⟩,⟨Z908,(R u37 Z1876 37),Z2849,Z4047⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2049,Z3211,Z4143⟩⟩,⟨⟨(R u76 Z172 76),(R u21 Z1449 21),Z2420,Z3756⟩,⟨(R u91 (R u76 Z548 76) 91),Z1763,Z2695,Z3994⟩,⟨(R Z957 u27 27),(R u37 Z1908 37),Z2907,Z4094⟩,⟨(R u85 Z1111 85),Z2124,Z3296,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1191 32),Z2276,Z3412⟩,⟨(R Z298 u69 69),Z1545,(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3898 u8 8)⟩,⟨(R Z719 u80 80),Z1810,Z2777,Z4015⟩,⟨Z1020,(R u37 Z1969 37),(R u122 (R u121 Z2981 121) 122),(R Z4115 u48 48)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1256 u27 27),Z2356,Z3519⟩,⟨(R u65 Z437 65),(R u32 (R u16 Z1620 16) 32),Z2630,(R Z3917 u8 8)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1847,Z2813,Z4033⟩,⟨(R u21 Z1050 21),Z2009,Z3166,Z4131⟩⟩,⟨⟨(R u65 Z118 65),(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2394,Z3663⟩,⟨(R u76 Z501 76),Z1735,Z2683,(R Z3958 u14 14)⟩,⟨Z923,(R u101 Z1889 101),Z2858,Z4080⟩,⟨(R u21 Z1080 21),Z2053,(R (R (R Z3236 u59 59) u64 64) u191 191),Z4147⟩⟩,⟨⟨(R u76 Z178 76),(R Z1470 u157 157),(R Z2434 u79 79),Z3810⟩,⟨(R u76 Z594 76),Z1772,Z2700,Z3998⟩,⟨(R u91 Z971 91),(R u37 Z1913 37),Z2911,Z4099⟩,⟨(R u21 Z1133 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3307,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1156 85),Z2188,Z3319⟩,⟨(R u76 Z185 76),Z1500,(R (R Z2484 u80 80) u108 108),Z3820⟩,⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z1784,(R u101 (R u85 Z2736 85) 101),Z4003⟩,⟨Z989,(R u101 Z1936 101),(R u57 Z2927 57),Z4104⟩⟩,⟨⟨(R u1 Z38 1),Z1215,(R u37 Z2290 37),Z3488⟩,⟨(R Z400 u80 80),(R u32 Z1557 32),(R Z2590 u113 113),(R Z3905 u8 8)⟩,⟨(R u16 (R u15 Z728 15) 16),Z1815,Z2793,Z4022⟩,⟨Z1028,(R Z1983 u167 167),(R u122 Z3093 122),Z4120⟩⟩,⟨⟨Z88,Z1305,Z2366,Z3560⟩,⟨Z479,(R u37 (R u1 Z1678 1) 37),(R (R Z2644 u113 113) u123 123),(R Z3947 u14 14)⟩,⟨Z897,(R Z1865 u108 108),Z2827,Z4040⟩,⟨(R u85 Z1062 85),(R (R Z2035 u8 8) u48 48),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z4136 u48 48)⟩⟩,⟨⟨(R u65 Z130 65),(R u91 (R u76 Z1428 76) 91),(R u15 Z2401 15),Z3689⟩,⟨Z512,Z1752,Z2688,Z3983⟩,⟨Z932,(R u101 Z1895 101),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4085 u48 48)⟩,⟨(R u85 Z1103 85),Z2060,(R (R Z3259 u123 123) u125 125),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1166 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3325⟩,⟨Z284,(R u32 Z1511 32),(R u57 Z2490 57),Z3854⟩,⟨Z650,Z1796,Z2765,Z4007⟩,⟨Z1001,(R u101 Z1940 101),(R u122 (R u121 Z2974 121) 122),Z4108⟩⟩,⟨⟨(R u1 Z45 1),Z1227,(R u101 Z2317 101),Z3495⟩,⟨(R Z405 u80 80),(R u15 Z1569 15),Z2613,(R (R Z3909 u8 8) u48 48)⟩,⟨(R u16 (R u15 Z734 15) 16),Z1822,Z2798,Z4026⟩,⟨Z1037,(R u101 Z1988 101),(R u57 Z3111 57),(R Z4124 u48 48)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2370,Z3635⟩,⟨(R u76 Z488 76),Z1723,Z2676,(R Z3951 u14 14)⟩,⟨Z903,(R Z1869 u108 108),Z2838,Z4044⟩,⟨(R u85 Z1068 85),Z2045,(R u122 Z3197 122),(R Z4140 u48 48)⟩⟩,⟨⟨Z157,(R u76 Z1436 76),Z2413,Z3746⟩,⟨(R u76 Z542 76),Z1760,Z2692,Z3991⟩,⟨Z942,Z1905,Z2903,Z4089⟩,⟨(R u85 Z1107 85),(R u57 Z2076 57),Z3292,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1171 85),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3352⟩,⟨Z291,Z1532,Z2548,Z3871⟩,⟨(R (R Z670 u69 69) u79 79),Z1801,Z2770,Z4012⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1959 37),(R u122 (R u121 Z2978 121) 122),Z4112⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1242 57),Z2346,Z3505⟩,⟨(R u1 Z414 1),(R (R Z1603 u79 79) u96 96),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3914 u8 8)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2806,Z4030⟩,⟨Z1041,(R u101 Z1998 101),(R u57 Z3124 57),Z4128⟩⟩,⟨⟨(R u65 Z115 65),(R u91 Z1384 91),Z2376,Z3645⟩,⟨(R u76 Z498 76),Z1729,Z2680,(R Z3955 u14 14)⟩,⟨Z920,(R u37 Z1879 37),Z2850,Z4048⟩,⟨Z1076,Z2050,(R (R (R Z3232 u59 59) u64 64) u191 191),Z4144⟩⟩,⟨⟨Z174,(R u21 Z1452 21),Z2425,Z3765⟩,⟨(R u91 Z554 91),Z1765,Z2696,Z3995⟩,⟨(R Z962 u27 27),(R u37 Z1910 37),Z2908,Z4096⟩,⟨(R u85 Z1112 85),Z2135,Z3298,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1193 32),(R u37 Z2278 37),Z3415⟩,⟨Z332,Z1546,(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3899 u8 8)⟩,⟨(R Z720 u80 80),Z1811,Z2778,Z4016⟩,⟨Z1021,(R u37 Z1970 37),(R u122 (R u121 Z2982 121) 122),Z4116⟩⟩,⟨⟨(R u65 Z69 65),Z1288,Z2358,Z3521⟩,⟨(R u65 Z443 65),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2639,(R Z3941 u14 14)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1848,Z2814,Z4036⟩,⟨(R u21 Z1053 21),Z2011,Z3167,Z4132⟩⟩,⟨⟨(R u65 Z126 65),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R u15 Z2395 15),Z3665⟩,⟨Z502,Z1737,Z2684,(R Z3959 u14 14)⟩,⟨Z925,(R u101 Z1890 101),Z2859,Z4081⟩,⟨(R u21 Z1081 21),Z2054,Z3245,Z4148⟩⟩,⟨⟨Z180,(R u85 Z1475 85),Z2464,Z3811⟩,⟨(R u76 Z599 76),Z1773,(R u37 (R u21 Z2710 21) 37),(R Z3999 u48 48)⟩,⟨Z972,(R u37 Z1914 37),(R u57 Z2923 57),Z4100⟩,⟨(R u21 Z1140 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3312 u96 96),Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1157 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3321⟩,⟨Z186,(R u32 Z1501 32),(R Z2485 u80 80),Z3823⟩,⟨(R (R u76 Z615 76) u108 108),Z1785,(R u101 (R u85 Z2742 85) 101),Z4004⟩,⟨Z990,(R u101 Z1937 101),(R u57 Z2928 57),(R Z4105 u48 48)⟩⟩,⟨⟨(R u1 Z39 1),Z1220,(R Z2299 u173 173),Z3489⟩,⟨(R Z401 u80 80),(R u32 (R u15 Z1561 15) 32),Z2594,(R Z3906 u8 8)⟩,⟨(R u16 (R u15 Z730 15) 16),Z1817,Z2794,Z4023⟩,⟨Z1033,(R u101 Z1985 101),Z3096,Z4121⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2367,Z3613⟩,⟨(R (R Z480 u12 12) u14 14),(R u101 (R u65 Z1692 65) 101),(R Z2645 u123 123),(R Z3948 u14 14)⟩,⟨Z898,(R Z1866 u108 108),Z2830,(R Z4041 u48 48)⟩,⟨(R u85 Z1064 85),Z2042,(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z4137 u48 48)⟩⟩,⟨⟨Z139,(R u91 Z1429 91),(R u15 Z2402 15),Z3690⟩,⟨(R u15 Z525 15),Z1753,Z2689,Z3984⟩,⟨Z933,(R u101 Z1896 101),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4086 u48 48)⟩,⟨(R u85 Z1104 85),(R u57 Z2067 57),(R (R Z3260 u123 123) u125 125),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1167 85),Z2214,Z3327⟩,⟨Z287,(R u32 Z1513 32),Z2511,Z3865⟩,⟨Z651,Z1797,Z2766,Z4008⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1941 101),(R u122 (R u121 Z2975 121) 122),Z4109⟩⟩,⟨⟨(R u65 Z62 65),(R Z1229 u96 96),(R (R Z2325 u105 105) u125 125),Z3496⟩,⟨Z406,(R u15 Z1573 15),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3910 u8 8)⟩,⟨(R u15 Z736 15),Z1825,Z2799,Z4027⟩,⟨Z1038,(R u101 Z1995 101),(R u57 Z3112 57),Z4125⟩⟩,⟨⟨(R u1 Z103 1),(R Z1335 u89 89),Z2371,Z3637⟩,⟨(R u76 Z489 76),Z1724,Z2677,(R (R Z3952 u14 14) u48 48)⟩,⟨Z904,(R Z1870 u108 108),Z2840,Z4045⟩,⟨(R u85 Z1069 85),Z2046,Z3199,Z4141⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),(R u76 Z1440 76),Z2414,Z3747⟩,⟨(R u91 (R u76 Z546 76) 91),Z1761,Z2693,Z3992⟩,⟨Z943,(R u37 Z1906 37),Z2904,Z4090⟩,⟨(R u85 Z1108 85),(R u57 Z2080 57),Z3293,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1182,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3353⟩,⟨Z293,Z1536,Z2551,Z3872⟩,⟨Z715,Z1808,Z2771,Z4013⟩,⟨Z1016,(R u37 Z1960 37),(R u122 (R u121 Z2979 121) 122),Z4113⟩⟩,⟨⟨(R u65 Z66 65),(R u57 Z1245 57),(R (R Z2351 u14 14) u48 48),Z3506⟩,⟨(R u1 Z420 1),(R u32 Z1608 32),Z2626,(R Z3915 u8 8)⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2811,Z4031⟩,⟨(R u21 Z1044 21),(R u101 Z1999 101),Z3129,Z4129⟩⟩,⟨⟨(R u65 Z116 65),(R u91 (R Z1388 u89 89) 91),Z2380,Z3651⟩,⟨(R u76 Z499 76),Z1732,Z2681,(R Z3956 u14 14)⟩,⟨Z921,(R u37 Z1885 37),Z2855,Z4049⟩,⟨(R u21 Z1077 21),Z2051,(R (R (R Z3233 u59 59) u64 64) u191 191),Z4145⟩⟩,⟨⟨(R u76 Z175 76),(R u21 Z1456 21),(R Z2430 u79 79),Z3773⟩,⟨(R u91 Z558 91),Z1770,Z2697,Z3996⟩,⟨(R u91 Z967 91),(R u37 Z1911 37),Z2909,Z4097⟩,⟨(R u21 Z1130 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3302,Z4161⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1197 32),(R u37 Z2284 37),Z3417⟩,⟨Z333,(R Z1548 u96 96),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3900 u8 8)⟩,⟨(R Z721 u80 80),Z1812,Z2790,Z4017⟩,⟨Z1022,(R u37 Z1971 37),(R u122 Z2998 122),Z4117⟩⟩,⟨⟨(R u65 Z70 65),Z1293,Z2359,Z3524⟩,⟨(R (R Z455 u89 89) u105 105),(R u37 (R u1 Z1666 1) 37),(R (R Z2641 u113 113) u123 123),(R Z3942 u14 14)⟩,⟨Z883,Z1851,Z2815,Z4037⟩,⟨(R u21 Z1057 21),Z2017,Z3168,(R Z4133 u48 48)⟩⟩,⟨⟨(R u65 Z127 65),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u15 Z2398 15),Z3666⟩,⟨Z503,Z1749,Z2685,(R Z3960 u14 14)⟩,⟨Z926,(R u101 Z1891 101),Z2863,Z4082⟩,⟨(R u21 Z1083 21),Z2055,Z3246,Z4149⟩⟩,⟨⟨(R u76 Z181 76),(R u85 Z1481 85),Z2469,Z3816⟩,⟨(R u76 Z605 76),Z1774,(R u37 (R u21 Z2716 21) 37),(R Z4000 u48 48)⟩,⟨(R u91 Z980 91),(R u101 Z1932 101),(R u57 Z2924 57),Z4101⟩,⟨(R u21 Z1142 21),Z2161,(R Z3316 u96 96),Z4165⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
