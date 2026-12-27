import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s2637579 : Store4 := (node (node (node (node (node (lf 155655) (lf 16040583343) (lf 131407143297191) (lf 3506557)) (node (lf 44532435656713) (lf 4228341815) (lf 811091) (lf 16644374568)) (node (lf 1261021641035644936) (lf 1794255) (lf 3195163) (lf 16644964464)) (node (lf 30239724216359) (lf 122060287959190) (lf 3375445) (lf 30239724216359))) (node (node (lf 10000343173) (lf 132503030849681) (lf 1958123) (lf 117657408552976)) (node (lf 15944596496389) (lf 21475344416) (lf 8523833435) (lf 14228676692)) (node (lf 720662262378037388) (lf 6376005711) (lf 3195179) (lf 720662262378037388)) (node (lf 6715398561535624495238) (lf 794715) (lf 3342687) (lf 6715398561535624495238))) (node (node (lf 7305658333200028598407) (lf 169328347742228) (lf 69826572574767) (lf 100066027552796)) (node (lf 7822230218758660702340) (lf 6778560517) (lf 140203706269886) (lf 125358553464916)) (node (lf 2214797329) (lf 16040714383) (lf 3506487) (lf 2214797329)) (node (lf 8560118009301034123400) (lf 69825498701903) (lf 3424615) (lf 8560118009301034123400))) (node (node (lf 92918464454789) (lf 101717107875993) (lf 1974385) (lf 14228414548)) (node (lf 12282175639) (lf 963883583311200390) (lf 3514795) (lf 1925216)) (node (lf 29140078370853) (lf 131955422773452) (lf 3293509) (lf 29140078370853)) (node (lf 12685025453) (lf 106993846205060452603936802) (lf 3482023) (lf 12685025453)))) (node (node (node (lf 1597573) (lf 62125695688745) (lf 127558852591782) (lf 3408255)) (node (lf 7674566190327676371080) (lf 8523341871) (lf 2040037) (lf 16644472884)) (node (lf 119307817394313) (lf 1679437) (lf 3309861) (lf 119307817394313)) (node (lf 56627600613383) (lf 119311441764505) (lf 3490133) (lf 56627600613383))) (node (node (lf 1543577607) (lf 132503030800529) (lf 7584194605) (lf 10939990040)) (node (lf 46732801155093) (lf 1597507) (lf 2089087) (lf 15302418532)) (node (lf 12819030159) (lf 5302181903) (lf 3326251) (lf 12819030159)) (node (lf 26940786663461) (lf 6510256157) (lf 3490145) (lf 26940786663461))) (node (node (lf 1677795335) (lf 34638307581975) (lf 110620845065368920025317422) (lf 10469769244)) (node (lf 30238247673863) (lf 125907840311429) (lf 17249009904) (lf 131955623329876)) (node (lf 10625756950164750401552) (lf 62128917192783) (lf 3211583) (lf 10625756950164750401552)) (node (lf 10994736881380318609442) (lf 12913288357932669026382) (lf 3178861) (lf 10994736881380318609442))) (node (node (lf 95117487743109) (lf 136901614182553) (lf 1657386792661942320) (lf 15302156388)) (node (lf 118209782161559) (lf 180325276237892) (lf 3178773) (lf 126459138850916)) (node (lf 55528088969221) (lf 1744981) (lf 3424585) (lf 55528088969221)) (node (lf 12684992653) (lf 1603340847750594628) (lf 3391859) (lf 12684992653)))) (node (node (node (lf 1335443) (lf 3288702993) (lf 136904835915945) (lf 3539327)) (node (lf 1543675923) (lf 12819325111) (lf 1745077) (lf 12214599734)) (node (lf 7969822190145161576584) (lf 7315497029) (lf 3326247) (lf 7969822190145161576584)) (node (lf 88859811084653856798556166) (lf 119311374647448) (lf 3424599) (lf 88859811084653856798556166))) (node (node (lf 4764917767) (lf 3557187603) (lf 132507057823949) (lf 117657945423896)) (node (lf 86321931657363) (lf 811075) (lf 1720444884831944766) (lf 16107044931)) (node (lf 999903581619568790) (lf 14027448519) (lf 3424565) (lf 999903581619568790)) (node (lf 1333091880732491784) (lf 696349) (lf 3375461) (lf 1333091880732491784))) (node (node (lf 2751537157) (lf 1396149973036613654) (lf 132507192058063) (lf 16644276252)) (node (lf 47832446984199) (lf 6912860231) (lf 3227907) (lf 125358687682646)) (node (lf 88521223381137) (lf 62128917192781) (lf 3408193) (lf 88521223381137)) (node (lf 1433763) (lf 14967038159) (lf 3211631) (lf 1433763))) (node (node (lf 112711552966797) (lf 11585104751532957909018) (lf 9445818464107210014928) (lf 2031651)) (node (lf 12282159239) (lf 180325276221448) (lf 3277079) (lf 15435915366)) (node (lf 99517413531813) (lf 52232641372183) (lf 3162443) (lf 99517413531813)) (node (lf 4228243495) (lf 1892455) (lf 3449251) (lf 4228243495)))) (node (node (node (lf 4630585349) (lf 7583703057) (lf 893035) (lf 92368640737296)) (node (lf 15944596496403) (lf 17114325167) (lf 1153058409375531192) (lf 131953610063926)) (node (lf 12550643867) (lf 15906480325) (lf 3457321) (lf 12550643867)) (node (lf 100616656707719) (lf 8255168603) (lf 3178845) (lf 100616656707719))) (node (node (lf 13355786375) (lf 29140480991253) (lf 69826572574823) (lf 15771828248)) (node (lf 99516339658901) (lf 5704884293) (lf 140754603065566) (lf 17046683715)) (node (lf 1318945) (lf 16040714439) (lf 3359031) (lf 1318945)) (node (lf 6789194545579406164104) (lf 53332690034775) (lf 3506533) (lf 6789194545579406164104))) (node (node (lf 84122371432583) (lf 104465954168998) (lf 140203773452495) (lf 12080930868)) (node (lf 10268893331) (lf 56630687948871) (lf 3326211) (lf 16644751446)) (node (lf 811043) (lf 62128917192721) (lf 3522881) (lf 811043)) (node (lf 3288703013) (lf 6510338129) (lf 3375473) (lf 3288703013))) (node (node (lf 13892722831) (lf 103916399665309) (lf 9445818463007429755056) (lf 116559507521576)) (node (lf 18143619768341) (lf 12175328519692063703106) (lf 3424537) (lf 16107044971)) (node (lf 125906229469349) (lf 1540282755446259734) (lf 3342667) (lf 125906229469349)) (node (lf 16040468655) (lf 1612349146651181094) (lf 3391869) (lf 16040468655))))) (node (node (node (node (lf 9518817198302440767492) (lf 16040452239) (lf 130857454854342) (lf 3539325)) (node (lf 44533509398537) (lf 8523341883) (lf 811059) (lf 13087703092)) (node (lf 1261025489527685128) (lf 1925327) (lf 3244315) (lf 139654083887216)) (node (lf 56628003282983) (lf 118761685827734) (lf 3391829) (lf 56628003282983))) (node (node (lf 11074084997) (lf 97318390276241) (lf 1941613) (lf 9664462864)) (node (lf 29139004497941) (lf 175926021586976) (lf 8523833403) (lf 14362894422)) (node (lf 846764701413228692) (lf 7449747535) (lf 3244331) (lf 846764701413228692)) (node (lf 8486285992611741450374) (lf 745557) (lf 3375457) (lf 8486285992611741450374))) (node (node (lf 1122313) (lf 846777897163456660) (lf 62129856700463) (lf 10469531676)) (node (lf 1237015) (lf 97926681115943859833552900) (lf 141304358969585) (lf 126458065109076)) (node (lf 53328528744465) (lf 1712209) (lf 3522871) (lf 53328528744465)) (node (lf 8560118009301034107016) (lf 69825364451415) (lf 3457383) (lf 8560118009301034107016))) (node (node (lf 92919001325701) (lf 136901614297257) (lf 62129856946225) (lf 14362632278)) (node (lf 14429659287) (lf 1035941177349128326) (lf 3547567) (lf 16107044960)) (node (lf 55528357437477) (lf 5839167571) (lf 3342661) (lf 55528357437477)) (node (lf 15906250925) (lf 1876069) (lf 3506545) (lf 15906250925)))) (node (node (node (lf 1204359) (lf 7583703087) (lf 130857387475110) (lf 3441023)) (node (lf 7674638256168252850316) (lf 69823216705591) (lf 2040021) (lf 13087719478)) (node (lf 6789122479188201341064) (lf 5436448837) (lf 3211559) (lf 6789122479188201341064)) (node (lf 56628540203047) (lf 136903762043033) (lf 3539285) (lf 56628540203047))) (node (node (lf 2617319431) (lf 1080961229026328720) (lf 7315693613) (lf 92369177608216)) (node (lf 46732801187861) (lf 565315) (lf 69826438225983) (lf 15435874371)) (node (lf 14966841487) (lf 7449862223) (lf 3211569) (lf 14966841487)) (node (lf 1333091880732508196) (lf 794701) (lf 3514795) (lf 1333091880732508196))) (node (node (lf 2751537159) (lf 1396149973036711974) (lf 110621361578709332567638062) (lf 126454307012636)) (node (lf 47830433718279) (lf 1026937276495052932) (lf 3162371) (lf 16644735060)) (node (lf 10805813401) (lf 6510223437) (lf 3277119) (lf 10805813401)) (node (lf 1433773) (lf 12913288357382577635406) (lf 3244397) (lf 1433773))) (node (node (lf 95118293082253) (lf 1116994424628740264) (lf 1657386792527724592) (lf 15436374118)) (node (lf 12282159251) (lf 1477224662940811272) (lf 3227925) (lf 15772450916)) (node (lf 55528894341157) (lf 1531270608053633044) (lf 3457353) (lf 55528894341157)) (node (lf 3288719399) (lf 1603340847750594596) (lf 3506547) (lf 3288719399)))) (node (node (node (lf 1597587) (lf 7583703085) (lf 136905372803301) (lf 83572547584016)) (node (lf 10134659219) (lf 17114325179) (lf 17249018073) (lf 125356540198966)) (node (lf 7969822190145161560200) (lf 893005) (lf 3375401) (lf 7969822190145161560200)) (node (lf 88859811120685952352403462) (lf 136354006220952) (lf 3473751) (lf 88859811120685952352403462))) (node (node (lf 4765048839) (lf 3959873587) (lf 132507057627309) (lf 10201333784)) (node (lf 117108257235091) (lf 1614019) (lf 1720444884026638398) (lf 16107724912)) (node (lf 999903581619568782) (lf 14966989007) (lf 3473717) (lf 999903581619568782)) (node (lf 92919941079177) (lf 630813) (lf 3391845) (lf 92919941079177))) (node (node (lf 1677860873) (lf 105015777091751) (lf 132507192058031) (lf 139648446742556)) (node (lf 10256632912558071889926) (lf 6912925767) (lf 3252619) (lf 14362173526)) (node (lf 303139) (lf 7584096337) (lf 3440961) (lf 303139)) (node (lf 1925295) (lf 17114587351) (lf 3244399) (lf 1925295))) (node (node (lf 1171471) (lf 12819341499) (lf 9445818464107210014896) (lf 2031779)) (node (lf 14429642887) (lf 647245) (lf 3326231) (lf 131956831289446)) (node (lf 95119098552453) (lf 1540282755446358086) (lf 3195211) (lf 95119098552453)) (node (lf 7449468967) (lf 61029808365607) (lf 3187075) (lf 7449468967)))) (node (node (node (lf 2483200005) (lf 91882494582086001678942224) (lf 909419) (lf 100065222246416)) (node (lf 29138736029715) (lf 1144019321196298414) (lf 1040507) (lf 16644489270)) (node (lf 14698127515) (lf 1062963875027648652) (lf 3506473) (lf 14698127515)) (node (lf 127005875314855) (lf 6376087579) (lf 3342685) (lf 127005875314855))) (node (node (lf 13355835527) (lf 169328347856932) (lf 62129856897103) (lf 131951596797976)) (node (lf 117108525703317) (lf 6778626117) (lf 140754603065534) (lf 17047249022)) (node (lf 2214830105) (lf 13893165199) (lf 3408183) (lf 2214830105)) (node (lf 8560118009301034123428) (lf 69825498701915) (lf 3539301) (lf 8560118009301034123428))) (node (node (lf 92918464454791) (lf 104465954168982) (lf 8855513644349823500462) (lf 12215148598)) (node (lf 100615582834835) (lf 56630687883271) (lf 3350935) (lf 15301640288)) (node (lf 1351843) (lf 101553901350691461298487312) (lf 3547567) (lf 1351843)) (node (lf 7315267629) (lf 6510338081) (lf 3408241) (lf 7315267629))) (node (node (lf 11745222791) (lf 103915996946589) (lf 1007715) (lf 11275075624)) (node (lf 13745439023113) (lf 1695949) (lf 3473689) (lf 2031723)) (node (lf 125905424130181) (lf 122610110881991) (lf 3359055) (lf 125905424130181)) (node (lf 12819226791) (lf 1612345298024710182) (lf 3416479) (lf 12819226791))))) (node (node (node (node (lf 1106053) (lf 1450033) (lf 130857454854310) (lf 3359103)) (node (lf 82209907429036952849072136) (lf 4228309039) (lf 679987) (lf 116560312827956)) (node (lf 1261025489527668744) (lf 1794243) (lf 3244321) (lf 17047683198)) (node (lf 30239321546759) (lf 122060220711062) (lf 3424597) (lf 30239321546759))) (node (node (lf 11074183301) (lf 132503030833321) (lf 7584194661) (lf 16644177936)) (node (lf 29138736029701) (lf 175926021586976) (lf 1007725) (lf 786499)) (node (lf 846764701413179532) (lf 6375989319) (lf 3260715) (lf 846764701413179532)) (node (lf 8486322024707295297670) (lf 745501) (lf 3408225) (lf 8486322024707295297670))) (node (node (lf 13745036271623) (lf 1499191) (lf 69826438291535) (lf 116558702215196)) (node (lf 30238247673875) (lf 125908377247941) (lf 17249059064) (lf 14227955796)) (node (lf 6509830169) (lf 6510223439) (lf 3359035) (lf 6509830169)) (node (lf 385069) (lf 69825364418639) (lf 3506535) (lf 385069))) (node (node (lf 92919001391241) (lf 136901614297241) (lf 1657386792662171728) (lf 1335392)) (node (lf 100615582834823) (lf 4765294601) (lf 3383707) (lf 2031712)) (node (lf 29139809902597) (lf 6107619411) (lf 3375433) (lf 29139809902597)) (node (lf 12684992677) (lf 59930162520101) (lf 3539313) (lf 12684992677)))) (node (node (node (lf 1335431) (lf 3288703017) (lf 136905372803303) (lf 3473791)) (node (lf 7674638256168252850312) (lf 69823216672815) (lf 2039989) (lf 116560447045686)) (node (lf 7969714099905612644488) (lf 663629) (lf 3227943) (lf 7969714099905612644488)) (node (lf 56628540137479) (lf 136903762026649) (lf 3359063) (lf 56628540137479))) (node (node (lf 1543626759) (lf 3691421747) (lf 7315497005) (lf 13087473688)) (node (lf 46732801122309) (lf 581699) (lf 1720444884832075870) (lf 15436636262)) (node (lf 855771900466610318) (lf 7449731087) (lf 3375413) (lf 855771900466610318)) (node (lf 1333088032240467976) (lf 794653) (lf 3539297) (lf 1333088032240467976))) (node (node (lf 22541666164741) (lf 1396149973036711958) (lf 110621361574202983892762670) (lf 10469859356)) (node (lf 47832447000599) (lf 1630279) (lf 3187075) (lf 139652204838996)) (node (lf 10805813393) (lf 7583965261) (lf 3350935) (lf 10805813393)) (node (lf 1417379) (lf 14967070935) (lf 3309933) (lf 1417379))) (node (node (lf 112710479126669) (lf 1116994424628740248) (lf 141303419363561) (lf 1335403)) (node (lf 14429642899) (lf 180324605132808) (lf 3326229) (lf 131956697071716)) (node (lf 55528894275589) (lf 118761551593620) (lf 3490121) (lf 55528894275589)) (node (lf 4228259887) (lf 1603336999258325028) (lf 3539315) (lf 4228259887)))) (node (node (node (lf 873787397950718084) (lf 3288670225) (lf 136904835899561) (lf 85771570872336)) (node (lf 84672462880915) (lf 12819292335) (lf 17249018041) (lf 126456051843126)) (node (lf 1270064574820999186) (lf 14027432133) (lf 3408169) (lf 1270064574820999186)) (node (lf 100617059377319) (lf 778331) (lf 3490135) (lf 100617059377319))) (node (node (lf 9597689991) (lf 3691405331) (lf 1067481769849749676) (lf 126454038577176)) (node (lf 117108525670547) (lf 1630403) (lf 141304358887647) (lf 2031683)) (node (lf 999903581619536014) (lf 14027448463) (lf 3506485) (lf 999903581619536014)) (node (lf 101716705222823) (lf 12839366270349736509468) (lf 3424613) (lf 101716705222823))) (node (node (lf 2751602697) (lf 101717107859607) (lf 140203907735759) (lf 11275624488)) (node (lf 10256777027746147745798) (lf 5839052807) (lf 3260675) (lf 15772336214)) (node (lf 319523) (lf 6510223377) (lf 3473729) (lf 319523)) (node (lf 1053944579064430754) (lf 17114587343) (lf 3285391) (lf 1053944579064430754))) (node (node (lf 9731956871) (lf 12685107355) (lf 8892402629997261095088) (lf 17046986878)) (node (lf 14429905047) (lf 745549) (lf 3375385) (lf 16644882534)) (node (lf 125905692598437) (lf 1540282755446358038) (lf 3244363) (lf 125905692598437)) (node (lf 7449600047) (lf 61029808136231) (lf 3219847) (lf 7449600047)))) (node (node (node (lf 4630683653) (lf 97318524493969) (lf 876643) (lf 13087408144)) (node (lf 46730922074131) (lf 175926021586976) (lf 1007707) (lf 139650191573046)) (node (lf 981886983818403986) (lf 1695823) (lf 3522857) (lf 981886983818403986)) (node (lf 127004935774343) (lf 14967070875) (lf 3211615) (lf 127004935774343))) (node (node (lf 13355901063) (lf 169328347856916) (lf 62129856897071) (lf 16644243480)) (node (lf 117108257235077) (lf 6778691653) (lf 140754602934462) (lf 117661971955796)) (node (lf 53328528777241) (lf 16040845519) (lf 3424567) (lf 53328528777241)) (node (lf 8560081976655523119240) (lf 53332690001999) (lf 3359079) (lf 8560081976655523119240))) (node (node (lf 92919001325703) (lf 101167352037526) (lf 9372026984762365821102) (lf 1335363)) (node (lf 118207768879251) (lf 127008023109831) (lf 3416479) (lf 15435874400)) (node (lf 1368227) (lf 132505178595473) (lf 3178821) (lf 1368227)) (node (lf 7315234853) (lf 1585320401457250336) (lf 3441009) (lf 7315234853))) (node (node (lf 927837190414786694) (lf 103916332548268) (lf 1007699) (lf 125355600674856)) (node (lf 18143619768329) (lf 1679555) (lf 3490073) (lf 2031851)) (node (lf 8412526040113556504708) (lf 119311441649815) (lf 3457359) (lf 8412526040113556504708)) (node (lf 16040452263) (lf 1612349146650951718) (lf 3441021) (lf 16040452263))))) (node (node (node (node (lf 1335429) (lf 3288719401) (lf 1071984270166769830) (lf 3383707)) (node (lf 6493974569610265067656) (lf 8523341879) (lf 1666398938913718322) (lf 12080382004)) (node (lf 119307280507017) (lf 1053962173398220994) (lf 3227941) (lf 119307280507017)) (node (lf 56628540153895) (lf 136903762043093) (lf 3473749) (lf 56628540153895))) (node (node (lf 7231862348606289805445) (lf 132503030833297) (lf 7584194637) (lf 85772107743256)) (node (lf 46730922074117) (lf 21475229728) (lf 25502367852) (lf 1597536)) (node (lf 14966546575) (lf 7449731143) (lf 3309867) (lf 14966546575)) (node (lf 1384489) (lf 794709) (lf 3440993) (lf 1384489))) (node (node (lf 22541666164743) (lf 30239992635415) (lf 69826438291503) (lf 117658213859356)) (node (lf 47830433718291) (lf 117111747289221) (lf 17249059056) (lf 15772319828)) (node (lf 6509830161) (lf 7583965263) (lf 3391803) (lf 6509830161)) (node (lf 876591) (lf 12913153249393756520526) (lf 3539303) (lf 876591))) (node (node (lf 86321394720901) (lf 136901614280857) (lf 1657386792662171696) (lf 15301640227)) (node (lf 118207768879239) (lf 5436383241) (lf 3457297) (lf 17046683744)) (node (lf 55528894308389) (lf 5839151123) (lf 3408201) (lf 55528894308389)) (node (lf 11611185293) (lf 59930162274341) (lf 3359091) (lf 11611185293)))) (node (node (node (lf 1597575) (lf 62125695672361) (lf 132506789404841) (lf 3506559)) (node (lf 7674638256168252833928) (lf 11732696719070832541742) (lf 1876181) (lf 117659958689846)) (node (lf 7969822190145161576596) (lf 630853) (lf 3309863) (lf 7969822190145161576596)) (node (lf 88858040197222780681601030) (lf 136354006221012) (lf 3408215) (lf 88858040197222780681601030))) (node (node (lf 2617434119) (lf 3959857203) (lf 110016382146554406048989228) (lf 116558433779736)) (node (lf 83418980732527781374738436) (lf 680003) (lf 1720444884832075838) (lf 1597547)) (node (lf 999887088542466190) (lf 100949364644900102929432590) (lf 3391797) (lf 999887088542466190)) (node (lf 1333091880732508168) (lf 696397) (lf 3228003) (lf 1333091880732508168))) (node (node (lf 1677795333) (lf 1396146124410372118) (lf 140203907735783) (lf 131951865233436)) (node (lf 47832446984211) (lf 5839118407) (lf 3195139) (lf 14362083414)) (node (lf 10805780625) (lf 5436448785) (lf 3375425) (lf 10805780625)) (node (lf 1925293) (lf 17114587355) (lf 3342701) (lf 1925293))) (node (node (lf 112710479093893) (lf 1116994424494424216) (lf 141303419363505) (lf 16107462768)) (node (lf 118209782145171) (lf 180325276237832) (lf 3211543) (lf 16644866148)) (node (lf 88255274378863047984037892) (lf 1761367) (lf 3539273) (lf 88255274378863047984037892)) (node (lf 7449485359) (lf 1603340847750348836) (lf 3252619) (lf 7449485359)))) (node (node (node (lf 1409359877) (lf 7583703081) (lf 136905372803241) (lf 10939924496)) (node (lf 1220629) (lf 17114325175) (lf 16711884985) (lf 12214689846)) (node (lf 10537361555) (lf 15906513101) (lf 3424553) (lf 10537361555)) (node (lf 127005338443943) (lf 6376087635) (lf 3539287) (lf 127005338443943))) (node (node (lf 11208302727) (lf 1482805) (lf 1957999) (lf 10201423896)) (node (lf 86321931657349) (lf 1613893) (lf 141304358887615) (lf 2031811)) (node (lf 999903581216882830) (lf 14966972615) (lf 3522869) (lf 999903581216882830)) (node (lf 128105521160359) (lf 1826911) (lf 3457381) (lf 128105521160359))) (node (node (lf 2751668233) (lf 855785096552431766) (lf 140203907735727) (lf 12080021539)) (node (lf 10256777044238822162438) (lf 6912794631) (lf 3293443) (lf 131955757547606)) (node (lf 417827) (lf 7583965201) (lf 3506497) (lf 417827)) (node (lf 1417261) (lf 1144036915530088654) (lf 3342703) (lf 1417261))) (node (node (lf 11745239183) (lf 12819325083) (lf 9445818464106941382832) (lf 13087604776)) (node (lf 1253401) (lf 745551) (lf 3408153) (lf 139653412798566)) (node (lf 99517145063557) (lf 1540278906820018198) (lf 3293515) (lf 99517145063557)) (node (lf 11879702695) (lf 1612349146651181126) (lf 3375485) (lf 11879702695)))) (node (node (node (lf 4630814725) (lf 132503030849705) (lf 1007723) (lf 116557896908816)) (node (lf 46732801122323) (lf 21475344432) (lf 1007675) (lf 14227767363)) (node (lf 1286173) (lf 5436465223) (lf 3162411) (lf 1286173)) (node (lf 127005875298439) (lf 14899962010) (lf 3318163) (lf 127005875298439))) (node (node (lf 13356032135) (lf 1387137825643986964) (lf 69826572574799) (lf 92369446043676)) (node (lf 117108525670533) (lf 5704818693) (lf 1153061708313116862) (lf 14227865684)) (node (lf 6509830173) (lf 14966972559) (lf 3473719) (lf 6509830173)) (node (lf 8560118005452542083208) (lf 69825498701911) (lf 3408231) (lf 8560118005452542083208))) (node (node (lf 84122371432581) (lf 104465886920854) (lf 9372022478413690945710) (lf 14227767331)) (node (lf 10268893319) (lf 127008023044231) (lf 3449251) (lf 876640)) (node (lf 1351717) (lf 132505178579089) (lf 3227973) (lf 1351717)) (node (lf 11879686309) (lf 6913040483) (lf 3457393) (lf 11879686309))) (node (node (lf 26940249612297) (lf 1564735) (lf 1007667) (lf 11275165736)) (node (lf 1261025489527685140) (lf 1695939) (lf 3522841) (lf 17046683755)) (node (lf 1368103) (lf 122060287959238) (lf 3178833) (lf 1368103)) (node (lf 12819226767) (lf 128108608413863) (lf 3473789) (lf 12819226767))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdca383c2d306e5 0x169a384c2d9077a 0x1c3627c870b8be2 0xdd2387c49b0961) (w 0x11f4258471186c6 0x16ce2fd85b28e27 0x13d4272858d06f1 0x8f238bc1030e2b)) (q (w 0x163238cc22d0152 0x1c762b2871b8c0e 0x1c7e16982ed06f2 0x13d4390c6070a71) (w 0x8b407f824d0e47 0x17ec2fc47258152 0x1ca606680fe8e4f 0x13d2395c439095d))) (q (q (w 0x11fc126472d8e36 0x138430585410962 0x1cbe2c8859509be 0xe02398c48506e9) (w 0x181c302473381c6 0x36406f80148e6b 0x176a39cc0670e6f 0x28c11e473b8e4e)) (q (w 0xfda39fc4850e7b 0x181c2c0474187be 0x17ec2a845818b1a 0x1d162fa85728e87) (w 0x18143a3c6070b45 0x16041b5474987ba 0x13942f384868b03 0x14c62f885308bcf)))) (q (q (q (w 0x1d2e2e185e10b25 0x96a3a6c7210a59 0x17ec2c1474f852e 0x1d1e3a3858c8ea3) (w 0x16a23a9c4e50a59 0x1d562ab85a98b56 0x1d0c297475787ba 0x16162f885848eb3)) (q (w 0xdcc3adc47d0959 0x1d7e14384b08ebb 0x153a020c19d0081 0x17d428047618c0e) (w 0x34e27780d28a03 0x4b2277c7210a9d 0x52c09747638296 0x1d9e30385d88ecb))) (q (q (w 0x168c1ee47698b7a 0x149c2cf85768ed7 0x1d723b6c1c905f2 0x96a194c329065a) (w 0x136c294432d84fe 0x1c4c1b945298392 0x1dbe24183ec8ebb 0x13ca3b8c3d30e65)) (q (w 0x17ec29744f389b6 0x19cc35b80148ee7 0x1dd62d585348d6f 0xdac11f87778b12) (w 0x161a3bdc22d0ef3 0xdac3bec5b70bc2 0x1d84302477f87da 0x1e063ac82a68ec3))))) (q (q (q (q (w 0x6fa2c4c5ab0b11 0x16f23c1c15b02ba 0x1e1e2d887858c0e 0xdaa3c4c4a10961) (w 0x149c0e4478b890a 0x11a43b386048a4f 0x1e3619c845e8ecf 0xdd23c7c7610e55)) (q (w 0x1a8c39b47918e26 0x196a3c9c0e30cc6 0xa823cac15d04ba 0x14e412744ef89de) (w 0x14c42fe479789ca 0x17f23ccc23d0a63 0x99c342479b8be2 0xa1c12542678c5e))) (q (q (w 0x1e7e2a782a08f3b 0x1e8605b80b10029 0x1e8e14384ef0495 0x14523a1c7430bf1) (w 0x6ac3d2c52f0bf6 0x1e9e0b382170476 0x1ea630f8219054d 0xf5a3d5c0b70225)) (q (w 0x138c301439d873a 0x1eb609f87a287af 0x112417c87450ba1 0x182c2ca875c8f5f) (w 0x14f42a084df09c2 0x1d7614383bf0496 0x182c3d8c5f10b21 0x1d7c3dac3730f67)))) (q (q (q (w 0xefc3ae847f090a 0x1ede2f885688ebb 0xf7417787b98b4e 0x150c1eb84a68f77) (w 0x14f62f8853c87af 0x12c412587bd8c16 0x137c2b482ee8f7f 0x148c2f784d08ad3)) (q (w 0x17c428b47c18006 0x8ea3e2c5dd0f87 0x17bc2ba47c7845a 0x1f2e23d83ea8f93) (w 0x159a3e6c3bf06e5 0x92a2c1c5830bf6 0x59c1f647cf845a 0x4bc13b829a8fa3))) (q (q (w 0x136c26c4277826a 0x13662d585948537 0x59c0d544db8a82 0x1f4e14387ce8b2b) (w 0x1f5624583a70c5d 0x12e23ebc35307b9 0xd8c1b947d987a6 0x1f763ac82a08fb7)) (q (w 0x10cc18347df847a 0xad423b84730662 0x94e12984ba8fc3 0x78e23b81e308e1) (w 0xdee24c837b0971 0x1f643f1c48b0d79 0x11c40f184348fcb 0x1f9e19b82e083c7)))))) (q (q (q (q (q (w 0xfc15a87e98972 0x122c1c847eb86de 0x10043f547ed8932 0x1f9620083a70fca) (w 0xa9c3f5c743094d 0x8b40a287a28fdf 0x146c10b81ae8fe3 0xd4c177856d09c2)) (q (w 0x93a3f9c05709c3 0x8b41bc84db89b6 0x1fde1df87f5819a 0x129a3fcc75d0d31) (w 0x16ac2b647fb8852 0xbbc3fec51b0adb 0x129a400c1af0fff 0x138c27f480388c6))) (q (q (w 0x20161e6838089ff 0x201e10b84250fdd 0xa9c2a980570ad1 0x11cc23882050686) (w 0x15c1774471859a 0x13741a185670ad3 0x129c10285f908ee 0x1b2423884230fde)) (q (w 0x1e8a238c2cd100e 0x19e40cd868d045a 0xffc0bf814508e2 0xf72238c49b0802) (w 0x1ffc0d6480786b2 0x122423886c08fff 0x1b34245848d0d0a 0x11c63f287d50916)))) (q (q (q (w 0x134626984d10005 0x10d2238c3a708e1 0x10d62398477062e 0xbb2269c1190261) (w 0x14a42eb47e580ae 0xd0c21184749013 0x1c2e38585169017 0x150a28ec4e30a39)) (q (w 0xd4c177454389c6 0x14da407c057101b 0x1f040e4481189c6 0x148e29181c88f83) (w 0xbe2409c47b07d1 0x9e40ea45758aea 0x17842ef427984f6 0x177e15e82e884f7))) (q (q (w 0xe7e1e7811b073d 0x205629785fb09ed 0x165240bc5b30acd 0x15b41744595842e) (w 0x138c2f24819857a 0x8fa271c55908d6 0x17842b5481b8152 0xdaa40ec4fb0ad7)) (q (w 0x49c04345838b06 0x1e7423f875e903f 0x1e7627285390c0a 0x132e26684cb0005) (w 0x1462266c71b0a59 0x208e27d88218bc2 0xdda412c72d06ed 0x33411684db89b6))))) (q (q (q (q (w 0x20a60618378904f 0x206a415c2970981 0x17c427c481b9022 0x1fca416c55309f3) (w 0x1d7432947f3859a 0xd8c3e6482f8c82 0x20ce15a82e09063 0x7d422482831011)) (q (w 0x8fa404c4ad0962 0x41241ac105102a 0x59c3ff4837809e 0xddc242824e8fff) (w 0x20ee24283769073 0x20e629c858d1071 0x40a41ec0570205 0x1b0241fc2a7105a))) (q (q (w 0x129c21288418912 0x139426185f70d92 0x1fdc23e88390d9a 0x1fca3fbc827019a) (w 0x66c33c87d502fe 0x1a1423887f70d1a 0xb340bf87d5091a 0x125412d4827874e)) (q (w 0x211605281049087 0x1c3c423c27f1085 0x212636484c30d9a 0xf7425382051015) (w 0x153c2d185f7054e 0xde406188489017 0x202c272858d0c0a 0x1b340a2849b077e)))) (q (q (q (w 0x1a3441386c90986 0xffc0bf82cd0fee 0x123434287d50802 0x1b02272c3a708e2) (w 0x11d424483430ffe 0x59c0d647f7859a 0xa8406188468fff 0x137427b85510206)) (q (w 0x15c21184a70bf2 0x137626186cd0936 0x137c28b87ff1081 0x1fdc10282a70aa6) (w 0x5143f8868d09ba 0x1fcc36484c30d9a 0x10041ff817f00ae 0x11c424686850faa))) (q (q (w 0x13bc3e74471874e 0xf4c260827f09bb 0x1fc435e86cd028a 0x11c433c819b0d1a) (w 0x10040bf868509ca 0x11c624683a70faa 0x8f226fc06b0115 0xf72272c4fd0eea)) (q (w 0x17e61bc85178e8e 0x22a3a3c81d0205 0x15c3ff4775844e 0x1fc608b80948fab) (w 0xa4c26040b5816a 0x11c624584708fe7 0x15923fbc3530bf1 0xd4c28b480b8c0e))))))) (q (q (q (q (q (q (w 0xefc34686991062 0x1a6602f80888a2f 0x1b5a40ec6070a25 0x1ce404447f98ff2) (w 0x186c13bc27700ca 0x4e409f8147105e 0x5740bf875d0a2e 0x145e25482b5059a)) (q (w 0x51c32382770c41 0x1940464277827e 0xa9410282190c42 0x4e43d1427784ee) (w 0x14e4303854f04ee 0x1a3c11682870fa6 0xcc419b815d0a2e 0xfc15a82e10676))) (q (q (w 0x5fc16687f90952 0x145e11687ac84ef 0x1e8429cc14b021d 0xb340bf875c8c37) (w 0x122c35e86cd0c43 0x145c322468f874e 0x5fc36680e30c36 0x122c01f82b502ba)) (q (w 0x1a3c1d38493092a 0xe9c346451788e2 0x145e24585170d1f 0xe9c39cc3ad0c89) (w 0x124c245861b0ebb 0x186e07082b5092a 0x145a3d6c7dd0475 0x11c401f815d0c36)))) (q (q (q (w 0xbe43a2859c8a2f 0x1a621e5c3cb0c37 0x9d413e469980ce 0x45c031801484eb) (w 0x45c097427d8216 0xcec34c80150e6e 0x4be15a83370662 0x9f234cc215054d)) (q (w 0xcec170427d8f42 0x187a39bc03f056a 0x4fc0a38645025e 0x52c39c47458272) (w 0x4bc2a787a88e73 0x36441c811d0c0e 0x1ce409a81330186 0xc043a284dd04fe))) (q (q (w 0x5fc24586c905c2 0xfc15a82cd02ba 0x11c420087370fe6 0x4761d385170986) (w 0x1a34097c0e10e9d 0x47424a84710916 0xe9c3f183a70a2e 0x129c2f085fe823b)) (q (w 0x1e9c2ca847f0a32 0x1f9c08e4301884a 0x1dc208ec03f056a 0x145c08e85198716) (w 0x122c342411d88e2 0x47608e848d074e 0x9f63b2814b04f9 0xe9c34282770d99))))) (q (q (q (q (w 0x78c01f815d0342 0xbec19b83310972 0x12241c582e10606 0x9a4246848b0932) (w 0xfc15a815d0342 0x474238840107fe 0xfac24087cc84ef 0x181c2f885b10b22)) (q (w 0x96a28bc6050c16 0x12c413f859181c2 0x10940b3849b0a2e 0x1b343648679077e) (w 0xe9c34286bd0d82 0xcdc19884b903c6 0xe2c170830305f6 0x122c24c8489091a))) (q (q (w 0xad4166819b04ca 0x11c420083ff007e 0x126c3af41e3823a 0x1a3228bc3bf0607) (w 0x1b222cac48b0c42 0x122421a86c10602 0x1af41c5849904ce 0x122c07b817f0b2a)) (q (w 0xe9c24586790d9a 0x7dc0cb81fb0976 0x78c13b81cb03a6 0xffc2008471023a) (w 0x74e1bd87e8823b 0x9a40d041e3856a 0x12ec0fd81e304ca 0x68601f815d0dce)))) (q (q (q (w 0x1a1a0f1c74d0479 0x18cc34886cf0fea 0xb340bf84b9076e 0x99e200811d091a) (w 0x99a13bc799094d 0x100412984010fb2 0xffc01f82b503a6 0x4740d086e70802)) (q (w 0x1b9a0d0c3ff0802 0xadc1b641d3823a 0x1b6c180868684a7 0x130c3718489091a) (w 0x5fc08e81a103a6 0xc061d8864884cf 0x8b426d80c304fa 0x9f61b1815d02fe))) (q (q (w 0x9f21bdc6070b61 0x1b3c17083370676 0xfc15a82cd0ee2 0x99c33d819b0d22) (w 0x122c35f8493092a 0x6840e9848d0d0e 0xf4c36741a1823a 0x93c13f80cd0982)) (q (w 0x14bc2fd853b0f9e 0x8b40d086330e32 0x122c24686bf0d0e 0x99c33d819b0d22) (w 0x474200817f03a6 0x74e13285908343 0x8fc133c48307d5 0x156c2f885370b6a)))))) (q (q (q (q (q (w 0x11ca13ec6030bfa 0x6ba170c477062e 0x12041fb41af80ae 0x12b21ffc377062f) (w 0x1d9c25644358872 0x11ce2f8860a88e3 0xfbc253879b0b69 0xf401f825c87df)) (q (w 0x125619c845c807b 0x14be22284470ed9 0xbb229bc48107f5 0x7ec0d145918e3a) (w 0x7ee2ec84688347 0x97412d803d0345 0x16d20d1c0e90706 0x1df41f445958be2))) (q (q (w 0x18163a986048b6b 0x11c2239c4730b81 0x17842e144718936 0x68c07487948b87) (w 0x188640e85bc8347 0x102a39bc425094d 0xfba3a2c437059a 0x9721f7c2bd084a)) (q (w 0x1d4e0bf874d8186 0x43a2dbc5e10b6d 0x96a010c1110042 0x10223b3c27f0186) (w 0x1e6e0bf877d859a 0x16323d0c53706ed 0xaf41bb83ed06f6 0x10221bdc3df05a6)))) (q (q (q (w 0xa6c001458d8072 0x1e9e03b81348537 0xfe23d4c7610965 0x9fc12b47d987be) (w 0x10dc26047dd82fe 0x15662ad85588fcf 0xd5c235455b8546 0xb4c1ef83fa8fd3)) (q (w 0x16f440582ec8feb 0x17022dec7f5057a 0x126c25745c18be2 0x1fe613f84bc8be3) (w 0x1f2617c87c90abd 0x202e0ea82930979 0x116a22fc42108bd 0xad4171445b8842))) (q (q (w 0xace15982ca85c7 0x11720d2c15d0349 0x56c0be42cb8842 0x1176210878c82fb) (w 0x10ba210c4210929 0x5540c7442f8832 0x64e0aa8192831f 0xb0a0aac1550321)) (q (w 0x106c22541918556 0x112e20d844c8587 0xf82224c41b0891 0x54c0b743e1883a) (w 0x73e0e787e082df 0x14ba194c3c50651 0x9140d1444d8836 0x125626b80028347))))) (q (q (q (q (w 0xa267c4cf0005 0x147c0e4400389aa 0x135e29081c889ab 0x9c20e4c5250391) (w 0x151c138451f8a8a 0x14862b882f884e3 0xbe2292c57305f1 0x15e417c452f8aee)) (q (w 0x15162bd832e85f3 0xf82197c57d065d 0x17a424343e18b5e 0x15c62f684868a8f) (w 0x147a243c5eb090d 0x181c2a2451f8c0e 0x9c62fd82708a8b 0x139a2a3c5fb0a8d))) (q (q (w 0x178419744e78bc2 0x13f62d584fc865f 0x148226ac5f309a9 0x17d426745218be6) (w 0x135e2fa84d6899f 0x13aa292c5f50a49 0x17bc28344eb8bde 0x14362f7850c8a0f)) (q (w 0xf822afc5ef0abd 0x175400143e18bde 0x7262ea81c88007 0x12522b0c59f0ac1) (w 0x167c29744958b3e 0x14462a685108a5f 0x52276c54d09d9 0x1abc00a42ff85fe)))) (q (q (q (w 0xaa615480148a9b 0x5215ac2b50029 0xc1400a42fd85fa 0x15ce33b8014860b) (w 0x522bbc6a90029 0x1aec00a45798d42 0x15f635980148af7 0x522cfc6a30029)) (q (w 0x1ab400a45ab8d16 0x175631680148b5f 0x522f0c6a70029 0x187400a45e98d06) (w 0x4e0098306802b 0xc1a004c009060d 0x19b42a6400f801e 0xaa632e82a8860f))) (q (q (w 0x15ca1f0c15907c1 0x19a42bb454d8caa 0x15de33085788ae7 0x15f22bcc6750af5) (w 0x198c2cf457b8cde 0x167e32d85aa8afb 0x17522d5c66b0b5d 0x19942f045af8c52)) (q (w 0x178632c85e88bab 0x8ea00ac6170029 0x1f022f4c1670ede 0x5942f5c231045e) (w 0x17a22f6c241047a 0x1ada2f4c7730b66 0x1bf4004800f0026 0x1654133823a8bdf)))))))) (q (q (q (q (q (q (q (w 0x129c30185fd1022 0x10222cac167084a 0x150c12645f38336 0x10943f445f58c22) (w 0xc443b645fb8432 0xfac1f6841903b6 0xd9c16a84d08c0f 0x1c4230bc37506f2)) (q (w 0x16dc1f5461d8e5e 0x165411d847b0a66 0x8ea316c42502ce 0x11fc316465b8f02) (w 0xd4c17845958b2a 0x13e42a982a68c5b 0x1e2c11e4677820a 0x1f02341c7730ea2))) (q (q (w 0x1342345c1830312 0xeec3c446a1818a 0xd241a882f88d47 0xc27880d68693) (w 0x10dc1db84b886a3 0x11a425583dc8d4f 0x1aa610b82a68957 0x45c04ac0ed0129)) (q (w 0x16b42f284aa8d5b 0x1abe11a824c8957 0xa9a359c3d306fd 0xf342f746bb8ab2) (w 0x26424a476f87a2 0xf7c21c83f68133 0x1e260c2824e8f03 0x1e2e03a806b010d)))) (q (q (q (w 0x1a823c6c32b08c9 0x10941f446a18192 0x106420f84a68f83 0x3b407986b68fc3) (w 0xe9c24886ca81db 0x7b40f784ae8fd3 0x15fe290857e903b 0xbe2413c2970979)) (q (w 0x10741f544f389e6 0x20c601883fa905f 0x29e02680a70209 0x20e6192832b07ed) (w 0xfa2418c02f1061 0x106c256484787be 0x128c2584849883e 0xc4c1f444a38506))) (q (q (w 0x20be20c882e9097 0xa82426c42b094d 0x204c253484f8506 0x21461a282ee9027) (w 0x10ae21587cb1099 0x15ca429c0c31079 0x21560048013001e 0x12f4260844f0991)) (q (w 0x216627e80fe90af 0x22a42dc0f504bd 0x10ba42ec07906ba 0x112242fc52f0b9a) (w 0x83429348618bae 0x3c2be4863840e 0x15f636a80130012 0x1b561ee87b905e1))))) (q (q (q (q (w 0x1ee62a787350961 0xa822a5c54b051d 0x128c3b648658f72 0x13e42a982a08947) (w 0x20b6416810490cf 0xbc2434c7a90549 0x1fa2435c4fb0ad6 0x113c25c47e9891a)) (q (w 0x150c2e3486d8986 0x1fae3f582a090df 0x21c61e083bb0a5d 0xeee1e083bb0ae9) (w 0x1d3a439c3d30d99 0x208c081487581ea 0x21de212846a9047 0x1c36082870d07b9))) (q (q (w 0x93243cc2df0705 0xa9a43dc54f0e42 0x1e3c15247438e86 0x126c256478f8936) (w 0x21fe036812490fb 0x220611080770115 0x220e22b82990975 0xf72442c075010d)) (q (w 0x221e1a282e9064a 0x212a444c0490205 0xb0c1fb484b8576 0xa140c5824a9117) (w 0x1a840c6824e911b 0x223e2938523092a 0xc8e191831f07ed 0x1012161c5d10585)))) (q (q (q (w 0x224625484030342 0x1cda449c35507b9 0x109440948958e4e 0x226601c82e2912f) (w 0x1c1a01bc0370b19 0x3a41c1458d8e36 0x227626184989137 0xb8a44fc35908d5)) (q (w 0x22861c18381066e 0x1640a780df0221 0x10ec16883f69147 0x229e21c84b2914b) (w 0xb4c38386a707ed 0x22a63b483fc8d4f 0x101229bc5370e0d 0x42a455c403023a))) (q (q (w 0x95a456c0b700be 0x32c14d48af82fe 0x15d417c8617018e 0xb3c19485448c2f) (w 0xca639a871b087e 0xde42a2c74b07ed 0x1f061ef87c09163 0x1dfa459c74b07f5)) (q (w 0xffa45ac3df057a 0x12ba1ffc71b0f0a 0x16d41b548b788e6 0xfae1ef83ea8b6b) (w 0x8f245cc0cd06ed 0x216429a48bb845a 0x1eae03187aa90b3 0x3fa399c38b0e65)))))) (q (q (q (q (q (w 0x51407f48bd8146 0xe9c245869e917f 0xefc143872e9183 0x200e40184ae9187) (w 0x154430485f7053e 0xabc11685470bce 0x2316143849b0562 0x8f2460c8c10d49)) (q (w 0x115c25f48c78eee 0x23261c4877088af 0x1f42465c0ab0479 0x12fa466c2b10556) (w 0x8f2467c45507aa 0x20442dd48d19022 0xe0419b838291a7 0x179c296823c866f))) (q (q (w 0x53c032810a91ab 0x14cc2db83ec91af 0x236e43d82a091b3 0x12ba46ec43707ed) (w 0x3cc1c248df850e 0x8b4143824c91c3 0x2396029810291c7 0x432473c22d0a8d)) (q (w 0x4ec07f48e9812e 0x231e463836a91d7 0x154a476c0cd11c5 0x85c23448ef8f6e) (w 0x57c3b9823a91e3 0x23d63a484b291e7 0x23de1af806d011d 0x43247cc13f0541)))) (q (q (q (w 0x230435a48fb81c6 0x23f613f825e9183 0x151a47fc29704bd 0xfc17149018472) (w 0x24160cd825c9207 0x44244dc0391135 0x2a439449078272 0x2426398824e8e53)) (q (w 0x10616f80750081 0x242e05880b70aed 0x1efa486c06d0241 0xa1c24d87a307b6) (w 0x7e60fc82ca921f 0x2446189839505f1 0xa2e145828d0ed9 0xfdc1fd81f3031d))) (q (q (w 0x27c056829a831f 0x3c00985ae851b 0x7522d7c6390012 0x17ac11e427384e6) (w 0x5cc11181bc8bd7 0x1e240b7463980c2 0x148c24a850701a2 0xd0422d49138a4e)) (q (w 0xefc3c842038406 0xaf41f64341850e 0x54c0ab823a88b7 0x24562a7829e82af) (w 0xde21bdc36306f5 0x1d2e16987f50e96 0x3fa48bc19b04b1 0x9fc0e9486790ce))))) (q (q (q (q (w 0x246e24686709233 0x54e0ac815308b5 0x1020acc75b06e9 0x1ef4257404180b6) (w 0xd4c234475b850e 0x126c1df84ac923b 0x101419c8832923f 0x246c0ab86569243)) (q (w 0x195e227889082af 0x195a48dc09704a5 0x234c0ab4657881a 0x199c245865f02a6) (w 0x38c29c41538912 0x54e0a9867082af 0x14e60cd826104b9 0x1021f0c2b107c1))) (q (q (w 0x1064488404181e6 0x197e00588a081e7 0xca2215c1d90855 0x1f42194c347078a) (w 0x28404c466787be 0x24041b5409982a6 0x16fc2c786a68143 0x8b4408823a8ce3)) (q (w 0x16ec17283ec8d4f 0x61c1fd81ad0d4e 0x5b411f47d187be 0x62402381ac9143) (w 0x248e3bb82409223 0x2426390871b1211 0xb4c1b380c706ed 0x236646c823e924b)))) (q (q (q (w 0xf7c493c2d307ed 0x1bae37588549253 0x1676292859d0791 0x93a42ac2d306ed) (w 0x175211ac0cf046a 0x243a495c0df01b2 0x7cc234490f845a 0x1d2421a492d83d6)) (q (w 0x8b443d829e925f 0x7a4139487b850e 0x1d94090812303fe 0xbc06a41238262) (w 0x12b206ac24d0496 0xa7a0f4c4a10786 0xf720ffc6030ab2 0x54c4044273861a))) (q (q (w 0x11360a9844c8ecb 0x1a2a2f6c1530bd9 0x54c303468b82a6 0x132e0a984ca8c0f) (w 0x133a001c1530005 0x54c14d44cf82a6 0x13460a984d08537 0x149a24ac1530929)) (q (w 0x54c294452782a6 0x148e0a985228a53 0x135a26ac15309a9 0x54c0e444d782a6) (w 0xd460a983508393 0x1db2251c1530945 0x54c431476d82a6 0x1a860a986a09013))))))) (q (q (q (q (q (q (w 0x185a431c153111d 0x54c145461782a6 0x17ae0a985ea8517 0x244a146c1530519) (w 0xd143b6415382a6 0x18f41c486d8911f 0xe1c1c686308713 0xe2c31743898712)) (q (w 0x2dc35b46318d7a 0x143c0aa49138162 0x12542934931892a 0x24d616b83fa9267) (w 0xb5422484d10ba5 0x24de38387cd064e 0x6e2318c3890c61 0x117c23a493980ca))) (q (q (w 0x5bc24a850888eb 0x2400785d48a13 0xbe249dc6e10026 0xa04404493d8536) (w 0x6ea49fc2a1054e 0xed2011c1c10046 0x14222ccc5210b32 0x142611d823d0036)) (q (w 0x152a069c4cf01a5 0xb7c20441c98392 0xee42ba419d833a 0x98c12d454b877a) (w 0x24f615c893c9283 0x250e11680cd0499 0x6c24a2c0e90a71 0xb7c470494782ce)))) (q (q (q (w 0x444049811285bf 0x23860c387ce8127 0x402395c49b0e55 0x10a43b649498152) (w 0x253616982e89297 0x20a2484c0cd1211 0x42a414c25f059a 0x33c1ba494f816e)) (q (w 0x254e13f84ba92a3 0x1bf424583a70d8d 0x1c4c38346c78dc2 0xa7a370c71b0e6a) (w 0xa3407946fd8eb2 0x8f4253818d088a 0x1c9c3e784af0ebe 0x154439087350ee6))) (q (q (w 0xa1c116829f0a9e 0x8c434549558936 0xaf43334957845e 0x14de169853692b3) (w 0x1e8616d80d10f41 0x235a2adc55b0bc9 0xa9a46bc0b101b2 0x256e0d888210aaa)) (q (w 0x6c24aec0f50709 0x2264086495f80ae 0x27c06948998706 0x1c6c3c2853692c3) (w 0x258e29485d68a6f 0x250a4b2c43d0ed9 0x24428444ef89de 0x8b4470823d049a))))) (q (q (q (q (w 0x1f4c3fd8737031a 0x184440885430936 0xa1c39586090e4e 0x63c24a850e92cf) (w 0x126c44a85be92d3 0xfa440b82e892d7 0x25b624e876c902f 0x13d24b7c4850e0d)) (q (w 0x1cc42fa497187fe 0xa1c06683030e5e 0x1cbe3da84348beb 0x249a3dac96b0f01) (w 0x182c24085c18b82 0xb4c21c84350e5e 0x249e0b3823a8e5f 0x12aa0ffc1ff0e6d))) (q (q (w 0xd4c153878f0ab2 0x1d8414f44ab828a 0xec171478f8e56 0x25ce15e836a8077) (w 0x8ea4bac09b10c5 0x11142564977845e 0xaf434149798782 0xf0c1b9497b8152)) (q (w 0x24ca4bec2d306ca 0x17224bfc01b0122 0x1254404498189aa 0x58c10681b09307) (w 0xd6e2bf835a930b 0xbc205ac0eb0169 0x13422bfc34b061e 0xa7a4c3c523030a)))) (q (q (q (w 0xe841a44989842e 0x32c14d434987ba 0x127c253498b818e 0x263e109829e931b) (w 0x13424c8c1450541 0x135c285499385aa 0xa0c293499582aa 0x11ec1fc49978512)) (q (w 0x253a21ac439086a 0xe84447494f80c6 0x26660c38536911f 0x1f3a4cdc0d109a1) (w 0x1e824cec29f0352 0x7d41fc47a1831a 0xc278499f83e2 0xb8c1c2400381aa))) (q (q (w 0x11c065810081ab 0xcac190846889e3 0xdcc193887c9343 0xe8c17c49a3878a) (w 0x269e16a89a58536 0x6b40d881eb0325 0x26a623286f88327 0xdac1bb82e50201)) (q (w 0xa6a4d5c36305cb 0x9024d6c2f905aa 0x6c0d849af82d6 0x10742f349b1802e) (w 0x142c0c949b3883e 0xc7c19384648327 0xc9e0b08240863f 0x258646080ad12c1)))))) (q (q (q (q (q (w 0x6c24dac4a105f1 0x230406949b783b6 0x83c104852281a7 0xebc1d185748413) (w 0x34e04880d29373 0x26ee16a804b05d9 0x752357c0cf0d5d 0x1b1c13c41d58d8e)) (q (w 0x202e363880a84f3 0x3a004c6c70011 0x1b1c009400f8d8e 0x48e36381228027) (w 0x1672363c2850a4d 0xa64405428b8516 0x20e42ce49bd897a 0xf221ccc47b0732))) (q (q (w 0x119a179c2f305ea 0x4c2a642f584f6 0xc4423243c98012 0x115e14c8456937f) (w 0x63a14cc29903a9 0x11fc11d49c19062 0x14240ec829e9387 0x2a434349c58476)) (q (w 0xb541bb49c78c66 0xf7c1f649c981a2 0x27360a586489397 0x273e0a5814f0c29) (w 0x16724e8c0c30e9d 0x274e1ca83a7075e 0x40a4eac077010d 0x2dc2ea4045808a)))) (q (q (q (w 0xa440ea49d78162 0x51c4034291852a 0x48e08b8122900f 0xf224ecc16b0475) (w 0x16342d843c9801e 0x5560f881548b1b 0x48a4edc2350d5e 0xafc49e412381b2)) (q (w 0x3ac07885d4927b 0x277e155893c93bb 0x42a091c0110245 0x2ae04b80ab139a) (w 0xa7a4f0c1dd0475 0x1fec4cb84af08c6 0x7524f1c49b094e 0xa7a269c29109a6))) (q (q (w 0x13444dc481d903a 0x27961b5809f015a 0x1646169859106e5 0x279e011817d0375) (w 0x96a4f4c0c311fd 0x248420449eb8522 0xf420449218822 0x1b924f6c4111242)) (q (w 0x27c624689ef874e 0x27c64f883a70d0d 0x10e4395847307f9 0x27ce1db882688e7) (w 0x1ada4fac0530c49 0x10124fbc0d901be 0x22cc45c445388a6 0x27e61e785ee9167))))) (q (q (q (q (w 0x167a3c5c05b0f15 0x1e8414d49fb81b2 0x90a3d0c70905f2 0x152a05cc0b904f2) (w 0x174490424389a2 0xd4c212881684f3 0x18ec31983df05a6 0x10c080463b8c6a)) (q (w 0x1e2e111878a93fb 0x1e8638d87850f41 0x5f24a5c4271295 0x7040ef8921000a) (w 0x21ac081417d837e 0x21ae1ea89f883bf 0xdec2c787510141 0xf7c15e836310aa))) (q (q (w 0xdac11c83ec8143 0x8e63a885b30a8e 0xbe40af828d1169 0x10c191817f037e) (w 0xbb417487f51062 0xb4c11c85670b7e 0x27c41b183df0142 0x27244f2437b857a)) (q (w 0x15041e2875109b2 0xa1c126861d0a76 0x5b43bd49f9845a 0x26e417c84d1051a) (w 0x1f6a3bdc3a3075e 0xf1416783030f66 0x33c068877b0f67 0x27e61b189f893ff)))) (q (q (q (w 0x27fe15e836313fd 0x17ac40ec2891039 0x204412089af02da 0x1a0c2a886090b16) (w 0x27c4d24a0186d6 0xddc1b5831f05aa 0x17fc38d858504f6 0x1cdc0b685f70bfa)) (q (w 0x10941d782bd07de 0xc7c4d343ef86c6 0x16cc38d85db06ee 0xfa404f80ad0b62) (w 0xebc1f7847b0b6a 0xfbe2128363057a 0xddc388831f13a5 0x14b4299871b04f6))) (q (q (w 0xc7c2ce4585847a 0x1c6c13d83770e22 0xd1c1678818863f 0xaf41f4877b0b72) (w 0x17fa40cc42506c6 0xc7e1b185f7063e 0xc7c253847f0b09 0xe8c1d780a906c6)) (q (w 0x110c233431f93e2 0x17ac4c5820b05f2 0x204413d816d02d6 0x32c30185ff04fa) (w 0x32c024810084fb 0xaf44bd8a0109ee 0x5f2221c49b06c6 0xb4c3c0427984f2))))))))) (q (q (q (q (q (q (q (q (w 0x3c607889208b0b 0x13023c0c19b13d9 0x8f24d2c1350406 0x21541f047318e62) (w 0xf0c2a384d90aea 0x14ec2a082b9078a 0xd8c12689f90c3a 0xae6143849b045a)) (q (w 0x18762ac88111389 0x162c4f283a31279 0x34406787b30c3a 0x8b41b182870572) (w 0x13f42c489aa8c3b 0x1c6429685350e36 0x269e0cd8920927b 0x25022e0c5c10c15))) (q (q (w 0x37c4fd49418522 0x14ec47981c29357 0x18c43d824d040a 0x1b9c2ea822d050e) (w 0x37c06c83a70d22 0x27c420b84c301c2 0x1b8a06cc0c304d2 0xe9c1f7c6db07de)) (q (w 0x27c44f780c301b2 0xe8c1bd40d99182 0x2304134837b875e 0x1b9c482849b0dba) (w 0x105c1d382690db6 0x8ec1f284a691e7 0x27163b987270a8e 0x271429d89ff0499)))) (q (q (q (w 0x1b9c116849b050e 0x23041b186910db6 0x131c47983a713cb 0x23ce06c89ef13e2) (w 0x177a4f6c2690e9d 0x27141a382cf0ace 0x206415e847b0ef6 0x33c068822d06c6)) (q (w 0x1a4436d86e307de 0xe9c1f7c8c113e2 0x36447984c313da 0x110c37340d993de) (w 0xc7a3bdc9f10d4a 0x12a426186e3084a 0x30c35289ef0ef6 0x113445b87d88ef7))) (q (q (w 0x5fc13f829103ae 0x2354117825d04b6 0x241424d86dd07be 0x98c33286a50dce) (w 0x11ec15e85b4889b 0x109418f827d0e6e 0x113425484c30dc6 0xebc35283630ef6)) (q (w 0x9f64f889ef0746 0xa1c18fc32513a5 0x1c6c4a187111172 0x33438c852d0e42) (w 0x1b6c319827d0d22 0x8dc1b189c70d4a 0x3661d380d913e2 0xdac1bb883112c1))))) (q (q (q (q (w 0x15943a8871b0f0a 0xd4c16985df0ace 0x9f61ef8363057a 0x3664f7848901b1) (w 0x6fc0fbc1f70349 0x5fc127444d8386 0x1dee4c0842e8bbf 0xb4c383847b0a89)) (q (w 0x271429d447b8e5e 0x126c1b182b9049a 0x187215cc287045a 0x12941f4454593fe) (w 0x16cc1ef82bd0142 0x2861b188550b1e 0x3c21f4c2610e9d 0x20b415040f18336))) (q (q (w 0x4ae095808a8c3b 0x1c4215cc0cd0571 0x14b438d88b9063e 0x1e061318780863f) (w 0x225c37983df0ce1 0x1d442c485b70c02 0xd8c15e836b0b0e 0x1c0c22186ec8ce3)) (q (w 0x231a221c0a90d62 0x109415e85b50906 0x269c01b817c8b6b 0xde20882630336) (w 0xc7a0bec11b0241 0xda18fc0cd06c6 0xdec36e40378912 0xdee460849b074e)))) (q (q (q (w 0xdec358c3a70dcd 0x1bb614b81d286f7 0xdbc3f6803706f6 0x105c4f88263046e) (w 0x1b6a1bdc9ef01b2 0x12241bd86f3874e 0x25ac2c2437b93de 0x16161d386dd0dc6)) (q (w 0x1b9c381827d0ded 0xe9c36e427d8b0a 0x28406183e88b0b 0x18ec13e858513e2) (w 0xdc12289f1057a 0x27bc4f8823706de 0x27bc24486f306f6 0x105c338844284fb))) (q (q (w 0xdbc2da80370fda 0x1224131823706c6 0x2a407b80d913de 0x12241d386db13e2) (w 0xe6206cc27d13de 0x159417982390f0a 0x10c17685910ace 0x231c14680ab0b42)) (q (w 0xf7c061854501a2 0xaf405082d3045a 0x18cc34886dd04d2 0x27c446081a706c6) (w 0xfba050c9ef074e 0xf8c4f889e50cae 0x2864f780a1074e 0xe9c11cc4890db5)))))) (q (q (q (q (q (w 0x1c62050c9ef0142 0xe9c34882b9063e 0x36446089f10142 0x366286854a8143) (w 0x9f60ad815d0375 0x11aa15cc4e3053d 0x136a179c5270416 0x24ca18fc18d05b6)) (q (w 0x227a1bdc281050a 0xa0436343998432 0xfbe148825e87d3 0x4ec46588150e51) (w 0x98c4824443845a 0x11ee21c847a8a8b 0x6c218fc0d1063d 0x120c3bf45858e16))) (q (q (w 0x168619385ec8b23 0x1f4203dc07b03a9 0x59c29f88210b86 0x1e1439a84348b6b) (w 0x18ee40a8240886b 0x16d614385b511c1 0x74a338c13b0c91 0xa4c14c46c78522)) (q (w 0x1bce14881348533 0x1c0e13280e10221 0x40a17ac43905e9 0x8bc3b64047808e) (w 0x15c09d86768e17 0xca421f81fa8e53 0x1ff431641fb868e 0x259200bc0171362)))) (q (q (q (w 0x1d5c15343298876 0x8ea3ecc1470ea3 0x1bf411e481982c2 0x1ada416c22d050e) (w 0x2ec485489780b2 0x22de07089aa913f 0xca2463c4191295 0x44ed43298836)) (q (w 0x1f460b387d08003 0x1e2a3b2c8490ec9 0x2c4091478b829a 0x50402981048247) (w 0x1e1441087d09197 0xa443d384d28fa3 0x1e9e43783fa89a7 0x112a46ac79709e9))) (q (q (w 0x46c09848f392c6 0x4fc0a286269217 0x22cc24184da9267 0x17c08648b3819a) (w 0x84c10585289297 0x1c6c3be87cc92c3 0x258e24586cc8efb 0x59c41a49658e0a)) (q (w 0x216411f483580ae 0x3fa42cc231018e 0x5b42f547158e2a 0x1b224b5c9af0482) (w 0xd4c38649818916 0x57412e470d80ae 0x4d24d5c9eb134f 0xccc04649af80f2))))) (q (q (q (q (w 0x1a32199c079026a 0x84c4cb49b18916 0x10dc4148406938b 0x11f438984ad04fe) (w 0x1cd438d83bf0efa 0x1df615a85f28e27 0x20a615089c5054d 0x5624e2c22f0479)) (q (w 0x1c6c39a83790e8a 0x9040ec82a682b3 0xbbc15d89ac8e8b 0xabc1b942f185e2) (w 0xb5438b49ad855a 0xa2449b49d38092 0x185c1b281e90d46 0x64a1b2c3bf068a))) (q (q (w 0x32c0234193899e 0x185e06589d2808f 0x54a1a0c0cd0681 0x20fa0a9c16702c2) (w 0xabc3e646a3842e 0x1ef43c842ad855a 0xefc14388e31186 0x1e460a088e4855f)) (q (w 0xa9c15082831011 0x230411681529187 0x239602b86a282a7 0x16b4407837107b9) (w 0x85c47286bb0ade 0x2ba35dc353028a 0x13a646084cb09d2 0xdd2472c36712a1)))) (q (q (q (w 0x34e27480d306ce 0x1d4200bc01d002d 0x22200ec353042e 0x3443c4408980ea) (w 0x17a448d82408ea3 0x218629488608f13 0x249a3d2c7a50481 0x8b449346fd8dfa)) (q (w 0x24de40a88ba9237 0x1c6c398495181fe 0x3fc27b84f50ee6 0x4b41ce81348e63) (w 0x1f3203bc0770666 0x204438d8927090a 0x1d2a096c5bb0b62 0x96412d817f0186))) (q (q (w 0x1fd431087fe8667 0x188631d8104873b 0x1d1c177463b8146 0x93c24087a68e8f) (w 0x177c20444db89b6 0x22cc24284da8bbf 0x1e9e46982408e97 0xfb23e6c1870fe9)) (q (w 0x1fd20b4c1690582 0x1c6c3c283790ea6 0x3344a843ed85a6 0xb4c066874a8ea7) (w 0x78c4a1474b830e 0x4ec0b3863a83c7 0x22ce11481c08c77 0x274e14482070549))))))) (q (q (q (q (q (q (w 0x11ea4edc8e509d1 0xfa223dc72f08fa 0x1cbe15382a10426 0x262a4f2c0590215) (w 0x13442249eb809a 0x10ec16c874093db 0x12b40fa844893f3 0x132e265855c895b)) (q (w 0xbe203bc22100ed 0x6c27442218696 0x57449c801493f7 0x44003800d02b6) (w 0x24e6067899a802b 0x266e20d89290de1 0x26a620c841b1351 0x1fd429281f30585))) (q (q (w 0x642161c99b1252 0x266e17782e90032 0x27fe4cd855f0a95 0x177e16683710bbd) (w 0xa6a45ec0cd1179 0xfda500c0a50136 0xb4c3f247e78fce 0x1252501c2b70fcb)) (q (w 0xb6c1bc4a05814a 0x24944b44a078196 0x26441b496985a6 0x266285850f099e) (w 0x14da41bc09109d1 0xefc23d48af915e 0x1c6c3c289689413 0xf74024804f0b46)))) (q (q (q (w 0x1e7a4b4c2d30f76 0xcce19983ed04fe 0x1c6c39a816906c9 0x1542c283dc86cb) (w 0x16160a3821506aa 0x12863b284a10945 0x20244cb822f0f59 0x274c25044a3841a)) (q (w 0xaec16785590e6a 0x1b543dd85ad0b46 0x1852250c3bf07ba 0x8ea36ac13f028e) (w 0x934068893102da 0x150c40887cf0d5e 0x73c0ea46af845a 0x1be41a989a8839f))) (q (q (w 0x2364242877e8df3 0x1b123b2c167057a 0x1dfe37d848b074e 0x4061c280c30201) (w 0x59c3a08787105d 0x1dfc36f47418836 0x6060c089868eff 0x15d44dc83a509d1)) (q (w 0x200a1d2c8c109a2 0x14b440887350c06 0x126c116823d105a 0xc46188842e8f3f) (w 0x1dae0a386e10ed5 0x200e32283ad0d7d 0x1daa381c7030296 0x1c0c032861f06aa))))) (q (q (q (q (w 0x38429c86c3077e 0x17432f85768ed7 0x1af4381882d80c6 0x38429c86bf0ed6) (w 0x1d3c0e986cd04fe 0x227229cc26301c2 0x5ac1944703882e 0x16cc2e183eb1252)) (q (w 0x12741bb858f0b26 0x1094253898d08fa 0x17dc2d8884b05a6 0xdf401e88328b27) (w 0x1014204825d08a2 0x604350824e807b 0x606116809b014a 0x1d8c19f803500f9))) (q (q (w 0x41201ac1070262 0x1ddc4b9407d8052 0x1ffc0f581b0867f 0x211a3b5c16700ae) (w 0xaf442347778b66 0x514106895a905f 0xd8c2c6882e908f 0x34e4ed80d28b1b)) (q (w 0x15e244ec2b506fd 0x236621b844f095e 0x7fe143849b03fd 0x200a4adc5950d91) (w 0x99412e819f113e 0x200e0218906833f 0x241e24685950d09 0x1b244c3c4890d82)))) (q (q (q (w 0x104433c840d1353 0x67e070819e9373 0x165425b89170cf1 0x26e436084991122) (w 0x1b2424686850912 0x245e13286cd0cae 0x245e48b838b0f01 0x19e24edc5950d81)) (q (w 0x1b2448b8987930e 0x261a48bc6cd0cae 0x43a2a2c0e10a8a 0x1afc0cf80e10e72) (w 0x10c3ff473984ca 0x18444e7851d0216 0x59c48f83ad0b0a 0xf4360843702fe))) (q (q (w 0x26e40cf84891156 0x19e407b8631077e 0x1b2435f8739120a 0x123434282650a8a) (w 0x1eea0cfc0e1122e 0x4bc366454586aa 0x1ec44b74585877e 0x1c3c296860b124e)) (q (w 0x1a1437686cd0dc2 0x67c3618919091a 0x161613285848e73 0x1ce62c287391081) (w 0x70c0f3814f011d 0xd0c1aa861f00ca 0x70c0ba86c083cf 0x1eec2d1804307da)))))) (q (q (q (q (q (w 0x67c36182d307ba 0x19e420b81e70b0a 0x187a0f3c2650e72 0x4fc0a3864511ae) (w 0x1616330894087db 0xfb4322894f0aed 0x79a1f6c139027e 0x6642c283ed044a)) (q (w 0x19e413280e104ba 0x68a0f3c6bf0e72 0x18c435e819f04ca 0x18c429c80f703ce) (w 0x26a40d1c0f703ce 0x24720f3c5390cf2 0x1bb436643ed9152 0x67c36186311412))) (q (q (w 0x1afc0d186c901ee 0xb4c3fb419f83ce 0x79e10b878e8347 0x1a1229cc3df0b25) (w 0x5a44ab4585891a 0x14b42d88985124e 0xb0a0b4c3df0a26 0x1e144258855072e)) (q (w 0x13d419085b30e36 0x1c5c081874709ee 0xc8616983df07e2 0x1234342865712b5) (w 0x1b0c1b787810cf2 0x1243c2818e872f 0xb4c1ef87470a72 0xbe4286898b0b0a)))) (q (q (q (w 0xaec1de83b90a96 0x241c40b89690582 0x1b240a2842506a6 0x914362869f0986) (w 0xb4c1ef819f0c5e 0x5144f989688a73 0x98c38186c906a6 0x18bc122869f0cf2)) (q (w 0x67c1b783910d7e 0x18bc1ef86bb0723 0x1b0435f83970a72 0x30c1904585833e) (w 0x67c317869f04be 0xa5c2c281450952 0xe4402b839d02fe 0xf7c29c848d0d0a))) (q (q (w 0x67c31786bf072e 0x4b41b243918d82 0xd2c50483df02d2 0x15c38b80c70f76) (w 0xe740a283bf05a6 0xccc131867900ae 0x18bc362869f028a 0x123434283bf033e)) (q (w 0x4b61c886cd0d82 0x10dc251899710d1 0xe841a288ab0a5e 0xeac36484a1081a) (w 0x59c0a28907108e 0x1a1401b867900ae 0xdbc362869f091a 0x1b0c1df819f0c5e))))) (q (q (q (q (w 0xe44360812d0d9a 0xc5423a40378d7e 0x8b40f1412d85f6 0x1c6c39f885482d3) (w 0x23ac27b84f50ee6 0x12044b941e38146 0x105c13e42fb8eca 0x1134032822a84fb)) (q (w 0x56c00681cd0376 0x19a20adc1d102ba 0x8ae2ca81cd8912 0x52199c8d308b5) (w 0x19ba00ac2050432 0x16d42b9422b8456 0x6c498434b8a9a 0x6a40f5802f0122))) (q (q (w 0xa7c47187c7047a 0x18442ac85431022 0xa1c116890f11b2 0x197400680070022) (w 0x1e52048c66b0936 0x1c008859f04ca 0x24433241a9801a 0x19ac20484050842)) (q (w 0x24633a81d102ba 0x9f4416820512a9 0x195413487830916 0x15ec332890f030e) (w 0x6a404883f112ce 0x197424685e101c6 0xe2c00680070022 0x6a2048c5190cea)))) (q (q (q (w 0x1c008859f01d2 0x105c1a541a9801a 0x444b3857b0826 0x74632e800d000e) (w 0x1044115c22b0a99 0x440e8866b081a 0x19620e8c00d000e 0x19d404881d1091a)) (q (w 0x1f32048c1a90a32 0x24520d4c8e110de 0x199410283bf0dc2 0x6a432a826904fa) (w 0x22dc4d341a9850e 0x1c008859f04ca 0x19d40d481d1801a 0x12342f080910cc6))) (q (q (w 0x6a60088007001a 0x16fc16188390e0d 0x17a41d783a30b1e 0xaf41b180a10a9a) (w 0x19b432e848b0cc2 0x44003800d0bc2 0x12a41ef83f108c2 0x123404886630352)) (q (w 0x101422888328353 0x6a4335840d0812 0x34339809102ba 0x7420d4c673039a) (w 0x12342f0865d12ce 0x44003800d0ce6 0x24520e6c1a90cde 0x12342f088e10e42)))))))) (q (q (q (q (q (q (q (w 0x1c00882170ce6 0x7460d4866f001a 0x594291893909b5 0x144c29681ab1032) (w 0x61c116866d0cba 0x9f61698281050a 0xee402883ab0f41 0x1204332870709c2)) (q (w 0x1c6c3c2823507f6 0x744169827d0e42 0x19b432e8187042e 0x24433181a90cde) (w 0x18a4339848d0bc2 0x74600680070022 0xddc2ed847d1129 0x1994212835308d6))) (q (q (w 0x1c6c3c287f50492 0x1274194424985a6 0x129c4ec884b08ce 0x17dc29685b10bb2) (w 0x197414084250492 0x9261ef822d0cde 0x2764253898d12d9 0x1c9c1a68347111a)) (q (w 0x154415c87210ee6 0x197414f84250a9e 0x15da13ec22d0cda 0x92413e42c38916) (w 0x540ad84150ae6 0x9140e8865504d2 0x12342f080910cc6 0x18a41f881a90cde)))) (q (q (q (w 0x19cc003800d0022 0x54376859e802b 0x3433981cd0af2 0x563148011000e) (w 0x8ac0ae800d1241 0x17840d480150cd6 0x18a43398091091a 0x5600680070022)) (q (w 0xf1a048c3130b31 0xb44174415b8c36 0x2b4001415d8646 0x2692001c22d013e) (w 0xcc417141a987a6 0x7460198350839b 0x1ada115c55b1239 0x360068011000e))) (q (q (w 0x1982008c78d0ed9 0x36006848b074e 0x2282124c0a905f5 0x5b43b985b304ce) (w 0x14b43e8853282db 0x9f626688b884cf 0x23fa006c00d0cc9 0x3d426942e381ea)) (q (w 0x5fc20585aa85f7 0xca61c586b68647 0x1e4c00682b50706 0xc1449d81450b5e) (w 0xdbc00682fd05fe 0xca619485ae8663 0x236a1a5c3d30709 0xe9c2bb4365845a))))) (q (q (q (q (w 0x1aca1cbc3870723 0x1ada1e3c00d056a 0xbfc49d83c7072e 0xe5e006830505fa) (w 0x10d21e3c4110ef9 0xf1c2d588a70fba 0xf1e39a800d04c6 0x6bc081809d03a1)) (q (w 0x29c02b870d101e 0x1edc1e3854d042e 0x168c2d384ff0a3a 0x15dc1a983dd0b5a) (w 0xe0c1db83871276 0xaa412280f5070a 0xbf417f82b5060a 0x15e4198836f001a))) (q (q (w 0x10dc191409d872e 0xad4434879d114e 0xa942a78735001a 0x214c1c240a7850e) (w 0x154c27c80a7076e 0x3415a8217054a 0xe5c2bc82870662 0x1782053c09d0b3e)) (q (w 0xe1c2bb8725091a 0xedc1c2889d0186 0xa1c198800d056a 0x2742cf83970af2) (w 0x16ac208840283a3 0xad425988a7086e 0x1f5c49d42a5801a 0x744152860f0b52)))) (q (q (q (w 0x167c14380a70a9a 0xbf417f8305013a 0xe5c2bc8331001a 0xbf4194809d8d6e) (w 0x29e006830505fe 0x16bc15a80e30705 0xc1417f82fd013a 0x1db204ec0a7001a)) (q (w 0x7f416540a7914a 0x25220e8c4090806 0x5ac4e141fd80ae 0xc1c05042a58ff6) (w 0xbf417f809d0afa 0x1baa04ec00d060a 0x2742a685950912 0xbf417f848d0bc2))) (q (q (w 0x1adc161800d060a 0xaa623e8376813b 0x1c62161c09b099d 0x1a6213ec36304fa) (w 0x36447242ff828e 0x59c42c40d98002 0xecc3b643058136 0x154c3e1895e860f)) (q (w 0x23c19a80868647 0x1f1c40a81028653 0x85c0d54331819a 0x61c16984da8357) (w 0x84610883e8866b 0xdde1de83450bf1 0x1240c688d50205 0x8ec23f8736831b)))))) (q (q (q (q (q (w 0x16ec2db88110bfe 0x24c21c3c42507d6 0xcf41bf43978136 0xbc081433d8806) (w 0x208c3ff43b38092 0x11410d43c780ae 0x135c24a852b0196 0xa9c15081ed0a4e)) (q (w 0xfae08b8120808b 0x492091c14b0245 0x64213ac12104ea 0x99c49344038616) (w 0x1e6c1bc4267845a 0x1026066871b1212 0x1192205c0f51209 0x72c4f3441386a6))) (q (q (w 0x1136107846a886b 0x119e027804909a1 0x1db223ac19b0079 0x157c4cd44a18e12) (w 0x134e2458688899b 0x222256c4ad0961 0x53417d405980b2 0xbee077825c8113)) (q (w 0x17ec21287770bb5 0x136e35085748963 0x66c207863907dd 0x46105801089c3) (w 0x144e2d987271025 0x146621284650bb6 0x14ba100c2010595 0x129c1e289970626)))) (q (q (q (w 0x180c0f4887d095e 0x126c29688110e6a 0xb0e05282c283d3 0xb2e03282691165) (w 0x10441c5848d04f1 0xdcc24089c084f3 0x149e3c2871b06f2 0x1ca204ec09d0af5)) (q (w 0x37c4f24539842e 0x9cc44783dc8a9b 0x9340aa824e8ab7 0xa7c0ed84a682ab) (w 0x15de491836a8ae7 0x1cca099c1190265 0x105c1654579879a 0x15ee46289668597))) (q (q (w 0x218219ec2dd0679 0xc64096457d8836 0xc661678376825b 0x2162003c00709c1) (w 0xcdc44c43778136 0x636064818c89c3 0xbe2001c8c10005 0x2404e45858fc2)) (q (w 0xbe41e184ac8b27 0xc6a256c9b50bae 0x9a038c0710866 0xc5413a812503ca) (w 0x2c07780d4824b 0x37407385d48017 0xdd4192828a81df 0x1c8438d88b91286))))) (q (q (q (q (w 0x7d41fe41e5819a 0x100c176428b83e2 0x52c485431585de 0x160442a4325879e) (w 0x38c088437586c6 0x215439681fc87fb 0x160c3f241fd86c6 0xf144ef440386c6)) (q (w 0x120c40d45818786 0x59c12487650b16 0x132c18a42498152 0x160e2c887788997) (w 0x162e2a185591339 0x12f22c8c44f1155 0x59414d459f879e 0x15360a7854c8b57))) (q (q (w 0x16be1d183af06b5 0x16d607f89eb0209 0xee42ddc3ab05f1 0x1a121a4c349077a) (w 0x60c1fc44d389a6 0xe9c26943f9887a 0x16fe167885089a7 0x236a2f0c3bf0be9)) (q (w 0x20ec12645fb8466 0xdb230dc7210e36 0x134c3434629858e 0x18e61d5852e89a7) (w 0x5142a986558e5e 0x8343a1884c8cb3 0xd1416787ba8cbb 0x198e1ec87468cc3)))) (q (q (q (w 0x262c14d84670c2e 0x19ae03587748cd3 0x2472336c3470b39 0x2dc4a5466f886e) (w 0x19ce0a38892816f 0xea214c4290899 0x1a8441e403b8676 0x19d60a382a08677)) (q (w 0x162e408858b0f8d 0xeea073c0e710f1 0x67c31746858d42 0x8f404d85088d0f) (w 0x1a661d386c88d13 0x129a12ac2550705 0x12dc24c447f88fe 0xce4078820106fa))) (q (q (w 0x9642f98405120a 0x3c60cd82630822 0x29404d89930cd1 0x1a441d389b08403) (w 0x159c31640f181e2 0x13c16080a502da 0x9662ca84d282db 0x18044094339891a)) (q (w 0xdf62c385890b6e 0x9da25bc48d09a5 0x25ca13bc48508fa 0xdf621282bd06fa) (w 0xdf223fc47f0479 0xdf621280a904ee 0x1e222c3c48b0cf1 0x1a622f9c1670ee6))))))) (q (q (q (q (q (q (w 0x16d2316c6e30916 0xd142ba82f90402 0x90c1ee82730742 0x1694023857f108a) (w 0x15c2f984f70ace 0x181a100c16706ee 0x16fc3b5895f0906 0x1f0c4bb89270742)) (q (w 0x154c3b985b30f6e 0x90e02b81670aa2 0x3ec23383190ae9 0xa6c1a442738136) (w 0x16d624586868b4b 0x276a2f9c3a70b0d 0x12242f9848b074e 0x19e2303c62d01e2))) (q (q (w 0x12042c14669874e 0x181c25b44818eca 0x19ec19c86da8b07 0x160c24480f10c5a) (w 0xce624586be81e3 0x6b22c1c2490d7d 0x154428a82a11006 0x97415e817f0bd2)) (q (w 0x3a424c884304fe 0x92431982650716 0x1b6c19c8167081a 0x181e07886910912) (w 0xa344d183af0959 0x182432b89bb0dce 0x15dc2f485670b1e 0x11841f88363057a)))) (q (q (q (w 0xce40b386df0d4a 0x1b6c07886070d9e 0x1c3be428d8912 0x232c311804101ea) (w 0x18cc4e3897b09ee 0x1afc4a282370cca 0x66c206848b05f6 0x122436d878104c6)) (q (w 0x3c4348828d0cf6 0xdc35e4007896e 0x1061d38006806f 0x1262146c48b0d1a) (w 0x1034146826308ea 0x281412042fb81e2 0x13fc40888c3008e 0x59c30883050ab2))) (q (q (w 0x1af433c891f028a 0x1b04362869f0d9a 0x134c24483a70d0e 0x122c17d828d091a) (w 0x1c45584370cae 0x21c2182c0f1081a 0x274c23ac55b0afe 0x15c0a288471186)) (q (w 0x16a42aa8977095b 0x146c41087730ada 0x15c0b381ad0a2a 0x1b0434f86cd0cf2) (w 0xf40bf83a70d0e 0x134c00384890932 0xbec206828d091a 0x1dfc07886570916))))) (q (q (q (q (w 0x1c08e8254807b 0x1ea44c8411d851a 0x9fc1d386870d9a 0x3d41c0825f076e) (w 0xa3401e8497023a 0x22ac21b86570916 0xc14078840d000e 0xaf40b38480807b)) (q (w 0x264425681c8823b 0x155c2d689770ed6 0x13fc3b988210ad6 0x211c27b84fb09fa) (w 0xecc0c941c980ae 0x25da12ac0570ffe 0xb7420342fb8ee6 0x230412a42dd88a2))) (q (q (w 0xc160b384f70a2a 0x15b42d485550959 0x72412a851b1042 0x1dcc2d98977119a) (w 0x188404d80a5060a 0x95602b814502ce 0x954182c48b0d81 0x12241f887e909a6)) (q (w 0x161c00380410efe 0x10414685b50082 0x1224245803684ab 0x98c205828d080f) (w 0x10612a8041051a 0x9564c887610e1d 0x10400383a712c5 0x1e078803d0986)))) (q (q (q (w 0x23ea01ec0a91279 0x1ac44b1404182a2 0xa361f488da81e3 0x8b445e80a309c9) (w 0x15ac06c82f08817 0x13ec15d87210e36 0xe8408181df09ea 0x36606688c10632)) (q (w 0x143c07f872302a9 0x8b4460852f04e6 0x77e02480cd0632 0x112139c6290011) (w 0xa9c0ec85290692 0x16a42a7823b0fc2 0x1c843b9872709fa 0x26c0a2853b0a82))) (q (q (w 0x3cc2534045814a 0x1c6c3f082a90a52 0x13d40ec83bd0e4e 0xcc441f871709ee) (w 0x24c401580330206 0xa141408045049e 0x51406688c109de 0x69c052809b045a)) (q (w 0x22fa015c3f1000e 0x1c066802b126e 0x11614085fa8057 0x12da0ecc2d50e8d) (w 0x1094209402b8056 0x8643ec42a98d82 0x34416a837885e3 0x45424f851e85ab)))))) (q (q (q (q (q (w 0x13b400080ae8663 0xbe4397813f0a22 0xef41dc83ab0a5e 0x6c2a185591182) (w 0x8b4408823d0476 0xa7c0f586ae8693 0x104e245862e83d7 0x227c0ab445184d2)) (q (w 0x18c40ce86bf0eba 0x1144209848b0d7a 0x19d430f41578822 0x5fc30882cb0ab2) (w 0xa1c35f890f0a2e 0x122c0038157098e 0x243a0abc4a90826 0x126413c86bf02fe))) (q (q (w 0x122c00381570912 0x55e20884510826 0x1c6c11e82d501a5 0x17942ec88110692) (w 0x146415482798582 0x22441d68353086e 0x126436086310d7e 0x8b40d383f10912)) (q (w 0x195c4c086c5000e 0x1144245815701e2 0x6c24a42a98822 0x27641f480d10597) (w 0x93c11a823b047a 0x23042a188110f9e 0x124c1544349845a 0x146413c84648553)))) (q (q (q (w 0x10941168353075a 0x10dc36281a707e2 0x122436086bf1156 0x3c432b89810916) (w 0x9e6003841102ae 0xaa413c87710d79 0x104c245815701e2 0x1b7c0504157896e)) (q (w 0x55a050c1570d9e 0x2860508279874e 0x1f4c11f802f0005 0xa1c2a1881111c6) (w 0x1ef44714003845a 0xe0c1db80c30966 0x184211fc28706fe 0x9e431940038006))) (q (q (w 0x44c09c865a84f3 0x6fc102815f004a 0x37404e80630046 0x12d41bf83810342) (w 0x8b407886571122 0xe2c1348499000e 0x10d2012c411033a 0x27621081f90802)) (q (w 0x237c231832b0f5d 0x1f84253829f103a 0x150c393854f0c22 0x1f4c3df853b0e42) (w 0xe8c04e840502fe 0xfc40e8849b075e 0x1224269822d1182 0x1c14384a90822))))) (q (q (q (q (w 0x1eac0778380813b 0x1efc3248139076e 0x5fc1d8849b0f46 0x9a411688ab080a) (w 0x94143838b0822 0xc25940ef800e 0xad406e8381076e 0x10040dd802302be)) (q (w 0x3bc21b846f047e 0xcf40128287013a 0x9a41c58499033a 0x1c24684d304f2) (w 0x2841b781570822 0x195c0784003802a 0x1c14380f08047 0x1b8c12c86da804b))) (q (q (w 0x19ec32b8489091a 0x960018025013b 0x272050c6570dc5 0x7fc11c409d8006) (w 0x1c001867b042e 0x10ba077c09d01e2 0x17340e282070dfa 0xc4c195852f0f5e)) (q (w 0x129c18184af072a 0x162c301861102af 0xfc424684d3045a 0x19ec36f80251182) (w 0x3c424d80070006 0x23a2012c0ef013a 0x1f840ab409d8086 0x126c2c586030c22)))) (q (q (q (w 0x147a077c22d1182 0xcac2be87af0736 0x676244867c82af 0x8f4105802f12fd) (w 0x263c3e7824d0476 0x15642a18811053e 0x134a0d0c22d1182 0x94c28941c58922)) (q (w 0x164407841d1884a 0x1660a7805883f3 0x9424483a70609 0x8b40b387ac83ff) (w 0x1c14381f8840f 0x1f8a0fcc40d004a 0x94e012823f874e 0x134c34c85950cd1))) (q (q (w 0x94001848d0916 0x1f2c253425983fe 0xaa61f4824c84f3 0x7aa15ac46104b1) (w 0x243c07786110ab2 0xfc401188c10a2e 0x94c0ff8025000e 0x96425b81f9056a)) (q (w 0x49c058809483d7 0xe0402c808b05fa 0xf2405b835f00da 0xb741c5857901c6) (w 0x5fc31586190c7e 0x541f8890f01de 0x23e4206846103d6 0x81415081470272)))))))))) (q (q (q (q (w 0x12342698025053e 0x1c001825903f2 0x22e32b8258802b 0x276418481f302ad) (w 0x1dcc1e4870f095e 0x154416e85790e6a 0x5fc33f862b0a9e 0x126c48780ef002a)) (q (w 0x134c116808b01e2 0xc46083f1091a 0x11840f58025000e 0x5612c81f9081a) (w 0x123426980ef0339 0x1184003800307e2 0x8c00a825903f2 0x3c2c9400384b2))) (q (q (w 0xcac0ad40158026 0x83c0b1895e8047 0x943e2844c804b 0x211440a88a0804b) (w 0xf1a045c0a5009e 0x24c204ac0c9030a 0x1eb406280a502ce 0x230414388db0fbe)) (q (w 0xe9c35e40b7845a 0x1d6c47140ef8d9e 0x177c20441278936 0x9f438c852d0e42) (w 0x211c1bd415b845a 0x59c10380950136 0x22c4608057106a 0x9e204ac22d028a)))) (q (q (w 0x14cc40885b70c06 0x22240aa41638476 0x11942f2854309fe 0x143435084c1086e) (w 0x10940b1816b0a46 0x21cc2c886c906a6 0xa04143828501e2 0x22c46083f104fe)) (q (w 0x1b1404a822d028a 0x6160038003096e 0xf744c683a10021 0xd4c21283ab0572) (w 0x9ec2a88727028a 0x26442ab85a90aaa 0x23 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,93702598165064096694992915),(1,16711999512),(3,16711999542),(4,119860593524869),(5,8486502191234995904659),(6,163),(7,119860593524871),(8,279806489139394918141560979481),(9,119860593524883),(10,131956026753228),(11,4169401036213244305413),(14,508960090515382304),(16,7969822190145161576581),(17,274854728797776962301364633666),(18,34156139355740741298364441),(21,9187518973136522108953),(26,4401753353801517744990785513848969),(27,9187505487084369928276),(29,15436669071),(30,3210116305033915211798),(32,65289927066290934611320968),(34,32439284269078),(35,10330568516987066195975),(44,936832844864520327),(56,8892267504963593543837),(59,5152328791111001741323679468494984),(61,837764099563708551),(62,10330320810210863775751),(68,67103315912816914985099409),(69,3726481021159518445573),(72,269902968640612919904559448092),(73,7969822190145161552008),(74,32040260898969966440947737),(76,730469250420861735095045865478),(78,7969714099905611603977),(80,1148554809680199776),(83,487303126926414804873430394193598350737452),(85,455608181404255965173260918805),(90,117110270566547),(91,21103563488945624573959755221052891142),(92,55617266207344130883035289),(105,6936816843473492692218193844944900),(106,8486502191234995634310),(108,1182078347511297825336350614102352443612397572),(115,1040450275608043655),(118,136353871487108),(119,14363033686),(120,17047691390),(121,1837528577726857282),(128,84632998695775542484041736),(142,454910295165706260),(145,122056328028307),(146,4239531216986871672426098831982725),(147,572017629507002390),(149,67405289149334536252956812),(150,628946386297930151885222052014),(151,140200082071705),(153,8191210155471317213326),(169,421967749017621098016838501415330152333316),(170,767611684168060962188527058950),(171,37726371511525987513354182232515752180112603594796),(172,124830114018639879542071318),(173,70126220325270446462640153),(174,13209345994085242626116),(177,486444288650395684),(180,3210012722242485690388),(182,34156139355750087683940357),(183,10773348923201055662084),(190,986376289861664908),(192,540419908405385789073630399235132445892629),(194,5050894465310893489525601560330303),(198,3800277004653611393031),(199,886453927976544622506294968326),(200,11953940565911115702276),(201,49183504813245866964854251157456994308),(207,1121512867729973332),(208,130870389414859915775107125),(209,34155954870293305093259286),(210,1035927981531652230),(212,77077876473534115019489430),(213,1333127614860410916),(215,1333091880732508185),(226,1744948),(228,46691283537456363934797072937441853465),(230,126457864577158),(231,42540184515161372426549391290252247202),(232,15385557452101199470693),(233,136901949841561),(234,102266259734690),(236,26297088199798911525781511),(239,1182078346846541850575458190196417847210745865),(241,3800421121490753363990),(242,4605248179172709738345306038479912446600773657),(243,572019281995743273),(244,93394205533679064938201132),(251,1035927981732978822),(253,572019280922140720),(254,31133049971380634846961686),(256,294039357865264117012145592828264123203609),(257,131957436235919),(260,14610330271413866733609),(264,14905446627756126642193),(272,123314344747334449559617602),(277,4169459609947844509728),(282,1396163716931960851),(284,16710926432),(287,136903559749718),(289,794788034177219605626574151705),(292,454910295165706265),(298,572010485298741273),(307,463926290647785513),(312,15385134030717125541914),(313,8043753310768690528389),(314,6641602573642813833356),(315,59379198369812),(317,3481969),(318,3210116313280386867225),(325,1612345296145604655),(326,122105418738546643319390230),(328,105015642783906),(332,140200551743650),(333,1842008532686258180),(338,14020912666833674739757),(340,122112945239815046994165782),(342,1540300898059345987),(343,4685909891718528278550),(345,125358554259588),(353,14499438108649850052614),(357,14942159957622517809158),(362,1540282755446136839),(367,127008492937351),(368,9445818464106941358256),(369,140202162446502),(370,6937425968303602832920809016836116),(376,508960090515701777),(377,1000366777087442415700165476396),(378,15680304481935450497072),(380,15053020595190753755202),(381,229252134248484),(383,175928370339857),(384,10469769301),(385,210015244501047),(386,136904499298388),(387,262470492037431292398066303005),(392,13429734148748914237484),(394,99143871148965503038455812),(395,1612349146651058246),(396,436896997912608790),(399,3800421137435417001991),(400,20937612818534210665086773302172762120),(401,1445681871416754201),(402,9408825870374407446678),(403,1387137825308483604),(404,7637744768020833730696),(406,101167351906367),(407,128452427041132916653998094),(408,1022623705040700127307058348050),(409,1391667816772050980),(410,3800421122591674408982),(411,118761685901462),(412,16710893652),(413,983009018435182900563436314628),(415,1391667815899611156),(416,115465033918153988346667033),(420,130870131137938629398536230),(421,140202162569366),(424,25994340335139282386731012),(429,2271892347914856037619194541916176),(434,279253417023766550),(442,3800421139085556629524),(443,3209972179399069605907),(446,508962288934756377),(451,508963389520125988),(452,119311306506264),(456,954843394345042017),(459,16948995716527066676862577939511820292),(460,1657386792527863825),(462,31133566489221897969254408),(463,17114554525),(466,262466865185996300688509943812),(473,1261029338288168967),(477,119688342092277903713206338),(485,311992929939422362203222278210),(491,20871856236),(496,218259904036963),(500,1819512527802261548),(501,720662261975376012),(502,34156213151733582917926950),(503,824253300950188182),(508,13208377720165357707305),(510,7969961814928219381896),(511,15237506057473788264470),(513,31133049971388881184170004),(515,136903560454228),(517,3209981195944173215769),(532,1657386790648389673),(533,1711563578248929325),(535,13429734148748914294828),(545,3210116305033915244569),(548,13503521126143398363182),(549,13503584176538181550126),(553,1085495069048692902),(555,1153061708514443439),(557,1603336999258464292),(558,1144045712428294318),(559,1144045712428351662),(563,1787965337627672585),(568,4685981961959567392816),(569,4685981958109665935398),(570,4516380074775999823191361147716212742879969288),(573,572019281996005463),(575,1711537190439657492),(579,1927607717301207090),(586,1823994134176776196),(592,3813571725788089097428966604677465285943738412),(593,1000293939048308487942251511840),(597,4685981958111477760025),(600,508963389520248849),(603,2039860),(613,6652877963395630028434681800736772),(614,119997989111270446650196038),(615,1769950938648330244),(616,1787965337157812228),(617,1474612),(618,1751958533056086060),(619,1769972931565568044),(620,3514711),(621,2150158270771006118240176891420676),(622,279253417023815712),(623,62870636653085369849487502),(624,69521204589642911155667092),(625,1445717610041311280),(627,3481873),(628,25388475337673277540712452),(629,3252501),(632,10330568516986596392967),(633,10293760624173689438274),(636,3449113),(638,3514649),(639,3547417),(640,3219739),(643,3252517),(644,6247229765881803170348101124898822),(646,3252519),(649,229255422976068),(651,1720444883154165815),(654,3547433),(656,14352044320389790793794),(657,1783483730447679532),(658,14499618272979467206722),(659,1022627332297918447693611843624),(660,1842030525603495980),(663,14942340130748496445506),(664,3121461),(667,1860043277261791270),(668,508929299827597332),(670,3449143),(673,3547447),(674,3579091727149680435208),(675,1878068121400131634),(677,119687567288493311217205314),(678,828746454008995975),(684,3547457),(685,7139670653093635900657790280368160),(687,3252549),(688,3318085),(692,1477224662940590105),(693,3481929),(694,3514697),(696,1945622115810689074),(697,1711543788449021997),(698,14610298737421724516418),(701,572019281995685941),(704,314468810017979611403778146310),(705,7821874403595329544217),(706,15054254581488653271106),(707,136900472635432),(708,3514709),(709,1950092727203307561),(710,3984960646214528458837),(714,62129185398825),(716,262472305868963647901279993884),(718,311992929976338370547801489474),(719,140754602909886),(720,762603103169222970812420751366),(722,58488323989294119036182413722093928452),(724,3514721),(725,123615100264526885496700934),(727,277330608876302681906549899280),(729,3416421),(731,3481957),(733,15053020599039849775170),(734,31133566489239492101455880),(735,1477234009930588168),(736,1724939137335443543),(737,3481959),(746,80273342496864),(752,572010484828921881),(755,1860053722890649650),(757,6247244621162274576897000062631940),(758,6247244621162274576897001472032774),(759,136354073264332),(760,210015244632126),(761,136900472741928),(762,572008835561480217),(764,29319919505397767626555414),(770,3137845),(779,423386195876323335),(781,15237402456538739040278),(782,279240770760900616),(784,1955517018993661739016),(792,1121515609998917656),(796,14942340134597592465474),(797,3726481016211514793992),(810,6490650879657526325110072242790432),(811,140204444623079),(812,8518891840022693367504797371392025),(814,549494682896637984),(815,1035946675980648595),(816,3579091736498683510792),(817,29319956322298330081312776),(819,13134545706772720951337),(821,72845455256526777952116878),(822,2555863416549065391900754287624258),(823,1657456062095958064),(824,85768349687833),(825,193520556818449),(827,216190375977713672),(833,1878047778421514260),(834,21103644608692608973194863281422131204),(835,1121512867729408024),(836,6247229765881803170348101124956166),(837,2150190453584585897409895756611588),(839,116560447152182),(844,131955623329889),(848,14647012062339038109700),(849,4169148825836944801800),(851,238047958835236),(852,175929444081696),(854,118208037290131),(859,136349240836228),(861,508960090045620249),(867,1121496924073246873),(874,85771571437601),(880,15237582618667923464254),(886,140204444147865),(889,67102135271651103980306574),(892,202326246514785),(899,1540287703718486098),(901,2150158270771006118239079124811820),(903,210015244501054),(904,1540282755446382614),(905,1022608598670481767612419940439),(906,28412966809682178847457300),(907,28412966809682178847457288),(908,1387155418165714969),(909,3383639),(910,2810185),(911,3800452665382459850760),(912,3383607),(915,3416445),(916,216195324048515092),(917,1720444884228038718),(919,14906410425567597223968),(920,28412966733120985182158868),(922,3383679),(923,208915397484645),(925,3121521),(926,1387137825643929625),(928,3948067158065498464297),(930,11807303344999421444116),(931,2951794321361308139528),(932,1724931989905735712),(933,463918594066292761),(934,101167352037399),(935,140200082071702),(936,11437373169107428777991),(937,3209981195944173182996),(938,2892097),(939,1445708813008764960),(940,2629941),(942,14228357217),(943,1720444884831944759),(944,3137857),(945,7010469897823791005838),(947,101167351193623),(948,3023207),(950,262470492037476332793191841836),(951,136354408882380),(952,140202229817497),(953,3416373),(957,277331515939669825596911108140),(959,107),(962,3383655),(963,2941285),(965,779215654804922503),(968,153933305790481),(971,1860016886029533206),(972,209460522270740),(975,4685981935568670859284),(978,163281033789460),(979,196266382622740),(982,279252317310844960),(983,2271904730338006202848682145497134),(984,3449175),(985,572004987136761911),(986,572019281996062790),(987,3449161),(988,1445725307562344510),(989,3579091732649788833800),(990,3137847),(992,1603343596663906372),(993,3449129),(995,169328482099236),(996,11990861078954968186946),(999,1396149973036736550),(1001,1396185707164639270),(1002,10920927384338228887577),(1005,1540282755446382662),(1007,279252317310812180),(1008,3113067),(1009,136903559659604),(1010,12101528030948404568089),(1011,108208269694890480801431622),(1013,67077457559584),(1014,9445854489604217307288),(1015,67077457444896),(1016,86321730322579),(1017,140203706269883),(1018,1612345298226176038),(1020,140754602934335),(1021,208915397484589),(1022,2695465),(1024,2951794330158475034632),(1026,120411020517526),(1027,1585329197751713809),(1028,1819512527466668073),(1029,9445881505701738938530),(1030,1477242806694625288),(1032,3547445),(1034,2531609),(1035,3984951637365066612804),(1036,1387137825644060713),(1038,1720550988039798831),(1039,67404108418090684514402440),(1040,3481897),(1042,1265559329550417942),(1043,140754602934455),(1044,14906410433264648798240),(1045,140203706269879),(1047,1603340847884836949),(1048,1612345298024325127),(1050,30527332525343723378384916),(1051,25388475337674377253666820),(1052,1612345298024915023),(1054,1261030437799796758),(1055,216190375977730056),(1056,136903425556564),(1058,10330415389651463372805),(1060,210015244607582),(1062,208915397386285),(1063,175930383753248),(1066,1540287703248683030),(1067,1148554259925287102),(1069,118210252169382),(1070,8892262985418631422092),(1071,2271899778577775274351287710793772),(1073,3456759802610970293228846808983953707041439748),(1074,572024229194088480),(1075,279240770760917012),(1077,140204377366732),(1078,1148554810352263390),(1080,122408425186410819356295234),(1081,1004420928631717972),(1082,140202162454711),(1083,1657386792057962544),(1085,571987392802979862),(1086,210015244632158),(1087,7564011834922329342097),(1088,8892267488468502978700),(1089,140754603090095),(1090,6493974569610130817159),(1091,12987985061900917964832),(1093,7424248318089935559899494610419758),(1094,1396172513025081391),(1096,1148554810150944999),(1099,9150274191577006022788),(1101,7969961814377993674887),(1105,972878684850626695),(1110,55616491367525793297211525),(1111,1022595903215381862279684014167),(1112,33249260510085932839911446),(1114,3800484189481279455252),(1117,169328482099220),(1118,84628017354219986402648089),(1120,67),(1121,14906410433264178503712),(1123,34156176199688194714189870),(1124,140202162692249),(1125,153933305774097),(1127,1153061708514320574),(1128,238047824592916),(1133,279253416822439958),(1134,1612420065151172678),(1135,1720444884832075831),(1137,1396185707164639254),(1138,1540282755446136851),(1139,15385134050509878386741),(1142,11437553330685045284889),(1143,2695489),(1144,1657386792661942313),(1145,311994441502579288907440308268),(1146,38387453493361538668937248),(1147,72845344589573134576918664),(1150,100616455241791),(1152,126035018141776923609833493),(1153,126457663250599),(1158,7563885732483294199953),(1159,572010482681421862),(1160,10920936384940078211079),(1161,1116979029519540358),(1165,1387164214258737193),(1166,1657386792662081584),(1170,1540287703248216083),(1171,1387164214124494889),(1172,1612349146651205719),(1173,84122774044768),(1174,1657386790648406055),(1175,314473646385412920766806753312),(1176,252559716987521837668862312452),(1177,85772108308513),(1178,1612345298024448007),(1180,14647106643980540108804),(1183,14906410421715883860000),(1185,11437373172956055117849),(1187,10920927384338698674184),(1190,1477237308465479748),(1192,2029380556482165260308),(1193,140754603065407),(1194,38387195184885916366184496),(1195,2150190453584401461496005454520324),(1196,13134545706773861802025),(1198,122060220711095),(1200,1842034377115516977),(1202,17046683732),(1204,140212620182001502745039445450184330575897),(1205,762603104460553606615871422470),(1208,10367565622014466637846),(1209,1531279404348096532),(1210,28317776302989068642130713966038496449290116964356),(1211,169328750534692),(1212,14093884496543895789647),(1213,1878056575655387161),(1214,1540300898462031959),(1217,262463237744567271133242507268),(1218,1333121018059104264),(1220,175929444253737),(1221,15089828501747556081668),(1222,25502253115),(1224,175928370511897),(1226,262474118076930293647676858374),(1227,1819524075560099884),(1228,15237474527328594223145),(1229,99143871148965503710101574),(1231,1612345298024652847),(1232,1657386791655301168),(1233,14094852773211485651023),(1237,101167352086678),(1238,188022797295683),(1239,8191286718314249896081),(1240,136901412159542),(1241,227056332455986),(1243,10920963408737201324040),(1246,1153061707238965410),(1247,13577312605486631723077),(1250,169328750534676),(1251,810731502253547541),(1252,1540278906819895303),(1253,1603338098971279396),(1254,88520954478620),(1255,88520953921552),(1256,140200082071575),(1257,1441221702901375008),(1258,6494042131851214160008),(1259,707149264137011296),(1262,100615448461408),(1263,32039855016569794759639046),(1264,1387168612171005997),(1265,122115602805093649527742570),(1268,140200014823447),(1270,10330415394599735599109),(1271,2031701),(1272,696372),(1273,140754602614879),(1274,136349105725449),(1275,136349710737540),(1276,13208377720165559361615),(1277,25388807397082652290990086),(1278,1261083213888143380),(1279,446468079699696563647250194224706793029698),(1280,15089733919008555704326),(1281,12101951378110745485337),(1283,12618036868861837647879),(1284,572019281996030039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2637579,get4 s2637579 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2637579 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126c078887310d9 0x1a841d98250833b 0x221c17c85750536 0x1fac1d583e70742) (w 0x23040088699033a 0x1eb40b5808b0d8a 0x8b40a287df0136 0x1edc2a78721000e)) (q (w 0x155c2d4855309f2 0x4625b80031322 0x19e400884110309 0x1c36286c1012a) (w 0x122424584b70006 0x55c46f4011874e 0xc0c1d7881d109a 0x1b8c1be833882af))) (q (q (w 0x55a0c2c003096e 0x20442a886090c06 0x1afc38c897b0a5a 0xa1c0c284610916) (w 0x23041f880f10936 0x1b7c0018007045a 0x2820abc4b70db6 0x12dc36d800306fa)) (q (w 0x4424481570672 0x237c3b089908023 0x2da050c49b050e 0xa1c46d81f30192) (w 0x8b40a280a1121e 0xfc432b80f10143 0xc3678007096e 0x2de00884890da2)))) (q (q (q (w 0x1c25b83f10141 0x1b3c24486d101e2 0x22ea050c0110006 0x1e5a0abc4a70a62) (w 0x40c3a384f50066 0x1962064c0c90092 0xe8423283dd0656 0x150429e827b0b52)) (q (w 0x8b4460824f0a7e 0xd4c3698007096e 0x1b3c05b86d7084a 0x4400184890da2) (w 0xa944c682f2830b 0x14fc3b9872704f6 0x1cba0cec4250a76 0xf742d681eb8ab2))) (q (q (w 0xd4c0fa844b0656 0x5b446086a10ba6 0x7ac2f241f3884a 0x6743e781f308ca) (w 0xfc40c280c5092a 0x10940b686d31182 0x1b4406480a10952 0x2dc36b83530912)) (q (w 0x12dc11680110d9e 0x6820c2c0070006 0x614369800703e2 0x176c393898d0bca) (w 0x1b4405b86d7084a 0x68600884b70912 0x684291833b1329 0x204439382a5131a))))) (q (q (q (q (w 0xfc42f285db09fe 0x10940b686d31182 0xd4c24486d10192 0x4436780b70dae) (w 0x1c00184b7045a 0x60410441a1830a 0x8b44608835004a 0x246c1cb88ba804b)) (q (w 0x60611680c91182 0x263421580251329 0x14cc40885b70c06 0x8b406484250302) (w 0xf7419588f2804b 0x1c9c2d4898d0856 0x9429d85410b66 0x684232846b125a))) (q (q (w 0xd4c36983f1030a 0x1224368842502da 0x12dc05b86d7000e 0x12a400880030d9e) (w 0xc36781450142 0x77c06c40118022 0x961d0822d0116 0x44001802b0cfd)) (q (w 0x12dc00383f1004a 0xc1d583530022 0x24c2012c4b70b2a 0x150c27f824f0766) (w 0x1f840ab86030136 0x23041f8841f038e 0x12dc00380cd045a 0x144a050c0030022)))) (q (q (q (w 0x55429d819d05ce 0x12416184950a16 0x1094460810301fe 0x79205bc22d0116) (w 0xaec23e80c9893a 0x1c9c28982a50e6e 0x230427b84f50ee6 0x26c05b40d9884a)) (q (w 0x165406680d901fe 0x22c01285950142 0xc008822d07e2 0x9621284b7000e) (w 0x12dc4a880a90609 0x1c0018011019a 0xf5a012c0250912 0x21ec476812708c6))) (q (q (w 0x1b02050c49b019a 0x1c066848b007a 0x12240018011096e 0x55c064852c816f) (w 0x32646082771176 0x17541638061004d 0x9d4090878b022e 0xc2403680c9012e)) (q (w 0xe7c4488459002a 0x57c0b5862301e2 0x58c0a080a10c92 0x12dc11682370276) (w 0x9409c8461000e 0x2dc21280030022 0xac00140158dbe 0xdf435f402b8022)))))) (q (q (q (q (q (w 0x2dc00184b7002a 0x56c2c340158056 0x4425b8003000e 0x51433d4015802a) (w 0x5420880250006 0x5625b80b70b2a 0xb92012c9e1094d 0x121c27f858f0b12)) (q (w 0x2a41b185710a8e 0x8b420e848b0d8a 0x4425b8007019a 0xc4c253402b8006) (w 0xf140f787270f5e 0x17d4093853b0786 0x334460887b11da 0x1c25b83f10936))) (q (q (w 0x126c0158003002a 0xae32b801101e2 0xac245803d0d91 0x1c0018011019a) (w 0x1fba001c4b7002a 0xa1c1b240078936 0x8b414387de8023 0xae0c381aa802b)) (q (w 0xf60a680e11159 0x28621284271335 0x73205bc3d5135d 0x1ac26f80870072) (w 0xb4c29340c98076 0x3c61e989bc81b3 0x121411781ed0941 0x1d141d08991054e)))) (q (q (q (w 0x1dcc38d8557047a 0x51427b84f509fa 0x4120abc3ab02ab 0x8f20aac14502aa) (w 0xa9c0f687450e16 0x130c467415b8542 0x60614b859e82db 0x61609d80a30e89)) (q (w 0x3020b8c17109a5 0x5dc26940c1846e 0x5e60bc84d282ef 0x9b20d0c23704dd) (w 0x8dc13541ab846e 0x73611b89c6838f 0x9d205cc0b909a5 0x8dc09241df846e))) (q (q (w 0x7961af808e824b 0x7ae36580030d85 0x126c25780230e1d 0x5ae0b583868047) (w 0x7b63b9872708fd 0x25e41d583a110bd 0x26da0f8c49b094e 0x1ff418a41f382c2)) (q (w 0x158424a82d71222 0x128c19141f580ae 0x29404d81f51186 0x7c20fac0570c42) (w 0x153c2a887350e4e 0x129c189842e83e3 0x7fe438855a83f3 0x18043db85a908e9))))) (q (q (q (q (w 0x14a42e781f90bfa 0x7c44e988c3109e 0x51402b81f502c2 0x8fc36741f18936) (w 0x51c11541f58db2 0xa4412b42078432 0x120c1fc85ea8413 0x90411e816102ca)) (q (w 0x4f609e840a82c3 0xdca107c1830b41 0xb6438d8785062e 0x49211bc3bd0876) (w 0x23d2092c06d00be 0x180c3fd423f86a6 0x7a624d881103d2 0x8fa127c8ef05dd))) (q (q (w 0x2a4465423f828a 0x94e1a3846484a3 0x29a12cc5f30d01 0x20c15340a7933e) (w 0x96433d40818102 0x96606687148107 0x230a135c1230d6d 0x1ada136c9ed092a)) (q (w 0x9be041806100b6 0x5940b0868b1269 0x904241822f0462 0xc7c1f04161847a) (w 0xe8c2ba83e5074a 0xebc47387c7094e 0xd8c24d87730e4e 0x9d604f80ad045a)))) (q (q (q (w 0x5241a7807f05d5 0xdc4282857513be 0x27243af89390786 0x1824150829f11c6) (w 0x154429d85670b1e 0xd8c056809f04ea 0x1ecc1d3849b0762 0x129c2b9831080ff)) (q (w 0x180c2e4897306d6 0x204429085890aa2 0xe8c1d785350ee6 0x1ecc03f88bb0f3e) (w 0x188203fc3630936 0x9b2026c0a5009a 0x156427f851d1222 0xce01982ec8293))) (q (q (w 0x20a0e1c1c30105 0x1a1c365417982f2 0x17602e808284eb 0x197a13bc1871001) (w 0x3761c5800301ba 0x9e60b387a5128d 0x1caa0dfc1bf0105 0x1cd44c687fb014e)) (q (w 0x176c2ec87270f0a 0xf7c23283ab0742 0x10e41a9849b084a 0xa7e00d8836814f) (w 0x18ca152c7350045 0x188a15ac9330ce2 0x18ca15cc613028a 0xae615c8141028e))))))) (q (q (q (q (q (q (w 0x1fc216ec1511159 0x2fc13940eb81d6 0xb9620c877a84e7 0x217a173c00310ad) (w 0xef433042ed8832 0xd6084803485e7 0x2072084c3a70b5d 0xd6417842fd8936)) (q (w 0x54e0b2815285e3 0x1264134c2690105 0x20bc25289008607 0x272c1ba89f107be) (w 0xd8c42a858f0b66 0x105c0414305857a 0x88e11180828623 0x20a112c2250105))) (q (q (w 0x5c4041417382e6 0xc5e20a808282e3 0x20a18fc40f0105 0x8a4041426384c6) (w 0x87e10f80828453 0x20a10ec21d0105 0x19404141b5836a 0x18e031808280cb)) (q (w 0x20a030c0610105 0x5dc041405b80b6 0x986130808282ef 0x20a0dbc1b70105) (w 0x65c0414195832a 0x66e0cd8082832f 0x20a0bac1750105 0x6cc041417b82f6)))) (q (q (q (w 0x6660cc80828367 0x20a0ddc1bb0105 0x70404141b98372 0x20e0de80828383) (w 0x71a0d0c1a70341 0x1e1c22d41a7834e 0xe420dec3df0fea 0x71e35b85d50916)) (q (w 0x63418c829b0b75 0x20a191c0a50136 0x23a19dc19b063e 0xcf6034822300c2) (w 0x7921a7c199038d 0x87c0ea41e58452 0xcc0d64359844a 0xce2b385150096))) (q (q (w 0x12e0a580e30351 0x4c0078009038d 0x62400f84ca8013 0x1f0c49281af0362) (w 0x1f9402b82d30f62 0x10ec129400f8f6e 0x44407281c68027 0x1d340ac401f8126)) (q (w 0x6c0b740938336 0x226c05881c681cb 0x840748111021e 0xfcc1fa87e68043) (w 0x54e14081528163 0xaa0acc2c506d9 0x92c11a888d02a6 0x14b429987211042))))) (q (q (q (q (w 0xb9a015c187045a 0x130c181415384fe 0x5fc2de86be8353 0x175406d825d0916) (w 0x9a4021805d00c6 0x36e00186dd05a6 0x43c088805d13ad 0x275c0318112821f)) (q (w 0x273408780df1256 0x122c35f83b10c92 0x7dc0df41ad84d2 0x24ac0bd81b18386) (w 0x1b6c18b80e101be 0x1b740618107060a 0xe3435f82690006 0x8940e140df835a))) (q (q (w 0x1e1c3e041078622 0x122436d82bd0fea 0x69402e81070dc6 0x9a400186dd02fe) (w 0x72c0d6838d0d7e 0xc4411281ba83ef 0x26841d1859c846b 0x178c1d787db0497)) (q (w 0xbbc2b2856d0e36 0x194311821906ae 0xb4c36f86a50086 0xe3435f80030dba) (w 0xaf42584219835a 0xc5c11186db0c46 0x1b8c10c81bf0372 0x12a43a781f7046a)))) (q (q (q (w 0x1afc13480030dba 0x94e06f81ad071a 0x1b8c2bd80b90601 0x199434881f7046a) (w 0x72c13480030dba 0xe3435f82530dce 0x36c11c40b9835a 0x9fc23986e3020e)) (q (w 0x2e412e817f03a6 0xb4c13482530dce 0x2e606f80030dba 0x12dc3fa83490b8d) (w 0x1b7436f84890db6 0x5fc36386910006 0x1b6a06dc0b90cca 0x2ac18b88bb067e))) (q (q (w 0x8620dfc269037e 0x72e00186dd0af6 0x255401a82990dcd 0xc440dd8205043e) (w 0x175408b81cb0dc6 0x19240df805d00ca 0x1b7433286a50762 0x1afc1b182690006)) (q (w 0x2e406f81ad071a 0x1a4201ac4b701b6 0x2e406d80350412 0xd606f82690cca) (w 0xcca05cc25d0d21 0x8b436d823b07be 0x36e0af817102ea 0x45c08c807b038d)))))) (q (q (q (q (q (w 0x1b9a03dc131026a 0x1ec13f829900fe 0x14b438d87db076e 0xec411d8649139a) (w 0x1b7c33286a5045a 0xc36e82d301ee 0x574186859c80ff 0x1f6c24d849d05d2)) (q (w 0x1c6c3c285e70ada 0x6f42d885b9048e 0xf7c18282bd08b6 0x36c03f81790db6) (w 0x1b7416986df0d4a 0xe3435f83630006 0xd40af80df035a 0x2ac45a86da80ff))) (q (q (w 0x1b1c0b881750157 0x1fc34880b90366 0x1b74332803502be 0x1afc1b182690006) (w 0xd606f81ad071a 0x57c0bb817b0155 0xd8c00186dd04d2 0x37c0d6838d0d7e)) (q (w 0x19b203fc03500c6 0x163440b83af0746 0x1b7c35287b5084a 0x2ae15e83df05a6) (w 0x2e613481070d8d 0x2e437180ab0471 0x1afc00186dd0cca 0xd403181ad071a)))) (q (q (q (w 0x2ac36d40b980fe 0x6c418883170dc6 0x14031807f0172 0x6b41c686bf006a) (w 0xd613480030dba 0x1e142b6815d0749 0x16c42dc85b30066 0xaf4056809f075e)) (q (w 0x122c35f811d12b2 0xd407b86df02ce 0x12dc00186dd07be 0xebc12540338472) (w 0x1a942cb85e50e0e 0xd6a01ac3630dbe 0x984097407f8616 0x25dc2d582f8813f))) (q (q (w 0x972055c8c7084e 0xc4c17240ad8336 0xce01986e48173 0x17c206fc05b1109) (w 0x13c2083c289088e 0x47606582db104a 0x114a097c15f0371 0x71a098c31f032e)) (q (w 0xd3a031c05d00c6 0x1b3a0aec25d02e6 0x258417c40338066 0x12e13f804a82e3) (w 0x5be0b785070b95 0x194130803d003d 0xf60b781f8803f 0x9c20b7c0790011))))) (q (q (q (q (w 0x135c08a849f0466 0x45610d852b0a02 0x53c19280b70011 0xce0198632816f) (w 0xb8a0bac19b0809 0x88c04741778336 0x21fa047c14d00d6 0x8b440c415182a2)) (q (w 0x2de07080b682f3 0x71a0bdc66f097d 0x16c0308121022e 0x65e11488f700da) (w 0x25720d6c4551205 0x2240a681b18192 0x54605d81508367 0x58205ec0bd038d))) (q (q (w 0x2320b0c3530852 0x5be0a688f702de 0x220dcc0650452 0x8a447b816f06ba) (w 0x19ac1e886f282df 0x53407a835d00f2 0x66c42d4079801a 0x1ac14c807a837b)) (q (w 0xff203dc00d00ce 0x37403181bf8296 0x1940df40dd84d2 0x5340b741bf84d2) (w 0x41431280430397 0x111447a41d39196 0x1f20fbc3c1068a 0x8c42a980d709f2)))) (q (q (q (w 0x1f63ef82a110ce 0xd0c1aa81b90c49 0x7dc279807c81af 0x6cc312407d8efe) (w 0x8ac10383b7040a 0x1bd421c8145047e 0x18c40df41b3801a 0x51c0a2861f0c5e)) (q (w 0x5c433b41b986de 0x15d4118822f08ce 0x4464e78110837f 0x7e636588c90c79) (w 0x74e45d881503a5 0x10c4fa814d03c9 0x1bc06a80c30e8e 0x4ba002c3d3000a))) (q (q (w 0x9fc14987ad06b2 0x11bc0e0406f801a 0x1bc25e84c108da 0xd2c06a803f0072) (w 0xb442f7800501da 0x13442ba831d068a 0x1bec24786ef0116 0x63407b81ab0d6a)) (q (w 0xe7c0e9809b07a6 0x51434d822d0dea 0x194436583a10756 0x161d383ad03f2) (w 0xf4c41581ad05c5 0x1438283d312ba 0x5fc26e40058e0a 0x8b43d6815f0376)))))))) (q (q (q (q (q (q (q (w 0x1a6c0d58153028a 0xd640bb831f01ee 0x1422783d30fe6 0x341d3870503f2) (w 0x38c0a584e0800b 0xdbc31e83890176 0x7dc05284da8073 0x51414380150022)) (q (w 0x6d422f82e0807f 0x97c12d8195036e 0x1dbc1e8825504fe 0x3d401c84a9076e) (w 0xf7c1d983fa80df 0xbb43c284f909a2 0x26c2a785530aea 0x7dc3f581d7014a))) (q (q (w 0x9fc148807d1322 0x3401f81450936 0x6dc22e81ce8117 0xd6412f825b032a) (w 0x4dc08c811b001a 0xe14166803b0116 0xfc34d80f500de 0x1bec1b786f50072)) (q (w 0xee25484610d6a 0x201413986ad038d 0x2ec07180e7066e 0xfe1b7863d0712) (w 0x4412a80a50d09 0x560a28287002a 0x10dc1a188fd11e9 0x1dbc21982e108f2)))) (q (q (q (w 0x2642037c0f5076e 0xd5442d827f049e 0xcec02180610c4a 0xb7c16681c702e6) (w 0xfbc112806f070a 0x1a6c0cd80b501ea 0xc7c01f8145002a 0x3435a86fb0076)) (q (w 0xeac00284a9098a 0x1b2c1d686510742 0x1940204005874e 0x7442ed83990c4a) (w 0x2ec24786ef084a 0x1c041b7863d0712 0x119419581708077 0x10944c6887707ba))) (q (q (w 0x1bbc393827b0b52 0x123c2a885550aae 0x1bec25e827f0542 0x51438083530d6a) (w 0x1bba020c3d30076 0x1fac212806f891e 0x5c2045c1bd04fe 0x12ac49782830782)) (q (w 0x1a6c04586f50366 0x104382849b002a 0x1bec1a9803b028a 0x132438086cb0d6a) (w 0xeac1d08651000a 0x21d2002c3a7075a 0x6c4ba403b84c6 0x1f1c45d82810426))))) (q (q (q (q (w 0x20444c882a7111a 0x10611685590a86 0xf2c41c83df1081 0x1b142d685c707ba) (w 0x18ba045c3530d3e 0x156402082a10096 0x1b3401d868f0116 0xe841d5800306de)) (q (w 0x6e434f86c503d6 0x122c3ae83a70d92 0x29c420404b800a 0x1a7c36281eb0096) (w 0x1424583a70d92 0x218c28183308097 0x6c0c587210d42 0x13743ef854f018a))) (q (q (w 0x8b415083650f5a 0x21cc07881d70ff2 0x1b141d0803b0d1e 0x130c3ae81b90d3e) (w 0xe9c1d6848b0d9a 0x18c40d4408b801a 0x7ac366808b0c5e 0x12c188836f0916)) (q (w 0x952025c3a7000a 0xb5c177408b865a 0x154c23384d10f6e 0x1f44c880a50136) (w 0x22c1ec83bb065a 0x54346826301ea 0x1b141d083ab06de 0x37203ec3a70d3e)))) (q (q (q (w 0x6e403e862f0c62 0x12c245875d03d6 0x161d3800506de 0xc4496809b0155) (w 0x6bc082846b1342 0x1f0c27c827b101a 0x154c2aa87730f6e 0x1a8c354801d0aa2)) (q (w 0x51402b821706a6 0x1a6c04a806e8063 0x1bec07b81a110ea 0xecc3ea806e8097) (w 0x20f4082809b06a2 0xdbc3e184f913da 0x7fa03ec0570d6a 0xa9c46189d3041a))) (q (q (w 0x1f42a985a7109e 0x5140258705002a 0xe2025c6b50df6 0x1b2c328804b007e) (w 0x59c3d386668073 0x12e2618826807f 0x12c34780951081 0xc434c86cd10e6)) (q (w 0x122c1d386c50d3e 0x171c418404b8742 0x20f404d83510292 0xf7c0e48621009a) (w 0x12c00a81f102ce 0x1b1434f80570062 0xe41b7848b03d6 0xe9c1d683ab0742)))))) (q (q (q (q (q (w 0x210200ac145000a 0x7ac13a868f04ce 0xeac01c80150916 0x1600283a7075a) (w 0x3a41c582650041 0x860028338802b 0xb2411380c103bd 0x1b4440831b025a)) (q (w 0x534004843106be 0x92411c403980f2 0x4ac12d404b8c66 0x24005835f00da) (w 0x53407a80030072 0x6c4044400b80f2 0xe6006814d079a 0x18415980711355))) (q (q (w 0x240b7800b06be 0x8a40a680790072 0x3d413183110006 0xe615f803c8017) (w 0x25ec34185570e8a 0x13dc27e87730e4e 0xae402982510c42 0x7341b4800b0c46)) (q (w 0x126c25486e30c66 0xa1c152852c8017 0xdbc00586911176 0xe8c0e686a50dbe) (w 0x402005c04b075e 0x32406d80830086 0x13f431980030dba 0x6940e688bb0a6a)))) (q (q (q (w 0xc0a6806b01be 0xf634882250622 0x13f401e82510c45 0xec34888bb0a6a) (w 0x7341e980f108ae 0x1b9c00684c30c66 0x2e371804b0016 0x2c319837d0471)) (q (w 0x8a005c0050042 0x1b7c14387d30f7a 0x1dc437340238d4a 0x5434881870046) (w 0xc36e836f0296 0x38c08740158716 0xe2c00a82690296 0x141d783a30016))) (q (q (w 0xc0419c400b8042 0x1b0a005c00b000a 0x16c0e340158916 0x1400586e48043) (w 0x2e10e89d4800b 0x25e2011c3a70d85 0x151201dc3450e92 0x17ba01ec62513ea)) (q (w 0x340ea404b90ba 0x1e6006880a80b7 0xfba03ec00d0521 0x3414c4083801a) (w 0x22613080ac801b 0x6ec0e1805d0349 0x153416e86b680bb 0xd84092826a8117))))) (q (q (q (q (w 0x88c03d808f0652 0x67c346407b9226 0x1ba412486c2811f 0x15c0b38620812b) (w 0x2b62c186da814f 0x30634682490d25 0x4ec05181bf0e79 0x3143ac8828818b)) (q (w 0x14bc2cc80c58276 0x1c141df86e48193 0x20a206ac0050db2 0x3241a981450eae) (w 0xeac37240c98a5e 0x3241d086e481b7 0x1bec35a80d501b6 0x27bc38087050c7a))) (q (q (w 0x12142b486888193 0xcbc1bc8373005a 0x1b6435a82cf068e 0x1edc3fd8737000a) (w 0x182c30687270f62 0xf140f4887d0c12 0x1ad424d80c9087e 0x1c14380863d0df6)) (q (w 0x312016c0050db2 0x26fc4a640c58a5e 0x17143c2856d0bb2 0x3c2ee40c9869a) (w 0x762007c21711e2 0xbe404d8a0108ce 0xf6c18c854b0ea6 0xee41d580cd06a6)))) (q (q (q (w 0x18940a1803c81ab 0x15d4233883e807b 0x5141d5831902e2 0xe844a8809b019a) (w 0x1c0437d86b5008a 0x18f434d80cd028a 0x1cc2022c0050db2 0x185c18c82f91402)) (q (w 0x66c4f989e901b7 0x1bec35a83a10062 0x1c041d580050db2 0x1324022802d028a) (w 0x3fa016c6f50c7a 0x124500803182ae 0xe8418c874705f2 0x552024c2d3028a))) (q (q (w 0x152c17c84671402 0x234206ec3a1077a 0x25a42d680fb0906 0x31c06e83dd0f76) (w 0x1aec1d580490196 0x1bec35a835305a6 0x9140a280050db2 0x18f4022802d0e02)) (q (w 0x11627182a6805b 0x1c42016c02d0dc9 0x14b416c871b0b3a 0x2112071c71904fa) (w 0x262c500804f02ae 0x185c1d582f901b6 0x51424d83bf0076 0x74c06683228077))))))) (q (q (q (q (q (q (w 0x1c141cf802d045a 0x1b640a283a10076 0x18f435a86fb000a 0x13e37a83ad0ca2) (w 0x20aa018c1450061 0x564073c5ef08aa 0x72c4fa40e9873e 0xedc07440ed8086)) (q (w 0xc8438b80970dde 0x118437d86b50062 0x3b436c82d3028a 0xe9c3658705073e) (w 0xeb432880050726 0xc631e802d0dca 0xedc06e830901cd 0xb436c86fb0d6a))) (q (q (w 0x194431e839f000a 0x9bc0e540e7875a 0x32c06380e7007a 0x13c34d80b50062) (w 0xe8401d8705073e 0xeb432883a70d96 0x1b9401686fb0d6a 0x1b6437a82d30c7a)) (q (w 0x75c2ad4031800a 0x1c4c06185a30106 0xe841d5819b01b6 0x95414482830d36) (w 0x1bec35a85e1077e 0xb418f863d028a 0xfa201ec0050db2 0x1a6c06683650c72)))) (q (q (q (w 0x1436c86fb0d6a 0x75c0ba863d028a 0xef409887f300b6 0x1b6418f83b70772) (w 0x13e016844f000a 0x1a6c06683ab01b5 0xe8436c86fb0d6a 0x5d431e8005028a)) (q (w 0xf4382844f009e 0x1b94018802d063e 0x15c0a28662805b 0x1b2c100806e8063) (w 0xe4c37d8145074e 0x14372802d0db2 0xc1a016c6b50c7a 0xf0c1e282fd030a))) (q (q (w 0x13f42ab84f50e6a 0x13dc3b980a3138a 0x3cc0ed8528807b 0x129c083884f054e) (w 0x13f439387350aae 0x13e24d84f709ea 0x1c9c04d80250229 0x14ec0b481ef0ee6)) (q (w 0x23b4143887b024e 0x9624d822d019a 0x1be24d8091094d 0x155c3a2896b0171) (w 0x13dc27e877303da 0x77401c4083820a 0x7b4341897b0482 0x260a01cc7730e4e))))) (q (q (q (q (w 0xbdc22440918506 0x6441da887d0fca 0x197421687350f6e 0x265c003854f0aa6) (w 0x158c2cd88091186 0xb0c50084950ba2 0x20c05480a50136 0x185c43282890506)) (q (w 0x2041ee40078936 0x14d43b985a90aa2 0x20e05a81c68103 0x11a4050843b0f91) (w 0x1cec21440a188d6 0x2ec1c740b98ff6 0x18c08540e78216 0x8ec068829e80c7))) (q (q (w 0xe9c40882af1176 0x8b428b83ad0c22 0x1b64382802d01ee 0x98404940e9800a) (w 0xf742d1801d0127 0x3b61a983bf027e 0x7c03280e101cd 0x168c4038625139e)) (q (w 0x1bd41df82610126 0x7e32886d91412 0x24e24d87b91311 0x24c14183ab0ed9) (w 0x2e423883a10882 0x7ec10b83530936 0x1bd4076801f042e 0x1bec35a87011412)))) (q (q (q (w 0x1a6c38283bf005a 0x7e00286d901d2 0x1d4049c0b30179 0x53c032808d0216) (w 0xf7410286250686 0x153c2d182a30ce6 0x23638283bf0dc2 0x2ce0708261115d)) (q (w 0x53c03280930215 0x2cc2d186730c4a 0x23413f82570332 0x1b2c07080890dea) (w 0x1c141df813f0752 0x1a6c13080050db2 0x18a044c02d01d2 0x984070814b016a))) (q (q (w 0xe9c36580638176 0x194401680e90d36 0x1d5417f40898112 0x17c44b408d8ce6) (w 0x2e61d386ca8167 0x77c11388f70095 0x12e01680bb02fa 0x1d8a03bc29500ed)) (q (w 0x1f402d80750232 0x12c033806b0d6e 0x1b2c05a80b300ee 0x18944e780e1074e) (w 0x1c141df802d011a 0x1436c80e90d36 0xeb43288089003e 0x9c1638360803f)))))) (q (q (q (q (q (w 0xcf403481730652 0x153c32a40278446 0xb4c09a80c307fe 0x1bec35a86f50406) (w 0x1944380869b0296 0xee41db802d075a 0x10dc00286d9077a 0xedc00f84bf05ce)) (q (w 0xe9c14f40698992 0x1eb41b287df005e 0x3dc034827f09ba 0x1a6c11683ad005a) (w 0x19c005805a805f 0x4cc09a89f7004e 0x2e05d80650296 0x12fc00582e70405))) (q (q (w 0x4a403d400b8992 0x1ac11180df010e 0xf6c0174027801a 0x1f1c165872e805f) (w 0x1c6c47282d51176 0x16b42d185591022 0x1b6437d86b507ba 0x1a6c3808353000a)) (q (w 0x2c05c402f805e 0x194401781470c4a 0x9c016801f075a 0x51c31280650296) (w 0x7c1d68651005e 0x78440f400b805a 0x2ec0a8812103be 0x2e4013c06d0296)))) (q (q (q (w 0x1894032800b10d6 0x7c016802f028e 0xb404f83ad0ca2 0x5c24a400b803e) (w 0x5e445d83e911ca 0x20442c5871b0ea2 0x85c2f285d90a86 0xa7c3e3405b845a)) (q (w 0x1c843b9824d1176 0x165c2a7855105aa 0x254c116858b1312 0xf6c02d891d086e) (w 0x3dc37d86b506d2 0x85c1d6801f005a 0x1c04005869b0992 0x2e401780050db2))) (q (q (w 0x9ec14b817a805f 0x7435483b70aaa 0x2cc013405b842e 0x12f405c802d016a) (w 0x51c3128297016e 0x2c264802f00b6 0x194400f802d0e02 0x844153400b875a)) (q (w 0x215400040278542 0x6c49c80af06ce 0x1c6c3b988bb0f8e 0x9c2a785510e42) (w 0x152c29784eb0a1a 0x72a000c3bd0772 0xb544fd401b80ca 0x22ec3e3802791ca))))) (q (q (q (q (w 0x16b42d188110e36 0x6c312800107ba 0xda41cf80d70756 0xb407b86fb0d6a) (w 0x2c1d68651003e 0xbe05c80050db2 0x22ec3e3829f0519 0x1c843b9875102f2)) (q (w 0x8b449f854f0aa2 0xee41de863880b7 0xbc1b4805b0d6a 0xb407b83ad0d36) (w 0x1a637d80050db2 0x30c03683eb0115 0x52c18e83190bde 0xe8431286390176))) (q (q (w 0xe7c02d8069011a 0x3dc37d86b506d2 0x194401781a7005a 0x1400f86d9075a) (w 0x6a017c0b90d36 0x194400f802d073e 0x51c312800b075a 0x48c045405b805e)) (q (w 0x19c02540698176 0x189409c802d00be 0xeb4328800b028e 0x45c486886a80bf) (w 0x17c4fb86b700d2 0x7c01680bb0a9a 0x189409c83ad0ca2 0x16c0d3802f028e)))) (q (q (q (w 0x1944031802f8172 0x21202dc02d075a 0x155409a84e700e6 0x85404682ff076e) (w 0x12a02ac05506aa 0x189405b80b300da 0xa5c07080b500aa 0x2c017802d0296)) (q (w 0x16c00f83ad0ca2 0x17c041404b8172 0x2dc1af806d00b2 0x1944017801f052e) (w 0x51c312800b075a 0x2ca02ac02d0096 0x1541c7810d01d6 0x1b41af80591226))) (q (q (w 0x189414b80e1016e 0xbc0258139028e 0xb41d686510016 0x44a005c005003e) (w 0x9da00fc8a30126 0xe8c297402d85a6 0x17fc30689e3075e 0x2c372402f8aaa)) (q (w 0x192c50486528017 0xeb4323404b8c9e 0x16606681e280ab 0x1402a83ad0095) (w 0x25c2025c00b0006 0x63a02ac8bd019a 0x32400784830132 0x1cf406380cb069a))))))))) (q (q (q (q (q (q (q (w 0x31401e81e90f6a 0x1b7c352805503c6 0xf141e182d30872 0xc36e847b0762) (w 0x1b9c36786490276 0x1402580330dc6 0x16436e400f8016 0x4f431a403d8006)) (q (w 0x9a41c6801e8097 0x3540d1401f80ca 0x192c066864d0c86 0x12202ac1450006) (w 0x1aec1d5826313a2 0x192c1a9864d0c86 0x191c02a86410006 0x126327800b000a))) (q (q (w 0x44e7801f0c29 0x190c3ae83ab074e 0x442000c6270c9a 0x1eec17880c30086) (w 0x1d74000838d0346 0x192c169835304d2 0x2aa000c6270006 0x33c06883bd050a)) (q (w 0x74015804509ba 0x410b8187066a 0xd4c32686430742 0x611680030c96) (w 0xb4061809d1175 0x7c10b83350056 0x4e436a875d071a 0xc325822d0002)))) (q (q (q (w 0x631383530c9a 0x189c00086ed0c81 0xeb4323864f0092 0x6007800b000a) (w 0x30c29c82630e9d 0xc36e80a303c6 0x192401e86910dc6 0x3c00280330d9e)) (q (w 0x132000c0010016 0xc00a400f82ca 0x762448036802b 0xba00fc48b0015) (w 0x7ec1e188c705ea 0x11ec0f382890506 0x64267402f842e 0x1c1c285894d06ce))) (q (q (w 0x169c38d80d90f6e 0x1eec1ee80290b46 0x17aa00cc35305a6 0x14421e84e9064e) (w 0xb4067802b07da 0x230410b818701a2 0x68a014c35305a6 0x1cec37c40198032)) (q (w 0x33400c402b8fc2 0x281c2d240198346 0x165c2d680a50136 0xb60a280410ea6) (w 0x4e4fc87690025 0xc642fc8a010441 0x8b40668259031a 0x26c1d580dc807b))))) (q (q (q (q (w 0x5141168753031a 0x84c07289768083 0x1cbc0ad828b051e 0x20443c282a1054e) (w 0x266c2b785650ab2 0x14942a4852f05a6 0xeac2a585070abe 0xd4c1df83bd0772)) (q (w 0x1f1c013823c808b 0x15bc2b288110e36 0xa419a4027845a 0x1edc2664029845a) (w 0x1aa41d585530a96 0x165416983db06a6 0x176411b85208093 0xd4c4cd80a10aba))) (q (q (w 0x5c069404d85a6 0x14dc2f181610312 0x15b4408871b0f0a 0xeac026856f0aca) (w 0x85c46080490742 0x408f86370b2a 0x17da00bc00503ea 0x12620d87e107fe)) (q (w 0x92028c72700dd 0x17d400883c30282 0x8c36e4025819a 0x7600e868c80ab) (w 0xac34f80450031 0x15411c83a7028a 0x10401640198006 0x1b1434f86bf003a)))) (q (q (q (w 0xc02a801906fa 0x1400f80ef0016 0x204410781ae8033 0x2a401a811d0a3a) (w 0x1b7c35f802f06c6 0x6435d82170d4a 0xc00280ef00aa 0x1ba200cc01f0016)) (q (w 0xc02a402d8912 0x112017c01f0016 0x25da01ac8c107b6 0x13540af82370a5a) (w 0x84c2ae81c30a42 0x1344cd82050416 0xe8417783ab0086 0x1a341348035004e))) (q (q (w 0x1b04343862f062e 0xe9c1a982d31182 0x408f800b0056 0x640fa8033003e) (w 0xaa2013c02f000a 0x8b449c819d02d6 0xaec34685750a5e 0x205c1d080370582)) (q (w 0xb4c1a983a70026 0xf8c00f800b000a 0x9c01583df084a 0x7d401988c1005e) (w 0x8a009c0050032 0x8e0058003003e 0x47c00b8029011d 0x2c015801f0002)))))) (q (q (q (q (q (w 0xe9c00281f50046 0x1400c80330026 0x7c34c86e28003 0x26cc07140018002) (w 0x1c6406688c10a5a 0xe8c1d78363045a 0x5e047862e8027 0x6600580030059)) (q (w 0x184033817d0395 0x2c00287e28047 0x9c1b480ee804f 0x98c3f64027800a) (w 0xc641d085ba8053 0x5744d5402b819a 0x82016c2290386 0x1afa010c02d00c2))) (q (q (w 0x13643088341003e 0x9c47685410a86 0xd61db84bc805b 0x1040a283a10079) (w 0x1bdc37f86e705a6 0x27f40e5403d9182 0xad415c84fd073e 0x3dc45d87530a6a)) (q (w 0xd406d4041819a 0xe7c0b680090612 0x400186f10c96 0xaa01ac0270016) (w 0xb4c0c68a010092 0xe841b2827f006a 0x33411688c1028a 0x86a015c0a3004e)))) (q (q (q (w 0x1e4428487f50316 0x13d429685c3053a 0x250c30d853f0a9e 0x63416980cd07d2) (w 0x72c3114035845a 0xedc38b804300a6 0x75c1cf800d097a 0xb0c24a852b006a)) (q (w 0x3341168461031a 0x192436f809b014a 0x11da006c2d30146 0x65c004845506ba) (w 0x4e415c839f0452 0xac36e8649001a 0xf402080970146 0x2304000831101ee))) (q (q (w 0xb40058003004e 0x344d8800a801b 0x360058005080e 0x1b7c22180250025) (w 0x4230869100aa 0xc01383a706d2 0xa2006c00d0016 0x418880f7000a)) (q (w 0x3fa006c00b001a 0x154427b82a10ece 0x12c01240138072 0x118437886dd0d2a) (w 0x9c000800301ee 0x33400840298016 0xae1d0803a8023 0x230400886970d22))))) (q (q (q (q (w 0x1a42008c029004e 0x51409d86df004a 0x9c00084610022 0x4401e869c8023) (w 0x2c00684c30006 0x4a008c0270002 0x1400f801d0152 0x98c122800108c2)) (q (w 0x4e24d800b0022 0x844ee80bf0045 0x4241754021816a 0x21544d182bd01fa) (w 0x159c2c786090db6 0xd8c05480390912 0x9c23082d3003a 0x1b740a0849b048a))) (q (q (w 0x8436f86a50006 0x4e407b82b50572 0x14188801104c6 0x40058013028a) (w 0x1b9c1d389648023 0x2c00684c30022 0x122c04a400d8002 0x3400580030912)) (q (w 0x122424580c08023 0x9c00580110e96 0x1c743f24011801a 0x2122009c2ab055a) (w 0xac20d841d0b82 0x14ba009c3bf0026 0x155c3f288c30616 0x40c27d84fd0ad6)))) (q (q (q (w 0xf0c16980570e8e 0x24430e401d878a 0x15c0518729001e 0x8402885508043) (w 0x13c06380cb04da 0x4c1e183c5003a 0x1c0638020803b 0x15c00e86170e2e)) (q (w 0x15a2003c01305a6 0x17f43db87e500fe 0xb4c1e183c500de 0x7cc14182e4803b) (w 0x129c18782fd0e1e 0x156428e87270c1e 0xde42cb858f09b2 0x8624d82d30e3e))) (q (q (w 0x1c1c03784850f31 0xbf42f6402392fa 0x20440f6860f03e6 0x163c26c85590a3a) (w 0x181443e40258b2e 0x8c2428445047a 0x32c07c80250e0e 0x8e09d801300ae)) (q (w 0x2c001801300a9 0x4e00f800d004e 0x50400e80230041 0xdc1f180070276) (w 0x1436186c50d3e 0x4230800b0006 0x9c009801f0022 0x1c1a003c00d00ae))))))) (q (q (q (q (q (w 0xaac1b18581004a 0x100c08e80c70dbe 0xd8c054802f03fa 0x340138057000e) (w 0xbec40440078026 0x64c15384950a2a 0x7240078243008e 0x1bc400c816706ee)) (q (w 0x9c00580030d56 0x3402b8011048a 0xc438b4013828a 0x161200cc14500ae) (w 0xc542b383ab0e4e 0x3c179898b0ac6 0x51402b83a10032 0x9c00982d3001a))) (q (q (w 0x26144ab89268033 0x222a00ec51d1022 0x742b785c70b7e 0x624052829b0bae) (w 0x1d0405383770306 0x640b383df073a 0x15c003800108c2 0x4c169800d028a)) (q (w 0xedc0584019804e 0x1e144d683f707f6 0x1f9414b85650e36 0x6415582b10d72) (w 0x34013801305a6 0x2a009c0070022 0x4c11c4015802a 0x237425d40198016)))) (q (q (q (w 0xf7c007801d0b8e 0x15c1ce82d30e82 0x1c42b78a02801f 0x25c05281df003a) (w 0xb4c3a08057073a 0x255c2118162803b 0xadc160820d0636 0x1b400e803f04f2)) (q (w 0x504311864906be 0x5b4004800f0272 0xe740b382970302 0x4437384c30e82) (w 0x5416980190c76 0x3400380570026 0x1e0058001004e 0x1e003801f0d3d))) (q (q (w 0x3400584890159 0x1e00383a706d2 0x8b411e89fb0f8d 0x33c068852d0013) (w 0xeb414382af0dc2 0x1400381f5077e 0x5400f86cd002e 0x27fa006c00b000e)) (q (w 0xe340d4400f87b2 0xc4400186350d86 0x150c4a9824c8023 0xde44588597086e) (w 0xb4c00580010986 0xf7c116800503ea 0x57c35385c68027 0x89421b805d1252))))) (q (q (q (w 0x7d400180790972 0x130c4418311000a 0xe000800b04d2 0x51c1aa80810f75) (w 0x33c068861f0012 0xeb432280130036 0xb4c00183b7079e 0x1b0400b868703ea)) (q (w 0x1431780110912 0x4003800d003e 0xeac00740018016 0xeb400485330ad6) (w 0x99c36282d31182 0x419a80d1019e 0x7c00b8015045a 0x1400381f50016))) (q (q (w 0x14b41d680088007 0x33c06880031332 0x7c00b822d066a 0x7d40058001002a) (w 0x1c0198005000e 0x1c01983a7000a 0xe0e28001800a 0x1b2a000c001096d)) (w 0x437283a70006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h32 h36 h44 h46 h52 h58 h59 h62 h64 h79 h100 h112 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2637579 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1170 85),Z2639,Z3878⟩,⟨Z371,(R u32 Z1554 32),(R u57 Z2926 57),(R Z4031 u60 60)⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1895 101),Z3443,(R Z4162 u60 60)⟩,⟨Z941,(R (R Z2219 u105 105) u123 123),Z3707,Z941⟩⟩,⟨⟨(R u65 Z63 65),Z1218,(R u101 (R u85 Z2742 85) 101),Z3908⟩,⟨Z470,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R u57 Z3117 57),Z4082⟩,⟨(R Z719 u110 110),(R u37 Z1960 37),Z3519,(R Z719 u110 110)⟩,⟨Z983,(R u62 (R u46 Z2332 46) 62),Z3757,Z983⟩⟩,⟨⟨Z139,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2815,Z3945⟩,⟨Z509,(R u36 Z1728 36),(R (R Z3263 u123 123) u125 125),Z4116⟩,⟨(R u32 Z794 32),(R u101 Z2000 101),Z3578,(R u32 Z794 32)⟩,⟨Z1040,Z2390,Z3787,Z1040⟩⟩,⟨⟨Z179,Z1428,Z2859,Z3996⟩,⟨(R u79 Z544 79),(R Z1813 u100 100),Z3337,(R Z4136 u112 112)⟩,⟨Z894,(R (R Z2058 u100 100) u112 112),Z3639,Z894⟩,⟨(R u85 Z1104 85),Z2511,Z3830,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1189,(R (R Z2644 u113 113) u123 123),Z3882⟩,⟨Z401,(R u32 Z1562 32),(R u122 (R u121 Z2974 121) 122),(R Z4047 u60 60)⟩,⟨Z609,Z1905,Z3495,Z609⟩,⟨Z946,Z2253,Z3713,Z946⟩⟩,⟨⟨(R u1 Z90 1),Z1227,(R u62 Z2768 62),Z3921⟩,⟨Z475,Z1659,Z3211,Z4088⟩,⟨(R u79 Z767 79),(R u37 Z1971 37),Z3525,(R u79 Z767 79)⟩,⟨Z990,(R u46 Z2342 46),Z3762,Z990⟩⟩,⟨⟨(R u36 Z150 36),Z1358,Z2829,(R Z3952 u112 112)⟩,⟨Z520,Z1757,(R (R (R Z3316 u96 96) u112 112) u126 126),Z4120⟩,⟨(R Z799 u15 15),Z2019,Z3608,(R Z799 u15 15)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2406 u15 15),Z3810,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z285,Z1440,(R (R Z2884 u52 52) u64 64),Z4002⟩,⟨Z548,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3412,Z4141⟩,⟨Z899,Z2117,Z3654,Z899⟩,⟨(R u85 Z1110 85),(R (R Z2562 u52 52) u58 58),Z3835,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1196 32),Z2682,Z3886⟩,⟨(R u1 Z408 1),(R u79 Z1591 79),(R u122 (R u121 Z2982 121) 122),(R Z4056 u112 112)⟩,⟨Z616,(R u37 Z1911 37),Z3506,Z616⟩,⟨Z959,(R (R Z2271 u100 100) u112 112),Z3719,Z959⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1245 57),Z2791,Z3930⟩,⟨Z486,(R u37 (R u1 Z1678 1) 37),(R (R Z3234 u59 59) u64 64),Z4095⟩,⟨(R u79 Z773 79),(R u101 Z1985 101),Z3566,(R u79 Z773 79)⟩,⟨(R (R Z1015 u28 28) u52 52),(R u62 (R u46 Z2348 46) 62),Z3775,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u36 Z157 36),(R (R Z1366 u28 28) u59 59),Z2838,(R Z3958 u60 60)⟩,⟨Z532,(R u36 Z1771 36),Z3321,Z4125⟩,⟨Z814,Z2025,Z3615,Z814⟩,⟨(R u85 Z1065 85),(R u79 Z2426 79),Z3820,(R u85 Z1065 85)⟩⟩,⟨⟨Z293,(R Z1470 u30 30),Z2906,(R Z4011 u60 60)⟩,⟨(R u79 Z555 79),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3427,Z4148⟩,⟨Z920,Z2188,Z3661,Z920⟩,⟨(R u21 Z1140 21),Z2594,Z3861,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1202 32),(R u37 (R u21 Z2710 21) 37),Z3900⟩,⟨Z460,(R u79 Z1599 79),(R Z3103 u123 123),Z4061⟩,⟨(R u79 Z647 79),(R u101 Z1937 101),Z3512,(R u79 Z647 79)⟩,⟨Z970,(R u37 Z2290 37),Z3742,Z970⟩⟩,⟨⟨(R u65 Z118 65),Z1296,Z2811,Z3935⟩,⟨Z497,(R u36 Z1723 36),(R (R Z3258 u123 123) u125 125),Z4101⟩,⟨Z777,(R u101 Z1996 101),Z3572,Z777⟩,⟨Z1036,Z2383,Z3782,Z1036⟩⟩,⟨⟨Z172,(R (R Z1389 u89 89) u123 123),Z2849,Z3984⟩,⟨(R u79 Z539 79),Z1782,Z3327,(R Z4130 u60 60)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2031,Z3619,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1077 21),(R u46 Z2437 46),Z3826,(R u21 Z1077 21)⟩⟩,⟨⟨(R u79 Z335 79),Z1532,Z2911,Z4023⟩,⟨Z566,(R u37 (R Z1888 u5 5) 37),Z3434,Z4154⟩,⟨Z924,(R (R Z2195 u44 44) u59 59),Z3670,Z924⟩,⟨(R u85 Z1159 85),(R (R Z2616 u52 52) u59 59),Z3874,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1171 85),(R (R Z2641 u113 113) u123 123),Z3879⟩,⟨Z372,(R u32 Z1557 32),(R u57 Z2927 57),Z4037⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1896 101),Z3445,Z4164⟩,⟨Z943,(R (R Z2220 u105 105) u123 123),Z3708,Z943⟩⟩,⟨⟨(R u65 Z64 65),Z1220,Z2753,(R Z3909 u112 112)⟩,⟨Z471,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R u57 Z3118 57),Z4084⟩,⟨(R Z720 u110 110),(R u37 Z1961 37),Z3521,(R Z720 u110 110)⟩,⟨Z985,(R u62 (R u46 Z2335 46) 62),Z3758,Z985⟩⟩,⟨⟨Z141,(R Z1335 u89 89),Z2816,Z3947⟩,⟨Z512,Z1737,Z3295,Z4117⟩,⟨Z795,Z2011,Z3579,Z795⟩,⟨Z1041,Z2394,Z3789,Z1041⟩⟩,⟨⟨Z181,Z1429,Z2863,Z3998⟩,⟨(R u79 Z545 79),(R Z1814 u100 100),Z3339,(R Z4137 u112 112)⟩,⟨Z896,(R u57 Z2067 57),Z3641,Z896⟩,⟨(R u85 Z1106 85),Z2541,Z3831,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1191 32),(R (R Z2646 u113 113) u123 123),Z3883⟩,⟨Z403,Z1566,(R u122 (R u121 Z2975 121) 122),Z4052⟩,⟨Z612,(R u37 Z1906 37),Z3500,Z612⟩,⟨Z954,Z2259,Z3715,Z954⟩⟩,⟨⟨(R u1 Z91 1),(R Z1232 u96 96),(R u62 Z2771 62),Z3922⟩,⟨Z478,(R u37 (R u1 Z1666 1) 37),Z3231,Z4089⟩,⟨(R u79 Z770 79),(R u37 Z1972 37),Z3546,(R u79 Z770 79)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u62 (R u46 Z2343 46) 62),Z3763,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1363 u28 28) u59 59),Z2830,Z3954⟩,⟨Z521,(R Z1762 u100 100),Z3317,(R Z4121 u60 60)⟩,⟨(R u79 Z804 79),(R u36 Z2022 36),Z3610,(R u79 Z804 79)⟩,⟨(R u85 Z1060 85),(R Z2408 u15 15),Z3813,(R u85 Z1060 85)⟩⟩,⟨⟨Z287,(R Z1442 u96 96),(R (R Z2885 u52 52) u64 64),Z4004⟩,⟨(R u79 Z550 79),(R (R u36 Z1840 36) u44 44),Z3415,Z4143⟩,⟨Z901,(R (R Z2141 u44 44) u58 58),Z3656,Z901⟩,⟨(R u21 Z1130 21),(R (R Z2563 u52 52) u58 58),Z3840,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1197 32),Z2684,Z3895⟩,⟨(R u65 Z434 65),(R u79 Z1595 79),(R u122 Z3090 122),Z4057⟩,⟨Z617,(R u46 (R u37 Z1913 37) 46),Z3508,Z617⟩,⟨Z962,(R (R Z2274 u100 100) u112 112),Z3721,Z962⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1248 57),Z2795,(R Z3931 u112 112)⟩,⟨Z489,(R u101 (R u65 Z1692 65) 101),(R (R Z3236 u59 59) u64 64),Z4096⟩,⟨(R u79 Z774 79),(R u101 Z1986 101),Z3568,(R u79 Z774 79)⟩,⟨Z1018,(R u62 (R u46 Z2349 46) 62),Z3776,Z1018⟩⟩,⟨⟨(R u36 Z159 36),Z1372,Z2839,Z3960⟩,⟨(R Z533 u15 15),(R u36 Z1773 36),Z3322,Z4127⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z2028 36),Z3616,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1068 85),(R u79 Z2427 79),Z3821,(R u85 Z1068 85)⟩⟩,⟨⟨Z300,(R u85 Z1475 85),Z2907,(R Z4012 u60 60)⟩,⟨(R u79 Z556 79),(R u37 Z1873 37),Z3430,Z4150⟩,⟨Z921,(R (R Z2191 u44 44) u59 59),Z3663,Z921⟩,⟨(R u21 Z1142 21),Z2607,Z3866,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1205,(R u37 (R u21 Z2716 21) 37),Z3902⟩,⟨Z462,(R Z1601 u96 96),(R u62 (R u57 Z3106 57) 62),(R Z4062 u60 60)⟩,⟨(R u79 Z648 79),(R Z1957 u110 110),Z3514,(R u79 Z648 79)⟩,⟨Z971,(R u37 Z2291 37),Z3749,Z971⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2812,Z3936⟩,⟨Z498,(R u36 Z1724 36),(R (R Z3259 u123 123) u125 125),Z4102⟩,⟨(R u32 Z789 32),(R u101 Z1997 101),Z3574,(R u32 Z789 32)⟩,⟨Z1037,Z2385,Z3783,Z1037⟩⟩,⟨⟨Z173,(R (R Z1390 u89 89) u123 123),Z2855,Z3986⟩,⟨Z541,Z1785,Z3328,(R Z4133 u112 112)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2035,Z3620,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1080 21),(R u46 Z2439 46),Z3827,(R u21 Z1080 21)⟩⟩,⟨⟨(R u79 Z343 79),Z1543,(R u57 Z2923 57),(R Z4025 u112 112)⟩,⟨Z567,(R u101 Z1889 101),Z3436,(R Z4156 u60 60)⟩,⟨Z925,Z2201,Z3680,Z925⟩,⟨(R u85 Z1166 85),(R (R Z2618 u52 52) u59 59),Z3875,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1182,(R (R Z2642 u113 113) u123 123),Z3880⟩,⟨Z378,(R u32 Z1558 32),(R u57 Z2928 57),Z4039⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1898 101),Z3471,(R Z4166 u60 60)⟩,⟨Z944,(R (R Z2222 u105 105) u123 123),Z3710,Z944⟩⟩,⟨⟨(R u65 Z69 65),Z1221,(R u62 Z2764 62),(R Z3915 u60 60)⟩,⟨Z473,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u62 (R u46 Z3166 46) 62),(R Z4085 u112 112)⟩,⟨(R Z723 u110 110),(R u37 Z1969 37),Z3522,(R Z723 u110 110)⟩,⟨Z988,(R u62 (R u46 Z2339 46) 62),Z3759,Z988⟩⟩,⟨⟨Z146,Z1341,Z2823,Z3950⟩,⟨Z515,Z1755,(R (R (R Z3313 u96 96) u112 112) u126 126),Z4118⟩,⟨(R u32 Z796 32),(R u36 Z2016 36),Z3589,(R u32 Z796 32)⟩,⟨(R u21 Z1044 21),Z2399,Z3791,(R u21 Z1044 21)⟩⟩,⟨⟨Z184,Z1430,(R (R Z2880 u52 52) u64 64),(R Z4000 u112 112)⟩,⟨Z546,(R u36 Z1822 36),Z3341,(R (R Z4138 u60 60) u112 112)⟩,⟨Z897,(R u57 Z2076 57),Z3652,Z897⟩,⟨(R u85 Z1107 85),Z2548,Z3832,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1193 32),Z2678,Z3884⟩,⟨Z404,Z1571,(R u122 (R u121 Z2976 121) 122),Z4054⟩,⟨Z613,(R u46 (R u37 Z1907 37) 46),Z3501,Z613⟩,⟨Z956,Z2265,Z3716,Z956⟩⟩,⟨⟨(R u1 Z99 1),(R u57 Z1239 57),(R u62 Z2773 62),Z3927⟩,⟨Z479,(R u37 (R u1 Z1672 1) 37),(R (R Z3232 u59 59) u64 64),Z4090⟩,⟨(R u79 Z771 79),(R u37 Z1974 37),Z3563,(R u79 Z771 79)⟩,⟨(R (R Z1013 u28 28) u52 52),(R u62 (R u46 Z2345 46) 62),Z3764,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨Z155,(R (R Z1364 u28 28) u59 59),Z2832,Z3955⟩,⟨Z522,Z1765,Z3318,Z4123⟩,⟨(R u79 Z805 79),(R u36 Z2023 36),Z3613,(R u79 Z805 79)⟩,⟨(R u85 Z1061 85),(R u79 Z2421 79),Z3816,(R u85 Z1061 85)⟩⟩,⟨⟨Z288,(R Z1443 u96 96),Z2890,Z4007⟩,⟨(R u79 Z551 79),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3420,Z4144⟩,⟨Z903,(R (R Z2165 u105 105) u110 110),Z3658,Z903⟩,⟨(R u21 Z1131 21),(R (R Z2565 u52 52) u58 58),Z3841,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1199 32),Z2688,Z3896⟩,⟨(R (R Z455 u89 89) u105 105),(R u79 Z1596 79),(R u122 Z3091 122),Z4058⟩,⟨(R (R Z640 u5 5) u15 15),(R u101 Z1932 101),Z3509,(R (R Z640 u5 5) u15 15)⟩,⟨Z967,(R u46 (R u37 Z2278 37) 46),Z3722,Z967⟩⟩,⟨⟨(R u65 Z115 65),(R u57 Z1251 57),(R Z2804 u126 126),Z3933⟩,⟨Z492,(R u101 (R u65 Z1698 65) 101),Z3245,(R Z4097 u60 60)⟩,⟨(R u79 Z775 79),(R u101 Z1988 101),Z3569,(R u79 Z775 79)⟩,⟨Z1020,(R u46 Z2351 46),Z3778,Z1020⟩⟩,⟨⟨(R u36 Z160 36),Z1375,Z2840,Z3982⟩,⟨(R Z534 u15 15),(R u36 Z1774 36),Z3323,Z4128⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z2029 36),Z3617,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u79 Z2428 79),Z3823,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u79 Z331 79),(R u85 Z1481 85),Z2908,Z4016⟩,⟨(R u79 Z557 79),(R u37 Z1875 37),Z3432,(R Z4151 u60 60)⟩,⟨Z922,(R (R Z2193 u44 44) u59 59),Z3665,Z922⟩,⟨(R u21 Z1144 21),Z2613,Z3868,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1214,(R u37 (R u21 Z2719 21) 37),Z3905⟩,⟨Z463,(R u32 (R (R Z1627 u28 28) u30 30) 32),(R u62 (R u57 Z3111 57) 62),Z4064⟩,⟨(R Z669 u69 69),Z1958,Z3515,(R Z669 u69 69)⟩,⟨Z972,(R u101 Z2317 101),Z3752,Z972⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2813,(R Z3937 u60 60)⟩,⟨Z500,(R u36 Z1726 36),(R (R Z3260 u123 123) u125 125),Z4114⟩,⟨Z790,(R u101 Z1998 101),Z3575,Z790⟩,⟨Z1038,Z2387,Z3784,Z1038⟩⟩,⟨⟨Z175,(R (R Z1391 u89 89) u123 123),Z2856,Z3991⟩,⟨Z542,Z1808,Z3331,(R Z4134 u112 112)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2047,Z3632,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1083 21),(R (R Z2460 u44 44) u64 64),Z3828,(R u21 Z1083 21)⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z1548 u96 96) u126 126),(R u57 Z2924 57),Z4026⟩,⟨Z570,(R u101 Z1890 101),Z3437,(R Z4157 u60 60)⟩,⟨Z934,Z2205,Z3684,Z934⟩,⟨(R u85 Z1168 85),(R (R Z2619 u52 52) u59 59),Z3876,(R u85 Z1168 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u32 Z1187 32),(R Z2643 u113 113),Z3881⟩,⟨Z400,(R u32 Z1560 32),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4041 u112 112)⟩,⟨Z600,(R u101 (R Z1904 u69 69) 101),Z3491,Z600⟩,⟨Z945,Z2252,Z3712,Z945⟩⟩,⟨⟨Z87,Z1224,(R u62 Z2767 62),Z3918⟩,⟨Z474,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64),(R Z4086 u112 112)⟩,⟨(R u79 Z765 79),(R u37 Z1970 37),Z3524,(R u79 Z765 79)⟩,⟨Z989,(R u62 (R u46 Z2341 46) 62),Z3760,Z989⟩⟩,⟨⟨Z149,Z1355,Z2824,Z3951⟩,⟨Z516,Z1756,(R (R (R Z3314 u96 96) u112 112) u126 126),Z4119⟩,⟨(R u32 Z797 32),(R u36 Z2017 36),Z3591,(R u32 Z797 32)⟩,⟨(R u21 Z1052 21),(R Z2404 u15 15),Z3792,(R u21 Z1052 21)⟩⟩,⟨⟨Z284,Z1436,(R (R Z2881 u52 52) u64 64),Z4001⟩,⟨Z547,(R u36 Z1831 36),Z3395,(R Z4140 u112 112)⟩,⟨Z898,(R u57 Z2080 57),Z3653,Z898⟩,⟨(R u85 Z1108 85),Z2560,Z3833,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1195,Z2680,Z3885⟩,⟨Z405,(R Z1579 u15 15),(R u122 (R u121 Z2980 121) 122),Z4055⟩,⟨Z614,(R u46 (R u37 Z1910 37) 46),Z3505,Z614⟩,⟨Z957,(R (R Z2270 u100 100) u112 112),Z3718,Z957⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1242 57),Z2776,Z3929⟩,⟨Z481,(R u37 (R u1 Z1677 1) 37),(R (R Z3233 u59 59) u64 64),Z4093⟩,⟨(R u79 Z772 79),Z1983,Z3564,(R u79 Z772 79)⟩,⟨(R (R Z1014 u28 28) u52 52),(R u62 (R u46 Z2346 46) 62),Z3769,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u36 Z156 36),(R (R Z1365 u28 28) u59 59),Z2837,Z3957⟩,⟨Z528,(R u36 Z1770 36),Z3319,(R Z4124 u112 112)⟩,⟨(R u79 Z808 79),(R u36 Z2024 36),Z3614,(R u79 Z808 79)⟩,⟨(R u85 Z1064 85),(R u79 Z2424 79),Z3817,(R u85 Z1064 85)⟩⟩,⟨⟨Z291,(R Z1446 u96 96),Z2894,Z4010⟩,⟨Z554,(R (R (R u36 Z1843 36) u44 44) u52 52),Z3424,(R Z4145 u60 60)⟩,⟨Z906,Z2170,Z3660,Z906⟩,⟨(R u21 Z1133 21),(R (R Z2567 u52 52) u58 58),Z3854,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z1200 32),Z2691,Z3899⟩,⟨Z459,(R u79 Z1598 79),(R u122 Z3094 122),Z4059⟩,⟨(R u79 Z645 79),(R u101 Z1934 101),Z3510,(R u79 Z645 79)⟩,⟨Z969,(R u37 Z2287 37),Z3724,Z969⟩⟩,⟨⟨(R u65 Z117 65),Z1288,Z2806,Z3934⟩,⟨Z496,Z1712,Z3246,(R Z4098 u60 60)⟩,⟨(R u79 Z776 79),(R u101 Z1995 101),Z3570,(R u79 Z776 79)⟩,⟨Z1024,Z2382,Z3780,Z1024⟩⟩,⟨⟨(R u36 Z161 36),(R Z1388 u89 89),Z2841,Z3983⟩,⟨(R Z538 u15 15),(R u36 Z1775 36),Z3325,Z4129⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z2030 36),Z3618,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1076,(R Z2429 u112 112),Z3825,Z1076⟩⟩,⟨⟨(R u79 Z334 79),(R u85 Z1487 85),Z2910,Z4021⟩,⟨Z565,(R u37 Z1879 37),Z3433,Z4153⟩,⟨Z923,(R (R Z2194 u44 44) u59 59),Z3668,Z923⟩,⟨(R u85 Z1156 85),(R (R Z2615 u52 52) u59 59),Z3873,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1215,(R u37 (R u21 Z2720 21) 37),Z3907⟩,⟨Z469,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R u62 (R u57 Z3112 57) 62),Z4081⟩,⟨Z671,(R u37 Z1959 37),Z3517,Z671⟩,⟨Z982,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3756,Z982⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1312 u28 28) u58 58),Z2814,Z3943⟩,⟨Z503,(R u36 Z1727 36),(R Z3261 u125 125),(R Z4115 u112 112)⟩,⟨(R u32 Z793 32),(R u101 Z1999 101),Z3577,(R u32 Z793 32)⟩,⟨Z1039,Z2388,Z3786,Z1039⟩⟩,⟨⟨Z178,(R (R Z1393 u89 89) u123 123),Z2858,Z3995⟩,⟨(R u79 Z543 79),Z1811,Z3333,(R Z4135 u112 112)⟩,⟨Z883,Z2053,Z3635,Z883⟩,⟨(R u85 Z1103 85),(R u57 Z2490 57),Z3829,(R u85 Z1103 85)⟩⟩,⟨⟨Z370,Z1553,(R u57 Z2925 57),Z4028⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1894 101),Z3439,Z4160⟩,⟨Z936,(R (R Z2217 u105 105) u123 123),Z3689,Z936⟩,⟨(R u85 Z1169 85),Z2630,Z3877,(R u85 Z1169 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
