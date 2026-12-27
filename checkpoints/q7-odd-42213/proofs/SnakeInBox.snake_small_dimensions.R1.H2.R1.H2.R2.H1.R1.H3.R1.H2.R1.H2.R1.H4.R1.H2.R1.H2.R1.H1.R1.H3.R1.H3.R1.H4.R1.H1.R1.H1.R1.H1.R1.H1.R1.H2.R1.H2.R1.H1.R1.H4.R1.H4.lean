import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2739385 : Store4 := (node (node (node (node (node (lf 57349) (lf 8523341871) (lf 2089087) (lf 57349)) (node (lf 3691175943) (lf 16040714383) (lf 3285391) (lf 3691175943)) (node (lf 26391030841352) (lf 56631493189671) (lf 26391030841352) (lf 26391030841352)) (node (lf 12550840499) (lf 1974385) (lf 12550840499) (lf 12550840499))) (node (node (lf 11074117765) (lf 6778560517) (lf 17249050865) (lf 11074117765)) (node (lf 14966513807) (lf 120960373522580) (lf 126455112319016) (lf 14966513807)) (node (lf 7315234853) (lf 132506789388457) (lf 7315234853) (lf 7315234853)) (node (lf 846777897163571348) (lf 9445818464106941382832) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 2751537159) (lf 4698177544) (lf 3227943) (lf 2751537159)) (node (lf 95119098552453) (lf 2072797) (lf 138553766936676) (lf 95119098552453)) (node (lf 7449468967) (lf 139104396091621) (lf 7449468967) (lf 7449468967)) (node (lf 9076653869361651826838) (lf 1859795) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 13892968591) (lf 15906480325) (lf 3293515) (lf 13892968591)) (node (lf 56628540137479) (lf 1859683) (lf 56628540137479) (lf 56628540137479)) (node (lf 3288703017) (lf 69826438291535) (lf 3288703017) (lf 3288703017)) (node (lf 4094124085) (lf 17114816731) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 1204357) (lf 17114325179) (lf 69827176415294) (lf 1204357)) (node (lf 3691175943) (lf 1513271052884099148) (lf 3219847) (lf 3691175943)) (node (lf 8560081976655523119240) (lf 60480052314150) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 33538661834789) (lf 62129789829168) (lf 33538661834789) (lf 33538661834789))) (node (node (lf 2617319431) (lf 125358017388676) (lf 3195139) (lf 2617319431)) (node (lf 122058542596238) (lf 5503500310) (lf 100067638165556) (lf 122058542596238)) (node (lf 15906250925) (lf 1941613) (lf 15906250925) (lf 15906250925)) (node (lf 1499191) (lf 1007667) (lf 1499191) (lf 1499191))) (node (node (lf 73733) (lf 1695949) (lf 3195179) (lf 73733)) (node (lf 125905424130181) (lf 8523604059) (lf 138554572243056) (lf 125905424130181)) (node (lf 12819243183) (lf 139104396091565) (lf 12819243183) (lf 12819243183)) (node (lf 12416614568) (lf 17114783975) (lf 12416614568) (lf 12416614568))) (node (node (lf 114361021612168) (lf 6376005711) (lf 3244381) (lf 114361021612168)) (node (lf 10847144912193109417990) (lf 1876069) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 11879702697) (lf 13503584176538181550126) (lf 11879702697) (lf 11879702697)) (node (lf 8389107765) (lf 68727664902236) (lf 8389107765) (lf 8389107765)))) (node (node (node (lf 1409359877) (lf 17114325167) (lf 9445881521099734106302) (lf 1409359877)) (node (lf 1543675913) (lf 1712333) (lf 1867876) (lf 1543675913)) (node (lf 163831125229612) (lf 9076870068535266394278) (lf 163831125229612) (lf 163831125229612)) (node (lf 32988906012692) (lf 132507192107217) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 4765048839) (lf 843847) (lf 3293443) (lf 4765048839)) (node (lf 29139809902597) (lf 14832853147) (lf 138550545711156) (lf 29139809902597)) (node (lf 12684992653) (lf 68727060930637) (lf 12684992653) (lf 12684992653)) (node (lf 34088551759894) (lf 67076786634802) (lf 34088551759894) (lf 34088551759894))) (node (node (lf 92368171745412) (lf 1679437) (lf 3350935) (lf 92368171745412)) (node (lf 1026915284316102788) (lf 1827035) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 16040452263) (lf 130307497500845) (lf 16040452263) (lf 16040452263)) (node (lf 12685107355) (lf 8523849851) (lf 12685107355) (lf 12685107355))) (node (node (lf 3556941843) (lf 7449862223) (lf 3318163) (lf 3556941843)) (node (lf 127005875364007) (lf 55531914428452) (lf 127005875364007) (lf 127005875364007)) (node (lf 1080961229026328744) (lf 140203907735759) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 139100905971885) (lf 141304224768237) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 4630683653) (lf 4161241136) (lf 9408965512754617893054) (lf 4630683653)) (node (lf 12550627475) (lf 679955) (lf 2080894) (lf 12550627475)) (node (lf 12483674284) (lf 9076870067985174806694) (lf 12483674284) (lf 12483674284)) (node (lf 103916265447573) (lf 132507057660081) (lf 103916265447573) (lf 103916265447573))) (node (node (lf 11208417415) (lf 127007486173319) (lf 3277077) (lf 11208417415)) (node (lf 55528357404677) (lf 191321265094732) (lf 131953610063926) (lf 55528357404677)) (node (lf 3288719399) (lf 68726792429613) (lf 3288719399) (lf 3288719399)) (node (lf 7010591510958326464662) (lf 2023603) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 1171591) (lf 6241755205) (lf 3342661) (lf 1171591)) (node (lf 56628003282983) (lf 17114587343) (lf 56628003282983) (lf 56628003282983)) (node (lf 1450033) (lf 69826572574823) (lf 1450033) (lf 1450033)) (node (lf 12550824091) (lf 8523833403) (lf 12550824091) (lf 12550824091))) (node (node (lf 12147925125) (lf 16040730831) (lf 3309933) (lf 12147925125)) (node (lf 1384489) (lf 1062977070778040484) (lf 1384489) (lf 1384489)) (node (lf 3557187603) (lf 140203773452463) (lf 3557187603) (lf 3557187603)) (node (lf 4228341815) (lf 1153060609606910172) (lf 4228341815) (lf 4228341815))))) (node (node (node (node (lf 155655) (lf 69823216672815) (lf 69826438225983) (lf 155655)) (node (lf 188423) (lf 1712209) (lf 3342703) (lf 188423)) (node (lf 26391030824968) (lf 61029808136231) (lf 26391030824968) (lf 26391030824968)) (node (lf 12148170899) (lf 62129856946257) (lf 12148170899) (lf 12148170899))) (node (node (lf 11074183301) (lf 1459221259950268420) (lf 141304291885296) (lf 11074183301)) (node (lf 104463940632718) (lf 6375923735) (lf 131952670539816) (lf 104463940632718)) (node (lf 11879686309) (lf 128108541542568) (lf 11879686309) (lf 11879686309)) (node (lf 828761849185206420) (lf 9445818463007429755056) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 73735) (lf 5369282568) (lf 3309863) (lf 73735)) (node (lf 125905692598437) (lf 16980353229) (lf 139653278580836) (lf 125905692598437)) (node (lf 7449600047) (lf 132507057823949) (lf 7449600047) (lf 7449600047)) (node (lf 9076653868811560468630) (lf 1859763) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 96766553849992) (lf 15906480269) (lf 3342667) (lf 96766553849992)) (node (lf 10846928735012546469894) (lf 6913040483) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 62125695672361) (lf 69826438291503) (lf 62125695672361) (lf 62125695672361)) (node (lf 8389107771) (lf 17114816699) (lf 8389107771) (lf 8389107771)))) (node (node (node (lf 1204359) (lf 12819292335) (lf 69826371108926) (lf 1204359)) (node (lf 12282159251) (lf 16174948559) (lf 1376296) (lf 12282159251)) (node (lf 8560118005452542083208) (lf 131407277777063) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 29140480991253) (lf 508967238280806448) (lf 29140480991253) (lf 29140480991253))) (node (node (lf 4764803079) (lf 1630279) (lf 3227907) (lf 4764803079)) (node (lf 1351717) (lf 6308806678) (lf 125356405981236) (lf 1351717)) (node (lf 12684992677) (lf 68727060930661) (lf 12684992677) (lf 12684992677)) (node (lf 34088551858214) (lf 811091) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 335881) (lf 1794253) (lf 3244331) (lf 335881)) (node (lf 125906229502117) (lf 8523604047) (lf 139654083887216) (lf 125906229502117)) (node (lf 16040468655) (lf 132507057627309) (lf 16040468655) (lf 16040468655)) (node (lf 4228358203) (lf 17114783927) (lf 4228358203) (lf 4228358203))) (node (node (lf 114361021595784) (lf 7449747535) (lf 3293533) (lf 114361021595784)) (node (lf 127005338443943) (lf 59380406698052) (lf 127005338443943) (lf 127005338443943)) (node (lf 132503030849705) (lf 140203907735783) (lf 132503030849705) (lf 132503030849705)) (node (lf 8389107757) (lf 68727664902204) (lf 8389107757) (lf 8389107757)))) (node (node (node (lf 2483101701) (lf 516157) (lf 9445881521099733975230) (lf 2483101701)) (node (lf 188425) (lf 1974481) (lf 1884262) (lf 188425)) (node (lf 1433773) (lf 8781695141208057757862) (lf 1433773) (lf 1433773)) (node (lf 29140413874196) (lf 132507191877809) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 11208302727) (lf 581639) (lf 3326211) (lf 11208302727)) (node (lf 55528894308389) (lf 16846119067) (lf 139650057355316) (lf 55528894308389)) (node (lf 15906349229) (lf 68727060930605) (lf 15906349229) (lf 15906349229)) (node (lf 105015777091763) (lf 2056439) (lf 105015777091763) (lf 105015777091763))) (node (node (lf 13758734477) (lf 5436448837) (lf 3178821) (lf 13758734477)) (node (lf 1026919682631049348) (lf 17114587343) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 16040583343) (lf 1080994217999302828) (lf 16040583343) (lf 16040583343)) (node (lf 16845873339) (lf 8389615707) (lf 16845873339) (lf 16845873339))) (node (node (lf 3556941829) (lf 7449731087) (lf 3342691) (lf 3556941829)) (node (lf 127005875298439) (lf 59380406452260) (lf 127005875298439) (lf 127005875298439)) (node (lf 1466419) (lf 140203907735727) (lf 1466419) (lf 1466419)) (node (lf 103916332548268) (lf 141304224768189) (lf 103916332548268) (lf 103916332548268)))) (node (node (node (lf 4630814725) (lf 1613893) (lf 141304359002353) (lf 4630814725)) (node (lf 14698373275) (lf 1794259) (lf 98967321215016) (lf 14698373275)) (node (lf 1417261) (lf 132506789404901) (lf 1417261) (lf 1417261)) (node (lf 101716973625493) (lf 9445818464107210014928) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 13355901063) (lf 13826056326) (lf 3178789) (lf 13355901063)) (node (lf 55528894275589) (lf 1810651) (lf 138550679928886) (lf 55528894275589)) (node (lf 4228259887) (lf 59930162339885) (lf 4228259887) (lf 4228259887)) (node (lf 9076653869361651925158) (lf 2056419) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 1433743) (lf 7315497029) (lf 3162443) (lf 1433743)) (node (lf 30239321546759) (lf 17248788689) (lf 30239321546759) (lf 30239321546759)) (node (lf 3288719401) (lf 62129856897103) (lf 3288719401) (lf 3288719401)) (node (lf 16845856923) (lf 17114833147) (lf 16845856923) (lf 16845856923))) (node (node (lf 1237015) (lf 14966972615) (lf 3342701) (lf 1237015)) (node (lf 22542605918217) (lf 1044961022799544484) (lf 22542605918217) (lf 22542605918217)) (node (lf 3959873587) (lf 131407143362735) (lf 3959873587) (lf 3959873587)) (node (lf 8523341883) (lf 1153060609606779068) (lf 8523341883) (lf 8523341883))))) (node (node (node (node (lf 141838207991812) (lf 12819325111) (lf 69827176546398) (lf 141838207991812)) (node (lf 450583) (lf 7583965263) (lf 3252619) (lf 450583)) (node (lf 128105521160357) (lf 60480052543558) (lf 128105521160357) (lf 128105521160357)) (node (lf 12550856883) (lf 62129856946225) (lf 12550856883) (lf 12550856883))) (node (node (lf 13221798021) (lf 15369609413) (lf 3162371) (lf 13221798021)) (node (lf 122056126677134) (lf 6308905030) (lf 138549740404776) (lf 122056126677134)) (node (lf 12685025453) (lf 131957033582760) (lf 12685025453) (lf 12685025453)) (node (lf 846776247694688404) (lf 1007715) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 2751537159) (lf 5369266184) (lf 3326247) (lf 2751537159)) (node (lf 99517145063557) (lf 16980353229) (lf 138553901154406) (lf 99517145063557)) (node (lf 4058562945784431820814) (lf 132507057823917) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 101717107974313) (lf 1728691) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 114358739894408) (lf 8707854109071898083468) (lf 3178833) (lf 114358739894408)) (node (lf 10847144907794660253702) (lf 194620404039779) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7583703085) (lf 13503521126143398363182) (lf 7583703085) (lf 7583703085)) (node (lf 68723570860085) (lf 1144052860663316666) (lf 68723570860085) (lf 68723570860085)))) (node (node (node (lf 9798992004) (lf 140200551833775) (lf 140204578824383) (lf 9798992004)) (node (lf 12282159239) (lf 1712335) (lf 1474612) (lf 12282159239)) (node (lf 8560118009301034123400) (lf 131407143297191) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 33538661720085) (lf 62129789599792) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 2617434119) (lf 647239) (lf 3252619) (lf 2617434119)) (node (lf 29140078370853) (lf 6376104027) (lf 126455917625396) (lf 29140078370853)) (node (lf 11611185293) (lf 62129722662989) (lf 11611185293) (lf 11611185293)) (node (lf 34088551858198) (lf 811059) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 11342520455) (lf 1794255) (lf 3309867) (lf 11342520455)) (node (lf 125906229436549) (lf 1576329145188302926) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819226791) (lf 139104127590605) (lf 12819226791) (lf 12819226791)) (node (lf 4094124083) (lf 16577781943) (lf 4094124083) (lf 4094124083))) (node (node (lf 7748434236364146507923) (lf 6375989319) (lf 3211615) (lf 7748434236364146507923)) (node (lf 100616656707719) (lf 59380406698020) (lf 100616656707719) (lf 100616656707719)) (node (lf 11879686313) (lf 132507192058063) (lf 11879686313) (lf 11879686313)) (node (lf 68723570810925) (lf 68727664771132) (lf 68723570810925) (lf 68723570810925)))) (node (node (node (lf 4630585349) (lf 516145) (lf 9445881521099197104318) (lf 4630585349)) (node (lf 172041) (lf 1728595) (lf 1966192) (lf 172041)) (node (lf 1532077) (lf 9076843046387410583718) (lf 1532077) (lf 1532077)) (node (lf 32988905898004) (lf 132507057856721) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 13355786375) (lf 6912860231) (lf 3350935) (lf 13355786375)) (node (lf 55528088969221) (lf 9224371956933029675162) (lf 125356540198966) (lf 55528088969221)) (node (lf 15906218125) (lf 62129722466349) (lf 15906218125) (lf 15906218125)) (node (lf 105015777091735) (lf 2023651) (lf 105015777091735) (lf 105015777091735))) (node (node (lf 112161729912964) (lf 6241787981) (lf 3227973) (lf 112161729912964)) (node (lf 1368103) (lf 1827023) (lf 1368103) (lf 1368103)) (node (lf 16040452239) (lf 1135039063399170220) (lf 16040452239) (lf 16040452239)) (node (lf 12819325083) (lf 8389615675) (lf 12819325083) (lf 12819325083))) (node (node (lf 1243022085866012676) (lf 4058707078566841466894) (lf 3178861) (lf 1243022085866012676)) (node (lf 819750800968704134) (lf 130307497435301) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 3691421747) (lf 132507191861423) (lf 3691421747) (lf 3691421747)) (node (lf 138551150198956) (lf 139105067180221) (lf 138551150198956) (lf 138551150198956)))) (node (node (node (lf 9463472261) (lf 6778626117) (lf 17249067261) (lf 9463472261)) (node (lf 119859250946194) (lf 1728659) (lf 100066832859176) (lf 119859250946194)) (node (lf 7315267629) (lf 128108608659625) (lf 7315267629) (lf 7315267629)) (node (lf 103915996881045) (lf 9445818464107210014896) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 13356032135) (lf 5436399625) (lf 3309861) (lf 13356032135)) (node (lf 10773348923201055662084) (lf 16980353243) (lf 126459138850916) (lf 10773348923201055662084)) (node (lf 7449485359) (lf 13429734148748914294828) (lf 7449485359) (lf 7449485359)) (node (lf 9076653869361651925142) (lf 2056403) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 1695887) (lf 7315628109) (lf 3195211) (lf 1695887)) (node (lf 56628540153895) (lf 2105553) (lf 56628540153895) (lf 56628540153895)) (node (lf 62125695688745) (lf 69826572574799) (lf 62125695688745) (lf 62125695688745)) (node (lf 9224227824150620029082) (lf 16980599003) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 3691175955) (lf 16040714439) (lf 3211631) (lf 3691175955)) (node (lf 26391030841380) (lf 1062975421309026468) (lf 26391030841380) (lf 26391030841380)) (node (lf 3691405331) (lf 1080995317645164718) (lf 3691405331) (lf 3691405331)) (node (lf 4228309039) (lf 1139548160517701820) (lf 4228309039) (lf 4228309039))))) (node (node (node (node (lf 1106053) (lf 140200551866551) (lf 69827176546366) (lf 1106053)) (node (lf 3691175955) (lf 7583965261) (lf 3187075) (lf 3691175955)) (node (lf 6789194545579406164104) (lf 56631426072614) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12282388627) (lf 62129789829200) (lf 12282388627) (lf 12282388627))) (node (node (lf 1543577607) (lf 15369543813) (lf 3187075) (lf 1543577607)) (node (lf 122058542629006) (lf 6308904982) (lf 139649252048936) (lf 122058542629006)) (node (lf 11879686285) (lf 131957033566376) (lf 11879686285) (lf 11879686285)) (node (lf 846777897163456660) (lf 1007699) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 2751537157) (lf 181425459019852) (lf 3162411) (lf 2751537157)) (node (lf 125906229469349) (lf 1826911) (lf 139653412798566) (lf 125906229469349)) (node (lf 11879702695) (lf 139104396091597) (lf 11879702695) (lf 11879702695)) (node (lf 12416630952) (lf 1126035161941164210) (lf 12416630952) (lf 12416630952))) (node (node (lf 114361021612172) (lf 5436465223) (lf 3178845) (lf 114361021612172)) (node (lf 10847144912192706764806) (lf 15504023779) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 7583703081) (lf 13503584177088541343790) (lf 7583703081) (lf 7583703081)) (node (lf 4094074925) (lf 2072701) (lf 4094074925) (lf 4094074925)))) (node (node (node (lf 1089541) (lf 17114325175) (lf 9445881521099734106334) (lf 1089541)) (node (lf 188437) (lf 16174948557) (lf 1490998) (lf 188437)) (node (lf 483373) (lf 9076870068535266394310) (lf 483373) (lf 483373)) (node (lf 32988906012708) (lf 62129655382064) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 4764917767) (lf 6912860231) (lf 3260675) (lf 4764917767)) (node (lf 55528357437477) (lf 8255152219) (lf 131953475846196) (lf 55528357437477)) (node (lf 15906218149) (lf 62129722662957) (lf 15906218149) (lf 15906218149)) (node (lf 30239925518358) (lf 679987) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 11342520453) (lf 14631420108) (lf 3326251) (lf 11342520453)) (node (lf 810742502202318980) (lf 17114587355) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 11745419407) (lf 139104127590573) (lf 11745419407) (lf 11745419407)) (node (lf 12819341499) (lf 2056315) (lf 12819341499) (lf 12819341499))) (node (node (lf 1220629) (lf 5302181903) (lf 3293535) (lf 1220629)) (node (lf 127005875314855) (lf 486444291670442020) (lf 127005875314855) (lf 127005875314855)) (node (lf 132503030833321) (lf 132507192058031) (lf 132503030833321) (lf 132503030833321)) (node (lf 139100906021045) (lf 68726725247036) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 2483200005) (lf 499761) (lf 9445881518900173848766) (lf 2483200005)) (node (lf 1476558856) (lf 745555) (lf 2064508) (lf 1476558856)) (node (lf 1532079) (lf 9076870068535266164902) (lf 1532079) (lf 1532079)) (node (lf 103916265447589) (lf 132507057856689) (lf 103916265447589) (lf 103916265447589))) (node (node (lf 11208351879) (lf 6912794631) (lf 3244303) (lf 11208351879)) (node (lf 55528894341157) (lf 1810525) (lf 126456051843126) (lf 55528894341157)) (node (lf 1433647) (lf 68726792429645) (lf 1433647) (lf 1433647)) (node (lf 101717107859607) (lf 2023635) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 148439304364038) (lf 7315529805) (lf 3293509) (lf 148439304364038)) (node (lf 30239724216359) (lf 2089183) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781505959783715618958) (lf 1957999) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16845889723) (lf 8523833435) (lf 16845889723) (lf 16845889723))) (node (node (lf 12147925139) (lf 14027448519) (lf 3244397) (lf 12147925139)) (node (lf 1035923583082487942) (lf 1062977070778040516) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 3959857203) (lf 140203773452495) (lf 3959857203) (lf 3959857203)) (node (lf 1564735) (lf 141304224653501) (lf 1564735) (lf 1564735)))) (node (node (node (lf 11074084997) (lf 5167947781) (lf 17249067249) (lf 11074084997)) (node (lf 10403111055) (lf 14161584277) (lf 125355600674856) (lf 10403111055)) (node (lf 4094009381) (lf 132506789404841) (lf 4094009381) (lf 4094009381)) (node (lf 846777897163571364) (lf 9445818464107209818288) (lf 846777897163571364) (lf 846777897163571364))) (node (node (lf 1122313) (lf 5369282628) (lf 3211559) (lf 1122313)) (node (lf 99517413531813) (lf 1810637) (lf 131956697071716) (lf 99517413531813)) (node (lf 4228243495) (lf 13429788191944442740780) (lf 4228243495) (lf 4228243495)) (node (lf 9076626847213796245654) (lf 2056371) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 11745222791) (lf 15906513101) (lf 3244363) (lf 11745222791)) (node (lf 56627600613383) (lf 140752388325584) (lf 56627600613383) (lf 56627600613383)) (node (lf 7583703087) (lf 69826572574767) (lf 7583703087) (lf 7583703087)) (node (lf 1548349) (lf 16980598971) (lf 1548349) (lf 1548349))) (node (node (lf 188435) (lf 16040845519) (lf 3244399) (lf 188435)) (node (lf 22542538801160) (lf 1892455) (lf 22542538801160) (lf 22542538801160)) (node (lf 12282405043) (lf 1144046262788145326) (lf 12282405043) (lf 12282405043)) (node (lf 8523341879) (lf 1153060608667254972) (lf 8523341879) (lf 8523341879))))))
set_option maxRecDepth 65536 in
private def p2739385 : Prog := (q (q (q (q (q (q (q (q (q (w 0x702266c2310549 0x6f20dcc1b90772 0xf4420441c182fe 0x13461d38408899f) (w 0xc42269c2310555 0x101a26ac3b90786 0x2fc1a944d786b2 0xa7c13081a5018e)) (q (w 0xea40d640bf878a 0x136e1d782a689b3 0xfe226ec1750359 0x61404e44df87b6) (w 0xb8c18244e1830e 0x1396244845c89c7 0xfea273c3db07f5 0x13a620e83db03e2))) (q (q (w 0x6e2275c2110231 0xe9c20244ed841e 0x1022278c2a509df 0x107427344f383fe) (w 0x13de1dc81a089eb 0xffa27cc1750325 0x11c423044fb8682 0x13f60888247089a)) (q (w 0x13c227fc0770019 0x113a137c26f04e6 0xbc2139c111086a 0x48c08c444f875a) (w 0x81e10381188a03 0x6fa281c32907fd 0x442282c3b7078a 0x1e427f444d889a)))) (q (q (q (w 0x141e0ba819089ff 0x6aa284c3d107d9 0x2cc0c741ab83fe 0x14361d483ec8a17) (w 0x139612384e508f9 0xea4279450f86ca 0x144e1ed840e8a23 0x1422584850855)) (q (w 0x7bc0f881188a2b 0x14660f483ea8a2f 0x68a28dc32b071d 0x59c1c7451d82fe) (w 0x10ce21a84328a3f 0xf1a21ac18300d9 0x61408c4521830a 0x9dc1a5824e8a47))) (q (q (w 0xe6a13bc3a1073a 0x462094c3a10252 0x12c121434b87c6 0x14960ba81ae8737) (w 0x12293c33307d5 0xe82215c42d0856 0x12c120442d8506 0x14ae13984828a53)) (q (w 0x122a296c25b07d1 0x148c0de452f8096 0x5fc0cf452381e2 0x6140eb83c68a63) (w 0x14ce07881190a46 0x44229ac0eb0231 0x112c08845158a2a 0x14de1d282ea8897))))) (q (q (q (q (w 0x68222fc45f048d 0xd3c17c45398256 0x14f61d484088a77 0x1094002453f8356) (w 0x2141544425884e 0x150603d82aa884f 0x14aa208c3db0821 0x10240a1836503f6)) (q (w 0xebc0d74543880a 0x151e04285458552 0x7d22a4c22705f5 0x3fa2a5c13303a6) (w 0x14340c8454d8166 0x153e11585408a1b 0xf1a2a8c04b0a99 0x10620c3c29d030e))) (q (q (w 0x59c24a45538412 0x76c0ec83c68aab 0xccc0f683ea83b3 0x154e1f1855283b7) (w 0x4022abc12b03e9 0xeb417645598096 0xc122aec1930ab7 0x10122afc2a90756)) (q (w 0xde408c456186b2 0x159616b84128ac7 0x13f22b3c27d06fd 0xc1a2b4c36106c6) (w 0xb9c188456b8756 0x6f40a680f68adb 0x272282c3c50a0a 0xf4420242b18562)))) (q (q (q (w 0x15c619583ea8adf 0x155a2b9c22b0631 0x155e0d181a1039e 0xaa22bac0f10375) (w 0xb041ff456b8ad6 0x15e610d82f08aef 0xc52280c1490a01 0xd642b7457b806a)) (q (w 0x10ce21980048afb 0x6fa2bfc3d107d1 0x16c054458181e6 0x81e10682068b07) (w 0x68a106c11703e9 0x5440dd4585819a 0x16261e681c08b0f 0x6e229cc5390345))) (q (q (w 0xd641c4458b83ee 0x163e17183068b1b 0xf4420345918462 0x104c1b9834a8b27) (w 0x154c2758595882e 0xbf22cbc3c906d6 0x104a2ccc3f90776 0x166e1a581190412)) (q (w 0x105620a83b3082d 0x105e010812d01a1 0x148a2a5c3f50a95 0xedc2824523879a) (w 0x9be165826e8a0b 0x12299c3cd0a65 0x10a400244318862 0x1621780048853)))))) (q (q (q (q (q (w 0x442217c4470221 0x116c12341118892 0x112622e8246888f 0x91a22dc461048d) (w 0x11cc172424788c6 0x10be243842e85cb 0x10a2223c487088d 0x122408844298912)) (q (w 0x112624484488223 0x1152220c4850881 0x12040024455890a 0x115e2388456800b) (w 0x11ba22ec47108d5 0x11c4218446188e2 0x116e238845a8863 0x6e2222c4510889))) (q (q (w 0x2cc2ae44518a46 0xbce05982f288c7 0x11ae059844f031d 0x11be0bc81770a29) (w 0x68c29c801f01a1 0x3461e68314803f 0x5bc0f9447181de 0xffc1fc83a307be)) (q (w 0xfea239c3210682 0x12161a984818266 0x10aa243c2310959 0xaac14c84898466) (w 0x3140d14523854e 0x121624283f8818b 0x101a2aec21b0541 0xeec1e7831906ae)))) (q (q (q (w 0x167e141806a8b3b 0x14522d0c023033d 0x104a06cc0d901be 0xd5c1c4441387b6) (w 0x169603e842a8b47 0xff22d3c32d048d 0x11e419f45a9877e 0x5f40d6433f88b6)) (q (w 0xebc0d6407d80fa 0x16ae1ef83fa88f3 0xc12002c0050871 0x6ba21cc2e306b2) (w 0x2042d245ad81b6 0x16961e885708103 0x10622d7c3d507d9 0x4f420344198b46))) (q (q (w 0x5fc0e3413b8276 0x11922d1c1a7034a 0x83c2094465888e 0x16ce1d683068b63) (w 0xcdc129853707d1 0x1600280748b6b 0xc12017c02f060d 0xb4017407584e2)) (q (w 0x16de17182ea805f 0x16e60fd83d90811 0xfaa2ddc2e3005d 0x9400645378a6e) (w 0x2d402381028b7b 0x3ee07d81ae816b 0x70a2dfc0ab0205 0x7dc20445c181e6))))) (q (q (q (q (w 0xf661ec84068b87 0x139a2e2c3710a25 0x120c1b244e78836 0xdbc07883108b8f) (w 0x172e02582448b93 0x14440d645cd8436 0x173e11082408a23 0xc3a2e8c3570809)) (q (w 0x9022e9c40f0776 0x7fc28845d58456 0x16862d081a08a23 0xb161a382c509bd) (w 0x15d228dc1670a35 0x9e41bf45758416 0x1d6117807484f3 0x175e10e833705d5))) (q (q (w 0xc12114c2610451 0xd9a2ecc26b04ce 0x7403345db88fa 0xe9c1f6401d80d2) (w 0xbd617a82a08bbb 0x10422efc32b0711 0x10841fc44118796 0x178e1a083f88bc3)) (q (w 0x14da2c0c3cd0b01 0xcc2bd45e58656 0x17960f485e48af7 0x8be1ad822f0609) (w 0xbe22f3c34f07f9 0xbe21a2c3450196 0x54c2c345e985ce 0x17ae046800c8b0f)))) (q (q (q (w 0xe407b45ed8116 0x1fc04184328073 0x117c12385230bdf 0x9be13782748be3) (w 0x18a13ac35d045a 0x60c2de40638042 0x69e15081a70342 0x2a22dec3730829)) (q (w 0xa4c16f45f382aa 0xdac20745f58842 0xb4c20a440f8792 0x10522fcc3710bef) (w 0x2140d645fb85ae 0x68408281a48bfb 0x4d609a8354820b 0x8622ffc2e705f5))) (q (q (w 0xf8415a460183fe 0x7ac2934603859e 0x18160ff81ac8a4f 0x1826042860782ea) (w 0xe721aac13306a9 0x3bc085460b86ea 0x183610781c28217 0x183e163828305bd)) (q (w 0xfe2308c42109f5 0x184e1ed83410836 0x6fa30ac14106cd 0xb4c2e2461781de) (w 0x186609680ce8b8b 0x682306c3cb0c19 0x31c28e461b838a 0x136c0d7451d838a))))))) (q (q (q (q (q (q (w 0x187e0a5837e8c3b 0x3ae075816b0219 0xc3a086c3cd0375 0xf3429046218792) (w 0x4ac01280ce8a43 0x504071402585ee 0x11c2311c305060e 0x96411f462585ce)) (q (w 0x189e198828707d2 0x18a614e80770869 0x81428b85e70231 0x75404e45e78416) (w 0x1046103841083ab 0x214315c4db0359 0x4cc0e781188c5b 0x6420e7c3fb07f2))) (q (q (w 0x5b4084446f88de 0xbf2317c04f0182 0xc74312463186a2 0x554140837c8c4b) (w 0xdf615b85088503 0x15d2062c0790189 0x15e41504575879a 0x7140bf80c48af3)) (q (w 0x15b6078856c818b 0xa9a319c32905d9 0x77c1fe44ef89de 0x96c11f46358652) (w 0xc4413e823a8c6f 0x140a31dc4710c73 0x264036450383be 0x2661e6856c80db)))) (q (q (q (w 0xe8e1a3828f0745 0x3aa09ac2630269 0xecc2ce40eb863e 0x9d616582748adb) (w 0xc4e18983b5062d 0x9d218bc2550b69 0x2ec0c94275850a 0x167620e8512876b)) (q (w 0x10b22dac0dd0b21 0x1fc154442d86ae 0x16c231ec2310532 0x8c418245b18796) (w 0x157231fc2e3060b 0x21404b4641852a 0x19160a582788c87 0x191e1a481f107fd))) (q (q (w 0xaf615e82c3049d 0xdcc09981cf0b29 0xd1c12782cf0a26 0x171415e84f507f2) (w 0x1fc15342bd87b6 0x112423682cc8587 0x144e11882a886e7 0xeac10e832d05d5)) (q (w 0x21c0be81ae85d7 0xf242b183188b2b 0x186e0bf861a8ac7 0xf5e1eb82c90809) (w 0x13f2202c4d9080d 0x93a324c2c90596 0x16c2146c291051a 0xf041504291883a))))) (q (q (q (q (w 0x10c422180e48783 0x3bc18e83108b63 0x1104071464b85ce 0xb2c205464d8896) (w 0x193e21982468817 0xc4a328c0b30325 0x119c15c46538a6a 0x8b41524467888e)) (q (w 0x45c0f946558596 0x2dc0c746578226 0x196e0e285308cb3 0x185a32ec13d06c9) (w 0xf4426b4617879a 0x15ce06a85728cbf 0x40a2fec1750bf9 0xf3432546618166))) (q (q (w 0xd601a823a8cc7 0x190a332c31b0621 0xccc27e46678096 0x21406e85248cd3) (w 0x6ec01c81bc8cd7 0x19b611583128073 0xf3418c854f0385 0x19be11382fc8a9f)) (q (w 0x109a043c087054d 0x19c6042847988f2 0x79c32c467383fe 0x6ee0bf81ba8cb3) (w 0x862151c2a30361 0x1344266467583d2 0x5dc0bc80d88cef 0x3742d981aa8cf3)))) (q (q (q (w 0x8dc044856a8357 0x67e1dc819e8ad7 0x14fa2d9c04b0205 0x3740ff81ab0546) (w 0xa8e1e883ea8357 0x110a29fc2310a81 0x19ee31185418862 0x10e233ec0ab0329)) (q (w 0xcb427e467f8462 0x59c10c432f865e 0x8e01180ce8d03 0x88a341c177031d) (w 0xa92342c43308b2 0x1a1e11882970592 0x40a217c42f08e9 0xa22057c0af02c2))) (q (q (w 0x8dc2c7416188ca 0x7ec1ec428981be 0x11961c1859287b3 0x11d622580db0855) (w 0xfa22dfc04b0b7d 0xfaa344c3d3055a 0x112a345c3d503ca 0x7140e0468d86be)) (q (w 0xac01485448d1f 0x44421f4029810a 0xfa412a83868d23 0x1a4407243e98662) (w 0x8040fd844c8d23 0x3542c584d68d27 0x1a5606a81b08b17 0x25a2b5c0e10ad5)))))) (q (q (q (q (q (w 0xe32020c0410106 0xa4234bc27104d2 0x8dc154429185ae 0x126211bc5ef0866) (w 0x16e234cc48f0c1a 0x105234dc2470592 0xb5c34ec20f083e 0xce41f5469f86d6)) (q (w 0x40c09c80e88673 0xc407f413981fe 0x1a8e1ea83ea8d43 0x1a962f183db0931) (w 0x12ca353c3030361 0x12c625484b10522 0x1aa60f380b70329 0x1a8a19cc1eb0671))) (q (q (w 0x170c0de46a383c6 0x40a355c3b3079e 0x4e2008c011002e 0x79c0ca46ad887e) (w 0x5041c546af815a 0x18821c5c15d0202 0x188618d836b05ce 0x5760b1815d0895)) (q (w 0x3da341c1e50d05 0x19f42cc46b1806e 0x13ee1a084fb03be 0x3fa015c02b0d41) (w 0xac154802d004e 0x8601086188057 0x199207fc34f0b51 0x16a61e482e706d6)))) (q (q (q (w 0x11611980450481 0x167230cc3bb05ed 0x33a2cec3c906f2 0x2340dc40cf869e) (w 0x7f60fe844c8ccb 0x16f2013c0270485 0x19f628b85bd8422 0xfba017c02f0c45)) (q (w 0xc742ff46a183d2 0x7840f3844c8bff 0x1ace11982a883cf 0x1aca35ac3570829) (w 0x19f427346b38112 0x31c2ff44e78836 0x5ac0b781188cfb 0x1294148849c8d6f))) (q (q (w 0x196e063865a894b 0x1ae610582050231 0x188e21f82e30c45 0x159235dc12b07fd) (w 0x5fc30b4565877e 0x1f409f80e48c2f 0x3b433246bd8b2a 0x41e01f810681db)) (q (w 0x101a332c00f0865 0x159c32546bf86be 0xc4a325c3cd0c4a 0x4840c746c18722) (w 0x101c1c282188d87 0x7a41f581db0d26 0x197410c41db87a2 0xa2c16f465d880e))))) (q (q (q (q (w 0x4ec10c46c58842 0x1b1e1af83888277 0xc442b3820b0be5 0xd0430c45f388e2) (w 0x8fa30cc5e30642 0x30c29d46c984aa 0x1b361b783108d97 0xb7a367c2d50d89)) (q (w 0x97e24283f904be 0x1b461ed841d05ae 0x462369c4210bc5 0xd5c18846d5869e) (w 0xd7c2d846d7880e 0x19a236cc4070092 0x1c06946698662 0xe3c135838881a7))) (q (q (w 0x4ee100813a8db7 0x25a363c15f0d8d 0xc4a36ec0830086 0xddc11d46df86ae) (w 0x193e119864e8dc3 0x70a217c42f0679 0x3bc32586e38416 0x38607085148dcb)) (q (w 0x1b9228ac22b0dbd 0x8ec18c46df879a 0x7f60fc81fc8dcb 0xf0c0c286cd0231) (w 0x1b9e1e686b90386 0xa2c374c28f049d 0x11ce369847307ba 0x118a375c217071d)))) (q (q (q (w 0x19a281c1950a06 0x33c17d46ed825a 0xde418840cf85ee 0x28c16884e08ddf) (w 0x14d437740a38152 0x462270c3c90232 0xf7c2e483ff0692 0xe72377c3fb0776)) (q (w 0x51c1d0439d828e 0x46435c81c302a2 0x5460a8839c8de3 0x462104c20909d5) (w 0xe761dd83df0b92 0x1142275c31b0bd1 0x3c437144518d72 0x1b8e10d80448bd3))) (q (q (w 0x14ee1a786bb0a75 0x262095c12b05f9 0x2b40c746bb86f2 0x17a61e685e88de7) (w 0x18402f81550dc9 0x1860e2861680bf 0xe8a0aac41d0b89 0xf342e443a38842)) (q (w 0xaf620d82bc8b8b 0x1aaa02fc14f00bd 0xc35e414f877e 0x104c2ce81ce8007) (w 0x3bc1e685f28827 0xecc1df81c28837 0x139e16b84e68b3b 0x64a1b4c52b06d1)))))))) (q (q (q (q (q (q (q (w 0x5241d0452b8162 0xecc3664149839e 0xb9c01284ea8b93 0x145c2d58118804b) (w 0x3ac01a865289d7 0xfea075c11706de 0x2cc28145ab8776 0x65405d846e8a07)) (q (w 0x20c15345f38d52 0xd0401286108c2f 0xdbc1d040258636 0xf6c24084de8743) (w 0x12bc23184be8903 0x194e078811888c7 0x118a355c2910931 0xd241a782830a3e))) (q (q (w 0x6fc163853305be 0xca41de83bf029e 0xf342bb85ab07f6 0x56c237414f8582) (w 0x2c40de81f70432 0x77c0c8819502e6 0xf3435786ab029e 0x3fc0df414f8392)) (q (w 0x40405980d50922 0x114424a81670206 0x80435f40ff879a 0x12541d480b108de) (w 0x3fc0ef8191032a 0xb0420e84210932 0x4e207fc1c90d5e 0x3fc0a741398162)))) (q (q (q (w 0x123403d80930082 0x24c02580968127 0x2a2049c48f0916 0xbf207fc2d500ba) (w 0x4220a7c34d044a 0x57c2f9415b8c3e 0x3bc1e6863a837b 0x11461438386869b)) (q (w 0x152213cc2790621 0x1bba231c2e70192 0x54c2b383cd0582 0x16ac2ce831108e2) (w 0xb0407783cd07f6 0x2ac13e815a8a67 0xf0c26a819308e2 0xd320adc0ef02e6))) (q (q (w 0x14cc2d584710076 0xeec0e745338582 0x11c413e80348c3f 0x564084861f0622) (w 0x70c2f481f70432 0x1912238c0ef079a 0x42416f83130726 0xaa401f82c70456)) (q (w 0xe4e1d7809709b6 0x2ac1c9807b08e1 0x77c0c8819502e6 0xe4e07782c10a66) (w 0xbc4176825b0c91 0xeb40c4853d0d7e 0xf5c2d341898752 0x112c1af86c70816))))) (q (q (q (q (w 0x6241da85ef0856 0x20c03f86a903c2 0x7840de821883c3 0xeec13c41bd8106) (w 0x4bc09683fd00d6 0x5b407783cd0212 0x12540de8490825b 0x1b7c24c81f7025f)) (q (w 0x78607783cd0386 0x25c01f812d0d71 0xb040e185e903c2 0xd32096c3cd01de) (w 0xf341e1815b0af6 0x25c097849882b7 0x2ac0ac8109007e 0x7dc0ef81950432))) (q (q (w 0x3bc0e186df025a 0x192096c15b079a 0x27c1a9828d04c6 0xf7c0ee83fd0136) (w 0x16c03181088137 0x18bc04d811902d2 0x234077800d08c6 0x30408540638116)) (q (w 0x22c00681b50d72 0xb04031409b811a 0xe3424a40638136 0x8f40ac831306ae) (w 0x2ac15481090456 0x77c0c88195075e 0x1ec04b803f00c6 0x10840ad80ef025a)))) (q (q (q (w 0xfe24682910726 0x6540c981770311 0xfe01f809280c7 0x17ca04dc239049d) (w 0xd7c0a2409f83ce 0x39c02b809f02be 0x10c42158443086e 0x15b431a838e80af)) (q (w 0x644115823d042e 0x15c14c81790552 0x25c009804300af 0x124413a81bd00c6) (w 0x1ae408d8499092a 0x3e417f81c303ee 0x3bc160831d063e 0x25a009c291079a))) (q (q (w 0x1ae40de816d020e 0x1b92031c1f70366 0x28c02d805906fe 0x1254248806301fe) (w 0xf0c07783cd0932 0x4c0b981930156 0x4e148831d063e 0x15c10082130be5)) (q (w 0x124413a80490086 0x126404b82ff092a 0x3e4148801300f6 0x3bc18e82c1063e) (w 0x4e01f848d0126 0xf5c123832d08a1 0xed4110844e807f 0xbac22f40578176)))))) (q (q (q (q (q (w 0x18e1538523052e 0xf2420e82d70825 0x4c247409387b6 0x27e04685e88027) (w 0x2ee10381850385 0x432060c1770321 0xd5c0fb83190786 0xaac27784d10456)) (q (w 0x190a073c3cd054e 0x8cc0d8807d0db2 0x3fe04284d90ce2 0x10141ab866d0ce1) (w 0x41e0428695010a 0x3fc257810b863e 0x3e417f860903fe 0x6b41098506825b))) (q (q (w 0x24a097c08502ea 0x4bc25981458582 0x16c2096c013025a 0x72c348412f8532) (w 0x141c09f8029023e 0x13e42fe81af0c86 0x3ec0adc08502ea 0x3ee042817509f2)) (q (w 0x190c07d86670935 0x4e00982ff025a 0x18741538203025d 0x13ba07dc0850c5a) (w 0xc4155412d8a2a 0x15b404a85d4825f 0xa8410d848f01de 0x97c160806f077a)))) (q (q (q (w 0xfa0afc2e90582 0x100c0fd816984e6 0xb2c163815f0402 0x123a0afc659092a) (w 0xf3c36b417781de 0xc4a0c4c3b30776 0xe641c88109006a 0x6ce18f82df0d8a)) (q (w 0xdb412786b70745 0xeec1ef83dd0622 0x6ca0dac31f0766 0xfe40ef818f0156) (w 0x57c0bb81b507f6 0x15e20afc2c1058e 0x97c160806f077a 0x63e17482c1058e))) (q (q (w 0x1b140d980d30475 0x4cc18f82df0d82 0x5dc0da83fb07f2 0x57c1d6818b031e) (w 0x34e17482c1058e 0x57e24786570c95 0x18941a6803b0835 0xfea0c7c31d05ce)) (q (w 0x9f4127415f82be 0x14d411283150622 0xef41ef83dd0542 0x57c18e82e70766) (w 0x1244173831d0a76 0x12420afc2c10802 0x4c037815f08e6 0x34e00980d30582))))) (q (q (q (q (w 0xefc1e785d10a9d 0x6142a741b38776 0x9840f9837f0782 0x121409986570492) (w 0x10040d983fb07f2 0x10241e781ce836b 0x3bc0da81f70416 0x170c0d941b5891e)) (q (w 0xba40da41b3879e 0x13c20dac2c100de 0x1894331822b06ae 0x1bc0da815e837b) (w 0x4b4155415f8026 0xfe41a486e700f6 0xc7c0bb848f0366 0x34e06982c102be))) (q (q (w 0x100c22d82870719 0x63405682190d26 0x12540b3804b0206 0x4b616582c90916) (w 0xb0400982c70bea 0x35404780e682bf 0x122c24a81670ab2 0x93a0bbc48f01cf)) (q (w 0x6cc1fc41b5844a 0x153412780d5068e 0x17d402582d505a2 0x9424784910916) (w 0x7240af81770582 0x1242069c0d30026 0x193a031c1bd00c6 0x57e1228243043a)))) (q (q (q (w 0x8cc15486410481 0x57c14382470866 0x1bc04a818f0922 0x125403880730802) (w 0x23c03182c70592 0xb04039849504ea 0x39a031c013091e 0x39e0e48013025a)) (q (w 0x100c324825b0711 0x112c2188523008a 0x86410081fb0d26 0x254081818d015a) (w 0x12e424e808f02ce 0x4c038807301ce 0x116069842100c6 0x117c15082870b99))) (q (q (w 0xa9c2918295052e 0x34e21486ac80c7 0x902073c4530445 0x114246412d84a6) (w 0x6400b82ee808b 0x5ec2d884ab065e 0x1afc164831d075a 0x8cc0d681b100fa)) (q (w 0x19c4288810704ea 0x2140ff84d905fe 0x36c002401981f2 0x59c0d8807d0022) (w 0x21425780190936 0x7fc085401983fe 0x11f4057811081b7 0x35c25583650096))))))) (q (q (q (q (q (q (w 0x1014165831b02f6 0x144408381ad0362 0x641c080db0936 0x4c17f860903fe) (w 0x3ea009c045010a 0x66042861d025e 0x123a022c21b0a51 0x51424c40db8d56)) (q (w 0x6d2009c01301f7 0x7440f9410b86ee 0x57e090833e825f 0x5de1648297054d) (w 0xe3c1c683350d19 0x63e22f815d050e 0x6d2043c299010d 0x6242b683270472))) (q (q (w 0x148c0c7418987ba 0x16b20d9c2a7052e 0x17a408c40898112 0x73e2ad850a837b) (w 0x140c235806f0ab9 0x78613985c683bb 0x28c1fe805f0da9 0xf340e1859d030a)) (q (w 0xf7c0de405f85ce 0xffc1fd834f077e 0x6f61d582a48147 0x6d20f3c29b078d) (w 0x7ce2f1861907ba 0xca4150821b05e5 0x1b742374203877a 0xeb431985e08473)))) (q (q (q (w 0xb040ee850b077a 0x80c1fd41dd8166 0x1bc0ee81df0aee 0xe6a0eec2c10a06) (w 0x12b4243863f085a 0x80e255849b0646 0x8f6150806f09f5 0xa2c362827f073d)) (q (w 0xbf401182a084b7 0x129c09786028047 0x12f212fc29b0582 0xf24131c4b50cd6) (w 0x77426182bd0796 0xb3c207425f84be 0x97e1a4825e84f3 0xf2420a83230291))) (q (q (w 0xb040aa82d306e2 0x77425341498516 0x93c0a481558986 0x5261fa834704be) (w 0x52416084df02a9 0x5560aa84b28293 0x11611880450479 0x184c25984a7098e)) (q (w 0xb042f183bd004a 0x126416084e6804b 0x9f616086a484bf 0x1b2c35b860b0231) (w 0xc841a083bb07be 0x2dc02b823884ff 0x16f408c40b7832a 0xa6c167860303a2))))) (q (q (q (q (w 0x8e6014843083a3 0xb0424081d109e9 0xad20e8c2c5049e 0xfec1a482d1025e) (w 0xb041ee829b0bc2 0xd5c31f84c6825f 0x1adc1d1839f063e 0xd1c14785e107be)) (q (w 0x744261812f049e 0xb04367412f8582 0x7ce13f81f283a3 0x37606e82310a8d) (w 0x19c42af81f70d69 0x191c275427f810a 0x9fc16382aa851b 0xca40e7427f810a))) (q (q (w 0x2cc1fd84df03be 0x8c429441cf87b6 0x16640ce82a0851f 0x12bc0e784ca833b) (w 0x17405341cf897e 0x15841d384cc80bb 0x11240a085da856b 0x88a15ec63f0b22)) (q (w 0x56121823f002a 0x10ca162c23104fd 0xf1a167c07300e2 0x13840f78181017e) (w 0xe8205fc3db0792 0x12aa168c28d02d6 0x126c25484ad0b6a 0x9fc303849885a7)))) (q (q (q (w 0x128424e8231010a 0xbac0ee826285d7 0x19ca131c42105a6 0x128424e82d38462) (w 0x123c0d5849285df 0x98e131825f05de 0xb1c12d86e905bd 0x77c30084f302b2)) (q (w 0xf741e784210aee 0xbc616083410bc2 0x127425b80450951 0xef4210802505e2) (w 0xb0413183410bc2 0x18040ac825a804b 0xa3c25b40458842 0x86c0da8045093a))) (q (q (w 0xf74012827d033a 0x15dc2f081df077a 0x98c1a082c10842 0x1161298160804b) (w 0xb2412dc2410486 0x176412d42638596 0x98c26683ab052e 0x8c4025839b04b7)) (q (w 0x52621083810292 0x86425881fb01b1 0x2bc29481590442 0x80c025863d0b1e) (w 0xf9c0a484870956 0x9424584210352 0x77425e414983be 0x14fa0eec421095a)))))) (q (q (q (q (q (w 0x12c14586f104c6 0x10841c0824f0462 0xefc1ef83dd02aa 0xfec1a383490766) (w 0x7740a4857709ea 0x108416083230916 0x1b3c0da4149804a 0xef4210849b047a)) (q (w 0x55616086d307ba 0x8a0eec21b051d 0x77424940238256 0xeec1de81550046) (w 0x5241a086110da6 0x10cc34d40238582 0x2bc11085d901b2 0x94c17182890b22))) (q (q (w 0xa3c1cd849101b3 0x4ae118804b0c7a 0x8c245825f0926 0xdd40a3839e8293) (w 0x17b414686b90b3a 0x89c0da828b0c8e 0x1b4c1de83dd033a 0x8c0a483410c22)) (q (w 0x8e21082c1004a 0x961f3827f0949 0x37c1238665019d 0x9d4182830905c2) (w 0x18f41cd821b04a6 0xd641eb8231051e 0x120420882ea819f 0x19fc31f84a706ae)))) (q (q (q (w 0xb0424d84a3093e 0x3640e741478046 0x2cc25840d9897e 0x10cc22c82230cfe) (w 0x40408180df0036 0xe6c12980d902ce 0x374025863d051e 0x8c0a383e70462)) (q (w 0x9fc24e40d98582 0x129c1ab84e90822 0x127c118867f0c7e 0x36a0a3c2c10946) (w 0x51c095c12b01ba 0x162a06cc02301b2 0x157c18483a500f6 0x129c1778359060a))) (q (q (w 0x51e11884a3004a 0x12e4148825b0995 0x2c434241498462 0x156408184b101be) (w 0x94c0a48167019e 0x374025828f0736 0xf9c118863d028e 0x3640e482e9064a)) (q (w 0x160c27540b18046 0x1ec26b853b03ee 0x157c16383a505c2 0x129c1ac82b5060a) (w 0x8c416084a3004a 0x40c1eb815e804b 0x59c14283590b1a 0xe6c129849501b6))))) (q (q (q (q (w 0x9406e804b051e 0x2c417483e70462 0x96011832501b2 0x128c24f8439094d) (w 0x9420e82310256 0x95c22440b18046 0x59421f858d071a 0x8040ff864d01c6)) (q (w 0xe9401684d703f6 0xc142af830907ae 0x128c253827506b2 0x6c34240cf8462) (w 0x1564081828701be 0x18f4025828f0736 0x33c24a81670462 0x9405882e9083a))) (q (q (w 0x1662011c4930046 0x147c2e583290436 0x2c604681c2804b 0x33e31f840309a5) (w 0xbe1718231005e 0x10840e8825f025d 0xb1c2fa40d98046 0xbc2dd854081bf)) (q (w 0x173a017c63d019e 0x8c401780cf8092 0x37c33b402f81f2 0x364169802f0582) (w 0xb0a017c4910046 0x18f433d40d98532 0x1074162412b8462 0x1252097c0db0932)))) (q (q (q (w 0xbc09784910cfe 0xb040f986d2805f 0x101c1d28304828f 0x10840a3414986b2) (w 0x112419a858c828f 0x38c326843f02ca 0x9d42af8309005a 0x7ec1ac83d70462)) (q (w 0x902071c1490402 0x12520aac21f0092 0x55421440e381c6 0x9c4166837308da) (w 0x109c2af82ab052e 0x18f411880850ad6 0x4bc16980e282ab 0x8c017814701f2))) (q (q (w 0x4c017c4930047 0x38e0ff81068027 0x97c0ff80df0c59 0xb7a06fc0130582) (w 0x1c11d828b04f6 0xc4c2f083c10452 0x1084160839d0b8a 0x41e078836f079a)) (q (w 0x17a410580a102ad 0xe541cb82df01e2 0x2861b784210bc2 0x8ac10d85290915) (w 0xeec1de83190542 0xdbc07881070142 0xbc1e68647051a 0x108406f848f02fe))))))))) (q (q (q (q (q (q (q (q (w 0x190a050c0130582 0x28406fc06f0a5e 0x4be2f685e8820f 0x55e0bf81990ae9) (w 0xd1c18c809b0019 0xfec1ff85ab07ba 0xa341b780f102ae 0x1e4083848f079a)) (q (w 0xbc21080a100ee 0x18a04dc0130582 0x51425340638c1e 0x24e04984988143) (w 0xc9c01780e301f5 0x51606d81078136 0x1ec0b484030365 0x86409b85e903f6))) (q (q (w 0x59c13a8517016a 0x12c2488495015e 0x2be247817f03be 0x4de02585550205) (w 0x122c05785a30156 0x4c0178107028a 0x199c06d40af8136 0x3a2050c02f0142)) (q (w 0x10cc221803f0282 0x9d405a85590862 0x1fc248849502ce 0x199c020804b012e) (w 0x2bc03780a10916 0x26e01782ff0136 0xa32057c0f30161 0xc21940b1822e)))) (q (q (q (w 0x64201803f088a 0x3fc04b80290092 0x182001c08504ea 0x65c0844019811a) (w 0xa2c18980eb006a 0xa3416886b706de 0x191c0588535063e 0xecc18840298842)) (q (w 0xa41b783fb0b56 0x191c0588535051a 0xb04017831f0842 0x1262014c09b0026) (w 0xfe01482c10da2 0x444241816506c9 0x77c21f84450c02 0x5ec0a0810501ca))) (q (q (w 0x1014165803102e6 0x144433881b1035a 0x21401f80e303fe 0x3e4009802f05fe) (w 0xf340dd403f8136 0x123c35c8061838a 0x2c60f881ef0a6a 0xfc058861b091d)) (q (w 0xfe04d8013005e 0x124424a80030125 0x3bc030400385fe 0x13fc00c848e80c3) (w 0xa401f806f0006 0x3e400982c1005e 0xbd41fe40038136 0x168c0d083bf078a))))) (q (q (q (q (w 0x6241f882fc8033 0xa60cd81f70bce 0xc6c1a081510b91 0x180201fc2e70da6) (w 0xbc24580fb0aaa 0x24c210803e8127 0xc01781df0a2e 0x71c00c80130582)) (q (w 0xc00982c10352 0x25c00b80628033 0x65c03d8103004a 0x15d42f4816704ea) (w 0x123c0bf80db092a 0xb0401f848b0096 0x145c00c802f0006 0x33433740178026))) (q (q (w 0x12740bf812e804b 0x61c04f800c807f 0x9424783cd02fe 0x145c00b83f707e6) (w 0xbc001801305ce 0x170400640178032 0xf7c10285ed030e 0xfc1e6817f0232)) (q (w 0xbc00182e7093a 0x2ac06580cd026e 0x6400b86110b46 0x5e00180130582) (w 0x55c247401981be 0xfe009802f0a2e 0x5fc0df802900bd 0x123c05180f3079a)))) (q (q (q (w 0x12c04b807b09fe 0xfc30880a10916 0xb9c00b806f0032 0xbc00180130582) (w 0x13540a58108802f 0x6629a81190af6 0x123c18e80e30931 0x60400c800c8053)) (q (w 0xa200cc3b90306 0x51c17c80bf0a3a 0x1b2c00980c70cfa 0xc1738017063a) (w 0xf341e3403f805e 0x6417c83f50052 0xb9c18e86cb018e 0x6432d80288033))) (q (q (w 0x51c05f803f053e 0xbe433e86cb08c6 0x4c18e82e7018e 0xe0178003002e) (w 0x6f2009c0d708e9 0x6ba00bc5d904d2 0x1c403980130102 0x194c18c401982ea)) (q (w 0x2e4176402985ce 0x7ac0f18648805f 0x188401e85a8807f 0x17e0f686f2807b) (w 0xa92031c1ff080d 0x1b22037c297055a 0x974233408184b2 0x26e0ff84048127)))))) (q (q (q (q (q (w 0x1204fc1670bbd 0xa5414c82a10dc6 0xa5c1648616800b 0x1cc03882b90862) (w 0xd6418240a188ba 0x2c61d382a88147 0x168c17d831b06a9 0x147411380cd004a)) (q (w 0x152c17e40b985ce 0xa740ec40bf832e 0xf840f340db8c52 0x1a5c1ae856e81bf) (w 0x3a6038842881cb 0x3ae02480430255 0x34207dc34305ed 0x94c11140ff85ce))) (q (q (w 0x4161be82de8207 0xe3a083c17b0025 0x10c215411182c6 0xf411d412b8092) (w 0x115400a412f8c42 0x4de0a9837e802b 0x5a074c07301d1 0x6dc21a401784ce)) (q (w 0x70a0a2c17f0342 0x3c404c814782a6 0x18e40684099879a 0xf34173800b0297) (w 0x54403b814482a3 0xa741e381d903a6 0x5160bf82e7079a 0x4cc0a8c0770349)))) (q (q (q (w 0x3c408c80cb05f2 0x5160a2817f05ce 0x32c17c81330349 0x2c0a2814a82a7) (w 0x93a0a2c2e7079a 0xf1c14d81b501f6 0x8ec01d81c303ae 0xd1408c817f061a)) (q (w 0xdb41e682e70b8a 0x52e066800c81f7 0x1524006415781e6 0x55e079815702bf) (w 0xb9c0a280fb062a 0x3340af40fb879a 0x55c188415f801a 0x55e1e6814505ce))) (q (q (w 0x32c0a9829f05f5 0x159c2068207078e 0x34401d80990386 0x5fc173815f01e6) (w 0x3ec0ab83cd028a 0xa5c154409982ae 0x114c22c84470bde 0x6c0818287050a)) (q (w 0x59c29485b30736 0x26418d849481a3 0xba4068848a81f7 0x3ec04c822b063a) (w 0x32c0f881a481a3 0xa4078814681f7 0x3440bf83cd0232 0x105416e806a81e3))))) (q (q (q (q (w 0x6d4107837705b2 0x494098805105fa 0x3ec0d283e50266 0x36c15980f10196) (w 0x26418e817f0c52 0x61c03b800b0012 0xa2004c2e7079a 0x1460e981190b0e)) (q (w 0x158a004c08b0011 0x9341bf407787c6 0xf8408540db87ca 0x34079831901b6) (w 0x69409980bf004a 0xf3408981150196 0x26418d817f05ce 0x17aa05fc00901a2))) (q (q (w 0x3c41f2824b0172 0xb9c0bf83c70012 0x3342f540db879a 0x75c0d281c301f7) (w 0x34403b80db03a6 0xb9c0bf83c70012 0x52c0d24077879a 0xc2c079802903a6)) (q (w 0x34404c80bf00ee 0xb9c0bf83c70012 0x68203bc003079a 0xf1c03b853900a2) (w 0x3440bf82e7079a 0x7d40a7824e80a3 0x69203bc29b032e 0x161c1bd807701f6)))) (q (q (q (w 0xf3401480f10232 0x24068817f05ce 0xa1428f402980a2 0xabc245849508ce) (w 0xca424b83ef07d6 0xb9c0d282fd03be 0x146001822504a2 0x14203bc3cd015d)) (q (w 0x1dc006831d019a 0x26418d800902fe 0x2be065863080a3 0x2fe1bf820700ed) (w 0x89405786b900a1 0x45c05f405185ce 0x23407840bf82fe 0x340798319017e))) (q (q (w 0xc6c1e6805100f2 0x92400480d10132 0x1461738225015e 0x2be12780df026d) (w 0xc24c8593092d 0x5fc0fb80af06ee 0xc641ab80510636 0x34417383cd01e6)) (q (w 0x2660bf80770132 0x6941a781ef0051 0x1e406680250172 0xb9c0288099001a) (w 0x1592004c00902fe 0x99416e860d041e 0x8407983cd057e 0x189400482e705fa))))))) (q (q (q (q (q (q (w 0x34046824f036a 0x81c0c280768043 0xde401083510232 0x3cc17383cd0632) (w 0x462010c00d049e 0x17fc35d80c30176 0x13b2012c3cd063a 0x240da80250392)) (q (w 0x3401080f30076 0x9c4156850e8043 0x1024203813d070a 0xf4428c825d0432) (w 0xfa012c1e90a12 0x146c2b8835f062e 0x974272402987a2 0xf4428483eb0cba))) (q (q (w 0x9c41e883ed055a 0x1aca01dc593099e 0x18542714051875e 0x4741f540778b1e) (w 0x8fa04cc1eb0432 0x9d4135833d0442 0x95c31b40af88b6 0x10aa040c0810afe)) (q (w 0x13f4057826b004e 0xaac15282970532 0x112c324847b0ade 0x15ba013c44d04e6) (w 0x8a057c4cf0286 0x12c075402385fe 0x107c1f082788173 0x2fe089820c8177)))) (q (q (q (w 0x32e1e982ad07d9 0x3360e681cb0359 0x34613582690add 0xc22011c023092d) (w 0x90206dc13f0286 0x90a06fc2430206 0x11fc224812b025a 0x912075c36708fa)) (q (w 0xa8a078c21d062e 0x1482079c5090126 0x44207dc1190696 0x1bac1f541038666) (w 0x14b2085c2870662 0x10ac0c7411184b2 0x14602880888227 0x41a044c36b0d39))) (q (q (w 0x7942d7410782fa 0x6bc09f80e0823b 0x1232070c17509ba 0xc26440c5818a) (w 0x4860908194825b 0x1462099c1ed0546 0x9a09bc1910752 0x542013c543045a)) (q (w 0x41c0d8413d8306 0xddc2fb4107835a 0x16c10880a68287 0x1940938054814f) (w 0x64333405580d2 0x2140d780d70896 0x111c073401982ea 0x7b436183ea80cb))))) (q (q (q (q (w 0x5d402f801880d3 0x17e2d0848c8033 0x35e0248073012d 0x912073c0cb0599) (w 0x1232093c111050e 0x70424641458346 0x1e603c848c828f 0x12320a5c1c50919)) (q (w 0x31c246414f82fe 0x546298848c818f 0x12320a9c5390919 0x161424641578aae) (w 0x7e00f848c82bf 0x12320b1c4ff0919 0x67c2464169834e 0x5d6347848c82e7))) (q (q (w 0x12320bec5890919 0x184246417f89ee 0x26004848c80c3 0x65209ec13d0919) (w 0x1cc29540ad815a 0xa8c06580928303 0xee40a240938a12 0x2cc12e833c8307)) (q (w 0x43e08786830d16 0x17e20c2c1e9026d 0xf440134187883e 0x8241e78418804f) (w 0x46c293833302ca 0xf6410086488237 0xd6432f857d07d2 0x520b2c3d10a4e)))) (q (q (q (w 0x9ba00ac45f02c2 0x34606883610596 0x62618886e10629 0x1512063c0c70915) (w 0xc3c188822b01aa 0x9c40f0418f810a 0x65e1d4853d00c6 0x53c02f80bf0071)) (q (w 0x5d402d86b08073 0x1a6416b820f0152 0xf2c200814f0352 0x74062817080b7) (w 0x154c20f82db0502 0xb5c1e581190b36 0x93c04e805c803b 0x17608a82bf0576))) (q (q (w 0x27608b82b1014d 0xb5c04e805d0039 0x25a00ec00d041e 0x122c0258513000a) (w 0x3c00e8079018a 0x124c046808b001a 0x1562002c05b00f6 0x1b6c1b4800f8282)) (q (w 0x59c08d86a3013e 0x124424b84950656 0x2417f83cb0802 0x122c14882d70112) (w 0x16002820f00c2 0x14c033850102a1 0x75405282d5049e 0x81435c808d0016)))))) (q (q (q (q (q (w 0x48c376401d80b2 0x15401981bf02e6 0x1c0a7801d0496 0x1e02c86b9011a) (w 0x7614981490929 0x1c092813100cd 0x12642498059003a 0x160400286b903ee)) (q (w 0x1562003c08d029e 0x124c01184cf042a 0x122c05482c70932 0x6e407680d5006e) (w 0x53c0468581000e 0x58c0b44007800a 0x6e428280f7017e 0xe42df8182803b))) (q (q (w 0x74045800d02c6 0xf9c07c8509056e 0x22c062800c803b 0x3403681f48067) (w 0x58c062815302fe 0x53c0198147076e 0x2fc0b1817e8067 0xde0a381b901ee)) (q (w 0xa4c03581590039 0x60c00f841703be 0x57c02f84950072 0x22c006816502c6) (w 0x122c0a78493006e 0xea00ec3e70066 0x2ac2d280fd042a 0x58c02f814503be)))) (q (q (q (w 0x124404580d5001a 0xbfc004817d021a 0xf9c019848b003a 0x1424c8007029e) (w 0x7e0018496803b 0x58c0ab401d803a 0x1c0a7801d0006 0x9c10982a2800f)) (q (w 0x7626780af0b72 0x85c01f800f080d 0x7416580930426 0x52c245804b01e2) (w 0x124c00484910672 0x1424c83d1000e 0xa410984ce801f 0x12440078571013e))) (q (q (w 0x52c24584930012 0x1c002849907a2 0xcdc08885b68013 0xd8401f8092801f) (w 0xf4420384cf06c6 0x2d406c842a803b 0x8540fd86490896 0xce4007801d0402)) (q (w 0x1422007c3d10512 0x7400a821300de 0x3c118808101a2 0x52c245800902ca) (w 0x7c00380050932 0x84c232857e800b 0xa0c16f8105056e 0x261e48188800f))))) (q (q (q (q (w 0x342007c3d10275 0x5b42454015846a 0x9e0b7848a803b 0x122a014c31d0915) (w 0x5ac2454033863e 0xe6027848a806f 0x122a01dc04d0915 0x30c245403f81de)) (q (w 0x13e064848a809b 0x3d2029c1090915 0x143202ac14d01f2 0x2dc217405983d2) (w 0x5ec0a0819680b7 0x120a02ec1ad0362 0xaf403b8297046e 0x58202fc63d0462))) (q (q (w 0xce402e40618d0e 0x1761e881ff00c6 0xc411880d70b61 0x136026805280cf) (w 0x462015c02b01a5 0x37a013c027006e 0xc04292403788b2 0x14e1d58085084e)) (q (w 0x5e433c802d01a5 0x2cc3288057012e 0x152202bc5510096 0x13e01482e7009e) (w 0xdca035c1410d21 0x794060406d84aa 0xaa413682a680ef 0x40c1b4838680f3)))) (q (q (q (w 0xfc01480fe80f7 0x90c00b805e8113 0x8c405c85d7019e 0x6042f8408b85c6) (w 0x23626683af052e 0x174a049c1410c99 0x9c13b409d8792 0xb5c2a98597013a)) (q (w 0x2ec019836b0792 0x5642cf4027883e 0xd5204ec389070e 0xe2c03d409f84c2) (w 0xfbc03682a680f7 0xe9c1e9851f0db6 0x59c0f585270666 0x29634b80e680db))) (q (q (w 0x4602380110c85 0x4c04382130149 0x7f423081f902ce 0x402009c08500da) (w 0x7f400985950472 0x59c008808500da 0x59c0368011020e 0xf402a4013810a)) (q (w 0x11e25a803d8b52 0x3601d80390019 0x2b201cc02905f1 0x6c111403b83da) (w 0xe6173803880ab 0xb9c01f80290621 0x21e2f7803680db 0x81a052c141060d)))))))) (q (q (q (q (q (q (w 0x29e0c383710252 0xdca054c0030989 0xaac1428287052e 0x4fc0338243084e) (w 0x17f403880950a4a 0xe6a033c15b010a 0x10aa056c22d050a 0x912057c4410272)) (q (w 0xae41eb812b0706 0x115c22e844b00aa 0xccc0f481db001e 0x130a02ac3310656) (w 0x2ac02a84c70072 0x654194832b02f2 0x7a40c280590322 0x4fc33a405580ee))) (q (q (w 0x2bc225815d0ab2 0x199c020809700fe 0x154025803b8076 0xdcc266405580ee) (w 0xeb41d7822f0146 0x1640c8833100de 0x28e11881e9030a 0xda02ac01f00aa)) (q (w 0x122412040378122 0x49c032c06508be 0x42c0508508816b 0x2de1e881e903b6) (w 0x119c11682850485 0xcc403d40b981e2 0x2d403283d5050e 0x11a2032c0ad0096)))) (q (q (q (w 0xf4c15c80b90256 0xcac2b8821d0d42 0x126203dc1e90bca 0x15602a801f016e) (w 0xca424980390921 0xea4055857107d6 0x2ae0f48191032a 0xa6c07d801d0099)) (q (w 0xddc01a800b0042 0x1b404480090d76 0xf24173804f0052 0x2ac00f4009807e) (w 0x1004033848e8017 0x2403d8490803b 0x2c038801d0926 0xea004c01f00aa))) (q (q (w 0xb92005c04b00ee 0x32c15383b10bde 0x62c03283d3052e 0x12c2d98661031a) (w 0x2c0b3807100e6 0x7c02a84010012 0xd6c31384668013 0x157c05880cb0bba)) (q (w 0x2e11884d30a26 0xda00ec091010d 0x1ec05182cf00e6 0x18f40f4800b0106) (w 0x1254004801f0462 0x47423d810e8013 0x199c0288019059e 0x1fc05784768017))))) (q (q (q (q (w 0x25c02b825d067a 0x10402c86af030a 0x164a00cc00b0096 0x4cc2b484fd01b6) (w 0x8c400a86870102 0xebc015401580ee 0x3c099805a8043 0x14241e8851904ba)) (q (w 0x1954079400f83d2 0x1a404783af02ee 0x7ec00780a10d26 0x7a4284825d004a) (w 0x241c083d10a32 0x9c24c800f803e 0x142a012c0090926 0x17ea010c0b30042))) (q (q (w 0x107c1b5869f008e 0x1c424980210932 0x7a4005801900e6 0x7c00780250096) (w 0x12ea005c0090702 0x54011400f8006 0x90c1658044802b 0x23c04a84d30482)) (q (w 0x8c41c08687002a 0x115c02180de802b 0x6621d843d084a 0xc1c289802d0125) (w 0x64c1d683af060a 0x382010c231017a 0x13e428380d7023e 0x9603b863d010a)))) (q (q (q (w 0xeb41828093060d 0x6c0ca819303da 0x8c400080490482 0x48409b400180ee) (w 0x400c802103da 0x8c403b80250116 0x541c080230c7a 0xa5c03a80ea8003)) (q (w 0x109c269855f01b6 0x8c404285fd00a6 0x29407540198c7a 0x157c1d5829704e2) (w 0x18f411884d30a26 0x7407486228037 0x1cc00c801b0106 0x8c41c080150002))) (q (q (w 0x182000c00b0012 0x5c14782530702 0x8a00ac2310736 0x2341b9806f00b2) (w 0xe6c00b828f04a6 0x7200cc0150462 0x6c00c807300be 0xe6c00b8253002a)) (q (w 0x2c0008231051e 0xf2000c0090702 0xc6c1458143014e 0x1252004c41f025e) (w 0x2e24c8493004e 0xd7406680310225 0x5dc338807d0362 0x2140ff809b0c02)))))) (q (q (q (q (q (w 0xbea008c1670022 0xf9c0148039013e 0x5600080c7003e 0x5e23c85730361) (w 0x6c40bd823300d5 0x18c30284790132 0x2141e882d303fe 0x640aa800a8033)) (q (w 0x3404e401b803e 0xca409a8357027a 0xa401c818f002a 0x126424983c905ce) (w 0x64063815507ce 0x6c000801f0702 0x4e0088012801b 0x126200ac0dd0925))) (q (q (w 0x5418d80e30012 0x3400f8013092a 0x36334851e8013 0x12004c009091d) (w 0x1600480018002 0xe00280030981 0x26c23c86a700b9 0x1242004c08503fe)) (q (w 0xcc0714015800a 0x6c433883030152 0x3c04281ff080a 0x2600480148037) (w 0x400d401d891e 0x76000801c8037 0xbc214401b8036 0xd940f0847d0676)))) (q (q (q (w 0x5041d6817b0a1e 0x5dc0d8826d0062 0x19c404d862b0c0a 0x2140d581ff00fa) (w 0x7400a8001001e 0x425c40158036 0x2600a812d0012 0xb4c007c001001d)) (q (w 0x241ae840a802b 0x16c4197802e8037 0xd7c1d6817b0d22 0x26c30281b10062) (w 0x54042867102ee 0xc004801b00fa 0x3c004801103fe 0x32007c0190007))) (q (q (w 0xb2434081e3000e 0x133c072835f058e 0x7fc00781670b26 0xf9c00483810846) (w 0x424784010006 0x424781550007 0x260018498800f 0x18b4143868906e5)) (q (w 0x85c109838f0db6 0x1e4233400d8006 0xfbc10e83a707a6 0xcac00685370ae2) (w 0x1c00f84910016 0x123c0028003010a 0x7dc00b40038002 0xf2420784150776))))) (q (w 0x37416b849306d6 0x123c001841f010a 0x1624a80010012 0x7c0018013091d) (w 0x1000a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2739385 : (runProg 5 (evenMask 217) (s2739385,get4 s2739385 0) p2739385).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h12 h16 h28 h32 h44 h52 h58 h59 h64 h78 h79 h96 h106 h108 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u72 := (R (R (R Z3896 u8 8) u14 14) u78 78)
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u112 := (R (R (R Z3952 u14 14) u48 48) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u107 := (R u112 (R u108 (R u106 Z2250 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2260 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2261 106) 108) 112)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u36 := (R (R (R Z3949 u14 14) u78 78) u100 100)
  have u43 := (R (R (R Z3951 u14 14) u78 78) u107 107)
  have good : Claims4 f s2739385 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 Z1562 32),Z3211,(R u1 Z3 1)⟩,⟨(R u12 Z520 12),(R u101 Z2000 101),Z3823,(R u12 Z520 12)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2610,(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1268 121),Z2859,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z67 65),(R u36 Z1728 36),(R u112 Z3304 112),(R u65 Z67 65)⟩,⟨(R u79 Z768 79),(R (R u106 Z2168 106) u122 122),Z4027,(R u79 Z768 79)⟩,⟨(R u21 Z1083 21),Z2686,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R Z1337 u122 122),Z2910,(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩,⟨⟨(R u12 Z149 12),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3501,(R u12 Z149 12)⟩,⟨Z921,(R u112 (R u106 Z2367 106) 112),Z4146,Z921⟩,⟨(R u21 Z1142 21),Z2790,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1392,(R u121 Z2942 121),Z1392,Z1392⟩⟩,⟨⟨(R u79 Z346 79),(R u101 Z1937 101),Z3668,(R u79 Z346 79)⟩,⟨Z956,Z2488,Z956,Z956⟩,⟨(R u32 Z1193 32),Z2823,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u32 Z1501 32),(R u121 Z3143 121),(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u79 Z1595 79),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u65 Z21 65)⟩,⟨(R u43 Z532 43),(R (R Z2035 u8 8) u48 48),Z3868,(R u43 Z532 43)⟩,⟨Z1038,(R (R (R Z2619 u52 52) u59 59) u179 179),Z1038,Z1038⟩,⟨Z1293,(R (R (R Z2881 u52 52) u64 64) u184 184),Z1293,Z1293⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1761 u97 97) u100 100),Z3319,(R u1 Z91 1)⟩,⟨(R (R u79 Z775 79) u80 80),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z4034,(R (R u79 Z775 79) u80 80)⟩,⟨(R u85 Z1106 85),Z2753,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1341,(R u57 Z2925 57),Z1341,Z1341⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u101 Z1889 101),Z3519,(R u36 (R u12 Z156 12) 36)⟩,⟨Z925,(R u43 Z2394 43),Z4163,Z925⟩,⟨(R u85 Z1157 85),Z2794,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R u121 Z3036 121),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R u37 Z1960 37),Z3745,(R (R u72 Z404 72) u80 80)⟩,⟨(R Z962 u17 17),Z2541,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u72 Z1214 72),(R Z2832 u53 53),(R u72 Z1214 72),(R u72 Z1214 72)⟩,⟨(R u32 Z1513 32),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u79 Z1599 79),Z3259,(R u1 Z37 1)⟩,⟨(R u12 Z567 12),(R u112 (R u72 Z2052 72) 112),(R (R Z3953 u14 14) u78 78),(R u12 Z567 12)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2642,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2888,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z104 1),(R u43 (R u36 Z1773 36) 43),Z3325,(R u1 Z104 1)⟩,⟨Z897,(R u101 Z2311 101),Z4048,Z897⟩,⟨(R u85 Z1110 85),Z2767,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1905,Z3613,(R (R Z191 u76 76) u100 100)⟩,⟨(R Z932 u81 81),(R u112 (R u79 Z2412 79) 112),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u85 Z1168 85),Z2798,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u85 Z1481 85),(R u57 Z3106 57),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨(R u12 Z462 12),(R u37 Z1972 37),Z3756,(R u12 Z462 12)⟩,⟨Z980,(R (R (R Z2565 u52 52) u58 58) u178 178),Z980,Z980⟩,⟨(R Z1230 u96 96),Z2840,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z1544,Z3186,Z1544,Z1544⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z3263,(R u1 Z44 1)⟩,⟨(R u79 Z656 79),(R u57 (R u43 Z2080 43) 57),(R (R Z3960 u14 14) u78 78),(R u79 Z656 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2646,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1326,Z2901,Z1326,Z1326⟩⟩,⟨⟨(R u65 Z128 65),Z1810,Z3417,(R u65 Z128 65)⟩,⟨Z902,(R (R (R Z2351 u14 14) u42 42) u48 48),Z4061,Z902⟩,⟨(R u21 Z1130 21),Z2771,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1388,(R u121 Z2938 121),Z1388,Z1388⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R u37 Z1910 37),Z3641,(R u79 (R u72 Z331 72) 79)⟩,⟨Z943,(R u79 Z2428 79),Z943,Z943⟩,⟨Z1182,Z2811,Z1182,Z1182⟩,⟨(R u85 Z1490 85),(R u57 Z3118 57),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨(R u106 Z505 106),(R u101 Z1987 101),Z3816,(R u106 Z505 106)⟩,⟨Z989,(R Z2589 u122 122),Z989,Z989⟩,⟨(R u57 Z1245 57),Z2850,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u32 Z1554 32),(R Z3205 u122 122),(R u32 Z1554 32),(R u32 Z1554 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1571,Z3231,(R u1 Z9 1)⟩,⟨(R u43 (R u12 Z521 12) 43),Z2011,Z3825,(R u43 (R u12 Z521 12) 43)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2613,(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1271 121),Z2862,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1737 u33 33) u42 42),(R (R Z3312 u96 96) u124 124),(R u65 Z69 65)⟩,⟨(R (R u79 Z771 79) u80 80),(R u43 Z2188 43),Z4030,(R (R u79 Z771 79) u80 80)⟩,⟨(R u85 Z1103 85),(R (R Z2697 u100 100) u124 124),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R Z1338 u122 122),Z2911,(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3505,(R u36 (R u12 Z150 12) 36)⟩,⟨Z922,(R u112 Z2369 112),Z4147,Z922⟩,⟨(R u21 Z1144 21),Z2791,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1393,(R u121 Z2943 121),Z1393,Z1393⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R u101 Z1941 101),Z3670,(R (R u72 Z400 72) u80 80)⟩,⟨(R Z957 u17 17),(R u57 Z2490 57),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1195,Z2824,Z1195,Z1195⟩,⟨(R u32 Z1504 32),(R u121 Z3144 121),(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u79 Z1596 79),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z25 65)⟩,⟨(R u79 Z550 79),(R u112 Z2045 112),(R (R Z3943 u14 14) u78 78),(R u79 Z550 79)⟩,⟨Z1039,Z2627,Z1039,Z1039⟩,⟨Z1296,(R (R Z2882 u52 52) u184 184),Z1296,Z1296⟩⟩,⟨⟨(R u1 Z92 1),Z1765,Z3321,(R u1 Z92 1)⟩,⟨Z883,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z4042,Z883⟩,⟨(R u85 Z1107 85),Z2764,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u57 Z2926 57),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u101 Z1891 101),Z3521,(R u36 (R u12 Z161 12) 36)⟩,⟨Z927,(R u43 Z2399 43),Z4164,Z927⟩,⟨(R u85 Z1159 85),Z2795,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u21 Z1449 21),(R u121 Z3038 121),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),(R u37 Z1961 37),Z3747,(R (R u72 Z405 72) u80 80)⟩,⟨Z969,(R (R (R Z2562 u52 52) u58 58) u178 178),Z969,Z969⟩,⟨Z1215,Z2837,Z1215,Z1215⟩,⟨(R u32 Z1515 32),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 (R u16 Z1609 16) 32),Z3260,(R u1 Z38 1)⟩,⟨(R u16 (R u12 Z570 12) 16),(R u112 (R u72 Z2057 72) 112),(R (R Z3954 u14 14) u78 78),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u85 Z1060 85),Z2643,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2895,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z117 65),(R u43 (R u36 Z1774 36) 43),Z3327,(R u65 Z117 65)⟩,⟨Z898,(R u101 Z2322 101),Z4049,Z898⟩,⟨(R u85 Z1111 85),Z2768,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1368,(R u121 Z2935 121),Z1368,Z1368⟩⟩,⟨⟨(R u72 Z289 72),(R u37 Z1906 37),Z3632,(R u72 Z289 72)⟩,⟨(R Z934 u81 81),(R u112 Z2416 112),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u85 Z1170 85),(R Z2802 u117 117),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u85 Z1482 85),(R u57 Z3111 57),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨(R u12 Z473 12),(R u37 Z1974 37),Z3774,(R u12 Z473 12)⟩,⟨Z982,(R (R (R Z2567 u52 52) u58 58) u178 178),Z982,Z982⟩,⟨Z1235,Z2841,Z1235,Z1235⟩,⟨(R (R Z1547 u78 78) u96 96),Z3188,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1712,Z3292,(R u1 Z45 1)⟩,⟨(R u79 Z660 79),(R u121 (R u106 Z2096 106) 121),Z4017,(R u79 Z660 79)⟩,⟨Z1076,Z2674,Z1076,Z1076⟩,⟨Z1328,Z2906,Z1328,Z1328⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1813 u97 97) u100 100) u107 107),Z3488,(R u65 Z129 65)⟩,⟨Z903,(R u112 (R u106 Z2356 106) 112),Z4063,Z903⟩,⟨(R u21 Z1131 21),Z2772,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1389,(R u121 Z2939 121),Z1389,Z1389⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R u37 Z1911 37),Z3661,(R u79 (R u72 Z334 72) 79)⟩,⟨Z944,(R u112 Z2475 112),Z944,Z944⟩,⟨(R u32 Z1187 32),Z2812,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u85 Z1493 85),(R u121 Z3132 121),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨Z512,(R u101 Z1995 101),Z3817,Z512⟩,⟨Z992,(R Z2591 u122 122),Z992,Z992⟩,⟨(R u57 Z1248 57),Z2851,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u32 Z1557 32),(R Z3207 u122 122),(R u32 Z1557 32),(R u32 Z1557 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u79 Z1591 79),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u43 (R u12 Z522 12) 43),(R u36 Z2017 36),Z3854,(R u43 (R u12 Z522 12) 43)⟩,⟨Z1030,(R (R (R Z2615 u52 52) u59 59) u179 179),Z1030,Z1030⟩,⟨(R u121 Z1274 121),Z2863,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z71 65),(R u106 Z1755 106),Z3317,(R u65 Z71 65)⟩,⟨(R (R u79 Z772 79) u80 80),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z4032,(R (R u79 Z772 79) u80 80)⟩,⟨(R u85 Z1104 85),(R (R Z2698 u100 100) u124 124),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R Z1339 u122 122),(R u57 Z2923 57),(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3506,(R u36 Z151 36)⟩,⟨Z923,(R u106 Z2372 106),Z4152,Z923⟩,⟨(R Z1154 u151 151),Z2792,(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨Z1422,(R u121 Z2944 121),Z1422,Z1422⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z1957,Z3689,(R (R u72 Z401 72) u80 80)⟩,⟨(R Z959 u17 17),(R (R (R Z2511 u17 17) u33 33) u53 53),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u32 Z1197 32),(R Z2829 u53 53),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1507,(R Z3155 u117 117),Z1507,Z1507⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1597,Z3252,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u79 Z555 79),(R u112 (R u72 Z2046 72) 112),(R (R Z3944 u14 14) u78 78),(R u79 Z555 79)⟩,⟨Z1040,Z2639,Z1040,Z1040⟩,⟨Z1305,(R (R (R Z2884 u52 52) u64 64) u184 184),Z1305,Z1305⟩⟩,⟨⟨(R u1 Z102 1),(R u43 (R u36 Z1770 36) 43),Z3322,(R u1 Z102 1)⟩,⟨Z894,(R u37 Z2278 37),Z4043,Z894⟩,⟨(R u85 Z1108 85),Z2765,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u57 Z2927 57),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u72 Z173 72),(R u101 Z1895 101),Z3524,(R u72 Z173 72)⟩,⟨Z929,(R (R Z2406 u15 15) u48 48),Z929,Z929⟩,⟨(R u85 Z1166 85),Z2796,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u21 Z1452 21),(R u121 Z3040 121),(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩,⟨⟨Z455,(R u37 Z1969 37),Z3752,Z455⟩,⟨Z970,(R (R (R Z2563 u52 52) u58 58) u178 178),Z970,Z970⟩,⟨(R u72 Z1220 72),Z2838,(R u72 Z1220 72),(R u72 Z1220 72)⟩,⟨Z1518,(R (R (R Z3181 u58 58) u64 64) u190 190),Z1518,Z1518⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 (R u16 Z1614 16) 32),Z3261,(R u1 Z39 1)⟩,⟨(R u16 (R u12 Z576 12) 16),Z2064,(R (R Z3957 u14 14) u78 78),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u85 Z1062 85),Z2644,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2897,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z118 65),(R u43 Z1782 43),Z3328,(R u65 Z118 65)⟩,⟨Z899,Z2325,Z4057,Z899⟩,⟨(R u85 Z1112 85),Z2769,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1373,(R u121 Z2936 121),Z1373,Z1373⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u37 Z1907 37),Z3635,(R (R Z298 u69 69) u78 78)⟩,⟨Z936,(R u112 (R u79 Z2417 79) 112),Z936,Z936⟩,⟨(R u85 Z1171 85),(R Z2803 u117 117),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u85 Z1487 85),(R u57 Z3112 57),(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),(R Z1983 u167 167),Z3810,(R (R Z484 u14 14) u42 42)⟩,⟨(R Z983 u81 81),Z2586,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u57 Z1239 57),Z2842,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z1550 u78 78) u96 96),Z3193,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u36 Z1724 36),(R u112 Z3293 112),(R u65 Z62 65)⟩,⟨(R (R Z669 u69 69) u78 78),(R u121 (R u106 Z2100 106) 121),Z4018,(R (R Z669 u69 69) u78 78)⟩,⟨(R u21 Z1080 21),Z2677,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1331,Z2907,Z1331,Z1331⟩⟩,⟨⟨(R u65 Z130 65),(R u36 Z1825 36),Z3495,(R u65 Z130 65)⟩,⟨(R Z906 u17 17),(R u112 Z2358 112),Z4141,(R Z906 u17 17)⟩,⟨(R u21 Z1133 21),(R Z2776 u53 53),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1390,(R u121 Z2940 121),Z1390,Z1390⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),(R u37 Z1913 37),Z3663,(R u79 (R u72 Z335 72) 79)⟩,⟨Z945,(R u112 (R u108 Z2478 108) 112),Z945,Z945⟩,⟨Z1189,Z2814,Z1189,Z1189⟩,⟨Z1496,(R u121 Z3137 121),Z1496,Z1496⟩⟩,⟨⟨(R u12 Z515 12),(R u101 Z1996 101),Z3820,(R u12 Z515 12)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z2592 u122 122),(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1251 57),(R Z2855 u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u32 Z1558 32),(R Z3209 u122 122),(R u32 Z1558 32),(R u32 Z1558 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1592,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u65 Z19 65)⟩,⟨(R u43 Z528 43),(R u36 Z2023 36),Z3866,(R u43 Z528 43)⟩,⟨Z1036,(R (R (R Z2618 u52 52) u59 59) u179 179),Z1036,Z1036⟩,⟨(R u121 Z1277 121),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u1 Z90 1),(R u106 Z1758 106),Z3318,(R u1 Z90 1)⟩,⟨(R (R u79 Z774 79) u80 80),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z4033,(R (R u79 Z774 79) u80 80)⟩,⟨(R u85 Z1105 85),(R (R Z2699 u100 100) u124 124),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R Z1340 u122 122),(R u57 Z2924 57),(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨(R u12 Z155 12),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3517,(R u12 Z155 12)⟩,⟨Z924,Z2382,Z4153,Z924⟩,⟨(R u85 Z1156 85),Z2793,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R u121 Z2945 121) u122 122),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R u37 Z1959 37),Z3742,(R (R u72 Z403 72) u80 80)⟩,⟨(R Z960 u17 17),(R u121 Z2516 121),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u32 Z1200 32),(R Z2830 u53 53),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u32 Z1511 32),Z3158,(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩⟩,⟨⟨⟨Z35,(R u79 Z1598 79),Z3258,Z35⟩,⟨(R u16 (R u12 Z566 12) 16),(R u112 Z2051 112),(R (R Z3945 u14 14) u78 78),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u21 Z1046 21),Z2641,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2885 u52 52) u64 64) u184 184),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z103 1),(R u36 Z1771 36),Z3323,(R u1 Z103 1)⟩,⟨Z896,(R u37 Z2284 37),Z4046,Z896⟩,⟨(R u85 Z1109 85),Z2766,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u57 Z2928 57),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u72 Z179 72),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3525,(R u72 Z179 72)⟩,⟨(R Z930 u81 81),(R u112 Z2411 112),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u85 Z1167 85),Z2797,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u85 Z1475 85),Z3105,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z459,(R u37 Z1971 37),Z3755,Z459⟩,⟨Z971,(R (R Z2564 u52 52) u178 178),Z971,Z971⟩,⟨Z1221,Z2839,Z1221,Z1221⟩,⟨Z1533,(R (R (R Z3184 u58 58) u64 64) u190 190),Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 (R u16 Z1620 16) 32),Z3262,(R u1 Z43 1)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u57 (R u43 Z2076 43) 57),(R (R Z3959 u14 14) u78 78),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1066 85),Z2645,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1325,Z2898,Z1325,Z1325⟩⟩,⟨⟨(R u65 Z126 65),(R u43 Z1785 43),Z3385,(R u65 Z126 65)⟩,⟨Z901,Z2329,Z4058,Z901⟩,⟨Z1129,Z2770,Z1129,Z1129⟩,⟨Z1375,(R u121 Z2937 121),Z1375,Z1375⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u15 15),(R u37 Z1908 37),Z3639,(R (R (R Z322 u5 5) u8 8) u15 15)⟩,⟨Z941,(R u112 (R u79 Z2418 79) 112),Z941,Z941⟩,⟨Z1180,Z2806,Z1180,Z1180⟩,⟨(R u85 Z1488 85),(R u57 Z3117 57),(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨(R u106 Z495 106),(R u101 Z1985 101),Z3813,(R u106 Z495 106)⟩,⟨(R Z985 u81 81),(R Z2588 u122 122),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u57 Z1242 57),Z2849,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1553,Z3199,Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u36 Z1725 36),(R u112 Z3298 112),(R u65 Z64 65)⟩,⟨(R u79 Z761 79),(R u106 Z2152 106),Z4026,(R u79 Z761 79)⟩,⟨(R u21 Z1081 21),Z2680,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R Z1336 u122 122),Z2909,(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩,⟨⟨Z141,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z3500,Z141⟩,⟨Z920,(R u112 (R u106 Z2366 106) 112),Z4144,Z920⟩,⟨(R u21 Z1140 21),(R Z2778 u53 53),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1391,(R u121 Z2941 121),Z1391,Z1391⟩⟩,⟨⟨(R u79 Z343 79),(R u101 Z1934 101),Z3665,(R u79 Z343 79)⟩,⟨Z946,(R u112 (R Z2485 u80 80) 112),Z946,Z946⟩,⟨(R u32 Z1191 32),Z2815,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1500,(R u121 Z3138 121),Z1500,Z1500⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R u101 Z1998 101),Z3821,(R u43 (R u12 Z516 12) 43)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2594,(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1265 121),(R Z2856 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u32 Z1560 32),(R Z3210 u122 122),(R u32 Z1560 32),(R u32 Z1560 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2739385 ok2739385)
