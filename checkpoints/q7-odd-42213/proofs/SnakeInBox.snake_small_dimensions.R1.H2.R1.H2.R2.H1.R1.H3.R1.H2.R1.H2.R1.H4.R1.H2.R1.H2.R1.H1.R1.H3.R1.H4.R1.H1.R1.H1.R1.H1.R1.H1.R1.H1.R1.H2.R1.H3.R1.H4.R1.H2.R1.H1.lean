import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s2753067 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1572928) (lf 57349) (lf 57349)) (lf 4094009381) (lf 14966972615) (lf 16040960209)) (node (lf 918828891648401540) (lf 1532083) (lf 9076798002144061571222) (lf 68727732019261)) (node (lf 1543675913) (lf 35738221977645) (lf 12913288357932669026382) (lf 3178773)) (node (lf 29140078370853) (lf 9445602264933595480224) (lf 61029808136231) (lf 3178833))) (node (node (node (lf 2508919334607006007301) (lf 2080894) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 7449485359) (lf 15101206673) (lf 811091)) (node (lf 7674638256168252850312) (lf 828761849185206420) (lf 6376087635) (lf 69826438225983)) (node (lf 12684845197) (lf 12953559213) (lf 17114587351) (lf 3162407)) (node (lf 99517413499013) (lf 56630687948871) (lf 66527500754985) (lf 3318163))) (node (node (node (lf 4764917767) (lf 136354475212896) (lf 4764917767) (lf 4764917767)) (lf 35737416622097) (lf 1744981) (lf 16712130791)) (node (lf 14161207443) (lf 1107989974287171734) (lf 53332555767885) (lf 17249067261)) (node (lf 12819112087) (lf 12953575611) (lf 9445746397715736690848) (lf 3326257)) (node (lf 11745419399) (lf 1794253) (lf 1639378441399468108) (lf 3219847))) (node (node (lf 2751537157) (lf 106114751766673) (lf 990910679573102740) (lf 1153058409375531192)) (node (lf 14295408773) (lf 4228341787) (lf 139103322218701) (lf 17248821441)) (node (lf 4362346513) (lf 1581121) (lf 486445941139456068) (lf 3178821)) (node (lf 8560081976655523119240) (lf 13758931085) (lf 61029808201775) (lf 117659019165736)))) (node (node (node (node (lf 1106053) (lf 125357211287616) (lf 1106053) (lf 1106053)) (lf 11879686309) (lf 14966972559) (lf 17248919785)) (node (lf 11745239183) (lf 33538661834789) (lf 123709622509781) (lf 68727664902204)) (node (lf 1476558856) (lf 11658630518499585720364) (lf 15101321435) (lf 3277079)) (node (lf 55528088969221) (lf 55531042086981) (lf 495453140528185382) (lf 3293521))) (node (node (node (lf 13221568645) (lf 126458065109076) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 6107603027) (lf 2056439)) (node (lf 3422724115) (lf 12416606359) (lf 14832853203) (lf 69826371108926)) (node (lf 14832279693) (lf 139100905971885) (lf 53332690051153) (lf 3309863)) (node (lf 810742502202318980) (lf 127008023109831) (lf 128108608659625) (lf 3195245))) (node (node (node (lf 11208302727) (lf 136354743648356) (lf 11208302727) (lf 11208302727)) (lf 35737416572945) (lf 50583239802900) (lf 17114783959)) (node (lf 3556941843) (lf 16711622837) (lf 12839366271999406669900) (lf 141304358969569)) (node (lf 14966546583) (lf 1581247) (lf 194620404039779) (lf 3309875)) (node (lf 1384489) (lf 5436448837) (lf 15906676941) (lf 1179664))) (node (node (lf 92918464454789) (lf 12953460905) (lf 47834326425623) (lf 8389615675)) (node (lf 1237015) (lf 12685107379) (lf 14832804045) (lf 3227907)) (node (lf 1297089473536073744) (lf 35738221944865) (lf 130307766132933) (lf 3293509)) (node (lf 385069) (lf 1695823) (lf 17114718439) (lf 138549740404776)))) (node (node (node (node (lf 1089541) (lf 139650862661696) (lf 1089541) (lf 1089541)) (lf 11611185293) (lf 53331750395921) (lf 1153052362330144944)) (node (lf 927837190414786694) (lf 32988906012708) (lf 123159866687700) (lf 1153060609606910140)) (node (lf 155037179789339) (lf 12953559227) (lf 140202833862863) (lf 3195163)) (node (lf 10773348923201055662084) (lf 125908377247941) (lf 9076870068535266394310) (lf 3178845))) (node (node (node (lf 13221666949) (lf 123159664394326) (lf 13221666949) (lf 13221666949)) (lf 12819226791) (lf 12470404365078758055954) (lf 2056419)) (node (lf 5570224147) (lf 16577405095) (lf 14967070875) (lf 141304358756543)) (node (lf 990879889287708812) (lf 1564735) (lf 53332622835744) (lf 3244331)) (node (lf 56627600613383) (lf 126458200178887) (lf 16712016101) (lf 3162479))) (node (node (node (lf 11208417415) (lf 138553901154406) (lf 11208417415) (lf 11208417415)) (lf 97318524493969) (lf 119311307530437) (lf 2023639)) (node (lf 5704425477) (lf 106115288703145) (lf 139103322218715) (lf 17249050873)) (node (lf 14966841487) (lf 17114341567) (lf 59930430972003) (lf 3277117)) (node (lf 26940786647049) (lf 7315497029) (lf 15906480301) (lf 125353990062096))) (node (node (lf 1155085) (lf 1466419) (lf 47834259308566) (lf 16980599003)) (node (lf 1237139) (lf 16845889723) (lf 1826911) (lf 3318163)) (node (lf 12953329809) (lf 35738289045536) (lf 1044961022799544484) (lf 3293511)) (node (lf 1433773) (lf 6375989319) (lf 17114718383) (lf 116560312827956)))) (node (node (node (node (lf 4630618117) (lf 1867876) (lf 4630618117) (lf 4630618117)) (lf 8707709976289488437388) (lf 14027448465) (lf 1153051262549885104)) (node (lf 114910844559501) (lf 103916265447589) (lf 1794139) (lf 2089087)) (node (lf 14698111123) (lf 16980091067) (lf 14967070935) (lf 3195173)) (node (lf 125905692598437) (lf 116561924366468) (lf 9076870067985174806694) (lf 3293533))) (node (node (node (lf 2617319431) (lf 138552827412566) (lf 2617319431) (lf 2617319431)) (lf 8781505959783715618958) (lf 14698602707) (lf 1859763)) (node (lf 12013707411) (lf 855785096216887446) (lf 1810525) (lf 9445881521099197104318)) (node (lf 990895282853150860) (lf 11732696719620923932718) (lf 9445746397716005191888) (lf 3178801)) (node (lf 96218610196615) (lf 745549) (lf 1117020816129425576) (lf 3309935))) (node (node (node (lf 1122313) (lf 139654889193596) (lf 1122313) (lf 1122313)) (lf 11879702673) (lf 990910679573217476) (lf 1153058410315186392)) (node (lf 12147925139) (lf 1531963) (lf 16980353243) (lf 17249050817)) (node (lf 999903581619568782) (lf 1564847) (lf 55531981545509) (lf 3277119)) (node (lf 468400752277372936) (lf 14832771277) (lf 1135037413527748780) (lf 98967321215016))) (node (node (lf 13758505101) (lf 1378133375302656018) (lf 119311441649815) (lf 16846119099)) (node (lf 14429642887) (lf 1548349) (lf 69825498701911) (lf 3293449)) (node (lf 15100813457) (lf 106115557171377) (lf 61029942616135) (lf 3244363)) (node (lf 1417261) (lf 7449731087) (lf 131407143362735) (lf 126455917625396))))) (node (node (node (node (node (lf 155653) (lf 116561118134336) (lf 155653) (lf 155653)) (lf 7315234853) (lf 16040714439) (lf 16040960177)) (node (lf 9731956871) (lf 1466515) (lf 9076770979996205891734) (lf 68727731888189)) (node (lf 2214780937) (lf 68723839311925) (lf 12913288357382577635406) (lf 3195157)) (node (lf 55528357437477) (lf 9445602264933327044768) (lf 495453140528414790) (lf 3211601))) (node (node (node (lf 9463472261) (lf 117661971955796) (lf 9463472261) (lf 9463472261)) (lf 4228243495) (lf 1008921229322190992) (lf 811059)) (node (lf 7674638256168252833928) (lf 846776247694688404) (lf 8255168603) (lf 69827176546398)) (node (lf 14832328845) (lf 139101174472877) (lf 17114587343) (lf 3211559)) (node (lf 125906229502117) (lf 56630687883271) (lf 66527500738601) (lf 3342687))) (node (node (node (lf 4765048839) (lf 138553498501216) (lf 4765048839) (lf 4765048839)) (lf 35737416605737) (lf 51132995624981) (lf 16712130775)) (node (lf 14161240211) (lf 1107989973884518550) (lf 68725987057749) (lf 141304359002337)) (node (lf 14966595735) (lf 12953575611) (lf 9445746396616225063072) (lf 3162419)) (node (lf 15503581351) (lf 1794255) (lf 1639370194458083372) (lf 92368640737296))) (node (node (lf 2751602697) (lf 12953460909) (lf 1761367) (lf 2056315)) (node (lf 14295670933) (lf 3959840795) (lf 15101305037) (lf 3162371)) (node (lf 6509830161) (lf 35738356260913) (lf 486445941139456036) (lf 3195205)) (node (lf 8560118005452542083208) (lf 14832738445) (lf 69826438094895) (lf 123156577386536)))) (node (node (node (node (lf 1204357) (lf 126456722931776) (lf 1204357) (lf 1204357)) (lf 12685025453) (lf 8781650092566125265038) (lf 15906709713)) (node (lf 13892722831) (lf 33538661834773) (lf 136903762043093) (lf 68727664771132)) (node (lf 2147663880) (lf 11658900736126696767532) (lf 123710025162959) (lf 3293463)) (node (lf 55528894341157) (lf 55531042021381) (lf 128108608413863) (lf 3162451))) (node (node (node (lf 11074117765) (lf 136353669906516) (lf 11074117765) (lf 11074117765)) (lf 12819243183) (lf 5704933395) (lf 2023651)) (node (lf 5570207763) (lf 12819308711) (lf 16846135515) (lf 572024230268092478)) (node (lf 14832607381) (lf 16980091061) (lf 53332690051105) (lf 3326247)) (node (lf 1026915284316102788) (lf 118211393151111) (lf 16712016103) (lf 3244397))) (node (node (node (lf 13355786375) (lf 138553766936676) (lf 13355786375) (lf 13355786375)) (lf 11215841098488869093392) (lf 46734747664404) (lf 2089207)) (node (lf 5704425491) (lf 12953526441) (lf 12839492374438441861196) (lf 17249067233)) (node (lf 12819062927) (lf 17114341567) (lf 15504023779) (lf 3326259)) (node (lf 26940786663461) (lf 6241787981) (lf 15906676909) (lf 116557896908816))) (node (node (lf 92368171745412) (lf 11879653521) (lf 52232641372183) (lf 8523833435)) (node (lf 5838659603) (lf 12685107355) (lf 16980353237) (lf 3252619)) (node (lf 1319057) (lf 292768064666468384) (lf 130307497435301) (lf 3342661)) (node (lf 483373) (lf 5436465223) (lf 16040911055) (lf 139649252048936)))) (node (node (node (node (lf 1409359877) (lf 1736788) (lf 1409359877) (lf 1409359877)) (lf 15906218149) (lf 1513254010252525584) (lf 1071986469257216176)) (node (lf 2951623176328392572936) (lf 32988906012692) (lf 136354006221012) (lf 1153060609606779068)) (node (lf 1269907) (lf 139101174472891) (lf 15101321423) (lf 3326235)) (node (lf 10773348927599370608644) (lf 117111747289221) (lf 9076870068535266394278) (lf 3195229))) (node (node (node (lf 13221798021) (lf 125358687682646) (lf 13221798021) (lf 13221798021)) (lf 11745419407) (lf 14430150867) (lf 2056403)) (node (lf 3025491222364862709779) (lf 16577405079) (lf 14698569883) (lf 9445881521099734106334)) (node (lf 990895282853200020) (lf 69823350956091) (lf 53332488618016) (lf 3260715)) (node (lf 1324083581899038726) (lf 117661570228358) (lf 15638241449) (lf 3211631))) (node (node (node (lf 13355901063) (lf 139653412798566) (lf 13355901063) (lf 13355901063)) (lf 11879702697) (lf 121510599237829) (lf 2039929)) (node (lf 5704687637) (lf 136902151184565) (lf 15101305051) (lf 141304224751841)) (node (lf 855771900466610318) (lf 1564859) (lf 57731139264581) (lf 3309885)) (node (lf 216195324652584968) (lf 7315628109) (lf 139104127590605) (lf 136349106503696))) (node (node (lf 1207006484530044932) (lf 3959857203) (lf 51682885550102) (lf 16980598971)) (node (lf 14429642899) (lf 12550824091) (lf 53332690034775) (lf 3326211)) (node (lf 15100813457) (lf 35738154827808) (lf 1062975421309026468) (lf 3342663)) (node (lf 1532077) (lf 7449731143) (lf 16040714415) (lf 117659824472116)))) (node (node (node (node (lf 2483200005) (lf 1884262) (lf 2483200005) (lf 2483200005)) (lf 1433647) (lf 15101206733) (lf 1007715)) (node (lf 6493974569610265067656) (lf 101716973625493) (lf 6376104027) (lf 69827243663455)) (node (lf 14698373275) (lf 106115557138605) (lf 17114587355) (lf 3227941)) (node (lf 99517145063557) (lf 125358017388676) (lf 1908841) (lf 3342685))) (node (node (node (lf 4764803079) (lf 139652339056726) (lf 4764803079) (lf 4764803079)) (lf 1450033) (lf 14430134419) (lf 1728691)) (node (lf 14161191059) (lf 1107989974287270054) (lf 53332555817045) (lf 9445881518900173848766)) (node (lf 10805797015) (lf 1432213955031851066) (lf 8302034753247350751392) (lf 3211569)) (node (lf 127005338443943) (lf 745551) (lf 1941613) (lf 3342703))) (node (node (lf 1140924423) (lf 106114751766697) (lf 990910679573217428) (lf 1153058410315186360)) (node (lf 14295408787) (lf 4228358203) (lf 123709890928845) (lf 141304224555201)) (node (lf 999903581619536014) (lf 17114325167) (lf 59930430971973) (lf 3309887)) (node (lf 468400752277356552) (lf 15906513101) (lf 1957999) (lf 105564391079976))) (node (node (lf 11610988677) (lf 1482931) (lf 122609976533143) (lf 1144052860663316666)) (node (lf 1761431) (lf 35738222026805) (lf 69825498701903) (lf 3326217)) (node (lf 15101075617) (lf 7121298999747529801888) (lf 61029808365639) (lf 3260747)) (node (lf 3288703013) (lf 4058707078566841466894) (lf 140203773255855) (lf 136351522422836))))) (node (node (node (node (node (lf 155655) (lf 117660629778496) (lf 155655) (lf 155655)) (lf 7315365933) (lf 13893165199) (lf 16040927409)) (node (lf 96216999387271) (lf 12550824083) (lf 9076798002144061472918) (lf 68726792364093)) (node (lf 2214764553) (lf 68723839311917) (lf 123710025195735) (lf 3227925)) (node (lf 29139809902597) (lf 9445602263833815416992) (lf 495453140528414758) (lf 3244369))) (node (node (node (lf 10000343173) (lf 123159530176596) (lf 10000343173) (lf 10000343173)) (lf 7449468967) (lf 1728595) (lf 679987)) (node (lf 1204243) (lf 846777897163456660) (lf 4501428942933745877018) (lf 69827176546366)) (node (lf 12684894357) (lf 16980123837) (lf 9371954918371161194702) (lf 3227943)) (node (lf 125905692565637) (lf 1468220762757849094) (lf 15638257893) (lf 3309923))) (node (node (node (lf 2582715319200744800263) (lf 139653010145376) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 26941055115281) (lf 51132995510293) (lf 2040055)) (node (lf 7748434236364146507923) (lf 12953526453) (lf 68725987057741) (lf 141304359002305)) (node (lf 14966841505) (lf 140200686117051) (lf 1859683) (lf 3195187)) (node (lf 15503515783) (lf 14631420108) (lf 1639378441399271468) (lf 98965710602256))) (node (node (lf 9740061023700435124228) (lf 11879686289) (lf 52232641470535) (lf 8523849851)) (node (lf 117110136283269) (lf 4501284810151336230938) (lf 16980386013) (lf 3187075)) (node (lf 6510092321) (lf 35738356260897) (lf 468429893160960036) (lf 3227973)) (node (lf 8560118009301034123400) (lf 15906480269) (lf 1648378493358686254) (lf 125355600674856)))) (node (node (node (node (lf 1204359) (lf 136352327729216) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 1712209) (lf 17248886993)) (node (lf 11745222791) (lf 29140480991253) (lf 136904298930391) (lf 68726725247036)) (node (lf 2147647496) (lf 11658900734477227950124) (lf 140202833862871) (lf 3326231)) (node (lf 55528894275589) (lf 1459212463857246212) (lf 127008828350631) (lf 3227987))) (node (node (node (lf 13221601413) (lf 138552693194836) (lf 13221601413) (lf 13221601413)) (lf 11879702671) (lf 6107619411) (lf 2023635)) (node (lf 1812127763) (lf 12819308695) (lf 14967070931) (lf 141304358985967)) (node (lf 14832607373) (lf 16980091053) (lf 53332622934096) (lf 3162411)) (node (lf 1368103) (lf 127007486173319) (lf 15638257833) (lf 3309933))) (node (node (node (lf 11208351879) (lf 139653278580836) (lf 11208351879) (lf 11208351879)) (lf 11215908654132681342992) (lf 50583239688212) (lf 16577781975)) (node (lf 46732801122323) (lf 16711688377) (lf 12839492372788973043788) (lf 17249067201)) (node (lf 12819030159) (lf 12953575599) (lf 15436906723) (lf 3178813)) (node (lf 22542605918217) (lf 7315529805) (lf 16980484301) (lf 117657408552976))) (node (node (lf 92368641532038) (lf 12953460881) (lf 51682885648454) (lf 8523833403)) (node (lf 5838659591) (lf 16845873339) (lf 16980353229) (lf 3260675)) (node (lf 1581217) (lf 35738289143856) (lf 1062977070778040516) (lf 3211591)) (node (lf 483375) (lf 6376005711) (lf 16040911023) (lf 105565196386356)))) (node (node (node (node (lf 2483101701) (lf 1753174) (lf 2483101701) (lf 2483101701)) (lf 15906349229) (lf 15101206735) (lf 1153052362329948336)) (node (lf 97316510998665) (lf 29140413874196) (lf 136354476007638) (lf 1139548160517701820)) (node (lf 1532059) (lf 12685107381) (lf 17114603743) (lf 3326241)) (node (lf 99517413531813) (lf 125907840311429) (lf 9076843046387410583718) (lf 3244381))) (node (node (node (lf 1105927) (lf 126458199326806) (lf 1105927) (lf 1105927)) (lf 16040452263) (lf 14698586323) (lf 2056371)) (node (lf 10134659219) (lf 12819161239) (lf 16846119067) (lf 9445881521099734106302)) (node (lf 990895282853200012) (lf 69823350956079) (lf 123710025212121) (lf 3309867)) (node (lf 1324114368627269638) (lf 126457663250566) (lf 136904835899561) (lf 3244399))) (node (node (node (lf 13356032135) (lf 138555109113976) (lf 13356032135) (lf 13356032135)) (lf 106114751783057) (lf 121510599237781) (lf 136905775325369)) (node (lf 46732801122309) (lf 136902151184553) (lf 139103053766869) (lf 141304224751809)) (node (lf 999887088542466190) (lf 17114325179) (lf 59930162520133) (lf 3211583)) (node (lf 468400752277372964) (lf 6241755149) (lf 139104127590573) (lf 138548129792016))) (node (node (lf 9731940485) (lf 3557187603) (lf 119311441748167) (lf 17114816731)) (node (lf 14429642899) (lf 16845856923) (lf 69825498701915) (lf 3350935)) (node (lf 15101075617) (lf 106115691421857) (lf 1062977070777794724) (lf 3162443)) (node (lf 1532079) (lf 5302181903) (lf 140203773452495) (lf 123157382692916)))) (node (node (node (node (lf 4630683653) (lf 2031736) (lf 4630683653) (lf 4630683653)) (lf 3288719399) (lf 123709085556881) (lf 1007699)) (node (lf 7674566190327676371080) (lf 846777897163571364) (lf 6241869907) (lf 69827243663423)) (node (lf 10805797013) (lf 12953559221) (lf 140202699579599) (lf 3309861)) (node (lf 125906229469349) (lf 125358554259588) (lf 66527500755045) (lf 3162463))) (node (node (node (lf 1543626759) (lf 125359358771296) (lf 1543626759) (lf 1543626759)) (lf 35737416622121) (lf 14698569875) (lf 1126035161941164210)) (node (lf 10403111059) (lf 1107989974287270038) (lf 68725987057755) (lf 9408965512754617893054)) (node (lf 12819112091) (lf 1432213955031851054) (lf 9445746397716005191840) (lf 3260721)) (node (lf 11342766215) (lf 181425459019852) (lf 68726792429645) (lf 3252619))) (node (node (lf 2751537159) (lf 97318390276241) (lf 972894631594852500) (lf 1153058410315055288)) (node (lf 117110136283283) (lf 4094124083) (lf 139103322218709) (lf 17249018081)) (node (lf 999903581216882830) (lf 2089151) (lf 57731139018789) (lf 3326271)) (node (lf 6789194545579406164104) (lf 14832738501) (lf 69826438291535) (lf 1376296))) (node (node (lf 13758472325) (lf 12550840499) (lf 9076798002144061571270) (lf 2072701)) (node (lf 14429642887) (lf 68723839311931) (lf 69825364451415) (lf 3178765)) (node (lf 123708011454609) (lf 9445602264933595545776) (lf 61029808365607) (lf 3293515)) (node (lf 4094042157) (lf 14027448519) (lf 1144045712428351662) (lf 138550545711156))))) (node (node (node (node (node (lf 141838207991812) (lf 123158187999296) (lf 141838207991812) (lf 141838207991812)) (lf 3984766962290204639244) (lf 16040845519) (lf 16040730801)) (node (lf 113809185431687) (lf 1482805) (lf 9076798001593970114710) (lf 68727664902236)) (node (lf 2147663892) (lf 68723570810925) (lf 140202833862875) (lf 3277077)) (node (lf 55528894308389) (lf 1613893) (lf 468430992672604198) (lf 3260753))) (node (node (node (lf 11074084997) (lf 125358553464916) (lf 11074084997) (lf 11074084997)) (lf 7449600047) (lf 5839167571) (lf 67076786634802)) (node (lf 1543675923) (lf 12416606375) (lf 14967087323) (lf 69827176415294)) (node (lf 12684796045) (lf 12685058221) (lf 1843297) (lf 3260711)) (node (lf 125906229436549) (lf 1468229558850871302) (lf 136904835916005) (lf 3178861))) (node (node (node (lf 10134560903) (lf 126459138850916) (lf 10134560903) (lf 10134560903)) (lf 35737416605713) (lf 50583239802948) (lf 17114783975)) (node (lf 1220629) (lf 12416622761) (lf 68725718556749) (lf 17249067257)) (node (lf 10403111055) (lf 12953575599) (lf 6913040483) (lf 3227955)) (node (lf 1035923583082487942) (lf 1679437) (lf 16980484325) (lf 105562780467216))) (node (node (lf 92918464454791) (lf 106114751733905) (lf 52232641470487) (lf 8389615707)) (node (lf 954862087049461892) (lf 12819341499) (lf 139103053717709) (lf 3195139)) (node (lf 53330676293649) (lf 35738356162593) (lf 486445941139210276) (lf 3260741)) (node (lf 8560118009301034107016) (lf 8707854109071898083468) (lf 1648386740299874350) (lf 126455112319016)))) (node (node (node (node (lf 9798992004) (lf 138551351017536) (lf 9798992004) (lf 9798992004)) (lf 12684992677) (lf 53331750412305) (lf 1153052362330144976)) (node (lf 13892968591) (lf 33538661720085) (lf 136904298930389) (lf 1153060609606910172)) (node (lf 155037179535378) (lf 106115557187765) (lf 15101321431) (lf 3162395)) (node (lf 10773132750418941878276) (lf 1459221259950268420) (lf 131407143297191) (lf 3277139))) (node (node (node (lf 11074183301) (lf 139652204838996) (lf 11074183301) (lf 11074183301)) (lf 16040468655) (lf 5839151123) (lf 2023603)) (node (lf 3422740499) (lf 12416508055) (lf 16846151899) (lf 141304358953199)) (node (lf 846764701211852940) (lf 9298023808194401697964) (lf 53332622934048) (lf 3195179)) (node (lf 56628003282983) (lf 127008023044231) (lf 136904835915945) (lf 3342701))) (node (node (node (lf 13355835527) (lf 136354877866086) (lf 13355835527) (lf 13355835527)) (lf 106114751783081) (lf 121510599237843) (lf 2023655)) (node (lf 3556941829) (lf 16711622825) (lf 123709890978005) (lf 141304358772929)) (node (lf 14966841495) (lf 140200686117039) (lf 1876069) (lf 3244349)) (node (lf 26940786663433) (lf 6241755205) (lf 16980484269) (lf 123154966773776))) (node (node (lf 92368641532036) (lf 7084346957107568115856) (lf 51682885648406) (lf 17114833147)) (node (lf 1252047976952643590) (lf 12819325083) (lf 9298167940976811344076) (lf 3293443)) (node (lf 1843361) (lf 35738289143840) (lf 1062977070778040484) (lf 3227975)) (node (lf 163831125229612) (lf 7449747535) (lf 17114718415) (lf 1474612)))) (node (node (node (node (lf 4630585349) (lf 1835104) (lf 4630585349) (lf 4630585349)) (lf 15906218125) (lf 123709085573265) (lf 1153052362061512880)) (node (lf 114908697043081) (lf 32988905898004) (lf 136354476007636) (lf 1153060608667254972)) (node (lf 1794203) (lf 139100906021045) (lf 140202699612375) (lf 3178789)) (node (lf 95119098552453) (lf 125908377182341) (lf 9076870068535266164902) (lf 3277149))) (node (node (node (lf 1543577607) (lf 136353804124246) (lf 1543577607) (lf 1543577607)) (lf 16040583343) (lf 14295916691) (lf 1859795)) (node (lf 10403094675) (lf 16577454247) (lf 9224371956933029675162) (lf 9445881521099733975230)) (node (lf 990895282450497676) (lf 1432179870104240174) (lf 123709890961569) (lf 3326251)) (node (lf 11745435815) (lf 647245) (lf 16712016041) (lf 3285391))) (node (node (node (lf 7305658333200028598407) (lf 139654620758136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12953460911) (lf 119311307415701) (lf 141303956054201)) (node (lf 10182981059645083369476) (lf 1116998273120764072) (lf 14832853205) (lf 17249050849)) (node (lf 999903581619568790) (lf 17114325179) (lf 59930162520101) (lf 3244351)) (node (lf 468396903785332744) (lf 14027432133) (lf 139104127393965) (lf 139647641436176))) (node (node (lf 11611021453) (lf 3959840787) (lf 122610110881991) (lf 17114816699)) (node (lf 1237127) (lf 9224227824150620029082) (lf 53332690001999) (lf 3178761)) (node (lf 12953329809) (lf 106115691323553) (lf 1892455) (lf 3195211)) (node (lf 12483674284) (lf 7449862223) (lf 140203773452463) (lf 125356405981236)))) (node (node (node (node (lf 4630814725) (lf 2064508) (lf 4630814725) (lf 4630814725)) (lf 4228259887) (lf 14027432081) (lf 1007667)) (node (lf 7674638256168252850316) (lf 846777897163571348) (lf 8255152219) (lf 69827243532351)) (node (lf 10403094669) (lf 139101174472885) (lf 14967038159) (lf 3326245)) (node (lf 125905424130181) (lf 1630279) (lf 57731273498665) (lf 3211615))) (node (node (node (lf 2617434119) (lf 126458870415456) (lf 2617434119) (lf 2617434119)) (lf 26941189333009) (lf 981902380739747986) (lf 17114800375)) (node (lf 12013723795) (lf 1107986675349635222) (lf 68725718605909) (lf 141304359002361)) (node (lf 14966595739) (lf 1432213954964701230) (lf 9445746397716005126304) (lf 3309873)) (node (lf 15503532199) (lf 1695949) (lf 68726792429613) (lf 3187075))) (node (node (lf 1140924421) (lf 11879686313) (lf 990909030104334484) (lf 1121531562716496056)) (node (lf 12147925125) (lf 4228341811) (lf 15101305045) (lf 17249018049)) (node (lf 1318945) (lf 17114325167) (lf 59930162274341) (lf 3350935)) (node (lf 8560118009301034123428) (lf 15906480325) (lf 69826438291503) (lf 116559507521576))) (node (node (lf 13758734477) (lf 12148170899) (lf 8191327264458147414166) (lf 68727732019293)) (node (lf 2214780949) (lf 68723570860085) (lf 69825364418639) (lf 3260685)) (node (lf 1351717) (lf 9445602264933595545760) (lf 56631493189671) (lf 3342667)) (node (lf 7315267629) (lf 14966989007) (lf 17248936173) (lf 139650057355316))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x216e1d084f708d9 0xb0242ec4eb0d29 0x41a15cc2b90c5e 0xc9c15242c181a6) (w 0xaf242fc0df0342 0x66c152486184f6 0x1994353486381be 0x219e213846e90cb)) (q (w 0x21a6343861d088d 0xd161a2834f03ed 0x102a1a7c61d0d4d 0x8bc289815b00a6) (w 0xf84040486b8456 0x21be069829290db 0x164a438c4c50a5d 0xe6a439c62f0c72))) (q (q (w 0x116422d85c70062 0x21d621a86710d1e 0x21de28985090789 0x3a43cc62508dd) (w 0x116c018887b81b6 0x18cc22d487d88b2 0x1a3a440c68f10ff 0x109c22448838cde)) (q (w 0x221e3248480910b 0x11fc240864d0769 0x44c06c812e9113 0x11fc31684849117) (w 0x1216159829e88ff 0x209a393c7b70e4d 0x1a3a446c82d0b8e 0x5d4407488f8c52)))) (q (q (q (w 0xd340fb48919086 0x151c2c148938686 0x19bc3628692912b 0x22663e08776912f) (w 0xae244dc66f0d25 0xd7415e489d86ba 0x194415e489f8c96 0x228e44f88109143)) (q (w 0x11b4452c61d0d45 0x22a63378690914f 0x7da455c27b113d 0x1b0c44d48ad832a) (w 0x22be33982f69137 0x1c42458c59d1079 0x18bc14f47118f82 0x22d612d81f69167))) (q (q (w 0x1c2a45bc5c70d2d 0x1e843be46f18de2 0x1c2e0f783bd0e6a 0x197245cc5f103ed) (w 0x191432e48bb8c86 0x22fe13f829e917b 0xfd61fa83f9114d 0xa92453c26906f9)) (q (w 0x17c430848c1832a 0x231619882bc9187 0x1a4a463c31f0d25 0x1cda464c4b905f2) (w 0x116a39bc1ef0dea 0x192c15e48cb8866 0xd240de82b8919b 0x23463118564919f))))) (q (q (q (q (w 0x7da469c32b0d25 0x13ac22d48d58ce6 0x135c27483c491af 0x1c3637a870c91b3) (w 0x1a5a46dc20903ed 0x237e27688dd8b9a 0x6fc470c64f0b2d 0x2396195829e91c7)) (q (w 0x7da473c1b70571 0x16ec34b435586aa 0x23ae213844a91d3 0x23b613486d90709) (w 0xafa477c66b0d4d 0x12da478c62d0c76 0x189422548f38ce2 0x1cd639a81ee91eb))) (q (q (w 0x12da47bc4e511a5 0xe0a47cc43d0232 0x97c30c48fb84d2 0xd3c23748fd8b9e) (w 0x240632882be91ff 0x2052472c27b11c9 0x236443e49038752 0x24160c3829690fb)) (q (w 0x1a2a483c6df1009 0x242e18189098cca 0x1004292c4b10a49 0x18f2486c15b02a6) (w 0x31c14b490f8cf2 0x244e30f868a9223 0x11b248ac6250525 0x1b4432c491789f2)))) (q (q (q (w 0x246e155815c9233 0x24761de88990f65 0x248619a891f8bca 0x1541d9843310f9) (w 0x248e33786b290fb 0x1cc4492c7bd0dd1 0xca40fb4927800e 0x24943bc4929862e)) (q (w 0x56a492c3bd000e 0x16ec344492b82d6 0x24be31a86bc925b 0xa82498c7bd0ef1) (w 0x136425b493384f6 0xcb40fb4935822e 0x61c2b243198632 0x1bce37a86f2926f))) (q (q (w 0x1dd237ac27f0189 0x1cc1de86fd0f7e 0x24e62dd86868dfb 0x24ee22386210ac1) (w 0xa7c1a9820f03ed 0x24f613d88610542 0x18f249fc0d9001d 0xe1c2b649418502)) (q (w 0x36445f4943888e 0x251606c88e4917f 0x7da4a3c18703a9 0x37c47249498502) (w 0x2536181868a9297 0x14ba4a7c5210d65 0x17242b6495182ca 0x2556069844892a7)))))) (q (q (q (q (q (w 0xf124abc4c312a1 0x185c30883fd0ba2 0x185c106860e92b3 0x1aec23b865892b7) (w 0x257e245865892bb 0x183e307895b0bb1 0x7da4aec2ab12b9 0x1acc11489618cee)) (q (w 0xff4200861712b6 0x190432d895d0766 0x25762c7858b00aa 0x7da4b1c30306e5) (w 0x256c1148965822a 0xabc48d49678c2e 0x10141fe840112ce 0x162c2c780550766))) (q (q (w 0x8ec49686109237 0x1fc4181816512c6 0x19942c7858b0592 0x259c166880292cf) (w 0x190448d895f105e 0xbe4148491b8b16 0x259e28c848092bf 0x224a48dc95d1235)) (q (w 0xe141c189698642 0xdfa4b6c16d12d7 0x25be0fb88930622 0x196a4b8c0e90215) (w 0x246e2c586411236 0x1a1a4b9c40d0a65 0x24e42b749758cca 0x25e630e844892ef)))) (q (q (q (w 0x1ba637586e9000d 0x5fc0c389771099 0x25ee31284488dd7 0x1bac14a497d81a6) (w 0x1fac4bc80d312fa 0x6fc261858d0b16 0x1bae48d80d312ba 0x25e6118822906f9)) (q (w 0x190440082cd0cb5 0x199434583030b16 0x1bae48d86eb0986 0xaf248dc97b0529) (w 0x12d4062497b8692 0x25f60b2810c896b 0x1fba4bfc11502ad 0x1bac32d89818592))) (q (q (w 0x42a375c58b0c82 0xf5c1cc498380c6 0x261e21c890e930b 0xcc0d44989878a) (w 0x130c4a687ee9317 0x263e39b87ba931b 0x26324c8c0e9020d 0x1a1a4c6c6650592)) (q (w 0x25cc309499387a2 0x5941b8823b1272 0xaf24b9c6650986 0x265e0e189959292) (w 0x1fbc43084790cbd 0x19044a689730662 0x130c332858f0b16 0x266613d829c92e7))))) (q (q (q (q (w 0x18f24cdc0d30fdd 0x7dc4cb828105e2 0x26344b9499d8386 0x263619886a492e7) (w 0x7ba4cfc38b1031 0x1b7c4004927924e 0x26624b9c9731343 0xb2449949a38346)) (q (w 0x269e30f8292934b 0x25364a6830301a6 0x7ba4d4c7db0fb2 0x187434347318e62) (w 0x187c34349ab8892 0x26be0df87dc935b 0x20824d8c61b0ac1 0x1de41de49b38d8e))) (q (q (w 0xc3e18781f68ef3 0x25ce37589731365 0x26ce193831503ed 0x26d6223861d0d15) (w 0x26de36386d110b1 0x8a40fb86731281 0x12da4dcc61712b6 0x19d428d89bb822e)) (q (w 0x26fe2e3856e937b 0xa7a4e0c8f50529 0x9c03549c3805e 0x271e107829e938b) (w 0x8624e4c0d30529 0x59429849cb80ee 0x273e13882a2939b 0x21824e8c2c91331)))) (q (q (q (w 0x17542b749d38592 0x2564105869693ab 0x7dc2eb89b907b2 0x18f43388673078a) (w 0x275e32b82a70baf 0x275c4ecc6d10cb5 0x162c02a86411112 0x70c1d4858d0b1e)) (q (w 0x275e23a89189113 0x246423b84791111 0x11de2c5864113ae 0x111a444c61f0d4d) (w 0x1b8c00349d78982 0x11dc40f46e38dca 0x26cc14f447792e6 0xa7c017893e8dcb))) (q (q (w 0x9ec16489b313a2 0x276e02a89738386 0x13c442c89b70d75 0x19041cf846d122e) (w 0x245c42c835d0b1e 0x11dc41c839f084e 0x277627c86a6936f 0x11ca4efc0d31109)) (q (w 0xd7435e49e181d2 0x241e4a6890693c7 0x15436389730ffd 0x25ce213839f122e) (w 0x25ca4f2c51b0d79 0x241a4b9c4c313be 0x11dc37589730986 0x279e278852e920f))))))) (q (q (q (q (q (q (w 0x25cc48389db0fe5 0x1bae23b89b70dd6 0xbda483c1170789 0x1b4437549738502) (w 0x26de33786b48dd7 0x190437584910cb1 0x149c22084770b16 0x1bae213847088ef)) (q (w 0x1a4a4f4c2cd1009 0x18f422789eb8632 0x1794199898e889f 0x263e35186a7044e) (w 0xff44dc8633089d 0xea423a85d6889f 0x163c2c585270922 0xeca23ac2a70b1a))) (q (q (w 0xa9c23a848b089e 0x16342c780550386 0x162c320865b0cb2 0xe5c2b8444f8da2) (w 0x163627c852e88eb 0x24b22ebc0cf0219 0x11dc40949b98606 0x27b60b6837a88ef)) (q (w 0x4ca4f7c4f10901 0x1541d949f18226 0x27d603b809e93e7 0x1c3a4fbc9130525) (w 0x122c43e470f8f7e 0x99404f487d93e6 0x21f61d4887c93e7 0x11da227c44f103d)))) (q (q (q (w 0x5ac3eb447790fa 0xdcc198824902b6 0x8c007487d86de 0x5ac078809f0142) (w 0x9243eb823b10fa 0x59418187eb06e6 0x8ec49686128047 0x19940b2830306e6)) (q (w 0x10041fe84050046 0x113c02a858b0b1e 0x13e43f540238d8e 0xa0c31e444f8fc2) (w 0x44c062487d886e 0xa0c4fcc0db125b 0x8c3f749fb886e 0x8e0df89a113b6))) (q (q (w 0x9ba4edc1bf0fb5 0xabc30b895b1256 0xb3c0e182cd0556 0xff420280230cb6) (w 0x163c2c586410802 0x8c23b83b28047 0x45c099402380aa 0x11de05b815484df)) (q (w 0x12022c5c4c30d15 0xbcc31e492b8866 0x9241b942f385ea 0xef444c879e85eb) (w 0xbac19748998a06 0x246119809085d7 0x196a187c31b061d 0x34c14b432f8592))))) (q (q (q (q (w 0xa5a4ffc18713fb 0x25744104a0182fe 0x55c202890692bb 0x112a483c87702b6) (w 0xe1c2304a038c3a 0x8c36e8844940b 0x25764ae86c712ba 0x281e14a86230ac5)) (q (w 0x282630b83db0c21 0x196a505c48b0cbd 0x123445d4a0d8b62 0x18d4104829c9177) (w 0xe0a507c20d0d22 0xbc2424a1184ae 0x282509c27b1332 0x123c32e4a158112))) (q (q (w 0x16ac36e865a942f 0x152c2ca4a198c82 0x4e250dc6410b4e 0x270c4e84a1d80ee) (w 0x1b7445d49c384f6 0x10e4282847c943f 0x288e03187c89443 0xc46188832103ed)) (q (w 0x1d8a512c5150d6d 0x289e3c187638f82 0xa72514c0e91145 0x28ae0f9827d0356) (w 0x28b60298055057d 0x28be2ee85df0e15 0x25ba518c54b0b25 0x25ac4b7c26304ae)))) (q (q (q (w 0x28d612b830e9467 0xdfc1c282631125 0x28e62878540946f 0x28ee20a850b0a81) (w 0x166251ec4e30a85 0xafa51fc5db073e 0x197a520c1ad01d2 0x224a521c6410b4e)) (q (w 0x29161bf838504c2 0xaea523c0890471 0x45417b4a498386 0x192c1a582ba9497) (w 0x24ae244892a949b 0x293e01280270549 0x206a528c1150265 0x171c3484a538b42))) (q (q (w 0x236e11588da94ab 0x236a52bc04b0b29 0xe1414f82a504fa 0x296e278815a94b3) (w 0x1aca52ec6310d69 0x18e41504a5f8bd2 0x1bce379800694c3 0xafa531c049057d)) (q (w 0xd1c1874a65838a 0x56a533c3850706 0xd6c1aa4a698112 0x29ae0d382a086ab) (w 0xafa536c2350575 0x29be13d88610462 0x29c6314867303ee 0x2182539c5470b09)))))) (q (q (q (q (q (w 0x271c1504a758c9e 0x29de2868886938f 0x56a53cc2ed0c79 0x29ee1ac82b90466) (w 0x161a53ec02b0271 0x29bc49e4a7f8a8e 0xd2c3258860927b 0x2a0e4b086b49503)) (q (w 0x2a16024804d0135 0x2a1e0ba88930705 0x2842544c4dd08b5 0xc8c18981f7068e) (w 0xc8c18981f69423 0x2a362a585909517 0x1a92547c3490571 0x17c44b04a918cca))) (q (q (w 0x1d92549c6bb0d6e 0x24c61c783bd1262 0x28d65338a35146d 0x1a3c533c6310ae5) (w 0x7dc1ab86b6952b 0x29641bf4a9792c2 0x18a435d4a59863e 0x8440d546b98d72)) (q (w 0xb443646bb8056 0x246026809090db 0xcba4e9c64513a5 0x190c505432f8c8a) (w 0x2a061628a809417 0x233a242c62f0909 0xb244e148cf81ee 0xace1598a129387)))) (q (q (q (w 0x265a507c329141d 0x5bc48349978c9e 0xfd627f83f4920f 0x2672116c22d10d5) (w 0x1bbc003486b8c9e 0x1b9e37380068ddf 0x7ba003c6ed000d 0x1cbc0f746ed8e5a)) (q (w 0x7be39981ee8e5b 0x9e2397c74704f1 0x1d2413c47338e8a 0x1d0e3a182788e8b) (w 0xef213cc74b04f1 0x1ddc1de47478eea 0x1d2e3bd83bc8e93 0xef23bac77d0779))) (q (q (w 0x1e3421843bd8efe 0x1dee3c784308eef 0x1522218c78b0861 0x1efc39045498f4a) (w 0x1df63df879c8e43 0x1bb23bfc7bf0f61 0x1efc3a146ed8f7e 0x1d1e3df87468e87)) (q (w 0x1c0a218c7bf0861 0x1f0438c47038f82 0x1e2e3e087928e33 0x1b9a3c6c7c10f51) (w 0x1f0439646e78f82 0x1cce3e087328e5b 0x1c123a4c7c10e91 0x1ef438d47058f7a))))) (q (q (q (q (w 0x1c963de87248e37 0x1dba3b2c7bd0ec9 0x1ef4397476f8f7a 0x1dde3de87768e5f) (w 0x1bfa3b3c7b70ecd 0x1edc39e46ff8f6e 0x1e1e3db87868e7b 0x7ba003c7b7000d)) (q (w 0x1edc3a541ef8f6e 0x1be63d086f88e97 0x1dc23b4c7a10ed1 0x1e843c447718f42) (w 0x1e3e3d087988f13 0x1dd2377c7a10ddd 0x1d7c3ae47758f42 0x1c7e3af871e8ebb))) (q (q (w 0x1caa389c75f0e25 0x1d7c37d472b8ebe 0x1c563af87148df7 0x9e23a0c75f0e81) (w 0xb2c46742798ebe 0x1e4e4cb82b88ebf 0x281a3ccc3c110e9 0x61c2b3479d830e)) (q (w 0x61c46882908f43 0x1ea62d188188f4b 0x1ec613a8273124d 0x1ede14b8293030a) (w 0xa844e380270355 0x1efe32785948f7b 0xd5446647c1837e 0x233e1e8870a90eb)))) (q (q (q (w 0x23462b1856503fe 0xa824cbc5e90c21 0x281e13d899d8336 0x23c647881bd001d) (w 0x284e2f481bf0b25 0xe0a54cc4eb0d2d 0x2a2c12a8a9b868e 0xe1c22f4a45948a)) (q (w 0x3f454282be953b 0xbc14e4a9f8ca2 0x7dc515827d1543 0xe141bf8a0f0456) (w 0x1aec09c4a0f94b2 0x1a1a551c2a51457 0x2492552c5630c36 0xa4a553c42b0852))) (q (q (w 0x83446a4aa991ea 0x249a106c6970d26 0x1ada46ac1af0362 0xc7c5074aab8cde) (w 0xbc10981aa941f 0x1a4c31a829d053e 0x9540fb4aad8d2e 0x13b409a426184c2)) (q (w 0x23be27a88ee955f 0x292a056c0ad021d 0x10e449a4ab184fa 0x31249ac6710a32) (w 0x44c13f843b01e6 0x1c3844ab381b2 0x3ec4bd400781de 0x25ee328827b058a)))))))) (q (q (q (q (q (q (q (w 0x112a55ac5550c4d 0x57c4c84ab7818e 0x14ba55cc37b0572 0x41a55dc4bb09ea) (w 0x2aaa520c1d51482 0x19245554abd8a42 0x2b0625c88e8957f 0xcee19d81ed0679)) (q (w 0x266219ec5590c4d 0x5fc1514ac3858a 0x1a4a562c27b018e 0x7bc3a84ac78ce6) (w 0x2afa565c30d1593 0x2b36362852106a2 0xe32567c2090355 0x2b462b085630312))) (q (q (w 0xa7c0bf80c71481 0x194413d82c51332 0x2b4e1028aca9483 0x2b5627580e308b5) (w 0x2b5e28f85190789 0x112256cc6c51555 0xd441c04adb8972 0x2b7e162837a95bb)) (q (w 0x20c570c0770135 0x2b9616282bc95c7 0x3a573c34915bd 0x130c2994ae981fa) (w 0xf84016839a95d7 0x2bb6071813908be 0x242434586671131 0x1cd416d86a495df)))) (q (q (q (w 0xe32578c7751132 0x2bce0ed856700c2 0x2ba257ac6690d15 0x8843524ae981e6) (w 0x8843544af7843e 0xfc3714af9843e 0x32c2af810b03ae 0x1124223806301a2)) (q (w 0x1d1c3c484290826 0xfb42e287a70f5a 0x2bee299852f079a 0x2b9a57ec6d90701) (w 0x31c0864aff82da 0x2c0e3a487829603 0x75a582c27b0545 0x2c1e02e810b007e))) (q (q (w 0x2c26360835d157d 0x2c2e366816d15b9 0x9342e2878d0e75 0x2c3e0ff83cd161b) (w 0x594588c97b1001 0x2c564bd880e9627 0x2c5e3a387a70b89 0x2bea58cc1ff079a)) (q (w 0x2c244104afb83fe 0x9242098b031576 0xe24278897b1002 0x24ec299852f07da) (w 0x2bee589881f15f6 0xe02584c06103ad 0x2bb2589c5cf1126 0x200c21984eb0656))))) (q (q (q (q (w 0x2c6e0b2815f12f6 0x2b7258ec1ff162d 0x17943514add8d9a 0x234430d8547163f) (w 0x1ecc12681eb03f6 0x1ce2590c7490e76 0x159a591c24d0dda 0x2c6c58a4b25803a)) (q (w 0x104a58acafb02ca 0x7fc2e24b039606 0xe34379876a9637 0xb1414f4b27803a) (w 0x1c0406b4b2984f6 0xd645234b2b8dc6 0x2cb62f681c3148f 0x2aaa597c6c11245))) (q (q (w 0x2cce3608b3186ba 0x273a59ac01d0219 0x35a4e7c62702fe 0xea41e24b378e0e) (w 0x151c31e881b0ce2 0x9ec2b084870a8a 0x3ec1e383c90ca2 0x204c5818b190866)) (q (w 0x3bc38683bc9633 0x13c458c470d960e 0x200258cc4f507da 0x17a42a64b398492) (w 0x1b04491827b0c7a 0x2084219866f0c92 0x1cbc3984b3b9026 0x8d44944b3d85be)))) (q (q (q (w 0x2c642788b3a967f 0x14bc57d897b1672 0x1a9257dcb150a66 0xc6c5494b158bca) (w 0x1b34162834b06fa 0x2bee57d881e9633 0xd2456fc31d15bd 0x2cee0b2815f1002)) (q (w 0xb743134b418476 0x14cc1f68b029687 0x199434385bd09ea 0x155c2c385e4968b) (w 0x2c1c01f804115e2 0x43408580cb01de 0x7f457b8b4500c6 0x1ee43a587091212))) (q (q (w 0x1a1c2de84f50eea 0x2bc629983ed0cca 0x1c24077800101ad 0x29c3a3874b0e02) (w 0x2d14031810d0216 0x13d429983ed050e 0x2bc433286870b7a 0x2bc62a386268e13)) (q (w 0x16f42094b458bca 0x1cfc33487890d0e 0x1a3239fc24d1646 0x2d262df8b4783fa) (w 0xc243a887870825 0xe2449d4b4b95de 0x1e242094b4d8b7a 0x2bd25a8c735169f)))))) (q (q (q (q (q (w 0x2d2439f4b5385fa 0x2d2a39fc53307da 0x2b725a5c3ed050e 0x2d2c2994add82e2) (w 0xf244d886869697 0x7b45a54b558b7a 0x14cc5aa8b490e7e 0xfb45a8473f9682)) (q (w 0x2d2e5a9853316aa 0x2d2a513ca270825 0x2d045a4873f047a 0x2d2e2ab86268e7f) (w 0x1a2c17c8b0b1041 0xc245774b518cd2 0xa1c5a886ed0e9a 0x1cfc124823f1672))) (q (q (w 0x14cc1f6870916aa 0x2bec5a4823b1682 0x1c262908810847f 0x8ec11f8b3b0a5d) (w 0x1cfe0208586847f 0x2bee110821d14e5 0x2ce603080d10219 0x2a9a59dc5470ac5)) (q (w 0x2d26224844d0712 0x2d46162830f0549 0xfc45abc3f70b05 0x2cd60308b3496b3) (w 0x43408580a70de5 0x2ca25adc1d10312 0xfc39f4b5d863e 0x192429086b68e7f)))) (q (q (q (w 0x203c408866f06ba 0x2d861e4838c96bf 0x185a5b1c52110b1 0x151c2b04b658bd2) (w 0x2c960c48b2496cf 0x1ebc3718b5b1611 0x24a41514b098f4e 0x2d4613d8b51101e)) (q (w 0x2d6e162831f1331 0x2d4608680c716a1 0x2da61dd83b90825 0x17c45b5c35b136d) (w 0x1d2426080d696db 0x29c126873b0e06 0x2d44085810d0436 0x5fc0fd81d10312))) (q (q (w 0xf4c58b4b6f850e 0x2c5e468856303d6 0x2dc61e783d30acd 0x1e5c5b9c0cb0999) (w 0x2dd63bc874b0dd2 0x17940f583370d49 0x1d043dc8af7049a 0xef43ba861b0eb2)) (q (w 0x2c7459d85630e96 0x126c2958b6f16e2 0xf5437e474189f6 0x624003803d0126) (w 0x2dc438643d5814e 0x42c08680a707aa 0x13ec3a08063048a 0xf5629585290936))))) (q (q (q (q (w 0x110c24e80ab0861 0x11406586e28887 0xeec1fc83f3099a 0x189c2a385e5076e) (w 0x1163bf81090886 0x2a141fcc07703ed 0x2c1406f800f0382 0x203c3e3832b1566)) (q (w 0x3a443082c3058a 0x1a8c19882df008a 0xb64336878b0d4e 0x934591873b0e72) (w 0x7ec0e881cb0312 0x9ec328823b02fe 0x7fc586404595f2 0x194407d82c28dfb))) (q (q (w 0x1b9a3a0c27b0e1b 0x2c8c39d82e10166 0x12ec08842e1849a 0x1d8c373838d0166) (w 0x7ac19b87550e22 0x174082810305c2 0x1d040d681d700c2 0x186c31086a70662)) (q (w 0x1bf42b185670c46 0x57c0b1804516e2 0xfbc5a2404595f2 0x110c35386a3167a) (w 0x1ce433680a70efe 0x934591810b021a 0x2be414381fb03a2 0x12ec3b18b608167)))) (q (q (q (w 0xfbc2f28b210f66 0x159c30d8b350d46 0x2c3c0598b3b0ac6 0x2ce29883cb15f2) (w 0x203c088c32b1609 0x19445a88a6f058a 0x434063810b01d2 0x186c58b42e180c6)) (q (w 0xb0c19888ef0d4e 0xb840bf81d7035a 0x18c207810b01d2 0x2be402285310166) (w 0x8fc328827b07aa 0x2b442228560808b 0xb8658986968167 0xf5615186350d25))) (q (q (w 0x2cda37ec3d31639 0xccc38581ef0982 0x29c58282f906de 0x624085810d018e) (w 0x594143817f03a2 0x13ec24d8243047a 0xccc3d98b148e23 0x2cec30d870b0e92)) (q (w 0x1c443a0cb710ac6 0x8fc24d84fb0dfa 0x1c460228243047a 0x2c6c3e3c7370f5d) (w 0x2c3625d80d695a3 0xfbc059861b0d45 0x1c1c3b58b0d0e16 0xccc56881ef0e6e))))))) (q (q (q (q (q (q (w 0x29c58282f906de 0x624085810d018e 0x8f4143817f03a2 0x59429883cb0486) (w 0x1bf419988ee8167 0x186c4c74b0f95a2 0x2c3e58785631676 0xccc30d8ad10ac5)) (q (w 0x2c3c1f786a90d46 0x1c4429880b30796 0x90c11e8165047e 0x19b43534045808a) (w 0x1b6440840b38666 0x126c44c47118d82 0x203c3668858961f 0xc741524b138e22))) (q (q (w 0x25ec5af4b15858a 0xf4c2b04b179626 0x2cde2f486b89643 0x2d1642c885116c6) (w 0xe343b287950999 0x11458b4795888a 0x2d463608820962f 0x151c39f4b63903e)) (q (w 0x2dde19583d496df 0x2d1642c835d1689 0x1c5b78b6316ee 0x5fc022823f0972) (w 0x43405380c70312 0x2c5c0b281d10216 0x1c0c586874896f3 0x117a381c4130f06)))) (q (q (q (w 0x2dc45874b0d8866 0xe3458d8566961f 0x32c3c187630f1a 0x2c3c29887030826) (w 0x42c030810716e2 0x2c243c78b728e07 0x1e542b38b1b0f5a 0x1840e787030776)) (q (w 0x2dc4583810b020e 0x2d8425d87488e07 0x1d8c3c68b1b0ace 0x1d8e5b884130f06) (w 0x2c6c3cacb3b0369 0x1bcc37387af0e46 0x2c260eb810d014e 0x1d8e58787630a61))) (q (q (w 0x1a4c19882f906dd 0x2d14410866f157e 0x13c41f88a7f16c6 0x2cfc1614b0f8972) (w 0xbe41b78331136e 0x2d14410866f0d26 0x29fc328827b16c6 0x1d8c587853107d6)) (q (w 0x2c1c25c8b09039e 0x8f438180e916e2 0x73e14381650492 0x151c3d387210369) (w 0x75c2b385651636 0x2dc40e78061166a 0x11411f8b79160e 0x11658b823d02ca))))) (q (q (q (q (w 0x73e32486c11579 0x10c422180b10211 0xb6c34485570c4e 0x219439c8b2305be) (w 0x130c0b1852b049a 0x7ec3328af7097a 0x14a42078b1e8887 0x1cf4039824d0126)) (q (w 0x1c04383877f0dfe 0x2cac06b803d16de 0x110c085810d014e 0x130c0fd81d10312) (w 0x110e3328af7098a 0x21941988adf1001 0x1c0e11d815f0a56 0x6d439486f101dd))) (q (q (w 0x2cd4390c5650a8e 0x42c08680a71656 0x2c1c3328af703ae 0x14c41f786a28ec7) (w 0x7f4344477f89f6 0x18c3b14abd8b7e 0x1dfc3a38739049a 0x130c14384430e06)) (q (w 0x2af457b84bd098a 0x1d1c38044438cca 0x42c08680a701ae 0xdba381c1d10312) (w 0x1c2c34287398666 0x5943bf87030e82 0x131426182870886 0x199455e8af7097a)))) (q (q (q (w 0x24c20787468887 0x1c0e33f8b4a8127 0x2b923a0c9b10d11 0x1c0c3a0476384f6) (w 0x7b43a18309071a 0x1d3c0398093049a 0x10c43b386ff0e7a 0x1c043838705007a)) (q (w 0x43405380d71656 0x13141438b410216 0x7440fd84c3097a 0x70c4d9403d8312) (w 0xb0c58280739036 0xb7c381409384f6 0x1bb417e836f0e82 0x1d9c26184c5071a))) (q (q (w 0x35c38087070862 0x8f4085810d014e 0x7440c4803d02ca 0x130c25e828703f6) (w 0x35e0538b2a807b 0x4e4586816b0f95 0xb0c03980930d76 0x1ce410864904f6)) (q (w 0x3a126c1c51035 0x24c03984318066 0x192413d82c3049a 0x37c00740739042) (w 0xb0c12680730127 0x9ec17e836f0662 0x159a039c8210c92 0xcfc1c6836f0d0a)))))) (q (q (q (q (q (w 0x1cb437687550ec2 0x19a457880728dff 0x29405880af0dfe 0x130c26281c9000e) (w 0x3a40b28b070972 0x2cd439081d68163 0x2c1c058800300c2 0x3ec03940b182ca)) (q (w 0x12e426184c50dfe 0x1cc3348af080e7 0x29405580a90dfe 0x42c08380611656) (w 0x13140e482870162 0x90c0b28b070986 0xf42218249047a 0x2064588823f008a))) (q (q (w 0x11600d81d6807b 0xcfa039c1ff168d 0x1cb43aa80a58efe 0xdc416d80b18e16) (w 0x38c24b423f86e6 0x110e3198b05110e 0x110c37fc5e90d79 0x9ec161824d038e)) (q (w 0x2084221c649049b 0x13c444c83f114fe 0x1924290824c8e03 0x20bc0718b04849b) (w 0xfac53f824d0e07 0x93638085311606 0x7540ec817f00c6 0x8fc10d83350446)))) (q (q (q (w 0xbe40e4852701d2 0x8fe1b8833106e6 0x75407d817f0499 0x2c410d83350446) (w 0x149c11f810b00c6 0xb6c19882f90392 0x1a0c1b9830506e2 0x2c61b984c5097a)) (q (w 0x8140ea8b070f29 0x1d6439687270306 0xb6c565423f8eaa 0x1daa126c37106e6) (w 0x2cec57981b50e56 0x8140ea8b71160e 0x9361b9824d0306 0x1c060c4806103b5))) (q (q (w 0x1c1624d8b690a61 0xedc1e585030a61 0x1e1c3c78705099a 0x1d343a887530efa) (w 0x88c0ec8063061a 0xb6c14381e9066a 0x2c4126837306e2 0x2943a440b1850e)) (q (w 0x186c58381b50e46 0x8140ea8b3b0ac6 0xb6c11f8acb0306 0xa1c25d84c10986) (w 0x19bc3608692814b 0xcd4410881f047f 0xdc417c84b9014a 0xf405884c306e6))))) (q (q (q (q (w 0x2c60d681d8814b 0x10cc3e4817715d9 0x76a126c813063a 0x2902382c10d158a) (w 0x29401e8801063a 0x1c1e0b28800814b 0x1c8621980e308bd 0x12e40b1824d0e0d)) (q (w 0x28ac582424d814a 0x1b6413682e08e7b 0x1a9a170c81f0f92 0xc7417047418662) (w 0x58c12684c30e0e 0x29625c80a502be 0x104c06586e90f09 0x93602e80631692))) (q (q (w 0xb8638282f915dd 0xfb459c8b4d049a 0xf241e6893a8e9f 0xdcc195880e8ecf) (w 0x2ce4126870505f2 0x14bc1f6874f0ece 0x936052803d0a66 0x110a3a7c4fb0d4d)) (q (w 0x7540bf870301f6 0x89c19a822314e6 0xc14198872d0436 0xdcc1b88b5305f2) (w 0x14bc27881c90a4e 0x104c3c1803d1002 0x14cc29783ed16aa 0xb82221c063014a)))) (q (q (q (w 0x14cc5aa852f07da 0xb86052803d0886 0x110e5b083c9144d 0x7542b3822315a5) (w 0xcd4565470385b6 0x1df43c38b690a06 0x60c186874d0ea2 0x110c16d83ed0e06)) (q (w 0xdc417c870500c6 0xfb4380828706e6 0xf440085330a5e 0x1a9201ec2e1014a) (w 0x25ec01e40a58cda 0xca42e788a8807b 0x25ec126803c85c3 0x106404f403d8e0e))) (q (q (w 0x176c4c6424d8116 0x140e27587d48887 0xf640c897b0079 0x1c0e1e483cd10d1) (w 0x5b454982630701 0x170a382c6cd06a2 0x17923a8c7750f5a 0xad4243477d8f76)) (q (w 0xc1449342b58d7a 0xf63d4803c8f07 0x20523c2c6670d15 0xbf439c403d807a) (w 0x8f412187348e73 0x221e07181108f2b 0x164a44cc33506e1 0x2aaa49dc5ed0386))))))))) (q (q (q (q (q (q (q (q (w 0xb8432586c106aa 0x1b04170498d8d82 0x2c641318a929363 0x289e366864b0696) (w 0x2ca2515c5230789 0xd241be4a4181c6 0xf601e881c957b 0x1af2562c759067d)) (q (w 0x10cc2434ad38c62 0x1d1c3c884cc95bf 0x2bb60d681d695cb 0x111a577c0b30e15) (w 0xd145494af18852 0xd145414af38d9a 0x2a0e366826304ae 0x2902583c5470ac9))) (q (q (w 0x1ee42f24a41863a 0x2c3e1e686869613 0xe02588c6710789 0x1a8a58bc26d02e2) (w 0x8d40fb4b198bb6 0x18c433985950b22 0x2c7e34b86930b9e 0xf12591c075013d)) (q (w 0x10ec0494b3591be 0xafc01181c5090e 0x9ec32180fb127a 0x1dc54f40938592) (w 0x71c0fb826502d6 0x274c53782bf06a6 0x190c0e4809301f6 0x24e164827b1446)))) (q (q (q (w 0x5440fb826515c1 0x274c5378353028a 0x190c164809301f6 0xe6a049ca2300b2) (w 0x51622d845d07ba 0x1a42570c9091041 0x8dc54b4b3f8ce6 0xb861708abf1246)) (q (w 0x24f2049c0930079 0x165a580c0fb1602 0x173c3484b418bda 0x190c1648b00968b) (w 0xf12049c03d0126 0x2c0622d845d07ba 0x1dd25a3c35f1525 0x1de25a4c4fb09ea))) (q (q (w 0x165a5a5c4fb09ea 0x116a481c5eb1206 0x14ba5aac4330916 0x147c1e24b618986) (w 0x2dce07d889e96c7 0x7da208c4110a65 0x1c1a5bcc26304ae 0x2dee049803d0dbe)) (q (w 0x1c1c169815f1469 0xf601e809316f6 0x3a049c259013d 0x2a8414f42d381ba) (w 0x2dee21d800e9543 0x2dca5bec6650d45 0x1e409c4b7f84f6 0x173427388829703))))) (q (q (q (q (w 0x964044809e9707 0x29261ac8a48970b 0x2052372c0e30dc9 0x20c04d403d807a) (w 0x2e261f483c4970f 0x111a5c5c30506e5 0xf7c1cd4b8d8ab6 0x2d665ac8530971f)) (q (w 0x170c1c787690f59 0x1124102801d1723 0x2e562ad8af09727 0x21a62de838910d1) (w 0x160a5cbc05903c1 0x2d645ccc3ef07d6 0x2e6e03a800e96b3 0xdca5cec5e714e5))) (q (q (w 0x145c23e4b9f848e 0x284e2d68a129743 0x2e8e1c580d10899 0x186c35e85db0b09) (w 0x164a5d2c68b0cc6 0x18fc34c859112ba 0x2e9e181868892bb 0x14c200847b0765)) (q (w 0x139436b88d288f7 0x296636d8a589753 0x1a9a5d5c64b136d 0x1b5c3474bad89e2) (w 0x2ec626e8460975f 0x19c45d9c5c70d1d 0x28465088a36976b 0xeca51bc64f14c9)))) (q (q (q (w 0x17a45414a6587fa 0x12452b4bb78c8e 0x2ee6368865c94af 0xae25ddc5bb0ac1) (w 0x1b144db4bbd8382 0x284636c8a10977f 0x15c25e0c6d90fb5 0x1d841c74a6194c2)) (q (w 0x175434a4bc38dc6 0x2f1e190837a978b 0x2f262e581a30add 0xa925e5c6410cb5) (w 0x16ac32d4bcd8356 0x8c2c94bcf8c82 0x152c2b74bd18b22 0x169c2a5856c97a7))) (q (q (w 0x224114809a97ab 0x29b611b8a6c97af 0x3c45ecc0f7001d 0x2f760e28a1a97b7) (w 0x71a5efc6d11419 0x152c5e84be180a2 0x196a5f1c6410b4e 0xfea5f2c6410b4e)) (q (w 0x223c5ef43f587ea 0x8bc18843fb8b8e 0x5b41a8837f0d72 0x18fc555422f92da) (w 0x1adc5368960911f 0x232a536c3550d72 0x137434b4be78912 0xae4026815a97d3)))))) (q (q (q (q (q (w 0x5f60be8a4497d7 0x29aa4d1c3271345 0x37c49f4a4581be 0x50c0a48130927f) (w 0xc1403983728287 0x126c25084488293 0x2fbe069844a97db 0xe141bf82ef11b5)) (q (w 0x2fce2a5863c97e3 0x116a5fac6650c4d 0x10c25fbc4590062 0x2fe6152829f04fe) (w 0x117a5fdc165020d 0x1b7429c4bf997f2 0x2ffe2f886b897fb 0x1a4a600c6e10a79))) (q (q (w 0x108429f4c03864a 0x1bfe32386fe980b 0x297a603c08f02b5 0x144435c4a5f8c8e) (w 0x84c0d44c098bde 0x303619286969817 0xa925f8cbf10549 0x117a607c19d05a2)) (q (w 0x144c6034c118ad6 0x17bc29186b8980f 0x30563658a249827 0x305e321848b0901) (w 0x196235fc6bf111d 0xf7422e488f8c82 0x97c5044c1988b6 0x307612483709837)))) (q (q (q (w 0x307e32085ab0cb1 0x14fa447c5a7111d 0x3e453b4c2182f6 0x11f4029848094ef) (w 0x3e41d5847e9847 0x10cc2458c22984b 0x190c48c4c278c86 0x30a607c84869233)) (q (w 0x190c24686dd0cb1 0x30b620d85429857 0x2572617c16f0a79 0xa642b7495d8bd2) (w 0x171c2e6839a9863 0x30d61d584869867 0x303a61bc40d0a59 0x18c0864c0f863a))) (q (q (w 0x30ee21b845a9873 0x185259fc5c7167d 0x14144794c3d8456 0x310636d88c6987f) (w 0x310e2838675096d 0x1a3a622cc23001d 0xf5c1ed84590c66 0x311e21c8c2287b7)) (q (w 0xa4225bc4d3096d 0x130c4a64c498606 0x107c03c80a29897 0x313e19588b6989b) (w 0xb825b6c6c116d9 0x17cc30842e18d82 0x314e1da847c98a3 0x259a62ac4c3088d))))) (q (q (q (q (w 0x302c2b649678872 0x172c2ba4c0b8ae2 0x316636b88b698af 0x1a3a62dc6510585) (w 0x317633785c70d82 0x278a62fc2250bcd 0x137422c49e38c96 0x318e0df82be98c3)) (q (w 0x2cca632c6dd142d 0x16ac4ec4b338c96 0x31a625c869498cf 0x6d2635c3d70c25) (w 0x8440d44c6d8e4a 0x46608c80c498df 0xb0a638c5cb0add 0xa7a639c64b06ba))) (q (q (w 0x6744994c75858e 0x24bc6394c77858e 0x161c2c181ad0bb6 0x31e6181836e925f) (w 0x25844d983571561 0x99412c835783ee 0x12041d78b7a9563 0x4c25bdc64d08fe)) (q (w 0x22d263dc4e300f2 0x94c30848b5849e 0x31f634b83190bda 0x164263fc64f0575) (w 0x126c1de4c818c8e 0x193c4a04c8387a6 0x17a432385969283 0x321624786588b2f)))) (q (q (q (w 0x321e2b6820f1315 0x22dc34786310ade 0x6ca644c6d10b8e 0x322e2c18587044a) (w 0xa82646c1030a61 0x323e13d82c901c6 0x324619286d90d2d 0x324e06680d50de5)) (q (w 0x11da4dac4c31369 0x10e461f4477816a 0x2f140fb4c3f89a2 0x2f161ac83531252) (w 0x7da5d5c3551755 0x1a4c347821505ce 0x1ec63d88292992b 0x2e8632484391741))) (q (q (w 0x1a3264bc3070d15 0x326618382910406 0x219a64dc3eb074d 0xcc41b74c9d89f2) (w 0x328625c8908993f 0x3944ce4ca388be 0x66c01281e2994b 0x329e1ac82b8804b)) (q (w 0x70c5184ca9836e 0x29263278a489463 0x111a655c5bb0ac5 0x22942374c6998d2) (w 0x104c3c487b8914b 0xf2c351877f0bca 0x13e40b285310a5e 0x32be2e688a8995b))))))) (q (q (q (q (q (q (w 0x26da658c1a313a9 0x1dea4dbc5e90c8e 0x1b1c32d477b8e96 0x32d61ef83989967) (w 0x1a8a65bc6330901 0x221265cc66509f2 0x170c3444cbb8986 0x32fe32386b6997b)) (q (w 0x279a0ddc1bb1681 0xd2c47d49e782be 0x330620183b29683 0x3fc2394cc38b26) (w 0x295c66187c0998b 0x1914167865e8f83 0x331e26184489987 0xdf2474c2f911d1))) (q (q (w 0x191432d4cc985f2 0x33362298bd49997 0x2812667c63308bd 0x17c45454a05818e) (w 0x334e1ff854299a3 0x133266ac66b0c4d 0x13e44a844cd8796 0x2141ac815a92a3)) (q (w 0xfac30e891699af 0x193c5184cd98efe 0x336e1408a4a9463 0x18e42398a3f1149) (w 0x193c15c82bb01d2 0x5941b94a3f89f2 0x25762d5895c99bb 0xe6266fc4c313ed)))) (q (q (q (w 0x12245444ce18066 0xc9446f4a898866 0x305e2198c1699c7 0x338a4dbc6c1136d) (w 0xb1c5034ce38db2 0x29fe2ce8a7e99cb 0x2b725b7c59d16dd 0x19045e84add84da)) (q (w 0x284e3238a1297a3 0x2fca1edc3d907b5 0x1b441fd4bf38c82 0x31ee0bc8c7a87f7) (w 0x1e620ddc5ad0375 0x167459d479989aa 0x21a6263886899cf 0x5f2674c2c51469))) (q (q (w 0x58460e417d8db6 0xad632482b4983b 0x31f2536c64b14d9 0x240374c7d8b5a) (w 0x131c5a6406d80da 0x1d9e1e5876680df 0x1c0a5a6c5b11911 0x19241704703898e)) (q (w 0x16842d1884685c3 0x12ec26083bc9913 0x24de2a3893699d7 0x3042627c4e5189d) (w 0x1a4c34b83d50c66 0x3046071832b09d6 0x18cc22f8033171d 0xcac46983d50d2e))))) (q (q (q (q (w 0x1f721eac4eb01c6 0x167449b4ced94a6 0x33c60c6829499df 0x33ce0d8805d03ad) (w 0x301267ac6c31245 0xb3c32d4c058d96 0x99430c4cf78c8a 0x2b6c3474cf98b9e)) (q (w 0x19c426c88d299f7 0x33f63c487ac91a7 0x22f267fc3df0d2d 0xf7467048bd8592) (w 0x15b4681c56f1a03 0x11c2682c5c707f6 0x33da683c42f01d6 0x124c29e4cf78b6e))) (q (q (w 0x2cc63258b309a13 0x32fe33786c5197d 0x342e337864b0c79 0x34362e783290d2d) (w 0x43408580a7164d 0x3446075846e9a1f 0x3ac492c3a11249 0x1402689c86708da)) (q (w 0xb4a68ac7490f3e 0x264c22342d381ca 0x743c14d17898e 0x1e0e22484470d16) (w 0x18f268cc1fb0325 0x14f2356c6af0d5a 0x138c29f46af99a6 0x12246304cd38836)))) (q (q (q (w 0xb2c0df8a4c9a37 0x347e069879c9a3b 0x2e7a63ac27b18e9 0x13f43514b9f82c2) (w 0x1dcc1d34d218cd6 0x13f427f870a9a47 0x21be139886e9a4b 0x349e20e84170789)) (q (w 0x117a694c6c31661 0xf2c2974d2b8c6e 0x16d466143cb8a62 0x33de3688cf68b6b) (w 0x1336266874b0f2d 0x91e58182470e15 0x17122fec5fd0c25 0x151c49b856307a2))) (q (q (w 0x6dc0fb4d2d830e 0x18a431a8673057e 0x19437186f69a5f 0x644377871c8def) (w 0x1cc439281b29a63 0x34d627f86a89a67 0x10ec32880f50901 0x4dc09f81389a6f)) (q (w 0x33fe1ee8cfe827f 0x2efa69cc1870529 0x18d43474cd199a2 0x85c10a81389a77) (w 0x1d1c3c884c8842f 0xa4c00d8d309a7b 0x7bc5624d3f8522 0x35060c58290958b)))))) (q (q (q (q (q (w 0x1de26a1c2c71331 0x17926a2c4f709e6 0x6dc4a44d478442 0x1af243ac2b910ea) (w 0x193c631494986aa 0x2ee63228bb898c7 0x164a652c2c71949 0x1dbc1d34d498b4a)) (q (w 0xebc6144d4b8ef2 0x35363178aa09853 0xaf26a7c0c9164d 0x1ad25f0c2bb17c2) (w 0x1bcc6914d518c8e 0x1df639b877c9a47 0x354e161839f13c1 0xe626aac64f0b32))) (q (q (w 0x262c2b64d578062 0x191c5df4d598ade 0x356e26f853e977f 0xeca6aec16506e1) (w 0x10cc68d4d5f891a 0x13742198bf69a37 0x80410285629ac3 0xbec18087369ac7)) (q (w 0x9cc13a88d49acb 0x35a610083729acf 0x1a1a6b5c71b0e61 0x28926b6c667097e) (w 0xdc26b7c64b06ba 0x18bc14e4d7182be 0x35d602a83b49ae7 0x1a226bbc17f0521)))) (q (q (q (w 0x12f45174d798cca 0x35f60c382909af7 0x2aa26bfc427088d 0x10942244d8181a6) (w 0x361602783b49b07 0x33c26c3c02f0351 0x9cc1484d89819e 0x36362ee86a29b17)) (q (w 0x33c1c64d8f89f6 0x76a6c8c9c9052a 0x322a6c9c1830486 0x36562a38b6f08d6) (w 0x10dc14180f113f1 0x3ac065810893f3 0x6241c585649b2f 0x366e1d18a7e9b33))) (q (q (w 0x89439b4d9d8362 0x368611181d89b3f 0x368e43380ff1109 0x369607580ed0de5) (w 0x369e33482ff0d11 0xeca6d4c2c710c1 0xe1c4754dab80a6 0x31e60b28c789b5b)) (q (w 0x1cd26d7c2cb0705 0x36ba6d8c3350666 0x109c68b4daf8692 0x36ce1f983bc9a2f) (w 0x36d636d84e51819 0x16126dbc4210c29 0x13142084db98c36 0x36ee27983bc8823))))) (q (q (q (q (w 0x36f611182270b09 0x24b26dfc0290731 0x3b4084492d8506 0x10c0ec4dc180ba) (w 0x37161d38dc38076 0xef43b68da508e2 0x14546944dc78e92 0x372600f81da9a53)) (q (w 0x219c6e5c3f108e1 0x373e3618aaa9b9b 0x88c16d82010e69 0xdcc0ec81db0dde) (w 0x3fc08080ed06e2 0x4146b481929ba3 0x11c26b4c1d903aa 0x374e6d286f30746))) (q (q (w 0xef41c7849b15e1 0xdc3754dd58ed6 0x6c60d883a303b2 0x56c0268233038d) (w 0x375e0b78c7306ba 0x1d1416f82dd06d9 0x111c64185609bb3 0xfc425187790712)) (q (w 0x109c6e8886708e2 0x376431380cb01a2 0x109c6e986ef0dd2 0x151c0d880cb01a2) (w 0x189c3408ce68363 0x1d4c6ec830d031e 0x1bbc16d8d630e3a 0x3fc5b7837106e6)))) (q (q (q (w 0xb8c25246818a8e 0xe24590844685c7 0x21144c68842894b 0x29fc1f985e69643) (w 0x2c6c67381cb14e6 0x376e57d87af0f76 0x1cd41de84fd0165 0x339c0e58a730bba)) (q (w 0x1bbc3d78ddb1636 0x367411e82431ba6 0x129406580d11637 0x29ca6eec4270a8e) (w 0x1de468981cb07ee 0x2d4c22284bf0aca 0x8f412184270e6a 0x34437486ef0a8e))) (q (q (w 0x12946ee81cb8196 0x377621385471b3a 0x2dde36b84e516ed 0x1de41b780ff1b99) (w 0xbf431384bf05be 0x1ba439a866916a6 0x32c06884270dde 0x377e24f86269b9b)) (q (w 0x1bbc3cd8dd90996 0xe845ab4de19ba6 0x109c6e983bd1a26 0x1c2c2df8ce696af) (w 0x28ba6f1c1af039a 0x378c53981d50306 0x151c332862704ee 0x219c23883f11a2a)))))))) (q (q (q (q (q (q (q (w 0x12fc5ab80eb1b2e 0x378e6ce8547084e 0x2df26ebc5151bad 0x13fc2368de587e6) (w 0x37a628983c49bcf 0x1926f5cd0911be 0x2c746734ded82c2 0x11c40e88bed07e2)) (q (w 0x2c6c0758d9710ce 0x112c1c58449079e 0x9dc3134def884e 0xfc467388d10cfe) (w 0x365c433847103a2 0x37bc25f8b5701d6 0x11241e785471b3a 0x8f4213844b0716))) (q (q (w 0x37862138de09bdf 0x1d2e3a587970995 0x36945f6879b0995 0x112c1e7847108da) (w 0xdb23cbc4270892 0x6d431382230d06 0x1b9c37787231bb2 0x7640ed80ed0ab2)) (q (w 0xe2c2138d970212 0x132c1dd83a68ab3 0x75c2af86888d07 0x1c8c39a81b50cd2) (w 0x3b41b486e70dde 0xe2c6cb8109021a 0x1e5a6f8c23d0486 0x36943b9879b0d06)))) (q (q (q (w 0x112c1e7810901da 0x37826f9c4270892 0x112c1e782871b2e 0x150a6f0c4270892) (w 0x37d6511842102e6 0x378c40f86d71bc2 0x11241e784b91bde 0x194c23184930716)) (q (w 0x109c22588170882 0x37d26f0cd9d0a8e 0x12e440f8df30dae 0x378e40b84270892) (w 0x14542368de51041 0x288c210853b09e2 0x12e42138dc70ab2 0x156625f838b079e))) (q (q (w 0x144c6e3c0790789 0x14ec0518df38a12 0x37c43e480590842 0x5bc2ac823b0492) (w 0xe2c22484b91bc6 0x110432984630926 0x3784213844b102e 0x151c656453b850e)) (q (w 0x7a46b1833f0c36 0x35741b982db061a 0x326c236430d82ca 0x37bc6a285310ab3) (w 0x112426183cf061a 0x1dcc374810d00c6 0x1d4c37387551b4a 0x41c07680eb0dde))))) (q (q (q (q (w 0x109c225838b02ca 0x14ee143853b061b 0x1f72656c5151809 0xa1c0d8853b8a76) (w 0x11c26eec53b1bba 0x370e6d286f31b86 0x378623883f1074d 0x219c23883f11b89)) (q (w 0x370c3b98dd1084e 0x378e06580d1084e 0x1ae26f7cb7710a1 0x17a428a835d0d96) (w 0xd744db4df190b2 0x37bc5bb8df09beb 0x21146fa883e96ef 0x1cc40598b771086))) (q (q (w 0x219c08081d702fe 0x351c0524def818e 0x37de6d884ff1be3 0x1cc2590cb771641) (w 0x5fc5904b779bee 0x3784063810103ae 0x6d46f784f116ee 0x1bbc3b987bb0e46)) (q (w 0x109c37986e90dce 0x8f412180cb01a2 0x1ed46f8873096ef 0x129430d86a49bc3) (w 0x37be3dd83bd1a8e 0x1ecc31184a50e91 0x29433685e505ca 0x37bc3898737021e)))) (q (q (q (w 0x5fc59084fd021f 0x10c1b3836903ae 0x11c408584f107e2 0x2ddc076805d10ce) (w 0x90c06580c7084e 0x1a22389cde3047a 0x75c30d855705fa 0x1c8c0da8dcd0e62)) (q (w 0x40407686e90dce 0x8f412180cb01a2 0x1e1625f87849643 0xda43c2810f1a29) (w 0x348c02e810b06ce 0x2c84433847107e2 0x344213871300de 0x378c11e82430196))) (q (q (w 0x2c6a037c53b1bba 0x36740d884a50396 0x32c06884270a8e 0xfac25d8778821f) (w 0x14c423683cb0a5e 0x1d9c29941b1884e 0x6c427b8d4519d6 0x5940768da50dd2)) (q (w 0x13dc02e8d228397 0x72c43384710216 0x1bc0878165084e 0x14ec06580d1050e) (w 0x16fc344406f8fba 0x14ee1f88d22821f 0x2c2389c0cb01a2 0x2b9c1a482b90476)))))) (q (q (q (q (q (w 0x2c640782c5063a 0x1aac14e82c51021 0x7640ed858102fe 0x1aac4448dda8d57) (w 0x1aae138832b1136 0x2d6c57380df159d 0x1aac403832b16ba 0x153c086815f0162)) (q (w 0x5bc1958dea8d57 0x2b3e35388108ecf 0xcac44d87670db6 0x5ac57347678ca6) (w 0x1f3c40382610656 0x9b457347678ece 0x224440787d5063a 0xb6435580630ece))) (q (q (w 0x12fc313874505be 0x112425c84bb093e 0x1bc14384630882 0x11b443380eb01d2) (w 0x12642138547094a 0x127c4e785648d57 0x1d123b3c0c7088a 0x31ca171c61f05c6)) (q (w 0x204413d817f15da 0x189c3358b5d160a 0xa1c195876705c6 0x31c213886701d2) (w 0x203c0b680b08ecf 0x199c17186268163 0x4043b380b1097e 0x36943778b570d56)))) (q (q (q (w 0x109c2a38d99094a 0x3ac074806f050e 0x2042058c86701da 0x193c3b142e3847e) (w 0xd2444b86ab90a6 0x3682171c32b05c6 0x19b419b810315f2 0x1a8c35481038a62)) (q (w 0x12e407484cb05c6 0x34a440842e38cfa 0xb7c3a24767900e 0x193c1a487628fab) (w 0xf3c03782e2912f 0x1d546d2879b0892 0xfcc1f583bb0dce 0x3b4225838b1a46))) (q (q (w 0x11b4058886701d6 0x2a0435542e3884e 0x214444b880e8d57 0x273e1a486aa912f) (w 0xb8c44b8b7d1002 0x112c1c58d2307e6 0x3a4213846d00de 0x2c443380ed01d6)) (q (w 0x76c10e81b485c7 0x31c0884b1b83ae 0x1b9c3918b1b02fe 0xb8c08080eb01a2) (w 0x2c8643380ed0162 0x31cc0e189b31609 0x273c405881104f6 0x225c69183f316fa))))) (q (q (q (q (w 0x1c8c58d817f1642 0x31c06881010dce 0x3ac07680b105c6 0x109c433846d01d2) (w 0x1c540b440b180de 0x18c1f8852b077a 0x3ac6cb8471020e 0x1bc2248bed16ae)) (q (w 0x12946cc8d9d0162 0x1d9a171c4270a8e 0x203a44bc32b1652 0xc7424249cf8f0a) (w 0x121616282b90576 0x2c8624281ad1739 0x2c825bbc06303b5 0x7b444b89cf0692))) (q (q (w 0x189c138874505ba 0x13cc25184fd0f66 0x2d5c37386ef0776 0x129417180c70196) (w 0x109c2a38d9d1b32 0xb8e058806f050e 0x1e5c3c883f10e8d 0x112c1e78bed0996)) (q (w 0x33aa3cbc4270892 0x13dc08387b39b4a 0x225e21384490a56 0x3694379805d0211) (w 0x11c400283a6939f 0x1d246d289cf0eda 0x3a4355476d877a 0xfc427f84710692)))) (q (q (q (w 0xe2c400876d084e 0x11242258bed079e 0x10c0eb46ab884e 0x10e076805d08e2) (w 0x11c439181011635 0x109c02187130dce 0x2002389c0cb01a2 0x19a4184476d80de)) (q (w 0x1db2590c68d0d0e 0x31c389817f162a 0x1bc05882e30d56 0x1f8c62087e88163) (w 0x36945ab8ceb097e 0x112422584b90716 0x18a407680eb084e 0x1d8c32787e70a8e))) (q (q (w 0x2ca2171c0e90692 0xb8c355c0c7063a 0x1f9c2a383a1094a 0x3a41a487630c9e) (w 0x1f6c213886708da 0x2faa171c0b100de 0x37c49f834917b6 0x153c18e817b1546)) (q (w 0x13c403787db058a 0x225c3f184490972 0xb8c213844b0716 0x1b845f847138162) (w 0xa9435d817b025e 0x113a3b1c54f063a 0x31c3b187e3144e 0xb1417184f10e26))))))) (q (q (q (q (q (q (w 0x2c403787db08c6 0x1b6c2728d0880df 0xd4465f40b182f6 0x1c4e3c884ca85c7) (w 0x3b43b1c0eb1785 0x1a8a551c3cf0edb 0x313a58ac6950cc6 0x21344228b298dae)) (q (w 0x1aa45abc27b18e6 0x5940d6858106ce 0x7c59c81d703b6 0x1cc25cecbc3002e) (w 0x76c10e87250486 0x5c00f81d71636 0x2fae07680b31546 0x1ca43c587710d05))) (q (q (w 0x2ce458d81650e46 0x2e745518017003e 0x3a4213846d0cfa 0x1a0e1e780ed01d6) (w 0x1e9c5cec6691979 0x2fc625f87470e16 0x2164620c27b18e5 0xd9c3548bf1189f)) (q (w 0x6b40d785810486 0x2ce40eb81db06d2 0xe845e18017003e 0x19a43444cbd879e) (w 0x1cb41dd84cb197f 0x1e343b885c3074e 0x1c8c39482430f16 0x76c0b28369043a)))) (q (q (q (w 0x7c59c81d71636 0x1a0c65e8aa3002e 0x112422583cf1002 0x3ac074842708da) (w 0x6d2341c86701da 0x34640c981d903d2 0x1e546e8478b9636 0x3ac07686ef0166)) (q (w 0x80419f836a997b 0x34640c981eb03d2 0x19a4263868a83d3 0x2d5c6278dcd05fa) (w 0x6bc2bf82430f2a 0x7a40eb81db035a 0x1e2c40081b1197a 0x1ba439187550e3a))) (q (q (w 0x3fc08086e70dde 0x1bc143868301a2 0x219c07680eb01d2 0x2b9a0f4c42708da) (w 0xb14547433f863e 0x1a0e0eb81ad06d7 0x112c5518017003e 0x109c43380e90892)) (q (w 0x5fc16282a4951f 0x76c11d8afe9b2f 0x40457fc31d1b2e 0x219c0f48a8f018e) (w 0x13fc3a341e980de 0x19f4265879116ae 0x15f43134a8f8a56 0xb6c2bec2dd014a))))) (q (q (q (q (w 0x5a41228bf11a4a 0x13fc33283bd0e2a 0x203c13d8dd71022 0x8742958427100e) (w 0x5a60d68a8f0aee 0x9163a38bf10e25 0x1c3c37680ad05c9 0x186c34485c30f4e)) (q (w 0x13fc2c18c4f0c46 0x90c1b3824507ee 0x3a4547816906d2 0x8740d6852b08d6) (w 0x5c00f81db03ae 0x37041e787631672 0x1124037844b17da 0x2042056c1e9084e))) (q (q (w 0x2d5c62741699882 0x90c2e1872d197e 0x1d2427f816906d2 0x2b458d87230f1a) (w 0x6b459c852b01d2 0x7c0ed81d7043a 0x11241e78763002e 0x1bc0f48bed1b82)) (q (w 0x7c34184270896 0x1bc0748763002e 0x112422583cf1b82 0x18449840ad884e) (w 0x2b4238810907e2 0x11242258bed079e 0x2b60f4806f084e 0x1e5412182fd1739)))) (q (q (q (w 0x16240d681691ba2 0x375426583f709fe 0x1ba437980e91a8a 0x1e2c37187910f5a) (w 0x1b9c39186ef0e3a 0xa1c07680d10196 0x91623581010936 0x3c0fb8cd70101)) (q (w 0xac1088113022a 0xcac09c81110266 0xb96403880f02de 0xccc336857d06dd) (w 0x374468c879503ae 0x130428082e50afb 0x9141db83c7098e 0x7a427884b90936))) (q (q (w 0x1e7c07f80e9018e 0x1bbc38e878b084e 0x40406586e70e46 0x1bc07680ad01a2) (w 0x13944074245850e 0x15f4172c80705ca 0x31c278850112ea 0x1e2c3cf80ff01d2)) (q (w 0x1b9c39186ef0e3a 0x15f614380ed0202 0x15f2341cb311021 0xf1c1e483d10a66) (w 0x111c3b683b70772 0x7a40378427048a 0x2b407f80cb01a2 0x2b408080c715fe)))))) (q (q (q (q (q (w 0x1bcc68c8042848b 0x3a1dbc71f1b86 0x3dc088857d834e 0x446172880f01e2) (w 0x20241de83c7098e 0x19b42c086a485cb 0x34643ca836703ae 0x1a7c1b6470f8e3a)) (q (w 0x15fc0c986270402 0x1c3c0ec81db1bb2 0xfc43778d230e3a 0xd9c38d8de08e1f) (w 0x37140fd823d1a32 0x42c38783a30086 0xedc3b9847107e2 0xdbc2bd8b428e1f))) (q (q (w 0x1e546d8866d014a 0x15fc31340a58486 0xdc46b48dd90d3e 0x1bbc691871d014a) (w 0x296387805d020a 0x31c278850105ca 0x34406583b70f46 0x11c41f8828700de)) (q (w 0x7a424d8427048a 0x11c41f88ceb015a 0x32c12283b703d2 0xa1c03780ad01a2) (w 0x25d40884105884e 0x13f41de83c707a2 0xee46ea411189e2 0x31c08882e58a02)))) (q (q (q (w 0x1e8c0f4847107e2 0x3440658245076e 0x4142238287015a 0x4460378809084e) (w 0x32c23883f10149 0xfc4172842701a2 0x32c1db87a308e2 0x7a4088842701a2)) (q (w 0xa1c03780ad048a 0x14cc1e4838e814b 0x1dac052880102ca 0x2b406880cb076e) (w 0x414223828700de 0x34640ec406f884e 0x1aac03740a583ae 0xf3c5e1406f815a))) (q (q (w 0x1be03787dc815b 0x24c2082c0171785 0x11c408483f1002e 0x7a600b810c8223) (w 0x112c22488970a56 0x4540a94245884e 0x219c5f6811085cb 0x109c224844b079e)) (q (w 0x9cc6b1830a8a03 0x15fe3f68187052e 0x3484355c581128d 0x1c3e05987950e8a) (w 0x61c14b83011a59 0x1c5644f87fe8e27 0x9c42bf870f0e26 0x127c69185470c4e))))) (q (q (q (q (w 0x1bbc3a984cb0776 0x1c3e34282968aff 0x3422389cd1f030e 0x2df43ff86cb0a2a) (w 0x1fd41de816f07e6 0x194c2bf84bf0e26 0x3b407484630882 0x112422583cf0972)) (q (w 0x11b44e787af0f36 0x2a8c43380eb084e 0x109c224844b10ce 0x1fd469487fe8aff) (w 0x2b24185471d8ffa 0xa5c13981fd0617 0x1e463f6878b9392 0x1c745f585810d51))) (q (q (w 0x11b41b38369052e 0x112c22488670f22 0x2b3a3c8c21d084e 0xae444e861f0662) (w 0x1f123cfc7ed1392 0xa5c3ff87f5195a 0x5841b3836910ca 0x57c0d687910f3e)) (q (w 0x7c59c81d703b6 0x12e42bf838b002e 0x3a421384490896 0xd7460a457f90ce) (w 0x1c543ff862f0c6a 0x3443f687f5197a 0x3a416b857f01a6 0x15fe329806f10ce)))) (q (q (q (w 0x189c3a282d916f1 0xc9469183810a8e 0x109c26583bb093e 0x1b6c0ba83490dde) (w 0x36943cd87f50ffa 0x11b443380eb01da 0x109c2258449079e 0xa5c10285c485b3)) (q (w 0x1ebc16c8d1f030e 0x112c1e788671b4a 0x219c55184270892 0xb6621384490896) (w 0x2f0c2e2c7130fdd 0x112422583cf05b2 0x109c43380ed01d6 0x4cc08a8b7885b3))) (q (q (w 0x89c19b47138702 0x24245be886505b6 0xb664cd82d88f23 0x1b6c3cfc3250701) (w 0x57c3fa87fd0692 0x1e2e11d83610f16 0x1e8e5be83f30e15 0x192c42983a10e15)) (q (w 0x1e8c1a482c30c9e 0xa5c1388273060e 0x1e2c25f87ef1392 0x75c0ed81ad043a) (w 0x112422583cf003e 0xb6406880611672 0x219c23680e90afe 0x16cc06f084e))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,387322213545590788),(17,1121523314164293729),(18,70124486754712069675851909),(30,1026920227353051177),(33,3837314625581896466439),(34,3837107435808439205893),(54,11275468937),(55,6678478025947689443413),(57,68725651152941),(72,113260906021007),(73,7674633752568625479820),(82,722988418703555085364703068164),(86,3689767687441614946308),(88,76473708689117831549845697),(89,69825297129531),(107,3099287204209620992004),(129,432860274712860713162141143696755713712151),(130,3689691126247949672454),(135,563017030409093165),(136,2028476196176672308781893372002324),(140,8080619758073133826195),(159,1004423675800354956),(161,1004423673317326988),(162,8412688192243149996164),(164,563000535318634528),(180,7084364967106554347584),(190,1139534413736378513),(216,14610258207224705490976),(221,1108012515215138985),(229,2109620691987370612871330703491076),(231,140204712845502),(244,37935298805765),(247,220455974060076),(262,9445872497403912134830),(267,1067474069577007252),(278,68009752131199995640807559),(279,1153061707239137464),(287,140204712886460),(290,436901396496424980),(291,222853690697250030531020988462),(294,932341890627543180),(304,106115355779217),(311,990912327162527892),(316,1842004136921817106),(345,1112492474201464965),(346,631424986680919950936589779111),(348,104465954029718),(352,46732801212438),(361,117110136283270),(364,415984427043286279477340577833),(368,1148557008100319413),(369,1148557008704356545),(370,855786744276238478),(373,9298023808193998979227),(377,1108009767241474203),(378,292766963879641105),(389,4575080794195117850668),(390,20106683056938839948282953119390048276),(391,106115557138606),(392,12953559214),(396,16980091054),(407,140754200363189),(413,174830805057599),(414,4501460462632102674469),(415,1139516820744962208),(418,140200686117036),(423,69825297276990),(426,17114325164),(427,140199880671404),(437,106115020144790),(475,8295763049648060155649919121768452),(478,224306412503116),(485,53332622811168),(490,1153060608130326709),(493,9445872495206566863053),(506,38387453479846891496267846),(508,102266259513485),(509,1139547610292125880),(520,563003284902903825),(536,108312969494662),(545,131404458352762),(551,9371909852130196578344),(570,8560320698775009263749),(571,999887088206897294),(573,14966907031),(575,999917878962077846),(578,7121298995898836369556),(594,3837377684775725842509),(602,75868175800576053846638739),(603,9224385468831423414426),(614,37480131907821365780660300),(640,450407797197291540),(641,995412625301930000),(658,9371954918370892693659),(669,3763563672035219521540),(676,222108194734179),(684,98531217857769513719308294),(702,1031423831544316038),(709,563017030140862524),(710,572010485164728352),(715,1148545463832068262),(730,136904567357609),(738,445696196911977538152340725780),(747,29139205685253),(766,628944875140655635248625090734),(775,77380550686333686760734924),(832,11053765911278395249510693336923613654268611018756),(833,9445872498503691780160),(853,274854124593148583168899940393),(854,9482775003198496850098),(855,9445746396616225054880),(860,1153061708313116862),(861,125355601207437),(863,1148557009912316094),(881,213856219611140),(882,959367887847833774),(883,216055242866692),(884,218254266122244),(885,47834460635158),(886,213858904293420),(887,222652312633348),(888,3318039),(889,224851335888900),(890,7748447747163028619411),(891,1475820599486753849348),(892,3318025),(893,3350793),(894,4575283473772683313201),(895,1148555359436914878),(896,468429889805295621),(897,68725181653069),(898,1148553159809441980),(899,12885696545),(900,1004420927289540672),(901,3320765255823988736044),(902,118210252128422),(903,4612176961917619044372),(904,141304223744064),(905,77379369892027893688828052),(906,6789212564924643917876),(908,3219749),(909,3252517),(910,810717210481524788),(911,3350821),(912,990910129817288885),(914,3252519),(915,3285287),(917,3350823),(918,216057927548972),(919,1787960941393371154),(920,217707194990636),(921,1769946542883889170),(922,222105241501740),(923,224854020571180),(924,572025876515348512),(926,68916889132202542184530068),(927,468430992672219143),(928,105011884277854),(929,1751932144374407186),(930,1819486138784964626),(931,213861052039244),(932,216060075294796),(933,4575224926977527496780),(935,572024229395554366),(936,4021840617514677665836),(942,3350847),(943,12953395335),(945,30226355566146061204504580),(946,3252549),(947,1139516267297505344),(948,3318085),(950,3689740669695564111876),(951,3252551),(952,3318087),(954,222657145061452),(955,14647120165776485146642),(956,217709342736460),(957,27204004159657838140555282),(958,4095636594410358423596),(959,572024229395554336),(961,20771662115917615945649282286008549382),(962,68725584339004),(963,3285329),(964,3318097),(966,3219821),(967,3318109),(968,11732701256757736603712),(969,1040435979876663446),(970,1819489987478298665),(971,37480242610805455710224388),(972,1153060607526371541),(974,3984965149811403989012),(975,9445872482560639369376),(976,3984965149812410720297),(978,3837377668281373466665),(980,125352446599209),(984,18135842856281024290144260),(985,29319882611912369523318788),(987,18135842856281025699545094),(990,68915560935102388437680265),(991,1044962122311188646),(992,609136625549358436971187585161),(995,200664764760108),(1002,1819488887564034066),(1069,463924093772251215),(1070,1139548160517644476),(1071,101167217877125),(1072,1107989974287294614),(1073,846777897163497605),(1074,69827377741886),(1075,51682885672982),(1076,68726255427661),(1077,69823804956923239918264470),(1078,108313439240333),(1079,46733271195701),(1080,563003286044123168),(1081,1071984270166614182),(1082,9408695262687685582998),(1083,15101321420),(1084,51682885394454),(1085,117107988676740),(1086,1126035161941188755),(1087,1130524467246309524),(1088,77380587570808037050065044),(1089,1153061709319864540),(1090,50583374045204),(1091,139102516584612),(1092,69825297104947),(1093,846776246486589580),(1094,1067469668241670228),(1095,1153058409308528856),(1096,1134995625105686592),(1097,12953575596),(1098,495453140528439366),(1100,571992890025566240),(1101,1148557008301686972),(1102,140200081932438),(1103,140200082030742),(1104,968378385838784662),(1105,7084378484502506225728),(1106,572017632124526614),(1107,9445602264933595545769),(1108,1153061709319864508),(1109,140200082055318),(1110,837769048171552933),(1111,9334908288592877338778),(1112,8412724170455587283040),(1113,1112492474403037332),(1114,106115355779241),(1115,1153060608197492924),(1116,140203773083820),(1117,1153058408905760952),(1118,140754200232117),(1119,103366442524819),(1120,6936804533563641110676),(1121,9445881513402212679855),(1122,1107986675349504063),(1123,9445872513898734166197),(1124,1153060609605738557),(1125,990910679707459732),(1126,1148522370933604502),(1127,32946549349750620708782124),(1128,2109620692289712716710386317246500),(1129,140754468692149),(1130,31131979875570177766735876),(1131,1139529467276443796),(1132,14832804046),(1133,105015844151461),(1134,1153060607593390268),(1135,140754468577468),(1136,1071984270166769830),(1137,1071984270166769833),(1138,139100570427540),(1139,855785096015585430),(1140,1153060607592603709),(1141,47834460618772),(1142,9334921799391558049952),(1143,69825498669118),(1144,7785354754355667026052),(1145,9335052421375286984858),(1146,46733808001044),(1147,1153060609606820021),(1148,1126021967399051411),(1149,9445602264933326987424),(1150,9445872504002324045993),(1151,572008835561537558),(1152,968375086901149846),(1153,9076843046386135253078),(1154,454896551270359060),(1155,1013422079700615318),(1156,69827377725500),(1157,572025878327337013),(1158,628941247698974383220416757902),(1159,9076816018191502762162),(1160,81917643235364),(1161,68725651243059),(1162,45633759518740),(1163,572010484829143110),(1164,1139547610493419735),(1165,414377898519330836),(1166,201766424133708),(1167,4095636601008770613294),(1168,314470321433522053673241813055),(1169,9445881522749001547998),(1170,255042852133805447216663412740),(1171,2140029502323630850052),(1172,139100905971886),(1173,9076811516241478590614),(1174,115458788458643),(1175,5172623582532897792158853896093766),(1176,3689754181594427990020),(1177,101167217803412),(1178,16980336855),(1179,3837386693623106936873),(1180,130300517498972),(1181,1108013067185963183),(1182,1107986675550830740),(1183,12147925126),(1184,1126026915603955899),(1185,71335183677961888196108370),(1186,139100570427539),(1187,3837377660034230853670),(1188,9408965512754617893036),(1189,139100570427525),(1190,563000536660975669),(1191,9445881521099734106327),(1192,572010485164728385),(1193,1044961022799618244),(1194,50583239802933),(1195,563003286044188737),(1196,77380034150470326601253037),(1197,1153052362061512877),(1198,140204444541154),(1199,103907406004260),(1200,140204578291884),(1201,562985691106377760),(1202,11678351515),(1203,1108005919353659542),(1204,12953575613),(1205,1153027619828400288),(1206,140750441873584),(1207,1153027619828408480),(1208,10133700616),(1209,1126004373065261210),(1210,69827377856604),(1211,70126147164337935236415580),(1212,9445602263833815408807),(1213,14429986997),(1214,53330676187144),(1215,999903583431557270),(1216,16711622708),(1217,22542136033297),(1218,116562259910788),(1219,9076816018191838306482),(1220,74357276803008194235818162),(1221,887308094182588581),(1222,140204712902837),(1223,38387896237737305700835372),(1224,10133700628),(1225,563017029805252677),(1226,9076653869361047896214),(1227,9445881513402213130416),(1228,103366442524836),(1229,12080291861),(1230,6789217068525546537093),(1231,125350030385157),(1232,17249017920),(1233,125906430894253),(1234,136901345706132),(1235,67623992074260),(1236,58035080926042198874169384),(1237,563009333223923732),(1238,68726725247027),(1239,15503515688),(1240,140204712566957),(1241,12685058222),(1242,563003285440069692),(1243,140204712976574),(1244,1067421839351357493),(1245,1126021967399051474),(1246,140202498285778),(1247,1139538264443338916),(1248,382843355278901268),(1249,136901815607429),(1250,92370050818182),(1251,828761849185280148),(1252,46732801359908),(1253,8707709976289488437393),(1254,53332622835777),(1256,136901815607460),(1257,136901949825174),(1258,9335097462319832473764),(1259,436895898602676292),(1260,1139547611433074872),(1261,1040437078246555688),(1262,572024229395619902),(1263,50583374045237),(1264,83019436843078),(1265,140204511707358),(1266,9408965512754617868478),(1267,122606351818844),(1268,1121513967375269952),(1269,1153060609606779054),(1270,869299194305118384),(1271,9076770979996205498463),(1272,990895282853150867),(1273,7674624745369370738828),(1274,7674638263316085088398),(1275,563000534983155732),(1276,1745043),(1277,14295416979),(1278,46733271146532),(1279,454910295635566633),(1280,90713736257556),(1281,67625669918740),(1282,990910679572062229),(1283,828761848581095557),(1284,1153052362061488304),(1285,1121523864994226360),(1286,1153058410315161784),(1287,633901773084789919550507647136),(1288,139101174431904),(1289,140203236540585),(1290,7674638264415596716168),(1291,9445854497301537136824),(1292,136904701649080),(1293,1121523316177813670),(1294,8117414164280642797713),(1295,136904298913976),(1296,9076811514592278274246),(1297,9664012297),(1298,9445881521099733999806),(1299,140202632290485),(1300,7084378484500895105047),(1301,140202699604172),(1302,1107994922089595015),(1303,38387490413869084560539692),(1304,1071984270167023791),(1305,140750441873568),(1306,1153027619828441248),(1307,1040432680938946695),(1308,9445746394417134698656),(1309,9445746394417134690464),(1310,9445746394416664912032),(1311,69822476674246443893792855),(1312,14295769269),(1313,1121523316177961144),(1314,1031425481885761669),(1315,1071953480082833553),(1316,127005942497455),(1317,1126004373065261234),(1318,1148524020201046182),(1319,846777897163235461),(1320,990895284665188500),(1321,126451958226985),(1322,1153060609606852796),(1323,9076843046387410083975),(1324,76472859994754359898669204),(1325,855771900198109279),(1326,9445881518900173889726),(1327,1153061709118496990),(1328,70126147029240945290018964),(1329,9076626844463137890439),(1330,117661771554950),(1331,1130533264211607716),(1332,8191210148874247389329),(1333,8449437547608159715461),(1334,9445881505702410076332),(1335,1107986675551035542),(1336,9335183005970720981142),(1337,495453140528439334),(1338,1040435979876737174),(1339,9408852906269715611783),(1340,9076816013242291151026),(1341,999900284091367574),(1342,8117414159882596286597),(1343,544992186539229222),(1344,140200686035094),(1345,1148553160883183793),(1346,6494006103054195196039),(1347,9445746381770670342316),(1348,1139534415213011092),(1349,139101174472878),(1350,9076870068535266418886),(1352,69827377872958),(1353,9445881518899099844780),(1354,77380587570812985120686244),(1355,9445881518899099713708),(1356,1153060608667197628),(1357,9445602261634255282336),(1358,990909030103941189),(1359,532369834048249402894339637383),(1360,846777897163571333),(1361,3689767697340642287620),(1362,4612172464368527310884),(1363,3136320334185749331972),(1364,382843355748802580),(1365,9445881522749001416894),(1366,633901773084911518939671339176),(1367,9334975842585475760268),(1368,140199880695953),(1369,14429888659),(1370,4501496501875354673202),(1371,81919321194564),(1372,58337681405931764137115668),(1373,572010485097603104),(1374,1153027620096901296),(1375,9445881522747390746814),(1376,1153060605445120093),(1377,106115490029732),(1378,567488191557648428),(1379,1153060607593251003),(1381,4575067281746565644332),(1382,140204712845505),(1384,37480722140567033904218156),(1385,9408947493957323702462),(1386,1139529467276443829),(1387,14967038156),(1388,9408979023552426025150),(1389,121501739794452),(1390,140200686092433),(1391,9076798001594171441302),(1392,139646366089276),(1393,6494033124651959386247),(1394,4575211414528975290444),(1395,869298094323663008),(1396,14429642884),(1397,563003285440167968),(1398,752158315127275528),(1399,314465183056012789434441646124),(1400,50583642480708),(1401,1148553159809441964),(1402,68725651243067),(1403,69827176046639),(1404,69825296998447),(1405,468430992873758767),(1406,9334921800491338170528),(1408,8043753310768959438996),(1409,405368501919383568),(1410,103366241058964),(1411,468430992873914404),(1412,1819515279198765102),(1413,140200686092464),(1414,990910129817288852),(1415,563017029805285453),(1416,139105066926284),(1417,141295700901952),(1418,76473265944723366846775390),(1419,1153027620231151761),(1420,131400163344478),(1421,88859885123832280323784710),(1422,4575283472122610548785),(1423,633901773749048372430659698876),(1424,95509751922013473775976492),(1425,7674638256168252850309),(1426,3984965149810598518789),(1427,3099395315889445421062),(1428,139103590686901),(1429,3099287203109908037636),(1430,127005405601937),(1431,1148557009711120606),(1432,140754603188446),(1433,17114833118),(1434,1153060607459180732),(1435,1153061707843354814),(1436,46731995906053),(1437,486445941273698340),(1438,2324523968508660645906),(1439,1153060608197230779),(1440,9445881489759491399840),(1441,549493036112388155),(1442,1153060609606516909),(1443,9445881518899099721900),(1444,1824027674583752780),(1445,1783495277937418316),(1446,9335174023513095176360),(1447,1824002384541089808),(1448,17249050750),(1449,68725651284027),(1450,1121517267924459668),(1452,3837386691975785865248),(1453,139101174407332),(1454,139101174407316),(1455,9445701345220748083264),(1456,563003286044188704),(1457,122610177990860),(1458,9445881511203122577584),(1459,486445941273698372),(1460,184724061036560),(1461,9445881522749001547951),(1462,140204713099439),(1463,544992186538844167),(1464,468429892825489444),(1465,140202162454706),(1466,307037240588845604124800106500),(1467,468400752277356561),(1468,12953534641),(1469,8523395679932774531204),(1470,69827377872990),(1471,140202162454709),(1472,8117490733720645304465),(1473,1153061709319676109),(1474,936844940499099788),(1475,6493974569610130817159),(1476,14631403599),(1477,562985690770808864),(1478,4021863141561068068946),(1479,130307430326404),(1480,4021840609817492029444),(1481,269901155104287026273338302525),(1482,4021863141561068118101),(1483,8560081976655523119113),(1484,468430992672694351),(1485,80274080768134),(1487,35738154803217),(1488,1148538315999994054),(1489,55531511914501),(1490,42374132388109497791028127430919815206),(1491,563017030878896181),(1492,139104999973045),(1493,1153061709319880876),(1494,122604070322238),(1495,1139548160517742812),(1496,9335065929974743072916),(1497,1153060609606852828),(1498,1153060608197492955),(1499,140203236270257),(1500,139104932790456),(1501,1067410293070250052),(1502,855785096015429767),(1503,9408979019154983493822),(1504,1157564203729944616),(1505,3689691126247949647876),(1506,9335178527112722636981),(1507,7121298997547969650848),(1508,1044961022799421613),(1509,1153058409375654072),(1510,564557484216872358152156381316),(1511,140754200355000),(1512,9187550532977523703905),(1513,1062977070912282788),(1514,1121526065091354820),(1515,6457112614906776092808),(1516,10134634628),(1517,1237124),(1518,1121523316177813639),(1519,1139547611433050296),(1520,74357424264358696855126184),(1521,1121527164602982497),(1522,1153058409308528824),(1523,1013430876867567764),(1524,9445872506202488479932),(1526,52232909922324),(1527,46734747664437),(1529,9224493560170953719986),(1530,572025878730129458),(1531,990910679573217413),(1532,544758000333941088814342766726),(1533,53330676203540),(1534,9187491980684071469264),(1535,1153061707239112879),(1536,8302034753247350628512),(1537,1153060609606779073),(1538,9408852909568585629841),(1539,8301967182757513920662),(1540,1153061707440578750),(1541,70126147164355531113824388),(1542,1153060608667254977),(1543,1031430429688012948),(1544,1153060608197435573),(1545,140754602811582),(1547,1121518367436087446),(1548,972894631594926228),(1549,9445804950007712161961),(1550,35738288988177),(1551,140754200355032),(1552,9445746397716005126337),(1553,9076798002144061571207),(1554,999917878962151559),(1555,1121518367436087431),(1556,9076838537839242788999),(1557,136904768757975),(1558,9445746396616225038496),(1559,1153045214564942040),(1560,71335183677961894706487477),(1561,139104127328388),(1562,74357129229057803783684231),(1563,114905475432540),(1564,22542136016913),(1565,990910679572709523),(1566,9445804952206936891567),(1567,1139534415481462938),(1569,9408852908469007302810),(1570,74357129233564152391417988),(1571,9076798003793396162695),(1572,562985691106394148),(1573,563003285440045109),(1574,923334691372802184),(1576,9445795942808591663279),(1577,609136020754362200886062203014),(1578,563003285440184388),(1579,1044961020786090148),(1580,1139536614907412668),(1581,968378385436033174),(1582,140204712960220),(1583,1648386740299874343),(1584,9335065929974743187652),(1585,1040432680939102358),(1586,1121531562246709432),(1587,1139547611433066680),(1588,76473782525615021933346884),(1589,8781713156154913759408),(1590,1787985130246430726),(1591,810740302977540228),(1592,1044961022799356068),(1593,140199679279254),(1594,103366241099924),(1595,125906229469332),(1596,563003284097843253),(1597,1013422626436186257),(1598,9445872506202891190441),(1599,1040435979876712614),(1600,9408911461862038323398),(1601,1837528577726980174),(1602,9445854497302006997205),(1603,584377824689863841435209760933),(1604,1035953266741813289),(1605,88859885128367218314510342),(1606,436900846270341129),(1607,136903493329060),(1608,139104060408001),(1609,1842018980395655174),(1610,9445872513898734149806),(1611,563017029805056045),(1612,563000534513369133),(1613,1468229559052197894),(1614,572010484829167638),(1615,105007723020320),(1616,121504558719036),(1617,64383048409776860913705020),(1618,959366238378991749),(1619,101166815166614),(1620,101166815191190),(1621,1067410293070250020),(1623,1153061709319610556),(1624,9335097462319832539309),(1625,1148554810687815864),(1626,130306356584580),(1627,9261373532570816012438),(1628,572025879535558743),(1629,563003285574426644),(1631,68726724984891),(1632,131406002446470),(1633,136904768684201),(1634,423386198426525717),(1635,563003285440184340),(1636,9445602264933327044669),(1637,140754200363192),(1638,75264340174670879870623957),(1639,1130524467044843668),(1640,9408979023550479843517),(1641,1153045214564819104),(1642,572011034853392434),(1644,4685909891720273322016),(1645,137451705696443),(1646,53330676514864),(1647,4612122914324513988628),(1648,116561924366501),(1649,16980222145),(1650,99517144924293),(1651,544994935452770340),(1652,140750441848992),(1653,1837521980522930254),(1654,126455112474729),(1655,4464575992129231691817),(1656,454892702778163205),(1657,468430988847120391),(1658,9408979023553500029150),(1659,16980582569),(1660,9445872504002324045969),(1661,77380587633867219133939732),(1662,2990417),(1663,1153060606586691772),(1664,121510263562405),(1665,71335183677961896854192325),(1666,76473745614135025456545976),(1667,5839044627),(1668,633900261816965561004399952032),(1669,1148557008368713906),(1670,1153060607593193645),(1671,3099395315890183536646),(1672,51682885648403),(1673,2089320949107548762807283214237700),(1674,4649011904371877331020),(1675,563017029469773901),(1677,1139534415213011140),(1678,1148544911525953705),(1680,69826371084375),(1681,3763487110841554223108),(1682,38386900045993434027507756),(1683,123709689569425),(1684,17114833121),(1685,1022438075987951764),(1686,901257829137551587253078556713),(1687,9335183005970116976790),(1688,30224768984008543076139012),(1689,2140029502325107515398),(1690,572017631654699070),(1691,122060287959187),(1692,454892702778335252),(1693,1153060608667254963),(1694,3542193746401240399948),(1695,247606143699950350403966746630),(1696,454896551270432813),(1697,103366241099940),(1698,1783478785128718412),(1699,1648378493358686257),(1700,9076870067985376362662),(1701,3763541157889266212870),(1702,1112492474403037317),(1703,3099395315891592929286),(1704,9445881521099197178046),(1705,74356280566222827522080855),(1706,589329282504707858800415850583),(1707,116561924366485),(1708,71335183677961894102401192),(1709,9445746397715535364256),(1710,53330676531248),(1711,9187491977934352736390),(1712,9335065929974877429893),(1714,1842007985816510510),(1715,31131795439656287464644612),(1717,161082346160172),(1718,68726725238869),(1719,140754603163873),(1720,88515048620080),(1721,1112492474403037348),(1722,126457663250599),(1723,90713736257586),(1724,69827377856572),(1725,2576175538225075449395465706487852),(1726,454896551270432809),(1727,50583374045252),(1728,46733808074805),(1729,116004651442196),(1730,126457663250575),(1731,810742502202318997),(1732,55528894382085),(1733,32989308690468),(1734,572024229798330447),(1735,572024229798355023),(1736,11953832471272177942564),(1737,3837377666631099293704),(1738,5963328036398969960842355181682711),(1741,4464575992130506637319),(1742,4464575992130506661895),(1743,1842033274382549031),(1745,423388948346871841),(1746,224855966539780),(1747,68726724976693),(1748,1107989974085869718),(1749,117661570228375),(1750,108307734503444),(1751,1153027619291472032),(1752,1819524072808636460),(1753,1837529676902924359),(1754,139104060448961),(1755,9445804952208077619345),(1756,554003234286264358),(1757,15052980065543490486348),(1758,468430992672546863),(1759,116561924366473),(1760,47831507435527),(1761,1012666387416853835611963015172),(1763,119860593041549),(1764,3837233542096905895941),(1765,427889798859579414),(1767,9408979023552627589310),(1769,15089900570890291265540),(1775,441403896880578610),(1778,572025878461669447),(1779,572025877991931983),(1780,123710025187532),(1782,79791502351457235413024772),(1785,123710024589453),(1786,17114833127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753067,get4 s2753067 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753067 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15fe6e087630221 0x1e5c21385c50891 0x15fa2e2c06f05b2 0x112422583cf17da) (w 0x15fe16c85c5084e 0x2a4a2e2c6ef0e89 0x3422382c7050642 0x1e2e220876382de)) (q (w 0x13fc3328d170779 0x1bc4cd47a389fa 0x1bc3f7457f8afe 0x1c8c2c18b1a912f) (w 0x874385872d07ee 0x9cc0fe81d703b6 0x225c4e482970c46 0xf3c00f846b03b6))) (q (q (w 0x11242258bed0212 0x15fc00080d100c2 0x34d216cc42705b2 0x1ffa081c6a30206) (w 0x1fb41a48103136e 0xc343fc8c9b07e6 0x344c3b98ceb0eaa 0x3ac6d286e71546)) (q (w 0x112c433846d01da 0x130c3fe84c10976 0x2bf2081c4270892 0x1fb411d8349064a) (w 0x7c0af816503b6 0x1ff408180611672 0x109c224844b0986 0x1ba407f81b08207)))) (q (q (q (w 0x3ac076810301a2 0xe244eb410390ce 0xfac6468b1a8363 0x1b9c67587231a26) (w 0x3ac1c581871b4a 0x112c236886701da 0x34c22484c10976 0x874185430d884e)) (q (w 0x75c0ed827303fa 0x1db400f89c9052e 0xc34082810d02ca 0x112422584c10986) (w 0x3ac076810301a6 0x1ff2081c42710ce 0x157c1a48ad91642 0x14ac0b284470fda))) (q (q (w 0x1fe40fd810b0c8e 0x374c6e1805d0086 0xef4374874d1b4a 0x13c42138d450e8e) (w 0x13e43ff84f309ee 0x40c12280cb01a2 0x14ca0d8c4270362 0x1b1459841fd82ca)) (q (w 0x58c56e87c48617 0x1ff4346853305f2 0xf440fe87ed0616 0xef467584470792) (w 0x34406581b1076e 0x13c421387ff048a 0x40c27984f909ee 0x9120d8c2d900de))))) (q (q (q (q (w 0x40c0d8830d81a6 0xa5a037c06f05b2 0x36ca081c3010316 0x36c435386a9093e) (w 0xe2c0818da50dde 0x3b407583cf01a6 0xb6603787dc8363 0x37b21dbc5c71b69)) (q (w 0x11c408481070076 0x1e5a2bfc6fb1b4a 0xe9c13a854717ea 0x11c4084803b0de6) (w 0xef43bc8da50ede 0x2fb422483cf09fe 0x109c069844b0716 0x1d763ae83368e9b))) (q (q (w 0x1db61f98227077a 0x2daa087c305021d 0x34223e2c6470bee 0x34a441048978d96) (w 0xe9c2bd8626939f 0x275e1dd849f1a42 0x1cc2547c19303a9 0x5c6e44aa398da)) (q (w 0x2b3e0e285949593 0x18a433187410579 0x2b7644982bc95b3 0x76a022c0130089) (w 0xa5a009c0130036 0xef257ec1810602 0x1a9c1f98aff8cd6 0xfcc3a54b1b8d52)))) (q (q (q (w 0x2c8635386a90cd6 0x1dd25abc08300ad 0x222435187d507e6 0xb6c35347d58c3e) (w 0xfac29842db8cda 0x17a42a58c808cdb 0x192c1614b6b8b4a 0x131c25f8778973b)) (q (w 0x2fb6272881697d7 0x112a5f8c2ff1b15 0x2a52056c449015a 0x316436b82f91402) (w 0x1b644034a958b8e 0x1ba43d54bf58dae 0x31065988844982b 0x2112627c02b18dd))) (q (q (w 0x1b0c4034c6d8db6 0x31b44084c6f8d8a 0xf442e14c6d98de 0x3522646c68d18df) (w 0x32b6323854b0bd2 0x32f6325834b0d6d 0x1fd266bc28f0d19 0x3466421880716b6)) (q (w 0x347e36086d71089 0x15b269ac6d70fe9 0x16942b64d498c62 0xb8c3fc4d638a96) (w 0x33a2171c7ed0ffe 0x1b8451a4d698dc2 0x362e5138844946b 0x201a6cbc0f70571)))))) (q (q (q (q (q (w 0x2ad26c5c7f51b16 0x2a4213cc97504f2 0x2ad26ccc2250446 0xc741bf467f8cfe) (w 0x368630f8688956b 0x9646d9c5ed148d 0x173c34a4dc38386 0x1be0e4806e9b8b)) (q (w 0x32c1c48dd30779 0x109c5d18449088e 0x3736513880a9b93 0x3734400827b1a39) (w 0x13cc27b84f11b92 0x37244294d1d85b2 0xd240638485037e 0x21644088cbb04f6))) (q (q (w 0x13cc27b82d91a3a 0xfc41fb8894890b 0x109c22383891a2a 0x1b3c1a88ab49a3b) (w 0x5a255ac16f05a2 0x362c6e68ab513b6 0x374603780e9050e 0x31fa59bc349166d)) (q (w 0x375e13d8dd586ba 0x34541f88dd108e1 0x109c68e84470712 0x7b40d94dd189e2) (w 0xe8c37785c50e52 0x16162a388950b0a 0x7b41128d9b0b89 0x374c3dd85850bce)))) (q (q (q (w 0x189c5d184490152 0x7b62a3806f084e 0x7b2112c2691b5d 0x1b3c59b41ed850e) (w 0x276c1638dd68b0b 0xa1c6c58dcd0b0a 0x37441dd84a303da 0x35a20f6c4f100de)) (q (w 0x7b4422881102ea 0x23ea0f6c48505b2 0xe7c23844858d9a 0x5b416584848b0b) (w 0x1fb2242c2d90692 0x12160f68485061a 0x1fd416586cf045d 0xb64213844901a6))) (q (q (w 0x8be24281ed09e2 0x1ffa242c9550fd9 0x121411785e792aa 0xd120f6c42703da) (w 0x8be1c183850636 0x96c187834506fd 0x2d02117c22f049e 0x16cc530431b8d9a)) (q (w 0x5b41174383833a 0x8be16c82d10d9a 0x32ec1c380c70705 0x8bc42c884d18aa) (w 0xb6416881ed084e 0x31c607883c845f 0x21321c1c2d9156a 0x7b41c180c7181e))))) (q (q (q (q (w 0x109c224822f05b2 0x2c2c2f88310845f 0xd4436682690d72 0x109c2f382d909e2) (w 0x664638422f845e 0x66462b43838b66 0x31c63b48fb8b66 0x109c242806f0fb6)) (q (w 0x11240f6822f1012 0x13c418581ed884e 0x110405887f4845f 0x298645a837a93b7) (w 0x9f40b68ab59126 0x31c152829f032a 0x2c259bc24505a2 0xc7c59b88450882))) (q (q (w 0x109c231822f0bce 0xb640f684f10ca6 0xdfc1a088b4845f 0x22d454d4341870a) (w 0x2a6e1a083131516 0x121459bc0c711c9 0x1f6c12282c7084e 0x2e8e213848500de)) (q (w 0x2e8c63688f7100d 0x20443378427090a 0x2ffa0f6c1ed045e 0x4ec17b422f86be) (w 0x121643a81f70502 0x16ec30f8d770ae9 0x1cfc6454ba38d16 0x303e2af81908e7f)))) (q (q (q (w 0x11c262ac3030d19 0x369408586f30076 0x315e21381650196 0x7427984f7077a) (w 0xa426bbc427088e 0xf240fe4d8b8c3e 0x221421384471aee 0xb626bbc1ed03fb)) (q (w 0xc0439a4d9b858e 0x227c4294daf85f6 0x318c3b5838f1a3a 0xfc423880e91b4a) (w 0x111c00e8d771a2a 0x366c13d8885084e 0x6543658a6c9a3b 0x20f434682f9054a))) (q (q (w 0x34741c483d1109a 0x35dc27882d918ee 0x109c2238885018e 0xa7a1c4cd9b04f6) (w 0x31c6cd868b05f2 0xe24251827b110a 0x128e06987f48713 0xe261c4899b1109)) (q (w 0x218a4cdcd8b0d15 0x6dc536c00f1366 0x227c15d80f701e2 0x347613d864b06ba) (w 0xe2442c806f0fd2 0x25543fe4d779b36 0xe2621383891aee 0x317e44a8c5f14fd))))))) (q (q (q (q (q (q (w 0x35de2d985c70ae9 0x109c6cd8b370891 0x118c3c54dcd8712 0x139436184f10ca6) (w 0x34c3fb46c38946 0x179c0fe86c28f17 0x109c0f68dcd0892 0x13641e241ed8712)) (q (w 0xc642e788df0d2e 0xd6c36083550bde 0xe26180870a83fb 0xb622f3c0d118ad) (w 0x315e6cd86c39a3a 0x110444bc16f112d 0x345268ec65308c6 0x373624d84c3098e))) (q (q (w 0x26a5a0c6cf1681 0x4e40a3831904a2 0x3452128c0750262 0x179c1224dd18936) (w 0x130c59987fc9baf 0x376662b81ed09e2 0x2d0202dc05b0215 0x37440f64b418596)) (q (w 0x12e42788d1c9ba3 0x7b46ec87f51a3b 0x9043d84c5798ae 0x1f3c1818373173e) (w 0x5c0b6816b100e 0x57c083810d01da 0xc6e165831a9bb3 0x31cc2c181bf107d)))) (q (q (q (w 0xc0c14982710c46 0x11c4074831b100e 0x37646e683f107ee 0xa1c21384a30896) (w 0x130c03787e318ae 0x97c0fb4dd983da 0xc3462b4ddb84a6 0x13c43608c40861b)) (q (w 0xc366ec830d1086 0x4e4099807712c9 0x1d7c00749658632 0x1fa63f4880f1883) (w 0xc360f68d1d0619 0x157c10187170321 0x187c00f86890dc6 0x3ac6c08293052e))) (q (q (w 0x1b8e03780d301da 0x350a38bc17b1681 0xd4c0fb4b41833a 0xae44d18c5786b2) (w 0x162444a81ad109a 0x11c40748c6310a6 0x347613d83f107ee 0x109c3ff8d9b1a2a)) (q (w 0x131c03787eb0936 0x345618681ed0986 0x6b40df858910a5 0x11c41a480e90572) (w 0x109c6e683f107ee 0xc343f582cb03da 0x1b8c6e5458980de 0x131c26184271ba2))))) (q (q (q (q (w 0x1624408830303da 0x3a2c4cd15061a 0xc7c550875f128a 0x21643ff82cb04f6) (w 0x5ec54d46e39022 0x34526e5c2cb1a2b 0x34c122884518da 0x1fac40882cb0dc6)) (q (w 0xc342c4885900de 0x13dc6eb8cea848b 0x1d2c1e7844a8dc7 0x239468e80c718db) (w 0x1fac0f6849b084e 0xc342c4885900de 0x7b412286e31b36 0xe2c54a884c9a2b))) (q (q (w 0x162442c84b90f2e 0xc340f686e3108a 0x109c069844b070e 0xc341228d150ffe) (w 0x91608a8a6083db 0x28a2186c325114d 0x368c29745899502 0xd2c362830c8dc7)) (q (w 0xb6436187ed0ffa 0x1fb2186c6e30986 0xc34361cd9b0596 0x7a4225430d85b2) (w 0x179e21385e71b4a 0x179c29883eb19d5 0x219c23681650f2f 0x7b421386e3061a)))) (q (q (q (w 0x93c12d8484861b 0x14c2242c34b06fa 0x369468987731936 0x3b40af810d002e) (w 0x2f1a371c42708da 0x23341408875116a 0x7c68948758692 0x9c40df89c91016)) (q (w 0x1b8c43a8a29113a 0x219c07480ed0896 0x12ec16c842701a6 0x7b418689df0982) (w 0x1b8c16588008dc7 0x1e5c4aa46e385b2 0x1b8c433846d02ca 0xc360f68427061a))) (q (q (w 0x1b04371c5cf1105 0x21d628d8a2a8f2f 0x24a46ed85f10c29 0x1a3c34883d9062e) (w 0x20f218bc66f0b9a 0x1fb2441c7f518ee 0x7b443347178e2e 0x3a413d8588919b)) (q (w 0x162438b87f48b13 0xb64361830d119a 0x219c07488aa8b13 0x14543b1471783da) (w 0x194c22086cb08c6 0x1fba455c4b90ec7 0x151c3fc47178e2e 0x198c2f487f70c4e)))))) (q (q (q (q (q (w 0x2a4c51286b911f6 0x3441c385c50d96 0x104224844716a6 0x1454075842708da) (w 0x12e444b48cd90ce 0x1c7428a835d119a 0x1c5c6cd87f50c96 0x7b432984630882)) (q (w 0x7b616c8589061a 0x205a2c4c01f0159 0xc046a0430d861a 0x109c45584488e2f) (w 0x7b60f6830d01a6 0x16b42f4825f0c21 0x7c1808d30861b 0x14bc2f38cea8e3b))) (q (q (w 0x22404e45e782ca 0x7b60f68820912f 0xef2455c27b18c5 0x2aec1e58da507d6) (w 0x13e407f80d10a62 0x245c27c8867119b 0x203a512c42703da 0x239440f4a2991ca)) (q (w 0x252c06c8c4094c3 0x32ec5308801103e 0x1fbc16c86c3144a 0x15545a18308944b) (w 0x25d4484838f0b7e 0x31fa184c665088e 0x44c0074a61837e 0xc7443181331503)))) (q (q (q (w 0x1ba401a83090972 0x1d1c3bc87530ec2 0x13fc27e84270eea 0x34406580c71a2e) (w 0x7b416c866502da 0x1d4e6d287a28613 0x22ac52480f114d9 0x374c379880b006a)) (q (w 0x1e8c06580d104f6 0x7b416c84270612 0x29b612281328613 0xb6418e826915cd) (w 0x45455a4a9582da 0x3c07b8a6e956b 0x65408a811303ee 0xa9445988630266))) (q (q (w 0x202c13b8dd29687 0x292433f85bf1a4a 0xbe44d986890436 0x31dc404838b1686) (w 0x9ec25c8665084e 0x7dc0ca8d7284ef 0xae41ac83531366 0x3c0de80f7057e)) (q (w 0x9ec13b80d901be 0x1e8c54a880702de 0x109c184844b0892 0x199468b8a2505b2) (w 0x2ad4099427783da 0x9de13b87ee8613 0x9da54ac0b5001d 0x20213bc2d90d86))))) (q (q (q (q (w 0x4bc1bd83e304ce 0x20655a88930612 0x210a184cb5d1121 0x3c43f443e396ba) (w 0x66c52c827b15ba 0x224615288b3032a 0xdac078899d0fd1 0xc7c18781b704f6)) (q (w 0xc241f1836b9122 0x2dc457430980de 0xc7c0cd800f116a 0x1d7c1a4827b067e) (w 0x5b46b488431a32 0x289413b83098612 0x2f6c15c433f85b2 0x31d449481b706b2))) (q (q (w 0x6f46cb475f99ca 0x2d405b81568fd3 0x65462b87e9001e 0xcac13d8d431542) (w 0x201c407875f02de 0x13c451282d9067e 0x276c3fe433f84ee 0x194c231833f0fda)) (q (w 0x1b0c13b84f1144a 0x2fac3c8427785b2 0x29c06886e90eae 0x1a8c1f988670082) (w 0x109c0f6846d0cca 0xb440b6836a867f 0xcfc063806f07c6 0xcfe16c8277144a)))) (q (q (q (w 0x19fc313857b0a91 0x1a8c16d8cbf05be 0x1db435142df8cca 0x1dd416f842708da) (w 0x112c23686a307e6 0x219444284c7097e 0xdae0f684270cca 0xb641688a250611)) (q (w 0xc2613b833f06d6 0x36a40db89b31165 0x219c19880e90572 0xcfe0638a2910ca) (w 0x6dc05b82f703ed 0x34bc3f482b9001e 0x350c550819518ae 0x239a05bc75f04f6))) (q (q (w 0x2dc194892918ae 0xdac407886701d2 0x7b418486c3067e 0x372a05bc27705b2) (w 0x2dc3f742778db6 0x11141c5857e816f 0x63a184c06f084e 0x15842b280d10b7e)) (q (w 0x37242a383090896 0x281c5ed88ab107e 0x1bc21387a30e3e 0x366c27f84fd016e) (w 0x7b427c82d91106 0xb646cd875f1086 0x1bca0c7c1ed09f2 0x44219fc0cb01a2)))))))) (q (q (q (q (q (q (q (w 0x13f444283098612 0x199468b84270f46 0x2d4c13c436b83da 0x32c06884451262) (w 0x1e8c27f84fd06d6 0x199405b8d17084e 0x2a43a2427983da 0x2d4c4ba85550c4e)) (q (w 0x199400e84451262 0x281c00740a98eea 0x9e613c844a87c7 0x3dc07883e305b1) (w 0x29ec4d945559b36 0xf8c089816f0266 0x111c25c833f006a 0x13f427884270152))) (q (q (w 0x199468b818f09fe 0x366c0f680b70f46 0x1554213827905b2 0x9e647288508153) (w 0x3c07883e39156 0xcfc6e98555806a 0x15fe50380cb084e 0xe9a33fc8e51095)) (q (w 0xef425285470aaa 0x19fc068857f0ee6 0x13fc27e8427140e 0x129663b8d9b03da) (w 0x22141e783090779 0x7b427f84fd0896 0x7ec1b94309884e 0xc2425282d88aab)))) (q (q (q (w 0x2dc21384710152 0xc261e7874a8153 0x2a40f680d10ea5 0xa9408a88ac894b) (w 0x5bc53d89b30266 0x13c425288850972 0x366c05480e9031e 0xb74399418f85b2)) (q (w 0x1a8434d862706de 0x365444a85470e46 0x109c07f867f04f2 0x3ac6cd846b00de) (w 0xb74636888485bb 0x366c63b88ab031e 0x2dc21380a901d2 0x13fc27e84f905b2))) (q (q (w 0xdac22540a983da 0x322c40d418f884e 0x1a242dd85730a8a 0x267c0ce8b4105f2) (w 0x369413d8d9b18c6 0x63c074846b01da 0xef41c3806f0cca 0x22141e787750e52)) (q (w 0x31c22584ff09fa 0x13e43a581ed084e 0x13fc27e8885079e 0x7b421380c70896) (w 0x2a616c80b70152 0x211c42889291681 0xb7611385e4831f 0x12fc1de80d11b49))))) (q (q (q (q (w 0x112c22386651a2e 0xfcc0f68867084e 0x7b4213846d16fa 0x275c37e856086d7) (w 0x1dcc1d086810a8e 0xcfc13c85c50cfe 0x1bc63b88ab01a2 0x11b402080e90166)) (q (w 0x112c05380c7088e 0xb646cd8867084e 0x2dc054836b03da 0x29c222878284f3) (w 0x189c05787d486d7 0x221425f8d4b0af6 0x345c19a83f306d6 0x2cc332886516fa))) (q (q (w 0x219c213846d0082 0x37221b5c1ed016e 0x19fc1d0854719aa 0x3a42138c7707c6) (w 0x11b42228d9b018e 0x17140f68867084e 0x2cc16c80a7003a 0x219c213846d0082)) (q (w 0x9e41b581ed016e 0x2f1447343e38152 0x22ac4238851031e 0x1e9c2e08206831f) (w 0x15ec3138743167a 0xd941b3866b1a42 0x434590874b066a 0x7c00c818f0742)))) (q (q (q (w 0x2cc21380170716 0x9ec56c83cf0972 0x1e6c4eb84ca8033 0x2cc37985c50ee6) (w 0x63e213846d0082 0x109c236801905b1 0x22141e7818f01d2 0x2a4433836b07c6)) (q (w 0x366c13c81ed016e 0x66054886701d6 0x63e21381cb0159 0x3ac0c7801712f9) (w 0x10413c83e30032 0x2a4433842708da 0x315a00cc7ef016e 0x59433640a991f6))) (q (q (w 0x2de213846d0bce 0x640c7c42717dd 0x81e10182908397 0x9e63528d4706d9) (w 0x1b5c1b5c4150a7d 0x12963708a3287c7 0x189c1388c631016 0x25fc0fb44cb8a92)) (q (w 0x9140ab454998ae 0x2bdc1b642458622 0x91653d82448ac3 0x7b427c874d0031) (w 0x345c21380e90222 0x7b422284fd0cca 0x80c00f8c0e8223 0x15fe1818689052e)))))) (q (q (q (q (q (w 0x36443118c8b0995 0x1404000801f08d6 0x13e4088874d071e 0x1d843958775084e) (w 0x13f427f8d170e8e 0x1e8c38f84450afe 0x7b400c81cb0cca 0x912088c16f00de)) (q (w 0x5b43a6850101d2 0x15fc08888070692 0x13e4278806f088a 0x1e8c38f80190cca) (w 0x1292088c1cb03da 0x4444aa424582de 0xb0a088c4270032 0x202c32781bf0152))) (q (q (w 0x364413886231916 0x11ac3a980ed003e 0x1d34280880901d2 0x13e400c806f0afe) (w 0x1e8c395871f070e 0x199468b87470ec2 0x72c0f684fd09fe 0x6406981110596)) (q (w 0x13f427c83088153 0x2a40e581ed09fe 0xb64213801912aa 0x3543748bea8153) (w 0x4462258447019a 0x1d5416f857f066d 0x2fac3a487750e36 0x199468b8445097e)))) (q (q (q (w 0x2df41f98111044e 0x446213846d0082 0xb6c06680d5124d 0x4444848449192e) (w 0x11b45be8041044e 0x109c332886510ce 0x2a400c81ed00de 0x16cc2e38d4880df)) (q (w 0xd9414b41119766 0x414056810d003e 0x111421381b101d6 0xf3c5908041079e) (w 0x219c213846d016e 0x1b64165896c816f 0x2dc40f880104d2 0x2a403780190396))) (q (q (w 0xb6400c89df03da 0x1be5bc83808033 0xc42054c0e918e5 0x2de1a0896b049e) (w 0x109c43388cd08d9 0x72e261858c8363 0x2f2a0f6c4b91109 0x6644ea42d98b5e)) (q (w 0x218c460808085bf 0x17b42c94081863a 0x105426983c48613 0x129628983e28683) (w 0x2eca265c06715c5 0x16cc2b7457f8dae 0x17540fb45c18b8e 0x19b61ee83988bcf))))) (q (q (q (q (w 0x351233fccb50add 0xc465a46818dd2 0x22b234dc5710ade 0x26cc14f82a504fa) (w 0x97612e84ca8d87 0x132e26984e30789 0x2a5a37ec5fb0d79 0x5ec05b4729968e)) (q (w 0x134427083c4816f 0x158619a85608e67 0x2aa23a1c387156d 0x28b40074745803e) (w 0x1d2e01c85868e93 0xe623a6c7c70b85 0x156429647538836 0x1d5e1ac82c28ab3))) (q (q (w 0x30ba05bc2cb016d 0x45c098475f8a2a 0xb6616782d88ec3 0x24923b6c31106f9) (w 0x1b6440647838746 0x2b400f844a8f23 0x1304498401f852a 0x112c2248003015b)) (q (w 0xc040c8401f803e 0x2b23d1c293052a 0x35ac0c840ad8002 0x1ff63778db08fab) (w 0x34c149871d1391 0x11241c587b28e3b 0x16623d9c4270896 0x173c0fb48638766)))) (q (q (q (w 0x3692448c6971107 0x22b6083810d00be 0x7da457c05f0bad 0x18e414088c18612) (w 0x23363278c570586 0x16265548589052d 0xb2c54d866f0909 0x6ec18c8b1e890b)) (q (w 0x23264648292924b 0x2f424aac16b0135 0x8ac106496b9632 0x18163028a8292ff) (w 0x19bc35a84071555 0x27260b18c38933b 0x28424c1c1631305 0x110424889d582ea))) (q (q (w 0x1b54166865d08c6 0x25e45f046d58c8a 0x8d415c49798576 0xa5c474879c93af) (w 0x1b5636a880091d3 0xd120f6c1ed1699 0x292c0fb49db8b9e 0xe641918cfe93bf)) (q (w 0x15b42b780331316 0x262e2a585c70b4a 0x17a44db89db0c21 0x324c3b949db976e) (w 0x156621384490ab2 0x262e3ee898b0f51 0x281e3f185a31079 0x230a512c5f7177d))))))) (q (q (q (q (q (q (w 0x29541898a8b16f2 0x19bc2cd8c890b8e 0x166c4ed88209187 0x214c46187e69453) (w 0x12e431889429187 0x250e2e388b714aa 0x25ce08a867312e5 0x29662248ac10f39)) (q (w 0x2892541c6d51039 0xd165458323068a 0x193c16181c313bd 0x7244c5881a93bf) (w 0x6422082870b42 0x230e51488c29317 0x262c3f780c716b9 0x18d41628ad8944b))) (q (q (w 0x219c25c80e9118e 0x262c3f784270892 0x16840e48a251186 0x2c440b48678032) (w 0x231c27c88c2918f 0x16840e484630882 0x219e43384f10032 0x2af2461c89300dd)) (q (w 0x7a45e148c78596 0x9a446341e991d6 0x2a0c43387dd118f 0x1b5636c83250daa) (w 0x224c1be8b3f16f1 0x192c66848678346 0xf124c5c4850696 0x18443388a258bd6)))) (q (q (q (w 0x83c1048cff14aa 0x152c2b78d590ada 0x1684404880b0b8e 0x28a62cd81c90b46) (w 0xc3236ac6d51001 0x1364349430d8b9e 0x277e62b89de9507 0x18c4339893b1121)) (q (w 0x34c56d88918d26 0x207432087ef084e 0x2ad62d5881c952f 0x2ade2e7820b0c21) (w 0x12944708dab1199 0x2af618c816f0386 0x2a5c17c89fd0fdd 0x2ad43f78819030e))) (q (q (w 0x1e546d88370952f 0x112c1c586ef1583 0xc0417d80ed01d6 0x34c4ff8165020e) (w 0x21244208857084e 0x1b4436b86c10ff6 0x184254bc6d5152e 0x167c52c4adb8452)) (q (w 0x2b8e66d81f695bb 0x2c7e337835d16da 0x206a590c59f1675 0x109c069881915ba) (w 0x34c52c4add8da2 0x1fbc54b8adc94b3 0x2cee17c89fc95bb 0xc6419685f11755))))) (q (q (q (q (w 0xbe44ff8818967f 0x8d456d4add95ba 0x2b6e17c8904846b 0x296256ecadd0fdd) (w 0xa5252cc59f084e 0x1e544a34b4384ea 0x3b407588d50dde 0x27fc083830105f6)) (q (w 0x61c2b2838b02ca 0x34c36a859f0a8e 0x29624ffc6d71082 0x2a5c42789ff15b6) (w 0x34c56e87fb1092 0x1862427cadd0ff6 0x340c5ea49ff8412 0x213a52cc5b10a96))) (q (q (w 0x7b63f780d303da 0x213e6ac89ff0add 0x8266ac82090add 0x33ea0f6c1ed1039) (w 0x7b43ee49ff8b9a 0x1a8c1998a2e83db 0x24ec0fb4a978d4e 0x2b76318867315b7)) (q (w 0xc6419685ed1579 0x15bc67f8ce0957b 0x1b4452a86310ada 0x56a5a3c5b10b8e) (w 0x16945e94bbf98ae 0x18c4331896a978b 0x2f1e289853892d7 0x14c25e5cc570f25)))) (q (q (q (w 0x5840864bd3881e 0x19cc2f34be180c6 0x175462b8ae28bcf 0x2b42254ae38d2a) (w 0x1a3a00fc01f0892 0xf12056c5d309da 0x1740854beb8a36 0x303e139870a97df)) (q (w 0xc6434985e70d2d 0x1d5e0e187568bcf 0x28c2617c20f0ae5 0x60414845f78bee) (w 0x1d5e32787569883 0x30e06184b3087d 0xbde140894105ee 0x3582259c27b1949))) (q (q (w 0xb1c4554c6d8912 0x24de2cf89369157 0xb8249dc64f1275 0x7fc56842e18a42) (w 0x2526325894895a3 0x2a6a18bc6c1062d 0x1b344ed4a9b8596 0x2cfe3608b3e93b7)) (q (w 0x3412040c2d10101 0x167c6964c758b62 0x32962cf89469927 0x1c1256cc63515b1) (w 0x1b14242470586a2 0x29b60b68a6c890b 0x2e3a492c5ad1249 0x117c2b58bf90012)))))) (q (q (q (q (q (w 0xa7c31a86950c76 0xcac07182a509d6 0x15a45fb839a8ad7 0x18b422c83df0cc2) (w 0x18a426e868f091e 0xf52330c6d3142e 0xec08243d59822 0x9760b5825c820b)) (q (w 0x1c12040c16d0101 0xc6457147058d9a 0x9460b58250942f 0x2f72571c64118cd) (w 0x18ac63a4bf9945a 0x13945564bdf97be 0x9240ec4aad8656 0x12441648bb89823))) (q (q (w 0x2ab25dcc4630882 0x1b4422082c917be 0x7b667b81ed1772 0x1a4c34b86731105) (w 0x18d41614bb98632 0x7b440e4bdf8c52 0xe1c6a4869483db 0x29a42a44c678972)) (q (w 0xd5435c454998ae 0x31d608b815694d3 0x8f412182db1595 0x32d60b28d5d06de) (w 0xd7e291835f0df9 0x307a37ec16f0a7d 0x6840074cbf8da2 0xb0c3ab81c503ee)))) (q (q (q (w 0x4f408981150276 0x33563d487dc8277 0x32243f2859d0fcd 0x23ac633844899c3) (w 0x7b400c859b084e 0x1f8c2d0883e98cf 0x33fe27c81b099f7 0x340e0f68cd50031)) (q (w 0x1aa40698365134d 0xfac1f985310d46 0x269e21384f9122e 0x156426084bb1a95) (w 0x269c213846f0082 0x156621384f9122e 0x245c58a83f3131d 0x198c36a842709f2))) (q (q (w 0x171c6344b158d2a 0x187c069801e98d3 0x269c2bc8d210d46 0x6421384f9122e) (w 0x1344284853c803f 0x8244cb8820934f 0x171c0f680190b36 0x31a24cbcd030a96)) (q (w 0xe1c658892915ba 0x24ec32785c70ada 0x1b044cb4d058a96 0x18a418449979042) (w 0x24a425c82351766 0x15b41c38943088e 0x2d44184c5c70a96 0x642cd8427132e))))) (q (q (q (q (w 0x646768d0303da 0x2c5440b499783da 0x2f142bb81f9041e 0x15b41c384470972) (w 0x166c68185c70a96 0x7b44cb84270032 0x166c6828d02932f 0x356421381ed0032)) (q (w 0x642cd854b132e 0x265e68185c703da 0x2c5631586390579 0x7b400c899719d9) (w 0xe1c1958c68932f 0x152c6438bc496a3 0x171c2cd8ced18d3 0x321c1848cec990f))) (q (q (w 0x340c4cb86d71286 0x7b400c859b084e 0x250e6fa88208613 0x1b044db830d06a9) (w 0x21342ce8852861b 0x1e5c59f8b1e932f 0x192c06984490972 0x16743fc4797884e)) (q (w 0x167440d47f98fee 0x1fe43cb8996963f 0x1e5e0f680191286 0x205a458c8b1107d) (w 0x1aa2643c5770ab2 0x18e42ed82c30662 0xe7c074859511c2 0x13e4327891708de)))) (q (q (q (w 0x166c21387f51a07 0xc2464381bf0032 0x321e0f686d50f2e 0x341614b82f91121) (w 0x23ac224855d0972 0x193c00c859b084e 0x1fbc36b80d303da 0x20fa2aec819190e)) (q (w 0x15743fc859d0ab2 0x7b436a87970032 0x211c00f883c8ab3 0x642ae87f90ab2) (w 0x7e0f686d50f2e 0x7b400c855d163d 0x342427888888ab3 0x1c742c4815f06ca))) (q (q (w 0x12e407680eb03d2 0x23ac2248501079e 0x110423185590f16 0xc240e48653084e) (w 0x1e5c00c855d0ff2 0x7c36b81ed0daa 0xa5c0bf8d76803f 0x319c22582f9070e)) (q (w 0x7a62e38309084e 0x7a2280c57908d9 0x7e3f7801f01a6 0xf120f4c30d1041) (w 0xc5c5d58407095a 0x342c4d886c1131a 0x9ec0f4854d132e 0x7c18481ed0032))))))))) (q (q (q (q (q (q (q (q (w 0x166c2138d0283d3 0xc240df81ed0032 0x1eca18bc1e9102e 0x245c298810507d6) (w 0x14bc07584c1021a 0x109c0b288eb020e 0x22c436a854d89f2 0xb1c59b81ed0032)) (q (w 0xc5c0f4801f0612 0x35dc3188b5083d3 0x109c0f4819d0b82 0x7da0f4c01f0612) (w 0x23da18bc929158e 0x16408480e91a5e 0xc5c0db825303ca 0x1b5c68682c70b36))) (q (q (w 0x109c59b84490972 0x7c16381e90032 0x206200fc1ed0612 0x18c434941e9963e) (w 0xc2627f8d2283db 0xc5e34885cf13bd 0x204c32784eb1a09 0x1f7440c8187003e)) (q (w 0x1dfc49045598fde 0x20722aec34f0d46 0x22422acc5590da2 0x20942728579957a) (w 0x370c5dc45898c9e 0x23a22e0c7cf09d6 0x2ad42ac46d5830e 0xa5c0c687b08ab3)))) (q (q (q (w 0x1274236471d8206 0x1e5e3b887751936 0x12743d9c0ed08dd 0xdba3fcc7750f2e) (w 0xe40da48479b62 0x2d346668490836b 0x2962474ccbf0b8e 0x171c5a688e9190a)) (q (w 0x118c2d386410da2 0x31a462c45598ab2 0x2072474c5a50b8e 0x139c1e245598ab2) (w 0x10dc46b48f789aa 0x13e4171492181b6 0xb3433042e389e2 0x26363f887ed0fea))) (q (q (w 0x1a0e27884f90d05 0x1e7a4cbc4eb1819 0x954106479f84da 0x37d441749b18702) (w 0x2894491882093bf 0x13c44ef84d509ce 0x7c25c89510a5e 0x2cc56044e78c9e)) (q (w 0x7c4ef86ef09f2 0xdcc0e8829694b3 0x2ad627c8ad883a3 0xbe4349866f1042) (w 0x41c07484e703a2 0x2cc2273c7ef021a 0x254429787eb09e2 0x1a4c10a868e957b))))) (q (q (q (q (w 0x12e437187eb156a 0x41c0748bcb157a 0x194c1b082d709ce 0x1a0c29744e78ab2) (w 0x13e418588208d07 0xc2e341852f09e2 0x1a0e1a489b71041 0x5c44d88a151515)) (q (w 0x10343e4834904da 0x16434184f90a62 0x12e440089c9021a 0x5c63ee84e70616) (w 0x1f141ac8a3f1021 0x1b5440485e70386 0x1fb416b8a2909d6 0x594329801f1006))) (q (q (w 0x139e3cf87ca8617 0x9b41c08b2d1515 0xd2433e84e70a06 0x139e1a484e68a07) (w 0x26c2281c01f0a05 0x95c1c04683864a 0xd24371c3251772 0x57c18585030f3f)) (q (w 0x13ac341430b82c6 0x1f7c3ed87c30692 0x5940af801f0616 0x5c62ac817102c6) (w 0x7c401895113bd 0x2172185c4b909d6 0xaf419686350b9e 0x194c16b864f0f26)))) (q (q (q (w 0x1bbc17d87948a07 0x228c38a836f1aba 0x1a0e1988635156a 0x1c565e583191b89) (w 0x1fb43ff86ef108d 0xbe43c9c6c10526 0x9c431a85cf0d2a 0x1f160fc864f057a)) (q (w 0x1e4c589861f13b9 0x173c34a82f906de 0x7e43e283310d06 0x5c433e830b1796) (w 0x3ac08680611b82 0x194c16b810701d2 0x13ac3ef430b8ab2 0x18d438a4683803e))) (q (q (w 0x1c523c9cbcb03e2 0x227c3f587c5956a 0x1a0c5e581f10f26 0xb5c185810701d2) (w 0x5c436c85590ca6 0x1a0e13882c28617 0xc2c0b886d90e0d 0x224c0e1868282e3)) (q (w 0xbe41918a8b0526 0x8f444c430b8c9e 0x34a46d7882f0d07 0x209440186ef03a2) (w 0xafc2e7886a8e0f 0x1a5c3c9c6330c6a 0xbe432781ed0d26 0x1c1c275880103a2)))))) (q (q (q (q (q (w 0x3a416b801f00c2 0x194c08680ed01d6 0x21ae2e78be88e0f 0x8541b78d3b1189) (w 0x2f2c26e886b05f2 0x1c1c3ef87db0fc6 0x193c16b80e9003e 0xbec56047078ca6)) (q (w 0x2fd457e81d10dde 0x3b407580611a3e 0x1f8a0e8c707021a 0x5c438381d10dae) (w 0x74608387ef0ab2 0x16ec383c5a30f39 0xcb42f38697104e 0x20945e581f109ca))) (q (q (w 0x7b43c986928bcf 0x7b626e864f17d2 0x9c415f81c30631 0x17040f682f90526) (w 0x20223c9c64f02c2 0x28a426e86d511d2 0xb5c2f38793100e 0x1b5c41245e78ca6)) (q (w 0x18c43068a568f27 0x994007809b013e 0x4d4070814b0e2a 0x1dc19681f10272) (w 0x2f2c275850313f6 0x193c32982d70f9e 0x57c0b085038dae 0x5c42f3879317ea)))) (q (q (q (w 0x156407481d1003e 0xcb436b81ec8bcf 0x1fc43fa81ed9796 0x7c0b880e90bce) (w 0x179e2ac865305ae 0xc62306c01f1025 0x292444147159492 0x2fa434986350ce6)) (q (w 0xc24238486b89ba 0xa4c312827510f2 0x34a4410886b05f2 0x5c430688170aee) (w 0x4240308dc105ae 0xc262ac86530bce 0x140a306c01f0f25 0x4e2281c06302be))) (q (q (w 0x3c3c9c07501c2 0x11c2435c4dd1446 0x189413a88790a76 0x3dc078886a8a77) (w 0x205c29d829305f2 0x5c4184860d0a06 0x1846e081d102be 0x15642bb85e70212)) (q (w 0x349c04e43098fde 0x4c40a3c117028e 0x1d407080590a07 0x7b40748bdb0212) (w 0x1f8c0b084dd0f86 0x5c418487df0fb6 0x156432982d7003e 0x56a0e8c1d102be))))) (q (q (q (q (w 0xc2628981ed8116 0x16ec38388e9104d 0x1f7c3f884e51b6a 0x179e00f8825003e) (w 0x22c0ad83ff0141 0x8340e18bde8c1b 0x205a106c3810d26 0xc2c10647c382e2)) (q (w 0x1b6c26e80e90692 0x1b6c26e89b0841b 0x20642ea88928fb7 0xbe45f48a230fb6) (w 0x14ec14a8293030e 0x15dc106810900c2 0x1f743f78dc10db6 0x5c42f387c302ea))) (q (q (w 0xe120b8c1d10ab2 0xb0a0e8c37f12fe 0x8ac0fb420d993e 0x1a4410981de870b) (w 0xae431a83771126 0x2a6c0df82cb18c6 0x1dfc19a838886ef 0x1874216834f0526)) (q (w 0x340c05983cb0c4a 0x2324297438989f2 0x2cc463984f104e2 0x3a41c4882f0cde) (w 0x20944018165020e 0x224229dc01f0fe2 0x6fc29d864f09d6 0x43411d8b968ab3)))) (q (q (q (w 0x5842e045d586e6 0xa5c0bf85d502ca 0x264446645e7837e 0x13e4298840d11fa) (w 0x179c3fa87ff02ca 0x340a2f3c30d037e 0x1fb44038811122a 0xc342ac82f90bce)) (q (w 0xe22186c1bf0a76 0x7c41289df02ca 0x5941c488208a77 0x28042ea4389837e) (w 0x2f7c22185928ab3 0x173c34a86310cc6 0x1f3a2f3c64f119a 0x3840b0805904a2))) (q (q (w 0x3a45ed81070212 0x6fc29d84eb0bce 0x1b041c48d1f0712 0xc641358db284a3) (w 0x17540b281610f9e 0x94417c829702fe 0x10b42ae4251837e 0x13e41e58d030c3a)) (q (w 0x9443fa87ff02ca 0xc340df85770d82 0x21cc6a9425182e2 0x1a8c19885db11c2) (w 0x13e4681861d069e 0x6fc38883898c9e 0x5c41868251100e 0x1a4c2528b1084a3))))))) (q (q (q (q (q (q (w 0xc36272816f11be 0x6fc2ac82f90dae 0xf142848d088a77 0x1f043188c948ab3) (w 0xcc41b6823b03c2 0x6fc32782c30eae 0x14fc30388e08abb 0x164278839f03c2)) (q (w 0x1894084887908e2 0x1754074855c8bab 0xa4c14b827102fe 0x1394231830d05f2) (w 0x14ec0af86d7037e 0x193c36b8578861b 0xc343f8846309ba 0x110c55b430d803e))) (q (q (w 0x110e32788cd0586 0x3a4083815f0ba9 0x9c430f817f0886 0x224417c8293052e) (w 0x1d9c0df864f0dae 0x7c40184dd0a4e 0x9440b8830d0fda 0x31f42e6855884a3)) (q (w 0xc360b787330dae 0x51e03a816f028d 0x1c72221cdaf0e39 0x94229dc33506ca) (w 0xdda128c1710b5a 0x57c08380e90616 0x1212185c6d91536 0xe243ff4345868a)))) (q (q (q (w 0x9dc0df830b0fea 0x5c412885ad068a 0x94600b856482e3 0xe22185c2411ab9) (w 0xa4a1a2c1bf0b5a 0x18e463f437784e6 0xe7c2ed83310b32 0x11bc23988a5069e)) (q (w 0x36c4f844858c9e 0xc042aa82968abb 0x1abc1ed83c48aab 0x27aa1edc9a70a86) (w 0x3dc532454389d6 0x94c2f688cd0c2e 0x22444928bb9065a 0x13ac0df864f0b5a))) (q (q (w 0x198c58c8d5484a7 0x198c3a086310c6a 0x94e23182528af3 0x2ee22eac3910789) (w 0x3dc43145e78386 0x29245e584a50c72 0x70c0f8864f02de 0x13742318bb90bda)) (q (w 0x25c45e5460785ae 0x17040f8806302c2 0x1f8c40384eb1772 0x94e12982d70c0e) (w 0x5bc23184a50619 0x237c69d8714861b 0xb5c25285590b9a 0x2094272816f061a))))) (q (q (q (q (w 0x94e00f846304a6 0xcb45e5430d868a 0x15e4242869301d2 0x15660b2836e890b) (w 0x121627c85e70909 0x94c18682d709d6 0xd1416b8484861b 0x200c0b2852f0972)) (q (w 0x7c12984f9061a 0xc3602982b884a7 0x121612986d7102d 0x22941f9803b1a45) (w 0x324067810108e6 0xcc458d45c189f2 0x3fc6d282bd0796 0x109448b846f01d2))) (q (q (w 0x118c24a88d70c76 0x13e429380cf018e 0x1c4607487c48c0f 0x2962303c64f0c0d) (w 0x3a40768bcb03f2 0x1f7c0b285c10216 0xd1416b86071006 0x33c2bb801f090a)) (q (w 0xf8a242c1710192 0x13c424a85c182de 0x2c44319857911ae 0x13ac2f38ce30d26) (w 0x31c2428463064a 0x124c357460782e2 0x4e425883e5078a 0x5ec6da80b10266)))) (q (q (q (w 0x348a058c32509ca 0x1a8c48b804307e6 0x168c2b1861b0c42 0x19f42dd888d030e) (w 0x139a021c4f9003e 0x12e4297815f02c6 0x231c3ef80431922 0xc94058882509f2)) (q (w 0x15dc00f84630c0e 0x5c406480cf018e 0x224c4d84043890a 0xc9409c821710da) (w 0x2c40bd84948163 0x1a4c319845f11ae 0x20ac19284eb132e 0x31c00f84630086))) (q (q (w 0x75a021c48502e2 0x1b640214217830e 0x3b45f74043890a 0xfcc2168b02890b) (w 0x11cc4c1846f114a 0x28fc0e1871109f2 0x32d429883cb0662 0x13ac1a282d70fb2)) (q (w 0x94c69a84f902ca 0x7c3f8867d0fda 0x2c466742538086 0x1b6c0bd8db50d26) (w 0x2c606384eb064a 0x15e21f9c01f0fe2 0xc9427586930bce 0x1b641f987f505c6)))))) (q (q (q (q (q (w 0x10c3f8825306c2 0x10e0b88577003e 0x13ac33884351375 0xc4c5bc8a8682e3) (w 0x13740ba81d10646 0xe1c5dd41d18db6 0x32fc247881684a7 0x70c2a142e38086)) (q (w 0x16ac27c838912d6 0xb8e02182e30da2 0xc4e00f84630b11 0xa9c1578319062d) (w 0x2b8c1c4896b0386 0x13e402185ab0da2 0xb8c36885ab0626 0xccc3ca40438086))) (q (q (w 0xf12171c37306de 0x2cfc46f431391f2 0xc8e0218942862f 0x1b641a4816d0dc5) (w 0xfce216846e8713 0x5ac4b244b189fa 0x15e61ac8bde89cf 0x117a2c4c0830139)) (q (w 0x31c54e45698ad2 0xa5a303c6d50f4a 0x1abe0c387a5140a 0x1a5c33985cf1185) (w 0xe6c63047118d26 0xa5c13a8b268e2b 0x1d9e1a58cd08e83 0x2e0c43a822f0a85)))) (q (q (q (w 0x17cc11c422f8cde 0x1f062d28c688a87 0x5b438847c38b8e 0x18ec15d471189d6) (w 0x188423647c58c5a 0x1c4619287108fb7 0x18340a9852502b5 0x260c3e445258112)) (q (w 0x1afc6098bea8c1b 0x2db45c1866f192a 0x116235fc4eb0c7e 0x1f8e3478bf7171e) (w 0x1a4a3f6ca230219 0xb0c5ef827112be 0x218e229856c8feb 0x18a431686550fc5))) (q (q (w 0x44433885d48cab 0x2ed42ea41119766 0x2f8c5ea85eb08a6 0x1e823f1ccbf0b8e) (w 0x18cc2dd845f070e 0x13740bd879e8f43 0x21ae20d83c48f3f 0x2eba1edc4dd07b5)) (q (w 0x35f431986231956 0x181e0c384dd0c0e 0xbe45f487a10d25 0x137436a80c70c0e) (w 0x15cc6c3845e8c0f 0x1e862838a5e8ae7 0x7da441c3511825 0x19cc16f8ddb18a2))))) (q (q (q (q (w 0xb7e2d985c70c62 0x208426e8b3f1135 0x170628985c08ce7 0x1c5626e8bf70e29) (w 0x30c2088c2df0221 0xfec45b8b4d0c62 0xb7e2d885c71766 0xfee32282cd0cb9)) (q (w 0x1a4c2e686330e29 0x197626e832517d2 0x137444082531761 0x182c5e383c484a7) (w 0x182e3cc84dd0b9a 0x94c305812517d1 0x195432c854707b6 0x94e247866109ba))) (q (q (w 0x32fc12986070fcd 0x2b41e24253891e 0x17546308633015b 0x182e278847287b7) (w 0x206a32ac9971001 0x1c5c69946598646 0x1b5238ac6250cc3 0x339c1e884eb1a9e)) (q (w 0x1f740c38cef1b3a 0xa1c32c801f0b3a 0xf543f747999032 0x339a3ccc7991103) (w 0xdcc38e8ad1051a 0x226e0308d929123 0x19522e2cb3d0b8a 0x185232ac7990b8e)))) (q (q (q (w 0x14c41b9840d0476 0x13e435185db02ca 0x198c2e38c5d1042 0x13ac45b82f91766) (w 0x195640b87990caa 0x2d3a3ccc1c518fd 0x14c41e58db119b2 0xdcc121824906de)) (q (w 0x7bc3ac48a389f2 0x149c5e0865483df 0x22be4578b68914b 0x5946d787890dde) (w 0x11bc07588ef066a 0x4469148b7885a 0x80410281ab19ce 0x2b2c0718b0503f2))) (q (q (w 0x2cc17c88b70fb2 0xcd40b2853119b2 0x3ac48b804111de 0x230e3f2842d08de) (w 0x4043f38d0f16cd 0x7c143871d0086 0x5c691404382ca 0x5fc2b38ce71a1e)) (q (w 0x1f6419580e3160a 0x230c1b98ad10086 0x10447783350166 0x10b423780eb122e) (w 0xf2c2988cd9099a 0x1fac452895102ca 0x1b04227867d003e 0x1f9423185270caa)))))))) (q (q (q (q (q (q (w 0x16743cb8b088087 0x11bc19a80410086 0x10b44778d21122e 0xf2c2988cd9099a) (w 0x1fac227816512a2 0x7c231867d0d82 0x22943f285270caa 0x4065b88ae48087)) (q (w 0x149c32a86d91001 0x35f43a087a4889f 0x1846d24741830e 0x42c02e8b748fb3) (w 0x175a3f2cda5020e 0x58c58147e780c2 0x1fae572852f0a5a 0x1e5a452ccd90a61))) (q (q (w 0x228c6d783630d56 0x14c429783350b46 0x1e5e3f283bc8d57 0x369429989830825) (w 0x1d1c1de87970f02 0x7c33e87ea8f2f 0x343c00b8c148fcb 0xc8c42989371926)) (q (w 0x19f414387410602 0x9245bb47eb803e 0x4e40b587d71187 0x38c582817f0d76) (w 0x1f5e3f587ff0656 0x189c2a387f91611 0x348434186ab0b8a 0x3ac3eb80b311de)))) (q (q (q (w 0x168c29784b9093e 0x10b4236846f0082 0x195436087e5139a 0x594021844f0a4e) (w 0x3ac3eb45c5889e 0x12e41f5847301da 0x113c297853119b2 0x195436080430b46)) (q (w 0x1cf22e2c5c50a4e 0x1aae27580e30656 0x171622781650b89 0x171439ec1650795) (w 0x2c7459245c5889e 0x1e5c0308701021a 0x221c3ff47978b46 0x159a3ebc17f030e))) (q (q (w 0x40429983cd0792 0x13cc0b287970fae 0x1b042e284f909ee 0x149c32a801f0cfa) (w 0x40602185a3089e 0x228a2b3c4f91149 0x11bc0768165116e 0x1f422e2c4f9085a)) (q (w 0x2c140b5817f1186 0x1fdc071832b0d56 0x14bc2988ae50b8a 0x159c27c801f0cfa) (w 0x1954360884d02ca 0x404021844f0a4e 0x1aec09d81368087 0x1aac582864f04f6))))) (q (q (q (q (w 0x338419180e30656 0x13e439e84eb0086 0x149c32a86c1109a 0x1a8a021c101089e) (w 0x18741a7810185ba 0x11bc0208d4a8277 0xd4007404188da 0x2b94452882085bb)) (q (w 0x1aae1e5801f0cfa 0xcac56a863310b9 0x20842e286bb8fde 0x149c3298463092a) (w 0x14bc35585c70a62 0x149c32a87dd0d82 0x2082021c44f0086 0x10c36085c589f2))) (q (q (w 0x1492021c5270caa 0x594021465584b2 0x2c4c1174043889e 0x1bca117c6990cfa) (w 0x1c42227c0cf0192 0x1aae33e88111626 0x119631084650b05 0x1bda2b5c2c70ad5)) (q (w 0x41c085842f019e 0x1cf623983a308de 0x2dd2362c6c51315 0x11bc083842d019e) (w 0x22ba3cbc3cb0a5e 0x1d543ac86e70f0e 0x3ac3138273066e 0x11b4113857b01da)))) (q (q (q (w 0x127c4778d2108de 0x1aac45284cd085a 0x7c298852f0796 0x19643f7822f0cfa) (w 0x2aac4ce8bea845f 0x8fc17c85590662 0x8fe32586c11706 0x11cc207803b0f2d)) (q (w 0x1566298873d0216 0x18842168b590999 0x14bc25c823e8cb3 0x171c309423f845e) (w 0x8ec44888190b66 0x176c2bd83730c4e 0x23bc69088b7066a 0x3b420688210166))) (q (q (w 0x1564266849f08d2 0xe8429883cb0392 0x127e297867d003e 0x9462eb818d04a1) (w 0x1964236849f0085 0x14c41e5801f0cfa 0x8bc11f87ef0a5e 0x348419a85e4893f)) (q (w 0x1fe43dc84cd11de 0x127c11f88530ace 0x8bc298852f0796 0x8be191801f0cfa) (w 0x8fe11784f11665 0x15ac11f85c5045d 0xc94476422f8086 0x10c400815f0596)))))) (q (q (q (q (q (w 0x7a4117c22f02ca 0x200436c8996847f 0x317224fc23f0b8e 0x1404690455989d6) (w 0xf2c572457b885a 0x2f6c45545c58a5e 0x10c24f83230966 0x13342bd881a893f)) (q (w 0x159c29785310796 0x1564410816509f2 0x127c117801f0cfa 0x10c2b58323047e) (w 0x1f7430388188087 0x1b5c1ea422f8dae 0x127e0218816847f 0x127c676822f0fdd))) (q (q (w 0x13366178572845f 0x19c426685c10ba9 0x31642bf86310c66 0x127c26e822f0b8e) (w 0x8be24f86d707aa 0x26f2266c1730a7d 0x3dc1614559886a 0x2fd438888068ad7)) (q (w 0x10c5fa879f0086 0x9d437340439002 0x1a7c0d986270e46 0x187c33041b39b7a) (w 0x29cc44a86a30746 0x1c522b9c3350666 0x1604239846d16de 0x34cc06781028af7)))) (q (q (q (w 0x225423283a30366 0xccc2a386a114e6 0x3ac49341b3866a 0x23fc2ef871716de) (w 0x362435480b31112 0x19cc24f44659112 0x10bc38b87fc8b83 0x22422ebc46f10f2)) (q (w 0x3fc2b28ce707a2 0x36c46d784430316 0x3ac23486ef0c4e 0x15ec2c383a30bae) (w 0xccc2a385730d3a 0x33c29d418b866a 0x6cc0c5800104a2 0x119c08340018a8e))) (q (q (w 0x198c144828f0c4e 0xbe417d869311a2 0x151c1b8836f15f6 0x106c0b883c48317) (w 0x62c0af83e30a7e 0x119427884ff09fa 0x19f400086d709ba 0x436b88808003)) (q (w 0x10c24f85c10392 0x60f48819045e 0x10e07683a308e5 0x15fa0b8c42f1a21) (w 0x127c36b84dd0222 0x640d822f0002 0x2088c5131ab5 0x624f823f0646))))) (q (q (q (q (w 0x1e420c5c1c50ad5 0x1c4440041b38da2 0x1fd2117c0010366 0xd6408580e915da) (w 0x13ac0b2859f030e 0x2e6a11fc4eb1772 0x149404d80f101ee 0x9641ac816b0112)) (q (w 0x16451184eb1772 0x20743228463047e 0x207435f88170002 0x20643ee881b0002) (w 0x440e86d1045e 0x167c129422f8fde 0x206c40c87dd0da6 0x1fbc1178001103a))) (q (q (w 0x440e86d107aa 0x8fe1438322845f 0x7da128c1650215 0x19dc49d859112b2) (w 0x2edc6a886310cea 0x94e1a586cd0bd2 0x11f2144c0e514d5 0xbd21eac4330912)) (q (w 0x17ac546444382ce 0x119e3708c2088cb 0x121a234c0fb1255 0x2454224447d876a) (w 0x1b443f1449f85f2 0x6dc134876c8a77 0x2e641f687da8acb 0x15ce13281f68ad7)))) (q (q (q (w 0x330a2bdc6e10449 0x28b41d9457f8b6e 0x165415f85eb08f2 0x18bc52545c18b26) (w 0xb2c47345d78c52 0x181e01b810c8bcb 0x300a32cc0550585 0x134636d867109a2)) (q (w 0x61c67385bb1b69 0x2a6c1628a0e8cc3 0x263400087fa8ce7 0xb34508469d8fe2) (w 0x209c41486611056 0x1a741918a9b0fbe 0xd8436d83b70ce6 0x19cc191822f0a4e))) (w 0x5d436d8a9b076e 0x45f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139102516093015),(3,387322213545590788),(9,468400752277233669),(12,66527433515093),(15,16979255381),(17,1121523314164293729),(18,70124486754712069675851909),(30,1026920227353051177),(32,30831076793430702073430092),(33,56631157776391),(34,468396903785209861),(45,17593662578695),(54,11275468937),(55,9445602264933595562144),(57,68725651152941),(64,106115020169364),(72,113260906021007),(73,7674633752568625479820),(82,722988418703555085364703068164),(84,140199679279127),(86,9445872513899338350798),(88,1139534415078629397),(89,69825297129531),(91,140752589430953),(97,117661972979867),(107,3099287204209620992004),(128,110621398517228527652814911),(129,454899300049461268),(130,3689691127350883926025),(135,563017030409134125),(136,9445746392767397486752),(140,8080619758073133826195),(157,13503588675189469765710),(159,1004423675800354956),(161,1004423673317326988),(162,8412688192243149996164),(163,8301732974134400450693),(164,563000535318634528),(180,7084364967106554347584),(184,6308945939),(190,1139534413736378513),(197,1108012514678292615),(199,47834460618805),(216,4685909895568966721557),(217,141304223694912),(218,1324114368627269641),(221,1108012515215138985),(229,4686035998007800537120),(231,140204712845502),(232,1139534415078629560),(244,126459139006569),(246,8191286718314249896081),(247,175375997321260),(254,140204713042111),(259,490925348289396781),(260,71335183677961894102442152),(262,74355505694869940722958368),(267,3837377660033761067016),(274,140750441750688),(278,68009752131199995640807559),(279,1139534413735583828),(282,1153051262549614759),(287,139103723774005),(290,15101075640),(291,222853690697250030531020988462),(294,932341890627543180),(296,53330676203528),(297,1148553160480841921),(302,95119098388615),(304,106115355779217),(311,990912327162527892),(315,139103321989289),(316,906210496653136089734894305340),(324,8449568153646822473861),(345,1112492474201464965),(346,631424986680919950936589779111),(348,104465954029718),(352,46732801212438),(361,117110136283270),(364,140754200354985),(365,69825297096763),(366,9798975495),(367,9445872513349582553256),(368,140204712845493),(369,14905541204448148529184),(370,855786744276238478),(373,9298023808193998979227),(377,1108009767241474203),(378,292766963879641105),(379,619039843447665090482360778939),(388,8301967182756507205777),(389,436884902143975441),(390,896320791800758407),(391,106115557138606),(392,12953559214),(393,9224371956932157210771),(395,140754603188429),(396,16980091054),(397,140200685936800),(401,139103724535895),(407,140754200363189),(413,174830805057599),(414,4501460462632102674469),(415,224855832305670),(416,123709890896076),(418,1040424431178752087),(423,69825297276990),(426,17114325164),(427,140199880671404),(431,1148555360443424943),(437,9445746397716005118112),(443,32989308690452),(449,125909249401001),(450,105015844151468),(452,16980345025),(478,224306412503116),(485,53332622811168),(490,9076811516241478590662),(493,633901773121827541580049457358),(497,9335065933273747808416),(505,51683154124822),(506,38387453479846891496267846),(508,102266259513485),(509,140754200232129),(520,563003284902903825),(536,108312969494662),(545,436884902009708561),(551,224853684822022),(562,9076843046387611984070),(563,1013431976714698945),(564,1108009218291196117),(570,8560320698775009263749),(571,999887088206897294),(573,14966907031),(574,609136020754357694537386868870),(575,999917878962077846),(578,47831507533831),(591,851230912812589076),(593,1008905279020638229),(594,1139534415548506272),(600,69825095983126),(601,117110136447109),(602,75868175800576053846638739),(603,9224385468831423414426),(613,15101305038),(614,9445746397716005126289),(616,139103322202305),(627,1139531663681945745),(640,4095650118955552137298),(641,557139514502138156813596590216),(658,42207532655818064223487422742362464392),(669,9335174024613211054177),(673,7637807827213723418766),(676,999893686014886033),(678,4685909891720541642772),(682,292763115857379348),(684,140202498285781),(686,990909028627644563),(688,572024227247915055),(690,9445602264933326987431),(691,572010484829118496),(692,71637452026350402495201428),(693,3837386685927398170694),(697,102266461077649),(700,138000454697110),(701,123708011520160),(702,1031423831544316038),(703,16711876777),(706,109407246106646),(708,7674566190327542120583),(709,563017030140862524),(710,572010485164728352),(715,1148545463832068262),(730,136904567357609),(736,609136625549358438621461758118),(738,37480279499791652702765088),(746,1031444175731146949),(747,135802438254779),(754,869299193432580246),(755,1153060608331710631),(763,1148545463832322223),(766,628944875140655635248625090734),(770,1148553160547639473),(771,17593729712135),(773,122601385541654),(774,79171347095574),(775,77380550686333686760734924),(810,5152286701149666038394332898271368),(812,9076694405056497369223),(814,77380587534781988810170561),(822,121510263562372),(831,70126147164364328347664516),(832,29319956398883712532529156),(833,571992889958408224),(845,8560320698774942154901),(854,9482775003198496850098),(855,544758907138607916221928480809),(860,1153061708313116862),(861,1139540462594072628),(865,828761848916811924),(866,140204712665257),(874,633901772789241148365995319316),(881,9445872497404247785632),(882,959367887847833774),(883,216055242866692),(884,218254266122244),(885,47834460635158),(886,213858904293420),(887,222652312633348),(888,3318039),(889,224851335888900),(890,7748447747163028619411),(891,1475820599486753849348),(892,3318025),(893,3350793),(894,1153045214564942032),(895,1148555359436914878),(896,468429889805295621),(897,68725181653069),(898,140204243140801),(899,4464598510126361813012),(900,1004420927289540672),(901,3320765255823988736044),(902,118210252128422),(903,4612176961917619044372),(904,140754468643009),(905,77379369892027893688828052),(908,3219749),(909,3252517),(910,30527775292244086690578438),(911,3350821),(912,990910129817288885),(914,3252519),(915,3285287),(916,1153061708849987756),(917,3350823),(918,216057927548972),(919,1787960941393371154),(920,217707194990636),(921,139103322218702),(922,222105241501740),(923,224854020571180),(924,572025876515348512),(927,88859885128367218314510359),(928,257522056647699677509469937670),(929,108311895253074),(930,3136216737647807332357),(931,213861052039244),(932,9076694401757962453124),(933,3837386691973973352455),(934,4021840609816753848364),(935,572024229395554366),(936,4021840617514677665836),(937,1013426478418272388),(939,127005539819670),(942,1842007436194955310),(943,1153061707440685272),(944,990912325283381388),(945,9408852908462429626453),(946,3252549),(947,1148557009710751933),(948,3318085),(951,3252551),(952,3318087),(954,222657145061452),(955,14647120165776485146642),(956,217709342736460),(957,27204004159657838140555282),(958,4095636594410358423596),(959,572024229395554336),(961,31133160660864922755940356),(962,68725584339004),(964,3318097),(965,1026919677798555669),(966,3219821),(967,3318109),(969,8117526762517664243845),(970,1819489987478298665),(972,1040435979876712583),(974,3984965149811403989012),(976,9445881521098727366875),(977,722987208486467894123423760388),(978,3837377668281373466665),(980,125352446599209),(984,18135842856281024290144260),(985,51682885648391),(987,18135842856281025699545094),(990,68915560935102388437680265),(991,1044962122311188646),(992,8707903660211597377704),(993,9335092958717722132648),(994,116011228922022),(995,200664764760108),(1002,30225285519868054475153412),(1004,1842020079101992969),(1011,29139809861637),(1012,104465954054279),(1014,79167588925460),(1059,14905541204448148553760),(1063,633896635297792662644333117608),(1069,463924093772251215),(1070,1139548160517644476),(1071,101167217877125),(1072,1107989974287294614),(1073,71335183677961896854233301),(1074,69827377741886),(1075,633901773121683409897151439013),(1076,68726255427661),(1077,123709689569486),(1078,108313439240333),(1079,46733271195701),(1080,563003286044123168),(1081,1071984270166614182),(1082,17114587340),(1083,15101321420),(1084,51682885394454),(1085,117107988676740),(1086,1126035161941188755),(1087,1130524467246309524),(1088,140754468642868),(1089,140754602811585),(1090,50583374045204),(1093,846776246486589580),(1094,1067469668241670228),(1095,1153058409308528856),(1097,12953575596),(1098,495453140528439366),(1099,7674633752568625463432),(1100,571992890025566240),(1101,3837377666631099293701),(1102,140200081932438),(1103,140200082030742),(1104,968378385838784662),(1107,9445602264933595545769),(1108,1153061709319864508),(1110,1842020078497988625),(1112,8486529217774857560160),(1113,1112492474403037332),(1114,106115355779241),(1116,140203773083820),(1117,1153058408905760952),(1118,140754200232117),(1119,103366442524819),(1120,74357498236005666696560806),(1125,990910679707459732),(1126,1044962118687047830),(1127,32946549349750620708782124),(1128,2109620692289712716710386317246500),(1129,140754468692149),(1130,31131979875570177766735876),(1132,14832804046),(1133,105015844151461),(1134,1153060607593390268),(1135,140754468577468),(1136,1071984270166769830),(1137,1071984270166769833),(1138,139100570427540),(1139,855785096015585430),(1141,47834460618772),(1143,69825498669118),(1144,7785354754355667026052),(1145,9335052421375286984858),(1146,46733808001044),(1147,139103053717710),(1148,1126021967399051411),(1149,125907236135081),(1152,968375086901149846),(1153,9076843046386135253078),(1154,454896551270359060),(1155,1013422079700615318),(1156,69827377725500),(1157,572025878327337013),(1158,628941247698974383220416757902),(1159,9076816018191502762162),(1160,81917643235364),(1161,68725651243059),(1164,1139547610493419735),(1165,414377898519330836),(1166,201766424133708),(1167,4095636601008770613294),(1168,139102718173331),(1169,9445881522749001547998),(1171,2140029502323630850052),(1172,139100905971886),(1173,9076811516241478590614),(1174,115458788458643),(1175,5172623582532897792158853896093766),(1176,3689754181594427990020),(1177,101167217803412),(1178,16980336855),(1179,463926291520200745),(1180,130300517498972),(1181,127558852821167),(1182,1107986675550830740),(1183,12147925126),(1184,1126026915603955899),(1186,139100570427539),(1187,3837377660034230853670),(1188,1148555359906676908),(1189,139100570427525),(1190,563000536660975669),(1191,9445881521099734106327),(1192,572010485164728385),(1193,1044961022799618244),(1194,792713258540826760),(1195,563003286044188737),(1197,1153052362061512877),(1198,140204444541154),(1200,140204578291884),(1201,562985691106377760),(1203,1108005919353659542),(1204,12953575613),(1206,140750441873584),(1207,1153027619828408480),(1209,139100973138107),(1210,69827377856604),(1211,70126147164337935236415580),(1212,5192905994554511962466671773761704),(1213,14429986997),(1214,53330676187144),(1216,16711622708),(1217,53329065590801),(1218,116562259910788),(1219,9076816018191838306482),(1220,74357276803008194235818162),(1223,38387896237737305700835372),(1224,10133700628),(1225,563017029805252677),(1226,9076653869361047896214),(1228,103366442524836),(1229,563000534983155748),(1231,125350030385157),(1232,17249017920),(1233,125906430894253),(1234,136901345706132),(1236,58035080926042198874169384),(1237,563009333223923732),(1238,68726725247027),(1239,15503515688),(1241,12685058222),(1242,563003285440069692),(1243,140204712976574),(1244,1067421839351357493),(1246,140202498285778),(1247,1139538264443338916),(1248,382843355278901268),(1249,136901815607429),(1250,92370050818182),(1251,828761849185280148),(1252,53329065574417),(1253,8707709976289488437393),(1255,16980385918),(1256,136901815607460),(1257,136901949825174),(1258,139103321989304),(1259,1076464776895651990),(1260,1139547611433074872),(1261,1148557008771539137),(1264,83019436843078),(1265,140204511707358),(1266,9408965512754617868478),(1267,122606351818844),(1268,1121513967375269952),(1270,869299194305118384),(1271,9076770979996205498463),(1273,7674624745369370738828),(1274,7674638263316085088398),(1275,563000534983155732),(1276,1745043),(1278,46733271146532),(1279,77380587633850176703709204),(1281,67625669918740),(1283,8412724196295184293984),(1284,1153052362061488304),(1285,1121523864994226360),(1286,1153058410315161784),(1287,633901773084789919550507647136),(1288,139101174431904),(1289,140203236540585),(1291,1139548160047939758),(1292,136904701649080),(1293,1121523316177813670),(1294,8117414164280642797713),(1295,136904298913976),(1296,9076811514592278274246),(1297,9664012297),(1298,131407143452876),(1299,140202632290485),(1301,140202699604172),(1302,1107994922089595015),(1303,38387490413869084560539692),(1304,1071984270167023791),(1305,140750441873568),(1306,1013416031379955872),(1307,1040432680938946695),(1308,9445746394417134698656),(1309,9445746394417134690464),(1310,9445746394416664912032),(1312,14295769269),(1313,1121523316177961144),(1314,1031425481885761669),(1315,1071953480082833553),(1316,127005942497455),(1317,1126004373065261234),(1318,1148524020201046182),(1319,846777897163235461),(1320,990895284665188500),(1321,126451958226985),(1322,1153060609606852796),(1323,9076843046387410083975),(1325,855771900198109279),(1326,9445881518900173889726),(1327,1153061709118496990),(1328,1040435979876712617),(1329,9076626844463137890439),(1331,1130533264211607716),(1332,1153061708313116844),(1333,8449437547608159715461),(1334,66498041377804352138584212),(1335,1107986675551035542),(1336,9335183005970720981142),(1338,1040435979876737174),(1339,9408852906269715611783),(1340,9076816013242291151026),(1341,999900284091367574),(1342,8117414159882596286597),(1343,544992186539229222),(1344,10402971780),(1345,1153060609606770876),(1346,6494006103054195196039),(1348,1139534415213011092),(1351,5922721126019523290836145675747332),(1352,69827377872958),(1353,9445881518899099844780),(1354,83023128215684),(1355,314473646016437503046470606892),(1356,1153060608667197628),(1359,532369834048249402894339637383),(1360,846777897163571333),(1361,3763397025106856566790),(1362,4612172464368527310884),(1363,3136320334185749331972),(1364,382843355748802580),(1366,77380587534781986662424744),(1367,9334975842585475760268),(1368,140199880695953),(1369,14429888659),(1372,58337681405931764137115668),(1373,572010485097603104),(1375,9445881522747390746814),(1377,106115490029732),(1378,567488191557648428),(1380,468412297619251205),(1382,140204712845505),(1383,9076843046387410583687),(1384,4575283464424686755886),(1385,9408947493957323702462),(1386,1139529467276443829),(1387,14967038156),(1388,1130504671607119966),(1389,9076843046387410485420),(1390,9335183040059004477612),(1391,9076798001594171441302),(1392,139646366089276),(1395,869298094323663008),(1396,14429642884),(1397,563003285440167968),(1399,314465183056012789434441646124),(1400,50583642480708),(1401,1148553159809441964),(1402,68725651243067),(1403,69827176046639),(1404,69825296998447),(1407,1837538475210555468),(1408,8043753310768959438996),(1409,405368501919383568),(1411,468430992873914404),(1413,140200686092464),(1414,990910129817288852),(1415,563017029805285453),(1417,141295700901952),(1418,124807321944214),(1419,1153027620231151761),(1423,126451958227045),(1424,486445391383175204),(1425,7674638256168252850309),(1428,139103590686901),(1429,3099287203109908037636),(1431,1148557009711120606),(1434,1153060607459180732),(1436,46731995906053),(1437,103909553512484),(1438,2324523968508660645906),(1439,17114833085),(1440,125906699329705),(1441,29139474219027),(1442,1153060609606516909),(1443,1139547610292060348),(1444,1824027674583752780),(1445,1783495277937418316),(1449,68725651284027),(1450,1121517267924459668),(1451,7305658333200229924999),(1452,3837386691975785865248),(1453,139101174407332),(1454,139101174407316),(1455,9445701345220748083264),(1456,563003286044188704),(1457,122610177990860),(1458,9445881511203122577584),(1459,486445941273698372),(1461,140203236565190),(1463,544992186538844167),(1465,140202162454706),(1468,12953534641),(1469,8523395679932774531204),(1470,69827377872990),(1471,140202162454709),(1472,8117490733720645304465),(1473,1153061709319676109),(1474,936844940499099788),(1475,6493974569610130817159),(1476,14631403599),(1477,562985690770808864),(1478,4021863141561068068946),(1480,4021840609817492029444),(1481,269901155104287026273338302525),(1482,4021863141561068118101),(1484,468430992672694351),(1486,1148522370530853014),(1487,35738154803217),(1488,1148538315999994054),(1489,574473396463276071850569334837),(1490,42374132388109497791028127430919815206),(1491,563017030878896181),(1492,139104999973045),(1494,122604070322238),(1497,1153060609606852828),(1500,140754468700334),(1502,855785096015429767),(1503,999893686014886030),(1505,3689691126247949647876),(1506,129757876101284),(1508,1044961022799421613),(1509,127005942448278),(1510,564557484216872358152156381316),(1511,140754200355000),(1512,9187550532977523703905),(1513,436900846203306001),(1514,1121526065091354820),(1515,6457112614906776092808),(1516,10134634628),(1517,1237124),(1518,1121523316177813639),(1519,138001461330070),(1520,35736879530001),(1522,1153058409308528824),(1523,1013430876867567764),(1524,9445872506202488479932),(1526,16980353120),(1528,68723436593188),(1529,9224493560170953719986),(1531,990910679573217413),(1532,75264709109552351578308743),(1533,53330676203540),(1534,9187491980684071469264),(1535,1153061707239112879),(1536,8302034753247350628512),(1538,9408852909568585629841),(1539,8301967182757513920662),(1540,1153061707440578750),(1541,70126147164355531113824388),(1543,27203708975707367282163756),(1544,3837215523849904463880),(1545,140754602811582),(1547,1121518367436087446),(1548,972894631594926228),(1549,9445804950007712161961),(1550,35738288988177),(1551,140754200355032),(1553,9076798002144061571207),(1554,999917878962151559),(1555,1121518367436087431),(1556,9076838537839242788999),(1557,136904768757975),(1558,9445746396616225038496),(1561,139104127328388),(1562,74357129229057803783684231),(1563,114905475432540),(1564,22542136016913),(1565,990910679572709523),(1566,9445804952206936891567),(1567,1139534415481462938),(1568,270245118056177705),(1569,9408852908469007302810),(1570,74357129233564152391417988),(1571,9076798003793396162695),(1572,562985691106394148),(1573,563003285440045109),(1574,923334691372802184),(1575,98967322140813),(1577,609136020754362200886062203014),(1578,563009333223759925),(1579,1564844),(1581,968378385436033174),(1582,140204712960220),(1583,906210194384796718875747663942),(1586,1121531562246709432),(1589,8781713156154913759408),(1590,1139534415213011077),(1591,1639370194458026028),(1592,1044961022799356068),(1593,140199679279254),(1594,999919526551486614),(1595,125906229469332),(1596,563003284097843253),(1597,1013422626436186257),(1600,9408911461862038323398),(1601,1837528577726980174),(1602,9445854497302006997205),(1604,1035953266741813289),(1605,88859885128367218314510342),(1606,110016861721360227189096492),(1607,136903493329060),(1610,9445872513898734149806),(1611,563017029805056045),(1612,563000534513369133),(1614,572010484829167638),(1616,121504558719036),(1617,64383048409776860913705020),(1618,3800484171886811750438),(1619,101166815166614),(1620,101166815191190),(1622,140203236565158),(1623,1153061709319610556),(1624,9335097462319832539309),(1625,1148554810687815864),(1627,9261373532570816012438),(1628,572025879535558743),(1629,563003285574426644),(1630,1153061709118423233),(1631,139104932913368),(1632,131406002446470),(1634,423386198426525717),(1635,563003285440184340),(1636,9445602264933327044669),(1637,140754200363192),(1641,1153045214564819104),(1642,125355600846953),(1643,4612172457768235868181),(1645,137451705696443),(1646,53330676514864),(1647,4612122914324513988628),(1649,16980222145),(1650,99517144924293),(1651,544994935452770340),(1652,140750441848992),(1653,1837521980522930254),(1654,126455112474729),(1656,454892702778163205),(1657,468430988847120391),(1658,9408979023553500029150),(1659,16980582569),(1660,9445872504002324045969),(1661,8486511172590022500448),(1662,2990417),(1663,572010484829167637),(1664,121510263562405),(1667,5839044627),(1668,633900261816965561004399952032),(1675,563017029469773901),(1677,1139534415213011140),(1680,69826371084375),(1682,38386900045993434027507756),(1683,123709689569425),(1685,1022438075987951764),(1691,122060287959187),(1692,454892702778335252),(1693,1153060608667254963),(1694,3542193746401240399948),(1695,247606143699950350403966746630),(1698,1783478785128718412),(1701,3763541157889266212870),(1702,1112492474403037317),(1707,116561924366485),(1708,71335183677961894102401192),(1710,53330676531248),(1711,9187491977934352736390),(1713,129757876101316),(1714,1842007985816510510),(1715,31131795439656287464644612),(1718,68726725238869),(1719,140754603163873),(1720,88515048620080),(1721,1112492474403037348),(1722,126457663250599),(1724,69827377856572),(1725,2576175538225075449395465706487852),(1726,454896551270432809),(1727,50583374045252),(1728,46733808074805),(1729,116004651442196),(1730,126457663250575),(1733,67623992074276),(1734,572024229798330447),(1735,572024229798355023),(1739,104465954029703),(1740,69827377356839),(1743,1842033274382549031),(1744,68726724984883),(1746,224855966539780),(1747,68726724976693),(1749,117661570228375),(1750,108307734503444),(1751,1819489987679658030),(1752,1819524072808636460),(1754,139104060448961),(1755,9445804952208077619345),(1756,554003234286264358),(1757,15052980065543490486348),(1758,468430992672546863),(1759,116561924366473),(1760,47831507435527),(1763,119860593041549),(1767,9408979023552627589310),(1769,15089900570890291265540),(1770,1148544910921973926),(1775,441403896880578610),(1778,572025878461669447),(1779,572025877991931983),(1780,123710025187532),(1785,123710024589453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753067 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d6c18f86db10cd 0xb14556831f858a 0x2d1444943b78db6 0xafc15c863506ea) (w 0x3ec0eb81ad1422 0x18c0c3882b0b46 0x209c3f886511176 0x1b6c41187cb0fbe)) (q (w 0x7440be83b7045e 0x1b6c244865c80c7 0x168c05886d483a3 0x1fcc3f08833106e) (w 0xb3436d84dd03a2 0x74628583e28163 0x5ec09c83e5078a 0x1b5406383251b6a))) (q (q (w 0x139441385a30db6 0x208c3ef87f11056 0xedc03182cd0162 0x36d2031c4d1045e) (w 0x5ec0e883c50ba6 0x8bc41184d109ca 0x34dc62240b180c6 0x122463683db0a16)) (q (w 0x134440a86510866 0x8bc03180b10db6 0x2d743f9406384ee 0x2c600f80c701a6) (w 0x283c3e6815f1871 0x1b6c162831f02fa 0x7c05882770fc2 0x8446ac417d80c6)))) (q (q (q (w 0x171c419422f8ade 0x1fcc13b87e10e0e 0x36d405885bb02fa 0x2752058c063003e) (w 0x7c0588837059a 0x74459a406380c6 0x1394192817b09a2 0x1f72031c6db00c6)) (q (w 0x192467a40b19446 0x74626b855882fb 0x9de2fa83a91901 0xef218fc2431715) (w 0x2d4c39843758822 0x14346e741498292 0xc1c62043b78c92 0x198c5d6848087b7))) (q (q (w 0xef21f2c6290c66 0x5c55344d1897a 0x4342268449006e 0xec2c344dd820e) (w 0xe65b7810b0072 0x2f9a120c2411605 0x64402455981c6 0x174e2d385708b0f)) (q (w 0xfea32ec28116f1 0x58417a43fb8dbe 0x19862788b7c85eb 0x15ea339c53f0bb6) (w 0x26e42ba457b82ea 0xa5c149817f0c3e 0xf5c2fe469d8606 0x441245fd877e))))) (q (q (q (q (w 0x1b7460f469f803e 0x1aa62d88c0a8d43 0x60c59081ff03a9 0x1aae2e38bc48307) (w 0x5f235fc3d31a79 0x1b0452a417d8a1a 0xfc438546d38cde 0x1c5621584488db7)) (q (w 0x9b41bd40cd819a 0x1cf617c89f68e2f 0x1ae431985ef08f9 0xed223ec6490d6e) (w 0xcc463c476d87fa 0x1e46286892a8f0f 0x14f23cbc3d90a79 0x3ec63944cf899e))) (q (q (w 0x156626f85588f3f 0x1bbc21684fd0f65 0x33c06980c90992 0x3ec2a4478f8f1e) (w 0x32c06886ee8f67 0x14162828c228fa3 0x185c30a85690bb1 0x176630e84708ad3)) (q (w 0x1d7a373c0c90dcd 0x244c6be46c98d92 0x1f6e1d484648faf 0x28323efc6dd1909) (w 0x1f8632282cd0dbe 0x17523f1c5b112a5 0x2dec24184a70802 0x121a200c64d0866)))) (q (q (q (w 0x136c61647e58ca2 0x1fc627584588fd7 0x1fce10281ff06e5 0x2f605a80bd025d) (w 0xfc44cd8c830d11 0x21e406784711ba6 0xa5c30f862504ea 0x36ec29747f58522)) (q (w 0x14bc1f684128fef 0xbac09c47f98a66 0x10545fe42eb8262 0x174e2a585d28ff7) (w 0x2d5a3fec4d708b5 0x20c48685250452 0x219e3658b648fff 0x1c0e26187030a65))) (q (q (w 0xffc43cc3d90789 0x222620c83c4910f 0x21aa448c41f1709 0x194423448a3882a) (w 0x18fc52e8bd088d3 0x30e06182f2914b 0xdf2455c5210e09 0x5b44b7465d8cba)) (q (w 0x22de36f88af92da 0x18f2455c6491155 0x2d405c8481095e 0x100405f863c9177) (w 0x22ec22d845d0956 0x2fe2a5864d0866 0x358a200c64d0fb5 0x12ae2ea845d8b92)))))) (q (q (q (q (q (w 0x1f6e5d08c470769 0x55a3f2c0fb0fc9 0x278a45dc0fb02da 0x192c57948c38bd2) (w 0x231e3668a5e918b 0x1a4e34a85ff0d25 0xf2400ec01d1261 0x2cba464c4470892)) (q (w 0x235e2f7851d0c92 0x1a9a200c5a50801 0x5ac3d941018202 0x1284055877a8f67) (w 0xa0c07a82be8157 0x1b846db44a18ca2 0x38443d477b84da 0x309c54a8c1690f7))) (q (q (w 0x23b61c88ad691d3 0xb6c3858305066d 0x19943538b7d044e 0x1d8216dc7750eb6) (w 0x2e142b9475b89ae 0xdc22b9c0751646 0x2c323b0cdb115f2 0x17241f348fd872e)) (q (w 0x1b045c148ff8baa 0x325411b8922921b 0x2d52489c66f0d6e 0x10cc2458bf711d2) (w 0x244e360891291d3 0xe6245cc8b91291 0x1b9a1f0c02d07c2 0xfac2b546e7819e)))) (q (q (q (w 0xb9c105838487d7 0x16bc01289a48417 0x960cd81bf058e 0x5ac130834305c9) (w 0x238423d82c284c3 0x193c2d681bf10e6 0xb0c048815285cb 0x422048c281022a)) (q (w 0x188439f40b18162 0x243a1a1c47308da 0xabc37a4385887a 0xb0a21ec27b053e) (w 0x193c0e18a31046e 0x152c66087be88f7 0xa7a2b5c43b001a 0x16be13d82e70556))) (q (q (w 0x29d414c867f0ae1 0x18cc005854b05ee 0x306060843b086e 0x3042d7856b0b25) (w 0x3062a5864f0176 0xb0c20180f50765 0xbc400687bf0b26 0x152c13d80c10c7a)) (q (w 0xa6c34d42998c9e 0x10f406e80b514ea 0xbcc17682f10532 0x152c32780c10c7a) (w 0x2f240fb40c184f6 0xa66060854b0386 0xafc0fb829b18e1 0x30413d80b508f6))))) (q (q (q (q (w 0xbde327854b0532 0x68c2b782150545 0xa6417b88c1087b 0x9ec2a5864f0182) (w 0x69c34d8a6a8183 0x7dc21f8a788533 0x1a6c2e583c30546 0x240d3856f0766)) (q (w 0x1a4c336856c85ef 0x11ec49485c715ba 0x7143df859300a6 0x152c658827b0c9e) (w 0x3a2b5c0c1001e 0xd2416287990532 0x16be060827b0a96 0x1c2a336ccb9102d))) (q (q (w 0x13d427d83050e06 0x2d8419983350d16 0x20c40b28a910986 0x19943368823100a) (w 0x1efa336c8210b5e 0x70c51885f90766 0x69c34d82a31252 0x9ec2a5856b0012)) (q (w 0x13e40d8854c8ad7 0x20e440788430363 0x19b42b58859105a 0xbdc007454d8b5e) (w 0x164c2c88a31038a 0x30413d854b0c9e 0x10f22b5c5e905ef 0x9ec2a581a30d36)))) (q (q (q (w 0x17fc3008538887b 0x12a41e083990ada 0xbc431e843f095a 0xb2416184930a9a) (w 0x7143df8a2d00a6 0x30413d854b0c9e 0x30400782f70bb6 0x16be21e856b03ee)) (q (w 0xf1425684a90a71 0x17ac2ff86010c7a 0xa8c2a6849305da 0x15bc34d82c9072a) (w 0x16bc0d382990ae2 0x152c32781f70ad6 0x10f417b85db04f6 0x11ec6d587be8533))) (q (q (w 0x152c14c81c30bf2 0xf1214cc2f704f6 0x18f421a85d512a6 0xecc02982c305e2) (w 0x2f240fb827b0b1e 0x193c14c854b1276 0x7142be42f78bd6 0x11ee23a800e8767)) (q (w 0x16541d9c1c50766 0xa642a580c105ee 0x69c23d42f78c9e 0xecc2c9447b801e) (w 0x193c14c80c10a96 0x30423d429985ee 0xebc56742f78a96 0xe5451243b38c9e))))))) (q (q (q (q (q (q (w 0x15f42b8447b801e 0x10f40fb898708f6 0x193c2ca85910386 0xecc17b80c104f6) (w 0x2b6a23dc54b0532 0x15c41ca83c5130e 0x193c21e800f034e 0xecc17b80c104f6)) (q (w 0xa6423d83a90a96 0xca415140c18b4a 0x193c0c541a78346 0xc3c0d18ac28317) (w 0x3f451b42999126 0x2a441fb86a685ef 0xc3e2e187a70e8e 0x8841fb849b123d))) (q (q (w 0xf4c1b686a70d4a 0xc0c4848665174e 0x10f614088da872b 0x171c6b18d010d55) (w 0x9e41e9891c88f7 0x126c33289090d12 0x21941fb86650d16 0x108426642799522)) (q (w 0x13360bc8c04895b 0x2df229cc6490f21 0x562113c865044e 0x1b34441454d822a) (w 0x11a628784688ad7 0xc222bec3470bc9 0x1694232417382e6 0x119621c85048613)))) (q (q (q (w 0x1c4214cc3470531 0x192c12943478db2 0x14161a488ba84a7 0x17f22a4c16b0a91) (w 0x167c0c1459187be 0x16560648b428307 0x15922d7c6d90dc5 0x193c2e045658596)) (q (w 0x90612082468b83 0x1baa01cc59d0071 0x11241e78109020a 0x1a72082c8eb084e) (w 0x166c06982479b5a 0x166c12345e58032 0x2e8c62a42478032 0x17e61818387088a))) (q (q (w 0x313c175820f0271 0x111c00e8448841f 0x134c28486fc803b 0x17f649888ea888f) (w 0x1e146b68b9315e1 0xee621383b9097e 0x180636586750f41 0x15d231ec4d308cd)) (q (w 0x19b60ce8c770e86 0x19fe17c85bb1af1 0x2df2336cb410cda 0xc145cf45018a02) (w 0x1a7632587288d37 0x12fc6b68b950771 0x2e344ba46a78032 0xb1c36146ab803a))))) (q (q (q (q (w 0x164a0ddc64f0376 0x191c31889610452 0x1804451895a8d87 0x1b8e365859b0bd2) (w 0x79c15582b10d6d 0xa433a850703c2 0x105420d8399078a 0x172c47d81990c32)) (q (w 0x1b8c67681e904be 0x29a2155c6cb0b36 0x110415585150d96 0xaac1aa42b18032) (w 0x310a371c0190882 0x17c40fb811b09a6 0x18b415885ef078a 0x110415586e31526))) (q (q (w 0x46e36580190a2a 0x46e08d84e30ec5 0xef2155c0c10fdd 0xac63dd810109fa) (w 0x352c37480af0dd5 0xec08446e38ef2 0x189c37180ed0dd6 0x15dc475899f0aa6)) (q (w 0x199468b86a71032 0x7c00c881f1bce 0x6ec3f7403b884e 0x1bac1cf80d30213) (w 0xec0638cd501da 0xcfc08d80191042 0x345c35383bd0076 0x46c4108de70cca)))) (q (q (q (w 0xee213801f103e 0x3b408280d30555 0x1601d854f000a 0x91c400816f1801) (w 0x12e419f84f10556 0x345c35583bd0082 0x20841dc86651bce 0x15dc08d84270032)) (q (w 0x124c002803b0a9e 0x1632984630882 0x207a01dcaff0561 0x2002002c01f000a) (w 0x1b8433687ef0bca 0x166c22084631a12 0x13c425c81e919da 0x1aac40d850102de))) (q (q (w 0xee46f386651a2e 0x109c08d8821163e 0x1400f881f0ca6 0x126c34540058032) (w 0x10541e241058cce 0x20cc00f88268237 0x1fc2e883e68377 0x137c24786c8848f)) (q (w 0xc4403b81348563 0x2fa219fc34d1126 0x36c61d434d8dae 0x126e2d88c2a8773) (w 0xf12280c2cd1465 0xd7466986751826 0x1b2c28a816f1ade 0x28e22f2c8210aa7)))))) (q (q (q (q (q (w 0x24a333c50f0f2e 0x441440938842 0x142c3fd466d803e 0xf8e1f183c48d57) (w 0x2df2364c3f11bc9 0x15c21f7c3ef07da 0x1b8e0cf83971a56 0x18e4140838303ed)) (q (w 0x1bd618c885c8707 0x44c097820b02b1 0x1424267447788ee 0x14f41ec8540899f) (w 0x12de08b84b68dfb 0x4d40aa84a709dd 0x17060df85c089df 0x14060b686df0a01))) (q (q (w 0x1c4636385e91149 0x146e33a851b0d6d 0x1f9239fc6cd16c9 0x24023a1c4390a32) (w 0x13ac390476384f6 0x1e162ce8b668e43 0x1e4608387d90219 0x1eea113c4f9044d)) (q (w 0xe4c23047979b3e 0x1e860b78a3c8f33 0x35b23ddc4c31afd 0x1f663d783bd0b86) (w 0x27ca3fdc7f31af1 0x1afc6bc483980ee 0x163c35e46bf9212 0x192c497458f890e)))) (q (q (q (w 0x1314587852c90b3 0x1be36c806e90bb 0xaf2441c49708fd 0x3322452c57d0706) (w 0x198c33b868b116a 0x184a45ac34b197a 0x10146c248bb8b92 0xdae288836a9183)) (q (w 0xf121e7c3cf1325 0x2caa288c5070a22 0x4845c24045808a 0x23ae044816b02b2) (w 0x3c21a82e90189 0x22404183c503ee 0x2f62174c1530116 0x74451548fb93f2))) (q (q (w 0x49c47d82e89203 0x4840b5807700ea 0x49e03b8c5700f2 0x15c04bc0970815) (w 0x56c1d58231046e 0x3c08b80f9078a 0x1d40b5855d0266 0x1e456b8089024e)) (q (w 0x48c574815485d3 0x1e40b58ad705d2 0x552174c08900ea 0x2821d5c12311f6) (w 0x102a116c417045a 0x21342fd82390132 0x102e03a88fa8133 0x28204bc04b012d))))) (q (q (q (q (w 0x8ac04b805707fa 0x102c0ad8231046e 0x4cc0078117078a 0x1e40b583ab0aba) (w 0x25e044812700ea 0x5ac11588fb0ffd 0x135c137422b80ea 0x2540248a468463)) (q (w 0x25411580a0812b 0x21dc48082e90112 0x8c41e283ff080e 0x25c03c816b024e) (w 0x25e4fc800e812b 0x54a04ac075012a 0x45462b822b91f6 0x1d403b809503ee))) (q (q (w 0x49c11883c50116 0x8aa04ac07902d6 0x3c041811f02d6 0x315c03a809501b6) (w 0x2045e6409580ee 0x31c3c582c5063a 0x7c663884a8103 0x209c43b883d084e)) (q (w 0x1e456b8833012a 0x1d404a88270102 0x255c404408180ee 0x7c42584f10102) (w 0x21dc41e8ad71066 0x20604a882700f2 0x23e4142812d1495 0xf140fb800f0cf2)))) (q (q (q (w 0x1dc04580890106 0x49e040807500f2 0x8b441e8c9d0131 0x11c02980511066) (w 0x3a41e2800f01f2 0x56c08b811303ee 0x5ac09381590a9a 0x209c03a807900ee)) (q (w 0x1dc62b8081012a 0x20f4625884a8103 0xbc409a84b709b2 0x224c0fb880905ce) (w 0x544044808102d6 0x312c1a48808812b 0x132c425883d0133 0x209c06c87ef09b2))) (q (q (w 0xc3c5d3412781b6 0x2024096c94d098e 0xcfc426884b0cc6 0x49c4de88f30626) (w 0xf1424c809503f2 0x22c198811302d6 0x36c41380bb02a2 0xf9a04ac0d90fde)) (q (w 0xb9c0fb8215073a 0x2ee265841d026a 0x2aba04cc0990fdd 0x20f404c884b0632) (w 0x36441380950176 0x44c040816b01b6 0x209a04ac0890116 0x20f427480bb9896)))))))) (q (q (q (q (q (q (q (w 0x2ea0a8c4cb024f 0x21340a883c503a2 0x2024425883d1212 0xc6425c84cb0fde) (w 0x4c417c89b30622 0x22c0448095025e 0x256089808102d6 0x82c2538887013d)) (q (w 0x20ca05dc12f0262 0x21dc56b84ef003e 0x209c0b581550102 0x20f404c884a82a3) (w 0x4ac0a884e309da 0x5ac04081550176 0x107443b4099904e 0x27c02c897d107a))) (q (q (w 0xcfc10588090136 0x36c06c8099026a 0x2540aa80bb018e 0x256089808102d6) (w 0x202204cc4170995 0x26441e896904a2 0x4c404d809f00b2 0x53c05a80bd08ee)) (q (w 0x5ac04a80e9029a 0xf1204ac1130102 0x55c25384cb024e 0x212c4d987ef0116) (w 0x44c0a980890632 0x379c020409982d6 0xb3c0e38577084e 0x12fc32282c3057a)))) (q (q (q (w 0xf1c002894d1092 0x145443b8833109a 0x209c625883d0a1e 0x26409880db0172) (w 0x26cc18c87ef1096 0x55c0a984f10112 0x34040816b01e2 0x21e2006c0950226)) (q (w 0x2d41ff8131094e 0x9540ac8153013e 0x3440483110112 0x254089808102d6) (w 0x1064428832801b 0x26ac3a883ef0a59 0x148442684490852 0x13c44fb83070082))) (q (q (w 0x212c41e83c5078e 0xf1441384cb09da 0x1fbc06380db0116 0x55c0a984b9094e) (w 0x2f409a888b025e 0x5ac0898095001a 0x30dc04f400d8102 0x130c3c584488083)) (q (w 0x9b41754095850e 0xe74123809981ce 0x21dc21084e3013e 0x2040b58095107a) (w 0x1104006800f0106 0xf9a04ac67d050e 0xe7405ac41f0b9a 0x7c4198ad709da))))) (q (q (q (q (w 0x110404080951096 0x20427680b4812b 0x20cc56b8441073a 0x27a05cc095084e) (w 0x20420f82470132 0x2b5c1ce82870106 0x5ac04a84271066 0x2e4220800d001e)) (q (w 0x98462588088133 0x212c04c83d9013e 0x3e4287883d0172 0x254213883315ae) (w 0x3c041808102d6 0x12ac1e2400d801a 0x1fbc0608808812b 0x27e1c389368133))) (q (q (w 0x207a05cc0d319bd 0x34c05dc01f1976 0x39e637844c817b 0x74a093c6030411) (w 0x27243e4412b851e 0xd2c1298978829b 0x54628484b6829f 0x2e420e9c2ff15e9)) (q (w 0x5437b421587a2 0xef46a28bd28457 0x6141e78b90845b 0x1a1c48d844d1a72) (w 0x130c312861d1932 0x10240a94237998e 0x29c340424782ae 0x10444e484850a5e)))) (q (q (q (w 0x1fba053c1631306 0x143434e4251858a 0x98632e897884ab 0x20ba137c0d31235) (w 0x1fba142c83b000a 0x11c15c42e799d2 0xd2c60440478092 0x20d4002882885d3)) (q (w 0xc3e51387ee85e3 0xc42189c5d70121 0x2de402783810472 0x71404886390b32) (w 0x27e400780f70316 0x1dea19fc64f0692 0xd2e3708b170cfe 0x185c30a85c90b71))) (q (q (w 0x2de41bc83128703 0x91400780f70702 0x176c1a5833f13f2 0x13c428a882116fa) (w 0x15ec1a481750a7e 0xefc031881f0dc2 0xf9a189c4db0836 0x38403e813f0cfe)) (q (w 0xe4c26d85151042 0x18c40f86e10a7e 0x140418984db0836 0xb4098431382ea) (w 0x2c400780c708be 0x45c0ab80e901ee 0x142429f842113f2 0xcfe21a86e10af6)))))) (q (q (q (q (q (w 0xcfc1e284150221 0x5d41a486e109be 0x10a43a841118626 0x61c224844d079e) (w 0x26ac345891b040a 0xba441042058cca 0x142c29f84b9040a 0x18c40f83e9082a)) (q (w 0x4444098005102a 0x18e3708ce90fde 0x2c40748907090d 0xf1421c863d0842) (w 0x143c0bd86e119a6 0x1fbc06980630692 0x5ec05b8ce90fba 0x1440a86510dc2))) (q (q (w 0x1fba031c1111026 0x29043f740b192f6 0x1f241928b16816f 0x1202102c6d902c6) (w 0x204c24b80d31b06 0x3ec4bd87ef068e 0x13c427c88150ca2 0x205c1a482050a5e)) (q (w 0x339c2dd88a8840b 0xb1440c87ef030e 0x206c13087dd14aa 0x26dc3b386c50cde) (w 0xd2410288210c96 0x5b42d742058db2 0x8161a482050972 0x1c4a130c2cb114d)))) (q (q (q (w 0xd2425c80c702da 0xba458b814c85d3 0x205c1a482610fba 0x1f744c8857c829b) (w 0x1f240b183110fda 0xcc0ee4261902e 0x117c24a8ae90052 0x15942be87c508b6)) (q (w 0x1e92014c2570596 0x7763ee881919aa 0x42c00389f905b9 0x58c1c381dd072e) (w 0x204c25c8463161a 0x33c06387c90986 0xb763ee8a230192 0xef41c881171711))) (q (q (w 0x21b46d281dd0262 0x1254230810b070e 0x5b451182dd102a 0x31c06780290fba) (w 0xd243e4816304c2 0x204c25e84c50972 0xc4419082f90986 0x205c102881f029a)) (q (w 0x70404385428053 0x10d400785d5010f 0x4c61cb845b0772 0x98620c85f30ad1) (w 0x2160e080850471 0x1d4208cc2830231 0xf6c3328d791b1e 0x17c4138881b1042))))) (q (q (q (q (w 0x7040428c5b0bda 0x9842ea8119001e 0x4c424a845115d2 0x7742a783970722) (w 0x131425c8349070e 0xbe42618813097a 0x53418882570642 0xa40bb82250fba)) (q (w 0x205c2808205103e 0x2c3424a411980c6 0x204c25c811908c2 0x81440f88170986) (w 0x249a08cc50100c6 0x9cc0c28181006a 0xa4c14b800f04ea 0x46406380db01c2))) (q (q (w 0xa40bb82250fba 0x53417c83110436 0x81440f84c31026 0xa603188170a02) (w 0xa4c2e182730f8d 0x1d5419b40db9af2 0x1c2c396874f0233 0x36e33280db05fe)) (q (w 0x4c627d85e316f9 0x5dc16d808314b5 0xb2c452414d8f92 0x1a240a689c90fba) (w 0x194407e81310ea2 0xd8406d8227102a 0x199425e84c50692 0x207c01486cd1042)))) (q (q (q (w 0x18c40b8501040a 0x80c14b414d8a9e 0x7761838d7902ef 0x1ec437481310ef1) (w 0xa4c14b8275031a 0x9a40de8ab8844b 0x1a1438387dd0596 0x53440c822505f2)) (q (w 0x12f42628349006a 0x1b34410881703ba 0x18c102881f0052 0x27243ee414d8a02) (w 0x98613682690f92 0x27243e48793012d 0xbe41bd82cb0fba 0x130c40984b90692))) (q (q (w 0x207c130816d029a 0x18c40b8501040a 0x36c0988750812f 0x14ac35140db83ba) (w 0x298440d8039145e 0x8940c387dd0596 0x9c4311827301b6 0x25c6bc8293052e)) (q (w 0x13141a4836103ba 0x1b344108665097a 0x1404102881f0052 0x8e204bc063102e) (w 0xc4404485db036e 0x14ac1bd87c916fa 0x36e165815f02c6 0x1ddc01c84f90275))))))) (q (q (q (q (q (q (w 0x3242ab828d0c4e 0x298401c881a8263 0x4c414882710c46 0x125457488a08263) (w 0x1b8c138800f0772 0x206410185b30522 0x12e46bc81310ea2 0xb2c06384c31026)) (q (w 0xd43ba87b90ef2 0x36c3bf83bd0de6 0x2084332834904d2 0x131425e80290d9a) (w 0x18c102881f102e 0x25c06480cf0a02 0x36c17c8a6c81b7 0x31c25c83490596))) (q (q (w 0x335410b40db812e 0x27e400788fd1032 0x12140858815007e 0xef4379803500ba) (w 0xf12098c7dd0efe 0x2e143ad824d083e 0x9b43c980750622 0x4541fc813e8277)) (q (w 0x2140a9815b0622 0x4ec00780f70106 0x2df44fc826d0bb6 0x4c40b1852b0f92) (w 0x33c06480db02da 0x20843328097018e 0x12f440980290d9a 0xd2425c84c50986)))) (q (q (q (w 0x205c2808205103e 0x1dc306402980c6 0x86c11381f7000e 0x1a2c17f83070e6a) (w 0x2c2c08a88210cca 0x1bbc0b681390266 0x8e42f88ae0810b 0xbe418881c1011a)) (q (w 0xd43ee8349010a 0x2de41888a50806b 0x56a042c16d04ae 0x125428f808f01f6) (w 0x4540fb8461078a 0x8c403d802d00fa 0x2312016c1390266 0x2424297882109e2))) (q (q (w 0x58c01682f90642 0xd4007813b0f92 0x34c064881313f2 0x81440f88170692) (w 0xf1201ac08502da 0x1dc03c81f7010e 0x272401687c9001e 0x45c08982371026)) (q (w 0x1cf409c8133022a 0xd240b68085006a 0x205c2808205103e 0xb63ee802900c6) (w 0x1e42a48b630929 0xe1c3e4846100ee 0x8dc01088131392 0x45c089800f01ee))))) (q (q (q (q (w 0x1cf409c813300e2 0x33c030818502da 0x81440f802d0022 0xa403188170a02) (w 0x13c402040218fba 0x3dc0a9815b023e 0x3843e4800f0106 0x204c13089c913f2)) (q (w 0xd24063816d046e 0x205c2808205103e 0xb63ee802900c6 0x48c03580f7048d) (w 0x22c12680a11646 0x13a41e280358832 0x272440987c90462 0x5b43ee823704c2))) (q (q (w 0x1d442a881d68083 0x2ac27a803f0c4e 0x29c208852f000e 0x1f2451181631306) (w 0x9b401a40718cca 0x13a41e283e900e2 0xa3c14588130462 0x10406980cf0192)) (q (w 0x1a2c17c830712ea 0x81440f83490cca 0xa403188170a02 0x5b401680210fba) (w 0x204c0698236806b 0x192c382887509d2 0x81440f80351042 0x1f7403188170a02)))) (q (q (q (w 0x22d2010c02d0042 0xb2c366831b13ce 0x1a2c17c89ec805b 0x9a401688210cca) (w 0xd2401480210596 0x205c2808205103e 0x9a44f6402180c6 0x32ea014c31d058a)) (q (w 0xb64bd881519fe 0x1b340a7860506f9 0xa401688210c96 0xd24520831d1026) (w 0x1fbc13d82c5102e 0x1404102881f0042 0x33f42e1402180c6 0x9ba014c3cd0826))) (q (q (w 0x19b441a402d830e 0x10634f8830806b 0xd240b6897300dd 0x13146bd406f864a) (w 0x1ee396811880e3 0xb7a03ec0cb1785 0xcc3a9408588f6 0x23e0b5820e810f)) (q (w 0x21ba042c53b0109 0x36bc171409785f6 0x2ae37780a78d06 0x24ec16783830b81) (w 0x2f72065c54b0b4e 0x312206dc1c5061a 0x5fc06087ef04e2 0x48e3208bf88233)))))) (q (q (q (q (q (w 0x3c07887870579 0x15bc01981190246 0x19042ff86570ada 0x1fbc2d3854b17a2) (w 0x12d443e41198182 0xe641e2845708a2 0xcc21883d701e2 0x17ac320856f0c32)) (q (w 0x2f4406080cb024e 0xf12091c5a70a96 0x261c2484131870a 0x4c40078397078a) (w 0x48c2e585c903ee 0x17ac49d85270c82 0x48e2d3854b17a2 0x7145ee80530419))) (q (q (w 0x59418186410246 0x48e08c80c10fde 0x2084098c665174d 0x25740918bd50b76) (w 0x48e06087ef0a96 0x108c52b804f12a9 0x1864117843107ae 0x286c2e5856d0ade)) (q (w 0xa0c14082a703ee 0x190408c8be50246 0x49c2f5893b0a4e 0x169c2a58bd10196) (w 0x116a027c81f0182 0x19ea08cc4351222 0x2fcc2408123895e 0x2ba421882830876)))) (q (q (q (w 0x208465c88150766 0x15bc6ac803303e6 0x16d444785ff0ada 0x19044ae881f009e) (w 0x152c5e885db0182 0x32469f404f8b4e 0x33dc04241278526 0x2d1a027c04f0da2)) (q (w 0x2160608cf70f86 0x7dc2e482811311 0x2614427413b9ab2 0x4ec2e581a50ada) (w 0x1904447849112ee 0x19942d3893b0182 0x25744088085101e 0x2fca09fc7e10a96))) (q (q (w 0xecc21882830876 0x20120a6c5a70a96 0x19ec0a6814f9972 0xcc1cc81f30782) (w 0x17fc2b6856f1ab2 0x17ac2ed8527027e 0x257440885a717a2 0x203c26180c10a96)) (q (w 0x4fe3f08803010a 0x53a065c0cb0b69 0x169c5e885db0916 0x2574408853b101e) (w 0x2fc218414f8a96 0xe5c65c89e90766 0x290c2ff856d0ade 0x254407814f111e))))) (q (q (q (q (w 0x17ac2ed813f0a76 0x2f44065895d1022 0x1f8402785a70a96 0x2561578482809f) (w 0x2004409830313f9 0x4fe30f8ba6817f 0x2120a7c4031abd 0x171c65f82df10c6)) (q (w 0x2162d3854b0da2 0x213c2f5808f0845 0x152c10486110ade 0x714062800e811f) (w 0x7dc466828105e6 0x4f406d40c59276 0x27e41078137001e 0x1f04117808f0cae))) (q (q (w 0x2f6c06285cb0ade 0x115c2298451072e 0x2142a586410722 0x123c06087e10b4e) (w 0x23c4dc8bd4811f 0x123c40388450cca 0x25743f080c10fde 0x23e042881f0a96)) (q (w 0x1fbc40381311089 0xf142028308818b 0x14dc29a84d30a9a 0x36c0b782ea81b7) (w 0xbc0fb80c518ae 0x1f8c2dd85cb189e 0x19045ea85d30d52 0x24ec4ae87e10182)))) (q (q (q (w 0x21440f854b0b4e 0x15bc043884e805f 0x5bc06082ea810f 0x17246ab83e1010a) (w 0x30436e80870b96 0x2fca062c54b0b4e 0x4ba06dc6790952 0x36c21f894105da)) (q (w 0x2c06180c50a6e 0x7dc6ab83990502 0xf8404385cb0b92 0x304320848d0dba) (w 0x2e2a585a71276 0x209418184a31551 0xbc1c3800b100e 0x1f8406087ef011e))) (q (q (w 0x2dea005c085103e 0xcc0a68ae90246 0x7cc2e5856d0ade 0x4ec2a5895d0b4e) (w 0x24ec06086410802 0x2c042854b0b4e 0x152c4dc8d58805f 0x21e06087ef100e)) (q (w 0x2f741d681190789 0x20941c883b9001e 0xe1c0bf8033031e 0x21c2e5856d0ade) (w 0x211401788310cca 0x201c181854b12ba 0x1f842d38085103e 0x2c35080c10fde))))))))) (q (q (q (q (q (q (q (q (w 0x201c42283031942 0x21440f800b0d42 0x1fbc2a587e112ba 0x2e065804f0182) (w 0xa4a017c3050e6d 0x12e43eb404f827e 0x13ac5aa40858d5e 0x23e28f8486810f)) (q (w 0x365a01ec03d0fdd 0x105430740c18692 0xf9a061cd5f077e 0x198466940c59372) (w 0x18c431b8151078a 0x23843df85db0bd6 0x53c06140cb82de 0x161406540c38dba))) (q (q (w 0x3a44098815084e 0x1b746428a19055e 0x32e07d86410b56 0xb2406dc3231029) (w 0x32c40f89d91856 0x1f72065c6410b56 0x165c410411985b2 0xabc40a83230186)) (q (w 0x2c5e78c1f1856 0x1b7419780cb0012 0x62c00740c38b56 0x3c415682a90186) (w 0x205a061c8171432 0x7e409640cb9432 0x12fc332833118ae 0x19cc4ad4123929a)))) (q (q (q (w 0x21dc63a412d82de 0x4c60b7841b1146 0x3463d80310189 0x7dc08a80910102) (w 0x144c43b88cd0386 0x48c098853f025a 0x253425c866502de 0x1fbc16688010bca)) (q (w 0x32c06d881f1026 0x1b74642832f0186 0x205c00586410b56 0x340c380be801b) (w 0x321406d881f0fba 0x1b7419787ef0c82 0xb3c16685ab102e 0x16ac40b8c2b0196))) (q (q (w 0x19040118094801b 0x11e43ab4031801a 0x24ec2f6863911c2 0x23a040c5e71772) (w 0x240c5e882af0c6e 0x118c32085eb0752 0x23e00685ab179e 0xf6460e8cf90f91)) (q (w 0x19c45ef83c50662 0x23342e78b3b0d22 0xf12048c0fb030e 0x1d0c319842513fe) (w 0x13c404880230fca 0x59406984b90a5e 0x200440988190fba 0xb3416c8c1f0916))))) (q (q (q (q (w 0x16ac19787ef179e 0x204047800d0016 0x8e60f85ab103e 0x1c42040c0db103d) (w 0x8c040408f86ba 0x204a011c5ab065e 0x205424588011896 0x2f3c1668c1f001a)) (q (w 0x16ac19787ef0046 0x342d5808e8123 0x2fc43bf877c811f 0x1a0c0c38cb9021e) (w 0x2563f7866502ca 0x2c2bb88011032 0x2f3c16680230122 0x4642d5800d065e))) (q (q (w 0x2382011c08f1042 0x1b92047c5eb0752 0x8a048c27b1492 0x312c01e40bf9342) (w 0x316006800b0187 0x242417c893f053d 0x26a4164827b05ee 0x2fc01186df018a)) (q (w 0x3a062c00d0986 0x128413d802505ee 0x1fba012c2cf037e 0x2fc00680251896) (w 0x2c02012c815018a 0x61c07d89671222 0x1fbc3ee89030606 0x122c16482cf0062)))) (q (q (q (w 0x205440984331416 0x16ac00586411032 0x207a012c025017e 0x31601180318da2) (w 0x341a28025804a 0x32c04a87dc8197 0x2c2bb82871032 0x31401280bf001a)) (q (w 0x149c04884908017 0x1904164865f001a 0x1fbc01284630b56 0x8c36388210016) (w 0x3605e88448017 0x1162011c4f307e5 0x1e62012c4330916 0x4da048c3c511b2))) (q (q (w 0x13a403f8139027a 0x2fe21a87fc812b 0x2002062c9b30fdd 0x81c34440cb8a02) (w 0x190c51040db860e 0x48e17087ee8233 0x92096c31d0fdd 0x13dc296413189d2)) (q (w 0x18543318938826f 0x156c00e413b8d66 0x762138d170d0e 0x306209ecaa10fdd) (w 0x2de4585413f892a 0x53e29181ec829b 0x63e0508b2300d5 0x27d404d804b0ed9)))))) (q (q (q (q (q (w 0x36c2025c8c100ee 0x1d6c1e241a58ff6 0x236403a8b0d0726 0x15643f741c382d6) (w 0x38e07187ee83db 0x8162f88c3d0d69 0x27da103c5210e51 0x274c3f742098606)) (q (w 0x57408e815a841b 0x1c60388cb8823b 0x1f6a0aec51b0789 0x1fba107c3c30a2e) (w 0x303c149421784fe 0xdbc1b9821f0aaa 0x8be25e852e844b 0x1fba11bc6c71825))) (q (q (w 0xd7428d42579386 0x2e9c0fd8d8a84c3 0x7ee18087f306e6 0x9b649f808313e9) (w 0x1fba138c3270fdd 0x6543f741a18342 0x9fe14e87ee832b 0x1fba141c2a10fdd)) (q (w 0x21843f7428b90be 0xa7614f87ee8523 0x1fba14fc2a30fdd 0x222c3f742a1854a) (w 0x37e06f87ee8547 0x1fba06cc0d90fdd 0x3943f740dd81ba 0xa6e14d87ee81cb)))) (q (q (q (w 0x1fba152c2d10fdd 0xb1c3f7419b8336 0x9ee13d87ee854f 0x1fba13ec27d0fdd) (w 0x6743f742a9862a 0x68e0d187ee833b 0x6a2157c28705ad 0xcac3f741a9850e)) (q (w 0xb1e19487ee858b 0x1fba164c8e50fdd 0x27443f742cd9332 0xb5e49e87ee85a3) (w 0x1fba16cc94b0fdd 0xacc3f742db934a 0xb7652787ee8567 0x1fba16fc9c70fdd))) (q (q (w 0x29bc3f742e19252 0xba653587ee85c7 0x1fba175cad50fdd 0x1ef43f742ed9566) (w 0xbde57387ee85e7 0x1fba184c6e50fdd 0x268c3f7430d96fe 0xc5652287ee8627)) (q (w 0x1fba18dc9330fdd 0x2ac43f7431d991e 0xc8e59487ee8643 0x1fba193c8d30fdd) (w 0x12cc3f742d385a6 0xcae6b987ee8653 0x1fba197cd4d0fdd 0x2ea43f7433794e2))))) (q (q (q (q (w 0x5a60b487ee867f 0x1fba1a2c2870945 0xd5c3f7434794ea 0xd5e45f87ee8697) (w 0x1fba1becb410fdd 0x25143f743819166 0xe1651a87ee8707 0x1fba1c9c8bd0fdd)) (q (w 0x69c3f742998532 0xa2614487ee834f 0x1fba1ccc7630fdd 0x33943f7439d8e42) (w 0xeb649f87ee8757 0x1fba040c2870101 0x23d4678426d84da 0x544e042878716))) (q (q (w 0x2c4144017802e 0x1d1414b438b9056 0xd844f443b981aa 0xad447043bf916e) (w 0x9dc2fa86310c6e 0xd2a15ac3a90a3a 0x2b7a1d4c0c5143a 0xbf401743c18c92)) (q (w 0x141c26984cc805f 0xf860b78cd287a3 0x192433a85170d65 0x31b46198d1a87cf) (w 0x7c40f434d869a 0xfce155803c87d3 0x63a1fcc62f0505 0xf4c2e1418f8842)))) (q (q (q (w 0xc0c3458ba707fb 0x10163bf870a87ff 0x512203c05d03b5 0x17e44da4145886e) (w 0x102626182090606 0xff2205c6d31065 0x7ac5f88da7030e 0xff6010880483d7)) (q (w 0x20141fe83bf106d 0x5d60ba8384877f 0x15d2029c0530cb1 0x2b4a1c2c5cb0346) (w 0xd5435a43fd8c56 0x13e181804e882f 0x10a63c88485089d 0x7360e68d670529))) (q (q (w 0x1c639c80710b19 0x30220d2c1a506dd 0x1d7401d44358d96 0x10de0d1829e8077) (w 0xc8619080750499 0x12f40ff87390809 0x5942b08373098a 0x19941818909174e)) (q (w 0x101627a822e83ff 0x2e0208bc1170a09 0xbec1bb443b89d2 0x1d406f8138887f) (w 0x34c387826e8273 0x46423283b48893 0x36e208cc643091a 0x46210ecaf7043a))))))) (q (q (q (q (q (q (w 0x2a4208cc00b0786 0x187c64c43c38bbe 0x11341e484dc88a3 0x36c41858d648793) (w 0xa1c112803700ca 0x34c160810d0206 0x1a5a081c1651576 0x1132112c6d7058a)) (q (w 0x138446e42878d0a 0x81e32482068617 0x3a055c7e70155 0x32a40628357027a) (w 0x114e15387e904f6 0x114c5ed80df0755 0x70e07081c288a7 0xfbc2ee84ff07e9))) (q (q (w 0x7041ac8c5a87df 0xdf43ee43f581fa 0x116e25c813a88b3 0x20ea232c4c31355) (w 0x54200fc82f003e 0x18408644778872 0x120e67980aa88f3 0x19224cc6d11101)) (q (w 0x1af2001c0ef0006 0xf12032c9e51456 0x2bdc44c44a1894a 0x1dd41de81a5005e) (w 0x19940b38411080a 0x6960f387dc805f 0x1f720f3c12d0541 0x6743ee426984d2)))) (q (q (q (w 0x10163dd83e8833b 0x1f72251c5a10031 0x78c3ee44a78b6e 0x9dc31888c683c7) (w 0x306c1aa44a98a3a 0x145c17283c50d62 0x278c2d682b50bd2 0xad650986310bd2)) (q (w 0xb9650986311185 0xb9427880a908e5 0x21cc1cf82b51062 0x17a42d681bf11c6) (w 0x31cc4f088308153 0xe7c31c84f10a42 0x4fa0dfc5e911c2 0x18dc4fc800f01c2))) (q (q (w 0x20c44208019104a 0x6fc0e2852110ea 0x21042a580a9140e 0x17a431889e30016) (w 0x19bc324894e8153 0xccc1218736827f 0x1a0c6b2836f06e6 0x55c0418a80837f)) (q (w 0x98c10c42b582b6 0xb961fb877c8433 0xfde0b28d6f1061 0x9ec15d81b70189) (w 0x23640a144ab854e 0xf840ae41438a46 0x205a257c43502bb 0x12d60b284b38aa6))))) (q (q (q (q (w 0x1f343e980050f95 0x133632282d6896f 0xd6421880f71779 0xc244fc845f07f2) (w 0x18b413d84df01c6 0x1d401388968863 0xac28184b688bf 0x3c40078161004e)) (q (w 0x135e329815f01ee 0x1684432836703a9 0xae43ee84f1035a 0xd9e0af88e714f6) (w 0x315c1b38ca109ad 0x207c17c80c502fe 0xb241c083f905be 0xa1432782f104f6))) (q (q (w 0xb2632884b50862 0xf1408f841d0b11 0xadc024817302a6 0x20c316862902a2) (w 0x236c693826c823f 0x315c1a982710656 0x58425b811f0572 0xb2406f8bdb075a)) (q (w 0x18b432881510862 0x47e329815f0c52 0x3c07b8a630b11 0xa2c13880770546) (w 0x51c097426d84f6 0x312097c07505ba 0x3c03a812f170a 0xa4407b80f1075a)))) (q (q (q (w 0x16220a3c26d18ae 0x51a136c00f0092 0x194c0af84b70842 0x75a0a3c161023e) (w 0xac04d81d79446 0x6b41198229001e 0xaec3ee8ced138a 0xd640bf80f70956)) (q (w 0xa0c16b829d1492 0x51c071830913f2 0x51e08f815f04f6 0x236c1088a9f03ad) (w 0xb343ee8cd502fe 0x1d243f288f1001e 0xd4c062828b0626 0xa4417181ad18ae))) (q (q (w 0x3ec28782ed0732 0x57c13d811f028e 0x51e0b287ce823f 0x1dc0078265153d) (w 0xbb41488c570516 0x57c13d865101f6 0x5fe08f8161028e 0x6412e8a3719f5)) (q (w 0xa2c4128357001e 0xb8c62b8309018a 0x4220ebc27b0522 0x1bac4588a07073e) (w 0xbcc04d41098032 0xc2419480890452 0x315c15d8109104a 0x37c174828b00ea)))))) (q (q (q (q (q (w 0x9ec0eb80e917b6 0xcc65188248137 0xacc1fc810905f2 0x3a45ed80df05d2) (w 0x1492084c62d04f6 0x31417982b90452 0xa2c19783ab18ae 0x75e13d80df05d2)) (q (w 0xd6400780470a49 0x209418489f904b2 0x4240eb827b0032 0x211404d80411086) (w 0x51c0bf81651062 0x57c25a811f02c2 0x32a4062837c83af 0x4240eb88b119f6))) (q (q (w 0x104421809b0c9e 0x5fc0b288451062 0x57c08f8161028e 0x236c542409b896a) (w 0x31403b800f05a2 0x315c1a980df01b2 0x83426682bf05c6 0x59413d88410c8a)) (q (w 0x5840a3809b02be 0x9c5eb82ba8213 0xa0c03a8c57018a 0x191406f82df053a) (w 0x4240b2884117b6 0x57c13d8161028e 0x8a40c7409b8136 0x42604480f7036e)))) (q (q (q (w 0xba403a82f30139 0x2f6c693845301be 0xaec3e2862902a2 0x9ec1ac80890212) (w 0x2f6c06f812e813b 0x57c04d809d018a 0x4260b087c8813b 0x1e42c4409d813a)) (q (w 0x315c2a4804710ee 0x47e21080831072 0x71c0a88dc71709 0x5cc22986290c5a) (w 0x108414883470572 0xd5c007412f823e 0xd6462b80c50516 0x274084811f025e))) (q (q (w 0x1e1204dc15f0136 0xf1204ec5bd079e 0x89425286710b9a 0x47e272815f067e) (w 0x20c03584cb0271 0x9c441c80a3049a 0x1ecc03b842104ca 0x57c0b087c90a1e)) (q (w 0x4e2035c09b054e 0x28e15a854904e2 0x2e14062813904d9 0x132c051887700f2) (w 0x108413d82c302e6 0x52c26581348147 0x1dc1328839049a 0x10841ac8c57018a))))) (q (q (q (q (w 0x1e45c281f680ef 0x28c43b88390bae 0x3c5ed82b50106 0x20e03b84210272) (w 0x23ac0448df30125 0x28e21080c50127 0x22c5ed854d0ae5 0x138c265887702e6)) (q (w 0x364099412f8842 0x4bc041c0830226 0x1de3e980770146 0x28e07b81730789) (w 0x9c40628c570125 0xab40aa40938842 0x15cc007412f82b2 0x315c08981150146))) (q (q (w 0xf140458839025e 0x1a2c1b2886509e2 0x137c40f82850cca 0x20c25c84d309c6) (w 0x1dc08f84210126 0x57c04d898102c2 0x205c08484b500d6 0x1b5c185406b82ca)) (q (w 0x20e533869480ef 0x15fa049c105045d 0x309204dc7dd0916 0x192c13040a38a3e) (w 0x4260b08146820b 0x24b208fc6cb06d5 0x72c1f4412f81e2 0x2460708090826b)))) (q (q (q (w 0x95209cc649041d 0x192c20b41478d96 0x54635383e88297 0x50a0aac2210439) (w 0x167462f414381c2 0x5ce323858e82b3 0xea20bfc6650ac1 0xe841f7418f82d6)) (q (w 0x5e06880168397 0x1f7201cc5470071 0x97c3ee40d184b6 0x65e0cb87dc83af) (w 0x1f720cac1950fb9 0x99c3ee420f849e 0x8762d987dc8423 0x1f72110c5a90fb9))) (q (q (w 0xb3c3ee42258b5a 0x93e16a87dc849b 0x1f7212ac2cb0fb9 0x9ac3ee4259854a) (w 0x1a603487dc84b7 0x1f72033c0670fb9 0xa9c3ee419b8336 0x6de0db87dc84bb)) (q (w 0x1f720dcc1b90fb9 0x67c3ee41998332 0x6f60de87dc833f 0x1f720efc1df0fb9) (w 0x7843ee41e583ca 0x71e0e481c683c3 0x6a20d5c1c90355 0x72403641a98392)))))))) (q (q (q (q (q (q (q (w 0x7260e482ae80db 0x6a200ec01d07d1 0x84e2b685710426 0x11242af82871b01) (w 0x1a142b1425f81a6 0x98614a82970c46 0xae41bd81b70621 0x99e12a80fb0692)) (q (w 0x5860b0869b108d 0x1ea135c2691615 0x18fc65941dd83ba 0xa1624280aa84db) (w 0x1ba43ca81eb0291 0x1ebc3db80c90dde 0xc0c21484850fce 0x92c262822c850f))) (q (q (w 0x1ba4379873b0292 0x1c7406780c90dce 0x87c0b283030126 0x1b7c665414998f2) (w 0x782116c4a7049e 0x93e12d89af044a 0x7860eb819903c1 0x3a108c21104cd)) (q (w 0xae443e82a3837a 0xa961268645162a 0xa9e3e887150ddd 0xab633883251505) (w 0x14cc29884fb19d5 0xace3608316855f 0xad64d782551499 0x1bf451d81190789)))) (q (q (q (w 0x1aaa15bc48d0dba 0xe442ba42c3891a 0x38c0f342c98b92 0xb2e000881283cf) (w 0x2fc4149801b0321 0x1c6439682ff04e6 0x13a41c8846084e7 0xb560cf8474859f)) (q (w 0xfd2110c2210a96 0xf741ef8bb91a76 0x10cc00487f10736 0x2636889190b62) (w 0x21c49080e1001d 0xafc21e81e4810f 0x6dc0fb41e58572 0xba60ce831a85bb))) (q (q (w 0xdda178c5a3128d 0xfc423742f385fe 0xf4c3a6430b88e2 0xc6e0338b86862f) (w 0x77a136c4a704d9 0xf0a192c2bb0416 0x36f436d4329866a 0x28bc352889516fa)) (q (w 0x10a197c6650a8e 0xf64102433f89f2 0x1734657868f05c2 0x7f455f42058cde) (w 0x7f6020851707ce 0x235c0fe82b30789 0xc620fec8430082 0xf0444142b38be2))))) (q (q (q (q (w 0x6540d24347876a 0x1260dc804903ee 0x6e62ea84e91619 0x18620d4c0330351) (w 0xd4e10e85cb03ae 0x19242868a7718a5 0x22543cb815886af 0x256c361415994fe)) (q (w 0xd5a1b2c5e910ce 0x12241ea86b90806 0x334a1abc50d0866 0x19d41e2417b82f6) (w 0x192428684350d6e 0x12602481de86cf 0x9a439f8a090235 0x46e2f48601044a))) (q (q (w 0xdae20d85d10c29 0x199c2678a3b0789 0x133c6f443778912 0x6642b7437d8fd6) (w 0x7940cb82a28723 0x7960ca82cc832f 0xd1a151c19b0505 0x11fc31d840300a6)) (q (w 0x14841ae848113c6 0x3f41cc42cd8c96 0x79207ec25d037a 0x20520f2c25d058e) (w 0x161c40142c78032 0xb1e1638822868f 0xe6e0c8871b0f55 0x3ec2908cb70599)))) (q (q (q (w 0x125c16386530c92 0xc32163c0190ca6 0x235c05642cd84ba 0x4e40f4866f0d82) (w 0x102440f83e9102a 0x312056c1e90b36 0x9ec22c8325036e 0x7a40ce859b04ba)) (q (w 0x125c16380ad0c96 0x12746ef40ad8ca6 0x200405688128273 0x210c36081fc815b) (w 0x2b6056881683fb 0x207a0f7c1ef0671 0x2b4186c699139e 0x173c3998696864b))) (q (q (w 0x30fa19cc6cb11ae 0x17c41e281f705de 0x5f446b80770672 0xe6c1ff4077876e) (w 0x13c12f821485df 0x7e40698d810772 0xc9418180ad028e 0xb340568005102a)) (q (w 0x97e04583c4828f 0x11da09dc5ef0275 0x116c08f42cd8cea 0xb341e284150bde) (w 0x1434365816f07c2 0x81c0eb82cd8c92 0x1d7c1a08540840f 0x1454365816f07c2)))))) (q (q (q (q (q (w 0x194c0a383258926 0xacc03b4147815a 0x81c416407782fa 0x51c05686cb00ee) (w 0x20040568653064a 0x1b3412a896c80ef 0x13a03bc07704d2 0x2fc2056c2f30e9a)) (q (w 0x33c562866905de 0x1cec1258411015a 0x33741b7821f04e6 0x51e181816503f6) (w 0xc0c1f4840b103d 0xe94645417d85f2 0x8e2103c5470072 0x11ec62e4239811a))) (q (q (w 0x26bc439879e8497 0x1dc139c2250bd2 0x312c1f488148567 0x2012192c2b3102e) (w 0xacc1928807017a 0xd9413b886a864b 0x1b2c2868a5f0c62 0x75c1b542778c02)) (q (w 0x18c4359814b0a22 0x17a432389af0b26 0xc940a5c6cb044a 0x12a41e2432580ee) (w 0xce62f486cd07ce 0x231a1a0c0d308c9 0x1a1c296866309e2 0x10342dd881f0986)))) (q (q (q (w 0x205c39f861113b6 0x9a436685e9044a 0x46a1b2c32500ee 0x1dc19283650d9e) (w 0x8141f383c48237 0x9fa102c8d70d82 0x26bc6ea427f84fa 0x46c192c27b04ba)) (q (w 0x282419c411b80ee 0x9a436685e9044a 0xff4076860a8673 0xdbc0fd83310292) (w 0x59441689630606 0x164c11f8827073e 0x26bc4018cad0b2e 0x17a4412864704a6))) (q (q (w 0xacc4118077044a 0xc9403b814b0236 0x275c4a4407780ee 0x71a08dc1f106b6) (w 0x19a42c541498466 0x18ec0b9423f85fe 0x2dcc07d8635113a 0x37c53e829e82e7)) (q (w 0xace138843681bf 0x27020a4c04d0291 0x3560c280d51592 0x207a192c38f0895) (w 0x88c178817d039e 0x59466e8555158a 0x1a640fe809701a6 0x207a04bc0770662))))) (q (q (q (q (w 0xf466e82f90da6 0x210a0bec07707d2 0x25c0be88310246 0x2b3440f409787d2) (w 0x25c1df8b1316be 0x312c04bc69907d2 0x1c7c5474123902e 0xfb456287d90446)) (q (w 0x2d842a783050e06 0x33740b28b3915d6 0x5f62618b530186 0xd2c026811d0565) (w 0x3ec3cf821b038e 0xc1417e8ac50a42 0x1ac1b983f30186 0xcc434c846304f6))) (q (q (w 0x13604b812300ee 0x1dc34c801902f9 0x10141c38384823b 0x20d4562821b0696) (w 0x16842cd86991912 0x1c0c03e417d80ee 0x2ce424284050176 0x4742d1817d07e6)) (q (w 0x1ac1b9830505fa 0x48c03b8097009a 0x36f40f7404d902e 0x1a2c4cd861b0302) (w 0x18841478cc680fb 0x7bc46a8dbd03aa 0x35411f807d060e 0x200203ec4c3019a)))) (q (q (q (w 0x279c17340bb84a6 0x202a066c6cd061e 0x166c2d080210176 0x76c11181b481ab) (w 0x39a08ec187128e 0x2e41a080d3060e 0x1e34261807d023a 0xcec3ac87270eaa)) (q (w 0x25c03b8699009a 0x2ec455880a80fb 0x1f405cc59b0b42 0x64a03ec04d00ee) (w 0x7645d2820100c2 0x202c2a781ad03aa 0x1c241f9803d02d2 0x1dc34c80cd01f6))) (q (q (w 0x1f406a864908c6 0x1a6419d87550e32 0x130c026833100ee 0x2644054061812e) (w 0x16842d180bd0042 0x1dc03083bf0032 0x26d2026c817009a 0x1132030c4c3191a)) (q (w 0x1f62618465042a 0x1a2c34484c70e99 0x2661f083c4812f 0x1b2c324850d02b9) (w 0x145425740bb886a 0x192c02686cb0662 0x1dc13b8a52809b 0x7f2066c8150b36))))))) (q (q (q (w 0xc0c03540d59aba 0xdc41b680d501cf 0x22ac40080d5809a 0xdc4073836c823b) (w 0xefc6ae883081cf 0x47600c804d023a 0x1b2c1b38d7119a5 0x474026835d0a1a)) (q (w 0x19bc1fb83708247 0x640268123103e 0x134073811d0d96 0x6405d83be809b) (w 0x1361ae811d009a 0x1dc3d4824b103d 0x2e605c80768177 0x1dc2d080211015))) (q (w 0x1bfc331801c81cf 0xe7c23684f109ee 0x2024261840516d6 0xfa42cd8253100e) (w 0x168c0a8835d084e 0x39c05c83bf00ee 0x2e602680d5003b 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139102516093015),(1,688374454119786135678038908934),(2,123703179010133),(3,387322213545590788),(4,9335174016365934321799),(5,2040039),(6,9371954865036054929461),(9,468400752277233669),(11,46732801024005),(12,66527433515093),(14,77077286096607280269795392),(15,1144053407936053374),(16,1581177),(17,53332421566486),(18,1121517267924459716),(20,4021840612566875078672),(22,454914145603985449),(23,4686035998007196393489),(24,17249017980),(26,1139537163924217958),(28,544992186538917895),(29,2576118585728790972419823855157294),(30,1026874047126208553),(32,1139533865389334624),(33,56631157776391),(34,257516917532217056534332588038),(35,104465953792135),(36,574460400068223070638363279400),(37,8486398587000874860689),(38,9408794307240307367984),(39,563009331411722260),(41,1107994922492248199),(45,17593662578695),(48,110016861721362977041907756),(49,15101075577),(50,9408965512754617745598),(51,79723788034088),(52,79723788017704),(53,4362502177),(54,9664798761),(55,2072769),(56,314474552710815723167227936800),(57,68725651152941),(59,140201960611880),(61,288265014660677676),(62,37782621648667799671963652),(64,127007955320885),(65,76473265985273360310304932),(66,534854476883333206077973372969),(67,9335174016365934321798),(71,1044962121573064870),(72,981903480318443653),(73,563003285842657312),(74,7859236318339858276500),(75,309521885748574968614087933996),(76,1153045214564925646),(77,136903627808808),(78,4612235524109293625421),(79,887265758219247657),(81,118761685901447),(82,722988418703555085364703068164),(83,14905541204447678767136),(84,9408884439714249834592),(85,38385793088207380925267974),(86,309515235771033296773925142548),(88,14429986868),(89,69825297129531),(90,9335043405928150999180),(91,14295769140),(92,9408848400464755728432),(93,9408879925662348943465),(94,53332153114677),(95,120411020501140),(96,106115221471367),(97,68913383840948738905874473),(98,12685000756),(101,2039872),(102,9408852904064383262806),(104,106114751766568),(107,3099287204209620992004),(108,10000425012),(109,563017027187785773),(110,117107988783156),(111,8117414167029421744180),(113,14295408692),(114,117107988668468),(126,118206560108584),(128,13503588686185123004494),(129,4561052333271556646016106291161959330040160296),(130,17181958363),(132,123154966519841),(135,563017030409134125),(136,15101239489),(139,122060489285825),(140,136904298946775),(141,9408965499556854096022),(143,1148541614803247264),(147,30225359338372845508296710),(149,18438074320190232779202568),(150,12953559092),(151,14094074003),(152,1121514519011107012),(154,572010484829167648),(155,436899747228942415),(156,53882311630898),(157,5192928282311992370001649926643804),(158,846777896961876020),(159,1153061709319880919),(161,9408843897416897888389),(162,8412688192238989238404),(163,38085775454292539804655656),(164,126455045546025),(165,140203236532264),(166,140200686092474),(167,9408771827179080302737),(170,572014334193311791),(172,2555883222985489329609869976092716),(176,14905541237433833062417),(184,6308945939),(185,9408879931166014554296),(186,123708011642932),(187,490925348289355796),(189,1153045214564819137),(191,572025876515356719),(193,463926289976598566),(197,127006345150599),(199,9408830365177337749556),(202,95118829191208),(203,4990047222293510359637434238566440),(204,125905692565544),(205,90718635196456),(206,125905154768936),(207,125905155432488),(208,95118829854772),(209,125905692565556),(210,8560118009300698333224),(211,9335083923479846879284),(212,887303695665373225),(213,1026915284114505769),(216,572010484829167681),(217,141304223694912),(219,11745419304),(220,69219046921744689315553428),(221,1139536064413335652),(222,11208286248),(223,15090008645184774283296),(225,968391031698628741),(227,1035923583015108649),(228,1116998273119723561),(229,572025879065714767),(230,255031667983396377978766172164),(232,17114554581),(233,68725651234869),(235,11879686184),(238,314474551271816547086828421140),(239,8560118009300832780328),(240,8560320669634796781608),(241,8560118003803140194344),(242,139099831173160),(243,959372835851370548),(244,126459139006569),(245,13429792686745225437225),(246,123709488275508),(253,562985691106353184),(255,572025878662881333),(258,9408979023553499947060),(259,54172004156271720790790975113199419424),(260,563000535318700052),(261,12819341489),(262,136901949571124),(263,106114751782952),(264,968380033495343144),(265,70126147164355527891656745),(267,12013690932),(268,8707732500884695056524),(270,15638241320),(272,1040457422299242536),(274,15638257704),(275,572025878663061551),(277,1475906168979655303174),(278,16711688232),(279,563003286044237856),(280,986405429000274068),(282,1153051262549614759),(283,140204444344510),(284,8781505959783715618951),(288,27203819665191654117556273),(290,15101075640),(291,932349587209011350),(294,16711622696),(295,1040421683607961640),(296,12953526324),(298,12953526312),(299,136901815214132),(300,106115287646248),(301,11879456808),(302,12415565864),(303,119860458823823),(304,37782769240639186508480532),(307,968380034569207848),(308,12953460776),(309,140200686092328),(310,140204444155944),(311,50583239565348),(312,12684992564),(313,140203236450344),(315,1148545463832289495),(316,4686036000755103023164),(317,1466420),(318,12550823988),(319,846779546632224820),(321,828760198978109492),(322,38386604798996417347846162),(323,2535516621670294603472449621532704),(324,8449568153646620778548),(325,101166680678452),(328,1107989974287040564),(332,125907034955828),(333,101715899752500),(334,846777896961998900),(335,846774597487591476),(336,846777896022474804),(337,6789203541231573303336),(338,75567051163834215077806120),(339,1824008432324231172),(340,12685107252),(341,15504023604),(342,140754468692161),(343,15053115174631689027616),(344,140204444491989),(345,1031422182813761588),(346,1148544911525953576),(347,1121520017173307552),(348,104465954029718),(352,46732801212438),(353,1121520017039089871),(354,16980090932),(355,77077507511629389165822037),(356,1044961021927202980),(357,139096341798996),(358,1148541614467448957),(359,1031443076219510932),(360,136901815468084),(361,117107988676660),(362,8560320698775009009704),(363,1107986673470439476),(364,139100570034228),(365,136900204724276),(366,102266125475880),(367,828760199582089268),(368,139100905914420),(369,1107986675148177460),(370,4095636603756207259692),(372,1031425479670136872),(373,1139529467276443700),(374,14429610036),(375,2535603288051588241590765597532164),(376,4464566958540355608614),(377,68723436593172),(378,35738154770449),(379,869298093987987508),(388,959367887646474292),(389,47834259382294),(390,17114603644),(391,140202632290356),(392,12953559214),(393,125906430828596),(394,1031425481684066356),(395,4021840619162602684460),(396,16980091054),(397,6493974569610130808872),(398,136903493189684),(399,562985690569449504),(400,9408771810685399113780),(401,139103590686772),(402,97926681120450758465191940),(403,140754468692020),(404,572025879065534511),(405,1112492474402897972),(407,2576175536109455283082613892792364),(411,9335183005970116821044),(412,1148544913002471464),(414,4501460462632102674469),(415,572013784035155975),(417,88859885128365020432351272),(418,1008859098793811989),(419,7896161332229927927872),(421,140199410892852),(422,1139534415213011132),(423,69825297276990),(425,1153047412648288296),(426,17114325164),(427,633902378211949169247122006206),(431,1148555360443424943),(442,123315045723609250320875537),(443,1153045214095122592),(446,9445746398265492545696),(448,1112492474402766900),(449,139100570148916),(452,16980345025),(453,116556286443604),(456,8707908163813707718696),(457,140754200231988),(458,4686036000755103023157),(460,968375086095712308),(462,1139528917520515124),(470,10000318516),(473,1044962122311327879),(476,46733271146501),(478,224306412503116),(479,14362001472),(484,3394583760066339667988),(485,53332622811168),(488,140202833830033),(493,562979093835259945),(496,140752589668557),(497,76472860125378542785101984),(498,9261238420729274294334),(500,8322211925),(501,468430991934496847),(505,1040384846008320041),(506,118209446797447),(509,16711876801),(510,1148548762098712766),(512,127008962699471),(515,468400752277356551),(520,563003284902903825),(541,7859236316688711581841),(543,35738087759892),(545,436884902009708561),(547,140752589643984),(551,224853684822022),(552,563017579560869933),(556,125906698272808),(558,127008962617540),(559,7674633755318411206789),(563,1013431976714698945),(564,15101255893),(572,22542136016901),(574,633902377621617324592161013894),(577,2576123542324171673458086076743698),(578,47831507533831),(588,139104932765748),(589,136904567431383),(591,851230912812589076),(592,9335065932174101938336),(593,544992185599828009),(595,16712015912),(598,1153045214564941969),(600,69825095983126),(601,2089056),(603,9150598488138068394000),(616,15053106167432971141196),(627,1139531663681945745),(640,2040001),(668,1148541614467752086),(676,122057334636689),(681,2089185),(682,292763115857379348),(686,990909028627644563),(691,572010484829118496),(693,17114456257),(700,138000454697110),(710,572010485164728352),(712,76775349870719781284741294),(714,3557064723),(738,37480279499791652702765088),(746,1031444175731146949),(748,67625804152854),(754,1843326),(763,1148545463832322223),(766,247615211898133701816098127876),(771,17593729712135),(810,5152286701149666038394332898271368),(833,571992889958408224),(841,1139548160719028412),(846,140754602934444),(854,9482775003198496850098),(861,1139540462594072628),(863,38388006891177951573426236),(868,69827377619015),(873,140204712960188),(874,633901772789241148365995319316),(884,218254266122244),(886,213858904293420),(887,222652312633348),(888,3318039),(889,224851335888900),(890,1139548160517644462),(891,1475820599486753849348),(892,3318025),(893,3350793),(895,1148555359436914878),(896,468429889805295621),(897,563003285440143392),(901,3320765255823988736044),(902,118210252128422),(907,7121298999747529670801),(909,3252517),(911,3350821),(914,3252519),(917,3350823),(918,216057927548972),(919,1787960941393371154),(920,217707194990636),(922,222105241501740),(923,224854020571180),(924,572025876515348512),(928,257522056647699677509469937670),(931,213861052039244),(933,3837386691973973352455),(934,4021840609816753848364),(936,4021840617514677665836),(939,127005539819670),(941,986405427121127564),(944,122106193677446371126640672),(946,3252549),(948,3318085),(951,3252551),(952,3318087),(954,222657145061452),(958,4095636594410358423596),(959,572024229395554336),(961,31133160660864922755940356),(964,3318097),(967,1002769818758124531896023425045),(968,1842020079102066708),(969,8117526762517664243845),(970,1819489987478298665),(974,3984965149811403989012),(975,140202162405542),(976,1153045214162190541),(977,722987208486467894123423760388),(980,125352446599209),(984,18135842856281024290144260),(985,122060220498065),(987,18135842856281025699545094),(1000,222656809050118),(1002,30225285519868054475153412),(1007,1121531562716569813),(1009,1121522216464916676),(1010,122060220809414),(1011,29139809861637),(1018,37782732284082502364332054),(1019,123314012683421475182051360),(1020,12396648917279309037584),(1052,936843840987472014),(1068,631416522428970897253002395718),(1069,463924093772251215),(1070,563017030140936269),(1074,69827377741886),(1076,68726255427661),(1079,46733271195701),(1080,563003286044123168),(1082,17114587340),(1085,14295408774),(1087,1130524467246309524),(1092,119860794851473),(1094,1067469668241670228),(1096,923334141616988300),(1097,12953575596),(1101,3837377666631099293701),(1102,140200081932438),(1103,140200082030742),(1109,17114521793),(1110,1842020078497988625),(1111,17181450424),(1116,1148555358832640172),(1117,8781695140107338227888),(1120,15436669071),(1124,30226540096645993136267342),(1125,990910679707459732),(1126,1044962118687047830),(1127,32946549349750620708782124),(1128,2109620692289712716710386317246500),(1131,140204712845519),(1132,14832804046),(1135,140754468577468),(1140,1121518367771648213),(1142,1031446924644491461),(1143,69825498669118),(1147,139103053717710),(1150,8449599695888791535749),(1151,567043036956522767729437548684),(1154,454896551270359060),(1156,69827377725500),(1157,572025878327337013),(1158,140204712829133),(1161,1148557009710989532),(1164,1139547610493419735),(1167,4095636601008770613294),(1178,16980336855),(1179,463926291520200745),(1190,563000536660975669),(1192,572010485164728385),(1194,792713258540826760),(1200,140204578291884),(1203,1108005919353659542),(1204,12953575613),(1206,140750441873584),(1210,69827377856604),(1214,53330676187144),(1216,16711622708),(1217,53329065590801),(1223,38387896237737305700835372),(1226,9076653869361047896214),(1229,563000534983155748),(1238,68726725247027),(1239,15503515688),(1247,1139538264443338916),(1252,53329065574417),(1253,8707709976289488437393),(1260,1139547611433074872),(1271,9076770979996205498463),(1275,563000534983155732),(1276,1745043),(1281,67625669918740),(1285,1121523864994226360),(1291,1139548160047939758),(1295,136904298913976),(1297,9664012297),(1321,126451958226985),(1348,1139534415213011092),(1352,69827377872958),(1355,314473646016437503046470606892),(1356,1153060608667197628),(1361,3763397025106856566790),(1362,4612172464368527310884),(1363,3136320334185749331972),(1364,382843355748802580),(1373,572010485097603104),(1378,567488191557648428),(1384,4575283464424686755886),(1387,14967038156),(1388,1130504671607119966),(1396,14429642884),(1397,563003285440167968),(1399,314465183056012789434441646124),(1401,1148553159809441964),(1403,69827176046639),(1409,405368501919383568),(1411,468430992873914404),(1414,990910129817288852),(1423,126451958227045),(1424,486445391383175204),(1436,46731995906053),(1438,2324523968508660645906),(1439,17114833085),(1443,1139547610292060348),(1444,1824027674583752780),(1445,1783495277937418316),(1449,68725651284027),(1450,1121517267924459668),(1451,7305658333200229924999),(1452,3837386691975785865248),(1456,563003286044188704),(1457,122610177990860),(1465,140202162454706),(1468,12953534641),(1474,936844940499099788),(1484,468430992672694351),(1486,1148522370530853014),(1487,35738154803217),(1491,563017030878896181),(1497,1153060609606852828),(1500,140754468700334),(1502,855785096015429767),(1503,999893686014886030),(1509,127005942448278),(1516,10134634628),(1517,1237124),(1519,138001461330070),(1520,35736879530001),(1526,16980353120),(1528,68723436593188),(1533,53330676203540),(1535,1153061707239112879),(1539,8301967182757513920662),(1544,3837215523849904463880),(1547,1121518367436087446),(1550,35738288988177),(1553,9076798002144061571207),(1556,9076838537839242788999),(1562,74357129229057803783684231),(1573,563003285440045109),(1574,923334691372802184),(1579,1564844),(1581,968378385436033174),(1586,1121531562246709432),(1589,8781713156154913759408),(1596,563003284097843253),(1605,88859885128367218314510342),(1611,563017029805056045),(1618,3800484171886811750438),(1619,101166815166614),(1628,572025879535558743),(1634,423386198426525717),(1641,1153045214564819104),(1643,4612172457768235868181),(1645,137451705696443),(1646,53330676514864),(1649,16980222145),(1653,1837521980522930254),(1657,468430988847120391),(1667,5839044627),(1668,633900261816965561004399952032),(1680,69826371084375),(1682,38386900045993434027507756),(1685,1022438075987951764),(1710,53330676531248),(1722,126457663250599),(1724,69827377856572),(1726,454896551270432809),(1734,572024229798330447),(1735,572024229798355023),(1739,104465954029703),(1740,69827377356839),(1744,68726724984883),(1746,224855966539780),(1747,68726724976693),(1752,1819524072808636460),(1756,554003234286264358),(1759,116561924366473),(1760,47831507435527),(1769,15089900570890291265540),(1779,572025877991931983)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753067 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2e402680050199 0xda438187f8809b 0x1bb43c487a700c2 0x1862618b530e6a) (w 0xb1a05cc0190185 0xb82061c07714a6 0x192436982050be2 0x92411e8060819b)) (q (w 0x4fa039c4c300e6 0x30c40f85e90d82 0x2e206ac019102a 0x8f412180610a9e) (w 0x11741e240618492 0x103445d40b98cea 0x13c428b852d078a 0xf142e58c6a81cf))) (q (q (w 0x1bfc33a89610172 0x169420080e70bee 0x8ec06185e90986 0x1841df835d009a) (w 0x6403b804d01aa 0xb445588088173 0x35403083bf0986 0x2e400c8077009a)) (q (w 0x6403b80b9007a 0x2ec0614061902e 0x168c03940b980c2 0x2e403b804d00c2) (w 0x7640b8061003a 0x8ec1664061861a 0x74039c061009a 0x12e409d83c48173)))) (q (q (q (w 0x1b2c11d8d0919a6 0xf440bc842100c2 0x92432980b9096e 0x145400e804d00ee) (w 0xefa026c64b003a 0x74026800500e6 0x8f4143401d9026 0xc0c0b28cdd063e)) (q (w 0x18607c8c34809b 0x235c48984d50789 0xc6a039c649121a 0x70c1e2800f00f2) (w 0x35d4028848680ef 0x1de0b5807680a3 0x17bc21183111395 0x6641a986110592))) (q (q (w 0x742cd81e90b96 0x2bcc0f886cd04d2 0xb5457440b98c92 0x6dc45c83fd17be) (w 0x2ee10e81f50be2 0x160a061c0e111f9 0xa042ed86ad0a8a 0x2ec4b081f70d7a)) (q (w 0x10cc32483550d3a 0x172c1c840bb803a 0x151c425821d0176 0x1cc42888590a8a) (w 0x3ec3f2839f06ba 0x206a05dc01d0866 0x6c177855710b2 0x2fc417986691b4e))))) (q (q (q (q (w 0xdbc10f81fb158a 0xd7434c830306e6 0x22ac400401b82be 0x23040ad839f0036) (w 0xd7400e84330fca 0x6e13980bb01f6 0x2c7c05c81471001 0x1cc34c881f102e)) (q (w 0x2a205cc01b003a 0x20041fe833118f2 0xce44d78593103e 0x6c2cd80b90bd2) (w 0x6e00e80730c92 0xa8a039c2d305ad 0x1cc07a800f01ca 0x6c13d825d01fa))) (q (q (w 0xd5a00dc649003a 0x89413b40738282 0x1b2c29c837700e6 0x6e00e86490036) (w 0x18d402a811b038d 0x3ec3f28b73113a 0x6c32981c90866 0xd740b94073803a)) (q (w 0x194c00d81c900e6 0x12e02587e480e7 0x1f22039c8ab00e5 0x1ecc0d68a231822) (w 0x9ec07182b30f3e 0x118c1f98a53007a 0x200200dc01d0036 0x205c039801b061e)))) (q (q (q (w 0x6c234801c8037 0x1ce2ea8b0c8037 0x2bba00dc5210035 0x282054c7750ec2) (w 0x2860b58c4d04be 0xc041b940b984b6 0x14c41e580a90482 0x40c40040a98166)) (q (w 0x1d94225838f00de 0x1bec5a58b49154e 0x14cc157881f0982 0x208427d80d315d6) (w 0x2ec29483c88177 0x2ee069882109f6 0x103c49a80b90f91 0x2084298840d0152))) (q (q (w 0x1bc40040b98036 0x2d8440f80b901ab 0x16400b80370176 0x2aec06982c1021a) (w 0x5e00d88131042 0x96c62688890141 0x200410887c88143 0x5c0af816502c6)) (q (w 0x48444883c4802f 0x2243d981530a3e 0x3ec18c832d06b2 0x2efa044c93502d6) (w 0x106404588390a3e 0x1f9205cc16b01f6 0x13c41ac81c700aa 0x18d456c82bd057e)))))) (q (q (q (q (q (w 0x33aa02ac6510c66 0x2ee27d852b037e 0x59c298840f0151 0x1dfc1c38a0281cf) (w 0x34c0b280b50152 0x1f2405c83c500f2 0x200405d893501ce 0x130c25d881f00de)) (q (w 0x2a600d88210972 0xf1427680790169 0x259c03e80b9103e 0x6143e4838701f6) (w 0x27242268181030e 0x2a424b80d304de 0x5c29386530ca2 0x2a608a824680fb))) (q (q (w 0x2d61ed8d7d0e99 0xb7205dc2f303b9 0xaf415c81f90502 0x2860b580a081cf) (w 0x190c253824d13b1 0x1a5207cc81d01eb 0x2e403b41038c6a 0x246203bc9f904b6)) (q (w 0x934136411b894e 0x2074261809b105e 0x7dc0fc8a96823b 0xaf415c8281036e) (w 0x4863328c790662 0x39e19880e71b61 0x3ec0908b4906de 0x13141818643049a)))) (q (q (q (w 0x26c1c58165097a 0x476261881d023a 0x207a090cc571329 0x206207cc0f9023a) (w 0x167c042411d926e 0x14642ea881b1032 0x23a4012848b0a3e 0x2f7a042c00b0606)) (q (w 0x1adc23e863300a2 0x2c1ae80fb046e 0x204a028c6c70c86 0x3e4261881d010a) (w 0x6a42b640858972 0x171c5d98631137e 0x4ee005881a8247 0x734652413f903a))) (q (q (w 0x1e720a0cb39021a 0xbec0a0823d15a2 0x61c0b282970602 0x2d5440941418b3e) (w 0x920a8c4b9018e 0x21a04fc82d013e 0x1b4436a40098012 0x20740a884b9013e)) (q (w 0x4fc07c859f010a 0x23a44768024810f 0x9625c882d1096 0x15e2004c48b0011) (w 0x16c45d9823501f6 0x2ee40048827111a 0x21440e80250da2 0x48a012c0870972))))) (q (q (q (q (w 0x2064043c6d10b62 0x12e43688bb903e2 0x1484028409f903e 0x504222893680a3) (w 0x4fc012809f0982 0x9607c8085103a 0x4641e2841b0f41 0x1234042c2c30dba)) (q (w 0x146402587b2813f 0x205a025c16b0872 0x12e40424025804a 0xdda012c025091a) (w 0x2a241a686d7024a 0x5bc1f083e2810b 0x207207cc6d70a1e 0x19c0074025804a))) (q (q (w 0x47c365809880cf 0xfec400409982de 0x130c4074119804a 0xab45b1411f900e) (w 0x200401281b319c6 0x47c4014123804a 0x122c091811f8a02 0x200208cc0250232)) (q (w 0x47c25c80250712 0x9425c811911d2 0x4840db82b88233 0x190c12680fb18ae) (w 0x15744b48156823f 0x3ce0b680f30226 0x44e134816d04cd 0x2072091c64d1851)))) (q (q (q (w 0x45c1e241198232 0x12e40bd8467082a 0x464012880d0dc2 0x46404f81190a1e) (w 0x6f415f40258972 0xbfc1838730813f 0x1de49a8076822f 0x316a08cc1b90789)) (q (w 0x23043f2863b0292 0x50628787b2824b 0xdfa092c12502b5 0x25b40b680d11126) (w 0x49607d81248293 0x6942ba85911b7d 0x7c40eb85cb0332 0x129c1268a0b023e))) (q (q (w 0x8b4400400b8016 0x32c40e411f903a 0x54e485881e82a3 0x253440f41579042) (w 0x2b5c476813082b7 0x1f22098c0fb182e 0x207c5a38be10112 0x2c4098c4b01a6)) (q (w 0x127c5a3400b8262 0xd140ad849b104a 0x126c098800b104a 0x12c13285488017) (w 0x312c40f404b8a32 0x26c07a80899026 0x46c24688168137 0x207204dc1570136))))))) (q (q (q (q (q (q (w 0x54401281530012 0xb440940099042 0x207404d800b1032 0x1440a88009004a) (w 0x58c02d4009903a 0x36942ee83bc8017 0x74404c40259972 0xd64603402d89be)) (q (w 0x2660c380ac80b7 0x120a04dc9af1199 0x36c2056c1870b3e 0x2b207ac36f173e) (w 0x11ca056c1650192 0x83c188411b8f06 0x7da098c96d0292 0x7145ab40d181a2))) (q (q (w 0x54e1ac86548293 0xae20abc4eb09cd 0x6f4060415b837a 0x74a060c9f9001e) (w 0x34417415d897a 0x2260448816801b 0x131429581710f05 0x5a666b8aa482cf)) (q (w 0x1a403a875b0141 0x175469587e280eb 0x4141ae8237078a 0x2440a40a18d8e) (w 0x1914126865a82e7 0x5ee40e8179894e 0x6940a981970241 0x1a4033415384b6)))) (q (q (q (w 0x14f2034c15300cf 0x46a0a9c4df06fa 0x5ea08dc0cf0192 0xa92018c81d0062) (w 0xaf437786350022 0x46c5fd401181ce 0x13e42c684c5045e 0x3ac076801081cf)) (q (w 0x93432280e701d2 0x31e4198881d0276 0x204c0b9811f0062 0x205c08f80311896) (w 0x4640e817b0dba 0x1a45ed80e100e9 0x57c084808913f2 0x47c25380090022))) (q (q (w 0x5ec36e86d10d8e 0x208440e824d0c8a 0x2640e817b0d8e 0x120a008c48f02a5) (w 0xcb404340318b2a 0x207436884eb1532 0x5fc3db40698b8e 0x24034881880eb)) (q (w 0x1f9c262802480d3 0x207c073858d045e 0x1b52012c4f902ca 0x1a42cf80ad09d6) (w 0x54409f881d0da2 0x4fc00480250012 0x205a012c15102e6 0x1a640c85b10fbe))))) (q (q (q (q (w 0x57c40b86dd0021 0x167c0a881870062 0x4fc32280690012 0x46409881d004a) (w 0xa5a012c4ff1b19 0x17f2034c303030a 0xc0c4fb84bf098e 0x241403483e901a6)) (q (w 0x34c1818665004a 0x54409f800907d2 0xf12008c1730022 0x44410402591fe) (w 0x167c242874080d3 0x4ec06380a11032 0xc0c00488d9078e 0x8dc1e2890d103e))) (q (q (w 0x1a4363810506ba 0x5cc0a88165103a 0xe34012811c810f 0x288c3b5841f00f2) (w 0x2364043897d0f22 0x8dc1e283c70fce 0x240b9835d020a 0x1b1c0a881650276)) (q (w 0x26409881d00d2 0x208440b82b11039 0x2640980090022 0x5cc1f48c4b0965) (w 0x26034800902a2 0x2142008c145001d 0x1f5414b4025806a 0x83c068403590de)))) (q (q (q (w 0xd2415d837b0502 0x3684149406984aa 0x21941728a9080f3 0x1e3c3d6408780f6) (w 0x2266d381eb07a6 0x1394050c93501f1 0xf1404a8bde815b 0x3ec49a832d0dea)) (q (w 0x3cc007409583e2 0xc1c2df8d7881a3 0x1ed45a5810081cf 0x23b409180d081e7) (w 0x169446c80c30426 0x34621984010a96 0x233441e822117b5 0x8944d781f9021e))) (q (q (w 0x1e3c41f88251b62 0x24241e9839503fe 0x3e63328ba70606 0x93a016c5150059) (w 0xcd46ae406780ce 0x1a4c032410182aa 0x192c1ae8b3f09d6 0x19641d866f121a)) (q (w 0x416183817700f1 0x38431883b3001d 0x7c44fc80950dea 0x2bdc6cc82f0812b) (w 0x2ef2070c6650012 0x30c50b800f06b2 0x41a084c9f909d6 0x434001811b8c0e)))))) (q (q (q (q (q (w 0x6c4104003820e 0x26c2e78094823b 0x5c4d7808f01f6 0x23e1128009103e) (w 0x25640b8bed0141 0x47400440a1903e 0x284047881a823f 0x204012408f902a)) (q (w 0x240478463004b 0x23e62b870c8103 0x522050c07d1025 0xcb43c9800f075e) (w 0x1644fc816b1796 0x594083810d01d2 0x21440b40e989d6 0x2f8407487c8810b))) (q (q (w 0x92401f812a81d3 0x288c3e4810b0886 0x31c06481570156 0x3ec5e581f101d2) (w 0x25201fc08502ca 0x200401f881300fa 0x204329806f0392 0x6c410881b0012)) (q (w 0xa1201fc81f0012 0x1be27c816502e2 0x96004803f0049 0x81a01fc0a10011) (w 0x9d43d1854716b2 0x1c9400180ef00be 0x1be437887710e36 0x43408d87350e62)))) (q (q (q (w 0x2421f8555020e 0x184007400382ca 0x10cc2ea88fd11da 0x1bbc14780f480c3) (w 0x18440c8039160e 0x24d458687c9070e 0x1944275812f00ee 0x33c06380090866)) (q (w 0x59408080030192 0xbe4081400388c6 0x78413a808f0526 0x3c02f81bd000e) (w 0x27e42e380c30f92 0x240f484eb00ee 0xdc02c859b08c6 0x2c32003c107021a))) (q (q (w 0x27e400380c700c2 0x7a432884eb126a 0x59400485770006 0x2400b802501aa) (w 0xe004801b1042 0x24003c0011029 0xde1f48812802f 0xe0018017102a)) (q (w 0x5e004800100c9 0x5e00b801d003d 0x7e00485a10061 0x206407d80550211) (w 0x7c0c3803f0aee 0x59432983610392 0x2400180d5004a 0x7c0378814803f))))) (q (q (q (q (w 0x5a001c00301aa 0xe0018009023e 0x2404a82cb1029 0x5c0028814802f) (w 0x2400180950082 0x6bc6dc86a28007 0x95406040178bbe 0xe001881e803f)) (q (w 0x9640a81131001 0x13e43648cc50acd 0x247c0ae803a8063 0x219442e80bb0062) (w 0x9427c82271972 0xc0ff80030cca 0x10608e88148077 0xc4202ac03b0012))) (q (q (w 0x244034863506be 0x191c15a81d102da 0x204c41089af003e 0x2f440d84951002) (w 0x24329852708c6 0x20ba00fc03b00aa 0xf5c43a4059803a 0x1bfc2f482250c26)) (q (w 0x1254410846110fe 0x31c25c85bb1036 0x2b1417981d31b4e 0x7ec198821f0476) (w 0xc0c0b28c7919ba 0x118c05e8059003e 0x149c329803b00aa 0x10200fc0090006)))) (q (q (q (w 0x24001802503fe 0x45c25e8908804b 0x33c22786e9077a 0x5c4432885d0176) (w 0x363c11384f903fe 0x134201dc665067e 0x59c2394055898a 0x14c2030c0230a56)) (q (w 0x322a032c4f707d6 0x14c414a846b0c46 0x36943c08413002a 0x1543a3872b115a) (w 0x3b408684c5097a 0xa52034c065020e 0x17c00a8029135a 0x36941ba86f6802b))) (q (q (w 0x11ac0ac8015802a 0x1a4297853309e6 0x434179803b00ca 0x2408380eb01da) (w 0x1a6135880080bf 0x1de3a8807905f2 0xa5203cc4bd098a 0x14c4312840f0456)) (q (w 0x5203ec4f710b6 0x1e4297853309e6 0xec02f859d1042 0x41c07680eb00fa) (w 0x208200ac009021a 0x634130405f80ee 0x131402a86f300be 0x17843964077897a)))))))) (q (q (q (q (q (q (q (w 0xd0c31087230b06 0x5c403b83a110b6 0xbcc01d852b0086 0x208200ac105002a) (w 0x2e6409b406980d2 0x1e617c806880ef 0x5601d801513ee 0x131425e885b00bd)) (q (w 0xbe414989f70c4a 0x41400a859d00d2 0x2a00ac0090076 0x2e067844f1b4a) (w 0x104400580550fed 0x18843a5810a8017 0x1e0c2278dd31b4a 0x33c26284bd00aa))) (q (q (w 0x1a3202fc0650192 0x13cc58183cd00f2 0x2c02f852f0a66 0x19600a803b00ca) (w 0x18943fa80db0321 0x1c7c6e98da50bb2 0x15626280550f06 0x266c34682030051)) (q (w 0xbe404980550a66 0x33c01d800b00d2 0x1942ce80150192 0x1e4093400b8012) (w 0x10c312861d01b6 0x167400584f710b6 0x2e004803b00ca 0xa342ec83a3024d)))) (q (q (q (w 0x1a417c87f50d16 0x5a42de87828053 0x324067802902b2 0x325a02ac00903a6) (w 0x1dc02a406588a2 0x194014859d0a8e 0x2c07f802300c2 0x2401d8015019e)) (q (w 0x2e00f80250006 0x59402f859d028d 0x2b1417981d30012 0x31e466e81fb043e) (w 0xec005830302ca 0x2e001801f004a 0x205c00ac0631001 0x8e0058009003f))) (q (q (w 0x12c423680ed074d 0x961dd84fd085a 0x26c40c819f17b1 0x1f240fc80e700ce) (w 0x1e3c4fc81611b62 0x206c4098225072a 0xc0c4848d7907a6 0x1322014c009000a)) (q (w 0x1cdc3b9879b004a 0x14014843f020a 0x24246bc83d302fe 0x3e2014c0090606) (w 0x379c4c7405581a6 0x4141498d250c4a 0x19941ca833300aa 0x24246bc83d302fe))))) (q (q (q (q (w 0x2082014c0290606 0xa440b881b0296 0xa6001800b0046 0x219407f81fb1b61) (w 0x1afc3c784fd0962 0x24246bc83d30396 0x15600480050606 0x1c2c27e80430f61)) (q (w 0x41414b874d031a 0xf4c0e58329087e 0x10e18189091af2 0x10e0218055102d) (w 0x1402c802d1041 0x10c40b80558012 0xc011800b0052 0x122426f88ca8053))) (q (q (w 0x34c06388151026 0x10e00588170052 0xa5c2af817f0069 0xee4082804f1552) (w 0x11a440940358606 0xa401a8815009f 0x205c00180230086 0x2401480410016)) (q (w 0x8e23488148017 0x41414b817f0131 0xc0c0698209098e 0x149c0118813003e) (w 0x7e001800b0012 0x24dc59088ef119d 0x2fc4043807b1b1e 0x19940c380e101ce)))) (q (q (q (w 0x1cc06380ba8047 0x1464432801711b2 0x294c09284f10a3e 0x8c40c80d11036) (w 0x20041a4816d0012 0xfc40b81ff102a 0xc00f8815102e 0xc0c03a40178016)) (q (w 0x1afa00fcdc1020a 0x3fc31284b11bce 0x52011c0a7016a 0x8a00fc009003e) (w 0x5fc04483d30f1e 0x19941818909174e 0x14293801f002a 0xc00580170012))) (q (q (w 0x247c3b78024803f 0xec018885d01e6 0x19941138cb909f2 0x13e403788650176) (w 0x5c00f8817044e 0x10400bc00b0006 0x5c02a801f8012 0x53433b8cda8047)) (q (w 0x2400e800c804b 0x17c40e08238801b 0x27e41888379001e 0xd444578091004a) (w 0x13440086cd0ad6 0x208440b849503a2 0x2c00180090ca6 0x7c011800d08c6)))))) (q (q (q (q (q (w 0x2a40fb4003802e 0x22c20c883918ae 0x8c421d83c48013 0x2e402581188017) (w 0x3600180fb0556 0xb14175863b053d 0x3a00bc00301c6 0x23b43f2805305da)) (q (w 0x315c3288433072e 0x69c1ce800304f6 0x308a00fc00304f6 0x3c219845711da) (w 0x8e00180dd01ca 0x3c47b84550145 0x9600180dd01ca 0x1a540d1829b066d))) (q (q (w 0xb8401180250106 0x374072800f07ea 0x19442e380fb003e 0x7e001881f04f6) (w 0x1e00f8007103d 0x171c011c0030d75 0x215400f8527092a 0xc8c420401f800e)) (q (w 0xc0038855003e 0x1c0018498800f 0x9640f34007903e 0x85c06e8282803f) (w 0x7e001801e804b 0x92014c1ed1029 0xa440b40258006 0xf343a840298006)))) (q (q (q (w 0xd600180448063 0x77c0f1820b008d 0xee00181bd04ba 0xa24012800f043a) (w 0x67422c827b04ba 0xbc3e440258006 0x2004332800d1b1e 0x205440d80410052)) (q (w 0x38c05b82ab000e 0xf343a6400d8006 0x12e45a985330d0e 0x86c1af866310fe) (w 0x1c4410864b0696 0x125416780bf078a 0x118c155854f1036 0xc7c071827b0566))) (q (q (w 0x94006800700d6 0x2e72014c0030a4e 0xc13d81c101ee 0x2c0368056807f) (w 0x16c0e0808d0762 0x38c099811503ee 0xc07b816f09be 0x242418b8d788017)) (q (w 0x37c005800e8087 0x27e40b7804305f2 0xaac2a786830e72 0x38c13d82b308c6) (w 0x137c003806b063e 0xa440b85e50006 0x2dc400800d004a 0x9440ba40078006))))) (q (q (q (q (w 0x1c40e400b8006 0x27e45ec82d6800f 0x9ec144800301c6 0xc00386451302) (w 0x14cc27a8030800f 0x9fa006c77f0a5e 0x9c2012c0030552 0xc0d040298006)) (q (w 0x10e00182828063 0xa42022c0030515 0xc14e40478006 0x13600182508097) (w 0x38a029c0030541 0xc13d40558006 0x16e001827c80af 0xb1202fc0030325))) (q (q (w 0xc16840618006 0x196001820c80c7 0xb62033c00305ad 0xc06240698006) (w 0x1be00182da80db 0xb7a038c00304ad 0xc17140738006 0x1de00180b080eb)) (q (w 0x1cba03cc00305d9 0xc59e407b8006 0x20600182f680fb 0x35a041c0030259) (w 0xc01e40858006 0x21e0018308807b 0xc4a044c0030279 0xc18a408b8006)))) (q (q (q (w 0x23e001831c811b 0xc9a049c0030645 0xc19540958006 0x26e00180a48133) (w 0xe0a050c0030701 0xc1c940a58006 0x2a60018298814f 0xe62055c0030555)) (q (w 0xc1d640b18006 0x2de00180d8816b 0xc8205cc0031301 0xc0c740bb8006) (w 0x306001819c817b 0x1aa061c0030335 0xc12e406b8006 0x31e0018194818b))) (q (q (w 0xba2064c00308b1 0xc0f240cf8006 0x126001804881a3 0x332069c00301f9) (w 0xc1417240038006 0x9e44328a9105fa 0x10944f7834e819b 0x16602c882a81ab)) (q (w 0x15c04680b7001d 0x87401d80c5019e 0x204a01dc0c90182 0x344ba40b7800e) (w 0x13042158324801b 0x1da43e882a70dde 0x1c6c02e809a8183 0x90c3ca87310182))))))) (q (q (q (q (q (q (w 0x26e05b803b0a9e 0x17410080c11b61 0x26c1b981d903aa 0xcc4199870d035a) (w 0x2ce434180570a9e 0xec2d0806b016e 0x14bc27d88c88137 0xbe434a84b90a66)) (q (w 0x153c1b780d507ca 0x2dc0358abb0ca2 0x1c24b809b0b8e 0x206c40b881f01f6) (w 0x10404dc81d0156 0xc42b40c188c6 0xe04d80c110aa 0xe0018093103d))) (q (q (w 0x3633284c30019 0xa9c21584c70649 0x24e2a787d10dde 0x33cc20383630199) (w 0x17c3b287350126 0x25c59c87310e36 0x1ce418f86650a9e 0xec03580b70d06)) (q (w 0x47401d80ab14a6 0x315a001c81d0006 0x3ec02fc0650116 0x215a001c0030172) (w 0xec05588530946 0x205202cc00700b2 0x2e402f40038006 0xc7c006881680bf)))) (q (q (q (w 0xfa401d806b0a9e 0x2072006c003016e 0x2dc001800d000a 0x7600e881c801b) (w 0x1c001800d00b2 0x3c4046800e8007 0x15c02f800d81ee 0xe001805f8172)) (q (w 0x202c40685a1068d 0x8400188008117 0x203403b8836811b 0x22a03bc08d0006) (w 0xc01d80ab000e 0x84001c07708c6 0x1f4c04187168077 0x210409a815f02c6))) (q (q (w 0x1340548077048a 0x1c01d882b0006 0x164006889e800f 0x1dc001804d000e) (w 0x6aa001c05f00ae 0x21ec03340078112 0x194401e80c501a6 0x2d4029400d81f6)) (q (w 0xcc41b780c705f2 0x34c03a82bd0242 0x15c07d803d018a 0xee001865100d6) (w 0x205202cc0c30085 0x201201dc8170076 0xec4018807001a 0x1c012400d8006))))) (q (q (q (q (w 0x315a003c00300b6 0x1e415e800f008a 0x314328805701f6 0xc01e802581a6) (w 0x294034800e8077 0x2bc19e844a80bf 0x1f4437481070856 0x1d60ec81d500ba)) (q (w 0x56a01dc03b102d 0x1a402f8c5717b6 0x1a6062805f81a2 0x2bac3bf802f1605) (w 0x1a440f866510d2 0x20c40358abb007a 0x3401d88051066 0x224c1bd400d8006))) (q (q (w 0x83c01dc08302da 0x31c025805b03ee 0x95402a801f0106 0xce01981aa803f) (w 0x86202dc0210019 0x259c30483c500fe 0x2640248ae90146 0x7cc0638045001e)) (q (w 0xec0988079092e 0x9a412a8083003e 0x16c41b8841007a 0x192006c003001a) (w 0x1c40638bdb18ae 0xd6415d401f80c6 0x191400f806d036e 0xf4006824d00ae)))) (q (q (q (w 0x329a006c8170006 0x365a00fc0c5036e 0x207a01dc0c5037a 0x2c0a024c0c500be) (w 0x2544298802f097a 0x13e40b2885d0efe 0xbe4008665001a 0x6c441340498092)) (q (w 0x173c019405b8006 0x13ac011801708c2 0x60c03e40178006 0x348409c846d0b02) (w 0x151c27c842d11de 0x5941f485c48047 0x1df444d86e88067 0x19ac690802301e6))) (q (q (w 0x25441e580330047 0x12140b880b30ace 0x215442585a30d06 0xce001816509f2) (w 0xcc02a8495002d 0x203a00bc00d08c6 0x3400b880d0002 0x8c2e240018092)) (q (w 0x254434185670796 0x2cc0b2848502e2 0x6ec41588030b46 0x118c1f48001103e) (w 0xc006804909f2 0x168c1a34001805e 0x5e0018809101a 0x1f22011c0730355)))))) (q (q (q (q (q (w 0xaec114823312aa 0xac01382f50662 0x1cc17c81ab06de 0x15404780870096) (w 0x59402b86450172 0x200400180010092 0x14bc25e8a96804f 0x21c408781350716)) (q (w 0x3427c816500b6 0x3401b86650ca6 0x6aa006c0270002 0x12c039806d08be) (w 0xc05c805700de 0x400680ca804f 0x2de413180068003 0x20c0b6808104d2))) (q (q (w 0x2342000c001009a 0x6243808627085a 0x205a003c6ef00f6 0xc2c1d340018002) (w 0x1214075842f1a0e 0xbe01a8478801b 0x2062019c0b9143d 0x2b440f40358006)) (q (w 0x12fc15340378002 0xe64348039065e 0x272a024c04f0001 0x504007806d0062) (w 0x1f2403c818b0eae 0xd8c6bc85bb1036 0x6b403a823b0492 0x3ec06683310e1a)))) (q (q (q (w 0x2ce439a87310072 0x15c03587390d06 0x408780250092 0x3e01b8665006a) (w 0x3144d780fb0161 0xd400785a303d2 0x54000400f8006 0x254250400f801e)) (q (w 0x205200ac6d709ca 0x5bc15b400f801e 0x3c000850f103a 0x237c00a400f902a) (w 0x5bc40f86d700c2 0x30c5ed40158002 0x2d40508053008e 0x1645ed40258076))) (q (q (w 0x9405a806d003e 0x2d200fc0570076 0x2640298bdb013e 0x315c0638029008a) (w 0x7e0628057003e 0x72c6928171000d 0xd42d18547013a 0x1cd4398800f0cca)) (q (w 0x3401786e8800f 0x1cdc3988aa30ee6 0x1a0c39c8007090a 0x1994087806b090a) (w 0x168c0008005002a 0x160078035003e 0x1e00081111001 0x14003800b002d))))) (q (q (q (q (w 0x7c00784630002 0xc0118042800b 0x2e43283e8800f 0x3b40758b390ddd) (w 0x41c02e87d0801b 0x43c6d8800d0216 0xd400783e90cca 0x16002881c801b)) (q (w 0x400286dd02f1 0x3dc5c28008802b 0x111c05a8129078a 0xf8421084ad004e) (w 0x307427887c902de 0x54035800d0016 0x2e463288130dba 0x3c00286450002))) (q (q (w 0x2084000c0050196 0x9240098084800b 0x2600f89c91306 0x24405e803f0021) (w 0x15405f835d11b2 0x3dc008400b8006 0x5ac00580bb029e 0x15424280090f92)) (q (w 0x841ae880100d6 0x6c02087a9092a 0xc40b80050ca6 0x50a004c001003e) (w 0x19c1ad8bff0056 0x23c02a8087000e 0x2e402b86c70c7e 0x14004881d003e)))) (q (q (w 0x1c0168004800f 0x118c01e40079026 0x2e22080068013 0x21342d180190081) (w 0xc0008007003e 0x2c00e800110ae 0xc004801e800f 0xc01988448007)) (w 0x1a000c0070002 0x29a000c00100a2 0x1436380010922 0x142a9800b000e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h36 h44 h58 h59 h64 h76 h78 h79 h91 h100 h120 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753067 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4067 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1081 21),(R u101 Z1995 101),(R u120 Z2888 120)⟩,⟨(R Z296 u69 69),(R u121 (R u91 Z1274 91) 121),Z2219,Z3167⟩,⟨(R u12 Z567 12),Z1511,(R Z2406 u15 15),Z3412⟩,⟨Z894,Z1656,Z2613,Z3689⟩⟩,⟨⟨⟨(R Z61 u130 130),(R (R Z4113 u36 36) u100 100),(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 Z1133 21),(R u120 Z2057 120),(R u57 Z2926 57)⟩,⟨Z404,(R Z1338 u122 122),(R u37 Z2287 37),Z3231⟩,⟨(R u78 Z705 78),(R u78 Z1540 78),(R u79 Z2427 79),Z3498⟩,⟨Z926,Z1782,Z2656,Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4138,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1190,Z2117,(R u121 Z3027 121)⟩,⟨(R u65 Z447 65),(R u91 Z1392 91),Z2340,(R u120 Z3292 120)⟩,⟨(R u79 Z756 79),(R u91 Z1580 91),Z2486,Z3551⟩,⟨(R u91 Z979 91),(R u101 Z1891 101),(R (R Z2774 u53 53) u56 56),Z3868⟩⟩,⟨⟨(R u12 Z155 12),Z1222,(R Z2169 u122 122),(R Z3104 u122 122)⟩,⟨(R u78 Z503 78),(R u21 Z1461 21),Z2369,(R u120 Z3310 120)⟩,⟨(R u12 Z794 12),Z1606,(R (R Z2562 u58 58) u178 178),Z3632⟩,⟨Z1038,(R u101 Z1938 101),Z2825,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4071,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1103 85),(R u101 Z1999 101),(R u120 Z2896 120)⟩,⟨(R u79 Z334 79),Z1293,Z2250,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R Z1521 u14 14),(R u79 Z2412 79),Z3427⟩,⟨Z899,Z1729,(R (R Z2619 u59 59) u179 179),Z3694⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4117,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1156 85),(R u57 Z2070 57),(R u121 Z2935 121)⟩,⟨(R u1 Z414 1),(R u91 Z1370 91),(R u101 Z2307 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z715 78),Z1544,Z2437,Z3505⟩,⟨(R Z930 u81 81),Z1808,Z2677,Z3811⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4145,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1199,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3037 121)⟩,⟨(R u12 Z462 12),(R u91 Z1424 91),(R Z2351 u14 14),Z3296⟩,⟨(R u79 Z763 79),(R u91 (R u79 Z1585 79) 91),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3560⟩,⟨Z989,(R u37 Z1906 37),(R u120 Z2791 120),(R (R Z3906 u36 36) u100 100)⟩⟩,⟨⟨Z179,(R u120 Z1226 120),Z2185,(R u57 Z3112 57)⟩,⟨Z512,(R u85 Z1478 85),(R u78 Z2373 78),Z3321⟩,⟨(R (R Z801 u14 14) u15 15),Z1620,Z2579,Z3639⟩,⟨(R u21 Z1044 21),Z1958,(R u120 Z2837 120),Z4032⟩⟩⟩,⟨⟨⟨⟨Z35,Z4078,Z35,Z35⟩,(R u85 Z1108 85),Z2026,(R u120 Z2907 120)⟩,⟨(R Z349 u69 69),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2271 u76 76) u100 100),(R Z3206 u122 122)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u78 Z1529 78),Z2416,Z3443⟩,⟨(R Z906 u17 17),Z1755,Z2641,Z3742⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4124,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1166 85),(R Z2086 u33 33),(R u121 Z2939 121)⟩,⟨(R u1 Z421 1),(R u91 Z1376 91),(R u101 Z2317 101),Z3247⟩,⟨(R u78 Z719 78),Z1553,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3521⟩,⟨Z946,(R (R Z1812 u97 97) u100 100),(R u120 Z2684 120),Z3818⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4152,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1214,Z2145,(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u12 Z474 12),Z1431,Z2358,(R u120 Z3301 120)⟩,⟨(R u79 Z770 79),(R u79 Z1589 79),Z2542,Z3602⟩,⟨Z1001,(R u37 Z1911 37),(R u120 Z2795 120),Z3910⟩⟩,⟨⟨Z247,Z1235,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨(R u91 (R u79 Z550 79) 91),(R u85 Z1488 85),Z2382,Z3326⟩,⟨(R u79 Z811 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2591 u122 122),Z3649⟩,⟨(R u85 Z1060 85),(R u37 Z1969 37),(R u120 Z2841 120),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4106 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1128,(R u120 Z2047 120),(R u120 Z2911 120)⟩,⟨Z395,Z1325,Z2276,Z3211⟩,⟨(R u78 Z651 78),(R u78 Z1536 78),(R u79 Z2421 79),Z3489⟩,⟨Z922,(R (R Z1760 u97 97) u100 100),Z2646,Z3747⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4131,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1180,(R u121 Z2102 121),(R u121 Z2943 121)⟩,⟨(R u65 Z440 65),(R u91 Z1388 91),Z2329,Z3261⟩,⟨(R u78 Z723 78),(R Z1575 u27 27),Z2482,Z3545⟩,⟨Z968,(R u37 Z1875 37),(R Z2697 u100 100),Z3824⟩⟩,⟨⟨⟨Z141,Z4167,Z141,Z141⟩,(R u120 Z1218 120),(R Z2164 u122 122),(R Z3099 u122 122)⟩,⟨(R u78 Z491 78),Z1447,(R u78 Z2365 78),(R u120 Z3305 120)⟩,⟨(R u79 Z774 79),(R u91 (R u79 Z1596 79) 91),Z2551,Z3610⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1933 101),(R Z2804 u117 117),Z4017⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z1256 u17 17) u27 27),Z2205,(R u121 Z3150 121)⟩,⟨(R u79 Z556 79),Z1500,Z2388,Z3357⟩,⟨(R u78 Z818 78),Z1643,Z2600,Z3665⟩,⟨Z1076,(R u37 Z1974 37),Z2851,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4068,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1083 21),(R u101 Z1996 101),(R u120 Z2889 120)⟩,⟨(R u79 Z331 79),(R u121 (R u91 Z1277 91) 121),Z2220,Z3168⟩,⟨(R u12 Z570 12),Z1513,(R Z2408 u15 15),Z3413⟩,⟨Z896,Z1657,(R (R Z2615 u59 59) u179 179),Z3690⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4114,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1140 21),(R Z2059 u100 100),(R u57 Z2927 57)⟩,⟨Z405,(R Z1339 u122 122),(R u37 Z2290 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z706 78),Z1541,(R u79 Z2428 79),Z3500⟩,⟨Z927,Z1785,Z2662,Z3757⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4139,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1193,Z2124,(R u121 Z3028 121)⟩,⟨(R u65 Z450 65),(R u91 Z1393 91),Z2341,Z3293⟩,⟨(R u79 Z757 79),(R u79 Z1582 79),Z2487,Z3553⟩,⟨(R u91 Z980 91),(R u101 Z1895 101),(R (R Z2776 u53 53) u56 56),Z3900⟩⟩,⟨⟨(R u12 Z158 12),(R u120 Z1223 120),Z2170,Z3105⟩,⟨(R u78 Z504 78),(R u21 Z1464 21),(R u78 Z2370 78),Z3317⟩,⟨(R u12 Z795 12),Z1608,(R (R Z2563 u58 58) u178 178),Z3633⟩,⟨Z1039,(R u101 Z1940 101),Z2826,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4072,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1104 85),Z2009,(R u120 Z2897 120)⟩,⟨(R u79 Z335 79),Z1294,Z2252,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R Z1524 u14 14),Z2413,Z3428⟩,⟨Z901,Z1732,Z2630,Z3697⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4121,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1157 85),(R u57 Z2074 57),(R u121 Z2936 121)⟩,⟨(R u1 Z415 1),(R u91 Z1372 91),(R u101 Z2310 101),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u78 Z716 78),(R u78 Z1545 78),Z2439,Z3506⟩,⟨(R Z932 u81 81),Z1809,(R u120 Z2678 120),Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4146,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1205 u56 56),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u12 Z463 12),(R u91 Z1425 91),(R Z2353 u14 14),(R u120 Z3298 120)⟩,⟨(R u79 Z764 79),(R u91 Z1586 91),(R u121 Z2516 121),Z3561⟩,⟨Z990,(R u37 Z1907 37),(R u120 Z2792 120),Z3907⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u120 Z1227 120),Z2188,(R u57 Z3117 57)⟩,⟨(R u12 Z516 12),(R u85 Z1481 85),(R u78 Z2374 78),Z3322⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R Z1627 u28 28) u160 160),Z2586,Z3641⟩,⟨(R u21 Z1046 21),(R u37 Z1959 37),(R u120 Z2838 120),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4103 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1109 85),(R (R Z2034 u36 36) u56 56),(R u120 Z2908 120)⟩,⟨(R Z375 u136 136),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2273 u76 76) u100 100),(R Z3207 u122 122)⟩,⟨(R u79 (R u78 Z645 78) 79),Z1530,(R u79 Z2417 79),Z3449⟩,⟨(R Z908 u17 17),Z1756,Z2642,Z3743⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4125,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1167 85),(R u121 Z2093 121),(R u121 Z2940 121)⟩,⟨(R Z429 u137 137),(R u91 Z1377 91),(R u101 Z2320 101),Z3258⟩,⟨(R u78 Z720 78),Z1557,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3522⟩,⟨(R (R Z957 u17 17) u27 27),(R (R Z1813 u97 97) u100 100),(R u120 Z2686 120),Z3820⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4153,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1215 120),Z2154,Z3052⟩,⟨(R u12 Z475 12),Z1433,(R u78 Z2359 78),Z3302⟩,⟨(R u79 Z771 79),(R u91 (R u79 Z1591 79) 91),Z2544,Z3603⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1913 37),Z2796,Z3915⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u57 Z1242 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨(R u79 Z551 79),(R u85 Z1490 85),Z2383,Z3327⟩,⟨(R u79 Z812 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2592 u122 122),Z3651⟩,⟨(R u85 Z1062 85),(R u37 Z1970 37),(R u120 Z2842 120),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4107 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1129,(R u120 Z2051 120),(R u57 Z2923 57)⟩,⟨Z400,Z1328,(R u37 Z2278 37),Z3225⟩,⟨(R u79 Z660 79),Z1537,(R u79 Z2424 79),Z3491⟩,⟨Z923,(R (R Z1761 u97 97) u100 100),Z2647,Z3749⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4132,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1182,(R u121 Z2106 121),(R u121 Z2944 121)⟩,⟨(R u65 Z441 65),(R u91 Z1389 91),Z2330,Z3262⟩,⟨(R u79 Z751 79),(R (R Z1576 u15 15) u27 27),Z2483,Z3546⟩,⟨Z969,(R u37 Z1879 37),Z2753,Z3825⟩⟩,⟨⟨(R u12 Z146 12),Z1219,(R Z2166 u122 122),(R Z3100 u122 122)⟩,⟨(R u78 Z492 78),(R u21 Z1449 21),Z2366,Z3306⟩,⟨(R u79 Z775 79),(R u91 Z1597 91),Z2553,Z3611⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1934 101),Z2806,Z4019⟩⟩,⟨⟨(R u78 Z290 78),(R u121 (R u91 Z1265 91) 121),Z2214,(R Z3155 u117 117)⟩,⟨(R u91 (R u79 Z557 79) 91),Z1501,Z2390,Z3359⟩,⟨(R u78 Z819 78),Z1653,Z2606,Z3666⟩,⟨(R u21 Z1077 21),(R Z1983 u167 167),Z2852,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4069,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1085 21),(R u101 Z1997 101),(R u120 Z2892 120)⟩,⟨Z332,(R u121 Z1280 121),Z2221,Z3178⟩,⟨(R u12 Z576 12),Z1515,Z2409,Z3415⟩,⟨Z897,Z1658,(R (R Z2616 u59 59) u179 179),Z3691⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4115,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1142 21),Z2064,(R u57 Z2928 57)⟩,⟨Z406,(R Z1340 u122 122),(R Z2299 u173 173),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z709 78),(R u78 Z1542 78),Z2429,Z3501⟩,⟨Z928,(R (R Z1787 u33 33) u36 36),(R u120 Z2674 120),Z3773⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4140,(R Z113 u131 131),(R Z113 u131 131)⟩,Z1194,Z2135,(R u121 (R u91 Z3029 91) 121)⟩,⟨Z455,(R u91 Z1421 91),Z2343,Z3294⟩,⟨(R u79 Z760 79),Z1583,Z2488,Z3555⟩,⟨(R u91 Z982 91),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2777 u53 53) u56 56),Z3901⟩⟩,⟨⟨(R Z164 u36 36),(R u120 Z1224 120),Z2181,(R u57 Z3106 57)⟩,⟨Z505,(R Z1470 u157 157),(R u78 Z2371 78),Z3318⟩,⟨(R u12 Z796 12),Z1609,(R (R Z2565 u58 58) u178 178),Z3635⟩,⟨Z1040,(R u101 Z1941 101),(R (R Z2829 u53 53) u56 56),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4076,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1106 85),Z2011,(R u120 Z2902 120)⟩,⟨(R u79 Z343 79),Z1296,Z2255,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R Z1525 u14 14),Z2414,Z3430⟩,⟨Z903,(R (R Z1734 u33 33) u36 36),Z2636,Z3701⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4122,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1158 85),(R u57 Z2076 57),(R u121 Z2937 121)⟩,⟨(R u1 Z417 1),(R u91 Z1373 91),(R u101 Z2313 101),Z3239⟩,⟨(R u78 Z717 78),(R u78 Z1546 78),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3517⟩,⟨Z936,Z1810,(R u120 Z2680 120),Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4147,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1206 u56 56),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3039 121)⟩,⟨Z469,(R u91 Z1427 91),(R Z2354 u14 14),(R u120 Z3299 120)⟩,⟨(R u79 Z767 79),(R u79 Z1587 79),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3598⟩,⟨Z992,(R u37 Z1908 37),(R u120 Z2793 120),Z3908⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R u120 Z1228 120),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨(R u12 Z521 12),(R u85 Z1482 85),(R u78 Z2375 78),Z3323⟩,⟨(R u79 (R u78 Z806 78) 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2588 u122 122),Z3644⟩,⟨(R u21 Z1050 21),(R u37 Z1960 37),(R u120 Z2839 120),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4104 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1111 85),(R u120 Z2045 120),(R u120 Z2909 120)⟩,⟨Z391,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2274 u76 76) u100 100),(R Z3209 u122 122)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u78 Z1532 78),(R u79 Z2418 79),Z3475⟩,⟨Z920,Z1757,Z2644,Z3745⟩⟩,⟨⟨⟨Z88,Z4126,Z88,Z88⟩,(R u85 Z1168 85),(R u121 Z2096 121),(R u121 Z2941 121)⟩,⟨(R u65 Z434 65),(R u91 Z1384 91),(R u101 Z2322 101),Z3259⟩,⟨(R u78 Z721 78),Z1562,Z2462,Z3524⟩,⟨(R (R Z962 u17 17) u27 27),(R (R Z1814 u97 97) u100 100),Z2688,Z3821⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4165,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1216,Z2156,Z3088⟩,⟨Z479,Z1438,Z2361,Z3303⟩,⟨(R u79 Z772 79),(R u91 Z1592 91),Z2547,Z3608⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1914 37),Z2797,Z3916⟩⟩,⟨⟨(R u78 Z284 78),(R u57 Z1245 57),Z2198,(R u121 Z3143 121)⟩,⟨(R u91 Z554 91),(R u85 Z1493 85),Z2385,Z3328⟩,⟨(R u79 Z813 79),Z1635,(R Z2593 u122 122),Z3661⟩,⟨(R u85 Z1066 85),(R u37 Z1971 37),Z2849,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4111 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1130 21),Z2052,(R u57 Z2924 57)⟩,⟨Z401,(R Z1336 u122 122),(R u37 Z2281 37),Z3226⟩,⟨(R u78 Z698 78),(R u78 Z1538 78),Z2425,Z3495⟩,⟨Z924,(R (R Z1762 u97 97) u100 100),Z2649,Z3750⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4133,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1187,(R u121 Z2109 121),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u65 Z443 65),(R u91 Z1390 91),Z2332,Z3263⟩,⟨(R u79 Z753 79),(R (R Z1578 u15 15) u27 27),Z2484,Z3548⟩,⟨(R u91 Z970 91),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2770,Z3854⟩⟩,⟨⟨(R u12 Z149 12),Z1220,(R Z2167 u122 122),(R Z3101 u122 122)⟩,⟨Z495,(R u21 Z1452 21),Z2367,(R u120 Z3307 120)⟩,⟨(R u79 Z776 79),(R u91 (R u79 Z1598 79) 91),Z2557,Z3612⟩,⟨Z1036,(R u101 Z1936 101),Z2823,(R (R Z4022 u36 36) u100 100)⟩⟩,⟨⟨(R u78 Z291 78),(R u121 Z1268 121),Z2217,Z3158⟩,⟨(R u91 Z558 91),Z1504,Z2394,Z3372⟩,⟨Z823,Z1654,Z2607,Z3668⟩,⟨(R u21 Z1078 21),(R u101 Z1985 101),(R Z2858 u117 117),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4070,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z1102 u150 150),(R u101 Z1998 101),(R u120 Z2895 120)⟩,⟨Z333,Z1288,Z2222,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1518,Z2411,Z3417⟩,⟨Z898,Z1712,(R (R Z2618 u59 59) u179 179),Z3692⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4116,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1144 21),(R u57 Z2067 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u1 Z408 1),(R u91 Z1369 91),(R u101 Z2304 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z714 78),(R u78 Z1543 78),Z2435,Z3503⟩,⟨Z929,(R (R Z1788 u33 33) u36 36),Z2675,Z3810⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4141,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1196,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨Z459,(R u91 Z1422 91),Z2346,(R u120 Z3295 120)⟩,⟨(R u79 Z761 79),(R u91 Z1584 91),(R u57 Z2490 57),Z3557⟩,⟨(R Z985 u81 81),Z1905,(R u120 Z2790 120),Z3903⟩⟩,⟨⟨Z173,Z1225,Z2183,(R u57 Z3111 57)⟩,⟨(R Z509 u76 76),(R u85 Z1475 85),Z2372,Z3319⟩,⟨Z797,Z1614,(R (R Z2567 u58 58) u178 178),Z3637⟩,⟨Z1041,Z1957,(R (R Z2830 u53 53) u56 56),Z4027⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4077,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1107 85),Z2020,(R u120 Z2906 120)⟩,⟨(R u79 Z346 79),Z1305,Z2261,(R Z3205 u122 122)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1527,(R u79 Z2415 79),Z3441⟩,⟨(R Z904 u17 17),(R (R Z1735 u33 33) u36 36),Z2639,Z3703⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4123,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1159 85),(R u57 Z2080 57),(R u121 Z2938 121)⟩,⟨(R u1 Z420 1),(R u91 Z1375 91),(R u101 Z2316 101),Z3242⟩,⟨(R u78 Z718 78),Z1548,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3519⟩,⟨Z943,Z1811,Z2682,Z3817⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4151,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1213,Z2144,(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u12 Z473 12),(R u91 Z1429 91),Z2356,Z3300⟩,⟨(R u79 Z769 79),Z1588,Z2541,Z3601⟩,⟨Z995,(R u37 Z1910 37),(R u120 Z2794 120),Z3909⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z1229,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3132 121)⟩,⟨(R (R Z538 u15 15) u27 27),(R u85 Z1487 85),Z2376,Z3325⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2589 u122 122),Z3645⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1961 37),(R u120 Z2840 120),(R (R Z4038 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4105 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1112 85),Z2046,(R u120 Z2910 120)⟩,⟨Z392,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2275 u76 76) u100 100),(R Z3210 u122 122)⟩,⟨(R u79 (R u78 Z648 78) 79),Z1533,Z2420,Z3488⟩,⟨Z921,Z1758,Z2645,Z3746⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4130,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1170 85),(R u121 Z2100 121),(R u121 Z2942 121)⟩,⟨(R u65 Z437 65),(R u91 Z1385 91),Z2325,Z3260⟩,⟨(R u78 Z722 78),(R (R Z1574 u15 15) u27 27),Z2474,Z3525⟩,⟨(R u91 Z967 91),(R u37 Z1873 37),(R u120 Z2691 120),Z3823⟩⟩,⟨⟨⟨Z139,Z4166,Z139,Z139⟩,(R u120 Z1217 120),Z2158,Z3097⟩,⟨(R Z484 u14 14),(R Z1446 u76 76),(R u78 Z2362 78),(R u120 Z3304 120)⟩,⟨(R u79 Z773 79),(R u79 Z1595 79),Z2548,Z3609⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1932 101),Z2799,Z3917⟩⟩,⟨⟨(R u78 Z287 78),(R u57 Z1254 57),Z2201,(R u121 Z3144 121)⟩,⟨(R u91 (R u79 Z555 79) 91),Z1496,Z2387,Z3351⟩,⟨(R u78 Z817 78),Z1640,Z2594,Z3663⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1972 37),Z2850,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4112 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1131 21),(R u120 Z2053 120),(R u57 Z2925 57)⟩,⟨Z403,(R Z1337 u122 122),(R u37 Z2284 37),Z3227⟩,⟨(R u78 Z702 78),Z1539,(R u79 Z2426 79),Z3496⟩,⟨Z925,Z1765,Z2651,Z3752⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4134,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1188,(R Z2112 u97 97),(R u121 Z3026 121)⟩,⟨(R u65 Z446 65),(R u91 Z1391 91),Z2335,Z3291⟩,⟨(R u79 Z754 79),(R (R Z1579 u15 15) u27 27),Z2485,Z3550⟩,⟨(R u91 Z971 91),(R u101 Z1889 101),Z2771,Z3866⟩⟩,⟨⟨(R u12 Z152 12),(R u120 Z1221 120),(R Z2168 u122 122),(R Z3102 u122 122)⟩,⟨(R u78 Z502 78),(R u21 Z1458 21),(R u78 Z2368 78),(R u120 Z3308 120)⟩,⟨Z777,(R u79 Z1599 79),Z2560,Z3613⟩,⟨Z1037,(R u101 Z1937 101),Z2824,Z4023⟩⟩,⟨⟨(R u78 Z293 78),(R u121 Z1271 121),Z2218,Z3166⟩,⟨(R u12 Z566 12),Z1507,Z2399,Z3376⟩,⟨Z883,Z1655,Z2610,Z3670⟩,⟨(R u21 Z1080 21),(R u101 Z1986 101),(R u120 Z2887 120),Z4049⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
